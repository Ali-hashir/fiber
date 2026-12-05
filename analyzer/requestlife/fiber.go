package requestlife

import (
	"go/constant"
	"go/types"
	"reflect"
	"strings"

	"golang.org/x/tools/go/ssa"
)

const (
	ownershipFiber    = "github.com/gofiber/fiber/v3"
	ownershipFastHTTP = "github.com/valyala/fasthttp"
	fiberCtxType      = "Ctx"
	fiberAppType      = "App"
	defaultResType    = "DefaultRes"
	fiberResType      = "Res"
	queryMethod       = "Query"
)

func namedObject(t types.Type) *types.TypeName {
	t = types.Unalias(t)
	if pointer, ok := t.(*types.Pointer); ok {
		t = types.Unalias(pointer.Elem())
	}
	if named, ok := t.(*types.Named); ok {
		return named.Obj()
	}
	return nil
}

// fiberContext recognizes Fiber's handler context, including aliases.
func fiberContext(t types.Type) bool {
	obj := namedObject(t)
	return obj != nil && obj.Pkg() != nil && obj.Pkg().Path() == ownershipFiber && obj.Name() == fiberCtxType &&
		types.IsInterface(t)
}

// ownershipMethod uses the original declaration, which SSA retains on
// synthetic method-expression thunks, bound methods and promotion wrappers.
// A package function has an empty receiver name.
func ownershipMethod(common *ssa.CallCommon) (pkg, receiver, name string) { //nolint:nonamedreturns // distinguish the declaration components
	method := common.Method
	if method == nil {
		callee := common.StaticCallee()
		if callee == nil {
			return "", "", ""
		}
		var ok bool
		method, ok = callee.Object().(*types.Func)
		if !ok {
			return "", "", ""
		}
	}
	if method.Pkg() == nil {
		return "", "", ""
	}
	if recv := method.Signature().Recv(); recv != nil {
		if obj := namedObject(recv.Type()); obj != nil {
			receiver = obj.Name()
		}
	}
	return method.Pkg().Path(), receiver, method.Name()
}

// borrowedReceiver gives the input whose provenance the caller must establish
// before using borrowedResult. A bound method's receiver lives in its closure.
// Fiber's generic package accessors take the context as their first argument.
func borrowedReceiver(common *ssa.CallCommon) ssa.Value {
	if common.IsInvoke() {
		return common.Value
	}
	if closure, ok := common.Value.(*ssa.MakeClosure); ok && len(closure.Bindings) == 1 {
		return closure.Bindings[0]
	}
	if len(common.Args) > 0 {
		return common.Args[0]
	}
	return nil
}

// appCopyInput identifies App.GetString and GetBytes calls that can preserve
// an existing borrow. If context is non-nil, the caller must establish that it
// is the handling context and mark the flow conditional on that app's policy.
// A definitely mutable local App needs no such condition. An explicit [:0]
// slice keeps its backing array: GetBytes returns it unchanged on every app.
func appCopyInput(common *ssa.CallCommon) (input, context ssa.Value) { //nolint:nonamedreturns // distinguish the data argument from its config witness
	pkg, recv, method := ownershipMethod(common)
	if pkg != ownershipFiber || recv != fiberAppType || (method != "GetString" && method != "GetBytes") {
		return nil, nil
	}
	input = common.Args[len(common.Args)-1]
	app := borrowedReceiver(common)
	if method == "GetBytes" {
		if x, ok := input.(*ssa.Slice); ok && x.Low == nil {
			if hi, ok := x.High.(*ssa.Const); ok && constant.Sign(hi.Value) == 0 {
				return input, nil
			}
		}
	}
	if next, ok := app.(*ssa.Call); ok {
		pkg, recv, method = ownershipMethod(&next.Call)
		if pkg == ownershipFiber && method == "App" && contextAPI(recv) {
			return input, borrowedReceiver(&next.Call)
		}
	}
	if knownMutableRouter(app, nil, make(map[ssa.Value]bool)) {
		return input, nil
	}
	return nil, nil
}

// borrowedResult identifies results that may view storage owned by a borrowed
// receiver. The conditional flag means that Fiber copies this result when the
// handling app enables Immutable. Freshly allocated maps of borrowed strings
// still depend on the request. An unrecognized call has no proven source.
func borrowedResult(common *ssa.CallCommon) (string, bool) {
	pkg, recv, method := ownershipMethod(common)
	switch pkg {
	case ownershipFastHTTP:
		if rawView(recv, method) {
			return "fasthttp." + recv + "." + method, false
		}
	case ownershipFiber:
		if recv == "" {
			// genericParseType preserves strings, copies []byte and parses scalars.
			switch method {
			case "GetReqHeader", "Params", queryMethod:
				if types.Identical(common.Signature().Results().At(0).Type(), types.Typ[types.String]) {
					return "fiber." + method, true
				}
			}
		} else if view, conditional := fiberView(recv, method); view {
			return "fiber." + recv + "." + method, conditional
		}
	}
	return "", false
}

func contextAPI(recv string) bool {
	switch recv {
	case fiberCtxType, "Req", fiberResType, "DefaultCtx", "DefaultReq", defaultResType:
		return true
	}
	return false
}

//nolint:goconst // Keep Fiber method names next to the ownership rule that describes them.
func fiberView(recv, method string) (borrowed, conditional bool) { //nolint:nonamedreturns // names distinguish the two flags
	if contextAPI(recv) {
		switch method {
		case "Body":
			// Res.Body returns the live response buffer even on immutable apps.
			return true, recv != fiberResType && recv != defaultResType
		case "Req", "Res", "RequestCtx", "Request", "Response", "URI", "BodyStream",
			"Bind", "Redirect", "Status", "Type":
			return true, false
		case "BodyRaw", "Params", "Path", queryMethod, "Queries", "FormValue", "Cookies",
			"Get", "GetAll", "GetHeaders", "GetReqHeaders", "GetRespHeader", "GetRespHeaders",
			"OriginalURL", "RequestID", "Host", "Hostname", "Protocol", "UserAgent", "Referer",
			"Origin", "AcceptLanguage", "AcceptEncoding", "ContentType", "MediaType", "Charset",
			"Bearer", "Authorization", "IfNoneMatch":
			return true, true
		}
	}
	switch recv {
	case "Bind":
		switch method {
		case "WithAutoHandling", "WithoutAutoHandling", "SkipValidation":
			return true, false
		}
	case "Redirect":
		switch method {
		case "Status", "With", "WithInput":
			return true, false
		}
	}
	return false, false
}

// rawView lists methods returning the receiver's own buffers, views or stream
// handles. A separately constructed fasthttp.Request has the same methods, so
// its type alone never establishes handler provenance.
//
//nolint:goconst // Separate fasthttp receiver types have different method sets with overlapping names.
func rawView(recv, method string) bool {
	switch recv {
	case "RequestCtx":
		switch method {
		case "RequestURI", "URI", "Referer", "UserAgent", "Path", "Host", "QueryArgs", "PostArgs",
			"FormValue", "Method", "PostBody", "RequestBodyStream":
			return true
		}
	case "Request", "Response":
		switch method {
		case "Host", "RequestURI", "URI", "PostArgs", "Body", "BodyWriter", "BodyStream":
			return true
		}
	case "RequestHeader", "ResponseHeader", "header":
		switch method {
		case "Peek", "PeekBytes", "PeekCanonical", "PeekAll", "PeekKeys", "PeekTrailerKeys", "Header",
			"Host", "Method", "Protocol", "RequestURI", "ContentType", "UserAgent", "Referer",
			"PeekCookie", "Server", "StatusMessage":
			return true
		case "Cookie":
			return recv == "RequestHeader" // ResponseHeader.Cookie fills an argument and returns bool.
		}
	case "URI":
		switch method {
		case "Hash", "Username", "Password", "QueryString", "Path", "PathOriginal", "LastPathSegment",
			"Scheme", "Host", "RequestURI", "FullURI", "QueryArgs":
			return true
		}
	case "Args":
		switch method {
		case "Peek", "PeekBytes", "PeekMulti", "PeekMultiBytes", "QueryString":
			return true
		}
	}
	return false
}

// retainedCallback returns the callback's index in Args. All modeled methods
// take exactly one explicit argument; a static method call or method expression
// may also carry its receiver in Args[0].
func retainedCallback(common *ssa.CallCommon) int {
	pkg, recv, method := ownershipMethod(common)
	switch pkg {
	case ownershipFiber:
		switch recv {
		case fiberCtxType, "DefaultCtx", fiberResType, defaultResType:
			if method == "SendStreamWriter" || method == "Hijack" {
				return len(common.Args) - 1
			}
		}
	case ownershipFastHTTP:
		switch recv {
		case "RequestCtx", "Request", "Response":
			if method == "SetBodyStreamWriter" || method == "Hijack" {
				return len(common.Args) - 1
			}
		}
	}
	return -1
}

// boundFields describes storage populated by binders that pass request strings
// through to the destination. URI uses Ctx.Params; header, cookie, form and
// query bindings use raw fasthttp buffers, including on immutable apps.
func boundFields(common *ssa.CallCommon) (ssa.Value, []string, bool) {
	pkg, recv, method := ownershipMethod(common)
	if pkg != ownershipFiber || recv != "Bind" {
		return nil, nil, false
	}
	var tag string
	switch method {
	case "Header", "Cookie", queryMethod, "Form", "URI":
		tag = strings.ToLower(method)
	case "RespHeader":
		tag = "respHeader"
	default:
		return nil, nil, false
	}
	dst := common.Args[len(common.Args)-1]
	if boxed, ok := dst.(*ssa.MakeInterface); ok {
		dst = boxed.X
	}
	t := types.Unalias(dst.Type())
	if p, ok := t.(*types.Pointer); ok {
		t = p.Elem()
	}
	var paths []string
	switch typ := t.Underlying().(type) {
	case *types.Map:
		// parseToMap accepts precisely these two destination types.
		if types.Identical(t, types.NewMap(types.Typ[types.String], types.Typ[types.String])) {
			paths = []string{anyIndex}
		} else if types.Identical(t, types.NewMap(types.Typ[types.String], types.NewSlice(types.Typ[types.String]))) {
			paths = []string{anyIndex + anyIndex}
		}
	case *types.Struct:
		paths = boundStructPaths(typ, tag, "")
	}
	return dst, paths, method == "URI"
}

func boundStructPaths(s *types.Struct, tag, prefix string) []string {
	var paths []string
	for i := range s.NumFields() {
		field := s.Field(i)
		key, _, _ := strings.Cut(reflect.StructTag(s.Tag(i)).Get(tag), ",")
		if !field.Exported() || key == "-" {
			continue
		}
		path := prefix + fieldKey(i)
		switch t := field.Type(); {
		case types.Identical(t, types.Typ[types.String]):
			paths = append(paths, path)
		case types.Identical(t, types.NewSlice(types.Typ[types.String])):
			paths = append(paths, path+anyIndex)
		default:
			// Recursing only through inline struct fields keeps cycles out.
			if nested, ok := t.Underlying().(*types.Struct); ok {
				if decode, _, _ := types.LookupFieldOrMethod(types.NewPointer(t), true, nil, "UnmarshalText"); decode == nil {
					paths = append(paths, boundStructPaths(nested, tag, path)...)
				}
			}
		}
	}
	return paths
}
