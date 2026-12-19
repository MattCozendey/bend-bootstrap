import Base
import ../../../Wasm/impl.bend as W

# Changing exported run cannot affect its old continuation or alloc if
# neither they nor the helpers ever call run. Test exactly the two zero
# checks used by Wasm.func.at, without converting the target to unary.
def allowed(z: Bool, pred: Bool) -> Bool:
  match z:
    case True{}: True{}
    case False{}: Bool.not(pred)

def target(+i: U32) -> Bool:
  allowed(U32.is_zero(i), U32.is_zero(U32.sub(i, 1)))

def code(xs: List<&2, W.Wasm.Instr>) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{x, rest}:
      match x:
        case W.Wasm.Instr.block{_, body}: code(body) && code(rest)
        case W.Wasm.Instr.loop{_, body}: code(body) && code(rest)
        case W.Wasm.Instr.call{i}: target(i) && code(rest)
        case _: code(rest)

def func(f: W.Wasm.Func) -> Bool:
  match f:
    case W.Wasm.Func{_, _, body}: code(body)

def funcs(fs: List<&2, W.Wasm.Func>) -> Bool:
  match fs:
    case Nil{}: True{}
    case Con{f, rest}: func(f) && funcs(rest)
