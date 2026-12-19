import Base
import ./impl.bend as W
import ./extended.bend as E

# Only the fast target may enter the extended decoder. A baseline module
# never pays for a second decode, even when it traps or runs out of fuel.
type Target is Data:
  Target.baseline{}
  Target.fast{}

def decoded(d: Maybe<&2, W.Wasm.Module>, f: Nat, w: List<&2, Word(8n)>, i: List<&2, Word(8n)>, m: U32, gs: List<&2, Bool>) -> W.Wasm.Outcome:
  match d:
    case None{}: E.Extended.run(f, w, i, W.Wasm.Engine{m, gs})
    case Some{a}: W.Wasm.run.made(f, W.Wasm.instantiate.decoded(Some{a}, m, gs), i)

def run(t: Target, f: Nat, +w: List<&2, Word(8n)>, i: List<&2, Word(8n)>, e: W.Wasm.Engine) -> W.Wasm.Outcome:
  match t:
    case Target.baseline{}: W.Wasm.run(f, w, i, e)
    case Target.fast{}:
      match e:
        case W.Wasm.Engine{m, gs}: decoded(W.Wasm.decode.module(w), f, w, i, m, gs)
