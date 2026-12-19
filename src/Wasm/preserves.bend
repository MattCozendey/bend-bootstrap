import Base
import ./impl.bend as W
import ./target.bend as T

def split(d: Maybe<&2, W.Wasm.Module>, +f: Nat, +w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>) ->
  {W.Wasm.run.made(f, W.Wasm.instantiate.decoded(d, m, gs), i) != W.Wasm.Outcome.unsupported{} : W.Wasm.Outcome} ->
  {T.decoded(d, f, w, i, m, gs) == W.Wasm.run.made(f, W.Wasm.instantiate.decoded(d, m, gs), i) : W.Wasm.Outcome}:
  match d:
    case None{}:
      h => Empty.absurd({T.decoded(None{}, f, w, i, m, gs) == W.Wasm.Outcome.unsupported{} : W.Wasm.Outcome}, h({==}))
    case Some{a}: _ => {==}

# Apply with Compiler/spec.in_subset for any existing compiler output.
# Includes traps, exhaustion and engine grow decisions at the identical fuel.
def preserves(t: T.Target, +f: Nat, +w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, e: W.Wasm.Engine) ->
  {W.Wasm.run(f, w, i, e) != W.Wasm.Outcome.unsupported{} : W.Wasm.Outcome} ->
  {T.run(t, f, w, i, e) == W.Wasm.run(f, w, i, e) : W.Wasm.Outcome}:
  match t:
    case T.Target.baseline{}: _ => {==}
    case T.Target.fast{}:
      match e:
        case W.Wasm.Engine{+m, +gs}: split(W.Wasm.decode.module(w), f, w, i, m, gs)
