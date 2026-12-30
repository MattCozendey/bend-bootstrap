import Base
import ../impl.bend as W
import ../shared/exec.bend as Ex
import ../shared/shared/syntax.bend as Sx

# The two equations before role observations were added.
# the steps of a running call stack, one per unit of fuel, with the engine's
# answers cs to the calls, after n steps
def Old.go(
  fuel: Nat, n: Nat, +fx: Ex.Wasm.Fixed, frames: List<&2, Ex.Wasm.Frame>, s: Ex.Wasm.Store, cs: List<&2, Nat>
) -> W.Wasm.Call:
  match fuel frames:
    case 0n _:
      W.Wasm.Call.not_done{}
    case 1n+k Nil{}:
      W.Wasm.Call.trap{s, cs}
    case 1n+k Con{f, callers}:
      +m: Nat = 1n+n
      W.Wasm.call.stepped(Ex.Wasm.step(fx, f, s), callers, cs, m, fs => st => c => Old.go(k, m, fx, fs, st, c))

# a call of the function, of q results, to the arguments, in order (spec
# 4.4.10), with the engine's answers cs to the calls: its locals are the
# arguments, then its own locals at their defaults
def Old.call(
  fuel: Nat, fx: Ex.Wasm.Fixed, q: Nat, func: Sx.Wasm.Func, args: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, +cs: List<&2, Nat>
) -> W.Wasm.Call:
  match func:
    case Sx.Wasm.Func{_, ls, body}:
      W.Wasm.call.pushed(W.Wasm.grants.call(cs, 1n),
        [Ex.Wasm.Frame{body, Nil{}, q, Nil{}, List.append(&2, Sx.Wasm.Value, args, Ex.Wasm.defaults(ls))}], s,
        List.drop(&2, Nat, cs, 1n), fs => st => c => Old.go(fuel, 0n, fx, fs, st, c))

def Continue() -> Type:
  List<&2, Ex.Wasm.Frame> -> Ex.Wasm.Store -> List<&2, Nat> -> W.Wasm.Call

def Same(-u: Continue(), -v: Continue()) -> Type:
  @+frames: List<&2, Ex.Wasm.Frame> -> @+s: Ex.Wasm.Store -> @+cs: List<&2, Nat> ->
    {u(frames, s, cs) == v(frames, s, cs) : W.Wasm.Call}

def pushed(+ok: Bool, +fs: List<&2, Ex.Wasm.Frame>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, -u: Continue(), -v: Continue(), same: Same(u, v)) ->
  {W.Wasm.call.pushed(ok, fs, s, cs, u) == W.Wasm.call.pushed(ok, fs, s, cs, v) : W.Wasm.Call}:
  match ok:
    case True{}:
      same(fs, s, cs)
    case False{}:
      {==}

def stepped(+step: Ex.Wasm.Step, +fs: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, +n: Nat, -u: Continue(), -v: Continue(), same: Same(u, v)) ->
  {W.Wasm.call.stepped(step, fs, cs, n, u) == W.Wasm.call.stepped(step, fs, cs, n, v) : W.Wasm.Call}:
  match step:
    case Ex.Wasm.Step.next{f, s}:
      same(Con{f, fs}, s, cs)
    case Ex.Wasm.Step.call{callee, caller, s}:
      pushed(W.Wasm.grants.call(cs, 2n+List.length(&2, Ex.Wasm.Frame, fs)),
        Con{callee, Con{caller, fs}}, s, List.drop(&2, Nat, cs, 1n), u, v, same)
    case Ex.Wasm.Step.tail{callee, s}:
      same(Con{callee, fs}, s, cs)
    case Ex.Wasm.Step.done{rs, s}:
      match fs:
        case Nil{}:
          {==}
        case Con{Ex.Wasm.Frame{code, labels, results, stack, locals}, rest}:
          same(Con{Ex.Wasm.Frame{code, labels, results,
            List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, rs), stack), locals}, rest}, s, cs)
    case Ex.Wasm.Step.trap{s}:
      {==}
    case Ex.Wasm.Step.throw{a, s}:
      match fs:
        case Nil{}:
          {==}
        case Con{Ex.Wasm.Frame{code, labels, results, stack, locals}, rest}:
          same(Con{Ex.Wasm.Frame{Con{Sx.Wasm.Instr.throw_ref{}, code}, labels, results,
            Con{Sx.Wasm.Value.exn{a}, stack}, locals}, rest}, s, cs)

def ordinary.go(+fuel: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, +fs: List<&2, Ex.Wasm.Frame>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>) ->
  {W.Wasm.call.go(fuel, n, fx, fs, s, cs) == Old.go(fuel, n, fx, fs, s, cs) : W.Wasm.Call}:
  match fuel fs:
    case 0n _:
      {==}
    case 1n+k Nil{}:
      {==}
    case 1n+k Con{f, rest}:
      stepped(Ex.Wasm.step(fx, f, s), rest, cs, 1n+n,
        fs1 => s1 => cs1 => W.Wasm.call.go(k, 1n+n, fx, fs1, s1, cs1),
        fs1 => s1 => cs1 => Old.go(k, 1n+n, fx, fs1, s1, cs1),
        fs1 => s1 => cs1 => ordinary.go(k, 1n+n, fx, fs1, s1, cs1))

def ordinary.call(+fuel: Nat, +fx: Ex.Wasm.Fixed, +q: Nat, +func: Sx.Wasm.Func, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>) ->
  {W.Wasm.call(fuel, fx, q, func, args, s, cs) == Old.call(fuel, fx, q, func, args, s, cs) : W.Wasm.Call}:
  match func:
    case Sx.Wasm.Func{_, ls, body}:
      pushed(W.Wasm.grants.call(cs, 1n),
        [Ex.Wasm.Frame{body, Nil{}, q, Nil{}, List.append(&2, Sx.Wasm.Value, args, Ex.Wasm.defaults(ls))}], s,
        List.drop(&2, Nat, cs, 1n),
        fs1 => s1 => cs1 => W.Wasm.call.go(fuel, 0n, fx, fs1, s1, cs1),
        fs1 => s1 => cs1 => Old.go(fuel, 0n, fx, fs1, s1, cs1),
        fs1 => s1 => cs1 => ordinary.go(fuel, 0n, fx, fs1, s1, cs1))
