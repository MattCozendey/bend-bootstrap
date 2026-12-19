import Base
import ../../../Wasm/impl.bend as W
import ../../Cir/more_fuel.bend as M
import ../../Cir/simulation_steps.bend as S
import ../../need_big.bend as N

def answer(+c: W.Wasm.Call, -id: U32, -mem: W.Wasm.Memory) -> Data:
  S.OR({c == W.Wasm.Call.not_done{} : W.Wasm.Call},
    S.EX(j => {c == W.Wasm.Call.done{[id], mem, j} : W.Wasm.Call}))

def restrict(+c: W.Wasm.Call, +larger: W.Wasm.Call, +id: U32, +mem: W.Wasm.Memory, +steps: Nat,
  more: M.CM(c, larger), h: S.EX(j => S.P2({larger == W.Wasm.Call.done{[id], mem, j} : W.Wasm.Call}, N.Le(j, steps)))) ->
  answer(c, id, mem):
  match c:
    case W.Wasm.Call.not_done{}:
      Inl{{==}}
    case W.Wasm.Call.done{+rs, +old, +n}:
      (+j, (eq, _)) = h
      Inr{(j, Equal.trans(W.Wasm.Call, W.Wasm.Call.done{rs, old, n}, larger, W.Wasm.Call.done{[id], mem, j}, more, eq))}
    case W.Wasm.Call.trap{+old}:
      (+j, (eq, _)) = h
      Inr{(j, Equal.trans(W.Wasm.Call, W.Wasm.Call.trap{old}, larger, W.Wasm.Call.done{[id], mem, j}, more, eq))}

# A finished call is stable under extension. Compare both budgets with
# their sum, which always suffices for the supplied execution.
def dich(+steps: Nat, +fuel: Nat, +frames: List<&2, W.Wasm.Frame>, +m: W.Wasm.Memory, +id: U32, +mem: W.Wasm.Memory,
  e: {S.msteps(steps, [], [], S.MStep.next{frames, m}) == S.MStep.done{[id], mem} : S.MStep}) ->
  answer(W.Wasm.call.go(fuel, [], [], frames, m), id, mem):
  +total = Nat.add(fuel, steps)
  restrict(W.Wasm.call.go(fuel, [], [], frames, m), W.Wasm.call.go(total, [], [], frames, m), id, mem, steps,
    M.go.more(fuel, steps, [], [], frames, m),
    S.gd.ext(steps, [], [], S.MStep.next{frames, m}, total, [id], mem, e, N.le_add_l(fuel, steps)))
