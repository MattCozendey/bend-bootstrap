import Base
import ../../../Wasm/impl.bend as W
import ../../Cir/more_fuel.bend as M
import ../../Cir/simulation_steps.bend as S
import ../../need_big.bend as N
import ./allocated.bend as A

# The allocator has already run. Restore dispatch fuel to the continuation
# only. Even a debit larger than the remaining fuel is safe by saturation.
def spent(f: Nat, j: Nat) -> Nat:
  match f j:
    case 0n _: 0n
    case 1n+_ 0n: 0n
    case 1n+g 1n+k: 1n+spent(g, k)

def restore(+f: Nat, +j: Nat) -> {Nat.add(Nat.sub(f, j), spent(f, j)) == f : Nat}:
  match f j:
    case 0n _: {==}
    case 1n++g 0n: N.add_zero(1n+g)
    case 1n++g 1n++k:
      %Equal.sym(Nat, Nat.add(Nat.sub(g, k), 1n+spent(g, k)), 1n+Nat.add(Nat.sub(g, k), spent(g, k)),
        N.add_succ_r(Nat.sub(g, k), spent(g, k))) : {_ == 1n+g : Nat}
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.sub(g, k), spent(g, k)), g, restore(g, k))

def resume(+f: Nat, +j: Nat, c: W.Wasm.Call, +base: W.Wasm.Module, +n: U32, +i: List<&2, Word(8n)>) ->
  M.OM(A.alloced(Nat.sub(f, j), c, base, n, i), A.alloced(f, c, base, n, i)):
  match c:
    case W.Wasm.Call.not_done{}: Unit{}
    case W.Wasm.Call.trap{_}: {==}
    case W.Wasm.Call.done{Nil{}, _, _}: {==}
    case W.Wasm.Call.done{Con{+a, _}, +mem, +used}:
      +inst : W.Wasm.Instance = W.Wasm.Instance{base, mem}
      +r = Nat.sub(f, used)
      +full = U32.is_eq(a, 4294967295)
      -out : Nat -> W.Wasm.Outcome = k => W.Wasm.run.alloced.if(full, k, inst, a, n, i)
      %A.swap(f, used, j) : M.OM(out(_), out(r))
      %restore(r, j) : M.OM(out(Nat.sub(r, j)), out(_))
      M.alloced.if.more(full, Nat.sub(r, j), spent(r, j), inst, a, n, i)

def same(+f: Nat, +used: Nat, +c: W.Wasm.Call, +base: W.Wasm.Module, +n: U32, +i: List<&2, Word(8n)>,
  +actual: W.Wasm.Outcome, +bytes: List<&2, Word(8n)>,
  h: A.result(f, used, actual, k => A.alloced(k, c, base, n, i), bytes),
  ended: {M.done(actual) == True{} : Bool}) ->
  S.OR({A.alloced(f, c, base, n, i) == actual : W.Wasm.Outcome}, {actual == W.Wasm.Outcome.result{bytes} : W.Wasm.Outcome}):
  (+j, (_, branch)) = h
  match branch:
    case Inl{eq}:
      +old = A.alloced(f, c, base, n, i)
      Inl{M.OM.use(actual, old, ended, M.OM.rw(A.alloced(Nat.sub(f, j), c, base, n, i), actual, old,
        Equal.sym(W.Wasm.Outcome, actual, A.alloced(Nat.sub(f, j), c, base, n, i), eq), resume(f, j, c, base, n, i)))}
    case Inr{hit}:
      match hit:
        case Inr{result}: Inr{result}
        case Inl{short}:
          (_, e) = short
          Empty.absurd(S.OR({A.alloced(f, c, base, n, i) == actual : W.Wasm.Outcome},
            {actual == W.Wasm.Outcome.result{bytes} : W.Wasm.Outcome}),
            N.false_ne_true((%e : {M.done(_) == True{} : Bool}; ended)))
