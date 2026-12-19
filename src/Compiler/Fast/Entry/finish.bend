import Base
import ../../../Wasm/impl.bend as W
import ../../Cir/simulation_steps.bend as S
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/more_fuel.bend as M
import ../../need_big.bend as N
import ./request.bend as Request
import ./host.bend as H
import ./allocated.bend as A
import ./binary.bend as B
import ./budget.bend as Budget
import ./install.bend as L
import ./schema.bend as ABI

# Reserve the longest dispatch path and the complete writer. This
# depends on the installed template alone, never the engine or input.
def extra(f: Nat) -> Nat:
  Nat.add(f, Nat.add(Budget.bound(ABI.empty()), 128n))

def refund(+f: Nat, +g: Nat, +j: Nat, fit: N.Le(j, g)) ->
  {Nat.add(f, Nat.sub(g, j)) == Nat.sub(Nat.add(f, g), j) : Nat}:
  %Z.add.comm(g, f) : {Nat.add(f, Nat.sub(g, j)) == Nat.sub(_, j) : Nat}
  Equal.trans(Nat, Nat.add(f, Nat.sub(g, j)), Nat.add(Nat.sub(g, j), f), Nat.sub(Nat.add(g, f), j),
    Z.add.comm(f, Nat.sub(g, j)), M.sub_add(g, j, fit, f))

# A completed original allocation takes exactly the same number of
# steps at the new budget. Exhaustion contradicts the original result.
def used(+f: Nat, +c: W.Wasm.Call, +d: W.Wasm.Call, +base: W.Wasm.Module, +n: U32, +input: List<&2, Word(8n)>,
  ended: {M.done(A.alloced(f, c, base, n, input)) == True{} : Bool}, more: M.CM(c, d), bound: M.CB(f, c)) ->
  N.Le(A.used(d), f):
  match c:
    case W.Wasm.Call.not_done{}:
      Empty.absurd(N.Le(A.used(d), f), N.false_ne_true(ended))
    case W.Wasm.Call.trap{_}:
      %more : N.Le(A.used(_), f)
      N.le_zero(f)
    case W.Wasm.Call.done{_, _, _}:
      %more : N.Le(A.used(_), f)
      bound

def miss(+f: Nat, +g: Nat, +j: Nat, +c: W.Wasm.Call, +d: W.Wasm.Call, +base: W.Wasm.Module, +n: U32, +input: List<&2, Word(8n)>,
  ended: {M.done(A.alloced(f, c, base, n, input)) == True{} : Bool}, more: M.CM(c, d), bound: M.CB(f, c), le: N.Le(j, g)) ->
  {A.alloced(Nat.sub(Nat.add(f, g), j), d, base, n, input) == A.alloced(f, c, base, n, input) : W.Wasm.Outcome}:
  %refund(f, g, j, le) : {A.alloced(_, d, base, n, input) == A.alloced(f, c, base, n, input) : W.Wasm.Outcome}
  M.OM.use(A.alloced(f, c, base, n, input), A.alloced(Nat.add(f, Nat.sub(g, j)), d, base, n, input), ended,
    M.alloced.more(f, Nat.sub(g, j), W.Wasm.invoked(c, base), W.Wasm.invoked(d, base),
      M.invoked.more(c, d, more, base), M.invoked.bound(f, c, bound, base), n, input))

def enough(+f: Nat, +limit: Nat, +j: Nat, +spent: Nat, le: N.Le(j, limit), ok: N.Le(spent, f)) ->
  N.Le(Nat.add(j, 128n), Nat.sub(Nat.add(f, Nat.add(limit, 128n)), spent)):
  +g = Nat.add(limit, 128n)
  %M.sub_add(f, spent, ok, g) : N.Le(Nat.add(j, 128n), _)
  N.le_plus(Nat.sub(f, spent), Nat.add(j, 128n), g, N.add_mono(j, limit, 128n, 128n, le, N.le_refl(128n)))

def hit(+fuel: Nat, +k: Nat, +actual: W.Wasm.Outcome, +bytes: List<&2, Word(8n)>, ok: N.Le(k, fuel),
  h: H.hit(fuel, k, actual, bytes)) ->
  {actual == W.Wasm.Outcome.result{bytes} : W.Wasm.Outcome}:
  match h:
    case Inr{e}: e
    case Inl{p}:
      (short, _) = p
      Empty.absurd({actual == W.Wasm.Outcome.result{bytes} : W.Wasm.Outcome},
        N.not_succ_le(fuel, N.le_trans(1n+fuel, k, fuel, short, ok)))

def result(+old: W.Wasm.Outcome, +actual: W.Wasm.Outcome, +bytes: List<&2, Word(8n)>) -> Data:
  S.OR({old == actual : W.Wasm.Outcome}, {actual == W.Wasm.Outcome.result{bytes} : W.Wasm.Outcome})

def transfer(+f: Nat, +limit: Nat, +c: W.Wasm.Call, +d: W.Wasm.Call, +base: W.Wasm.Module, +n: U32,
  +input: List<&2, Word(8n)>, +actual: W.Wasm.Outcome, +bytes: List<&2, Word(8n)>,
  ended: {M.done(A.alloced(f, c, base, n, input)) == True{} : Bool}, more: M.CM(c, d), bound: M.CB(f, c),
  h: Budget.bounded(limit, j => S.OR(
    {actual == A.alloced(Nat.sub(Nat.add(f, Nat.add(limit, 128n)), j), d, base, n, input) : W.Wasm.Outcome},
    H.hit(Nat.sub(Nat.add(f, Nat.add(limit, 128n)), A.used(d)), Nat.add(j, 128n), actual, bytes)))) ->
  result(A.alloced(f, c, base, n, input), actual, bytes):
  (+j, (le, branch)) = h
  match branch:
    case Inl{e}:
      +g = Nat.add(limit, 128n)
      +old = A.alloced(f, c, base, n, input)
      +tail = A.alloced(Nat.sub(Nat.add(f, g), j), d, base, n, input)
      Inl{Equal.sym(W.Wasm.Outcome, actual, old,
        Equal.trans(W.Wasm.Outcome, actual, tail, old, e, miss(f, g, j, c, d, base, n, input, ended, more, bound,
          N.le_trans(j, limit, g, le, N.le_add_r(limit, 128n)))))}
    case Inr{r}:
      +ok = used(f, c, d, base, n, input, ended, more, bound)
      Inr{hit(Nat.sub(Nat.add(f, Nat.add(limit, 128n)), A.used(d)), Nat.add(j, 128n), actual, bytes,
        enough(f, limit, j, A.used(d), le, ok), r)}

def conclude(+f: Nat, +c: W.Wasm.Call, +d: W.Wasm.Call, +base: W.Wasm.Module, +n: U32,
  +input: List<&2, Word(8n)>, +old: W.Wasm.Outcome, +actual: W.Wasm.Outcome,
  +start: {old == A.alloced(f, c, base, n, input) : W.Wasm.Outcome},
  begin: {actual == A.alloced(extra(f), d, L.install(base), n, input) : W.Wasm.Outcome},
  ended: {M.done(old) == True{} : Bool}, more: M.CM(c, d), bound: M.CB(f, c),
  h: A.outcome(extra(f), A.used(d), d, base, n, input)) ->
  result(old, actual, Request.dispatch(input)):
  %Equal.sym(W.Wasm.Outcome, old, A.alloced(f, c, base, n, input), start) :
    result(_, actual, Request.dispatch(input))
  %Equal.sym(W.Wasm.Outcome, actual, A.alloced(extra(f), d, L.install(base), n, input), begin) :
    result(A.alloced(f, c, base, n, input), _, Request.dispatch(input))
  transfer(f, Budget.bound(ABI.empty()), c, d, base, n, input, A.alloced(extra(f), d, L.install(base), n, input),
    Request.dispatch(input), (%start : {M.done(_) == True{} : Bool}; ended), more, bound, h)

def run(+input: List<&2, Word(8n)>, +n: U32, +sized: {W.Wasm.length32(input) == Some{n} : Maybe<&2, U32>},
  +fuel: Nat, +ts: List<&2, W.Wasm.Type>, +ac: Nat, +ab: List<&2, W.Wasm.Instr>, +count: Nat,
  +body: List<&2, W.Wasm.Instr>, +rest: List<&2, W.Wasm.Func>,
  +limits: Maybe<&2, W.Wasm.Limits>, +seg: Maybe<&2, W.Wasm.Segment>, +mem: W.Wasm.Memory,
  +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  safe: A.geometry(B.call(extra(fuel), ts, W.Wasm.Func{0, ac, ab}, count, body, rest, n, mem), n, w),
  ended: {M.done(B.made(fuel, H.module(ts, W.Wasm.Func{0, ac, ab}, count, body, rest, limits, seg), mem, input)) == True{} : Bool}) ->
  result(B.made(fuel, H.module(ts, W.Wasm.Func{0, ac, ab}, count, body, rest, limits, seg), mem, input),
    B.made(extra(fuel), L.install(H.module(ts, W.Wasm.Func{0, ac, ab}, count, body, rest, limits, seg)), mem, input),
    Request.dispatch(input)):
  +alloc : W.Wasm.Func = W.Wasm.Func{0, ac, ab}
  +base = H.module(ts, alloc, count, body, rest, limits, seg)
  +c = B.call(fuel, ts, alloc, count, body, rest, n, mem)
  +d = B.call(extra(fuel), ts, alloc, count, body, rest, n, mem)
  +table = H.table(alloc, count, body, rest)
  conclude(fuel, c, d, base, n, input, B.made(fuel, base, mem, input), B.made(extra(fuel), L.install(base), mem, input),
    B.start(input, n, sized, fuel, ts, ac, ab, count, body, rest, limits, seg, mem),
    B.begin(input, n, sized, extra(fuel), ts, ac, ab, count, body, rest, limits, seg, mem), ended,
    M.call.more(fuel, Nat.add(Budget.bound(ABI.empty()), 128n), H.types(ts), table, 1n, alloc, [n], mem),
    M.call.bound(fuel, H.types(ts), table, 1n, alloc, [n], mem),
    A.all(input, n, w, hw, sized, extra(fuel), ts, alloc, count, body, rest, limits, seg, d, safe))

