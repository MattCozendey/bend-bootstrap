import Base
import ../../../Wasm/impl.bend as W
import ../../Cir/simulation_steps.bend as S
import ../../Cir/simulation_numbers.bend as Z
import ../../need_big.bend as N
import ../../Machine/shared.bend as K
import ./proof.bend as P
import ./dispatch.bend as D
import ./check.bend as C
import ./output_proof.bend as Out
import ./words.bend as Words

# Charge exactly the path where all words match. A mismatch cannot
# cost more, even when execution does not have enough fuel to reach it.
def tests_cost(tests: List<&2, C.Check>) -> Nat:
  match tests:
    case Nil{}: 0n
    case Con{C.Check{_, mask, _}, more}:
      Nat.add(P.ticks(U32.is_eq(mask, 4294967295)), tests_cost(more))

def cost(tests: List<&2, C.Check>) -> Nat:
  5n+tests_cost(tests)

def plan(r: Maybe<List<&2, C.Check>>) -> Nat:
  match r:
    case None{}: 0n
    case Some{ts}: cost(ts)

def bound(p: List<&2, Word(8n)>) -> Nat:
  plan(Words.plan(p))

def bounded(+limit: Nat, -property: Nat -> Data) -> Data:
  S.EX(j => S.P2(N.Le(j, limit), property(j)))

def outcome(+tests: List<&2, C.Check>, +m: W.Wasm.Bytes, +a: U32, +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>,
  +start: S.MStep, +pass: S.MStep, +fail: S.MStep) -> Data:
  bounded(tests_cost(tests), j => S.OR(
    S.P2(P.mismatch(tests, m, a), {S.msteps(j, ts, fs, start) == fail : S.MStep}),
    S.P2(P.matches(tests, m, a), {S.msteps(j, ts, fs, start) == pass : S.MStep})))

def extend(+at: U32, +mask: U32, +value: U32, +more: List<&2, C.Check>, +m: W.Wasm.Bytes, +a: U32,
  +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>, +start: S.MStep, +next: S.MStep, +pass: S.MStep, +fail: S.MStep,
  +count: Nat, eq: {count == P.ticks(U32.is_eq(mask, 4294967295)) : Nat}, same: {P.word(m, a, at, mask) == value : U32},
  step: {S.msteps(count, ts, fs, start) == next : S.MStep},
  rest: outcome(more, m, a, ts, fs, next, pass, fail)) ->
  outcome(C.Check{at, mask, value} <> more, m, a, ts, fs, start, pass, fail):
  (+j, (le, choice)) = rest
  match choice:
    case Inl{pair}:
      (bad, done) = pair
      (Nat.add(count, j), (N.add_mono(count, P.ticks(U32.is_eq(mask, 4294967295)), j, tests_cost(more), N.le_rw_r(count, count, P.ticks(U32.is_eq(mask, 4294967295)), eq, N.le_refl(count)), le), Inl{(Inr{(same, bad)}, S.steps.then(count, j, ts, fs, start, next, fail, step, done))}))
    case Inr{pair}:
      (good, done) = pair
      (Nat.add(count, j), (N.add_mono(count, P.ticks(U32.is_eq(mask, 4294967295)), j, tests_cost(more), N.le_rw_r(count, count, P.ticks(U32.is_eq(mask, 4294967295)), eq, N.le_refl(count)), le), Inr{((same, good), S.steps.then(count, j, ts, fs, start, next, pass, step, done))}))

def sequence(+tests: List<&2, C.Check>, +hit: List<&2, W.Wasm.Instr>, +rest: List<&2, W.Wasm.Instr>, +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>,
  +ls: List<&2, W.Wasm.Label>, +r: Nat, +stk: List<&2, U32>,
  +a: U32, +n: U32, +locals: List<&2, U32>, +cs: List<&2, W.Wasm.Frame>,
  +pg: U32, +lim: U32, +gs: List<&2, Bool>, +m: W.Wasm.Bytes, fits: P.bounds(tests, pg, a)) ->
  outcome(tests, m, a, ts, fs, P.inside(C.body(tests, hit), rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m), P.inside(hit, rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m), P.cfg(rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m)):
  match tests:
    case Nil{}: (0n, (Unit{}, Inr{(Unit{}, {==})}))
    case Con{C.Check{+at, +mask, +value}, +more}:
      (+ok, later) = fits
      +tail = C.body(more, hit)
      +begin = P.inside(C.guard(at, mask, value, tail), rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m)
      +next = P.inside(tail, rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m)
      +pass = P.inside(hit, rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m)
      +fail = P.cfg(rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m)
      +x = P.word(m, a, at, mask)
      +count = P.ticks(U32.is_eq(mask, 4294967295))
      K.bool.case(U32.is_ne(x, value), outcome(C.Check{at, mask, value} <> more, m, a, ts, fs, begin, pass, fail),
        ne => (count, (N.le_add_r(count, tests_cost(more)), Inl{(Inl{ne}, P.one(at, mask, value, tail, rest, ts, fs, ls, r, stk, a, n, locals, cs, pg, lim, gs, m, ok, True{}, ne))})),
        yes => extend(at, mask, value, more, m, a, ts, fs, begin, next, pass, fail, count, {==}, P.equal(x, value, yes),
          P.one(at, mask, value, tail, rest, ts, fs, ls, r, stk, a, n, locals, cs, pg, lim, gs, m, ok, False{}, yes),
          sequence(more, hit, rest, ts, fs, ls, r, stk, a, n, locals, cs, pg, lim, gs, m, later)))

def inspected(+len: U32, +tests: List<&2, C.Check>, +m: W.Wasm.Bytes, +a: U32, +n: U32,
  +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>, +start: S.MStep, +pass: S.MStep, +fail: S.MStep) -> Data:
  bounded(cost(tests), j => S.OR(
    S.P2(S.OR({U32.is_ne(n, len) == True{} : Bool}, S.P2({n == len : U32}, P.mismatch(tests, m, a))),
      {S.msteps(j, ts, fs, start) == fail : S.MStep}),
    S.P2(S.P2({n == len : U32}, P.matches(tests, m, a)), {S.msteps(j, ts, fs, start) == pass : S.MStep})))

def combine(+len: U32, +tests: List<&2, C.Check>, +m: W.Wasm.Bytes, +a: U32, +n: U32,
  +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>, +start: S.MStep, +next: S.MStep, +pass: S.MStep, +fail: S.MStep, same: {n == len : U32},
  step: {S.msteps(5n, ts, fs, start) == next : S.MStep}, tested: outcome(tests, m, a, ts, fs, next, pass, fail)) ->
  inspected(len, tests, m, a, n, ts, fs, start, pass, fail):
  (+j, (le, choice)) = tested
  match choice:
    case Inl{pair}:
      (bad, done) = pair
      (5n+j, (le, Inl{(Inr{(same, bad)}, S.steps.then(5n, j, ts, fs, start, next, fail, step, done))}))
    case Inr{pair}:
      (good, done) = pair
      (5n+j, (le, Inr{((same, good), S.steps.then(5n, j, ts, fs, start, next, pass, step, done))}))

def inspect(+len: U32, +tests: List<&2, C.Check>, +hit: List<&2, W.Wasm.Instr>, +rest: List<&2, W.Wasm.Instr>, +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>,
  +ls: List<&2, W.Wasm.Label>, +r: Nat, +stk: List<&2, U32>,
  +a: U32, +n: U32, +locals: List<&2, U32>, +cs: List<&2, W.Wasm.Frame>,
  +pg: U32, +lim: U32, +gs: List<&2, Bool>, +m: W.Wasm.Bytes, h: P.safe(len, tests, pg, a, n)) ->
  inspected(len, tests, m, a, n, ts, fs,
    P.cfg(C.code(len, tests, hit, rest), ls, r, stk, a, n, locals, cs, pg, lim, gs, m), P.inside(hit, rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m), P.cfg(rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m)):
  match h:
    case Inl{+wrong}:
      (5n, (N.le_zero(tests_cost(tests)), Inl{(Inl{wrong}, P.split(len, tests, hit, rest, ts, fs, ls, r, stk, a, n, locals, cs, pg, lim, gs, m, True{}, wrong))}))
    case Inr{fit}:
      +start = P.cfg(C.code(len, tests, hit, rest), ls, r, stk, a, n, locals, cs, pg, lim, gs, m)
      +next = P.inside(C.body(tests, hit), rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m)
      +pass = P.inside(hit, rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m)
      +fail = P.cfg(rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m)
      K.bool.case(U32.is_ne(n, len), inspected(len, tests, m, a, n, ts, fs, start, pass, fail),
        wrong => (5n, (N.le_zero(tests_cost(tests)), Inl{(Inl{wrong}, P.split(len, tests, hit, rest, ts, fs, ls, r, stk, a, n, locals, cs, pg, lim, gs, m, True{}, wrong))})),
        same => combine(len, tests, m, a, n, ts, fs, start, next, pass, fail, P.equal(n, len, same),
          P.split(len, tests, hit, rest, ts, fs, ls, r, stk, a, n, locals, cs, pg, lim, gs, m, False{}, same),
          sequence(tests, hit, rest, ts, fs, ls, r, stk, a, n, locals, cs, pg, lim, gs, m, fit)))

def result(+len: U32, +tests: List<&2, C.Check>, +m: W.Wasm.Bytes, +a: U32, +n: U32, +fuel: Nat,
  +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>, +stack: List<&2, W.Wasm.Frame>, +tail: List<&2, W.Wasm.Frame>, +mem: W.Wasm.Memory, +out: W.Wasm.Memory) -> Data:
  bounded(cost(tests), j => S.OR(
    S.P2(S.OR({U32.is_ne(n, len) == True{} : Bool}, S.P2({n == len : U32}, P.mismatch(tests, m, a))),
      {W.Wasm.call.go(fuel, ts, fs, stack, mem) ==
        D.spend(j, W.Wasm.call.go(Nat.sub(fuel, j), ts, fs, tail, mem)) : W.Wasm.Call}),
    S.P2(S.P2({n == len : U32}, P.matches(tests, m, a)), D.success(fuel, j, W.Wasm.call.go(fuel, ts, fs, stack, mem), out))))

def dispatch(+len: U32, +tests: List<&2, C.Check>, +suffix: List<&2, W.Wasm.Instr>, +rest: List<&2, W.Wasm.Instr>, +fuel: Nat, +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>,
  +a: U32, +n: U32, +locals: List<&2, U32>, +pg: U32, +lim: U32, +gs: List<&2, Bool>, +m: W.Wasm.Bytes,
  +w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +h: D.safe(len, tests, pg, a, n, w),
  +stack: List<&2, W.Wasm.Frame>,
  tested: inspected(len, tests, m, a, n, ts, fs, S.MStep.next{stack, W.Wasm.Memory{pg, lim, gs, m}},
    P.inside(D.hit(suffix), rest, [], 1n, [], a, n, locals, [], pg, lim, gs, m),
    S.MStep.next{D.frames(rest, a, n, locals), W.Wasm.Memory{pg, lim, gs, m}})) ->
  result(len, tests, m, a, n, fuel, ts, fs, stack, D.frames(rest, a, n, locals), W.Wasm.Memory{pg, lim, gs, m}, Out.result(a, pg, lim, gs, m)):
  (+j, (le, branch)) = tested
  match branch:
    case Inl{p}:
      (miss, steps) = p
      (j, (le, Inl{(miss, D.resume(j, fuel, ts, fs, stack, W.Wasm.Memory{pg, lim, gs, m}, D.frames(rest, a, n, locals), W.Wasm.Memory{pg, lim, gs, m}, steps))}))
    case Inr{p}:
      ((+eq, words), steps) = p
      (j, (le, Inr{((eq, words), D.emit(fuel, j, ts, fs, stack, suffix, rest, a, n, locals, pg, lim, gs, m,
        w, hw, D.writable(len, tests, pg, a, n, w, h, eq), steps))}))

def run(+len: U32, +tests: List<&2, C.Check>, +suffix: List<&2, W.Wasm.Instr>, +rest: List<&2, W.Wasm.Instr>, +fuel: Nat, +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>,
  +a: U32, +n: U32, +locals: List<&2, U32>, +pg: U32, +lim: U32, +gs: List<&2, Bool>, +m: W.Wasm.Bytes,
  +w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +h: D.safe(len, tests, pg, a, n, w)) ->
  result(len, tests, m, a, n, fuel, ts, fs, D.enter(len, tests, suffix, rest, a, n, locals),
    D.frames(rest, a, n, locals), W.Wasm.Memory{pg, lim, gs, m}, Out.result(a, pg, lim, gs, m)):
  dispatch(len, tests, suffix, rest, fuel, ts, fs, a, n, locals, pg, lim, gs, m, w, hw, h,
    D.enter(len, tests, suffix, rest, a, n, locals), inspect(len, tests, D.hit(suffix), rest, ts, fs, [], 1n, [], a, n, locals,
      [], pg, lim, gs, m, D.readable(len, tests, pg, a, n, w, h)))

# The preceding non-costed simulation statements are projections of
# these results. Dropping the bound does not require running again.
def forget(+limit: Nat, -property: Nat -> Data, h: bounded(limit, property)) -> S.EX(property):
  (j, (_, p)) = h
  (j, p)

def lift(+p: List<&2, Word(8n)>, +ts: List<&2, C.Check>,
  made: {Words.plan(p) == Some{ts} : Maybe<List<&2, C.Check>>}, +j: Nat,
  le: N.Le(j, cost(ts))) -> N.Le(j, bound(p)):
  %Equal.sym(Maybe<List<&2, C.Check>>, Words.plan(p), Some{ts}, made) :
    N.Le(j, plan(_))
  le

def legacy(+len: U32, +tests: List<&2, C.Check>, +m: W.Wasm.Bytes, +a: U32, +n: U32, +fuel: Nat,
  +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>, +stack: List<&2, W.Wasm.Frame>, +tail: List<&2, W.Wasm.Frame>, +mem: W.Wasm.Memory, +out: W.Wasm.Memory,
  h: result(len, tests, m, a, n, fuel, ts, fs, stack, tail, mem, out)) ->
  D.result(len, tests, m, a, n, fuel, ts, fs, stack, tail, mem, out):
  (j, (_, branch)) = h
  (j, branch)
