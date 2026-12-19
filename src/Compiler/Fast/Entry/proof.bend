import Base
import ../../Cir/module_valid.bend as V
import ../../Machine/header/impl.bend as H
import ../../../Wasm/impl.bend as W
import ../../need_big.bend as J
import ../../Machine/shared.bend as K
import ../../Cir/simulation_memory_bytes.bend as Y
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_steps.bend as S
import ../../Cir/simulation_start_memory.bend as B
import ../Packed/impl.bend as P
import ../Packed/spec.bend as A
import ../Packed/proof.bend as AP
import ./check.bend as C

def word(m: W.Wasm.Bytes, a: U32, at: U32, mask: U32) -> U32:
  U32.and(P.load(m, U32.add(a, at)), mask)

def matches(tests: List<&2, C.Check>, +m: W.Wasm.Bytes, +a: U32) -> Data:
  match tests:
    case Nil{}: Unit
    case Con{C.Check{at, mask, value}, more}:
      S.P2({word(m, a, at, mask) == value : U32}, matches(more, m, a))

def bounds(tests: List<&2, C.Check>, +pg: U32, +a: U32) -> Data:
  match tests:
    case Nil{}: Unit
    case Con{C.Check{at, _, _}, more}:
      S.P2({W.Wasm.inside(pg, a, at, 4) == True{} : Bool}, bounds(more, pg, a))

def safe(len: U32, +tests: List<&2, C.Check>, pg: U32, a: U32, n: U32) -> Data:
  Either<&2, &2, {U32.is_ne(n, len) == True{} : Bool}, bounds(tests, pg, a)>

def all(+x: U32) -> {U32.and(x, 4294967295) == x : U32}:
  H.mask.and_all(x)

def mismatch(tests: List<&2, C.Check>, +m: W.Wasm.Bytes, +a: U32) -> Data:
  match tests:
    case Nil{}: Empty
    case Con{C.Check{+at, +mask, +value}, more}:
      S.OR({U32.is_ne(word(m, a, at, mask), value) == True{} : Bool},
        S.P2({word(m, a, at, mask) == value : U32}, mismatch(more, m, a)))

def height(+stk: List<&2, U32>) -> Nat:
  Nat.sub(List.length(&2, U32, stk), 0n)

def labels(rest: List<&2, W.Wasm.Instr>, ls: List<&2, W.Wasm.Label>, stk: List<&2, U32>) -> List<&2, W.Wasm.Label>:
  W.Wasm.Label{0n, None{}, rest, height(stk)} <> ls

def cfg(xs: List<&2, W.Wasm.Instr>, +ls: List<&2, W.Wasm.Label>, +r: Nat, +stk: List<&2, U32>,
  +a: U32, +n: U32, +locals: List<&2, U32>, +cs: List<&2, W.Wasm.Frame>,
  +pg: U32, +lim: U32, +gs: List<&2, Bool>, +m: W.Wasm.Bytes) -> S.MStep:
  Q.Cfg(xs, ls, r, stk, a <> n <> locals, cs, W.Wasm.Memory{pg, lim, gs, m})

def inside(xs: List<&2, W.Wasm.Instr>, rest: List<&2, W.Wasm.Instr>, +ls: List<&2, W.Wasm.Label>, +r: Nat, +stk: List<&2, U32>,
  +a: U32, +n: U32, +locals: List<&2, U32>, +cs: List<&2, W.Wasm.Frame>,
  +pg: U32, +lim: U32, +gs: List<&2, Bool>, +m: W.Wasm.Bytes) -> S.MStep:
  Q.Cfg(xs, labels(rest, ls, stk), r, stk, a <> n <> locals, cs, W.Wasm.Memory{pg, lim, gs, m})

def resume(ne: Bool, +tail: List<&2, W.Wasm.Instr>, +rest: List<&2, W.Wasm.Instr>, +ls: List<&2, W.Wasm.Label>, +r: Nat, +stk: List<&2, U32>,
  +a: U32, +n: U32, +locals: List<&2, U32>, +cs: List<&2, W.Wasm.Frame>,
  +pg: U32, +lim: U32, +gs: List<&2, Bool>, +m: W.Wasm.Bytes) -> S.MStep:
  match ne:
    case True{}: cfg(rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m)
    case False{}: inside(tail, rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m)

def sub_zero(+n: Nat) -> {Nat.sub(n, 0n) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def first(+stk: List<&2, U32>) ->
  {List.take(&2, U32, stk, 0n) == Nil{} : List<&2, U32>}:
  match stk:
    case Nil{}: {==}
    case Con{_, _}: {==}

def kept(+stk: List<&2, U32>) ->
  {List.append(&2, U32, List.take(&2, U32, stk, 0n),
    List.drop(&2, U32, stk, Nat.sub(List.length(&2, U32, stk), height(stk)))) == stk : List<&2, U32>}:
  +h = List.length(&2, U32, stk)
  %Equal.sym(List<&2, U32>, List.take(&2, U32, stk, 0n), Nil{}, first(stk)) :
    {List.append(&2, U32, _, List.drop(&2, U32, stk, Nat.sub(h, height(stk)))) == stk : List<&2, U32>}
  %Equal.sym(Nat, height(stk), h, sub_zero(h)) :
    {List.drop(&2, U32, stk, Nat.sub(h, _)) == stk : List<&2, U32>}
  %Equal.sym(Nat, Nat.sub(h, h), 0n, B.sub.self(h)) :
    {List.drop(&2, U32, stk, _) == stk : List<&2, U32>}
  V.drop.zero(U32, stk)

def branch(+ne: Bool, +tail: List<&2, W.Wasm.Instr>, +rest: List<&2, W.Wasm.Instr>, +ls: List<&2, W.Wasm.Label>, +r: Nat, +stk: List<&2, U32>,
  +a: U32, +n: U32, +locals: List<&2, U32>, +cs: List<&2, W.Wasm.Frame>,
  +pg: U32, +lim: U32, +gs: List<&2, Bool>, +m: W.Wasm.Bytes) ->
  {S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(ne)), 0, tail, labels(rest, ls, stk), r, stk,
    a <> n <> locals, W.Wasm.Memory{pg, lim, gs, m}), cs) == resume(ne, tail, rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m) : S.MStep}:
  match ne:
    case True{}:
      +cut = Nat.sub(List.length(&2, U32, stk), height(stk))
      Equal.cong(List<&2, U32>, S.MStep, xs => Q.Cfg(rest, ls, r, xs, a <> n <> locals, cs, W.Wasm.Memory{pg, lim, gs, m}),
        List.append(&2, U32, List.take(&2, U32, stk, 0n), List.drop(&2, U32, stk, cut)), stk, kept(stk))
    case False{}: {==}

def prefix(+len: U32, +tests: List<&2, C.Check>, +hit: List<&2, W.Wasm.Instr>, +rest: List<&2, W.Wasm.Instr>, +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>,
  +ls: List<&2, W.Wasm.Label>, +r: Nat, +stk: List<&2, U32>,
  +a: U32, +n: U32, +locals: List<&2, U32>, +cs: List<&2, W.Wasm.Frame>,
  +pg: U32, +lim: U32, +gs: List<&2, Bool>, +m: W.Wasm.Bytes) ->
  {S.msteps(5n, ts, fs, cfg(C.code(len, tests, hit, rest), ls, r, stk, a, n, locals, cs, pg, lim, gs, m)) ==
    resume(U32.is_ne(n, len), C.body(tests, hit), rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m) : S.MStep}:
  branch(U32.is_ne(n, len), C.body(tests, hit), rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m)


def ticks(full: Bool) -> Nat:
  match full:
    case True{}: 5n
    case False{}: 7n

def test(+full: Bool, +at: U32, +mask: U32, +value: U32, +tail: List<&2, W.Wasm.Instr>, +rest: List<&2, W.Wasm.Instr>, +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>,
  +ls: List<&2, W.Wasm.Label>, +r: Nat, +stk: List<&2, U32>,
  +a: U32, +n: U32, +locals: List<&2, U32>, +cs: List<&2, W.Wasm.Frame>,
  +pg: U32, +lim: U32, +gs: List<&2, Bool>, +m: W.Wasm.Bytes, eq: {U32.is_eq(mask, 4294967295) == full : Bool},
  +fit: {W.Wasm.inside(pg, a, at, 4) == True{} : Bool}) ->
  {S.msteps(ticks(full), ts, fs,
     inside(W.Wasm.Instr.local_get{0} <> W.Wasm.Instr.load{at} <> C.masked(full, mask, C.compare(value, tail)),
       rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m)) ==
     resume(U32.is_ne(word(m, a, at, mask), value), tail, rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m) : S.MStep}:
  match full:
    case True{}:
      +l = labels(rest, ls, stk)
      +after = C.compare(value, tail)
      +x = P.load(m, U32.add(a, at))
      +v : W.Wasm.Memory = W.Wasm.Memory{pg, lim, gs, m}
      +loc : List<&2, U32> = a <> n <> locals
      %Equal.sym(S.MStep,
        S.msteps(1n, ts, fs, Q.Cfg(P.read_code(at, after), l, r, a <> stk, loc, cs, v)),
        Q.Cfg(after, l, r, x <> stk, loc, cs, v),
        A.native_read(ts, fs, at, a, after, l, r, stk, loc, cs, pg, lim, gs, m, fit)) :
        {S.msteps(3n, ts, fs, _) == resume(U32.is_ne(U32.and(x, mask), value), tail, rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m) : S.MStep}
      +same = Equal.trans(U32, U32.and(x, mask), U32.and(x, 4294967295), x,
        Equal.cong(U32, U32, y => U32.and(x, y), mask, 4294967295, Y.U32.eq(mask, 4294967295, eq)), all(x))
      %Equal.sym(U32, U32.and(x, mask), x, same) :
        {S.msteps(3n, ts, fs, Q.Cfg(after, l, r, x <> stk, loc, cs, v)) ==
         resume(U32.is_ne(_, value), tail, rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m) : S.MStep}
      branch(U32.is_ne(x, value), tail, rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m)
    case False{}:
      +l = labels(rest, ls, stk)
      +after = C.masked(False{}, mask, C.compare(value, tail))
      +x = P.load(m, U32.add(a, at))
      +v : W.Wasm.Memory = W.Wasm.Memory{pg, lim, gs, m}
      +loc : List<&2, U32> = a <> n <> locals
      %Equal.sym(S.MStep,
        S.msteps(1n, ts, fs, Q.Cfg(P.read_code(at, after), l, r, a <> stk, loc, cs, v)),
        Q.Cfg(after, l, r, x <> stk, loc, cs, v),
        A.native_read(ts, fs, at, a, after, l, r, stk, loc, cs, pg, lim, gs, m, fit)) :
        {S.msteps(5n, ts, fs, _) == resume(U32.is_ne(U32.and(x, mask), value), tail, rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m) : S.MStep}
      branch(U32.is_ne(U32.and(x, mask), value), tail, rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m)

def one(+at: U32, +mask: U32, +value: U32, +tail: List<&2, W.Wasm.Instr>, +rest: List<&2, W.Wasm.Instr>, +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>,
  +ls: List<&2, W.Wasm.Label>, +r: Nat, +stk: List<&2, U32>,
  +a: U32, +n: U32, +locals: List<&2, U32>, +cs: List<&2, W.Wasm.Frame>,
  +pg: U32, +lim: U32, +gs: List<&2, Bool>, +m: W.Wasm.Bytes, +fit: {W.Wasm.inside(pg, a, at, 4) == True{} : Bool},
  +ne: Bool, h: {U32.is_ne(word(m, a, at, mask), value) == ne : Bool}) ->
  {S.msteps(ticks(U32.is_eq(mask, 4294967295)), ts, fs, inside(C.guard(at, mask, value, tail), rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m)) ==
    resume(ne, tail, rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m) : S.MStep}:
  +full = U32.is_eq(mask, 4294967295)
  %h : {S.msteps(ticks(full), ts, fs, inside(C.guard(at, mask, value, tail), rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m)) ==
    resume(_, tail, rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m) : S.MStep}
  test(full, at, mask, value, tail, rest, ts, fs, ls, r, stk, a, n, locals, cs, pg, lim, gs, m, {==}, fit)

def equal(+x: U32, +y: U32, h: {U32.is_ne(x, y) == False{} : Bool}) -> {x == y : U32}:
  +t = U32.is_eq(x, y)
  Y.U32.eq(x, y, K.bool.case(t, {t == True{} : Bool}, e => e,
    e => Empty.absurd({t == True{} : Bool}, J.true_ne_false((%e : {Bool.not(_) == False{} : Bool}; h)))))


def outcome(+tests: List<&2, C.Check>, +m: W.Wasm.Bytes, +a: U32, +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>,
  +start: S.MStep, +pass: S.MStep, +fail: S.MStep) -> Data:
  S.EX(j => S.OR(
    S.P2(mismatch(tests, m, a), {S.msteps(j, ts, fs, start) == fail : S.MStep}),
    S.P2(matches(tests, m, a), {S.msteps(j, ts, fs, start) == pass : S.MStep})))

def extend(+at: U32, +mask: U32, +value: U32, +more: List<&2, C.Check>, +m: W.Wasm.Bytes, +a: U32,
  +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>, +start: S.MStep, +next: S.MStep, +pass: S.MStep, +fail: S.MStep,
  +count: Nat, same: {word(m, a, at, mask) == value : U32},
  step: {S.msteps(count, ts, fs, start) == next : S.MStep},
  rest: outcome(more, m, a, ts, fs, next, pass, fail)) ->
  outcome(C.Check{at, mask, value} <> more, m, a, ts, fs, start, pass, fail):
  (+j, choice) = rest
  match choice:
    case Inl{pair}:
      (bad, done) = pair
      (Nat.add(count, j), Inl{(Inr{(same, bad)}, S.steps.then(count, j, ts, fs, start, next, fail, step, done))})
    case Inr{pair}:
      (good, done) = pair
      (Nat.add(count, j), Inr{((same, good), S.steps.then(count, j, ts, fs, start, next, pass, step, done))})

def sequence(+tests: List<&2, C.Check>, +hit: List<&2, W.Wasm.Instr>, +rest: List<&2, W.Wasm.Instr>, +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>,
  +ls: List<&2, W.Wasm.Label>, +r: Nat, +stk: List<&2, U32>,
  +a: U32, +n: U32, +locals: List<&2, U32>, +cs: List<&2, W.Wasm.Frame>,
  +pg: U32, +lim: U32, +gs: List<&2, Bool>, +m: W.Wasm.Bytes, fits: bounds(tests, pg, a)) ->
  outcome(tests, m, a, ts, fs, inside(C.body(tests, hit), rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m), inside(hit, rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m), cfg(rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m)):
  match tests:
    case Nil{}: (0n, Inr{(Unit{}, {==})})
    case Con{C.Check{+at, +mask, +value}, +more}:
      (+ok, later) = fits
      +tail = C.body(more, hit)
      +begin = inside(C.guard(at, mask, value, tail), rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m)
      +next = inside(tail, rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m)
      +pass = inside(hit, rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m)
      +fail = cfg(rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m)
      +x = word(m, a, at, mask)
      +count = ticks(U32.is_eq(mask, 4294967295))
      K.bool.case(U32.is_ne(x, value), outcome(C.Check{at, mask, value} <> more, m, a, ts, fs, begin, pass, fail),
        ne => (count, Inl{(Inl{ne}, one(at, mask, value, tail, rest, ts, fs, ls, r, stk, a, n, locals, cs, pg, lim, gs, m, ok, True{}, ne))}),
        yes => extend(at, mask, value, more, m, a, ts, fs, begin, next, pass, fail, count, equal(x, value, yes),
          one(at, mask, value, tail, rest, ts, fs, ls, r, stk, a, n, locals, cs, pg, lim, gs, m, ok, False{}, yes),
          sequence(more, hit, rest, ts, fs, ls, r, stk, a, n, locals, cs, pg, lim, gs, m, later)))

def result(+len: U32, +tests: List<&2, C.Check>, +m: W.Wasm.Bytes, +a: U32, +n: U32,
  +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>, +start: S.MStep, +pass: S.MStep, +fail: S.MStep) -> Data:
  S.EX(j => S.OR(
    S.P2(S.OR({U32.is_ne(n, len) == True{} : Bool}, S.P2({n == len : U32}, mismatch(tests, m, a))),
      {S.msteps(j, ts, fs, start) == fail : S.MStep}),
    S.P2(S.P2({n == len : U32}, matches(tests, m, a)), {S.msteps(j, ts, fs, start) == pass : S.MStep})))

def combine(+len: U32, +tests: List<&2, C.Check>, +m: W.Wasm.Bytes, +a: U32, +n: U32,
  +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>, +start: S.MStep, +next: S.MStep, +pass: S.MStep, +fail: S.MStep, same: {n == len : U32},
  step: {S.msteps(5n, ts, fs, start) == next : S.MStep}, tested: outcome(tests, m, a, ts, fs, next, pass, fail)) ->
  result(len, tests, m, a, n, ts, fs, start, pass, fail):
  (+j, choice) = tested
  match choice:
    case Inl{pair}:
      (bad, done) = pair
      (5n+j, Inl{(Inr{(same, bad)}, S.steps.then(5n, j, ts, fs, start, next, fail, step, done))})
    case Inr{pair}:
      (good, done) = pair
      (5n+j, Inr{((same, good), S.steps.then(5n, j, ts, fs, start, next, pass, step, done))})

def split(+len: U32, +tests: List<&2, C.Check>, +hit: List<&2, W.Wasm.Instr>, +rest: List<&2, W.Wasm.Instr>, +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>,
  +ls: List<&2, W.Wasm.Label>, +r: Nat, +stk: List<&2, U32>,
  +a: U32, +n: U32, +locals: List<&2, U32>, +cs: List<&2, W.Wasm.Frame>,
  +pg: U32, +lim: U32, +gs: List<&2, Bool>, +m: W.Wasm.Bytes, +ne: Bool, e: {U32.is_ne(n, len) == ne : Bool}) ->
  {S.msteps(5n, ts, fs, cfg(C.code(len, tests, hit, rest), ls, r, stk, a, n, locals, cs, pg, lim, gs, m)) ==
    resume(ne, C.body(tests, hit), rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m) : S.MStep}:
  %e : {S.msteps(5n, ts, fs, cfg(C.code(len, tests, hit, rest), ls, r, stk, a, n, locals, cs, pg, lim, gs, m)) ==
    resume(_, C.body(tests, hit), rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m) : S.MStep}
  prefix(len, tests, hit, rest, ts, fs, ls, r, stk, a, n, locals, cs, pg, lim, gs, m)

# The miss resumes the exact original frame, including arbitrary stack
# height and suspended callers. A hit has the new empty label above ls.
def run(+len: U32, +tests: List<&2, C.Check>, +hit: List<&2, W.Wasm.Instr>, +rest: List<&2, W.Wasm.Instr>, +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>,
  +ls: List<&2, W.Wasm.Label>, +r: Nat, +stk: List<&2, U32>,
  +a: U32, +n: U32, +locals: List<&2, U32>, +cs: List<&2, W.Wasm.Frame>,
  +pg: U32, +lim: U32, +gs: List<&2, Bool>, +m: W.Wasm.Bytes, h: safe(len, tests, pg, a, n)) ->
  result(len, tests, m, a, n, ts, fs,
    cfg(C.code(len, tests, hit, rest), ls, r, stk, a, n, locals, cs, pg, lim, gs, m), inside(hit, rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m), cfg(rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m)):
  match h:
    case Inl{+wrong}:
      (5n, Inl{(Inl{wrong}, split(len, tests, hit, rest, ts, fs, ls, r, stk, a, n, locals, cs, pg, lim, gs, m, True{}, wrong))})
    case Inr{fit}:
      +start = cfg(C.code(len, tests, hit, rest), ls, r, stk, a, n, locals, cs, pg, lim, gs, m)
      +next = inside(C.body(tests, hit), rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m)
      +pass = inside(hit, rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m)
      +fail = cfg(rest, ls, r, stk, a, n, locals, cs, pg, lim, gs, m)
      K.bool.case(U32.is_ne(n, len), result(len, tests, m, a, n, ts, fs, start, pass, fail),
        wrong => (5n, Inl{(Inl{wrong}, split(len, tests, hit, rest, ts, fs, ls, r, stk, a, n, locals, cs, pg, lim, gs, m, True{}, wrong))}),
        same => combine(len, tests, m, a, n, ts, fs, start, next, pass, fail, equal(n, len, same),
          split(len, tests, hit, rest, ts, fs, ls, r, stk, a, n, locals, cs, pg, lim, gs, m, False{}, same),
          sequence(tests, hit, rest, ts, fs, ls, r, stk, a, n, locals, cs, pg, lim, gs, m, fit)))

