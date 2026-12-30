# The values of an offer are enough
# =================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/bools.bend as Bo
import ../../shared/target.bend as T
import ../../../Compiler/Flow/impl.bend as Fl
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Native/calls.bend as Nc
import ../../../Compiler/Native/proofs/alike.bend as A
import ../../../Compiler/Native/proofs/terms.bend as Te
import ../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../Compiler/Native/proofs/reach.bend as Re
import ../../../Compiler/Native/proofs/calls.bend as Cp
import ../../../Compiler/Native/proofs/cover.bend as Co
import ../../../Compiler/Native/proofs/steps.bend as St
import ../partner.bend as Pa

# The places of a program
# -----------------------

def MP() -> Data:
  Maybe<&2, Pa.Place>

# the value that the frame waits for is a hole, and each hole is a value of the frame
def Ok(p: Pa.Place) -> Data:
  match p:
    case Pa.Place{Fl.Frame{_, +vs}, +hs}:
      K.P2(A.T(Nc.Holes.has(hs, 0n)), A.T(St.Range(hs, Fl.Val.length(vs))))

def pushed.ok(m: A.MV(), +f: Nt.Fn, +p: Pa.Place, h: {Maybe.bind(&2, Fl.Val, Pa.Place, m, vs => Some{Pa.Place{Fl.Frame{f, vs}, [0n]}}) == Some{p} : MP()}) -> Ok(p):
  match m:
    case Some{+vs}:
      %K.some.inj(Pa.Place, Pa.Place{Fl.Frame{f, vs}, [0n]}, p, h) : Ok(_)
      ({==}, K.and.i(Nat.is_le(0n, Fl.Val.length(vs)), True{}, K.le.of_zero(Fl.Val.length(vs)), {==}))
    case None{}:
      K.none.some(Pa.Place, Ok(p), p, h)

def step.ok(s: Fl.Step, +p: Pa.Place, h: {Pa.Step.fork(s) == Some{p} : MP()}) -> Ok(p):
  match s:
    case Fl.Step.next{Fl.State{Fl.Code.push{+f, +as, _}, +e, _}}:
      pushed.ok(Fl.Atom.vals(e, as), f, p, h)
    case Fl.Step.next{Fl.State{Fl.Code.op{_, _}, _, _}}:
      K.none.some(Pa.Place, Ok(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.open{_, _}, _, _}}:
      K.none.some(Pa.Place, Ok(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.split{_, _, _}, _, _}}:
      K.none.some(Pa.Place, Ok(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.unpair{_, _}, _, _}}:
      K.none.some(Pa.Place, Ok(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.pair{_, _, _}, _, _}}:
      K.none.some(Pa.Place, Ok(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.data{_, _}, _, _}}:
      K.none.some(Pa.Place, Ok(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.rfl{_, _}, _, _}}:
      K.none.some(Pa.Place, Ok(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.mat{_, _, _, _}, _, _}}:
      K.none.some(Pa.Place, Ok(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.norm{_, _}, _, _}}:
      K.none.some(Pa.Place, Ok(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.arm{_, _, _, _, _, _}, _, _}}:
      K.none.some(Pa.Place, Ok(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.more{_, _, _}, _, _}}:
      K.none.some(Pa.Place, Ok(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.num{_, _, _, _}, _, _}}:
      K.none.some(Pa.Place, Ok(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.test{_, _, _, _, _}, _, _}}:
      K.none.some(Pa.Place, Ok(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.len{_, _, _}, _, _}}:
      K.none.some(Pa.Place, Ok(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.at{_, _, _, _, _}, _, _}}:
      K.none.some(Pa.Place, Ok(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.put{_, _, _, _, _, _}, _, _}}:
      K.none.some(Pa.Place, Ok(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.ret{_}, _, _}}:
      K.none.some(Pa.Place, Ok(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.eval{_}, _, _}}:
      K.none.some(Pa.Place, Ok(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.app{_, _, _}, _, _}}:
      K.none.some(Pa.Place, Ok(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.apply{_, _, _}, _, _}}:
      K.none.some(Pa.Place, Ok(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.jump{_, _}, _, _}}:
      K.none.some(Pa.Place, Ok(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.min{_, _}, _, _}}:
      K.none.some(Pa.Place, Ok(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.stuck{}, _, _}}:
      K.none.some(Pa.Place, Ok(p), p, h)
    case Fl.Step.done{_}:
      K.none.some(Pa.Place, Ok(p), p, h)
    case Fl.Step.stuck{}:
      K.none.some(Pa.Place, Ok(p), p, h)
    case Fl.Step.wrong{}:
      K.none.some(Pa.Place, Ok(p), p, h)

# b is the call after k steps, and not before
def Exact(+k: Nat, +bs: List<&2, Fl.Block>, +s: Fl.Step, +hs: Nc.Holes(), +b: Nc.Beside) -> Data:
  K.P2(A.F(St.Found(k, bs, s, hs)), {Nc.Beside.find(1n+k, bs, s, hs) == Some{b} : Wa.MB()})

def first.out(a: Wa.MB(), b: Wa.MB(), +x: Nc.Beside, h: {Pa.Beside.first(a, b) == Some{x} : Wa.MB()}) -> K.P2(A.F(St.Is(a)), {b == Some{x} : Wa.MB()}):
  match a b:
    case None{} Some{_}:
      ({==}, h)
    case None{} None{}:
      ({==}, h)
    case Some{+y} Some{+z}:
      K.none.some(Nc.Beside, K.P2(A.F(True{}), {Some{z} == Some{x} : Wa.MB()}), x, h)
    case Some{+y} None{}:
      K.none.some(Nc.Beside, K.P2(A.F(True{}), {None{} == Some{x} : Wa.MB()}), x, h)

def Start(+bs: List<&2, Fl.Block>, +f: Fl.Frame, +x: Fl.Val) -> Fl.Step:
  Fl.Step.ret(bs, x, Con{f, Nil{}})

def beside.exact(+k: Nat, +bs: List<&2, Fl.Block>, +f: Fl.Frame, +hs: Nc.Holes(), +b: Nc.Beside, h: {Pa.Place.beside(k, bs, Pa.Place{f, hs}) == Some{b} : Wa.MB()}) -> Exact(k, bs, Start(bs, f, Fl.Val.opq{}), hs, b):
  first.out(Nc.Frame.beside(k, bs, hs, f, Fl.Val.opq{}), Nc.Frame.beside(1n+k, bs, hs, f, Fl.Val.opq{}), b, h)

def exact.at(+k: Nat, +bs: List<&2, Fl.Block>, +s: Fl.Step, +hs: Nc.Holes(), +b: Nc.Beside, h: Exact(k, bs, s, hs, b)) -> St.At(Fl.State.run(k, bs, s), b):
  (n, f) = h
  St.at(k, bs, s, hs, b, n, f)

def beside.fit(m: MP(), +k: Nat, +bs: List<&2, Fl.Block>, +b: Nc.Beside, h: {Maybe.bind(&2, Pa.Place, Nc.Beside, m, p => Pa.Place.beside(k, bs, p)) == Some{b} : Wa.MB()}) -> St.Fit(b):
  match m:
    case Some{Pa.Place{+f, +hs}}:
      St.at.fit(Fl.State.run(k, bs, Start(bs, f, Fl.Val.opq{})), b, exact.at(k, bs, Start(bs, f, Fl.Val.opq{}), hs, b, beside.exact(k, bs, f, hs, b, h)))
    case None{}:
      K.none.some(Nc.Beside, St.Fit(b), b, h)

def next.ok(m: Wa.MB(), +p: Pa.Place, fit: @+b: Nc.Beside -> {m == Some{b} : Wa.MB()} -> St.Fit(b), h: {Pa.Next.fork(m) == Some{p} : MP()}) -> Ok(p):
  match m:
    case Some{Nc.Beside{+c, +e, +hs, Fl.Frame{+g, +vs}, +gs, +js}}:
      %K.some.inj(Pa.Place, Pa.Place{Fl.Frame{g, vs}, gs}, p, h) : Ok(_)
      fit(Nc.Beside{c, e, hs, Fl.Frame{g, vs}, gs, js}, {==})
    case None{}:
      K.none.some(Pa.Place, Ok(p), p, h)

def child.ok(m: Wa.MB(), +bs: List<&2, Fl.Block>, +steps: Nat, +p: Pa.Place, h: {Pa.Child.fork(bs, steps, m) == Some{p} : MP()}) -> Ok(p):
  match m:
    case Some{+c}:
      step.ok(Fl.State.run(steps, bs, Nc.Beside.start(c, Nc.Beside.values(c), Nil{})), p, h)
    case None{}:
      K.none.some(Pa.Place, Ok(p), p, h)

def after.ok(t: Fs.Turn, -resume: Fl.Val -> MP(), +p: Pa.Place, g: @+v: Fl.Val -> {resume(v) == Some{p} : MP()} -> Ok(p), h: {Pa.Turn.after(t, resume) == Some{p} : MP()}) -> Ok(p):
  match t:
    case Fs.Turn.ask{_, +v}:
      g(v, h)
    case Fs.Turn.halt{_}:
      K.none.some(Pa.Place, Ok(p), p, h)
    case Fs.Turn.none{}:
      K.none.some(Pa.Place, Ok(p), p, h)
    case Fs.Turn.wrong{}:
      K.none.some(Pa.Place, Ok(p), p, h)
    case Fs.Turn.more{}:
      K.none.some(Pa.Place, Ok(p), p, h)

def turn.ok(+bs: List<&2, Fl.Block>, +fuel: Nat, turn: Nat, +steps: Nat, +k: Maybe<&2, Fl.Val>, +i: T.Bytes(), rs: List<&2, T.Bytes()>, +p: Pa.Place, h: {Pa.Turn.fork(bs, fuel, turn, steps, k, i, rs) == Some{p} : MP()}) -> Ok(p):
  match turn rs:
    case 0n Nil{}:
      step.ok(Fl.State.run(steps, bs, Fl.Step.next{Fs.Turn.start(k, i)}), p, h)
    case 0n Con{_, _}:
      step.ok(Fl.State.run(steps, bs, Fl.Step.next{Fs.Turn.start(k, i)}), p, h)
    case 1n+(+t) Con{+r, +rest}:
      after.ok(Fs.Flow.turn(fuel, bs, k, i), next => Pa.Turn.fork(bs, fuel, t, steps, Some{next}, r, rest), p, +v => g => turn.ok(bs, fuel, t, steps, Some{v}, r, rest, p, g), h)
    case 1n+_ Nil{}:
      K.none.some(Pa.Place, Ok(p), p, h)

def path.ok(+bs: List<&2, Fl.Block>, x: Pa.Path, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +p: Pa.Place, h: {Pa.Path.fork(bs, x, i, rs) == Some{p} : MP()}) -> Ok(p):
  match x:
    case Pa.Path.turn{+fuel, +turn, +steps}:
      turn.ok(bs, fuel, turn, steps, None{}, i, rs, p, h)
    case Pa.Path.child{+path, +k, +steps}:
      child.ok(Maybe.bind(&2, Pa.Place, Nc.Beside, Pa.Path.fork(bs, path, i, rs), q => Pa.Place.beside(k, bs, q)), bs, steps, p, h)
    case Pa.Path.next{+path, +k}:
      next.ok(Maybe.bind(&2, Pa.Place, Nc.Beside, Pa.Path.fork(bs, path, i, rs), q => Pa.Place.beside(k, bs, q)), p, +b => e => beside.fit(Pa.Path.fork(bs, path, i, rs), k, bs, b, e), h)

# Sets of holes
# -------------

def With(+xs: Nc.Holes(), +hs: Nc.Holes()) -> Nc.Holes():
  List.append(&2, Nat, xs, hs)

def under.self(c: Nc.Holes(), +a: Nc.Holes()) -> A.T(Co.Under(c, a, c)):
  match c:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      K.and.i(Bool.or(Nc.Holes.has(a, j), Nc.Holes.has(Con{j, rest}, j)), Co.Under(rest, a, Con{j, rest}), Bo.or.r(Nc.Holes.has(a, j), Nc.Holes.has(Con{j, rest}, j), Co.has.first(j, rest)),
        Co.under.wide2(rest, a, rest, j, under.self(rest, a)))

def under.right(xs: Nc.Holes(), +hs: Nc.Holes(), +a: Nc.Holes()) -> A.T(Co.Under(hs, a, With(xs, hs))):
  match xs:
    case Nil{}:
      under.self(hs, a)
    case Con{+x, +rest}:
      Co.under.wide2(hs, a, With(rest, hs), x, under.right(rest, hs, a))

def under.left(xs: Nc.Holes(), +hs: Nc.Holes(), +a: Nc.Holes()) -> A.T(Co.Under(xs, a, With(xs, hs))):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.and.i(Bool.or(Nc.Holes.has(a, x), Nc.Holes.has(Con{x, With(rest, hs)}, x)), Co.Under(rest, a, Con{x, With(rest, hs)}), Bo.or.r(Nc.Holes.has(a, x), Nc.Holes.has(Con{x, With(rest, hs)}, x), Co.has.first(x, With(rest, hs))),
        Co.under.wide2(rest, a, With(rest, hs), x, under.left(rest, hs, a)))

def has.right(xs: Nc.Holes(), +hs: Nc.Holes(), +i: Nat, h: A.T(Nc.Holes.has(hs, i))) -> A.T(Nc.Holes.has(With(xs, hs), i)):
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      Bo.or.r(Nat.is_eq(x, i), Nc.Holes.has(With(rest, hs), i), has.right(rest, hs, i, h))

# The holes of an offer
# ---------------------

def Holes(+k: Nat, +bs: List<&2, Fl.Block>, +f: Fl.Frame, +hs: Nc.Holes(), +vs: Fl.Val, +i: Nat) -> Nc.Holes():
  Pa.Offer.holes(k, bs, Pa.Place{f, hs}, vs, i)

def Needs(+k: Nat, +bs: List<&2, Fl.Block>, +f: Fl.Frame, +hs: Nc.Holes(), +i: Nat) -> Bool:
  Pa.Place.needs(k, bs, Pa.Place{f, hs}, i)

def not.needed(a: Bool, m: Wa.MB(), h: A.F(Bool.not(a) && Pa.Beside.is_none(m))) -> Either<A.T(a), A.T(St.Is(m))>:
  match a m:
    case True{} Some{_}:
      Inl{{==}}
    case True{} None{}:
      Inl{{==}}
    case False{} Some{_}:
      Inr{{==}}
    case False{} None{}:
      K.ft(Either<A.T(False{}), A.T(False{})>, h)

# one level more is a hole
def hole.more(+k: Nat, +bs: List<&2, Fl.Block>, +s: Fl.Step, +hs: Nc.Holes(), +n0: A.F(St.Found(k, bs, s, hs)), +i: Nat, +xs: Nc.Holes(), ih: A.T(St.Found(1n+k, bs, s, With(xs, hs))), w: Either<A.T(Nc.Holes.has(hs, i)), A.T(St.Found(1n+k, bs, s, Con{i, hs}))>) ->
  A.T(St.Found(1n+k, bs, s, Con{i, With(xs, hs)})):
  match w:
    case Inl{t}:
      St.fewer(1n+k, bs, s, With(xs, hs), Con{i, With(xs, hs)}, K.and.i(Bool.or(Nc.Holes.has(With(xs, hs), i), Nc.Holes.has(With(xs, hs), i)), Co.Under(With(xs, hs), With(xs, hs), With(xs, hs)),
        Bo.or.l(Nc.Holes.has(With(xs, hs), i), Nc.Holes.has(With(xs, hs), i), has.right(xs, hs, i, t)), under.self(With(xs, hs), With(xs, hs))), ih)
    case Inr{g}:
      St.cover(k, bs, s, Con{i, hs}, With(xs, hs), Con{i, With(xs, hs)},
        K.and.i(Bool.or(Nc.Holes.has(Con{i, hs}, i), Nc.Holes.has(With(xs, hs), i)), Co.Under(With(xs, hs), Con{i, hs}, With(xs, hs)), Bo.or.l(Nc.Holes.has(Con{i, hs}, i), Nc.Holes.has(With(xs, hs), i), Co.has.first(i, hs)),
          under.self(With(xs, hs), Con{i, hs})),
        St.more(k, bs, s, Con{i, hs}, hs, Co.under.wide2(hs, Con{i, hs}, hs, i, under.self(hs, Con{i, hs})), n0), g, St.more(k, bs, s, With(xs, hs), hs, under.right(xs, hs, With(xs, hs)), n0), ih)

def hole.add(b: Bool, +k: Nat, +bs: List<&2, Fl.Block>, +f: Fl.Frame, +hs: Nc.Holes(), +n0: A.F(St.Found(k, bs, Start(bs, f, Fl.Val.opq{}), hs)), +i: Nat, +xs: Nc.Holes(), e: {Needs(k, bs, f, hs, i) == b : Bool},
  ih: A.T(St.Found(1n+k, bs, Start(bs, f, Fl.Val.opq{}), With(xs, hs)))) -> A.T(St.Found(1n+k, bs, Start(bs, f, Fl.Val.opq{}), With(Nc.Holes.add(b, i, xs), hs))):
  match b:
    case True{}:
      ih
    case False{}:
      hole.more(k, bs, Start(bs, f, Fl.Val.opq{}), hs, n0, i, xs, ih, not.needed(Nc.Holes.has(hs, i), Nc.Frame.beside(1n+k, bs, Con{i, hs}, f, Fl.Val.opq{}), e))

# the call is found when all values that it does not need are holes at once
def holes.found(vs: Fl.Val, +k: Nat, +bs: List<&2, Fl.Block>, +f: Fl.Frame, +hs: Nc.Holes(), +n0: A.F(St.Found(k, bs, Start(bs, f, Fl.Val.opq{}), hs)), +f0: A.T(St.Found(1n+k, bs, Start(bs, f, Fl.Val.opq{}), hs)), +i: Nat) ->
  A.T(St.Found(1n+k, bs, Start(bs, f, Fl.Val.opq{}), With(Holes(k, bs, f, hs, vs, i), hs))):
  match vs:
    case Fl.Val.con{_, +rest}:
      hole.add(Needs(k, bs, f, hs, i), k, bs, f, hs, n0, i, Holes(k, bs, f, hs, rest, 1n+i), {==}, holes.found(rest, k, bs, f, hs, n0, f0, 1n+i))
    case Fl.Val.lab{_}:
      f0
    case Fl.Val.rfl{}:
      f0
    case Fl.Val.opq{}:
      f0
    case Fl.Val.tup{_, _, _}:
      f0
    case Fl.Val.ctor{_, _}:
      f0
    case Fl.Val.nat{_}:
      f0
    case Fl.Val.u32{_}:
      f0
    case Fl.Val.word{_, _}:
      f0
    case Fl.Val.odd{_}:
      f0
    case Fl.Val.fun{_, _}:
      f0
    case Fl.Val.exp{_, _}:
      f0
    case Fl.Val.nil{}:
      f0

def no.less(-G: Type, +i: Nat, +j: Nat, l: A.T(Nat.is_le(i, j)), r: A.T(Nat.is_lt(j, i))) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Nat.is_eq(i, i), False{}, Equal.sym(Bool, Nat.is_eq(i, i), True{}, K.eq.refl(i)), K.lt.ne(i, i, K.le.lt.lt(i, j, i, l, r))))

def eq.less(b: Bool, +i: Nat, +j: Nat, e: {Nat.is_eq(i, j) == b : Bool}, l: A.T(Nat.is_lt(j, i))) -> A.F(b):
  match b:
    case True{}:
      no.less(A.F(True{}), i, j, (%K.eq.nat(i, j, e) : A.T(Nat.is_le(i, _)); K.le.refl(i)), l)
    case False{}:
      {==}

def add.has(b: Bool, +i: Nat, +xs: Nc.Holes(), +j: Nat, h: A.T(Nc.Holes.has(xs, j))) -> A.T(Nc.Holes.has(Nc.Holes.add(b, i, xs), j)):
  match b:
    case True{}:
      h
    case False{}:
      Bo.or.r(Nat.is_eq(i, j), Nc.Holes.has(xs, j), h)

def add.not(b: Bool, +i: Nat, +xs: Nc.Holes(), +j: Nat, h: A.F(Nc.Holes.has(Nc.Holes.add(b, i, xs), j))) -> A.F(Nc.Holes.has(xs, j)):
  match b:
    case True{}:
      h
    case False{}:
      A.or.fr(Nat.is_eq(i, j), Nc.Holes.has(xs, j), h)

def add.low(b: Bool, +i: Nat, +xs: Nc.Holes(), +j: Nat, l: A.T(Nat.is_lt(j, i)), h: A.F(Nc.Holes.has(xs, j))) -> A.F(Nc.Holes.has(Nc.Holes.add(b, i, xs), j)):
  match b:
    case True{}:
      h
    case False{}:
      Bo.or.f.i(Nat.is_eq(i, j), Nc.Holes.has(xs, j), eq.less(Nat.is_eq(i, j), i, j, {==}, l), h)

# the levels of the holes start at i
def holes.low(vs: Fl.Val, +k: Nat, +bs: List<&2, Fl.Block>, +f: Fl.Frame, +hs: Nc.Holes(), +i: Nat, +j: Nat, +l: A.T(Nat.is_lt(j, i))) -> A.F(Nc.Holes.has(Holes(k, bs, f, hs, vs, i), j)):
  match vs:
    case Fl.Val.con{_, +rest}:
      add.low(Needs(k, bs, f, hs, i), i, Holes(k, bs, f, hs, rest, 1n+i), j, l, holes.low(rest, k, bs, f, hs, 1n+i, j, K.lt.succ(j, i, l)))
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}

# a hole of the place is a hole of the offer
def hole.here(b: Bool, +k: Nat, +bs: List<&2, Fl.Block>, +f: Fl.Frame, +hs: Nc.Holes(), +i: Nat, +xs: Nc.Holes(), e: {Needs(k, bs, f, hs, i) == b : Bool}, h: A.T(Nc.Holes.has(hs, i))) -> A.T(Nc.Holes.has(Nc.Holes.add(b, i, xs), i)):
  match b:
    case True{}:
      K.ff(A.T(Nc.Holes.has(xs, i)), (%h : {Bool.not(_) && Pa.Beside.is_none(Nc.Frame.beside(1n+k, bs, Con{i, hs}, f, Fl.Val.opq{})) == True{} : Bool}; e))
    case False{}:
      Co.has.first(i, xs)

def hole.kept(b: Bool, +k: Nat, +bs: List<&2, Fl.Block>, +f: Fl.Frame, +hs: Nc.Holes(), +i: Nat, +j: Nat, +xs: Nc.Holes(), +n: Nat, +e: {Nat.is_eq(i, j) == b : Bool}, h: A.T(Nc.Holes.has(hs, j)), l: A.T(Nat.is_le(i, j)), r: A.T(Nat.is_lt(j, Nat.add(i, 1n+n))),
  ih: A.T(Nc.Holes.has(hs, j)) -> A.T(Nat.is_le(1n+i, j)) -> A.T(Nat.is_lt(j, 1n+Nat.add(i, n))) -> A.T(Nc.Holes.has(xs, j))) -> A.T(Nc.Holes.has(Nc.Holes.add(Needs(k, bs, f, hs, i), i, xs), j)):
  match b:
    case True{}:
      %K.eq.nat(i, j, e) : A.T(Nc.Holes.has(Nc.Holes.add(Needs(k, bs, f, hs, i), i, xs), _))
      hole.here(Needs(k, bs, f, hs, i), k, bs, f, hs, i, xs, {==}, (%Equal.sym(Nat, i, j, K.eq.nat(i, j, e)) : A.T(Nc.Holes.has(hs, _)); h))
    case False{}:
      add.has(Needs(k, bs, f, hs, i), i, xs, j, ih(h, K.lt.le(i, j, K.lt.before(i, j, K.le.lt(i, 1n+j, K.le.both(i, j, l)), e)), (%K.add.succ(i, n) : A.T(Nat.is_lt(j, _)); r)))

def holes.kept(vs: Fl.Val, +k: Nat, +bs: List<&2, Fl.Block>, +f: Fl.Frame, +hs: Nc.Holes(), +i: Nat, +j: Nat, h: A.T(Nc.Holes.has(hs, j)), l: A.T(Nat.is_le(i, j)), r: A.T(Nat.is_lt(j, Nat.add(i, Fl.Val.length(vs))))) -> A.T(Nc.Holes.has(Holes(k, bs, f, hs, vs, i), j)):
  match vs:
    case Fl.Val.con{_, +rest}:
      hole.kept(Nat.is_eq(i, j), k, bs, f, hs, i, j, Holes(k, bs, f, hs, rest, 1n+i), Fl.Val.length(rest), {==}, h, l, r, h2 => l2 => r2 => holes.kept(rest, k, bs, f, hs, 1n+i, j, h2, l2, r2))
    case Fl.Val.lab{_}:
      no.less(A.T(False{}), i, j, l, (%K.add.zero(i) : A.T(Nat.is_lt(j, _)); r))
    case Fl.Val.rfl{}:
      no.less(A.T(False{}), i, j, l, (%K.add.zero(i) : A.T(Nat.is_lt(j, _)); r))
    case Fl.Val.opq{}:
      no.less(A.T(False{}), i, j, l, (%K.add.zero(i) : A.T(Nat.is_lt(j, _)); r))
    case Fl.Val.tup{_, _, _}:
      no.less(A.T(False{}), i, j, l, (%K.add.zero(i) : A.T(Nat.is_lt(j, _)); r))
    case Fl.Val.ctor{_, _}:
      no.less(A.T(False{}), i, j, l, (%K.add.zero(i) : A.T(Nat.is_lt(j, _)); r))
    case Fl.Val.nat{_}:
      no.less(A.T(False{}), i, j, l, (%K.add.zero(i) : A.T(Nat.is_lt(j, _)); r))
    case Fl.Val.u32{_}:
      no.less(A.T(False{}), i, j, l, (%K.add.zero(i) : A.T(Nat.is_lt(j, _)); r))
    case Fl.Val.word{_, _}:
      no.less(A.T(False{}), i, j, l, (%K.add.zero(i) : A.T(Nat.is_lt(j, _)); r))
    case Fl.Val.odd{_}:
      no.less(A.T(False{}), i, j, l, (%K.add.zero(i) : A.T(Nat.is_lt(j, _)); r))
    case Fl.Val.fun{_, _}:
      no.less(A.T(False{}), i, j, l, (%K.add.zero(i) : A.T(Nat.is_lt(j, _)); r))
    case Fl.Val.exp{_, _}:
      no.less(A.T(False{}), i, j, l, (%K.add.zero(i) : A.T(Nat.is_lt(j, _)); r))
    case Fl.Val.nil{}:
      no.less(A.T(False{}), i, j, l, (%K.add.zero(i) : A.T(Nat.is_lt(j, _)); r))

def Gaps(+k: Nat, +bs: List<&2, Fl.Block>, +f: Fl.Frame, +hs: Nc.Holes(), +vs: Fl.Val) -> Nc.Holes():
  Con{0n, Holes(k, bs, f, hs, vs, 1n)}

def gap.kept(j: Nat, +k: Nat, +bs: List<&2, Fl.Block>, +f: Fl.Frame, +hs: Nc.Holes(), +vs: Fl.Val, h: A.T(Nc.Holes.has(hs, j)), l: A.T(Nat.is_le(j, Fl.Val.length(vs)))) -> A.T(Nc.Holes.has(Gaps(k, bs, f, hs, vs), j)):
  match j:
    case 0n:
      {==}
    case 1n+(+d):
      holes.kept(vs, k, bs, f, hs, 1n, 1n+d, h, K.le.both(0n, d, K.le.of_zero(d)), K.le.lt(1n+d, 1n+Fl.Val.length(vs), K.le.both(1n+d, Fl.Val.length(vs), l)))

def or.same(a: Bool, h: A.T(Bool.or(a, a))) -> A.T(a):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def gaps.over(c: Nc.Holes(), +k: Nat, +bs: List<&2, Fl.Block>, +f: Fl.Frame, +hs: Nc.Holes(), +vs: Fl.Val, +u: A.T(Co.Under(c, hs, hs)), +r: A.T(St.Range(c, Fl.Val.length(vs)))) -> A.T(Co.Under(c, Gaps(k, bs, f, hs, vs), Gaps(k, bs, f, hs, vs))):
  match c:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      K.and.i(Bool.or(Nc.Holes.has(Gaps(k, bs, f, hs, vs), j), Nc.Holes.has(Gaps(k, bs, f, hs, vs), j)), Co.Under(rest, Gaps(k, bs, f, hs, vs), Gaps(k, bs, f, hs, vs)),
        Bo.or.l(Nc.Holes.has(Gaps(k, bs, f, hs, vs), j), Nc.Holes.has(Gaps(k, bs, f, hs, vs), j),
          gap.kept(j, k, bs, f, hs, vs, or.same(Nc.Holes.has(hs, j), K.and.l(Bool.or(Nc.Holes.has(hs, j), Nc.Holes.has(hs, j)), Co.Under(rest, hs, hs), u)), K.and.l(Nat.is_le(j, Fl.Val.length(vs)), St.Range(rest, Fl.Val.length(vs)), r))),
        gaps.over(rest, k, bs, f, hs, vs, K.and.r(Bool.or(Nc.Holes.has(hs, j), Nc.Holes.has(hs, j)), Co.Under(rest, hs, hs), u), K.and.r(Nat.is_le(j, Fl.Val.length(vs)), St.Range(rest, Fl.Val.length(vs)), r)))

def gaps.found(+k: Nat, +bs: List<&2, Fl.Block>, +f: Fl.Frame, +hs: Nc.Holes(), +vs: Fl.Val, +z: A.T(Nc.Holes.has(hs, 0n)), +n0: A.F(St.Found(k, bs, Start(bs, f, Fl.Val.opq{}), hs)), +f0: A.T(St.Found(1n+k, bs, Start(bs, f, Fl.Val.opq{}), hs))) ->
  A.T(St.Found(1n+k, bs, Start(bs, f, Fl.Val.opq{}), Gaps(k, bs, f, hs, vs))):
  +xs = Holes(k, bs, f, hs, vs, 1n)
  St.fewer(1n+k, bs, Start(bs, f, Fl.Val.opq{}), With(xs, hs), Con{0n, xs},
    K.and.i(Bool.or(Nc.Holes.has(With(xs, hs), 0n), Nc.Holes.has(With(xs, hs), 0n)), Co.Under(xs, With(xs, hs), With(xs, hs)), Bo.or.l(Nc.Holes.has(With(xs, hs), 0n), Nc.Holes.has(With(xs, hs), 0n), has.right(xs, hs, 0n, z)), under.left(xs, hs, With(xs, hs))),
    holes.found(vs, k, bs, f, hs, n0, f0, 1n))

# The values of an offer
# ----------------------

def Values(+k: Nat, +bs: List<&2, Fl.Block>, +f: Fl.Frame, +hs: Nc.Holes(), +vs: Fl.Val, +i: Nat) -> Fl.Val:
  Pa.Offer.values(k, bs, Pa.Place{f, hs}, vs, i)

def values.length(vs: Fl.Val, +k: Nat, +bs: List<&2, Fl.Block>, +f: Fl.Frame, +hs: Nc.Holes(), +i: Nat) -> {Fl.Val.length(Values(k, bs, f, hs, vs, i)) == Fl.Val.length(vs) : Nat}:
  match vs:
    case Fl.Val.con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Fl.Val.length(Values(k, bs, f, hs, rest, 1n+i)), Fl.Val.length(rest), values.length(rest, k, bs, f, hs, 1n+i))
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}

def value.first(b: Bool, +i: Nat, +xs: Nc.Holes(), +x: Fl.Val, g: A.F(Nc.Holes.has(Nc.Holes.add(b, i, xs), Nat.add(i, 0n)))) -> {Some{Bool.pick(Fl.Val, b, x, Fl.Val.opq{})} == Some{x} : A.MV()}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ft({Some{Fl.Val.opq{}} == Some{x} : A.MV()}, Equal.trans(Bool, True{}, Nc.Holes.has(Con{i, xs}, i), False{}, Equal.sym(Bool, Nc.Holes.has(Con{i, xs}, i), True{}, Co.has.first(i, xs)), (%K.add.zero(i) : A.F(Nc.Holes.has(Con{i, xs}, _)); g)))

# a value that is no hole is the one of the frame
def values.at(vs: Fl.Val, +k: Nat, +bs: List<&2, Fl.Block>, +f: Fl.Frame, +hs: Nc.Holes(), +i: Nat, d: Nat, g: A.F(Nc.Holes.has(Holes(k, bs, f, hs, vs, i), Nat.add(i, d)))) -> {Fl.Val.at(Values(k, bs, f, hs, vs, i), d) == Fl.Val.at(vs, d) : A.MV()}:
  match vs:
    case Fl.Val.con{+x, +rest}:
      match d:
        case 0n:
          value.first(Needs(k, bs, f, hs, i), i, Holes(k, bs, f, hs, rest, 1n+i), x, g)
        case 1n+(+p):
          values.at(rest, k, bs, f, hs, 1n+i, p, (%K.add.succ(i, p) : A.F(Nc.Holes.has(Holes(k, bs, f, hs, rest, 1n+i), _)); add.not(Needs(k, bs, f, hs, i), i, Holes(k, bs, f, hs, rest, 1n+i), Nat.add(i, 1n+p), g)))
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}

def Term(m: A.MV()) -> Data:
  A.T(Fl.Val.is_term(Maybe.default(&2, Fl.Val, m, Fl.Val.opq{})))

def gap.first(b: Bool, +i: Nat, +xs: Nc.Holes(), +x: Fl.Val, l: A.F(Nc.Holes.has(xs, i)), g: A.T(Nc.Holes.has(Nc.Holes.add(b, i, xs), Nat.add(i, 0n)))) -> Term(Some{Bool.pick(Fl.Val, b, x, Fl.Val.opq{})}):
  match b:
    case True{}:
      K.ft(Term(Some{x}), Equal.trans(Bool, True{}, Nc.Holes.has(xs, i), False{}, Equal.sym(Bool, Nc.Holes.has(xs, i), True{}, (%K.add.zero(i) : A.T(Nc.Holes.has(xs, _)); g)), l))
    case False{}:
      {==}

def gap.rest(b: Bool, +i: Nat, +p: Nat, +xs: Nc.Holes(), g: A.T(Nc.Holes.has(Nc.Holes.add(b, i, xs), 1n+Nat.add(i, p)))) -> A.T(Nc.Holes.has(xs, 1n+Nat.add(i, p))):
  match b:
    case True{}:
      g
    case False{}:
      A.or.r(Nat.is_eq(i, 1n+Nat.add(i, p)), Nc.Holes.has(xs, 1n+Nat.add(i, p)), g, K.lt.ne(i, 1n+Nat.add(i, p), K.le.lt(i, 1n+Nat.add(i, p), K.le.both(i, Nat.add(i, p), K.le.add(i, p)))))

# a value that is a hole is nothing, and so it is a term
def values.gap(vs: Fl.Val, +k: Nat, +bs: List<&2, Fl.Block>, +f: Fl.Frame, +hs: Nc.Holes(), +i: Nat, d: Nat, g: A.T(Nc.Holes.has(Holes(k, bs, f, hs, vs, i), Nat.add(i, d)))) -> Term(Fl.Val.at(Values(k, bs, f, hs, vs, i), d)):
  match vs:
    case Fl.Val.con{+x, +rest}:
      match d:
        case 0n:
          gap.first(Needs(k, bs, f, hs, i), i, Holes(k, bs, f, hs, rest, 1n+i), x, holes.low(rest, k, bs, f, hs, 1n+i, i, K.lt.next(i)), g)
        case 1n+(+p):
          values.gap(rest, k, bs, f, hs, 1n+i, p, gap.rest(Needs(k, bs, f, hs, i), i, p, Holes(k, bs, f, hs, rest, 1n+i), (%K.add.succ(i, p) : A.T(Nc.Holes.has(Nc.Holes.add(Needs(k, bs, f, hs, i), i, Holes(k, bs, f, hs, rest, 1n+i)), _)); g)))
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}

def gap.term(j: Nat, +k: Nat, +bs: List<&2, Fl.Block>, +f: Fl.Frame, +hs: Nc.Holes(), +vs: Fl.Val, g: A.T(Nc.Holes.has(Gaps(k, bs, f, hs, vs), j))) -> Term(Fl.Val.at(Fl.Val.con{Fl.Val.opq{}, Values(k, bs, f, hs, vs, 1n)}, j)):
  match j:
    case 0n:
      {==}
    case 1n+(+d):
      values.gap(vs, k, bs, f, hs, 1n, d, g)

def gaps.terms(c: Nc.Holes(), +k: Nat, +bs: List<&2, Fl.Block>, +f: Fl.Frame, +hs: Nc.Holes(), +vs: Fl.Val, +u: A.T(Co.Under(c, Gaps(k, bs, f, hs, vs), Gaps(k, bs, f, hs, vs)))) -> A.T(Nc.Holes.are_terms(c, Fl.Val.con{Fl.Val.opq{}, Values(k, bs, f, hs, vs, 1n)})):
  match c:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      K.and.i(Fl.Val.is_term(Maybe.default(&2, Fl.Val, Fl.Val.at(Fl.Val.con{Fl.Val.opq{}, Values(k, bs, f, hs, vs, 1n)}, j), Fl.Val.opq{})), Nc.Holes.are_terms(rest, Fl.Val.con{Fl.Val.opq{}, Values(k, bs, f, hs, vs, 1n)}),
        gap.term(j, k, bs, f, hs, vs, or.same(Nc.Holes.has(Gaps(k, bs, f, hs, vs), j), K.and.l(Bool.or(Nc.Holes.has(Gaps(k, bs, f, hs, vs), j), Nc.Holes.has(Gaps(k, bs, f, hs, vs), j)), Co.Under(rest, Gaps(k, bs, f, hs, vs), Gaps(k, bs, f, hs, vs)), u))),
        gaps.terms(rest, k, bs, f, hs, vs, K.and.r(Bool.or(Nc.Holes.has(Gaps(k, bs, f, hs, vs), j), Nc.Holes.has(Gaps(k, bs, f, hs, vs), j)), Co.Under(rest, Gaps(k, bs, f, hs, vs), Gaps(k, bs, f, hs, vs)), u)))

# the offer and the real values are the same, but for the holes of the offer
def real.at(i: Nat, +k: Nat, +bs: List<&2, Fl.Block>, +f: Fl.Frame, +hs: Nc.Holes(), +vs: Fl.Val, +ws: Fl.Val, +x: Fl.Val, +o: A.T(Co.Under(hs, Gaps(k, bs, f, hs, vs), Gaps(k, bs, f, hs, vs))), s: A.Same(hs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{x, ws}),
  +g: A.F(Nc.Holes.has(Gaps(k, bs, f, hs, vs), i))) -> {Fl.Val.at(Fl.Val.con{Fl.Val.opq{}, Values(k, bs, f, hs, vs, 1n)}, i) == Fl.Val.at(Fl.Val.con{x, ws}, i) : A.MV()}:
  match i:
    case 0n:
      K.ft({Some{Fl.Val.opq{}} == Some{x} : A.MV()}, g)
    case 1n+(+d):
      Equal.trans(A.MV(), Fl.Val.at(Values(k, bs, f, hs, vs, 1n), d), Fl.Val.at(vs, d), Fl.Val.at(ws, d), values.at(vs, k, bs, f, hs, 1n, d, g),
        A.same.at(hs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{x, ws}, 1n+d, s, Co.under.at(hs, Gaps(k, bs, f, hs, vs), Gaps(k, bs, f, hs, vs), 1n+d, o, g, g)))

def real.same(+k: Nat, +bs: List<&2, Fl.Block>, +f: Fl.Frame, +hs: Nc.Holes(), +vs: Fl.Val, +ws: Fl.Val, +x: Fl.Val, +o: A.T(Co.Under(hs, Gaps(k, bs, f, hs, vs), Gaps(k, bs, f, hs, vs))), +s: A.Same(hs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{x, ws})) ->
  A.Same(Gaps(k, bs, f, hs, vs), Fl.Val.con{Fl.Val.opq{}, Values(k, bs, f, hs, vs, 1n)}, Fl.Val.con{x, ws}):
  A.same.of(Gaps(k, bs, f, hs, vs), Fl.Val.con{Fl.Val.opq{}, Values(k, bs, f, hs, vs, 1n)}, Fl.Val.con{x, ws},
    (Equal.trans(Nat, 1n+Fl.Val.length(Values(k, bs, f, hs, vs, 1n)), 1n+Fl.Val.length(vs), 1n+Fl.Val.length(ws), Equal.cong(Nat, Nat, n => 1n+n, Fl.Val.length(Values(k, bs, f, hs, vs, 1n)), Fl.Val.length(vs), values.length(vs, k, bs, f, hs, 1n)),
      A.same.length(hs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{x, ws}, s)), +i => g => real.at(i, k, bs, f, hs, vs, ws, x, o, s, g)))

def same.sym(+hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +s: A.Same(hs, e, u)) -> A.Same(hs, u, e):
  A.same.of(hs, u, e, (Equal.sym(Nat, Fl.Val.length(e), Fl.Val.length(u), A.same.length(hs, e, u, s)), +i => g => Equal.sym(A.MV(), Fl.Val.at(e, i), Fl.Val.at(u, i), A.same.at(hs, e, u, i, s, g))))

# The walk with the real values
# -----------------------------

# after n steps the program is wrong, or it comes to b in them
def Sharp(+n: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +b: Nc.Beside, +f: Nt.Fn, +ws: Fl.Val, +x: Fl.Val) -> Type:
  Either<{Fl.State.run(n, bs, Start(bs, Fl.Frame{f, ws}, x)) == Fl.Step.wrong{} : Fl.Step}, Nc.Beside.comes(n, bs, hs, b, Fl.Frame{f, ws}, x)>

def sharp.ends(+n: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +b: Nc.Beside, +f: Nt.Fn, +ws: Fl.Val, +x: Fl.Val, +c: Fl.Code, +g: Bool, +q: Cp.Free(b),
  en: @+fs: List<&2, Fl.Frame> -> {Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, fs}) == Wa.St(c, Fl.Val.con{x, ws}, fs) : Fl.Step}, +e0: {Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, Nil{}}) == Wa.St(c, Fl.Val.con{x, ws}, Nil{}) : Fl.Step},
  w: Wa.Walked(n, bs, hs, g, c, Fl.Val.con{x, ws}, Nil{}, b)) -> Sharp(n, bs, hs, b, f, ws, x):
  match w:
    case Inl{gone}:
      (_, r) = gone
      Inl{(%Equal.sym(Fl.Step, Start(bs, Fl.Frame{f, ws}, x), Wa.St(c, Fl.Val.con{x, ws}, Nil{}), e0) : {Fl.State.run(n, bs, _) == Fl.Step.wrong{} : Fl.Step}; r(Nil{}))}
    case Inr{r}:
      Inr{Cp.comes(n, bs, hs, b, f, ws, x, c, q, en, e0, r)}

def sharp.on(+n: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +f: Nt.Fn, +vs: Fl.Val, +h: Fl.Val, +b: Nc.Beside, found: {Nc.Frame.beside(n, bs, hs, Fl.Frame{f, vs}, h) == Some{b} : Wa.MB()}, +q: Cp.Free(b), +ws: Fl.Val, +x: Fl.Val,
  +s: A.Same(hs, Fl.Val.con{h, vs}, Fl.Val.con{x, ws}), e: Cp.Entry(Fl.Block.find(bs, f), Fl.Val.con{h, vs}, Fl.Val.con{x, ws})) -> Sharp(n, bs, hs, b, f, ws, x):
  (+c, (ee, (un, en))) = e
  sharp.ends(n, bs, hs, b, f, ws, x, c, Nc.Holes.are_terms(hs, Fl.Val.con{x, ws}), q, en, un, Re.walk(n, bs, Nc.Holes.are_terms(hs, Fl.Val.con{x, ws}), b, c, hs, Fl.Val.con{h, vs}, Fl.Val.con{x, ws}, Nil{}, Nil{}, s,
    Te.terms.start(hs, Fl.Val.con{h, vs}, Fl.Val.con{x, ws}, s), (%ee : {Nc.Beside.find(n, bs, _, hs) == Some{b} : Wa.MB()}; found)))

def sharp(+n: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +f: Nt.Fn, +vs: Fl.Val, +h: Fl.Val, +b: Nc.Beside, +found: {Nc.Frame.beside(n, bs, hs, Fl.Frame{f, vs}, h) == Some{b} : Wa.MB()}, +ws: Fl.Val, +x: Fl.Val, +s: A.Same(hs, Fl.Val.con{h, vs}, Fl.Val.con{x, ws})) ->
  Sharp(n, bs, hs, b, f, ws, x):
  sharp.on(n, bs, hs, f, vs, h, b, found, Cp.find.free(n, bs, Start(bs, Fl.Frame{f, vs}, h), hs, b, found), ws, x, s,
    Cp.entry(Fl.Block.find(bs, f), n, bs, hs, b, Fl.Val.con{h, vs}, Fl.Val.con{x, ws}, A.same.length(hs, Fl.Val.con{h, vs}, Fl.Val.con{x, ws}, s), found))

# where the call is found the program is not wrong
def exact.fine(-G: Type, +k: Nat, +bs: List<&2, Fl.Block>, +s: Fl.Step, +hs: Nc.Holes(), +b: Nc.Beside, h: Exact(k, bs, s, hs, b), w: {Fl.State.run(1n+k, bs, s) == Fl.Step.wrong{} : Fl.Step}) -> G:
  St.at.runs(G, Fl.State.run(k, bs, s), bs, b, exact.at(k, bs, s, hs, b, h),
    (%Rf.run.add(k, 1n, bs, s) : {_ == Fl.Step.wrong{} : Fl.Step}; %K.add.comm(1n, k) : {Fl.State.run(_, bs, s) == Fl.Step.wrong{} : Fl.Step}; w))

def wrong.on(+k: Nat, +bs: List<&2, Fl.Block>, +s: Fl.Step, w: {Fl.State.run(k, bs, s) == Fl.Step.wrong{} : Fl.Step}) -> {Fl.State.run(1n+k, bs, s) == Fl.Step.wrong{} : Fl.Step}:
  %Equal.sym(Nat, 1n+k, Nat.add(k, 1n), K.add.comm(1n, k)) : {Fl.State.run(_, bs, s) == Fl.Step.wrong{} : Fl.Step}
  %Equal.sym(Fl.Step, Fl.State.run(Nat.add(k, 1n), bs, s), Fl.State.run(1n, bs, Fl.State.run(k, bs, s)), Rf.run.add(k, 1n, bs, s)) : {_ == Fl.Step.wrong{} : Fl.Step}
  %Equal.sym(Fl.Step, Fl.State.run(k, bs, s), Fl.Step.wrong{}, w) : {Fl.State.run(1n, bs, _) == Fl.Step.wrong{} : Fl.Step}
  {==}

def is.some(-m: Wa.MB(), -b: Nc.Beside, e: {m == Some{b} : Wa.MB()}) -> A.T(St.Is(m)):
  %Equal.sym(Wa.MB(), m, Some{b}, e) : A.T(St.Is(_))
  {==}

def not.both(-G: Type, -a: Bool, n: A.F(a), t: A.T(a)) -> G:
  K.ft(G, Equal.trans(Bool, True{}, a, False{}, Equal.sym(Bool, a, True{}, t), n))

def exact.not(-k: Nat, -bs: List<&2, Fl.Block>, -s: Fl.Step, -hs: Nc.Holes(), -b: Nc.Beside, h: Exact(k, bs, s, hs, b)) -> A.F(St.Found(k, bs, s, hs)):
  (n, _) = h
  n

def early(-G: Type, +k: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +f: Nt.Fn, +vs: Fl.Val, +b: Nc.Beside, +r: Nc.Beside, +h: Exact(k, bs, Start(bs, Fl.Frame{f, vs}, Fl.Val.opq{}), hs, b), w: Sharp(k, bs, hs, r, f, vs, Fl.Val.opq{})) -> G:
  match w:
    case Inl{p}:
      exact.fine(G, k, bs, Start(bs, Fl.Frame{f, vs}, Fl.Val.opq{}), hs, b, h, wrong.on(k, bs, Start(bs, Fl.Frame{f, vs}, Fl.Val.opq{}), p))
    case Inr{c}:
      (+z, (p, _)) = c
      not.both(G, St.Found(k, bs, Start(bs, Fl.Frame{f, vs}, Fl.Val.opq{}), hs), exact.not(k, bs, Start(bs, Fl.Frame{f, vs}, Fl.Val.opq{}), hs, b, h), is.some(Nc.Beside.find(k, bs, Start(bs, Fl.Frame{f, vs}, Fl.Val.opq{}), hs), z, p))

# the real values do not bring the call earlier
def real.not(m: Wa.MB(), +k: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +f: Nt.Fn, +vs: Fl.Val, +b: Nc.Beside, +h: Exact(k, bs, Start(bs, Fl.Frame{f, vs}, Fl.Val.opq{}), hs, b), +ws: Fl.Val, +x: Fl.Val, +s: A.Same(hs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{x, ws}),
  e: {Nc.Beside.find(k, bs, Start(bs, Fl.Frame{f, ws}, x), hs) == m : Wa.MB()}) -> A.F(St.Is(m)):
  match m:
    case Some{+r}:
      early(A.F(True{}), k, bs, hs, f, vs, b, r, h, sharp(k, bs, hs, f, ws, x, r, e, vs, Fl.Val.opq{}, same.sym(hs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{x, ws}, s)))
    case None{}:
      {==}

# The law
# -------

def Real(+k: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +gs: Nc.Holes(), +r: Nc.Beside, +f: Nt.Fn, +ws: Fl.Val, +x: Fl.Val) -> Type:
  Either<Nc.Frame.is_wrong(bs, hs, Fl.Frame{f, ws}, x), Nc.Beside.comes(1n+k, bs, gs, r, Fl.Frame{f, ws}, x)>

def real.comes(+k: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +gs: Nc.Holes(), +r: Nc.Beside, +z: Nc.Beside, +f: Nt.Fn, +ws: Fl.Val, +x: Fl.Val, h: Exact(k, bs, Start(bs, Fl.Frame{f, ws}, x), hs, z), w: Sharp(1n+k, bs, gs, r, f, ws, x)) -> Real(k, bs, hs, gs, r, f, ws, x):
  match w:
    case Inl{p}:
      exact.fine(Real(k, bs, hs, gs, r, f, ws, x), k, bs, Start(bs, Fl.Frame{f, ws}, x), hs, z, h, p)
    case Inr{c}:
      Inr{c}

def real(+k: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +gs: Nc.Holes(), +b: Nc.Beside, +r: Nc.Beside, +f: Nt.Fn, +ws: Fl.Val, +x: Fl.Val, n: A.F(St.Found(k, bs, Start(bs, Fl.Frame{f, ws}, x), hs)), o: Cp.Ends(1n+k, bs, hs, b, f, ws, x),
  w: Sharp(1n+k, bs, gs, r, f, ws, x)) -> Real(k, bs, hs, gs, r, f, ws, x):
  match o:
    case Inl{p}:
      Inl{p}
    case Inr{c}:
      (+z, (p, _)) = c
      real.comes(k, bs, hs, gs, r, z, f, ws, x, (n, p), w)

def like.core(b: Nc.Beside, v: Nc.Beside, r: Nc.Beside, c: St.Core(b, v), l: Nc.Beside.is_like(v, r)) -> Pa.Offer.is_like(b, r):
  match b v r:
    case Nc.Beside{+c1, +e1, +h1, Fl.Frame{+g1, +w1}, +s1, +j1} Nc.Beside{+c2, +e2, +h2, Fl.Frame{+g2, +w2}, +s2, +j2} Nc.Beside{+c3, +e3, +h3, Fl.Frame{+g3, +w3}, +s3, +j3}:
      (a1, (a2, (a3, a4))) = c
      (b1, (b2, (b3, (b4, (b5, b6))))) = l
      (Equal.trans(Fl.Code, c1, c2, c3, a1, b1), (Equal.trans(Nt.Fn, g1, g2, g3, a3, b3),
        ((%b2 : Nc.Alike(_, e1, e3); %Equal.sym(Fl.Val, e1, e2, a2) : Nc.Alike(h2, _, e3); b5),
          (%b4 : Nc.Alike(_, Fl.Val.con{Fl.Val.opq{}, w1}, Fl.Val.con{Fl.Val.opq{}, w3}); %Equal.sym(Fl.Val, w1, w2, a4) : Nc.Alike(s2, Fl.Val.con{Fl.Val.opq{}, _}, Fl.Val.con{Fl.Val.opq{}, w3}); b6))))

def Enough(+k: Nat, +bs: List<&2, Fl.Block>, +f: Nt.Fn, +vs: Fl.Val, +hs: Nc.Holes(), +b: Nc.Beside, +t: Pa.Offer) -> Type:
  Sigma<Nc.Beside, r => {Pa.Offer.beside(k, bs, t) == Some{r} : Maybe<&2, Nc.Beside>} & Pa.Offer.is_like(b, r) & Nc.Beside.is_one(bs, r) &
    (@+ws: Fl.Val -> @+x: Fl.Val -> Nc.Alike(hs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{x, ws}) ->
      Either<Nc.Frame.is_wrong(bs, hs, Fl.Frame{f, ws}, x), Nc.Beside.comes(1n+k, bs, Pa.Offer.gaps(t), r, Fl.Frame{f, ws}, x)>)>

def is.one(+bs: List<&2, Fl.Block>, +n: Nat, +hs: Nc.Holes(), +f: Nt.Fn, +vs: Fl.Val, +h: Fl.Val, +b: Nc.Beside, +found: {Nc.Frame.beside(n, bs, hs, Fl.Frame{f, vs}, h) == Some{b} : Wa.MB()}) -> Nc.Beside.is_one(bs, b):
  Cp.is.one(bs, b, Cp.find.free(n, bs, Start(bs, Fl.Frame{f, vs}, h), hs, b, found))

def ends(+bs: List<&2, Fl.Block>, +n: Nat, +hs: Nc.Holes(), +f: Nt.Fn, +vs: Fl.Val, +h: Fl.Val, +b: Nc.Beside, +found: {Nc.Frame.beside(n, bs, hs, Fl.Frame{f, vs}, h) == Some{b} : Wa.MB()}, +ws: Fl.Val, +x: Fl.Val, +s: A.Same(hs, Fl.Val.con{h, vs}, Fl.Val.con{x, ws})) ->
  Cp.Ends(n, bs, hs, b, f, ws, x):
  Cp.both(n, bs, hs, f, vs, h, b, found, Cp.find.free(n, bs, Start(bs, Fl.Frame{f, vs}, h), hs, b, found), ws, x, s)

def exact.find(-k: Nat, -bs: List<&2, Fl.Block>, -s: Fl.Step, -hs: Nc.Holes(), -b: Nc.Beside, h: Exact(k, bs, s, hs, b)) -> {Nc.Beside.find(1n+k, bs, s, hs) == Some{b} : Wa.MB()}:
  (_, f) = h
  f

def made(+k: Nat, +bs: List<&2, Fl.Block>, +f: Nt.Fn, +vs: Fl.Val, +hs: Nc.Holes()) -> Pa.Offer:
  Pa.Offer.make(k, bs, Pa.Place{Fl.Frame{f, vs}, hs})

def with.real(+k: Nat, +bs: List<&2, Fl.Block>, +f: Nt.Fn, +vs: Fl.Val, +hs: Nc.Holes(), +b: Nc.Beside, +h: Exact(k, bs, Start(bs, Fl.Frame{f, vs}, Fl.Val.opq{}), hs, b), +o: A.T(Co.Under(hs, Gaps(k, bs, Fl.Frame{f, vs}, hs, vs), Gaps(k, bs, Fl.Frame{f, vs}, hs, vs))), +r: Nc.Beside,
  +p: {Nc.Frame.beside(1n+k, bs, Gaps(k, bs, Fl.Frame{f, vs}, hs, vs), Fl.Frame{f, Values(k, bs, Fl.Frame{f, vs}, hs, vs, 1n)}, Fl.Val.opq{}) == Some{r} : Wa.MB()}, +ws: Fl.Val, +x: Fl.Val, +s: A.Same(hs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{x, ws})) ->
  Real(k, bs, hs, Gaps(k, bs, Fl.Frame{f, vs}, hs, vs), r, f, ws, x):
  real(k, bs, hs, Gaps(k, bs, Fl.Frame{f, vs}, hs, vs), b, r, f, ws, x, real.not(Nc.Beside.find(k, bs, Start(bs, Fl.Frame{f, ws}, x), hs), k, bs, hs, f, vs, b, h, ws, x, s, {==}),
    ends(bs, 1n+k, hs, f, vs, Fl.Val.opq{}, b, exact.find(k, bs, Start(bs, Fl.Frame{f, vs}, Fl.Val.opq{}), hs, b, h), ws, x, s),
    sharp(1n+k, bs, Gaps(k, bs, Fl.Frame{f, vs}, hs, vs), f, Values(k, bs, Fl.Frame{f, vs}, hs, vs, 1n), Fl.Val.opq{}, r, p, ws, x, real.same(k, bs, Fl.Frame{f, vs}, hs, vs, ws, x, o, s)))

# the other machine comes to r, and it is like the call v that is found with the holes of the offer
def with.offer(+k: Nat, +bs: List<&2, Fl.Block>, +f: Nt.Fn, +vs: Fl.Val, +hs: Nc.Holes(), +b: Nc.Beside, +h: Exact(k, bs, Start(bs, Fl.Frame{f, vs}, Fl.Val.opq{}), hs, b), +o: A.T(Co.Under(hs, Gaps(k, bs, Fl.Frame{f, vs}, hs, vs), Gaps(k, bs, Fl.Frame{f, vs}, hs, vs))),
  +v: Nc.Beside, +g: Exact(k, bs, Start(bs, Fl.Frame{f, vs}, Fl.Val.opq{}), Gaps(k, bs, Fl.Frame{f, vs}, hs, vs), v), e: Cp.Ends(1n+k, bs, Gaps(k, bs, Fl.Frame{f, vs}, hs, vs), v, f, Values(k, bs, Fl.Frame{f, vs}, hs, vs, 1n), Fl.Val.opq{})) ->
  Enough(k, bs, f, vs, hs, b, made(k, bs, f, vs, hs)):
  match e:
    case Inl{p}:
      (a, _) = p
      +gs = Gaps(k, bs, Fl.Frame{f, vs}, hs, vs)
      +us = Values(k, bs, Fl.Frame{f, vs}, hs, vs, 1n)
      not.both(Enough(k, bs, f, vs, hs, b, made(k, bs, f, vs, hs)), Nc.Holes.are_terms(gs, Fl.Val.con{Fl.Val.opq{}, us}), a, gaps.terms(gs, k, bs, Fl.Frame{f, vs}, hs, vs, under.self(gs, gs)))
    case Inr{c}:
      (+r, (+p, (l, _))) = c
      +gs = Gaps(k, bs, Fl.Frame{f, vs}, hs, vs)
      +us = Values(k, bs, Fl.Frame{f, vs}, hs, vs, 1n)
      (r, (p, (like.core(b, v, r, St.at.core(Fl.State.run(k, bs, Start(bs, Fl.Frame{f, vs}, Fl.Val.opq{})), b, v, exact.at(k, bs, Start(bs, Fl.Frame{f, vs}, Fl.Val.opq{}), hs, b, h), exact.at(k, bs, Start(bs, Fl.Frame{f, vs}, Fl.Val.opq{}), gs, v, g)), l),
        (is.one(bs, 1n+k, gs, f, us, Fl.Val.opq{}, r, p),
          +ws => +x => al => with.real(k, bs, f, vs, hs, b, h, o, r, p, ws, x, A.same.of(hs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{x, ws}, al))))))

def found.v(m: Wa.MB(), h: A.T(St.Is(m))) -> A.Ex(Nc.Beside, x => {m == Some{x} : Wa.MB()}):
  match m:
    case Some{+x}:
      (x, {==})
    case None{}:
      K.ff(A.Ex(Nc.Beside, x => {None{} == Some{x} : Wa.MB()}), h)

def offer.go(+k: Nat, +bs: List<&2, Fl.Block>, +f: Nt.Fn, +vs: Fl.Val, +hs: Nc.Holes(), +b: Nc.Beside, +h: Exact(k, bs, Start(bs, Fl.Frame{f, vs}, Fl.Val.opq{}), hs, b), +o: A.T(Co.Under(hs, Gaps(k, bs, Fl.Frame{f, vs}, hs, vs), Gaps(k, bs, Fl.Frame{f, vs}, hs, vs))),
  +v: Nc.Beside, +g: {Nc.Beside.find(1n+k, bs, Start(bs, Fl.Frame{f, vs}, Fl.Val.opq{}), Gaps(k, bs, Fl.Frame{f, vs}, hs, vs)) == Some{v} : Wa.MB()}) -> Enough(k, bs, f, vs, hs, b, made(k, bs, f, vs, hs)):
  +gs = Gaps(k, bs, Fl.Frame{f, vs}, hs, vs)
  +us = Values(k, bs, Fl.Frame{f, vs}, hs, vs, 1n)
  with.offer(k, bs, f, vs, hs, b, h, o, v, (St.more(k, bs, Start(bs, Fl.Frame{f, vs}, Fl.Val.opq{}), gs, hs, o, exact.not(k, bs, Start(bs, Fl.Frame{f, vs}, Fl.Val.opq{}), hs, b, h)), g),
    ends(bs, 1n+k, gs, f, vs, Fl.Val.opq{}, v, g, us, Fl.Val.opq{}, same.sym(gs, Fl.Val.con{Fl.Val.opq{}, us}, Fl.Val.con{Fl.Val.opq{}, vs}, real.same(k, bs, Fl.Frame{f, vs}, hs, vs, vs, Fl.Val.opq{}, o, A.same.refl(hs, Fl.Val.con{Fl.Val.opq{}, vs})))))

def offer.on(+k: Nat, +bs: List<&2, Fl.Block>, +f: Nt.Fn, +vs: Fl.Val, +hs: Nc.Holes(), +b: Nc.Beside, +h: Exact(k, bs, Start(bs, Fl.Frame{f, vs}, Fl.Val.opq{}), hs, b), +o: A.T(Co.Under(hs, Gaps(k, bs, Fl.Frame{f, vs}, hs, vs), Gaps(k, bs, Fl.Frame{f, vs}, hs, vs))),
  w: A.Ex(Nc.Beside, x => {Nc.Beside.find(1n+k, bs, Start(bs, Fl.Frame{f, vs}, Fl.Val.opq{}), Gaps(k, bs, Fl.Frame{f, vs}, hs, vs)) == Some{x} : Wa.MB()})) -> Enough(k, bs, f, vs, hs, b, made(k, bs, f, vs, hs)):
  (+v, g) = w
  offer.go(k, bs, f, vs, hs, b, h, o, v, g)

# the inner form of the law, for each place whose first value is a hole, and whose holes are values of the frame
def enough(+k: Nat, +bs: List<&2, Fl.Block>, +f: Nt.Fn, +vs: Fl.Val, +hs: Nc.Holes(), +b: Nc.Beside, p: Ok(Pa.Place{Fl.Frame{f, vs}, hs}), +h: Exact(k, bs, Start(bs, Fl.Frame{f, vs}, Fl.Val.opq{}), hs, b)) -> Enough(k, bs, f, vs, hs, b, made(k, bs, f, vs, hs)):
  (z, r) = p
  offer.on(k, bs, f, vs, hs, b, h, gaps.over(hs, k, bs, Fl.Frame{f, vs}, hs, vs, under.self(hs, hs), r),
    found.v(Nc.Beside.find(1n+k, bs, Start(bs, Fl.Frame{f, vs}, Fl.Val.opq{}), Gaps(k, bs, Fl.Frame{f, vs}, hs, vs)),
      gaps.found(k, bs, Fl.Frame{f, vs}, hs, vs, z, exact.not(k, bs, Start(bs, Fl.Frame{f, vs}, Fl.Val.opq{}), hs, b, h),
        is.some(Nc.Beside.find(1n+k, bs, Start(bs, Fl.Frame{f, vs}, Fl.Val.opq{}), hs), b, exact.find(k, bs, Start(bs, Fl.Frame{f, vs}, Fl.Val.opq{}), hs, b, h)))))

def offer.is(m: Wa.MB(), +b: Nc.Beside, +o: Pa.Offer, +t: Pa.Offer, e: {m == Some{b} : Wa.MB()}, h: {Pa.Offer.if(m, o) == Some{t} : Maybe<&2, Pa.Offer>}) -> {o == t : Pa.Offer}:
  match m:
    case Some{_}:
      K.some.inj(Pa.Offer, o, t, h)
    case None{}:
      K.none.some(Nc.Beside, {o == t : Pa.Offer}, b, e)

def law.of(+bs: List<&2, Fl.Block>, +path: Pa.Path, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +k: Nat, +f: Nt.Fn, +vs: Fl.Val, +hs: Nc.Holes(), +b: Nc.Beside, +t: Pa.Offer,
  place: {Pa.Path.fork(bs, path, i, rs) == Some{Pa.Place{Fl.Frame{f, vs}, hs}} : MP()}, +found: {Pa.Place.beside(k, bs, Pa.Place{Fl.Frame{f, vs}, hs}) == Some{b} : Wa.MB()},
  offered: {Pa.Place.offer(k, bs, Pa.Place{Fl.Frame{f, vs}, hs}) == Some{t} : Maybe<&2, Pa.Offer>}) -> Enough(k, bs, f, vs, hs, b, t):
  %offer.is(Pa.Place.beside(k, bs, Pa.Place{Fl.Frame{f, vs}, hs}), b, made(k, bs, f, vs, hs), t, found, offered) : Enough(k, bs, f, vs, hs, b, _)
  enough(k, bs, f, vs, hs, b, path.ok(bs, path, i, rs, Pa.Place{Fl.Frame{f, vs}, hs}, place), beside.exact(k, bs, Fl.Frame{f, vs}, hs, b, found))

def Pa.an_offer_is_enough(bs, path, i, rs, k, f, vs, hs, b, t, place, found, offered):
  law.of(bs, path, i, rs, k, f, vs, hs, b, t, place, found, offered)
