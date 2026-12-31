# After a jump no late result is noted
# ====================================
#
# Late.var is 1 when a call that this lane runs has its result. Before a jump that goes on in a known function, with nothing taken and no failure, Late looks for that result (Before.lates.law of ./lanes_jumps.bend),
# and it begins with 0 in Late.var. LEMMA after: so it is 0 then. LEMMA run: no code of a turn puts anything but 0 there, so it stays 0 up to the end of the turn (LEMMA turn).
# LEMMA before: a turn that is not of the kind lates had 0 there before.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as Uu
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# Code that puts only 0 in a variable
# -----------------------------------

def Zero(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{x}:
      U32.is_eq(x, 0)
    case _:
      False{}

def Only(c: Sh.Code, +w: U32) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{x, e, d}:
      (Bool.not(U32.is_eq(x, w)) || Zero(e)) && Only(d, w)
    case Sh.Code.put{_, _, _, d}:
      Only(d, w)
    case Sh.Code.if{_, a, b, d}:
      Only(a, w) && (Only(b, w) && Only(d, w))
    case Sh.Code.switch{_, cs, d}:
      Only(cs, w) && Only(d, w)
    case Sh.Code.case{a, rest}:
      Only(a, w) && Only(rest, w)

def Has(+w: U32, +vs: List<&2, U32>) -> Data:
  S.Vars.has(vs, w, 0)

def zero.k(+x: U32, +y: U32, h: Yes(U32.is_eq(x, 0)), g: {Some{x} == Some{y} : Maybe<&2, U32>}) -> {y == 0 : U32}:
  Equal.trans(U32, y, x, 0, Equal.sym(U32, x, y, K.some.inj(U32, x, y, g)), Uu.u32.eq(x, 0, h))

def zero.of(e: Sh.Exp, +vs: List<&2, U32>, +v: Mm.Buffers, +y: U32, h: Yes(Zero(e)), g: {Me.Exp.eval(e, 0, vs, v) == Some{y} : Maybe<&2, U32>}) -> {y == 0 : U32}:
  match e h g:
    case Sh.Exp.k{+x} h g:
      zero.k(x, y, h, g)
    case Sh.Exp.var{_} h _:
      K.ff({y == 0 : U32}, h)
    case Sh.Exp.at{_, _} h _:
      K.ff({y == 0 : U32}, h)
    case Sh.Exp.op{_, _, _} h _:
      K.ff({y == 0 : U32}, h)
    case Sh.Exp.ones{_} h _:
      K.ff({y == 0 : U32}, h)
    case Sh.Exp.pick{_, _, _} h _:
      K.ff({y == 0 : U32}, h)
    case Sh.Exp.lane{} h _:
      K.ff({y == 0 : U32}, h)

# a variable that is there takes the value that it is given
def with.same(+vs: List<&2, U32>, +w: U32, +y: U32, h: Has(w, vs)) -> {Me.At(U32, Me.With(U32, vs, w, 0, y), w, 0) == Some{y} : Maybe<&2, U32>}:
  Le.with.same(vs, w, 0, y, (%Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, w, 0), Some{0}, h) : Le.Yes(Maybe.is_some(&2, U32, _)); {==}))

def set(b: Bool, +x: U32, +w: U32, +e: Sh.Exp, +vs: List<&2, U32>, +v: Mm.Buffers, +y: U32, +q: {U32.is_eq(x, w) == b : Bool}, ok: Yes(Bool.not(b) || Zero(e)), g: {Me.Exp.eval(e, 0, vs, v) == Some{y} : Maybe<&2, U32>}, h: Has(w, vs)) -> Has(w, Me.With(U32, vs, x, 0, y)):
  match b:
    case True{}:
      %Equal.sym(U32, x, w, Uu.u32.eq(x, w, q)) : Has(w, Me.With(U32, vs, _, 0, y))
      Equal.trans(Maybe<&2, U32>, Me.At(U32, Me.With(U32, vs, w, 0, y), w, 0), Some{y}, Some{0}, with.same(vs, w, y, h), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, y, 0, zero.of(e, vs, v, y, ok, g)))
    case False{}:
      Equal.trans(Maybe<&2, U32>, Me.At(U32, Me.With(U32, vs, x, 0, y), w, 0), Me.At(U32, vs, w, 0), Some{0}, Sc.with.other(vs, x, 0, y, w, q), h)

def fork(b: Bool, +w: U32, +A: R.End(), +B: R.End(), +s: Me.St, run: {Bool.pick(R.End(), b, A, B) == Some{s} : R.End()}, f: {A == Some{s} : R.End()} -> Has(w, C.St.vs(s)), g: {B == Some{s} : R.End()} -> Has(w, C.St.vs(s))) -> Has(w, C.St.vs(s)):
  match b:
    case True{}:
      f(run)
    case False{}:
      g(run)

# LEMMA
def run(c: Sh.Code, +k: U32, +i: U32, +w: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +s: Me.St, +ok: Yes(Only(c, w)), +h: Has(w, vs), +r0: {R.Run(c, k, i, vs, v) == Some{s} : R.End()}) -> Has(w, C.St.vs(s)):
  match c:
    case Sh.Code.end{}:
      %K.some.inj(Me.St, Me.St{vs, v}, s, r0) : Has(w, C.St.vs(_))
      h
    case Sh.Code.set{+x, +e, +d}:
      X.given(U32, Me.St, Has(w, C.St.vs(s)), Me.Exp.eval(e, 0, vs, v), y => R.Run(d, k, i, Me.With(U32, vs, x, 0, y), v), s, r0, +y => p => r =>
        run(d, k, i, w, Me.With(U32, vs, x, 0, y), v, s, K.and.r(Bool.not(U32.is_eq(x, w)) || Zero(e), Only(d, w), ok), set(U32.is_eq(x, w), x, w, e, vs, v, y, {==}, K.and.l(Bool.not(U32.is_eq(x, w)) || Zero(e), Only(d, w), ok), p, h), r))
    case Sh.Code.put{+b, +a, +e, +d}:
      X.given(U32, Me.St, Has(w, C.St.vs(s)), Me.Exp.eval(a, 0, vs, v), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => R.Run(d, k, i, vs, cs))), s, r0, j => p => r =>
        X.given(U32, Me.St, Has(w, C.St.vs(s)), Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => R.Run(d, k, i, vs, cs)), s, r, x => p2 => r2 =>
          X.given(Mm.Buffers, Me.St, Has(w, C.St.vs(s)), Me.Write(v, b, j, x), cs => R.Run(d, k, i, vs, cs), s, r2, cs => q => r3 => run(d, k, i, w, vs, cs, s, ok, h, r3))))
    case Sh.Code.if{+t, +a, +b, +d}:
      +ok2 = K.and.r(Only(a, w), Only(b, w) && Only(d, w), ok)
      X.given(U32, Me.St, Has(w, C.St.vs(s)), Me.Exp.eval(t, 0, vs, v), z => R.Then(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), d, k, i), s, r0, z => p => r =>
        C.ran(Has(w, C.St.vs(s)), Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), ws => ds => R.Run(d, k, i, ws, ds), s, r, ws => u => q => r2 =>
          run(d, k, i, w, ws, u, s, K.and.r(Only(b, w), Only(d, w), ok2), fork(U32.is_ne(z, 0), w, R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v), Me.St{ws, u}, q,
            ha => run(a, k, i, w, vs, v, Me.St{ws, u}, K.and.l(Only(a, w), Only(b, w) && Only(d, w), ok), h, ha), hb => run(b, k, i, w, vs, v, Me.St{ws, u}, K.and.l(Only(b, w), Only(d, w), ok2), h, hb)), r2)))
    case Sh.Code.switch{+e, +cs, +d}:
      X.given(U32, Me.St, Has(w, C.St.vs(s)), Me.Exp.eval(e, 0, vs, v), z => R.Then(R.Run(cs, z, 0, vs, v), d, k, i), s, r0, z => p => r =>
        C.ran(Has(w, C.St.vs(s)), R.Run(cs, z, 0, vs, v), ws => ds => R.Run(d, k, i, ws, ds), s, r, ws => u => q => r2 =>
          run(d, k, i, w, ws, u, s, K.and.r(Only(cs, w), Only(d, w), ok), run(cs, z, 0, w, vs, v, Me.St{ws, u}, K.and.l(Only(cs, w), Only(d, w), ok), h, q), r2)))
    case Sh.Code.case{+a, +rest}:
      fork(U32.is_eq(i, k), w, R.Run(a, k, i, vs, v), R.Run(rest, k, U32.inc(i), vs, v), s, r0, ha => run(a, k, i, w, vs, v, s, K.and.l(Only(a, w), Only(rest, w), ok), h, ha),
        hb => run(rest, k, U32.inc(i), w, vs, v, s, K.and.r(Only(a, w), Only(rest, w), ok), h, hb))

# The code of a turn
# ------------------

# LEMMA
def turn(+vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, h: S.Vars.has(vs, G.Late.var(), 0), e: J.Runs(G.Group.turn(), vs, v, ws, u)) -> S.Vars.has(ws, G.Late.var(), 0):
  run(G.Group.turn(), 0, 0, G.Late.var(), vs, v, Me.St{ws, u}, {==}, h, e)

def jumps(+vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, h: S.Vars.has(vs, G.Late.var(), 0), e: J.Runs(G.Jumps(), vs, v, ws, u)) -> S.Vars.has(ws, G.Late.var(), 0):
  run(G.Jumps(), 0, 0, G.Late.var(), vs, v, Me.St{ws, u}, {==}, h, e)

def Next(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.set{_, _, d}:
      d
    case _:
      Ma.End()

def late(+ds: List<&2, U32>, +u: Mm.Buffers, +es: List<&2, U32>, +w: Mm.Buffers, +r: Le.Room(ds), e: J.Runs(G.Late(), ds, u, es, w)) -> S.Vars.has(es, G.Late.var(), 0):
  run(Next(G.Late()), 0, 0, G.Late.var(), Me.With(U32, ds, G.Late.var(), 0, 0), u, Me.St{es, w}, {==}, Le.knows([Le.Known{G.Late.var(), 0}], ds, G.Late.var(), 0, r, {==}, {==}), e)

# Before the jump
# ---------------

# a jump to a known function goes on: the first bit of Goes
def goes.bit(y: U32) -> Yes(U32.is_ne(Bool.to_u32(Uu.Bit(U32.or(1, y))), 0)):
  match y:
    case U32{WCon{b, w}}:
      {==}

def goes(+y: U32) -> Yes(U32.is_ne(U32.and(U32.or(1, y), 1), 0)):
  %Equal.sym(U32, U32.and(U32.or(1, y), 1), Bool.to_u32(Uu.Bit(U32.or(1, y))), Uu.and.one(U32.or(1, y))) : Yes(U32.is_ne(_, 0))
  goes.bit(y)

def zero.lates(+gs: U32) -> {J.Jump.lates(gs, 0, 0, 0) == False{} : Bool}:
  %Equal.sym(U32, U32.and(gs, 0), 0, Hf.u32.and.zero(gs)) : {U32.is_ne(_, 0) == False{} : Bool}
  {==}

def nothing(+gs: U32, +es: List<&2, U32>, +w: Mm.Buffers, +ds: List<&2, U32>, +u: Mm.Buffers, hp: S.Vars.has(ds, G.Late.var(), 0), e: J.Runs(J.Late.code(J.Jump.lates(gs, 0, 0, 0)), ds, u, es, w)) -> S.Vars.has(es, G.Late.var(), 0):
  +g = {(%zero.lates(gs) : J.Runs(J.Late.code(_), ds, u, es, w); e) : J.Runs(Ma.End(), ds, u, es, w)}
  run(Ma.End(), 0, 0, G.Late.var(), ds, u, Me.St{es, w}, {==}, hp, g)

def lates.of(+gs: U32, +p: U32, +es: List<&2, U32>, +w: Mm.Buffers, +ds: List<&2, U32>, +u: Mm.Buffers, +r: Le.Room(ds), +one: {U32.is_ne(U32.and(gs, 1), 0) == True{} : Bool}, hp: S.Vars.has(ds, G.Late.var(), p), a: Gc.Alt({p == 0 : U32}, {p == 1 : U32}), e: J.Runs(J.Late.code(J.Jump.lates(gs, 0, 0, p)), ds, u, es, w)) ->
  S.Vars.has(es, G.Late.var(), 0):
  match a:
    case Inl{+z}:
      nothing(gs, es, w, ds, u, (%z : S.Vars.has(ds, G.Late.var(), _); hp), (%z : J.Runs(J.Late.code(J.Jump.lates(gs, 0, 0, _)), ds, u, es, w); e))
    case Inr{+z}:
      late(ds, u, es, w, r, (%one : J.Runs(J.Late.code(_), ds, u, es, w); %z : J.Runs(J.Late.code(J.Jump.lates(gs, 0, 0, _)), ds, u, es, w); e))

# LEMMA. gs, p: Goes and Late.var after the way of the jump, with nothing taken and no failure; es, w: at the end of Before
def after(+ds: List<&2, U32>, +u: Mm.Buffers, +es: List<&2, U32>, +w: Mm.Buffers, +y: U32, +p: U32, +r: Le.Room(ds), hp: S.Vars.has(ds, G.Late.var(), p), a: Gc.Alt({p == 0 : U32}, {p == 1 : U32}), e: J.Runs(J.Late.code(J.Jump.lates(U32.or(1, y), 0, 0, p)), ds, u, es, w)) -> S.Vars.has(es, G.Late.var(), 0):
  lates.of(U32.or(1, y), p, es, w, ds, u, r, goes(y), hp, a, e)

def not.ne(b: Bool, e: {Bool.not(b) == False{} : Bool}) -> Yes(b):
  match b:
    case True{}:
      {==}
    case False{}:
      K.ft(Yes(False{}), e)

def before.of(b: Bool, +x: U32, e: {U32.is_ne(x, 0) == b : Bool}, h: {(b && True{}) == False{} : Bool}) -> {x == 0 : U32}:
  match b:
    case True{}:
      K.ft({x == 0 : U32}, h)
    case False{}:
      Uu.u32.eq(x, 0, not.ne(U32.is_eq(x, 0), e))

# LEMMA. When Late.var is 0 at the end of Before, and the turn is not of the kind lates, it was 0 before it: x and z are its values, as Deed.after of ./lanes_lane.bend reads them
def before(+x: U32, +z: U32, +e: {z == 0 : U32}, h: {(U32.is_ne(x, 0) && Bool.not(U32.is_ne(z, 0))) == False{} : Bool}) -> {x == 0 : U32}:
  before.of(U32.is_ne(x, 0), x, {==}, (%e : {(U32.is_ne(x, 0) && Bool.not(U32.is_ne(_, 0))) == False{} : Bool}; h))
