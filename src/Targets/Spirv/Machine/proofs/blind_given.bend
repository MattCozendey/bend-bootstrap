# The value of an operation goes into a frame, and no word of the machine or of the links is there
# ===============================================================================================
#
# Given of ../impl.bend writes one word or two of the program, at the place To + PD. Such a place is in the frames: between the words of the machine and the links. So it is not the word j, which is before or behind them.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as No
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../group.bend as G
import ../impl.bend as Ma
import ./marks.bend as Mx
import ./writes.bend as W
import ./areas_run.bend as R
import ./slice_view.bend as Vw
import ./blind.bend as Bl

def Le(+a: Nat, +b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# the place p is before the frames, or not before the word t behind them
def Out(+p: Nat, +t: Nat) -> Data:
  K.P2({N.fits(Nu.n32(), p) == True{} : Bool}, Either<&2, &2, Le(1n+p, 64n), Le(t, p)>)

def differ(+p: Nat, +a: Nat, +t: Nat, +fp: {N.fits(Nu.n32(), p) == True{} : Bool}, o: Either<&2, &2, Le(1n+p, 64n), Le(t, p)>, +ft: {N.fits(Nu.n32(), t) == True{} : Bool}, +l: Le(64n, a), +h: Le(1n+a, t)) -> {U32.is_eq(Gr.U(p), Gr.U(a)) == False{} : Bool}:
  match o:
    case Inl{+q}:
      No.lt.ne(Gr.U(p), Gr.U(a), Vw.u.lt(p, a, fp, N.fits.le(Nu.n32(), a, t, K.lt.weak(a, t, K.le.lt(a, t, h)), ft), K.lt.le.lt(p, 64n, a, K.le.lt(p, 64n, q), l)))
    case Inr{+q}:
      No.eq.sym(Gr.U(a), Gr.U(p), False{}, No.lt.ne(Gr.U(a), Gr.U(p), Vw.u.lt(a, p, N.fits.le(Nu.n32(), a, t, K.lt.weak(a, t, K.le.lt(a, t, h)), ft), fp, K.lt.le.lt(a, t, p, K.le.lt(a, t, h), q))))

def far.of(+s: U32, +p: Nat, +a: Nat, +ne: {U32.is_eq(Gr.U(p), Gr.U(a)) == False{} : Bool}) -> {W.Apart(0, U32.add(s, Gr.U(a)), 0, U32.add(s, Gr.U(p))) == True{} : Bool}:
  R.word.no(0, U32.add(s, Gr.U(a)), 0, U32.add(s, Gr.U(p)), R.never(U32.is_eq(U32.add(s, Gr.U(p)), U32.add(s, Gr.U(a))), g => R.differ(Empty, Gr.U(p), Gr.U(a), R.strip(True{}, s, Gr.U(p), Gr.U(a), No.eq.of(U32.add(s, Gr.U(p)), U32.add(s, Gr.U(a)), g)), ne)))

def far(+s: U32, +p: Nat, +a: Nat, +t: Nat, o: Out(p, t), +ft: {N.fits(Nu.n32(), t) == True{} : Bool}, +l: Le(64n, a), +h: Le(1n+a, t)) -> {W.Apart(0, U32.add(s, Gr.U(a)), 0, U32.add(s, Gr.U(p))) == True{} : Bool}:
  match o:
    case Tuple{+fp, e}:
      far.of(s, p, a, differ(p, a, t, fp, e, ft, l, h))

# Given
# -----

def Two.code() -> Sh.Code:
  Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(2)), Ma.Y(), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(3)), Ma.YH(), Ma.End()))

def Puts.code() -> Sh.Code:
  Ma.Put(0, Ma.V(Ma.U()), Ma.V(Ma.RL()), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(Ma.RH()), Sh.Code.if{Ma.Eq(Ma.V(Ma.Many.var()), Ma.K(2)), Two.code(), Ma.End(), Ma.End()}))

def text() -> {Ma.Given() == Sh.Code.if{Ma.V(Ma.Many.var()), Ma.Let(Ma.U(), Ma.Shl(Ma.Add(Ma.V(Ma.To()), Ma.V(Ma.PD())), 1), Puts.code()), Ma.End(), Ma.End()} : Sh.Code}:
  {==}

def Has(+vs: List<&2, U32>, +i: U32, +x: U32) -> Data:
  {Me.At(U32, vs, i, 0) == Some{x} : Maybe<&2, U32>}

def with.if(q: Bool, +z: U32, +rest: List<&2, U32>, +i: U32, +j: U32, +x: U32, +y: U32, +e: {U32.is_eq(j, i) == q : Bool}, h: {Me.At(U32, Bool.pick(List<&2, U32>, q, Con{x, rest}, Con{z, Me.With(U32, rest, i, U32.inc(j), x)}), i, j) == Some{y} : Maybe<&2, U32>}, k: @+g: {Me.At(U32, Me.With(U32, rest, i, U32.inc(j), x), i, U32.inc(j)) == Some{y} : Maybe<&2, U32>} -> {x == y : U32}) -> {x == y : U32}:
  match q:
    case True{}:
      K.some.inj(U32, x, y, (%e : {Bool.pick(Maybe<&2, U32>, _, Some{x}, Me.At(U32, rest, i, U32.inc(j))) == Some{y} : Maybe<&2, U32>}; h))
    case False{}:
      k((%e : {Bool.pick(Maybe<&2, U32>, _, Some{z}, Me.At(U32, Me.With(U32, rest, i, U32.inc(j), x), i, U32.inc(j))) == Some{y} : Maybe<&2, U32>}; h))

# the value of a variable that was just set
def with.at(xs: List<&2, U32>, +i: U32, +j: U32, +x: U32, +y: U32, h: {Me.At(U32, Me.With(U32, xs, i, j, x), i, j) == Some{y} : Maybe<&2, U32>}) -> {x == y : U32}:
  match xs:
    case Nil{}:
      K.none.some(U32, {x == y : U32}, y, h)
    case Con{+z, +rest}:
      with.if(U32.is_eq(j, i), z, rest, i, j, x, y, {==}, h, g => with.at(rest, i, U32.inc(j), x, y, g))

# the word Ma.U() + c is a word of the frames
def spot(+c: Nat, +e: Sh.Exp, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +s: U32, +i: Nat, +p: Nat, +t: Nat, +v: U32, +b: Has(vs, G.Base(), s), +u: {Me.Exp.eval(Mx.X(e), n, vs, m) == Some{Gr.U(Nat.add(i, c))} : Maybe<&2, U32>}, o: Out(p, t), +ft: {N.fits(Nu.n32(), t) == True{} : Bool}, +l: Le(64n, Nat.add(i, c)), +h: Le(1n+Nat.add(i, c), t),
  +q: {Me.Exp.eval(G.Group.index(0, Mx.X(e)), n, vs, m) == Some{v} : Maybe<&2, U32>}) -> {W.Apart(0, v, 0, U32.add(s, Gr.U(p))) == True{} : Bool}:
  %K.some.inj(U32, U32.add(s, Gr.U(Nat.add(i, c))), v, Equal.trans(Maybe<&2, U32>, Some{U32.add(s, Gr.U(Nat.add(i, c)))}, Me.Exp.eval(G.Group.index(0, Mx.X(e)), n, vs, m), Some{v},
    (%Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Base(), 0), Some{s}, b) : {Some{U32.add(s, Gr.U(Nat.add(i, c)))} == Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(Mx.X(e), n, vs, m), b => Me.Bin.eval(Sh.Bin.add{}, a, b))) : Maybe<&2, U32>};
     %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(Mx.X(e), n, vs, m), Some{Gr.U(Nat.add(i, c))}, u) : {Some{U32.add(s, Gr.U(Nat.add(i, c)))} == Maybe.bind(&2, U32, U32, _, b => Me.Bin.eval(Sh.Bin.add{}, s, b)) : Maybe<&2, U32>}; {==}), q)) : {W.Apart(0, _, 0, U32.add(s, Gr.U(p))) == True{} : Bool}
  far(s, p, Nat.add(i, c), t, o, ft, l, h)
