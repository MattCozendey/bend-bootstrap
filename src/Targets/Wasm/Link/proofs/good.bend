# Link: what an operation gives
# =============================
#
# Good(p, xs, su, h, l, ps, w, st): the word w has 64 bits, and the code xs leaves them. The
# word that Native gives for an operation is the one that it computes, when it fits (calc).

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ./rel.bend as Re
import ./place.bend as Pc
import ./sim_op.bend as Op

def Good(+p: Pc.Pl, -xs: Pc.Is(), -su: Pc.Els(), -h: U32, -l: U32, -ps: Pc.Is(), +w: Nt.Wd, -st: Pc.Els()) -> Data:
  K.P2(Re.Ok(Pc.Pl.n(p), w), Op.Gives(p, xs, su, h, l, ps, Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w), st))

def of(+p: Pc.Pl, -xs: Pc.Is(), -su: Pc.Els(), -h: U32, -l: U32, -ps: Pc.Is(), -st: Pc.Els(), +v: Nt.Wd, +w: Nt.Wd, e: {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}, g: Good(p, xs, su, h, l, ps, v, st)) -> Good(p, xs, su, h, l, ps, w, st):
  %K.some.inj(Nt.Wd, v, w, e) : Good(p, xs, su, h, l, ps, _, st)
  g

# other halves
def with(-p: Pc.Pl, -xs: Pc.Is(), -su: Pc.Els(), -h: U32, -l: U32, -ps: Pc.Is(), -st: Pc.Els(), +w: Nt.Wd, -a: U32, -b: U32, k: Re.Ok(Pc.Pl.n(p), w), ea: {a == Re.Hi(Pc.Pl.n(p), w) : U32}, eb: {b == Re.Lw(Pc.Pl.n(p), w) : U32}, g: Op.Gives(p, xs, su, h, l, ps, a, b, st)) -> Good(p, xs, su, h, l, ps, w, st):
  (k, Op.as(p, xs, su, h, l, ps, st, a, b, Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w), ea, eb, g))

# the halves of a word that the code takes
def one(-G: U32 -> U32 -> Data, +hx: U32, +lx: U32, +a: U32, +b: U32, q: K.P2({hx == a : U32}, {lx == b : U32}), g: G(a, b)) -> G(hx, lx):
  (ea, eb) = q
  %Equal.sym(U32, hx, a, ea) : G(_, lx)
  %Equal.sym(U32, lx, b, eb) : G(a, _)
  g

# What fits
# ---------

def take(b: Bool, -v: Nt.Wd, -w: Nt.Wd, e: {Nt.Op.fit(b, v) == Some{w} : Maybe<&2, Nt.Wd>}) -> K.P2({b == True{} : Bool}, {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}):
  match b:
    case True{}:
      ({==}, e)
    case False{}:
      K.none.some(Nt.Wd, K.P2({False{} == True{} : Bool}, {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}), w, e)

def ok(-b: Bool, -v: Nt.Wd, -w: Nt.Wd, e: K.P2({b == True{} : Bool}, {Some{v} == Some{w} : Maybe<&2, Nt.Wd>})) -> {b == True{} : Bool}:
  (x, _) = e
  x

def it(-b: Bool, -v: Nt.Wd, -w: Nt.Wd, e: K.P2({b == True{} : Bool}, {Some{v} == Some{w} : Maybe<&2, Nt.Wd>})) -> {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}:
  (_, x) = e
  x

def same(v: Nt.Wd, -w: Nt.Wd, e: {Nt.Wd.fit(v) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}:
  match v:
    case Nt.Wd.ptr{+t, +d, +a, +uw654}:
      it(Nt.Nat.fits8(a), Nt.Wd.ptr{t, d, a, uw654}, w, take(Nt.Nat.fits8(a), Nt.Wd.ptr{t, d, a, uw654}, w, e))
    case Nt.Wd.ctor{_}:
      e
    case Nt.Wd.odd{_}:
      e
    case Nt.Wd.lab{_}:
      e
    case Nt.Wd.rfl{}:
      e
    case Nt.Wd.opq{}:
      e
    case Nt.Wd.nil{}:
      e
    case Nt.Wd.nat{+c}:
      it(Nt.Nat.fits(c), Nt.Wd.nat{c}, w, take(Nt.Nat.fits(c), Nt.Wd.nat{c}, w, e))
    case Nt.Wd.word{+c, +x0}:
      it(Nat.is_le(c, 32n), Nt.Wd.word{c, x0}, w, take(Nat.is_le(c, 32n), Nt.Wd.word{c, x0}, w, e))
    case Nt.Wd.u32{_}:
      e
    case Nt.Wd.fun{_}:
      e
    case Nt.Wd.exp{_}:
      e
    case Nt.Wd.none{}:
      e
    case Nt.Wd.hdr{_, _}:
      e
    case Nt.Wd.fwd{+a}:
      it(Nt.Nat.fits8(a), Nt.Wd.fwd{a}, w, take(Nt.Nat.fits8(a), Nt.Wd.fwd{a}, w, e))
    case Nt.Wd.adr{+a}:
      it(Nt.Nat.fits(a), Nt.Wd.adr{a}, w, take(Nt.Nat.fits(a), Nt.Wd.adr{a}, w, e))
    case Nt.Wd.num{+c}:
      it(Nt.Nat.fits(c), Nt.Wd.num{c}, w, take(Nt.Nat.fits(c), Nt.Wd.num{c}, w, e))
    case Nt.Wd.slot{+a, +c}:
      it(Nt.Nat.fits8(a) && Nt.Nat.fits(c), Nt.Wd.slot{a, c}, w, take(Nt.Nat.fits8(a) && Nt.Nat.fits(c), Nt.Wd.slot{a, c}, w, e))
    case Nt.Wd.raw{_}:
      e
    case Nt.Wd.flat{_, _}:
      e
    case Nt.Wd.arr{+ax, +sx, +kx, +uw655}:
      it(Nt.Nat.fits8(ax) && Nt.Flat.fits(sx, kx), Nt.Wd.arr{ax, sx, kx, uw655}, w, take(Nt.Nat.fits8(ax) && Nt.Flat.fits(sx, kx), Nt.Wd.arr{ax, sx, kx, uw655}, w, e))

def calc.if(c: Maybe<&2, Nt.Wd>, +w: Nt.Wd, e: {Maybe.bind(&2, Nt.Wd, Nt.Wd, c, x => Nt.Wd.fit(x)) == Some{w} : Maybe<&2, Nt.Wd>}) -> K.P2({c == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}):
  match c:
    case Some{+v}:
      +ee = {e : {Nt.Wd.fit(v) == Some{w} : Maybe<&2, Nt.Wd>}}
      +s = {same(v, w, ee) : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      (s, (%K.some.inj(Nt.Wd, v, w, s) : {Nt.Wd.fit(_) == Some{w} : Maybe<&2, Nt.Wd>}; ee : {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}))
    case None{}:
      K.none.some(Nt.Wd, K.P2({None{} == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}), w, e)

def calc(+o: Nt.Op, +x: Nt.Wd, +y: Nt.Wd, +w: Nt.Wd, e: {Nt.Op.run(o, x, y) == Some{w} : Maybe<&2, Nt.Wd>}) -> K.P2({Nt.Op.calc(o, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}):
  calc.if(Nt.Op.calc(o, x, y), w, e)

def fit(+v: Nt.Wd, +w: Nt.Wd, e: {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}, f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Nt.Wd, v, w, K.some.inj(Nt.Wd, v, w, e)) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}
  f
