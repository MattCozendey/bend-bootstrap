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

def ok(-b: Bool, -v: Nt.Wd, -w: Nt.Wd, e: K.P2({b == True{} : Bool}, {Some{v} == Some{w} : Maybe<&2, Nt.Wd>})) -> {b == True{} : Bool}:
  (x, _) = e
  x

def it(-b: Bool, -v: Nt.Wd, -w: Nt.Wd, e: K.P2({b == True{} : Bool}, {Some{v} == Some{w} : Maybe<&2, Nt.Wd>})) -> {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}:
  (_, x) = e
  x

def fit(+v: Nt.Wd, +w: Nt.Wd, e: {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}, f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Nt.Wd, v, w, K.some.inj(Nt.Wd, v, w, e)) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}
  f

def u32(u: U32, +p: Pc.Pl, -xs: Pc.Is(), -su: Pc.Els(), -h: U32, -l: U32, -ps: Pc.Is(), -st: Pc.Els(),
  g: Op.Gives(p, xs, su, h, l, ps, 2192, u, st)) ->
  Good(p, xs, su, h, l, ps, Nt.Number.wd(Nt.Number.u32{u}), st):
  match u:
    case U32{_}: (({==}, Unit{}), g)
