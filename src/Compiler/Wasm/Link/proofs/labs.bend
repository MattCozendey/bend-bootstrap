# Link: the labels and constants of an expression
# ===============================================
#
# Labs: the program uses each label that the code of an expression names. const: the code
# of a constant pushes the halves of its word (Re.Hi, Re.Lw).

import Base
import ../../../../Book/impl.bend as Bk
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/fixed.bend as Fx
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./place.bend as Pc
import ./good.bend as Go
import ./limit.bend as Li
import ./uses.bend as Us
import ../../shared/proofs/code.bend as C
import ./low.bend as Lo

# Labels
# ------

def Opt(b: Bool, A: Data) -> Data:
  match b:
    case True{}:
      A
    case False{}:
      Unit

def Cell.labs(+n: Nu.Nums, t: Nt.Cell) -> Data:
  match t:
    case Nt.Cell.ctor{+k, _}:
      Nu.Used(n, k)
    case _:
      Unit

def Wd.labs(+n: Nu.Nums, w: Nt.Wd) -> Data:
  match w:
    case Nt.Wd.ptr{t, _, _, _}:
      Cell.labs(n, t)
    case Nt.Wd.ctor{+k}:
      Nu.Used(n, k)
    case Nt.Wd.odd{+k}:
      Nu.Used(n, k)
    case Nt.Wd.lab{+k}:
      Nu.Used(n, k)
    case _:
      Unit

# the program uses each label that the code of e names
def Labs(e: Nt.Exp, +n: Nu.Nums) -> Data:
  match e:
    case Nt.Exp.imm{w}:
      Wd.labs(n, w)
    case Nt.Exp.load{x, _}:
      Labs(x, n)
    case Nt.Exp.field{+k, x, +i}:
      K.P2(Labs(x, n), Us.Knows(Em.Field.put(Nt.Special.of(k), i, 0, Nil{}), n))
    case Nt.Exp.byte{x, y}:
      K.P2(Labs(x, n), Labs(y, n))
    case Nt.Exp.op{+o, x, y}:
      K.P2(Labs(x, n), K.P2(Us.Knows(Em.Op.mid(o, Nil{}), n), Opt(Nt.Op.is_two(o), Labs(y, n))))
    case Nt.Exp.if{+o, x, y, a, b}:
      K.P2(Labs(x, n), K.P2(Us.Knows(Em.Test.mid(o, 0, Nil{}), n), K.P2(Opt(Em.Test.is_two(o), Labs(y, n)), K.P2(Us.Knows(Em.Test.fin(o, 0, Nil{}), n), K.P2(Labs(a, n), Labs(b, n))))))
    case _:
      Unit

# Constants
# ---------

def some.fit(m: Maybe<&2, Nt.Wd>, +w: Nt.Wd, e: {Nt.Wd.fit(w) == m : Maybe<&2, Nt.Wd>}, h: {Maybe.is_some(&2, Nt.Wd, m) == True{} : Bool}) -> {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}:
  match m:
    case Some{+x}:
      +ee = {e : {Nt.Wd.fit(w) == m : Maybe<&2, Nt.Wd>}}
      Equal.trans(Maybe<&2, Nt.Wd>, Nt.Wd.fit(w), m, Some{w}, ee, Equal.sym(Maybe<&2, Nt.Wd>, Some{w}, m, Go.same(w, x, ee)))
    case None{}:
      K.ff({Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, h)

def ptr.fit(-t: Nt.Cell, -d: Bool, -u: Bool, +a: Nat, h: {Nt.Nat.fits8(a) == True{} : Bool}) -> {Nt.Wd.fit(Nt.Wd.ptr{t, d, a, u}) == Some{Nt.Wd.ptr{t, d, a, u}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Nt.Nat.fits8(a), True{}, h) : {Nt.Op.fit(_, Nt.Wd.ptr{t, d, a, u}) == Some{Nt.Wd.ptr{t, d, a, u}} : Maybe<&2, Nt.Wd>}
  {==}

# a word that a code may have
def const.ok(w: Nt.Wd, +n: Nu.Nums, h: {Nt.Wd.is_const(w) == True{} : Bool}, g: Wd.labs(n, w)) -> Re.Ok(n, w):
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw820}:
      +hh = {h : {Nat.is_lt(0n, c) && Nat.is_lt(c, 16n) && Nt.Nat.fits8(a) == True{} : Bool}}
      (ptr.fit(Nt.Cell.ctor{k, c}, d, uw820, a, K.and.r(Nat.is_lt(0n, c) && Nat.is_lt(c, 16n), Nt.Nat.fits8(a), hh)), (g, (K.and.l(Nat.is_lt(0n, c), Nat.is_lt(c, 16n), K.and.l(Nat.is_lt(0n, c) && Nat.is_lt(c, 16n), Nt.Nat.fits8(a), hh)), K.and.r(Nat.is_lt(0n, c), Nat.is_lt(c, 16n), K.and.l(Nat.is_lt(0n, c) && Nat.is_lt(c, 16n), Nt.Nat.fits8(a), hh)))))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw821}:
      (some.fit(Nt.Wd.fit(w), w, {==}, h), Unit{})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw822}:
      (some.fit(Nt.Wd.fit(w), w, {==}, h), Unit{})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw823}:
      (some.fit(Nt.Wd.fit(w), w, {==}, h), Unit{})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw824}:
      (some.fit(Nt.Wd.fit(w), w, {==}, h), Unit{})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw825}:
      (some.fit(Nt.Wd.fit(w), w, {==}, h), Unit{})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw826}:
      (some.fit(Nt.Wd.fit(w), w, {==}, h), Unit{})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw827}:
      (some.fit(Nt.Wd.fit(w), w, {==}, h), Unit{})
    case Nt.Wd.ctor{_}:
      ({==}, g)
    case Nt.Wd.odd{_}:
      ({==}, g)
    case Nt.Wd.lab{_}:
      ({==}, g)
    case Nt.Wd.rfl{}:
      ({==}, Unit{})
    case Nt.Wd.opq{}:
      ({==}, Unit{})
    case Nt.Wd.nil{}:
      ({==}, Unit{})
    case Nt.Wd.nat{+c}:
      (some.fit(Nt.Wd.fit(w), w, {==}, h), Unit{})
    case Nt.Wd.word{+c, +x0}:
      (some.fit(Nt.Wd.fit(w), w, {==}, h), Unit{})
    case Nt.Wd.u32{_}:
      ({==}, Unit{})
    case Nt.Wd.fun{_}:
      ({==}, Unit{})
    case Nt.Wd.exp{_}:
      ({==}, Unit{})
    case Nt.Wd.none{}:
      ({==}, Unit{})
    case Nt.Wd.hdr{+c, +f}:
      ({==}, Li.head(c, f, h))
    case Nt.Wd.fwd{+a}:
      (some.fit(Nt.Wd.fit(w), w, {==}, h), Unit{})
    case Nt.Wd.adr{+a}:
      (some.fit(Nt.Wd.fit(w), w, {==}, h), Unit{})
    case Nt.Wd.num{+c}:
      (some.fit(Nt.Wd.fit(w), w, {==}, h), Unit{})
    case Nt.Wd.slot{_, _}:
      K.ff(Re.Ok(n, w), h)
    case Nt.Wd.raw{_}:
      K.ff(Re.Ok(n, w), h)
    case Nt.Wd.flat{_, _}:
      K.ff(Re.Ok(n, w), h)
    case Nt.Wd.arr{_, _, _, _}:
      K.ff(Re.Ok(n, w), h)

# the code of the function f, in a word of the high half hi
def ref(f: Nt.Fn, +hi: U32, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) ->
  Pc.Runs(p, Em.Ref.put(hi, f, ps), st, h, l, ps, Con{Fg.El.w{Re.As.hi(Lo.Low.code(Em.Ref.put(hi, f, Nil{}), Pc.Pl.n(p))), Re.As.lo(Lo.Low.code(Em.Ref.put(hi, f, Nil{}), Pc.Pl.n(p)))}, st}):
  match f:
    case Nt.Fn.def{+s, +k, +u}:
      Pc.frag(p, Em.Ref.put(hi, f, ps), ps, [Fg.Fr.as{C.As.low{hi, Fx.Cut(Nu.Fun(Pc.Pl.n(p), s, k, u))}}], st, h, l, Con{Fg.El.w{hi, Fx.Cut(Nu.Fun(Pc.Pl.n(p), s, k, u))}, st}, h, l, r, {==}, {==})
    case Nt.Fn.rt{+u}:
      Pc.frag(p, Em.Ref.put(hi, f, ps), ps, [Fg.Fr.as{C.As.i64{hi, U32.from_nat(u)}}], st, h, l, Con{Fg.El.w{hi, U32.from_nat(u)}, st}, h, l, r, {==}, {==})

# the code of a constant pushes its halves
def const(w: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Pc.Runs(p, Em.Wd.put(w, ps), st, h, l, ps, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}):
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, False{}}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.ten{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, True{}}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.ten{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, False{}}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.i64{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, True{}}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.i64{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, False{}}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.i64{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, True{}}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.i64{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, False{}}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.i64{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, True{}}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.i64{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, False{}}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.i64{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, True{}}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.i64{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, False{}}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.i64{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, True{}}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.i64{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, False{}}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.i64{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, True{}}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.i64{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, False{}}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.i64{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, True{}}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.i64{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.ctor{+k}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.ten{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.odd{+k}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.ten{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.lab{+k}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.low{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.rfl{}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.i64{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.opq{}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.i64{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.nil{}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.i64{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.nat{+c}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.i64{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.word{+c, +x0}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.i64{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.u32{+x0}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.i64{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.fun{+f}:
      ref(f, Em.Hi(10, 0), p, ps, st, h, l, r)
    case Nt.Wd.exp{+f}:
      ref(f, Em.Hi(11, 0), p, ps, st, h, l, r)
    case Nt.Wd.none{}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.mask{C.Mask.ones{}}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.hdr{+c, +f}:
      ref(f, Em.Hi(Em.Kind.hdr(c), 0), p, ps, st, h, l, r)
    case Nt.Wd.fwd{+a}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.i64{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.adr{+a}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.i64{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.num{+c}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.i64{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.slot{+a, +c}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.i64{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.raw{+bs}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.i64{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.flat{+ws, +pg}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.i64{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.arr{+ax, +sx, +kx, False{}}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.i64{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
    case Nt.Wd.arr{+ax, +sx, +kx, True{}}:
      Pc.frag(p, Em.Wd.put(w, ps), ps, [Fg.Fr.as{C.As.i64{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}}], st, h, l, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w), Re.Lw(Pc.Pl.n(p), w)}, st}, h, l, r, {==}, {==})
