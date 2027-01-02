# Link: the code of a test does what the test says
# ================================================
#
# One lemma for each test: when Native says b, the code of the test leaves b on the stack.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./tag.bend as Tg
import ./rel.bend as Re
import ./look.bend as Lk
import ./range.bend as Ra
import ./kinds.bend as Kd
import ./flat.bend as Ft
import ./place.bend as Pc
import ./short.bend as Sh
import ./seen.bend as Se
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/word.bend as Wor
import ../../shared/proofs/code.bend as Cod
import ../../../../Wasm/shared/shared/syntax.bend as Syn

# Tests of the kind
# -----------------


# Tests of flags
# --------------

def data(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.data{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.data{}, y, n, hx, lx, b, rx, e)
  +t = Se.tagged(x, Nt.Test.data{}, y, b, {==}, e)
  +k = Se.Whole.ok(n, x, hx, lx, w)
  +a = U321.Bit(U32.shrn(hx, 4n))
  +c = Lk.Bit.flags(x)
  %Equal.trans(Bool, a, c, b, (%Equal.sym(U32, hx, Lk.hi.kind(n, x), Se.high(n, x, hx, lx, w, t)) : {U321.Bit(U32.shrn(_, 4n)) == c : Bool};
      Tg.both(Lk.Wd.kind(n, x), Lk.Wd.flags(x), x2 => y => {U321.Bit(U32.shrn(Em.Hi(x2, y), 4n)) == U321.Bit(U32.shrn(y, 4n)) : Bool}, Lk.few(x, n, m, k), Lk.seven(x, n, k), a => g => (%Equal.sym(U32, Em.Hi(Tg.Kd(a), Tg.Fl(g)), Tg.Tag(a, g), Tg.hi.tag(a, g)) : {U321.Bit(U32.shrn(_, 4n)) == U321.Bit(U32.shrn(Tg.Fl(g), 4n)) : Bool}; Tg.tag.data(a, g) : {U321.Bit(U32.shrn(Em.Hi(Tg.Kd(a), Tg.Fl(g)), 4n)) == U321.Bit(U32.shrn(Tg.Fl(g), 4n)) : Bool})) : {a == c : Bool}), Kd.data(x, n, y, b, k, e)) :
    Sh.Fin(p, Em.Test.fin(Nt.Test.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.set(36, ps), ps, [Fg.Fr.as{Cod.As.i64{0, 36}}, Fg.as.op(), Fg.as.wrap(), Fg.Fr.as{Cod.As.i32{1}}, Fg.as.bin32()], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U321.Bit(U32.shrn(hx, 4n))}, st}, h, l, r, {==}, {==})

def ptr(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.ptr{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.ptr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.ptr{}, y, n, hx, lx, b, rx, e)
  +t = Se.tagged(x, Nt.Test.ptr{}, y, b, {==}, e)
  +k = Se.Whole.ok(n, x, hx, lx, w)
  +a = U321.Bit(U32.shrn(hx, 5n))
  +c = Lk.Bit.flags3(x)
  %Equal.trans(Bool, a, c, b, (%Equal.sym(U32, hx, Lk.hi.kind(n, x), Se.high(n, x, hx, lx, w, t)) : {U321.Bit(U32.shrn(_, 5n)) == c : Bool};
      Tg.both(Lk.Wd.kind(n, x), Lk.Wd.flags(x), x2 => y => {U321.Bit(U32.shrn(Em.Hi(x2, y), 5n)) == U321.Bit(U32.shrn(y, 5n)) : Bool}, Lk.few(x, n, m, k), Lk.seven(x, n, k), a => g => (%Equal.sym(U32, Em.Hi(Tg.Kd(a), Tg.Fl(g)), Tg.Tag(a, g), Tg.hi.tag(a, g)) : {U321.Bit(U32.shrn(_, 5n)) == U321.Bit(U32.shrn(Tg.Fl(g), 5n)) : Bool}; Tg.tag.ptr(a, g) : {U321.Bit(U32.shrn(Em.Hi(Tg.Kd(a), Tg.Fl(g)), 5n)) == U321.Bit(U32.shrn(Tg.Fl(g), 5n)) : Bool})) : {a == c : Bool}), Kd.ptr(x, n, y, b, k, e)) :
    Sh.Fin(p, Em.Test.fin(Nt.Test.ptr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.set(37, ps), ps, [Fg.Fr.as{Cod.As.i64{0, 37}}, Fg.as.op(), Fg.as.wrap(), Fg.Fr.as{Cod.As.i32{1}}, Fg.as.bin32()], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U321.Bit(U32.shrn(hx, 5n))}, st}, h, l, r, {==}, {==})

def unique(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.unique{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.unique{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.unique{}, y, n, hx, lx, b, rx, e)
  +t = Se.tagged(x, Nt.Test.unique{}, y, b, {==}, e)
  +k = Se.Whole.ok(n, x, hx, lx, w)
  +a = U321.Bit(U32.shrn(hx, 6n))
  +c = Lk.Bit.flags2(x)
  %Equal.trans(Bool, a, c, b, (%Equal.sym(U32, hx, Lk.hi.kind(n, x), Se.high(n, x, hx, lx, w, t)) : {U321.Bit(U32.shrn(_, 6n)) == c : Bool};
      Tg.both(Lk.Wd.kind(n, x), Lk.Wd.flags(x), x2 => y => {U321.Bit(U32.shrn(Em.Hi(x2, y), 6n)) == U321.Bit(U32.shrn(y, 6n)) : Bool}, Lk.few(x, n, m, k), Lk.seven(x, n, k), a => g => (%Equal.sym(U32, Em.Hi(Tg.Kd(a), Tg.Fl(g)), Tg.Tag(a, g), Tg.hi.tag(a, g)) : {U321.Bit(U32.shrn(_, 6n)) == U321.Bit(U32.shrn(Tg.Fl(g), 6n)) : Bool}; Tg.tag.unique(a, g) : {U321.Bit(U32.shrn(Em.Hi(Tg.Kd(a), Tg.Fl(g)), 6n)) == U321.Bit(U32.shrn(Tg.Fl(g), 6n)) : Bool})) : {a == c : Bool}), Kd.unique(x, n, y, b, k, e)) :
    Sh.Fin(p, Em.Test.fin(Nt.Test.unique{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.set(38, ps), ps, [Fg.Fr.as{Cod.As.i64{0, 38}}, Fg.as.op(), Fg.as.wrap(), Fg.Fr.as{Cod.As.i32{1}}, Fg.as.bin32()], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U321.Bit(U32.shrn(hx, 6n))}, st}, h, l, r, {==}, {==})

def below(+n: Nu.Nums, +x: Nt.Wd, +hx: U32, +lx: U32, +j: U32, +m: Nu.Made(n), +w: Re.Whole(n, x, hx, lx), +t: K.Yes(Lk.Wd.is_tagged(x)), hj: Tg.Few(j)) -> {U321.Lt(hx, lx, Em.Hi(j, 0), 0) == U32.is_lt(Lk.Wd.kind(n, x), j) : Bool}:
  -t1 = U32.is_lt(Lk.Wd.kind(n, x), j)
  +k = Se.Whole.ok(n, x, hx, lx, w)
  +g = Em.Hi(j, 0)
  %Equal.sym(Bool, U32.is_lt(lx, 0), False{}, Tg.ge.lt(U32.cmp(lx, 0), H.ge.zero(lx))) : {Bool.or(U32.is_lt(hx, g), Bool.and(U32.is_eq(hx, g), _)) == t1 : Bool}
  %Equal.sym(Bool, Bool.and(U32.is_eq(hx, g), False{}), False{}, K.and.f(U32.is_eq(hx, g))) : {Bool.or(U32.is_lt(hx, g), _) == t1 : Bool}
  %Equal.sym(Bool, Bool.or(U32.is_lt(hx, g), False{}), U32.is_lt(hx, g), K.or.f(U32.is_lt(hx, g))) : {_ == t1 : Bool}
  %Equal.sym(U32, hx, Lk.hi.kind(n, x), Se.high(n, x, hx, lx, w, t)) : {U32.is_lt(_, g) == t1 : Bool}
  Tg.lt(Lk.Wd.kind(n, x), Lk.Wd.flags(x), j, Lk.few(x, n, m, k), Lk.seven(x, n, k), hj)
