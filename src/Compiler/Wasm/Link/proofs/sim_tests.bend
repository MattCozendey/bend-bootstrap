# Link: each test
# ===============
#
# mid and fin: the two parts of the code of any test, when Native gives a result.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/frag.bend as Fg
import ./table.bend as Tb
import ./nums.bend as Nu
import ./rel.bend as Re
import ./special.bend as Sp
import ./ctors.bend as Ct
import ./place.bend as Pc
import ./short.bend as Sh
import ./seen.bend as Se
import ./sim_test.bend as St
import ./sim_test2.bend as Su
import ./sim_ctor.bend as Sc
import ./uses.bend as Us
import ./shown.bend as Wy
import ../../../../Shared/proofs/split.bend as By

# Constructors
# ------------

def ctor.of(s: Nt.Special, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_seen(x) == True{} : Bool}, +k: Tb.Key(), says: Sp.Says(s, k), g: Us.Knows(Em.Is.ctor(s, k, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(Nt.Test.ctor{k}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.ctor(s, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match s:
    case Nt.Special.zero{}:
      (uk, _) = g
      Sc.ctor.own(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, Nt.Special.zero{}, uk, Equal.cong(Tb.Key(), Maybe<&2, Tb.Key()>, c => Some{c}, Nt.Name.zero(), k, Equal.sym(Tb.Key(), k, Nt.Name.zero(), says)), e)
    case Nt.Special.succ{}:
      (uk, _) = g
      Sc.ctor.own(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, Nt.Special.succ{}, uk, Equal.cong(Tb.Key(), Maybe<&2, Tb.Key()>, c => Some{c}, Nt.Name.succ(), k, Equal.sym(Tb.Key(), k, Nt.Name.succ(), says)), e)
    case Nt.Special.wnil{}:
      (uk, _) = g
      Sc.ctor.own(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, Nt.Special.wnil{}, uk, Equal.cong(Tb.Key(), Maybe<&2, Tb.Key()>, c => Some{c}, Pg.Program.name.wnil(), k, Equal.sym(Tb.Key(), k, Pg.Program.name.wnil(), says)), e)
    case Nt.Special.wcon{}:
      (uk, _) = g
      Sc.ctor.own(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, Nt.Special.wcon{}, uk, Equal.cong(Tb.Key(), Maybe<&2, Tb.Key()>, c => Some{c}, Pg.Program.name.wcon(), k, Equal.sym(Tb.Key(), k, Pg.Program.name.wcon(), says)), e)
    case Nt.Special.u32{}:
      (uk, _) = g
      Sc.ctor.own(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, Nt.Special.u32{}, uk, Equal.cong(Tb.Key(), Maybe<&2, Tb.Key()>, c => Some{c}, Nt.Name.u32(), k, Equal.sym(Tb.Key(), k, Nt.Name.u32(), says)), e)
    case Nt.Special.none{}:
      (uk, _) = g
      Sc.ctor.none(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, uk, says, e)

def count.of(s: Nt.Special, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: Sp.Says(s, k), +e: {Nt.Test.run(Nt.Test.count{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.fields(s, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match s:
    case Nt.Special.zero{}:
      Sc.count.own(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, Nt.Special.zero{}, i, Equal.cong(Tb.Key(), Maybe<&2, Tb.Key()>, c => Some{c}, Nt.Name.zero(), k, Equal.sym(Tb.Key(), k, Nt.Name.zero(), says)), e)
    case Nt.Special.succ{}:
      Sc.count.own(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, Nt.Special.succ{}, i, Equal.cong(Tb.Key(), Maybe<&2, Tb.Key()>, c => Some{c}, Nt.Name.succ(), k, Equal.sym(Tb.Key(), k, Nt.Name.succ(), says)), e)
    case Nt.Special.wnil{}:
      Sc.count.own(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, Nt.Special.wnil{}, i, Equal.cong(Tb.Key(), Maybe<&2, Tb.Key()>, c => Some{c}, Pg.Program.name.wnil(), k, Equal.sym(Tb.Key(), k, Pg.Program.name.wnil(), says)), e)
    case Nt.Special.wcon{}:
      Sc.count.own(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, Nt.Special.wcon{}, i, Equal.cong(Tb.Key(), Maybe<&2, Tb.Key()>, c => Some{c}, Pg.Program.name.wcon(), k, Equal.sym(Tb.Key(), k, Pg.Program.name.wcon(), says)), e)
    case Nt.Special.u32{}:
      Sc.count.own(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, Nt.Special.u32{}, i, Equal.cong(Tb.Key(), Maybe<&2, Tb.Key()>, c => Some{c}, Nt.Name.u32(), k, Equal.sym(Tb.Key(), k, Nt.Name.u32(), says)), e)
    case Nt.Special.none{}:
      Sc.count.none(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, i, says, e)

def used(s: Nt.Special, +k: Tb.Key(), -n: Nu.Nums, e1: {Wy.name(s) == Some{k} : Maybe<&2, Tb.Key()>}, g: Us.Knows(Em.Is.exact.if(True{}, s, k, Em.Special.count(s), 0, Nil{}), n)) -> Nu.Used(n, k):
  match s:
    case Nt.Special.zero{}:
      (uk, _) = g
      uk
    case Nt.Special.succ{}:
      (uk, _) = g
      uk
    case Nt.Special.wnil{}:
      (uk, _) = g
      uk
    case Nt.Special.wcon{}:
      (uk, _) = g
      uk
    case Nt.Special.u32{}:
      (uk, _) = g
      uk
    case Nt.Special.none{}:
      K.none.some(Tb.Key(), Nu.Used(n, k), k, e1)

def same.none(w: Wy.Way, +k: Tb.Key(), +i: Nat, v: Wy.Never(w, k)) -> Wy.Same(w, k, i, False{}):
  match w:
    case Wy.Way.own{+s}:
      +v = {v : {Nt.Label.is(Wy.name(s), k) == False{} : Bool}}
      h => K.ff({Nat.is_eq(i, Em.Special.count(s)) == False{} : Bool}, (%h : {False{} == _ : Bool}; Equal.sym(Bool, Nt.Label.is(Wy.name(s), k), False{}, v)))
    case Wy.Way.cell{_, _}:
      Unit{}
    case Wy.Way.bare{_}:
      Unit{}
    case Wy.Way.odd{_}:
      Unit{}
    case Wy.Way.no{_, _, _}:
      Unit{}

def exact.own(+s: Nt.Special, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +e1: {Wy.name(s) == Some{k} : Maybe<&2, Tb.Key()>}, g: Us.Knows(Em.Is.exact.if(Nat.is_eq(Em.Special.count(s), i), s, k, i, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact.if(Nat.is_eq(Em.Special.count(s), i), s, k, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  By.bool.of(Nat.is_eq(Em.Special.count(s), i), f => @g: Us.Knows(Em.Is.exact.if(f, s, k, i, 0, Nil{}), Pc.Pl.n(p)) -> Sh.Fin(p, Em.Is.exact.if(f, s, k, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st),
    +d => g => (+c = K.eq.nat(Em.Special.count(s), i, d); %c : Sh.Fin(p, Em.Is.exact.if(True{}, s, k, _, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st); Sc.exact.own(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, s, used(s, k, Pc.Pl.n(p), e1, (%Equal.sym(Nat, Em.Special.count(s), i, c) : Us.Knows(Em.Is.exact.if(True{}, s, k, _, 0, Nil{}), Pc.Pl.n(p)); g)), e1, (%Equal.sym(Nat, Em.Special.count(s), i, c) : {Nt.Test.run(Nt.Test.exact{k, _}, x, y) == Some{b} : Maybe<&2, Bool>}; e))),
    +d => g => Sc.exact.any(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, i, g, Wy.same(Wy.Way.of(x), s, k, i, False{}, e1, d), e))(g)

def exact.of(s: Nt.Special, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +says: Sp.Says(s, k), g: Us.Knows(Em.Is.exact(s, k, i, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact(s, k, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match s:
    case Nt.Special.zero{}:
      exact.own(Nt.Special.zero{}, i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, Equal.cong(Tb.Key(), Maybe<&2, Tb.Key()>, c => Some{c}, Nt.Name.zero(), k, Equal.sym(Tb.Key(), k, Nt.Name.zero(), says)), g, e)
    case Nt.Special.succ{}:
      exact.own(Nt.Special.succ{}, i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, Equal.cong(Tb.Key(), Maybe<&2, Tb.Key()>, c => Some{c}, Nt.Name.succ(), k, Equal.sym(Tb.Key(), k, Nt.Name.succ(), says)), g, e)
    case Nt.Special.wnil{}:
      exact.own(Nt.Special.wnil{}, i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, Equal.cong(Tb.Key(), Maybe<&2, Tb.Key()>, c => Some{c}, Pg.Program.name.wnil(), k, Equal.sym(Tb.Key(), k, Pg.Program.name.wnil(), says)), g, e)
    case Nt.Special.wcon{}:
      exact.own(Nt.Special.wcon{}, i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, Equal.cong(Tb.Key(), Maybe<&2, Tb.Key()>, c => Some{c}, Pg.Program.name.wcon(), k, Equal.sym(Tb.Key(), k, Pg.Program.name.wcon(), says)), g, e)
    case Nt.Special.u32{}:
      exact.own(Nt.Special.u32{}, i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, Equal.cong(Tb.Key(), Maybe<&2, Tb.Key()>, c => Some{c}, Nt.Name.u32(), k, Equal.sym(Tb.Key(), k, Nt.Name.u32(), says)), g, e)
    case Nt.Special.none{}:
      Sc.exact.any(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, i, g, same.none(Wy.Way.of(x), k, i, Wy.never(Wy.Way.of(x), k, says)), e)

# what mid leaves of the word x
def Mid(o: Nt.Test, x: Nt.Wd, hx: U32, lx: U32) -> Fg.El:
  match o:
    case Nt.Test.bits{}:
      Fg.El.t{Maybe.is_some(&2, Bool, Nt.Wd.bit(x))}
    case _:
      Fg.El.w{hx, lx}

# the operands of fin: the second word is there when the test looks at it
def Opnds(is_two: Bool, hy: U32, ly: U32, a: Fg.El, st: Pc.Els()) -> Pc.Els():
  match is_two:
    case True{}:
      Con{Fg.El.w{hy, ly}, Con{a, st}}
    case False{}:
      Con{a, st}

def Second(is_two: Bool, +n: Nu.Nums, y: Nt.Wd, +hy: U32, +ly: U32) -> Data:
  match is_two:
    case True{}:
      Re.Is(n, y, hy, ly)
    case False{}:
      Unit

def mid(o: Nt.Test, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), g: Us.Knows(Em.Test.mid(o, 0, Nil{}), Pc.Pl.n(p)),
  +e: {Nt.Test.run(o, x, y) == Some{b} : Maybe<&2, Bool>}) -> Pc.Runs(p, Em.Test.mid(o, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Mid(o, x, hx, lx), st}):
  match o:
    case Nt.Test.bits{}:
      (ut, g2) = g
      (uf, _) = g2
      Su.bits.mid(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e, ut, uf)
    case Nt.Test.eq{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.lt{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.is_ctor{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.ctor{_}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.count{_, _}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.exact{_, _}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.is_pair{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.pair{_}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.live{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.fun{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.exp{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.is_lab{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.lab{_}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.same{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.rfl{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.nil{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.con{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.none{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.small{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.num{_}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.rel{_}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.ptr{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.data{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.fwd{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.arr{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Test.unique{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)

def fin(o: Nt.Test, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Second(Em.Test.is_two(o), Pc.Pl.n(p), y, hy, ly),
  +v: {Nt.Test.is_valid(o) == True{} : Bool}, g: Us.Knows(Em.Test.fin(o, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(o, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(o, Pc.Pl.t(p), ps), Opnds(Em.Test.is_two(o), hy, ly, Mid(o, x, hx, lx), st), h, l, ps, b, st):
  match o:
    case Nt.Test.is_ctor{}:
      St.is_ctor(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.is_pair{}:
      St.is_pair(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.live{}:
      St.live(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.fun{}:
      St.fun(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.exp{}:
      St.exp(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.is_lab{}:
      St.is_lab(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.con{}:
      St.con(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.ptr{}:
      St.ptr(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.unique{}:
      St.unique(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.data{}:
      St.data(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.fwd{}:
      St.fwd(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.pair{Bk.Quan.Q0{}}:
      St.pair.q0(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.pair{Bk.Quan.Q1{}}:
      St.pair.q1(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.pair{Bk.Quan.Q2{}}:
      St.pair.q2(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.num{Nt.Num.nat{}}:
      St.nat(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.num{Nt.Num.u32{}}:
      St.u32(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.num{Nt.Num.word{+j}}:
      St.word(p, ps, x, y, hx, lx, st, h, l, b, j, v, r, m, rx, e)
    case Nt.Test.rfl{}:
      Su.rfl(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.nil{}:
      Su.nil(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.none{}:
      Su.none(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.small{}:
      Su.small(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.lab{+k}:
      (uk, _) = g
      Su.lab(p, ps, x, y, hx, lx, st, h, l, b, k, uk, r, m, rx, e)
    case Nt.Test.eq{}:
      Su.eq(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e, hy, ly, ry)
    case Nt.Test.lt{}:
      Su.lt(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e, hy, ly, ry)
    case Nt.Test.same{}:
      Su.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e, hy, ly, ry)
    case Nt.Test.rel{Nt.Rel.eq{}}:
      Su.rel.eq(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e, hy, ly, ry)
    case Nt.Test.rel{Nt.Rel.lt{}}:
      Su.rel.lt(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e, hy, ly, ry)
    case Nt.Test.rel{Nt.Rel.bit{}}:
      Su.rel.bit(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.bits{}:
      Su.bits.fin(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e, hy, ly, ry)
    case Nt.Test.ctor{+k}:
      ctor.of(Nt.Special.of(k), p, ps, x, y, hx, lx, st, h, l, b, r, m, Se.whole(x, o, y, Pc.Pl.n(p), hx, lx, b, rx, e), Ct.vis.ctor(x, k, y, b, e), k, Sp.says(k), g, e)
    case Nt.Test.count{+k, +i}:
      count.of(Nt.Special.of(k), i, p, ps, x, y, hx, lx, st, h, l, b, r, m, Se.whole(x, o, y, Pc.Pl.n(p), hx, lx, b, rx, e), Ct.vis(x, Nt.Test.count{k, i}, ({==}, ({==}, ({==}, {==}))), y, b, e), k, Sp.says(k), e)
    case Nt.Test.exact{+k, +i}:
      exact.of(Nt.Special.of(k), i, p, ps, x, y, hx, lx, st, h, l, b, r, m, Se.whole(x, o, y, Pc.Pl.n(p), hx, lx, b, rx, e), Ct.vis(x, Nt.Test.exact{k, i}, ({==}, ({==}, ({==}, {==}))), y, b, e), k, Sp.says(k), g, e)
    case Nt.Test.arr{}:
      St.arr(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
