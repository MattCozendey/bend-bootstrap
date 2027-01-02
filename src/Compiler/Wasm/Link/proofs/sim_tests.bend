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
import ./finds.bend as Fin
import ./equal.bend as Equ
import ../../shared/proofs/fixed.bend as Fix
import ../../../../Shared/proofs/u32.bend as U322
import ../../../../Shared/proofs/half.bend as Hal
import ./compare.bend as Com
import ./rels.bend as Rel
import ../../../../Shared/shared.bend as Sha
import ../../shared/proofs/code.bend as Cod
import ../../../../Wasm/shared/shared/syntax.bend as Syn
import ./range.bend as Ran
import ./tag.bend as Tag
import ./look.bend as Loo
import ./kinds.bend as Kin
import ./flat.bend as Fla
import ./terms.bend as Te

# Constructors
# ------------

def ctor.of(s: Nt.Special, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: K.Yes(Ct.is_seen(x)), +k: Tb.Key(), says: Sp.Says(s, k), g: Us.Knows(Em.Is.ctor(s, k, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(Nt.Test.ctor{k}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.ctor(s, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match s:
    case Nt.Special.zero{}:
      (uk, _) = g
      Sc.ctor.own(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, Nt.Special.zero{}, uk, (%Equal.sym(Tb.Key(), k, Nt.Name.zero(), says) : {Some{Nt.Name.zero()} == Some{_} : Maybe<&2, Tb.Key()>}; {==}), e)
    case Nt.Special.succ{}:
      (uk, _) = g
      Sc.ctor.own(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, Nt.Special.succ{}, uk, (%Equal.sym(Tb.Key(), k, Nt.Name.succ(), says) : {Some{Nt.Name.succ()} == Some{_} : Maybe<&2, Tb.Key()>}; {==}), e)
    case Nt.Special.wnil{}:
      (uk, _) = g
      Sc.ctor.own(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, Nt.Special.wnil{}, uk, (%Equal.sym(Tb.Key(), k, Pg.Program.name.wnil(), says) : {Some{Pg.Program.name.wnil()} == Some{_} : Maybe<&2, Tb.Key()>}; {==}), e)
    case Nt.Special.wcon{}:
      (uk, _) = g
      Sc.ctor.own(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, Nt.Special.wcon{}, uk, (%Equal.sym(Tb.Key(), k, Pg.Program.name.wcon(), says) : {Some{Pg.Program.name.wcon()} == Some{_} : Maybe<&2, Tb.Key()>}; {==}), e)
    case Nt.Special.u32{}:
      (uk, _) = g
      Sc.ctor.own(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, Nt.Special.u32{}, uk, (%Equal.sym(Tb.Key(), k, Nt.Name.u32(), says) : {Some{Nt.Name.u32()} == Some{_} : Maybe<&2, Tb.Key()>}; {==}), e)
    case Nt.Special.none{}:
      (uk, _) = g
      +ee = {(%Equal.sym(Bool, Sc.lab.v(Pc.Pl.n(p), k, hx), Ct.Lab(x, k), Fin.label(x, Pc.Pl.n(p), hx, lx, m, w, v, k, uk)) : {_ == b : Bool}; Wy.ctor.any(Wy.Way.of(x), k, b, Wy.never(Wy.Way.of(x), k, says), Sc.ctor.said(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, e))) : {Sc.lab.v(Pc.Pl.n(p), k, hx) == b : Bool}}
      %ee : Sh.Fin(p, Em.Is.ctor(Nt.Special.none{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Sc.ctor.run(Nt.Special.none{}, k, p, ps, hx, lx, st, h, l, r)

def count.of(s: Nt.Special, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: K.Yes(Ct.is_value(x)), +k: Tb.Key(), +says: Sp.Says(s, k), +e: {Nt.Test.run(Nt.Test.count{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.fields(s, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match s:
    case Nt.Special.zero{}:
      Sc.count.own(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, Nt.Special.zero{}, i, (%Equal.sym(Tb.Key(), k, Nt.Name.zero(), says) : {Some{Nt.Name.zero()} == Some{_} : Maybe<&2, Tb.Key()>}; {==}), e)
    case Nt.Special.succ{}:
      Sc.count.own(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, Nt.Special.succ{}, i, (%Equal.sym(Tb.Key(), k, Nt.Name.succ(), says) : {Some{Nt.Name.succ()} == Some{_} : Maybe<&2, Tb.Key()>}; {==}), e)
    case Nt.Special.wnil{}:
      Sc.count.own(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, Nt.Special.wnil{}, i, (%Equal.sym(Tb.Key(), k, Pg.Program.name.wnil(), says) : {Some{Pg.Program.name.wnil()} == Some{_} : Maybe<&2, Tb.Key()>}; {==}), e)
    case Nt.Special.wcon{}:
      Sc.count.own(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, Nt.Special.wcon{}, i, (%Equal.sym(Tb.Key(), k, Pg.Program.name.wcon(), says) : {Some{Pg.Program.name.wcon()} == Some{_} : Maybe<&2, Tb.Key()>}; {==}), e)
    case Nt.Special.u32{}:
      Sc.count.own(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, Nt.Special.u32{}, i, (%Equal.sym(Tb.Key(), k, Nt.Name.u32(), says) : {Some{Nt.Name.u32()} == Some{_} : Maybe<&2, Tb.Key()>}; {==}), e)
    case Nt.Special.none{}:
      +ee = {(%Equal.sym(Bool, Sc.few.v(i, hx, lx), Wy.Way.few(Wy.Way.of(x), i), Sc.few.says(i, x, Pc.Pl.n(p), hx, lx, m, w, v)) : {_ == b : Bool}; Wy.count.any(Wy.Way.of(x), k, i, b, Sc.ok.of(x, y, k, i, Pc.Pl.n(p), Se.Whole.ok(Pc.Pl.n(p), x, hx, lx, w)), Wy.never(Wy.Way.of(x), k, says), Sc.count.said(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, i, e))) : {Sc.few.v(i, hx, lx) == b : Bool}}
      %ee : Sh.Fin(p, Em.Is.count(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Sc.few.run(i, p, ps, hx, lx, st, h, l, r)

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
      +v = {v : K.No(Nt.Label.is(Wy.name(s), k))}
      h => K.ff(K.No(Nat.is_eq(i, Em.Special.count(s))), (%h : {False{} == _ : Bool}; Equal.sym(Bool, Nt.Label.is(Wy.name(s), k), False{}, v)))
    case Wy.Way.cell{_, _}:
      Unit{}
    case Wy.Way.bare{_}:
      Unit{}
    case Wy.Way.odd{_}:
      Unit{}
    case Wy.Way.no{_, _, _}:
      Unit{}

def exact.own(+s: Nt.Special, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: K.Yes(Ct.is_value(x)), +k: Tb.Key(), +e1: {Wy.name(s) == Some{k} : Maybe<&2, Tb.Key()>}, g: Us.Knows(Em.Is.exact.if(Nat.is_eq(Em.Special.count(s), i), s, k, i, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact.if(Nat.is_eq(Em.Special.count(s), i), s, k, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  By.bool.of(Nat.is_eq(Em.Special.count(s), i), f => @g: Us.Knows(Em.Is.exact.if(f, s, k, i, 0, Nil{}), Pc.Pl.n(p)) -> Sh.Fin(p, Em.Is.exact.if(f, s, k, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st),
    +d => g => (+c = K.eq.nat(Em.Special.count(s), i, d); %c : Sh.Fin(p, Em.Is.exact.if(True{}, s, k, _, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st); Sc.exact.own(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, s, used(s, k, Pc.Pl.n(p), e1, (%Equal.sym(Nat, Em.Special.count(s), i, c) : Us.Knows(Em.Is.exact.if(True{}, s, k, _, 0, Nil{}), Pc.Pl.n(p)); g)), e1, (%Equal.sym(Nat, Em.Special.count(s), i, c) : {Nt.Test.run(Nt.Test.exact{k, _}, x, y) == Some{b} : Maybe<&2, Bool>}; e))),
    +d => g => Sc.exact.any(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, i, g, Wy.same(Wy.Way.of(x), s, k, i, False{}, e1, d), e))(g)

def exact.of(s: Nt.Special, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: K.Yes(Ct.is_value(x)), +k: Tb.Key(), +says: Sp.Says(s, k), g: Us.Knows(Em.Is.exact(s, k, i, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact(s, k, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  match s:
    case Nt.Special.zero{}:
      exact.own(Nt.Special.zero{}, i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, (%Equal.sym(Tb.Key(), k, Nt.Name.zero(), says) : {Some{Nt.Name.zero()} == Some{_} : Maybe<&2, Tb.Key()>}; {==}), g, e)
    case Nt.Special.succ{}:
      exact.own(Nt.Special.succ{}, i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, (%Equal.sym(Tb.Key(), k, Nt.Name.succ(), says) : {Some{Nt.Name.succ()} == Some{_} : Maybe<&2, Tb.Key()>}; {==}), g, e)
    case Nt.Special.wnil{}:
      exact.own(Nt.Special.wnil{}, i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, (%Equal.sym(Tb.Key(), k, Pg.Program.name.wnil(), says) : {Some{Pg.Program.name.wnil()} == Some{_} : Maybe<&2, Tb.Key()>}; {==}), g, e)
    case Nt.Special.wcon{}:
      exact.own(Nt.Special.wcon{}, i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, (%Equal.sym(Tb.Key(), k, Pg.Program.name.wcon(), says) : {Some{Pg.Program.name.wcon()} == Some{_} : Maybe<&2, Tb.Key()>}; {==}), g, e)
    case Nt.Special.u32{}:
      exact.own(Nt.Special.u32{}, i, p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, (%Equal.sym(Tb.Key(), k, Nt.Name.u32(), says) : {Some{Nt.Name.u32()} == Some{_} : Maybe<&2, Tb.Key()>}; {==}), g, e)
    case Nt.Special.none{}:
      Sc.exact.any(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, i, g, same.none(Wy.Way.of(x), k, i, Wy.never(Wy.Way.of(x), k, says)), e)

# what mid leaves of the word x
def Mid(o: Nt.Test, x: Nt.Wd, hx: U32, lx: U32) -> Fg.El:
  match o:
    case Nt.Test.bits{}:
      Fg.El.t{Te.is_some.of2(x)}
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
      -t2 = Te.is_some.of2(x)
      +t1 = Nt.Name.bool(True{})
      +n = Pc.Pl.n(p)
      +w = Se.whole(x, Nt.Test.bits{}, y, n, hx, lx, b, rx, e)
      +v = Ct.vis(x, Nt.Test.bits{}, ({==}, ({==}, ({==}, {==}))), y, b, e)
      +ee = {(%Equal.sym(Bool, Bool.and(U32.is_eq(hx, Pc.hi.Lab(p)), U32.is_eq(lx, 0)), Ct.Bare(x, t1), Fin.bare(x, n, hx, lx, m, w, v, t1, ut)) : {Bool.or(_, Bool.and(U32.is_eq(hx, Pc.hi.n(p)), U32.is_eq(lx, 0))) == t2 : Bool}; %Equal.sym(Bool, Bool.and(U32.is_eq(hx, Pc.hi.n(p)), U32.is_eq(lx, 0)), Ct.Bare(x, Nt.Name.bool(False{})), Fin.bare(x, n, hx, lx, m, w, v, Nt.Name.bool(False{}), uf)) : {Bool.or(Ct.Bare(x, t1), _) == t2 : Bool}; {\{Nt.Wd.ptr: \{Nt.Cell.ctor: _ => _ => _ => _ => _ => {==}; \{Nt.Cell.pair: _ => _ => _ => _ => {==}; \{Nt.Cell.con: _ => _ => _ => {==}; \{Nt.Cell.fun: _ => _ => _ => {==}; \{Nt.Cell.exp: _ => _ => _ => {==}; \{Nt.Cell.frame: _ => _ => _ => {==}; \{}}}}}}}; \{Nt.Wd.ctor: +k => {\{True: _ => {==}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> {Bool.or(a2, b2) == Maybe.is_some(&2, Bool, Pg.Program.unbit.if(a2, b2)) : Bool}}(Sha.Name.is_eq(k, Pg.Program.name.true()), Sha.Name.is_eq(k, Pg.Program.name.false())); \{Nt.Wd.odd: _ => {==}; \{Nt.Wd.lab: _ => {==}; \{Nt.Wd.rfl: {==}; \{Nt.Wd.opq: {==}; \{Nt.Wd.nil: {==}; \{Nt.Wd.nat: \{Zero: {==}; \{Succ: _ => {==}; \{}}}; \{Nt.Wd.word: \{Zero: _ => {==}; \{Succ: _ => _ => {==}; \{}}}; \{Nt.Wd.u32: _ => {==}; \{Nt.Wd.fun: _ => {==}; \{Nt.Wd.exp: _ => {==}; \{Nt.Wd.none: {==}; \{Nt.Wd.hdr: _ => _ => {==}; \{Nt.Wd.fwd: _ => {==}; \{Nt.Wd.adr: _ => {==}; \{Nt.Wd.num: _ => {==}; \{Nt.Wd.slot: _ => _ => {==}; \{Nt.Wd.raw: _ => {==}; \{Nt.Wd.flat: _ => _ => {==}; \{Nt.Wd.arr: _ => _ => _ => _ => {==}; \{}}}}}}}}}}}}}}}}}}}}}} : @x2: Nt.Wd -> {Bool.or(Ct.Bare(x2, t1), Ct.Bare(x2, Nt.Name.bool(False{}))) == Te.is_some.of2(x2) : Bool}}(x) : {Bool.or(Bool.and(U32.is_eq(hx, Pc.hi.Lab(p)), U32.is_eq(lx, 0)), Bool.and(U32.is_eq(hx, Pc.hi.n(p)), U32.is_eq(lx, 0))) == t2 : Bool}) : {Bool.or(Bool.and(U32.is_eq(hx, Pc.hi.Lab(p)), U32.is_eq(lx, 0)), Bool.and(U32.is_eq(hx, Pc.hi.n(p)), U32.is_eq(lx, 0))) == t2 : Bool}}
      %ee : Sh.Fin(p, Em.Is.bool(Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Pc.frag(p, Em.Is.bool(Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{Cod.As.ten{Pc.hi.Lab(p), 0}}, Fg.as.rel(), Fg.Fr.get{}, Fg.Fr.as{Cod.As.ten{Pc.hi.n(p), 0}}, Fg.as.rel(), Fg.Fr.as{Cod.As.op{Cod.Op.bin32{Syn.Wasm.Binop.or{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(Bool.and(U32.is_eq(hx, Pc.hi.Lab(p)), U32.is_eq(lx, 0)), Bool.and(U32.is_eq(hx, Pc.hi.n(p)), U32.is_eq(lx, 0)))}, st}, hx, lx, r, {==}, {==})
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
  +v: K.Yes(Nt.Test.is_valid(o)), g: Us.Knows(Em.Test.fin(o, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(o, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(o, Pc.Pl.t(p), ps), Opnds(Em.Test.is_two(o), hy, ly, Mid(o, x, hx, lx), st), h, l, ps, b, st):
  match o:
    case Nt.Test.is_ctor{}:
      +t1 = U322.Lt(hx, lx, 2048, 0)
      +n = Pc.Pl.n(p)
      +w = Se.whole(x, Nt.Test.is_ctor{}, y, n, hx, lx, b, rx, e)
      +t = Se.tagged(x, Nt.Test.is_ctor{}, y, b, {==}, e)
      %Equal.trans(Bool, Bool.not(t1), Loo.not.of2(n, x), b, (%St.below(n, x, hx, lx, 16, m, w, t, {==}) : {Bool.not(t1) == Bool.not(_) : Bool}; {==}), Kin.is_ctor(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) : Sh.Fin(p, Em.Test.fin(Nt.Test.is_ctor{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Pc.frag(p, Em.I64(2048, 0, Em.Put.op(Em.Opcode.ge{}, ps)), ps, [Fg.Fr.as{Cod.As.i64{2048, 0}}, Fg.Fr.as{Cod.As.op{Cod.Op.rel{Syn.Wasm.Relop.ge{False{}}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.not(t1)}, st}, h, l, r, {==}, {==})
    case Nt.Test.is_pair{}:
      +n = Pc.Pl.n(p)
      +w = Se.whole(x, Nt.Test.is_pair{}, y, n, hx, lx, b, rx, e)
      +t = Se.tagged(x, Nt.Test.is_pair{}, y, b, {==}, e)
      %Equal.trans(Bool, Ran.Range(U32.shrn(hx, 7n), 6, 3), Ran.Range(Loo.Wd.kind(n, x), 6, 3), b, (%Se.kind(n, x, hx, lx, m, w, t) : {Ran.Range(U32.shrn(hx, 7n), 6, 3) == Ran.Range(_, 6, 3) : Bool}; {==}), Kin.is_pair(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) : Sh.Fin(p, Em.Test.fin(Nt.Test.is_pair{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Sh.kinds(p, 6, 3, ps, hx, lx, st, h, l, r)
    case Nt.Test.live{}:
      +n = Pc.Pl.n(p)
      +w = Se.whole(x, Nt.Test.live{}, y, n, hx, lx, b, rx, e)
      +t = Se.tagged(x, Nt.Test.live{}, y, b, {==}, e)
      %Equal.trans(Bool, Ran.Range(U32.shrn(hx, 7n), 7, 2), Ran.Range(Loo.Wd.kind(n, x), 7, 2), b, (%Se.kind(n, x, hx, lx, m, w, t) : {Ran.Range(U32.shrn(hx, 7n), 7, 2) == Ran.Range(_, 7, 2) : Bool}; {==}), Kin.live(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) : Sh.Fin(p, Em.Test.fin(Nt.Test.live{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Sh.kinds(p, 7, 2, ps, hx, lx, st, h, l, r)
    case Nt.Test.fun{}:
      +n = Pc.Pl.n(p)
      +w = Se.whole(x, Nt.Test.fun{}, y, n, hx, lx, b, rx, e)
      +t = Se.tagged(x, Nt.Test.fun{}, y, b, {==}, e)
      %Equal.trans(Bool, U32.is_eq(U32.shrn(hx, 7n), 10), Loo.is_eq.of5(n, x), b, (%Se.kind(n, x, hx, lx, m, w, t) : {U32.is_eq(U32.shrn(hx, 7n), 10) == U32.is_eq(_, 10) : Bool}; {==}), Kin.fun(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) : Sh.Fin(p, Em.Test.fin(Nt.Test.fun{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Sh.kind(p, 10, ps, hx, lx, st, h, l, r)
    case Nt.Test.exp{}:
      +n = Pc.Pl.n(p)
      +w = Se.whole(x, Nt.Test.exp{}, y, n, hx, lx, b, rx, e)
      +t = Se.tagged(x, Nt.Test.exp{}, y, b, {==}, e)
      %Equal.trans(Bool, U32.is_eq(U32.shrn(hx, 7n), 11), Loo.is_eq.of6(n, x), b, (%Se.kind(n, x, hx, lx, m, w, t) : {U32.is_eq(U32.shrn(hx, 7n), 11) == U32.is_eq(_, 11) : Bool}; {==}), Kin.exp(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) : Sh.Fin(p, Em.Test.fin(Nt.Test.exp{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Sh.kind(p, 11, ps, hx, lx, st, h, l, r)
    case Nt.Test.is_lab{}:
      +n = Pc.Pl.n(p)
      +w = Se.whole(x, Nt.Test.is_lab{}, y, n, hx, lx, b, rx, e)
      +t = Se.tagged(x, Nt.Test.is_lab{}, y, b, {==}, e)
      %Equal.trans(Bool, U32.is_eq(U32.shrn(hx, 7n), 5), Loo.is_eq.of7(n, x), b, (%Se.kind(n, x, hx, lx, m, w, t) : {U32.is_eq(U32.shrn(hx, 7n), 5) == U32.is_eq(_, 5) : Bool}; {==}), Kin.is_lab(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) : Sh.Fin(p, Em.Test.fin(Nt.Test.is_lab{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Sh.kind(p, 5, ps, hx, lx, st, h, l, r)
    case Nt.Test.con{}:
      +n = Pc.Pl.n(p)
      +w = Se.whole(x, Nt.Test.con{}, y, n, hx, lx, b, rx, e)
      +t = Se.tagged(x, Nt.Test.con{}, y, b, {==}, e)
      %Equal.trans(Bool, U32.is_eq(U32.shrn(hx, 7n), 9), Loo.is_eq.of8(n, x), b, (%Se.kind(n, x, hx, lx, m, w, t) : {U32.is_eq(U32.shrn(hx, 7n), 9) == U32.is_eq(_, 9) : Bool}; {==}), Kin.con(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) : Sh.Fin(p, Em.Test.fin(Nt.Test.con{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Sh.kind(p, 9, ps, hx, lx, st, h, l, r)
    case Nt.Test.ptr{}:
      St.ptr(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.unique{}:
      St.unique(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.data{}:
      St.data(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.fwd{}:
      +n = Pc.Pl.n(p)
      +w = Se.whole(x, Nt.Test.fwd{}, y, n, hx, lx, b, rx, e)
      +t = Se.tagged(x, Nt.Test.fwd{}, y, b, {==}, e)
      %Equal.trans(Bool, U32.is_eq(U32.shrn(hx, 7n), 13), Loo.is_eq.of3(n, x), b, (%Se.kind(n, x, hx, lx, m, w, t) : {U32.is_eq(U32.shrn(hx, 7n), 13) == U32.is_eq(_, 13) : Bool}; {==}), Kin.fwd(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) : Sh.Fin(p, Em.Test.fin(Nt.Test.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Sh.kind(p, 13, ps, hx, lx, st, h, l, r)
    case Nt.Test.pair{Bk.Quan.Q0{}}:
      +n = Pc.Pl.n(p)
      +w = Se.whole(x, Nt.Test.pair{Bk.Quan.Q0{}}, y, n, hx, lx, b, rx, e)
      +t = Se.tagged(x, Nt.Test.pair{Bk.Quan.Q0{}}, y, b, {==}, e)
      %Equal.trans(Bool, U32.is_eq(U32.shrn(hx, 7n), 6), Loo.is_eq.of9(n, x), b, (%Se.kind(n, x, hx, lx, m, w, t) : {U32.is_eq(U32.shrn(hx, 7n), 6) == U32.is_eq(_, 6) : Bool}; {==}), Kin.pair.q0(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) : Sh.Fin(p, Em.Test.fin(Nt.Test.pair{Bk.Quan.Q0{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Sh.kind(p, 6, ps, hx, lx, st, h, l, r)
    case Nt.Test.pair{Bk.Quan.Q1{}}:
      +n = Pc.Pl.n(p)
      +w = Se.whole(x, Nt.Test.pair{Bk.Quan.Q1{}}, y, n, hx, lx, b, rx, e)
      +t = Se.tagged(x, Nt.Test.pair{Bk.Quan.Q1{}}, y, b, {==}, e)
      %Equal.trans(Bool, U32.is_eq(U32.shrn(hx, 7n), 7), Loo.is_eq.of10(n, x), b, (%Se.kind(n, x, hx, lx, m, w, t) : {U32.is_eq(U32.shrn(hx, 7n), 7) == U32.is_eq(_, 7) : Bool}; {==}), Kin.pair.q1(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) : Sh.Fin(p, Em.Test.fin(Nt.Test.pair{Bk.Quan.Q1{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Sh.kind(p, 7, ps, hx, lx, st, h, l, r)
    case Nt.Test.pair{Bk.Quan.Q2{}}:
      +n = Pc.Pl.n(p)
      +w = Se.whole(x, Nt.Test.pair{Bk.Quan.Q2{}}, y, n, hx, lx, b, rx, e)
      +t = Se.tagged(x, Nt.Test.pair{Bk.Quan.Q2{}}, y, b, {==}, e)
      %Equal.trans(Bool, U32.is_eq(U32.shrn(hx, 7n), 8), Loo.is_eq.of11(n, x), b, (%Se.kind(n, x, hx, lx, m, w, t) : {U32.is_eq(U32.shrn(hx, 7n), 8) == U32.is_eq(_, 8) : Bool}; {==}), Kin.pair.q2(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) : Sh.Fin(p, Em.Test.fin(Nt.Test.pair{Bk.Quan.Q2{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Sh.kind(p, 8, ps, hx, lx, st, h, l, r)
    case Nt.Test.num{Nt.Num.nat{}}:
      +n = Pc.Pl.n(p)
      +w = Se.whole(x, Nt.Test.num{Nt.Num.nat{}}, y, n, hx, lx, b, rx, e)
      +t = Se.tagged(x, Nt.Test.num{Nt.Num.nat{}}, y, b, {==}, e)
      %Equal.trans(Bool, U32.is_eq(U32.shrn(hx, 7n), 16), Loo.is_eq.of4(n, x), b, (%Se.kind(n, x, hx, lx, m, w, t) : {U32.is_eq(U32.shrn(hx, 7n), 16) == U32.is_eq(_, 16) : Bool}; {==}), Kin.nat(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) : Sh.Fin(p, Em.Test.fin(Nt.Test.num{Nt.Num.nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Sh.kind(p, 16, ps, hx, lx, st, h, l, r)
    case Nt.Test.num{Nt.Num.u32{}}:
      +n = Pc.Pl.n(p)
      +w = Se.whole(x, Nt.Test.num{Nt.Num.u32{}}, y, n, hx, lx, b, rx, e)
      +t = Se.tagged(x, Nt.Test.num{Nt.Num.u32{}}, y, b, {==}, e)
      %Equal.trans(Bool, U32.is_eq(U32.shrn(hx, 7n), 17), Loo.is_eq.of2(n, x), b, (%Se.kind(n, x, hx, lx, m, w, t) : {U32.is_eq(U32.shrn(hx, 7n), 17) == U32.is_eq(_, 17) : Bool}; {==}), Kin.u32(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) : Sh.Fin(p, Em.Test.fin(Nt.Test.num{Nt.Num.u32{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Sh.kind(p, 17, ps, hx, lx, st, h, l, r)
    case Nt.Test.num{Nt.Num.word{+j}}:
      +n = Pc.Pl.n(p)
      +w = Se.whole(x, Nt.Test.num{Nt.Num.word{j}}, y, n, hx, lx, b, rx, e)
      +t = Se.tagged(x, Nt.Test.num{Nt.Num.word{j}}, y, b, {==}, e)
      %Equal.trans(Bool, U32.is_eq(U32.shrn(hx, 7n), Em.Kind.word(j)), Loo.is_eq.word(n, x, j), b, Equal.cong(U32, Bool, k => U32.is_eq(k, Em.Kind.word(j)), U32.shrn(hx, 7n), Loo.Wd.kind(n, x), Se.kind(n, x, hx, lx, m, w, t)), Kin.word(x, n, y, b, j, v, m, Se.Whole.ok(n, x, hx, lx, w), e)) : Sh.Fin(p, Em.Test.fin(Nt.Test.num{Nt.Num.word{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Sh.kind(p, Em.Kind.word(j), ps, hx, lx, st, h, l, r)
    case Nt.Test.rfl{}:
      -t2 = Bool.and(U32.is_eq(hx, 272), U32.is_eq(lx, 0))
      +n = Pc.Pl.n(p)
      +w = Se.whole(x, Nt.Test.rfl{}, y, n, hx, lx, b, rx, e)
      +ee = {(%Equal.sym(U32, hx, Re.Hi(n, x), Fin.hx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(_, 272), U32.is_eq(lx, 0)) == b : Bool}; %Equal.sym(U32, lx, Re.Lw(n, x), Fin.lx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(Re.Hi(n, x), 272), U32.is_eq(_, 0)) == b : Bool}; Equ.rfl(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e) : {t2 == b : Bool}) : {t2 == b : Bool}}
      %ee : Sh.Fin(p, Em.Test.fin(Nt.Test.rfl{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Sh.word(p, 272, 0, ps, hx, lx, st, h, l, r)
    case Nt.Test.nil{}:
      -t3 = Bool.and(U32.is_eq(hx, 512), U32.is_eq(lx, 0))
      +n = Pc.Pl.n(p)
      +w = Se.whole(x, Nt.Test.nil{}, y, n, hx, lx, b, rx, e)
      +ee = {(%Equal.sym(U32, hx, Re.Hi(n, x), Fin.hx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(_, 512), U32.is_eq(lx, 0)) == b : Bool}; %Equal.sym(U32, lx, Re.Lw(n, x), Fin.lx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(Re.Hi(n, x), 512), U32.is_eq(_, 0)) == b : Bool}; Equ.nil(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e) : {t3 == b : Bool}) : {t3 == b : Bool}}
      %ee : Sh.Fin(p, Em.Test.fin(Nt.Test.nil{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Sh.word(p, 512, 0, ps, hx, lx, st, h, l, r)
    case Nt.Test.none{}:
      +n = Pc.Pl.n(p)
      +w = Se.whole(x, Nt.Test.none{}, y, n, hx, lx, b, rx, e)
      +ee = {(%Equal.sym(U32, hx, Re.Hi(n, x), Fin.hx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(_, 4294967295), U32.is_eq(lx, 4294967295)) == b : Bool}; %Equal.sym(U32, lx, Re.Lw(n, x), Fin.lx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(Re.Hi(n, x), 4294967295), U32.is_eq(_, 4294967295)) == b : Bool}; Equ.none(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e) : {Bool.and(U32.is_eq(hx, 4294967295), U32.is_eq(lx, 4294967295)) == b : Bool}) : {Bool.and(U32.is_eq(hx, 4294967295), U32.is_eq(lx, 4294967295)) == b : Bool}}
      %ee : Sh.Fin(p, Em.Test.fin(Nt.Test.none{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Pc.frag(p, Em.Is.word(Nt.Wd.none{}, ps), ps, [Fg.Fr.as{Cod.As.mask{Cod.Mask.ones{}}}, Fg.as.rel()], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(U32.is_eq(hx, 4294967295), U32.is_eq(lx, 4294967295))}, st}, h, l, r, {==}, {==})
    case Nt.Test.small{}:
      +t4 = U322.Lt(Hal.minus(hx, 2064, U32.is_ge(lx, 0)), U32.sub(lx, 0), 0, 4294967295)
      +n = Pc.Pl.n(p)
      +w = Se.whole(x, Nt.Test.small{}, y, n, hx, lx, b, rx, e)
      +ee = {(%Equal.sym(Bool, t4, Bool.and(U32.is_eq(U32.sub(hx, 2064), 0), U32.is_lt(lx, 4294967295)), (+s = U32.sub(hx, 2064); +r = Bool.and(U32.is_eq(s, 0), U32.is_lt(lx, 4294967295)); %Equal.sym(Bool, U32.is_ge(lx, 0), True{}, Hal.ge.zero(lx)) : {U322.Lt(Hal.minus(hx, 2064, _), U32.sub(lx, 0), 0, 4294967295) == r : Bool}; %Equal.sym(U32, Hal.minus(hx, 2064, True{}), s, Hal.minus.t(hx, 2064)) : {U322.Lt(_, U32.sub(lx, 0), 0, 4294967295) == r : Bool}; %Equal.sym(U32, U32.sub(lx, 0), lx, Hal.u32.sub.zero(lx)) : {U322.Lt(s, _, 0, 4294967295) == r : Bool}; %Equal.sym(Bool, U32.is_lt(s, 0), False{}, Tag.ge.lt(U32.cmp(s, 0), Hal.ge.zero(s))) : {Bool.or(_, r) == r : Bool}; {==})) : {_ == b : Bool}; %Equal.sym(U32, hx, Re.Hi(n, x), Fin.hx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(U32.sub(_, 2064), 0), U32.is_lt(lx, 4294967295)) == b : Bool}; %Equal.sym(U32, lx, Re.Lw(n, x), Fin.lx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(U32.sub(Re.Hi(n, x), 2064), 0), U32.is_lt(_, 4294967295)) == b : Bool}; Com.small(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e) : {t4 == b : Bool}) : {t4 == b : Bool}}
      %ee : Sh.Fin(p, Em.Test.fin(Nt.Test.small{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Pc.frag(p, Em.I64(2064, 0, Em.Put.sub(Em.I64(0, 4294967295, Em.Put.lt(ps)))), ps, [Fg.Fr.as{Cod.As.i64{2064, 0}}, Fg.as.sub(), Fg.Fr.as{Cod.As.i64{0, 4294967295}}, Fg.as.lt()], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{t4}, st}, h, l, r, {==}, {==})
    case Nt.Test.lab{+k}:
      (uk, _) = g
      +t5 = Fix.Cut(Nu.Lab(Pc.Pl.n(p), k))
      +n = Pc.Pl.n(p)
      +w = Se.whole(x, Nt.Test.lab{k}, y, n, hx, lx, b, rx, e)
      +ee = {(%Equal.sym(U32, hx, Re.Hi(n, x), Fin.hx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(_, 656), U32.is_eq(lx, t5)) == b : Bool}; %Equal.sym(U32, lx, Re.Lw(n, x), Fin.lx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(Re.Hi(n, x), 656), U32.is_eq(_, t5)) == b : Bool}; Equ.lab(x, n, y, b, m, k, uk, Se.Whole.ok(n, x, hx, lx, w), e) : {Bool.and(U32.is_eq(hx, 656), U32.is_eq(lx, t5)) == b : Bool}) : {Bool.and(U32.is_eq(hx, 656), U32.is_eq(lx, t5)) == b : Bool}}
      %ee : Sh.Fin(p, Em.Test.fin(Nt.Test.lab{k}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Pc.frag(p, Em.Is.word(Nt.Wd.lab{k}, ps), ps, [Fg.Fr.as{Cod.As.low{656, t5}}, Fg.as.rel()], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(U32.is_eq(hx, 656), U32.is_eq(lx, t5))}, st}, h, l, r, {==}, {==})
    case Nt.Test.eq{}:
      %Com.eq(x, y, Pc.Pl.n(p), hx, lx, hy, ly, b, m, rx, ry, e) : Sh.Fin(p, Em.Test.fin(Nt.Test.eq{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, _, st)
      Sh.eq(p, ps, hx, lx, hy, ly, st, h, l, r)
    case Nt.Test.lt{}:
      %Com.lt(x, y, Pc.Pl.n(p), hx, lx, hy, ly, b, m, rx, ry, e) : Sh.Fin(p, Em.Test.fin(Nt.Test.lt{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, _, st)
      Sh.lt(p, ps, hx, lx, hy, ly, st, h, l, r)
    case Nt.Test.same{}:
      %Com.same(x, y, Pc.Pl.n(p), hx, lx, hy, ly, b, m, rx, ry, e) : Sh.Fin(p, Em.Test.fin(Nt.Test.same{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, _, st)
      Sh.eq(p, ps, hx, lx, hy, ly, st, h, l, r)
    case Nt.Test.rel{Nt.Rel.eq{}}:
      %Rel.eq(x, y, Pc.Pl.n(p), hx, lx, hy, ly, b, m, rx, ry, e) : Sh.Fin(p, Em.Test.fin(Nt.Test.rel{Nt.Rel.eq{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, _, st)
      Sh.eq(p, ps, hx, lx, hy, ly, st, h, l, r)
    case Nt.Test.rel{Nt.Rel.lt{}}:
      %Rel.lt(x, y, Pc.Pl.n(p), hx, lx, hy, ly, b, m, rx, ry, e) : Sh.Fin(p, Em.Test.fin(Nt.Test.rel{Nt.Rel.lt{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, _, st)
      Sh.lt(p, ps, hx, lx, hy, ly, st, h, l, r)
    case Nt.Test.rel{Nt.Rel.bit{}}:
      %Rel.bit(x, Pc.Pl.n(p), hx, lx, y, b, rx, e) : Sh.Fin(p, Em.Test.fin(Nt.Test.rel{Nt.Rel.bit{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Pc.frag(p, Em.Is.set(0, ps), ps, [Fg.Fr.as{Cod.As.i64{0, 0}}, Fg.as.op(), Fg.as.wrap(), Fg.Fr.as{Cod.As.i32{1}}, Fg.as.bin32()], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U322.Bit(Hal.lo(Hal.W64(hx, lx)))}, st}, h, l, r, {==}, {==})
    case Nt.Test.bits{}:
      -t6 = Nt.Test.calc(Nt.Test.bits{}, x, y)
      +n = Pc.Pl.n(p)
      %Su.bits.of(y, x, n, m, b, hy, ly, ry, By.bool(Nt.Test.is_ok(Nt.Test.bits{}, Nt.Wd.sort(x)), c => @e2: {Nt.Test.run.if(c, t6) == Some{b} : Maybe<&2, Bool>} -> {t6 == Some{b} : Maybe<&2, Bool>}, e2 => e2, e2 => K.none.some(Bool, {t6 == Some{b} : Maybe<&2, Bool>}, b, e2))(e)) : Sh.Fin(p, Em.Test.fin(Nt.Test.bits{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.t{Te.is_some.of2(x)}, st}}, h, l, ps, _, st)
      Pc.frag(p, Em.Test.fin(Nt.Test.bits{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{Cod.As.i64{0, 39}}, Fg.as.op(), Fg.Fr.as{Cod.As.i64{0, 18}}, Fg.as.sub(), Fg.Fr.as{Cod.As.i64{0, 32}}, Fg.as.lt(), Fg.as.bin32()], Con{Fg.El.w{hy, ly}, Con{Fg.El.t{Te.is_some.of2(x)}, st}}, h, l, Con{Fg.El.t{Ran.and.Range(x, hy)}, st}, h, l, r, {==}, {==})
    case Nt.Test.ctor{+k}:
      ctor.of(Nt.Special.of(k), p, ps, x, y, hx, lx, st, h, l, b, r, m, Se.whole(x, o, y, Pc.Pl.n(p), hx, lx, b, rx, e), Ct.vis.ctor.of(Nt.Wd.sort(x), k, Ct.may(Nt.Test.is_ok(Nt.Test.ctor{k}, Nt.Wd.sort(x)), Nt.Test.calc(Nt.Test.ctor{k}, x, y), b, e)), k, Sp.says(k), g, e)
    case Nt.Test.count{+k, +i}:
      count.of(Nt.Special.of(k), i, p, ps, x, y, hx, lx, st, h, l, b, r, m, Se.whole(x, o, y, Pc.Pl.n(p), hx, lx, b, rx, e), Ct.vis(x, Nt.Test.count{k, i}, ({==}, ({==}, ({==}, {==}))), y, b, e), k, Sp.says(k), e)
    case Nt.Test.exact{+k, +i}:
      exact.of(Nt.Special.of(k), i, p, ps, x, y, hx, lx, st, h, l, b, r, m, Se.whole(x, o, y, Pc.Pl.n(p), hx, lx, b, rx, e), Ct.vis(x, Nt.Test.exact{k, i}, ({==}, ({==}, ({==}, {==}))), y, b, e), k, Sp.says(k), g, e)
    case Nt.Test.arr{}:
      +n = Pc.Pl.n(p)
      +w = Se.whole(x, Nt.Test.arr{}, y, n, hx, lx, b, rx, e)
      +t = Se.tagged(x, Nt.Test.arr{}, y, b, {==}, e)
      %Equal.trans(Bool, Fla.Has(U32.shrn(hx, 7n)), Fla.Has(Loo.Wd.kind(n, x)), b, (%Se.kind(n, x, hx, lx, m, w, t) : {Fla.Has(U32.shrn(hx, 7n)) == Fla.Has(_) : Bool}; {==}), Kin.arr(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) : Sh.Fin(p, Em.Test.fin(Nt.Test.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
      Pc.frag(p, Em.Is.arr(ps), ps, [Fg.Fr.as{Cod.As.i64{0, 63}}, Fg.as.op(), Fg.Fr.as{Cod.As.i64{0, 1}}, Fg.as.rel()], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U32.is_eq(U32.shrn(hx, 31n), 1)}, st}, h, l, r, {==}, {==})
