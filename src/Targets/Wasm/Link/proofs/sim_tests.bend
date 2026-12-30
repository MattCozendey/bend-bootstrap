# Link: each test
# ===============
#
# mid and fin: the two parts of the code of any test, when Native gives a result.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./special.bend as Sp
import ./place.bend as Pc
import ./short.bend as Sh
import ./seen.bend as Se
import ./sim_test.bend as St
import ./sim_test2.bend as Su
import ./sim_ctor.bend as Sc
import ./uses.bend as Us
import ../../../../Compiler/Native/proofs/view.bend as Nv

# All tests
# ---------

# what mid leaves of the word x
def Mid(o: Nt.Test, x: Nt.Wd, hx: U32, lx: U32) -> Fg.El:
  match o:
    case Nt.Test.bits{}: Fg.El.t{Maybe.is_some(&2, Bool, Nt.Wd.bit(x))}
    case _: Fg.El.w{hx, lx}

# the operands of fin: the second word is there when the test looks at it
def Opnds(is_two: Bool, hy: U32, ly: U32, a: Fg.El, st: Pc.Els()) -> Pc.Els():
  match is_two:
    case True{}: Con{Fg.El.w{hy, ly}, Con{a, st}}
    case False{}: Con{a, st}

def Second(is_two: Bool, +n: Nu.Nums, y: Nt.Wd, +hy: U32, +ly: U32) -> Data:
  match is_two:
    case True{}: Re.Is(n, y, hy, ly)
    case False{}: Unit

def mid.bits(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), g: Us.Knows(Em.Test.mid(Nt.Test.bits{}, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(Nt.Test.bits{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Pc.Runs(p, Em.Test.mid(Nt.Test.bits{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Mid(Nt.Test.bits{}, x, hx, lx), st}):
  (ut, g2) = g
  (uf, _) = g2
  Su.bits.mid(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e, ut, uf)

def mid(o: Nt.Test, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), g: Us.Knows(Em.Test.mid(o, 0, Nil{}), Pc.Pl.n(p)),
  +e: {Nt.Test.run(o, x, y) == Some{b} : Maybe<&2, Bool>}) -> Pc.Runs(p, Em.Test.mid(o, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Mid(o, x, hx, lx), st}):
  Nv.test.at.f(19n, Type, o,
    t => Us.Knows(Em.Test.mid(t, 0, Nil{}), Pc.Pl.n(p)) -> {Nt.Test.run(t, x, y) == Some{b} : Maybe<&2, Bool>} -> Pc.Runs(p, Em.Test.mid(t, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Mid(t, x, hx, lx), st}),
    t => Us.Knows(Nil{}, Pc.Pl.n(p)) -> {Nt.Test.run(t, x, y) == Some{b} : Maybe<&2, Bool>} -> Pc.Runs(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Fg.El.w{hx, lx}, st}),
    _ => T => T, _ => _ => _ => Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l),
    {==},
    g0 => e0 => mid.bits(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, g0, e0))(g, e)

def fin(o: Nt.Test, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Second(Em.Test.is_two(o), Pc.Pl.n(p), y, hy, ly),
  +v: {Nt.Test.is_valid(o) == True{} : Bool}, g: Us.Knows(Em.Test.fin(o, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(o, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(o, Pc.Pl.t(p), ps), Opnds(Em.Test.is_two(o), hy, ly, Mid(o, x, hx, lx), st), h, l, ps, b, st):
  match o:
    case Nt.Test.is_ctor{}: St.is_ctor(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.is_pair{}: St.is_pair(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.live{}: St.live(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.fun{}: St.fun(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.exp{}: St.exp(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.is_lab{}: St.is_lab(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.con{}: St.con(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.ptr{}: St.ptr(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.unique{}: St.unique(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.data{}: St.data(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.fwd{}: St.fwd(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.pair{Bk.Quan.Q0{}}: St.pair.q0(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.pair{Bk.Quan.Q1{}}: St.pair.q1(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.pair{Bk.Quan.Q2{}}: St.pair.q2(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.num{Nt.Num.nat{}}: St.nat(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.num{Nt.Num.u32{}}: St.u32(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.num{Nt.Num.word{+j}}: St.word(p, ps, x, y, hx, lx, st, h, l, b, j, v, r, m, rx, e)
    case Nt.Test.rfl{}: Su.rfl(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.nil{}: Su.nil(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.none{}: Su.none(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.small{}: Su.small(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.lab{+k}: Su.lab(p, ps, x, y, hx, lx, st, h, l, b, k, K.p2.fst(Nu.Used(Pc.Pl.n(p), k), Unit, g), r, m, rx, e)
    case Nt.Test.eq{}: Su.eq(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e, hy, ly, ry)
    case Nt.Test.lt{}: Su.lt(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e, hy, ly, ry)
    case Nt.Test.same{}: Su.same(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e, hy, ly, ry)
    case Nt.Test.rel{Nt.Rel.eq{}}: Su.rel.eq(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e, hy, ly, ry)
    case Nt.Test.rel{Nt.Rel.lt{}}: Su.rel.lt(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e, hy, ly, ry)
    case Nt.Test.rel{Nt.Rel.bit{}}: Su.rel.bit(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.bits{}: Su.bits.fin(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e, hy, ly, ry)
    case Nt.Test.ctor{+k}: Sc.ctor.of(Nt.Special.of(k), p, ps, x, y, hx, lx, st, h, l, b, r, m, Se.whole(x, Nt.Test.ctor{k}, y, Pc.Pl.n(p), hx, lx, b, rx, e), Sc.vis.ctor(x, k, y, b, e), k, Sp.says(k), g, e)
    case Nt.Test.count{+k, +i}: Sc.count.of(Nt.Special.of(k), i, p, ps, x, y, hx, lx, st, h, l, b, r, m, Se.whole(x, Nt.Test.count{k, i}, y, Pc.Pl.n(p), hx, lx, b, rx, e), Sc.vis.count(x, k, i, y, b, e), k, Sp.says(k), e)
    case Nt.Test.exact{+k, +i}: Sc.exact.of(Nt.Special.of(k), i, p, ps, x, y, hx, lx, st, h, l, b, r, m, Se.whole(x, Nt.Test.exact{k, i}, y, Pc.Pl.n(p), hx, lx, b, rx, e), Sc.vis.exact(x, k, i, y, b, e), k, Sp.says(k), g, e)
    case Nt.Test.arr{}: St.arr(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
