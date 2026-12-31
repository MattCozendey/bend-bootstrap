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
import ./kinds.bend as Kd
import ./range.bend as Ra
import ./tag.bend as Tg
import ./flat.bend as Ft
import ./equal.bend as Eq
import ./compare.bend as Cm
import ./rels.bend as Rl
import ../../shared/proofs/fixed.bend as Fx
import ../../../../Shared/proofs/u32.bend as U321
import ./sim_test.bend as St
import ./sim_test2.bend as Su
import ./sim_ctor.bend as Sc
import ./uses.bend as Us
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Shared/proofs/nums.bend as Nms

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
  Nv.test.at.f(Nms.n19(), Type, o,
    t => Us.Knows(Em.Test.mid(t, 0, Nil{}), Pc.Pl.n(p)) -> {Nt.Test.run(t, x, y) == Some{b} : Maybe<&2, Bool>} -> Pc.Runs(p, Em.Test.mid(t, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Mid(t, x, hx, lx), st}),
    t => Us.Knows(Nil{}, Pc.Pl.n(p)) -> {Nt.Test.run(t, x, y) == Some{b} : Maybe<&2, Bool>} -> Pc.Runs(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Fg.El.w{hx, lx}, st}),
    _ => T => T, _ => _ => _ => Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l),
    {==},
    g0 => e0 => mid.bits(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, g0, e0))(g, e)

def fin(o: Nt.Test, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Second(Em.Test.is_two(o), Pc.Pl.n(p), y, hy, ly),
  +v: {Nt.Test.is_valid(o) == True{} : Bool}, g: Us.Knows(Em.Test.fin(o, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Test.run(o, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(o, Pc.Pl.t(p), ps), Opnds(Em.Test.is_two(o), hy, ly, Mid(o, x, hx, lx), st), h, l, ps, b, st):
  match o:
    case Nt.Test.is_ctor{}: St.is_ctor(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.is_pair{}:
      St.kind(St.Trial{p, ps, x, y, hx, lx, st, h, l, b, Nt.Test.is_pair{}}, k => Ra.Range(k, 6, 3), (m, {==}))(rx, e,
        ok => Kd.is_pair(x, Pc.Pl.n(p), y, b, m, ok, e), Sh.kinds(p, 6, 3, ps, hx, lx, st, h, l, r))
    case Nt.Test.live{}:
      St.kind(St.Trial{p, ps, x, y, hx, lx, st, h, l, b, Nt.Test.live{}}, k => Ra.Range(k, 7, 2), (m, {==}))(rx, e,
        ok => Kd.live(x, Pc.Pl.n(p), y, b, m, ok, e), Sh.kinds(p, 7, 2, ps, hx, lx, st, h, l, r))
    case Nt.Test.fun{}:
      St.kind(St.Trial{p, ps, x, y, hx, lx, st, h, l, b, Nt.Test.fun{}}, k => U32.is_eq(k, 10), (m, {==}))(rx, e,
        ok => Kd.fun(x, Pc.Pl.n(p), y, b, m, ok, e), Sh.kind(p, 10, ps, hx, lx, st, h, l, r))
    case Nt.Test.exp{}:
      St.kind(St.Trial{p, ps, x, y, hx, lx, st, h, l, b, Nt.Test.exp{}}, k => U32.is_eq(k, 11), (m, {==}))(rx, e,
        ok => Kd.exp(x, Pc.Pl.n(p), y, b, m, ok, e), Sh.kind(p, 11, ps, hx, lx, st, h, l, r))
    case Nt.Test.is_lab{}:
      St.kind(St.Trial{p, ps, x, y, hx, lx, st, h, l, b, Nt.Test.is_lab{}}, k => U32.is_eq(k, 5), (m, {==}))(rx, e,
        ok => Kd.is_lab(x, Pc.Pl.n(p), y, b, m, ok, e), Sh.kind(p, 5, ps, hx, lx, st, h, l, r))
    case Nt.Test.con{}:
      St.kind(St.Trial{p, ps, x, y, hx, lx, st, h, l, b, Nt.Test.con{}}, k => U32.is_eq(k, 9), (m, {==}))(rx, e,
        ok => Kd.con(x, Pc.Pl.n(p), y, b, m, ok, e), Sh.kind(p, 9, ps, hx, lx, st, h, l, r))
    case Nt.Test.ptr{}:
      St.flag(St.Trial{p, ps, x, y, hx, lx, st, h, l, b, Nt.Test.ptr{}}, 5n, (m, {==}), +k => +a => hk => ha => Tg.ptr(k, a, hk, ha))(rx, e,
        ok => Kd.ptr(x, Pc.Pl.n(p), y, b, ok, e), Sh.ptr(p, ps, hx, lx, st, h, l, r))
    case Nt.Test.unique{}:
      St.flag(St.Trial{p, ps, x, y, hx, lx, st, h, l, b, Nt.Test.unique{}}, 6n, (m, {==}), +k => +a => hk => ha => Tg.unique(k, a, hk, ha))(rx, e,
        ok => Kd.unique(x, Pc.Pl.n(p), y, b, ok, e), Sh.unique(p, ps, hx, lx, st, h, l, r))
    case Nt.Test.data{}:
      St.flag(St.Trial{p, ps, x, y, hx, lx, st, h, l, b, Nt.Test.data{}}, 4n, (m, {==}), +k => +a => hk => ha => Tg.data(k, a, hk, ha))(rx, e,
        ok => Kd.data(x, Pc.Pl.n(p), y, b, ok, e), Sh.data(p, ps, hx, lx, st, h, l, r))
    case Nt.Test.fwd{}:
      St.kind(St.Trial{p, ps, x, y, hx, lx, st, h, l, b, Nt.Test.fwd{}}, k => U32.is_eq(k, 13), (m, {==}))(rx, e,
        ok => Kd.fwd(x, Pc.Pl.n(p), y, b, m, ok, e), Sh.kind(p, 13, ps, hx, lx, st, h, l, r))
    case Nt.Test.pair{Bk.Quan.Q0{}}:
      St.kind(St.Trial{p, ps, x, y, hx, lx, st, h, l, b, Nt.Test.pair{Bk.Quan.Q0{}}}, k => U32.is_eq(k, 6), (m, {==}))(rx, e,
        ok => Kd.pair.q0(x, Pc.Pl.n(p), y, b, m, ok, e), Sh.kind(p, 6, ps, hx, lx, st, h, l, r))
    case Nt.Test.pair{Bk.Quan.Q1{}}:
      St.kind(St.Trial{p, ps, x, y, hx, lx, st, h, l, b, Nt.Test.pair{Bk.Quan.Q1{}}}, k => U32.is_eq(k, 7), (m, {==}))(rx, e,
        ok => Kd.pair.q1(x, Pc.Pl.n(p), y, b, m, ok, e), Sh.kind(p, 7, ps, hx, lx, st, h, l, r))
    case Nt.Test.pair{Bk.Quan.Q2{}}:
      St.kind(St.Trial{p, ps, x, y, hx, lx, st, h, l, b, Nt.Test.pair{Bk.Quan.Q2{}}}, k => U32.is_eq(k, 8), (m, {==}))(rx, e,
        ok => Kd.pair.q2(x, Pc.Pl.n(p), y, b, m, ok, e), Sh.kind(p, 8, ps, hx, lx, st, h, l, r))
    case Nt.Test.num{Nt.Num.nat{}}:
      St.kind(St.Trial{p, ps, x, y, hx, lx, st, h, l, b, Nt.Test.num{Nt.Num.nat{}}}, k => U32.is_eq(k, 16), (m, {==}))(rx, e,
        ok => Kd.nat(x, Pc.Pl.n(p), y, b, m, ok, e), Sh.kind(p, 16, ps, hx, lx, st, h, l, r))
    case Nt.Test.num{Nt.Num.u32{}}:
      St.kind(St.Trial{p, ps, x, y, hx, lx, st, h, l, b, Nt.Test.num{Nt.Num.u32{}}}, k => U32.is_eq(k, 17), (m, {==}))(rx, e,
        ok => Kd.u32(x, Pc.Pl.n(p), y, b, m, ok, e), Sh.kind(p, 17, ps, hx, lx, st, h, l, r))
    case Nt.Test.num{Nt.Num.word{+j}}:
      St.kind(St.Trial{p, ps, x, y, hx, lx, st, h, l, b, Nt.Test.num{Nt.Num.word{j}}}, k => U32.is_eq(k, Em.Kind.word(j)), (m, {==}))(rx, e,
        ok => Kd.word(x, Pc.Pl.n(p), y, b, j, v, m, ok, e), Sh.kind(p, Em.Kind.word(j), ps, hx, lx, st, h, l, r))
    case Nt.Test.rfl{}:
      Su.word(St.Trial{p, ps, x, y, hx, lx, st, h, l, b, Nt.Test.rfl{}}, a => d => Bool.and(U32.is_eq(a, 272), U32.is_eq(d, 0)))(rx, e,
        ok => Eq.rfl(x, Pc.Pl.n(p), y, b, m, ok, e), Sh.word(p, 272, 0, ps, hx, lx, st, h, l, r))
    case Nt.Test.nil{}:
      Su.word(St.Trial{p, ps, x, y, hx, lx, st, h, l, b, Nt.Test.nil{}}, a => d => Bool.and(U32.is_eq(a, 512), U32.is_eq(d, 0)))(rx, e,
        ok => Eq.nil(x, Pc.Pl.n(p), y, b, m, ok, e), Sh.word(p, 512, 0, ps, hx, lx, st, h, l, r))
    case Nt.Test.none{}:
      Su.word(St.Trial{p, ps, x, y, hx, lx, st, h, l, b, Nt.Test.none{}}, a => d => Bool.and(U32.is_eq(a, 4294967295), U32.is_eq(d, 4294967295)))(rx, e,
        ok => Eq.none(x, Pc.Pl.n(p), y, b, m, ok, e), Sh.none(p, ps, hx, lx, st, h, l, r))
    case Nt.Test.small{}: Su.small(p, ps, x, y, hx, lx, st, h, l, b, r, m, rx, e)
    case Nt.Test.lab{+k}:
      Su.word(St.Trial{p, ps, x, y, hx, lx, st, h, l, b, Nt.Test.lab{k}}, a => d => Bool.and(U32.is_eq(a, 656), U32.is_eq(d, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)))))(rx, e,
        ok => Eq.lab(x, Pc.Pl.n(p), y, b, m, k, K.p2.fst(Nu.Used(Pc.Pl.n(p), k), Unit, g), ok, e), Sh.lab(p, k, ps, hx, lx, st, h, l, r))
    case Nt.Test.eq{}:
      Su.compare(p, ps, hx, lx, hy, ly, st, h, l, b, Em.Put.eq(ps), Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)),
        Cm.eq(x, y, Pc.Pl.n(p), hx, lx, hy, ly, b, rx, ry, e), Sh.eq(p, ps, hx, lx, hy, ly, st, h, l, r))
    case Nt.Test.lt{}:
      Su.compare(p, ps, hx, lx, hy, ly, st, h, l, b, Em.Put.lt(ps), U321.Lt(hx, lx, hy, ly),
        Cm.lt(x, y, Pc.Pl.n(p), hx, lx, hy, ly, b, rx, ry, e), Sh.lt(p, ps, hx, lx, hy, ly, st, h, l, r))
    case Nt.Test.same{}:
      Su.compare(p, ps, hx, lx, hy, ly, st, h, l, b, Em.Put.eq(ps), Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)),
        Cm.same(x, y, Pc.Pl.n(p), hx, lx, hy, ly, b, m, rx, ry, e), Sh.eq(p, ps, hx, lx, hy, ly, st, h, l, r))
    case Nt.Test.rel{Nt.Rel.eq{}}:
      Su.compare(p, ps, hx, lx, hy, ly, st, h, l, b, Em.Put.eq(ps), Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)),
        Rl.eq(x, y, Pc.Pl.n(p), hx, lx, hy, ly, b, rx, ry, e), Sh.eq(p, ps, hx, lx, hy, ly, st, h, l, r))
    case Nt.Test.rel{Nt.Rel.lt{}}:
      Su.compare(p, ps, hx, lx, hy, ly, st, h, l, b, Em.Put.lt(ps), U321.Lt(hx, lx, hy, ly),
        Rl.lt(x, y, Pc.Pl.n(p), hx, lx, hy, ly, b, rx, ry, e), Sh.lt(p, ps, hx, lx, hy, ly, st, h, l, r))
    case Nt.Test.rel{Nt.Rel.bit{}}: Su.rel.bit(p, ps, x, y, hx, lx, st, h, l, b, r, rx, e)
    case Nt.Test.bits{}: Su.bits.fin(p, ps, x, y, st, h, l, b, r, m, e, hy, ly, ry)
    case Nt.Test.ctor{+k}: Sc.ctor.of(Nt.Special.of(k), p, ps, x, y, hx, lx, st, h, l, b, r, m, Se.whole(x, Nt.Test.ctor{k}, y, Pc.Pl.n(p), hx, lx, b, rx, e), Sc.vis.ctor(x, k, y, b, e), k, Sp.says(k), g, e)
    case Nt.Test.count{+k, +i}: Sc.count.of(Nt.Special.of(k), i, p, ps, x, y, hx, lx, st, h, l, b, r, m, Se.whole(x, Nt.Test.count{k, i}, y, Pc.Pl.n(p), hx, lx, b, rx, e), Sc.vis.count(x, k, i, y, b, e), k, Sp.says(k), e)
    case Nt.Test.exact{+k, +i}: Sc.exact.of(Nt.Special.of(k), i, p, ps, x, y, hx, lx, st, h, l, b, r, m, Se.whole(x, Nt.Test.exact{k, i}, y, Pc.Pl.n(p), hx, lx, b, rx, e), Sc.vis.exact(x, k, i, y, b, e), k, Sp.says(k), g, e)
    case Nt.Test.arr{}:
      St.kind(St.Trial{p, ps, x, y, hx, lx, st, h, l, b, Nt.Test.arr{}}, k => Ft.Has(k), (m, {==}))(rx, e,
        ok => Kd.arr(x, Pc.Pl.n(p), y, b, m, ok, e), Sh.arr(p, ps, hx, lx, st, h, l, r))
