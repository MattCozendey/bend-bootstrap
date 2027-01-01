# The start of a lane without work
# ================================
#
# What it touches is in what the deal gives it, and behind it the lane looks at the boards or decides.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../../Link/proofs/turn_mem.bend as Tm
import ../impl.bend as Ma
import ../group.bend as G
import ../peers.bend as Pr
import ./group.bend as Sl
import ./assign.bend as A
import ./together.bend as T
import ./zones.bend as Zo
import ./deals.bend as D
import ./control.bend as C
import ./control_own.bend as Co
import ./control_sites.bend as Cs
import ./columns.bend as Cl
import ./dispatch_deal.bend as Dd
import ./board_text.bend as Bt
import ./search.bend as S
import ./takes.bend as Tk
import ./lets.bend as L
import ./rooms.bend as Ro
import ./pass.bend as Pa
import ./turns_board.bend as Tu
import ./reads.bend as Re
import ./idle_loop.bend as Il
import ./idle_first.bend as Ifi
import ./idle_reads.bend as Ird
import ./lane_union.bend as Lu
import ./width_touched.bend as Wi
import ./known.bend as Kn
import ./known_zones.bend as Kz
import ./known_less.bend as Le
import ./idle_known.bend as Ik
import ./idle_fair.bend as If
import ./idle_symbols.bend as Is
import ./idle_apart.bend as Ia
import ./idle_zones.bend as Iz

import ./idle_loops.bend as Ip
import ./idle_passes.bend as Ie
import ./idle_looks.bend as Il2
import ./idle_cells.bend as Ic
import ./idle_keeps.bend as Ik2
import ./width.bend as Wd
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/num.bend as N

def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# what the state and the host say before its first code
def Before(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +es: D.Deals(), +u: Nat, +wn: Nat, +xs: Us(), +vs: Us(), +bs: Mm.Buffers) -> Data:
  K.P2(Ie.Cond(two, p, b, k, Gr.U(wn), es), K.P2(Is.Fit(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br), K.P2({Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Mu()}, K.P2(L.Room(vs), K.P2(L.Has.all(Ic.Begun(two, 1n+p, k, wn), vs), K.P2(Ic.Words(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, u, wn, k, bs), K.P2(Li.Le(wn, 64n), K.P2(Li.Le(u, 64n), K.P2({List.length(&2, U32, xs) == Nat.min(u, wn) : Nat}, K.P2(Ifi.Calm(xs), Bt.Shown(xs, 0n, bs, two, b, e)))))))))))

def start.vars(+c: U32, +new: Bool, +vs: Us(), +ss: Us(), h: Kn.Vars.hold(Ie.Env.vs(Ik.Begin.env(c, new)), vs, ss)) -> Kn.Vars.hold(Ie.Env.vs(Ik.Start.env(c, new)), vs, ss):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, +x}}}}:
      x

def start.cells(+c: U32, +new: Bool, +m: Mm.Buffers, +ss: Us(), h: Kn.Cells.hold(Ie.Env.ws(Ik.Begin.env(c, new)), m, ss)) -> Kn.Cells.hold(Ie.Env.ws(Ik.Start.env(c, new)), m, ss):
  match h:
    case Tuple{_, +x}:
      x

# its touches
def fair(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +es: D.Deals(), +u: Nat, +wn: Nat, +xs: Us(), +vs: Us(), +bs: Mm.Buffers, h: Before(two, b, new, asks, e, ep, y, pa, ck, br, p, k, es, u, wn, xs, vs, bs)) -> Kz.All(T.Code.touches(If.Start(), Gr.U(1n+p), 0, 0, vs, bs), Ik.Zones(Gr.U(k)), Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)])):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{+hk, Tuple{_, Tuple{_, +l0}}}}}, Tuple{+f, Tuple{+g, Tuple{+r, Tuple{+hv, Tuple{+hw, _}}}}}}:
      Kz.code(If.Start(), Ie.Env.vs(Ik.Start.env(Gr.U(k), new)), Ie.Env.ws(Ik.Start.env(Gr.U(k), new)), Ik.Fars(), Ik.Side(Gr.U(k), asks, new), Ik.Zones(Gr.U(k)), Gr.U(1n+p), 0, 0, vs, bs, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)]), If.start.fair(k, asks, new, hk),
        start.vars(Gr.U(k), new, vs, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)]), Ic.vars(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, u, wn, k, vs, r, hv)), start.cells(Gr.U(k), new, bs, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)]), Ic.cells(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, u, wn, k, bs, hw)), Ia.fars(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)], f), Is.side(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Gr.U(k), [Gr.U(u), Gr.U(wn)], bs, g, l0, f))

def inside(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +es: D.Deals(), +u: Nat, +wn: Nat, +xs: Us(), +vs: Us(), +bs: Mm.Buffers, +h: Before(two, b, new, asks, e, ep, y, pa, ck, br, p, k, es, u, wn, xs, vs, bs)) -> Zo.Inside(T.Code.touches(If.Start(), Gr.U(1n+p), 0, 0, vs, bs), Ie.Zs(two, p, b, Gr.U(wn), es)):
  Ie.inside(T.Code.touches(If.Start(), Gr.U(1n+p), 0, 0, vs, bs), two, b, new, asks, e, ep, y, pa, ck, br, p, k, Gr.U(wn), es, [Gr.U(u), Gr.U(wn)], K.p2.fst(Ie.Cond(two, p, b, k, Gr.U(wn), es), K.P2(Is.Fit(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br), K.P2({Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Mu()}, K.P2(L.Room(vs), K.P2(L.Has.all(Ic.Begun(two, 1n+p, k, wn), vs), K.P2(Ic.Words(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, u, wn, k, bs), K.P2(Li.Le(wn, 64n), K.P2(Li.Le(u, 64n), K.P2({List.length(&2, U32, xs) == Nat.min(u, wn) : Nat}, K.P2(Ifi.Calm(xs), Bt.Shown(xs, 0n, bs, two, b, e)))))))))), h), fair(two, b, new, asks, e, ep, y, pa, ck, br, p, k, es, u, wn, xs, vs, bs, h))

# what it knows behind it
def After(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +es: D.Deals(), +u: Nat, +wn: Nat, +ws: Us(), +cs: Mm.Buffers, +bs: Mm.Buffers) -> Data:
  K.P2(Kn.Env.holds(Ik.Pass.env(If.Stage(asks), Ik.Num(0), []), ws, cs, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)])), Tm.Same(bs, cs, 3))

def after(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +es: D.Deals(), +u: Nat, +wn: Nat, +xs: Us(), +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +go: {Me.Code.run(If.Start(), Gr.U(1n+p), 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, h: Before(two, b, new, asks, e, ep, y, pa, ck, br, p, k, es, u, wn, xs, vs, bs)) -> After(two, b, new, asks, e, ep, y, pa, ck, br, p, k, es, u, wn, ws, cs, bs):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{+hk, Tuple{_, Tuple{_, +l0}}}}}, Tuple{+f, Tuple{+g, Tuple{+r, Tuple{+hv, Tuple{+hw, _}}}}}}:
      Le.after(If.Start(), Ie.Env.vs(Ik.Start.env(Gr.U(k), new)), Ie.Env.ws(Ik.Start.env(Gr.U(k), new)), Ik.Fars(), Ik.Side(Gr.U(k), asks, new), Ik.Pass.env(If.Stage(asks), Ik.Num(0), []), Gr.U(1n+p), vs, bs, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)]), ws, cs, go, If.start.under(k, asks, new, hk),
        start.vars(Gr.U(k), new, vs, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)]), Ic.vars(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, u, wn, k, vs, r, hv)), start.cells(Gr.U(k), new, bs, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)]), Ic.cells(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, u, wn, k, bs, hw)), Ia.fars(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)], f), Is.side(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Gr.U(k), [Gr.U(u), Gr.U(wn)], bs, g, l0, f))

# How many boards it looks at
def small(+a: Nat, +h: Li.Le(a, 64n)) -> {N.fits(Nu.n32(), a) == True{} : Bool}:
  N.fits.le(Nu.n32(), a, 64n, h, {==})

def count.of(few: Bool, +two: Nat, +b: Bool, +new: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +es: D.Deals(), +u: Nat, +wn: Nat, +ws: Us(), +e1: {Nat.is_lt(wn, u) == few : Bool}, h: Ip.At(ws, Is.Syms(two, 1n+p, b, new, True{}, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)]), G.J(), Ik.Sym(Bool.pick(U32, few, 21, 20)))) -> Bt.Vars.has(ws, G.J(), Gr.U(Nat.min(u, wn))):
  match few:
    case True{}:
      %Equal.sym(U32, Gr.U(Nat.min(u, wn)), Gr.U(wn), Ic.least(True{}, u, wn, e1)) : Bt.Vars.has(ws, G.J(), _)
      Ip.was.sym(ws, Is.Syms(two, 1n+p, b, new, True{}, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)]), G.J(), 21, Gr.U(wn), {==}, h)
    case False{}:
      %Equal.sym(U32, Gr.U(Nat.min(u, wn)), Gr.U(u), Ic.least(False{}, u, wn, e1)) : Bt.Vars.has(ws, G.J(), _)
      Ip.was.sym(ws, Is.Syms(two, 1n+p, b, new, True{}, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)]), G.J(), 20, Gr.U(u), {==}, h)

def Reads(+u: Nat, +wn: Nat, +ws: Us()) -> Data:
  K.P2(Bt.Vars.has(ws, G.J(), Gr.U(Nat.min(u, wn))), K.P2(Bt.Vars.has(ws, G.T2(), 0), Bt.Vars.has(ws, G.U0(), 0)))

def reads.of(+two: Nat, +b: Bool, +new: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +es: D.Deals(), +u: Nat, +wn: Nat, +few: Bool, +ws: Us(), +cs: Mm.Buffers, +e1: {Nat.is_lt(wn, u) == few : Bool}, h: Kn.Env.holds(Ik.Begin.after(few), ws, cs, Is.Syms(two, 1n+p, b, new, True{}, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)]))) -> Reads(u, wn, ws):
  match h:
    case Tuple{Tuple{+a, Tuple{+t2, Tuple{+u0, _}}}, _}:
      (count.of(few, two, b, new, e, ep, y, pa, ck, br, p, k, es, u, wn, ws, e1, a), (Ip.was.num(ws, Is.Syms(two, 1n+p, b, new, True{}, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)]), G.T2(), 0, t2), Ip.was.num(ws, Is.Syms(two, 1n+p, b, new, True{}, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)]), G.U0(), 0, u0)))

def reads(+two: Nat, +b: Bool, +new: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +es: D.Deals(), +u: Nat, +wn: Nat, +xs: Us(), +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +go: {Me.Code.run(If.Start(), Gr.U(1n+p), 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, h: Before(two, b, new, True{}, e, ep, y, pa, ck, br, p, k, es, u, wn, xs, vs, bs)) -> Reads(u, wn, ws):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{+hk, Tuple{_, Tuple{_, +l0}}}}}, Tuple{+f, Tuple{+g, Tuple{+r, Tuple{+hv, Tuple{+hw, Tuple{+w6, Tuple{+u6, _}}}}}}}}:
      +few = Nat.is_lt(wn, u)
      reads.of(two, b, new, e, ep, y, pa, ck, br, p, k, es, u, wn, few, ws, cs, {==}, K.p2.fst(Kn.Env.holds(Ik.Begin.after(few), ws, cs, Is.Syms(two, 1n+p, b, new, True{}, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)])), Tm.Same(bs, cs, 3),
        Le.after(If.Start(), Ie.Env.vs(Ik.Begin.env(Gr.U(k), new)), Ie.Env.ws(Ik.Begin.env(Gr.U(k), new)), Ik.Begin.fars(), Ik.Begin.side(Gr.U(k), new, few), Ik.Begin.after(few), Gr.U(1n+p), vs, bs, Is.Syms(two, 1n+p, b, new, True{}, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)]), ws, cs, go, If.start.reads(k, new, few, hk),
          Ic.vars(two, 1n+p, b, new, True{}, e, ep, y, pa, ck, br, u, wn, k, vs, r, hv), Ic.cells(two, 1n+p, b, new, True{}, e, ep, y, pa, ck, br, u, wn, k, bs, hw), Ic.fars(two, 1n+p, b, new, True{}, e, ep, y, pa, ck, br, u, wn, f), Ic.side(two, 1n+p, b, new, e, ep, y, pa, ck, br, u, wn, Gr.U(k), few, bs, g, l0, f, Wd.lt.word(wn, u, small(wn, w6), small(u, u6))))))

# The first look
# --------------

def at.one(+two: Nat, +b: Bool, +new: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +es: D.Deals(), +u: Nat, +wn: Nat, +xs: Us(), +ws: Us(), +cs: Mm.Buffers, +r: L.Room(ws), +ln: {List.length(&2, U32, xs) == Nat.min(u, wn) : Nat}, rd: Reads(u, wn, ws), hv: Kn.Vars.hold(Ie.Env.vs(Ik.Pass.env(1, Ik.Num(0), [])), ws, Is.Syms(two, 1n+p, b, new, True{}, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)])), +eh: Bt.Slot.is(cs, two, 1n+p, 47n, e)) -> K.P2(Tu.At(ws, 1n+p, two, b, xs, Pa.Start(0n), Gr.U(1n)), L.Has.all(Il2.Stays(1n+p), ws)):
  match rd hv:
    case Tuple{+j, Tuple{+t2, +u0}} Tuple{+v1, Tuple{+v2, Tuple{+v3, Tuple{+v4, Tuple{+v5, Tuple{+v6, Tuple{+f1, Tuple{+f2, Tuple{+f3, Tuple{+f4, Tuple{+f5, Tuple{+f6, Tuple{+f7, Tuple{+f8, Tuple{+x1, Tuple{+x2, Tuple{+x3, Tuple{+x4, Tuple{+x5, Tuple{+x6, Tuple{+x7, _}}}}}}}}}}}}}}}}}}}}}:
      +ss = Is.Syms(two, 1n+p, b, new, True{}, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)])
      +me = Ip.was.sym(ws, ss, G.Me(), 3, Gr.U(1n+p), {==}, v3)
      (Re.at.first(ws, cs, two, 1n+p, b, e, xs,
        (r, (me, (Ip.was.sym(ws, ss, G.Base(), 1, Is.Base(two, 1n+p), {==}, v2), (Ip.was.sym(ws, ss, G.Rel(), 2, Is.Rel(two), {==}, x1), (Ip.was.sym(ws, ss, Ma.Two(), 5, Gr.U(two), {==}, x2), (Ip.was.sym(ws, ss, G.Bank(), 6, Me.Bit(b), {==}, x3), eh)))))),
        ((t2, (u0, Ip.was.num(ws, ss, G.Stage(), 1, x5))), (Ip.was.num(ws, ss, G.FL(), 0, f1), (Ip.was.num(ws, ss, G.FH(), 0, f2), (Ip.was.num(ws, ss, G.OL(), 0, f3), (Ip.was.num(ws, ss, G.OH(), 0, f4), (Ip.was.num(ws, ss, G.PL(), 0, f5), (Ip.was.num(ws, ss, G.PH(), 0, f6), (Ip.was.num(ws, ss, G.QL(), 0, f7), (Ip.was.num(ws, ss, G.QH(), 0, f8), Ip.was.num(ws, ss, Ma.Run(), 1, x4)))))))))),
        (%Equal.sym(Nat, List.length(&2, U32, xs), Nat.min(u, wn), ln) : Bt.Vars.has(ws, G.J(), Gr.U(_)); j)),
       (Ip.was.num(ws, ss, G.On(), 1, v1), (me, (Ip.was.num(ws, ss, G.Aside(), 0, v4), (Ip.was.num(ws, ss, G.Fail(), 0, v5), (Ip.was.num(ws, ss, G.Wish(), 0, v6), (Ip.was.num(ws, ss, G.Fc(), 0, x6), (Ip.was.num(ws, ss, G.Ripe(), 0, x7), Unit{}))))))))

def epoch.at(+two: Nat, +b: Bool, +new: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +es: D.Deals(), +u: Nat, +wn: Nat, +cs: Mm.Buffers, h: Kn.Cells.hold(Ik.Last.cells(), cs, Is.Syms(two, 1n+p, b, new, True{}, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)]))) -> Bt.Slot.is(cs, two, 1n+p, 47n, e):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{+x, _}}}}:
      Ic.was.sym(cs, Gr.U(Nat.add(Nat.mul(1n+p, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), 47n))), U32.add(Kn.Sum([1, 2], Is.Syms(two, 1n+p, b, new, True{}, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)])), 47), 11, e, Is.Syms(two, 1n+p, b, new, True{}, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)]), Ic.at.ep(two, 1n+p, b, new, True{}, e, ep, y, pa, ck, br, u, wn), {==}, x)

def looks.of(+q: Nat, +two: Nat, +b: Bool, +new: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +es: D.Deals(), +u: Nat, +wn: Nat, +xs: Us(), +ws: Us(), +cs: Mm.Buffers, +c: Ie.Cond(two, p, b, k, Gr.U(wn), es), +f: Is.Fit(two, 1n+p, b, new, True{}, e, ep, y, pa, ck, br), +bo: Il2.Boards(two, b, e, p, xs, cs), +m: Ie.Mems(two, b, new, True{}, e, ep, y, pa, ck, br, p, cs), h: K.P2(Tu.At(ws, 1n+p, two, b, xs, Pa.Start(0n), Gr.U(1n)), L.Has.all(Il2.Stays(1n+p), ws))) -> Ip.Goal(q, Gr.U(1n+p), ws, cs, Ie.Zs(two, p, b, Gr.U(wn), es)):
  match h:
    case Tuple{+a, +st}:
      Il2.go(q, two, b, new, True{}, e, ep, y, pa, ck, br, p, k, Gr.U(wn), es, xs, 0n, ws, cs, {==}, c, f, bo, m, a, st)

def looks.to(+q: Nat, +two: Nat, +b: Bool, +new: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +es: D.Deals(), +u: Nat, +wn: Nat, +xs: Us(), +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +go: {Me.Code.run(If.Start(), Gr.U(1n+p), 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, +s: Tm.Same(bs, cs, 3), +fa: Kz.All(T.Code.touches(If.Start(), Gr.U(1n+p), 0, 0, vs, bs), Ik.Zones(Gr.U(k)), Is.Syms(two, 1n+p, b, new, True{}, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)])), +rd: Reads(u, wn, ws), h: Before(two, b, new, True{}, e, ep, y, pa, ck, br, p, k, es, u, wn, xs, vs, bs), a: Kn.Env.holds(Ik.Pass.env(1, Ik.Num(0), []), ws, cs, Is.Syms(two, 1n+p, b, new, True{}, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)]))) -> Ip.Goal(q, Gr.U(1n+p), ws, cs, Ie.Zs(two, p, b, Gr.U(wn), es)):
  match h a:
    case Tuple{Tuple{+c1, Tuple{+c2, Tuple{+hk, Tuple{+c4, Tuple{+c5, +l0}}}}}, Tuple{+f, Tuple{+g, Tuple{+r, Tuple{_, Tuple{_, Tuple{+w6, Tuple{+u6, Tuple{+ln, Tuple{+ca, +sh}}}}}}}}}} Tuple{+hv, +hw}:
      +r2 = Ro.room(If.Start(), Gr.U(1n+p), 0, 0, vs, bs, ws, cs, r, go)
      +ep2 = epoch.at(two, b, new, e, ep, y, pa, ck, br, p, k, es, u, wn, cs, hw)
      +l64 = {(%Equal.sym(Nat, List.length(&2, U32, xs), Nat.min(u, wn), ln) : Li.Le(_, 64n); K.le.trans(Nat.min(u, wn), u, 64n, Mx.min.l(u, wn), u6)) : Li.Le(List.length(&2, U32, xs), 64n)}
      looks.of(q, two, b, new, e, ep, y, pa, ck, br, p, k, es, u, wn, xs, ws, cs, (c1, (c2, (hk, (c4, (c5, l0))))), f,
        (l64, (ca, (ep2, Ik2.shown(xs, 0n, two, b, new, True{}, e, ep, y, pa, ck, br, p, k, Gr.U(wn), [Gr.U(u), Gr.U(wn)], (c1, (c2, (hk, c4))), If.Start(), Gr.U(1n+p), vs, bs, ws, cs, go, fa, e, Li.le([List.length(&2, U32, xs)], [Li.Two{Li.E.v{0n}, Li.E.k{64n}}], Li.E.a{Li.E.v{0n}, Li.E.k{0n}}, Li.E.k{64n}, (l64, Unit{}), {==}), sh)))),
        (Ie.read3(bs, cs, Gr.U(two), s, g), hw), at.one(two, b, new, e, ep, y, pa, ck, br, p, k, es, u, wn, xs, ws, cs, r2, ln, rd, hv, ep2))

def quits(+q: Nat, +two: Nat, +b: Bool, +new: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +es: D.Deals(), +u: Nat, +wn: Nat, +xs: Us(), +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +go: {Me.Code.run(If.Start(), Gr.U(1n+p), 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, +s: Tm.Same(bs, cs, 3), h: Before(two, b, new, False{}, e, ep, y, pa, ck, br, p, k, es, u, wn, xs, vs, bs), a: Kn.Env.holds(Ik.Pass.env(9, Ik.Num(0), []), ws, cs, Is.Syms(two, 1n+p, b, new, False{}, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)]))) -> Ip.Goal(q, Gr.U(1n+p), ws, cs, Ie.Zs(two, p, b, Gr.U(wn), es)):
  match h a:
    case Tuple{+c, Tuple{+f, Tuple{+g, Tuple{+r, _}}}} Tuple{+hv, +hw}:
      Ie.decide(q, two, b, new, False{}, e, ep, y, pa, ck, br, p, k, Gr.U(wn), es, ws, cs, c, f, (Ro.room(If.Start(), Gr.U(1n+p), 0, 0, vs, bs, ws, cs, r, go), hv), (Ie.read3(bs, cs, Gr.U(two), s, g), hw))

def looks(+q: Nat, +two: Nat, +b: Bool, +new: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +es: D.Deals(), +u: Nat, +wn: Nat, +xs: Us(), +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +go: {Me.Code.run(If.Start(), Gr.U(1n+p), 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, +h: Before(two, b, new, True{}, e, ep, y, pa, ck, br, p, k, es, u, wn, xs, vs, bs), +a: Kn.Env.holds(Ik.Pass.env(1, Ik.Num(0), []), ws, cs, Is.Syms(two, 1n+p, b, new, True{}, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)])), +s: Tm.Same(bs, cs, 3)) -> Ip.Goal(q, Gr.U(1n+p), ws, cs, Ie.Zs(two, p, b, Gr.U(wn), es)):
  looks.to(q, two, b, new, e, ep, y, pa, ck, br, p, k, es, u, wn, xs, vs, bs, ws, cs, go, s, fair(two, b, new, True{}, e, ep, y, pa, ck, br, p, k, es, u, wn, xs, vs, bs, h), reads(two, b, new, e, ep, y, pa, ck, br, p, k, es, u, wn, xs, vs, bs, ws, cs, go, h), h, a)

def goes(asks: Bool, +q: Nat, +two: Nat, +b: Bool, +new: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +es: D.Deals(), +u: Nat, +wn: Nat, +xs: Us(), +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +go: {Me.Code.run(If.Start(), Gr.U(1n+p), 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, +h: Before(two, b, new, asks, e, ep, y, pa, ck, br, p, k, es, u, wn, xs, vs, bs), a: After(two, b, new, asks, e, ep, y, pa, ck, br, p, k, es, u, wn, ws, cs, bs)) -> Ip.Goal(q, Gr.U(1n+p), ws, cs, Ie.Zs(two, p, b, Gr.U(wn), es)):
  match asks a:
    case True{} Tuple{+x, +s}:
      looks(q, two, b, new, e, ep, y, pa, ck, br, p, k, es, u, wn, xs, vs, bs, ws, cs, go, h, x, s)
    case False{} Tuple{+x, +s}:
      quits(q, two, b, new, e, ep, y, pa, ck, br, p, k, es, u, wn, xs, vs, bs, ws, cs, go, s, h, x)

def then(m: Maybe<&2, Me.St>, +q: Nat, +two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +es: D.Deals(), +u: Nat, +wn: Nat, +xs: Us(), +vs: Us(), +bs: Mm.Buffers, +h: Before(two, b, new, asks, e, ep, y, pa, ck, br, p, k, es, u, wn, xs, vs, bs), +go: {Me.Code.run(If.Start(), Gr.U(1n+p), 0, 0, vs, bs) == m : Maybe<&2, Me.St>}) -> Lu.Then(m, ws => cs => Ip.Goal(q, Gr.U(1n+p), ws, cs, Ie.Zs(two, p, b, Gr.U(wn), es))):
  match m:
    case None{}:
      Unit{}
    case Some{Me.St{+ws, +cs}}:
      goes(asks, q, two, b, new, e, ep, y, pa, ck, br, p, k, es, u, wn, xs, vs, bs, ws, cs, go, h, after(two, b, new, asks, e, ep, y, pa, ck, br, p, k, es, u, wn, xs, vs, bs, ws, cs, go, h))

# THE If.Start()
def start(+q: Nat, +two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +es: D.Deals(), +u: Nat, +wn: Nat, +xs: Us(), +vs: Us(), +bs: Mm.Buffers, +h: Before(two, b, new, asks, e, ep, y, pa, ck, br, p, k, es, u, wn, xs, vs, bs)) -> Lu.Then(Me.Code.run(If.Start(), Gr.U(1n+p), 0, 0, vs, bs), ws => cs => Ip.Goal(q, Gr.U(1n+p), ws, cs, Ie.Zs(two, p, b, Gr.U(wn), es))):
  then(Me.Code.run(If.Start(), Gr.U(1n+p), 0, 0, vs, bs), q, two, b, new, asks, e, ep, y, pa, ck, br, p, k, es, u, wn, xs, vs, bs, h, {==})
