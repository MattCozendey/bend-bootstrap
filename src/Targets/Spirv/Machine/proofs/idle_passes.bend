# The passes of a lane without work
# =================================
#
# Before each pass it knows what ./idle_known.bend says, so the touches of the pass are in the zones that the deal gives the lane.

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

def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# What the deal gives the lane 1 + p. es: the runs behind control
# --------------------------------------------------------------

def Ds(+two: Nat, +b: Bool, +w: U32, +es: D.Deals()) -> D.Deals():
  List.append(&2, D.Deal, C.Row(C.Control(two, b, w), 0, 0n), es)

def Zs(+two: Nat, +p: Nat, +b: Bool, +w: U32, +es: D.Deals()) -> Zo.Zones():
  D.Zones(1n+p, Ds(two, b, w, es))

# k: the class of the lane. w: how many lanes there are
def Cond(+two: Nat, +p: Nat, +b: Bool, +k: Nat, +w: U32, +es: D.Deals()) -> Data:
  K.P2(Cs.Fits(two), K.P2(Yes(Nat.is_lt(1n+p, 64n)), K.P2(Yes(Nat.is_lt(k, 6n)), K.P2(Yes(U32.is_lt(U32.shln(1, k), w)), K.P2(Wi.Has(Zs(two, p, b, w, es)), {U32.is_ne(Gr.U(1n+p), 0) == True{} : Bool})))))

def good(+two: Nat, +p: Nat, +b: Bool, +w: U32, +es: D.Deals(), +t: Bool, +c: U32, +i: U32, +e: {c == 0 : U32}, g: Iz.Good(two, p, b, w, t, i)) -> Yes(Zo.Zones.have(Zs(two, p, b, w, es), T.Touch{t, c, i})):
  %Equal.sym(U32, c, 0, e) : Yes(Zo.Zones.have(Zs(two, p, b, w, es), T.Touch{t, _, i}))
  Dd.zones.more(C.Row(C.Control(two, b, w), 0, 0n), es, 1n+p, T.Touch{t, 0, i}, g)

def size4(+zs: Zo.Zones(), +t: Bool, +c: U32, +i: U32, +e: {t == False{} : Bool}, +f: {c == 3 : U32}, +g: {i == 4 : U32}, +h: Wi.Has(zs)) -> Yes(Zo.Zones.have(zs, T.Touch{t, c, i})):
  %Equal.sym(Bool, t, False{}, e) : Yes(Zo.Zones.have(zs, T.Touch{_, c, i}))
  %Equal.sym(U32, c, 3, f) : Yes(Zo.Zones.have(zs, T.Touch{False{}, _, i}))
  %Equal.sym(U32, i, 4, g) : Yes(Zo.Zones.have(zs, T.Touch{False{}, 3, _}))
  h

def one(x: T.Touch, +two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +w: U32, +es: D.Deals(), +qs: Us(), +c: Cond(two, p, b, k, w, es), h: Kz.Touch.fair(Ik.Zones(Gr.U(k)), Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, qs), x)) -> Yes(Zo.Zones.have(Zs(two, p, b, w, es), x)):
  match x c h:
    case T.Touch{+t, +j, +i} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+z, _}}}}} Inl{Tuple{+e, Tuple{+f, +g}}}:
      size4(Zs(two, p, b, w, es), t, j, i, e, f, g, z)
    case T.Touch{+t, +j, +i} Tuple{+f, Tuple{+o, Tuple{+hk, Tuple{+g, _}}}} Inr{Tuple{+e0, z}}:
      good(two, p, b, w, es, t, j, i, e0, Iz.place.a(two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, qs, t, i, f, o, hk, g, z))

def one.look(x: T.Touch, +two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +w: U32, +es: D.Deals(), +s: Nat, +hs: Yes(Nat.is_lt(Nat.mul(8n, s), 57n)), +c: Cond(two, p, b, k, w, es), h: Kz.Touch.fair(Ik.Look.zones(), Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Ia.Starts(8n, two, Nat.mul(8n, s))), x)) -> Yes(Zo.Zones.have(Zs(two, p, b, w, es), x)):
  match x c h:
    case T.Touch{+t, +j, +i} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+z, _}}}}} Inl{Tuple{+e, Tuple{+f, +g}}}:
      size4(Zs(two, p, b, w, es), t, j, i, e, f, g, z)
    case T.Touch{+t, +j, +i} Tuple{+f, Tuple{+o, Tuple{+hk, Tuple{+g, _}}}} Inr{Tuple{+e0, z}}:
      good(two, p, b, w, es, t, j, i, e0, Iz.look.a(two, b, new, asks, e, ep, y, pa, ck, br, p, w, s, t, i, f, o, hs, z))

# ALL TOUCHES of a part of the shader are in what the deal gives the lane
def inside(ts: T.Touches(), +two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +w: U32, +es: D.Deals(), +qs: Us(), +c: Cond(two, p, b, k, w, es), h: Kz.All(ts, Ik.Zones(Gr.U(k)), Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, qs))) -> Zo.Inside(ts, Zs(two, p, b, w, es)):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{+t, +rest} Tuple{a, more}:
      (one(t, two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, es, qs, c, a), inside(rest, two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, es, qs, c, more))

def inside.look(ts: T.Touches(), +two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +w: U32, +es: D.Deals(), +s: Nat, +hs: Yes(Nat.is_lt(Nat.mul(8n, s), 57n)), +c: Cond(two, p, b, k, w, es), h: Kz.All(ts, Ik.Look.zones(), Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Ia.Starts(8n, two, Nat.mul(8n, s))))) -> Zo.Inside(ts, Zs(two, p, b, w, es)):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{+t, +rest} Tuple{a, more}:
      (one.look(t, two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, es, s, hs, c, a), inside.look(rest, two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, es, s, hs, c, more))

# The decision and the end
# ------------------------

def Env.vs(e: Kn.Env) -> List<&2, Kn.Var>:
  match e:
    case Kn.Env{v, _}:
      v

def Env.ws(e: Kn.Env) -> List<&2, Kn.Cell>:
  match e:
    case Kn.Env{_, w}:
      w

# what the memory says all the time
def Mems(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +m: Mm.Buffers) -> Data:
  K.P2({Me.Read(m, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, Kn.Cells.hold(Ik.Last.cells(), m, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Nil{})))

# what the variables say when it decides next
def Nine(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +vs: Us()) -> Data:
  K.P2(L.Room(vs), Kn.Vars.hold(Env.vs(Ik.Pass.env(9, Ik.Num(0), [])), vs, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Nil{})))

def read3(+m: Mm.Buffers, +cs: Mm.Buffers, +x: U32, s: Tm.Same(m, cs, 3), h: {Me.Read(m, 3, 4) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(cs, 3, 4) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(cs, 3, 4), Me.Read(m, 3, 4), Some{x}, Tm.same.read(m, cs, 3, 4, s), h)

# after the decision
def ended(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +w: U32, +es: D.Deals(), +q: Nat, +ws: Us(), +cs: Mm.Buffers, +r: L.Room(ws), +c: Cond(two, p, b, k, w, es), +z: Kn.Side.holds(Ik.Side(Gr.U(k), asks, new), cs, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Nil{})), +o: Kn.Fars.hold(Ik.Fars(), Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Nil{})), h: Kn.Env.holds(Ik.Done.env(), ws, cs, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Nil{}))) -> Ip.Goal(q, Gr.U(1n+p), ws, cs, Zs(two, p, b, w, es)):
  match c h:
    case Tuple{+c1, Tuple{+c2, Tuple{+hk, +c4}}} Tuple{+hv, +hw}:
      +ss = Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Nil{})
      +n = Gr.U(1n+p)
      +dv = Env.vs(Ik.Done.env())
      +ev = Env.vs(Ik.End.env())
      +bl = {[Ik.Blank(G.Ripe()), Ik.Blank(G.T()), Ik.Blank(G.T2()), Ik.Blank(G.J()), Ik.Blank(G.U0())] : List<&2, Kn.Var>}
      +hb = {(Ip.free(ws, ss, G.Ripe(), r, {==}), (Ip.free(ws, ss, G.T(), r, {==}), (Ip.free(ws, ss, G.T2(), r, {==}), (Ip.free(ws, ss, G.J(), r, {==}), (Ip.free(ws, ss, G.U0(), r, {==}), hv))))) : Kn.Vars.hold(Ik.Cat(bl, dv), ws, ss)}
      +he = Le.vars(ev, Ik.Cat(bl, dv), ws, ss, {==}, hb)
      Ip.stops(q, n, ws, cs, Zs(two, p, b, w, es), Ip.was.num(ws, ss, Ma.Run(), 0, Le.var(dv, Ma.Run(), Ik.Num(0), ws, ss, {==}, hv)),
        inside(T.Code.touches(Lu.End(), n, 0, 0, ws, cs), two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, es, Nil{}, (c1, (c2, (hk, c4))), Kz.code(Lu.End(), ev, Ik.Last.cells(), Ik.Fars(), Ik.Side(Gr.U(k), asks, new), Ik.Zones(Gr.U(k)), n, 0, 0, ws, cs, ss, If.end.fair(k, asks, new, hk), he, hw, o, z)))

def decided(m: Maybe<&2, Me.St>, +two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +w: U32, +es: D.Deals(), +q: Nat, +vs: Us(), +bs: Mm.Buffers, +r: L.Room(vs), +c: Cond(two, p, b, k, w, es), +f: Is.Fit(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br), +hk: Yes(Nat.is_lt(k, 6n)), +l0: {U32.is_ne(Gr.U(1n+p), 0) == True{} : Bool}, +g: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>},
  +hv: Kn.Vars.hold(Env.vs(Ik.Last.env()), vs, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Nil{})), +hw: Kn.Cells.hold(Ik.Last.cells(), bs, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Nil{})), +go: {Me.Code.run(Ip.Pass(), Gr.U(1n+p), 0, 0, vs, bs) == m : Maybe<&2, Me.St>}) -> Lu.Then(m, ws => cs => Ip.Goal(q, Gr.U(1n+p), ws, cs, Zs(two, p, b, w, es))):
  match m:
    case None{}:
      Unit{}
    case Some{Me.St{+ws, +cs}}:
      +ss = Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Nil{})
      +o = Ia.fars(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Nil{}, f)
      +a = {Le.after(Ip.Pass(), Env.vs(Ik.Last.env()), Ik.Last.cells(), Ik.Fars(), Ik.Side(Gr.U(k), asks, new), Ik.Done.env(), Gr.U(1n+p), vs, bs, ss, ws, cs, go, If.last.under(k, asks, new, hk), hv, hw, o, Is.side(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Gr.U(k), Nil{}, bs, g, l0, f)) : K.P2(Kn.Env.holds(Ik.Done.env(), ws, cs, ss), Tm.Same(bs, cs, 3))}
      ended(two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, es, q, ws, cs, Ro.room(Ip.Pass(), Gr.U(1n+p), 0, 0, vs, bs, ws, cs, r, go), c, Is.side(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Gr.U(k), Nil{}, cs, read3(bs, cs, Gr.U(two), K.p2.snd(Kn.Env.holds(Ik.Done.env(), ws, cs, ss), Tm.Same(bs, cs, 3), a), g), l0, f), o, K.p2.fst(Kn.Env.holds(Ik.Done.env(), ws, cs, ss), Tm.Same(bs, cs, 3), a))

def decide.of(q: Nat, +two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +w: U32, +es: D.Deals(), +vs: Us(), +bs: Mm.Buffers, +cc: Cond(two, p, b, k, w, es), +f: Is.Fit(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br), +r: L.Room(vs), +hk: Yes(Nat.is_lt(k, 6n)), +l0: {U32.is_ne(Gr.U(1n+p), 0) == True{} : Bool}, +g: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>},
  +hw: Kn.Cells.hold(Ik.Last.cells(), bs, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Nil{})), +ru: Bt.Vars.has(vs, Ma.Run(), 1), +hl: Kn.Vars.hold(Env.vs(Ik.Last.env()), vs, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Nil{}))) -> Ip.Goal(q, Gr.U(1n+p), vs, bs, Zs(two, p, b, w, es)):
  match q:
    case 0n:
      Ip.zero(Gr.U(1n+p), vs, bs, Zs(two, p, b, w, es), ru)
    case 1n+(+q):
      +ss = Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Nil{})
      +n = Gr.U(1n+p)
      Ip.step.of(Me.Code.run(Ip.Pass(), n, 0, 0, vs, bs), q, n, vs, bs, Zs(two, p, b, w, es), ru,
        inside(T.Code.touches(Ip.Pass(), n, 0, 0, vs, bs), two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, es, Nil{}, cc, Kz.code(Ip.Pass(), Env.vs(Ik.Last.env()), Ik.Last.cells(), Ik.Fars(), Ik.Side(Gr.U(k), asks, new), Ik.Zones(Gr.U(k)), n, 0, 0, vs, bs, ss, If.last.fair(k, asks, new, hk), hl, hw, Ia.fars(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Nil{}, f), Is.side(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Gr.U(k), Nil{}, bs, g, l0, f))), {==},
        decided(Me.Code.run(Ip.Pass(), n, 0, 0, vs, bs), two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, es, q, vs, bs, r, cc, f, hk, l0, g, hl, hw, {==}))

def decide(q: Nat, +two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +w: U32, +es: D.Deals(), +vs: Us(), +bs: Mm.Buffers, +c: Cond(two, p, b, k, w, es), +f: Is.Fit(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br), +h: Nine(two, b, new, asks, e, ep, y, pa, ck, br, p, vs), +m: Mems(two, b, new, asks, e, ep, y, pa, ck, br, p, bs)) -> Ip.Goal(q, Gr.U(1n+p), vs, bs, Zs(two, p, b, w, es)):
  match c h m:
    case Tuple{+c1, Tuple{+c2, Tuple{+hk, Tuple{+c4, Tuple{+c5, +l0}}}}} Tuple{+r, +hv} Tuple{+g, +hw}:
      +ss = Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Nil{})
      +n = Gr.U(1n+p)
      +cc = {(c1, (c2, (hk, (c4, (c5, l0))))) : Cond(two, p, b, k, w, es)}
      +bv = Env.vs(Ik.Pass.env(9, Ik.Num(0), []))
      +lv = Env.vs(Ik.Last.env())
      +ru = Ip.was.num(vs, ss, Ma.Run(), 1, Le.var(bv, Ma.Run(), Ik.Num(1), vs, ss, {==}, hv))
      +hb = {(Ip.free(vs, ss, G.T2(), r, {==}), (Ip.free(vs, ss, G.T(), r, {==}), (Ip.free(vs, ss, G.KL(), r, {==}), (Ip.free(vs, ss, G.KH(), r, {==}), (Ip.free(vs, ss, G.J(), r, {==}), hv))))) : Kn.Vars.hold(Ik.Cat(Ik.Last.more(), bv), vs, ss)}
      +hl = {Le.vars(lv, Ik.Cat(Ik.Last.more(), bv), vs, ss, {==}, hb) : Kn.Vars.hold(lv, vs, ss)}
      decide.of(q, two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, es, vs, bs, cc, f, r, hk, l0, g, hw, ru, hl)
