# WHAT A LANE TOUCHES IN ITS FIRST CODE
# =====================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/width.bend as Wi
import ./lanes_idle_prelude.bend as Pe
import ../../Machine/proofs/width_text.bend as Wt
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/lane_union.bend as Lu
import ../../Machine/proofs/width_touched.bend as Wit
import ../../Machine/proofs/begin_touched.bend as Be
import ../../Machine/proofs/idle_fair.bend as If
import ./lanes_idle_lane.bend as I

def Xs() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# What the zones of a lane must have for its first code
def Sides(+zs: Zo.Zones(), +l: Nat, +two: Nat) -> Data:
  K.P2(Wit.Has(zs), K.P2(K.P2(Be.Clocked(zs, l, two, False{}), Be.Clocked(zs, l, two, True{})), {Zo.Zones.have(zs, T.Touch{False{}, 0, 2}) == True{} : Bool}))

def behind(m: Maybe<&2, Me.St>, -f: Xs() -> Mm.Buffers -> T.Touches(), +ws: Xs(), +cs: Mm.Buffers, +zs: Zo.Zones(), +e: {m == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, h: Zo.Inside(f(ws)(cs), zs)) -> Zo.Inside(T.After(m, f), zs):
  %Equal.sym(Maybe<&2, Me.St>, m, Some{Me.St{ws, cs}}, e) : Zo.Inside(T.After(_, f), zs)
  h

def begins(+two: Nat, +l: Nat, +tn: U32, +ws: Xs(), +cs: Mm.Buffers, +zs: Zo.Zones(), +z: Wit.Has(zs), +t2: Yes(Zo.Zones.have(zs, T.Touch{False{}, 0, 2})), +s64: {U32.mul(Gr.U(l), Gr.U(Sl.Slice.size(two))) == Gr.U(Nat.mul(l, Sl.Slice.size(two))) : U32}, +got: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +ht: {Me.Read(cs, 0, 2) == Some{tn} : Maybe<&2, U32>},
  h: Zo.Inside(T.Code.touches(If.Start(), Gr.U(l), 0, 0, Pe.Starts(two, l, tn, ws), cs), zs)) -> Zo.Inside(T.Code.touches(Wi.Start.code(), Gr.U(l), 0, 0, ws, cs), zs):
  +n = Gr.U(l)
  +c3 = G.Group.slice(G.Group.start())
  +c2 = Ma.Let(G.Turns(), Sh.Exp.at{0, G.K(2)}, c3)
  +c1 = Ma.Let(G.Base(), Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), c2)
  +w1 = L.Puts([L.Known{G.Me(), n}], ws)
  +w2 = L.Puts([L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, L.Known{G.Me(), n}], ws)
  Wit.set(G.Me(), Sh.Exp.lane{}, c1, n, ws, cs, n, zs, {==}, Unit{},
    Wit.set(G.Base(), Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), c2, n, w1, cs, Gr.U(Nat.mul(l, Sl.Slice.size(two))), zs, Pe.base(l, two, w1, cs, s64, got), (z, Unit{}),
      Wit.set(G.Turns(), Sh.Exp.at{0, G.K(2)}, c3, n, w2, cs, tn, zs, ht, (t2, Unit{}), h)))

def body(+n: Nat, +size: U32, +two: Nat, +l: Nat, +tn: U32, +ws: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +zs: Zo.Zones(), +ga: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +z: Wit.Has(zs), +r1: Be.Clocked(zs, l, two, False{}), +w1: Be.Clocked(zs, l, two, True{}), +sl: Se.Small(l),
  +run: {Me.Code.run(Pe.Began(), Gr.U(l), 0, 0, Wt.Began(n, size), bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, h: Zo.Inside(T.Code.touches(Wi.Start.code(), Gr.U(l), 0, 0, ws, cs), zs)) -> Zo.Inside(T.Code.touches(Wt.Body(Wi.Start.code()), Gr.U(l), 0, 0, Wt.Began(n, size), bs), zs):
  +u = Gr.U(l)
  +vs = Wt.Began(n, size)
  +m1 = Me.Code.run(Pe.Began(), u, 0, 0, vs, bs)
  +m2 = Me.Code.run(G.When(G.V(G.On()), Pe.Began()), u, 0, 0, vs, bs)
  +e2 = {Equal.trans(Maybe<&2, Me.St>, m2, m1, Some{Me.St{ws, cs}}, Wi.when(G.V(G.On()), Pe.Began(), u, vs, bs, True{}, {==}), run) : {m2 == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}}
  Lu.both(T.Code.touches(G.When(G.V(G.On()), Pe.Began()), u, 0, 0, vs, bs), T.After(m2, us => ds => T.Code.touches(Wi.Start.code(), u, 0, 0, us, ds)), zs,
    Lu.both(T.Code.touches(Pe.Began(), u, 0, 0, vs, bs), T.After(m1, us => ds => Nil{}), zs, Be.peers(l, two, vs, bs, zs, sl, ga, z, r1, w1), behind(m1, us => ds => Nil{}, ws, cs, zs, run, Unit{})),
    behind(m2, us => ds => T.Code.touches(Wi.Start.code(), u, 0, 0, us, ds), ws, cs, zs, e2, h))

# LEMMA. All that the lane l touches before its first pass
def begin(+n: Nat, +size: U32, +two: Nat, +l: Nat, +tn: U32, +ws: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +zs: Zo.Zones(), +hl: Li.Le(1n+l, n), +sl: Se.Small(l), +s64: {U32.mul(Gr.U(l), Gr.U(Sl.Slice.size(two))) == Gr.U(Nat.mul(l, Sl.Slice.size(two))) : U32}, +g3: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +t3: {Me.Read(cs, 0, 2) == Some{tn} : Maybe<&2, U32>},
  +run: {Me.Code.run(Pe.Began(), Gr.U(l), 0, 0, Wt.Began(n, size), bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, h: Zo.Inside(T.Code.touches(If.Start(), Gr.U(l), 0, 0, Pe.Starts(two, l, tn, ws), cs), zs), fn: I.Host(n, size, two, bs), sd: Sides(zs, l, two)) -> Zo.Inside(T.Code.touches(Lu.Begin(), Gr.U(l), 0, 0, Wt.Vars(n, size), bs), zs):
  match fn sd:
    case Tuple{+p1, Tuple{+f, Tuple{+hs, +ga}}} Tuple{+z, Tuple{Tuple{+r1, +w1}, +t2}}:
      Wit.wide(n, size, two, bs, l, Wi.Start.code(), zs, z, hl, p1, f, hs, ga, _e => body(n, size, two, l, tn, ws, bs, cs, zs, ga, z, r1, w1, sl, run, begins(two, l, tn, ws, cs, zs, z, t2, s64, g3, t3, h)))
