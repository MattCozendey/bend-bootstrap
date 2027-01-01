# What a lane does when the walk makes a turn
# ===========================================
#
# ./lanes_behind_sees.bend starts from the turn of the lane. This starts from the turn of the walk alone. LEMMA said: what the track says of its turn, with one kind of variables. LEMMA seen: when what it touches is of the lane, then the lane makes the same turn on its view v (Seen): it leaves the same variables, as far as a later turn reads them, and sees the buffers behind it.
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/may_memory.bend as Mo
import ../../Machine/proofs/may_first.bend as Fi
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_says.bend as Sy
import ./lanes_track.bend as Tr
import ./lanes_walk_turn.bend as Wt
import ./lanes_walk_more.bend as Wm
import ./lanes_walk_reads.bend as Wr
import ./lanes_behind_sees.bend as Be

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Turn(+vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers) -> Data:
  {Me.Code.run(Ma.Turn(), 0, 0, 0, vs, v) == Some{Me.St{ws, u}} : Maybe<&2, Me.St>}

def Alike(+vs: Vs(), +us: Vs()) -> Data:
  {Ts.Only(vs, Tr.More()) == Ts.Only(us, Tr.More()) : Vs()}

# the turn of the walk from vs to ws
def Said(+q: Ck.Rule, +two: Nat, +last: Bool, +zh: S.Cpu, +w: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs(), +vs: Vs(), +ws: Vs()) -> Data:
  Gc.And(Gc.And(Tr.From(two, vs, zh), Gc.And(Turn(vs, w, ws, u1), S.Vars.cpu(ws, z1))), Gc.And({gs == N.Turn.half(ws, u1) : N.Halfs()}, Gc.And(Mo.Yes(Mo.Touches.may(q, Be.Touched(vs, w))), Gc.And({Wr.Reads.own(Be.Touched(vs, w), two, last) == True{} : Bool}, {Fi.Touches.may(Gr.U(two), Be.Touched(vs, w)) == True{} : Bool}))))

def Saids(+q: Ck.Rule, +two: Nat, +last: Bool, +zh: S.Cpu, +w: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs()) -> Data:
  Hp.Ex(Vs(), vs => Hp.Ex(Vs(), ws => Said(q, two, last, zh, w, z1, u1, gs, vs, ws)))

# The same turn from other variables
# ----------------------------------

def moved(+two: Nat, +z: S.Cpu, +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, f: Tr.From(two, vs, z), g: Tr.From(two, us, z), +r: Turn(vs, v, ws, u)) -> Ts.Same(Tr.More(), R.Run(Ma.Turn(), 0, 0, us, v), Me.St{ws, u}):
  match f g:
    case Tuple{+f1, Tuple{+c1, +t1}} Tuple{+f2, Tuple{+c2, +t2}}:
      Tr.turn.all(vs, us, v, Me.St{ws, u}, Wm.agree(vs, us, z, Gr.U(two), f1, f2, c1, c2, t1, t2), f1, f2, r)

def said.at(+q: Ck.Rule, +two: Nat, +last: Bool, +zh: S.Cpu, +w: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs(), +vs: Vs(), +ws2: Vs(), +f: Tr.From(two, vs, zh), +cp: S.Vars.cpu(ws2, z1), +eg: {gs == N.Turn.half(ws2, u1) : N.Halfs()}, +my: Mo.Yes(Mo.Touches.may(q, Be.Touched(vs, w))), +rd: {Wr.Reads.own(Be.Touched(vs, w), two, last) == True{} : Bool}, +lo: {Fi.Touches.may(Gr.U(two), Be.Touched(vs, w)) == True{} : Bool}, h: Ts.Same(Tr.More(), R.Run(Ma.Turn(), 0, 0, vs, w), Me.St{ws2, u1})) ->
  Saids(q, two, last, zh, w, z1, u1, gs):
  (+xs, h1) = h
  (+r, h2) = h1
  (+e, _) = h2
  (vs, (xs, ((f, (r, Tr.cpu.move(ws2, xs, z1, u1, e, cp))), (Equal.trans(N.Halfs(), gs, N.Turn.half(ws2, u1), N.Turn.half(xs, u1), eg, Tr.half.same(ws2, xs, u1, e)), (my, (rd, lo))))))

# LEMMA
def said(+q: Ck.Rule, +two: Nat, +last: Bool, +more: Bool, +zh: S.Cpu, +w: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs(), h: Tr.Step(Tr.Act.turn{}, two, zh, w, z1, u1, gs), k: Sy.Step.says(Tr.Act.turn{}, False{}, more, last, q, two, zh, w, z1, u1)) -> Saids(q, two, last, zh, w, z1, u1, gs):
  match h k:
    case Tuple{+vs2, Tuple{+ws2, Tuple{+f2, Tuple{Tuple{_, +r2}, Tuple{+cp, +eg}}}}} Tuple{_, Tuple{+vs, Tuple{+f, Tuple{+lo, Tuple{+my, +rd}}}}}:
      said.at(q, two, last, zh, w, z1, u1, gs, vs, ws2, f, cp, eg, my, rd, Sy.may.first(Gr.U(two), zh, Be.Touched(vs, w), lo), moved(two, zh, vs2, vs, w, ws2, u1, f2, f, r2))

# The turn of the lane
# --------------------

# the lane comes from vm and v to us and v2. t and t2: the walk with the notes of the lane, before and behind the turn
def Seen(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +vm: Vs(), +v: Mm.Buffers, +u1: Mm.Buffers, +vs: Vs(), +ws: Vs(), +us: Vs(), +v2: Mm.Buffers, +t2: Mm.Buffers) -> Data:
  Gc.And(Turn(vm, v, us, v2), Gc.And(Alike(ws, us), Gc.And(Wt.Sees(l, y, ks, ys, n, s, two, False{}, u1, t2, v2), Wt.Same(t, v, Be.Touched(vs, w), t2, v2))))

def seen.at(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +vm: Vs(), +v: Mm.Buffers, +u1: Mm.Buffers, +vs: Vs(), +ws: Vs(), +v2: Mm.Buffers, +t2: Mm.Buffers, +se: Wt.Sees(l, y, ks, ys, n, s, two, False{}, u1, t2, v2), +d: Wt.Same(t, v, Be.Touched(vs, w), t2, v2), h: Ts.Same(Tr.More(), R.Run(Ma.Turn(), 0, 0, vm, v), Me.St{ws, v2})) ->
  Hp.Ex(Vs(), us => Hp.Ex(Mm.Buffers, v3 => Hp.Ex(Mm.Buffers, t3 => Seen(l, y, ks, ys, n, s, two, w, t, vm, v, u1, vs, ws, us, v3, t3)))):
  (+us, h1) = h
  (+r, h2) = h1
  (+e, _) = h2
  (us, (v2, (t2, (r, (e, (se, d))))))

def seen.of(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +zh: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +vm: Vs(), +v: Mm.Buffers, +u1: Mm.Buffers, +vs: Vs(), +ws: Vs(), +f: Tr.From(two, vs, zh), +fm: Tr.From(two, vm, zh), h: Wt.After(Ma.Turn(), l, y, ks, ys, n, s, two, vs, t, v, ws, w, u1)) ->
  Hp.Ex(Vs(), us => Hp.Ex(Mm.Buffers, v3 => Hp.Ex(Mm.Buffers, t3 => Seen(l, y, ks, ys, n, s, two, w, t, vm, v, u1, vs, ws, us, v3, t3)))):
  (+v2, h1) = h
  (+t2, h2) = h1
  (+r, h3) = h2
  (+se, +d) = h3
  seen.at(l, y, ks, ys, n, s, two, w, t, vm, v, u1, vs, ws, v2, t2, se, d, moved(two, zh, vs, vm, v, ws, v2, f, fm, r))

# LEMMA
def seen(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +last: Bool, +zh: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +vm: Vs(), +v: Mm.Buffers, +u1: Mm.Buffers, +vs: Vs(), +ws: Vs(), +z0: {W.Size(v, 0) == W.Size(w, 0) : Mu()}, +f: Tr.From(two, vs, zh), +fm: Tr.From(two, vm, zh), +r: Turn(vs, w, ws, u1), +se: Wt.Sees(l, y, ks, ys, n, s, two, last, w, t, v), +o: Wt.Touches.own(Be.Touched(vs, w), l, y, ks, ys, n, s, two, last, w)) ->
  Hp.Ex(Vs(), us => Hp.Ex(Mm.Buffers, v3 => Hp.Ex(Mm.Buffers, t3 => Seen(l, y, ks, ys, n, s, two, w, t, vm, v, u1, vs, ws, us, v3, t3)))):
  seen.of(l, y, ks, ys, n, s, two, zh, w, t, vm, v, u1, vs, ws, f, fm, Wt.code(Ma.Turn(), l, y, ks, ys, n, s, two, last, vs, t, v, ws, w, u1, r, z0, se, o))
