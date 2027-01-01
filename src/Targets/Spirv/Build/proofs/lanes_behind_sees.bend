# What a lane sees behind the turn of a walk
# ==========================================
#
# The walk is at the machine zh and the buffers w; the lane sees v of it, with its notes (Sees of ./lanes_walk_turn.bend). LEMMA seen: when the walk makes a turn there (Tr.Step), then the turn that the lane made on v is the same turn, and the lane sees the buffers behind it.
# The premise Own: what the track says of the touches of a turn gives that they are of the lane (`own` of ./lanes_own_rule.bend).
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/proofs/run.bend as R
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./lanes_turns.bend as Tu
import ./lanes_says.bend as Sy
import ./lanes_track.bend as Tr
import ./lanes_hosted.bend as Ho
import ./lanes_meets.bend as Mt
import ./lanes_road.bend as Rl
import ./lanes_next_turn.bend as Nx
import ./lanes_since_flag.bend as Sf
import ./lanes_over_run.bend as Ov
import ./lanes_sprung.bend as Sp
import ./lanes_enters.bend as En
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ./lanes_holds.bend as H
import ./lanes_walk_turn.bend as Wt
import ./lanes_walk_more.bend as Wm
import ./lanes_walk_reads.bend as Wr
import ../../Machine/proofs/may_memory.bend as Mo
import ../../../../Shared/proofs/u32_group.bend as Gr

def Vs() -> Data:
  List<&2, U32>

def Touched(+vs: Vs(), +w: Mm.Buffers) -> T.Touches():
  T.Code.touches(Ma.Turn(), 0, 0, 0, vs, w)

# the turn goes through
def Ran(+vs: Vs(), +w: Mm.Buffers) -> Data:
  Hp.Ex(Me.St, r => {Me.Code.run(Ma.Turn(), 0, 0, 0, vs, w) == Some{r} : Maybe<&2, Me.St>})

# vs: the variables with which the track speaks of the turn
def Own(+q: Ck.Rule, +l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +last: Bool, +zh: S.Cpu, +w: Mm.Buffers) -> Type:
  @+vs: Vs() -> Tr.From(two, vs, zh) -> Ran(vs, w) -> Mo.Yes(Mo.Touches.may(q, Touched(vs, w))) -> {Wr.Reads.own(Touched(vs, w), two, last) == True{} : Bool} -> Wt.Touches.own(Touched(vs, w), l, y, ks, ys, n, s, two, last, w)

# ws and v2: what the lane has behind its turn
def Seen(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +zh: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers, +ws: Vs(), +v2: Mm.Buffers) -> Data:
  Gc.And(S.Vars.cpu(ws, z1), Hp.Ex(Vs(), vs => Hp.Ex(Mm.Buffers, t2 => Gc.And(Wt.Sees(l, y, ks, ys, n, s, two, False{}, u1, t2, v2), Wt.Same(t, v, Touched(vs, w), t2, v2)))))

def lane.end(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +zh: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers, +ws0: Vs(), +v0: Mm.Buffers, +vs: Vs(), +xs: Vs(), +xs2: Vs(), cp: S.Vars.cpu(xs, z1),
  h: Wt.Back(Ma.Turn(), l, y, ks, ys, n, s, two, vs, t, v, xs, w, u1, Me.St{xs2, v0}), +q: {Ts.Only(ws0, Ts.Kept()) == Ts.Only(xs2, Ts.Kept()) : Gt.Vars()}) -> Seen(l, y, ks, ys, n, s, two, zh, w, t, v, z1, u1, ws0, v0):
  (+e, (+t2, +d)) = h
  (Wm.same.cpu(xs2, ws0, z1, Equal.sym(Gt.Vars(), Ts.Only(ws0, Ts.Kept()), Ts.Only(xs2, Ts.Kept()), q), (%Equal.sym(Vs(), xs2, xs, e) : S.Vars.cpu(_, z1); cp)), (vs, (t2, d)))

# the lane's turn is the one with the variables vs
def lane(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +zh: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers, +vm: Vs(), +ws0: Vs(), +v0: Mm.Buffers, +vs: Vs(), +xs: Vs(), +cp: S.Vars.cpu(xs, z1), +run: {Me.Code.run(Ma.Turn(), 0, 0, 0, vm, v) == Some{Me.St{ws0, v0}} : Maybe<&2, Me.St>},
  +a: Wt.After(Ma.Turn(), l, y, ks, ys, n, s, two, vs, t, v, xs, w, u1), h: Ts.Same(Ts.Kept(), R.Run(Ma.Turn(), 0, 0, vs, v), Me.St{ws0, v0})) -> Seen(l, y, ks, ys, n, s, two, zh, w, t, v, z1, u1, ws0, v0):
  (+xs2, h1) = h
  (+r, h2) = h1
  (+q, _) = h2
  +b = {Wt.back(Ma.Turn(), l, y, ks, ys, n, s, two, vs, t, v, xs, w, u1, Me.St{xs2, v0}, r, a) : Wt.Back(Ma.Turn(), l, y, ks, ys, n, s, two, vs, t, v, xs, w, u1, Me.St{xs2, v0})}
  lane.end(l, y, ks, ys, n, s, two, zh, w, t, v, z1, u1, ws0, v0, vs, xs, xs2, cp, b, q)

# the track's turn with its own variables vs2, the one that it speaks of (vs), and the lane's
def both(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +last: Bool, +zh: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers, +vm: Vs(), +ws0: Vs(), +v0: Mm.Buffers, +vs: Vs(), +z0: {W.Size(v, 0) == W.Size(w, 0) : Maybe<&2, U32>}, +se: Wt.Sees(l, y, ks, ys, n, s, two, last, w, t, v), +o: Wt.Touches.own(Touched(vs, w), l, y, ks, ys, n, s, two, last, w),
  +fm: Tr.From(two, vm, zh), +fs: Tr.From(two, vs, zh), +run: {Me.Code.run(Ma.Turn(), 0, 0, 0, vm, v) == Some{Me.St{ws0, v0}} : Maybe<&2, Me.St>}, h: Hp.Ex(Vs(), xs => Gc.And(Wm.Turns.to(vs, w, xs, u1), S.Vars.cpu(xs, z1)))) -> Seen(l, y, ks, ys, n, s, two, zh, w, t, v, z1, u1, ws0, v0):
  match fm fs h:
    case Tuple{+f1, Tuple{+c1, +t1}} Tuple{+f2, Tuple{+c2, +t2}} Tuple{+xs, Tuple{+r, +cp}}:
      lane(l, y, ks, ys, n, s, two, zh, w, t, v, z1, u1, vm, ws0, v0, vs, xs, cp, run, Wt.code(Ma.Turn(), l, y, ks, ys, n, s, two, last, vs, t, v, xs, w, u1, r, z0, se, o),
        Ts.turn(vm, vs, v, Me.St{ws0, v0}, Wm.agree(vm, vs, zh, Gr.U(two), f1, f2, c1, c2, t1, t2), f1, f2, run))

def Same.turn(+vs: Vs(), +w: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), xs => Gc.And(Wm.Turns.to(vs, w, xs, u1), S.Vars.cpu(xs, z1)))

def ran(+vs: Vs(), +w: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers, h: Same.turn(vs, w, z1, u1)) -> Ran(vs, w):
  (+xs, (+r, _)) = h
  (Me.St{xs, u1}, r)

def says(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +last: Bool, +more: Bool, +q: Ck.Rule, +zh: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs(), +vm: Vs(), +ws0: Vs(), +v0: Mm.Buffers, +z0: {W.Size(v, 0) == W.Size(w, 0) : Maybe<&2, U32>}, +se: Wt.Sees(l, y, ks, ys, n, s, two, last, w, t, v), own: Own(q, l, y, ks, ys, n, s, two, last, zh, w),
  +fm: Tr.From(two, vm, zh), +run: {Me.Code.run(Ma.Turn(), 0, 0, 0, vm, v) == Some{Me.St{ws0, v0}} : Maybe<&2, Me.St>}, h: Tr.Step(Tr.Act.turn{}, two, zh, w, z1, u1, gs), k: Sy.Step.says(Tr.Act.turn{}, False{}, more, last, q, two, zh, w, z1, u1)) -> Seen(l, y, ks, ys, n, s, two, zh, w, t, v, z1, u1, ws0, v0):
  match h k:
    case Tuple{+vs2, Tuple{+ws2, Tuple{Tuple{+f2, Tuple{+c2, +t2}}, Tuple{Tuple{_, +r2}, Tuple{+cp, _}}}}} Tuple{_, Tuple{+vs, Tuple{Tuple{+f, Tuple{+c, +t0}}, Tuple{_, Tuple{+my, +rd}}}}}:
      +sm = {Wm.any(vs2, vs, w, ws2, u1, zh, z1, Gr.U(two), f2, f, c2, c, t2, t0, r2, cp) : Same.turn(vs, w, z1, u1)}
      both(l, y, ks, ys, n, s, two, last, zh, w, t, v, z1, u1, vm, ws0, v0, vs, z0, se, own(vs)((f, (c, t0)))(ran(vs, w, z1, u1, sm))(my)(rd), fm, (f, (c, t0)), run, sm)
