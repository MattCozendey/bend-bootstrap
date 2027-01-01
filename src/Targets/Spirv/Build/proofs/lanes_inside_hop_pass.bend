# The pass of a lane at the turn to the next call
# ===============================================
#
# As ./lanes_inside_stay.bend, for the turn that leaves the call: what the lane did, what it sees there, and the memory of the first lane. LEMMA passed

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/may_loose.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_own_notes.bend as On
import ./lanes_own_rule.bend as Os
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./lanes_track.bend as Tr
import ./lanes_walk_more.bend as Wm
import ./lanes_behind_sees.bend as Be
import ./lanes_inside_store.bend as Sr
import ./lanes_inside_more.bend as Mr
import ./lanes_inside_mute.bend as Mu
import ./lanes_inside_ended.bend as En
import ./lanes_inside_ahead.bend as Ah
import ./lanes_lane.bend as L
import ./lanes_inside_stays.bend as Sy
import ./lanes_inside_counts.bend as Ct
import ./lanes_inside_did.bend as Did
import ./lanes_host_starts.bend as Hs
import ./lanes_inside_onward.bend as Onw
import ./lanes_says.bend as Lss
import ./lanes_inside_turn.bend as Itn
import ../../Machine/proofs/together.bend as T
import ./lanes_walk_turn.bend as Wt
import ./lanes_inside_quit.bend as Qu
import ./lanes_inside_headed.bend as Hx
import ./lanes_inside_blank.bend as Bk
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_next_joined.bend as Jo
import ./lanes_inside_stay.bend as Isy
import ./lanes_inside_seen.bend as Ise
import ./lanes_behind_lane.bend as Bl2

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

def Mu() -> Data:
  Maybe<&2, U32>

# us, v3: the machine and the slice of the lane behind the turn, t3: what the walk has there, with the notes
def Passed(+g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +cs: S.Cells, +s: S.Space, +ks: Os.Spots(), +ms: N.Halfs(), +n: Nat, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +ws: Vs(), +u1: Mm.Buffers) -> Type:
  Sigma<&2, &1, Vs(), us => Sigma<&2, &1, Mm.Buffers, v3 => Sigma<&2, &1, Mm.Buffers, t3 => Gc.And(Gc.And(Ah.Did(g, l, own, cs, s, vm, more, v, us, v3), Ise.Alike(ws, us)), Gc.And(Wt.Sees(l, N.Prog.layout(g), ks, ms, n, s, N.Prog.two(g), False{}, u1, t3, v3), {Me.Read(v3, 0, 0) == Me.Read(t3, 0, 0) : Mu()})) & Ah.Rises(l, v, v3)>>>

def status(+a: Mu(), +b: Mu(), h: Gc.And({a == Some{0} : Mu()}, {b == Some{0} : Mu()})) -> {a == b : Mu()}:
  (+x, +y) = h
  Equal.trans(Mu(), a, Some{0}, b, x, Equal.sym(Mu(), b, Some{0}, y))

def kept.of(+l: Nat, +y: Rt.Layout, +ks: Os.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +last: Bool, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, h: Wt.Sees(l, y, ks, ys, n, s, two, last, w, t, v)) -> N.Notes.kept(ys, n, s, w, t):
  (_, (a, _)) = h
  a

# the word of the status: of the lane, and of the walk with the notes
def still(+l: Nat, +y: Rt.Layout, +ks: Os.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +u1: Mm.Buffers, +t3: Mm.Buffers, +v3: Mm.Buffers, +q1: S.Control.is(u1, 0, 0), +z3: S.Control.is(v3, 0, 0), +se: Wt.Sees(l, y, ks, ys, n, s, two, False{}, u1, t3, v3)) -> {Me.Read(v3, 0, 0) == Me.Read(t3, 0, 0) : Mu()}:
  status(Me.Read(v3, 0, 0), Me.Read(t3, 0, 0), (z3, Equal.trans(Mu(), Me.Read(t3, 0, 0), Me.Read(u1, 0, 0), Some{0}, Equal.sym(Mu(), Me.Read(u1, 0, 0), Me.Read(t3, 0, 0), Bl2.reads(u1, t3, 0, Bl2.buffer.first(u1, t3, Jo.silent(u1, t3, ys, n, s, kept.of(l, y, ks, ys, n, s, two, False{}, u1, t3, v3, se))))), q1)))

def alike.of(+l: Nat, +y: Rt.Layout, +ks: Os.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +vs: Vs(), +vm: Vs(), +more: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +ws: Vs(), +u1: Mm.Buffers, +us: Vs(), +v3: Mm.Buffers, +t3: Mm.Buffers, +ts: T.Touches(), h: En.Done(l, y, ks, ys, n, s, two, vs, vm, more, w, t, v, ws, u1, us, v3, t3, ts)) -> Gc.And(Ise.Alike(ws, us), Wt.Sees(l, y, ks, ys, n, s, two, False{}, u1, t3, v3)):
  ((_, a), (b, _)) = h
  (a, b)

def out(+g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m1: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ms: N.Halfs(), +last: Bool, +z: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +own: Maybe<&2, S.Own>, +es: Es(), +ns: List<&2, S.Noted>, +x0: S.Cpu, +u0: Mm.Buffers, +m0: Os.Words(), +hs: N.Halfs(), +j: Nat, +more: Vs(), +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +ws: Vs(), +u1: Mm.Buffers, +z1: S.Cpu, +f: Hx.Facts(Hs.Word.count(), g, x, l, cs, m1, ks, s, p, ms, N.Task.count(own, es, ns), last, z, vs, vm, w, t, v), +la: Qu.Lane(vm, more, v, bs, start, size, wd, me), +mu: Mu.Mute(L.Deed.of(Gr.U(l), Me.St{Gt.Lane.vars(vm, more), bs})), +q1: S.Control.is(u1, 0, 0),
  +mr: Mr.More(l, N.Prog.two(g), Kr.Rule(Hs.Word.count(), x, p), On.Notes(ms, N.Task.count(own, es, ns), s), vs, w, ws, u1), +as: Did.Asks(l, own, N.Prog.two(g), s, p, more, vs, w, u1, v), ed: Sy.Ends(l, w, u1), h: En.Comes(l, N.Prog.layout(g), ks, ms, N.Task.count(own, es, ns), s, N.Prog.two(g), vs, vm, more, w, t, v, ws, u1)) -> Passed(g, l, own, cs, s, ks, ms, N.Task.count(own, es, ns), vm, more, v, ws, u1):
  (+us, (+v3, (+t3, (+ts, +dn)))) = h
  +n = N.Task.count(own, es, ns)
  +di = {Did.did(Hs.Word.count(), g, x, l, cs, m1, ks, s, p, ms, n, last, z, vs, vm, w, t, v, own, Gr.U(l), more, bs, start, size, wd, me, ws, u1, us, v3, t3, ts, f, la, mu, mr, as, dn) : Ah.Did(g, l, own, cs, s, vm, more, v, us, v3)}
  +al = {alike.of(l, N.Prog.layout(g), ks, ms, n, s, N.Prog.two(g), vs, vm, more, w, t, v, ws, u1, us, v3, t3, ts, dn) : Gc.And(Ise.Alike(ws, us), Wt.Sees(l, N.Prog.layout(g), ks, ms, n, s, N.Prog.two(g), False{}, u1, t3, v3))}
  +se = {K.p2.snd(Ise.Alike(ws, us), Wt.Sees(l, N.Prog.layout(g), ks, ms, n, s, N.Prog.two(g), False{}, u1, t3, v3), al) : Wt.Sees(l, N.Prog.layout(g), ks, ms, n, s, N.Prog.two(g), False{}, u1, t3, v3)}
  (us, (v3, (t3, (((di, K.p2.fst(Ise.Alike(ws, us), Wt.Sees(l, N.Prog.layout(g), ks, ms, n, s, N.Prog.two(g), False{}, u1, t3, v3), al)), (se, still(l, N.Prog.layout(g), ks, ms, n, s, N.Prog.two(g), u1, t3, v3, q1, Itn.status.of(g, l, own, cs, s, vm, more, v, us, v3, di), se))),
    Did.rises(Hs.Word.count(), g, x, l, cs, m1, ks, s, p, ms, n, last, z, vs, vm, w, t, v, more, ws, u1, us, v3, t3, ts, f, dn, ed)))))

# LEMMA. The pass of the lane at the turn to the next call
def passed(+g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m1: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ms: N.Halfs(), +last: Bool, +z: S.Cpu, +vs: Isy.Vs(), +vm: Isy.Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +own: Maybe<&2, S.Own>, +es: Isy.Es(), +ns: List<&2, S.Noted>, +x0: S.Cpu, +u0: Mm.Buffers, +m0: Os.Words(), +hs: N.Halfs(), +j: Nat, +more: Isy.Vs(), +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +ws: Isy.Vs(), +u1: Mm.Buffers, +z1: S.Cpu, +goes: Bool, +sd: Gc.And(Sr.Stand(Hs.Word.count(), g, x, l, cs, m1, ks, s, p), Ct.Near(s, p)),
  +sz: {W.Size(v, 0) == W.Size(w, 0) : Maybe<&2, U32>}, +mi: Itn.Mine(l, vm, more, v, Gr.U(l), bs, start, size, wd, me), +fm: Gt.Full(vm), +tm: Wm.Two.is(vm, Gr.U(N.Prog.two(g))), +z0: S.Control.is(v, 0, 0), +q1: S.Control.is(u1, 0, 0), +fr: Tr.From(N.Prog.two(g), vs, z), +tu: N.Turned(N.Prog.two(g), vs, w, ws, u1), +cy: S.Vars.cpu(ws, z1), +says: Lss.Step.says(Tr.Act.turn{}, False{}, goes, last, Kr.Rule(Hs.Word.count(), x, p), N.Prog.two(g), z, w, z1, u1),
  hm: Gc.And(Mr.More(l, N.Prog.two(g), Kr.Rule(Hs.Word.count(), x, p), On.Notes(ms, N.Task.count(own, es, ns), s), vs, w, ws, u1), Isy.Count(l, s, w, u1)), ed: Sy.Ends(l, w, u1), +pa: Isy.Parked(l, own, more), +on: Ah.Goes.on(g, l, own, es, cs, s, Ah.At{x0, u0, m0, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}, vm, v)) -> Passed(g, l, own, cs, s, ks, ms, N.Task.count(own, es, ns), vm, more, v, ws, u1):
  (+st, +ne) = sd
  (+la, (+mu, +num)) = mi
  (+mr, +co) = hm
  +two = N.Prog.two(g)
  +cn = N.Task.count(own, es, ns)
  +ru = Kr.Rule(Hs.Word.count(), x, p)
  +to = {Onw.open(g, l, own, es, cs, s, Ah.At{x0, u0, m0, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}, vm, v, on) : Onw.Told(g, l, cs, s, x0, u0, m0, ks, hs, ms, cn, j, z, w, t, last, vm, v)}
  +rn = {Onw.run.of(g, vs, w, ws, u1, tu) : Gt.Runs(Ma.Turn(), 0, 0, vs, w, ws, u1)}
  +sa = {Itn.says(goes, last, ru, two, z, w, z1, u1, vs, ws, fr, rn, says) : Itn.Says(two, last, ru, Be.Touched(vs, w))}
  +lo = {Itn.low.of(two, last, ru, Be.Touched(vs, w), sa) : Isy.Yes(Ls.Touches.may(Gr.U(two), Be.Touched(vs, w)))}
  +f = {Itn.facts(Hs.Word.count(), g, x, l, cs, m1, ks, s, p, ms, cn, last, z, vs, vm, w, t, v, x0, u0, m0, hs, j, ws, u1, sz, st, sa, mr, fr, fm, tm, to) : Hx.Facts(Hs.Word.count(), g, x, l, cs, m1, ks, s, p, ms, cn, last, z, vs, vm, w, t, v)}
  out(g, x, l, cs, m1, ks, s, p, ms, last, z, vs, vm, w, t, v, own, es, ns, x0, u0, m0, hs, j, more, bs, start, size, wd, me, ws, u1, z1, f, la, mu, q1, mr, ((z0, q1), (lo, Isy.lent(l, own, s, p, more, w, u1, ne, co, pa))), ed,
    Bk.ended(Hs.Word.count(), g, x, l, cs, m1, ks, s, p, ms, cn, last, z, vs, vm, w, t, v, Gr.U(l), more, bs, start, size, wd, me, ws, u1, rn, f, la, Itn.goes.of(L.Deed.of(Gr.U(l), Me.St{Gt.Lane.vars(vm, more), bs}), mu), num, mr))

