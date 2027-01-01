import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_all.bend as Tl
import ./lanes_next_call.bend as Nc
import ./lanes_saves_on.bend as So
import ./lanes_quits_saves.bend as Qs
import ./lanes_inside_step.bend as St
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_clause.bend as Cl
import ./lanes_behind_here.bend as Be
import ./lanes_behind_ground.bend as Bg
import ./lanes_meets.bend as Mt
import ./lanes_next_turn.bend as Nx
import ./lanes_host_starts.bend as Hs
import ./lanes_live.bend as Liv
import ./lanes_bulk.bend as Blk
import ./lanes_behind_start.bend as Bst
import ./lanes_behind_open.bend as Bo
import ./lanes_behind_walk.bend as Wk
import ./lanes_leaves_open.bend as Lo

# From the state to the next call, where the lane enters the frame of its last offer
# =================================================================================
#
# As ./lanes_behind_walk.bend, with Entering of ./lanes_leaves_open.bend in the place of Low.

def goes.by(+n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl: Nx.Next.law(), ml: Mt.Meets.law(), +g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Wk.Es(), +s: S.Space, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: Wk.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(),
  +j: Nat, +zh: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +ws: Wk.Vs(), +v2: Mm.Buffers, right: Liv.Right(N.Prog.blocks(g), sp), me: N.Means(N.Turn{g, q, sp, r, e, wd}, a), +tn: Bo.Turn(j, last, g, l, N.Task.count(own, es, ns), s, ks, ms, z, b, zh, w, hs, t, Qs.At(l, N.Prog.two(g), C.St.bs(x)), Blk.Of.machine(C.St.vs(x)), ws, v2), +lo: Lo.Entering(own, c, es), fr: Wk.Free(n9, last, g, q, l, own, c, es, ns, k, Be.Mem(l, m), ks, s, ms, zh, w), +out: Mm.Buffers,
  sa: Be.Stands(g, q, cs, l, s, c, k, z, b, ks, own, es, ns, ms, out, Be.Mem(l, m)), h: Gc.And({N.Prog.blocks(g) == Ss.Fix.bs(q) : S.Blocks()}, {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys) : St.Ts()})) ->
  Hp.Ex(Nat, p => Bo.Behind(n9, last, g, q, p, l, Bo.Pose(own, c, es, ns, k, Be.Mem(l, m), s), z, b, N.Task.count(own, es, ns), s, Be.Mem(l, m), ks, ms, zh, w, hs, t, Qs.At(l, N.Prog.two(g), C.St.bs(x)), ws, v2)) & Bo.Means(q, sp, xs, ys, N.All.said(a), N.All.check(a), own, l, c, es):
  (+eb, +eq) = h
  Lo.met(n9, big, nl, ml, j, last, g, q, cs, l, N.Task.count(own, es, ns), s, Be.Mem(l, m), ks, ms, out, z, b, zh, w, hs, t, Qs.At(l, N.Prog.two(g), C.St.bs(x)), Blk.Of.machine(C.St.vs(x)), ws, v2, sp, xs, ys, N.All.said(a), N.All.check(a), own, c, es, ns, k, lo, Wk.means(g, q, sp, r, e, wd, a, xs, ys, own, l, c, es, eq, eb, right, me), fr, tn, sa)

def goes.of(+n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl: Nx.Next.law(), ml: Mt.Meets.law(), +g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Wk.Es(), +s: S.Space, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: Wk.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(),
  +j: Nat, +zh: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +ws: Wk.Vs(), +v2: Mm.Buffers, right: Liv.Right(N.Prog.blocks(g), sp), me: N.Means(N.Turn{g, q, sp, r, e, wd}, a) & S.Call.suits(N.Prog.blocks(g), c), +sz: Bg.Sized(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, a0, j0, b0), x, u), +ln: Bg.Lane(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, a0, j0, b0), x, u), +st: Bg.State(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, a0, j0, b0), u, a, i, cs, xs, ys, own, c, es),
  +sa: Ah.Space.is(l, cs, s), +sr: Ah.Start.is(g, l, own, c, es, k, cs, s, Ah.At{z, b, m, ks, hs, ns, ms}), +go: Ah.Goes.on(g, l, own, es, cs, s, Ah.At{z, b, m, ks, hs, ns, ms}, Ah.Now{j, zh, w, t, last}, Blk.Of.machine(C.St.vs(x)), Qs.At(l, N.Prog.two(g), C.St.bs(x))),
  +wa: Cl.Words(g, own, c, es, k, cs, s, Ah.At{z, b, m, ks, hs, ns, ms}, So.Out(N.Prog.two(g), C.St.vs(x), Qs.At(l, N.Prog.two(g), C.St.bs(x)))), +tn: Wk.Turn(Blk.Of.machine(C.St.vs(x)), Qs.At(l, N.Prog.two(g), C.St.bs(x)), ws, v2), +lo: Lo.Entering(own, c, es), fr: Wk.Free(n9, last, g, q, l, own, c, es, ns, k, Be.Mem(l, m), ks, s, ms, zh, w)) ->
  Hp.Ex(Nat, p => Bo.Behind(n9, last, g, q, p, l, Bo.Pose(own, c, es, ns, k, Be.Mem(l, m), s), z, b, N.Task.count(own, es, ns), s, Be.Mem(l, m), ks, ms, zh, w, hs, t, Qs.At(l, N.Prog.two(g), C.St.bs(x)), ws, v2)) & Bo.Means(q, sp, xs, ys, N.All.said(a), N.All.check(a), own, l, c, es):
  (mn, +tt) = me
  goes.by(n9, big, nl, ml, g, q, sp, r, e, wd, d, l, w0, most, a0, j0, b0, x, u, a, i, cs, xs, ys, own, c, es, s, k, z, b, m, ks, hs, ns, ms, j, zh, w, t, last, ws, v2, right, mn, Wk.turn(g, q, sp, r, e, wd, d, l, w0, most, a0, j0, b0, x, u, own, c, es, cs, s, k, z, b, m, ks, hs, ns, ms, j, zh, w, t, last, ws, v2, ln, sr, go, tn), lo, fr,
    So.Out(N.Prog.two(g), C.St.vs(x), Qs.At(l, N.Prog.two(g), C.St.bs(x))), Bst.start(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, a0, j0, b0), x, u, a, i, cs, xs, ys, own, c, es, s, k, z, b, m, ks, hs, ns, ms, Ah.Now{j, zh, w, t, last}, Blk.Of.machine(C.St.vs(x)), tt, sz, ln, st, sa, sr, go, wa), Wk.old(g, q, sp, r, e, wd, d, l, w0, most, a0, j0, b0, u, a, i, cs, xs, ys, own, c, es, st))

def goes(+n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl: Nx.Next.law(), ml: Mt.Meets.law(), +g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Wk.Es(), +s: S.Space, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: Wk.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(),
  +j: Nat, +zh: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +ws: Wk.Vs(), +v2: Mm.Buffers, right: Liv.Right(N.Prog.blocks(g), sp), me: N.Means(N.Turn{g, q, sp, r, e, wd}, a), +sz: Bg.Sized(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, a0, j0, b0), x, u), +ln: Bg.Lane(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, a0, j0, b0), x, u), +st: Bg.State(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, a0, j0, b0), u, a, i, cs, xs, ys, own, c, es),
  +sa: Ah.Space.is(l, cs, s), +sr: Ah.Start.is(g, l, own, c, es, k, cs, s, Ah.At{z, b, m, ks, hs, ns, ms}), +go: Ah.Goes.on(g, l, own, es, cs, s, Ah.At{z, b, m, ks, hs, ns, ms}, Ah.Now{j, zh, w, t, last}, Blk.Of.machine(C.St.vs(x)), Qs.At(l, N.Prog.two(g), C.St.bs(x))),
  +wa: Cl.Words(g, own, c, es, k, cs, s, Ah.At{z, b, m, ks, hs, ns, ms}, So.Out(N.Prog.two(g), C.St.vs(x), Qs.At(l, N.Prog.two(g), C.St.bs(x)))), +tn: Wk.Turn(Blk.Of.machine(C.St.vs(x)), Qs.At(l, N.Prog.two(g), C.St.bs(x)), ws, v2), +lo: Lo.Entering(own, c, es), fr: Wk.Free(n9, last, g, q, l, own, c, es, ns, k, Be.Mem(l, m), ks, s, ms, zh, w)) ->
  Hp.Ex(Nat, p => Bo.Behind(n9, last, g, q, p, l, Bo.Pose(own, c, es, ns, k, Be.Mem(l, m), s), z, b, N.Task.count(own, es, ns), s, Be.Mem(l, m), ks, ms, zh, w, hs, t, Qs.At(l, N.Prog.two(g), C.St.bs(x)), ws, v2)) & Bo.Means(q, sp, xs, ys, N.All.said(a), N.All.check(a), own, l, c, es):
  goes.of(n9, big, nl, ml, g, q, sp, r, e, wd, d, l, w0, most, a0, j0, b0, x, u, a, i, cs, xs, ys, own, c, es, s, k, z, b, m, ks, hs, ns, ms, j, zh, w, t, last, ws, v2, right, Bst.suits(g, q, sp, r, e, wd, a, xs, ys, own, l, c, es, Wk.task.at(g, q, sp, r, e, wd, d, l, w0, most, a0, j0, b0, u, a, i, cs, xs, ys, own, c, es, st), me), sz, ln, st, sa, sr, go, wa, tn, lo, fr)
