# From the state to the next call
# ===============================
#
# The lane is on its way since the call c (Goes.on of ./lanes_inside_ahead.bend), with all that the state says (Ground of ./lanes_behind_ground.bend). Turn: its next turn is a sure jump at the depth 1. LEMMA goes: so the walk comes to the next call (Behind of ./lanes_behind_open.bend), and what the program means is as before.
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_on_view.bend as V
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_sees.bend as Se
import ./lanes_all.bend as Tl
import ./lanes_next_call.bend as Nc
import ./lanes_rest.bend as Re
import ./lanes_went.bend as We
import ./lanes_steps.bend as Ts
import ./lanes_known_on.bend as Ko
import ./lanes_saves_on.bend as So
import ./lanes_quits_saves.bend as Qs
import ./lanes_lane_vars.bend as Lv
import ./lanes_turn_last.bend as Lg
import ./lanes_inside_law.bend as I
import ./lanes_inside_count.bend as Co
import ./lanes_inside_on.bend as On
import ./lanes_inside_view.bend as Iv
import ./lanes_inside_busy.bend as Bu
import ./lanes_bulk.bend as Bk
import ./lanes_inside_step.bend as St
import ./lanes_inside_kept.bend as Ky
import ./lanes_inside_same.bend as Sm
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_clause.bend as Cl
import ./lanes_inside_before.bend as Bf
import ./lanes_inside_ran.bend as Rn
import ./lanes_inside_turned.bend as Td
import ./lanes_inside_moves.bend as Mv
import ./lanes_inside_after.bend as Af
import ./lanes_inside_run.bend as Ru
import ./lanes_inside_plain.bend as Pl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nl
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/proofs/group.bend as Gp
import ../../Machine/proofs/writes.bend as W
import ../../tuning.bend as Tn
import ./lane_named.bend as Nn
import ./lanes_apart.bend as Ap
import ./lanes_here_flat.bend as Hf
import ./lanes_here_slice.bend as Sl
import ./lanes_here_state.bend as He
import ./lanes_holds.bend as H
import ./lanes_next_frames.bend as Nf
import ./lanes_next_joined.bend as Jo
import ./lanes_next_memory.bend as Nm
import ./lanes_next_watched.bend as Nw
import ./lanes_stands_now.bend as No
import ./lanes_stands_piece.bend as Pi
import ./lanes_stands_watch.bend as Wt
import ./lanes_turns.bend as Tu
import ./lanes_watch.bend as Wa
import ./lanes_words.bend as Lw
import ./lanes_here_piece.bend as Hp2
import ./lanes_here_thin.bend as Ht
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L0
import ./lanes_behind_here.bend as Be
import ./lanes_behind_ground.bend as Bg
import ./lanes_behind_off.bend as Of
import ./lanes_reads.bend as Rd
import ./lanes_start_saved.bend as Sd
import ./lanes_inside_save.bend as Is
import ./lanes_lane_call.bend as Lc
import ./lanes_end_proof.bend as En
import ./lanes_block.bend as Bl
import ./lanes_meets.bend as Mt
import ./lanes_next_turn.bend as Nx
import ./lanes_next_means.bend as Me2
import ./lanes_next_near.bend as Ne
import ./lanes_jump_tasks.bend as J
import ./lanes_sprung.bend as Sp
import ./lanes_track.bend as Tr
import ./lanes_host_starts.bend as Hs
import ./lanes_stands_watch.bend as Wtr
import ./lanes_behind_sees.bend as Bs
import ./lanes_behind_lane.bend as Bn
import ./lanes_behind_sure.bend as Su
import ./lanes_jump_rest.bend as Jr
import ../../Machine/proofs/group.bend as Sl0
import ./lanes_live.bend as Liv
import ./lanes_walk_more.bend as Wm
import ./lanes_bulk.bend as Blk
import ./lanes_since_size.bend as Ssz
import ./lanes_behind_start.bend as Bst
import ./lanes_behind_open.bend as Bo

def Mu() -> Data:
  Maybe<&2, U32>

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

def Spots() -> Data:
  List<&2, Gc.Spot>

# the turn of the machine from vm and v to ws and v2
def Turn(+vm: Vs(), +v: Mm.Buffers, +ws: Vs(), +v2: Mm.Buffers) -> Data:
  Gc.And({Me.Code.run(Ma.Turn(), 0, 0, 0, vm, v) == Some{Me.St{ws, v2}} : Maybe<&2, Me.St>}, Gc.And(Su.Leaps(ws, v2), Gc.And(S.Vars.has(ws, Ma.Sp(), 1), Bn.Steady(v2))))

def Step(t: N.Turn) -> Fl.Step:
  match t:
    case N.Turn{_, _, s, _, _, _}:
      s

# The lane and the walk
# ---------------------

# the lane works, so the walk does
def status(l: Nat, +two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +cv: S.Control.is(v, 0, 0), h: N.Status.now(l, two, w, v)) -> S.Control.is(w, 0, 0):
  match l h:
    case 0n Inl{Tuple{+a, _}}:
      a
    case 0n Inr{Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+e, _}}}}}, _}}:
      Equal.trans(Mu(), Me.Read(w, 0, 0), Me.Read(v, 0, 0), Some{0}, e, cv)
    case 1n+_ Inl{+a}:
      a
    case 1n+_ Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+e, _}}}}}}:
      Equal.trans(Mu(), Me.Read(w, 0, 0), Me.Read(v, 0, 0), Some{0}, e, cv)

# the machine of the lane has the number two
def two.at(+l: Nat, +two: Nat, +vs: Vs(), +f: Gt.Full(Blk.Of.machine(vs)), h: Iv.Fixed(l, two, vs)) -> Wm.Two.is(Blk.Of.machine(vs), Gr.U(two)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+a, _}}}}}}:
      Blk.front.at(vs, Ma.Two(), Gr.U(two), f, {==}, a)

def from(+two: Nat, +vm: Vs(), +z: S.Cpu, +f: Gt.Full(vm), +t: Wm.Two.is(vm, Gr.U(two)), h: Ah.Machine(z, vm)) -> Tr.From(two, vm, z):
  (+c, _) = h
  (f, (c, t))

# Since the call
# --------------

def turn.of(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +es: Es(), +cs: S.Cells, +s: S.Space, +z: S.Cpu, +b: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +j: Nat, +zh: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +vm: Vs(), +v: Mm.Buffers, +ws: Vs(), +v2: Mm.Buffers,
  +f: Gt.Full(vm), +tw: Wm.Two.is(vm, Gr.U(N.Prog.two(g))), +cv: S.Control.is(v, 0, 0), +sv: {W.Size(v, 0) == Some{Gr.U(Sl0.Slice.size(N.Prog.two(g)))} : Mu()}, +sb: {W.Size(b, 0) == Some{Gr.U(Sl0.Slice.size(N.Prog.two(g)))} : Mu()}, k: Turn(vm, v, ws, v2),
  h: Ah.Goes.on(g, l, own, es, cs, s, Ah.At{z, b, m, ks, hs, ns, ms}, Ah.Now{j, zh, w, t, last}, vm, v)) -> Bo.Turn(j, last, g, l, N.Task.count(own, es, ns), s, ks, ms, z, b, zh, w, hs, t, v, vm, ws, v2):
  match g k h:
    case N.Prog{+bs, +n, +y, +top, +two, +mk} Tuple{+run, Tuple{+lp, Tuple{+sp, +st}}} Tuple{+si, Tuple{Tuple{+ma, Tuple{Tuple{+so, +ur}, +an}}, Tuple{+nk, Tuple{Tuple{_, +vw}, +sc}}}}:
      +g = {N.Prog{bs, n, y, top, two, mk} : N.Prog}
      +sw = {Equal.trans(Mu(), W.Size(w, 0), W.Size(b, 0), Some{Gr.U(Sl0.Slice.size(two))}, Ssz.since(j, l, g, z, b, zh, w, last, hs, si), sb) : {W.Size(w, 0) == Some{Gr.U(Sl0.Slice.size(two))} : Mu()}}
      ((si, (lp, (sp, (st, (status(l, two, w, v, cv, so), cv))))), ((((ur, an), (nk, (vw, sc))), nk), (Equal.trans(Mu(), W.Size(v, 0), Some{Gr.U(Sl0.Slice.size(two))}, W.Size(w, 0), sv, Equal.sym(Mu(), W.Size(w, 0), Some{Gr.U(Sl0.Slice.size(two))}, sw)), (from(two, vm, zh, f, tw, ma), run))))

def call.size(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +k: Nt.Wd, +cs: S.Cells, +s: S.Space, +x: S.Cpu, +u: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: Spots(), +hs: N.Halfs(), +xs: List<&2, S.Noted>, +ys: N.Halfs(), h: Ah.Start.is(g, l, own, c, es, k, cs, s, Ah.At{x, u, m, ks, hs, xs, ys})) -> {W.Size(u, 0) == Some{Gr.U(Sl0.Slice.size(N.Prog.two(g)))} : Mu()}:
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{Tuple{Tuple{Tuple{_, +a}, _}, _}, _}:
      a

# What the program means
# ----------------------

def blocks.at(g: N.Prog, q: Ss.Fix, +u: Mm.Buffers, h: Bst.Loaded(g, q, u)) -> {N.Prog.blocks(g) == Ss.Fix.bs(q) : S.Blocks()}:
  match g q h:
    case N.Prog{_, _, _, _, _, _} Ss.Fix{_, _, _, _, _} Tuple{Tuple{Tuple{_, +e}, _}, _}:
      e

def means(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, a: S.All, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Es(), +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys) : St.Ts()}, +eb: {N.Prog.blocks(g) == Ss.Fix.bs(q) : S.Blocks()},
  right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, a)) -> Bo.Means(q, sp, xs, ys, N.All.said(a), N.All.check(a), own, l, c, es):
  match a eq me:
    case S.All{+ts, +ss, +ck} +eq me:
      (rt, _) = right
      %eb : Liv.Right(_, sp) & J.Means(_, sp, Me2.All(xs, ys, ss, ck, own, l, c, es))
      (rt, (%eq : J.Means(N.Prog.blocks(g), sp, S.All{_, ss, ck}); me))

# the premise Frees.law of ./lanes_jump_rest.bend, for any number of pages
def Free(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ns: List<&2, S.Noted>, +k: Nt.Wd, +m: List<&2, Nt.Wd>, +ks: Spots(), +s: S.Space, +ms: N.Halfs(), +zh: S.Cpu, +w: Mm.Buffers) -> Type:
  @+pg: Nat -> Jr.Frees.law(n9, last, g, He.With(x, pg), l, Bo.Pose(own, c, es, ns, k, m, s), Ht.Thin(l, m, ks, s), zh, w, ms, N.Task.count(own, es, ns), s)

def old(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), h: Bg.State(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, a0, j0, b0), u, a, i, cs, xs, ys, own, c, es)) ->
  Gc.And({N.Prog.blocks(g) == Ss.Fix.bs(q) : S.Blocks()}, {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys) : St.Ts()}):
  match h:
    case Tuple{Tuple{+ol, _}, Tuple{_, +eq}}:
      (blocks.at(g, q, C.St.bs(u), Bst.old(g, q, sp, r, e, wd, d, l, w0, most, a0, j0, b0, a, i, C.St.bs(u), ol)), eq)

def task.at(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), h: Bg.State(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, a0, j0, b0), u, a, i, cs, xs, ys, own, c, es)) ->
  {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys) : St.Ts()}:
  match h:
    case Tuple{_, Tuple{_, +eq}}:
      eq

def turn(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(),
  +j: Nat, +zh: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +ws: Vs(), +v2: Mm.Buffers, ln: Bg.Lane(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, a0, j0, b0), x, u), +sr: Ah.Start.is(g, l, own, c, es, k, cs, s, Ah.At{z, b, m, ks, hs, ns, ms}),
  +go: Ah.Goes.on(g, l, own, es, cs, s, Ah.At{z, b, m, ks, hs, ns, ms}, Ah.Now{j, zh, w, t, last}, Blk.Of.machine(C.St.vs(x)), Qs.At(l, N.Prog.two(g), C.St.bs(x))), +tn: Turn(Blk.Of.machine(C.St.vs(x)), Qs.At(l, N.Prog.two(g), C.St.bs(x)), ws, v2)) -> Bo.Turn(j, last, g, l, N.Task.count(own, es, ns), s, ks, ms, z, b, zh, w, hs, t, Qs.At(l, N.Prog.two(g), C.St.bs(x)), Blk.Of.machine(C.St.vs(x)), ws, v2):
  match ln:
    case Tuple{Tuple{Tuple{_, +f}, _}, Tuple{Tuple{_, Tuple{Tuple{_, Tuple{_, +sv}}, Tuple{+cv, +fx}}}, _}}:
      turn.of(g, l, own, es, cs, s, z, b, m, ks, hs, ns, ms, j, zh, w, t, last, Blk.Of.machine(C.St.vs(x)), Qs.At(l, N.Prog.two(g), C.St.bs(x)), ws, v2, f, two.at(l, N.Prog.two(g), C.St.vs(x), f, fx), cv, sv, call.size(g, l, own, c, es, k, cs, s, z, b, m, ks, hs, ns, ms, sr), tn, go)

def goes.by(+n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl: Nx.Next.law(), ml: Mt.Meets.law(), +g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(),
  +j: Nat, +zh: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +ws: Vs(), +v2: Mm.Buffers, right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, a), +tn: Bo.Turn(j, last, g, l, N.Task.count(own, es, ns), s, ks, ms, z, b, zh, w, hs, t, Qs.At(l, N.Prog.two(g), C.St.bs(x)), Blk.Of.machine(C.St.vs(x)), ws, v2), +lo: Me2.Low(own, es, Bl.Call.below(c)), fr: Free(n9, last, g, q, l, own, c, es, ns, k, Be.Mem(l, m), ks, s, ms, zh, w), +out: Mm.Buffers,
  sa: Be.Stands(g, q, cs, l, s, c, k, z, b, ks, own, es, ns, ms, out, Be.Mem(l, m)), h: Gc.And({N.Prog.blocks(g) == Ss.Fix.bs(q) : S.Blocks()}, {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys) : St.Ts()})) ->
  Hp.Ex(Nat, p => Bo.Behind(n9, last, g, q, p, l, Bo.Pose(own, c, es, ns, k, Be.Mem(l, m), s), z, b, N.Task.count(own, es, ns), s, Be.Mem(l, m), ks, ms, zh, w, hs, t, Qs.At(l, N.Prog.two(g), C.St.bs(x)), ws, v2)) & Bo.Means(q, sp, xs, ys, N.All.said(a), N.All.check(a), own, l, c, es):
  (+eb, +eq) = h
  Bo.met(n9, big, nl, ml, j, last, g, q, cs, l, N.Task.count(own, es, ns), s, Be.Mem(l, m), ks, ms, out, z, b, zh, w, hs, t, Qs.At(l, N.Prog.two(g), C.St.bs(x)), Blk.Of.machine(C.St.vs(x)), ws, v2, sp, xs, ys, N.All.said(a), N.All.check(a), own, c, es, ns, k, lo, means(g, q, sp, r, e, wd, a, xs, ys, own, l, c, es, eq, eb, right, me), fr, tn, sa)

def goes.of(+n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl: Nx.Next.law(), ml: Mt.Meets.law(), +g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(),
  +j: Nat, +zh: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +ws: Vs(), +v2: Mm.Buffers, right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, a) & S.Call.suits(N.Prog.blocks(g), c), +sz: Bg.Sized(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, a0, j0, b0), x, u), +ln: Bg.Lane(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, a0, j0, b0), x, u), +st: Bg.State(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, a0, j0, b0), u, a, i, cs, xs, ys, own, c, es),
  +sa: Ah.Space.is(l, cs, s), +sr: Ah.Start.is(g, l, own, c, es, k, cs, s, Ah.At{z, b, m, ks, hs, ns, ms}), +go: Ah.Goes.on(g, l, own, es, cs, s, Ah.At{z, b, m, ks, hs, ns, ms}, Ah.Now{j, zh, w, t, last}, Blk.Of.machine(C.St.vs(x)), Qs.At(l, N.Prog.two(g), C.St.bs(x))),
  +wa: Cl.Words(g, own, c, es, k, cs, s, Ah.At{z, b, m, ks, hs, ns, ms}, So.Out(N.Prog.two(g), C.St.vs(x), Qs.At(l, N.Prog.two(g), C.St.bs(x)))), +tn: Turn(Blk.Of.machine(C.St.vs(x)), Qs.At(l, N.Prog.two(g), C.St.bs(x)), ws, v2), +lo: Me2.Low(own, es, Bl.Call.below(c)), fr: Free(n9, last, g, q, l, own, c, es, ns, k, Be.Mem(l, m), ks, s, ms, zh, w)) ->
  Hp.Ex(Nat, p => Bo.Behind(n9, last, g, q, p, l, Bo.Pose(own, c, es, ns, k, Be.Mem(l, m), s), z, b, N.Task.count(own, es, ns), s, Be.Mem(l, m), ks, ms, zh, w, hs, t, Qs.At(l, N.Prog.two(g), C.St.bs(x)), ws, v2)) & Bo.Means(q, sp, xs, ys, N.All.said(a), N.All.check(a), own, l, c, es):
  (mn, +tt) = me
  goes.by(n9, big, nl, ml, g, q, sp, r, e, wd, d, l, w0, most, a0, j0, b0, x, u, a, i, cs, xs, ys, own, c, es, s, k, z, b, m, ks, hs, ns, ms, j, zh, w, t, last, ws, v2, right, mn, turn(g, q, sp, r, e, wd, d, l, w0, most, a0, j0, b0, x, u, own, c, es, cs, s, k, z, b, m, ks, hs, ns, ms, j, zh, w, t, last, ws, v2, ln, sr, go, tn), lo, fr,
    So.Out(N.Prog.two(g), C.St.vs(x), Qs.At(l, N.Prog.two(g), C.St.bs(x))), Bst.start(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, a0, j0, b0), x, u, a, i, cs, xs, ys, own, c, es, s, k, z, b, m, ks, hs, ns, ms, Ah.Now{j, zh, w, t, last}, Blk.Of.machine(C.St.vs(x)), tt, sz, ln, st, sa, sr, go, wa), old(g, q, sp, r, e, wd, d, l, w0, most, a0, j0, b0, u, a, i, cs, xs, ys, own, c, es, st))

# LEMMA
def goes(+n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl: Nx.Next.law(), ml: Mt.Meets.law(), +g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(),
  +j: Nat, +zh: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +ws: Vs(), +v2: Mm.Buffers, right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, a), +sz: Bg.Sized(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, a0, j0, b0), x, u), +ln: Bg.Lane(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, a0, j0, b0), x, u), +st: Bg.State(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, a0, j0, b0), u, a, i, cs, xs, ys, own, c, es),
  +sa: Ah.Space.is(l, cs, s), +sr: Ah.Start.is(g, l, own, c, es, k, cs, s, Ah.At{z, b, m, ks, hs, ns, ms}), +go: Ah.Goes.on(g, l, own, es, cs, s, Ah.At{z, b, m, ks, hs, ns, ms}, Ah.Now{j, zh, w, t, last}, Blk.Of.machine(C.St.vs(x)), Qs.At(l, N.Prog.two(g), C.St.bs(x))),
  +wa: Cl.Words(g, own, c, es, k, cs, s, Ah.At{z, b, m, ks, hs, ns, ms}, So.Out(N.Prog.two(g), C.St.vs(x), Qs.At(l, N.Prog.two(g), C.St.bs(x)))), +tn: Turn(Blk.Of.machine(C.St.vs(x)), Qs.At(l, N.Prog.two(g), C.St.bs(x)), ws, v2), +lo: Me2.Low(own, es, Bl.Call.below(c)), fr: Free(n9, last, g, q, l, own, c, es, ns, k, Be.Mem(l, m), ks, s, ms, zh, w)) ->
  Hp.Ex(Nat, p => Bo.Behind(n9, last, g, q, p, l, Bo.Pose(own, c, es, ns, k, Be.Mem(l, m), s), z, b, N.Task.count(own, es, ns), s, Be.Mem(l, m), ks, ms, zh, w, hs, t, Qs.At(l, N.Prog.two(g), C.St.bs(x)), ws, v2)) & Bo.Means(q, sp, xs, ys, N.All.said(a), N.All.check(a), own, l, c, es):
  goes.of(n9, big, nl, ml, g, q, sp, r, e, wd, d, l, w0, most, a0, j0, b0, x, u, a, i, cs, xs, ys, own, c, es, s, k, z, b, m, ks, hs, ns, ms, j, zh, w, t, last, ws, v2, right, Bst.suits(g, q, sp, r, e, wd, a, xs, ys, own, l, c, es, task.at(g, q, sp, r, e, wd, d, l, w0, most, a0, j0, b0, u, a, i, cs, xs, ys, own, c, es, st), me), sz, ln, st, sa, sr, go, wa, tn, lo, fr)
