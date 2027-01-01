# The lane at its call, from the whole state
# ==========================================
#
# LEMMA start: in the state before a pass (State of ./lanes_behind_ground.bend) the lane l goes on since its call c. Then it stands at c as Next.law and Meets.law ask it (Stands of ./lanes_behind_here.bend), also when the first lane has stopped the others.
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

def Es() -> Data:
  List<&2, S.Entry>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Spots() -> Data:
  List<&2, Gc.Spot>

# The program
# -----------

def same.of(+l: Nat, +two: Nat, +v: Mm.Buffers, +o: Mm.Buffers, +u: Mm.Buffers, se: Nc.Sees(two, v, o), vw: S.View.of(u, l, two, o)) -> Sl.Same(u, v):
  match se vw:
    case Tuple{Tuple{_, Tuple{_, a}}, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, b}}}}:
      Equal.trans(Mb(), Mm.Buffers.at(v, 3), Mm.Buffers.at(o, 3), Mm.Buffers.at(u, 3), a, b)

def same(+l: Nat, +two: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +u: Mm.Buffers, +sz: So.Sized(two, v), vw: S.View.of(u, l, two, So.Out(two, vs, v))) -> Sl.Same(u, v):
  same.of(l, two, v, So.Out(two, vs, v), u, Sd.sees(two, vs, v, sz), vw)

def four(d: M.Disp, +two: Nat, +w: Nat, +u: Mm.Buffers, h: M.Fits(d, two, w, u)) -> {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}:
  match d h:
    case M.Disp{_, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}:
      a

def Loaded(+g: N.Prog, +q: Ss.Fix, +u: Mm.Buffers) -> Data:
  Gc.And(Tu.Prog.has(g, q, u), Gc.And({N.Prog.layout(g) == Tn.layout() : Rt.Layout}, Nn.Fix.fine(q)))

def fine.fix(q: Ss.Fix, h: Ss.Fix.fine(q)) -> Nn.Fix.fine(q):
  Nn.fine.weak(q, h)

def loaded(g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +u: Mm.Buffers, h: N.Loaded(N.Turn{g, q, s, r, e, wd}, u)) -> Loaded(g, q, u):
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{_, Tuple{a, Tuple{_, Tuple{_, Tuple{b, c}}}}}:
      (a, (b, fine.fix(q, c)))

def layout(+g: N.Prog, +q: Ss.Fix, +u: Mm.Buffers, h: Loaded(g, q, u)) -> {N.Prog.layout(g) == Tn.layout() : Rt.Layout}:
  (_, (a, _)) = h
  a

# The call is good
# ----------------

# the call suits the program. Its parts are given back
def suits.task(+bs: S.Blocks(), +s: Fl.Step, +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Es(), h: S.Task.fine(bs, s, Nc.Runs(l, own, c, es))) -> S.Task.fine(bs, s, Nc.Runs(l, own, c, es)) & S.Call.suits(bs, c):
  (b, (+a, d)) = h
  ((b, (a, d)), a)

def suits.first(+bs: S.Blocks(), +s: Fl.Step, +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Es(), +ys: St.Ts(), h: S.Task.fine(bs, s, Nc.Runs(l, own, c, es)) & S.Call.suits(bs, c), r: S.Tasks.fine(ys, bs, s)) -> S.Tasks.fine(Con{Nc.Runs(l, own, c, es), ys}, bs, s) & S.Call.suits(bs, c):
  (a, t) = h
  ((a, r), t)

def suits.more(+x: S.Task, +rest: St.Ts(), +bs: S.Blocks(), +s: Fl.Step, +c: Ss.Call, a: S.Task.fine(bs, s, x), h: S.Tasks.fine(rest, bs, s) & S.Call.suits(bs, c)) -> S.Tasks.fine(Con{x, rest}, bs, s) & S.Call.suits(bs, c):
  (b, t) = h
  ((a, b), t)

def suits.at(xs: St.Ts(), +ys: St.Ts(), +bs: S.Blocks(), +s: Fl.Step, +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Es(), h: S.Tasks.fine(Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys), bs, s)) -> S.Tasks.fine(Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys), bs, s) & S.Call.suits(bs, c):
  match xs:
    case Nil{}:
      (a, b) = h
      suits.first(bs, s, own, l, c, es, ys, suits.task(bs, s, own, l, c, es, a), b)
    case Con{+x, +rest}:
      (a, b) = h
      suits.more(x, Tl.Tasks.at(rest, Nc.Runs(l, own, c, es), ys), bs, s, c, a, suits.at(rest, ys, bs, s, own, l, c, es, b))

def suits.all(+bs: S.Blocks(), +s: Fl.Step, +ts: St.Ts(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +c: Ss.Call, h: S.Tasks.fine(ts, bs, s) & S.Call.suits(bs, c), r: S.Said.fine(ss, bs) & S.All.once(S.All{ts, ss, ck}) & S.Named.agree(S.Tasks.named(ts, S.Saids.named(ss))) & S.Check.comes(bs, s, ck), o: N.All.real(S.All{ts, ss, ck}, bs, s)) ->
  (S.All.fine(bs, s, S.All{ts, ss, ck}) & N.All.real(S.All{ts, ss, ck}, bs, s)) & S.Call.suits(bs, c):
  (a, t) = h
  (((a, r), o), t)

def suits(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, a: S.All, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Es(), +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys) : St.Ts()}, me: N.Means(N.Turn{g, q, s, r, e, wd}, a)) -> N.Means(N.Turn{g, q, s, r, e, wd}, a) & S.Call.suits(N.Prog.blocks(g), c):
  match a eq me:
    case S.All{+ts, +ss, +ck} +eq Tuple{Tuple{t, u}, o}:
      suits.all(N.Prog.blocks(g), s, ts, ss, ck, c, (%Equal.sym(St.Ts(), ts, Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys), eq) : S.Tasks.fine(_, N.Prog.blocks(g), s) & S.Call.suits(N.Prog.blocks(g), c); suits.at(xs, ys, N.Prog.blocks(g), s, own, l, c, es, (%eq : S.Tasks.fine(_, N.Prog.blocks(g), s); t))), u, o)

# The state on
# ------------

def on(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +i: N.Far, +l: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, +ly: {N.Prog.layout(g) == Tn.layout() : Rt.Layout}, h: L.Body.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, a, cs, u, m, p, k, c)) -> No.Facts(g, q, cs, u, m, p, k, c, N.All.check(a)):
  match h:
    case Tuple{Tuple{Tuple{Tuple{+fi, _}, Tuple{Tuple{+od, _}, _}}, _}, Tuple{_, Tuple{_, Tuple{+mm, Tuple{_, Tuple{_, Tuple{+pi, _}}}}}}}:
      (fi, (od, (mm, (pi, ly))))

# The state off
# -------------

def most(+j: Nat, h: Gc.Le(2n+j, 64n)) -> Gc.Le(1n+j, Nat.sub(N.Lanes.most(), 1n)):
  h

def off.has(+y: Rt.Layout, +j: Nat, +p: U32, +k: U32, +c: U32, +sp: S.Space, h: Of.Has(y, j, p, k, c, sp)) -> Gc.Le(1n+N.Space.old(sp), N.Space.last(sp)):
  (_, (_, a)) = h
  a

def off.of(+t: N.Turn, +g: N.Prog, +e: U32, +j: Nat, +ts: List<&2, S.Task>, +sd: List<&2, Nat>, +cs: S.Cells, +u: Mm.Buffers, +p: U32, +k: U32, +c: U32, +sp: S.Space, +hl: Gc.Le(2n+j, 64n), +of: {S.Spaces.of(N.Cells.lanes(cs), 1n+j) == Some{sp} : Maybe<&2, S.Space>}, la: N.Lanes.now(Nat.sub(N.Lanes.most(), 1n), t, g, e, 2n+j, ts, sd, cs, u, p, k, c)) -> Of.Has(N.Prog.layout(g), j, p, k, c, sp):
  Of.has.one(j, t, g, e, 2n+j, ts, sd, cs, u, p, k, c, sp, of, Rd.lane.at(Nat.sub(N.Lanes.most(), 1n), j, t, g, e, 2n+j, ts, sd, cs, u, p, k, c, la, most(j, hl)))

def off(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +i: N.Far, +j: Nat, +w0: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +sp: S.Space, +hl: Gc.Le(2n+j, 64n), +of: {S.Spaces.of(N.Cells.lanes(cs), 1n+j) == Some{sp} : Maybe<&2, S.Space>}, +ly: {N.Prog.layout(g) == Tn.layout() : Rt.Layout}, h: Lc.Off.with(Some{i}, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, a, u, cs)) -> Of.Facts(N.Prog.layout(g), cs, sp):
  match h:
    case Tuple{+p, Tuple{+k, Tuple{+c, Tuple{Tuple{Tuple{Tuple{+fi, _}, Tuple{Tuple{+od, _}, _}}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +la}}}}}, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+mo, +pi}}}}, Tuple{Tuple{Tuple{+b, Tuple{+ot, _}}, _}, _}}}}}}:
      +y = {N.Prog.layout(g) : Rt.Layout}
      +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      +hs = {off.of(t, g, e, j, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs, u, p, k, c, sp, hl, of, la) : Of.Has(y, j, p, k, c, sp)}
      (fi, (od, ((b, ot), ((Of.paged(y, j, u, N.Prog.two(g), mo, p, k, c, cs, sp, hs, pi), off.has(y, j, p, k, c, sp, hs)), ly))))

def still(g: N.Prog, cs: S.Cells, +j: Nat, +s: S.Space, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: Spots(), +own: Maybe<&2, S.Own>, +es: Es(), +xs: List<&2, S.Noted>, +ys: N.Halfs(), +w: Mm.Buffers, +two: Nat,
  fa: Of.Facts(N.Prog.layout(g), cs, s), of: {S.Spaces.of(N.Cells.lanes(cs), 1n+j) == Some{s} : Maybe<&2, S.Space>}, mr: Se.Lane.memory(ks, cs, m), wa: N.Task.words(own, c, k, es, xs, ys, w, two, Se.Cells.seen(cs, m, ks), s),
  a: N.Prog.calls(g, 1n+j, c, k, z, u, Se.Cells.seen(cs, m, ks), s), t: S.Call.suits(N.Prog.blocks(g), c)) -> Hp2.Still(g, cs, j, s, c, k, z, u, m, ks, own, es, xs, ys, w, two):
  match g cs fa of mr wa a t:
    case N.Prog{+bs, +ns, +y, +top, +tw, +ms} S.Cells{+m0, +shown, +notes, +ss} +fa +of +mr wa +a t:
      +cs = {S.Cells{m0, shown, notes, ss} : S.Cells}
      +pl = {(L0.fst(S.Cells.fine(y, cs), Gc.And(N.Spaces.order(ss, y), Gc.And(Hp.Ex(Nat, b => N.Others.stood(y, b, cs)), Gc.And(Gc.And(Of.Paged(s), Gc.Le(1n+N.Space.old(s), N.Space.last(s))), {y == Tn.layout() : Rt.Layout}))), fa), (of, Hp2.shown.more(ks, cs, m, mr))) : Hf.Placed(y, ss, 1n+j, s, ks, shown, notes, m0)}
      Hp2.still.of(bs, ns, y, top, tw, ms, m0, shown, notes, ss, j, s, c, k, z, u, m, ks, own, es, xs, ys, w, two, Of.layout.of(y, cs, s, fa), pl, Hf.kept(y, ss, 1n+j, s, ks, shown, notes, m0, m, pl), mr, wa, a, Hp2.good(bs, c, t),
        Hf.call.bare(ns, ms, top, j, c, k, z, u, m, ks, notes, ss, s, a))

def helper(+g: N.Prog, +x: Ss.Fix, +cs: S.Cells, +j: Nat, +v: Mm.Buffers, +s: S.Space, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: Spots(), +own: Maybe<&2, S.Own>, +es: Es(), +xs: List<&2, S.Noted>, +ys: N.Halfs(), +w: Mm.Buffers,
  +fa: Of.Facts(N.Prog.layout(g), cs, s), +he: N.Helper.far(1n+j, N.Prog.layout(g), u, ks, s), +of: {S.Spaces.of(N.Cells.lanes(cs), 1n+j) == Some{s} : Maybe<&2, S.Space>}, +t: S.Call.suits(N.Prog.blocks(g), c), +h: Tu.Prog.has(g, x, v), +fi: Nn.Fix.fine(x), +e: Sl.Same(v, u), +r: {Me.Read(v, 3, 4) == Some{Gr.U(N.Prog.two(g))} : Maybe<&2, U32>}, +f: {Nu.fits(Nl.n30(), Gp.Slice.size(N.Prog.two(g))) == True{} : Bool},
  +ca: N.Calls.in(u, N.Prog.two(g)), +st: Hp2.Still(g, cs, j, s, c, k, z, u, m, ks, own, es, xs, ys, w, N.Prog.two(g))) -> Be.Stands(g, x, cs, 1n+j, s, c, k, z, u, ks, own, es, xs, ys, w, Hf.Fresh(m)):
  (+me, (+wa, +a)) = st
  ((me, (wa, a)), Of.piece(g, x, cs, j, s, c, k, z, u, Hf.Fresh(m), ks, own, es, xs, ys, w, N.Prog.two(g), fa, he, of, Hp2.shown.more(ks, cs, Hf.Fresh(m), me), wa, a,
    Sl.piece(g, x, j, v, u, Hf.Fresh(m), h, e, r, f, ca, Hf.pages(m, N.Prog.layout(g), Of.layout.of(N.Prog.layout(g), cs, s, fa))), Sl.few(g, x, v, h, fi), fi, L0.fst(N.Scan.none(u, N.Prog.two(g)), {W.Size(u, 0) == Some{Gr.U(Gp.Slice.size(N.Prog.two(g)))} : Maybe<&2, U32>}, ca), t))

# Together
# --------

def epoch(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +i: N.Far, +l: Nat, +w0: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, h: Lc.Off.with(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, a, u, cs)) -> Gc.And(S.Link.is(u, N.Prog.two(g), G.At.epoch(), U32.inc(e)), S.Yes(U32.is_lt(e, 4294967294))):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{a, _}, Tuple{_, Tuple{b, _}}}}}}}}}:
      (a, b)

# what the way says of the call
def called(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +k: Nt.Wd, +cs: S.Cells, +s: S.Space, +x: S.Cpu, +u: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: Spots(), +hs: N.Halfs(), +xs: List<&2, S.Noted>, +ys: N.Halfs(), h: Ah.Start.is(g, l, own, c, es, k, cs, s, Ah.At{x, u, m, ks, hs, xs, ys})) -> Gc.And(Gc.And(N.Calls.in(u, N.Prog.two(g)), N.Helper.far(l, N.Prog.layout(g), u, ks, s)), N.Prog.calls(g, l, c, k, x, u, Se.Cells.seen(cs, m, ks), s)):
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{a, _}:
      a

def seen(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +es: Es(), +cs: S.Cells, +s: S.Space, +x: S.Cpu, +u: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: Spots(), +hs: N.Halfs(), +xs: List<&2, S.Noted>, +ys: N.Halfs(), now: Ah.Now, +vm: List<&2, U32>, +v: Mm.Buffers, h: Ah.Goes.on(g, l, own, es, cs, s, Ah.At{x, u, m, ks, hs, xs, ys}, now, vm, v)) -> Gc.And(Se.Lane.memory(ks, cs, m), Sl.Same(v, u)):
  match g now h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Ah.Now{+j, +z, +w, +t, +last} Tuple{+si, Tuple{_, Tuple{+nk, Tuple{Tuple{Tuple{+me, +cp}, +vw}, _}}}}:
      (me, Sl.back(j, last, l, N.Prog{bs, n, y, top, two, ms}, x, u, z, w, hs, ys, N.Task.count(own, es, xs), s, t, y, ks, cs, m, v, two, si, nk, ((me, cp), vw)))

def on.at(+l: Nat, +g: N.Prog, +q: Ss.Fix, +cs: S.Cells, +u: Mm.Buffers, +s: S.Space, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: Spots(), +own: Maybe<&2, S.Own>, +es: Es(), +xs: List<&2, S.Noted>, +ys: N.Halfs(), +w: Mm.Buffers, +mo: U32, +p: U32, +kk: U32, +cl: U32, +ck: Maybe<&2, Ss.Call>,
  +of: {S.Spaces.of(N.Cells.lanes(cs), l) == Some{s} : Maybe<&2, S.Space>}, +t: S.Call.suits(N.Prog.blocks(g), c), ld: Loaded(g, q, u), +e: Sl.Same(u, b), +r: {Me.Read(u, 3, 4) == Some{Gr.U(N.Prog.two(g))} : Maybe<&2, U32>}, +f: {Nu.fits(Nl.n30(), Gp.Slice.size(N.Prog.two(g))) == True{} : Bool},
  +me: Se.Lane.memory(ks, cs, m), +wa: N.Task.words(own, c, k, es, xs, ys, w, N.Prog.two(g), Se.Cells.seen(cs, m, ks), s), ca: Gc.And(Gc.And(N.Calls.in(b, N.Prog.two(g)), N.Helper.far(l, N.Prog.layout(g), b, ks, s)), N.Prog.calls(g, l, c, k, z, b, Se.Cells.seen(cs, m, ks), s)), +fa: No.Facts(g, q, cs, u, mo, p, kk, cl, ck)) -> Be.Stands(g, q, cs, l, s, c, k, z, b, ks, own, es, xs, ys, w, Be.Mem(l, m)):
  match ld ca:
    case Tuple{+h, Tuple{_, +fi}} Tuple{Tuple{+ci, +he}, +a}:
      Be.at(l, g, q, cs, u, mo, p, kk, cl, ck, q, s, c, k, z, b, m, ks, own, es, xs, ys, w, fa, he, of, t, h, fi, e, r, f, ci, me, wa, a)

def off.at(+j: Nat, +g: N.Prog, +q: Ss.Fix, +cs: S.Cells, +u: Mm.Buffers, +s: S.Space, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: Spots(), +own: Maybe<&2, S.Own>, +es: Es(), +xs: List<&2, S.Noted>, +ys: N.Halfs(), +w: Mm.Buffers,
  +of: {S.Spaces.of(N.Cells.lanes(cs), 1n+j) == Some{s} : Maybe<&2, S.Space>}, +t: S.Call.suits(N.Prog.blocks(g), c), ld: Loaded(g, q, u), +e: Sl.Same(u, b), +r: {Me.Read(u, 3, 4) == Some{Gr.U(N.Prog.two(g))} : Maybe<&2, U32>}, +f: {Nu.fits(Nl.n30(), Gp.Slice.size(N.Prog.two(g))) == True{} : Bool},
  +me: Se.Lane.memory(ks, cs, m), +wa: N.Task.words(own, c, k, es, xs, ys, w, N.Prog.two(g), Se.Cells.seen(cs, m, ks), s), ca: Gc.And(Gc.And(N.Calls.in(b, N.Prog.two(g)), N.Helper.far(1n+j, N.Prog.layout(g), b, ks, s)), N.Prog.calls(g, 1n+j, c, k, z, b, Se.Cells.seen(cs, m, ks), s)), +fa: Of.Facts(N.Prog.layout(g), cs, s)) -> Be.Stands(g, q, cs, 1n+j, s, c, k, z, b, ks, own, es, xs, ys, w, Be.Mem(1n+j, m)):
  match ld ca:
    case Tuple{+h, Tuple{_, +fi}} Tuple{Tuple{+ci, +he}, +a}:
      helper(g, q, cs, j, u, s, c, k, z, b, m, ks, own, es, xs, ys, w, fa, he, of, t, h, fi, e, r, f, ci, still(g, cs, j, s, c, k, z, b, m, ks, own, es, xs, ys, w, N.Prog.two(g), fa, of, me, wa, a, t))

def both(l: Nat, +g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r0: U32, +ep: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +x: Me.St, +y: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +s: S.Space, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: Spots(), +own: Maybe<&2, S.Own>, +es: Es(), +xs: List<&2, S.Noted>, +ys: N.Halfs(), +w: Mm.Buffers,
  +hl: Gc.Le(1n+l, 64n), +hr: {U32.is_lt(r0, 2) == True{} : Bool}, +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(y)), +of: {S.Spaces.of(N.Cells.lanes(cs), l) == Some{s} : Maybe<&2, S.Space>}, +t: S.Call.suits(N.Prog.blocks(g), c), +ld: Loaded(g, q, C.St.bs(y)), +e: Sl.Same(C.St.bs(y), b), +f: {Nu.fits(Nl.n30(), Gp.Slice.size(N.Prog.two(g))) == True{} : Bool},
  +me: Se.Lane.memory(ks, cs, m), +wa: N.Task.words(own, c, k, es, xs, ys, w, N.Prog.two(g), Se.Cells.seen(cs, m, ks), s), +ca: Gc.And(Gc.And(N.Calls.in(b, N.Prog.two(g)), N.Helper.far(l, N.Prog.layout(g), b, ks, s)), N.Prog.calls(g, l, c, k, z, b, Se.Cells.seen(cs, m, ks), s)),
  +wk: I.Works(St.H(N.Turn{g, q, sp, r0, ep, wd}, d, l, w0, most, a0, j0, b0), x), +sv: I.Saves(St.H(N.Turn{g, q, sp, r0, ep, wd}, d, l, w0, most, a0, j0, b0), x, y), op: St.Open(St.H(N.Turn{g, q, sp, r0, ep, wd}, d, l, w0, most, a0, j0, b0), a, i, cs, C.St.bs(y))) -> Be.Stands(g, q, cs, l, s, c, k, z, b, ks, own, es, xs, ys, w, Be.Mem(l, m)):
  match l hl of ca wk sv op:
    case l0 hl of ca wk sv Inl{Tuple{+mo, Tuple{+p, Tuple{+kk, Tuple{+cl, Tuple{bo, _}}}}}}:
      on.at(l0, g, q, cs, C.St.bs(y), s, c, k, z, b, m, ks, own, es, xs, ys, w, mo, p, kk, cl, N.All.check(a), of, t, ld, e, four(d, N.Prog.two(g), wd, C.St.bs(y), ft), f, me, wa, ca,
        on(g, q, sp, r0, ep, wd, i, l0, a, cs, C.St.bs(y), mo, p, kk, cl, layout(g, q, C.St.bs(y), ld), bo))
    case 0n hl of ca wk sv Inr{o}:
      Empty.absurd(Be.Stands(g, q, cs, 0n, s, c, k, z, b, ks, own, es, xs, ys, w, Be.Mem(0n, m)), St.no.off(g, q, sp, r0, ep, wd, d, w0, most, a0, j0, b0, x, y, hr, ft, sv, epoch(g, q, sp, r0, ep, wd, i, 0n, w0, a, cs, C.St.bs(y), o), wk))
    case 1n+(+j) hl of ca wk sv Inr{o}:
      off.at(j, g, q, cs, C.St.bs(y), s, c, k, z, b, m, ks, own, es, xs, ys, w, of, t, ld, e, four(d, N.Prog.two(g), wd, C.St.bs(y), ft), f, me, wa, ca, off(g, q, sp, r0, ep, wd, i, j, w0, a, cs, C.St.bs(y), s, hl, of, layout(g, q, C.St.bs(y), ld), o))

def parts(+l: Nat, +two: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, h: Iv.Lane(l, two, vs, bs, v, u)) -> Sl.Same(u, v):
  match h:
    case Tuple{Tuple{_, vw}, Tuple{Tuple{_, +sz}, _}}:
      same(l, two, vs, v, u, sz, vw)

def old(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +a: S.All, +i: N.Far, +u: Mm.Buffers, h: I.Old(St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j0, b0), a, i, u)) -> Loaded(g, q, u):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, ld}}}, _}:
      loaded(g, q, s, r, e, wd, u, ld)

# LEMMA
def start(h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +now: Ah.Now, +vm: List<&2, U32>,
  +tt: S.Call.suits(N.Prog.blocks(St.Prog(I.Tn(h))), c), sz: Bg.Sized(h, x, u), ln: Bg.Lane(h, x, u), st: Bg.State(h, u, a, i, cs, xs, ys, own, c, es), +sa: Ah.Space.is(L.Here.l(h), cs, s),
  +sr: Ah.Start.is(St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, k, cs, s, Ah.At{z, b, m, ks, hs, ns, ms}), +go: Ah.Goes.on(St.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, Ah.At{z, b, m, ks, hs, ns, ms}, now, vm, Bg.V0(h, x)),
  +wa: Cl.Words(St.Prog(I.Tn(h)), own, c, es, k, cs, s, Ah.At{z, b, m, ks, hs, ns, ms}, Bg.Out(h, x))) -> Be.Stands(St.Prog(I.Tn(h)), St.Fix(I.Tn(h)), cs, L.Here.l(h), s, c, k, z, b, ks, own, es, ns, ms, Bg.Out(h, x), Be.Mem(L.Here.l(h), m)):
  match h tt sz ln st sa sr go wa:
    case L.Here{N.Turn{+g, +q, +sp, +r, +e, +wd}, +d, +l, +w0, +most, +a0, +j0, +b0} +tt Tuple{Tuple{Tuple{+hl, +ro}, Tuple{+hr, _}}, Tuple{+ft, _}} Tuple{_, Tuple{+la, Tuple{+wk, +sv}}} Tuple{Tuple{+ol, _}, Tuple{+op, _}} +sa +sr +go +wa:
      +se = {seen(g, l, own, es, cs, s, z, b, m, ks, hs, ns, ms, now, vm, Bg.V0(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, a0, j0, b0), x), go) : Gc.And(Se.Lane.memory(ks, cs, m), Sl.Same(Bg.V0(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, a0, j0, b0), x), b))}
      +v = {Bg.V0(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, a0, j0, b0), x) : Mm.Buffers}
      both(l, g, q, sp, r, e, wd, d, w0, most, a0, j0, b0, x, u, a, i, cs, s, c, k, z, b, m, ks, own, es, ns, ms, Bg.Out(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, a0, j0, b0), x), hl, hr, ft, sa, tt, old(g, q, sp, r, e, wd, d, l, w0, most, a0, j0, b0, a, i, C.St.bs(u), ol),
        Sl.then(C.St.bs(u), v, b, parts(l, N.Prog.two(g), C.St.vs(x), C.St.bs(x), v, C.St.bs(u), la), L0.snd(Se.Lane.memory(ks, cs, m), Sl.Same(v, b), se)), Is.small(N.Prog.two(g), ro), L0.fst(Se.Lane.memory(ks, cs, m), Sl.Same(v, b), se), wa, called(g, l, own, c, es, k, cs, s, z, b, m, ks, hs, ns, ms, sr), wk, sv, op)
