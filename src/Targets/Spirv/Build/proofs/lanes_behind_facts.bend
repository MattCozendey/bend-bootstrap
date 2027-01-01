# What a lane on a Ground knows of the state
# ==========================================
#
# Ground: ./lanes_behind_ground.bend. LEMMA stood: Stood of ./lanes_behind_next.bend. LEMMA stands: the way back to the checkpoint is open for the first lane, or there is none. LEMMAS bound, whole, counted, zero: what ./lanes_behind_opens.bend asks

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
import ./lanes_behind_next.bend as Bn
import ./lanes_due_places.bend as Dp
import ./lanes_enter_links.bend as El
import ./lanes_hop_shown.bend as Hh
import ./lanes_room.bend as Ro
import ./lanes_went_next.bend as Wn
import ./lanes_close_went.bend as Cw
import ./lanes_helper_far.bend as Hw
import ./lanes_behind_start.bend as Bst
import ./lanes_quits_base.bend as Qb
import ./lanes_joins_opens_off.bend as Ofc
import ./lanes_inside_ran.bend as Ir

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

def Mu() -> Data:
  Maybe<&2, U32>

# The cells
# ---------

def Cells(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Cells.fine(N.Prog.layout(g), cs), Gc.And(N.Cells.real(N.Prog.layout(g), u, cs), Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), u, cs))), N.Spaces.order(N.Cells.lanes(cs), N.Prog.layout(g)))

def cells.of(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +a: S.All, +us: St.Ts(), +cs: S.Cells, +u: Mm.Buffers, +p: U32, +k: U32, +c: U32, h: N.Others.now.far(i, N.Turn{g, q, s, r, e, wd}, o, a, us, cs, u, p, k, c)) -> Cells(g, cs, u):
  match h:
    case Tuple{Tuple{x, Tuple{Tuple{od, _}, _}}, _}:
      (x, od)

def cells(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +a: S.All, +i: N.Far, +cs: S.Cells, +u: Mm.Buffers, h: St.Open(St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j0, b0), a, i, cs, u)) -> Cells(g, cs, u):
  match h:
    case Inl{Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{Tuple{o, _}, _}}}}}}:
      cells.of(Some{i}, g, q, s, r, e, wd, 1n+l, a, N.All.tasks(a), cs, u, p, k, c, o)
    case Inr{Tuple{+p, Tuple{+k, Tuple{+c, Tuple{o, _}}}}}:
      cells.of(None{}, g, q, s, r, e, wd, 1n+l, a, S.Tasks.rest(N.All.tasks(a)), cs, u, p, k, c, o)

def stood.of(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +l: Nat, +s: S.Space, +q: Nat, ce: Cells(g, cs, u), +of: Ap.Of(N.Cells.lanes(cs), l, s), +ly: {N.Prog.layout(g) == Tn.layout() : Rt.Layout}, pg: Gc.And(Dp.Small(q), Wa.Pages(u, q))) -> Bn.Stood(N.Prog.layout(g), N.Prog.nums(g), N.Prog.marks(g), cs, u, l, s, q):
  match ce:
    case Tuple{x, od}:
      (x, (((%Equal.sym(Rt.Layout, N.Prog.layout(g), Tn.layout(), ly) : Gc.Le(S.Watch.words(), Rt.Layout.start(_)); {==}), (of, od)), pg))

def stood.at(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +l: Nat, +s: S.Space, +ce: Cells(g, cs, u), +of: Ap.Of(N.Cells.lanes(cs), l, s), +ly: {N.Prog.layout(g) == Tn.layout() : Rt.Layout}, h: Hp.Ex(Nat, q => Gc.And(Dp.Small(q), Wa.Pages(u, q)))) -> Hp.Ex(Nat, q => Bn.Stood(N.Prog.layout(g), N.Prog.nums(g), N.Prog.marks(g), cs, u, l, s, q)):
  match h:
    case Tuple{+q, pg}:
      (q, stood.of(g, cs, u, l, s, q, ce, of, ly, pg))

# The checkpoint
# --------------

def at.stands(g: N.Prog, +q: Ss.Fix, cs: S.Cells, +u: Mm.Buffers, ck: Maybe<&2, Ss.Call>, +b: Nat, h: N.Check.at(g, q, cs, u, ck, b)) -> Wn.Stands(N.Prog.two(g), ck, u):
  match g cs ck h:
    case N.Prog{_, _, _, _, +two, _} _ None{} _:
      Inr{{==}}
    case N.Prog{_, +n, +y, _, +two, _} S.Cells{+m, +shown, _, _} Some{+c} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+li, +no}, _}}}}}:
      Inl{Qb.stands(two, u, S.Bytes(b), li, no)}

def memory.stands(+g: N.Prog, +q: Ss.Fix, +cs: S.Cells, +u: Mm.Buffers, +m: U32, +ck: Maybe<&2, Ss.Call>, h: N.Memory.now(g, q, cs, u, m, ck)) -> Wn.Stands(N.Prog.two(g), ck, u):
  match h:
    case Tuple{Tuple{+b, Tuple{a, _}}, _}:
      at.stands(g, q, cs, u, ck, b, a)

def body.stands(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: L.Body.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, a, cs, u, m, p, k, c)) -> Wn.Stands(N.Prog.two(g), N.All.check(a), u):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{me, _}}}}:
      memory.stands(g, q, cs, u, m, N.All.check(a), me)

# LEMMA
def stands(l: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +hr: {U32.is_lt(r, 2) == True{} : Bool}, +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(u)),
  +wk: I.Works(St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j0, b0), x), +su: I.Saves(St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j0, b0), x, u), h: St.Open(St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j0, b0), a, i, cs, C.St.bs(u))) -> Ro.First.has(l, Wn.Stands(N.Prog.two(g), N.All.check(a), C.St.bs(u))):
  match l wk su h:
    case 0n +wk +su Inl{Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{b, _}}}}}}:
      body.stands(i, g, q, s, r, e, wd, 0n, a, cs, C.St.bs(u), m, p, k, c, b)
    case 0n +wk +su Inr{+h}:
      Empty.absurd(Wn.Stands(N.Prog.two(g), N.All.check(a), C.St.bs(u)), St.no.off(g, q, s, r, e, wd, d, w0, most, a0, j0, b0, x, u, hr, ft, su, St.off.epoch(Some{i}, g, q, s, r, e, wd, 0n, w0, a, C.St.bs(u), (cs, h)), wk))
    case 1n+_ _ _ _:
      Unit{}

# The numbers
# -----------

def control(g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +u: Mm.Buffers, h: N.Loaded(N.Turn{g, q, s, r, e, wd}, u)) -> Gc.And(N.Counted(u), Gc.Le(wd, 64n)):
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{w, Tuple{_, Tuple{c, _}}}:
      (c, w)

def whole(+u: Mm.Buffers, h: N.Counted(u)) -> Hw.Whole(u):
  match h:
    case Tuple{_, Tuple{+n, Tuple{_, Tuple{+sz, Tuple{_, Tuple{+q, Tuple{Tuple{lt, +en}, _}}}}}}}:
      (q, (lt, (%en : {W.Size(u, 1) == Some{_} : Mu()}; sz)))

def Numbers(+g: N.Prog, +r: U32, +wd: Nat, +l: Nat, +w0: Nat, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Ofc.Bound(g, r, wd, l, w0, u), Hw.Whole(u)), Gc.And(Gc.Layout.fine(N.Prog.layout(g)), N.Counted(u)))

def numbers.of(+g: N.Prog, +r: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +u: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +hr: {U32.is_lt(r, 2) == True{} : Bool}, +ft: M.Fits(d, N.Prog.two(g), wd, u), +ly: {N.Prog.layout(g) == Tn.layout() : Rt.Layout}, +h0: Gc.Le(w0, 64n), cw: Gc.And(N.Counted(u), Gc.Le(wd, 64n))) -> Numbers(g, r, wd, l, w0, u):
  match cw:
    case Tuple{+c, w}:
      ((((w, h0), (hr, (hl, (ro, Ir.memory(d, N.Prog.two(g), wd, u, ft))))), whole(u, c)), ((%Equal.sym(Rt.Layout, N.Prog.layout(g), Tn.layout(), ly) : Gc.Layout.fine(_); Hh.layout()), c))

# LEMMA
def numbers(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +a: S.All, +i: N.Far, +u: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +hr: {U32.is_lt(r, 2) == True{} : Bool}, +old: I.Old(St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j0, b0), a, i, u)) -> Numbers(g, r, wd, l, w0, u):
  match old:
    case Tuple{Tuple{_, Tuple{_, Tuple{+h0, +ld}}}, Tuple{+ft, _}}:
      numbers.of(g, r, wd, d, l, w0, u, hl, ro, hr, ft, Bst.layout(g, q, u, Bst.loaded(g, q, s, r, e, wd, u, ld)), h0, control(g, q, s, r, e, wd, u, ld))

def pages(d: M.Disp, +two: Nat, +wd: Nat, +u: Mm.Buffers, h: M.Fits(d, two, wd, u)) -> Hp.Ex(Nat, q => Gc.And(Dp.Small(q), Wa.Pages(u, q))):
  match d h:
    case M.Disp{_, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{w, _}}}}}}}:
      El.pages.of(u, w)

def fits.of(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +a: S.All, +i: N.Far, +u: Mm.Buffers, old: I.Old(St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j0, b0), a, i, u)) -> M.Fits(d, N.Prog.two(g), wd, u):
  match old:
    case Tuple{_, Tuple{ft, _}}:
      ft

# LEMMA
def stood(+g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +a: S.All, +i: N.Far, +cs: S.Cells, +s: S.Space, +u: Mm.Buffers, +old: I.Old(St.H(N.Turn{g, q, s0, r, e, wd}, d, l, w0, most, a0, j0, b0), a, i, u), op: St.Open(St.H(N.Turn{g, q, s0, r, e, wd}, d, l, w0, most, a0, j0, b0), a, i, cs, u), +sa: Ah.Space.is(l, cs, s)) ->
  Hp.Ex(Nat, q => Bn.Stood(N.Prog.layout(g), N.Prog.nums(g), N.Prog.marks(g), cs, u, l, s, q)):
  stood.at(g, cs, u, l, s, cells(g, q, s0, r, e, wd, d, l, w0, most, a0, j0, b0, a, i, cs, u, op), sa, Bst.layout(g, q, u, Bst.old(g, q, s0, r, e, wd, d, l, w0, most, a0, j0, b0, a, i, u, old)), pages(d, N.Prog.two(g), wd, u, fits.of(g, q, s0, r, e, wd, d, l, w0, most, a0, j0, b0, a, i, u, old)))
