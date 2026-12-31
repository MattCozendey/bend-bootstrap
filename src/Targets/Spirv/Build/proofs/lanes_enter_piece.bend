# A lane takes an offer: its piece is a note, or it has it
# ========================================================
#
# The two cases of ./lanes_enter_state.bend and ./lanes_enter_had.bend as the end of the pass that ./lanes_enter_decides.bend asks for: Good or Rest of ./lanes_left_law.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/u32.bend as Ut
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../tuning.bend as Tune
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/operand.bend as O
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ./lanes_apart.bend as Ap
import ./lanes_holds.bend as H
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ./lanes_enter.bend as E
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/writes.bend as Wr
import ../../Link/proofs/turn.bend as Tu
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_jumps.bend as J
import ./lanes_show.bend as Shw
import ./lanes_clean_code.bend as Cc
import ./lanes_fresh_code.bend as Fc
import ./lanes_begin.bend as Be
import ./lanes_again.bend as Ag
import ./lanes_topped.bend as Td2
import ./lanes_make_numbers.bend as Mn
import ./lanes_enter_control.bend as Ec1
import ./lanes_enter_places.bend as Pl
import ./lanes_enter_begin.bend as Eb
import ./lanes_enter_again.bend as Ea
import ./lanes_enter_first.bend as Ef
import ./lanes_enter_counted.bend as Ec
import ./lanes_enter_memory.bend as Em
import ./lanes_enter_pass.bend as Ep
import ./lanes_enter_begins.bend as Eb0
import ./lanes_enter_numbers.bend as En
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Machine/impl.bend as Ma
import ./lanes_steps.bend as T
import ./lanes_clean.bend as Cl
import ./lanes_pieces.bend as P
import ./lanes_atop.bend as At
import ./lanes_note_law.bend as Nl
import ./lanes_enter_top.bend as Et
import ./lanes_enter_law.bend as Lx
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T1
import ../../Machine/proofs/decides_text.bend as Y
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/work_over_text.bend as Ov
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/enter_ends.bend as Ee
import ./lanes_areas.bend as Ar
import ./lanes_enter_drops.bend as Dr
import ./lanes_left_law.bend as Ll
import ./lanes_decide_enter.bend as De
import ./lanes_enter_join.bend as Ej
import ./lanes_enter_kept.bend as Ek
import ./lanes_enter_outcome.bend as Oc
import ./lanes_enter_quiet.bend as Qu
import ./lanes_enter_ready.bend as Rd
import ./lanes_enter_starts.bend as Es
import ./lanes_enter_twice.bend as Tw
import ./lanes_links.bend as Ln
import ./lanes_takes_on.bend as To
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_due_places.bend as Dp
import ./lanes_enter_whole.bend as Ew
import ./lanes_enter_step.bend as Es2
import ./lanes_first.bend as Fi
import ./lanes_gather.bend as Ga
import ./lanes_sees.bend as Se
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_enter_state.bend as Es3
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ./lanes_enter_had.bend as Eh

def Xs() -> Data:
  List<&2, U32>

# the pass from the decision with the variables vs on: Y.Rest() with vs0
def Passes(+i: Nat, +vs: Xs(), +vs0: Xs(), +bs: Mm.Buffers, +lt: U32) -> Data:
  Gc.And({Me.Code.run(Pa.Pass(), Gr.U(1n+i), 0, 0, vs, bs) == T1.Code(Y.Rest(), Gr.U(1n+i), vs0, bs) : Maybe<&2, Me.St>}, Gc.And(Bt.Vars.has(vs, Ma.Run(), 1), Gc.And({U32.is_ne(Gr.U(1n+i), 0) == True{} : Bool}, Gc.Alt({lt == 0 : U32}, {lt == 1 : U32}))))

def Goal(+i: Nat, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Gc.Alt(Ll.Good(Gr.U(1n+i), vs, bs), Ll.Rest(Gr.U(1n+i), vs, bs))

def fresh.goes(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +p: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs0: Xs(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +at: U32, +b: Bool, +q: Nat, +vs: Xs(), +k: U32, +lt: U32, +md: U32, h: Es3.Fresh(i, n, ms, two, top, p, c, id, o, fs, vs0, us, v, bs, m, shown, notes, ss, e, at, b, q), en: Ew.Enters(i, two, b, p, k, c, lt, md, vs0, bs, id, us), pa: Passes(i, vs, vs0, bs, lt)) -> Goal(i, vs, bs):
  match h pa:
    case Tuple{+xs, Tuple{+ys, Tuple{+xw, Tuple{_, Tuple{+x, Tuple{+z, Tuple{_, g}}}}}}} Tuple{+ps, Tuple{+rn, Tuple{+nz, +l1}}}:
      Ew.runs(U32.is_ne(xw, 0), i, n, ms, two, top, id, o, fs, vs, vs0, us, v, bs, Ej.Fresh(i, p, c, two, e, E.Named(v, two, id)), Ef.Got(Ga.Whole(q, m, Es3.Told(shown, notes)), shown, xs, ys, ss, i, En.Place(i, p, c), Ej.Room(i, p, c, Nt.Wd.raw{Nil{}}), x, z), Ej.Room(i, p, c, Nt.Wd.raw{Nil{}}), Nt.Mem.get(m, id), at, b, xw, p, k, c, lt, md, ps, rn, nz, l1, en, g)

def again.goes(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +p: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs0: Xs(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +j: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, +a: Nat, +x: Nat, +at: U32, +b: Bool, +q: Nat, +vs: Xs(), +k: U32, +lt: U32, +md: U32, h: Eh.Again(i, n, ms, two, top, p, c, id, o, fs, vs0, us, v, bs, m, shown, notes, ss, start, lim, j, old, end, next, a, x, at, b, q), en: Ew.Enters(i, two, b, p, k, c, lt, md, vs0, bs, id, us), pa: Passes(i, vs, vs0, bs, lt)) -> Goal(i, vs, bs):
  match h pa:
    case Tuple{+xw, Tuple{_, Tuple{_, g}}} Tuple{+ps, Tuple{+rn, Tuple{+nz, +l1}}}:
      +s = Ej.Emptied(start, lim, 960n+j, old, end, next)
      Ew.runs(U32.is_ne(xw, 0), i, n, ms, two, top, id, o, fs, vs, vs0, us, v, bs, Ej.Again(i, p, c, two, start, lim, old, E.Named(v, two, id)), Ea.With(S.Cells{Td2.Mem(Ga.Whole(q, m, Es3.Told(shown, notes)), j, a, x), shown, notes, ss}, 1n+i, s), s, Nt.Mem.get(m, id), at, b, xw, p, k, c, lt, md, ps, rn, nz, l1, en, g)

# What both cases ask
# -------------------

# the lane, its buffer of q pages, and the cells of the state. v: what the lane sees
def Ctx(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +q: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32) -> Data:
  Gc.And(Gc.And(Sw.Small(two), S.View.of(bs, 1n+i, two, v)), Gc.And(Gc.And(Wa.Fits16(q), Wa.Pages(v, q)), Gc.And(Gc.And({n == Lw.Marked(n, ms) : Lr.Nums}, Dp.Stands(Tune.layout(), m, shown, notes, ss, q)), Gc.And(Se.Spots.told(Es3.Told(shown, notes), n, ms, m, v), Es3.Lane(two, top, v, e)))))

# the offer
def Rec(+n: Lr.Nums, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +at: U32) -> Data:
  Gc.And(S.Record.at(S.Cells{m, shown, notes, ss}, id, S.Offer.frame(o), fs), Lr.Place.at(n, E.Offer.fn(o), at))

def reads(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +q: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +at: U32, +b: Bool, cx: Ctx(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e), rc: Rec(n, m, shown, notes, ss, id, o, fs, at)) -> Es3.Reads(n, v, id, o, b, Nt.Mem.get(m, id), at):
  (_, ((+fq, +pg), ((+nm, +st), (+td, _)))) = cx
  ((+hn, _), +pl) = rc
  +kid = {Dp.note(Tune.layout(), m, shown, notes, ss, q, id, 6n, st, hn) : Gc.And(Gc.Le(4n, id), Gc.Le(Nat.add(6n, id), Dp.Total(q)))}
  Es3.record(n, ms, m, shown, notes, v, id, o, b, at, q, nm, fq, pg, pl, td, hn, K.p2.snd(Gc.Le(4n, id), Gc.Le(Nat.add(6n, id), Dp.Total(q)), kid))

# LEMMA: the piece is a note
def noted.of(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +q: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +vs: Xs(), +vs0: Xs(), +us: Xs(), +p: U32, +k: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +at: U32, +b: Bool, +lt: U32, +md: U32, +mk: U32, cx: Ctx(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e), rc: Rec(n, m, shown, notes, ss, id, o, fs, at), +r: Es3.Reads(n, v, id, o, b, Nt.Mem.get(m, id), at), +en: Ew.Enters(i, two, b, p, k, c, lt, md, vs0, bs, id, us), +pa: Passes(i, vs, vs0, bs, lt), +pc: Es3.Pieces(i, p, k, c),
  +hd: S.Link.is(v, two, G.At.made(), mk), +lm: {U32.is_lt(mk, U32.inc(e)) == True{} : Bool}, +bl: Fc.Blank(n, v, Nt.Wd.raw{Nil{}}), +hh: N.Notes.have(notes, N.Piece.spot(i, p, c))) -> Goal(i, vs, bs):
  ((+sm, +vw), ((+fq, +pg), ((+nm, +st), (+td, +ln)))) = cx
  ((+hn, (_, +ho)), +pl) = rc
  fresh.goes(i, n, ms, two, top, p, c, id, o, fs, vs0, us, v, bs, m, shown, notes, ss, e, at, b, q, vs, k, lt, md, Es3.fresh.of(i, n, ms, two, top, p, k, c, id, o, fs, vs0, us, v, bs, m, shown, notes, ss, e, at, b, lt, md, mk, q, sm, vw, en, pc, ln, hd, lm, bl, fq, pg, st, td, hn, ho,
    Es3.have.has(notes, En.Place(i, p, c), En.Words(c), hh), Eh.shown.in(m, shown, notes, ss, q, st), Em.split(notes, N.Piece.spot(i, p, c), hh), r), en, pa)
