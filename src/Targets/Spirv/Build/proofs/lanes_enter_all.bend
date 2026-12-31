# A lane takes an offer: from the decision to the end of the pass
# ===============================================================
#
# ./lanes_enter_starts.bend comes to Enter with the record that a board has, ./lanes_enter_table.bend goes on from there. Here they are one run, for a lane 1 + i that knows what the boards say and what its task is.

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
import ./lanes_enter_piece.bend as Ec2
import ./lanes_enter_table.bend as Eta
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/takes_text.bend as X
import ./lanes_enter_from.bend as Lf
import ../../Shader/proofs/code.bend as C
import ./lanes_enter_vars.bend as Ev
import ../../Machine/proofs/start_text.bend as Yt

def Xs() -> Data:
  List<&2, U32>

# What the lane has when it decides
# ---------------------------------

# the task that it gets with the offer h of the lane j
def Job(+n: Lr.Nums, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +two: Nat, +bs: Mm.Buffers, +b: Bool, +j: Nat, +h: Nat) -> Data:
  Hp.Ex(Nat, id => Hp.Ex(S.Offer, o => Hp.Ex(S.Frames(), fs => Hp.Ex(U32, at => Gc.And(Ec2.Rec(n, m, shown, notes, ss, id, o, fs, at), Bt.Slot.is(bs, two, j, Bt.Place(b, 1n+h), S.Bytes(id)))))))

# its cells, by the state
def Cells(+i: Nat, +n: Lr.Nums, +two: Nat, +v: Mm.Buffers, +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +p: U32, +k: U32, +c: U32, +p0: U32, +c0: U32) -> Data:
  Gc.And(Gc.And(Es3.Pieces(i, p, k, c), Mn.Class(c)), Gc.And(Gc.And(Eta.Idle(n, v, two, e, ss, i), Eta.Has(v, two, e, ss, i, p0, c0)), Gc.And(Eta.Same(ss, i, p, c, p0, c0), Eta.Due(ss, notes, i, p, c))))

# its variables. pw: the word of the pieces, f: how many lanes are free
def Vars(+i: Nat, +two: Nat, +e: U32, +b: Bool, +pw: U32, +en: U32, +rd: U32, +f: U32, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And({List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, Le.Room(vs)), Gc.And(Gc.And(Bt.Vars.has(vs, G.Stage(), 9), Bt.Vars.has(vs, Ma.Run(), 1)), Gc.And(Ev.Both(i, two, b, pw, en, rd, vs), Gc.And(Bt.Slot.is(bs, two, 1n+i, 47n, e),
    Gc.And({Me.Read(bs, 0, Y.Said(Ln.Halves(two), G.At.pieces(), b)) == Some{pw} : Maybe<&2, U32>}, {Me.Read(bs, 0, Y.Said(Ln.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>})))))

# the boards that it read, and that they give it an offer. w: its own one
def Boards(+i: Nat, +two: Nat, +e: U32, +b: Bool, +w: U32, +xs: Xs(), +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Li.Le(List.length(&2, U32, xs), 64n), Gc.And({Nat.is_lt(1n+i, 64n) == True{} : Bool}, Li.Le(As.Open(Gr.Nth(1n+i, xs)), 4n))), Gc.And({As.Free(Gr.Nth(1n+i, xs)) && Bool.not(Nat.is_eq(As.Open(Gr.Nth(1n+i, xs)), 0n)) == False{} : Bool},
    Gc.And(Bt.Board.read(vs, xs), Gc.And(Bt.Shown(xs, 0n, bs, two, b, e), Gc.And(Bt.Slot.is(bs, two, 1n+i, Bt.Place(b, 0n), w), {X.Goes(xs, 1n+i, 0) == True{} : Bool})))))

# The run
# -------

def work(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +q: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +p: U32, +k: U32, +c: U32, +p0: U32, +c0: U32, +b: Bool, +j: Nat, +h: Nat, +vs: Xs(), +vs0: Xs(), +ws: Xs(), +cx: Ec2.Ctx(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e), +pa: Ec2.Passes(i, vs, vs0, bs, 0), ce: Cells(i, n, two, v, notes, ss, e, p, k, c, p0, c0), jo: Job(n, m, shown, notes, ss, two, bs, b, j, h),
  at: @+a: U32 -> Bt.Slot.is(bs, two, j, Bt.Place(b, 1n+h), a) -> Es.At(1n+i, two, b, En.Word.of(p, k, c), Gr.U(N.Piece.pages(c)), 0, G.Mode.none(), vs0, bs, a, Me.With(U32, ws, G.T(), 0, a))) -> Eta.Goal(i, vs, bs):
  match ce jo:
    case Tuple{Tuple{+pc, +hc}, Tuple{Tuple{+il, +ha}, Tuple{+sa, +du}}} Tuple{+id, Tuple{+o, Tuple{+fs, Tuple{+pl, Tuple{+rc, +sl}}}}}:
      Eta.takes(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, Me.With(U32, ws, G.T(), 0, S.Bytes(id)), p, k, c, id, o, fs, pl, b, 0, G.Mode.none(), p0, c0, cx, rc, at(S.Bytes(id))(sl), pa, pc, hc, il, ha, sa, du)

def starts(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +q: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +p: U32, +k: U32, +c: U32, +p0: U32, +c0: U32, +b: Bool, +xs: Xs(), +vs: Xs(), +vs0: Xs(), +cx: Ec2.Ctx(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e), +pa: Ec2.Passes(i, vs, vs0, bs, 0), +ce: Cells(i, n, two, v, notes, ss, e, p, k, c, p0, c0), job: @+j: Nat -> @+h: Nat -> As.Takes(xs, 1n+i, j, h) -> Job(n, m, shown, notes, ss, two, bs, b, j, h),
  s: Es.Starts(1n+i, two, b, En.Word.of(p, k, c), Gr.U(N.Piece.pages(c)), 0, G.Mode.none(), xs, vs0, bs)) -> Eta.Goal(i, vs, bs):
  match s:
    case Tuple{+ws, Tuple{+j, Tuple{+h, Tuple{+tk, at}}}}:
      work(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, p, k, c, p0, c0, b, j, h, vs, vs0, ws, cx, pa, ce, job(j)(h)(tk), at)

def small.of(+i: Nat, +p: U32, +k: U32, +c: U32, h: Es3.Pieces(i, p, k, c)) -> En.Small(p, k, c):
  (s, _) = h
  s

def nz.of(+i: Nat, +p: U32, +k: U32, +c: U32, h: Es3.Pieces(i, p, k, c)) -> {U32.is_ne(Gr.U(1n+i), 0) == True{} : Bool}:
  (_, (_, (l, _))) = h
  Es3.not.first(i, l)

# LEMMA. en and rd: what the lane has saved of entries that it once had
def run(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +q: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +p: U32, +k: U32, +c: U32, +p0: U32, +c0: U32, +b: Bool, +en: U32, +rd: U32, +f: U32, +w: U32, +xs: Xs(), +vs: Xs(), +cx: Ec2.Ctx(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e), +ce: Cells(i, n, two, v, notes, ss, e, p, k, c, p0, c0), va: Vars(i, two, e, b, En.Word.of(p, k, c), en, rd, f, vs, bs), bo: Boards(i, two, e, b, w, xs, vs, bs),
  job: @+j: Nat -> @+h: Nat -> As.Takes(xs, 1n+i, j, h) -> Job(n, m, shown, notes, ss, two, bs, b, j, h)) -> Eta.Goal(i, vs, bs):
  match va bo:
    case Tuple{Tuple{+le, +r}, Tuple{Tuple{+hs, +rn}, Tuple{Tuple{+kn, +mo0}, Tuple{+sl, Tuple{+hp, +hf}}}}} Tuple{Tuple{+len, Tuple{+l64, +o4}}, Tuple{+no, Tuple{+br, Tuple{+sh, Tuple{+sw, +g}}}}}:
      +pw = En.Word.of(p, k, c)
      +pp = Gr.U(N.Piece.pages(c))
      +pc = {K.p2.fst(Es3.Pieces(i, p, k, c), Mn.Class(c), K.p2.fst(Gc.And(Es3.Pieces(i, p, k, c), Mn.Class(c)), Gc.And(Gc.And(Eta.Idle(n, v, two, e, ss, i), Eta.Has(v, two, e, ss, i, p0, c0)), Gc.And(Eta.Same(ss, i, p, c, p0, c0), Eta.Due(ss, notes, i, p, c))), ce)) : Es3.Pieces(i, p, k, c)}
      +nz = nz.of(i, p, k, c, pc)
      +mo = {(%En.pages(p, k, c, small.of(i, p, k, c, pc)) : Le.Has.all(Es.More(_, en, rd, 0, G.Mode.none()), vs); mo0) : Le.Has.all(Es.More(pp, en, rd, 0, G.Mode.none()), vs)}
      +vs0 = {De.Met(vs, en, f, rd, pw, Gr.U(1n+i), pp) : Xs()}
      +sv = K.p2.fst(Gc.And(Sw.Small(two), S.View.of(bs, 1n+i, two, v)), Gc.And(Gc.And(Wa.Fits16(q), Wa.Pages(v, q)), Gc.And(Gc.And({n == Lw.Marked(n, ms) : Lr.Nums}, Dp.Stands(Tune.layout(), m, shown, notes, ss, q)), Gc.And(Se.Spots.told(Es3.Told(shown, notes), n, ms, m, v), Es3.Lane(two, top, v, e)))), cx)
      +ps = {Es.pass(1n+i, two, vs, bs, v, b, pp, en, rd, 0, G.Mode.none(), f, pw, K.p2.fst(Sw.Small(two), S.View.of(bs, 1n+i, two, v), sv), K.p2.snd(Sw.Small(two), S.View.of(bs, 1n+i, two, v), sv), r, nz, hs, hp, hf, kn, mo) : {Me.Code.run(Pa.Pass(), Gr.U(1n+i), 0, 0, vs, bs) == T1.Code(Y.Rest(), Gr.U(1n+i), vs0, bs) : Maybe<&2, Me.St>}}
      starts(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, p, k, c, p0, c0, b, xs, vs, vs0, cx, (ps, (rn, (nz, Inl{{==}}))), ce, job, Es.starts(1n+i, two, b, e, xs, vs, bs, f, en, rd, pw, pp, 0, G.Mode.none(), w, le, r, len, l64, o4, no, kn, mo, br, sl, sh, sw, g))
