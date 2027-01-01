# A lane takes an offer: the whole run, with all that is known
# ===========================================================
#
# As ./lanes_enter_all.bend. New: the task of the lane is said with the offer.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../tuning.bend as Tune
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Link/proofs/rel.bend as Lr
import ./lanes_holds.bend as H
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_make_numbers.bend as Mn
import ./lanes_enter_numbers.bend as En
import ../../Machine/proofs/areas_then.bend as T1
import ../../Machine/proofs/decides_text.bend as Y
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_decide_enter.bend as De
import ./lanes_enter_starts.bend as Es
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_due_places.bend as Dp
import ./lanes_sees.bend as Se
import ./lanes_enter_state.bend as Es3
import ./lanes_enter_piece.bend as Ec2
import ./lanes_enter_table.bend as Eta
import ../../Machine/proofs/assign.bend as As
import ./lanes_enter_all.bend as Al
import ./lanes_enters_piece.bend as Ef2
import ./lanes_enters_table.bend as Et2

def Xs() -> Data:
  List<&2, U32>

# the offer, that it is the one of the task of the lane, and all that is known
def Goal(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +q: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +vs: Xs(), +p: U32, +k: U32, +c: U32, +b: Bool, +ts: List<&2, S.Task>) -> Type:
  Sigma<Nat, id => Sigma<S.Offer, o => Sigma<S.Frames(), fs => Sigma<U32, at => Sigma<Xs(), vs0 => Sigma<Xs(), us => N.Task.in(ts, S.Task.new(id, o, fs, 1n+i)) & Ef2.Full(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, us, p, k, c, id, o, fs, at, b, 0, G.Mode.none())>>>>>>

def Job(+n: Lr.Nums, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +two: Nat, +bs: Mm.Buffers, +b: Bool, +j: Nat, +h: Nat, +i: Nat, +ts: List<&2, S.Task>) -> Data:
  Hp.Ex(Nat, id => Hp.Ex(S.Offer, o => Hp.Ex(S.Frames(), fs => Hp.Ex(U32, at => Gc.And(N.Task.in(ts, S.Task.new(id, o, fs, 1n+i)), Gc.And(Ec2.Rec(n, m, shown, notes, ss, id, o, fs, at), Bt.Slot.is(bs, two, j, Bt.Place(b, 1n+h), S.Bytes(id))))))))

def work(+ts: List<&2, S.Task>, +i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +q: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +p: U32, +k: U32, +c: U32, +p0: U32, +c0: U32, +b: Bool, +j: Nat, +h: Nat, +vs: Xs(), +vs0: Xs(), +ws: Xs(), +cx: Ec2.Ctx(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e), +pa: Ec2.Passes(i, vs, vs0, bs, 0), ce: Al.Cells(i, n, two, v, notes, ss, e, p, k, c, p0, c0), jo: Job(n, m, shown, notes, ss, two, bs, b, j, h, i, ts),
  at: @+a: U32 -> Bt.Slot.is(bs, two, j, Bt.Place(b, 1n+h), a) -> Es.At(1n+i, two, b, En.Word.of(p, k, c), Gr.U(N.Piece.pages(c)), 0, G.Mode.none(), vs0, bs, a, Me.With(U32, ws, G.T(), 0, a))) -> Goal(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, p, k, c, b, ts):
  match ce jo:
    case Tuple{Tuple{+pc, +hc}, Tuple{Tuple{+il, +ha}, Tuple{+sa, +du}}} Tuple{+id, Tuple{+o, Tuple{+fs, Tuple{+pl, Tuple{+in, Tuple{+rc, +sl}}}}}}:
      (id, (o, (fs, (pl, (vs0, (Me.With(U32, ws, G.T(), 0, S.Bytes(id)), (in, Et2.takes(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, Me.With(U32, ws, G.T(), 0, S.Bytes(id)), p, k, c, id, o, fs, pl, b, 0, G.Mode.none(), p0, c0, cx, rc, at(S.Bytes(id))(sl), pa, pc, hc, il, ha, sa, du))))))))

def starts(+ts: List<&2, S.Task>, +i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +q: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +p: U32, +k: U32, +c: U32, +p0: U32, +c0: U32, +b: Bool, +xs: Xs(), +vs: Xs(), +vs0: Xs(), +cx: Ec2.Ctx(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e), +pa: Ec2.Passes(i, vs, vs0, bs, 0), +ce: Al.Cells(i, n, two, v, notes, ss, e, p, k, c, p0, c0), job: @+j: Nat -> @+h: Nat -> As.Takes(xs, 1n+i, j, h) -> Job(n, m, shown, notes, ss, two, bs, b, j, h, i, ts),
  s: Es.Starts(1n+i, two, b, En.Word.of(p, k, c), Gr.U(N.Piece.pages(c)), 0, G.Mode.none(), xs, vs0, bs)) -> Goal(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, p, k, c, b, ts):
  match s:
    case Tuple{+ws, Tuple{+j, Tuple{+h, Tuple{+tk, at}}}}:
      work(ts, i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, p, k, c, p0, c0, b, j, h, vs, vs0, ws, cx, pa, ce, job(j)(h)(tk), at)

def run(+ts: List<&2, S.Task>, +i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +q: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +p: U32, +k: U32, +c: U32, +p0: U32, +c0: U32, +b: Bool, +en: U32, +rd: U32, +f: U32, +w: U32, +xs: Xs(), +vs: Xs(), +cx: Ec2.Ctx(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e), +ce: Al.Cells(i, n, two, v, notes, ss, e, p, k, c, p0, c0), va: Al.Vars(i, two, e, b, En.Word.of(p, k, c), en, rd, f, vs, bs), bo: Al.Boards(i, two, e, b, w, xs, vs, bs),
  job: @+j: Nat -> @+h: Nat -> As.Takes(xs, 1n+i, j, h) -> Job(n, m, shown, notes, ss, two, bs, b, j, h, i, ts)) -> Goal(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, p, k, c, b, ts):
  match va bo:
    case Tuple{Tuple{+le, +r}, Tuple{Tuple{+hs, +rn}, Tuple{Tuple{+kn, +mo0}, Tuple{+sl, Tuple{+hp, +hf}}}}} Tuple{Tuple{+len, Tuple{+l64, +o4}}, Tuple{+no, Tuple{+br, Tuple{+sh, Tuple{+sw, +g}}}}}:
      +pw = En.Word.of(p, k, c)
      +pp = Gr.U(N.Piece.pages(c))
      +pc = {K.p2.fst(Es3.Pieces(i, p, k, c), Mn.Class(c), K.p2.fst(Gc.And(Es3.Pieces(i, p, k, c), Mn.Class(c)), Gc.And(Gc.And(Eta.Idle(n, v, two, e, ss, i), Eta.Has(v, two, e, ss, i, p0, c0)), Gc.And(Eta.Same(ss, i, p, c, p0, c0), Eta.Due(ss, notes, i, p, c))), ce)) : Es3.Pieces(i, p, k, c)}
      +nz = Al.nz.of(i, p, k, c, pc)
      +mo = {(%En.pages(p, k, c, Al.small.of(i, p, k, c, pc)) : Le.Has.all(Es.More(_, en, rd, 0, G.Mode.none()), vs); mo0) : Le.Has.all(Es.More(pp, en, rd, 0, G.Mode.none()), vs)}
      +vs0 = {De.Met(vs, en, f, rd, pw, Gr.U(1n+i), pp) : Xs()}
      +sv = K.p2.fst(Gc.And(Sw.Small(two), S.View.of(bs, 1n+i, two, v)), Gc.And(Gc.And(Wa.Fits16(q), Wa.Pages(v, q)), Gc.And(Gc.And({n == Lw.Marked(n, ms) : Lr.Nums}, Dp.Stands(Tune.layout(), m, shown, notes, ss, q)), Gc.And(Se.Spots.told(Es3.Told(shown, notes), n, ms, m, v), Es3.Lane(two, top, v, e)))), cx)
      +ps = {Es.pass(1n+i, two, vs, bs, v, b, pp, en, rd, 0, G.Mode.none(), f, pw, K.p2.fst(Sw.Small(two), S.View.of(bs, 1n+i, two, v), sv), K.p2.snd(Sw.Small(two), S.View.of(bs, 1n+i, two, v), sv), r, nz, hs, hp, hf, kn, mo) : {Me.Code.run(Pa.Pass(), Gr.U(1n+i), 0, 0, vs, bs) == T1.Code(Y.Rest(), Gr.U(1n+i), vs0, bs) : Maybe<&2, Me.St>}}
      starts(ts, i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, p, k, c, p0, c0, b, xs, vs, vs0, cx, (ps, (rn, (nz, Inl{{==}}))), ce, job, Es.starts(1n+i, two, b, e, xs, vs, bs, f, en, rd, pw, pp, 0, G.Mode.none(), w, le, r, len, l64, o4, no, kn, mo, br, sl, sh, sw, g))
