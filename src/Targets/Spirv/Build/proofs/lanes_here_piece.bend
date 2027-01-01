# A lane with a piece stands at its call, from the state
# ======================================================
#
#   LEMMA piece   Here of ./lanes_meets.bend for the lane 1 + j at the call c of its task, in the memory Fresh(m) of ./lanes_here_flat.bend; and what the state said of m, for Fresh(m). Its premises are those of the state, and two words of the dispatch

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nl
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/proofs/group.bend as Gp
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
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
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_stands_now.bend as No
import ./lanes_stands_piece.bend as Pi
import ./lanes_stands_watch.bend as Wt
import ./lanes_state.bend as S
import ./lanes_turns.bend as Tu
import ./lanes_watch.bend as Wa
import ./lanes_words.bend as Lw

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

# what the state said of m, for Fresh(m)
def Still(+g: N.Prog, +cs: S.Cells, +j: Nat, +s: S.Space, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(), +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +ys: N.Halfs(), +w: Mm.Buffers, +two: Nat) -> Data:
  Gc.And(Se.Lane.memory(ks, cs, Hf.Fresh(m)), Gc.And(N.Task.words(own, c, k, es, xs, ys, w, two, Se.Cells.seen(cs, Hf.Fresh(m), ks), s), N.Prog.calls(g, 1n+j, c, k, z, u, Se.Cells.seen(cs, Hf.Fresh(m), ks), s)))

def sure(+c: Ss.Call, +k: Nt.Wd, +m: Words(), +s: S.Space, +ks: Spots(), +kp: Nm.Kept(m, Hf.Fresh(m), S.Space.lay(s), ks, ks), +gr: Ah.Grows(m, Hf.Fresh(m)), +t: Ss.T(Ss.Call.is_good(c)), h: Hp.Ex(Words(), ws => Gc.And({k == N.Call.word(c, ws) : Nt.Wd}, S.Holds.all(m, S.Space.lay(s), ks, Ss.Call.trees(c), ws)))) ->
  Nw.Sure(m, Hf.Fresh(m), S.Space.lay(s), ks, ks, S.Call.frames(c), k):
  (kp, (gr, Jo.holds(c, k, m, S.Space.lay(s), ks, t, h)))

def still.of(+bs: S.Blocks(), +ns: Lr.Nums, +y: Rt.Layout, +top: Nat, +tw: Nat, +ms: Lw.Marks(), +m0: Words(), +shown: Spots(), +notes: Spots(), +ss: List<&2, S.Lane>, +j: Nat, +s: S.Space, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(), +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +ys: N.Halfs(), +w: Mm.Buffers, +two: Nat,
  +e: {y == Tn.layout() : Rt.Layout}, +p: Hf.Placed(y, ss, 1n+j, s, ks, shown, notes, m0), +kp: Nm.Kept(m, Hf.Fresh(m), S.Space.lay(s), ks, ks), mr: Se.Lane.memory(ks, S.Cells{m0, shown, notes, ss}, m), wa: N.Task.words(own, c, k, es, xs, ys, w, two, S.Cells{m, ks, notes, ss}, s), +a: N.Call.at(ns, ms, top, 1n+j, c, k, z, u, S.Cells{m, ks, notes, ss}, s),
  +t: Ss.T(Ss.Call.is_good(c)), +gh: Gc.And(Ah.Grows(m, Hf.Fresh(m)), Hp.Ex(Words(), ws => Gc.And({k == N.Call.word(c, ws) : Nt.Wd}, S.Holds.all(m, S.Space.lay(s), ks, Ss.Call.trees(c), ws))))) -> Still(N.Prog{bs, ns, y, top, tw, ms}, S.Cells{m0, shown, notes, ss}, j, s, c, k, z, u, m, ks, own, es, xs, ys, w, two):
  +kk = {L.snd(Gc.And(Nf.Sames(m, Hf.Fresh(m), S.Space.lay(s)), Hp.Spots.same(ks, m, Hf.Fresh(m))), H.Keeps(m, S.Space.lay(s), ks, Hf.Fresh(m), S.Space.lay(s), ks), kp) : H.Keeps(m, S.Space.lay(s), ks, Hf.Fresh(m), S.Space.lay(s), ks)}
  +sk = {L.snd(Nf.Sames(m, Hf.Fresh(m), S.Space.lay(s)), Hp.Spots.same(ks, m, Hf.Fresh(m)), L.fst(Gc.And(Nf.Sames(m, Hf.Fresh(m), S.Space.lay(s)), Hp.Spots.same(ks, m, Hf.Fresh(m))), H.Keeps(m, S.Space.lay(s), ks, Hf.Fresh(m), S.Space.lay(s), ks), kp)) : Hp.Spots.same(ks, m, Hf.Fresh(m))}
  +gr = {L.fst(Ah.Grows(m, Hf.Fresh(m)), Hp.Ex(Words(), ws => Gc.And({k == N.Call.word(c, ws) : Nt.Wd}, S.Holds.all(m, S.Space.lay(s), ks, Ss.Call.trees(c), ws))), gh) : Ah.Grows(m, Hf.Fresh(m))}
  +ft = {L.fst(S.Space.fit(y, s), Ap.Apart(Wa.Room(y, s), Wa.Area(s)), Hf.fitted(y, ss, 1n+j, s, ks, shown, notes, m0, p)) : S.Space.fit(y, s)}
  +su = {sure(c, k, m, s, ks, kp, gr, t, L.snd(Ah.Grows(m, Hf.Fresh(m)), Hp.Ex(Words(), ws => Gc.And({k == N.Call.word(c, ws) : Nt.Wd}, S.Holds.all(m, S.Space.lay(s), ks, Ss.Call.trees(c), ws))), gh)) : Nw.Sure(m, Hf.Fresh(m), S.Space.lay(s), ks, ks, S.Call.frames(c), k)}
  +r1 = {Hf.memory(ks, S.Cells{m0, shown, notes, ss}, m, sk, mr) : Se.Lane.memory(ks, S.Cells{m0, shown, notes, ss}, Hf.Fresh(m))}
  +r2 = {Hf.words(own, c, k, es, xs, ys, w, two, m, ks, notes, ss, s, y, e, ft, su, wa) : N.Task.words(own, c, k, es, xs, ys, w, two, S.Cells{Hf.Fresh(m), ks, notes, ss}, s)}
  (r1, (r2, Hf.call(ns, ms, top, j, c, k, z, u, m, ks, notes, ss, s, kk, gr, a)))

def good(+bs: S.Blocks(), +c: Ss.Call, h: S.Call.suits(bs, c)) -> Ss.T(Ss.Call.is_good(c)):
  (a, _) = h
  a

def shown.more(+ks: Spots(), +cs: S.Cells, +m: Words(), h: Se.Lane.memory(ks, cs, m)) -> Hp.Spots.more(ks, Se.Cells.shown(cs)):
  (a, _) = h
  a

def fine.of(+g: N.Prog, +q: Ss.Fix, +cs: S.Cells, +v: Mm.Buffers, +mo: U32, +p: U32, +kk: U32, +cl: U32, +ck: Maybe<&2, Ss.Call>, h: No.Facts(g, q, cs, v, mo, p, kk, cl, ck)) -> S.Cells.fine(N.Prog.layout(g), cs):
  (a, _) = h
  a

# LEMMA
def still(g: N.Prog, cs: S.Cells, +j: Nat, +v: Mm.Buffers, +mo: U32, +p: U32, +kk: U32, +cl: U32, +ck: Maybe<&2, Ss.Call>, +q: Ss.Fix, +s: S.Space, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(), +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +ys: N.Halfs(), +w: Mm.Buffers, +two: Nat,
  fa: No.Facts(g, q, cs, v, mo, p, kk, cl, ck), of: {S.Spaces.of(N.Cells.lanes(cs), 1n+j) == Some{s} : Maybe<&2, S.Space>}, mr: Se.Lane.memory(ks, cs, m), wa: N.Task.words(own, c, k, es, xs, ys, w, two, Se.Cells.seen(cs, m, ks), s),
  a: N.Prog.calls(g, 1n+j, c, k, z, u, Se.Cells.seen(cs, m, ks), s), t: S.Call.suits(N.Prog.blocks(g), c)) -> Still(g, cs, j, s, c, k, z, u, m, ks, own, es, xs, ys, w, two):
  match g cs fa of mr wa a t:
    case N.Prog{+bs, +ns, +y, +top, +tw, +ms} S.Cells{+m0, +shown, +notes, +ss} +fa +of +mr wa +a t:
      +g = {N.Prog{bs, ns, y, top, tw, ms} : N.Prog}
      +cs = {S.Cells{m0, shown, notes, ss} : S.Cells}
      +pl = {(fine.of(g, q, cs, v, mo, p, kk, cl, ck, fa), (of, shown.more(ks, cs, m, mr))) : Hf.Placed(y, ss, 1n+j, s, ks, shown, notes, m0)}
      still.of(bs, ns, y, top, tw, ms, m0, shown, notes, ss, j, s, c, k, z, u, m, ks, own, es, xs, ys, w, two, He.layout.of(g, q, cs, v, mo, p, kk, cl, ck, fa), pl, Hf.kept(y, ss, 1n+j, s, ks, shown, notes, m0, m, pl), mr, wa, a, good(bs, c, t),
        Hf.call.bare(ns, ms, top, j, c, k, z, u, m, ks, notes, ss, s, a))

# LEMMA. The words r and f come from Fits of the dispatch. e: back of ./lanes_here_slice.bend
def piece(+g: N.Prog, +x: Ss.Fix, +cs: S.Cells, +j: Nat, +v: Mm.Buffers, +mo: U32, +p: U32, +kk: U32, +cl: U32, +ck: Maybe<&2, Ss.Call>, +q: Ss.Fix, +s: S.Space, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(), +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +ys: N.Halfs(), +w: Mm.Buffers, +two: Nat,
  +fa: No.Facts(g, q, cs, v, mo, p, kk, cl, ck), +he: N.Helper.far(1n+j, N.Prog.layout(g), u, ks, s), +of: {S.Spaces.of(N.Cells.lanes(cs), 1n+j) == Some{s} : Maybe<&2, S.Space>}, +t: S.Call.suits(N.Prog.blocks(g), c), +h: Tu.Prog.has(g, x, v), +fi: Nn.Fix.fine(x), +e: Sl.Same(v, u), +r: {Me.Read(v, 3, 4) == Some{Gr.U(N.Prog.two(g))} : Maybe<&2, U32>}, +f: {Nu.fits(Nl.n30(), Gp.Slice.size(N.Prog.two(g))) == True{} : Bool},
  +ca: N.Calls.in(u, N.Prog.two(g)), +st: Still(g, cs, j, s, c, k, z, u, m, ks, own, es, xs, ys, w, two)) ->
  Hp.Ex(Nat, t => Hp.Ex(Nat, pg => He.At(g, He.With(x, pg), 1n+j, c, k, Hf.Fresh(m), s, Wt.Trees(No.Kinds(own, c, es, xs)), z, u, Pi.Then(cs, N.Prog.layout(g), j, Hf.Fresh(m), ks, t)))):
  (+me, (+wa, +a)) = st
  He.piece(g, x, cs, j, v, mo, p, kk, cl, ck, q, s, c, k, z, u, Hf.Fresh(m), ks, own, es, xs, ys, w, two, fa, he, of, shown.more(ks, cs, Hf.Fresh(m), me), wa, a,
    Sl.piece(g, x, j, v, u, Hf.Fresh(m), h, e, r, f, ca, Hf.pages(m, N.Prog.layout(g), He.layout.of(g, q, cs, v, mo, p, kk, cl, ck, fa))), Sl.few(g, x, v, h, fi), fi, L.fst(N.Scan.none(u, N.Prog.two(g)), {W.Size(u, 0) == Some{Gr.U(Gp.Slice.size(N.Prog.two(g)))} : Maybe<&2, U32>}, ca), t)
