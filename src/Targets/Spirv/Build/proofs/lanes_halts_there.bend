# The state at the call, as a stop begins on it
# =============================================
#
# LEMMA stands: Made of ./lanes_halts_assemble.bend, from the state of the call (./lanes_halts_called.bend) and that of the lanes (./lanes_halts_begin.bend), on the buffers with the cap word at zero.

import Base
import ./lanes_halt_run.bend as Hrn
import ../../Machine/proofs/pieces_text.bend as Pt
import ./lanes_halt_same.bend as Hx
import ./lanes_halts_here.bend as Hr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/rel.bend as Lr
import ../../Model/shared/memory.bend as Mm
import ./lanes_due_places.bend as Dp
import ./lanes_halt_start.bend as Hs
import ./lanes_halt_state.bend as Hst
import ./lanes_halt_text.bend as Hh
import ./lanes_halt_watch.bend as Hw
import ./lanes_halts_assemble.bend as As
import ./lanes_halts_begin.bend as Be
import ./lanes_halts_called.bend as Cd
import ./lanes_halts_cap.bend as Cp
import ./lanes_halts_here.bend as He
import ./lanes_make_numbers.bend as Mn
import ./lanes_next_call.bend as Nc
import ./lanes_now.bend as N
import ./lanes_saves_on.bend as So
import ./lanes_sees.bend as Se
import ./lanes_state.bend as S
import ./lanes_watch.bend as Wa
import ./lanes_words.bend as Lw

def Spots() -> Data:
  List<&2, Gc.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

def Lanes() -> Data:
  List<&2, S.Lane>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

def with(+bk: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +c: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +kk: Ss.Call, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +m: Words(), +k: Nt.Wd, +x: S.Cpu, +u: Bs(), +bw: Bs(), +fx: Ss.Fix, +d: Ss.Call, +mo: U32, +p: U32, +n1: U32, +cl: U32, +ly: Hst.Laid(y), +bls: S.Blocks(), +stp: Fl.Step, ef: S.Entries.fine(es, bls, stp, S.Point.call{kk}, 0n), +ce: As.Cells.have(y, c, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, bk, nn, tp, two, ms, fx, d, Cp.Out(He.Cap(base), bw), mo, p, n1, cl), h: Cd.Called(bk, nn, y, tp, two, ms, c, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, kk, es, xs, m, k, x, u, bw)) -> Hp.Ex(Words(), ws => Gc.And(Cd.Frame(nn, tp, kk, x, u, ws), Gc.And({k == N.Call.word(kk, ws) : Nt.Wd}, As.Made(y, m, c, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, bk, nn, tp, two, ms, fx, kk, d, ws, Hw.Notes(es, xs), Cp.Out(He.Cap(base), bw), mo, p, n1, cl)))):
  (+ws, (fr, (ew, +g))) = h
  (ws, (fr, (ew, As.here(y, m, c, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, bk, nn, tp, two, ms, fx, kk, d, ws, es, xs, Cp.Out(He.Cap(base), bw), mo, p, n1, cl, bls, stp, ly, ef, ce, g))))

# LEMMA
def stands(+bk: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +c: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +kk: Ss.Call, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +m: Words(), +k: Nt.Wd, +x: S.Cpu, +u: Bs(), +bw: Bs(), +v: Bs(), +q: Nat, +sq: Dp.Small(q), +fq: Wa.Fits16(q), +pg: Wa.Pages(bw, q), +la: Gc.Le(1n+He.Cap(base), start), +sz: So.Sized(two, v), +vw: S.View.of(bw, 0n, two, v), +t: Cp.Can(He.Cap(base), bw), +good: Ss.T(Ss.Call.is_good(kk)), +re: N.Cells.real(y, bw, S.Cells{Nil{}, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}), +st: N.Stay(Con{Se.Bottom(), List.append(&2, Gc.Spot, ks, notes)}, m, c), +h: Nc.At.start(N.Prog{bk, nn, y, tp, two, ms}, 0n, None{}, kk, es, xs, S.Cells{c, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds), m, ks, k, x, u, v), +fx: Ss.Fix, +d: Ss.Call, +mo: U32, +p: U32, +n1: U32, +cl: U32, +ly: Hst.Laid(y), +nrs: Mn.Near(start), +fi: S.Cells.fine(y, S.Cells{c, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}), +ord: N.Spaces.order(Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}, y), +ck: N.Check.now(N.Prog{bk, nn, y, tp, two, ms}, fx, S.Cells{c, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}, bw, mo, Some{d}), +pgs: N.Spaces.pages(Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}, y), +li: N.Root.limits(Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}, y, fx, Some{d}), +cls: N.Class.now(bw, two), +pcs: N.Pieces.are(bw, two, mo, p, n1, cl, S.Cells{c, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}), +hrs: Hh.Hears(bw, two, mo, S.Cells{c, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}, p, n1, cl), +bls: S.Blocks(), +stp: Fl.Step, ef: S.Entries.fine(es, bls, stp, S.Point.call{kk}, 0n)) -> Hp.Ex(Words(), ws => Gc.And(Cd.Frame(nn, tp, kk, x, u, ws), Gc.And({k == N.Call.word(kk, ws) : Nt.Wd}, As.Made(y, m, c, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, bk, nn, tp, two, ms, fx, kk, d, ws, Hw.Notes(es, xs), Cp.Out(He.Cap(base), bw), mo, p, n1, cl)))):
  with(bk, nn, y, tp, two, ms, c, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, kk, es, xs, m, k, x, u, bw, fx, d, mo, p, n1, cl, ly, bls, stp, ef, Be.cells(bk, nn, y, tp, two, ms, fx, c, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, d, bw, mo, p, n1, cl, ly, nrs, t, fi, ord, ck, pgs, li, cls, pcs, hrs), Cd.called(bk, nn, y, tp, two, ms, c, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, kk, es, xs, m, k, x, u, bw, v, q, sq, fq, pg, la, sz, vw, t, good, re, st, h))

# LEMMA: the stop on it, by ./lanes_halt_state.bend
def stop(+y: Rt.Layout, +m: Words(), +c: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +bk: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +kk: Ss.Call, +d: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +bu: Mm.Buffers, +mo: U32, +p: U32, +n1: U32, +cl: U32, +q: Hrn.Vals, +vs: List<&2, U32>, +n: U32, +pc: U32, +wi: U32, +ly: Hst.Laid(y), +rr: Hrn.Ready(q, vs, bu, two, n, 0, mo, pc, wi), +ep: {pc == Pt.Piece.of(Hx.Class(q)) : U32}, h: As.Made(y, m, c, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, bk, nn, tp, two, ms, fx, kk, d, ws, xs, bu, mo, p, n1, cl)) -> Hp.Ex(Nat, j => Gc.And(Lw.Words(Hr.Mix(m, c, base, Rt.Layout.old(y), j), nn, ms, bu, 1, 0n), Hst.Halts(y, Hr.Mix(m, c, base, Rt.Layout.old(y), j), ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, bk, nn, tp, two, ms, fx, kk, d, ws, xs, bu, mo, p, n1, cl, q, vs, n, pc, wi))):
  (+j, (+lw, +h)) = h
  (j, (lw, Hst.halts(y, Hr.Mix(m, c, base, Rt.Layout.old(y), j), ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, bk, nn, tp, two, ms, fx, kk, d, ws, xs, bu, mo, p, n1, cl, q, vs, n, pc, wi, ly, rr, ep, h)))
