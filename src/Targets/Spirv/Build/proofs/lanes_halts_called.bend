# The call that a stop begins on
# ==============================
#
# The call of a first lane that starts, as Halt needs it (Call.have of ./lanes_halts_assemble.bend), on the buffers with the cap word set to zero. Frame: what the state says of the frame of the call, which the collection puts two words behind.

import Base
import ../../Machine/proofs/group.bend as Gp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/rel.bend as Lr
import ./lanes_words.bend as Lw
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as St
import ./lanes_state.bend as S
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_next_call.bend as Nc
import ./lanes_home_kept.bend as Hk
import ./lanes_ground.bend as E
import ./lanes_ground_turn.bend as Gt
import ./lanes_next_notes.bend as Nn
import ./lanes_watch.bend as Wa
import ./lanes_make_numbers.bend as Mn
import ./lanes_due_places.bend as Dp
import ./lanes_enter_links.bend as Lk
import ./lanes_halts_near.bend as Ne
import ./lanes_halts_move.bend as Mv
import ./lanes_halt_settle.bend as Hz
import ./lanes_next_view.bend as Nv2
import ./lanes_rest_join.bend as Rj
import ./lanes_halt_text.bend as Hh
import ./lanes_halt_state.bend as Hst
import ./lanes_halt_start.bend as Hs
import ./lanes_halts_assemble.bend as As
import ./lanes_halts_memory.bend as Om
import ./lanes_halts_cap.bend as Cp
import ./lanes_halts_here.bend as He
import ./lanes_inside_clause.bend as Ic
import ./lanes_saves_on.bend as So
import ./lanes_halts_same.bend as Sa
import ./lanes_kept.bend as Ke
import ./lanes_halts_begin.bend as Be
import ../../Link/proofs/frames.bend as Fr
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ./lanes_apart.bend as Ap
import ./lanes_main.bend as M
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Link/proofs/grow.bend as Gw
import ../../../../Shared/proofs/double.bend as D
import ./lanes_make_memory.bend as Mq

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Lanes() -> Data:
  List<&2, S.Lane>

def buf.chain(+i: U32, +w: Bs(), +v: Bs(), +u: Bs(), +a: Sc.Buffer.same(v, w, i), +b: Sc.Buffer.same(u, v, i)) -> Sc.Buffer.same(w, u, i):
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, i), Mm.Buffers.at(v, i), Mm.Buffers.at(u, i), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, i), Mm.Buffers.at(w, i), a), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, i), Mm.Buffers.at(v, i), b))

def shared.one(+v: Bs(), +w: Bs(), +s: U32, +n: Nat, h: Sc.View(v, w, s, n)) -> Sc.Buffer.same(v, w, 1):
  (_, (_, (a, _))) = h
  a

def shared.two(+v: Bs(), +w: Bs(), +s: U32, +n: Nat, h: Sc.View(v, w, s, n)) -> Sc.Buffer.same(v, w, 2):
  (_, (_, (_, (a, _)))) = h
  a

# The size of the memory
# ----------------------

def tail.start(+rest: Spots(), +a: Nat, +n: Nat, +sp: Nat, +k: Nat, +hi: Nat, h: Ap.Within(Con{Gc.Spot{a, n}, Con{Gc.Spot{sp, k}, rest}}, 0n, hi)) -> Gc.Le(sp, hi):
  (_, ((_, x), _)) = h
  K.le.trans(sp, Nat.add(k, sp), hi, K.le.right(k, sp), x)

def first.start(+ks: Spots(), +notes: Spots(), +rest: Spots(), +a: Nat, +n: Nat, +sp: Nat, +k: Nat, +hi: Nat, h: Ap.Within(Ap.app(ks, Ap.app(notes, Con{Gc.Spot{a, n}, Con{Gc.Spot{sp, k}, rest}})), 0n, hi)) -> Gc.Le(sp, hi):
  tail.start(rest, a, n, sp, k, hi, Ke.right(notes, Con{Gc.Spot{a, n}, Con{Gc.Spot{sp, k}, rest}}, 0n, hi, Ke.right(ks, Ap.app(notes, Con{Gc.Spot{a, n}, Con{Gc.Spot{sp, k}, rest}}), 0n, hi, h)))

def within.to(+y: Rt.Layout, +ks: Spots(), +notes: Spots(), +ss: Lanes(), +q: Nat, +fq: Wa.Fits16(q), +w: Bs(), +pg: Wa.Pages(w, q), +n: U32, +z: {W.Size(w, 1) == Some{n} : Mu()}, +wi: Ap.Within(Ap.app(ks, Ap.app(notes, S.Spaces.spans(ss, y))), 0n, U32.to_nat(U32.shrn(n, 1n)))) -> Ap.Within(Ap.app(ks, Ap.app(notes, S.Spaces.spans(ss, y))), 0n, Q.times2(13n, q)):
  +c = U32.mul(U32.from_nat(q), 16384)
  %Ke.pages(q, fq) : Ap.Within(Ap.app(ks, Ap.app(notes, S.Spaces.spans(ss, y))), 0n, _)
  %K.some.inj(U32, n, c, Equal.trans(Mu(), Some{n}, W.Size(w, 1), Some{c}, Equal.sym(Mu(), W.Size(w, 1), Some{n}, z), pg)) : Ap.Within(Ap.app(ks, Ap.app(notes, S.Spaces.spans(ss, y))), 0n, U32.to_nat(U32.shrn(_, 1n)))
  wi

def start.in(+y: Rt.Layout, +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +q: Nat, +fq: Wa.Fits16(q), +w: Bs(), +pg: Wa.Pages(w, q), h: N.Cells.real(y, w, S.Cells{Nil{}, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}})) -> Gc.Le(start, Q.times2(13n, q)):
  (_, (+n, (+z, +wi))) = h
  first.start(ks, notes, Con{Gc.Spot{od, Nat.sub(end, od)}, S.Spaces.spans(rest, y)}, Nat.sub(base, S.Watch.words()), S.Watch.words(), start, Nat.sub(Nat.add(Rt.Layout.spare(y), lim), start), Q.times2(13n, q),
    within.to(y, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}, q, fq, w, pg, n, z, wi))

def less(+q: Nat, +h: Dp.Small(q)) -> Gc.Le(q, U32.to_nat(65535)):
  Mq.q.most(q, h)

def small.top(+q: Nat, +h: Dp.Small(q)) -> Gc.Le(Q.times2(13n, q), Mn.T(13n, U32.to_nat(65535))):
  D.times2.le(13n, q, U32.to_nat(65535), less(q, h))

# The call
# --------

# x: the registers of the call, u: the words it stands on, ws: the words of its frame
def Frame.at(+n: Lr.Nums, +top: Nat, +c: Ss.Call, x: S.Cpu, +u: Bs(), +ws: Words(), +bank: Bool, +at: U32) -> Data:
  match x:
    case S.Cpu{+pc, +fp, +alt, +sp, _}:
      Gc.And(Gc.And({sp == 1 : U32}, Gc.And({fp == Gr.U(Fr.Fp(1n, top, bank)) : U32}, {alt == Gr.U(Fr.Alt(1n, top, bank)) : U32})), Gc.And(Lr.Place.at(n, Ss.Call.fn(c), at), Gc.And({pc == U32.inc(at) : U32}, Ls.Words(ws, n, u, 0, Fr.Fp(1n, top, bank)))))

def Frame(+n: Lr.Nums, +top: Nat, +c: Ss.Call, +x: S.Cpu, +u: Bs(), +ws: Words()) -> Data:
  Hp.Ex(Bool, bank => Hp.Ex(U32, at => Frame.at(n, top, c, x, u, ws, bank, at)))

def Called(+bk: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +c: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +kk: Ss.Call, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +m: Words(), +k: Nt.Wd, +x: S.Cpu, +u: Bs(), +bw: Bs()) -> Data:
  Hp.Ex(Words(), ws => Gc.And(Frame(nn, tp, kk, x, u, ws), Gc.And({k == N.Call.word(kk, ws) : Nt.Wd}, As.Call.have(y, m, c, ks, notes, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, nn, ms, kk, ws, es, xs, Cp.Out(He.Cap(base), bw)))))

def zeroed(+m: Words(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Bs(), +bw: Bs(), +base: Nat, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(bw, q), +le: Gc.Le(1n+He.Cap(base), Q.times2(13n, q)), +e: Sc.Buffer.same(bw, v, 1), h: Lw.Words(m, n, ms, v, 1, 0n)) -> Lw.Words(He.Zero(m, base), n, ms, Cp.Out(He.Cap(base), bw), 1, 0n):
  Nn.word(m, n, ms, bw, He.Cap(base), q, 0, 0, Nt.Wd.num{0n}, le, fq, pg, Gw.num.is(Lw.Marked(n, ms), 0n, {==}), Hz.words(m, Lw.Marked(n, ms), 1, 0n, v, bw, e, h))

# LEMMA. v: what the first lane sees of bw
def called(+bk: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +c: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +kk: Ss.Call, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +m: Words(), +k: Nt.Wd, +x: S.Cpu, +u: Bs(), +bw: Bs(), +v: Bs(), +q: Nat, +sq: Dp.Small(q), +fq: Wa.Fits16(q), +pg: Wa.Pages(bw, q), +la: Gc.Le(1n+He.Cap(base), start), +sz: So.Sized(two, v), +vw: S.View.of(bw, 0n, two, v), +t: Cp.Can(He.Cap(base), bw), +good: Ss.T(Ss.Call.is_good(kk)), +re: N.Cells.real(y, bw, S.Cells{Nil{}, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}),
  st: N.Stay(Con{Se.Bottom(), List.append(&2, Gc.Spot, ks, notes)}, m, c), h: Nc.At.start(N.Prog{bk, nn, y, tp, two, ms}, 0n, None{}, kk, es, xs, S.Cells{c, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds), m, ks, k, x, u, v)) -> Called(bk, nn, y, tp, two, ms, c, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, kk, es, xs, m, k, x, u, bw):
  match x h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{Tuple{_, Tuple{_, Tuple{Tuple{+e1, Tuple{+e2, +e3}}, Tuple{+lows, _}}}}, Tuple{Tuple{+bank, Tuple{+at, Tuple{+ws, Tuple{+regs, Tuple{+pl, Tuple{+ep, Tuple{+fw, Tuple{Tuple{+ew, +ho}, Tuple{+wm, Tuple{+spa, Tuple{Tuple{_, Tuple{+hz, _}}, Tuple{+ar, Tuple{+fl, _}}}}}}}}}}}}}, Tuple{_, Tuple{+nf, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+rn, +wt}}}}}}}}}}:
      +bu = Cp.Out(He.Cap(base), bw)
      +sin = {start.in(y, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, q, fq, bw, pg, re) : Gc.Le(start, Q.times2(13n, q))}
      +cu = {Be.ctl.call(two, u, v, bw, sz, vw, lows) : Ne.Ctl(u, bw)}
      +cb = {Be.both.then(48n, 16n, bu, bw, u, Cp.ctl(He.Cap(base), bw, t), cu) : Ne.Ctl(u, bu)}
      +b1 = {buf.chain(1, bw, v, u, shared.one(v, bw, Gr.U(0n), Gp.Slice.size(two), vw), e1) : Sc.Buffer.same(bw, u, 1)}
      +b2 = {Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(bu, 2), Mm.Buffers.at(bw, 2), Mm.Buffers.at(u, 2), Cp.same.two(He.Cap(base), bw, t), buf.chain(2, bw, v, u, shared.two(v, bw, Gr.U(0n), Gp.Slice.size(two), vw), e2)) : Sc.Buffer.same(bu, u, 2)}
      +s1 = {Equal.trans(Mu(), W.Size(bu, 1), W.Size(bw, 1), W.Size(u, 1), Cp.size(He.Cap(base), bw, 1, t), Ke.size.same(u, bw, b1)) : {W.Size(bu, 1) == W.Size(u, 1) : Mu()}}
      (ws, ((bank, (at, (regs, (pl, (ep, fw))))), (ew,
        ((st, (zeroed(m, nn, ms, u, bw, base, q, fq, pg, K.le.trans(1n+He.Cap(base), start, Q.times2(13n, q), la, sin), b1, wm), (K.le.trans(start, Q.times2(13n, q), Mn.T(13n, U32.to_nat(65535)), sin, small.top(q, sq)),
          (q, (fq, (Equal.trans(Mu(), W.Size(bu, 1), W.Size(bw, 1), Some{U32.mul(U32.from_nat(q), 16384)}, Cp.size(He.Cap(base), bw, 1, t), pg), sin)))))),
          ((Be.space(nn, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, u, bu, cb, spa), (Equal.trans(Mu(), Me.Read(bu, 0, 57), Me.Read(u, 0, 57), Some{0}, Ne.ctl(u, bu, 41n, {==}, cb), hz), (Ne.arrays(nn, m, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds), u, bu, cb, b2, s1, ar), fl))),
            ((good, ho), (nf, (rn, (%ew : N.Watched.at(S.Watched.entries(es, S.Watched.noted(xs)), m, S.Lay{new, olds}, ks, S.Space.watch(Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds), 0n), _, List.length(&2, Fl.Frame, S.Call.frames(kk))); wt)))))))))
