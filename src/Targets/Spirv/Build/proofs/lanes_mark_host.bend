import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Gm
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as Ps
import ../../../../Compiler/Runtime/proofs/bulk_mark.bend as Bm
import ../../../../Compiler/Runtime/proofs/round_kit.bend as Rk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/marked_turn.bend as Mt
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/lane_start.bend as Lst
import ../../Link/proofs/scan_state.bend as Ss
import ../../Link/proofs/state.bend as Ls
import ../group.bend as Bg
import ./lanes_scans.bend as Sc
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_bulk_fn.bend as Bf
import ./lanes_bulk_scan.bend as Bsc
import ./lanes_bulk_left.bend as Lf
import ./lanes_scan_left.bend as Scl
import ./lanes_slide_left.bend as Sld
import ./lanes_mark_rounds.bend as Mr
import ./lanes_mark_walk.bend as Wa
import ./lanes_mark_wake.bend as Wk
import ./lanes_asks_walk.bend as Aw0
import ./lanes_slide_law.bend as Sll
import ./lanes_slides.bend as Sd
import ./lanes_scan_state.bend as Sst
import ../../Link/proofs/turn_spec.bend as Ts
import ../../Link/proofs/turn_next.bend as Tn
import ../../Link/proofs/step.bend as Sp
import ../../Link/proofs/control.bend as Ct
import ../../Link/proofs/ins_step.bend as Is
import ../../Link/proofs/grow.bend as Gw
import ../../Link/proofs/state.bend as Ls0
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Machine/proofs/passes_count.bend as Pc
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Shared/proofs/u32_group.bend as Gu
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/nat.bend as Nn
import ../../../../Shared/proofs/u32.bend as Su

# The marked call when a dispatch ends
# ====================================
#
# What the end of a dispatch and the host write are words of control below 11 (./lanes_mark_wake.bend). LEMMA host: so the lane is where it was, between two turns of the cells.

# the state of the link stays
def state.low(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +us: Ss.Ws(), +ls: List<&2, Lo.Low>, +v: Mm.Buffers, +w: Mm.Buffers, +lw: Lo.Lows(ls, v, w), +calm: Aw.Calm(w, U32.from_nat(Nat.double(top))), +r5: {Me.Read(w, 0, 5) == Me.Read(v, 0, 5) : Maybe<&2, U32>}, +wide: Li.Le(Nv.Wds.length(us), top), +deep: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +h: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, us, cs, bank, v, most)) -> Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, us, cs, bank, w, most):
  Is.state_inv.of_same125(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, us, us, cs, cs, bank, bank, v, w, most, Ct.same125.low(ls, v, w, lw, r5),
    Sp.inv.low(n, top, U32.from_nat(Nat.double(top)), Nt.State{m, gs, pg, max, Nil{}}, us, cs, bank, ls, v, w, lw, Ic.state_inv.gs8(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, us, cs, bank, v, most, h), wide, deep, calm, Ic.state_inv.inv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, us, cs, bank, v, most, h)), h)

def more.low(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +us: Ss.Ws(), +ls: List<&2, Lo.Low>, +v: Mm.Buffers, +w: Mm.Buffers, +lw: Lo.Lows(ls, v, w), +calm: Aw.Calm(w, U32.from_nat(Nat.double(top))), +r5: {Me.Read(w, 0, 5) == Me.Read(v, 0, 5) : Maybe<&2, U32>}, +wide: Li.Le(Nv.Wds.length(us), top), +deep: Li.Le(1n+Fr.Depth(cs), Nms.n16()), h: Bf.State(n, top, us, cs, bank, most, pg, Nt.State{m, gs, pg, max, Nil{}}, v)) -> Bf.State(n, top, us, cs, bank, most, pg, Nt.State{m, gs, pg, max, Nil{}}, w):
  (+pg2, (+le, +st)) = h
  (pg2, (le, state.low(n, top, cs, bank, most, m, gs, pg2, max, us, ls, v, w, lw, calm, r5, wide, deep, st)))

def calm.zero(+w: Mm.Buffers, +two: U32, h: Aw.Calm(w, two)) -> S.Control.is(w, 0, 0):
  (_, (a, _)) = h
  a

def size.fits(+top: Nat, +v: Mm.Buffers, h: Bsc.Held(top, v)) -> Pc.Fits(Sl.Slice.size(Nat.double(top))):
  (+z, (_, (+f, +l))) = h
  +y = Sl.Slice.links(Nat.double(top))
  Nm.fits.more(Nms.n31(), 1n, Sl.Slice.size(Nat.double(top)), Nm.fits.le(Nms.n31(), Sl.Slice.size(Nat.double(top)), Nat.double(z),
    Li.le([y, z], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{100n}}, Li.E.v{1n}}, Li.Two{Li.E.k{28n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{100n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{128n}, Li.E.v{0n}}, Li.E.d{Li.E.v{1n}}, (l, (K.le.trans(28n, 128n, y, {==}, K.le.add(128n, Nat.mul(32n, Nat.double(top)))), (l, Unit{}))), {==}), Dou.fits.times2(1n, Nms.n30(), z, f)))

# what the host does
def Done(+top: Nat, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(N.Break.puts(v, w, Nat.double(top)), Sc.Grown(v, w))

def lt.u(+q: Nat, +h: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}) -> {U32.is_lt(U32.from_nat(q), 65536) == True{} : Bool}:
  +f = Nm.fits.more(Nms.n16(), Nms.n16(), q, Sll.f16(q, h))
  Equal.trans(Bool, U32.is_lt(U32.from_nat(q), 65536), Nat.is_lt(U32.to_nat(U32.from_nat(q)), U32.to_nat(65536)), True{}, Nn.lt.to(U32.from_nat(q), 65536), (%Equal.sym(Nat, U32.to_nat(U32.from_nat(q)), q, Su.to.from(q, f)) : {Nat.is_lt(_, Nms.n65536()) == True{} : Bool}; h))

def done.of(+top: Nat, +ls: List<&2, Lo.Low>, +v: Mm.Buffers, +w: Mm.Buffers, +fw: Wk.Few(ls), +lw: Lo.Lows(ls, v, w), +z: S.Control.is(v, 0, 0), +z2: S.Control.is(w, 0, 0), +most: U32, +ho: Bsc.Held(top, v), h1: Gw.SizeBound(v, 1, most), h2: Gw.SizeBound(v, 2, most)) -> Done(top, v, w):
  (+q1, (+s1, (+l1, _))) = h1
  (+q2, (+s2, _)) = h2
  +p1 = U32.from_nat(q1)
  +a = {(lt.u(q1, l1), s1) : N.Pages.are(v, 1, p1)}
  (Wk.puts(Nat.double(top), ls, v, w, p1, U32.mul(U32.from_nat(q2), 16384), size.fits(top, v, ho), z, z2, a, s2, fw, lw),
    (p1, (p1, ((a, (lt.u(q1, l1), Equal.trans(Maybe<&2, U32>, W.Size(w, 1), W.Size(v, 1), Some{U32.mul(p1, 16384)}, Lo.size(ls, v, w, 1, lw), s1))), Aw0.refl.u(p1)))))

def done.state(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +us: Ss.Ws(), +ls: List<&2, Lo.Low>, +v: Mm.Buffers, +w: Mm.Buffers, +fw: Wk.Few(ls), +lw: Lo.Lows(ls, v, w), +z: S.Control.is(v, 0, 0), +z2: S.Control.is(w, 0, 0), +ho: Bsc.Held(top, v), h: Bf.State(n, top, us, cs, bank, most, pg, Nt.State{m, gs, pg, max, Nil{}}, v)) -> Done(top, v, w):
  (+pg2, (_, +st)) = h
  done.of(top, ls, v, w, fw, lw, z, z2, most, ho, Ic.state_inv.sb1(n, top, U32.from_nat(Nat.double(top)), m, gs, pg2, max, us, cs, bank, v, most, st), Ic.state_inv.sb2(n, top, U32.from_nat(Nat.double(top)), m, gs, pg2, max, us, cs, bank, v, most, st))

def host.scan(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +lo: Nat, +hi: Nat, +x: Nat, +end: Nat, +p: Ps.Pass, +K: Nat, +k: Nat, +i: Nat, +ls: List<&2, Lo.Low>, +v: Mm.Buffers, +w: Mm.Buffers, +lw: Lo.Lows(ls, v, w), +calm: Aw.Calm(w, U32.from_nat(Nat.double(top))), +r5: {Me.Read(w, 0, 5) == Me.Read(v, 0, 5) : Maybe<&2, U32>}, +fw: Wk.Few(ls), +t2: Li.Le(2n, top), +deep: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +z: S.Control.is(v, 0, 0), +z2: S.Control.is(w, 0, 0), +ho: Bsc.Held(top, v), f: Bsc.Firm(top, cs, bank, lo, hi, x, end), h: Scl.Mid(n, top, cs, bank, most, pc, acc, gs, pg, max, lo, hi, x, end, p, K, k, i, v)) -> Scl.Mid(n, top, cs, bank, most, pc, acc, gs, pg, max, lo, hi, x, end, p, K, k, i, w):
  (_, (_, (_, (+fit, _)))) = f
  ((+s, (+ei, (+a, +st))), +lk) = h
  +J = Ss.Slot(cs, top, bank)
  +us = {[Nt.Wd.adr{Tn.Kept.x(s)}] : Ss.Ws()}
  +g2 = Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{Sst.Up(s)})
  +dn = {done.state(n, top, cs, bank, most, Ts.Kept.words(s), g2, pg, max, us, ls, v, w, fw, lw, z, z2, ho, st) : Done(top, v, w)}
  ((s, (ei, (Sc.host()(n)(Nat.double(top))(lo)(hi)(x)(end)(p)(pc)(U32.from_nat(J))(U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)))(U32.from_nat(Fr.Depth(cs)))(acc)(v)(w)(s)(k)(fit)(a)(K.p2.fst(N.Break.puts(v, w, Nat.double(top)), Sc.Grown(v, w), dn))(K.p2.snd(N.Break.puts(v, w, Nat.double(top)), Sc.Grown(v, w), dn)),
    more.low(n, top, cs, bank, most, Ts.Kept.words(s), g2, pg, max, us, ls, v, w, lw, calm, r5, K.le.trans(1n, 2n, top, {==}, t2), deep, st)))), lk)

def host.slide(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +K: Nat, +k: Nat, +y: Nat, +ls: List<&2, Lo.Low>, +v: Mm.Buffers, +w: Mm.Buffers, +lw: Lo.Lows(ls, v, w), +calm: Aw.Calm(w, U32.from_nat(Nat.double(top))), +r5: {Me.Read(w, 0, 5) == Me.Read(v, 0, 5) : Maybe<&2, U32>}, +fw: Wk.Few(ls), +t2: Li.Le(2n, top), +deep: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +z: S.Control.is(v, 0, 0), +z2: S.Control.is(w, 0, 0), +ho: Bsc.Held(top, v), +fc: Sll.Facts(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j), h: Sld.Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k, y, v)) -> Sld.Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k, y, w):
  ((+ez, (+no, (+s, (+ek, (+a, +st))))), +lk) = h
  +l = Sll.lie(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, s, v, fc, st)
  +us = {[Nt.Wd.adr{Sd.Row.i(s)}, Nt.Wd.adr{Sd.Row.j(s)}] : Ss.Ws()}
  +dn = {done.state(n, top, cs, bank, most, Sd.Row.ws(s), gs, pg, max, us, ls, v, w, fw, lw, z, z2, ho, st) : Done(top, v, w)}
  +b = {K.p2.fst(N.Break.puts(v, w, Nat.double(top)), Sc.Grown(v, w), dn) : N.Break.puts(v, w, Nat.double(top))}
  ((ez, (Sll.none.host(Nat.double(top), v, w, Sll.lie.lim(top, cs, bank, l), no, b), (s, (ek, (Sd.host(n, Nat.double(top), Sll.Gl(gs, m, i, j), Bf.Cpu(pc, top, cs, bank, acc), v, w, s, Sll.fit.of(top, cs, bank, l), a, b, K.p2.snd(N.Break.puts(v, w, Nat.double(top)), Sc.Grown(v, w), dn)),
    more.low(n, top, cs, bank, most, Sd.Row.ws(s), gs, pg, max, us, ls, v, w, lw, calm, r5, t2, deep, st)))))), lk)

def host.ep(q: Wa.Par, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +e: Bm.Entry, +K: Nat, +k: Nat, +y: Nat, +ls: List<&2, Lo.Low>, +v: Mm.Buffers, +w: Mm.Buffers, +lw: Lo.Lows(ls, v, w), +calm: Aw.Calm(w, U32.from_nat(Nat.double(top))), +r5: {Me.Read(w, 0, 5) == Me.Read(v, 0, 5) : Maybe<&2, U32>}, +fw: Wk.Few(ls), +t2: Li.Le(2n, top), +deep: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +z: S.Control.is(v, 0, 0), +z2: S.Control.is(w, 0, 0), +ho: Bsc.Held(top, v), h: Wa.Ep(n, top, cs, bank, most, pc, acc, m, gs, pg, max, e, q, K, k, y, v)) -> Wa.Ep(n, top, cs, bank, most, pc, acc, m, gs, pg, max, e, q, K, k, y, w):
  match q h:
    case Wa.Scan{+x, +p} Tuple{+fc, Tuple{+kp, +a}}:
      (fc, (kp, host.scan(n, top, cs, bank, most, pc, acc, gs, pg, max, Lf.Lo(gs), Lf.Hi(gs), x, Scl.Te(m, gs, x, pg), p, K, k, y, ls, v, w, lw, calm, r5, fw, t2, deep, z, z2, ho, fc, a)))
    case Wa.Slide{+i, +j} Tuple{+hp, Tuple{+fc, Tuple{+ee, +a}}}:
      (hp, (fc, (ee, host.slide(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k, y, ls, v, w, lw, calm, r5, fw, t2, deep, z, z2, ho, fc, a))))

# the word 32 and the next one
def pg.low(+n: Lr.Nums, +pg: Nat, +ls: List<&2, Lo.Low>, +v: Mm.Buffers, +w: Mm.Buffers, +fw: Wk.Few(ls), +lw: Lo.Lows(ls, v, w), h: Wa.Pg(n, pg, v)) -> Wa.Pg(n, pg, w):
  (+a, +b) = h
  (Equal.trans(Maybe<&2, U32>, Me.Read(w, 0, 32), Me.Read(v, 0, 32), Some{Ls0.Shown(Lr.Nums.has_host(n), pg)}, Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, 32), Me.Read(w, 0, 32), Wk.word(ls, v, w, 21n, {==}, fw, lw)), a),
    Equal.trans(Maybe<&2, U32>, Me.Read(w, 0, 33), Me.Read(v, 0, 33), Some{0}, Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, 33), Me.Read(w, 0, 33), Wk.word(ls, v, w, 22n, {==}, fw, lw)), b))

# LEMMA
def host(+nr: Ck.Rule, +b: Bool, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +pg: Nat, +max: Nat, +e: Bm.Entry, +k: Nat, +y: Nat, +ls: List<&2, Lo.Low>, +v: Mm.Buffers, +w: Mm.Buffers, +lw: Lo.Lows(ls, v, w), +calm: Aw.Calm(w, U32.from_nat(Nat.double(top))), +r5: {Me.Read(w, 0, 5) == Me.Read(v, 0, 5) : Maybe<&2, U32>}, +fw: Wk.Few(ls), +t2: Li.Le(2n, top), +deep: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +z: S.Control.is(v, 0, 0), +ho: Bsc.Held(top, v), h: Wa.Way(nr, b, n, top, cs, bank, most, pc, acc, pg, max, e, k, y, v)) -> Wa.Way(nr, b, n, top, cs, bank, most, pc, acc, pg, max, e, k, y, w):
  (+m, (+gs, (+q, (+K, (+qm, (ep, (+one, +pv))))))) = h
  (m, (gs, (q, (K, (qm, (host.ep(q, n, top, cs, bank, most, pc, acc, m, gs, pg, max, e, K, k, y, ls, v, w, lw, calm, r5, fw, t2, deep, z, calm.zero(w, U32.from_nat(Nat.double(top)), calm), ho, ep), (one, pg.low(n, pg, ls, v, w, fw, lw, pv))))))))
