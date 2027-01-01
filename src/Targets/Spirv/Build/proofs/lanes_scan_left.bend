# The mark of Rt.scan, from any place on the way
# ==============================================
#
# LAW scan: Left.law of ./lanes_bulk_left.bend for Rt.scan. LEMMA enter: a call that passes the test of the mark is at the first such place.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/u32.bend as Su
import ../../../../Shared/proofs/u32_group.bend as Gu
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Gm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_steps.bend as Gst
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as Ps
import ../../../../Compiler/Runtime/proofs/bulk_mark.bend as Bm
import ../../../../Compiler/Runtime/proofs/bulk_mark_is.bend as Bmi
import ../../../../Compiler/Runtime/proofs/bulk_kept.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Code/impl.bend as Cd
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/marked_turn.bend as Mt
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/lane_start.bend as Lst
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/scan_spec.bend as Sp
import ../../Link/proofs/scan_state.bend as Ss
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/turn_next.bend as Tn
import ../../Link/proofs/turn_row.bend as Rw
import ../../Link/proofs/turn_spec.bend as Ts
import ./lanes_scans.bend as Sc
import ./lanes_scan_fit.bend as Sf
import ./lanes_scan_state.bend as Sst
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_bulk_fn.bend as Bf
import ./lanes_slide_law.bend as Sll
import ../../../../Compiler/Runtime/proofs/bulk_rounds.bend as Br
import ../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ./lanes_bulk_scan.bend as Bsc
import ./lanes_bulk_left.bend as Lf
import ../../../../Compiler/Runtime/proofs/bulk_pages.bend as Bp
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as Dou

def Pass0(+m: Ss.Ws(), +t: Nat, +x: Nat) -> Ps.Pass:
  Ps.Pass{m, t, x, False{}}

def Entry() -> Data:
  Bm.Entry

def At.words(+gs: Ss.Ws(), +m: Ss.Ws(), +pg: Nat, +max: Nat) -> Nt.State:
  Nt.State{m, gs, pg, max, Nil{}}

# The start of a call
# -------------------

def enter.right(+m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +e: Bm.Entry, +ee: {Bm.Scan.done(Bsc.End(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg)), At.words(gs, m, pg, max)) == e : Bm.Entry}, r: Bsc.Right(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg)),
  f: Gc.And(Li.Le(Lf.Tp(gs), Bm.Scan.top(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg))), Gc.And(Li.Le(Bm.Scan.top(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg)), Lf.Words(pg)), Bmi.Ends(Bm.Many(Lf.Words(pg)), Pass0(m, Lf.Tp(gs), x), Lf.Lo(gs), Lf.Hi(gs), Bm.Scan.top(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg)))))) -> Lf.Scan.left(Bm.Many(Lf.Words(pg)), [Nt.Wd.adr{x}], At.words(gs, m, pg, max), e):
  (+r1, (+r2, (_, +so))) = r
  (_, (+et, _)) = f
  (x, (Bsc.End(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg)), (pg, (({==}, Equal.sym(Bm.Entry, Bm.Scan.done(Bsc.End(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg)), At.words(gs, m, pg, max)), e, ee)), ((r1, r2), ((K.le.refl(Bm.Many(Lf.Words(pg))), et), Bsc.ends.of(Bm.Many(Lf.Words(pg)), Pass0(m, Lf.Tp(gs), x), Lf.Lo(gs), Lf.Hi(gs), Lf.Words(pg), Bmi.steps.to(Bm.Many(Lf.Words(pg)), Pass0(m, Lf.Tp(gs), x), Lf.Lo(gs), Lf.Hi(gs), Lf.Words(pg), so))))))))

def enter.pick(+m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +e: Bm.Entry, h: Gc.And({Bm.Scan.right(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg)) == True{} : Bool}, {Bm.Scan.done(Bsc.End(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg)), At.words(gs, m, pg, max)) == e : Bm.Entry})) -> Lf.Scan.left(Bm.Many(Lf.Words(pg)), [Nt.Wd.adr{x}], At.words(gs, m, pg, max), e):
  (+ok, +ee) = h
  +r = {Bsc.right.of(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg), ok) : Bsc.Right(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg))}
  enter.right(m, gs, pg, max, x, e, ee, r, Bsc.fin(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg), r))

def enter.of(+us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +e: Bm.Entry, h: Bsc.Shape(us, At.words(gs, m, pg, max), e)) -> Lf.Scan.left(Bm.Many(Lf.Words(pg)), us, At.words(gs, m, pg, max), e):
  (+x, (+eu, +ea)) = h
  %Equal.sym(Ss.Ws(), us, [Nt.Wd.adr{x}], eu) : Lf.Scan.left(Bm.Many(Lf.Words(pg)), _, At.words(gs, m, pg, max), e)
  enter.pick(m, gs, pg, max, x, e, Sll.pick.some(Bm.Scan.right(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg)), Bm.Scan.done(Bsc.End(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg)), At.words(gs, m, pg, max)), e, ea))

# LEMMA
def enter(+us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +e: Bm.Entry, h: {Bm.Scan.entry(us, At.words(gs, m, pg, max)) == Some{e} : Maybe<&2, Bm.Entry>}) -> Lf.Scan.left(Bm.Many(Lf.Words(pg)), us, At.words(gs, m, pg, max), e):
  enter.of(us, m, gs, pg, max, e, Bsc.shape(us, At.words(gs, m, pg, max), e, h))

# What holds between two turns
# ----------------------------

def Mid(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +lo: Nat, +hi: Nat, +x: Nat, +end: Nat, +p: Ps.Pass, +K: Nat, +k: Nat, +i: Nat, +v: Mm.Buffers) -> Data:
  Gc.And(Bsc.Mid(n, top, cs, bank, most, pc, acc, gs, pg, max, lo, hi, x, end, p, k, i, v), Li.Le(k, K))

# the heap and the end, which stay
def Kept(+m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +t: Nat, +end: Nat, +p: Ps.Pass, +K: Nat, +e: Bm.Entry) -> Data:
  Gc.And(Gc.And(Gc.And(Li.Le(2n, Lf.Lo(gs)), Li.Le(Lf.Lo(gs), Lf.Hi(gs))), Gc.And(Li.Le(Lf.Hi(gs), x), Li.Le(x, t))), Gc.And(Gc.And(Li.Le(K, Bm.Many(Lf.Words(pg))), Li.Le(end, Lf.Words(pg))), Gc.And({Bm.Pass.top(p) == end : Nat}, Hp.Ex(Nat, pe => {e == Bm.Scan.done(p, At.words(gs, m, pe, max)) : Bm.Entry}))))

# One turn
# --------

def less.le(+k: Nat, +i: Nat, +k2: Nat, +i2: Nat, h: Bf.Less(k, i, k2, i2)) -> Li.Le(k2, k):
  match h:
    case Inl{+a}:
      K.le.trans(k2, 1n+k2, k, K.le.succ(k2, k2, K.le.refl(k2)), a)
    case Inr{Tuple{+a, _}}:
      a

# LEMMA: what holds of the number of rounds too. M2: the same with no more rounds than K
def after.more(M: Bf.Mids(), +K: Nat, +n: Lr.Nums, +top: Nat, +pc: U32, +cs: List<&2, Fr.Saved>, +bank: Bool, +acc: U32, +most: U32, +pg: Nat, e: Bm.Entry, +k: Nat, +i: Nat, +d: S.Cpu, +w: Mm.Buffers, +l: Li.Le(k, K), h: Bf.After(M, n, top, pc, cs, bank, acc, most, pg, e, k, i, d, w)) -> Bf.After(k1 => i1 => v1 => Gc.And(M(k1)(i1)(v1), Li.Le(k1, K)), n, top, pc, cs, bank, acc, most, pg, e, k, i, d, w):
  match e h:
    case Bm.Entry{+us, +s} Inl{Tuple{+ez, Tuple{+k2, Tuple{+i2, Tuple{+ls, +mm}}}}}:
      Inl{(ez, (k2, (i2, (ls, (mm, K.le.trans(k2, k, K, less.le(k, i, k2, i2, ls), l))))))}
    case Bm.Entry{+us, +s} Inr{+o}:
      Inr{o}

# the pages in e do not matter
def after.pages(M: Bf.Mids(), +n: Lr.Nums, +top: Nat, +pc: U32, +cs: List<&2, Fr.Saved>, +bank: Bool, +acc: U32, +most: U32, +pg: Nat, +m: Ss.Ws(), +gs: Ss.Ws(), +p1: Nat, +p2: Nat, +max: Nat, p: Ps.Pass, +k: Nat, +i: Nat, +d: S.Cpu, +w: Mm.Buffers, h: Bf.After(M, n, top, pc, cs, bank, acc, most, pg, Bm.Scan.done(p, At.words(gs, m, p1, max)), k, i, d, w)) -> Bf.After(M, n, top, pc, cs, bank, acc, most, pg, Bm.Scan.done(p, At.words(gs, m, p2, max)), k, i, d, w):
  match p h:
    case Ps.Pass{+m2, +t2, +x2, +l2} h0:
      h0

def Te(+m: Ss.Ws(), +gs: Ss.Ws(), +x: Nat, +pg: Nat) -> Nat:
  Bm.Scan.top(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg))

def turn(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +lo: Nat, +hi: Nat, +x: Nat, +end: Nat, +p: Ps.Pass, +m: Ss.Ws(), +K: Nat, +pe: Nat, +k: Nat, +i: Nat, +v: Mm.Buffers, +d: S.Cpu, +u: Mm.Buffers, +l: Li.Le(k, K), h: Bsc.Got(n, top, cs, bank, most, pc, acc, gs, pg, max, lo, hi, x, end, p, m, k, i, v, d, u)) ->
  Bf.After(k1 => i1 => v1 => Mid(n, top, cs, bank, most, pc, acc, gs, pg, max, lo, hi, x, end, p, K, k1, i1, v1), n, top, pc, cs, bank, acc, most, pg, Bm.Scan.done(p, At.words(gs, m, pe, max)), k, i, d, u) & Bf.Keeps([Gc.Spot{lo, Nat.sub(hi, lo)}, Gc.Spot{x, Nat.sub(end, x)}], Nat.double(top), Ss.Slot(cs, top, bank), 1n, v, u) & Bf.Sizes(v, u):
  (+a, b) = h
  (after.more(k1 => i1 => v1 => Bsc.Mid(n, top, cs, bank, most, pc, acc, gs, pg, max, lo, hi, x, end, p, k1, i1, v1), K, n, top, pc, cs, bank, acc, most, pg, Bm.Scan.done(p, At.words(gs, m, pe, max)), k, i, d, u, l,
    after.pages(k1 => i1 => v1 => Bsc.Mid(n, top, cs, bank, most, pc, acc, gs, pg, max, lo, hi, x, end, p, k1, i1, v1), n, top, pc, cs, bank, acc, most, pg, m, gs, pg, pe, max, p, k, i, d, u, a)), b)

# The two numbers are small
# -------------------------

def copy.le(k: Nat, +lo: Nat, +hi: Nat, +x: Nat, +ws: Ss.Ws(), +t: Nat, +x2: Nat, +l: Bool, +a: Nat, +c: Nat, h: Ts.Rest(lo, hi, x, Ts.Kept{ws, t, x2, l, k, a, c})) -> Li.Le(k, t):
  match k h:
    case 0n _:
      K.le.of_zero(t)
    case 1n+(+p) Tuple{_, Tuple{_, +e}}:
      %e : Li.Le(1n+p, _)
      K.le.add(1n+p, c)

def room.fits(+q: Nat, +t: Nat, +end: Nat, +i: Nat, +te: Li.Le(t, end), +it: Li.Le(i, t), r: Sc.Room(q, end)) -> {Nm.fits(Nms.n29(), i) == True{} : Bool}:
  (+fq, +le) = r
  Nm.fits.le(Nms.n29(), i, Q.times2(13n, q), K.le.trans(i, t, Q.times2(13n, q), it, K.le.trans(t, end, Q.times2(13n, q), te, le)), Dou.fits.times2(13n, Nms.n16(), q, fq))

def small.at(s: Ts.Kept, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +pc: U32, +acc: U32, +lo: Nat, +hi: Nat, +x: Nat, +end: Nat, +p: Ps.Pass, +k: Nat, +v: Mm.Buffers, h: Sc.At(n, Nat.double(top), lo, hi, x, end, p, Bf.Cpu(pc, top, cs, bank, acc), v, s, k)) -> {Nm.fits(Nms.n29(), Ts.Kept.left(s)) == True{} : Bool}:
  match s h:
    case Ts.Kept{+ws, +t, +x2, +l, +kk, +a, +c} Tuple{+q, Tuple{+rm, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+rs, Tuple{_, Tuple{+te, _}}}, _}}}}}}:
      room.fits(q, t, end, kk, te, copy.le(kk, lo, hi, x, ws, t, x2, l, a, c, rs), rm)

def small(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +lo: Nat, +hi: Nat, +x: Nat, +end: Nat, +p: Ps.Pass, +K: Nat, +k: Nat, +i: Nat, +v: Mm.Buffers, h: Mid(n, top, cs, bank, most, pc, acc, gs, pg, max, lo, hi, x, end, p, K, k, i, v)) -> Gc.And(Li.Le(k, K), {Nm.fits(Nms.n29(), i) == True{} : Bool}):
  ((+s, (+ei, (+a, _))), +l) = h
  (l, (%ei : {Nm.fits(Nms.n29(), _) == True{} : Bool}; small.at(s, n, top, cs, bank, pc, acc, lo, hi, x, end, p, k, v, a)))

def turn.at(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +lo: Nat, +hi: Nat, +x: Nat, +end: Nat, +p: Ps.Pass, +m: Ss.Ws(), +K: Nat, +pe: Nat, +k: Nat, +i: Nat, +v: Mm.Buffers, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d: S.Cpu, +fr: Sc.From(vs, Bf.Cpu(pc, top, cs, bank, acc)), +b: N.Bulk(Nat.double(top), vs, v, ws, u), +c: S.Vars.cpu(ws, d), +f: Bsc.Firm(top, cs, bank, lo, hi, x, end), h: Mid(n, top, cs, bank, most, pc, acc, gs, pg, max, lo, hi, x, end, p, K, k, i, v)) ->
  Bf.After(k1 => i1 => v1 => Mid(n, top, cs, bank, most, pc, acc, gs, pg, max, lo, hi, x, end, p, K, k1, i1, v1), n, top, pc, cs, bank, acc, most, pg, Bm.Scan.done(p, At.words(gs, m, pe, max)), k, i, d, u) & Bf.Keeps([Gc.Spot{lo, Nat.sub(hi, lo)}, Gc.Spot{x, Nat.sub(end, x)}], Nat.double(top), Ss.Slot(cs, top, bank), 1n, v, u) & Bf.Sizes(v, u):
  (+a, +l) = h
  turn(n, top, cs, bank, most, pc, acc, gs, pg, max, lo, hi, x, end, p, m, K, pe, k, i, v, d, u, l, Bsc.turn(n, top, cs, bank, most, pc, acc, gs, pg, max, lo, hi, x, end, p, m, k, i, v, vs, ws, u, d, fr, b, c, f, a))

def goes.at(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +lo: Nat, +hi: Nat, +x: Nat, +end: Nat, +p: Ps.Pass, +K: Nat, +k: Nat, +i: Nat, +v: Mm.Buffers, +vs: Sc.Vs(), +fr: Sc.From(vs, Bf.Cpu(pc, top, cs, bank, acc)), +f: Bsc.Firm(top, cs, bank, lo, hi, x, end), h: Mid(n, top, cs, bank, most, pc, acc, gs, pg, max, lo, hi, x, end, p, K, k, i, v)) -> Sc.Went(Nat.double(top), vs, v):
  (+a, _) = h
  Bsc.goes(n, top, cs, bank, most, pc, acc, gs, pg, max, lo, hi, x, end, p, k, i, v, vs, fr, f, a)

def hosts.at(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +lo: Nat, +hi: Nat, +x: Nat, +end: Nat, +p: Ps.Pass, +K: Nat, +k: Nat, +i: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +b: N.Break.puts(v, w, Nat.double(top)), +gr: Sc.Grown(v, w), keep: Sll.Host.keeps(n, top, cs, bank, most, pg, v, w), +f: Bsc.Firm(top, cs, bank, lo, hi, x, end), h: Mid(n, top, cs, bank, most, pc, acc, gs, pg, max, lo, hi, x, end, p, K, k, i, v)) -> Mid(n, top, cs, bank, most, pc, acc, gs, pg, max, lo, hi, x, end, p, K, k, i, w):
  (+a, +l) = h
  (Bsc.hosts(n, top, cs, bank, most, pc, acc, gs, pg, max, lo, hi, x, end, p, k, i, v, w, b, gr, keep, f, a), l)

# Where no cell is half moved
# ---------------------------

def bit.no(b: Bool, h: {Me.Bit(b) == 0 : U32}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, Equal.cong(U32, Bool, x => U32.is_eq(x, 1), 0, 1, Equal.sym(U32, 1, 0, h)))
    case False{}:
      {==}

def num.no(+k: Nat, +f: {Nm.fits(Nms.n29(), k) == True{} : Bool}, +h: {U32.from_nat(k) == 0 : U32}) -> {k == 0n : Nat}:
  Equal.trans(Nat, k, U32.to_nat(U32.from_nat(k)), 0n, Equal.sym(Nat, U32.to_nat(U32.from_nat(k)), k, Su.to.from(k, Nu.small(Nms.n29(), k, {==}, f))), Equal.cong(U32, Nat, x => U32.to_nat(x), U32.from_nat(k), 0, h))

def same.some(+r: Maybe<&2, U32>, +x: U32, +y: U32, +a: {r == Some{x} : Maybe<&2, U32>}, +b: {r == Some{y} : Maybe<&2, U32>}) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Maybe<&2, U32>, Some{x}, r, Some{y}, Equal.sym(Maybe<&2, U32>, r, Some{x}, a), b))

def pass.at(k: Nat, l: Bool, +ws: Ss.Ws(), +t: Nat, +x: Nat, +a: Nat, +c: Nat, ek: {k == 0n : Nat}, el: {l == False{} : Bool}) -> {Ts.Kept.pass(Ts.Kept{ws, t, x, l, k, a, c}) == Pass0(ws, t, x) : Ps.Pass}:
  match k l:
    case 0n False{}:
      {==}
    case 0n True{}:
      K.ff({Ts.Kept.pass(Ts.Kept{ws, t, x, True{}, 0n, a, c}) == Pass0(ws, t, x) : Ps.Pass}, Equal.sym(Bool, True{}, False{}, el))
    case 1n+(+p) +l0:
      K.ff({Ts.Kept.pass(Ts.Kept{ws, t, x, l0, 1n+p, a, c}) == Pass0(ws, t, x) : Ps.Pass}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+p, 0n, ek))

def done.same(p: Ps.Pass, +gs: Ss.Ws(), +m: Ss.Ws(), +ws: Ss.Ws(), +t: Nat, +pe: Nat, +max: Nat) -> {Bm.Scan.done(p, At.words(gs, m, pe, max)) == Bm.Scan.done(p, At.words(Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{t}), ws, pe, max)) : Bm.Entry}:
  match p:
    case Ps.Pass{+m2, +t2, +x2, +l2}:
      Equal.cong(Ss.Ws(), Bm.Entry, g => Bm.Entry{[Nt.Wd.adr{x2}], Nt.State{m2, g, pe, max, Nil{}}}, Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{t2}), Nt.Wds.set(Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{t}), Nt.Reg.top(), Nt.Wd.adr{t2}),
        Equal.sym(Ss.Ws(), Nt.Wds.set(Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{t}), Nt.Reg.top(), Nt.Wd.adr{t2}), Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{t2}), Ao.set.set(gs, Nt.Reg.top(), Nt.Wd.adr{t}, Nt.Wd.adr{t2})))

# the way that is left, in the state of the place
def way.at(+k: Nat, +gs: Ss.Ws(), +ws: Ss.Ws(), +t: Nat, +x: Nat, +end: Nat, +p: Ps.Pass, h: Lf.Scan.way(k, ws, Lf.Lo(gs), Lf.Hi(gs), x, t, end, p)) -> Lf.Scan.way(k, ws, Lf.Lo(Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{t})), Lf.Hi(Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{t})), x, Lf.Tp(Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{t})), end, p):
  +g2 = Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{t})
  %Equal.sym(Nt.Wd, Nt.Mem.get(g2, Nt.Reg.from()), Nt.Mem.get(gs, Nt.Reg.from()), Gm.get.other(gs, Nt.Reg.top(), Nt.Reg.from(), Nt.Wd.adr{t}, {==})) : Lf.Scan.way(k, ws, Bm.Adr(_), Lf.Hi(g2), x, Lf.Tp(g2), end, p)
  %Equal.sym(Nt.Wd, Nt.Mem.get(g2, Nt.Reg.to()), Nt.Mem.get(gs, Nt.Reg.to()), Gm.get.other(gs, Nt.Reg.top(), Nt.Reg.to(), Nt.Wd.adr{t}, {==})) : Lf.Scan.way(k, ws, Lf.Lo(gs), Bm.Adr(_), x, Lf.Tp(g2), end, p)
  %Equal.sym(Nt.Wd, Nt.Mem.get(g2, Nt.Reg.top()), Nt.Wd.adr{t}, Gm.get.same(gs, Nt.Reg.top(), Nt.Wd.adr{t})) : Lf.Scan.way(k, ws, Lf.Lo(gs), Lf.Hi(gs), x, Bm.Adr(_), end, p)
  h

# the same steps with the room end
def ends.room(+k: Nat, +s: Ps.Pass, +lo: Nat, +hi: Nat, +end: Nat, +end2: Nat, +p: Ps.Pass, +l: Li.Le(Bm.Pass.top(p), end2), h: Rw.Ends(k, s, lo, hi, end, p)) -> Rw.Ends(k, s, lo, hi, end2, p):
  (+es, (+z, +f)) = h
  (es, (z, Bk.steps.cap(k, s, lo, hi, end, end2, f, (%Equal.sym(Ps.Pass, Ps.Pass.steps(k, s, lo, hi), p, es) : Li.Le(Bm.Pass.top(_), end2); l))))

def Here(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +s: Ts.Kept, +v: Mm.Buffers) -> Data:
  Bf.State(n, top, [Nt.Wd.adr{Tn.Kept.x(s)}], cs, bank, most, pg, Nt.State{Ts.Kept.words(s), Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{Sst.Up(s)}), pg, max, Nil{}}, v)

# the lane is at the cell x2, which is not before x
def Near(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +p: Ps.Pass, +e: Bm.Entry, +k: Nat, +v: Mm.Buffers) -> Data:
  Hp.Ex(Nat, x2 => Hp.Ex(Ss.Ws(), ws => Hp.Ex(Nat, t => Hp.Ex(Nat, pg2 => Gc.And(Li.Le(x, x2), Gc.And(Li.Le(pg, pg2), Gc.And(Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{t}), pg2, max, [Nt.Wd.adr{x2}], cs, bank, v, most),
    Gc.And(Hp.Ex(Nat, pe => {e == Bm.Scan.done(p, At.words(Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{t}), ws, pe, max)) : Bm.Entry}), Lf.Scan.way(k, ws, Lf.Lo(Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{t})), Lf.Hi(Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{t})), x2, Lf.Tp(Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{t})), Lf.Words(pg), p)))))))))

# the same way with more pages
def way.more(+k: Nat, +m: Ss.Ws(), +lo: Nat, +hi: Nat, +x: Nat, +t: Nat, +pg: Nat, +pg2: Nat, +p: Ps.Pass, +le: Li.Le(pg, pg2), h: Lf.Scan.way(k, m, lo, hi, x, t, Lf.Words(pg), p)) -> Lf.Scan.way(k, m, lo, hi, x, t, Lf.Words(pg2), p):
  (+a, ((+km, +pt), +w)) = h
  +wl = {Bp.le.mul(pg, pg2, Nt.Page.words(), le) : Li.Le(Lf.Words(pg), Lf.Words(pg2))}
  +tl = {K.le.trans(Bm.Pass.top(p), Lf.Words(pg), Lf.Words(pg2), pt, wl) : Li.Le(Bm.Pass.top(p), Lf.Words(pg2))}
  (a, ((K.le.trans(k, Bm.Many(Lf.Words(pg)), Bm.Many(Lf.Words(pg2)), km, Br.many(Lf.Words(pg), Lf.Words(pg2), wl)), tl), ends.room(k, Pass0(m, t, x), lo, hi, Lf.Words(pg), Lf.Words(pg2), p, tl, w)))

def near.head(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +p: Ps.Pass, +e: Bm.Entry, +k: Nat, +v: Mm.Buffers, h: Near(n, top, cs, bank, most, gs, pg, max, x, p, e, k, v)) -> Lf.Head(Nt.Fn.rt{11n}, k, n, top, cs, bank, most, pg, e, v):
  (+x2, (+ws, (+t, (+pg2, (_, (+le, (+st, ((+pe, +ee), +w)))))))) = h
  ([Nt.Wd.adr{x2}], (ws, (Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{t}), (pg2, (max, (le, (st, (x2, (p, (pe, (({==}, ee), way.more(k, ws, Lf.Lo(Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{t})), Lf.Hi(Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{t})), x2, Lf.Tp(Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{t})), pg, pg2, p, le, w))))))))))))

# k and last are 0: the scan is between two rounds
def near.zero(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +end: Nat, +p: Ps.Pass, +K: Nat, +e: Bm.Entry, +k: Nat, +v: Mm.Buffers, +ws: Ss.Ws(), +t: Nat, +x2: Nat, +lk: Li.Le(k, K), +bx: Li.Le(x, x2), +xt: Li.Le(x2, t),
  kp: Kept(m, gs, pg, max, x, Lf.Tp(gs), end, p, K, e), h: Bf.State(n, top, [Nt.Wd.adr{x2}], cs, bank, most, pg, Nt.State{ws, Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{t}), pg, max, Nil{}}, v), +w: Rw.Ends(k, Pass0(ws, t, x2), Lf.Lo(gs), Lf.Hi(gs), end, p)) -> Near(n, top, cs, bank, most, gs, pg, max, x, p, e, k, v):
  ((+lo, (+hx, _)), ((+kk, +ee), (+pt, (+pe, +eq)))) = kp
  (+pg2, (+le, +st)) = h
  +tl = {(%Equal.sym(Nat, Bm.Pass.top(p), end, pt) : Li.Le(_, Lf.Words(pg)); ee) : Li.Le(Bm.Pass.top(p), Lf.Words(pg))}
  (x2, (ws, (t, (pg2, (bx, (le, (st, ((pe, Equal.trans(Bm.Entry, e, Bm.Scan.done(p, At.words(gs, m, pe, max)), Bm.Scan.done(p, At.words(Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{t}), ws, pe, max)), eq, done.same(p, gs, m, ws, t, pe, max))),
    way.at(k, gs, ws, t, x2, Lf.Words(pg), p, ((lo, (K.le.trans(Lf.Hi(gs), x, x2, hx, bx), xt)), ((K.le.trans(k, K, Bm.Many(Lf.Words(pg)), lk, kk), tl), ends.room(k, Pass0(ws, t, x2), Lf.Lo(gs), Lf.Hi(gs), end, Lf.Words(pg), p, tl, w))))))))))))

def near.at(s: Ts.Kept, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +end: Nat, +p: Ps.Pass, +K: Nat, +e: Bm.Entry, +k: Nat, +v: Mm.Buffers, +lk: Li.Le(k, K), +kp: Kept(m, gs, pg, max, x, Lf.Tp(gs), end, p, K, e), no: N.Scan.none(v, Nat.double(top)), +ft: {Nm.fits(Nms.n29(), Ts.Kept.left(s)) == True{} : Bool},
  a: Sc.At(n, Nat.double(top), Lf.Lo(gs), Lf.Hi(gs), x, end, p, Bf.Cpu(pc, top, cs, bank, acc), v, s, k), +st: Here(n, top, cs, bank, most, gs, pg, max, s, v)) -> Near(n, top, cs, bank, most, gs, pg, max, x, p, e, k, v):
  match s no a:
    case Ts.Kept{+ws, +t, +x2, +l, +kk, +a1, +c1} Tuple{+n1, +n2} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+good, Tuple{_, Tuple{_, Tuple{Tuple{+hf, +hm}, _}}}}, Tuple{Tuple{_, Tuple{Tuple{+bx, +xt}, _}}, +w}}}}}}:
      +e1 = num.no(kk, ft, same.some(Me.Read(v, 0, U32.add(Sc.Rel(Nat.double(top)), 97)), U32.from_nat(kk), 0, hm, n2))
      +e2 = bit.no(l, same.some(Me.Read(v, 0, U32.add(Sc.Rel(Nat.double(top)), 96)), Me.Bit(l), 0, hf, n1))
      near.zero(n, top, cs, bank, most, m, gs, pg, max, x, end, p, K, e, k, v, ws, t, x2, lk, bx, xt, kp, st, (%pass.at(kk, l, ws, t, x2, a1, c1, e1, e2) : Rw.Ends(k, _, Lf.Lo(gs), Lf.Hi(gs), end, p); w))

def near(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +end: Nat, +p: Ps.Pass, +K: Nat, +e: Bm.Entry, +k: Nat, +i: Nat, +v: Mm.Buffers, +kp: Kept(m, gs, pg, max, x, Lf.Tp(gs), end, p, K, e), +no: N.Scan.none(v, Nat.double(top)), h: Mid(n, top, cs, bank, most, pc, acc, gs, pg, max, Lf.Lo(gs), Lf.Hi(gs), x, end, p, K, k, i, v)) -> Near(n, top, cs, bank, most, gs, pg, max, x, p, e, k, v):
  ((+s, (_, (+a, +st))), +l) = h
  near.at(s, n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, end, p, K, e, k, v, l, kp, no, small.at(s, n, top, cs, bank, pc, acc, Lf.Lo(gs), Lf.Hi(gs), x, end, p, k, v, a), a, st)

def heads(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +end: Nat, +p: Ps.Pass, +K: Nat, +e: Bm.Entry, +k: Nat, +i: Nat, +v: Mm.Buffers, +kp: Kept(m, gs, pg, max, x, Lf.Tp(gs), end, p, K, e), +no: N.Scan.none(v, Nat.double(top)), h: Mid(n, top, cs, bank, most, pc, acc, gs, pg, max, Lf.Lo(gs), Lf.Hi(gs), x, end, p, K, k, i, v)) -> Lf.Head(Nt.Fn.rt{11n}, k, n, top, cs, bank, most, pg, e, v):
  near.head(n, top, cs, bank, most, gs, pg, max, x, p, e, k, v, near(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, end, p, K, e, k, i, v, kp, no, h))

# The law
# -------

# another way to the end from the same place
def at.ends(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +x: Nat, +end: Nat, +p: Ps.Pass, +pc: U32, +fp: U32, +a1: U32, +a2: U32, +a3: U32, +v: Mm.Buffers, +s: Ts.Kept, +k: Nat, +k2: Nat, +w: Rw.Ends(k2, Ts.Kept.pass(s), lo, hi, end, p), h: Sc.At(n, two, lo, hi, x, end, p, S.Cpu{pc, fp, a1, a2, a3}, v, s, k)) -> Sc.At(n, two, lo, hi, x, end, p, S.Cpu{pc, fp, a1, a2, a3}, v, s, k2):
  (+q, (+rm, (+calm, (+mr, (+gc, (+ri, _)))))) = h
  (q, (rm, (calm, (mr, (gc, (ri, w))))))

def Out(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +us: Ss.Ws(), +e: Bm.Entry, +v: Mm.Buffers, +k: Nat) -> Type:
  Sigma<&1, &1, Bf.Mids(), M => Sigma<&1, &1, Nat, +i => M(k)(i)(v) & Bf.Goes(M, top, Bf.Cpu(pc, top, cs, bank, acc)) & Bf.Turns(M, Nt.Fn.rt{11n}, us, At.words(gs, m, pg, max), n, top, pc, cs, bank, acc, most, pg, e) & Bf.Hosts(M, n, top, cs, bank, most, pg) & Lf.Heads(M, Nt.Fn.rt{11n}, n, top, cs, bank, most, pg, e) & Lf.Small(M, k)>>

def Mid.at(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +p: Ps.Pass, +K: Nat, +k: Nat, +i: Nat, +v: Mm.Buffers) -> Data:
  Mid(n, top, cs, bank, most, pc, acc, gs, pg, max, Lf.Lo(gs), Lf.Hi(gs), x, Te(m, gs, x, pg), p, K, k, i, v)

# between two turns of the cells: the scan started at x, and comes to p
def Ep(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +e: Bm.Entry, +x: Nat, +p: Ps.Pass, +K: Nat, +k: Nat, +i: Nat, +v: Mm.Buffers) -> Data:
  Gc.And(Bsc.Firm(top, cs, bank, Lf.Lo(gs), Lf.Hi(gs), x, Te(m, gs, x, pg)), Gc.And(Kept(m, gs, pg, max, x, Lf.Tp(gs), Te(m, gs, x, pg), p, K, e), Mid.at(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, K, k, i, v)))

def Start(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +us: Ss.Ws(), +e: Bm.Entry, +v: Mm.Buffers, +k: Nat) -> Data:
  Hp.Ex(Nat, x => Hp.Ex(Ps.Pass, p => Gc.And({us == [Nt.Wd.adr{x}] : Ss.Ws()}, Hp.Ex(Nat, i => Ep(n, top, cs, bank, most, pc, acc, m, gs, pg, max, e, x, p, k, k, i, v)))))

def law.all(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +v: Mm.Buffers, +p: Ps.Pass, +k: Nat, +pe: Nat, +e: {Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{Lf.Tp(gs)}) == gs : Ss.Ws()}, +fc: Bsc.Firm(top, cs, bank, Lf.Lo(gs), Lf.Hi(gs), x, Te(m, gs, x, pg)),
  +kp: Kept(m, gs, pg, max, x, Lf.Tp(gs), Te(m, gs, x, pg), p, k, Bm.Scan.done(p, At.words(gs, m, pe, max))), +a: Sc.At(n, Nat.double(top), Lf.Lo(gs), Lf.Hi(gs), x, Te(m, gs, x, pg), p, Bf.Cpu(pc, top, cs, bank, acc), v, Bsc.First(m, Lf.Tp(gs), x), k), +st: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, [Nt.Wd.adr{x}], cs, bank, v, most)) ->
  Start(n, top, cs, bank, most, pc, acc, m, gs, pg, max, [Nt.Wd.adr{x}], Bm.Scan.done(p, At.words(gs, m, pe, max)), v, k):
  (x, (p, ({==}, (0n, (fc, (kp, ((Bsc.First(m, Lf.Tp(gs), x), ({==}, (a, (pg, (K.le.refl(pg), Sll.set.on(n, top, U32.from_nat(Nat.double(top)), m, gs, Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{Lf.Tp(gs)}), pg, max, [Nt.Wd.adr{x}], cs, bank, v, most, e, st)))))), K.le.refl(k))))))))

def law.start(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +v: Mm.Buffers, +p: Ps.Pass, +k: Nat, +pe: Nat, +t1: Li.Le(1n, top), +deep: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +mk: Mt.Marked(v, pc, 2), +sl: Lst.Slice(top, v), +none: N.Scan.none(v, Nat.double(top)), +calm: S.Control.is(v, 0, 0), +st: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, [Nt.Wd.adr{x}], cs, bank, v, most),
  +r: Bsc.Right(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg)), +e2: {Bsc.End(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg)) == p : Ps.Pass}, +kp: Kept(m, gs, pg, max, x, Lf.Tp(gs), Te(m, gs, x, pg), p, k, Bm.Scan.done(p, At.words(gs, m, pe, max))), +w: Rw.Ends(k, Pass0(m, Lf.Tp(gs), x), Lf.Lo(gs), Lf.Hi(gs), Te(m, gs, x, pg), p),
  +ge: Li.Le(128n, Nat.double(Ss.Slot(cs, top, bank))), +lt: Li.Le(2n+Nat.double(Ss.Slot(cs, top, bank)), Sl.Slice.links(Nat.double(top))), +lm: Sst.Lim(Nat.double(top)), h: Gc.And(Sll.Reg(gs, Nt.Reg.from()), Gc.And(Sll.Reg(gs, Nt.Reg.to()), Sll.Reg(gs, Nt.Reg.top())))) ->
  Start(n, top, cs, bank, most, pc, acc, m, gs, pg, max, [Nt.Wd.adr{x}], Bm.Scan.done(p, At.words(gs, m, pe, max)), v, k):
  (+rf, (+rt, (+ra, +rb))) = h
  +a0 = Bsc.start(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, v, mk, none, calm, sl, lt, rf, rt, (ra, rb), r, st)
  +a1 = {(%e2 : Sc.At(n, Nat.double(top), Lf.Lo(gs), Lf.Hi(gs), x, Te(m, gs, x, pg), _, Bf.Cpu(pc, top, cs, bank, acc), v, Bsc.First(m, Lf.Tp(gs), x), Bm.Many(Lf.Words(pg))); a0) : Sc.At(n, Nat.double(top), Lf.Lo(gs), Lf.Hi(gs), x, Te(m, gs, x, pg), p, Bf.Cpu(pc, top, cs, bank, acc), v, Bsc.First(m, Lf.Tp(gs), x), Bm.Many(Lf.Words(pg)))}
  law.all(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, v, p, k, pe, rb, Bsc.firm(top, cs, bank, m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg), t1, deep, ge, lt, lm, r), kp,
    at.ends(n, Nat.double(top), Lf.Lo(gs), Lf.Hi(gs), x, Te(m, gs, x, pg), p, pc, U32.from_nat(Ss.Slot(cs, top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), acc, v, Bsc.First(m, Lf.Tp(gs), x), Bm.Many(Lf.Words(pg)), k, w, a1), st)

def law.mid(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +v: Mm.Buffers, +p: Ps.Pass, +k: Nat, +pe: Nat, +t1: Li.Le(1n, top), +deep: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +mk: Mt.Marked(v, pc, 2), +sl: Lst.Slice(top, v), +none: N.Scan.none(v, Nat.double(top)), +calm: S.Control.is(v, 0, 0), +st: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, [Nt.Wd.adr{x}], cs, bank, v, most),
  +ed: Gc.And(Gc.And(Li.Le(2n, Lf.Lo(gs)), Li.Le(Lf.Lo(gs), Lf.Hi(gs))), Gc.And(Li.Le(Lf.Hi(gs), x), Li.Le(x, Lf.Tp(gs)))), +km: Li.Le(k, Bm.Many(Lf.Words(pg))), +pt: Li.Le(Bm.Pass.top(p), Lf.Words(pg)), +w: Rw.Ends(k, Pass0(m, Lf.Tp(gs), x), Lf.Lo(gs), Lf.Hi(gs), Lf.Words(pg), p),
  h: Gc.And({Bm.Scan.right(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg)) == True{} : Bool}, {Ps.Pass.steps(Bm.Many(Lf.Words(pg)), Pass0(m, Lf.Tp(gs), x), Lf.Lo(gs), Lf.Hi(gs)) == p : Ps.Pass})) ->
  Start(n, top, cs, bank, most, pc, acc, m, gs, pg, max, [Nt.Wd.adr{x}], Bm.Scan.done(p, At.words(gs, m, pe, max)), v, k):
  (+ok, +e2) = h
  +r = {Bsc.right.of(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg), ok) : Bsc.Right(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg))}
  +et = {Equal.cong(Ps.Pass, Nat, q => Bm.Pass.top(q), p, Bsc.End(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg)), Equal.sym(Ps.Pass, Bsc.End(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg)), p, e2)) : {Bm.Pass.top(p) == Te(m, gs, x, pg) : Nat}}
  +ss = Ss.slots(top, cs, bank, t1, deep)
  law.start(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, v, p, k, pe, t1, deep, mk, sl, none, calm, st, r, e2, (ed, ((km, (%et : Li.Le(_, Lf.Words(pg)); pt)), (et, (pe, {==})))), ends.room(k, Pass0(m, Lf.Tp(gs), x), Lf.Lo(gs), Lf.Hi(gs), Lf.Words(pg), Te(m, gs, x, pg), p, (%et : Li.Le(Bm.Pass.top(p), _); K.le.refl(Bm.Pass.top(p))), w),
    Sst.frame.ge(top, Ss.Slot(cs, top, bank), cs, ss), Sst.frame.lt(top, Ss.Slot(cs, top, bank), cs, ss), Sst.lim(top, Ss.Slot(cs, top, bank), cs, v, ss, Bsc.state.room(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, [Nt.Wd.adr{x}], cs, bank, v, most, st)), Bsc.regs.of(m, gs, x, Lf.Words(pg), r))

def law.way(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +v: Mm.Buffers, +p: Ps.Pass, +k: Nat, +pe: Nat, +t1: Li.Le(1n, top), +deep: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +mk: Mt.Marked(v, pc, 2), +sl: Lst.Slice(top, v), +none: N.Scan.none(v, Nat.double(top)), +calm: S.Control.is(v, 0, 0), +st: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, [Nt.Wd.adr{x}], cs, bank, v, most),
  h: Lf.Scan.way(k, m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg), p)) -> Start(n, top, cs, bank, most, pc, acc, m, gs, pg, max, [Nt.Wd.adr{x}], Bm.Scan.done(p, At.words(gs, m, pe, max)), v, k):
  (((+l2, +lh), (+hx, +xt)), ((+km, +pt), (+es, (+z, +f)))) = h
  +te = {K.le.trans(Lf.Tp(gs), Bm.Pass.top(p), Lf.Words(pg), (%es : Li.Le(Lf.Tp(gs), Bm.Pass.top(_)); Bk.steps.top(k, Pass0(m, Lf.Tp(gs), x), Lf.Lo(gs), Lf.Hi(gs), Lf.Words(pg), f)), pt) : Li.Le(Lf.Tp(gs), Lf.Words(pg))}
  law.mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, v, p, k, pe, t1, deep, mk, sl, none, calm, st, ((l2, lh), (hx, xt)), km, pt, (es, (z, f)), Br.right.mid(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), k, Lf.Words(pg), p, l2, lh, hx, xt, te, km, Lf.Words(pg), es, z, f, pt))

def law.of(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +us: Ss.Ws(), +e: Bm.Entry, +v: Mm.Buffers, +k: Nat, +t1: Li.Le(1n, top), +deep: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +mk: Mt.Marked(v, pc, 2), +sl: Lst.Slice(top, v), +none: N.Scan.none(v, Nat.double(top)), +calm: S.Control.is(v, 0, 0), +st: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, us, cs, bank, v, most),
  h: Lf.Scan.left(k, us, At.words(gs, m, pg, max), e)) -> Start(n, top, cs, bank, most, pc, acc, m, gs, pg, max, us, e, v, k):
  (+x, (+p, (+pe, ((+eu, +ee), +w)))) = h
  %Equal.sym(Ss.Ws(), us, [Nt.Wd.adr{x}], eu) : Start(n, top, cs, bank, most, pc, acc, m, gs, pg, max, _, e, v, k)
  %Equal.sym(Bm.Entry, e, Bm.Scan.done(p, At.words(gs, m, pe, max)), ee) : Start(n, top, cs, bank, most, pc, acc, m, gs, pg, max, [Nt.Wd.adr{x}], _, v, k)
  law.way(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, v, p, k, pe, t1, deep, mk, sl, none, calm, (%eu : Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, _, cs, bank, v, most); st), w)

def out.end(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +e: Bm.Entry, +x: Nat, +p: Ps.Pass, +k: Nat, +i: Nat, +v: Mm.Buffers, +fc: Bsc.Firm(top, cs, bank, Lf.Lo(gs), Lf.Hi(gs), x, Te(m, gs, x, pg)), +kp: Kept(m, gs, pg, max, x, Lf.Tp(gs), Te(m, gs, x, pg), p, k, e), +a: Mid.at(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, k, k, i, v), h: Hp.Ex(Nat, pe => {e == Bm.Scan.done(p, At.words(gs, m, pe, max)) : Bm.Entry})) -> Out(n, top, cs, bank, most, pc, acc, m, gs, pg, max, [Nt.Wd.adr{x}], e, v, k):
  (+pe, +ee) = h
  +kp2 = {(%ee : Kept(m, gs, pg, max, x, Lf.Tp(gs), Te(m, gs, x, pg), p, k, _); kp) : Kept(m, gs, pg, max, x, Lf.Tp(gs), Te(m, gs, x, pg), p, k, Bm.Scan.done(p, At.words(gs, m, pe, max)))}
  %Equal.sym(Bm.Entry, e, Bm.Scan.done(p, At.words(gs, m, pe, max)), ee) : Out(n, top, cs, bank, most, pc, acc, m, gs, pg, max, [Nt.Wd.adr{x}], _, v, k)
  (k1 => i1 => v1 => Mid.at(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, k, k1, i1, v1), (i, (a,
    (+k1 => +i => +v1 => +vs => at => +from => goes.at(n, top, cs, bank, most, pc, acc, gs, pg, max, Lf.Lo(gs), Lf.Hi(gs), x, Te(m, gs, x, pg), p, k, k1, i, v1, vs, from, fc, at),
      (+k1 => +i => +v1 => +vs => +ws => +u => +d => at => +from => +b => +c => turn.at(n, top, cs, bank, most, pc, acc, gs, pg, max, Lf.Lo(gs), Lf.Hi(gs), x, Te(m, gs, x, pg), p, m, k, pe, k1, i, v1, vs, ws, u, d, from, b, c, fc, at),
        (+k1 => +i => +v1 => +w => at => +b => +gr => keep => hosts.at(n, top, cs, bank, most, pc, acc, gs, pg, max, Lf.Lo(gs), Lf.Hi(gs), x, Te(m, gs, x, pg), p, k, k1, i, v1, w, b, gr, keep, fc, at),
          (+k1 => +i => +v1 => at => +no => heads(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, Te(m, gs, x, pg), p, k, Bm.Scan.done(p, At.words(gs, m, pe, max)), k1, i, v1, kp2, no, at),
            +k1 => +i => +v1 => at => small(n, top, cs, bank, most, pc, acc, gs, pg, max, Lf.Lo(gs), Lf.Hi(gs), x, Te(m, gs, x, pg), p, k, k1, i, v1, at))))))))

def out.of(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +us: Ss.Ws(), +e: Bm.Entry, +v: Mm.Buffers, +k: Nat, h: Start(n, top, cs, bank, most, pc, acc, m, gs, pg, max, us, e, v, k)) -> Out(n, top, cs, bank, most, pc, acc, m, gs, pg, max, us, e, v, k):
  (+x, (+p, (+eu, (+i, (+fc, (+kp, +a)))))) = h
  (_, (_, (_, +ee))) = kp
  %Equal.sym(Ss.Ws(), us, [Nt.Wd.adr{x}], eu) : Out(n, top, cs, bank, most, pc, acc, m, gs, pg, max, _, e, v, k)
  out.end(n, top, cs, bank, most, pc, acc, m, gs, pg, max, e, x, p, k, i, v, fc, kp, a, ee)

# LAW
def scan() -> Lf.Left.law(Nt.Fn.rt{11n}):
  +n => +top => +cs => +bank => +most => +pc => +acc => +us => +m => +gs => +pg => +max => +e => +v => +k => +t1 => +deep => +mark => +slice => +none => +calm => +state => left =>
    out.of(n, top, cs, bank, most, pc, acc, m, gs, pg, max, us, e, v, k, law.of(n, top, cs, bank, most, pc, acc, m, gs, pg, max, us, e, v, k, t1, deep, mark, slice, none, calm, state, left))
