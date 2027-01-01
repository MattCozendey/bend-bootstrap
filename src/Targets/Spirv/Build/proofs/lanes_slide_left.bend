# The mark of Rt.slide, from any place on the way
# ===============================================
#
# LAW slide: Left.law of ./lanes_bulk_left.bend for Rt.slide. LEMMA enter: a call that passes the test of the mark is at the first such place.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gu
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Gm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Code/impl.bend as Cd
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/puts.bend as Pu
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/scan_state.bend as Ss
import ../../Link/proofs/slide_means.bend as Sm
import ../../Link/proofs/slide_word.bend as Sw
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/turn_spec.bend as Ts
import ./lanes_scans.bend as Sc
import ./lanes_scan_fit.bend as Sf
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ../../../../Compiler/Runtime/proofs/lane_slide.bend as Lsl
import ../../../../Compiler/Runtime/proofs/gc_slide.bend as Gsl
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Machine/proofs/marked_turn.bend as Mt
import ../../Machine/proofs/host/low.bend as Lo
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/grow.bend as Gw
import ../../Link/proofs/slide_spec.bend as Sls
import ../../Link/proofs/slide_code.bend as Slc
import ../../Link/proofs/turn.bend as Tt
import ../../Link/proofs/turn_mem.bend as Tm
import ./lanes_scan_state.bend as Sst
import ./lanes_slides.bend as Sd
import ./lanes_slide_fit.bend as Sdf
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Compiler/Runtime/proofs/bulk_mark.bend as Bm
import ../../../../Compiler/Runtime/proofs/gc_steps.bend as Gst
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Link/proofs/lane_start.bend as Lst
import ../../Link/proofs/scan_spec.bend as Sp
import ../../Link/proofs/turn_next.bend as Tn
import ../../Machine/proofs/stores.bend as Sto
import ../../../shared/roles/proofs/read_bytes.bend as Rb
import ./lanes_steps.bend as T
import ./lanes_jumps.bend as J
import ./lanes_watch.bend as Wa
import ./lanes_bulk_fn.bend as Bf
import ./lanes_slide_state.bend as Ssl
import ./lanes_slide_law.bend as Sll
import ./lanes_bulk_left.bend as Lf
import ./lanes_scan_left.bend as Scl
import ../../../../Compiler/Runtime/proofs/bulk_pages.bend as Bp

# the words of Rt.slide
def Two(+i: Nat, +j: Nat) -> Ss.Ws():
  [Nt.Wd.adr{i}, Nt.Wd.adr{j}]

def Long(+gs: Ss.Ws(), +i: Nat) -> Nat:
  Nat.sub(Lf.Tp(gs), i)

# the end of k words from i to j
def En(+k: Nat, +gs: Ss.Ws(), +m: Ss.Ws(), +pe: Nat, +max: Nat, +i: Nat, +j: Nat) -> Bm.Entry:
  Bm.Entry{Two(Nat.add(k, i), Nat.add(k, j)), Nt.State{Bm.Down(k, Nat.sub(i, j), Lf.Hi(gs), Lf.Tp(gs), m, i, j), gs, pe, max, Nil{}}}

# The start of a call
# -------------------

def enter.pick(+m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +e: Bm.Entry, +ee: {En(Long(gs, i), gs, m, pg, max, i, j) == e : Bm.Entry}, h: Sll.Heap(gs, m, i, j, pg)) -> Lf.Slide.left(Long(gs, i), Two(i, j), Scl.At.words(gs, m, pg, max), e):
  (+ji, ((+it, +te), (+to, +as))) = h
  (i, (j, (pg, (({==}, Equal.sym(Bm.Entry, En(Long(gs, i), gs, m, pg, max, i, j), e, ee)), ((ji, (Gst.gap(i, Lf.Tp(gs), it), te)), (to, as))))))

def enter.right(+m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +e: Bm.Entry, h: Gc.And({Bm.Slide.right(m, i, j, Lf.Hi(gs), Lf.Tp(gs), Lf.Words(pg)) == True{} : Bool}, {En(Long(gs, i), gs, m, pg, max, i, j) == e : Bm.Entry})) -> Lf.Slide.left(Long(gs, i), Two(i, j), Scl.At.words(gs, m, pg, max), e):
  (+ok, +ee) = h
  enter.pick(m, gs, pg, max, i, j, e, ee, Sll.right.of(m, i, j, Lf.Hi(gs), Lf.Tp(gs), Lf.Words(pg), ok))

def enter.of(+us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +e: Bm.Entry, h: Sll.Shape(us, Scl.At.words(gs, m, pg, max), e)) -> Hp.Ex(Nat, k => Lf.Slide.left(k, us, Scl.At.words(gs, m, pg, max), e)):
  (+i, (+j, (+eu, +ea))) = h
  %Equal.sym(Ss.Ws(), us, Two(i, j), eu) : Hp.Ex(Nat, k => Lf.Slide.left(k, _, Scl.At.words(gs, m, pg, max), e))
  (Long(gs, i), enter.right(m, gs, pg, max, i, j, e, Sll.pick.some(Bm.Slide.right(m, i, j, Lf.Hi(gs), Lf.Tp(gs), Lf.Words(pg)), En(Long(gs, i), gs, m, pg, max, i, j), e, ea)))

# LEMMA
def enter(+us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +e: Bm.Entry, h: {Bm.Slide.entry(us, Scl.At.words(gs, m, pg, max)) == Some{e} : Maybe<&2, Bm.Entry>}) -> Hp.Ex(Nat, k => Lf.Slide.left(k, us, Scl.At.words(gs, m, pg, max), e)):
  enter.of(us, m, gs, pg, max, e, Sll.shape(us, Scl.At.words(gs, m, pg, max), e, h))

# What holds between two turns
# ----------------------------

def Mid(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +K: Nat, +k: Nat, +z: Nat, +v: Mm.Buffers) -> Data:
  Gc.And(Sll.Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, k, z, v), Li.Le(k, K))

def small(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +K: Nat, +k: Nat, +z: Nat, +v: Mm.Buffers, h: Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k, z, v)) -> Gc.And(Li.Le(k, K), {Nm.fits(Nms.n29(), z) == True{} : Bool}):
  ((+ez, _), +l) = h
  (l, (%Equal.sym(Nat, z, 0n, ez) : {Nm.fits(Nms.n29(), _) == True{} : Bool}; {==}))

# Each place is such a one
# ------------------------

# the end seen from the row
def end.same(+gs: Ss.Ws(), +m: Ss.Ws(), +ws: Ss.Ws(), +pe: Nat, +max: Nat, +k: Nat, +i: Nat, +j: Nat, +c: Nat, +i2: Nat, +j2: Nat, +a: {Nat.add(k, i) == Nat.add(c, i2) : Nat}, +b: {Nat.add(k, j) == Nat.add(c, j2) : Nat}, +d: {Bm.Down(k, Nat.sub(i, j), Lf.Hi(gs), Lf.Tp(gs), m, i, j) == Bm.Down(c, Nat.sub(i2, j2), Lf.Hi(gs), Lf.Tp(gs), ws, i2, j2) : Ss.Ws()}) -> {En(k, gs, m, pe, max, i, j) == En(c, gs, ws, pe, max, i2, j2) : Bm.Entry}:
  %a : {En(k, gs, m, pe, max, i, j) == Bm.Entry{Two(_, Nat.add(c, j2)), Nt.State{Bm.Down(c, Nat.sub(i2, j2), Lf.Hi(gs), Lf.Tp(gs), ws, i2, j2), gs, pe, max, Nil{}}} : Bm.Entry}
  %b : {En(k, gs, m, pe, max, i, j) == Bm.Entry{Two(Nat.add(k, i), _), Nt.State{Bm.Down(c, Nat.sub(i2, j2), Lf.Hi(gs), Lf.Tp(gs), ws, i2, j2), gs, pe, max, Nil{}}} : Bm.Entry}
  %d : {En(k, gs, m, pe, max, i, j) == Bm.Entry{Two(Nat.add(k, i), Nat.add(k, j)), Nt.State{_, gs, pe, max, Nil{}}} : Bm.Entry}
  {==}

def to.one(+gs: Ss.Ws(), +m: Ss.Ws(), +i: Nat, +j: Nat, +pg: Nat, h: Sll.Heap(gs, m, i, j, pg)) -> Li.Le(1n, Lf.Hi(gs)):
  (_, (_, ((+a, _), _))) = h
  a

# the lane is at the place j2, which is not before j
def Near(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +j: Nat, +e: Bm.Entry, +k: Nat, +v: Mm.Buffers) -> Data:
  Hp.Ex(Nat, i2 => Hp.Ex(Nat, j2 => Hp.Ex(Ss.Ws(), ws => Hp.Ex(Nat, pg2 => Gc.And(Gc.And(Li.Le(j, j2), Li.Le(j2, Lf.Tp(gs))), Gc.And(Li.Le(pg, pg2), Gc.And(Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs, pg2, max, Two(i2, j2), cs, bank, v, most), Lf.Slide.left(k, Two(i2, j2), Scl.At.words(gs, ws, pg, max), e))))))))

# the same with more pages
def left.more(+k: Nat, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +pg2: Nat, +max: Nat, +e: Bm.Entry, +le: Li.Le(pg, pg2), h: Lf.Slide.left(k, us, Scl.At.words(gs, m, pg, max), e)) -> Lf.Slide.left(k, us, Scl.At.words(gs, m, pg2, max), e):
  (+i, (+j, (+pe, (+q, ((+ji, (+sum, +te)), +r))))) = h
  (i, (j, (pe, (q, ((ji, (sum, K.le.trans(Lf.Tp(gs), Lf.Words(pg), Lf.Words(pg2), te, Bp.le.mul(pg, pg2, Nt.Page.words(), le)))), r)))))

def near.head(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +j: Nat, +e: Bm.Entry, +k: Nat, +v: Mm.Buffers, h: Near(n, top, cs, bank, most, gs, pg, max, j, e, k, v)) -> Lf.Head(Nt.Fn.rt{12n}, k, n, top, cs, bank, most, pg, e, v):
  (+i2, (+j2, (+ws, (+pg2, (_, (+le, (+st, +w))))))) = h
  (Two(i2, j2), (ws, (gs, (pg2, (max, (le, (st, left.more(k, Two(i2, j2), ws, gs, pg, pg2, max, e, le, w))))))))

def near.row(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +pe: Nat, +c: Nat, +i2: Nat, +j2: Nat, +ws: Ss.Ws(), +v: Mm.Buffers, +hp: Sll.Heap(gs, m, i, j, pg), o: Sd.Ord(Sll.Gl(gs, m, i, j), Sd.Row{c, i2, j2, ws}), h: Bf.State(n, top, Two(i2, j2), cs, bank, most, pg, Nt.State{ws, gs, pg, max, Nil{}}, v)) -> Near(n, top, cs, bank, most, gs, pg, max, j, En(Long(gs, i), gs, m, pe, max, i, j), c, v):
  ((+ot, +ol), ((+lj, +ji), ((+ox, (+xt, +tt)), (+as, +od)))) = o
  (+pg2, (+le, +st)) = h
  +te = {Sll.heap.end(gs, m, i, j, pg, hp) : Li.Le(Lf.Tp(gs), Lf.Words(pg))}
  +j2n = {K.le.trans(2n, j, j2, K.p2.fst(Li.Le(2n, j), Li.Le(j, i), Sll.heap.two(gs, m, i, j, pg, hp)), lj) : Li.Le(2n, j2)}
  (i2, (j2, (ws, (pg2, ((lj, K.le.trans(j2, i2, Lf.Tp(gs), ji, (%ot : Li.Le(i2, _); K.le.right(c, i2)))), (le, (st, (i2, (j2, (pe, (({==},
    end.same(gs, m, ws, pe, max, Long(gs, i), i, j, c, i2, j2, Equal.trans(Nat, Nat.add(Long(gs, i), i), Lf.Tp(gs), Nat.add(c, i2), Gst.gap(i, Lf.Tp(gs), Sll.heap.top(gs, m, i, j, pg, hp)), Equal.sym(Nat, Nat.add(c, i2), Lf.Tp(gs), ot)), Equal.sym(Nat, Nat.add(c, j2), Nat.add(Long(gs, i), j), ol),
      Equal.trans(Ss.Ws(), Bm.Down(Long(gs, i), Nat.sub(i, j), Lf.Hi(gs), Lf.Tp(gs), m, i, j), Sls.Down(Long(gs, i), Nat.sub(i, j), Lf.Hi(gs), Lf.Tp(gs), m, i, j), Bm.Down(c, Nat.sub(i2, j2), Lf.Hi(gs), Lf.Tp(gs), ws, i2, j2), Sll.down.same(Long(gs, i), Nat.sub(i, j), Lf.Hi(gs), Lf.Tp(gs), m, i, j),
        Equal.sym(Ss.Ws(), Bm.Down(c, Nat.sub(i2, j2), Lf.Hi(gs), Lf.Tp(gs), ws, i2, j2), Sls.Down(Long(gs, i), Nat.sub(i, j), Lf.Hi(gs), Lf.Tp(gs), m, i, j), Equal.trans(Ss.Ws(), Bm.Down(c, Nat.sub(i2, j2), Lf.Hi(gs), Lf.Tp(gs), ws, i2, j2), Sls.Down(c, Nat.sub(i2, j2), Lf.Hi(gs), Lf.Tp(gs), ws, i2, j2), Sls.Down(Long(gs, i), Nat.sub(i, j), Lf.Hi(gs), Lf.Tp(gs), m, i, j), Sll.down.same(c, Nat.sub(i2, j2), Lf.Hi(gs), Lf.Tp(gs), ws, i2, j2),
          (%Equal.sym(Nat, Nat.sub(i2, j2), Nat.sub(i, j), ox) : {Sls.Down(c, _, Lf.Hi(gs), Lf.Tp(gs), ws, i2, j2) == Sls.Down(Long(gs, i), Nat.sub(i, j), Lf.Hi(gs), Lf.Tp(gs), m, i, j) : Ss.Ws()}; od)))))),
    (((j2n, ji), (ot, te)), ((to.one(gs, m, i, j, pg, hp), ((%Equal.sym(Nat, Nat.sub(i2, j2), Nat.sub(i, j), ox) : Li.Le(_, Lf.Hi(gs)); xt), tt)), as)))))))))))))

def near.at(s: Sd.Row, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +pe: Nat, +v: Mm.Buffers, +hp: Sll.Heap(gs, m, i, j, pg), a: Sd.At(n, Sll.Gl(gs, m, i, j), Bf.Cpu(pc, top, cs, bank, acc), v, s), +st: Bf.State(n, top, Two(Sd.Row.i(s), Sd.Row.j(s)), cs, bank, most, pg, Nt.State{Sd.Row.ws(s), gs, pg, max, Nil{}}, v)) -> Near(n, top, cs, bank, most, gs, pg, max, j, En(Long(gs, i), gs, m, pe, max, i, j), Sd.Row.c(s), v):
  match s a:
    case Sd.Row{+c, +i2, +j2, +ws} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +o}}}}}}:
      near.row(n, top, cs, bank, most, m, gs, pg, max, i, j, pe, c, i2, j2, ws, v, hp, o, st)

def near(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +pe: Nat, +K: Nat, +k: Nat, +z: Nat, +v: Mm.Buffers, +hp: Sll.Heap(gs, m, i, j, pg), h: Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k, z, v)) -> Near(n, top, cs, bank, most, gs, pg, max, j, En(Long(gs, i), gs, m, pe, max, i, j), k, v):
  ((_, (_, (+s, (+ek, (+a, +st))))), _) = h
  %ek : Near(n, top, cs, bank, most, gs, pg, max, j, En(Long(gs, i), gs, m, pe, max, i, j), _, v)
  near.at(s, n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, pe, v, hp, a, st)

def heads(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +pe: Nat, +K: Nat, +k: Nat, +z: Nat, +v: Mm.Buffers, +hp: Sll.Heap(gs, m, i, j, pg), h: Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k, z, v)) -> Lf.Head(Nt.Fn.rt{12n}, k, n, top, cs, bank, most, pg, En(Long(gs, i), gs, m, pe, max, i, j), v):
  near.head(n, top, cs, bank, most, gs, pg, max, j, En(Long(gs, i), gs, m, pe, max, i, j), k, v, near(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, pe, K, k, z, v, hp, h))

def goes(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +fc: Sll.Facts(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j), +K: Nat, +k: Nat, +z: Nat, +v: Mm.Buffers, +vs: Sc.Vs(), +fr: Sc.From(vs, Bf.Cpu(pc, top, cs, bank, acc)), h: Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k, z, v)) -> Sc.Went(Nat.double(top), vs, v):
  (+a, _) = h
  Sll.goes(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, fc, k, z, v, vs, fr, a)

def hosts(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +fc: Sll.Facts(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j), +K: Nat, +k: Nat, +z: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +b: N.Break.puts(v, w, Nat.double(top)), +gr: Sc.Grown(v, w), keep: Sll.Host.keeps(n, top, cs, bank, most, pg, v, w), h: Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k, z, v)) -> Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k, z, w):
  (+a, +l) = h
  (Sll.hosts(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, fc, k, z, v, w, b, gr, keep, a), l)

def Got(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +pe: Nat, +K: Nat, +k: Nat, +z: Nat, +v: Mm.Buffers, +d: S.Cpu, +u: Mm.Buffers) -> Type:
  Bf.After(k1 => z1 => v1 => Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k1, z1, v1), n, top, pc, cs, bank, acc, most, pg, En(Long(gs, i), gs, m, pe, max, i, j), k, z, d, u) & Bf.Keeps(Bm.Fn.writes(Nt.Fn.rt{12n}, Two(i, j), Scl.At.words(gs, m, pg, max)), Nat.double(top), Ss.Slot(cs, top, bank), 2n, v, u) & Bf.Sizes(v, u)

def turn.more(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +pe: Nat, +K: Nat, +k: Nat, +z: Nat, +v: Mm.Buffers, +d: S.Cpu, +u: Mm.Buffers, +l: Li.Le(k, K), h: Sll.Got(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, k, z, v, d, u)) -> Got(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, pe, K, k, z, v, d, u):
  (+a, b) = h
  (Scl.after.more(k1 => z1 => v1 => Sll.Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, k1, z1, v1), K, n, top, pc, cs, bank, acc, most, pg, En(Long(gs, i), gs, m, pe, max, i, j), k, z, d, u, l, a), b)

def turn(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +pe: Nat, +K: Nat, +k: Nat, +z: Nat, +v: Mm.Buffers, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d: S.Cpu, +fr: Sc.From(vs, Bf.Cpu(pc, top, cs, bank, acc)), +b: N.Bulk(Nat.double(top), vs, v, ws, u), +c: S.Vars.cpu(ws, d), +fc: Sll.Facts(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j), h: Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k, z, v)) -> Got(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, pe, K, k, z, v, d, u):
  (+a, +l) = h
  turn.more(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, pe, K, k, z, v, d, u, l, Sll.turn(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, k, z, v, vs, ws, u, d, fr, b, c, fc, a))

# The law
# -------

def Out(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +us: Ss.Ws(), +e: Bm.Entry, +v: Mm.Buffers, +k: Nat) -> Type:
  Sigma<&1, &1, Bf.Mids(), M => Sigma<&1, &1, Nat, +i => M(k)(i)(v) & Bf.Goes(M, top, Bf.Cpu(pc, top, cs, bank, acc)) & Bf.Turns(M, Nt.Fn.rt{12n}, us, Scl.At.words(gs, m, pg, max), n, top, pc, cs, bank, acc, most, pg, e) & Bf.Hosts(M, n, top, cs, bank, most, pg) & Lf.Heads(M, Nt.Fn.rt{12n}, n, top, cs, bank, most, pg, e) & Lf.Small(M, k)>>

# between two turns of the cells: the slide started at i and j
def Ep(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +e: Bm.Entry, +i: Nat, +j: Nat, +K: Nat, +k: Nat, +z: Nat, +v: Mm.Buffers) -> Data:
  Gc.And(Sll.Heap(gs, m, i, j, pg), Gc.And(Sll.Facts(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j), Gc.And(Hp.Ex(Nat, pe => {e == En(Long(gs, i), gs, m, pe, max, i, j) : Bm.Entry}), Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k, z, v))))

def Start(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +us: Ss.Ws(), +e: Bm.Entry, +v: Mm.Buffers, +k: Nat) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Nat, j => Gc.And({us == Two(i, j) : Ss.Ws()}, Hp.Ex(Nat, z => Ep(n, top, cs, bank, most, pc, acc, m, gs, pg, max, e, i, j, k, k, z, v)))))

def law.facts(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +pe: Nat, +v: Mm.Buffers, +hp: Sll.Heap(gs, m, i, j, pg), +fc: Sll.Facts(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j), +a: Sd.At(n, Sll.Gl(gs, m, i, j), Bf.Cpu(pc, top, cs, bank, acc), v, Sd.Row{Long(gs, i), i, j, m}), +no: N.Scan.none(v, Nat.double(top)), +st: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, Two(i, j), cs, bank, v, most)) -> Start(n, top, cs, bank, most, pc, acc, m, gs, pg, max, Two(i, j), En(Long(gs, i), gs, m, pe, max, i, j), v, Long(gs, i)):
  (i, (j, ({==}, (0n, (hp, (fc, ((pe, {==}), (({==}, (no, (Sd.Row{Long(gs, i), i, j, m}, ({==}, (a, (pg, (K.le.refl(pg), st))))))), K.le.refl(Long(gs, i))))))))))

def law.heap(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +pe: Nat, +v: Mm.Buffers, +t1: Li.Le(1n, top), +deep: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +mk: Mt.Marked(v, pc, 1), +no: N.Scan.none(v, Nat.double(top)), +calm: S.Control.is(v, 0, 0), +st: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, Two(i, j), cs, bank, v, most), +hp: Sll.Heap(gs, m, i, j, pg)) -> Start(n, top, cs, bank, most, pc, acc, m, gs, pg, max, Two(i, j), En(Long(gs, i), gs, m, pe, max, i, j), v, Long(gs, i)):
  +rs = Sll.heap.regs(gs, m, i, j, pg, hp)
  law.facts(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, pe, v, hp, ((t1, deep), (hp, K.p2.snd({List.get(&2, Nt.Wd, gs, Nt.Reg.top()) == Some{Nt.Wd.adr{Lf.Tp(gs)}} : Maybe<&2, Nt.Wd>}, {Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{Lf.Tp(gs)}) == gs : Ss.Ws()}, K.p2.snd(Sll.Reg(gs, Nt.Reg.to()), Sll.Reg(gs, Nt.Reg.top()), rs)))), Sll.start(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, v, hp, mk, calm, rs, st), no, st)

def long.of(+k: Nat, +i: Nat, +t: Nat, +sum: {Nat.add(k, i) == t : Nat}) -> {Nat.sub(t, i) == k : Nat}:
  Li.cancel(i, Nat.sub(t, i), k, Equal.trans(Nat, Nat.add(Nat.sub(t, i), i), t, Nat.add(k, i), Gst.gap(i, t, (%sum : Li.Le(i, _); K.le.right(k, i))), Equal.sym(Nat, Nat.add(k, i), t, sum)))

def law.way(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +pe: Nat, +v: Mm.Buffers, +k: Nat, +t1: Li.Le(1n, top), +deep: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +mk: Mt.Marked(v, pc, 1), +no: N.Scan.none(v, Nat.double(top)), +calm: S.Control.is(v, 0, 0), +st: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, Two(i, j), cs, bank, v, most), h: Lf.Slide.way(k, m, i, j, Lf.Hi(gs), Lf.Tp(gs), Lf.Words(pg))) -> Start(n, top, cs, bank, most, pc, acc, m, gs, pg, max, Two(i, j), En(k, gs, m, pe, max, i, j), v, k):
  ((+ji, (+sum, +te)), (+to, +as)) = h
  +ek = long.of(k, i, Lf.Tp(gs), sum)
  +it = {(%sum : Li.Le(i, _); K.le.right(k, i)) : Li.Le(i, Lf.Tp(gs))}
  %ek : Start(n, top, cs, bank, most, pc, acc, m, gs, pg, max, Two(i, j), En(_, gs, m, pe, max, i, j), v, _)
  law.heap(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, pe, v, t1, deep, mk, no, calm, st, (ji, ((it, te), (to, (%Equal.sym(Nat, Long(gs, i), k, ek) : Sls.Asks(_, m, i); as)))))

def law.of(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +us: Ss.Ws(), +e: Bm.Entry, +v: Mm.Buffers, +k: Nat, +t1: Li.Le(1n, top), +deep: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +mk: Mt.Marked(v, pc, 1), +none: N.Scan.none(v, Nat.double(top)), +calm: S.Control.is(v, 0, 0), +st: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, us, cs, bank, v, most), h: Lf.Slide.left(k, us, Scl.At.words(gs, m, pg, max), e)) -> Start(n, top, cs, bank, most, pc, acc, m, gs, pg, max, us, e, v, k):
  (+i, (+j, (+pe, ((+eu, +ee), +w)))) = h
  %Equal.sym(Ss.Ws(), us, Two(i, j), eu) : Start(n, top, cs, bank, most, pc, acc, m, gs, pg, max, _, e, v, k)
  %Equal.sym(Bm.Entry, e, En(k, gs, m, pe, max, i, j), ee) : Start(n, top, cs, bank, most, pc, acc, m, gs, pg, max, Two(i, j), _, v, k)
  law.way(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, pe, v, k, t1, deep, mk, none, calm, (%eu : Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, _, cs, bank, v, most); st), w)

def out.end(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +e: Bm.Entry, +i: Nat, +j: Nat, +K: Nat, +z0: Nat, +v: Mm.Buffers, +hp: Sll.Heap(gs, m, i, j, pg), +fc: Sll.Facts(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j), +a: Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, K, z0, v), h: Hp.Ex(Nat, pe => {e == En(Long(gs, i), gs, m, pe, max, i, j) : Bm.Entry})) -> Out(n, top, cs, bank, most, pc, acc, m, gs, pg, max, Two(i, j), e, v, K):
  (+pe, +ee) = h
  %Equal.sym(Bm.Entry, e, En(Long(gs, i), gs, m, pe, max, i, j), ee) : Out(n, top, cs, bank, most, pc, acc, m, gs, pg, max, Two(i, j), _, v, K)
  (k1 => z1 => v1 => Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k1, z1, v1), (z0, (a,
    (+k => +z => +v1 => +vs => at => +from => goes(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, fc, K, k, z, v1, vs, from, at),
      (+k => +z => +v1 => +vs => +ws => +u => +d => at => +from => +b => +c => turn(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, pe, K, k, z, v1, vs, ws, u, d, from, b, c, fc, at),
        (+k => +z => +v1 => +w => at => +b => +gr => keep => hosts(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, fc, K, k, z, v1, w, b, gr, keep, at),
          (+k => +z => +v1 => at => no1 => heads(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, pe, K, k, z, v1, hp, at),
            +k => +z => +v1 => at => small(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k, z, v1, at))))))))

def out.of(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +us: Ss.Ws(), +e: Bm.Entry, +v: Mm.Buffers, +k: Nat, h: Start(n, top, cs, bank, most, pc, acc, m, gs, pg, max, us, e, v, k)) -> Out(n, top, cs, bank, most, pc, acc, m, gs, pg, max, us, e, v, k):
  (+i, (+j, (+eu, (+z, (+hp, (+fc, (+ee, +a))))))) = h
  %Equal.sym(Ss.Ws(), us, Two(i, j), eu) : Out(n, top, cs, bank, most, pc, acc, m, gs, pg, max, _, e, v, k)
  out.end(n, top, cs, bank, most, pc, acc, m, gs, pg, max, e, i, j, k, z, v, hp, fc, a, ee)

# LAW
def slide() -> Lf.Left.law(Nt.Fn.rt{12n}):
  +n => +top => +cs => +bank => +most => +pc => +acc => +us => +m => +gs => +pg => +max => +e => +v => +k => +t1 => +deep => +mark => slice => +none => +calm => +state => left =>
    out.of(n, top, cs, bank, most, pc, acc, m, gs, pg, max, us, e, v, k, law.of(n, top, cs, bank, most, pc, acc, m, gs, pg, max, us, e, v, k, t1, deep, mark, none, calm, state, left))
