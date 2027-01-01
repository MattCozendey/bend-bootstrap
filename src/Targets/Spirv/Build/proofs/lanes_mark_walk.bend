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

# A call of Rt.scan or Rt.slide with a mark, as one thing
# =======================================================
#
# The places of ./lanes_scan_left.bend and ./lanes_slide_left.bend between two turns of the cells, for both functions in one text. Way: the lane is between two turns. Place: no cell is half moved, and the plain code can go on. The pages are
# those of the model (Pg): no turn changes the word that counts them.

# where a run of turns of the cells started
type Par is Data:
  Scan{x: Nat, p: Ps.Pass}
  Slide{i: Nat, j: Nat}

def Num(b: Bool) -> Nat:
  Bool.pick(Nat, b, 11n, 12n)

def Fun(b: Bool) -> Nt.Fn:
  Nt.Fn.rt{Num(b)}

# b: it is a scan
def Par.is(b: Bool, q: Par) -> Data:
  match b q:
    case True{} Scan{_, _}:
      Unit
    case False{} Slide{_, _}:
      Unit
    case _ _:
      Empty

def Par.us(q: Par) -> Ss.Ws():
  match q:
    case Scan{x, _}:
      [Nt.Wd.adr{x}]
    case Slide{i, j}:
      Sld.Two(i, j)

# the pages
# ---------

def Pg(+n: Lr.Nums, +pg: Nat, +v: Mm.Buffers) -> Data:
  W.Holds(v, 0, Ls.At(Nms.n16()), Ls.Shown(Lr.Nums.has_host(n), pg), 0)

def counts.of(+w: Bool, +v: Mm.Buffers, +p: Nat, h: Ls.Counts(w, v, 1, Nms.n16(), p)) -> W.Holds(v, 0, Ls.At(Nms.n16()), Ls.Shown(w, p), 0):
  (_, (_, (_, (_, (a, _))))) = h
  a

def pg.of(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +us: Ss.Ws(), +v: Mm.Buffers, h: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, us, cs, bank, v, most)) -> Pg(n, pg, v):
  ((_, (_, ((_, (_, (c, _))), _))), _) = h
  counts.of(Lr.Nums.has_host(n), v, pg, c)

def counts.down(+w: Bool, +v: Mm.Buffers, +p: Nat, +p2: Nat, +le: Li.Le(p, p2), +k: W.Holds(v, 0, Ls.At(Nms.n16()), Ls.Shown(w, p), 0), h: Ls.Counts(w, v, 1, Nms.n16(), p2)) -> Ls.Counts(w, v, 1, Nms.n16(), p):
  (+q, (+a, (+b, (+c, (_, +d))))) = h
  (q, (K.le.trans(p, p2, q, le, a), (b, (c, (k, d)))))

# LEMMA
def pg.down(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +pg2: Nat, +max: Nat, +us: Ss.Ws(), +v: Mm.Buffers, +le: Li.Le(pg, pg2), +one: Li.Le(1n, pg), +k: Pg(n, pg, v), h: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg2, max, us, cs, bank, v, most)) -> Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, us, cs, bank, v, most):
  ((+a1, (+a2, ((+b1, (+b2, (+c, +b4))), +a4))), (+r5, (+fz, (+s1, (+s2, (_, +g8)))))) = h
  ((a1, (a2, ((b1, (b2, (counts.down(Lr.Nums.has_host(n), v, pg, pg2, le, k, c), b4))), a4))), (r5, (fz, (s1, (s2, (one, g8))))))

# The two functions
# -----------------

def May(+nr: Ck.Rule, +b: Bool, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat) -> Data:
  Mr.May(nr, Num(b), us, m, gs, pg, max)

# the words are us, the state is m and gs, and k rounds are left
def Place(+nr: Ck.Rule, +b: Bool, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pg: Nat, +max: Nat, +e: Bm.Entry, +k: Nat, +v: Mm.Buffers) -> Data:
  Hp.Ex(Ss.Ws(), us => Hp.Ex(Ss.Ws(), m => Hp.Ex(Ss.Ws(), gs => Gc.And(Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, us, cs, bank, v, most), Gc.And(Lf.Left(Fun(b), k, us, Mr.St(m, gs, pg, max, Nil{}), e), May(nr, b, us, m, gs, pg, max))))))

# between two turns of the cells. They started at q, in the state m and gs, with K rounds to go
def Ep(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +e: Bm.Entry, +q: Par, +K: Nat, +k: Nat, +z: Nat, +v: Mm.Buffers) -> Data:
  match q:
    case Scan{+x, +p}:
      Scl.Ep(n, top, cs, bank, most, pc, acc, m, gs, pg, max, e, x, p, K, k, z, v)
    case Slide{+i, +j}:
      Sld.Ep(n, top, cs, bank, most, pc, acc, m, gs, pg, max, e, i, j, K, k, z, v)

def Way(+nr: Ck.Rule, +b: Bool, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +pg: Nat, +max: Nat, +e: Bm.Entry, +k: Nat, +z: Nat, +v: Mm.Buffers) -> Data:
  Hp.Ex(Ss.Ws(), m => Hp.Ex(Ss.Ws(), gs => Hp.Ex(Par, q => Hp.Ex(Nat, K => Gc.And(Gc.And(Par.is(b, q), May(nr, b, Par.us(q), m, gs, pg, max)), Gc.And(Ep(n, top, cs, bank, most, pc, acc, m, gs, pg, max, e, q, K, k, z, v), Gc.And(Li.Le(1n, pg), Pg(n, pg, v))))))))

# From a place on
# ---------------

def start.scan(+nr: Ck.Rule, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +us: Ss.Ws(), +e: Bm.Entry, +v: Mm.Buffers, +k: Nat, +my: Mr.May(nr, 11n, us, m, gs, pg, max), +one: Li.Le(1n, pg), +pv: Pg(n, pg, v), h: Scl.Start(n, top, cs, bank, most, pc, acc, m, gs, pg, max, us, e, v, k)) -> Hp.Ex(Nat, z => Way(nr, True{}, n, top, cs, bank, most, pc, acc, pg, max, e, k, z, v)):
  (+x, (+p, (+eu, (+z, +a)))) = h
  (z, (m, (gs, (Scan{x, p}, (k, ((Unit{}, (%eu : Mr.May(nr, 11n, _, m, gs, pg, max); my)), (a, (one, pv))))))))

def start.slide(+nr: Ck.Rule, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +us: Ss.Ws(), +e: Bm.Entry, +v: Mm.Buffers, +k: Nat, +my: Mr.May(nr, 12n, us, m, gs, pg, max), +one: Li.Le(1n, pg), +pv: Pg(n, pg, v), h: Sld.Start(n, top, cs, bank, most, pc, acc, m, gs, pg, max, us, e, v, k)) -> Hp.Ex(Nat, z => Way(nr, False{}, n, top, cs, bank, most, pc, acc, pg, max, e, k, z, v)):
  (+i, (+j, (+eu, (+z, +a)))) = h
  (z, (m, (gs, (Slide{i, j}, (k, ((Unit{}, (%eu : Mr.May(nr, 12n, _, m, gs, pg, max); my)), (a, (one, pv))))))))

def start.of(b: Bool, +nr: Ck.Rule, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +us: Ss.Ws(), +e: Bm.Entry, +v: Mm.Buffers, +k: Nat, +t1: Li.Le(1n, top), +deep: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +sl: Bsc.Held(top, v), +none: N.Scan.none(v, Nat.double(top)), +calm: S.Control.is(v, 0, 0), +st: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, us, cs, bank, v, most),
  mk: Mt.Marked(v, pc, Bg.Bulk.number(Fun(b))), left: Lf.Left(Fun(b), k, us, Mr.St(m, gs, pg, max, Nil{}), e), my: May(nr, b, us, m, gs, pg, max)) -> Hp.Ex(Nat, z => Way(nr, b, n, top, cs, bank, most, pc, acc, pg, max, e, k, z, v)):
  match b mk left my:
    case True{} mk1 lf1 my1:
      start.scan(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, us, e, v, k, my1, Ic.state_inv.pg1(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, us, cs, bank, v, most, st), pg.of(n, top, cs, bank, most, m, gs, pg, max, us, v, st), Scl.law.of(n, top, cs, bank, most, pc, acc, m, gs, pg, max, us, e, v, k, t1, deep, mk1, sl, none, calm, st, lf1))
    case False{} mk1 lf1 my1:
      start.slide(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, us, e, v, k, my1, Ic.state_inv.pg1(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, us, cs, bank, v, most, st), pg.of(n, top, cs, bank, most, m, gs, pg, max, us, v, st), Sld.law.of(n, top, cs, bank, most, pc, acc, m, gs, pg, max, us, e, v, k, t1, deep, mk1, none, calm, st, lf1))

# LEMMA
def start(+nr: Ck.Rule, +b: Bool, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +pg: Nat, +max: Nat, +e: Bm.Entry, +v: Mm.Buffers, +k: Nat, +t1: Li.Le(1n, top), +deep: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +sl: Bsc.Held(top, v), +none: N.Scan.none(v, Nat.double(top)), +calm: S.Control.is(v, 0, 0), +mk: Mt.Marked(v, pc, Bg.Bulk.number(Fun(b))), h: Place(nr, b, n, top, cs, bank, most, pg, max, e, k, v)) -> Hp.Ex(Nat, z => Way(nr, b, n, top, cs, bank, most, pc, acc, pg, max, e, k, z, v)):
  (+us, (+m, (+gs, (+st, (+left, +my))))) = h
  start.of(b, nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, us, e, v, k, t1, deep, sl, none, calm, st, mk, left, my)

# No cell is half moved
# ---------------------

def may.scan(+nr: Ck.Rule, +m: Ss.Ws(), +gs: Ss.Ws(), +ws: Ss.Ws(), +t: Nat, +x: Nat, +x2: Nat, +pg: Nat, +max: Nat, +k: Nat, +p: Ps.Pass, +et: {Bm.Pass.top(p) == Scl.Te(m, gs, x, pg) : Nat}, +bx: Li.Le(x, x2), my: Mr.May(nr, 11n, [Nt.Wd.adr{x}], m, gs, pg, max),
  w: Lf.Scan.way(k, ws, Lf.Lo(Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{t})), Lf.Hi(Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{t})), x2, Lf.Tp(Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{t})), Lf.Words(pg), p)) -> Mr.May(nr, 11n, [Nt.Wd.adr{x2}], ws, Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{t}), pg, max):
  (((_, _), (_, +xt)), ((+km, _), +es)) = w
  +g2 = Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{t})
  +lo = Lf.Lo(gs)
  +hi = Lf.Hi(gs)
  +e0 = {Equal.cong(Nt.Wd, Nat, w1 => Bm.Adr(w1), Nt.Mem.get(g2, Nt.Reg.from()), Nt.Mem.get(gs, Nt.Reg.from()), Gm.get.other(gs, Nt.Reg.top(), Nt.Reg.from(), Nt.Wd.adr{t}, {==})) : {Lf.Lo(g2) == lo : Nat}}
  +e1 = {Equal.cong(Nt.Wd, Nat, w1 => Bm.Adr(w1), Nt.Mem.get(g2, Nt.Reg.to()), Nt.Mem.get(gs, Nt.Reg.to()), Gm.get.other(gs, Nt.Reg.top(), Nt.Reg.to(), Nt.Wd.adr{t}, {==})) : {Lf.Hi(g2) == hi : Nat}}
  +T = Bm.Pass.top(p)
  +my1 = {(%Equal.sym(Nat, T, Scl.Te(m, gs, x, pg), et) : {(Ck.Puts.ok(nr, lo, Nat.sub(hi, lo)) && (Ck.Puts.ok(nr, x, Nat.sub(_, x)) && True{})) == True{} : Bool}; my) : {(Ck.Puts.ok(nr, lo, Nat.sub(hi, lo)) && (Ck.Puts.ok(nr, x, Nat.sub(T, x)) && True{})) == True{} : Bool}}
  +r = Ck.Puts.ok(nr, x, Nat.sub(T, x)) && True{}
  +sz = {K.and.l(Ck.Puts.ok(nr, lo, Nat.sub(hi, lo)), r, my1) : Rk.Span(nr, lo, hi)}
  +sx = {K.and.l(Ck.Puts.ok(nr, x, Nat.sub(T, x)), True{}, K.and.r(Ck.Puts.ok(nr, lo, Nat.sub(hi, lo)), r, my1)) : Rk.Span(nr, x, T)}
  +tt = {K.le.trans(x2, Lf.Tp(g2), T, xt, Mr.up(k, Ps.Pass{ws, Lf.Tp(g2), x2, False{}}, Lf.Lo(g2), Lf.Hi(g2), Lf.Words(pg), p, es)) : Li.Le(x2, T)}
  %Equal.sym(Nat, Bm.Scan.top(ws, Lf.Lo(g2), Lf.Hi(g2), x2, Lf.Tp(g2), Lf.Words(pg)), T, Mr.scan.top(k, ws, Lf.Lo(g2), Lf.Hi(g2), x2, Lf.Tp(g2), Lf.Words(pg), p, km, es)) : {(Ck.Puts.ok(nr, Lf.Lo(g2), Nat.sub(Lf.Hi(g2), Lf.Lo(g2))) && (Ck.Puts.ok(nr, x2, Nat.sub(_, x2)) && True{})) == True{} : Bool}
  %Equal.sym(Nat, Lf.Lo(g2), lo, e0) : {(Ck.Puts.ok(nr, _, Nat.sub(Lf.Hi(g2), _)) && (Ck.Puts.ok(nr, x2, Nat.sub(T, x2)) && True{})) == True{} : Bool}
  %Equal.sym(Nat, Lf.Hi(g2), hi, e1) : {(Ck.Puts.ok(nr, lo, Nat.sub(_, lo)) && (Ck.Puts.ok(nr, x2, Nat.sub(T, x2)) && True{})) == True{} : Bool}
  K.and.i(Ck.Puts.ok(nr, lo, Nat.sub(hi, lo)), Ck.Puts.ok(nr, x2, Nat.sub(T, x2)) && True{}, sz, K.and.i(Ck.Puts.ok(nr, x2, Nat.sub(T, x2)), True{}, Mr.span.less(nr, x, x2, T, sx, bx, tt), {==}))

def place.scan(+nr: Ck.Rule, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +e: Bm.Entry, +x: Nat, +p: Ps.Pass, +k: Nat, +v: Mm.Buffers, +my: Mr.May(nr, 11n, [Nt.Wd.adr{x}], m, gs, pg, max), +et: {Bm.Pass.top(p) == Scl.Te(m, gs, x, pg) : Nat}, +one: Li.Le(1n, pg), +pv: Pg(n, pg, v), h: Scl.Near(n, top, cs, bank, most, gs, pg, max, x, p, e, k, v)) -> Place(nr, True{}, n, top, cs, bank, most, pg, max, e, k, v):
  (+x2, (+ws, (+t, (+pg2, (+bx, (+le, (+st, ((+pe, +ee), +w)))))))) = h
  +g2 = Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{t})
  ([Nt.Wd.adr{x2}], (ws, (g2, (pg.down(n, top, cs, bank, most, ws, g2, pg, pg2, max, [Nt.Wd.adr{x2}], v, le, one, pv, st), ((x2, (p, (pe, (({==}, ee), w)))), may.scan(nr, m, gs, ws, t, x, x2, pg, max, k, p, et, bx, my, w))))))

def place.slide(+nr: Ck.Rule, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +e: Bm.Entry, +i: Nat, +j: Nat, +k: Nat, +v: Mm.Buffers, +my: Mr.May(nr, 12n, Sld.Two(i, j), m, gs, pg, max), +one: Li.Le(1n, pg), +pv: Pg(n, pg, v), h: Sld.Near(n, top, cs, bank, most, gs, pg, max, j, e, k, v)) -> Place(nr, False{}, n, top, cs, bank, most, pg, max, e, k, v):
  (+i2, (+j2, (+ws, (+pg2, ((+lj, +jt), (+le, (+st, +w))))))) = h
  (Sld.Two(i2, j2), (ws, (gs, (pg.down(n, top, cs, bank, most, ws, gs, pg, pg2, max, Sld.Two(i2, j2), v, le, one, pv, st), (w,
    K.and.i(Ck.Puts.ok(nr, j2, Nat.sub(Lf.Tp(gs), j2)), True{}, Mr.span.less(nr, j, j2, Lf.Tp(gs), K.and.l(Ck.Puts.ok(nr, j, Nat.sub(Lf.Tp(gs), j)), True{}, my), lj, jt), {==}))))))

def kept.top(+m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +t: Nat, +end: Nat, +p: Ps.Pass, +K: Nat, +e: Bm.Entry, h: Scl.Kept(m, gs, pg, max, x, t, end, p, K, e)) -> {Bm.Pass.top(p) == end : Nat}:
  (_, (_, (a, _))) = h
  a

def place.of(b: Bool, q: Par, +nr: Ck.Rule, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +e: Bm.Entry, +K: Nat, +k: Nat, +z: Nat, +v: Mm.Buffers, +none: N.Scan.none(v, Nat.double(top)), +one: Li.Le(1n, pg), +pv: Pg(n, pg, v), iq: Par.is(b, q), my: May(nr, b, Par.us(q), m, gs, pg, max), h: Ep(n, top, cs, bank, most, pc, acc, m, gs, pg, max, e, q, K, k, z, v)) -> Place(nr, b, n, top, cs, bank, most, pg, max, e, k, v):
  match b q iq my h:
    case True{} Scan{+x, +p} _ my1 Tuple{+fc, Tuple{+kp, +a}}:
      place.scan(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, e, x, p, k, v, my1, kept.top(m, gs, pg, max, x, Lf.Tp(gs), Scl.Te(m, gs, x, pg), p, K, e, kp), one, pv, Scl.near(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, Scl.Te(m, gs, x, pg), p, K, e, k, z, v, kp, none, a))
    case False{} Slide{+i, +j} _ my1 Tuple{+hp, Tuple{_, Tuple{Tuple{+pe, +ee}, +a}}}:
      +En = Sld.En(Sld.Long(gs, i), gs, m, pe, max, i, j)
      %Equal.sym(Bm.Entry, e, En, ee) : Place(nr, False{}, n, top, cs, bank, most, pg, max, _, k, v)
      place.slide(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, En, i, j, k, v, my1, one, pv, Sld.near(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, pe, K, k, z, v, hp, a))
    case True{} Slide{_, _} x _ _:
      Empty.absurd(Place(nr, True{}, n, top, cs, bank, most, pg, max, e, k, v), x)
    case False{} Scan{_, _} x _ _:
      Empty.absurd(Place(nr, False{}, n, top, cs, bank, most, pg, max, e, k, v), x)

# LEMMA
def place(+nr: Ck.Rule, +b: Bool, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +pg: Nat, +max: Nat, +e: Bm.Entry, +k: Nat, +z: Nat, +v: Mm.Buffers, +none: N.Scan.none(v, Nat.double(top)), h: Way(nr, b, n, top, cs, bank, most, pc, acc, pg, max, e, k, z, v)) -> Place(nr, b, n, top, cs, bank, most, pg, max, e, k, v):
  (+m, (+gs, (+q, (+K, ((iq, my), (ep, (+one, +pv))))))) = h
  place.of(b, q, nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, e, K, k, z, v, none, one, pv, iq, my, ep)
