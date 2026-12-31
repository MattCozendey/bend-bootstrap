# All that the board of a lane is made of is there
# ================================================
#
# Control has 64 slices (M.Fits of ./lanes_main.bend), so each word of a slice can be read. So there is a value Rep of ./lanes_end_report.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Link/proofs/frames.bend as Fr
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/report_text.bend as Y
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slice_view.bend as Sv
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_links.bend as Ln
import ./lanes_end_words.bend as Ew
import ./lanes_end_report.bend as Er

# How long control is
# -------------------

# n: how many words it has
def Long(+two: Nat, +bs: Mm.Buffers, +n: U32) -> Data:
  Gc.And({W.Size(bs, 0) == Some{n} : Maybe<&2, U32>}, Gc.And(S.Yes(Nu.fits(Nm.n30(), U32.to_nat(n))), Gc.Le(Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), U32.to_nat(n))))

def Longs(+two: Nat, +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, n => Long(two, bs, n))

def longs(d: M.Disp, +two: Nat, +w: Nat, +bs: Mm.Buffers, f: M.Fits(d, two, w, bs)) -> Longs(two, bs):
  match d f:
    case M.Disp{+n, +size, +k} Tuple{_, Tuple{_, Tuple{Tuple{a, b}, Tuple{c, _}}}}:
      (size, (a, (b, c)))

# other buffers of the same length
def longs.move(+two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: {W.Size(cs, 0) == W.Size(bs, 0) : Maybe<&2, U32>}, h: Longs(two, bs)) -> Longs(two, cs):
  match h:
    case (+n, (a, b)):
      (n, (Equal.trans(Maybe<&2, U32>, W.Size(cs, 0), W.Size(bs, 0), Some{n}, e, a), b))

def small(+two: Nat, +bs: Mm.Buffers, h: Longs(two, bs)) -> Sw.Small(two):
  match h:
    case (+n, (_, (_, c))):
      Sw.small(two, n, c)

def all.fits(+two: Nat, +bs: Mm.Buffers, h: Longs(two, bs)) -> Ew.All.fits(two):
  match h:
    case (+n, (_, (_, c))):
      +m = Nat.mul(64n, Sl.Slice.size(two))
      Nu.fits.le(Nm.n32(), m, U32.to_nat(n), K.le.trans(m, Nat.add(m, 64n), U32.to_nat(n), K.le.add(m, 64n), c), Nt.to.fits(n))

# One word
# --------

def There(+l: Nat, +two: Nat, +bs: Mm.Buffers, +p: Nat) -> Data:
  Hp.Ex(U32, x => {Me.Read(bs, 0, U32.add(Sw.At(l, two), Gr.U(p))) == Some{x} : Maybe<&2, U32>})

def there(+l: Nat, +two: Nat, +bs: Mm.Buffers, +p: Nat, +hl: Gc.Le(1n+l, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), h: Longs(two, bs)) -> There(l, two, bs, p):
  match h:
    case (+n, (+a, (+b, +c))):
      +z = Sl.Slice.size(two)
      +q = {Nat.add(Nat.mul(l, z), p) : Nat}
      +m = {Nat.mul(64n, z) : Nat}
      +k = {U32.to_nat(n) : Nat}
      +lt = {K.le.trans(1n+q, m, k, Ew.under(l, z, p, hl, hp), K.le.trans(m, Nat.add(m, 64n), k, K.le.add(m, 64n), c)) : Gc.Le(1n+q, k)}
      +le = {K.le.trans(q, 1n+q, k, K.le.succ(q, q, K.le.refl(q)), lt) : Gc.Le(q, k)}
      %Gr.nat(Nat.mul(l, z), p) : Hp.Ex(U32, x => {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>})
      Sw.has.there(Mm.Buffers.at(bs, 0), Gr.U(q), n, a, K.and.i(U32.is_lt(Gr.U(q), 1073741824), U32.is_lt(Gr.U(q), n), Fr.lt.pow30(q, Nu.fits.le(Nm.n30(), q, k, le, b)),
        (%Equal.sym(U32, n, Gr.U(k), Fn.of(n)) : {U32.is_lt(Gr.U(q), _) == True{} : Bool}; Sv.u.lt(q, k, Nu.fits.le(Nm.n32(), q, k, le, Nt.to.fits(n)), Nt.to.fits(n), K.le.lt(q, k, lt)))))

# A cell of the areas
# -------------------

def Cell(+l: Nat, +two: Nat, +half: Nat, +bs: Mm.Buffers, +r: Nat, +q: U32) -> Data:
  Hp.Ex(U32, x => V.Holds(r, q, x, Ln.Areas(half), Ln.Start(l, two), bs))

def link.of(+l: Nat, +two: Nat, +half: Nat, +bs: Mm.Buffers, +q: Nat, +eh: Ln.Half(half, two), +g: {Ar.Has(Ln.Areas(half), 1n, Gr.U(q)) == True{} : Bool}, h: There(l, two, bs, Nat.add(Sl.Slice.links(two), q))) -> Cell(l, two, half, bs, 1n, Gr.U(q)):
  match h:
    case (+x, a):
      +n = {Nat.add(Sl.Slice.links(two), q) : Nat}
      (x, ((%Equal.sym(U32, Ar.Addr(Ln.Areas(half), Ln.Start(l, two), 1n, Gr.U(q)), Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), n)), Ln.place(two, l, half, q, eh)) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>};
        %Equal.sym(U32, Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), n)), U32.add(Sw.At(l, two), Gr.U(n)), Gr.nat(Nat.mul(l, Sl.Slice.size(two)), n)) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}; a), g))

# the word q behind the machine
def link(+l: Nat, +two: Nat, +half: Nat, +bs: Mm.Buffers, +q: Nat, +eh: Ln.Half(half, two), +hl: Gc.Le(1n+l, 64n), +hq: Gc.Le(1n+q, 128n), +g: {Ar.Has(Ln.Areas(half), 1n, Gr.U(q)) == True{} : Bool}, +h: Longs(two, bs)) -> Cell(l, two, half, bs, 1n, Gr.U(q)):
  link.of(l, two, half, bs, q, eh, g, there(l, two, bs, Nat.add(Sl.Slice.links(two), q), hl, Sl.link.word(two, q, hq), h))

def word.of(+l: Nat, +two: Nat, +half: Nat, +bs: Mm.Buffers, +q: Nat, +g: {Ar.Has(Ln.Areas(half), 0n, Gr.U(q)) == True{} : Bool}, h: There(l, two, bs, q)) -> Cell(l, two, half, bs, 0n, Gr.U(q)):
  match h:
    case (+x, a):
      (x, ((%Equal.sym(U32, U32.add(0, Gr.U(q)), Gr.U(q), Gr.zero.l(Gr.U(q))) : {Me.Read(bs, 0, U32.add(Ln.Start(l, two), _)) == Some{x} : Maybe<&2, U32>}; a), g))

# the word q of the machine
def word(+l: Nat, +two: Nat, +half: Nat, +bs: Mm.Buffers, +q: Nat, +hl: Gc.Le(1n+l, 64n), +hq: Gc.Le(1n+q, 128n), +g: {Ar.Has(Ln.Areas(half), 0n, Gr.U(q)) == True{} : Bool}, +h: Longs(two, bs)) -> Cell(l, two, half, bs, 0n, Gr.U(q)):
  word.of(l, two, half, bs, q, g, there(l, two, bs, q, hl, K.le.trans(1n+q, 128n, Sl.Slice.size(two), hq, {==}), h))

# What Report reads
# -----------------

type Tail is Data:
  Tail{wk: U32, fl: U32, ep: U32, old: U32, o0: U32, o1: U32, o2: U32, o3: U32, o4: U32}

def Rep.of(+b: Bool, +me: U32, +as: U32, +rp: U32, +k: Nat, +sp: U32, +lo: U32, +p: U32, +w: Y.Recs, t: Tail) -> Er.Rep:
  match t:
    case Tail{wk, fl, ep, old, o0, o1, o2, o3, o4}:
      Er.Rep{b, me, as, rp, k, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}

# its words are any that the slice has
def Reps(+b: Bool, +l: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +me: U32, +as: U32, +rp: U32, +k: Nat, +sp: U32, +lo: U32, +p: U32) -> Data:
  Hp.Ex(Y.Recs, w => Hp.Ex(Tail, t => Er.Has(Rep.of(b, me, as, rp, k, sp, lo, p, w, t), l, two, half, n, vs, bs)))

def reps.on(+l: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +me: U32, +as: U32, +rp: U32, +k: Nat, +sp: U32, +lo: U32, +p: U32, +hk: L.Yes(Nat.is_le(k, 8n)), +hp: {V.Num(Y.Pieces(), n, vs, bs) == Some{p} : Maybe<&2, U32>}, +ha: L.Has.all(V.Un(Y.Facts(Ln.Start(l, two), True{}, me, as, rp, k, sp, lo), Ln.Areas(half)), vs), c0: Cell(l, two, half, bs, 1n, 64), c1: Cell(l, two, half, bs, 1n, 66), c2: Cell(l, two, half, bs, 1n, 68), c3: Cell(l, two, half, bs, 1n, 70), c4: Cell(l, two, half, bs, 1n, 72), c5: Cell(l, two, half, bs, 1n, 74), c6: Cell(l, two, half, bs, 1n, 76), c7: Cell(l, two, half, bs, 1n, 78), c8: Cell(l, two, half, bs, 1n, 80), c9: Cell(l, two, half, bs, 1n, 82), c10: Cell(l, two, half, bs, 1n, 84), c11: Cell(l, two, half, bs, 1n, 86), c12: Cell(l, two, half, bs, 1n, 17), c13: Cell(l, two, half, bs, 1n, 87), c14: Cell(l, two, half, bs, 1n, 47), c15: Cell(l, two, half, bs, 0n, 42), c16: Cell(l, two, half, bs, 1n, 109), c17: Cell(l, two, half, bs, 1n, 110), c18: Cell(l, two, half, bs, 1n, 111), c19: Cell(l, two, half, bs, 1n, 112), c20: Cell(l, two, half, bs, 1n, 113)) -> Reps(True{}, l, two, half, n, vs, bs, me, as, rp, k, sp, lo, p):
  match c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20:
    case Tuple{+w0, h0} Tuple{+w1, h1} Tuple{+w2, h2} Tuple{+w3, h3} Tuple{+w4, h4} Tuple{+w5, h5} Tuple{+w6, h6} Tuple{+w7, h7} Tuple{+w8, h8} Tuple{+w9, h9} Tuple{+w10, h10} Tuple{+w11, h11} Tuple{+wk, h12} Tuple{+fl, h13} Tuple{+ep, h14} Tuple{+old, h15} Tuple{+o0, h16} Tuple{+o1, h17} Tuple{+o2, h18} Tuple{+o3, h19} Tuple{+o4, h20}:
      (Y.Recs{w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11}, (Tail{wk, fl, ep, old, o0, o1, o2, o3, o4}, (hk, (hp, (ha, (h0, (h1, (h2, (h3, (h4, (h5, (h6, (h7, (h8, (h9, (h10, (h11, (h12, (h13, (h14, (h15, (h16, (h17, (h18, (h19, (h20, Unit{}))))))))))))))))))))))))))

def reps.off(+l: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +me: U32, +as: U32, +rp: U32, +k: Nat, +sp: U32, +lo: U32, +p: U32, +hk: L.Yes(Nat.is_le(k, 8n)), +hp: {V.Num(Y.Pieces(), n, vs, bs) == Some{p} : Maybe<&2, U32>}, +ha: L.Has.all(V.Un(Y.Facts(Ln.Start(l, two), False{}, me, as, rp, k, sp, lo), Ln.Areas(half)), vs), c0: Cell(l, two, half, bs, 1n, 64), c1: Cell(l, two, half, bs, 1n, 66), c2: Cell(l, two, half, bs, 1n, 68), c3: Cell(l, two, half, bs, 1n, 70), c4: Cell(l, two, half, bs, 1n, 72), c5: Cell(l, two, half, bs, 1n, 74), c6: Cell(l, two, half, bs, 1n, 76), c7: Cell(l, two, half, bs, 1n, 78), c8: Cell(l, two, half, bs, 1n, 80), c9: Cell(l, two, half, bs, 1n, 82), c10: Cell(l, two, half, bs, 1n, 84), c11: Cell(l, two, half, bs, 1n, 86), c12: Cell(l, two, half, bs, 1n, 17), c13: Cell(l, two, half, bs, 1n, 87), c14: Cell(l, two, half, bs, 1n, 47), c15: Cell(l, two, half, bs, 0n, 42), c16: Cell(l, two, half, bs, 1n, 114), c17: Cell(l, two, half, bs, 1n, 115), c18: Cell(l, two, half, bs, 1n, 116), c19: Cell(l, two, half, bs, 1n, 117), c20: Cell(l, two, half, bs, 1n, 118)) -> Reps(False{}, l, two, half, n, vs, bs, me, as, rp, k, sp, lo, p):
  match c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20:
    case Tuple{+w0, h0} Tuple{+w1, h1} Tuple{+w2, h2} Tuple{+w3, h3} Tuple{+w4, h4} Tuple{+w5, h5} Tuple{+w6, h6} Tuple{+w7, h7} Tuple{+w8, h8} Tuple{+w9, h9} Tuple{+w10, h10} Tuple{+w11, h11} Tuple{+wk, h12} Tuple{+fl, h13} Tuple{+ep, h14} Tuple{+old, h15} Tuple{+o0, h16} Tuple{+o1, h17} Tuple{+o2, h18} Tuple{+o3, h19} Tuple{+o4, h20}:
      (Y.Recs{w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11}, (Tail{wk, fl, ep, old, o0, o1, o2, o3, o4}, (hk, (hp, (ha, (h0, (h1, (h2, (h3, (h4, (h5, (h6, (h7, (h8, (h9, (h10, (h11, (h12, (h13, (h14, (h15, (h16, (h17, (h18, (h19, (h20, Unit{}))))))))))))))))))))))))))

# THERE IS SUCH A VALUE
def reps(b: Bool, +l: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +me: U32, +as: U32, +rp: U32, +k: Nat, +sp: U32, +lo: U32, +p: U32, +eh: Ln.Half(half, two), +hl: Gc.Le(1n+l, 64n), +h: Longs(two, bs), +hk: L.Yes(Nat.is_le(k, 8n)), +hp: {V.Num(Y.Pieces(), n, vs, bs) == Some{p} : Maybe<&2, U32>}, +ha: L.Has.all(V.Un(Y.Facts(Ln.Start(l, two), b, me, as, rp, k, sp, lo), Ln.Areas(half)), vs)) -> Reps(b, l, two, half, n, vs, bs, me, as, rp, k, sp, lo, p):
  match b ha:
    case True{} +ha:
      reps.on(l, two, half, n, vs, bs, me, as, rp, k, sp, lo, p, hk, hp, ha, link(l, two, half, bs, 64n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 66n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 68n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 70n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 72n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 74n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 76n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 78n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 80n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 82n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 84n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 86n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 17n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 87n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 47n, eh, hl, {==}, {==}, h), word(l, two, half, bs, 42n, hl, {==}, {==}, h), link(l, two, half, bs, 109n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 110n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 111n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 112n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 113n, eh, hl, {==}, {==}, h))
    case False{} +ha:
      reps.off(l, two, half, n, vs, bs, me, as, rp, k, sp, lo, p, hk, hp, ha, link(l, two, half, bs, 64n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 66n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 68n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 70n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 72n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 74n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 76n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 78n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 80n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 82n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 84n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 86n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 17n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 87n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 47n, eh, hl, {==}, {==}, h), word(l, two, half, bs, 42n, hl, {==}, {==}, h), link(l, two, half, bs, 114n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 115n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 116n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 117n, eh, hl, {==}, {==}, h), link(l, two, half, bs, 118n, eh, hl, {==}, {==}, h))
