# roles: the slots have a place, and the heap of a role before its first row
# ==========================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_num.bend as Nm
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_tidy.bend as Ti
import ../../../../Compiler/Runtime/proofs/gc_core.bend as Gc
import ../slots.bend as Ss
import ./collect_heap.bend as Ch
import ./collect_mid.bend as Cm
import ./collect_keeps.bend as Ck

# y is the layout of a target, and the role has its slots in front of a smaller nursery. The old space is the same
def Laid(+y: Rt.Layout) -> Data:
  +c = U32.to_nat(Ss.Slots.count())
  Sp.And(Sp.Le(40n, Rt.Layout.start(y)), Sp.And({Rt.Layout.start(Ss.Layout.role(y)) == Nat.add(c, Nat.add(Rt.Layout.start(y), c)) : Nat},
    Sp.And({Rt.Layout.old(Ss.Layout.role(y)) == Rt.Layout.old(y) : Nat}, Sp.And({Rt.Layout.lim(Ss.Layout.role(y)) == Rt.Layout.lim(y) : Nat}, {Rt.Layout.pages(Ss.Layout.role(y)) == Rt.Layout.pages(y) : Nat}))))

# FACT: so many roots are not too many. n: the words of a function
def few(+n: Nat, +le: Sp.Le(n, U32.to_nat(40))) -> Gc.Few(Ck.Lq(), Cm.Size(n, U32.to_nat(Ss.Slots.count()))):
  +c = U32.to_nat(Ss.Slots.count())
  +h = U32.to_nat(524288)
  +hc = {Nm.lit.le(Ss.Slots.count(), 524288, {==}) : Sp.Le(c, h)}
  +hn = {K.le.trans(1n+n, 1n+U32.to_nat(40), h, le, Nm.lit.le(41, 524288, {==})) : Sp.Le(1n+n, h)}
  +two = {Nm.lit.twice(1n, 524288, {==}) : {U32.to_nat(Nm.Twice(1n, 524288)) == Nm.Nat.twice(1n, h) : Nat}}
  +sum = {L.lin([n, c, h], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.V{2n}, L.V{2n}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.F{L.V{1n}, L.V{2n}}], (hn, (hc, Unit{})), {==}) : Sp.Le(Cm.Size(n, c), Nat.add(h, h))}
  %Equal.sym(Nat, U32.to_nat(Gc.Many()), Nat.double(h), two) : Sp.Le(Cm.Size(n, c), _)
  K.le.trans(Cm.Size(n, c), Nat.add(h, h), Nat.double(h), sum, Ti.twice.le(h))

# Room of collect_talk.bend, for the slots s and n words of a function
def Room(+y: Rt.Layout, +s: Ss.Slots, +n: Nat) -> Data:
  Sp.And(Sp.And(Sp.Le(2n, Ss.Slots.states(s)), Sp.Le(32n, Ss.Slots.values(s))), Sp.And(Sp.Le(Nat.add(Ss.Slots.most(s), Ss.Slots.values(s)), Rt.Layout.start(y)), Gc.Few(Ck.Lq(), Cm.Size(n, Ss.Slots.most(s)))))

# LEMMA: the slots of a role have it. y: the layout of the target
def room(+y: Rt.Layout, h: Laid(y), +n: Nat, +le: Sp.Le(n, U32.to_nat(40))) -> Room(Ss.Layout.role(y), Ss.Slots.of(y), n):
  (+lo, (+e, _)) = h
  +c = U32.to_nat(Ss.Slots.count())
  +st = Rt.Layout.start(y)
  ((K.le.trans(2n, 40n, st, {==}, lo), K.le.trans(32n, 40n, Nat.add(st, c), {==}, K.le.trans(40n, st, Nat.add(st, c), lo, K.le.add(st, c)))), (L.eq.le(Nat.add(c, Nat.add(st, c)), Rt.Layout.start(Ss.Layout.role(y)), e), few(n, le)))

# Before the first row
# --------------------

# the registers after the first call of Rt.alloc (collect_start.bend, first.run), and the memory with no slot
def First.regs(+y: Rt.Layout) -> Sp.Regs:
  Sp.Regs{Rt.Layout.start(Ss.Layout.role(y)), Rt.Layout.lim(y), Nt.Wd.adr{Rt.Layout.old(Ss.Layout.role(y))}, Nt.Wd.adr{0n}, Rt.Layout.old(y), 0n, Nat.mul(Rt.Layout.pages(y), Nt.Page.words()), Nt.Wd.nil{}}

def fine.pages(+y: Rt.Layout, fine: Sp.Layout.fine(y)) -> Sp.Le(Rt.Layout.old(y), Nat.mul(Rt.Layout.pages(y), Nt.Page.words())):
  (_, (_, (_, (h, _)))) = fine
  h

# LEMMA: no cell is there, and the collector has all that it needs
def first.heap(+y: Rt.Layout, h: Laid(y), +fine: Sp.Layout.fine(Ss.Layout.role(y)), +max: Nat, +oks: List<&2, Bool>, +le: Sp.Le(Rt.Layout.pages(y), max), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +k: Nat, much: Ti.Much(Hp.Eng{Rt.Layout.pages(y), max, oks}, k)) ->
  Sp.And(Ck.Heap(Ss.Layout.role(y), First.regs(y), Hp.Eng{Rt.Layout.pages(y), max, oks}, Nil{}, Nil{}, k), Ck.Spans(First.regs(y))):
  (_, (_, (+eo, (+el, +ep)))) = h
  +z = Ss.Layout.role(y)
  +old = Rt.Layout.old(z)
  +end = Nat.mul(Rt.Layout.pages(y), Nt.Page.words())
  +so = K.le.add(Rt.Layout.start(z), Rt.Layout.nursery(z))
  +te = {(%eo : Sp.Le(_, end); %ep : Sp.Le(old, Nat.mul(_, Nt.Page.words())); fine.pages(z, fine)) : Sp.Le(Rt.Layout.old(y), end)}
  +ot = {(%eo : Sp.Le(old, _); K.le.refl(old)) : Sp.Le(old, Rt.Layout.old(y))}
  ((fine, (Inl{(Equal.sym(Nat, Rt.Layout.lim(z), Rt.Layout.lim(y), el), (K.le.refl(Rt.Layout.start(z)), (so, (({==}, ({==}, ({==}, ot))), te))))}, ({==}, ((le, most), much)))), ({==}, (ot, te)))
