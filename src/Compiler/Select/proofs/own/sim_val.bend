# sim_val.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../sim_val.bend as Me9
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../sim_spec.bend as Ss
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../sim_heap.bend as Sh
import ../../../../Shared/proofs/kit.bend as K
import ./sim_heap.bend as ShQ

def leaf.word(+own9: Ow.Own, h: Ss.Here, +u: Nt.Wd, +w: Nt.Wd, holds: SsQ.Here.holds(own9, h, Gc.Tree.leaf{u}, w)) -> {w == u : Nt.Wd}:
  match h:
    case Ss.Here{+m, _, _, +new, +old}:
      Me9.leaf.eq(m, new, old, u, w, Ow.leaf(own9, u, m, new, old, w, holds))

def open.word(+own9: Ow.Own, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, h: Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, zs}, m, w), Ow.Cell(own9, t, d, zs, m, new, old, w))) -> Me9.Is.word(t, d, w):
  match h:
    case Inl{f}: Me9.flat.word(t, d, zs, m, w, f)
    case Inr{c}: Me9.ptr.word(t, d, w, Ow.pointer(own9, t, d, zs, m, new, old, w, c))

def cell.word(+own9: Ow.Own, h: Ss.Here, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, holds: SsQ.Here.holds(own9, h, Gc.Tree.cell{t, d, zs}, w)) -> Me9.Is.word(t, d, w):
  match h:
    case Ss.Here{+m, _, _, +new, +old}: open.word(own9, t, d, zs, m, new, old, w, Ow.open(own9, t, d, zs, m, new, old, w, holds))

def tree.word(+own9: Ow.Own, z: Gc.Tree, +h: Ss.Here, +w: Nt.Wd, value: Ss.T(Sh.Is.value(z)), +holds: SsQ.Here.holds(own9, h, z, w)) -> Hp.Ex(Me9.Ad, a => {w == Me9.Tree.word(z, a) : Nt.Wd}):
  match z:
    case Gc.Tree.leaf{+u}: (Me9.Ad.cell(0n), leaf.word(own9, h, u, w, holds))
    case Gc.Tree.cell{+t, +d, +zs}: cell.word(own9, h, t, d, zs, w, holds)
    case Gc.Tree.nil{}: K.ff(Hp.Ex(Me9.Ad, a => {w == Me9.Tree.word(Gc.Tree.nil{}, a) : Nt.Wd}), value)
    case Gc.Tree.con{+x, +xs}: K.ff(Hp.Ex(Me9.Ad, a => {w == Me9.Tree.word(Gc.Tree.con{x, xs}, a) : Nt.Wd}), value)
