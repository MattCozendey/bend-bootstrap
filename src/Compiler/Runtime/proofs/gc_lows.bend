# collector: the words before all cells
# =====================================
#
# A collection writes to no word below the nursery, but for the one of the memory of arrays, which a sweep may change. A
# role of a pair keeps its slots there.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M

# the first n words of the memory m0, the one of the memory of arrays with them
type Low is Data:
  Low{m0: List<&2, Nt.Wd>, n: Nat}

def Low.over(f: Low) -> Nat:
  match f:
    case Low{_, n}:
      n

def Low.flat(f: Low) -> Nt.Wd:
  match f:
    case Low{m0, _}:
      Nt.Mem.get(m0, Nt.Flat.at())

# m has them too
def Low.is(+m: List<&2, Nt.Wd>, f: Low) -> Data:
  match f:
    case Low{+m0, +n}:
      Sp.And(Sp.Le(2n, n), {Hp.Mem.words(n, m, 0n) == Hp.Mem.words(n, m0, 0n) : List<&2, Nt.Wd>})

# and they are before all cells
def Low.below(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +f: Low) -> Data:
  Sp.And(Low.is(m, f), Sp.Le(Low.over(f), Rt.Layout.start(y)))

# and the roots, at r, are in the old space
def Low.rooted(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +f: Low, +r: Nat) -> Data:
  Sp.And(Low.below(y, m, f), Sp.Le(Rt.Layout.old(y), r))

# a write past them
def put(+vs: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +a: Nat, f: Low, +le: Sp.Le(Low.over(f), a), h: Low.is(m, f)) -> Low.is(Nt.Mem.put(vs, m, a), f):
  match f le h:
    case Low{+m0, +n} le Tuple{two, e}:
      (two, Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(n, Nt.Mem.put(vs, m, a), 0n), Hp.Mem.words(n, m, 0n), Hp.Mem.words(n, m0, 0n), M.put.low(vs, n, m, a, 0n, (%Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : Sp.Le(_, a); le)), e))

def refl(+m: List<&2, Nt.Wd>, +n: Nat, two: Sp.Le(2n, n)) -> Low.is(m, Low{m, n}):
  (two, {==})

def flat.two(+n: Nat, +m: List<&2, Nt.Wd>, +m0: List<&2, Nt.Wd>, two: Sp.Le(2n, n), e: {Hp.Mem.words(n, m, 0n) == Hp.Mem.words(n, m0, 0n) : List<&2, Nt.Wd>}) -> {Nt.Mem.get(m, Nt.Flat.at()) == Nt.Mem.get(m0, Nt.Flat.at()) : Nt.Wd}:
  match n two e:
    case 0n t _:
      K.ff({Nt.Mem.get(m, Nt.Flat.at()) == Nt.Mem.get(m0, Nt.Flat.at()) : Nt.Wd}, t)
    case 1n+0n t _:
      K.ff({Nt.Mem.get(m, Nt.Flat.at()) == Nt.Mem.get(m0, Nt.Flat.at()) : Nt.Wd}, t)
    case 1n+(1n+(+p)) _ e:
      Equal.cong(List<&2, Nt.Wd>, Nt.Wd, ws => Nt.Mem.get(ws, 1n), Hp.Mem.words(2n+p, m, 0n), Hp.Mem.words(2n+p, m0, 0n), e)

def flat(+m: List<&2, Nt.Wd>, f: Low, h: Low.is(m, f)) -> {Nt.Mem.get(m, Nt.Flat.at()) == Low.flat(f) : Nt.Wd}:
  match f h:
    case Low{+m0, +n} Tuple{two, e}:
      flat.two(n, m, m0, two, e)
