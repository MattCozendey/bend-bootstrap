# lanes: a word that was shown holds its value, whatever all lanes write elsewhere
# ================================================================================
#
# This is how a machine with one memory can owe Holds.still of lanes_spec.bend. A helper gives up before it writes a cell
# that is not its own, and no lane writes a cell that it has shown. So all writes between two moments, in the order in
# which they came, miss the cells ps that were shown. A tree in these cells has no word of a flat array: what such a word
# stands for is in the memory of arrays, which the lanes do change.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_keep.bend as Kp
import ../../Runtime/proofs/gc_write.bend as W

type Write is Data:
  Write{a: Nat, w: Nt.Wd}

def Writes.on(ks: List<&2, Write>, m: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  match ks:
    case Nil{}:
      m
    case Con{Write{a, w}, rest}:
      Writes.on(rest, Nt.Wds.set(m, a, w))

# none of the writes is in a cell of ps
def Writes.miss(ks: List<&2, Write>, +ps: List<&2, Gc.Spot>) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{Write{a, _}, rest}:
      Gc.And(Hp.Spots.apart(ps, a, 1n), Writes.miss(rest, ps))

def writes.same(ks: List<&2, Write>, +ps: List<&2, Gc.Spot>, +m: List<&2, Nt.Wd>, h: Writes.miss(ks, ps)) -> Hp.Spots.same(ps, m, Writes.on(ks, m)):
  match ks:
    case Nil{}:
      Kp.same.refl(ps, m)
    case Con{Write{+a, +w}, +rest}:
      (now, later) = h
      Kp.same.trans(ps, m, Nt.Wds.set(m, a, w), Writes.on(rest, Nt.Wds.set(m, a, w)), W.same.put(ps, m, [w], a, now), writes.same(rest, ps, Nt.Wds.set(m, a, w), later))

# the frame at the bottom of the memory, which is in no space
def Bottom() -> Gc.Spot:
  Gc.Spot{Rt.Bottom.frame(), 2n}

def shown.keeps(+ps: List<&2, Gc.Spot>, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, h: Hp.Spots.same(Con{Bottom(), ps}, m, n)) -> Hp.Keeps(m, Nil{}, ps, n, Nil{}, ps):
  (low, all) = h
  (Unit{}, (all, ((Nil{}, {==}), ((Nil{}, {==}), low))))

# LAW: the word w holds the tree x in the cells ps. After any writes of any lanes that miss these cells it still does
def shown_words_hold(+x: Gc.Tree, +ps: List<&2, Gc.Spot>, +m: List<&2, Nt.Wd>, +ks: List<&2, Write>, +w: Nt.Wd, miss: Writes.miss(ks, Con{Bottom(), ps}), +holds: Gc.Holds(x, m, Nil{}, ps, w)) ->
  Gc.Holds(x, Writes.on(ks, m), Nil{}, ps, w):
  Hp.keep(x, m, Nil{}, ps, Writes.on(ks, m), Nil{}, ps, shown.keeps(ps, m, Writes.on(ks, m), writes.same(ks, Con{Bottom(), ps}, m, miss)), w, holds)
