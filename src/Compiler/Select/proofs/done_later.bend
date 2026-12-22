# selection: the heap while the bytes of an output are written
# ============================================================
#
# Rt.output makes no cell. It writes past the cells, and the memory may grow. So a later heap
# has the same cells and registers, but for the end of the memory.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_keep.bend as Hk
import ./sim_spec.bend as Ss
import ./turn_bytes.bend as By
import ./done_spec.bend as Ds
import ./done_bytes.bend as Db

# Registers
# ---------

def ended.self(r: Gc.Regs) -> {r == Hp.Regs.ended(r, Gc.Regs.end(r)) : Gc.Regs}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def ended.twice(r: Gc.Regs, -a: Nat, -b: Nat) -> {Hp.Regs.ended(Hp.Regs.ended(r, a), b) == Hp.Regs.ended(r, b) : Gc.Regs}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def ended.end(r: Gc.Regs, -a: Nat) -> {Gc.Regs.end(Hp.Regs.ended(r, a)) == a : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def ended.free(+y: Rt.Layout, r: Gc.Regs, -a: Nat) -> {Hp.Regs.free(y, Hp.Regs.ended(r, a)) == Hp.Regs.free(y, r) : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

# A later heap
# ------------

# the heap k is h with other words past its cells, another end and another engine
def Later(h: Ss.Here, +k: Ss.Here) -> Data:
  match h:
    case Ss.Here{+m, +r, _, +new, +old}:
      Hp.Ex(List<&2, Nt.Wd>, n => Hp.Ex(Nat, e => Hp.Ex(Hp.Eng, i => Gc.And({k == Ss.Here{n, Hp.Regs.ended(r, e), i, new, old} : Ss.Here}, Hp.Keeps(m, new, old, n, new, old)))))

def later.same(h: Ss.Here, +m: List<&2, Nt.Wd>, -a: Nat, -k: Nat, keeps: Ds.Here.keeps(h, m, a, k)) -> Later(h, Ds.Here.with(h, m)):
  match h keeps:
    case Ss.Here{+m0, +r, +g, +new, +old} Tuple{keep, _}:
      (m, (Gc.Regs.end(r), (g, (Equal.cong(Gc.Regs, Ss.Here, s => Ss.Here{m, s, g, new, old}, r, Hp.Regs.ended(r, Gc.Regs.end(r)), ended.self(r)), keep))))

def later.on(+m: List<&2, Nt.Wd>, +r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +n: List<&2, Nt.Wd>, +e: Nat, +i: Hp.Eng, +j: Ss.Here, +g: Hp.Eng, +keep: Hp.Keeps(m, new, old, n, new, old), two: Later(Ss.Here{n, Hp.Regs.ended(r, e), i, new, old}, j)) ->
  Later(Ss.Here{m, r, g, new, old}, j):
  match two:
    case Tuple{+n2, Tuple{+e2, Tuple{+i2, Tuple{ej, +keep2}}}}:
      (n2, (e2, (i2, ((%ended.twice(r, e, e2) : {j == Ss.Here{n2, _, i2, new, old} : Ss.Here}; ej), Hp.keeps.trans(m, new, old, n, new, old, n2, new, old, keep, keep2)))))

def later.trans(h: Ss.Here, +k: Ss.Here, +j: Ss.Here, one: Later(h, k), two: Later(k, j)) -> Later(h, j):
  match h one:
    case Ss.Here{+m, +r, +g, +new, +old} Tuple{+n, Tuple{+e, Tuple{+i, Tuple{ek, +keep}}}}:
      later.on(m, r, new, old, n, e, i, j, g, keep, (%ek : Later(_, j); two))

# a word holds the same tree
def later.holds(h: Ss.Here, +k: Ss.Here, +z: Gc.Tree, +w: Nt.Wd, later: Later(h, k), +holds: Ss.Here.holds(h, z, w)) -> Ss.Here.holds(k, z, w):
  match h later:
    case Ss.Here{+m, +r, _, +new, +old} Tuple{+n, Tuple{+e, Tuple{+i, Tuple{ek, +keep}}}}:
      %Equal.sym(Ss.Here, k, Ss.Here{n, Hp.Regs.ended(r, e), i, new, old}, ek) : Ss.Here.holds(_, z, w)
      Hp.keep(z, m, new, old, n, new, old, keep, w, holds)

# What stays
# ----------

# Reg.next holds the tree z, when there is one
def Here.next(+h: Ss.Here, z: Maybe<&2, Gc.Tree>) -> Data:
  match z:
    case Some{t}:
      Ds.Here.next(h, t)
    case None{}:
      Unit

# the bytes go to the address a
def Here.free(x: Ss.Fix, h: Ss.Here, +a: Nat) -> Data:
  match x h:
    case Ss.Fix{+y, _, _, _, _} Ss.Here{_, r, _, _, _}:
      {Hp.Regs.free(y, r) == a : Nat}

def Frame(+x: Ss.Fix, +h: Ss.Here, +a: Nat, +z: Maybe<&2, Gc.Tree>) -> Data:
  Gc.And(Ds.Here.spare(x, h), Gc.And(Ds.Here.past(h, a), Gc.And(Here.free(x, h, a), Here.next(h, z))))

def frame.spare(-x: Ss.Fix, -h: Ss.Here, -a: Nat, -z: Maybe<&2, Gc.Tree>, f: Frame(x, h, a, z)) -> Ds.Here.spare(x, h):
  (s, _) = f
  s

def frame.past(-x: Ss.Fix, -h: Ss.Here, -a: Nat, -z: Maybe<&2, Gc.Tree>, f: Frame(x, h, a, z)) -> Ds.Here.past(h, a):
  (_, (p, _)) = f
  p

def frame.free(-x: Ss.Fix, -h: Ss.Here, -a: Nat, -z: Maybe<&2, Gc.Tree>, f: Frame(x, h, a, z)) -> Here.free(x, h, a):
  (_, (_, (e, _))) = f
  e

def frame.next(-x: Ss.Fix, -h: Ss.Here, -a: Nat, -z: Maybe<&2, Gc.Tree>, f: Frame(x, h, a, z)) -> Here.next(h, z):
  (_, (_, (_, n))) = f
  n

def next.keep(z: Maybe<&2, Gc.Tree>, +m: List<&2, Nt.Wd>, r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +n: List<&2, Nt.Wd>, +e: Nat, +i: Hp.Eng, +keep: Hp.Keeps(m, new, old, n, new, old), h: Here.next(Ss.Here{m, r, g, new, old}, z)) ->
  Here.next(Ss.Here{n, Hp.Regs.ended(r, e), i, new, old}, z):
  match z r:
    case Some{+t} Gc.Regs{_, _, _, _, _, _, _, +next}:
      Hp.keep(t, m, new, old, n, new, old, keep, next, h)
    case None{} Gc.Regs{_, _, _, _, _, _, _, _}:
      Unit{}

def spare.keep(+y: Rt.Layout, r: Gc.Regs, -e: Nat, h: Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r))) -> Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(Hp.Regs.ended(r, e))), Hp.Regs.most(y, Hp.Regs.ended(r, e))):
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      h

def past.keep(r: Gc.Regs, -e: Nat, +a: Nat, h: Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), a)) -> Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(Hp.Regs.ended(r, e))), a):
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      h

# LEMMA: all this is so in a later heap
def later.frame(x: Ss.Fix, h: Ss.Here, +k: Ss.Here, +a: Nat, +z: Maybe<&2, Gc.Tree>, later: Later(h, k), f: Frame(x, h, a, z)) -> Frame(x, k, a, z):
  match x h later f:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old} Tuple{+n, Tuple{+e, Tuple{+i, Tuple{ek, +keep}}}} Tuple{s, Tuple{p, Tuple{ef, nx}}}:
      %Equal.sym(Ss.Here, k, Ss.Here{n, Hp.Regs.ended(r, e), i, new, old}, ek) : Frame(Ss.Fix{y, q, max, st, ps}, _, a, z)
      (spare.keep(y, r, e, s), (past.keep(r, e, a, p), (Equal.trans(Nat, Hp.Regs.free(y, Hp.Regs.ended(r, e)), Hp.Regs.free(y, r), a, ended.free(y, r, e), ef), next.keep(z, m, r, g, new, old, n, e, i, keep, nx))))

# The bytes
# ---------

# the words of the bytes bs are below the address end
def Bound(bs: List<&2, Word(8n)>, +a: Nat, +end: Nat) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{_, rest}:
      Gc.Le(Nat.add(Nt.Byte.words(1n+By.len(rest)), a), end)

# they are in the memory from the address a on
def Here.bytes(h: Ss.Here, +a: Nat, +bs: List<&2, Word(8n)>) -> Data:
  match h:
    case Ss.Here{+m, r, _, _, _}:
      Gc.And(By.words(bs, m, a), Bound(bs, a, Gc.Regs.end(r)))

def bytes.with(h: Ss.Here, +m: List<&2, Nt.Wd>, +a: Nat, +bs: List<&2, Word(8n)>, keeps: Ds.Here.keeps(h, m, a, Nt.Byte.words(By.len(bs))), b: Here.bytes(h, a, bs)) -> Here.bytes(Ds.Here.with(h, m), a, bs):
  match h keeps b:
    case Ss.Here{+m0, +r, _, _, _} Tuple{_, same} Tuple{ws, bound}:
      (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(Nt.Byte.words(By.len(bs)), m, a), Hp.Mem.words(Nt.Byte.words(By.len(bs)), m0, a), Nt.Bytes.words(bs), same, ws), bound)

def live.with(x: Ss.Fix, h: Ss.Here, -m: List<&2, Nt.Wd>, live: Ss.Here.live(x, h)) -> Ss.Here.live(x, Ds.Here.with(h, m)):
  match x h:
    case Ss.Fix{_, _, _, _, _} Ss.Here{_, _, _, _, _}:
      live
