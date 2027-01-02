# selection: the heap while the bytes of an output are written
# ============================================================
#
# Rt.output makes no cell. It writes past the cells, and the memory may grow. So a later heap
# has the same cells and registers, but for the end of the memory.

import Base
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./turn_bytes.bend as By
import ./done_spec.bend as Ds

# Registers
# ---------

def ended.self(r: Gc.Regs) -> {r == Hp.Regs.ended(r, Gc.Regs.end(r)) : Gc.Regs}:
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
      Hp.Ex(List<&2, Nt.Wd>, n => Hp.Ex(Nat, e => Hp.Ex(Hp.Eng, i => Gc.And({k == Ss.Here{n, Hp.Regs.ended(r, e), i, new, old} : Ss.Here}, Ah.Keeps(m, new, old, n, new, old)))))

def later.same(h: Ss.Here, +m: List<&2, Nt.Wd>, -a: Nat, -k: Nat, keeps: Ds.Here.keeps(h, m, a, k)) -> Later(h, Ds.Here.with(h, m)):
  match h keeps:
    case Ss.Here{_, +r, +g, +new, +old} Tuple{keep, _}:
      (m, (Gc.Regs.end(r), (g, (Equal.cong(Gc.Regs, Ss.Here, s => Ss.Here{m, s, g, new, old}, r, Hp.Regs.ended(r, Gc.Regs.end(r)), ended.self(r)), keep))))

def later.trans(h: Ss.Here, +k: Ss.Here, +j: Ss.Here, one: Later(h, k), two: Later(k, j)) -> Later(h, j):
  match h one:
    case Ss.Here{+m, +r, +g, +new, +old} Tuple{+n, Tuple{+e, Tuple{+i, Tuple{ek, +keep}}}}:
      {\{Tuple: +n2 => \{Tuple: +e2 => \{Tuple: +i2 => \{Tuple: ej => +keep2 => (n2, (e2, (i2, ((%{\{Gc.Regs: _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @r2: Gc.Regs -> {Hp.Regs.ended(Hp.Regs.ended(r2, e), e2) == Hp.Regs.ended(r2, e2) : Gc.Regs}}(r) : {j == Ss.Here{n2, _, i2, new, old} : Ss.Here}; ej), Ah.keeps.trans(m, new, old, n, new, old, n2, new, old, keep, keep2))))); \{}}; \{}}; \{}}; \{}} : @two2: Later(Ss.Here{n, Hp.Regs.ended(r, e), i, new, old}, j) -> Later(Ss.Here{m, r, g, new, old}, j)}((%ek : Later(_, j); two))

# a word holds the same tree
def later.holds(h: Ss.Here, +k: Ss.Here, +z: Gc.Tree, +w: Nt.Wd, later: Later(h, k), +holds: Ss.Here.holds(h, z, w)) -> Ss.Here.holds(k, z, w):
  match h later:
    case Ss.Here{+m, +r, _, +new, +old} Tuple{+n, Tuple{+e, Tuple{+i, Tuple{ek, +keep}}}}:
      %Equal.sym(Ss.Here, k, Ss.Here{n, Hp.Regs.ended(r, e), i, new, old}, ek) : Ss.Here.holds(_, z, w)
      Ah.keep(z, m, new, old, n, new, old, keep, w, holds)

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

# LEMMA: all this is so in a later heap
def later.frame(x: Ss.Fix, h: Ss.Here, +k: Ss.Here, +a: Nat, +z: Maybe<&2, Gc.Tree>, later: Later(h, k), f: Frame(x, h, a, z)) -> Frame(x, k, a, z):
  match x h later f:
    case Ss.Fix{+y, _, _, _, _} Ss.Here{+m, +r, +g, +new, +old} Tuple{+n, Tuple{+e, Tuple{+i, Tuple{ek, +keep}}}} Tuple{s, Tuple{p, Tuple{ef, nx}}}:
      %Equal.sym(Ss.Here, k, Ss.Here{n, Hp.Regs.ended(r, e), i, new, old}, ek) : Frame(x, _, a, z)
      ({\{Gc.Regs: _ => _ => _ => _ => _ => _ => _ => _ => h3 => h3; \{}} : @r3: Gc.Regs -> @h3: Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r3)), Hp.Regs.most(y, r3)) -> Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(Hp.Regs.ended(r3, e))), Hp.Regs.most(y, Hp.Regs.ended(r3, e)))}(r, s), ({\{Gc.Regs: _ => _ => _ => _ => _ => _ => _ => _ => h4 => h4; \{}} : @r4: Gc.Regs -> @h4: Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r4)), a) -> Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(Hp.Regs.ended(r4, e))), a)}(r, p), (Equal.trans(Nat, Hp.Regs.free(y, Hp.Regs.ended(r, e)), Hp.Regs.free(y, r), a, ended.free(y, r, e), ef), {\{Some: +t => \{Gc.Regs: _ => _ => _ => _ => _ => _ => _ => +next => h2 => Ah.keep(t, m, new, old, n, new, old, keep, next, h2); \{}}; \{None: \{Gc.Regs: _ => _ => _ => _ => _ => _ => _ => _ => h2 => Unit{}; \{}}; \{}}} : @z2: Maybe<&2, Gc.Tree> -> @r2: Gc.Regs -> @h2: Here.next(Ss.Here{m, r2, g, new, old}, z2) -> Here.next(Ss.Here{n, Hp.Regs.ended(r2, e), i, new, old}, z2)}(z, r, nx))))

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
    case Ss.Here{+m0, _, _, _, _} Tuple{_, Tuple{same, _}} Tuple{ws, bound}:
      (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(Nt.Byte.words(By.len(bs)), m, a), Hp.Mem.words(Nt.Byte.words(By.len(bs)), m0, a), Nt.Bytes.words(bs), same, ws), bound)

def live.with(x: Ss.Fix, h: Ss.Here, +m: List<&2, Nt.Wd>, -a: Nat, -k: Nat, keeps: Ds.Here.keeps(h, m, a, k), live: Ss.Here.live(x, h)) -> Ss.Here.live(x, Ds.Here.with(h, m)):
  match h keeps:
    case Ss.Here{m0, r, g, new, old} Tuple{_, Tuple{_, flats}}:
      Sh.flats.in(x, m0, m, r, g, new, old, live, flats)
