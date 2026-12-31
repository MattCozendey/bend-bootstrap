# done_later.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own_done.py

import Base
import ../sim_spec.bend as Ss
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./deep.bend as Dp9
import ./last.bend as Ls
import ./own_done_spec.bend as DsN
import ../done_later.bend as Me9
import ../done_spec.bend as Ds
import ./sim_spec.bend as SsQ
import ../turn_bytes.bend as By
import ./own_sim_heap.bend as ShN

def Later(+own9: Ls.Lane(), h: Ss.Here, +k: Ss.Here) -> Data:
  match h:
    case Ss.Here{+m, +r, _, +new, +old}:
      Hp.Ex(List<&2, Nt.Wd>, n => Hp.Ex(Nat, e => Hp.Ex(Hp.Eng, i => Gc.And({k == Ss.Here{n, Hp.Regs.ended(r, e), i, new, old} : Ss.Here}, Ow.Keeps(Ls.own(own9), m, new, old, n, new, old)))))

def later.same(+own9: Ls.Lane(), h: Ss.Here, +m: List<&2, Nt.Wd>, -a: Nat, -k: Nat, keeps: DsN.Here.keeps(Ls.deep(own9), h, m, a, k)) -> Later(own9, h, Ds.Here.with(h, m)):
  match h keeps:
    case Ss.Here{+m0, +r, +g, +new, +old} Tuple{keep, _}:
      (m, (Gc.Regs.end(r), (g, (Equal.cong(Gc.Regs, Ss.Here, s => Ss.Here{m, s, g, new, old}, r, Hp.Regs.ended(r, Gc.Regs.end(r)), Me9.ended.self(r)), keep))))

def later.on(+own9: Ls.Lane(), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +n: List<&2, Nt.Wd>, +e: Nat, +i: Hp.Eng, +j: Ss.Here, +g: Hp.Eng, +keep: Ow.Keeps(Ls.own(own9), m, new, old, n, new, old), two: Later(own9, Ss.Here{n, Hp.Regs.ended(r, e), i, new, old}, j)) ->
  Later(own9, Ss.Here{m, r, g, new, old}, j):
  match two:
    case Tuple{+n2, Tuple{+e2, Tuple{+i2, Tuple{ej, +keep2}}}}:
      (n2, (e2, (i2, ((%Me9.ended.twice(r, e, e2) : {j == Ss.Here{n2, _, i2, new, old} : Ss.Here}; ej), Ow.keeps.trans(Ls.own(own9), m, new, old, n, new, old, n2, new, old, keep, keep2)))))

def later.trans(+own9: Ls.Lane(), h: Ss.Here, +k: Ss.Here, +j: Ss.Here, one: Later(own9, h, k), two: Later(own9, k, j)) -> Later(own9, h, j):
  match h one:
    case Ss.Here{+m, +r, +g, +new, +old} Tuple{+n, Tuple{+e, Tuple{+i, Tuple{ek, +keep}}}}:
      later.on(own9, m, r, new, old, n, e, i, j, g, keep, (%ek : Later(own9, _, j); two))

def later.holds(+own9: Ls.Lane(), h: Ss.Here, +k: Ss.Here, +z: Gc.Tree, +w: Nt.Wd, later: Later(own9, h, k), +holds: SsQ.Here.holds(Ls.own(own9), h, z, w)) -> SsQ.Here.holds(Ls.own(own9), k, z, w):
  match h later:
    case Ss.Here{+m, +r, _, +new, +old} Tuple{+n, Tuple{+e, Tuple{+i, Tuple{ek, +keep}}}}:
      %Equal.sym(Ss.Here, k, Ss.Here{n, Hp.Regs.ended(r, e), i, new, old}, ek) : SsQ.Here.holds(Ls.own(own9), _, z, w)
      Ow.keep(Ls.own(own9), z, m, new, old, n, new, old, keep, w, holds)

def Here.next(+own9: Ls.Lane(), +h: Ss.Here, z: Maybe<&2, Gc.Tree>) -> Data:
  match z:
    case Some{t}:
      DsN.Here.next(Ls.deep(own9), h, t)
    case None{}:
      Unit

def Here.free(+own9: Ls.Lane(), x: Ss.Fix, h: Ss.Here, +a: Nat) -> Data:
  match x h:
    case Ss.Fix{+y, _, _, _, _} Ss.Here{_, r, _, _, _}:
      {Ls.Free(own9, r, y) == a : Nat}

def Frame(+own9: Ls.Lane(), +x: Ss.Fix, +h: Ss.Here, +a: Nat, +z: Maybe<&2, Gc.Tree>) -> Data:
  Gc.And(Ds.Here.spare(x, h), Gc.And(Ds.Here.past(h, a), Gc.And(Here.free(own9, x, h, a), Here.next(own9, h, z))))

def frame.spare(+own9: Ls.Lane(), -x: Ss.Fix, -h: Ss.Here, -a: Nat, -z: Maybe<&2, Gc.Tree>, f: Frame(own9, x, h, a, z)) -> Ds.Here.spare(x, h):
  (s, _) = f
  s

def frame.past(+own9: Ls.Lane(), -x: Ss.Fix, -h: Ss.Here, -a: Nat, -z: Maybe<&2, Gc.Tree>, f: Frame(own9, x, h, a, z)) -> Ds.Here.past(h, a):
  (_, (p, _)) = f
  p

def frame.free(+own9: Ls.Lane(), -x: Ss.Fix, -h: Ss.Here, -a: Nat, -z: Maybe<&2, Gc.Tree>, f: Frame(own9, x, h, a, z)) -> Here.free(own9, x, h, a):
  (_, (_, (e, _))) = f
  e

def next.keep(+own9: Ls.Lane(), z: Maybe<&2, Gc.Tree>, +m: List<&2, Nt.Wd>, r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +n: List<&2, Nt.Wd>, +e: Nat, +i: Hp.Eng, +keep: Ow.Keeps(Ls.own(own9), m, new, old, n, new, old), h: Here.next(own9, Ss.Here{m, r, g, new, old}, z)) ->
  Here.next(own9, Ss.Here{n, Hp.Regs.ended(r, e), i, new, old}, z):
  match z r:
    case Some{+t} Gc.Regs{_, _, _, _, _, _, _, +next}:
      Ow.keep(Ls.own(own9), t, m, new, old, n, new, old, keep, next, h)
    case None{} Gc.Regs{_, _, _, _, _, _, _, _}:
      Unit{}

def later.frame(+own9: Ls.Lane(), x: Ss.Fix, h: Ss.Here, +k: Ss.Here, +a: Nat, +z: Maybe<&2, Gc.Tree>, later: Later(own9, h, k), f: Frame(own9, x, h, a, z)) -> Frame(own9, x, k, a, z):
  match x h later f:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old} Tuple{+n, Tuple{+e, Tuple{+i, Tuple{ek, +keep}}}} Tuple{s, Tuple{p, Tuple{ef, nx}}}:
      %Equal.sym(Ss.Here, k, Ss.Here{n, Hp.Regs.ended(r, e), i, new, old}, ek) : Frame(own9, Ss.Fix{y, q, max, st, ps}, _, a, z)
      (Me9.spare.keep(y, r, e, s), (Me9.past.keep(r, e, a, p), (Equal.trans(Nat, Ls.Free(own9, Hp.Regs.ended(r, e), y), Ls.Free(own9, r, y), a, Ls.ended.free(own9, r, y, e), ef), next.keep(own9, z, m, r, g, new, old, n, e, i, keep, nx))))

def bytes.with(+own9: Ls.Lane(), h: Ss.Here, +m: List<&2, Nt.Wd>, +a: Nat, +bs: List<&2, Word(8n)>, keeps: DsN.Here.keeps(Ls.deep(own9), h, m, a, Nt.Byte.words(By.len(bs))), b: Me9.Here.bytes(h, a, bs)) -> Me9.Here.bytes(Ds.Here.with(h, m), a, bs):
  match h keeps b:
    case Ss.Here{+m0, +r, _, _, _} Tuple{_, Tuple{same, _}} Tuple{ws, bound}:
      (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(Nt.Byte.words(By.len(bs)), m, a), Hp.Mem.words(Nt.Byte.words(By.len(bs)), m0, a), Nt.Bytes.words(bs), same, ws), bound)

def live.with(+own9: Ls.Lane(), x: Ss.Fix, h: Ss.Here, +m: List<&2, Nt.Wd>, -a: Nat, -k: Nat, keeps: DsN.Here.keeps(Ls.deep(own9), h, m, a, k), live: Ls.Here.live(own9, x, h)) -> Ls.Here.live(own9, x, Ds.Here.with(h, m)):
  match h keeps:
    case Ss.Here{m0, r, g, new, old} Tuple{_, Tuple{_, flats}}:
      Ls.flats.in(own9, x, m0, m, r, g, new, old, live, flats)
