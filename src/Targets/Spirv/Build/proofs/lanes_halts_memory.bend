# The memory of the first lane at a stop
# ======================================
#
# The words of the checkpoint are in the cells of the state, and all other words of the lane are in the memory that the lane has. Over is one memory with both. The buffer has all its words (words), what the two memories have the same
# stays (stay), and the rest is as in the memory of the lane (apart).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_list.bend as Gl
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_tidy.bend as Ti
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Gw
import ../../../../Compiler/Runtime/proofs/lane_rooted.bend as Ro
import ../../Link/proofs/rel.bend as Lr
import ../../Model/shared/memory.bend as Mm
import ./lanes_words.bend as Lw
import ./lanes_now.bend as N
import ./lanes_watch.bend as Wa

def Mem() -> Data:
  List<&2, Nt.Wd>

# k words of c from the word o on, and the rest of m
def Over(+m: Mem(), +c: Mem(), +o: Nat, +k: Nat) -> Mem():
  Nt.Mem.put(Hp.Mem.words(k, c, o), m, o)

# The buffer
# ----------

# the memory has the words below far
def Reaches(+v: Mm.Buffers, +far: Nat) -> Data:
  Hp.Ex(Nat, q => Gc.And(Wa.Fits16(q), Gc.And(Wa.Pages(v, q), Gc.Le(far, Q.times2(13n, q)))))

def put.words(vs: Mem(), +a: Nat, +m: Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Gc.Le(Nat.add(List.length(&2, Nt.Wd, vs), a), Q.times2(13n, q)), +h: Lw.Words(m, n, ms, v, 1, 0n), g: Lw.Words(vs, n, ms, v, 1, a)) -> Lw.Words(Nt.Mem.put(vs, m, a), n, ms, v, 1, 0n):
  match vs g:
    case Nil{} _:
      h
    case Con{+w, +rest} Tuple{+x, r}:
      +l1 = {(%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, rest), 1n+a), 1n+Nat.add(List.length(&2, Nt.Wd, rest), a), K.add.succ(List.length(&2, Nt.Wd, rest), a)) : Gc.Le(_, Q.times2(13n, q)); le) : Gc.Le(Nat.add(List.length(&2, Nt.Wd, rest), 1n+a), Q.times2(13n, q))}
      put.words(rest, 1n+a, Nt.Wds.set(m, a, w), n, ms, v, q, fq, pg, l1,
        Wa.put(m, a, n, ms, Nil{}, v, q, w, Unit{}, fq, pg, Unit{}, K.le.trans(1n+a, Nat.add(List.length(&2, Nt.Wd, rest), 1n+a), Q.times2(13n, q), L.le.up(List.length(&2, Nt.Wd, rest), 1n+a), l1), x, h), r)

def words.to(+m: Mem(), +c: Mem(), +o: Nat, +k: Nat, +far: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +kf: Gc.Le(Nat.add(k, o), far), r: Reaches(v, far), +h: Lw.Words(m, n, ms, v, 1, 0n), g: Lw.Words(Hp.Mem.words(k, c, o), n, ms, v, 1, o)) -> Lw.Words(Over(m, c, o, k), n, ms, v, 1, 0n):
  match r:
    case Tuple{+q, Tuple{+fq, Tuple{+pg, +le}}}:
      put.words(Hp.Mem.words(k, c, o), o, m, n, ms, v, q, fq, pg, (%Equal.sym(Nat, List.length(&2, Nt.Wd, Hp.Mem.words(k, c, o)), k, Gl.len.words(k, c, o)) : Gc.Le(Nat.add(_, o), Q.times2(13n, q)); K.le.trans(Nat.add(k, o), far, Q.times2(13n, q), kf, le)), h, g)

# LEMMA
def words(+m: Mem(), +c: Mem(), +o: Nat, +k: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +r: Reaches(v, Nat.add(k, o)), +h: Lw.Words(m, n, ms, v, 1, 0n), g: Lw.Words(Hp.Mem.words(k, c, o), n, ms, v, 1, o)) -> Lw.Words(Over(m, c, o, k), n, ms, v, 1, 0n):
  words.to(m, c, o, k, Nat.add(k, o), n, ms, v, K.le.refl(Nat.add(k, o)), r, h, g)

# One word
# --------

# LEMMA
def inner(+m: Mem(), +c: Mem(), +o: Nat, +k: Nat) -> {Hp.Mem.words(k, Over(m, c, o, k), o) == Hp.Mem.words(k, c, o) : Mem()}:
  Gl.words.put(k, c, o, m, o)

def One(+m: Mem(), +c: Mem(), +o: Nat, +k: Nat, +i: Nat) -> Data:
  Gc.Alt({Nt.Mem.get(Over(m, c, o, k), i) == Nt.Mem.get(m, i) : Nt.Wd}, {Nt.Mem.get(Over(m, c, o, k), i) == Nt.Mem.get(c, i) : Nt.Wd})

def one.up(b: Bool, +m: Mem(), +c: Mem(), +o: Nat, +k: Nat, +j: Nat, +e: {Nat.is_le(1n+j, k) == b : Bool}) -> One(m, c, o, k, Nat.add(j, o)):
  match b e:
    case True{} e1:
      Inr{Ti.word.same(k, j, o, Over(m, c, o, k), c, e1, inner(m, c, o, k))}
    case False{} e0:
      Inl{Ro.get.high(Hp.Mem.words(k, c, o), m, o, Nat.add(j, o), (%Equal.sym(Nat, List.length(&2, Nt.Wd, Hp.Mem.words(k, c, o)), k, Gl.len.words(k, c, o)) : Gc.Le(Nat.add(_, o), Nat.add(j, o)); L.le.right(k, j, o, Dv.le.less(j, k, e0))))}

def one.at(b: Bool, +m: Mem(), +c: Mem(), +o: Nat, +k: Nat, +i: Nat, +e: {Nat.is_le(1n+i, o) == b : Bool}) -> One(m, c, o, k, i):
  match b e:
    case True{} e1:
      Inl{M.get.low(Hp.Mem.words(k, c, o), m, o, i, e1)}
    case False{} e0:
      +q = {Equal.trans(Nat, Nat.add(Nat.sub(i, o), o), Nat.add(o, Nat.sub(i, o)), i, K.add.comm(Nat.sub(i, o), o), K.le.sub(o, i, Dv.le.less(i, o, e0))) : {Nat.add(Nat.sub(i, o), o) == i : Nat}}
      %q : One(m, c, o, k, _)
      one.up(Nat.is_le(1n+Nat.sub(i, o), k), m, c, o, k, Nat.sub(i, o), {==})

def one.same(+m: Mem(), +c: Mem(), +o: Nat, +k: Nat, +i: Nat, +e: {Nt.Mem.get(m, i) == Nt.Mem.get(c, i) : Nt.Wd}, h: One(m, c, o, k, i)) -> {Nt.Mem.get(Over(m, c, o, k), i) == Nt.Mem.get(c, i) : Nt.Wd}:
  match h:
    case Inl{a}:
      Equal.trans(Nt.Wd, Nt.Mem.get(Over(m, c, o, k), i), Nt.Mem.get(m, i), Nt.Mem.get(c, i), a, e)
    case Inr{a}:
      a

# Places
# ------

def spot(n: Nat, +a: Nat, +m: Mem(), +c: Mem(), +o: Nat, +k: Nat, +e: {Hp.Mem.words(n, m, a) == Hp.Mem.words(n, c, a) : Mem()}) -> {Hp.Mem.words(n, Over(m, c, o, k), a) == Hp.Mem.words(n, c, a) : Mem()}:
  match n e:
    case 0n _:
      {==}
    case 1n+(+p) +e1:
      +hd = {Equal.cong(Mem(), Nt.Wd, ws => Nt.Mem.get(ws, 0n), Hp.Mem.words(1n+p, m, a), Hp.Mem.words(1n+p, c, a), e1) : {Nt.Mem.get(m, a) == Nt.Mem.get(c, a) : Nt.Wd}}
      +tl = {Equal.cong(Mem(), Mem(), ws => Kp.tail(ws), Hp.Mem.words(1n+p, m, a), Hp.Mem.words(1n+p, c, a), e1) : {Hp.Mem.words(p, m, 1n+a) == Hp.Mem.words(p, c, 1n+a) : Mem()}}
      %Equal.sym(Nt.Wd, Nt.Mem.get(Over(m, c, o, k), a), Nt.Mem.get(c, a), one.same(m, c, o, k, a, hd, one.at(Nat.is_le(1n+a, o), m, c, o, k, a, {==}))) : {Con{_, Hp.Mem.words(p, Over(m, c, o, k), 1n+a)} == Con{Nt.Mem.get(c, a), Hp.Mem.words(p, c, 1n+a)} : Mem()}
      %Equal.sym(Mem(), Hp.Mem.words(p, Over(m, c, o, k), 1n+a), Hp.Mem.words(p, c, 1n+a), spot(p, 1n+a, m, c, o, k, tl)) : {Con{Nt.Mem.get(c, a), _} == Con{Nt.Mem.get(c, a), Hp.Mem.words(p, c, 1n+a)} : Mem()}
      {==}

# LEMMA
def stay(ps: List<&2, Gc.Spot>, +m: Mem(), +c: Mem(), +o: Nat, +k: Nat, h: N.Stay(ps, m, c)) -> N.Stay(ps, Over(m, c, o, k), c):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{e, t}:
      (spot(n, a, m, c, o, k, e), stay(rest, m, c, o, k, t))

# LEMMA
def apart(ps: List<&2, Gc.Spot>, +m: Mem(), +c: Mem(), +o: Nat, +k: Nat, h: Hp.Spots.apart(ps, o, k)) -> Hp.Spots.same(ps, m, Over(m, c, o, k)):
  Gw.same.put(ps, m, Hp.Mem.words(k, c, o), o, (%Equal.sym(Nat, List.length(&2, Nt.Wd, Hp.Mem.words(k, c, o)), k, Gl.len.words(k, c, o)) : Hp.Spots.apart(ps, o, _); h))
