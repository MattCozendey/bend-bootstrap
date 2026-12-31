# lanes: the memory that the way back leaves
# ==========================================
#
# After Back.go of ../../Machine/group.bend nobody needs a cell but those of the checkpoint. So the memory of the state then has the kept words of the checkpoint, from the start o of the old space on, and before it only: the word f of the
# arrays, the bottom frame, and the two words by which a collection sees which frames the lane watches (none) and how many words it may keep. Of all other words it says nothing (raw), whatever the lanes left there.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ../../Model/shared/memory.bend as Mm
import ../../Link/proofs/rel.bend as Lr
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_ground.bend as Eg

def Raws(n: Nat, ws: H.Mem()) -> H.Mem():
  match n:
    case 0n:
      ws
    case 1n+p:
      Con{Nt.Wd.raw{Nil{}}, Raws(p, ws)}

# k words from the word o on, and those before it
def Words(+f: Nt.Wd, +o: Nat, +k: Nat, +m: H.Mem()) -> H.Mem():
  Con{Nt.Wd.raw{Nil{}}, Con{f, Con{Nt.Mem.get(m, 2n), Con{Nt.Mem.get(m, 3n), Raws(60n, Con{Nt.Wd.num{0n}, Raws(958n, Con{Nt.Wd.num{24n}, Raws(Nat.sub(o, 1024n), Hp.Mem.words(k, m, o))})})}}}}

# The kept words
# --------------

def Ws() -> Data:
  List<&2, Nt.Wd>

def drop(n: Nat, +w: Nt.Wd, +rest: H.Mem(), +a: Nat) -> {Hp.Mem.words(n, Con{w, rest}, 1n+a) == Hp.Mem.words(n, rest, a) : Ws()}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Ws(), Ws(), z => Con{Nt.Mem.get(rest, a), z}, Hp.Mem.words(p, Con{w, rest}, 2n+a), Hp.Mem.words(p, rest, 1n+a), drop(p, w, rest, 1n+a))

def drops(p: Nat, +n: Nat, +rest: H.Mem(), +a: Nat) -> {Hp.Mem.words(n, Raws(p, rest), Nat.add(p, a)) == Hp.Mem.words(n, rest, a) : Ws()}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.trans(Ws(), Hp.Mem.words(n, Con{Nt.Wd.raw{Nil{}}, Raws(q, rest)}, 1n+Nat.add(q, a)), Hp.Mem.words(n, Raws(q, rest), Nat.add(q, a)), Hp.Mem.words(n, rest, a), drop(n, Nt.Wd.raw{Nil{}}, Raws(q, rest), Nat.add(q, a)), drops(q, n, rest, a))

def self(k: Nat, +m: H.Mem(), +o: Nat) -> {Hp.Mem.words(k, Hp.Mem.words(k, m, o), 0n) == Hp.Mem.words(k, m, o) : Ws()}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Ws(), Ws(), z => Con{Nt.Mem.get(m, o), z}, Hp.Mem.words(p, Con{Nt.Mem.get(m, o), Hp.Mem.words(p, m, 1n+o)}, 1n), Hp.Mem.words(p, m, 1n+o),
        Equal.trans(Ws(), Hp.Mem.words(p, Con{Nt.Mem.get(m, o), Hp.Mem.words(p, m, 1n+o)}, 1n), Hp.Mem.words(p, Hp.Mem.words(p, m, 1n+o), 0n), Hp.Mem.words(p, m, 1n+o), drop(p, Nt.Mem.get(m, o), Hp.Mem.words(p, m, 1n+o), 0n), self(p, m, 1n+o)))

def Part1(+o: Nat, +k: Nat, +m: H.Mem()) -> H.Mem():
  Raws(Nat.sub(o, 1024n), Hp.Mem.words(k, m, o))

def Part2(+o: Nat, +k: Nat, +m: H.Mem()) -> H.Mem():
  Raws(958n, Con{Nt.Wd.num{24n}, Part1(o, k, m)})

def Part3(+o: Nat, +k: Nat, +m: H.Mem()) -> H.Mem():
  Raws(60n, Con{Nt.Wd.num{0n}, Part2(o, k, m)})

def gap(+o: Nat, +l: Gc.Le(1024n, o)) -> {Nat.add(1024n, Nat.sub(o, 1024n)) == o : Nat}:
  K.le.sub(1024n, o, l)

# LEMMA kept: the words of the checkpoint are there
def kept(+f: Nt.Wd, +o: Nat, +k: Nat, +m: H.Mem(), +l: Gc.Le(1024n, o)) -> {Hp.Mem.words(k, Words(f, o, k, m), o) == Hp.Mem.words(k, m, o) : Ws()}:
  +g = Nat.sub(o, 1024n)
  +end = Hp.Mem.words(k, m, o)
  +w0 = {Nt.Wd.raw{Nil{}} : Nt.Wd}
  +p3 = Part3(o, k, m)
  +p2 = Part2(o, k, m)
  +p1 = Part1(o, k, m)
  +e1 = {Equal.trans(Ws(), Hp.Mem.words(k, p1, g), Hp.Mem.words(k, end, 0n), end, (%K.add.zero(g) : {Hp.Mem.words(k, p1, _) == Hp.Mem.words(k, end, 0n) : Ws()}; drops(g, k, end, 0n)), self(k, m, o)) : {Hp.Mem.words(k, p1, g) == end : Ws()}}
  +e2 = {Equal.trans(Ws(), Hp.Mem.words(k, p2, Nat.add(958n, 1n+g)), Hp.Mem.words(k, Con{Nt.Wd.num{24n}, p1}, 1n+g), end, drops(958n, k, Con{Nt.Wd.num{24n}, p1}, 1n+g), Equal.trans(Ws(), Hp.Mem.words(k, Con{Nt.Wd.num{24n}, p1}, 1n+g), Hp.Mem.words(k, p1, g), end, drop(k, Nt.Wd.num{24n}, p1, g), e1)) : {Hp.Mem.words(k, p2, Nat.add(959n, g)) == end : Ws()}}
  +e3 = {Equal.trans(Ws(), Hp.Mem.words(k, p3, Nat.add(60n, Nat.add(960n, g))), Hp.Mem.words(k, Con{Nt.Wd.num{0n}, p2}, Nat.add(960n, g)), end, drops(60n, k, Con{Nt.Wd.num{0n}, p2}, Nat.add(960n, g)), Equal.trans(Ws(), Hp.Mem.words(k, Con{Nt.Wd.num{0n}, p2}, Nat.add(960n, g)), Hp.Mem.words(k, p2, Nat.add(959n, g)), end, drop(k, Nt.Wd.num{0n}, p2, Nat.add(959n, g)), e2)) : {Hp.Mem.words(k, p3, Nat.add(1020n, g)) == end : Ws()}}
  +a3 = {Con{Nt.Mem.get(m, 3n), p3} : H.Mem()}
  +a2 = {Con{Nt.Mem.get(m, 2n), a3} : H.Mem()}
  +a1 = {Con{f, a2} : H.Mem()}
  +e = {Equal.trans(Ws(), Hp.Mem.words(k, Con{w0, a1}, Nat.add(1024n, g)), Hp.Mem.words(k, a1, Nat.add(1023n, g)), end, drop(k, w0, a1, Nat.add(1023n, g)),
    Equal.trans(Ws(), Hp.Mem.words(k, a1, Nat.add(1023n, g)), Hp.Mem.words(k, a2, Nat.add(1022n, g)), end, drop(k, f, a2, Nat.add(1022n, g)),
      Equal.trans(Ws(), Hp.Mem.words(k, a2, Nat.add(1022n, g)), Hp.Mem.words(k, a3, Nat.add(1021n, g)), end, drop(k, Nt.Mem.get(m, 2n), a3, Nat.add(1021n, g)),
        Equal.trans(Ws(), Hp.Mem.words(k, a3, Nat.add(1021n, g)), Hp.Mem.words(k, p3, Nat.add(1020n, g)), end, drop(k, Nt.Mem.get(m, 3n), p3, Nat.add(1020n, g)), e3)))) : {Hp.Mem.words(k, Words(f, o, k, m), Nat.add(1024n, g)) == end : Ws()}}
  %gap(o, l) : {Hp.Mem.words(k, Words(f, o, k, m), _) == end : Ws()}
  e

# LEMMA part: and each part of them
def part(+j: Nat, +f: Nt.Wd, +o: Nat, +k: Nat, +m: H.Mem(), +a: Nat, +l: Gc.Le(1024n, o), +oa: Gc.Le(o, a), +ja: Gc.Le(Nat.add(j, a), Nat.add(k, o))) -> {Hp.Mem.words(j, Words(f, o, k, m), a) == Hp.Mem.words(j, m, a) : Ws()}:
  Eg.part(j, k, m, Words(f, o, k, m), o, a, kept(f, o, k, m, l), oa, ja)

def low(+f: Nt.Wd, +o: Nat, +k: Nat, +m: H.Mem()) -> {Hp.Mem.words(2n, Words(f, o, k, m), 2n) == Hp.Mem.words(2n, m, 2n) : Ws()}:
  {==}

def count(+f: Nt.Wd, +o: Nat, +k: Nat, +m: H.Mem()) -> {Nt.Mem.get(Words(f, o, k, m), 64n) == Nt.Wd.num{0n} : Nt.Wd}:
  {==}

def most(+f: Nt.Wd, +o: Nat, +k: Nat, +m: H.Mem()) -> {Nt.Mem.get(Words(f, o, k, m), 1023n) == Nt.Wd.num{24n} : Nt.Wd}:
  {==}

# The words of the buffer
# -----------------------

def fill(k: Nat, +nn: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +q: Nat, +i: Nat, +rest: H.Mem(), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Gc.Le(Nat.add(k, i), Q.times2(13n, q)), h: Lw.Words(rest, nn, ms, v, 1, Nat.add(k, i))) -> Lw.Words(Raws(k, rest), nn, ms, v, 1, i):
  match k:
    case 0n:
      h
    case 1n+(+p):
      (Wa.blank(nn, ms, v, q, i, fq, pg, K.le.trans(1n+i, 1n+Nat.add(p, i), Q.times2(13n, q), K.le.right(p, i), le)),
        fill(p, nn, ms, v, q, 1n+i, rest, fq, pg, Wa.up(z => Gc.Le(z, Q.times2(13n, q)), p, i, le), Wa.up(z => Lw.Words(rest, nn, ms, v, 1, z), p, i, h)))

# LEMMA words: the buffer has this memory. q: its pages
def words(+nn: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +q: Nat, +f: Nt.Wd, +o: Nat, +k: Nat, +m: H.Mem(), +l: Gc.Le(1024n, o), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Gc.Le(o, Q.times2(13n, q)), hf: Lw.Has(nn, ms, f, v, 1, 1n), h2: Lw.Has(nn, ms, Nt.Mem.get(m, 2n), v, 1, 2n), h3: Lw.Has(nn, ms, Nt.Mem.get(m, 3n), v, 1, 3n),
  h64: Lw.Has(nn, ms, Nt.Wd.num{0n}, v, 1, 64n), h23: Lw.Has(nn, ms, Nt.Wd.num{24n}, v, 1, 1023n), hk: Lw.Words(Hp.Mem.words(k, m, o), nn, ms, v, 1, o)) -> Lw.Words(Words(f, o, k, m), nn, ms, v, 1, 0n):
  +g = Nat.sub(o, 1024n)
  +lt = {K.le.trans(1024n, o, Q.times2(13n, q), l, le) : Gc.Le(1024n, Q.times2(13n, q))}
  +go = {Equal.trans(Nat, Nat.add(g, 1024n), Nat.add(1024n, g), o, K.add.comm(g, 1024n), gap(o, l)) : {Nat.add(g, 1024n) == o : Nat}}
  +eg = {Equal.sym(Nat, Nat.add(g, 1024n), o, go) : {o == Nat.add(g, 1024n) : Nat}}
  (Wa.blank(nn, ms, v, q, 0n, fq, pg, K.le.trans(1n, 1024n, Q.times2(13n, q), {==}, lt)), (hf, (h2, (h3,
    fill(60n, nn, ms, v, q, 4n, Con{Nt.Wd.num{0n}, Part2(o, k, m)}, fq, pg, K.le.trans(64n, 1024n, Q.times2(13n, q), {==}, lt), (h64,
      fill(958n, nn, ms, v, q, 65n, Con{Nt.Wd.num{24n}, Part1(o, k, m)}, fq, pg, K.le.trans(1023n, 1024n, Q.times2(13n, q), {==}, lt), (h23,
        fill(g, nn, ms, v, q, 1024n, Hp.Mem.words(k, m, o), fq, pg, (%eg : Gc.Le(_, Q.times2(13n, q)); le), (%eg : Lw.Words(Hp.Mem.words(k, m, o), nn, ms, v, 1, _); hk))))))))))
