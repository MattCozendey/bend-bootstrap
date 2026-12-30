# Link: the host writes the input
# ===============================
#
# put: when the host writes bytes from the word j on, the memory of Wasm has the words that
# Native has then (Nt.State.write).

import Base
import ../../Model/shared/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/numop.bend as Q
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/memw.bend as Mw
import ../../shared/proofs/host.bend as Hs
import ./nums.bend as Nu
import ./rel.bend as Re
import ./state.bend as Sa
import ./writes.bend as Wr
import ./ins_put.bend as Ip

# Words
# -----

# the words m are in the memory mem of p pages
def Words(+m: Sa.Wds(), +mem: Mm.Wasm.Bytes(), +p: Nat, +n: Nu.Nums) -> Data:
  K.P2(Sa.Mems(m, 0n, mem, n), Sa.InMem(m, 0n, p))

def set.twice(ms: Sa.Wds(), i: Nat, +u: Nt.Wd, +w: Nt.Wd) -> {Nt.Wds.set(Nt.Wds.set(ms, i, u), i, w) == Nt.Wds.set(ms, i, w) : Sa.Wds()}:
  match ms i:
    case Nil{} 0n:
      {==}
    case Nil{} 1n++k:
      Equal.cong(Sa.Wds(), Sa.Wds(), l => Con{Nt.Wd.raw{Nil{}}, l}, Nt.Wds.set(Nt.Wds.set(Nil{}, k, u), k, w), Nt.Wds.set(Nil{}, k, w), set.twice(Nil{}, k, u, w))
    case Con{_, _} 0n:
      {==}
    case Con{+x, +rest} 1n++k:
      Equal.cong(Sa.Wds(), Sa.Wds(), l => Con{x, l}, Nt.Wds.set(Nt.Wds.set(rest, k, u), k, w), Nt.Wds.set(rest, k, w), set.twice(rest, k, u, w))

def get.set(ms: Sa.Wds(), i: Nat, +w: Nt.Wd) -> {Nt.Mem.get(Nt.Wds.set(ms, i, w), i) == w : Nt.Wd}:
  match ms i:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+k:
      get.set(Nil{}, k, w)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+k:
      get.set(rest, k, w)

# Bytes
# -----

# the byte b in a word whose word in Native is g: it becomes w
def byte(+b0: Bool, +b1: Bool, +b2: Bool, +g: Nt.Wd, +b: Word(8n), +w: Nt.Wd, +m: Sa.Wds(), +j: Nat, +p: Nat, +mem: Mm.Wasm.Bytes(), +n: Nu.Nums, +few: A.Few(p), +hj: A.Has(p, j), +l: {Nat.is_lt(Mw.place(b0, b1, b2), 8n) == True{} : Bool},
  +eg: {Nt.Mem.get(m, j) == g : Nt.Wd}, +e: {Nt.Raw.put(Mw.place(b0, b1, b2), g, b) == Some{w} : Maybe<&2, Nt.Wd>}, h: Words(m, mem, p, n)) -> Words(Nt.Wds.set(m, j, w), Hs.Put(A.Addr(b0, b1, b2, j), mem, b), p, n):
  (+h1, +h2) = h
  +v = A.Mem.word(j, mem)
  +i = Mw.place(b0, b1, b2)
  +old = {(%eg : Re.Is(n, _, H.hi(v), H.lo(v)); %K.add.zero(j) : Re.Is(n, Nt.Mem.get(m, j), H.hi(A.Mem.word(_, mem)), H.lo(A.Mem.word(_, mem))); Sa.mems.get(m, j, 0n, mem, n, h1) : Re.Is(n, g, H.hi(v), H.lo(v))) : Re.Is(n, g, H.hi(v), H.lo(v))}
  +new = {Ip.raw.new(i, g, b, w, n, v, l, old, e) : Re.Is(n, w, H.hi(Wr.New(b0, b1, b2, j, mem, b)), H.lo(Wr.New(b0, b1, b2, j, mem, b)))}
  %Equal.sym(Mm.Wasm.Bytes(), Hs.Put(A.Addr(b0, b1, b2, j), mem, b), A.Mem.byte.set(b0, b1, b2, j, mem, b), Hs.put.word(b0, b1, b2, j, mem, b)) : Words(Nt.Wds.set(m, j, w), _, p, n)
  ((%K.add.zero(j) : Sa.Mems(Nt.Wds.set(m, j, w), 0n, A.Mem.byte.set(b0, b1, b2, _, mem, b), n);
    Wr.mems.byte(m, j, 0n, p, mem, w, b, b0, b1, b2, n, few, (%Equal.sym(Nat, Nat.add(j, 0n), j, K.add.zero(j)) : A.Has(p, _); hj : A.Has(p, Nat.add(j, 0n))), h2, h1,
      (%Equal.sym(Nat, Nat.add(j, 0n), j, K.add.zero(j)) : Re.Is(n, w, H.hi(Wr.New(b0, b1, b2, _, mem, b)), H.lo(Wr.New(b0, b1, b2, _, mem, b))); new : Re.Is(n, w, H.hi(Wr.New(b0, b1, b2, Nat.add(j, 0n), mem, b)), H.lo(Wr.New(b0, b1, b2, Nat.add(j, 0n), mem, b)))))
    : Sa.Mems(Nt.Wds.set(m, j, w), 0n, A.Mem.byte.set(b0, b1, b2, j, mem, b), n)),
    Wr.set.in(m, j, w, p, h2, hj))

# the first byte of a word
def first(+b: Word(8n), +m: Sa.Wds(), +j: Nat, +p: Nat, +mem: Mm.Wasm.Bytes(), +n: Nu.Nums, +few: A.Few(p), +hj: A.Has(p, j), h: Words(m, mem, p, n)) -> Words(Nt.Wds.set(m, j, Nt.Wd.raw{[b]}), Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, b), p, n):
  byte(False{}, False{}, False{}, Nt.Mem.get(m, j), b, Nt.Wd.raw{[b]}, m, j, p, mem, n, few, hj, {==}, {==}, {==}, h)

# one more byte, after the bytes bs: then they are cs
def next(+b0: Bool, +b1: Bool, +b2: Bool, +bs: Re.Bs(), +cs: Re.Bs(), +b: Word(8n), +m: Sa.Wds(), +j: Nat, +p: Nat, +mem: Mm.Wasm.Bytes(), +n: Nu.Nums, +few: A.Few(p), +hj: A.Has(p, j), +l: {Nat.is_lt(Mw.place(b0, b1, b2), 8n) == True{} : Bool},
  +e: {Nt.Raw.put(Mw.place(b0, b1, b2), Nt.Wd.raw{bs}, b) == Some{Nt.Wd.raw{cs}} : Maybe<&2, Nt.Wd>}, h: Words(Nt.Wds.set(m, j, Nt.Wd.raw{bs}), mem, p, n)) ->
  Words(Nt.Wds.set(m, j, Nt.Wd.raw{cs}), Hs.Put(A.Addr(b0, b1, b2, j), mem, b), p, n):
  +w = {Nt.Wd.raw{cs} : Nt.Wd}
  %set.twice(m, j, Nt.Wd.raw{bs}, w) : Words(_, Hs.Put(A.Addr(b0, b1, b2, j), mem, b), p, n)
  byte(b0, b1, b2, Nt.Wd.raw{bs}, b, w, Nt.Wds.set(m, j, Nt.Wd.raw{bs}), j, p, mem, n, few, hj, l, get.set(m, j, Nt.Wd.raw{bs}), e, h)

# The input
# ---------

def put(xs: Re.Bs(), +j: Nat, +m: Sa.Wds(), +p: Nat, +mem: Mm.Wasm.Bytes(), +n: Nu.Nums, +few: A.Few(p), +l: {Nat.is_le(Nat.add(Nt.Byte.words(Hs.Len(xs)), j), A.Pages.words(p)) == True{} : Bool}, hw: Words(m, mem, p, n)) ->
  Words(Nt.Mem.put(Nt.Bytes.words(xs), m, j), Hs.Write(xs, Q.times2(3n, j), mem), p, n):
  match xs:
    case Nil{}:
      hw
    case Con{+a, Nil{}}:
      +hj = {K.le.lt(j, A.Pages.words(p), l) : A.Has(p, j)}
      first(a, m, j, p, mem, n, few, hj, hw)
    case Con{+a, Con{+b, Nil{}}}:
      +hj = {K.le.lt(j, A.Pages.words(p), l) : A.Has(p, j)}
      next(True{}, False{}, False{}, [a], [a, b], b, m, j, p, Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), n, few, hj, {==}, {==}, first(a, m, j, p, mem, n, few, hj, hw))
    case Con{+a, Con{+b, Con{+c, Nil{}}}}:
      +hj = {K.le.lt(j, A.Pages.words(p), l) : A.Has(p, j)}
      next(False{}, True{}, False{}, [a, b], [a, b, c], c, m, j, p, Hs.Put(A.Addr(True{}, False{}, False{}, j), Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), b), n, few, hj, {==}, {==}, next(True{}, False{}, False{}, [a], [a, b], b, m, j, p, Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), n, few, hj, {==}, {==}, first(a, m, j, p, mem, n, few, hj, hw)))
    case Con{+a, Con{+b, Con{+c, Con{+d, Nil{}}}}}:
      +hj = {K.le.lt(j, A.Pages.words(p), l) : A.Has(p, j)}
      next(True{}, True{}, False{}, [a, b, c], [a, b, c, d], d, m, j, p, Hs.Put(A.Addr(False{}, True{}, False{}, j), Hs.Put(A.Addr(True{}, False{}, False{}, j), Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), b), c), n, few, hj, {==}, {==}, next(False{}, True{}, False{}, [a, b], [a, b, c], c, m, j, p, Hs.Put(A.Addr(True{}, False{}, False{}, j), Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), b), n, few, hj, {==}, {==}, next(True{}, False{}, False{}, [a], [a, b], b, m, j, p, Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), n, few, hj, {==}, {==}, first(a, m, j, p, mem, n, few, hj, hw))))
    case Con{+a, Con{+b, Con{+c, Con{+d, Con{+e, Nil{}}}}}}:
      +hj = {K.le.lt(j, A.Pages.words(p), l) : A.Has(p, j)}
      next(False{}, False{}, True{}, [a, b, c, d], [a, b, c, d, e], e, m, j, p, Hs.Put(A.Addr(True{}, True{}, False{}, j), Hs.Put(A.Addr(False{}, True{}, False{}, j), Hs.Put(A.Addr(True{}, False{}, False{}, j), Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), b), c), d), n, few, hj, {==}, {==}, next(True{}, True{}, False{}, [a, b, c], [a, b, c, d], d, m, j, p, Hs.Put(A.Addr(False{}, True{}, False{}, j), Hs.Put(A.Addr(True{}, False{}, False{}, j), Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), b), c), n, few, hj, {==}, {==}, next(False{}, True{}, False{}, [a, b], [a, b, c], c, m, j, p, Hs.Put(A.Addr(True{}, False{}, False{}, j), Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), b), n, few, hj, {==}, {==}, next(True{}, False{}, False{}, [a], [a, b], b, m, j, p, Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), n, few, hj, {==}, {==}, first(a, m, j, p, mem, n, few, hj, hw)))))
    case Con{+a, Con{+b, Con{+c, Con{+d, Con{+e, Con{+f, Nil{}}}}}}}:
      +hj = {K.le.lt(j, A.Pages.words(p), l) : A.Has(p, j)}
      next(True{}, False{}, True{}, [a, b, c, d, e], [a, b, c, d, e, f], f, m, j, p, Hs.Put(A.Addr(False{}, False{}, True{}, j), Hs.Put(A.Addr(True{}, True{}, False{}, j), Hs.Put(A.Addr(False{}, True{}, False{}, j), Hs.Put(A.Addr(True{}, False{}, False{}, j), Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), b), c), d), e), n, few, hj, {==}, {==}, next(False{}, False{}, True{}, [a, b, c, d], [a, b, c, d, e], e, m, j, p, Hs.Put(A.Addr(True{}, True{}, False{}, j), Hs.Put(A.Addr(False{}, True{}, False{}, j), Hs.Put(A.Addr(True{}, False{}, False{}, j), Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), b), c), d), n, few, hj, {==}, {==}, next(True{}, True{}, False{}, [a, b, c], [a, b, c, d], d, m, j, p, Hs.Put(A.Addr(False{}, True{}, False{}, j), Hs.Put(A.Addr(True{}, False{}, False{}, j), Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), b), c), n, few, hj, {==}, {==}, next(False{}, True{}, False{}, [a, b], [a, b, c], c, m, j, p, Hs.Put(A.Addr(True{}, False{}, False{}, j), Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), b), n, few, hj, {==}, {==}, next(True{}, False{}, False{}, [a], [a, b], b, m, j, p, Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), n, few, hj, {==}, {==}, first(a, m, j, p, mem, n, few, hj, hw))))))
    case Con{+a, Con{+b, Con{+c, Con{+d, Con{+e, Con{+f, Con{+g, Nil{}}}}}}}}:
      +hj = {K.le.lt(j, A.Pages.words(p), l) : A.Has(p, j)}
      next(False{}, True{}, True{}, [a, b, c, d, e, f], [a, b, c, d, e, f, g], g, m, j, p, Hs.Put(A.Addr(True{}, False{}, True{}, j), Hs.Put(A.Addr(False{}, False{}, True{}, j), Hs.Put(A.Addr(True{}, True{}, False{}, j), Hs.Put(A.Addr(False{}, True{}, False{}, j), Hs.Put(A.Addr(True{}, False{}, False{}, j), Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), b), c), d), e), f), n, few, hj, {==}, {==}, next(True{}, False{}, True{}, [a, b, c, d, e], [a, b, c, d, e, f], f, m, j, p, Hs.Put(A.Addr(False{}, False{}, True{}, j), Hs.Put(A.Addr(True{}, True{}, False{}, j), Hs.Put(A.Addr(False{}, True{}, False{}, j), Hs.Put(A.Addr(True{}, False{}, False{}, j), Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), b), c), d), e), n, few, hj, {==}, {==}, next(False{}, False{}, True{}, [a, b, c, d], [a, b, c, d, e], e, m, j, p, Hs.Put(A.Addr(True{}, True{}, False{}, j), Hs.Put(A.Addr(False{}, True{}, False{}, j), Hs.Put(A.Addr(True{}, False{}, False{}, j), Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), b), c), d), n, few, hj, {==}, {==}, next(True{}, True{}, False{}, [a, b, c], [a, b, c, d], d, m, j, p, Hs.Put(A.Addr(False{}, True{}, False{}, j), Hs.Put(A.Addr(True{}, False{}, False{}, j), Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), b), c), n, few, hj, {==}, {==}, next(False{}, True{}, False{}, [a, b], [a, b, c], c, m, j, p, Hs.Put(A.Addr(True{}, False{}, False{}, j), Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), b), n, few, hj, {==}, {==}, next(True{}, False{}, False{}, [a], [a, b], b, m, j, p, Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), n, few, hj, {==}, {==}, first(a, m, j, p, mem, n, few, hj, hw)))))))
    case Con{+a, Con{+b, Con{+c, Con{+d, Con{+e, Con{+f, Con{+g, Con{+h, +rest}}}}}}}}:
      +hj = {K.le.lt(j, A.Pages.words(p), K.le.trans(1n+j, 1n+Nat.add(Nt.Byte.words(Hs.Len(rest)), j), A.Pages.words(p), Hs.up(Nt.Byte.words(Hs.Len(rest)), j), l)) : A.Has(p, j)}
      put(rest, 1n+j, Nt.Wds.set(m, j, Nt.Wd.raw{[a, b, c, d, e, f, g, h]}), p, Hs.Put(A.Addr(True{}, True{}, True{}, j), Hs.Put(A.Addr(False{}, True{}, True{}, j), Hs.Put(A.Addr(True{}, False{}, True{}, j), Hs.Put(A.Addr(False{}, False{}, True{}, j), Hs.Put(A.Addr(True{}, True{}, False{}, j), Hs.Put(A.Addr(False{}, True{}, False{}, j), Hs.Put(A.Addr(True{}, False{}, False{}, j), Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), b), c), d), e), f), g), h), n, few,
        (%Equal.sym(Nat, Nat.add(Nt.Byte.words(Hs.Len(rest)), 1n+j), 1n+Nat.add(Nt.Byte.words(Hs.Len(rest)), j), K.add.succ(Nt.Byte.words(Hs.Len(rest)), j)) : {Nat.is_le(_, A.Pages.words(p)) == True{} : Bool}; l : {Nat.is_le(Nat.add(Nt.Byte.words(Hs.Len(rest)), 1n+j), A.Pages.words(p)) == True{} : Bool}),
        next(True{}, True{}, True{}, [a, b, c, d, e, f, g], [a, b, c, d, e, f, g, h], h, m, j, p, Hs.Put(A.Addr(False{}, True{}, True{}, j), Hs.Put(A.Addr(True{}, False{}, True{}, j), Hs.Put(A.Addr(False{}, False{}, True{}, j), Hs.Put(A.Addr(True{}, True{}, False{}, j), Hs.Put(A.Addr(False{}, True{}, False{}, j), Hs.Put(A.Addr(True{}, False{}, False{}, j), Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), b), c), d), e), f), g), n, few, hj, {==}, {==}, next(False{}, True{}, True{}, [a, b, c, d, e, f], [a, b, c, d, e, f, g], g, m, j, p, Hs.Put(A.Addr(True{}, False{}, True{}, j), Hs.Put(A.Addr(False{}, False{}, True{}, j), Hs.Put(A.Addr(True{}, True{}, False{}, j), Hs.Put(A.Addr(False{}, True{}, False{}, j), Hs.Put(A.Addr(True{}, False{}, False{}, j), Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), b), c), d), e), f), n, few, hj, {==}, {==}, next(True{}, False{}, True{}, [a, b, c, d, e], [a, b, c, d, e, f], f, m, j, p, Hs.Put(A.Addr(False{}, False{}, True{}, j), Hs.Put(A.Addr(True{}, True{}, False{}, j), Hs.Put(A.Addr(False{}, True{}, False{}, j), Hs.Put(A.Addr(True{}, False{}, False{}, j), Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), b), c), d), e), n, few, hj, {==}, {==}, next(False{}, False{}, True{}, [a, b, c, d], [a, b, c, d, e], e, m, j, p, Hs.Put(A.Addr(True{}, True{}, False{}, j), Hs.Put(A.Addr(False{}, True{}, False{}, j), Hs.Put(A.Addr(True{}, False{}, False{}, j), Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), b), c), d), n, few, hj, {==}, {==}, next(True{}, True{}, False{}, [a, b, c], [a, b, c, d], d, m, j, p, Hs.Put(A.Addr(False{}, True{}, False{}, j), Hs.Put(A.Addr(True{}, False{}, False{}, j), Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), b), c), n, few, hj, {==}, {==}, next(False{}, True{}, False{}, [a, b], [a, b, c], c, m, j, p, Hs.Put(A.Addr(True{}, False{}, False{}, j), Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), b), n, few, hj, {==}, {==}, next(True{}, False{}, False{}, [a], [a, b], b, m, j, p, Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), n, few, hj, {==}, {==}, first(a, m, j, p, mem, n, few, hj, hw)))))))))
