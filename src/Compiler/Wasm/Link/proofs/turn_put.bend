# Link: the host writes the input
# ===============================
#
# put: when the host writes bytes from the word j on, the memory of Wasm has the words that
# Native has then (Nt.State.write).

import Base
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../Native/impl.bend as Nt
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
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/lin.bend as L
import ../../shared/proofs/mem.bend as Mem
import ../../../../Shared/proofs/num.bend as Num
import ../../../Select/proofs/terms.bend as Te

# Words
# -----

# the words m are in the memory mem of p pages
def Put.Put(+j: Nat, mem: Mm.Wasm.Bytes, a: Word(8n), b: Word(8n)) -> Mm.Wasm.Bytes:
  Hs.Put(A.Addr(True{}, False{}, False{}, j), Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), b)

def Put.Addr(+j: Nat, mem: Mm.Wasm.Bytes, a: Word(8n), b: Word(8n), c: Word(8n)) -> Mm.Wasm.Bytes:
  Hs.Put(A.Addr(False{}, True{}, False{}, j), Hs.Put(A.Addr(True{}, False{}, False{}, j), Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), b), c)

def Put.Addr2(+j: Nat, mem: Mm.Wasm.Bytes, a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n), e: Word(8n)) -> Mm.Wasm.Bytes:
  Hs.Put(A.Addr(False{}, False{}, True{}, j), Hs.Put(A.Addr(True{}, True{}, False{}, j), Put.Addr(j, mem, a, b, c), d), e)

def Words(+m: Sa.Wds(), +mem: Mm.Wasm.Bytes, +p: Nat, +n: Nu.Nums) -> Data:
  K.P2(Sa.Mems(m, 0n, mem, n), Sa.InMem(m, 0n, p))

def set.twice(ms: Sa.Wds(), i: Nat, +u: Nt.Wd, +w: Nt.Wd) -> {Nt.Wds.set(Nt.Wds.set(ms, i, u), i, w) == Nt.Wds.set(ms, i, w) : Sa.Wds()}:
  match ms i:
    case _ 0n:
      {==}
    case Nil{} 1n++k:
      %set.twice(ms, k, u, w) : {Con{Nt.Wd.raw{ms}, Nt.Wds.set(Nt.Wds.set(ms, k, u), k, w)} == Con{Nt.Wd.raw{ms}, _} : Sa.Wds()}
      {==}
    case Con{+x, +rest} 1n++k:
      %set.twice(rest, k, u, w) : {Con{x, Nt.Wds.set(Nt.Wds.set(rest, k, u), k, w)} == Con{x, _} : Sa.Wds()}
      {==}

def get.set(ms: Sa.Wds(), i: Nat, +w: Nt.Wd) -> {Nt.Mem.get(Nt.Wds.set(ms, i, w), i) == w : Nt.Wd}:
  match ms i:
    case _ 0n:
      {==}
    case Nil{} 1n+k:
      get.set(ms, k, w)
    case Con{_, rest} 1n+k:
      get.set(rest, k, w)

# Bytes
# -----

# the byte b in a word whose word in Native is g: it becomes w
def byte(+b0: Bool, +b1: Bool, +b2: Bool, +g: Nt.Wd, +b: Word(8n), +w: Nt.Wd, +m: Sa.Wds(), +j: Nat, +p: Nat, +mem: Mm.Wasm.Bytes, +n: Nu.Nums, +few: A.Few(p), +hj: A.Has(p, j), +l: K.Yes(Nat.is_lt(Mw.place(b0, b1, b2), 8n)),
  +eg: {Nt.Mem.get(m, j) == g : Nt.Wd}, +e: {Nt.Raw.put(Mw.place(b0, b1, b2), g, b) == Some{w} : Maybe<&2, Nt.Wd>}, h: Words(m, mem, p, n)) -> Words(Nt.Wds.set(m, j, w), Hs.Put(A.Addr(b0, b1, b2, j), mem, b), p, n):
  (+h1, +h2) = h
  +t1 = Wr.New(b0, b1, b2, Nat.add(j, 0n), mem, b)
  +v = A.Mem.word(j, mem)
  +i = Mw.place(b0, b1, b2)
  +old = {(%eg : Re.Is(n, _, H.hi(v), H.lo(v)); %K.add.zero(j) : Re.Is(n, Nt.Mem.get(m, j), H.hi(A.Mem.word(_, mem)), H.lo(A.Mem.word(_, mem))); Sa.mems.get(m, j, 0n, mem, n, h1) : Re.Is(n, g, H.hi(v), H.lo(v))) : Re.Is(n, g, H.hi(v), H.lo(v))}
  +new = {Ip.raw.new(i, g, b, w, n, v, l, old, e) : Re.Is(n, w, H.hi(Wr.New(b0, b1, b2, j, mem, b)), H.lo(Wr.New(b0, b1, b2, j, mem, b)))}
  %Equal.sym(Mm.Wasm.Bytes, Hs.Put(A.Addr(b0, b1, b2, j), mem, b), A.Mem.byte.set(b0, b1, b2, j, mem, b), (%Hs.addr(b0, b1, b2, j) : {Mem.Tree.set(32n, Num.from(32n, A.Addr(b0, b1, b2, j)), mem, b) == Mem.Tree.set(32n, _, mem, b) : Mm.Wasm.Bytes}; {==})) : Words(Nt.Wds.set(m, j, w), _, p, n)
  ((%K.add.zero(j) : Sa.Mems(Nt.Wds.set(m, j, w), 0n, A.Mem.byte.set(b0, b1, b2, _, mem, b), n);
    Wr.mems.byte(m, j, 0n, p, mem, w, b, b0, b1, b2, n, few, (%Equal.sym(Nat, Nat.add(j, 0n), j, K.add.zero(j)) : A.Has(p, _); hj : A.Has(p, Nat.add(j, 0n))), h2, h1,
      (%Equal.sym(Nat, Nat.add(j, 0n), j, K.add.zero(j)) : Re.Is(n, w, H.hi(Wr.New(b0, b1, b2, _, mem, b)), H.lo(Wr.New(b0, b1, b2, _, mem, b))); new : Re.Is(n, w, H.hi(t1), H.lo(t1))))
    : Sa.Mems(Nt.Wds.set(m, j, w), 0n, A.Mem.byte.set(b0, b1, b2, j, mem, b), n)),
    Wr.set.in(m, j, w, p, h2, hj))

# the first byte of a word
def first(+b: Word(8n), +m: Sa.Wds(), +j: Nat, +p: Nat, +mem: Mm.Wasm.Bytes, +n: Nu.Nums, +few: A.Few(p), +hj: A.Has(p, j), h: Words(m, mem, p, n)) -> Words(Nt.Wds.set(m, j, Nt.Wd.raw{[b]}), Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, b), p, n):
  byte(False{}, False{}, False{}, Nt.Mem.get(m, j), b, Nt.Wd.raw{[b]}, m, j, p, mem, n, few, hj, {==}, {==}, {==}, h)

# one more byte, after the bytes bs: then they are cs
def next(+b0: Bool, +b1: Bool, +b2: Bool, +bs: Re.Bs(), +cs: Re.Bs(), +b: Word(8n), +m: Sa.Wds(), +j: Nat, +p: Nat, +mem: Mm.Wasm.Bytes, +n: Nu.Nums, +few: A.Few(p), +hj: A.Has(p, j), +l: K.Yes(Nat.is_lt(Mw.place(b0, b1, b2), 8n)),
  +e: {Nt.Raw.put(Mw.place(b0, b1, b2), Nt.Wd.raw{bs}, b) == Some{Nt.Wd.raw{cs}} : Maybe<&2, Nt.Wd>}, h: Words(Nt.Wds.set(m, j, Nt.Wd.raw{bs}), mem, p, n)) ->
  Words(Nt.Wds.set(m, j, Nt.Wd.raw{cs}), Hs.Put(A.Addr(b0, b1, b2, j), mem, b), p, n):
  +w = {Nt.Wd.raw{cs} : Nt.Wd}
  %set.twice(m, j, Nt.Wd.raw{bs}, w) : Words(_, Hs.Put(A.Addr(b0, b1, b2, j), mem, b), p, n)
  byte(b0, b1, b2, Nt.Wd.raw{bs}, b, w, Nt.Wds.set(m, j, Nt.Wd.raw{bs}), j, p, mem, n, few, hj, l, get.set(m, j, Nt.Wd.raw{bs}), e, h)

# The input
# ---------

def put(xs: Re.Bs(), +j: Nat, +m: Sa.Wds(), +p: Nat, +mem: Mm.Wasm.Bytes, +n: Nu.Nums, +few: A.Few(p), +l: K.Yes(Nat.is_le(Nat.add(Te.words.len(xs), j), A.Pages.words(p))), hw: Words(m, mem, p, n)) ->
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
      next(False{}, True{}, False{}, [a, b], [a, b, c], c, m, j, p, Put.Put(j, mem, a, b), n, few, hj, {==}, {==}, next(True{}, False{}, False{}, [a], [a, b], b, m, j, p, Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), n, few, hj, {==}, {==}, first(a, m, j, p, mem, n, few, hj, hw)))
    case Con{+a, Con{+b, Con{+c, Con{+d, Nil{}}}}}:
      +hj = {K.le.lt(j, A.Pages.words(p), l) : A.Has(p, j)}
      next(True{}, True{}, False{}, [a, b, c], [a, b, c, d], d, m, j, p, Put.Addr(j, mem, a, b, c), n, few, hj, {==}, {==}, next(False{}, True{}, False{}, [a, b], [a, b, c], c, m, j, p, Put.Put(j, mem, a, b), n, few, hj, {==}, {==}, next(True{}, False{}, False{}, [a], [a, b], b, m, j, p, Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), n, few, hj, {==}, {==}, first(a, m, j, p, mem, n, few, hj, hw))))
    case Con{+a, Con{+b, Con{+c, Con{+d, Con{+e, Nil{}}}}}}:
      +hj = {K.le.lt(j, A.Pages.words(p), l) : A.Has(p, j)}
      next(False{}, False{}, True{}, [a, b, c, d], [a, b, c, d, e], e, m, j, p, Hs.Put(A.Addr(True{}, True{}, False{}, j), Put.Addr(j, mem, a, b, c), d), n, few, hj, {==}, {==}, next(True{}, True{}, False{}, [a, b, c], [a, b, c, d], d, m, j, p, Put.Addr(j, mem, a, b, c), n, few, hj, {==}, {==}, next(False{}, True{}, False{}, [a, b], [a, b, c], c, m, j, p, Put.Put(j, mem, a, b), n, few, hj, {==}, {==}, next(True{}, False{}, False{}, [a], [a, b], b, m, j, p, Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), n, few, hj, {==}, {==}, first(a, m, j, p, mem, n, few, hj, hw)))))
    case Con{+a, Con{+b, Con{+c, Con{+d, Con{+e, Con{+f, Nil{}}}}}}}:
      +hj = {K.le.lt(j, A.Pages.words(p), l) : A.Has(p, j)}
      next(True{}, False{}, True{}, [a, b, c, d, e], [a, b, c, d, e, f], f, m, j, p, Put.Addr2(j, mem, a, b, c, d, e), n, few, hj, {==}, {==}, next(False{}, False{}, True{}, [a, b, c, d], [a, b, c, d, e], e, m, j, p, Hs.Put(A.Addr(True{}, True{}, False{}, j), Put.Addr(j, mem, a, b, c), d), n, few, hj, {==}, {==}, next(True{}, True{}, False{}, [a, b, c], [a, b, c, d], d, m, j, p, Put.Addr(j, mem, a, b, c), n, few, hj, {==}, {==}, next(False{}, True{}, False{}, [a, b], [a, b, c], c, m, j, p, Put.Put(j, mem, a, b), n, few, hj, {==}, {==}, next(True{}, False{}, False{}, [a], [a, b], b, m, j, p, Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), n, few, hj, {==}, {==}, first(a, m, j, p, mem, n, few, hj, hw))))))
    case Con{+a, Con{+b, Con{+c, Con{+d, Con{+e, Con{+f, Con{+g, Nil{}}}}}}}}:
      +hj = {K.le.lt(j, A.Pages.words(p), l) : A.Has(p, j)}
      next(False{}, True{}, True{}, [a, b, c, d, e, f], [a, b, c, d, e, f, g], g, m, j, p, Hs.Put(A.Addr(True{}, False{}, True{}, j), Put.Addr2(j, mem, a, b, c, d, e), f), n, few, hj, {==}, {==}, next(True{}, False{}, True{}, [a, b, c, d, e], [a, b, c, d, e, f], f, m, j, p, Put.Addr2(j, mem, a, b, c, d, e), n, few, hj, {==}, {==}, next(False{}, False{}, True{}, [a, b, c, d], [a, b, c, d, e], e, m, j, p, Hs.Put(A.Addr(True{}, True{}, False{}, j), Put.Addr(j, mem, a, b, c), d), n, few, hj, {==}, {==}, next(True{}, True{}, False{}, [a, b, c], [a, b, c, d], d, m, j, p, Put.Addr(j, mem, a, b, c), n, few, hj, {==}, {==}, next(False{}, True{}, False{}, [a, b], [a, b, c], c, m, j, p, Put.Put(j, mem, a, b), n, few, hj, {==}, {==}, next(True{}, False{}, False{}, [a], [a, b], b, m, j, p, Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), n, few, hj, {==}, {==}, first(a, m, j, p, mem, n, few, hj, hw)))))))
    case Con{+a, Con{+b, Con{+c, Con{+d, Con{+e, Con{+f, Con{+g, Con{+h, +rest}}}}}}}}:
      +t1 = Hs.Put(A.Addr(True{}, False{}, True{}, j), Put.Addr2(j, mem, a, b, c, d, e), f)
      +t2 = Hs.Put(A.Addr(False{}, True{}, True{}, j), t1, g)
      +hj = {K.le.lt(j, A.Pages.words(p), K.le.trans(1n+j, 1n+Nat.add(Te.words.len(rest), j), A.Pages.words(p), L.le.up(Te.words.len(rest), j), l)) : A.Has(p, j)}
      put(rest, 1n+j, Nt.Wds.set(m, j, Nt.Wd.raw{[a, b, c, d, e, f, g, h]}), p, Hs.Put(A.Addr(True{}, True{}, True{}, j), t2, h), n, few,
        (%Equal.sym(Nat, Nat.add(Te.words.len(rest), 1n+j), 1n+Nat.add(Te.words.len(rest), j), K.add.succ(Te.words.len(rest), j)) : K.Yes(Nat.is_le(_, A.Pages.words(p))); l : K.Yes(Nat.is_le(Nat.add(Te.words.len(rest), 1n+j), A.Pages.words(p)))),
        next(True{}, True{}, True{}, [a, b, c, d, e, f, g], [a, b, c, d, e, f, g, h], h, m, j, p, t2, n, few, hj, {==}, {==}, next(False{}, True{}, True{}, [a, b, c, d, e, f], [a, b, c, d, e, f, g], g, m, j, p, t1, n, few, hj, {==}, {==}, next(True{}, False{}, True{}, [a, b, c, d, e], [a, b, c, d, e, f], f, m, j, p, Put.Addr2(j, mem, a, b, c, d, e), n, few, hj, {==}, {==}, next(False{}, False{}, True{}, [a, b, c, d], [a, b, c, d, e], e, m, j, p, Hs.Put(A.Addr(True{}, True{}, False{}, j), Put.Addr(j, mem, a, b, c), d), n, few, hj, {==}, {==}, next(True{}, True{}, False{}, [a, b, c], [a, b, c, d], d, m, j, p, Put.Addr(j, mem, a, b, c), n, few, hj, {==}, {==}, next(False{}, True{}, False{}, [a, b], [a, b, c], c, m, j, p, Put.Put(j, mem, a, b), n, few, hj, {==}, {==}, next(True{}, False{}, False{}, [a], [a, b], b, m, j, p, Hs.Put(A.Addr(False{}, False{}, False{}, j), mem, a), n, few, hj, {==}, {==}, first(a, m, j, p, mem, n, few, hj, hw)))))))))
