# Link: the memory after a write
# ==============================
#
# A write of a byte changes one word (mems.byte), and the bytes of the host in it (raw.put);
# a write of a word is in state.bend. set.in, grown: the words are in the memory still.

import Base
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/numop.bend as Q
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/memw.bend as Mw
import ../../shared/proofs/memstep.bend as Ms
import ./nums.bend as Nu
import ./rel.bend as Re
import ./state.bend as Sa
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/lin.bend as L
import ../../../../Shared/proofs/arith.bend as A1
import ../../../../Shared/proofs/num.bend as Num

# How many words
# --------------

def set.le(ms: Sa.Wds(), i: Nat, -w: Nt.Wd, b: Nat, h: K.Yes(Nat.is_le(Sa.Len(ms), b)), g: K.Yes(Nat.is_le(1n+i, b))) -> K.Yes(Nat.is_le(Sa.Len(Nt.Wds.set(ms, i, w)), b)):
  match ms i b:
    case Nil{} 0n _:
      g
    case Nil{} 1n+k 0n:
      K.ff(K.Yes(Nat.is_le(Sa.Len(Nt.Wds.set(ms, 1n+k, w)), 0n)), g)
    case Nil{} 1n+k 1n++c:
      set.le(ms, k, w, c, K.le.of_zero(c), g)
    case Con{_, _} 0n _:
      h
    case Con{_, _} 1n++k 0n:
      K.ff(K.Yes(Nat.is_le(Sa.Len(Nt.Wds.set(ms, 1n+k, w)), 0n)), h)
    case Con{_, rest} 1n+k 1n+c:
      set.le(rest, k, w, c, h, g)

# after a write of the word i
def set.in(+ms: Sa.Wds(), +i: Nat, +w: Nt.Wd, +p: Nat, h: Sa.InMem(ms, 0n, p), g: A.Has(p, i)) -> Sa.InMem(Nt.Wds.set(ms, i, w), 0n, p):
  %Equal.sym(Nat, Nat.add(Sa.Len(Nt.Wds.set(ms, i, w)), 0n), Sa.Len(Nt.Wds.set(ms, i, w)), K.add.zero(Sa.Len(Nt.Wds.set(ms, i, w)))) : K.Yes(Nat.is_le(_, A.Pages.words(p)))
  set.le(ms, i, w, A.Pages.words(p), (%K.add.zero(Sa.Len(ms)) : K.Yes(Nat.is_le(_, A.Pages.words(p))); h : K.Yes(Nat.is_le(Sa.Len(ms), A.Pages.words(p)))), K.lt.le(i, A.Pages.words(p), g))

# The memory of arrays
# --------------------

def get.other(ms: Sa.Wds(), i: Nat, j: Nat, +w: Nt.Wd, ne: K.No(Nat.is_eq(i, j))) -> {Nt.Mem.get(Nt.Wds.set(ms, i, w), j) == Nt.Mem.get(ms, j) : Nt.Wd}:
  match ms i j:
    case _ 0n 0n:
      K.ft({Nt.Mem.get(Nt.Wds.set(ms, 0n, w), 0n) == Nt.Mem.get(ms, 0n) : Nt.Wd}, ne)
    case _ 0n 1n+_:
      {==}
    case _ 1n+_ 0n:
      {==}
    case Nil{} 1n+k 1n+q:
      get.other(ms, k, q, w, ne)
    case Con{_, rest} 1n+k 1n+q:
      get.other(rest, k, q, w, ne)

# after a write of another word, whatever the bytes of the first memory are
def within.set(+m: Sa.Wds(), +i: Nat, +w: Nt.Wd, +pages: Nat, +max: Nat, +mem: Ms.Two, +b: Mm.Wasm.Bytes, +n: Nu.Nums, g: A.Has(pages, i), ne: K.No(Nat.is_eq(i, Nt.Flat.at())), h: Sa.Within(m, pages, max, mem, n)) ->
  Sa.Within(Nt.Wds.set(m, i, w), pages, max, Ms.Two.with(mem, b), n):
  (a, r) = h
  (c, d) = r
  +t1 = Nt.Mem.get(Nt.Wds.set(m, i, w), Nt.Flat.at())
  (set.in(m, i, w, pages, a, g), (c, (%Equal.sym(Nt.Wd, t1, Nt.Mem.get(m, Nt.Flat.at()), get.other(m, i, Nt.Flat.at(), w, ne)) : Sa.Arrays(_, max, Ms.Two.with(mem, b), n);
    d : Sa.Arrays(t1, max, Ms.Two.with(mem, b), n))))

def has.grown(+i: Nat, +p: Nat, +q: Nat, h: A.Has(p, i), +l: K.Yes(Nat.is_le(p, q))) -> A.Has(q, i):
  K.lt.le.lt(i, A.Pages.words(p), A.Pages.words(q), h,
    (%Equal.sym(Nat, A.Pages.words(p), Q.times2(13n, p), A.pages.words(p)) : K.Yes(Nat.is_le(_, A.Pages.words(q)));
     %Equal.sym(Nat, A.Pages.words(q), Q.times2(13n, q), A.pages.words(q)) : K.Yes(Nat.is_le(Q.times2(13n, p), _));
     Dou.times2.le(13n, p, q, l)
     : K.Yes(Nat.is_le(A.Pages.words(p), A.Pages.words(q)))))

# with more pages of the first memory
def within.grown(+m: Sa.Wds(), +p: Nat, +q: Nat, -max: Nat, -mem: Ms.Two, -n: Nu.Nums, h: Sa.Within(m, p, max, mem, n), +l: K.Yes(Nat.is_le(p, q))) -> Sa.Within(m, q, max, mem, n):
  (a, r) = h
  (c, d) = r
  (K.le.trans(Nat.add(Sa.Len(m), 0n), A.Pages.words(p), A.Pages.words(q), a, (%Equal.sym(Nat, A.Pages.words(p), Q.times2(13n, p), A.pages.words(p)) : K.Yes(Nat.is_le(_, A.Pages.words(q))); %Equal.sym(Nat, A.Pages.words(q), Q.times2(13n, q), A.pages.words(q)) : K.Yes(Nat.is_le(Q.times2(13n, p), _)); Dou.times2.le(13n, p, q, l) : K.Yes(Nat.is_le(A.Pages.words(p), A.Pages.words(q))))), (has.grown(Nt.Flat.at(), p, q, c, l), d))

# Bytes of a word
# ---------------

# one more byte
def bytes.snoc(bs: Re.Bs(), +j: Nat, +i: Nat, +v: Word(64n), +b: Word(8n), +e: {Nat.add(List.length(&2, Word(8n), bs), j) == i : Nat}, +l: K.Yes(Nat.is_lt(i, 8n)), h: Re.Bytes(bs, j, v)) -> Re.Bytes(List.append(&2, Word(8n), bs, [b]), j, Mw.nth.put(i, 8n, v, b)):
  match bs:
    case Nil{}:
      ((%Equal.sym(Nat, j, i, e) : {Mw.nth(_, 8n, Mw.nth.put(i, 8n, v, b)) == b : Word(8n)}; Mw.nth.same(i, 8n, v, b, l) : {Mw.nth(j, 8n, Mw.nth.put(i, 8n, v, b)) == b : Word(8n)}), Unit{})
    case Con{+c, +rest}:
      (a, d) = h
      -t1 = Nat.add(List.length(&2, Word(8n), rest), 1n+j)
      +m = {Equal.trans(Nat, t1, 1n+Nat.add(List.length(&2, Word(8n), rest), j), i, K.add.succ(List.length(&2, Word(8n), rest), j), e) : {t1 == i : Nat}}
      (Equal.trans(Word(8n), Mw.nth(j, 8n, Mw.nth.put(i, 8n, v, b)), Mw.nth(j, 8n, v), c, Mw.nth.other(i, j, 8n, v, b, K.not.back(j, i, K.le.lt(j, i, (%m : K.Yes(Nat.is_le(1n+j, _)); L.le.up(List.length(&2, Word(8n), rest), 1n+j) : K.Yes(Nat.is_le(1n+j, i)))))), a),
        bytes.snoc(rest, 1n+j, i, v, b, m, l, d))

# A write of a byte
# -----------------

# the word j, with the byte b
def New(b0: Bool, b1: Bool, b2: Bool, j: Nat, +mem: Mm.Wasm.Bytes, b: Word(8n)) -> Word(64n):
  Mw.nth.put(Mw.place(b0, b1, b2), 8n, A.Mem.word(j, mem), b)

# it does not change another word
def byte.other(+b0: Bool, +b1: Bool, +b2: Bool, +k: Nat, +j: Nat, +p: Nat, +mem: Mm.Wasm.Bytes, +b: Word(8n), +few: A.Few(p), +hk: A.Has(p, k), +hj: A.Has(p, j), h: K.No(Nat.is_eq(k, j))) ->
  {A.Mem.word(j, A.Mem.byte.set(b0, b1, b2, k, mem, b)) == A.Mem.word(j, mem) : Word(64n)}:
  Mw.at.byte.other(b0, b1, b2, Num.from(29n, j), Num.from(29n, k), mem, b, A.other(j, k, A.index.fits(j, p, hj, few), A.index.fits(k, p, hk, few), h))

def byte.new(-n: Nu.Nums, +w: Nt.Wd, +k: Nat, +mem: Mm.Wasm.Bytes, +b: Word(8n), +b0: Bool, +b1: Bool, +b2: Bool, h: Re.Is(n, w, H.hi(New(b0, b1, b2, k, mem, b)), H.lo(New(b0, b1, b2, k, mem, b)))) ->
  Re.Is(n, w, H.hi(A.Mem.word(k, A.Mem.byte.set(b0, b1, b2, k, mem, b))), H.lo(A.Mem.word(k, A.Mem.byte.set(b0, b1, b2, k, mem, b)))):
  Sa.is.move(n, w, New(b0, b1, b2, k, mem, b), A.Mem.word(k, A.Mem.byte.set(b0, b1, b2, k, mem, b)), Mw.at.byte(b0, b1, b2, Num.from(29n, k), mem, b), h)

# words after the word k
def byte.after(ms: Sa.Wds(), +j: Nat, +k: Nat, +p: Nat, +mem: Mm.Wasm.Bytes, +b: Word(8n), +b0: Bool, +b1: Bool, +b2: Bool, -n: Nu.Nums, +few: A.Few(p), +hk: A.Has(p, k), +l: K.Yes(Nat.is_lt(k, j)), +i: Sa.InMem(ms, j, p), h: Sa.Mems(ms, j, mem, n)) -> Sa.Mems(ms, j, A.Mem.byte.set(b0, b1, b2, k, mem, b), n):
  match ms:
    case Nil{}:
      Unit{}
    case Con{+w, +rest}:
      (a, d) = h
      (Sa.is.move(n, w, A.Mem.word(j, mem), A.Mem.word(j, A.Mem.byte.set(b0, b1, b2, k, mem, b)), byte.other(b0, b1, b2, k, j, p, mem, b, few, hk, Sa.in.first(w, rest, j, p, i), K.lt.ne(k, j, l)), a),
        byte.after(rest, 1n+j, k, p, mem, b, b0, b1, b2, n, few, hk, K.lt.succ(k, j, l), Sa.in.rest(w, rest, j, p, i), d))

# the word i of ms changes, and it is there after that
def mems.byte(ms: Sa.Wds(), i: Nat, +j: Nat, +p: Nat, +mem: Mm.Wasm.Bytes, +w: Nt.Wd, +b: Word(8n), +b0: Bool, +b1: Bool, +b2: Bool, -n: Nu.Nums, +few: A.Few(p), +hk: A.Has(p, Nat.add(i, j)), +q: Sa.InMem(ms, j, p), h: Sa.Mems(ms, j, mem, n), hw: Re.Is(n, w, H.hi(New(b0, b1, b2, Nat.add(i, j), mem, b)), H.lo(New(b0, b1, b2, Nat.add(i, j), mem, b)))) ->
  Sa.Mems(Nt.Wds.set(ms, i, w), j, A.Mem.byte.set(b0, b1, b2, Nat.add(i, j), mem, b), n):
  match ms i:
    case Nil{} 0n:
      (byte.new(n, w, j, mem, b, b0, b1, b2, hw), Unit{})
    case Nil{} 1n++k:
      +t2 = K.add.succ(k, j)
      +t1 = A.Mem.byte.set(b0, b1, b2, 1n+Nat.add(k, j), mem, b)
      (Sa.raw.any(n, H.hi(A.Mem.word(j, t1)), H.lo(A.Mem.word(j, t1))),
        (%t2 : Sa.Mems(Nt.Wds.set(ms, k, w), 1n+j, A.Mem.byte.set(b0, b1, b2, _, mem, b), n);
         mems.byte(ms, k, 1n+j, p, mem, w, b, b0, b1, b2, n, few, (%Equal.sym(Nat, Nat.add(k, 1n+j), 1n+Nat.add(k, j), t2) : A.Has(p, _); hk : A.Has(p, Nat.add(k, 1n+j))), Sa.nil.in(1n+j, k, p, (%Equal.sym(Nat, Nat.add(k, 1n+j), 1n+Nat.add(k, j), t2) : A.Has(p, _); hk : A.Has(p, Nat.add(k, 1n+j)))), Unit{}, (%Equal.sym(Nat, Nat.add(k, 1n+j), 1n+Nat.add(k, j), t2) : Re.Is(n, w, H.hi(New(b0, b1, b2, _, mem, b)), H.lo(New(b0, b1, b2, _, mem, b))); hw : Re.Is(n, w, H.hi(New(b0, b1, b2, Nat.add(k, 1n+j), mem, b)), H.lo(New(b0, b1, b2, Nat.add(k, 1n+j), mem, b)))))
         : Sa.Mems(Nt.Wds.set(ms, k, w), 1n+j, t1, n)))
    case Con{+x, +rest} 0n:
      (_, d) = h
      (byte.new(n, w, j, mem, b, b0, b1, b2, hw), byte.after(rest, 1n+j, j, p, mem, b, b0, b1, b2, n, few, hk, A1.lt.next(j), Sa.in.rest(x, rest, j, p, q), d))
    case Con{+x, +rest} 1n++k:
      (a, d) = h
      +t3 = A.Mem.byte.set(b0, b1, b2, 1n+Nat.add(k, j), mem, b)
      (Sa.is.move(n, x, A.Mem.word(j, mem), A.Mem.word(j, t3), byte.other(b0, b1, b2, 1n+Nat.add(k, j), j, p, mem, b, few, hk, Sa.in.first(x, rest, j, p, q), Sa.above(k, j)), a),
        (%K.add.succ(k, j) : Sa.Mems(Nt.Wds.set(rest, k, w), 1n+j, A.Mem.byte.set(b0, b1, b2, _, mem, b), n);
         mems.byte(rest, k, 1n+j, p, mem, w, b, b0, b1, b2, n, few, (%Equal.sym(Nat, Nat.add(k, 1n+j), 1n+Nat.add(k, j), K.add.succ(k, j)) : A.Has(p, _); hk : A.Has(p, Nat.add(k, 1n+j))), Sa.in.rest(x, rest, j, p, q), d, (%Equal.sym(Nat, Nat.add(k, 1n+j), 1n+Nat.add(k, j), K.add.succ(k, j)) : Re.Is(n, w, H.hi(New(b0, b1, b2, _, mem, b)), H.lo(New(b0, b1, b2, _, mem, b))); hw : Re.Is(n, w, H.hi(New(b0, b1, b2, Nat.add(k, 1n+j), mem, b)), H.lo(New(b0, b1, b2, Nat.add(k, 1n+j), mem, b)))))
         : Sa.Mems(Nt.Wds.set(rest, k, w), 1n+j, t3, n)))
