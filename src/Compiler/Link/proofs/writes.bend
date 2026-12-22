# Link: the memory after a write
# ==============================
#
# A write of a byte changes one word (mems.byte), and the bytes of the host in it (raw.put);
# a write of a word is in state.bend. set.in, grown: the words are in the memory still.

import Base
import ../../../Wasm/shared/shared/memory.bend as Mm
import ../../Native/impl.bend as Nt
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/half.bend as H
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/access.bend as A
import ../../shared/wasm/memw.bend as Mw
import ../../shared/wasm/cost.bend as Co
import ./nums.bend as Nu
import ./rel.bend as Re
import ./state.bend as Sa

# How many words
# --------------

def set.le(ms: Sa.Wds(), i: Nat, -w: Nt.Wd, b: Nat, h: {Nat.is_le(Sa.Len(ms), b) == True{} : Bool}, g: {Nat.is_le(1n+i, b) == True{} : Bool}) -> {Nat.is_le(Sa.Len(Nt.Wds.set(ms, i, w)), b) == True{} : Bool}:
  match ms i b:
    case Nil{} 0n _:
      g
    case Nil{} 1n+k 0n:
      K.ff({Nat.is_le(Sa.Len(Nt.Wds.set(Nil{}, 1n+k, w)), 0n) == True{} : Bool}, g)
    case Nil{} 1n+k 1n++c:
      set.le(Nil{}, k, w, c, K.le.of_zero(c), g)
    case Con{_, _} 0n _:
      h
    case Con{+x, +rest} 1n++k 0n:
      K.ff({Nat.is_le(Sa.Len(Nt.Wds.set(Con{x, rest}, 1n+k, w)), 0n) == True{} : Bool}, h)
    case Con{_, rest} 1n+k 1n+c:
      set.le(rest, k, w, c, h, g)

# after a write of the word i
def set.in(+ms: Sa.Wds(), +i: Nat, +w: Nt.Wd, +p: Nat, h: Sa.InMem(ms, 0n, p), g: A.Has(p, i)) -> Sa.InMem(Nt.Wds.set(ms, i, w), 0n, p):
  %Equal.sym(Nat, Nat.add(Sa.Len(Nt.Wds.set(ms, i, w)), 0n), Sa.Len(Nt.Wds.set(ms, i, w)), K.add.zero(Sa.Len(Nt.Wds.set(ms, i, w)))) : {Nat.is_le(_, A.Pages.words(p)) == True{} : Bool}
  set.le(ms, i, w, A.Pages.words(p), (%K.add.zero(Sa.Len(ms)) : {Nat.is_le(_, A.Pages.words(p)) == True{} : Bool}; h : {Nat.is_le(Sa.Len(ms), A.Pages.words(p)) == True{} : Bool}), K.lt.le(i, A.Pages.words(p), g))

# with more pages
def grown(+ms: Sa.Wds(), +p: Nat, +q: Nat, h: Sa.InMem(ms, 0n, p), +l: {Nat.is_le(p, q) == True{} : Bool}) -> Sa.InMem(ms, 0n, q):
  K.le.trans(Nat.add(Sa.Len(ms), 0n), A.Pages.words(p), A.Pages.words(q), h,
    (%Equal.sym(Nat, A.Pages.words(p), Q.times2(13n, p), A.pages.words(p)) : {Nat.is_le(_, A.Pages.words(q)) == True{} : Bool};
     %Equal.sym(Nat, A.Pages.words(q), Q.times2(13n, q), A.pages.words(q)) : {Nat.is_le(Q.times2(13n, p), _) == True{} : Bool};
     A.times2.le(13n, p, q, l)
     : {Nat.is_le(A.Pages.words(p), A.Pages.words(q)) == True{} : Bool}))

# Bytes of a word
# ---------------

def later(+j: Nat, +i: Nat, h: {Nat.is_lt(j, i) == True{} : Bool}) -> {Nat.is_eq(i, j) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(i, j), Nat.is_eq(j, i), False{}, Sa.eq.flip(i, j), K.lt.ne(j, i, h))

# one more byte
def bytes.snoc(bs: Re.Bs(), +j: Nat, +i: Nat, +v: Word(64n), +b: Word(8n), +e: {Nat.add(List.length(&2, Word(8n), bs), j) == i : Nat}, +l: {Nat.is_lt(i, 8n) == True{} : Bool}, h: Re.Bytes(bs, j, v)) -> Re.Bytes(List.append(&2, Word(8n), bs, [b]), j, Mw.nth.put(i, 8n, v, b)):
  match bs:
    case Nil{}:
      ((%Equal.sym(Nat, j, i, e) : {Mw.nth(_, 8n, Mw.nth.put(i, 8n, v, b)) == b : Word(8n)}; Mw.nth.same(i, 8n, v, b, l) : {Mw.nth(j, 8n, Mw.nth.put(i, 8n, v, b)) == b : Word(8n)}), Unit{})
    case Con{+c, +rest}:
      (a, d) = h
      +m = {Equal.trans(Nat, Nat.add(List.length(&2, Word(8n), rest), 1n+j), 1n+Nat.add(List.length(&2, Word(8n), rest), j), i, K.add.succ(List.length(&2, Word(8n), rest), j), e) : {Nat.add(List.length(&2, Word(8n), rest), 1n+j) == i : Nat}}
      (Equal.trans(Word(8n), Mw.nth(j, 8n, Mw.nth.put(i, 8n, v, b)), Mw.nth(j, 8n, v), c, Mw.nth.other(i, j, 8n, v, b, later(j, i, K.le.lt(j, i, (%m : {Nat.is_le(1n+j, _) == True{} : Bool}; Co.add.r(List.length(&2, Word(8n), rest), 1n+j) : {Nat.is_le(1n+j, i) == True{} : Bool})))), a),
        bytes.snoc(rest, 1n+j, i, v, b, m, l, d))

# A write of a byte
# -----------------

# the word j, with the byte b
def New(b0: Bool, b1: Bool, b2: Bool, j: Nat, +mem: Mm.Wasm.Bytes, b: Word(8n)) -> Word(64n):
  Mw.nth.put(Mw.place(b0, b1, b2), 8n, A.Mem.word(j, mem), b)

# it does not change another word
def byte.other(+b0: Bool, +b1: Bool, +b2: Bool, +k: Nat, +j: Nat, +p: Nat, +mem: Mm.Wasm.Bytes, +b: Word(8n), +few: A.Few(p), +hk: A.Has(p, k), +hj: A.Has(p, j), h: {Nat.is_eq(k, j) == False{} : Bool}) ->
  {A.Mem.word(j, A.Mem.byte.set(b0, b1, b2, k, mem, b)) == A.Mem.word(j, mem) : Word(64n)}:
  A.word.byte.other(b0, b1, b2, j, k, mem, b, A.index.fits(j, p, hj, few), A.index.fits(k, p, hk, few), h)

def byte.new(-n: Nu.Nums, +w: Nt.Wd, +k: Nat, +mem: Mm.Wasm.Bytes, +b: Word(8n), +b0: Bool, +b1: Bool, +b2: Bool, h: Re.Is(n, w, H.hi(New(b0, b1, b2, k, mem, b)), H.lo(New(b0, b1, b2, k, mem, b)))) ->
  Re.Is(n, w, H.hi(A.Mem.word(k, A.Mem.byte.set(b0, b1, b2, k, mem, b))), H.lo(A.Mem.word(k, A.Mem.byte.set(b0, b1, b2, k, mem, b)))):
  Sa.is.move(n, w, New(b0, b1, b2, k, mem, b), A.Mem.word(k, A.Mem.byte.set(b0, b1, b2, k, mem, b)), A.word.byte(b0, b1, b2, k, mem, b), h)

# words after the word k
def byte.after(ms: Sa.Wds(), +j: Nat, +k: Nat, +p: Nat, +mem: Mm.Wasm.Bytes, +b: Word(8n), +b0: Bool, +b1: Bool, +b2: Bool, -n: Nu.Nums, +few: A.Few(p), +hk: A.Has(p, k), +l: {Nat.is_lt(k, j) == True{} : Bool}, +i: Sa.InMem(ms, j, p), h: Sa.Mems(ms, j, mem, n)) -> Sa.Mems(ms, j, A.Mem.byte.set(b0, b1, b2, k, mem, b), n):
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
      (Sa.raw.any(n, H.hi(A.Mem.word(j, A.Mem.byte.set(b0, b1, b2, 1n+Nat.add(k, j), mem, b))), H.lo(A.Mem.word(j, A.Mem.byte.set(b0, b1, b2, 1n+Nat.add(k, j), mem, b)))),
        (%K.add.succ(k, j) : Sa.Mems(Nt.Wds.set(Nil{}, k, w), 1n+j, A.Mem.byte.set(b0, b1, b2, _, mem, b), n);
         mems.byte(Nil{}, k, 1n+j, p, mem, w, b, b0, b1, b2, n, few, (%Equal.sym(Nat, Nat.add(k, 1n+j), 1n+Nat.add(k, j), K.add.succ(k, j)) : A.Has(p, _); hk : A.Has(p, Nat.add(k, 1n+j))), Sa.nil.in(1n+j, k, p, (%Equal.sym(Nat, Nat.add(k, 1n+j), 1n+Nat.add(k, j), K.add.succ(k, j)) : A.Has(p, _); hk : A.Has(p, Nat.add(k, 1n+j)))), Unit{}, (%Equal.sym(Nat, Nat.add(k, 1n+j), 1n+Nat.add(k, j), K.add.succ(k, j)) : Re.Is(n, w, H.hi(New(b0, b1, b2, _, mem, b)), H.lo(New(b0, b1, b2, _, mem, b))); hw : Re.Is(n, w, H.hi(New(b0, b1, b2, Nat.add(k, 1n+j), mem, b)), H.lo(New(b0, b1, b2, Nat.add(k, 1n+j), mem, b)))))
         : Sa.Mems(Nt.Wds.set(Nil{}, k, w), 1n+j, A.Mem.byte.set(b0, b1, b2, 1n+Nat.add(k, j), mem, b), n)))
    case Con{+x, +rest} 0n:
      (_, d) = h
      (byte.new(n, w, j, mem, b, b0, b1, b2, hw), byte.after(rest, 1n+j, j, p, mem, b, b0, b1, b2, n, few, hk, Sa.next(j), Sa.in.rest(x, rest, j, p, q), d))
    case Con{+x, +rest} 1n++k:
      (a, d) = h
      (Sa.is.move(n, x, A.Mem.word(j, mem), A.Mem.word(j, A.Mem.byte.set(b0, b1, b2, 1n+Nat.add(k, j), mem, b)), byte.other(b0, b1, b2, 1n+Nat.add(k, j), j, p, mem, b, few, hk, Sa.in.first(x, rest, j, p, q), Sa.above(k, j)), a),
        (%K.add.succ(k, j) : Sa.Mems(Nt.Wds.set(rest, k, w), 1n+j, A.Mem.byte.set(b0, b1, b2, _, mem, b), n);
         mems.byte(rest, k, 1n+j, p, mem, w, b, b0, b1, b2, n, few, (%Equal.sym(Nat, Nat.add(k, 1n+j), 1n+Nat.add(k, j), K.add.succ(k, j)) : A.Has(p, _); hk : A.Has(p, Nat.add(k, 1n+j))), Sa.in.rest(x, rest, j, p, q), d, (%Equal.sym(Nat, Nat.add(k, 1n+j), 1n+Nat.add(k, j), K.add.succ(k, j)) : Re.Is(n, w, H.hi(New(b0, b1, b2, _, mem, b)), H.lo(New(b0, b1, b2, _, mem, b))); hw : Re.Is(n, w, H.hi(New(b0, b1, b2, Nat.add(k, 1n+j), mem, b)), H.lo(New(b0, b1, b2, Nat.add(k, 1n+j), mem, b)))))
         : Sa.Mems(Nt.Wds.set(rest, k, w), 1n+j, A.Mem.byte.set(b0, b1, b2, 1n+Nat.add(k, j), mem, b), n)))
