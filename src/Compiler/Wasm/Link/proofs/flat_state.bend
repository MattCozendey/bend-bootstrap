# Link: the second memory
# =======================
#
# get, set: a word of the arrays is read, or written. within.*: the words are in the two memories
# after a write to the second one, or with more pages of it.

import Base
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/memstep.bend as Ms
import ./nums.bend as Nu
import ./rel.bend as Re
import ./state.bend as Sa
import ./writes.bend as Wr
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/arith.bend as A1
import ../../../Spirv/Link/proofs/terms.bend as Te
import ./terms.bend as Te2

# The words
# ---------

# k words from the word j on are in p pages

def In(k: Nat, j: Nat, p: Nat) -> Data:
  K.Yes(Nat.is_le(Nat.add(k, j), A.Pages.words(p)))

def in.rest(+k: Nat, +j: Nat, -p: Nat, h: In(1n+k, j, p)) -> In(k, 1n+j, p):
  %Equal.sym(Nat, Nat.add(k, 1n+j), 1n+Nat.add(k, j), K.add.succ(k, j)) : K.Yes(Nat.is_le(_, A.Pages.words(p)))
  h

def in.at(+k: Nat, +j: Nat, +p: Nat, h: In(1n+k, j, p), +i: Nat, l: K.Yes(Nat.is_lt(i, k))) -> A.Has(p, Nat.add(1n+i, j)):
  K.le.lt(Nat.add(1n+i, j), A.Pages.words(p), K.le.trans(1n+Nat.add(1n+i, j), Nat.add(1n+k, j), A.Pages.words(p), (%K.add.comm(j, 1n+i) : K.Yes(Nat.is_le(1n+_, 1n+Nat.add(k, j))); %K.add.comm(j, k) : K.Yes(Nat.is_le(1n+Nat.add(j, 1n+i), 1n+_)); K.le.mono(j, 1n+i, k, K.lt.le(i, k, l)) : K.Yes(Nat.is_le(1n+Nat.add(1n+i, j), 1n+Nat.add(k, j)))), h))

# the word i of ws, or that of a place where nothing was written
def At(ws: Sa.Wds(), i: Nat) -> Nt.Wd:
  Maybe.default(&2, Nt.Wd, Nt.Wds.get(ws, i), Nt.Flat.word())

def get(k: Nat, ws: Sa.Wds(), i: Nat, +j: Nat, +mem: Mm.Wasm.Bytes, -n: Nu.Nums, h: Sa.Cells(k, j, ws, mem, n), l: K.Yes(Nat.is_lt(i, k))) -> Re.Is(n, At(ws, i), H.hi(A.Mem.word(Nat.add(i, j), mem)), H.lo(A.Mem.word(Nat.add(i, j), mem))):
  match k ws i:
    case 0n +ws0 +i0:
      K.lt.zero(Re.Is(n, At(ws0, i0), H.hi(A.Mem.word(Nat.add(i0, j), mem)), H.lo(A.Mem.word(Nat.add(i0, j), mem))), i0, l)
    case 1n+_ _ 0n:
      (a, _) = h
      a
    case 1n+k2 Nil{} 1n++p:
      (_, b) = h
      %K.add.succ(p, j) : Re.Is(n, Nt.Flat.word(), H.hi(A.Mem.word(_, mem)), H.lo(A.Mem.word(_, mem)))
      get(k2, ws, p, 1n+j, mem, n, b, l)
    case 1n+k2 Con{_, +rest} 1n++p:
      (_, b) = h
      %K.add.succ(p, j) : Re.Is(n, At(rest, p), H.hi(A.Mem.word(_, mem)), H.lo(A.Mem.word(_, mem)))
      get(k2, rest, p, 1n+j, mem, n, b, l)

def few(+f: Nt.Wd, +max: Nat, +mem: Ms.Two, -n: Nu.Nums, +hm: A.Few(max), h: Sa.Arrays(f, max, mem, n)) -> A.Few(Ms.Two.q(mem)):
  (_, r) = h
  (c, _) = r
  -t1 = Cmp.is_le(Nat.cmp(Ms.Two.q(mem), U32.to_nat(65536)))
  Bo.to(True{}, t1, Equal.sym(Bool, t1, True{}, K.le.trans(Ms.Two.q(mem), max, U32.to_nat(65536), c, Bo.to(True{}, Te2.is_le.of2(max), Equal.sym(Bool, Te2.is_le.of2(max), True{}, hm), {==}))), {==})

# words after the word i
def after(k: Nat, ws: Sa.Wds(), +j: Nat, +i: Nat, +p: Nat, +mem: Mm.Wasm.Bytes, +v: Word(64n), -n: Nu.Nums, +few: A.Few(p), +hi: A.Has(p, i), +l: K.Yes(Nat.is_lt(i, j)), +q: In(k, j, p), h: Sa.Cells(k, j, ws, mem, n)) -> Sa.Cells(k, j, ws, A.Mem.set(i, mem, v), n):
  match k ws:
    case 0n _:
      Unit{}
    case 1n++k2 Nil{}:
      (a, b) = h
      (Sa.is.move(n, Nt.Flat.word(), A.Mem.word(j, mem), A.Mem.word(j, A.Mem.set(i, mem, v)), Sa.word.other(i, j, p, mem, v, few, hi, A1.lt.back(k2, j, A.Pages.words(p), q), K.lt.ne(i, j, l)), a),
        after(k2, ws, 1n+j, i, p, mem, v, n, few, hi, K.lt.succ(i, j, l), in.rest(k2, j, p, q), b))
    case 1n++k2 Con{+w, +rest}:
      (a, b) = h
      (Sa.is.move(n, w, A.Mem.word(j, mem), A.Mem.word(j, A.Mem.set(i, mem, v)), Sa.word.other(i, j, p, mem, v, few, hi, A1.lt.back(k2, j, A.Pages.words(p), q), K.lt.ne(i, j, l)), a),
        after(k2, rest, 1n+j, i, p, mem, v, n, few, hi, K.lt.succ(i, j, l), in.rest(k2, j, p, q), b))

# the word i of ws changes, and it is there after that
def set(k: Nat, ws: Sa.Wds(), i: Nat, +j: Nat, +p: Nat, +mem: Mm.Wasm.Bytes, +w: Nt.Wd, +v: Word(64n), -n: Nu.Nums, +few: A.Few(p), +q: In(k, j, p), +l: K.Yes(Nat.is_lt(i, k)), h: Sa.Cells(k, j, ws, mem, n), hw: Re.Is(n, w, H.hi(v), H.lo(v))) ->
  Sa.Cells(k, j, Nt.Flat.sets(ws, i, w), A.Mem.set(Nat.add(i, j), mem, v), n):
  match k ws i:
    case 0n +ws0 +i0:
      K.lt.zero(Sa.Cells(0n, j, Nt.Flat.sets(ws0, i0, w), A.Mem.set(Nat.add(i0, j), mem, v), n), i0, l)
    case 1n++k2 Nil{} 0n:
      (_, b) = h
      (Sa.word.new(n, w, j, mem, v, hw), after(k2, ws, 1n+j, j, p, mem, v, n, few, A1.lt.back(k2, j, A.Pages.words(p), q), A1.lt.next(j), in.rest(k2, j, p, q), b))
    case 1n++k2 Nil{} 1n++i2:
      (a, b) = h
      (Sa.is.move(n, Nt.Flat.word(), A.Mem.word(j, mem), A.Mem.word(j, A.Mem.set(1n+Nat.add(i2, j), mem, v)), Sa.word.other(1n+Nat.add(i2, j), j, p, mem, v, few, in.at(k2, j, p, q, i2, l), A1.lt.back(k2, j, A.Pages.words(p), q), Sa.above(i2, j)), a),
        (%K.add.succ(i2, j) : Sa.Cells(k2, 1n+j, Nt.Flat.sets(ws, i2, w), A.Mem.set(_, mem, v), n);
         set(k2, ws, i2, 1n+j, p, mem, w, v, n, few, in.rest(k2, j, p, q), l, b, hw)
         : Sa.Cells(k2, 1n+j, Nt.Flat.sets(ws, i2, w), A.Mem.set(1n+Nat.add(i2, j), mem, v), n)))
    case 1n++k2 Con{_, +rest} 0n:
      (_, b) = h
      (Sa.word.new(n, w, j, mem, v, hw), after(k2, rest, 1n+j, j, p, mem, v, n, few, A1.lt.back(k2, j, A.Pages.words(p), q), A1.lt.next(j), in.rest(k2, j, p, q), b))
    case 1n++k2 Con{+x, +rest} 1n++i2:
      (a, b) = h
      (Sa.is.move(n, x, A.Mem.word(j, mem), A.Mem.word(j, A.Mem.set(1n+Nat.add(i2, j), mem, v)), Sa.word.other(1n+Nat.add(i2, j), j, p, mem, v, few, in.at(k2, j, p, q, i2, l), A1.lt.back(k2, j, A.Pages.words(p), q), Sa.above(i2, j)), a),
        (%K.add.succ(i2, j) : Sa.Cells(k2, 1n+j, Nt.Flat.sets(rest, i2, w), A.Mem.set(_, mem, v), n);
         set(k2, rest, i2, 1n+j, p, mem, w, v, n, few, in.rest(k2, j, p, q), l, b, hw)
         : Sa.Cells(k2, 1n+j, Nt.Flat.sets(rest, i2, w), A.Mem.set(1n+Nat.add(i2, j), mem, v), n)))

# The word of Native for the second memory
# ----------------------------------------

# no word of the first memory says what it is
def ghost(m: Sa.Wds(), +mem: Mm.Wasm.Bytes, -n: Nu.Nums, +ws: Sa.Wds(), +q: Nat, h: Sa.Mems(m, 0n, mem, n)) -> Sa.Mems(Te.set.at(m, ws, q), 0n, mem, n):
  match m:
    case Nil{}:
      (Sa.raw.any(n, H.hi(A.Mem.word(0n, mem)), H.lo(A.Mem.word(0n, mem))), (Unit{}, Unit{}))
    case Con{_, Nil{}}:
      (a, _) = h
      (a, (Unit{}, Unit{}))
    case Con{_, Con{_, _}}:
      (a, b) = h
      (_, c) = b
      (a, (Unit{}, c))

def within.new(+m: Sa.Wds(), +pages: Nat, +max: Nat, +mem: Ms.Two, +mem2: Ms.Two, +n: Nu.Nums, +ws: Sa.Wds(), +q: Nat, h: Sa.Within(m, pages, max, mem, n), a: Sa.Arrays(Nt.Wd.flat{ws, q}, max, mem2, n)) -> Sa.Within(Te.set.at(m, ws, q), pages, max, mem2, n):
  (i, r) = h
  (c, _) = r
  +t1 = Nt.Mem.get(Te.set.at(m, ws, q), Nt.Flat.at())
  +c2 = {c : A.Has(pages, Nt.Flat.at())}
  (Wr.set.in(m, Nt.Flat.at(), Nt.Wd.flat{ws, q}, pages, i, c2), (c2, (%Equal.sym(Nt.Wd, t1, Nt.Wd.flat{ws, q}, {\{Nil: {==}; \{Con: _ => \{Nil: {==}; \{Con: _ => _ => {==}; \{}}}; \{}}} : @m2: Sa.Wds() -> {Nt.Mem.get(Te.set.at(m2, ws, q), Nt.Flat.at()) == Nt.Wd.flat{ws, q} : Nt.Wd}}(m)) : Sa.Arrays(_, max, mem2, n); a : Sa.Arrays(t1, max, mem2, n))))

def arrays(-m: Sa.Wds(), -pages: Nat, -max: Nat, -mem: Ms.Two, -n: Nu.Nums, h: Sa.Within(m, pages, max, mem, n)) -> Sa.Arrays(Nt.Mem.get(m, Nt.Flat.at()), max, mem, n):
  (_, r) = h
  (_, d) = r
  d
# Reads and writes
# ----------------


# the pages that Native has are those of the memory
def has(+f: Nt.Wd, +max: Nat, +mem: Ms.Two, -n: Nu.Nums, +a: Nat, l: K.Yes(Nt.Mem.has(a, Nt.Flat.pages(f))), h: Sa.Arrays(f, max, mem, n)) -> A.Has(Ms.Two.q(mem), a):
  (e, _) = h
  %e : K.Yes(Nt.Mem.has(a, _))
  l

def has.max(+f: Nt.Wd, +max: Nat, +mem: Ms.Two, -n: Nu.Nums, +a: Nat, l: A.Has(Ms.Two.q(mem), a), h: Sa.Arrays(f, max, mem, n)) -> A.Has(max, a):
  (_, r) = h
  (c, _) = r
  Wr.has.grown(a, Ms.Two.q(mem), max, l, c)

def read(+f: Nt.Wd, +max: Nat, +mem: Ms.Two, -n: Nu.Nums, +a: Nat, l: A.Has(max, a), h: Sa.Arrays(f, max, mem, n)) -> Re.Is(n, At(Nt.Flat.ws(f), a), H.hi(A.Mem.word(a, Ms.Two.f(mem))), H.lo(A.Mem.word(a, Ms.Two.f(mem)))):
  (_, r) = h
  (_, d) = r
  %K.add.zero(a) : Re.Is(n, At(Nt.Flat.ws(f), a), H.hi(A.Mem.word(_, Ms.Two.f(mem))), H.lo(A.Mem.word(_, Ms.Two.f(mem))))
  get(A.Pages.words(max), Nt.Flat.ws(f), a, 0n, Ms.Two.f(mem), n, d, l)

def write(+f: Nt.Wd, +max: Nat, +mem: Ms.Two, +n: Nu.Nums, +a: Nat, +w: Nt.Wd, +v: Word(64n), +hm: A.Few(max), l: A.Has(max, a), h: Sa.Arrays(f, max, mem, n), hw: Re.Is(n, w, H.hi(v), H.lo(v))) ->
  Sa.Arrays(Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(f), a, w), Nt.Flat.pages(f)}, max, Ms.Two.far(mem, A.Mem.set(a, Ms.Two.f(mem), v)), n):
  (e, r) = h
  (c, d) = r
  (e, (c, (%K.add.zero(a) : Sa.Cells(A.Pages.words(max), 0n, Nt.Flat.sets(Nt.Flat.ws(f), a, w), A.Mem.set(_, Ms.Two.f(mem), v), n);
    set(A.Pages.words(max), Nt.Flat.ws(f), a, 0n, max, Ms.Two.f(mem), w, v, n, hm, (%Equal.sym(Nat, Nat.add(A.Pages.words(max), 0n), A.Pages.words(max), K.add.zero(A.Pages.words(max))) : K.Yes(Nat.is_le(_, A.Pages.words(max))); K.le.refl(A.Pages.words(max))), l, d, hw)
    : Sa.Cells(A.Pages.words(max), 0n, Nt.Flat.sets(Nt.Flat.ws(f), a, w), A.Mem.set(a, Ms.Two.f(mem), v), n))))

# with k pages more
def grown(+f: Nt.Wd, +max: Nat, +mem: Ms.Two, +n: Nu.Nums, +k: Nat, l: K.Yes(Nat.is_le(Nat.add(k, Ms.Two.q(mem)), max)), h: Sa.Arrays(f, max, mem, n)) ->
  Sa.Arrays(Nt.Wd.flat{Nt.Flat.ws(f), Nat.add(k, Nt.Flat.pages(f))}, max, Ms.Two.b2(mem, k), n):
  (e, r) = h
  (_, d) = r
  (Equal.cong(Nat, Nat, x => Nat.add(k, x), Nt.Flat.pages(f), Ms.Two.q(mem), e), (l, d))
