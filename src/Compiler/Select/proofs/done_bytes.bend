# selection: the bytes of an output
# =================================
#
# Rt.output puts them into the memory one by one, from an address on, 8 to a word. The host
# reads them from there.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_keep.bend as Hk
import ../../Runtime/proofs/gc_mem.bend as M
import ../../../Shared/proofs/lin.bend as L
import ./turn_bytes.bend as By
import ../../../Shared/shared.bend as Sd
import ./terms.bend as Te
import ../../Spirv/Link/proofs/terms.bend as Te2
import ../../Runtime/proofs/terms.bend as Te3

# Places
# ------

def Place.a(p: Nt.Place) -> Nat:
  match p:
    case Nt.Place{a, _}:
      a

def Place.i(p: Nt.Place) -> Nat:
  match p:
    case Nt.Place{_, i}:
      i

def eight(n: Nat) -> Nat:
  Te2.double.of2(n)

# the byte n from the address a on is not before a
def place.low(n: Nat, +a: Nat) -> Gc.Le(a, Place.a(Nt.Place.of(n, a))):
  match n:
    case 0n:
      K.le.refl(a)
    case 1n:
      K.le.refl(a)
    case 2n:
      K.le.refl(a)
    case 3n:
      K.le.refl(a)
    case 4n:
      K.le.refl(a)
    case 5n:
      K.le.refl(a)
    case 6n:
      K.le.refl(a)
    case 7n:
      K.le.refl(a)
    case 8n+(+p):
      K.le.trans(a, 1n+a, Place.a(Nt.Place.of(p, 1n+a)), K.le.succ(a, a, K.le.refl(a)), place.low(p, 1n+a))

# it is in the last of the words that 1 + n bytes take
def place.next(n: Nat, +a: Nat) -> {1n+Place.a(Nt.Place.of(n, a)) == Nat.add(Nt.Byte.words(1n+n), a) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n+(+p):
      %K.add.succ(Nt.Byte.words(1n+p), a) : {1n+Place.a(Nt.Place.of(p, 1n+a)) == _ : Nat}
      place.next(p, 1n+a)

# the bytes up to it are fewer than those of the memory below its word
def place.count(n: Nat, +a: Nat) -> Gc.Le(Nat.add(eight(a), 1n+n), eight(Place.a(Nt.Place.of(n, 1n+a)))):
  match n:
    case 0n:
      L.le([eight(a)], Nil{}, L.P{L.V{0n}, L.C{1n}}, L.P{L.C{8n}, L.V{0n}}, {==})
    case 1n:
      L.le([eight(a)], Nil{}, L.P{L.V{0n}, L.C{2n}}, L.P{L.C{8n}, L.V{0n}}, {==})
    case 2n:
      L.le([eight(a)], Nil{}, L.P{L.V{0n}, L.C{3n}}, L.P{L.C{8n}, L.V{0n}}, {==})
    case 3n:
      L.le([eight(a)], Nil{}, L.P{L.V{0n}, L.C{4n}}, L.P{L.C{8n}, L.V{0n}}, {==})
    case 4n:
      L.le([eight(a)], Nil{}, L.P{L.V{0n}, L.C{5n}}, L.P{L.C{8n}, L.V{0n}}, {==})
    case 5n:
      L.le([eight(a)], Nil{}, L.P{L.V{0n}, L.C{6n}}, L.P{L.C{8n}, L.V{0n}}, {==})
    case 6n:
      L.le([eight(a)], Nil{}, L.P{L.V{0n}, L.C{7n}}, L.P{L.C{8n}, L.V{0n}}, {==})
    case 7n:
      L.le([eight(a)], Nil{}, L.P{L.V{0n}, L.C{8n}}, L.P{L.C{8n}, L.V{0n}}, {==})
    case 8n+(+p):
      L.le([eight(a), p, eight(Place.a(Nt.Place.of(p, 2n+a)))], [L.F{L.P{L.P{L.C{8n}, L.V{0n}}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}}], L.P{L.V{0n}, L.P{L.C{9n}, L.V{1n}}}, L.V{2n}, (place.count(p, 1n+a), {==}))

# One byte more
# -------------

def snoc(xs: List<&2, Word(8n)>, x: Word(8n)) -> List<&2, Word(8n)>:
  List.append(&2, Word(8n), xs, [x])

def snoc.len(xs: List<&2, Word(8n)>, +x: Word(8n)) -> {Sd.Name.len(snoc(xs, x)) == 1n+Sd.Name.len(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %snoc.len(rest, x) : {1n+Sd.Name.len(snoc(rest, x)) == 1n+_ : Nat}
      {==}

# the place p gets the byte b in the memory m, and the bytes xs are from the address a on then
def Put(+p: Nt.Place, +b: Word(8n), +m: List<&2, Nt.Wd>, +xs: List<&2, Word(8n)>, +a: Nat) -> Data:
  Hp.Ex(Nt.Wd, r => Gc.And({Nt.Raw.put(Place.i(p), Nt.Mem.get(m, Place.a(p)), b) == Some{r} : Maybe<&2, Nt.Wd>}, By.words(xs, Nt.Wds.set(m, Place.a(p), r), a)))

# a word with fewer than 8 bytes xs, which has ys with the new one
def put.word(+i: Nat, +b: Word(8n), +m: List<&2, Nt.Wd>, +a: Nat, +xs: List<&2, Word(8n)>, +ys: List<&2, Word(8n)>, get: {Nt.Mem.get(m, a) == Nt.Wd.raw{xs} : Nt.Wd}, e: {Nt.Raw.put(i, Nt.Wd.raw{xs}, b) == Some{Nt.Wd.raw{ys}} : Maybe<&2, Nt.Wd>},
  +one: {Hp.Mem.words(Te.words.len(ys), Nt.Wds.set(m, a, Nt.Wd.raw{ys}), a) == [Nt.Mem.get(Nt.Wds.set(m, a, Nt.Wd.raw{ys}), a)] : List<&2, Nt.Wd>}, +w: {[Nt.Wd.raw{ys}] == Nt.Bytes.words(ys) : List<&2, Nt.Wd>}) -> Put(Nt.Place{a, i}, b, m, ys, a):
  -t1 = Hp.Mem.words(Te.words.len(ys), Nt.Wds.set(m, a, Nt.Wd.raw{ys}), a)
  (Nt.Wd.raw{ys}, ((%Equal.sym(Nt.Wd, Nt.Mem.get(m, a), Nt.Wd.raw{xs}, get) : {Nt.Raw.put(i, _, b) == Some{Nt.Wd.raw{ys}} : Maybe<&2, Nt.Wd>}; e),
    (%w : {t1 == _ : List<&2, Nt.Wd>}; %M.words.eq(Nt.Mem.get(Nt.Wds.set(m, a, Nt.Wd.raw{ys}), a), Nt.Wd.raw{ys}, Nil{}, Nil{}, M.get.same(m, a, Nt.Wd.raw{ys}), {==}) : {t1 == _ : List<&2, Nt.Wd>}; one)))

# the place is past the word at a, which stays
def put.next(+p: Nt.Place, +b: Word(8n), +m: List<&2, Nt.Wd>, +a: Nat, +w: Nt.Wd, +xs: List<&2, Word(8n)>, +past: Gc.Le(1n+a, Place.a(p)), +get: {Nt.Mem.get(m, a) == w : Nt.Wd}, h: Put(p, b, m, xs, 1n+a)) ->
  Hp.Ex(Nt.Wd, r => Gc.And({Nt.Raw.put(Place.i(p), Nt.Mem.get(m, Place.a(p)), b) == Some{r} : Maybe<&2, Nt.Wd>},
    {Con{Nt.Mem.get(Nt.Wds.set(m, Place.a(p), r), a), Hp.Mem.words(Te.words.len(xs), Nt.Wds.set(m, Place.a(p), r), 1n+a)} == Con{w, Nt.Bytes.words(xs)} : List<&2, Nt.Wd>})):
  (+r, eh) = h
  -t2 = Nt.Raw.put(Place.i(p), Nt.Mem.get(m, Place.a(p)), b)
  -t1 = Nt.Wds.set(m, Place.a(p), r)
  -t3 = By.words(xs, t1, 1n+a)
  +g = {eh : Gc.And({t2 == Some{r} : Maybe<&2, Nt.Wd>}, t3)}
  (r, (K.p2.fst({t2 == Some{r} : Maybe<&2, Nt.Wd>}, t3, g),
    M.words.eq(Nt.Mem.get(t1, a), w, Hp.Mem.words(Te.words.len(xs), t1, 1n+a), Nt.Bytes.words(xs),
      (%get : {Nt.Mem.get(t1, a) == _ : Nt.Wd}; M.get.other(m, Place.a(p), a, r, M.ne.gt(Place.a(p), a, past))),
      K.p2.snd({t2 == Some{r} : Maybe<&2, Nt.Wd>}, t3, g))))

# LEMMA: the byte b after the bytes xs, which are from the address a on
def put.byte(xs: List<&2, Word(8n)>, +b: Word(8n), +m: List<&2, Nt.Wd>, +a: Nat, +h: By.words(xs, m, a)) -> Put(Nt.Place.of(Sd.Name.len(xs), a), b, m, snoc(xs, b), a):
  match xs:
    case Nil{}:
      (Nt.Wd.raw{[b]}, ({==}, M.words.eq(Nt.Mem.get(Nt.Wds.set(m, a, Nt.Wd.raw{[b]}), a), Nt.Wd.raw{[b]}, xs, xs, M.get.same(m, a, Nt.Wd.raw{[b]}), {==})))
    case Con{+x1, Nil{}}:
      put.word(1n, b, m, a, [x1], [x1, b], By.word.at([x1], m, a, {==}, h), {==}, {==}, {==})
    case Con{+x1, Con{+x2, Nil{}}}:
      put.word(2n, b, m, a, [x1, x2], [x1, x2, b], By.word.at([x1, x2], m, a, {==}, h), {==}, {==}, {==})
    case Con{+x1, Con{+x2, Con{+x3, Nil{}}}}:
      put.word(3n, b, m, a, [x1, x2, x3], [x1, x2, x3, b], By.word.at([x1, x2, x3], m, a, {==}, h), {==}, {==}, {==})
    case Con{+x1, Con{+x2, Con{+x3, Con{+x4, Nil{}}}}}:
      put.word(4n, b, m, a, [x1, x2, x3, x4], [x1, x2, x3, x4, b], By.word.at([x1, x2, x3, x4], m, a, {==}, h), {==}, {==}, {==})
    case Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Nil{}}}}}}:
      put.word(5n, b, m, a, [x1, x2, x3, x4, x5], [x1, x2, x3, x4, x5, b], By.word.at([x1, x2, x3, x4, x5], m, a, {==}, h), {==}, {==}, {==})
    case Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Nil{}}}}}}}:
      put.word(6n, b, m, a, [x1, x2, x3, x4, x5, x6], [x1, x2, x3, x4, x5, x6, b], By.word.at([x1, x2, x3, x4, x5, x6], m, a, {==}, h), {==}, {==}, {==})
    case Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Con{+x7, Nil{}}}}}}}}:
      put.word(7n, b, m, a, [x1, x2, x3, x4, x5, x6, x7], [x1, x2, x3, x4, x5, x6, x7, b], By.word.at([x1, x2, x3, x4, x5, x6, x7], m, a, {==}, h), {==}, {==}, {==})
    case Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Con{+x7, Con{+x8, +rest}}}}}}}}:
      put.next(Nt.Place.of(Sd.Name.len(rest), 1n+a), b, m, a, Nt.Wd.raw{[x1, x2, x3, x4, x5, x6, x7, x8]}, snoc(rest, b), place.low(Sd.Name.len(rest), 1n+a), By.first(Nt.Bytes.words(rest), Hp.Mem.words(Te.words.len(rest), m, 1n+a), Nt.Mem.get(m, a), Nt.Wd.raw{[x1, x2, x3, x4, x5, x6, x7, x8]}, h),
        put.byte(rest, b, m, 1n+a, (%h : {Hk.tail(Con{Nt.Mem.get(m, a), Hp.Mem.words(Te.words.len(rest), m, 1n+a)}) == Hk.tail(_) : List<&2, Nt.Wd>}; {==})))

# All of them
# -----------

# LEMMA: the bytes xs, that come after the bytes rs, which are in reverse here
def bytes.all(xs: List<&2, Word(8n)>, +rs: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +pages: Nat, +end: Nat, +a: Nat, +e: {end == Te3.mul.of2(pages) : Nat}, +le: Gc.Le(Nat.add(Nt.Byte.words(Sd.Name.len(Sd.Name.rev(rs, xs))), a), end), +h: By.words(Sd.Name.rev(rs, xs), m, a)) ->
  {Nt.Mem.bytes(Sd.Name.len(xs), Sd.Name.len(rs), a, m, pages) == Some{xs} : Maybe<&2, List<&2, Word(8n)>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      -t1 = Nt.Mem.bytes(Sd.Name.len(rest), 1n+Sd.Name.len(rs), a, m, pages)
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Mem.byte(m, pages, Nt.Place.of(Sd.Name.len(rs), a)), Some{Nt.Wd.word{8n, x}}, By.byte.at(Sd.Name.len(rs), Sd.Name.rev(rs, xs), x, m, pages, end, a, e, le, By.back.next(rs, x, rest), h)) :
        {Nt.Bytes.con(_, t1) == Some{xs} : Maybe<&2, List<&2, Word(8n)>>}
      %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, t1, Some{rest}, bytes.all(rest, Con{x, rs}, m, pages, end, a, e, le, h)) : {Nt.Bytes.con(Some{Nt.Wd.word{8n, x}}, _) == Some{xs} : Maybe<&2, List<&2, Word(8n)>>}
      {==}
