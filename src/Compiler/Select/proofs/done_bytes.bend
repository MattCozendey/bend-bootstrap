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
import ../../Runtime/proofs/gc_lin.bend as L
import ./turn_bytes.bend as By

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
  Nat.double(Nat.double(Nat.double(n)))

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
      Equal.trans(Nat, 1n+Place.a(Nt.Place.of(p, 1n+a)), Nat.add(Nt.Byte.words(1n+p), 1n+a), 1n+Nat.add(Nt.Byte.words(1n+p), a), place.next(p, 1n+a), K.add.succ(Nt.Byte.words(1n+p), a))

# the bytes up to it are fewer than those of the memory below its word
def place.count(n: Nat, +a: Nat) -> Gc.Le(Nat.add(eight(a), 1n+n), eight(Place.a(Nt.Place.of(n, 1n+a)))):
  match n:
    case 0n:
      L.lin([eight(a)], L.P{L.V{0n}, L.C{1n}}, L.P{L.C{8n}, L.V{0n}}, Nil{}, Unit{}, {==})
    case 1n:
      L.lin([eight(a)], L.P{L.V{0n}, L.C{2n}}, L.P{L.C{8n}, L.V{0n}}, Nil{}, Unit{}, {==})
    case 2n:
      L.lin([eight(a)], L.P{L.V{0n}, L.C{3n}}, L.P{L.C{8n}, L.V{0n}}, Nil{}, Unit{}, {==})
    case 3n:
      L.lin([eight(a)], L.P{L.V{0n}, L.C{4n}}, L.P{L.C{8n}, L.V{0n}}, Nil{}, Unit{}, {==})
    case 4n:
      L.lin([eight(a)], L.P{L.V{0n}, L.C{5n}}, L.P{L.C{8n}, L.V{0n}}, Nil{}, Unit{}, {==})
    case 5n:
      L.lin([eight(a)], L.P{L.V{0n}, L.C{6n}}, L.P{L.C{8n}, L.V{0n}}, Nil{}, Unit{}, {==})
    case 6n:
      L.lin([eight(a)], L.P{L.V{0n}, L.C{7n}}, L.P{L.C{8n}, L.V{0n}}, Nil{}, Unit{}, {==})
    case 7n:
      L.lin([eight(a)], L.P{L.V{0n}, L.C{8n}}, L.P{L.C{8n}, L.V{0n}}, Nil{}, Unit{}, {==})
    case 8n+(+p):
      L.lin([eight(a), p, eight(Place.a(Nt.Place.of(p, 2n+a)))], L.P{L.V{0n}, L.P{L.C{9n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.P{L.C{8n}, L.V{0n}}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}}], (place.count(p, 1n+a), Unit{}), {==})

# One byte more
# -------------

def snoc(xs: List<&2, Word(8n)>, x: Word(8n)) -> List<&2, Word(8n)>:
  List.append(&2, Word(8n), xs, [x])

def snoc.len(xs: List<&2, Word(8n)>, +x: Word(8n)) -> {By.len(snoc(xs, x)) == 1n+By.len(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, By.len(snoc(rest, x)), 1n+By.len(rest), snoc.len(rest, x))

# the place p gets the byte b in the memory m, and the bytes xs are from the address a on then
def Put(+p: Nt.Place, +b: Word(8n), +m: List<&2, Nt.Wd>, +xs: List<&2, Word(8n)>, +a: Nat) -> Data:
  Hp.Ex(Nt.Wd, r => Gc.And({Nt.Raw.put(Place.i(p), Nt.Mem.get(m, Place.a(p)), b) == Some{r} : Maybe<&2, Nt.Wd>}, By.words(xs, Nt.Wds.set(m, Place.a(p), r), a)))

# a word with fewer than 8 bytes xs, which has ys with the new one
def put.word(+i: Nat, +b: Word(8n), +m: List<&2, Nt.Wd>, +a: Nat, +xs: List<&2, Word(8n)>, +ys: List<&2, Word(8n)>, get: {Nt.Mem.get(m, a) == Nt.Wd.raw{xs} : Nt.Wd}, e: {Nt.Raw.put(i, Nt.Wd.raw{xs}, b) == Some{Nt.Wd.raw{ys}} : Maybe<&2, Nt.Wd>},
  +one: {Hp.Mem.words(Nt.Byte.words(By.len(ys)), Nt.Wds.set(m, a, Nt.Wd.raw{ys}), a) == [Nt.Mem.get(Nt.Wds.set(m, a, Nt.Wd.raw{ys}), a)] : List<&2, Nt.Wd>}, +w: {[Nt.Wd.raw{ys}] == Nt.Bytes.words(ys) : List<&2, Nt.Wd>}) -> Put(Nt.Place{a, i}, b, m, ys, a):
  (Nt.Wd.raw{ys}, ((%Equal.sym(Nt.Wd, Nt.Mem.get(m, a), Nt.Wd.raw{xs}, get) : {Nt.Raw.put(i, _, b) == Some{Nt.Wd.raw{ys}} : Maybe<&2, Nt.Wd>}; e),
    Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(Nt.Byte.words(By.len(ys)), Nt.Wds.set(m, a, Nt.Wd.raw{ys}), a), [Nt.Mem.get(Nt.Wds.set(m, a, Nt.Wd.raw{ys}), a)], Nt.Bytes.words(ys), one,
      Equal.trans(List<&2, Nt.Wd>, [Nt.Mem.get(Nt.Wds.set(m, a, Nt.Wd.raw{ys}), a)], [Nt.Wd.raw{ys}], Nt.Bytes.words(ys), M.words.eq(Nt.Mem.get(Nt.Wds.set(m, a, Nt.Wd.raw{ys}), a), Nt.Wd.raw{ys}, Nil{}, Nil{}, M.get.same(m, a, Nt.Wd.raw{ys}), {==}), w))))

# the place is past the word at a, which stays
def put.next(+p: Nt.Place, +b: Word(8n), +m: List<&2, Nt.Wd>, +a: Nat, +w: Nt.Wd, +xs: List<&2, Word(8n)>, +past: Gc.Le(1n+a, Place.a(p)), +get: {Nt.Mem.get(m, a) == w : Nt.Wd}, h: Put(p, b, m, xs, 1n+a)) ->
  Hp.Ex(Nt.Wd, r => Gc.And({Nt.Raw.put(Place.i(p), Nt.Mem.get(m, Place.a(p)), b) == Some{r} : Maybe<&2, Nt.Wd>},
    {Con{Nt.Mem.get(Nt.Wds.set(m, Place.a(p), r), a), Hp.Mem.words(Nt.Byte.words(By.len(xs)), Nt.Wds.set(m, Place.a(p), r), 1n+a)} == Con{w, Nt.Bytes.words(xs)} : List<&2, Nt.Wd>})):
  (+r, eh) = h
  +g = {eh : Gc.And({Nt.Raw.put(Place.i(p), Nt.Mem.get(m, Place.a(p)), b) == Some{r} : Maybe<&2, Nt.Wd>}, By.words(xs, Nt.Wds.set(m, Place.a(p), r), 1n+a))}
  (r, (L.fst({Nt.Raw.put(Place.i(p), Nt.Mem.get(m, Place.a(p)), b) == Some{r} : Maybe<&2, Nt.Wd>}, By.words(xs, Nt.Wds.set(m, Place.a(p), r), 1n+a), g),
    M.words.eq(Nt.Mem.get(Nt.Wds.set(m, Place.a(p), r), a), w, Hp.Mem.words(Nt.Byte.words(By.len(xs)), Nt.Wds.set(m, Place.a(p), r), 1n+a), Nt.Bytes.words(xs),
      Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m, Place.a(p), r), a), Nt.Mem.get(m, a), w, M.get.other(m, Place.a(p), a, r, M.ne.gt(Place.a(p), a, past)), get),
      L.snd({Nt.Raw.put(Place.i(p), Nt.Mem.get(m, Place.a(p)), b) == Some{r} : Maybe<&2, Nt.Wd>}, By.words(xs, Nt.Wds.set(m, Place.a(p), r), 1n+a), g))))

# LEMMA: the byte b after the bytes xs, which are from the address a on
def put.byte(xs: List<&2, Word(8n)>, +b: Word(8n), +m: List<&2, Nt.Wd>, +a: Nat, +h: By.words(xs, m, a)) -> Put(Nt.Place.of(By.len(xs), a), b, m, snoc(xs, b), a):
  match xs:
    case Nil{}:
      (Nt.Wd.raw{[b]}, ({==}, M.words.eq(Nt.Mem.get(Nt.Wds.set(m, a, Nt.Wd.raw{[b]}), a), Nt.Wd.raw{[b]}, Nil{}, Nil{}, M.get.same(m, a, Nt.Wd.raw{[b]}), {==})))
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
      put.next(Nt.Place.of(By.len(rest), 1n+a), b, m, a, Nt.Wd.raw{[x1, x2, x3, x4, x5, x6, x7, x8]}, snoc(rest, b), place.low(By.len(rest), 1n+a), By.first(Nt.Bytes.words(rest), Hp.Mem.words(Nt.Byte.words(By.len(rest)), m, 1n+a), Nt.Mem.get(m, a), Nt.Wd.raw{[x1, x2, x3, x4, x5, x6, x7, x8]}, h),
        put.byte(rest, b, m, 1n+a, Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, ws => Hk.tail(ws), Con{Nt.Mem.get(m, a), Hp.Mem.words(Nt.Byte.words(By.len(rest)), m, 1n+a)}, Con{Nt.Wd.raw{[x1, x2, x3, x4, x5, x6, x7, x8]}, Nt.Bytes.words(rest)}, h)))

# All of them
# -----------

# LEMMA: the bytes xs, that come after the bytes rs, which are in reverse here
def bytes.all(xs: List<&2, Word(8n)>, +rs: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +pages: Nat, +end: Nat, +a: Nat, +e: {end == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Gc.Le(Nat.add(Nt.Byte.words(By.len(By.Back(rs, xs))), a), end), +h: By.words(By.Back(rs, xs), m, a)) ->
  {Nt.Mem.bytes(By.len(xs), By.len(rs), a, m, pages) == Some{xs} : Maybe<&2, List<&2, Word(8n)>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Mem.byte(m, pages, Nt.Place.of(By.len(rs), a)), Some{Nt.Wd.word{8n, x}}, By.byte.at(By.len(rs), By.Back(rs, Con{x, rest}), x, m, pages, end, a, e, le, By.back.next(rs, x, rest), h)) :
        {Nt.Bytes.con(_, Nt.Mem.bytes(By.len(rest), 1n+By.len(rs), a, m, pages)) == Some{Con{x, rest}} : Maybe<&2, List<&2, Word(8n)>>}
      %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Nt.Mem.bytes(By.len(rest), 1n+By.len(rs), a, m, pages), Some{rest}, bytes.all(rest, Con{x, rs}, m, pages, end, a, e, le, h)) : {Nt.Bytes.con(Some{Nt.Wd.word{8n, x}}, _) == Some{Con{x, rest}} : Maybe<&2, List<&2, Word(8n)>>}
      {==}

# LEMMA: the host reads the bytes that the word 0 names
def read.all(+m: List<&2, Nt.Wd>, +pages: Nat, +end: Nat, +a: Nat, +bs: List<&2, Word(8n)>, +e: {end == Nat.mul(pages, Nt.Page.words()) : Nat}, +get: {Nt.Mem.get(m, 0n) == Nt.Wd.slot{a, By.len(bs)} : Nt.Wd}, +fits: {Nt.Nat.fits8(a) == True{} : Bool}, +le: Gc.Le(Nat.add(Nt.Byte.words(By.len(bs)), a), end), +h: By.words(bs, m, a)) ->
  {Nt.Mem.read(m, pages, Nt.Mem.get(m, 0n)) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Nt.Wd, Nt.Mem.get(m, 0n), Nt.Wd.slot{a, By.len(bs)}, get) : {Nt.Mem.read(m, pages, _) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(Bool, Nt.Mem.has_bytes(a, By.len(bs), pages), True{}, K.and.i(Nt.Nat.fits8(a), Nat.is_le(Nat.add(Nt.Byte.words(By.len(bs)), a), Nat.mul(pages, Nt.Page.words())), fits, (%e : Gc.Le(Nat.add(Nt.Byte.words(By.len(bs)), a), _); le))) :
    {Nt.State.read.if(_, Nt.Mem.bytes(By.len(bs), 0n, a, m, pages)) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>}
  bytes.all(bs, Nil{}, m, pages, end, a, e, le, h)
