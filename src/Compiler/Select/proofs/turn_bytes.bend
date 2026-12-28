# selection: the bytes of the input
# =================================
#
# Rt.input reads them from the last to the first, so its list has them in order.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_keep.bend as Hk
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/gc_ops.bend as O

# Lists
# -----

# the bytes rs from the last to the first, and then the bytes xs
def Back(rs: List<&2, Word(8n)>, xs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match rs:
    case Nil{}:
      xs
    case Con{x, rest}:
      Back(rest, Con{x, xs})

def len(xs: List<&2, Word(8n)>) -> Nat:
  List.length(&2, Word(8n), xs)

def at(xs: List<&2, Word(8n)>, i: Nat) -> Maybe<&2, Word(8n)>:
  List.get(&2, Word(8n), xs, i)

def back.back(xs: List<&2, Word(8n)>, +ys: List<&2, Word(8n)>, +zs: List<&2, Word(8n)>) -> {Back(Back(xs, ys), zs) == Back(ys, List.append(&2, Word(8n), xs, zs)) : List<&2, Word(8n)>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      back.back(rest, Con{x, ys}, zs)

# the bytes of xs, from the last to the first twice
def back.twice(+xs: List<&2, Word(8n)>) -> {Back(Back(xs, Nil{}), Nil{}) == xs : List<&2, Word(8n)>}:
  Equal.trans(List<&2, Word(8n)>, Back(Back(xs, Nil{}), Nil{}), List.append(&2, Word(8n), xs, Nil{}), xs, back.back(xs, Nil{}, Nil{}), K.app.nil(Word(8n), xs))

def back.len(rs: List<&2, Word(8n)>, +xs: List<&2, Word(8n)>) -> {len(Back(rs, xs)) == Nat.add(len(rs), len(xs)) : Nat}:
  match rs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.trans(Nat, len(Back(rest, Con{x, xs})), Nat.add(len(rest), 1n+len(xs)), 1n+Nat.add(len(rest), len(xs)), back.len(rest, Con{x, xs}), K.add.succ(len(rest), len(xs)))

# past the bytes rs come the bytes xs
def back.at(rs: List<&2, Word(8n)>, +xs: List<&2, Word(8n)>, +i: Nat) -> {at(Back(rs, xs), Nat.add(len(rs), i)) == at(xs, i) : Maybe<&2, Word(8n)>}:
  match rs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %K.add.succ(len(rest), i) : {at(Back(rest, Con{x, xs}), _) == at(xs, i) : Maybe<&2, Word(8n)>}
      back.at(rest, Con{x, xs}, 1n+i)

# the byte that comes after the bytes rs
def back.next(+rs: List<&2, Word(8n)>, +x: Word(8n), +xs: List<&2, Word(8n)>) -> {at(Back(Con{x, rs}, xs), len(rs)) == Some{x} : Maybe<&2, Word(8n)>}:
  %K.add.zero(len(rs)) : {at(Back(rs, Con{x, xs}), _) == Some{x} : Maybe<&2, Word(8n)>}
  back.at(rs, Con{x, xs}, 0n)

# the first k bytes
def Take(k: Nat, xs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match k xs:
    case 1n+p Con{x, rest}:
      Con{x, Take(p, rest)}
    case _ _:
      Nil{}

def take.at(k: Nat, xs: List<&2, Word(8n)>, i: Nat, lt: Gc.Lt(i, k)) -> {at(Take(k, xs), i) == at(xs, i) : Maybe<&2, Word(8n)>}:
  match k xs i:
    case 0n +ys 0n:
      K.ff({at(Take(0n, ys), 0n) == at(ys, 0n) : Maybe<&2, Word(8n)>}, lt)
    case 0n +ys 1n+(+j):
      K.ff({at(Take(0n, ys), 1n+j) == at(ys, 1n+j) : Maybe<&2, Word(8n)>}, lt)
    case 1n+_ Nil{} _:
      {==}
    case 1n+_ Con{_, _} 0n:
      {==}
    case 1n+(+p) Con{_, +rest} 1n+(+j):
      take.at(p, rest, j, lt)

# Words of the memory
# -------------------

def words(+xs: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +a: Nat) -> Data:
  {Hp.Mem.words(Nt.Byte.words(len(xs)), m, a) == Nt.Bytes.words(xs) : List<&2, Nt.Wd>}

# the first word of some bytes
def first(-ws: List<&2, Nt.Wd>, -vs: List<&2, Nt.Wd>, -v: Nt.Wd, -w: Nt.Wd, h: {Con{v, vs} == Con{w, ws} : List<&2, Nt.Wd>}) -> {v == w : Nt.Wd}:
  Equal.cong(List<&2, Nt.Wd>, Nt.Wd, ws => Nt.Mem.get(ws, 0n), Con{v, vs}, Con{w, ws}, h)

# the word at a has the first 8 of the bytes xs
def word.at(xs: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +a: Nat, some: Gc.Le(1n, len(xs)), h: words(xs, m, a)) -> {Nt.Mem.get(m, a) == Nt.Wd.raw{Take(8n, xs)} : Nt.Wd}:
  match xs:
    case Nil{}:
      K.ff({Nt.Mem.get(m, a) == Nt.Wd.raw{Nil{}} : Nt.Wd}, some)
    case Con{+x1, Nil{}}:
      first(Nil{}, Nil{}, Nt.Mem.get(m, a), Nt.Wd.raw{[x1]}, h)
    case Con{+x1, Con{+x2, Nil{}}}:
      first(Nil{}, Nil{}, Nt.Mem.get(m, a), Nt.Wd.raw{[x1, x2]}, h)
    case Con{+x1, Con{+x2, Con{+x3, Nil{}}}}:
      first(Nil{}, Nil{}, Nt.Mem.get(m, a), Nt.Wd.raw{[x1, x2, x3]}, h)
    case Con{+x1, Con{+x2, Con{+x3, Con{+x4, Nil{}}}}}:
      first(Nil{}, Nil{}, Nt.Mem.get(m, a), Nt.Wd.raw{[x1, x2, x3, x4]}, h)
    case Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Nil{}}}}}}:
      first(Nil{}, Nil{}, Nt.Mem.get(m, a), Nt.Wd.raw{[x1, x2, x3, x4, x5]}, h)
    case Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Nil{}}}}}}}:
      first(Nil{}, Nil{}, Nt.Mem.get(m, a), Nt.Wd.raw{[x1, x2, x3, x4, x5, x6]}, h)
    case Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Con{+x7, Nil{}}}}}}}}:
      first(Nil{}, Nil{}, Nt.Mem.get(m, a), Nt.Wd.raw{[x1, x2, x3, x4, x5, x6, x7]}, h)
    case Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Con{+x7, Con{+x8, +rest}}}}}}}}:
      first(Nt.Bytes.words(rest), Hp.Mem.words(Nt.Byte.words(len(rest)), m, 1n+a), Nt.Mem.get(m, a), Nt.Wd.raw{[x1, x2, x3, x4, x5, x6, x7, x8]}, h)

def some.of(xs: List<&2, Word(8n)>, -i: Nat, +x: Word(8n), h: {at(xs, i) == Some{x} : Maybe<&2, Word(8n)>}) -> Gc.Le(1n, len(xs)):
  match xs:
    case Nil{}:
      K.none.some(Word(8n), Gc.Le(1n, 0n), x, h)
    case Con{_, +rest}:
      K.le.of_zero(len(rest))

# the byte i < 8 from the address a on
def low.at(+xs: List<&2, Word(8n)>, +i: Nat, +x: Word(8n), +m: List<&2, Nt.Wd>, +pages: Nat, +end: Nat, +a: Nat, +e: {end == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Gc.Le(1n+a, end), +lt: Gc.Lt(i, 8n), +get: {at(xs, i) == Some{x} : Maybe<&2, Word(8n)>}, +h: words(xs, m, a)) ->
  {Nt.Mem.byte(m, pages, Nt.Place{a, i}) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Mem.load(m, pages, Nt.Wd.adr{a}, 0n), Some{Nt.Mem.get(m, a)}, O.load(m, pages, end, a, 0n, e, le)) : {Nt.Raw.get(_, i) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Nt.Wd, Nt.Mem.get(m, a), Nt.Wd.raw{Take(8n, xs)}, word.at(xs, m, a, some.of(xs, i, x, get), h)) : {Nt.Raw.get(Some{_}, i) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Word(8n)>, at(Take(8n, xs), i), Some{x}, Equal.trans(Maybe<&2, Word(8n)>, at(Take(8n, xs), i), at(xs, i), Some{x}, take.at(8n, xs, i, lt), get)) :
    {Maybe.map(&2, Word(8n), Nt.Wd, b => Nt.Wd.word{8n, b}, _) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}
  {==}

# the word at a is in the memory
def bound.first(+k: Nat, +a: Nat, +end: Nat, some: Gc.Le(1n, k), le: Gc.Le(Nat.add(k, a), end)) -> Gc.Le(1n+a, end):
  L.lin([k, a, end], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, [L.F{L.C{1n}, L.V{0n}}, L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], (some, (le, Unit{})), {==})

def bound.rest(+k: Nat, +a: Nat, +end: Nat, le: Gc.Le(Nat.add(1n+k, a), end)) -> Gc.Le(Nat.add(k, 1n+a), end):
  %Equal.sym(Nat, Nat.add(k, 1n+a), 1n+Nat.add(k, a), K.add.succ(k, a)) : Gc.Le(_, end)
  le

def some.words(n: Nat, some: Gc.Le(1n, n)) -> Gc.Le(1n, Nt.Byte.words(n)):
  match n:
    case 0n:
      some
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
      K.le.of_zero(Nt.Byte.words(p))

# LAW: the byte n of the bytes xs, which are in the memory from the address a on
def byte.at(n: Nat, xs: List<&2, Word(8n)>, +x: Word(8n), +m: List<&2, Nt.Wd>, +pages: Nat, +end: Nat, +a: Nat, +e: {end == Nat.mul(pages, Nt.Page.words()) : Nat}, le: Gc.Le(Nat.add(Nt.Byte.words(len(xs)), a), end), get: {at(xs, n) == Some{x} : Maybe<&2, Word(8n)>}, h: words(xs, m, a)) ->
  {Nt.Mem.byte(m, pages, Nt.Place.of(n, a)) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}:
  match n xs:
    case 0n +ys:
      +get0 = get
      low.at(ys, 0n, x, m, pages, end, a, e, bound.first(Nt.Byte.words(len(ys)), a, end, some.words(len(ys), some.of(ys, 0n, x, get0)), le), {==}, get0, h)
    case 1n +ys:
      +get0 = get
      low.at(ys, 1n, x, m, pages, end, a, e, bound.first(Nt.Byte.words(len(ys)), a, end, some.words(len(ys), some.of(ys, 1n, x, get0)), le), {==}, get0, h)
    case 2n +ys:
      +get0 = get
      low.at(ys, 2n, x, m, pages, end, a, e, bound.first(Nt.Byte.words(len(ys)), a, end, some.words(len(ys), some.of(ys, 2n, x, get0)), le), {==}, get0, h)
    case 3n +ys:
      +get0 = get
      low.at(ys, 3n, x, m, pages, end, a, e, bound.first(Nt.Byte.words(len(ys)), a, end, some.words(len(ys), some.of(ys, 3n, x, get0)), le), {==}, get0, h)
    case 4n +ys:
      +get0 = get
      low.at(ys, 4n, x, m, pages, end, a, e, bound.first(Nt.Byte.words(len(ys)), a, end, some.words(len(ys), some.of(ys, 4n, x, get0)), le), {==}, get0, h)
    case 5n +ys:
      +get0 = get
      low.at(ys, 5n, x, m, pages, end, a, e, bound.first(Nt.Byte.words(len(ys)), a, end, some.words(len(ys), some.of(ys, 5n, x, get0)), le), {==}, get0, h)
    case 6n +ys:
      +get0 = get
      low.at(ys, 6n, x, m, pages, end, a, e, bound.first(Nt.Byte.words(len(ys)), a, end, some.words(len(ys), some.of(ys, 6n, x, get0)), le), {==}, get0, h)
    case 7n +ys:
      +get0 = get
      low.at(ys, 7n, x, m, pages, end, a, e, bound.first(Nt.Byte.words(len(ys)), a, end, some.words(len(ys), some.of(ys, 7n, x, get0)), le), {==}, get0, h)
    case 8n+(+p) Nil{}:
      K.none.some(Word(8n), {Nt.Mem.byte(m, pages, Nt.Place.of(8n+p, a)) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}, x, get)
    case 8n+(+p) Con{_, Nil{}}:
      K.none.some(Word(8n), {Nt.Mem.byte(m, pages, Nt.Place.of(8n+p, a)) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}, x, get)
    case 8n+(+p) Con{_, Con{_, Nil{}}}:
      K.none.some(Word(8n), {Nt.Mem.byte(m, pages, Nt.Place.of(8n+p, a)) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}, x, get)
    case 8n+(+p) Con{_, Con{_, Con{_, Nil{}}}}:
      K.none.some(Word(8n), {Nt.Mem.byte(m, pages, Nt.Place.of(8n+p, a)) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}, x, get)
    case 8n+(+p) Con{_, Con{_, Con{_, Con{_, Nil{}}}}}:
      K.none.some(Word(8n), {Nt.Mem.byte(m, pages, Nt.Place.of(8n+p, a)) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}, x, get)
    case 8n+(+p) Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}:
      K.none.some(Word(8n), {Nt.Mem.byte(m, pages, Nt.Place.of(8n+p, a)) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}, x, get)
    case 8n+(+p) Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}:
      K.none.some(Word(8n), {Nt.Mem.byte(m, pages, Nt.Place.of(8n+p, a)) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}, x, get)
    case 8n+(+p) Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}:
      K.none.some(Word(8n), {Nt.Mem.byte(m, pages, Nt.Place.of(8n+p, a)) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}, x, get)
    case 8n+(+p) Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Con{+x7, Con{+x8, +rest}}}}}}}}:
      +k = Nt.Byte.words(len(rest))
      byte.at(p, rest, x, m, pages, end, 1n+a, e, bound.rest(k, a, end, le), get, Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, ws => Hk.tail(ws), Con{Nt.Mem.get(m, a), Hp.Mem.words(k, m, 1n+a)}, Con{Nt.Wd.raw{[x1, x2, x3, x4, x5, x6, x7, x8]}, Nt.Bytes.words(rest)}, h))
