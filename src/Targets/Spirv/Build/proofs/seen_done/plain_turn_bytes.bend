# turn_bytes.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen_done.py

import Base
import ../../../../../Compiler/Select/proofs/turn_bytes.bend as Me0
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ./plain_gc_ops.bend as O0
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/proofs/gc_keep.bend as Hk
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Shared/proofs/kit.bend as K

def low.at(+own9: Ow.Own, +xs: List<&2, Word(8n)>, +i: Nat, +x: Word(8n), +m: List<&2, Nt.Wd>, +pages: Nat, +end: Nat, +a: Nat, +e: {end == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Gc.Le(1n+a, end), +lt: Gc.Lt(i, 8n), +get: {Me0.at(xs, i) == Some{x} : Maybe<&2, Word(8n)>}, +h: Me0.words(xs, m, a)) ->
  {Gv9.Mem.byte(own9, m, pages, Nt.Place{a, i}) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Gv9.Mem.load(own9, m, pages, Nt.Wd.adr{a}, 0n), Some{Nt.Mem.get(m, a)}, O0.load(own9, m, pages, end, a, 0n, e, le)) : {Nt.Raw.get(_, i) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Nt.Wd, Nt.Mem.get(m, a), Nt.Wd.raw{Me0.Take(8n, xs)}, Me0.word.at(xs, m, a, Me0.some.of(xs, i, x, get), h)) : {Nt.Raw.get(Some{_}, i) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Word(8n)>, Me0.at(Me0.Take(8n, xs), i), Some{x}, Equal.trans(Maybe<&2, Word(8n)>, Me0.at(Me0.Take(8n, xs), i), Me0.at(xs, i), Some{x}, Me0.take.at(8n, xs, i, lt), get)) :
    {Maybe.map(&2, Word(8n), Nt.Wd, b => Nt.Wd.word{8n, b}, _) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}
  {==}

def byte.at(+own9: Ow.Own, n: Nat, xs: List<&2, Word(8n)>, +x: Word(8n), +m: List<&2, Nt.Wd>, +pages: Nat, +end: Nat, +a: Nat, +e: {end == Nat.mul(pages, Nt.Page.words()) : Nat}, le: Gc.Le(Nat.add(Nt.Byte.words(Me0.len(xs)), a), end), get: {Me0.at(xs, n) == Some{x} : Maybe<&2, Word(8n)>}, h: Me0.words(xs, m, a)) ->
  {Gv9.Mem.byte(own9, m, pages, Nt.Place.of(n, a)) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}:
  match n xs:
    case 0n +ys:
      +get0 = get
      low.at(own9, ys, 0n, x, m, pages, end, a, e, Me0.bound.first(Nt.Byte.words(Me0.len(ys)), a, end, Me0.some.words(Me0.len(ys), Me0.some.of(ys, 0n, x, get0)), le), {==}, get0, h)
    case 1n +ys:
      +get0 = get
      low.at(own9, ys, 1n, x, m, pages, end, a, e, Me0.bound.first(Nt.Byte.words(Me0.len(ys)), a, end, Me0.some.words(Me0.len(ys), Me0.some.of(ys, 1n, x, get0)), le), {==}, get0, h)
    case 2n +ys:
      +get0 = get
      low.at(own9, ys, 2n, x, m, pages, end, a, e, Me0.bound.first(Nt.Byte.words(Me0.len(ys)), a, end, Me0.some.words(Me0.len(ys), Me0.some.of(ys, 2n, x, get0)), le), {==}, get0, h)
    case 3n +ys:
      +get0 = get
      low.at(own9, ys, 3n, x, m, pages, end, a, e, Me0.bound.first(Nt.Byte.words(Me0.len(ys)), a, end, Me0.some.words(Me0.len(ys), Me0.some.of(ys, 3n, x, get0)), le), {==}, get0, h)
    case 4n +ys:
      +get0 = get
      low.at(own9, ys, 4n, x, m, pages, end, a, e, Me0.bound.first(Nt.Byte.words(Me0.len(ys)), a, end, Me0.some.words(Me0.len(ys), Me0.some.of(ys, 4n, x, get0)), le), {==}, get0, h)
    case 5n +ys:
      +get0 = get
      low.at(own9, ys, 5n, x, m, pages, end, a, e, Me0.bound.first(Nt.Byte.words(Me0.len(ys)), a, end, Me0.some.words(Me0.len(ys), Me0.some.of(ys, 5n, x, get0)), le), {==}, get0, h)
    case 6n +ys:
      +get0 = get
      low.at(own9, ys, 6n, x, m, pages, end, a, e, Me0.bound.first(Nt.Byte.words(Me0.len(ys)), a, end, Me0.some.words(Me0.len(ys), Me0.some.of(ys, 6n, x, get0)), le), {==}, get0, h)
    case 7n +ys:
      +get0 = get
      low.at(own9, ys, 7n, x, m, pages, end, a, e, Me0.bound.first(Nt.Byte.words(Me0.len(ys)), a, end, Me0.some.words(Me0.len(ys), Me0.some.of(ys, 7n, x, get0)), le), {==}, get0, h)
    case 8n+(+p) Nil{}:
      K.none.some(Word(8n), {Gv9.Mem.byte(own9, m, pages, Nt.Place.of(8n+p, a)) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}, x, get)
    case 8n+(+p) Con{_, Nil{}}:
      K.none.some(Word(8n), {Gv9.Mem.byte(own9, m, pages, Nt.Place.of(8n+p, a)) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}, x, get)
    case 8n+(+p) Con{_, Con{_, Nil{}}}:
      K.none.some(Word(8n), {Gv9.Mem.byte(own9, m, pages, Nt.Place.of(8n+p, a)) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}, x, get)
    case 8n+(+p) Con{_, Con{_, Con{_, Nil{}}}}:
      K.none.some(Word(8n), {Gv9.Mem.byte(own9, m, pages, Nt.Place.of(8n+p, a)) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}, x, get)
    case 8n+(+p) Con{_, Con{_, Con{_, Con{_, Nil{}}}}}:
      K.none.some(Word(8n), {Gv9.Mem.byte(own9, m, pages, Nt.Place.of(8n+p, a)) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}, x, get)
    case 8n+(+p) Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}:
      K.none.some(Word(8n), {Gv9.Mem.byte(own9, m, pages, Nt.Place.of(8n+p, a)) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}, x, get)
    case 8n+(+p) Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}:
      K.none.some(Word(8n), {Gv9.Mem.byte(own9, m, pages, Nt.Place.of(8n+p, a)) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}, x, get)
    case 8n+(+p) Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}:
      K.none.some(Word(8n), {Gv9.Mem.byte(own9, m, pages, Nt.Place.of(8n+p, a)) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}, x, get)
    case 8n+(+p) Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Con{+x7, Con{+x8, +rest}}}}}}}}:
      +k = Nt.Byte.words(Me0.len(rest))
      byte.at(own9, p, rest, x, m, pages, end, 1n+a, e, Me0.bound.rest(k, a, end, le), get, Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, ws => Hk.tail(ws), Con{Nt.Mem.get(m, a), Hp.Mem.words(k, m, 1n+a)}, Con{Nt.Wd.raw{[x1, x2, x3, x4, x5, x6, x7, x8]}, Nt.Bytes.words(rest)}, h))
