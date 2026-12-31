# roles: bytes that Native code puts one after the other
# ======================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/done_bytes.bend as Db
import ./field_spec.bend as S

# the word at the place p gets the byte b in the memory m, which is n then
def Put(+p: Nt.Place, +b: Word(8n), +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>) -> Data:
  Hp.Ex(Nt.Wd, v => Gc.And({Nt.Raw.put(Db.Place.i(p), Nt.Mem.get(m, Db.Place.a(p)), b) == Some{v} : Maybe<&2, Nt.Wd>}, {Nt.Wds.set(m, Db.Place.a(p), v) == n : List<&2, Nt.Wd>}))

# a word with fewer than 8 bytes xs, which has ys with the new one
def put.word(+i: Nat, +b: Word(8n), +m: List<&2, Nt.Wd>, +a: Nat, +xs: S.Bytes(), +ys: S.Bytes(), e: {Nt.Raw.put(i, Nt.Wd.raw{xs}, b) == Some{Nt.Wd.raw{ys}} : Maybe<&2, Nt.Wd>}) ->
  Put(Nt.Place{a, i}, b, Nt.Wds.set(m, a, Nt.Wd.raw{xs}), Nt.Wds.set(m, a, Nt.Wd.raw{ys})):
  (Nt.Wd.raw{ys}, ((%Equal.sym(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m, a, Nt.Wd.raw{xs}), a), Nt.Wd.raw{xs}, M.get.same(m, a, Nt.Wd.raw{xs})) : {Nt.Raw.put(i, _, b) == Some{Nt.Wd.raw{ys}} : Maybe<&2, Nt.Wd>}; e),
    Ao.set.set(m, a, Nt.Wd.raw{xs}, Nt.Wd.raw{ys})))

# LEMMA: the byte b after the bytes xs
def put.byte(xs: S.Bytes(), +b: Word(8n), +m: List<&2, Nt.Wd>, +a: Nat) -> Put(Nt.Place.of(By.len(xs), a), b, S.Mem.with(xs, m, a), S.Mem.with(Db.snoc(xs, b), m, a)):
  match xs:
    case Nil{}:
      (Nt.Wd.raw{[b]}, ({==}, {==}))
    case Con{+x1, Nil{}}:
      put.word(1n, b, m, a, [x1], [x1, b], {==})
    case Con{+x1, Con{+x2, Nil{}}}:
      put.word(2n, b, m, a, [x1, x2], [x1, x2, b], {==})
    case Con{+x1, Con{+x2, Con{+x3, Nil{}}}}:
      put.word(3n, b, m, a, [x1, x2, x3], [x1, x2, x3, b], {==})
    case Con{+x1, Con{+x2, Con{+x3, Con{+x4, Nil{}}}}}:
      put.word(4n, b, m, a, [x1, x2, x3, x4], [x1, x2, x3, x4, b], {==})
    case Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Nil{}}}}}}:
      put.word(5n, b, m, a, [x1, x2, x3, x4, x5], [x1, x2, x3, x4, x5, b], {==})
    case Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Nil{}}}}}}}:
      put.word(6n, b, m, a, [x1, x2, x3, x4, x5, x6], [x1, x2, x3, x4, x5, x6, b], {==})
    case Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Con{+x7, Nil{}}}}}}}}:
      put.word(7n, b, m, a, [x1, x2, x3, x4, x5, x6, x7], [x1, x2, x3, x4, x5, x6, x7, b], {==})
    case Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Con{+x7, Con{+x8, +rest}}}}}}}}:
      put.byte(rest, b, Nt.Wds.set(m, a, Nt.Wd.raw{[x1, x2, x3, x4, x5, x6, x7, x8]}), 1n+a)

def state.at(p: Nt.Place, +b: Word(8n), +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat},
  +lt: Gc.Le(1n+Db.Place.a(p), end), +two: Gc.Le(2n, Db.Place.a(p)), put: Put(p, b, m, n)) -> {Nt.State.put(Hp.State.of(m, r, g), p, b) == Some{Hp.State.of(n, r, g)} : Maybe<&2, Nt.State>}:
  match p put:
    case Nt.Place{+c, +i} Tuple{+v, Tuple{raw, to}}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Raw.put(i, Nt.Mem.get(m, c), b), Some{v}, raw) : {Nt.State.put.of(_, Hp.State.of(m, r, g), c) == Some{Hp.State.of(n, r, g)} : Maybe<&2, Nt.State>}
      %to : {Nt.State.store(Hp.State.of(m, r, g), c, v) == Some{Hp.State.of(_, r, g)} : Maybe<&2, Nt.State>}
      O.store(m, r, g, end, c, v, e, lt, two)

# LEMMA: a state with the bytes xs gets the byte b after them
def state.put(+xs: S.Bytes(), +b: Word(8n), +m: List<&2, Nt.Wd>, +a: Nat, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat},
  +le: Gc.Le(Nat.add(Nt.Byte.words(1n+By.len(xs)), a), end), +two: Gc.Le(2n, a)) ->
  {Nt.State.put(Hp.State.of(S.Mem.with(xs, m, a), r, g), Nt.Place.of(By.len(xs), a), b) == Some{Hp.State.of(S.Mem.with(Db.snoc(xs, b), m, a), r, g)} : Maybe<&2, Nt.State>}:
  +p = Nt.Place.of(By.len(xs), a)
  state.at(p, b, S.Mem.with(xs, m, a), S.Mem.with(Db.snoc(xs, b), m, a), r, g, end, e,
    (%Equal.sym(Nat, 1n+Db.Place.a(p), Nat.add(Nt.Byte.words(1n+By.len(xs)), a), Db.place.next(By.len(xs), a)) : Gc.Le(_, end); le),
    K.le.trans(2n, a, Db.Place.a(p), two, Db.place.low(By.len(xs), a)), put.byte(xs, b, m, a))
