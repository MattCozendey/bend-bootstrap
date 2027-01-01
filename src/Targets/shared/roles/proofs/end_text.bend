# The bytes of a request, and the message that names them
# =======================================================
#
# An address counts bytes in a message, and words in the memory. And the message with a request has few bytes.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_bytes.bend as Gb
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/done_bytes.bend as Db
import ../../../Pair/role.bend as Ro
import ./field_spec.bend as S
import ./field_go.bend as G
import ./field_size.bend as Fz
import ./row_bytes.bend as Rb
import ./message_bytes.bend as Mb
import ./main_end_spec.bend as Es

# Addresses
# ---------

def twice(n: Nat) -> {Nat.double(n) == Nat.add(n, n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Nat, Nat.double(p), Nat.add(p, p), twice(p)) : {2n+_ == 1n+Nat.add(p, 1n+p) : Nat}
      %Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), K.add.succ(p, p)) : {2n+Nat.add(p, p) == 1n+_ : Nat}
      {==}

def eight.mul(+a: Nat) -> {Nat.mul(8n, a) == Db.eight(a) : Nat}:
  %Equal.sym(Nat, Nat.double(a), Nat.add(a, a), twice(a)) : {Nat.mul(8n, a) == Nat.double(Nat.double(_)) : Nat}
  +b = Nat.add(a, a)
  %Equal.sym(Nat, Nat.double(b), Nat.add(b, b), twice(b)) : {Nat.mul(8n, a) == Nat.double(_) : Nat}
  +c = Nat.add(b, b)
  %Equal.sym(Nat, Nat.double(c), Nat.add(c, c), twice(c)) : {Nat.mul(8n, a) == _ : Nat}
  +x = {L.V{0n} : L.E}
  +y = {L.P{x, x} : L.E}
  +z = {L.P{y, y} : L.E}
  L.ring([a], L.P{x, L.P{x, L.P{x, L.P{x, L.P{x, L.P{x, L.P{x, L.P{x, L.C{0n}}}}}}}}}, L.P{z, z}, {==}, {==})

def place.flat(k: Nat, +x: Nat, +a: Nat) -> {Nt.Place.of(Nat.add(Db.eight(k), x), a) == Nt.Place.of(x, Nat.add(k, a)) : Nt.Place}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      %K.add.succ(p, a) : {Nt.Place.of(Nat.add(Db.eight(p), x), 1n+a) == Nt.Place.of(x, _) : Nt.Place}
      place.flat(p, x, 1n+a)

def bytes.go(n: Nat, +x: Nat, +k: Nat, +m: List<&2, Nt.Wd>, +pages: Nat) -> {Nt.Mem.bytes(n, Nat.add(Db.eight(k), x), 0n, m, pages) == Nt.Mem.bytes(n, x, k, m, pages) : Maybe<&2, S.Bytes()>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +rest = Nt.Mem.bytes(p, 1n+Nat.add(Db.eight(k), x), 0n, m, pages)
      %bytes.go(p, 1n+x, k, m, pages) : {Nt.Bytes.con(Nt.Mem.byte(m, pages, Nt.Place.of(Nat.add(Db.eight(k), x), 0n)), rest) == Nt.Bytes.con(Nt.Mem.byte(m, pages, Nt.Place.of(x, k)), _) : Maybe<&2, S.Bytes()>}
      %Equal.sym(Nat, Nat.add(Db.eight(k), 1n+x), 1n+Nat.add(Db.eight(k), x), K.add.succ(Db.eight(k), x)) : {Nt.Bytes.con(Nt.Mem.byte(m, pages, Nt.Place.of(Nat.add(Db.eight(k), x), 0n)), rest) == Nt.Bytes.con(Nt.Mem.byte(m, pages, Nt.Place.of(x, k)), Nt.Mem.bytes(p, _, 0n, m, pages)) : Maybe<&2, S.Bytes()>}
      %Equal.sym(Nt.Place, Nt.Place.of(Nat.add(Db.eight(k), x), 0n), Nt.Place.of(x, Nat.add(k, 0n)), place.flat(k, x, 0n)) : {Nt.Bytes.con(Nt.Mem.byte(m, pages, _), rest) == Nt.Bytes.con(Nt.Mem.byte(m, pages, Nt.Place.of(x, k)), rest) : Maybe<&2, S.Bytes()>}
      %Equal.sym(Nat, Nat.add(k, 0n), k, K.add.zero(k)) : {Nt.Bytes.con(Nt.Mem.byte(m, pages, Nt.Place.of(x, _)), rest) == Nt.Bytes.con(Nt.Mem.byte(m, pages, Nt.Place.of(x, k)), rest) : Maybe<&2, S.Bytes()>}
      {==}

# FACT: n bytes from the byte address 8 * k are those from the word k
def bytes.flat(+n: Nat, +k: Nat, +m: List<&2, Nt.Wd>, +pages: Nat) -> {Nt.Mem.bytes(n, Db.eight(k), 0n, m, pages) == Nt.Mem.bytes(n, 0n, k, m, pages) : Maybe<&2, S.Bytes()>}:
  %K.add.zero(Db.eight(k)) : {Nt.Mem.bytes(n, _, 0n, m, pages) == Nt.Mem.bytes(n, 0n, k, m, pages) : Maybe<&2, S.Bytes()>}
  bytes.go(n, 0n, k, m, pages)

# The message
# -----------

def pick.le(b: Bool, +n: Nat, +k: Nat, h: Gc.Le(n, k)) -> Gc.Le(Fz.Pick(b, n), 1n+k):
  match b:
    case True{}:
      K.le.of_zero(k)
    case False{}:
      h

def count.le(k: Nat, +x: U32) -> Gc.Le(Fz.Count(k, x), 1n+k):
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      pick.le(U32.is_lt(x, 128), Fz.Count(j, U32.shrn(x, 7n)), 1n+j, count.le(j, U32.shrn(x, 7n)))

def field.le(+v: U32) -> Gc.Le(By.len(S.Field(v)), 5n):
  %Equal.sym(Nat, By.len(S.Field(v)), Fz.Count(4n, v), Fz.count.is(4n, v, G.few.all(v))) : Gc.Le(_, 5n)
  count.le(4n, v)

# the numbers of the message, with the length of its head
def Nums(+a: Nat, +n: Nat) -> Rb.Us():
  [1, 0, U32.from_nat(a), U32.from_nat(n), 0]

def plus.le(+bs: S.Bytes(), +v: U32, +k: Nat, +h: Gc.Le(By.len(bs), k)) -> Gc.Le(By.len(S.Plus(bs, S.Field(v))), Nat.add(k, 5n)):
  %Equal.sym(Nat, By.len(S.Plus(bs, S.Field(v))), Nat.add(By.len(bs), By.len(S.Field(v))), K.len.app(Word(8n), bs, S.Field(v))) : Gc.Le(_, Nat.add(k, 5n))
  L.le.both(By.len(bs), k, By.len(S.Field(v)), 5n, h, field.le(v))

def Bytes(+a: Nat, +n: Nat) -> S.Bytes():
  Rb.End(Nums(a, n), Nil{})

def bytes.le(+a: Nat, +n: Nat) -> Gc.Le(By.len(Bytes(a, n)), 25n):
  +b1 = S.Plus(Nil{}, S.Field(1))
  +b2 = S.Plus(b1, S.Field(0))
  +b3 = S.Plus(b2, S.Field(U32.from_nat(a)))
  +b4 = S.Plus(b3, S.Field(U32.from_nat(n)))
  plus.le(b4, 0, 20n, plus.le(b3, U32.from_nat(n), 15n, plus.le(b2, U32.from_nat(a), 10n, plus.le(b1, 0, 5n, plus.le(Nil{}, 1, 0n, {==})))))

# FACT: they are in eight words
def words.le(+a: Nat, +n: Nat) -> Gc.Le(Nt.Byte.words(By.len(Bytes(a, n))), 8n):
  K.le.trans(Nt.Byte.words(By.len(Bytes(a, n))), 4n, 8n, Gb.words.mono(By.len(Bytes(a, n)), 25n, bytes.le(a, n)), {==})

# FACT: the message is what Pair/role.bend says
def bytes.are(+a: Nat, +n: Nat, +fa: Mb.Fits(a), +fn: Mb.Fits(n)) -> {Bytes(a, n) == Ro.Tell.bytes(Es.Tell.ask(a, n)) : S.Bytes()}:
  Mb.tell.is(Es.Tell.ask(a, n), ({==}, ((fa, (fn, {==})), Unit{})))
