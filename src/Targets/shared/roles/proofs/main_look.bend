# The bytes that a request points at
# ==================================
#
# A request of a main gives the byte address and the length of its bytes, and the pair reads them there. LEMMA look.is: it reads the bytes
# that Rt.output wrote. LEMMA tell.short: the message with the request has at most 13 bytes.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_num.bend as M
import ../../../../Compiler/Runtime/proofs/gc_bytes.bend as Gb
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/done_bytes.bend as Db
import ../../../Pair/role.bend as Ro
import ./field_spec.bend as S
import ./field_size.bend as Fz
import ./field_go.bend as G
import ./row_bytes.bend as Rb
import ./message_bytes.bend as Mb

# Addresses
# ---------

def eight.mul(+a: Nat) -> {Db.eight(a) == Nat.mul(8n, a) : Nat}:
  +b = Nat.double(a)
  +c = Nat.double(b)
  %Equal.sym(Nat, Nat.double(c), Nat.add(c, c), M.double.add(c)) : {_ == Nat.mul(8n, a) : Nat}
  %Equal.sym(Nat, Nat.double(b), Nat.add(b, b), M.double.add(b)) : {Nat.add(_, _) == Nat.mul(8n, a) : Nat}
  %Equal.sym(Nat, Nat.double(a), Nat.add(a, a), M.double.add(a)) : {Nat.add(Nat.add(_, _), Nat.add(_, _)) == Nat.mul(8n, a) : Nat}
  +x = {L.P{L.P{L.P{L.V{0n}, L.V{0n}}, L.P{L.V{0n}, L.V{0n}}}, L.P{L.P{L.V{0n}, L.V{0n}}, L.P{L.V{0n}, L.V{0n}}}} : L.E}
  +z = {L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}}} : L.E}
  L.le.anti(Nat.add(Nat.add(Nat.add(a, a), Nat.add(a, a)), Nat.add(Nat.add(a, a), Nat.add(a, a))), Nat.mul(8n, a), L.lin([a], x, z, Nil{}, Unit{}, {==}), L.lin([a], z, x, Nil{}, Unit{}, {==}))

# the byte x after the address a, counted from the address 0
def place.eight(a: Nat, +x: Nat, +b: Nat) -> {Nt.Place.of(Nat.add(Db.eight(a), x), b) == Nt.Place.of(x, Nat.add(a, b)) : Nt.Place}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      %K.add.succ(p, b) : {Nt.Place.of(Nat.add(Db.eight(p), x), 1n+b) == Nt.Place.of(x, _) : Nt.Place}
      place.eight(p, x, 1n+b)

def bytes.eight(n: Nat, +a: Nat, +x: Nat, +m: List<&2, Nt.Wd>, +pages: Nat) -> {Nt.Mem.bytes(n, Nat.add(Db.eight(a), x), 0n, m, pages) == Nt.Mem.bytes(n, x, a, m, pages) : Maybe<&2, S.Bytes()>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +at = {(%K.add.zero(a) : {Nt.Place.of(Nat.add(Db.eight(a), x), 0n) == Nt.Place.of(x, _) : Nt.Place}; place.eight(a, x, 0n)) : {Nt.Place.of(Nat.add(Db.eight(a), x), 0n) == Nt.Place.of(x, a) : Nt.Place}}
      +rest = {(%K.add.succ(Db.eight(a), x) : {Nt.Mem.bytes(p, _, 0n, m, pages) == Nt.Mem.bytes(p, 1n+x, a, m, pages) : Maybe<&2, S.Bytes()>}; bytes.eight(p, a, 1n+x, m, pages)) : {Nt.Mem.bytes(p, 1n+Nat.add(Db.eight(a), x), 0n, m, pages) == Nt.Mem.bytes(p, 1n+x, a, m, pages) : Maybe<&2, S.Bytes()>}}
      %Equal.sym(Nt.Place, Nt.Place.of(Nat.add(Db.eight(a), x), 0n), Nt.Place.of(x, a), at) : {Nt.Bytes.con(Nt.Mem.byte(m, pages, _), Nt.Mem.bytes(p, 1n+Nat.add(Db.eight(a), x), 0n, m, pages)) == Nt.Bytes.con(Nt.Mem.byte(m, pages, Nt.Place.of(x, a)), Nt.Mem.bytes(p, 1n+x, a, m, pages)) : Maybe<&2, S.Bytes()>}
      %Equal.sym(Maybe<&2, S.Bytes()>, Nt.Mem.bytes(p, 1n+Nat.add(Db.eight(a), x), 0n, m, pages), Nt.Mem.bytes(p, 1n+x, a, m, pages), rest) : {Nt.Bytes.con(Nt.Mem.byte(m, pages, Nt.Place.of(x, a)), _) == Nt.Bytes.con(Nt.Mem.byte(m, pages, Nt.Place.of(x, a)), Nt.Mem.bytes(p, 1n+x, a, m, pages)) : Maybe<&2, S.Bytes()>}
      {==}

def words.eight(a: Nat, +n: Nat) -> {Nt.Byte.words(Nat.add(Db.eight(a), n)) == Nat.add(a, Nt.Byte.words(n)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, x => 1n+x, Nt.Byte.words(Nat.add(Db.eight(p), n)), Nat.add(p, Nt.Byte.words(n)), words.eight(p, n))

# n bytes from the byte address a on, all of them in the memory. A pair on WASM reads this (Targets/Wasm/proofs/role_read.bend, Cell.look)
def State.look(s: Nt.State, +a: Nat, +n: Nat) -> Maybe<&2, S.Bytes()>:
  match s:
    case Nt.State{+m, _, +pages, _, _}:
      Nt.State.read.if(Nat.is_le(Nt.Byte.words(Nat.add(a, n)), Nat.mul(pages, Nt.Page.words())), Nt.Mem.bytes(n, a, 0n, m, pages))

# LEMMA
def look.is(+m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +a: Nat, +ds: S.Bytes(), +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Gc.Le(Nat.add(Nt.Byte.words(By.len(ds)), a), end), +h: By.words(ds, m, a)) -> {State.look(Hp.State.of(m, r, g), Db.eight(a), By.len(ds)) == Some{ds} : Maybe<&2, S.Bytes()>}:
  +n = By.len(ds)
  +pages = Hp.Eng.pages(g)
  +k = Nt.Byte.words(n)
  +fit = {(%Equal.sym(Nat, Nt.Byte.words(Nat.add(Db.eight(a), n)), Nat.add(a, k), words.eight(a, n)) : Gc.Le(_, Nat.mul(pages, Nt.Page.words())); %e : Gc.Le(Nat.add(a, k), _); L.lin([a, k, end], L.P{L.V{0n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}], (le, Unit{}), {==})) : Gc.Le(Nt.Byte.words(Nat.add(Db.eight(a), n)), Nat.mul(pages, Nt.Page.words()))}
  %Equal.sym(Bool, Nat.is_le(Nt.Byte.words(Nat.add(Db.eight(a), n)), Nat.mul(pages, Nt.Page.words())), True{}, fit) : {Nt.State.read.if(_, Nt.Mem.bytes(n, Db.eight(a), 0n, m, pages)) == Some{ds} : Maybe<&2, S.Bytes()>}
  +zero = {(%K.add.zero(Db.eight(a)) : {Nt.Mem.bytes(n, _, 0n, m, pages) == Nt.Mem.bytes(n, 0n, a, m, pages) : Maybe<&2, S.Bytes()>}; bytes.eight(n, a, 0n, m, pages)) : {Nt.Mem.bytes(n, Db.eight(a), 0n, m, pages) == Nt.Mem.bytes(n, 0n, a, m, pages) : Maybe<&2, S.Bytes()>}}
  Equal.trans(Maybe<&2, S.Bytes()>, Nt.Mem.bytes(n, Db.eight(a), 0n, m, pages), Nt.Mem.bytes(n, 0n, a, m, pages), Some{ds}, zero, Db.bytes.all(ds, Nil{}, m, pages, end, a, e, le, h))

# The message
# -----------

# the message with the request in the n bytes at the byte address b
def Ask.tell(+b: Nat, +n: Nat) -> Ro.Tell:
  Ro.Tell{Nil{}, Nil{}, Ro.Last.ask{Ro.Spot{b, n}}}

# its fields: the length of the head, the head, and the entry
def Ask.nums(+b: Nat, +n: Nat) -> Rb.Us():
  [1, 0, U32.from_nat(b), U32.from_nat(n), 0]

def fits.eq(+n: Nat, h: {Nt.Nat.fits(n) == True{} : Bool}) -> Mb.Fits(n):
  K.eq.nat(U32.to_nat(U32.from_nat(n)), n, h)

def ask.bytes(+b: Nat, +n: Nat, +hb: {Nt.Nat.fits(b) == True{} : Bool}, +hn: {Nt.Nat.fits(n) == True{} : Bool}) -> {Rb.End(Ask.nums(b, n), Nil{}) == Ro.Tell.bytes(Ask.tell(b, n)) : S.Bytes()}:
  Mb.tell.is(Ask.tell(b, n), ({==}, ((fits.eq(b, hb), (fits.eq(n, hn), {==})), Unit{})))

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

def field.five(+x: U32) -> Gc.Le(By.len(S.Field(x)), 5n):
  %Equal.sym(Nat, By.len(S.Field(x)), Fz.Count(4n, x), Fz.count.is(4n, x, G.few.all(x))) : Gc.Le(_, 5n)
  count.le(4n, x)

def sum.short(+a: Nat, +b: Nat, ha: Gc.Le(a, 5n), hb: Gc.Le(b, 5n)) -> Gc.Le(Nat.add(Nat.add(Nat.add(2n, a), b), 1n), 13n):
  L.lin([a, b], L.P{L.P{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}, L.C{1n}}, L.C{13n}, [L.F{L.V{0n}, L.C{5n}}, L.F{L.V{1n}, L.C{5n}}], (ha, (hb, Unit{})), {==})

# LEMMA
def tell.short(+b: Nat, +n: Nat) -> Gc.Le(By.len(Rb.End(Ask.nums(b, n), Nil{})), 13n):
  %Rb.total.len(Ask.nums(b, n), Nil{}) : Gc.Le(_, 13n)
  sum.short(By.len(S.Field(U32.from_nat(b))), By.len(S.Field(U32.from_nat(n))), field.five(U32.from_nat(b)), field.five(U32.from_nat(n)))

def byte.words.few(+n: Nat, h: Gc.Le(n, 13n)) -> Gc.Le(Nt.Byte.words(n), 8n):
  K.le.trans(Nt.Byte.words(n), 2n, 8n, Gb.words.mono(n, 13n, h), {==})
