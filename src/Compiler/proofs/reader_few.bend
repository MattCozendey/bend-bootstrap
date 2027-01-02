# compiler: whether a book has few bytes
# ======================================
#
# Laws few.yes and few.no. Build counts the bytes with a U32 and stops at 2^26 - 1, so the
# number always has 32 bits. Nothing counts up to a literal here: M is the U32 2^26 - 1.

import Base
import ../Build/impl.bend as Bd
import ../../Shared/proofs/kit.bend as Kt
import ../../Shared/proofs/lin.bend as L
import ../../Shared/proofs/num.bend as N
import ../../Shared/proofs/half.bend as Hf
import ../Runtime/proofs/gc_num.bend as Nm
import ./reader_spec.bend as Rd
import ../../Shared/proofs/split.bend as By
import ../../Shared/proofs/nat.bend as Znat
import ../../Shared/proofs/u32.bend as U3
import ../../Shared/proofs/double.bend as Dou

# Order
# -----

def lt.not(a: Nat, b: Nat, h: Kt.No(Nat.is_lt(a, b))) -> L.Le(b, a):
  match a:
    case 0n:
      match b:
        case 0n:
          {==}
        case 1n+bp:
          Equal.sym(Bool, True{}, False{}, h)
    case 1n+ap:
      match b:
        case 0n:
          {==}
        case 1n+bp:
          lt.not(ap, bp, h)

def lt.le(a: Nat, b: Nat, h: Kt.Yes(Nat.is_lt(a, b))) -> L.Le(1n+a, b):
  match a:
    case 0n:
      match b:
        case 0n:
          h
        case 1n+bp:
          Kt.le.of_zero(bp)
    case 1n+ap:
      match b:
        case 0n:
          h
        case 1n+bp:
          lt.le(ap, bp, h)

def le.lt(a: Nat, b: Nat, h: L.Le(a, b)) -> Kt.Yes(Nat.is_lt(a, 1n+b)):
  match a:
    case 0n:
      {==}
    case 1n+ap:
      match b:
        case 0n:
          Empty.absurd(Kt.Yes(Nat.is_lt(1n+ap, 1n)), {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case 1n+bp:
          le.lt(ap, bp, h)

# The count
# ---------

# one more than a number that is not the largest one
def lit.next(+M: U32, +B: U32, +q: {U32.add(M, 1) == B : U32}, c: Kt.No(Hf.carry(M, 1))) -> {U32.to_nat(B) == 1n+U32.to_nat(M) : Nat}:
  %q : {U32.to_nat(_) == 1n+U32.to_nat(M) : Nat}
  %Nm.lit.add(M, 1, c) : {_ == 1n+U32.to_nat(M) : Nat}
  L.eq([U32.to_nat(M)], [], L.P{L.V{0n}, L.C{1n}}, L.P{L.C{1n}, L.V{0n}}, {==})

# the count i compared with M
def count.lt(+i: Nat, +M: U32, +h: L.Le(i, U32.to_nat(M))) -> {U32.is_lt(U32.from_nat(i), M) == Nat.is_lt(i, U32.to_nat(M)) : Bool}:
  %Equal.sym(Cmp, U32.cmp(U32.from_nat(i), M), Nat.cmp(U32.to_nat(U32.from_nat(i)), U32.to_nat(M)), Znat.cmp.to(U32.from_nat(i), M)) : {Cmp.is_lt(_) == Nat.is_lt(i, U32.to_nat(M)) : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(i)), i, U3.to.from(i, N.fits.le(32n, i, U32.to_nat(M), h, Dou.fits.u32(M)))) : {Cmp.is_lt(Nat.cmp(_, U32.to_nat(M))) == Nat.is_lt(i, U32.to_nat(M)) : Bool}
  {==}

# one byte: it is counted, and then the others
def few.and(p: List<&2, Word(8n)>, b: Bool, -n: U32) -> {Bd.Bytes.few.go(p, b, n) == Bool.and(b, Bd.Bytes.are_few(p, n)) : Bool}:
  match p b:
    case _ True{}:
      {==}
    case Nil{} False{}:
      {==}
    case Con{_, _} False{}:
      {==}

def few.of(+c: Bool, +i: Nat, -x: Word(8n), +rest: List<&2, Word(8n)>, e: {Bd.Bytes.are_few(Con{x, rest}, U32.from_nat(i)) == c : Bool}) -> {Bool.and(U32.is_lt(U32.from_nat(i), 67108863), Bd.Bytes.are_few(rest, U32.from_nat(1n+i))) == c : Bool}:
  %few.and(rest, U32.is_lt(U32.from_nat(i), 67108863), U32.from_nat(1n+i)) : {_ == c : Bool}
  e

# after i bytes, the bytes p are few: together at most M
def yes.go(p: List<&2, Word(8n)>, +i: Nat, +M: U32, +q: {M == 67108863 : U32}, +h: L.Le(i, U32.to_nat(M)), +e: Kt.Yes(Bd.Bytes.are_few(p, U32.from_nat(i)))) -> L.Le(Nat.add(i, List.length(&2, Word(8n), p)), U32.to_nat(M)):
  match p:
    case Nil{}:
      %Equal.sym(Nat, Nat.add(i, 0n), i, Kt.add.zero(i)) : L.Le(_, U32.to_nat(M))
      h
    case Con{+x, +rest}:
      -t1 = Bd.Bytes.are_few(rest, U32.from_nat(1n+i))
      +f = {few.of(True{}, i, x, rest, e) : Kt.Yes(Bool.and(U32.is_lt(U32.from_nat(i), 67108863), t1))}
      +l = List.length(&2, Word(8n), rest)
      +m = U32.to_nat(M)
      +a = {(%Equal.sym(U32, M, 67108863, q) : Kt.Yes(U32.is_lt(U32.from_nat(i), _)); Kt.and.l(U32.is_lt(U32.from_nat(i), 67108863), t1, f)) : Kt.Yes(U32.is_lt(U32.from_nat(i), M))}
      +b = {lt.le(i, m, (%count.lt(i, M, h) : Kt.Yes(_); a)) : L.Le(1n+i, m)}
      +c = {yes.go(rest, 1n+i, M, q, b, Kt.and.r(U32.is_lt(U32.from_nat(i), 67108863), t1, f)) : L.Le(Nat.add(1n+i, l), m)}
      L.le([i, l, m], [L.F{L.p.P2(), L.V{2n}}], L.p.P(), L.V{2n}, (c, {==}))

# they are not few: together more than M
def no.go(p: List<&2, Word(8n)>, +i: Nat, +M: U32, +q: {M == 67108863 : U32}, +h: L.Le(i, U32.to_nat(M)), +e: Kt.No(Bd.Bytes.are_few(p, U32.from_nat(i)))) -> L.Le(1n+U32.to_nat(M), Nat.add(i, List.length(&2, Word(8n), p))):
  match p:
    case Nil{}:
      Kt.ft(L.Le(1n+U32.to_nat(M), Nat.add(i, 0n)), e)
    case Con{+x, +rest}:
      +m = U32.to_nat(M)
      By.bool.of(Nat.is_lt(i, m), b => L.Le(1n+m, Nat.add(i, 1n+List.length(&2, Word(8n), rest))), +e2 => L.le([i, List.length(&2, Word(8n), rest), m], [L.F{L.P{L.C{1n}, L.V{2n}}, L.p.P2()}], L.P{L.C{1n}, L.V{2n}}, L.p.P(), (no.go(rest, 1n+i, M, q, lt.le(i, m, e2), (%(Equal.trans(Bool, U32.is_lt(U32.from_nat(i), 67108863), Nat.is_lt(i, m), True{}, (%q : {U32.is_lt(U32.from_nat(i), _) == Nat.is_lt(i, m) : Bool}; count.lt(i, M, h)), le.lt(1n+i, m, lt.le(i, m, e2)))) : Kt.No(Bool.and(_, Bd.Bytes.are_few(rest, U32.from_nat(1n+i)))); few.of(False{}, i, x, rest, e))), {==})), e2 => L.le([i, List.length(&2, Word(8n), rest), m], [L.F{L.V{2n}, L.V{0n}}], L.P{L.C{1n}, L.V{2n}}, L.p.P(), (lt.not(i, m, e2), {==})))

# The laws
# --------

# M: the largest number of bytes that are few; B: one more
def few.yes.of(+p: List<&2, Word(8n)>, +M: U32, +B: U32, +q: {M == 67108863 : U32}, b: {U32.to_nat(B) == 1n+U32.to_nat(M) : Nat}, e: Kt.Yes(Bd.Bytes.are_few(p, 0))) -> Kt.Yes(Nat.is_lt(List.length(&2, Word(8n), p), U32.to_nat(B))):
  %Equal.sym(Nat, U32.to_nat(B), 1n+U32.to_nat(M), b) : Kt.Yes(Nat.is_lt(List.length(&2, Word(8n), p), _))
  le.lt(List.length(&2, Word(8n), p), U32.to_nat(M), yes.go(p, 0n, M, q, Kt.le.of_zero(U32.to_nat(M)), e))

def few.no.of(+p: List<&2, Word(8n)>, +M: U32, +B: U32, +q: {M == 67108863 : U32}, b: {U32.to_nat(B) == 1n+U32.to_nat(M) : Nat}, e: Kt.No(Bd.Bytes.are_few(p, 0))) -> Kt.Yes(Nat.is_le(U32.to_nat(B), List.length(&2, Word(8n), p))):
  %Equal.sym(Nat, U32.to_nat(B), 1n+U32.to_nat(M), b) : Kt.Yes(Nat.is_le(_, List.length(&2, Word(8n), p)))
  no.go(p, 0n, M, q, Kt.le.of_zero(U32.to_nat(M)), e)

def Rd.few.yes(p, few):
  few.yes.of(p, 67108863, 67108864, {==}, lit.next(67108863, 67108864, {==}, {==}), few)

def Rd.few.no(p, many):
  few.no.of(p, 67108863, 67108864, {==}, lit.next(67108863, 67108864, {==}, {==}), many)
