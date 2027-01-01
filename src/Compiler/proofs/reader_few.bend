# compiler: whether a book has few bytes
# ======================================
#
# Laws few.yes and few.no. Build counts the bytes with a U32 and stops at 2^26 - 1, so the
# number always has 32 bits. Nothing counts up to a literal here: M is the U32 2^26 - 1.

import Base
import ../../Shared/proofs/nat.bend as Na
import ../Build/impl.bend as Bd
import ../Naive/proofs/kit.bend as K
import ../../Shared/proofs/lin.bend as Li
import ../../Shared/proofs/num.bend as N
import ../../Shared/proofs/half.bend as Hf
import ../Runtime/proofs/gc_num.bend as Nm
import ./reader_spec.bend as Rd
import ../../Shared/proofs/nums.bend as Nu

# Order
# -----

def lt.not(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == False{} : Bool}) -> Li.Le(b, a):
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

def lt.le(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> Li.Le(1n+a, b):
  match a:
    case 0n:
      match b:
        case 0n:
          h
        case 1n+bp:
          Li.le.zero(bp)
    case 1n+ap:
      match b:
        case 0n:
          h
        case 1n+bp:
          lt.le(ap, bp, h)

def le.lt(a: Nat, b: Nat, h: Li.Le(a, b)) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+ap:
      match b:
        case 0n:
          Empty.absurd({Nat.is_lt(1n+ap, 1n) == True{} : Bool}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case 1n+bp:
          le.lt(ap, bp, h)

def lt.of(a: Nat, b: Nat, h: Li.Le(1n+a, b)) -> {Nat.is_lt(a, b) == True{} : Bool}:
  le.lt(1n+a, b, h)

# The count
# ---------

# one more than a number that is not the largest one
def lit.next(+M: U32, +B: U32, +q: {U32.add(M, 1) == B : U32}, c: {Hf.carry(M, 1) == False{} : Bool}) -> {U32.to_nat(B) == 1n+U32.to_nat(M) : Nat}:
  %q : {U32.to_nat(_) == 1n+U32.to_nat(M) : Nat}
  Equal.trans(Nat, U32.to_nat(U32.add(M, 1)), Nat.add(U32.to_nat(M), 1n), 1n+U32.to_nat(M), Equal.sym(Nat, Nat.add(U32.to_nat(M), 1n), U32.to_nat(U32.add(M, 1)), Nm.lit.add(M, 1, c)),
    Li.lineq([U32.to_nat(M)], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{1n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, {==}))

# the count i, at most M, is a U32
def count.to(+i: Nat, +M: U32, h: Li.Le(i, U32.to_nat(M))) -> {U32.to_nat(U32.from_nat(i)) == i : Nat}:
  Nm.from.to(i, N.fits.le(Nu.n32(), i, U32.to_nat(M), h, Na.to.fits(M)))

# the count i compared with M
def count.lt(+i: Nat, +M: U32, +h: Li.Le(i, U32.to_nat(M))) -> {U32.is_lt(U32.from_nat(i), M) == Nat.is_lt(i, U32.to_nat(M)) : Bool}:
  %Equal.sym(Cmp, U32.cmp(U32.from_nat(i), M), Nat.cmp(U32.to_nat(U32.from_nat(i)), U32.to_nat(M)), Na.cmp.to(U32.from_nat(i), M)) : {Cmp.is_lt(_) == Nat.is_lt(i, U32.to_nat(M)) : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(i)), i, count.to(i, M, h)) : {Cmp.is_lt(Nat.cmp(_, U32.to_nat(M))) == Nat.is_lt(i, U32.to_nat(M)) : Bool}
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
def yes.go(p: List<&2, Word(8n)>, +i: Nat, +M: U32, +q: {M == 67108863 : U32}, +h: Li.Le(i, U32.to_nat(M)), +e: {Bd.Bytes.are_few(p, U32.from_nat(i)) == True{} : Bool}) -> Li.Le(Nat.add(i, List.length(&2, Word(8n), p)), U32.to_nat(M)):
  match p:
    case Nil{}:
      %Equal.sym(Nat, Nat.add(i, 0n), i, K.add_zero(i)) : Li.Le(_, U32.to_nat(M))
      h
    case Con{+x, +rest}:
      +f = {few.of(True{}, i, x, rest, e) : {Bool.and(U32.is_lt(U32.from_nat(i), 67108863), Bd.Bytes.are_few(rest, U32.from_nat(1n+i))) == True{} : Bool}}
      +l = List.length(&2, Word(8n), rest)
      +m = U32.to_nat(M)
      +a = {(%Equal.sym(U32, M, 67108863, q) : {U32.is_lt(U32.from_nat(i), _) == True{} : Bool}; K.and.l(U32.is_lt(U32.from_nat(i), 67108863), Bd.Bytes.are_few(rest, U32.from_nat(1n+i)), f)) : {U32.is_lt(U32.from_nat(i), M) == True{} : Bool}}
      +b = {lt.le(i, m, (%count.lt(i, M, h) : {_ == True{} : Bool}; a)) : Li.Le(1n+i, m)}
      +c = {yes.go(rest, 1n+i, M, q, b, K.and.r(U32.is_lt(U32.from_nat(i), 67108863), Bd.Bytes.are_few(rest, U32.from_nat(1n+i)), f)) : Li.Le(Nat.add(1n+i, l), m)}
      Li.lin([i, l, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}, {==}, (c, {==}))

# b: whether the count i is less than M
def no.step(b: Bool, +i: Nat, +l: Nat, +m: Nat, +e: {Nat.is_lt(i, m) == b : Bool}, ih: @+a: Li.Le(1n+i, m) -> Li.Le(1n+m, Nat.add(1n+i, l))) -> Li.Le(1n+m, Nat.add(i, 1n+l)):
  match b:
    case True{}:
      Li.lin([i, l, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, (ih(lt.le(i, m, e)), {==}))
    case False{}:
      Li.lin([i, l, m], [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, (lt.not(i, m, e), {==}))

# they are not few: together more than M
def no.go(p: List<&2, Word(8n)>, +i: Nat, +M: U32, +q: {M == 67108863 : U32}, +h: Li.Le(i, U32.to_nat(M)), +e: {Bd.Bytes.are_few(p, U32.from_nat(i)) == False{} : Bool}) -> Li.Le(1n+U32.to_nat(M), Nat.add(i, List.length(&2, Word(8n), p))):
  match p:
    case Nil{}:
      K.ft(Li.Le(1n+U32.to_nat(M), Nat.add(i, 0n)), e)
    case Con{+x, +rest}:
      +m = U32.to_nat(M)
      no.step(Nat.is_lt(i, m), i, List.length(&2, Word(8n), rest), m, {==}, a => no.go(rest, 1n+i, M, q, a,
        (%(Equal.trans(Bool, U32.is_lt(U32.from_nat(i), 67108863), Nat.is_lt(i, m), True{}, (%q : {U32.is_lt(U32.from_nat(i), _) == Nat.is_lt(i, m) : Bool}; count.lt(i, M, h)), lt.of(i, m, a))) : {Bool.and(_, Bd.Bytes.are_few(rest, U32.from_nat(1n+i))) == False{} : Bool}; few.of(False{}, i, x, rest, e))))

# The laws
# --------

# M: the largest number of bytes that are few; B: one more
def few.yes.of(+p: List<&2, Word(8n)>, +M: U32, +B: U32, +q: {M == 67108863 : U32}, b: {U32.to_nat(B) == 1n+U32.to_nat(M) : Nat}, e: {Bd.Bytes.are_few(p, 0) == True{} : Bool}) -> {Nat.is_lt(List.length(&2, Word(8n), p), U32.to_nat(B)) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(B), 1n+U32.to_nat(M), b) : {Nat.is_lt(List.length(&2, Word(8n), p), _) == True{} : Bool}
  le.lt(List.length(&2, Word(8n), p), U32.to_nat(M), yes.go(p, 0n, M, q, Li.le.zero(U32.to_nat(M)), e))

def few.no.of(+p: List<&2, Word(8n)>, +M: U32, +B: U32, +q: {M == 67108863 : U32}, b: {U32.to_nat(B) == 1n+U32.to_nat(M) : Nat}, e: {Bd.Bytes.are_few(p, 0) == False{} : Bool}) -> {Nat.is_le(U32.to_nat(B), List.length(&2, Word(8n), p)) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(B), 1n+U32.to_nat(M), b) : {Nat.is_le(_, List.length(&2, Word(8n), p)) == True{} : Bool}
  no.go(p, 0n, M, q, Li.le.zero(U32.to_nat(M)), e)

def Rd.few.yes(p, few):
  few.yes.of(p, 67108863, 67108864, {==}, lit.next(67108863, 67108864, {==}, {==}), few)

def Rd.few.no(p, many):
  few.no.of(p, 67108863, 67108864, {==}, lit.next(67108863, 67108864, {==}, {==}), many)
