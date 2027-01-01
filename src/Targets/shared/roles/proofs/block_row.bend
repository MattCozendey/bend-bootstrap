# roles: a word of a row, and its 8 bytes
# =======================================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/body.bend as B
import ../../../../Shared/proofs/lin.bend as Li
import ./field_num.bend as D

def Bytes() -> Data:
  List<&2, Word(8n)>

# the byte i of x
def Part(+x: U32, +i: Nat) -> Word(8n):
  D.Byte(U32.shrn(x, Nat.mul(8n, i)))

# Each bit of the number is a bit of one byte, or a False of the others
# -----------------------------------------------------------------------

# w, where the first k bits b are b or False
def Dull(k: Nat, n: Nat, w: Word(n)) -> Word(n):
  match k n w:
    case 1n+j 1n+p WCon{b, t}:
      WCon{Bool.or(b, False{}), Dull(j, p, t)}
    case 1n+j 0n WNil{}:
      WNil{}
    case 0n _ v:
      v

def dull(k: Nat, n: Nat, w: Word(n)) -> {Dull(k, n, w) == w : Word(n)}:
  match k n w:
    case 0n _ _:
      {==}
    case 1n+(+j) 0n WNil{}:
      {==}
    case 1n+(+j) 1n+(+p) WCon{+b, +t}:
      %Equal.sym(Bool, Bool.or(b, False{}), b, K.or.f(b)) : {WCon{_, Dull(j, p, t)} == WCon{b, t} : Word(1n+p)}
      Equal.cong(Word(p), Word(1n+p), v => WCon{b, v}, Dull(j, p, t), t, dull(j, p, t))

def word.dull(w: Word(32n)) -> {B.Bytes.word(Part(U32{w}, 0n), Part(U32{w}, 1n), Part(U32{w}, 2n), Part(U32{w}, 3n)) == U32{Dull(24n, 32n, w)} : U32}:
  match w:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# FACT: the four bytes of x are x
def word.back(x: U32) -> {B.Bytes.word(Part(x, 0n), Part(x, 1n), Part(x, 2n), Part(x, 3n)) == x : U32}:
  match x:
    case U32{+w}:
      Equal.trans(U32, B.Bytes.word(Part(U32{w}, 0n), Part(U32{w}, 1n), Part(U32{w}, 2n), Part(U32{w}, 3n)), U32{Dull(24n, 32n, w)}, U32{w}, word.dull(w), Equal.cong(Word(32n), U32, v => U32{v}, Dull(24n, 32n, w), w, dull(24n, 32n, w)))

# Rows
# ----

def Cell.bytes(c: B.Cell, rest: Bytes()) -> Bytes():
  match c:
    case B.Cell{+lo, +hi}:
      Con{Part(lo, 0n), Con{Part(lo, 1n), Con{Part(lo, 2n), Con{Part(lo, 3n), Con{Part(hi, 0n), Con{Part(hi, 1n), Con{Part(hi, 2n), Con{Part(hi, 3n), rest}}}}}}}}

# the bytes of the words cs
def Row(cs: B.Cells()) -> Bytes():
  match cs:
    case Nil{}:
      Nil{}
    case Con{c, rest}:
      Cell.bytes(c, Row(rest))

# FACT: the law reads them back
def row.back(cs: B.Cells()) -> {B.Cells.of(Row(cs)) == Some{cs} : Maybe<&2, B.Cells()>}:
  match cs:
    case Nil{}:
      {==}
    case Con{B.Cell{+lo, +hi}, +rest}:
      %Equal.sym(Maybe<&2, B.Cells()>, B.Cells.of(Row(rest)), Some{rest}, row.back(rest)) :
        {Maybe.map(&2, B.Cells(), B.Cells(), ws => Con{B.Cell{B.Bytes.word(Part(lo, 0n), Part(lo, 1n), Part(lo, 2n), Part(lo, 3n)), B.Bytes.word(Part(hi, 0n), Part(hi, 1n), Part(hi, 2n), Part(hi, 3n))}, ws}, _) == Some{Con{B.Cell{lo, hi}, rest}} : Maybe<&2, B.Cells()>}
      %Equal.sym(U32, B.Bytes.word(Part(lo, 0n), Part(lo, 1n), Part(lo, 2n), Part(lo, 3n)), lo, word.back(lo)) : {Some{Con{B.Cell{_, B.Bytes.word(Part(hi, 0n), Part(hi, 1n), Part(hi, 2n), Part(hi, 3n))}, rest}} == Some{Con{B.Cell{lo, hi}, rest}} : Maybe<&2, B.Cells()>}
      %Equal.sym(U32, B.Bytes.word(Part(hi, 0n), Part(hi, 1n), Part(hi, 2n), Part(hi, 3n)), hi, word.back(hi)) : {Some{Con{B.Cell{lo, _}, rest}} == Some{Con{B.Cell{lo, hi}, rest}} : Maybe<&2, B.Cells()>}
      {==}

def eight(+n: Nat) -> {Nat.add(8n, Nat.mul(8n, n)) == Nat.mul(8n, 1n+n) : Nat}:
  Li.lineq([n], Li.Ex.add{Li.Ex.k{8n}, Li.Ex.mul{8n, Li.Ex.v{0n}}}, Li.Ex.mul{8n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==})

def len(cs: B.Cells()) -> Nat:
  List.length(&2, B.Cell, cs)

def row.len(cs: B.Cells()) -> {By.len(Row(cs)) == Nat.mul(8n, len(cs)) : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{B.Cell{+lo, +hi}, +rest}:
      %Equal.sym(Nat, By.len(Row(rest)), Nat.mul(8n, len(rest)), row.len(rest)) : {Nat.add(8n, _) == Nat.mul(8n, 1n+len(rest)) : Nat}
      eight(len(rest))
