import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Shared/proofs/numop.bend as Q
import ../../../../../Shared/proofs/word.bend as W
import ../../../Shader/proofs/meaning.bend as Me
import ../operand.bend as O
import ../../../../../Shared/proofs/lin.bend as L
import ./group.bend as Gr
import ./digits.bend as Dg
import ./numbers.bend as Nu
import ./finish.bend as Fi
import ../../../../../Shared/proofs/split.bend as By

# Whether the machine rounds up
# =============================

# A half or more
# --------------

# the last 8 digits are more than 128, or 128 when the digit b8 before them is 1

def Tie.of(bs: List<&2, Bool>) -> Bool:
  match bs:
    case [+b0, +b1, +b2, +b3, +b4, +b5, +b6, +b7, +b8]:
      Bool.not(Bool.xor(U32.is_lt(128, U32.add(U32{WCon{Bool.and(b0, True{}), WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.zero(24n)}}}}}}}}}, Me.Bit(b8))), Bool.and(b7, Bool.or(Bool.or(Bool.or(b0, Bool.or(b1, Bool.or(b2, Bool.or(b3, Bool.or(b4, Bool.or(b5, False{})))))), b6), b8))))
    case _:
      True{}

# Tie holds for each list of k more bits and bs
def All(k: Nat, +bs: List<&2, Bool>) -> Bool:
  match k:
    case 0n:
      Tie.of(bs)
    case 1n++p:
      Bool.and(All(p, Con{False{}, bs}), All(p, Con{True{}, bs}))

def Onto(xs: List<&2, Bool>, ys: List<&2, Bool>) -> List<&2, Bool>:
  match xs:
    case Nil{}:
      ys
    case Con{x, rest}:
      Onto(rest, Con{x, ys})

def all(xs: List<&2, Bool>, +bs: List<&2, Bool>, +h: K.Yes(All(K.len(Bool, xs), bs))) -> K.Yes(Tie.of(Onto(xs, bs))):
  match xs:
    case Nil{}:
      h
    case Con{False{}, +rest}:
      all(rest, Con{False{}, bs}, K.and.l(All(K.len(Bool, rest), Con{False{}, bs}), All(K.len(Bool, rest), Con{True{}, bs}), h))
    case Con{True{}, +rest}:
      all(rest, Con{True{}, bs}, K.and.r(All(K.len(Bool, rest), Con{False{}, bs}), All(K.len(Bool, rest), Con{True{}, bs}), h))

def first(+n: Nat) -> {U32.and(Gr.U(n), 1) == Me.Bit(Q.odd(n)) : U32}:
  +t1 = N.from(31n, Q.half(n))
  %Equal.sym(Word(32n), N.from(32n, n), WCon{Q.odd(n), t1}, Q.from.half(n, 31n)) : {U32.and(U32{_}, 1) == Me.Bit(Q.odd(n)) : U32}
  %Equal.sym(Word(31n), Word.and(31n, t1, Word.zero(31n)), Word.zero(31n), W.and.zero(31n, t1)) : {U32{WCon{Bool.and(Q.odd(n), True{}), _}} == Me.Bit(Q.odd(n)) : U32}
  By.bool(Q.odd(n), b => {U32{WCon{Bool.and(b, True{}), Word.zero(31n)}} == Me.Bit(b) : U32}, {==}, {==})

def More(+f: U32) -> Bool:
  U32.is_lt(128, U32.add(U32.and(f, 255), U32.and(O.Right(f, 8n), 1)))
