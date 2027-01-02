import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/shared.bend as Sd
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/value.bend as Vl
import ../../../../Shared/num/int.bend as I
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./operand.bend as O
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/f32.bend as Zf32

# Words of 32 bits in the machine's operations
# ============================================

# By a number of bits that is no constant
# ---------------------------------------

def few(y: U32) -> K.Yes(Nat.is_lt(U32.to_nat(U32.and(y, 31)), 32n)):
  match y:
    case U32{WCon{+a, WCon{+b, WCon{+c, WCon{+d, WCon{+e, +t}}}}}}:
      %Equal.sym(Word(27n), Word.and(27n, t, Word.zero(27n)), Word.zero(27n), W.and.zero(27n, t)) :
        K.Yes(Nat.is_lt(U32.to_nat(U32{WCon{Bool.and(a, True{}), WCon{Bool.and(b, True{}), WCon{Bool.and(c, True{}), WCon{Bool.and(d, True{}), WCon{Bool.and(e, True{}), _}}}}}}), 32n))
      {\{False: \{False: \{False: \{False: \{False: {==}; \{True: {==}; \{}}}; \{True: \{False: {==}; \{True: {==}; \{}}}; \{}}}; \{True: \{False: \{False: {==}; \{True: {==}; \{}}}; \{True: \{False: {==}; \{True: {==}; \{}}}; \{}}}; \{}}}; \{True: \{False: \{False: \{False: {==}; \{True: {==}; \{}}}; \{True: \{False: {==}; \{True: {==}; \{}}}; \{}}}; \{True: \{False: \{False: {==}; \{True: {==}; \{}}}; \{True: \{False: {==}; \{True: {==}; \{}}}; \{}}}; \{}}}; \{}}}; \{True: \{False: \{False: \{False: \{False: {==}; \{True: {==}; \{}}}; \{True: \{False: {==}; \{True: {==}; \{}}}; \{}}}; \{True: \{False: \{False: {==}; \{True: {==}; \{}}}; \{True: \{False: {==}; \{True: {==}; \{}}}; \{}}}; \{}}}; \{True: \{False: \{False: \{False: {==}; \{True: {==}; \{}}}; \{True: \{False: {==}; \{True: {==}; \{}}}; \{}}}; \{True: \{False: \{False: {==}; \{True: {==}; \{}}}; \{True: \{False: {==}; \{True: {==}; \{}}}; \{}}}; \{}}}; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @c2: Bool -> @d2: Bool -> @e2: Bool -> K.Yes(Nat.is_lt(U32.to_nat(U32{WCon{a2, WCon{b2, WCon{c2, WCon{d2, WCon{e2, Word.zero(27n)}}}}}}), 32n))}(Bool.and(a, True{}), Bool.and(b, True{}), Bool.and(c, True{}), Bool.and(d, True{}), Bool.and(e, True{}))

# the shifts by the last 5 bits of y
def Bits(y: U32) -> Nat:
  U32.to_nat(U32.and(y, 31))

def shl(+x: U32, +y: U32) -> {Me.Bin.eval(Sh.Bin.shl{}, x, U32.and(y, 31)) == Some{O.Left(x, Bits(y))} : Maybe<&2, U32>}:
  %Equal.sym(Bool, Nat.is_lt(U32.to_nat(U32.and(y, 31)), 32n), True{}, few(y)) : {Me.Of(Vl.Int.shift.if(32n, _, Sx.Opc.ShiftLeftLogical{}, Zf32.Float32.bits(x), U32.to_nat(U32.and(y, 31)))) == Some{O.Left(x, Bits(y))} : Maybe<&2, U32>}
  {==}

def shr(+x: U32, +y: U32) -> {Me.Bin.eval(Sh.Bin.shr{}, x, U32.and(y, 31)) == Some{O.Right(x, Bits(y))} : Maybe<&2, U32>}:
  %Equal.sym(Bool, Nat.is_lt(U32.to_nat(U32.and(y, 31)), 32n), True{}, few(y)) : {Me.Of(Vl.Int.shift.if(32n, _, Sx.Opc.ShiftRightLogical{}, Zf32.Float32.bits(x), U32.to_nat(U32.and(y, 31)))) == Some{O.Right(x, Bits(y))} : Maybe<&2, U32>}
  {==}

# Division
# --------

def One(+y: U32) -> U32:
  Me.Pick(y, y, 1)

def fst(r: Word(32n) & Word(32n)) -> {U32{Pair.fst(Word(32n), Word(32n), r)} == U32.div.fin(Dv.As(32n, r)) : U32}:
  (q, w) = r
  {==}

def snd(r: Word(32n) & Word(32n)) -> {U32{Pair.snd(Word(32n), Word(32n), r)} == U32.mod.fin(Dv.As(32n, r)) : U32}:
  (q, w) = r
  {==}

def quot(x: U32, y: U32, h: K.No(U32.is_zero(y))) -> {Me.Bin.eval(Sh.Bin.div{}, x, y) == Some{U32.div(x, y)} : Maybe<&2, U32>}:
  match x y:
    case U32{+a} U32{+b}:
      -t1 = Pair.fst(Word(32n), Word(32n), Sd.Word.divmod(32n, 32n, a, b))
      %Equal.sym(Bool, U32.is_zero(U32{b}), False{}, h) : {Me.Of(I.Int.div_u.if(32n, _, a, b)) == Some{U32.div.if(a, U32{b}, _)} : Maybe<&2, U32>}
      %Equal.sym(Word(32n) & U32, U32.divmod.go(32n, a, U32{b}), Dv.As(32n, Sd.Word.divmod(32n, 32n, a, b)), Dv.same(32n, a, b)) : {Some{U32{t1}} == Some{U32.div.fin(_)} : Maybe<&2, U32>}
      %fst(Sd.Word.divmod(32n, 32n, a, b)) : {Some{U32{t1}} == Some{_} : Maybe<&2, U32>}
      {==}

def rest(x: U32, y: U32, h: K.No(U32.is_zero(y))) -> {Me.Bin.eval(Sh.Bin.mod{}, x, y) == Some{U32.mod(x, y)} : Maybe<&2, U32>}:
  match x y:
    case U32{+a} U32{+b}:
      -t1 = Pair.snd(Word(32n), Word(32n), Sd.Word.divmod(32n, 32n, a, b))
      %Equal.sym(Bool, U32.is_zero(U32{b}), False{}, h) : {Me.Of(I.Int.rem_u.if(32n, _, a, b)) == Some{U32.mod.if(a, U32{b}, _)} : Maybe<&2, U32>}
      %Equal.sym(Word(32n) & U32, U32.divmod.go(32n, a, U32{b}), Dv.As(32n, Sd.Word.divmod(32n, 32n, a, b)), Dv.same(32n, a, b)) : {Some{U32{t1}} == Some{U32.mod.fin(_)} : Maybe<&2, U32>}
      %snd(Sd.Word.divmod(32n, 32n, a, b)) : {Some{U32{t1}} == Some{_} : Maybe<&2, U32>}
      {==}

# x / 0 is 0, and x % 0 is x

def div.if(b: Bool, +x: U32, +y: U32, h: {U32.is_ne(y, 0) == b : Bool}) -> {Bool.pick(U32, b, U32.div(x, Bool.pick(U32, b, y, 1)), 0) == U32.div(x, y) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(U32, y, 0, No.eq.of(y, 0, K.not_not(U32.is_eq(y, 0), h))) : {0 == U32.div(x, _) : U32}
      {\{U32: _ => {==}; \{}} : @x2: U32 -> {0 == U32.div(x2, 0) : U32}}(x)

def mod.if(b: Bool, +x: U32, +y: U32, h: {U32.is_ne(y, 0) == b : Bool}) -> {Bool.pick(U32, b, U32.mod(x, Bool.pick(U32, b, y, 1)), x) == U32.mod(x, y) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(U32, y, 0, No.eq.of(y, 0, K.not_not(U32.is_eq(y, 0), h))) : {x == U32.mod(x, _) : U32}
      {\{U32: _ => {==}; \{}} : @x2: U32 -> {x2 == U32.mod(x2, 0) : U32}}(x)

def some.zero(+y: U32) -> K.No(U32.is_zero(One(y))):
  K.not.t(U32.is_zero(One(y)), By.bool.of(U32.is_ne(y, 0), b => K.Yes(U32.is_ne(Bool.pick(U32, b, y, 1), 0)), h => h, h => {==}))

def over(+x: U32, +y: U32) -> {Me.Bin.eval(Sh.Bin.div{}, x, One(y)) == Some{U32.div(x, One(y))} : Maybe<&2, U32>}:
  quot(x, One(y), some.zero(y))

# Sums
# ----

def add.nat(+a: Nat, +b: Nat) -> {U32.add(U32{N.from(32n, a)}, U32{N.from(32n, b)}) == U32{N.from(32n, Nat.add(a, b))} : U32}:
  %N.add(a, b, 32n) : {U32{Word.add(32n, N.from(32n, a), N.from(32n, b))} == U32{_} : U32}
  {==}

# What a test gives
# -----------------

def bit.yes(b: Bool, h: K.Yes(b)) -> K.Yes(U32.is_ne(Me.Bit(b), 0)):
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff(K.Yes(U32.is_ne(Me.Bit(b), 0)), h)

def bit.no(b: Bool, h: K.No(b)) -> K.No(U32.is_ne(Me.Bit(b), 0)):
  match b:
    case True{}:
      K.ft(K.No(U32.is_ne(Me.Bit(b), 0)), h)
    case False{}:
      {==}

def bit.and(a: Bool, b: Bool) -> {U32.and(Me.Bit(a), Me.Bit(b)) == Me.Bit(a && b) : U32}:
  match a b:
    case True{} True{}:
      {==}
    case _ False{}:
      {==}
    case False{} True{}:
      {==}
def bit.or(a: Bool, b: Bool) -> {U32.or(Me.Bit(a), Me.Bit(b)) == Me.Bit(a || b) : U32}:
  match a b:
    case True{} True{}:
      {==}
    case _ False{}:
      {==}
    case False{} True{}:
      {==}
