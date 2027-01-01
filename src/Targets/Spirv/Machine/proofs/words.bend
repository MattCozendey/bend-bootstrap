import Base
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/amount.bend as Am
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/shared.bend as Sd
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/value.bend as Vl
import ../../../../Shared/num/int.bend as I
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./operand.bend as O
import ../../../../Shared/proofs/nums.bend as Nu

# Words of 32 bits in the machine's operations
# ============================================

# By a number of bits that is no constant
# ---------------------------------------

def low.zeros(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool) ->
  {Nat.is_lt(U32.to_nat(U32{WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, Word.zero(Nu.n27())}}}}}}), Nu.n32()) == True{} : Bool}:
  +low : Word(5n) = WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, WNil{}}}}}}
  %Equal.sym(Nat, N.to(Nu.n32(), Sd.Word.pad(5n, Nu.n27(), low)), N.to(5n, low), N.to.pad(5n, Nu.n27(), low)) : {Nat.is_lt(_, Nu.n32()) == True{} : Bool}
  Am.to.lt(5n, low)

def few(y: U32) -> {Nat.is_lt(U32.to_nat(U32.and(y, 31)), Nu.n32()) == True{} : Bool}:
  match y:
    case U32{WCon{+a, WCon{+b, WCon{+c, WCon{+d, WCon{+e, +t}}}}}}:
      %Equal.sym(Word(Nu.n27()), Word.and(Nu.n27(), t, Word.zero(Nu.n27())), Word.zero(Nu.n27()), Wd.and.zero(Nu.n27(), t)) :
        {Nat.is_lt(U32.to_nat(U32{WCon{Bool.and(a, True{}), WCon{Bool.and(b, True{}), WCon{Bool.and(c, True{}), WCon{Bool.and(d, True{}), WCon{Bool.and(e, True{}), _}}}}}}), Nu.n32()) == True{} : Bool}
      low.zeros(Bool.and(a, True{}), Bool.and(b, True{}), Bool.and(c, True{}), Bool.and(d, True{}), Bool.and(e, True{}))

# the shifts by the last 5 bits of y
def Bits(y: U32) -> Nat:
  U32.to_nat(U32.and(y, 31))

def shl(+x: U32, +y: U32) -> {Me.Bin.eval(Sh.Bin.shl{}, x, U32.and(y, 31)) == Some{O.Left(x, Bits(y))} : Maybe<&2, U32>}:
  %Equal.sym(Bool, Nat.is_lt(U32.to_nat(U32.and(y, 31)), Nu.n32()), True{}, few(y)) : {Me.Of(Vl.Int.shift.if(Nu.n32(), _, Sx.Opc.ShiftLeftLogical{}, Me.Word.of(x), U32.to_nat(U32.and(y, 31)))) == Some{O.Left(x, Bits(y))} : Maybe<&2, U32>}
  {==}

def shr(+x: U32, +y: U32) -> {Me.Bin.eval(Sh.Bin.shr{}, x, U32.and(y, 31)) == Some{O.Right(x, Bits(y))} : Maybe<&2, U32>}:
  %Equal.sym(Bool, Nat.is_lt(U32.to_nat(U32.and(y, 31)), Nu.n32()), True{}, few(y)) : {Me.Of(Vl.Int.shift.if(Nu.n32(), _, Sx.Opc.ShiftRightLogical{}, Me.Word.of(x), U32.to_nat(U32.and(y, 31)))) == Some{O.Right(x, Bits(y))} : Maybe<&2, U32>}
  {==}

# Division
# --------

def One(+y: U32) -> U32:
  Me.Pick(y, y, 1)

def one.if(b: Bool, +y: U32, h: {U32.is_ne(y, 0) == b : Bool}) -> {U32.is_ne(Bool.pick(U32, b, y, 1), 0) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

def fst(r: Word(Nu.n32()) & Word(Nu.n32())) -> {U32{Pair.fst(Word(Nu.n32()), Word(Nu.n32()), r)} == U32.div.fin(Dv.As(Nu.n32(), r)) : U32}:
  (q, w) = r
  {==}

def snd(r: Word(Nu.n32()) & Word(Nu.n32())) -> {U32{Pair.snd(Word(Nu.n32()), Word(Nu.n32()), r)} == U32.mod.fin(Dv.As(Nu.n32(), r)) : U32}:
  (q, w) = r
  {==}

def quot.of(+a: Word(Nu.n32()), +b: Word(Nu.n32()), +h: {U32.is_zero(U32{b}) == False{} : Bool}) -> {Me.Of(I.Int.div_u(Nu.n32(), a, b)) == Some{U32.div(U32{a}, U32{b})} : Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_zero(U32{b}), False{}, h) : {Me.Of(I.Int.div_u.if(Nu.n32(), _, a, b)) == Some{U32.div.if(a, U32{b}, _)} : Maybe<&2, U32>}
  %Equal.sym(Word(Nu.n32()) & U32, U32.divmod.go(Nu.n32(), a, U32{b}), Dv.As(Nu.n32(), Sd.Word.divmod(Nu.n32(), Nu.n32(), a, b)), Dv.same(Nu.n32(), a, b)) :
    {Some{U32{Pair.fst(Word(Nu.n32()), Word(Nu.n32()), Sd.Word.divmod(Nu.n32(), Nu.n32(), a, b))}} == Some{U32.div.fin(_)} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32{Pair.fst(Word(Nu.n32()), Word(Nu.n32()), Sd.Word.divmod(Nu.n32(), Nu.n32(), a, b))}, U32.div.fin(Dv.As(Nu.n32(), Sd.Word.divmod(Nu.n32(), Nu.n32(), a, b))), fst(Sd.Word.divmod(Nu.n32(), Nu.n32(), a, b)))

def quot(x: U32, y: U32, h: {U32.is_zero(y) == False{} : Bool}) -> {Me.Bin.eval(Sh.Bin.div{}, x, y) == Some{U32.div(x, y)} : Maybe<&2, U32>}:
  match x y:
    case U32{+a} U32{+b}:
      quot.of(a, b, h)

def rest.of(+a: Word(Nu.n32()), +b: Word(Nu.n32()), +h: {U32.is_zero(U32{b}) == False{} : Bool}) -> {Me.Of(I.Int.rem_u(Nu.n32(), a, b)) == Some{U32.mod(U32{a}, U32{b})} : Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_zero(U32{b}), False{}, h) : {Me.Of(I.Int.rem_u.if(Nu.n32(), _, a, b)) == Some{U32.mod.if(a, U32{b}, _)} : Maybe<&2, U32>}
  %Equal.sym(Word(Nu.n32()) & U32, U32.divmod.go(Nu.n32(), a, U32{b}), Dv.As(Nu.n32(), Sd.Word.divmod(Nu.n32(), Nu.n32(), a, b)), Dv.same(Nu.n32(), a, b)) :
    {Some{U32{Pair.snd(Word(Nu.n32()), Word(Nu.n32()), Sd.Word.divmod(Nu.n32(), Nu.n32(), a, b))}} == Some{U32.mod.fin(_)} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32{Pair.snd(Word(Nu.n32()), Word(Nu.n32()), Sd.Word.divmod(Nu.n32(), Nu.n32(), a, b))}, U32.mod.fin(Dv.As(Nu.n32(), Sd.Word.divmod(Nu.n32(), Nu.n32(), a, b))), snd(Sd.Word.divmod(Nu.n32(), Nu.n32(), a, b)))

def rest(x: U32, y: U32, h: {U32.is_zero(y) == False{} : Bool}) -> {Me.Bin.eval(Sh.Bin.mod{}, x, y) == Some{U32.mod(x, y)} : Maybe<&2, U32>}:
  match x y:
    case U32{+a} U32{+b}:
      rest.of(a, b, h)

# x / 0 is 0, and x % 0 is x

def zero.div(x: U32) -> {0 == U32.div(x, 0) : U32}:
  match x:
    case U32{_}:
      {==}

def zero.mod(x: U32) -> {x == U32.mod(x, 0) : U32}:
  match x:
    case U32{_}:
      {==}

def div.if(b: Bool, +x: U32, +y: U32, h: {U32.is_ne(y, 0) == b : Bool}) -> {Bool.pick(U32, b, U32.div(x, Bool.pick(U32, b, y, 1)), 0) == U32.div(x, y) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(U32, y, 0, No.eq.of(y, 0, Bo.not.f(U32.is_eq(y, 0), h))) : {0 == U32.div(x, _) : U32}
      zero.div(x)

def mod.if(b: Bool, +x: U32, +y: U32, h: {U32.is_ne(y, 0) == b : Bool}) -> {Bool.pick(U32, b, U32.mod(x, Bool.pick(U32, b, y, 1)), x) == U32.mod(x, y) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(U32, y, 0, No.eq.of(y, 0, Bo.not.f(U32.is_eq(y, 0), h))) : {x == U32.mod(x, _) : U32}
      zero.mod(x)

def some.zero(+y: U32) -> {U32.is_zero(One(y)) == False{} : Bool}:
  K.not.t(U32.is_zero(One(y)), one.if(U32.is_ne(y, 0), y, {==}))

def over(+x: U32, +y: U32) -> {Me.Bin.eval(Sh.Bin.div{}, x, One(y)) == Some{U32.div(x, One(y))} : Maybe<&2, U32>}:
  quot(x, One(y), some.zero(y))

def under(+x: U32, +y: U32) -> {Me.Bin.eval(Sh.Bin.mod{}, x, One(y)) == Some{U32.mod(x, One(y))} : Maybe<&2, U32>}:
  rest(x, One(y), some.zero(y))

# Sums
# ----

def same(x: U32) -> {U32.is_eq(x, x) == True{} : Bool}:
  No.eq.same(x)

def assoc(+x: U32, +y: U32, +z: U32) -> {U32.add(U32.add(x, y), z) == U32.add(x, U32.add(y, z)) : U32}:
  Gr.assoc(x, y, z)

# What a test gives
# -----------------

def bit.yes(b: Bool, h: {b == True{} : Bool}) -> {U32.is_ne(Me.Bit(b), 0) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff({U32.is_ne(Me.Bit(False{}), 0) == True{} : Bool}, h)

def bit.no(b: Bool, h: {b == False{} : Bool}) -> {U32.is_ne(Me.Bit(b), 0) == False{} : Bool}:
  match b:
    case True{}:
      K.ft({U32.is_ne(Me.Bit(True{}), 0) == False{} : Bool}, h)
    case False{}:
      {==}

def bit.and(a: Bool, b: Bool) -> {U32.and(Me.Bit(a), Me.Bit(b)) == Me.Bit(a && b) : U32}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def bit.or(a: Bool, b: Bool) -> {U32.or(Me.Bit(a), Me.Bit(b)) == Me.Bit(a || b) : U32}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}
