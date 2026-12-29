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

# Words of 32 bits in the machine's operations
# ============================================

# By a number of bits that is no constant
# ---------------------------------------

def low.zeros(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool) ->
  {Nat.is_lt(U32.to_nat(U32{WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, Word.zero(27n)}}}}}}), 32n) == True{} : Bool}:
  match a b c d e:
    case False{} False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} True{}:
      {==}
    case False{} True{} False{} False{} False{}:
      {==}
    case False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{} True{}:
      {==}
    case True{} False{} False{} False{} False{}:
      {==}
    case True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} True{} True{}:
      {==}
    case True{} True{} False{} False{} False{}:
      {==}
    case True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} True{}:
      {==}

def and.zero(n: Nat, w: Word(n)) -> {Word.and(n, w, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      %Equal.sym(Word(p), Word.and(p, t, Word.zero(p)), Word.zero(p), and.zero(p, t)) : {WCon{Bool.and(b, False{}), _} == WCon{False{}, Word.zero(p)} : Word(1n+p)}
      %Equal.sym(Bool, Bool.and(b, False{}), False{}, K.and.f(b)) : {WCon{_, Word.zero(p)} == WCon{False{}, Word.zero(p)} : Word(1n+p)}
      {==}

def few(y: U32) -> {Nat.is_lt(U32.to_nat(U32.and(y, 31)), 32n) == True{} : Bool}:
  match y:
    case U32{WCon{+a, WCon{+b, WCon{+c, WCon{+d, WCon{+e, +t}}}}}}:
      %Equal.sym(Word(27n), Word.and(27n, t, Word.zero(27n)), Word.zero(27n), and.zero(27n, t)) :
        {Nat.is_lt(U32.to_nat(U32{WCon{Bool.and(a, True{}), WCon{Bool.and(b, True{}), WCon{Bool.and(c, True{}), WCon{Bool.and(d, True{}), WCon{Bool.and(e, True{}), _}}}}}}), 32n) == True{} : Bool}
      low.zeros(Bool.and(a, True{}), Bool.and(b, True{}), Bool.and(c, True{}), Bool.and(d, True{}), Bool.and(e, True{}))

# the shifts by the last 5 bits of y
def Bits(y: U32) -> Nat:
  U32.to_nat(U32.and(y, 31))

def shl(+x: U32, +y: U32) -> {Me.Bin.eval(Sh.Bin.shl{}, x, U32.and(y, 31)) == Some{O.Left(x, Bits(y))} : Maybe<&2, U32>}:
  %Equal.sym(Bool, Nat.is_lt(U32.to_nat(U32.and(y, 31)), 32n), True{}, few(y)) : {Me.Of(Vl.Int.shift.if(32n, _, Sx.Opc.ShiftLeftLogical{}, Me.Word.of(x), U32.to_nat(U32.and(y, 31)))) == Some{O.Left(x, Bits(y))} : Maybe<&2, U32>}
  {==}

def shr(+x: U32, +y: U32) -> {Me.Bin.eval(Sh.Bin.shr{}, x, U32.and(y, 31)) == Some{O.Right(x, Bits(y))} : Maybe<&2, U32>}:
  %Equal.sym(Bool, Nat.is_lt(U32.to_nat(U32.and(y, 31)), 32n), True{}, few(y)) : {Me.Of(Vl.Int.shift.if(32n, _, Sx.Opc.ShiftRightLogical{}, Me.Word.of(x), U32.to_nat(U32.and(y, 31)))) == Some{O.Right(x, Bits(y))} : Maybe<&2, U32>}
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

def fst(r: Word(32n) & Word(32n)) -> {U32{Pair.fst(Word(32n), Word(32n), r)} == U32.div.fin(Dv.As(32n, r)) : U32}:
  (q, w) = r
  {==}

def snd(r: Word(32n) & Word(32n)) -> {U32{Pair.snd(Word(32n), Word(32n), r)} == U32.mod.fin(Dv.As(32n, r)) : U32}:
  (q, w) = r
  {==}


def quot.of(+a: Word(32n), +b: Word(32n), +h: {U32.is_zero(U32{b}) == False{} : Bool}) -> {Me.Of(I.Int.div_u(32n, a, b)) == Some{U32.div(U32{a}, U32{b})} : Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_zero(U32{b}), False{}, h) : {Me.Of(I.Int.div_u.if(32n, _, a, b)) == Some{U32.div.if(a, U32{b}, _)} : Maybe<&2, U32>}
  %Equal.sym(Word(32n) & U32, U32.divmod.go(32n, a, U32{b}), Dv.As(32n, Sd.Word.divmod(32n, 32n, a, b)), Dv.same(32n, a, b)) :
    {Some{U32{Pair.fst(Word(32n), Word(32n), Sd.Word.divmod(32n, 32n, a, b))}} == Some{U32.div.fin(_)} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32{Pair.fst(Word(32n), Word(32n), Sd.Word.divmod(32n, 32n, a, b))}, U32.div.fin(Dv.As(32n, Sd.Word.divmod(32n, 32n, a, b))), fst(Sd.Word.divmod(32n, 32n, a, b)))

def quot(x: U32, y: U32, h: {U32.is_zero(y) == False{} : Bool}) -> {Me.Bin.eval(Sh.Bin.div{}, x, y) == Some{U32.div(x, y)} : Maybe<&2, U32>}:
  match x y:
    case U32{+a} U32{+b}:
      quot.of(a, b, h)

def rest.of(+a: Word(32n), +b: Word(32n), +h: {U32.is_zero(U32{b}) == False{} : Bool}) -> {Me.Of(I.Int.rem_u(32n, a, b)) == Some{U32.mod(U32{a}, U32{b})} : Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_zero(U32{b}), False{}, h) : {Me.Of(I.Int.rem_u.if(32n, _, a, b)) == Some{U32.mod.if(a, U32{b}, _)} : Maybe<&2, U32>}
  %Equal.sym(Word(32n) & U32, U32.divmod.go(32n, a, U32{b}), Dv.As(32n, Sd.Word.divmod(32n, 32n, a, b)), Dv.same(32n, a, b)) :
    {Some{U32{Pair.snd(Word(32n), Word(32n), Sd.Word.divmod(32n, 32n, a, b))}} == Some{U32.mod.fin(_)} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32{Pair.snd(Word(32n), Word(32n), Sd.Word.divmod(32n, 32n, a, b))}, U32.mod.fin(Dv.As(32n, Sd.Word.divmod(32n, 32n, a, b))), snd(Sd.Word.divmod(32n, 32n, a, b)))

def rest(x: U32, y: U32, h: {U32.is_zero(y) == False{} : Bool}) -> {Me.Bin.eval(Sh.Bin.mod{}, x, y) == Some{U32.mod(x, y)} : Maybe<&2, U32>}:
  match x y:
    case U32{+a} U32{+b}:
      rest.of(a, b, h)

# x / 0 is 0, and x % 0 is x
def zero.of(b: Bool, h: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ft({False{} == True{} : Bool}, h)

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
      %Equal.sym(U32, y, 0, No.eq.of(y, 0, zero.of(U32.is_eq(y, 0), h))) : {0 == U32.div(x, _) : U32}
      zero.div(x)

def mod.if(b: Bool, +x: U32, +y: U32, h: {U32.is_ne(y, 0) == b : Bool}) -> {Bool.pick(U32, b, U32.mod(x, Bool.pick(U32, b, y, 1)), x) == U32.mod(x, y) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(U32, y, 0, No.eq.of(y, 0, zero.of(U32.is_eq(y, 0), h))) : {x == U32.mod(x, _) : U32}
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

def add.nat(+a: Nat, +b: Nat) -> {U32.add(U32{N.from(32n, a)}, U32{N.from(32n, b)}) == U32{N.from(32n, Nat.add(a, b))} : U32}:
  Equal.cong(Word(32n), U32, w => U32{w}, Word.add(32n, N.from(32n, a), N.from(32n, b)), N.from(32n, Nat.add(a, b)), N.add(a, b, 32n))

def assoc.nat(+a: Nat, +b: Nat, +c: Nat) -> {U32.add(U32.add(U32{N.from(32n, a)}, U32{N.from(32n, b)}), U32{N.from(32n, c)}) == U32.add(U32{N.from(32n, a)}, U32.add(U32{N.from(32n, b)}, U32{N.from(32n, c)})) : U32}:
  %Equal.sym(U32, U32.add(U32{N.from(32n, a)}, U32{N.from(32n, b)}), U32{N.from(32n, Nat.add(a, b))}, add.nat(a, b)) : {U32.add(_, U32{N.from(32n, c)}) == U32.add(U32{N.from(32n, a)}, U32.add(U32{N.from(32n, b)}, U32{N.from(32n, c)})) : U32}
  %Equal.sym(U32, U32.add(U32{N.from(32n, b)}, U32{N.from(32n, c)}), U32{N.from(32n, Nat.add(b, c))}, add.nat(b, c)) : {U32.add(U32{N.from(32n, Nat.add(a, b))}, U32{N.from(32n, c)}) == U32.add(U32{N.from(32n, a)}, _) : U32}
  %Equal.sym(U32, U32.add(U32{N.from(32n, Nat.add(a, b))}, U32{N.from(32n, c)}), U32{N.from(32n, Nat.add(Nat.add(a, b), c))}, add.nat(Nat.add(a, b), c)) : {_ == U32.add(U32{N.from(32n, a)}, U32{N.from(32n, Nat.add(b, c))}) : U32}
  %Equal.sym(U32, U32.add(U32{N.from(32n, a)}, U32{N.from(32n, Nat.add(b, c))}), U32{N.from(32n, Nat.add(a, Nat.add(b, c)))}, add.nat(a, Nat.add(b, c))) : {U32{N.from(32n, Nat.add(Nat.add(a, b), c))} == _ : U32}
  Equal.cong(Nat, U32, n => U32{N.from(32n, n)}, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), K.add.assoc(a, b, c))

def assoc(+x: U32, +y: U32, +z: U32) -> {U32.add(U32.add(x, y), z) == U32.add(x, U32.add(y, z)) : U32}:
  %Equal.sym(U32, x, U32{N.from(32n, U32.to_nat(x))}, Dv.U32.nat(x)) : {U32.add(U32.add(_, y), z) == U32.add(_, U32.add(y, z)) : U32}
  %Equal.sym(U32, y, U32{N.from(32n, U32.to_nat(y))}, Dv.U32.nat(y)) : {U32.add(U32.add(U32{N.from(32n, U32.to_nat(x))}, _), z) == U32.add(U32{N.from(32n, U32.to_nat(x))}, U32.add(_, z)) : U32}
  %Equal.sym(U32, z, U32{N.from(32n, U32.to_nat(z))}, Dv.U32.nat(z)) : {U32.add(U32.add(U32{N.from(32n, U32.to_nat(x))}, U32{N.from(32n, U32.to_nat(y))}), _) == U32.add(U32{N.from(32n, U32.to_nat(x))}, U32.add(U32{N.from(32n, U32.to_nat(y))}, _)) : U32}
  assoc.nat(U32.to_nat(x), U32.to_nat(y), U32.to_nat(z))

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
