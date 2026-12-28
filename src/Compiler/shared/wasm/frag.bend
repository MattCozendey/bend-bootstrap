# Facts about Wasm: fragments that compute
# ========================================
#
# Most code of the emitter is short and has no loads: tests, arithmetic, masks,
# with one local t for a word that it uses twice. Fr is such code. Fr.exec is a
# small interpreter of it, on words in two halves: with known high halves it
# computes on unknown low ones. The model does the same (run).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Wasm/shared/shared/num/int.bend as In
import ../../../Wasm/shared/exec.bend as Ex
import ./kit.bend as K
import ./word.bend as W
import ./half.bend as H
import ./shift.bend as Sh
import ./index.bend as I
import ./access.bend as A
import ./code.bend as C
import ./cost.bend as Co
import ./valid.bend as V
import ./num.bend as N
import ./amount.bend as Am
import ./run.bend as R
import ./step.bend as S
import ./locals.bend as Lc
import ../../../Shared/f32.bend as F32
import ../flo.bend as Fo
import ./blind.bend as Bl
import ./floats.bend as Fs

# Values
# ------

# a word of 64 bits; a number of 32 bits; a test
type El is Data:
  El.w{hi: U32, lo: U32}
  El.u{x: U32}
  El.t{b: Bool}

def Els() -> Data:
  List<&2, El>

def Values() -> Data:
  List<&2, Sx.Wasm.Value>

def El.val(x: El) -> Sx.Wasm.Value:
  match x:
    case El.w{hi, lo}:
      S.V(H.W64(hi, lo))
    case El.u{y}:
      S.I(y)
    case El.t{b}:
      S.T(b)

# the values st, top first, on the stack base
def Vals(st: Els(), base: Values()) -> Values():
  match st:
    case Nil{}:
      base
    case Con{x, rest}:
      Con{El.val(x), Vals(rest, base)}

# Shifts
# ------

def Shl.hi(+k: Nat, +h: U32, +l: U32) -> U32:
  Bool.pick(U32, Nat.is_lt(k, 32n), H.hi(Sd.Word.shl_by(64n, k, H.W64(h, l))), U32.shln(l, Nat.sub(k, 32n)))

def Shl.lo(+k: Nat, l: U32) -> U32:
  Bool.pick(U32, Nat.is_lt(k, 32n), U32.shln(l, k), 0)

def Shr.hi(+k: Nat, +h: U32, +l: U32) -> U32:
  Bool.pick(U32, Nat.is_lt(k, 32n), H.hi(Sd.Word.shr_by(64n, k, H.W64(h, l))), 0)

def Shr.lo(+k: Nat, +h: U32, +l: U32) -> U32:
  Bool.pick(U32, Nat.is_lt(k, 32n), H.lo(Sd.Word.shr_by(64n, k, H.W64(h, l))), U32.shrn(h, Nat.sub(k, 32n)))

def rest.of(+k: Nat, h: {Nat.is_lt(k, 32n) == False{} : Bool}) -> {Nat.add(32n, Nat.sub(k, 32n)) == k : Nat}:
  K.le.sub(32n, k, K.lt.not(k, 32n, h))

def shl.of(c: Bool, +k: Nat, +h: U32, +l: U32, +e: {Nat.is_lt(k, 32n) == c : Bool}) ->
  {Sd.Word.shl_by(64n, k, H.W64(h, l)) == H.W64(Bool.pick(U32, c, H.hi(Sd.Word.shl_by(64n, k, H.W64(h, l))), U32.shln(l, Nat.sub(k, 32n))), Bool.pick(U32, c, U32.shln(l, k), 0)) : Word(64n)}:
  match c:
    case True{}:
      +w = Sd.Word.shl_by(64n, k, H.W64(h, l))
      %H.lo.of(h, l) : {w == H.W64(H.hi(w), U32.shln(_, k)) : Word(64n)}
      %Am.shl.low(k, H.W64(h, l)) : {w == H.W64(H.hi(w), _) : Word(64n)}
      Equal.sym(Word(64n), H.W64(H.hi(w), H.lo(w)), w, H.eta(w))
    case False{}:
      +j = Nat.sub(k, 32n)
      %rest.of(k, e) : {Sd.Word.shl_by(64n, _, H.W64(h, l)) == H.W64(U32.shln(l, j), 0) : Word(64n)}
      Sh.shl(j, h, l)

def shl(+k: Nat, +h: U32, +l: U32) -> {Sd.Word.shl_by(64n, k, H.W64(h, l)) == H.W64(Shl.hi(k, h, l), Shl.lo(k, l)) : Word(64n)}:
  shl.of(Nat.is_lt(k, 32n), k, h, l, {==})

def shr.of(c: Bool, +k: Nat, +h: U32, +l: U32, +e: {Nat.is_lt(k, 32n) == c : Bool}) ->
  {Sd.Word.shr_by(64n, k, H.W64(h, l)) == H.W64(Bool.pick(U32, c, H.hi(Sd.Word.shr_by(64n, k, H.W64(h, l))), 0), Bool.pick(U32, c, H.lo(Sd.Word.shr_by(64n, k, H.W64(h, l))), U32.shrn(h, Nat.sub(k, 32n)))) : Word(64n)}:
  match c:
    case True{}:
      +w = Sd.Word.shr_by(64n, k, H.W64(h, l))
      Equal.sym(Word(64n), H.W64(H.hi(w), H.lo(w)), w, H.eta(w))
    case False{}:
      +j = Nat.sub(k, 32n)
      %rest.of(k, e) : {Sd.Word.shr_by(64n, _, H.W64(h, l)) == H.W64(0, U32.shrn(h, j)) : Word(64n)}
      Sh.shr(j, h, l)

def shr(+k: Nat, +h: U32, +l: U32) -> {Sd.Word.shr_by(64n, k, H.W64(h, l)) == H.W64(Shr.hi(k, h, l), Shr.lo(k, h, l)) : Word(64n)}:
  shr.of(Nat.is_lt(k, 32n), k, h, l, {==})

# the shifts of a number of 32 bits by any number
def shl.lo.of(c: Bool, +k: Nat, +l: U32, +e: {Nat.is_lt(k, 32n) == c : Bool}) -> {Bool.pick(U32, c, U32.shln(l, k), 0) == U32.shln(l, k) : U32}:
  match c:
    case True{}:
      {==}
    case False{}:
      %rest.of(k, e) : {0 == U32.shln(l, _) : U32}
      Equal.sym(U32, U32.shln(l, Nat.add(32n, Nat.sub(k, 32n))), 0, Am.shln.big(l, Nat.sub(k, 32n)))

def shl.lo(+k: Nat, +l: U32) -> {Shl.lo(k, l) == U32.shln(l, k) : U32}:
  shl.lo.of(Nat.is_lt(k, 32n), k, l, {==})

def shr.lo(+k: Nat, +l: U32) -> K.P2({Shr.hi(k, 0, l) == 0 : U32}, {Shr.lo(k, 0, l) == U32.shrn(l, k) : U32}):
  H.inj(Shr.hi(k, 0, l), Shr.lo(k, 0, l), 0, U32.shrn(l, k), Equal.trans(Word(64n), H.W64(Shr.hi(k, 0, l), Shr.lo(k, 0, l)), Sd.Word.shr_by(64n, k, H.W64(0, l)), H.W64(0, U32.shrn(l, k)),
    Equal.sym(Word(64n), Sd.Word.shr_by(64n, k, H.W64(0, l)), H.W64(Shr.hi(k, 0, l), Shr.lo(k, 0, l)), shr(k, 0, l)), Sh.shr.lo(k, l)))

# Operations
# ----------

# the amount of a shift: the low 6 bits of the word (h, l). The model reduces it mod 64 after each
# of the 64 bits, and uses the number twice there (Int.mod_width): too much where nothing is shared
def Amount(h: U32, l: U32) -> Nat:
  N.to(6n, Am.Six(64n, H.W64(h, l)))

def amount.is(+h: U32, +l: U32) -> {Amount(h, l) == In.Int.mod_width(64n, H.W64(h, l)) : Nat}:
  Equal.sym(Nat, In.Int.mod_width(64n, H.W64(h, l)), Amount(h, l), Am.six.go(64n, H.W64(h, l)))

# by a number k < 64 in the low half
def amount(+h: U32, +k: Nat, +g: {Nat.is_lt(k, 64n) == True{} : Bool}, +f: {N.fits(32n, k) == True{} : Bool}) -> {Amount(h, U32.from_nat(k)) == k : Nat}:
  Equal.trans(Nat, Amount(h, U32.from_nat(k)), In.Int.mod_width(64n, H.W64(h, U32.from_nat(k))), k, amount.is(h, U32.from_nat(k)), Am.amount(h, k, g, f))

# a division by 0 traps
def Div.exec(zero: Bool, x: El) -> Maybe<&2, El>:
  match zero:
    case True{}:
      None{}
    case False{}:
      Some{x}

# x o y, of the halves h1, l1 and h2, l2
def Bin.exec(o: Sx.Wasm.Binop, +h1: U32, +l1: U32, +h2: U32, +l2: U32) -> Maybe<&2, El>:
  match o:
    case Sx.Wasm.Binop.add{}:
      Some{El.w{H.plus(h1, h2, H.carry(l1, l2)), U32.add(l1, l2)}}
    case Sx.Wasm.Binop.sub{}:
      Some{El.w{H.minus(h1, h2, U32.is_ge(l1, l2)), U32.sub(l1, l2)}}
    case Sx.Wasm.Binop.mul{}:
      Some{El.w{H.hi(Word.mul(64n, H.W64(h1, l1), H.W64(h2, l2))), H.lo(Word.mul(64n, H.W64(h1, l1), H.W64(h2, l2)))}}
    case Sx.Wasm.Binop.div{False{}}:
      Div.exec(Bool.and(U32.is_zero(h2), U32.is_zero(l2)), El.w{H.hi(H.Quot(h1, l1, h2, l2)), H.lo(H.Quot(h1, l1, h2, l2))})
    case Sx.Wasm.Binop.rem{False{}}:
      Div.exec(Bool.and(U32.is_zero(h2), U32.is_zero(l2)), El.w{H.hi(H.Rest(h1, l1, h2, l2)), H.lo(H.Rest(h1, l1, h2, l2))})
    case Sx.Wasm.Binop.and{}:
      Some{El.w{U32.and(h1, h2), U32.and(l1, l2)}}
    case Sx.Wasm.Binop.or{}:
      Some{El.w{U32.or(h1, h2), U32.or(l1, l2)}}
    case Sx.Wasm.Binop.xor{}:
      Some{El.w{U32.xor(h1, h2), U32.xor(l1, l2)}}
    case Sx.Wasm.Binop.shl{}:
      Some{El.w{Shl.hi(Amount(h2, l2), h1, l1), Shl.lo(Amount(h2, l2), l1)}}
    case Sx.Wasm.Binop.shr{False{}}:
      Some{El.w{Shr.hi(Amount(h2, l2), h1, l1), Shr.lo(Amount(h2, l2), h1, l1)}}
    case _:
      None{}

def Lt(+h1: U32, l1: U32, +h2: U32, l2: U32) -> Bool:
  Bool.or(U32.is_lt(h1, h2), Bool.and(U32.is_eq(h1, h2), U32.is_lt(l1, l2)))

def Rel.exec(o: Sx.Wasm.Relop, +h1: U32, +l1: U32, +h2: U32, +l2: U32) -> Bool:
  match o:
    case Sx.Wasm.Relop.eq{}:
      Bool.and(U32.is_eq(h1, h2), U32.is_eq(l1, l2))
    case Sx.Wasm.Relop.lt{False{}}:
      Lt(h1, l1, h2, l2)
    case Sx.Wasm.Relop.ge{False{}}:
      Bool.not(Lt(h1, l1, h2, l2))
    case o0:
      Ex.Wasm.irelop(64n, o0, H.W64(h1, l1), H.W64(h2, l2))

# the first bit of a number
def Bit(x: U32) -> Bool:
  match x:
    case U32{WCon{b, _}}:
      b

def Bin32.exec(o: Sx.Wasm.Binop, +x: U32, +y: U32) -> Maybe<&2, El>:
  match o:
    case Sx.Wasm.Binop.add{}:
      Some{El.u{U32.add(x, y)}}
    case Sx.Wasm.Binop.sub{}:
      Some{El.u{U32.sub(x, y)}}
    case Sx.Wasm.Binop.mul{}:
      Some{El.u{U32.mul(x, y)}}
    case Sx.Wasm.Binop.and{}:
      Some{Bool.pick(El, U32.is_eq(y, 1), El.t{Bit(x)}, El.u{U32.and(x, y)})}
    case Sx.Wasm.Binop.or{}:
      Some{El.u{U32.or(x, y)}}
    case Sx.Wasm.Binop.shl{}:
      Some{El.u{U32.shln(x, U32.to_nat(U32.and(y, 31)))}}
    case Sx.Wasm.Binop.shr{False{}}:
      Some{El.u{U32.shrn(x, U32.to_nat(U32.and(y, 31)))}}
    case _:
      None{}

# two tests
def Tests.exec(o: Sx.Wasm.Binop, a: Bool, b: Bool) -> Maybe<&2, El>:
  match o:
    case Sx.Wasm.Binop.and{}:
      Some{El.t{Bool.and(a, b)}}
    case Sx.Wasm.Binop.or{}:
      Some{El.t{Bool.or(a, b)}}
    case _:
      None{}

# o on the word w
def Un.exec(o: Sx.Wasm.Unop, w: Word(64n)) -> El:
  +x = Ex.Wasm.iunop64(o, w)
  El.w{H.hi(x), H.lo(x)}

def Pushed(r: Maybe<&2, El>, st: Els()) -> Maybe<&2, Els()>:
  match r:
    case Some{x}:
      Some{Con{x, st}}
    case None{}:
      None{}

# the stack after one operation
def Op.exec(o: C.Op, st: Els()) -> Maybe<&2, Els()>:
  match o st:
    case C.Op.drop{} Con{_, r}:
      Some{r}
    case C.Op.select{} Con{El.t{+b}, Con{El.w{h2, l2}, Con{El.w{h1, l1}, r}}}:
      Some{Con{El.w{Bool.pick(U32, b, h1, h2), Bool.pick(U32, b, l1, l2)}, r}}
    case C.Op.eqz{} Con{El.w{h, l}, r}:
      Some{Con{El.t{Bool.and(U32.is_zero(h), U32.is_zero(l))}, r}}
    case C.Op.bin{p} Con{El.w{h2, l2}, Con{El.w{h1, l1}, r}}:
      Pushed(Bin.exec(p, h1, l1, h2, l2), r)
    case C.Op.un{p} Con{El.w{h, l}, r}:
      Some{Con{Un.exec(p, H.W64(h, l)), r}}
    case C.Op.rel{p} Con{El.w{h2, l2}, Con{El.w{h1, l1}, r}}:
      Some{Con{El.t{Rel.exec(p, h1, l1, h2, l2)}, r}}
    case C.Op.eqz32{} Con{El.t{b}, r}:
      Some{Con{El.t{Bool.not(b)}, r}}
    case C.Op.eqz32{} Con{El.u{x}, r}:
      Some{Con{El.t{U32.is_zero(x)}, r}}
    case C.Op.bin32{p} Con{El.u{y}, Con{El.u{x}, r}}:
      Pushed(Bin32.exec(p, x, y), r)
    case C.Op.bin32{p} Con{El.t{b}, Con{El.t{a}, r}}:
      Pushed(Tests.exec(p, a, b), r)
    case C.Op.rel32{p} Con{El.u{y}, Con{El.u{x}, r}}:
      Some{Con{El.t{Ex.Wasm.rel(p, x, y)}, r}}
    case C.Op.wrap{} Con{El.w{_, l}, r}:
      Some{Con{El.u{l}, r}}
    case C.Op.extend{False{}} Con{El.u{x}, r}:
      Some{Con{El.w{0, x}, r}}
    case C.Op.extend{False{}} Con{El.t{b}, r}:
      Some{Con{El.w{0, Bool.to_u32(b)}, r}}
    case C.Op.extend{True{}} Con{El.u{+x}, r}:
      Some{Con{El.w{Bool.pick(U32, H.sign(x), 4294967295, 0), x}, r}}
    case _ _:
      None{}

# What the model does
# -------------------

def El.word(x: El) -> Word(64n):
  match x:
    case El.w{h, l}:
      H.W64(h, l)
    case _:
      Word.zero(64n)

def some.eq(-a: Word(64n), -b: Word(64n), h: {a == b : Word(64n)}) -> {Some{a} == Some{b} : Maybe<&2, Word(64n)>}:
  Equal.cong(Word(64n), Maybe<&2, Word(64n)>, w => Some{w}, a, b, h)

def div.of(z: Bool, +h1: U32, +l1: U32, +h2: U32, +l2: U32, +x: El, e: {Sd.Word.is_zero(64n, H.W64(h2, l2)) == z : Bool}, h: {Div.exec(z, El.w{H.hi(H.Quot(h1, l1, h2, l2)), H.lo(H.Quot(h1, l1, h2, l2))}) == Some{x} : Maybe<&2, El>}) ->
  K.P2({Ex.Wasm.ibinop(64n, Sx.Wasm.Binop.div{False{}}, H.W64(h1, l1), H.W64(h2, l2)) == Some{El.word(x)} : Maybe<&2, Word(64n)>}, {S.V(El.word(x)) == El.val(x) : Sx.Wasm.Value}):
  match z:
    case True{}:
      K.none.some(El, K.P2({Ex.Wasm.ibinop(64n, Sx.Wasm.Binop.div{False{}}, H.W64(h1, l1), H.W64(h2, l2)) == Some{El.word(x)} : Maybe<&2, Word(64n)>}, {S.V(El.word(x)) == El.val(x) : Sx.Wasm.Value}), x, h)
    case False{}:
      +w = H.Quot(h1, l1, h2, l2)
      %K.some.inj(El, El.w{H.hi(w), H.lo(w)}, x, h) : K.P2({Ex.Wasm.ibinop(64n, Sx.Wasm.Binop.div{False{}}, H.W64(h1, l1), H.W64(h2, l2)) == Some{El.word(_)} : Maybe<&2, Word(64n)>}, {S.V(El.word(_)) == El.val(_) : Sx.Wasm.Value})
      ((%Equal.sym(Bool, Sd.Word.is_zero(64n, H.W64(h2, l2)), False{}, e) : {In.Int.div_u.if(64n, _, H.W64(h1, l1), H.W64(h2, l2)) == Some{H.W64(H.hi(w), H.lo(w))} : Maybe<&2, Word(64n)>};
          some.eq(w, H.W64(H.hi(w), H.lo(w)), Equal.sym(Word(64n), H.W64(H.hi(w), H.lo(w)), w, H.eta(w)))), {==})

def rem.of(z: Bool, +h1: U32, +l1: U32, +h2: U32, +l2: U32, +x: El, e: {Sd.Word.is_zero(64n, H.W64(h2, l2)) == z : Bool}, h: {Div.exec(z, El.w{H.hi(H.Rest(h1, l1, h2, l2)), H.lo(H.Rest(h1, l1, h2, l2))}) == Some{x} : Maybe<&2, El>}) ->
  K.P2({Ex.Wasm.ibinop(64n, Sx.Wasm.Binop.rem{False{}}, H.W64(h1, l1), H.W64(h2, l2)) == Some{El.word(x)} : Maybe<&2, Word(64n)>}, {S.V(El.word(x)) == El.val(x) : Sx.Wasm.Value}):
  match z:
    case True{}:
      K.none.some(El, K.P2({Ex.Wasm.ibinop(64n, Sx.Wasm.Binop.rem{False{}}, H.W64(h1, l1), H.W64(h2, l2)) == Some{El.word(x)} : Maybe<&2, Word(64n)>}, {S.V(El.word(x)) == El.val(x) : Sx.Wasm.Value}), x, h)
    case False{}:
      +w = H.Rest(h1, l1, h2, l2)
      %K.some.inj(El, El.w{H.hi(w), H.lo(w)}, x, h) : K.P2({Ex.Wasm.ibinop(64n, Sx.Wasm.Binop.rem{False{}}, H.W64(h1, l1), H.W64(h2, l2)) == Some{El.word(_)} : Maybe<&2, Word(64n)>}, {S.V(El.word(_)) == El.val(_) : Sx.Wasm.Value})
      ((%Equal.sym(Bool, Sd.Word.is_zero(64n, H.W64(h2, l2)), False{}, e) : {In.Int.rem_u.if(64n, _, H.W64(h1, l1), H.W64(h2, l2)) == Some{H.W64(H.hi(w), H.lo(w))} : Maybe<&2, Word(64n)>};
          some.eq(w, H.W64(H.hi(w), H.lo(w)), Equal.sym(Word(64n), H.W64(H.hi(w), H.lo(w)), w, H.eta(w)))), {==})

# x is the word that o gives
def bin.of(o: Sx.Wasm.Binop, +h1: U32, +l1: U32, +h2: U32, +l2: U32, +x: El, h: {Bin.exec(o, h1, l1, h2, l2) == Some{x} : Maybe<&2, El>}) ->
  K.P2({Ex.Wasm.ibinop(64n, o, H.W64(h1, l1), H.W64(h2, l2)) == Some{El.word(x)} : Maybe<&2, Word(64n)>}, {S.V(El.word(x)) == El.val(x) : Sx.Wasm.Value}):
  match o:
    case Sx.Wasm.Binop.add{}:
      %K.some.inj(El, El.w{H.plus(h1, h2, H.carry(l1, l2)), U32.add(l1, l2)}, x, h) : K.P2({Some{Word.add(64n, H.W64(h1, l1), H.W64(h2, l2))} == Some{El.word(_)} : Maybe<&2, Word(64n)>}, {S.V(El.word(_)) == El.val(_) : Sx.Wasm.Value})
      (some.eq(Word.add(64n, H.W64(h1, l1), H.W64(h2, l2)), H.W64(H.plus(h1, h2, H.carry(l1, l2)), U32.add(l1, l2)), H.add(h1, l1, h2, l2)), {==})
    case Sx.Wasm.Binop.sub{}:
      %K.some.inj(El, El.w{H.minus(h1, h2, U32.is_ge(l1, l2)), U32.sub(l1, l2)}, x, h) : K.P2({Some{Word.sub(64n, H.W64(h1, l1), H.W64(h2, l2))} == Some{El.word(_)} : Maybe<&2, Word(64n)>}, {S.V(El.word(_)) == El.val(_) : Sx.Wasm.Value})
      (some.eq(Word.sub(64n, H.W64(h1, l1), H.W64(h2, l2)), H.W64(H.minus(h1, h2, U32.is_ge(l1, l2)), U32.sub(l1, l2)), H.sub(h1, l1, h2, l2)), {==})
    case Sx.Wasm.Binop.mul{}:
      %K.some.inj(El, El.w{H.hi(Word.mul(64n, H.W64(h1, l1), H.W64(h2, l2))), H.lo(Word.mul(64n, H.W64(h1, l1), H.W64(h2, l2)))}, x, h) : K.P2({Some{Word.mul(64n, H.W64(h1, l1), H.W64(h2, l2))} == Some{El.word(_)} : Maybe<&2, Word(64n)>}, {S.V(El.word(_)) == El.val(_) : Sx.Wasm.Value})
      (some.eq(Word.mul(64n, H.W64(h1, l1), H.W64(h2, l2)), H.W64(H.hi(Word.mul(64n, H.W64(h1, l1), H.W64(h2, l2))), H.lo(Word.mul(64n, H.W64(h1, l1), H.W64(h2, l2)))), Equal.sym(Word(64n), H.W64(H.hi(Word.mul(64n, H.W64(h1, l1), H.W64(h2, l2))), H.lo(Word.mul(64n, H.W64(h1, l1), H.W64(h2, l2)))), Word.mul(64n, H.W64(h1, l1), H.W64(h2, l2)), H.eta(Word.mul(64n, H.W64(h1, l1), H.W64(h2, l2))))), {==})
    case Sx.Wasm.Binop.div{True{}}:
      K.none.some(El, K.P2({Ex.Wasm.ibinop(64n, Sx.Wasm.Binop.div{True{}}, H.W64(h1, l1), H.W64(h2, l2)) == Some{El.word(x)} : Maybe<&2, Word(64n)>}, {S.V(El.word(x)) == El.val(x) : Sx.Wasm.Value}), x, h)
    case Sx.Wasm.Binop.div{False{}}:
      div.of(Bool.and(U32.is_zero(h2), U32.is_zero(l2)), h1, l1, h2, l2, x, H.is_zero(h2, l2), h)
    case Sx.Wasm.Binop.rem{True{}}:
      K.none.some(El, K.P2({Ex.Wasm.ibinop(64n, Sx.Wasm.Binop.rem{True{}}, H.W64(h1, l1), H.W64(h2, l2)) == Some{El.word(x)} : Maybe<&2, Word(64n)>}, {S.V(El.word(x)) == El.val(x) : Sx.Wasm.Value}), x, h)
    case Sx.Wasm.Binop.rem{False{}}:
      rem.of(Bool.and(U32.is_zero(h2), U32.is_zero(l2)), h1, l1, h2, l2, x, H.is_zero(h2, l2), h)
    case Sx.Wasm.Binop.and{}:
      %K.some.inj(El, El.w{U32.and(h1, h2), U32.and(l1, l2)}, x, h) : K.P2({Some{Word.and(64n, H.W64(h1, l1), H.W64(h2, l2))} == Some{El.word(_)} : Maybe<&2, Word(64n)>}, {S.V(El.word(_)) == El.val(_) : Sx.Wasm.Value})
      (some.eq(Word.and(64n, H.W64(h1, l1), H.W64(h2, l2)), H.W64(U32.and(h1, h2), U32.and(l1, l2)), H.and(h1, l1, h2, l2)), {==})
    case Sx.Wasm.Binop.or{}:
      %K.some.inj(El, El.w{U32.or(h1, h2), U32.or(l1, l2)}, x, h) : K.P2({Some{Word.or(64n, H.W64(h1, l1), H.W64(h2, l2))} == Some{El.word(_)} : Maybe<&2, Word(64n)>}, {S.V(El.word(_)) == El.val(_) : Sx.Wasm.Value})
      (some.eq(Word.or(64n, H.W64(h1, l1), H.W64(h2, l2)), H.W64(U32.or(h1, h2), U32.or(l1, l2)), H.or(h1, l1, h2, l2)), {==})
    case Sx.Wasm.Binop.xor{}:
      %K.some.inj(El, El.w{U32.xor(h1, h2), U32.xor(l1, l2)}, x, h) : K.P2({Some{Word.xor(64n, H.W64(h1, l1), H.W64(h2, l2))} == Some{El.word(_)} : Maybe<&2, Word(64n)>}, {S.V(El.word(_)) == El.val(_) : Sx.Wasm.Value})
      (some.eq(Word.xor(64n, H.W64(h1, l1), H.W64(h2, l2)), H.W64(U32.xor(h1, h2), U32.xor(l1, l2)), H.xor(h1, l1, h2, l2)), {==})
    case Sx.Wasm.Binop.shl{}:
      %amount.is(h2, l2) : K.P2({Some{Sd.Word.shl_by(64n, _, H.W64(h1, l1))} == Some{El.word(x)} : Maybe<&2, Word(64n)>}, {S.V(El.word(x)) == El.val(x) : Sx.Wasm.Value})
      %K.some.inj(El, El.w{Shl.hi(Amount(h2, l2), h1, l1), Shl.lo(Amount(h2, l2), l1)}, x, h) : K.P2({Some{Sd.Word.shl_by(64n, Amount(h2, l2), H.W64(h1, l1))} == Some{El.word(_)} : Maybe<&2, Word(64n)>}, {S.V(El.word(_)) == El.val(_) : Sx.Wasm.Value})
      (some.eq(Sd.Word.shl_by(64n, Amount(h2, l2), H.W64(h1, l1)), H.W64(Shl.hi(Amount(h2, l2), h1, l1), Shl.lo(Amount(h2, l2), l1)), shl(Amount(h2, l2), h1, l1)), {==})
    case Sx.Wasm.Binop.shr{True{}}:
      K.none.some(El, K.P2({Ex.Wasm.ibinop(64n, Sx.Wasm.Binop.shr{True{}}, H.W64(h1, l1), H.W64(h2, l2)) == Some{El.word(x)} : Maybe<&2, Word(64n)>}, {S.V(El.word(x)) == El.val(x) : Sx.Wasm.Value}), x, h)
    case Sx.Wasm.Binop.shr{False{}}:
      %amount.is(h2, l2) : K.P2({Some{Sd.Word.shr_by(64n, _, H.W64(h1, l1))} == Some{El.word(x)} : Maybe<&2, Word(64n)>}, {S.V(El.word(x)) == El.val(x) : Sx.Wasm.Value})
      %K.some.inj(El, El.w{Shr.hi(Amount(h2, l2), h1, l1), Shr.lo(Amount(h2, l2), h1, l1)}, x, h) : K.P2({Some{Sd.Word.shr_by(64n, Amount(h2, l2), H.W64(h1, l1))} == Some{El.word(_)} : Maybe<&2, Word(64n)>}, {S.V(El.word(_)) == El.val(_) : Sx.Wasm.Value})
      (some.eq(Sd.Word.shr_by(64n, Amount(h2, l2), H.W64(h1, l1)), H.W64(Shr.hi(Amount(h2, l2), h1, l1), Shr.lo(Amount(h2, l2), h1, l1)), shr(Amount(h2, l2), h1, l1)), {==})
    case Sx.Wasm.Binop.rotl{}:
      K.none.some(El, K.P2({Ex.Wasm.ibinop(64n, Sx.Wasm.Binop.rotl{}, H.W64(h1, l1), H.W64(h2, l2)) == Some{El.word(x)} : Maybe<&2, Word(64n)>}, {S.V(El.word(x)) == El.val(x) : Sx.Wasm.Value}), x, h)
    case Sx.Wasm.Binop.rotr{}:
      K.none.some(El, K.P2({Ex.Wasm.ibinop(64n, Sx.Wasm.Binop.rotr{}, H.W64(h1, l1), H.W64(h2, l2)) == Some{El.word(x)} : Maybe<&2, Word(64n)>}, {S.V(El.word(x)) == El.val(x) : Sx.Wasm.Value}), x, h)
    case Sx.Wasm.Binop.fdiv{}:
      K.none.some(El, K.P2({Ex.Wasm.ibinop(64n, Sx.Wasm.Binop.fdiv{}, H.W64(h1, l1), H.W64(h2, l2)) == Some{El.word(x)} : Maybe<&2, Word(64n)>}, {S.V(El.word(x)) == El.val(x) : Sx.Wasm.Value}), x, h)
    case Sx.Wasm.Binop.min{}:
      K.none.some(El, K.P2({Ex.Wasm.ibinop(64n, Sx.Wasm.Binop.min{}, H.W64(h1, l1), H.W64(h2, l2)) == Some{El.word(x)} : Maybe<&2, Word(64n)>}, {S.V(El.word(x)) == El.val(x) : Sx.Wasm.Value}), x, h)
    case Sx.Wasm.Binop.max{}:
      K.none.some(El, K.P2({Ex.Wasm.ibinop(64n, Sx.Wasm.Binop.max{}, H.W64(h1, l1), H.W64(h2, l2)) == Some{El.word(x)} : Maybe<&2, Word(64n)>}, {S.V(El.word(x)) == El.val(x) : Sx.Wasm.Value}), x, h)
    case Sx.Wasm.Binop.copysign{}:
      K.none.some(El, K.P2({Ex.Wasm.ibinop(64n, Sx.Wasm.Binop.copysign{}, H.W64(h1, l1), H.W64(h2, l2)) == Some{El.word(x)} : Maybe<&2, Word(64n)>}, {S.V(El.word(x)) == El.val(x) : Sx.Wasm.Value}), x, h)

def ge.lt(c: Cmp) -> {Cmp.is_ge(c) == Bool.not(Cmp.is_lt(c)) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def rel.of(o: Sx.Wasm.Relop, +h1: U32, +l1: U32, +h2: U32, +l2: U32) -> {Ex.Wasm.irelop(64n, o, H.W64(h1, l1), H.W64(h2, l2)) == Rel.exec(o, h1, l1, h2, l2) : Bool}:
  match o:
    case Sx.Wasm.Relop.eq{}:
      H.is_eq(h1, l1, h2, l2)
    case Sx.Wasm.Relop.ne{}:
      {==}
    case Sx.Wasm.Relop.lt{True{}}:
      {==}
    case Sx.Wasm.Relop.lt{False{}}:
      H.is_lt(h1, l1, h2, l2)
    case Sx.Wasm.Relop.gt{True{}}:
      {==}
    case Sx.Wasm.Relop.gt{False{}}:
      {==}
    case Sx.Wasm.Relop.le{True{}}:
      {==}
    case Sx.Wasm.Relop.le{False{}}:
      {==}
    case Sx.Wasm.Relop.ge{True{}}:
      {==}
    case Sx.Wasm.Relop.ge{False{}}:
      %H.is_lt(h1, l1, h2, l2) : {In.Int.is_ge_u(64n, H.W64(h1, l1), H.W64(h2, l2)) == Bool.not(_) : Bool}
      ge.lt(Word.cmp(64n, H.W64(h1, l1), H.W64(h2, l2)))
    case Sx.Wasm.Relop.flt{}:
      {==}
    case Sx.Wasm.Relop.fgt{}:
      {==}
    case Sx.Wasm.Relop.fle{}:
      {==}
    case Sx.Wasm.Relop.fge{}:
      {==}

def and.one(x: U32) -> {U32.and(x, 1) == Bool.to_u32(Bit(x)) : U32}:
  match x:
    case U32{WCon{True{}, +t}}:
      Equal.cong(Word(31n), U32, w => U32{WCon{True{}, w}}, Word.and(31n, t, Word.zero(31n)), Word.zero(31n), W.and.zero(31n, t))
    case U32{WCon{False{}, +t}}:
      Equal.cong(Word(31n), U32, w => U32{WCon{False{}, w}}, Word.and(31n, t, Word.zero(31n)), Word.zero(31n), W.and.zero(31n, t))

def u32.eq(a: U32, b: U32, h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, w => U32{w}, x, y, W.eq.word(32n, x, y, W.is_eq.cmp(Word.cmp(32n, x, y), h)))

def and.of(c: Bool, +x: U32, +y: U32, h: {U32.is_eq(y, 1) == c : Bool}) -> {S.I(U32.and(x, y)) == El.val(Bool.pick(El, c, El.t{Bit(x)}, El.u{U32.and(x, y)})) : Sx.Wasm.Value}:
  match c:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(U32, y, 1, u32.eq(y, 1, h)) : {S.I(U32.and(x, _)) == S.T(Bit(x)) : Sx.Wasm.Value}
      Equal.cong(U32, Sx.Wasm.Value, u => S.I(u), U32.and(x, 1), Bool.to_u32(Bit(x)), and.one(x))

def mul.of(x: U32, y: U32) -> {Ex.Wasm.op(Sx.Wasm.Binop.mul{}, x, y) == Some{U32.mul(x, y)} : Maybe<&2, U32>}:
  match x y:
    case U32{_} U32{_}:
      {==}

def bin32.of(o: Sx.Wasm.Binop, +x: U32, +y: U32, +z: El, h: {Bin32.exec(o, x, y) == Some{z} : Maybe<&2, El>}) ->
  Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(o, x, y) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>:
  match o:
    case Sx.Wasm.Binop.add{}:
      %K.some.inj(El, El.u{U32.add(x, y)}, z, h) : Sigma<&2, &2, U32, u => K.P2({Some{U32.add(x, y)} == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(_) : Sx.Wasm.Value})>
      (U32.add(x, y), ({==}, {==}))
    case Sx.Wasm.Binop.sub{}:
      %K.some.inj(El, El.u{U32.sub(x, y)}, z, h) : Sigma<&2, &2, U32, u => K.P2({Some{U32.sub(x, y)} == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(_) : Sx.Wasm.Value})>
      (U32.sub(x, y), ({==}, {==}))
    case Sx.Wasm.Binop.mul{}:
      %K.some.inj(El, El.u{U32.mul(x, y)}, z, h) : Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.mul{}, x, y) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(_) : Sx.Wasm.Value})>
      (U32.mul(x, y), (mul.of(x, y), {==}))
    case Sx.Wasm.Binop.div{True{}}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.div{True{}}, x, y) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)
    case Sx.Wasm.Binop.div{False{}}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.div{False{}}, x, y) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)
    case Sx.Wasm.Binop.rem{True{}}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.rem{True{}}, x, y) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)
    case Sx.Wasm.Binop.rem{False{}}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.rem{False{}}, x, y) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)
    case Sx.Wasm.Binop.and{}:
      %K.some.inj(El, Bool.pick(El, U32.is_eq(y, 1), El.t{Bit(x)}, El.u{U32.and(x, y)}), z, h) : Sigma<&2, &2, U32, u => K.P2({Some{U32.and(x, y)} == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(_) : Sx.Wasm.Value})>
      (U32.and(x, y), ({==}, and.of(U32.is_eq(y, 1), x, y, {==})))
    case Sx.Wasm.Binop.or{}:
      %K.some.inj(El, El.u{U32.or(x, y)}, z, h) : Sigma<&2, &2, U32, u => K.P2({Some{U32.or(x, y)} == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(_) : Sx.Wasm.Value})>
      (U32.or(x, y), ({==}, {==}))
    case Sx.Wasm.Binop.xor{}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.xor{}, x, y) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)
    case Sx.Wasm.Binop.shl{}:
      %K.some.inj(El, El.u{U32.shln(x, U32.to_nat(U32.and(y, 31)))}, z, h) : Sigma<&2, &2, U32, u => K.P2({Some{U32.shln(x, U32.to_nat(U32.and(y, 31)))} == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(_) : Sx.Wasm.Value})>
      (U32.shln(x, U32.to_nat(U32.and(y, 31))), ({==}, {==}))
    case Sx.Wasm.Binop.shr{True{}}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.shr{True{}}, x, y) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)
    case Sx.Wasm.Binop.shr{False{}}:
      %K.some.inj(El, El.u{U32.shrn(x, U32.to_nat(U32.and(y, 31)))}, z, h) : Sigma<&2, &2, U32, u => K.P2({Some{U32.shrn(x, U32.to_nat(U32.and(y, 31)))} == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(_) : Sx.Wasm.Value})>
      (U32.shrn(x, U32.to_nat(U32.and(y, 31))), ({==}, {==}))
    case Sx.Wasm.Binop.rotl{}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.rotl{}, x, y) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)
    case Sx.Wasm.Binop.rotr{}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.rotr{}, x, y) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)
    case Sx.Wasm.Binop.fdiv{}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.fdiv{}, x, y) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)
    case Sx.Wasm.Binop.min{}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.min{}, x, y) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)
    case Sx.Wasm.Binop.max{}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.max{}, x, y) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)
    case Sx.Wasm.Binop.copysign{}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.copysign{}, x, y) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)

def tests.of(o: Sx.Wasm.Binop, +a: Bool, +b: Bool, +z: El, h: {Tests.exec(o, a, b) == Some{z} : Maybe<&2, El>}) ->
  Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(o, Bool.to_u32(a), Bool.to_u32(b)) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>:
  match o:
    case Sx.Wasm.Binop.add{}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.add{}, Bool.to_u32(a), Bool.to_u32(b)) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)
    case Sx.Wasm.Binop.sub{}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.sub{}, Bool.to_u32(a), Bool.to_u32(b)) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)
    case Sx.Wasm.Binop.mul{}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.mul{}, Bool.to_u32(a), Bool.to_u32(b)) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)
    case Sx.Wasm.Binop.div{True{}}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.div{True{}}, Bool.to_u32(a), Bool.to_u32(b)) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)
    case Sx.Wasm.Binop.div{False{}}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.div{False{}}, Bool.to_u32(a), Bool.to_u32(b)) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)
    case Sx.Wasm.Binop.rem{True{}}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.rem{True{}}, Bool.to_u32(a), Bool.to_u32(b)) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)
    case Sx.Wasm.Binop.rem{False{}}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.rem{False{}}, Bool.to_u32(a), Bool.to_u32(b)) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)
    case Sx.Wasm.Binop.and{}:
      %K.some.inj(El, El.t{Bool.and(a, b)}, z, h) : Sigma<&2, &2, U32, u => K.P2({Some{U32.and(Bool.to_u32(a), Bool.to_u32(b))} == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(_) : Sx.Wasm.Value})>
      (U32.and(Bool.to_u32(a), Bool.to_u32(b)), ({==}, Equal.cong(U32, Sx.Wasm.Value, u => S.I(u), U32.and(Bool.to_u32(a), Bool.to_u32(b)), Bool.to_u32(Bool.and(a, b)), S.both(a, b))))
    case Sx.Wasm.Binop.or{}:
      %K.some.inj(El, El.t{Bool.or(a, b)}, z, h) : Sigma<&2, &2, U32, u => K.P2({Some{U32.or(Bool.to_u32(a), Bool.to_u32(b))} == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(_) : Sx.Wasm.Value})>
      (U32.or(Bool.to_u32(a), Bool.to_u32(b)), ({==}, Equal.cong(U32, Sx.Wasm.Value, u => S.I(u), U32.or(Bool.to_u32(a), Bool.to_u32(b)), Bool.to_u32(Bool.or(a, b)), S.either(a, b))))
    case Sx.Wasm.Binop.xor{}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.xor{}, Bool.to_u32(a), Bool.to_u32(b)) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)
    case Sx.Wasm.Binop.shl{}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.shl{}, Bool.to_u32(a), Bool.to_u32(b)) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)
    case Sx.Wasm.Binop.shr{True{}}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.shr{True{}}, Bool.to_u32(a), Bool.to_u32(b)) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)
    case Sx.Wasm.Binop.shr{False{}}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.shr{False{}}, Bool.to_u32(a), Bool.to_u32(b)) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)
    case Sx.Wasm.Binop.rotl{}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.rotl{}, Bool.to_u32(a), Bool.to_u32(b)) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)
    case Sx.Wasm.Binop.rotr{}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.rotr{}, Bool.to_u32(a), Bool.to_u32(b)) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)
    case Sx.Wasm.Binop.fdiv{}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.fdiv{}, Bool.to_u32(a), Bool.to_u32(b)) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)
    case Sx.Wasm.Binop.min{}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.min{}, Bool.to_u32(a), Bool.to_u32(b)) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)
    case Sx.Wasm.Binop.max{}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.max{}, Bool.to_u32(a), Bool.to_u32(b)) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)
    case Sx.Wasm.Binop.copysign{}:
      K.none.some(El, Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.copysign{}, Bool.to_u32(a), Bool.to_u32(b)) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>, z, h)

# one operation: the model gets from the stack st to st2
def Step(-fx: Ex.Wasm.Fixed, +e: S.Env, o: C.Op, +k: V.Code(), st: Els(), +base: Values(), +ls: Values(), +s: Ex.Wasm.Store, st2: Els()) -> Data:
  {R.Cfg.step(fx, S.At(e, Con{C.Op.instr(o), k}, Vals(st, base), ls, s)) == S.At(e, k, Vals(st2, base), ls, s) : R.Cfg}

def pick.word(b: Bool, -h1: U32, -l1: U32, -h2: U32, -l2: U32) -> {Bool.pick(Sx.Wasm.Value, b, S.V(H.W64(h1, l1)), S.V(H.W64(h2, l2))) == S.V(H.W64(Bool.pick(U32, b, h1, h2), Bool.pick(U32, b, l1, l2))) : Sx.Wasm.Value}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def bin.got(-p: Sx.Wasm.Binop, -h1: U32, -l1: U32, -h2: U32, -l2: U32, -x: El,
  q: K.P2({Ex.Wasm.ibinop(64n, p, H.W64(h1, l1), H.W64(h2, l2)) == Some{El.word(x)} : Maybe<&2, Word(64n)>}, {S.V(El.word(x)) == El.val(x) : Sx.Wasm.Value}),
  -fx: Ex.Wasm.Fixed, +e: S.Env, -k: V.Code(), -r: Els(), -base: Values(), -ls: Values(), +s: Ex.Wasm.Store) ->
  Step(fx, e, C.Op.bin{p}, k, Con{El.w{h2, l2}, Con{El.w{h1, l1}, r}}, base, ls, s, Con{x, r}):
  (q1, q2) = q
  %q2 : {R.Cfg.step(fx, S.At(e, Con{C.Op.instr(C.Op.bin{p}), k}, Con{S.V(H.W64(h2, l2)), Con{S.V(H.W64(h1, l1)), Vals(r, base)}}, ls, s)) == S.At(e, k, Con{_, Vals(r, base)}, ls, s) : R.Cfg}
  S.bin(fx, e, p, H.W64(h1, l1), H.W64(h2, l2), El.word(x), k, Vals(r, base), ls, s, q1)

def bin.run(m: Maybe<&2, El>, +p: Sx.Wasm.Binop, +h1: U32, +l1: U32, +h2: U32, +l2: U32, -fx: Ex.Wasm.Fixed, +e: S.Env, -k: V.Code(), +r: Els(), -base: Values(), -ls: Values(), +s: Ex.Wasm.Store, +st2: Els(),
  +q: {Bin.exec(p, h1, l1, h2, l2) == m : Maybe<&2, El>}, h: {Pushed(m, r) == Some{st2} : Maybe<&2, Els()>}) -> Step(fx, e, C.Op.bin{p}, k, Con{El.w{h2, l2}, Con{El.w{h1, l1}, r}}, base, ls, s, st2):
  match m:
    case None{}:
      K.none.some(Els(), Step(fx, e, C.Op.bin{p}, k, Con{El.w{h2, l2}, Con{El.w{h1, l1}, r}}, base, ls, s, st2), st2, h)
    case Some{+x}:
      %K.some.inj(Els(), Con{x, r}, st2, h) : Step(fx, e, C.Op.bin{p}, k, Con{El.w{h2, l2}, Con{El.w{h1, l1}, r}}, base, ls, s, _)
      bin.got(p, h1, l1, h2, l2, x, bin.of(p, h1, l1, h2, l2, x, q), fx, e, k, r, base, ls, s)

def bin32.go(-p: Sx.Wasm.Binop, -x: U32, -y: U32, -z: El, -u: U32, q: K.P2({Ex.Wasm.op(p, x, y) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value}),
  -fx: Ex.Wasm.Fixed, +e: S.Env, -k: V.Code(), -st: Values(), -ls: Values(), +s: Ex.Wasm.Store) ->
  {R.Cfg.step(fx, S.At(e, Con{C.Op.instr(C.Op.bin32{p}), k}, Con{S.I(y), Con{S.I(x), st}}, ls, s)) == S.At(e, k, Con{El.val(z), st}, ls, s) : R.Cfg}:
  (q1, q2) = q
  %q2 : {R.Cfg.step(fx, S.At(e, Con{C.Op.instr(C.Op.bin32{p}), k}, Con{S.I(y), Con{S.I(x), st}}, ls, s)) == S.At(e, k, Con{_, st}, ls, s) : R.Cfg}
  S.bin32(fx, e, p, x, y, u, k, st, ls, s, q1)

def bin32.got(-p: Sx.Wasm.Binop, -x: U32, -y: U32, -z: El, q: Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(p, x, y) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>,
  -fx: Ex.Wasm.Fixed, +e: S.Env, -k: V.Code(), -st: Values(), -ls: Values(), +s: Ex.Wasm.Store) ->
  {R.Cfg.step(fx, S.At(e, Con{C.Op.instr(C.Op.bin32{p}), k}, Con{S.I(y), Con{S.I(x), st}}, ls, s)) == S.At(e, k, Con{El.val(z), st}, ls, s) : R.Cfg}:
  (u, r) = q
  bin32.go(p, x, y, z, u, r, fx, e, k, st, ls, s)

def bin32.run(m: Maybe<&2, El>, +p: Sx.Wasm.Binop, +x: U32, +y: U32, -fx: Ex.Wasm.Fixed, +e: S.Env, -k: V.Code(), +r: Els(), -base: Values(), -ls: Values(), +s: Ex.Wasm.Store, +st2: Els(),
  +q: {Bin32.exec(p, x, y) == m : Maybe<&2, El>}, h: {Pushed(m, r) == Some{st2} : Maybe<&2, Els()>}) -> Step(fx, e, C.Op.bin32{p}, k, Con{El.u{y}, Con{El.u{x}, r}}, base, ls, s, st2):
  match m:
    case None{}:
      K.none.some(Els(), Step(fx, e, C.Op.bin32{p}, k, Con{El.u{y}, Con{El.u{x}, r}}, base, ls, s, st2), st2, h)
    case Some{+z}:
      %K.some.inj(Els(), Con{z, r}, st2, h) : Step(fx, e, C.Op.bin32{p}, k, Con{El.u{y}, Con{El.u{x}, r}}, base, ls, s, _)
      bin32.got(p, x, y, z, bin32.of(p, x, y, z, q), fx, e, k, Vals(r, base), ls, s)

def tests.run(m: Maybe<&2, El>, +p: Sx.Wasm.Binop, +a: Bool, +b: Bool, -fx: Ex.Wasm.Fixed, +e: S.Env, -k: V.Code(), +r: Els(), -base: Values(), -ls: Values(), +s: Ex.Wasm.Store, +st2: Els(),
  +q: {Tests.exec(p, a, b) == m : Maybe<&2, El>}, h: {Pushed(m, r) == Some{st2} : Maybe<&2, Els()>}) -> Step(fx, e, C.Op.bin32{p}, k, Con{El.t{b}, Con{El.t{a}, r}}, base, ls, s, st2):
  match m:
    case None{}:
      K.none.some(Els(), Step(fx, e, C.Op.bin32{p}, k, Con{El.t{b}, Con{El.t{a}, r}}, base, ls, s, st2), st2, h)
    case Some{+z}:
      %K.some.inj(Els(), Con{z, r}, st2, h) : Step(fx, e, C.Op.bin32{p}, k, Con{El.t{b}, Con{El.t{a}, r}}, base, ls, s, _)
      bin32.got(p, Bool.to_u32(a), Bool.to_u32(b), z, tests.of(p, a, b, z, q), fx, e, k, Vals(r, base), ls, s)

def op.run(o: C.Op, st: Els(), -fx: Ex.Wasm.Fixed, +e: S.Env, -k: V.Code(), -base: Values(), -ls: Values(), +s: Ex.Wasm.Store, +st2: Els(), h: {Op.exec(o, st) == Some{st2} : Maybe<&2, Els()>}) -> Step(fx, e, o, k, st, base, ls, s, st2):
  match o st:
    case C.Op.drop{} Con{+x, +r}:
      %K.some.inj(Els(), r, st2, h) : Step(fx, e, C.Op.drop{}, k, Con{x, r}, base, ls, s, _)
      S.drop(fx, e, El.val(x), k, Vals(r, base), ls, s)
    case C.Op.select{} Con{El.t{+b}, Con{El.w{+h2, +l2}, Con{El.w{+h1, +l1}, +r}}}:
      %K.some.inj(Els(), Con{El.w{Bool.pick(U32, b, h1, h2), Bool.pick(U32, b, l1, l2)}, r}, st2, h) : Step(fx, e, C.Op.select{}, k, Con{El.t{b}, Con{El.w{h2, l2}, Con{El.w{h1, l1}, r}}}, base, ls, s, _)
      %pick.word(b, h1, l1, h2, l2) : {R.Cfg.step(fx, S.At(e, Con{C.Op.instr(C.Op.select{}), k}, Vals(Con{El.t{b}, Con{El.w{h2, l2}, Con{El.w{h1, l1}, r}}}, base), ls, s)) == S.At(e, k, Con{_, Vals(r, base)}, ls, s) : R.Cfg}
      S.select(fx, e, b, S.V(H.W64(h1, l1)), S.V(H.W64(h2, l2)), k, Vals(r, base), ls, s)
    case C.Op.eqz{} Con{El.w{+h0, +l0}, +r}:
      %K.some.inj(Els(), Con{El.t{Bool.and(U32.is_zero(h0), U32.is_zero(l0))}, r}, st2, h) : Step(fx, e, C.Op.eqz{}, k, Con{El.w{h0, l0}, r}, base, ls, s, _)
      %H.is_zero(h0, l0) : {R.Cfg.step(fx, S.At(e, Con{C.Op.instr(C.Op.eqz{}), k}, Vals(Con{El.w{h0, l0}, r}, base), ls, s)) == S.At(e, k, Con{S.T(_), Vals(r, base)}, ls, s) : R.Cfg}
      S.eqz(fx, e, H.W64(h0, l0), k, Vals(r, base), ls, s)
    case C.Op.rel{+p} Con{El.w{+h2, +l2}, Con{El.w{+h1, +l1}, +r}}:
      %K.some.inj(Els(), Con{El.t{Rel.exec(p, h1, l1, h2, l2)}, r}, st2, h) : Step(fx, e, C.Op.rel{p}, k, Con{El.w{h2, l2}, Con{El.w{h1, l1}, r}}, base, ls, s, _)
      %rel.of(p, h1, l1, h2, l2) : {R.Cfg.step(fx, S.At(e, Con{C.Op.instr(C.Op.rel{p}), k}, Vals(Con{El.w{h2, l2}, Con{El.w{h1, l1}, r}}, base), ls, s)) == S.At(e, k, Con{S.T(_), Vals(r, base)}, ls, s) : R.Cfg}
      S.rel(fx, e, p, H.W64(h1, l1), H.W64(h2, l2), k, Vals(r, base), ls, s)
    case C.Op.eqz32{} Con{El.t{+b}, +r}:
      %K.some.inj(Els(), Con{El.t{Bool.not(b)}, r}, st2, h) : Step(fx, e, C.Op.eqz32{}, k, Con{El.t{b}, r}, base, ls, s, _)
      %S.zero(b) : {R.Cfg.step(fx, S.At(e, Con{C.Op.instr(C.Op.eqz32{}), k}, Vals(Con{El.t{b}, r}, base), ls, s)) == S.At(e, k, Con{S.T(_), Vals(r, base)}, ls, s) : R.Cfg}
      S.eqz32(fx, e, Bool.to_u32(b), k, Vals(r, base), ls, s)
    case C.Op.eqz32{} Con{El.u{+x}, +r}:
      %K.some.inj(Els(), Con{El.t{U32.is_zero(x)}, r}, st2, h) : Step(fx, e, C.Op.eqz32{}, k, Con{El.u{x}, r}, base, ls, s, _)
      S.eqz32(fx, e, x, k, Vals(r, base), ls, s)
    case C.Op.rel32{+p} Con{El.u{+y}, Con{El.u{+x}, +r}}:
      %K.some.inj(Els(), Con{El.t{Ex.Wasm.rel(p, x, y)}, r}, st2, h) : Step(fx, e, C.Op.rel32{p}, k, Con{El.u{y}, Con{El.u{x}, r}}, base, ls, s, _)
      S.rel32(fx, e, p, x, y, k, Vals(r, base), ls, s)
    case C.Op.un{+p} Con{El.w{+h0, +l0}, +r}:
      %K.some.inj(Els(), Con{Un.exec(p, H.W64(h0, l0)), r}, st2, h) : Step(fx, e, C.Op.un{p}, k, Con{El.w{h0, l0}, r}, base, ls, s, _)
      +x = Ex.Wasm.iunop64(p, H.W64(h0, l0))
      %Equal.sym(Word(64n), H.W64(H.hi(x), H.lo(x)), x, H.eta(x)) : {R.Cfg.step(fx, S.At(e, Con{C.Op.instr(C.Op.un{p}), k}, Vals(Con{El.w{h0, l0}, r}, base), ls, s)) == S.At(e, k, Con{S.V(_), Vals(r, base)}, ls, s) : R.Cfg}
      S.un(fx, e, p, H.W64(h0, l0), k, Vals(r, base), ls, s)
    case C.Op.wrap{} Con{El.w{+h0, +l0}, +r}:
      %K.some.inj(Els(), Con{El.u{l0}, r}, st2, h) : Step(fx, e, C.Op.wrap{}, k, Con{El.w{h0, l0}, r}, base, ls, s, _)
      %H.lo.of(h0, l0) : {R.Cfg.step(fx, S.At(e, Con{C.Op.instr(C.Op.wrap{}), k}, Vals(Con{El.w{h0, l0}, r}, base), ls, s)) == S.At(e, k, Con{S.I(_), Vals(r, base)}, ls, s) : R.Cfg}
      S.wrap(fx, e, H.W64(h0, l0), k, Vals(r, base), ls, s)
    case C.Op.extend{False{}} Con{El.u{+x}, +r}:
      %K.some.inj(Els(), Con{El.w{0, x}, r}, st2, h) : Step(fx, e, C.Op.extend{False{}}, k, Con{El.u{x}, r}, base, ls, s, _)
      S.extend(fx, e, x, k, Vals(r, base), ls, s)
    case C.Op.extend{False{}} Con{El.t{+b}, +r}:
      %K.some.inj(Els(), Con{El.w{0, Bool.to_u32(b)}, r}, st2, h) : Step(fx, e, C.Op.extend{False{}}, k, Con{El.t{b}, r}, base, ls, s, _)
      S.extend(fx, e, Bool.to_u32(b), k, Vals(r, base), ls, s)
    case C.Op.extend{True{}} Con{El.u{+x}, +r}:
      %K.some.inj(Els(), Con{El.w{Bool.pick(U32, H.sign(x), 4294967295, 0), x}, r}, st2, h) : Step(fx, e, C.Op.extend{True{}}, k, Con{El.u{x}, r}, base, ls, s, _)
      S.extend_s(fx, e, x, k, Vals(r, base), ls, s)
    case C.Op.bin{+p} Con{El.w{+h2, +l2}, Con{El.w{+h1, +l1}, +r}}:
      bin.run(Bin.exec(p, h1, l1, h2, l2), p, h1, l1, h2, l2, fx, e, k, r, base, ls, s, st2, {==}, h)
    case C.Op.bin32{+p} Con{El.u{+y}, Con{El.u{+x}, +r}}:
      bin32.run(Bin32.exec(p, x, y), p, x, y, fx, e, k, r, base, ls, s, st2, {==}, h)
    case C.Op.bin32{+p} Con{El.t{+b}, Con{El.t{+a}, +r}}:
      tests.run(Tests.exec(p, a, b), p, a, b, fx, e, k, r, base, ls, s, st2, {==}, h)
    case C.Op.drop{} Nil{}:
      K.none.some(Els(), Step(fx, e, C.Op.drop{}, k, Nil{}, base, ls, s, st2), st2, h)
    case C.Op.select{} Nil{}:
      K.none.some(Els(), Step(fx, e, C.Op.select{}, k, Nil{}, base, ls, s, st2), st2, h)
    case C.Op.select{} Con{El.w{+h1, +l1}, +r}:
      K.none.some(Els(), Step(fx, e, C.Op.select{}, k, Con{El.w{h1, l1}, r}, base, ls, s, st2), st2, h)
    case C.Op.select{} Con{El.u{+x1}, +r}:
      K.none.some(Els(), Step(fx, e, C.Op.select{}, k, Con{El.u{x1}, r}, base, ls, s, st2), st2, h)
    case C.Op.select{} Con{El.t{+b1}, Nil{}}:
      K.none.some(Els(), Step(fx, e, C.Op.select{}, k, Con{El.t{b1}, Nil{}}, base, ls, s, st2), st2, h)
    case C.Op.select{} Con{El.t{+b1}, Con{El.w{+h2, +l2}, Nil{}}}:
      K.none.some(Els(), Step(fx, e, C.Op.select{}, k, Con{El.t{b1}, Con{El.w{h2, l2}, Nil{}}}, base, ls, s, st2), st2, h)
    case C.Op.select{} Con{El.t{+b1}, Con{El.w{+h2, +l2}, Con{El.u{+x3}, +r}}}:
      K.none.some(Els(), Step(fx, e, C.Op.select{}, k, Con{El.t{b1}, Con{El.w{h2, l2}, Con{El.u{x3}, r}}}, base, ls, s, st2), st2, h)
    case C.Op.select{} Con{El.t{+b1}, Con{El.w{+h2, +l2}, Con{El.t{+b3}, +r}}}:
      K.none.some(Els(), Step(fx, e, C.Op.select{}, k, Con{El.t{b1}, Con{El.w{h2, l2}, Con{El.t{b3}, r}}}, base, ls, s, st2), st2, h)
    case C.Op.select{} Con{El.t{+b1}, Con{El.u{+x2}, +r}}:
      K.none.some(Els(), Step(fx, e, C.Op.select{}, k, Con{El.t{b1}, Con{El.u{x2}, r}}, base, ls, s, st2), st2, h)
    case C.Op.select{} Con{El.t{+b1}, Con{El.t{+b2}, +r}}:
      K.none.some(Els(), Step(fx, e, C.Op.select{}, k, Con{El.t{b1}, Con{El.t{b2}, r}}, base, ls, s, st2), st2, h)
    case C.Op.eqz{} Nil{}:
      K.none.some(Els(), Step(fx, e, C.Op.eqz{}, k, Nil{}, base, ls, s, st2), st2, h)
    case C.Op.eqz{} Con{El.u{+x1}, +r}:
      K.none.some(Els(), Step(fx, e, C.Op.eqz{}, k, Con{El.u{x1}, r}, base, ls, s, st2), st2, h)
    case C.Op.eqz{} Con{El.t{+b1}, +r}:
      K.none.some(Els(), Step(fx, e, C.Op.eqz{}, k, Con{El.t{b1}, r}, base, ls, s, st2), st2, h)
    case C.Op.rel{+p} Nil{}:
      K.none.some(Els(), Step(fx, e, C.Op.rel{p}, k, Nil{}, base, ls, s, st2), st2, h)
    case C.Op.rel{+p} Con{El.w{+h1, +l1}, Nil{}}:
      K.none.some(Els(), Step(fx, e, C.Op.rel{p}, k, Con{El.w{h1, l1}, Nil{}}, base, ls, s, st2), st2, h)
    case C.Op.rel{+p} Con{El.w{+h1, +l1}, Con{El.u{+x2}, +r}}:
      K.none.some(Els(), Step(fx, e, C.Op.rel{p}, k, Con{El.w{h1, l1}, Con{El.u{x2}, r}}, base, ls, s, st2), st2, h)
    case C.Op.rel{+p} Con{El.w{+h1, +l1}, Con{El.t{+b2}, +r}}:
      K.none.some(Els(), Step(fx, e, C.Op.rel{p}, k, Con{El.w{h1, l1}, Con{El.t{b2}, r}}, base, ls, s, st2), st2, h)
    case C.Op.rel{+p} Con{El.u{+x1}, +r}:
      K.none.some(Els(), Step(fx, e, C.Op.rel{p}, k, Con{El.u{x1}, r}, base, ls, s, st2), st2, h)
    case C.Op.rel{+p} Con{El.t{+b1}, +r}:
      K.none.some(Els(), Step(fx, e, C.Op.rel{p}, k, Con{El.t{b1}, r}, base, ls, s, st2), st2, h)
    case C.Op.eqz32{} Nil{}:
      K.none.some(Els(), Step(fx, e, C.Op.eqz32{}, k, Nil{}, base, ls, s, st2), st2, h)
    case C.Op.eqz32{} Con{El.w{+h1, +l1}, +r}:
      K.none.some(Els(), Step(fx, e, C.Op.eqz32{}, k, Con{El.w{h1, l1}, r}, base, ls, s, st2), st2, h)
    case C.Op.rel32{+p} Nil{}:
      K.none.some(Els(), Step(fx, e, C.Op.rel32{p}, k, Nil{}, base, ls, s, st2), st2, h)
    case C.Op.rel32{+p} Con{El.w{+h1, +l1}, +r}:
      K.none.some(Els(), Step(fx, e, C.Op.rel32{p}, k, Con{El.w{h1, l1}, r}, base, ls, s, st2), st2, h)
    case C.Op.rel32{+p} Con{El.u{+x1}, Nil{}}:
      K.none.some(Els(), Step(fx, e, C.Op.rel32{p}, k, Con{El.u{x1}, Nil{}}, base, ls, s, st2), st2, h)
    case C.Op.rel32{+p} Con{El.u{+x1}, Con{El.w{+h2, +l2}, +r}}:
      K.none.some(Els(), Step(fx, e, C.Op.rel32{p}, k, Con{El.u{x1}, Con{El.w{h2, l2}, r}}, base, ls, s, st2), st2, h)
    case C.Op.rel32{+p} Con{El.u{+x1}, Con{El.t{+b2}, +r}}:
      K.none.some(Els(), Step(fx, e, C.Op.rel32{p}, k, Con{El.u{x1}, Con{El.t{b2}, r}}, base, ls, s, st2), st2, h)
    case C.Op.rel32{+p} Con{El.t{+b1}, +r}:
      K.none.some(Els(), Step(fx, e, C.Op.rel32{p}, k, Con{El.t{b1}, r}, base, ls, s, st2), st2, h)
    case C.Op.wrap{} Nil{}:
      K.none.some(Els(), Step(fx, e, C.Op.wrap{}, k, Nil{}, base, ls, s, st2), st2, h)
    case C.Op.wrap{} Con{El.u{+x1}, +r}:
      K.none.some(Els(), Step(fx, e, C.Op.wrap{}, k, Con{El.u{x1}, r}, base, ls, s, st2), st2, h)
    case C.Op.wrap{} Con{El.t{+b1}, +r}:
      K.none.some(Els(), Step(fx, e, C.Op.wrap{}, k, Con{El.t{b1}, r}, base, ls, s, st2), st2, h)
    case C.Op.extend{False{}} Nil{}:
      K.none.some(Els(), Step(fx, e, C.Op.extend{False{}}, k, Nil{}, base, ls, s, st2), st2, h)
    case C.Op.extend{False{}} Con{El.w{+h1, +l1}, +r}:
      K.none.some(Els(), Step(fx, e, C.Op.extend{False{}}, k, Con{El.w{h1, l1}, r}, base, ls, s, st2), st2, h)
    case C.Op.extend{True{}} Nil{}:
      K.none.some(Els(), Step(fx, e, C.Op.extend{True{}}, k, Nil{}, base, ls, s, st2), st2, h)
    case C.Op.extend{True{}} Con{El.w{+h1, +l1}, +r}:
      K.none.some(Els(), Step(fx, e, C.Op.extend{True{}}, k, Con{El.w{h1, l1}, r}, base, ls, s, st2), st2, h)
    case C.Op.extend{True{}} Con{El.t{+b1}, +r}:
      K.none.some(Els(), Step(fx, e, C.Op.extend{True{}}, k, Con{El.t{b1}, r}, base, ls, s, st2), st2, h)
    case C.Op.bin{+p} Nil{}:
      K.none.some(Els(), Step(fx, e, C.Op.bin{p}, k, Nil{}, base, ls, s, st2), st2, h)
    case C.Op.bin{+p} Con{El.w{+h1, +l1}, Nil{}}:
      K.none.some(Els(), Step(fx, e, C.Op.bin{p}, k, Con{El.w{h1, l1}, Nil{}}, base, ls, s, st2), st2, h)
    case C.Op.bin{+p} Con{El.w{+h1, +l1}, Con{El.u{+x2}, +r}}:
      K.none.some(Els(), Step(fx, e, C.Op.bin{p}, k, Con{El.w{h1, l1}, Con{El.u{x2}, r}}, base, ls, s, st2), st2, h)
    case C.Op.bin{+p} Con{El.w{+h1, +l1}, Con{El.t{+b2}, +r}}:
      K.none.some(Els(), Step(fx, e, C.Op.bin{p}, k, Con{El.w{h1, l1}, Con{El.t{b2}, r}}, base, ls, s, st2), st2, h)
    case C.Op.bin{+p} Con{El.u{+x1}, +r}:
      K.none.some(Els(), Step(fx, e, C.Op.bin{p}, k, Con{El.u{x1}, r}, base, ls, s, st2), st2, h)
    case C.Op.bin{+p} Con{El.t{+b1}, +r}:
      K.none.some(Els(), Step(fx, e, C.Op.bin{p}, k, Con{El.t{b1}, r}, base, ls, s, st2), st2, h)
    case C.Op.bin32{+p} Nil{}:
      K.none.some(Els(), Step(fx, e, C.Op.bin32{p}, k, Nil{}, base, ls, s, st2), st2, h)
    case C.Op.bin32{+p} Con{El.w{+h1, +l1}, +r}:
      K.none.some(Els(), Step(fx, e, C.Op.bin32{p}, k, Con{El.w{h1, l1}, r}, base, ls, s, st2), st2, h)
    case C.Op.bin32{+p} Con{El.u{+x1}, Nil{}}:
      K.none.some(Els(), Step(fx, e, C.Op.bin32{p}, k, Con{El.u{x1}, Nil{}}, base, ls, s, st2), st2, h)
    case C.Op.bin32{+p} Con{El.u{+x1}, Con{El.w{+h2, +l2}, +r}}:
      K.none.some(Els(), Step(fx, e, C.Op.bin32{p}, k, Con{El.u{x1}, Con{El.w{h2, l2}, r}}, base, ls, s, st2), st2, h)
    case C.Op.bin32{+p} Con{El.u{+x1}, Con{El.t{+b2}, +r}}:
      K.none.some(Els(), Step(fx, e, C.Op.bin32{p}, k, Con{El.u{x1}, Con{El.t{b2}, r}}, base, ls, s, st2), st2, h)
    case C.Op.bin32{+p} Con{El.t{+b1}, Nil{}}:
      K.none.some(Els(), Step(fx, e, C.Op.bin32{p}, k, Con{El.t{b1}, Nil{}}, base, ls, s, st2), st2, h)
    case C.Op.bin32{+p} Con{El.t{+b1}, Con{El.w{+h2, +l2}, +r}}:
      K.none.some(Els(), Step(fx, e, C.Op.bin32{p}, k, Con{El.t{b1}, Con{El.w{h2, l2}, r}}, base, ls, s, st2), st2, h)
    case C.Op.bin32{+p} Con{El.t{+b1}, Con{El.u{+x2}, +r}}:
      K.none.some(Els(), Step(fx, e, C.Op.bin32{p}, k, Con{El.t{b1}, Con{El.u{x2}, r}}, base, ls, s, st2), st2, h)
    case C.Op.un{+p} Nil{}:
      K.none.some(Els(), Step(fx, e, C.Op.un{p}, k, Nil{}, base, ls, s, st2), st2, h)
    case C.Op.un{+p} Con{El.u{+x1}, +r}:
      K.none.some(Els(), Step(fx, e, C.Op.un{p}, k, Con{El.u{x1}, r}, base, ls, s, st2), st2, h)
    case C.Op.un{+p} Con{El.t{+x1}, +r}:
      K.none.some(Els(), Step(fx, e, C.Op.un{p}, k, Con{El.t{x1}, r}, base, ls, s, st2), st2, h)
    case C.Op.unreachable{} +r:
      K.none.some(Els(), Step(fx, e, C.Op.unreachable{}, k, r, base, ls, s, st2), st2, h)
    case C.Op.return{} +r:
      K.none.some(Els(), Step(fx, e, C.Op.return{}, k, r, base, ls, s, st2), st2, h)

# Fragments
# ---------

type Fr is Data:
  # an operation or a constant
  Fr.as{x: C.As}
  # the local t, as a word
  Fr.get{}
  Fr.tee{}
  Fr.set{}
  # if with one result
  Fr.if{a: List<&2, Fr>, b: List<&2, Fr>}
  # an operation on floats, with the local t
  Fr.flo{o: F32.Flo}

# the code fs with the local t, then ws
def Fr.put(+t: U32, fs: List<&2, Fr>, ws: List<&2, C.As>) -> List<&2, C.As>:
  match fs:
    case Nil{}:
      ws
    case Con{Fr.as{x}, rest}:
      Con{x, Fr.put(t, rest, ws)}
    case Con{Fr.get{}, rest}:
      Con{C.As.get{t}, Fr.put(t, rest, ws)}
    case Con{Fr.tee{}, rest}:
      Con{C.As.tee{t}, Fr.put(t, rest, ws)}
    case Con{Fr.set{}, rest}:
      Con{C.As.set{t}, Fr.put(t, rest, ws)}
    case Con{Fr.if{a, b}, rest}:
      Con{C.As.if{Fr.put(t, a, Nil{}), Fr.put(t, b, Nil{})}, Fr.put(t, rest, ws)}
    case Con{Fr.flo{o}, rest}:
      Con{C.As.flo{o, t}, Fr.put(t, rest, ws)}

# the stack, and the word in the local t
type Mc is Data:
  Mc{st: List<&2, El>, hi: U32, lo: U32}

def Mask.hi(m: C.Mask) -> U32:
  match m:
    case C.Mask.no_data{}:
      4294967215
    case C.Mask.no_u{}:
      4294967231
    case _:
      4294967295

def Mask.lo(m: C.Mask) -> U32:
  match m:
    case C.Mask.ones{}:
      4294967295
    case C.Mask.aligned{}:
      4294967288
    case C.Mask.no_u{}:
      4294967295
    case _:
      0

def Then.st(r: Maybe<&2, Els()>, more: Els() -> Maybe<&2, Mc>) -> Maybe<&2, Mc>:
  match r:
    case Some{st}:
      more(st)
    case None{}:
      None{}

def Then.mc(r: Maybe<&2, Mc>, more: Els() -> U32 -> U32 -> Maybe<&2, Mc>) -> Maybe<&2, Mc>:
  match r:
    case Some{Mc{st, hi, lo}}:
      more(st, hi, lo)
    case None{}:
      None{}

def Flo.lo(o: F32.Flo, x: U32, y: U32) -> U32:
  match x y:
    case U32{a} U32{b}:
      U32{F32.Flo.run(o, a, b)}

def Flo.done(+x: U32, st: Els()) -> Maybe<&2, Mc>:
  Some{Mc{Con{El.w{0, x}, st}, 0, x}}

# after an operation on floats of two words or one
def Flo.exec(two: Bool, o: F32.Flo, st: Els()) -> Maybe<&2, Mc>:
  match two st:
    case True{} Con{El.w{_, y}, Con{El.w{_, x}, r}}:
      Flo.done(Flo.lo(o, x, y), r)
    case False{} Con{El.w{_, +x}, r}:
      Flo.done(Flo.lo(o, x, x), r)
    case _ _:
      None{}

# run fs on the stack st, with the word hi, lo in t; None{} when it does more
# than compute
def Fr.exec(fs: List<&2, Fr>, +st: Els(), +hi: U32, +lo: U32) -> Maybe<&2, Mc>:
  match fs st:
    case Nil{} st0:
      Some{Mc{st0, hi, lo}}
    case Con{Fr.as{C.As.op{o}}, rest} st0:
      Then.st(Op.exec(o, st0), st1 => Fr.exec(rest, st1, hi, lo))
    case Con{Fr.as{C.As.i32{x}}, rest} st0:
      Fr.exec(rest, Con{El.u{x}, st0}, hi, lo)
    case Con{Fr.as{C.As.i64{h, l}}, rest} st0:
      Fr.exec(rest, Con{El.w{h, l}, st0}, hi, lo)
    case Con{Fr.as{C.As.ten{h, l}}, rest} st0:
      Fr.exec(rest, Con{El.w{h, l}, st0}, hi, lo)
    case Con{Fr.as{C.As.low{h, l}}, rest} st0:
      Fr.exec(rest, Con{El.w{h, l}, st0}, hi, lo)
    case Con{Fr.as{C.As.four{x}}, rest} st0:
      Fr.exec(rest, Con{El.w{0, x}, st0}, hi, lo)
    case Con{Fr.as{C.As.mask{+m}}, rest} st0:
      Fr.exec(rest, Con{El.w{Mask.hi(m), Mask.lo(m)}, st0}, hi, lo)
    case Con{Fr.get{}, rest} st0:
      Fr.exec(rest, Con{El.w{hi, lo}, st0}, hi, lo)
    case Con{Fr.tee{}, rest} Con{El.w{+h, +l}, st0}:
      Fr.exec(rest, Con{El.w{h, l}, st0}, h, l)
    case Con{Fr.set{}, rest} Con{El.w{+h, +l}, st0}:
      Fr.exec(rest, st0, h, l)
    case Con{Fr.if{a, b}, rest} Con{El.t{c}, +st0}:
      Then.mc(Bool.pick(Maybe<&2, Mc>, c, Fr.exec(a, st0, hi, lo), Fr.exec(b, st0, hi, lo)), st1 => h => l => Fr.exec(rest, st1, h, l))
    case Con{Fr.flo{+o}, rest} st0:
      Then.mc(Flo.exec(F32.Flo.is_two(o), o, st0), st1 => h => l => Fr.exec(rest, st1, h, l))
    case _ _:
      None{}

# The model on a fragment
# -----------------------

def put(+ls: Values(), +t: U32, v: Sx.Wasm.Value) -> Values():
  Lc.put(ls, t, v)

def InLocals(t: U32, ls: Values()) -> Data:
  Lc.InLocals(t, ls)

# a run before the code xs, with the stack st on base, and hi, lo in the local t
# of ls
def Pos(e: S.Env, xs: List<&2, C.As>, st: Els(), base: Values(), +ls: Values(), +t: U32, hi: U32, lo: U32, s: Ex.Wasm.Store) -> R.Cfg:
  S.At(e, C.As.code(xs, Nil{}), Vals(st, base), put(ls, t, S.V(H.W64(hi, lo))), s)

def Done(m: Mc, e: S.Env, xs: List<&2, C.As>, base: Values(), +ls: Values(), +t: U32, s: Ex.Wasm.Store) -> R.Cfg:
  match m:
    case Mc{st, hi, lo}:
      Pos(e, xs, st, base, ls, t, hi, lo, s)

def Env.block(e: S.Env, k: V.Code(), st: Values()) -> S.Env:
  S.Env.in(e, 1n, k, Nat.sub(List.length(&2, Sx.Wasm.Value, st), 0n))

# it gets from the code xs to ws, with the cost of xs and ws
def Gets(-fx: Ex.Wasm.Fixed, -e: S.Env, -xs: List<&2, C.As>, -st: Els(), -base: Values(), -ls: Values(), -t: U32, -hi: U32, -lo: U32, -s: Ex.Wasm.Store, -m: Mc, -ws: List<&2, C.As>, -z: Nat) -> Data:
  R.Goes(fx, Pos(e, xs, st, base, ls, t, hi, lo, s), Done(m, e, ws, base, ls, t, s), Co.Cost(xs, z), Co.Cost(ws, z))

def st.run(m: Maybe<&2, Els()>, o: C.Op, +rest: List<&2, Fr>, +fx: Ex.Wasm.Fixed, +e: S.Env, +t: U32, +ws: List<&2, C.As>, +st: Els(), +base: Values(), +ls: Values(), +hi: U32, +lo: U32, +s: Ex.Wasm.Store, +m2: Mc, +z: Nat,
  +q: {Op.exec(o, st) == m : Maybe<&2, Els()>}, eq: {Then.st(m, st1 => Fr.exec(rest, st1, hi, lo)) == Some{m2} : Maybe<&2, Mc>},
  ih: @st1: Els() -> @d: {Fr.exec(rest, st1, hi, lo) == Some{m2} : Maybe<&2, Mc>} -> Gets(fx, e, Fr.put(t, rest, ws), st1, base, ls, t, hi, lo, s, m2, ws, z)) ->
  Gets(fx, e, Con{C.As.op{o}, Fr.put(t, rest, ws)}, st, base, ls, t, hi, lo, s, m2, ws, z):
  match m:
    case Some{+st1}:
      R.then(fx, Pos(e, Con{C.As.op{o}, Fr.put(t, rest, ws)}, st, base, ls, t, hi, lo, s), Pos(e, Fr.put(t, rest, ws), st1, base, ls, t, hi, lo, s), Done(m2, e, ws, base, ls, t, s), Co.Cost(Fr.put(t, rest, ws), z), Co.Cost(ws, z),
        op.run(o, st, fx, e, C.As.code(Fr.put(t, rest, ws), Nil{}), base, put(ls, t, S.V(H.W64(hi, lo))), s, st1, q), ih(st1, eq))
    case None{}:
      K.none.some(Mc, Gets(fx, e, Con{C.As.op{o}, Fr.put(t, rest, ws)}, st, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)

# a branch xs of an if, that gets to the end of its block with the stack and the local m1;
# then the rest. j: the cost of the other branch
def branch(+xs: List<&2, C.As>, +rest: List<&2, Fr>, +fx: Ex.Wasm.Fixed, +e: S.Env, +t: U32, +ws: List<&2, C.As>, +st: Els(), +base: Values(), +ls: Values(), +hi: U32, +lo: U32, +s: Ex.Wasm.Store, +m2: Mc, +z: Nat, +j: Nat, +st1: Els(), +h1: U32, +l1: U32,
  p: Gets(fx, Env.block(e, C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(st, base)), xs, st, base, ls, t, hi, lo, s, Mc{st1, h1, l1}, Nil{}, z), q: Gets(fx, e, Fr.put(t, rest, ws), st1, base, ls, t, h1, l1, s, m2, ws, z)) ->
  R.Goes(fx, Pos(Env.block(e, C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(st, base)), xs, st, base, ls, t, hi, lo, s), Done(m2, e, ws, base, ls, t, s), Nat.add(Co.Cost(xs, z), Nat.add(j, Co.Cost(Fr.put(t, rest, ws), z))), Co.Cost(ws, z)):
  +k = C.As.code(Fr.put(t, rest, ws), Nil{})
  +d = Env.block(e, k, Vals(st, base))
  +w = Co.Cost(Fr.put(t, rest, ws), z)
  +r = Nat.add(j, w)
  R.trans(fx, Pos(d, xs, st, base, ls, t, hi, lo, s), Pos(e, Fr.put(t, rest, ws), st1, base, ls, t, h1, l1, s), Done(m2, e, ws, base, ls, t, s), Nat.add(Co.Cost(xs, z), r), r, Co.Cost(ws, z),
    R.block(fx, Pos(d, xs, st, base, ls, t, hi, lo, s), Pos(d, Nil{}, st1, base, ls, t, h1, l1, s), Pos(e, Fr.put(t, rest, ws), st1, base, ls, t, h1, l1, s), Co.Cost(xs, z), r, p,
      S.end(fx, e, 1n, Nat.sub(List.length(&2, Sx.Wasm.Value, Vals(st, base)), 0n), k, Vals(st1, base), put(ls, t, S.V(H.W64(h1, l1))), s)),
    R.wide(fx, Pos(e, Fr.put(t, rest, ws), st1, base, ls, t, h1, l1, s), Done(m2, e, ws, base, ls, t, s), w, Co.Cost(ws, z), r, Co.Cost(ws, z), q, Co.add.r(j, w), K.le.refl(Co.Cost(ws, z))))

# an if whose branch c gets to the end of its block, then the rest
def if.run(m: Maybe<&2, Mc>, c: Bool, +a: List<&2, Fr>, +b: List<&2, Fr>, +rest: List<&2, Fr>, +fx: Ex.Wasm.Fixed, +e: S.Env, +t: U32, +ws: List<&2, C.As>, +st: Els(), +base: Values(), +ls: Values(), +hi: U32, +lo: U32, +s: Ex.Wasm.Store, +m2: Mc, +z: Nat,
  +q: {Bool.pick(Maybe<&2, Mc>, c, Fr.exec(a, st, hi, lo), Fr.exec(b, st, hi, lo)) == m : Maybe<&2, Mc>}, eq: {Then.mc(m, st1 => h => l => Fr.exec(rest, st1, h, l)) == Some{m2} : Maybe<&2, Mc>},
  iha: @m1: Mc -> @d: {Fr.exec(a, st, hi, lo) == Some{m1} : Maybe<&2, Mc>} -> Gets(fx, Env.block(e, C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(st, base)), Fr.put(t, a, Nil{}), st, base, ls, t, hi, lo, s, m1, Nil{}, z),
  ihb: @m1: Mc -> @d: {Fr.exec(b, st, hi, lo) == Some{m1} : Maybe<&2, Mc>} -> Gets(fx, Env.block(e, C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(st, base)), Fr.put(t, b, Nil{}), st, base, ls, t, hi, lo, s, m1, Nil{}, z),
  ih: @st1: Els() -> @h: U32 -> @l: U32 -> @d: {Fr.exec(rest, st1, h, l) == Some{m2} : Maybe<&2, Mc>} -> Gets(fx, e, Fr.put(t, rest, ws), st1, base, ls, t, h, l, s, m2, ws, z)) ->
  Gets(fx, e, Con{C.As.if{Fr.put(t, a, Nil{}), Fr.put(t, b, Nil{})}, Fr.put(t, rest, ws)}, Con{El.t{c}, st}, base, ls, t, hi, lo, s, m2, ws, z):
  match m c:
    case None{} +c0:
      K.none.some(Mc, Gets(fx, e, Con{C.As.if{Fr.put(t, a, Nil{}), Fr.put(t, b, Nil{})}, Fr.put(t, rest, ws)}, Con{El.t{c0}, st}, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Some{Mc{+st1, +h1, +l1}} True{}:
      +k = C.As.code(Fr.put(t, rest, ws), Nil{})
      +ca = Co.Cost(Fr.put(t, a, Nil{}), z)
      +cb = Co.Cost(Fr.put(t, b, Nil{}), z)
      R.then(fx, Pos(e, Con{C.As.if{Fr.put(t, a, Nil{}), Fr.put(t, b, Nil{})}, Fr.put(t, rest, ws)}, Con{El.t{True{}}, st}, base, ls, t, hi, lo, s), Pos(Env.block(e, k, Vals(st, base)), Fr.put(t, a, Nil{}), st, base, ls, t, hi, lo, s), Done(m2, e, ws, base, ls, t, s),
        Nat.add(ca, Nat.add(cb, Co.Cost(Fr.put(t, rest, ws), z))), Co.Cost(ws, z),
        S.if(fx, e, True{}, C.As.code(Fr.put(t, a, Nil{}), Nil{}), C.As.code(Fr.put(t, b, Nil{}), Nil{}), k, Vals(st, base), put(ls, t, S.V(H.W64(hi, lo))), s),
        branch(Fr.put(t, a, Nil{}), rest, fx, e, t, ws, st, base, ls, hi, lo, s, m2, z, cb, st1, h1, l1, iha(Mc{st1, h1, l1}, q), ih(st1, h1, l1, eq)))
    case Some{Mc{+st1, +h1, +l1}} False{}:
      +k = C.As.code(Fr.put(t, rest, ws), Nil{})
      +ca = Co.Cost(Fr.put(t, a, Nil{}), z)
      +cb = Co.Cost(Fr.put(t, b, Nil{}), z)
      %K.add.swap(ca, cb, Co.Cost(Fr.put(t, rest, ws), z)) : R.Goes(fx, Pos(e, Con{C.As.if{Fr.put(t, a, Nil{}), Fr.put(t, b, Nil{})}, Fr.put(t, rest, ws)}, Con{El.t{False{}}, st}, base, ls, t, hi, lo, s), Done(m2, e, ws, base, ls, t, s), 1n+_, Co.Cost(ws, z))
      R.then(fx, Pos(e, Con{C.As.if{Fr.put(t, a, Nil{}), Fr.put(t, b, Nil{})}, Fr.put(t, rest, ws)}, Con{El.t{False{}}, st}, base, ls, t, hi, lo, s), Pos(Env.block(e, k, Vals(st, base)), Fr.put(t, b, Nil{}), st, base, ls, t, hi, lo, s), Done(m2, e, ws, base, ls, t, s),
        Nat.add(cb, Nat.add(ca, Co.Cost(Fr.put(t, rest, ws), z))), Co.Cost(ws, z),
        S.if(fx, e, False{}, C.As.code(Fr.put(t, a, Nil{}), Nil{}), C.As.code(Fr.put(t, b, Nil{}), Nil{}), k, Vals(st, base), put(ls, t, S.V(H.W64(hi, lo))), s),
        branch(Fr.put(t, b, Nil{}), rest, fx, e, t, ws, st, base, ls, hi, lo, s, m2, z, ca, st1, h1, l1, ihb(Mc{st1, h1, l1}, q), ih(st1, h1, l1, eq)))

# Operations on floats
# --------------------

def flo.wide(-fx: Ex.Wasm.Fixed, -c: R.Cfg, -d: R.Cfg, +j: Nat, +z: Nat, h: {Nat.is_le(j, 18n) == True{} : Bool}, p: R.Goes(fx, c, d, Nat.add(j, z), z)) -> R.Goes(fx, c, d, Nat.add(18n, z), z):
  R.wide(fx, c, d, Nat.add(j, z), z, Nat.add(18n, z), z, p, (%K.add.comm(z, j) : {Nat.is_le(_, Nat.add(18n, z)) == True{} : Bool}; %K.add.comm(z, 18n) : {Nat.is_le(Nat.add(z, j), _) == True{} : Bool}; K.le.mono(z, j, 18n, h) : {Nat.is_le(Nat.add(j, z), Nat.add(18n, z)) == True{} : Bool}), K.le.refl(z))

def flo.two(o: F32.Flo, +h1: U32, +a: Word(32n), +h2: U32, +b: Word(32n), +fx: Ex.Wasm.Fixed, +e: S.Env, +t: U32, +ws: List<&2, C.As>, +r: Els(), +base: Values(), +ls: Values(), +hi: U32, +lo: U32, +s: Ex.Wasm.Store, +z: Nat, +ht: InLocals(t, ls), h: {F32.Flo.is_two(o) == True{} : Bool}) ->
  R.Goes(fx, S.At(e, Bl.Is.code(Fo.Flo.code(o), t, C.As.code(ws, Nil{})), Con{S.V(H.W64(h2, U32{b})), Con{S.V(H.W64(h1, U32{a})), Vals(r, base)}}, put(ls, t, S.V(H.W64(hi, lo))), s), S.At(e, C.As.code(ws, Nil{}), Con{Fs.W(F32.Flo.run(o, a, b)), Vals(r, base)}, Lc.put(put(ls, t, S.V(H.W64(hi, lo))), t, Fs.W(F32.Flo.run(o, a, b))), s), Nat.add(18n, z), z):
  match o:
    case F32.Flo.add{}:
      Fs.two(fx, e, t, F32.Flo.add{}, F32.Flo.run(F32.Flo.add{}, a, b), h1, a, h2, b, C.As.code(ws, Nil{}), Vals(r, base), put(ls, t, S.V(H.W64(hi, lo))), s, z, {==}, Lc.in.put(ls, t, S.V(H.W64(hi, lo)), ht))
    case F32.Flo.sub{}:
      Fs.two(fx, e, t, F32.Flo.sub{}, F32.Flo.run(F32.Flo.sub{}, a, b), h1, a, h2, b, C.As.code(ws, Nil{}), Vals(r, base), put(ls, t, S.V(H.W64(hi, lo))), s, z, {==}, Lc.in.put(ls, t, S.V(H.W64(hi, lo)), ht))
    case F32.Flo.mul{}:
      Fs.two(fx, e, t, F32.Flo.mul{}, F32.Flo.run(F32.Flo.mul{}, a, b), h1, a, h2, b, C.As.code(ws, Nil{}), Vals(r, base), put(ls, t, S.V(H.W64(hi, lo))), s, z, {==}, Lc.in.put(ls, t, S.V(H.W64(hi, lo)), ht))
    case F32.Flo.div{}:
      Fs.two(fx, e, t, F32.Flo.div{}, F32.Flo.run(F32.Flo.div{}, a, b), h1, a, h2, b, C.As.code(ws, Nil{}), Vals(r, base), put(ls, t, S.V(H.W64(hi, lo))), s, z, {==}, Lc.in.put(ls, t, S.V(H.W64(hi, lo)), ht))
    case F32.Flo.sqrt{}:
      K.ff(R.Goes(fx, S.At(e, Bl.Is.code(Fo.Flo.code(F32.Flo.sqrt{}), t, C.As.code(ws, Nil{})), Con{S.V(H.W64(h2, U32{b})), Con{S.V(H.W64(h1, U32{a})), Vals(r, base)}}, put(ls, t, S.V(H.W64(hi, lo))), s), S.At(e, C.As.code(ws, Nil{}), Con{Fs.W(F32.Flo.run(F32.Flo.sqrt{}, a, b)), Vals(r, base)}, Lc.put(put(ls, t, S.V(H.W64(hi, lo))), t, Fs.W(F32.Flo.run(F32.Flo.sqrt{}, a, b))), s), Nat.add(18n, z), z), h)
    case F32.Flo.floor{}:
      K.ff(R.Goes(fx, S.At(e, Bl.Is.code(Fo.Flo.code(F32.Flo.floor{}), t, C.As.code(ws, Nil{})), Con{S.V(H.W64(h2, U32{b})), Con{S.V(H.W64(h1, U32{a})), Vals(r, base)}}, put(ls, t, S.V(H.W64(hi, lo))), s), S.At(e, C.As.code(ws, Nil{}), Con{Fs.W(F32.Flo.run(F32.Flo.floor{}, a, b)), Vals(r, base)}, Lc.put(put(ls, t, S.V(H.W64(hi, lo))), t, Fs.W(F32.Flo.run(F32.Flo.floor{}, a, b))), s), Nat.add(18n, z), z), h)
    case F32.Flo.ceil{}:
      K.ff(R.Goes(fx, S.At(e, Bl.Is.code(Fo.Flo.code(F32.Flo.ceil{}), t, C.As.code(ws, Nil{})), Con{S.V(H.W64(h2, U32{b})), Con{S.V(H.W64(h1, U32{a})), Vals(r, base)}}, put(ls, t, S.V(H.W64(hi, lo))), s), S.At(e, C.As.code(ws, Nil{}), Con{Fs.W(F32.Flo.run(F32.Flo.ceil{}, a, b)), Vals(r, base)}, Lc.put(put(ls, t, S.V(H.W64(hi, lo))), t, Fs.W(F32.Flo.run(F32.Flo.ceil{}, a, b))), s), Nat.add(18n, z), z), h)
    case F32.Flo.trunc{}:
      K.ff(R.Goes(fx, S.At(e, Bl.Is.code(Fo.Flo.code(F32.Flo.trunc{}), t, C.As.code(ws, Nil{})), Con{S.V(H.W64(h2, U32{b})), Con{S.V(H.W64(h1, U32{a})), Vals(r, base)}}, put(ls, t, S.V(H.W64(hi, lo))), s), S.At(e, C.As.code(ws, Nil{}), Con{Fs.W(F32.Flo.run(F32.Flo.trunc{}, a, b)), Vals(r, base)}, Lc.put(put(ls, t, S.V(H.W64(hi, lo))), t, Fs.W(F32.Flo.run(F32.Flo.trunc{}, a, b))), s), Nat.add(18n, z), z), h)
    case F32.Flo.convert{}:
      K.ff(R.Goes(fx, S.At(e, Bl.Is.code(Fo.Flo.code(F32.Flo.convert{}), t, C.As.code(ws, Nil{})), Con{S.V(H.W64(h2, U32{b})), Con{S.V(H.W64(h1, U32{a})), Vals(r, base)}}, put(ls, t, S.V(H.W64(hi, lo))), s), S.At(e, C.As.code(ws, Nil{}), Con{Fs.W(F32.Flo.run(F32.Flo.convert{}, a, b)), Vals(r, base)}, Lc.put(put(ls, t, S.V(H.W64(hi, lo))), t, Fs.W(F32.Flo.run(F32.Flo.convert{}, a, b))), s), Nat.add(18n, z), z), h)

def flo.one(o: F32.Flo, +h1: U32, +a: Word(32n), +fx: Ex.Wasm.Fixed, +e: S.Env, +t: U32, +ws: List<&2, C.As>, +r: Els(), +base: Values(), +ls: Values(), +hi: U32, +lo: U32, +s: Ex.Wasm.Store, +z: Nat, +ht: InLocals(t, ls), h: {F32.Flo.is_two(o) == False{} : Bool}) ->
  R.Goes(fx, S.At(e, Bl.Is.code(Fo.Flo.code(o), t, C.As.code(ws, Nil{})), Con{S.V(H.W64(h1, U32{a})), Vals(r, base)}, put(ls, t, S.V(H.W64(hi, lo))), s), S.At(e, C.As.code(ws, Nil{}), Con{Fs.W(F32.Flo.run(o, a, a)), Vals(r, base)}, Lc.put(put(ls, t, S.V(H.W64(hi, lo))), t, Fs.W(F32.Flo.run(o, a, a))), s), Nat.add(18n, z), z):
  match o:
    case F32.Flo.add{}:
      K.ff(R.Goes(fx, S.At(e, Bl.Is.code(Fo.Flo.code(F32.Flo.add{}), t, C.As.code(ws, Nil{})), Con{S.V(H.W64(h1, U32{a})), Vals(r, base)}, put(ls, t, S.V(H.W64(hi, lo))), s), S.At(e, C.As.code(ws, Nil{}), Con{Fs.W(F32.Flo.run(F32.Flo.add{}, a, a)), Vals(r, base)}, Lc.put(put(ls, t, S.V(H.W64(hi, lo))), t, Fs.W(F32.Flo.run(F32.Flo.add{}, a, a))), s), Nat.add(18n, z), z), Equal.sym(Bool, True{}, False{}, h))
    case F32.Flo.sub{}:
      K.ff(R.Goes(fx, S.At(e, Bl.Is.code(Fo.Flo.code(F32.Flo.sub{}), t, C.As.code(ws, Nil{})), Con{S.V(H.W64(h1, U32{a})), Vals(r, base)}, put(ls, t, S.V(H.W64(hi, lo))), s), S.At(e, C.As.code(ws, Nil{}), Con{Fs.W(F32.Flo.run(F32.Flo.sub{}, a, a)), Vals(r, base)}, Lc.put(put(ls, t, S.V(H.W64(hi, lo))), t, Fs.W(F32.Flo.run(F32.Flo.sub{}, a, a))), s), Nat.add(18n, z), z), Equal.sym(Bool, True{}, False{}, h))
    case F32.Flo.mul{}:
      K.ff(R.Goes(fx, S.At(e, Bl.Is.code(Fo.Flo.code(F32.Flo.mul{}), t, C.As.code(ws, Nil{})), Con{S.V(H.W64(h1, U32{a})), Vals(r, base)}, put(ls, t, S.V(H.W64(hi, lo))), s), S.At(e, C.As.code(ws, Nil{}), Con{Fs.W(F32.Flo.run(F32.Flo.mul{}, a, a)), Vals(r, base)}, Lc.put(put(ls, t, S.V(H.W64(hi, lo))), t, Fs.W(F32.Flo.run(F32.Flo.mul{}, a, a))), s), Nat.add(18n, z), z), Equal.sym(Bool, True{}, False{}, h))
    case F32.Flo.div{}:
      K.ff(R.Goes(fx, S.At(e, Bl.Is.code(Fo.Flo.code(F32.Flo.div{}), t, C.As.code(ws, Nil{})), Con{S.V(H.W64(h1, U32{a})), Vals(r, base)}, put(ls, t, S.V(H.W64(hi, lo))), s), S.At(e, C.As.code(ws, Nil{}), Con{Fs.W(F32.Flo.run(F32.Flo.div{}, a, a)), Vals(r, base)}, Lc.put(put(ls, t, S.V(H.W64(hi, lo))), t, Fs.W(F32.Flo.run(F32.Flo.div{}, a, a))), s), Nat.add(18n, z), z), Equal.sym(Bool, True{}, False{}, h))
    case F32.Flo.sqrt{}:
      flo.wide(fx, S.At(e, Bl.Is.code(Fo.Flo.code(F32.Flo.sqrt{}), t, C.As.code(ws, Nil{})), Con{S.V(H.W64(h1, U32{a})), Vals(r, base)}, put(ls, t, S.V(H.W64(hi, lo))), s), S.At(e, C.As.code(ws, Nil{}), Con{Fs.W(F32.Flo.run(F32.Flo.sqrt{}, a, a)), Vals(r, base)}, Lc.put(put(ls, t, S.V(H.W64(hi, lo))), t, Fs.W(F32.Flo.run(F32.Flo.sqrt{}, a, a))), s), 14n, z, {==}, Fs.one(fx, e, t, F32.Flo.sqrt{}, F32.Flo.run(F32.Flo.sqrt{}, a, a), S.V(H.W64(hi, lo)), h1, a, C.As.code(ws, Nil{}), Vals(r, base), Vals(r, base), put(ls, t, S.V(H.W64(hi, lo))), s, z, {==}, Lc.at.put(ls, t, S.V(H.W64(hi, lo)), ht)))
    case F32.Flo.floor{}:
      flo.wide(fx, S.At(e, Bl.Is.code(Fo.Flo.code(F32.Flo.floor{}), t, C.As.code(ws, Nil{})), Con{S.V(H.W64(h1, U32{a})), Vals(r, base)}, put(ls, t, S.V(H.W64(hi, lo))), s), S.At(e, C.As.code(ws, Nil{}), Con{Fs.W(F32.Flo.run(F32.Flo.floor{}, a, a)), Vals(r, base)}, Lc.put(put(ls, t, S.V(H.W64(hi, lo))), t, Fs.W(F32.Flo.run(F32.Flo.floor{}, a, a))), s), 14n, z, {==}, Fs.one(fx, e, t, F32.Flo.floor{}, F32.Flo.run(F32.Flo.floor{}, a, a), S.V(H.W64(hi, lo)), h1, a, C.As.code(ws, Nil{}), Vals(r, base), Vals(r, base), put(ls, t, S.V(H.W64(hi, lo))), s, z, {==}, Lc.at.put(ls, t, S.V(H.W64(hi, lo)), ht)))
    case F32.Flo.ceil{}:
      flo.wide(fx, S.At(e, Bl.Is.code(Fo.Flo.code(F32.Flo.ceil{}), t, C.As.code(ws, Nil{})), Con{S.V(H.W64(h1, U32{a})), Vals(r, base)}, put(ls, t, S.V(H.W64(hi, lo))), s), S.At(e, C.As.code(ws, Nil{}), Con{Fs.W(F32.Flo.run(F32.Flo.ceil{}, a, a)), Vals(r, base)}, Lc.put(put(ls, t, S.V(H.W64(hi, lo))), t, Fs.W(F32.Flo.run(F32.Flo.ceil{}, a, a))), s), 14n, z, {==}, Fs.one(fx, e, t, F32.Flo.ceil{}, F32.Flo.run(F32.Flo.ceil{}, a, a), S.V(H.W64(hi, lo)), h1, a, C.As.code(ws, Nil{}), Vals(r, base), Vals(r, base), put(ls, t, S.V(H.W64(hi, lo))), s, z, {==}, Lc.at.put(ls, t, S.V(H.W64(hi, lo)), ht)))
    case F32.Flo.trunc{}:
      flo.wide(fx, S.At(e, Bl.Is.code(Fo.Flo.code(F32.Flo.trunc{}), t, C.As.code(ws, Nil{})), Con{S.V(H.W64(h1, U32{a})), Vals(r, base)}, put(ls, t, S.V(H.W64(hi, lo))), s), S.At(e, C.As.code(ws, Nil{}), Con{Fs.W(F32.Flo.run(F32.Flo.trunc{}, a, a)), Vals(r, base)}, Lc.put(put(ls, t, S.V(H.W64(hi, lo))), t, Fs.W(F32.Flo.run(F32.Flo.trunc{}, a, a))), s), 14n, z, {==}, Fs.one(fx, e, t, F32.Flo.trunc{}, F32.Flo.run(F32.Flo.trunc{}, a, a), S.V(H.W64(hi, lo)), h1, a, C.As.code(ws, Nil{}), Vals(r, base), Vals(r, base), put(ls, t, S.V(H.W64(hi, lo))), s, z, {==}, Lc.at.put(ls, t, S.V(H.W64(hi, lo)), ht)))
    case F32.Flo.convert{}:
      flo.wide(fx, S.At(e, Bl.Is.code(Fo.Flo.code(F32.Flo.convert{}), t, C.As.code(ws, Nil{})), Con{S.V(H.W64(h1, U32{a})), Vals(r, base)}, put(ls, t, S.V(H.W64(hi, lo))), s), S.At(e, C.As.code(ws, Nil{}), Con{Fs.W(F32.Flo.run(F32.Flo.convert{}, a, a)), Vals(r, base)}, Lc.put(put(ls, t, S.V(H.W64(hi, lo))), t, Fs.W(F32.Flo.run(F32.Flo.convert{}, a, a))), s), 5n, z, {==}, Fs.number(fx, e, t, F32.Flo.run(F32.Flo.convert{}, a, a), h1, a, C.As.code(ws, Nil{}), Vals(r, base), put(ls, t, S.V(H.W64(hi, lo))), s, z, {==}))

def flo.run(two: Bool, st: Els(), +o: F32.Flo, +rest: List<&2, Fr>, +fx: Ex.Wasm.Fixed, +e: S.Env, +t: U32, +ws: List<&2, C.As>, +base: Values(), +ls: Values(), +hi: U32, +lo: U32, +s: Ex.Wasm.Store, +m2: Mc, +z: Nat, +ht: InLocals(t, ls),
  h: {F32.Flo.is_two(o) == two : Bool}, eq: {Then.mc(Flo.exec(two, o, st), st1 => h1 => l1 => Fr.exec(rest, st1, h1, l1)) == Some{m2} : Maybe<&2, Mc>},
  ih: @st1: Els() -> @h1: U32 -> @l1: U32 -> @d: {Fr.exec(rest, st1, h1, l1) == Some{m2} : Maybe<&2, Mc>} -> Gets(fx, e, Fr.put(t, rest, ws), st1, base, ls, t, h1, l1, s, m2, ws, z)) -> Gets(fx, e, Con{C.As.flo{o, t}, Fr.put(t, rest, ws)}, st, base, ls, t, hi, lo, s, m2, ws, z):
  match two st:
    case True{} Con{El.w{+h2, U32{+b}}, Con{El.w{+h1, U32{+a}}, +r}}:
      R.trans(fx, Pos(e, Con{C.As.flo{o, t}, Fr.put(t, rest, ws)}, Con{El.w{h2, U32{b}}, Con{El.w{h1, U32{a}}, r}}, base, ls, t, hi, lo, s), Pos(e, Fr.put(t, rest, ws), Con{El.w{0, U32{F32.Flo.run(o, a, b)}}, r}, base, ls, t, 0, U32{F32.Flo.run(o, a, b)}, s), Done(m2, e, ws, base, ls, t, s), Nat.add(18n, Co.Cost(Fr.put(t, rest, ws), z)), Co.Cost(Fr.put(t, rest, ws), z), Co.Cost(ws, z),
        (%Lc.put.put(ls, t, S.V(H.W64(hi, lo)), Fs.W(F32.Flo.run(o, a, b))) : R.Goes(fx, Pos(e, Con{C.As.flo{o, t}, Fr.put(t, rest, ws)}, Con{El.w{h2, U32{b}}, Con{El.w{h1, U32{a}}, r}}, base, ls, t, hi, lo, s), S.At(e, C.As.code(Fr.put(t, rest, ws), Nil{}), Con{Fs.W(F32.Flo.run(o, a, b)), Vals(r, base)}, _, s), Nat.add(18n, Co.Cost(Fr.put(t, rest, ws), z)), Co.Cost(Fr.put(t, rest, ws), z));
         flo.two(o, h1, a, h2, b, fx, e, t, Fr.put(t, rest, ws), r, base, ls, hi, lo, s, Co.Cost(Fr.put(t, rest, ws), z), ht, h)
         : R.Goes(fx, Pos(e, Con{C.As.flo{o, t}, Fr.put(t, rest, ws)}, Con{El.w{h2, U32{b}}, Con{El.w{h1, U32{a}}, r}}, base, ls, t, hi, lo, s), Pos(e, Fr.put(t, rest, ws), Con{El.w{0, U32{F32.Flo.run(o, a, b)}}, r}, base, ls, t, 0, U32{F32.Flo.run(o, a, b)}, s), Nat.add(18n, Co.Cost(Fr.put(t, rest, ws), z)), Co.Cost(Fr.put(t, rest, ws), z))),
        ih(Con{El.w{0, U32{F32.Flo.run(o, a, b)}}, r}, 0, U32{F32.Flo.run(o, a, b)}, eq))
    case False{} Con{El.w{+h1, U32{+a}}, +r}:
      R.trans(fx, Pos(e, Con{C.As.flo{o, t}, Fr.put(t, rest, ws)}, Con{El.w{h1, U32{a}}, r}, base, ls, t, hi, lo, s), Pos(e, Fr.put(t, rest, ws), Con{El.w{0, U32{F32.Flo.run(o, a, a)}}, r}, base, ls, t, 0, U32{F32.Flo.run(o, a, a)}, s), Done(m2, e, ws, base, ls, t, s), Nat.add(18n, Co.Cost(Fr.put(t, rest, ws), z)), Co.Cost(Fr.put(t, rest, ws), z), Co.Cost(ws, z),
        (%Lc.put.put(ls, t, S.V(H.W64(hi, lo)), Fs.W(F32.Flo.run(o, a, a))) : R.Goes(fx, Pos(e, Con{C.As.flo{o, t}, Fr.put(t, rest, ws)}, Con{El.w{h1, U32{a}}, r}, base, ls, t, hi, lo, s), S.At(e, C.As.code(Fr.put(t, rest, ws), Nil{}), Con{Fs.W(F32.Flo.run(o, a, a)), Vals(r, base)}, _, s), Nat.add(18n, Co.Cost(Fr.put(t, rest, ws), z)), Co.Cost(Fr.put(t, rest, ws), z));
         flo.one(o, h1, a, fx, e, t, Fr.put(t, rest, ws), r, base, ls, hi, lo, s, Co.Cost(Fr.put(t, rest, ws), z), ht, h)
         : R.Goes(fx, Pos(e, Con{C.As.flo{o, t}, Fr.put(t, rest, ws)}, Con{El.w{h1, U32{a}}, r}, base, ls, t, hi, lo, s), Pos(e, Fr.put(t, rest, ws), Con{El.w{0, U32{F32.Flo.run(o, a, a)}}, r}, base, ls, t, 0, U32{F32.Flo.run(o, a, a)}, s), Nat.add(18n, Co.Cost(Fr.put(t, rest, ws), z)), Co.Cost(Fr.put(t, rest, ws), z))),
        ih(Con{El.w{0, U32{F32.Flo.run(o, a, a)}}, r}, 0, U32{F32.Flo.run(o, a, a)}, eq))
    case True{} Nil{}:
      K.none.some(Mc, Gets(fx, e, Con{C.As.flo{o, t}, Fr.put(t, rest, ws)}, Nil{}, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case False{} Nil{}:
      K.none.some(Mc, Gets(fx, e, Con{C.As.flo{o, t}, Fr.put(t, rest, ws)}, Nil{}, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case True{} Con{El.u{+x}, +r}:
      K.none.some(Mc, Gets(fx, e, Con{C.As.flo{o, t}, Fr.put(t, rest, ws)}, Con{El.u{x}, r}, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case False{} Con{El.u{+x}, +r}:
      K.none.some(Mc, Gets(fx, e, Con{C.As.flo{o, t}, Fr.put(t, rest, ws)}, Con{El.u{x}, r}, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case True{} Con{El.t{+x}, +r}:
      K.none.some(Mc, Gets(fx, e, Con{C.As.flo{o, t}, Fr.put(t, rest, ws)}, Con{El.t{x}, r}, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case False{} Con{El.t{+x}, +r}:
      K.none.some(Mc, Gets(fx, e, Con{C.As.flo{o, t}, Fr.put(t, rest, ws)}, Con{El.t{x}, r}, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case True{} Con{El.w{+h2, +y}, Nil{}}:
      K.none.some(Mc, Gets(fx, e, Con{C.As.flo{o, t}, Fr.put(t, rest, ws)}, Con{El.w{h2, y}, Nil{}}, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case True{} Con{El.w{+h2, +y}, Con{El.u{+x}, +r}}:
      K.none.some(Mc, Gets(fx, e, Con{C.As.flo{o, t}, Fr.put(t, rest, ws)}, Con{El.w{h2, y}, Con{El.u{x}, r}}, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case True{} Con{El.w{+h2, +y}, Con{El.t{+x}, +r}}:
      K.none.some(Mc, Gets(fx, e, Con{C.As.flo{o, t}, Fr.put(t, rest, ws)}, Con{El.w{h2, y}, Con{El.t{x}, r}}, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)

def mask.word(m: C.Mask) -> {S.V(C.Mask.word(m)) == S.V(H.W64(Mask.hi(m), Mask.lo(m))) : Sx.Wasm.Value}:
  match m:
    case C.Mask.ones{}:
      {==}
    case C.Mask.aligned{}:
      {==}
    case C.Mask.high{}:
      {==}
    case C.Mask.no_data{}:
      {==}
    case C.Mask.no_u{}:
      {==}

# the model gets from the start of the fragment fs to the code ws after it
def run(fs: List<&2, Fr>, +fx: Ex.Wasm.Fixed, +e: S.Env, +t: U32, +ws: List<&2, C.As>, st: Els(), +base: Values(), +ls: Values(), +hi: U32, +lo: U32, +s: Ex.Wasm.Store, +m2: Mc, +z: Nat, +ht: InLocals(t, ls),
  +eq: {Fr.exec(fs, st, hi, lo) == Some{m2} : Maybe<&2, Mc>}) -> Gets(fx, e, Fr.put(t, fs, ws), st, base, ls, t, hi, lo, s, m2, ws, z):
  match fs st:
    case Nil{} +st0:
      %K.some.inj(Mc, Mc{st0, hi, lo}, m2, eq) : Gets(fx, e, ws, st0, base, ls, t, hi, lo, s, _, ws, z)
      R.here(fx, Pos(e, ws, st0, base, ls, t, hi, lo, s), Co.Cost(ws, z))
    case Con{Fr.as{C.As.op{+o}}, +rest} +st0:
      st.run(Op.exec(o, st0), o, rest, fx, e, t, ws, st0, base, ls, hi, lo, s, m2, z, {==}, eq, st1 => d => run(rest, fx, e, t, ws, st1, base, ls, hi, lo, s, m2, z, ht, d))
    case Con{Fr.as{C.As.i32{+x}}, +rest} +st0:
      R.then(fx, Pos(e, Con{C.As.i32{x}, Fr.put(t, rest, ws)}, st0, base, ls, t, hi, lo, s), Pos(e, Fr.put(t, rest, ws), Con{El.u{x}, st0}, base, ls, t, hi, lo, s), Done(m2, e, ws, base, ls, t, s), Co.Cost(Fr.put(t, rest, ws), z), Co.Cost(ws, z),
        S.const(fx, e, S.I(x), C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(st0, base), put(ls, t, S.V(H.W64(hi, lo))), s),
        run(rest, fx, e, t, ws, Con{El.u{x}, st0}, base, ls, hi, lo, s, m2, z, ht, eq))
    case Con{Fr.as{C.As.i64{+h, +l}}, +rest} +st0:
      R.then(fx, Pos(e, Con{C.As.i64{h, l}, Fr.put(t, rest, ws)}, st0, base, ls, t, hi, lo, s), Pos(e, Fr.put(t, rest, ws), Con{El.w{h, l}, st0}, base, ls, t, hi, lo, s), Done(m2, e, ws, base, ls, t, s), Co.Cost(Fr.put(t, rest, ws), z), Co.Cost(ws, z),
        S.const(fx, e, S.V(H.W64(h, l)), C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(st0, base), put(ls, t, S.V(H.W64(hi, lo))), s),
        run(rest, fx, e, t, ws, Con{El.w{h, l}, st0}, base, ls, hi, lo, s, m2, z, ht, eq))
    case Con{Fr.as{C.As.ten{+h, +l}}, +rest} +st0:
      R.then(fx, Pos(e, Con{C.As.ten{h, l}, Fr.put(t, rest, ws)}, st0, base, ls, t, hi, lo, s), Pos(e, Fr.put(t, rest, ws), Con{El.w{h, l}, st0}, base, ls, t, hi, lo, s), Done(m2, e, ws, base, ls, t, s), Co.Cost(Fr.put(t, rest, ws), z), Co.Cost(ws, z),
        S.const(fx, e, S.V(H.W64(h, l)), C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(st0, base), put(ls, t, S.V(H.W64(hi, lo))), s),
        run(rest, fx, e, t, ws, Con{El.w{h, l}, st0}, base, ls, hi, lo, s, m2, z, ht, eq))
    case Con{Fr.as{C.As.low{+h, +l}}, +rest} +st0:
      R.then(fx, Pos(e, Con{C.As.low{h, l}, Fr.put(t, rest, ws)}, st0, base, ls, t, hi, lo, s), Pos(e, Fr.put(t, rest, ws), Con{El.w{h, l}, st0}, base, ls, t, hi, lo, s), Done(m2, e, ws, base, ls, t, s), Co.Cost(Fr.put(t, rest, ws), z), Co.Cost(ws, z),
        S.const(fx, e, S.V(H.W64(h, l)), C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(st0, base), put(ls, t, S.V(H.W64(hi, lo))), s),
        run(rest, fx, e, t, ws, Con{El.w{h, l}, st0}, base, ls, hi, lo, s, m2, z, ht, eq))
    case Con{Fr.as{C.As.four{+x}}, +rest} +st0:
      R.then(fx, Pos(e, Con{C.As.four{x}, Fr.put(t, rest, ws)}, st0, base, ls, t, hi, lo, s), Pos(e, Fr.put(t, rest, ws), Con{El.w{0, x}, st0}, base, ls, t, hi, lo, s), Done(m2, e, ws, base, ls, t, s), Co.Cost(Fr.put(t, rest, ws), z), Co.Cost(ws, z),
        S.const(fx, e, S.V(H.W64(0, x)), C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(st0, base), put(ls, t, S.V(H.W64(hi, lo))), s),
        run(rest, fx, e, t, ws, Con{El.w{0, x}, st0}, base, ls, hi, lo, s, m2, z, ht, eq))
    case Con{Fr.as{C.As.mask{+m}}, +rest} +st0:
      R.then(fx, Pos(e, Con{C.As.mask{m}, Fr.put(t, rest, ws)}, st0, base, ls, t, hi, lo, s), Pos(e, Fr.put(t, rest, ws), Con{El.w{Mask.hi(m), Mask.lo(m)}, st0}, base, ls, t, hi, lo, s), Done(m2, e, ws, base, ls, t, s), Co.Cost(Fr.put(t, rest, ws), z), Co.Cost(ws, z),
        (%mask.word(m) : {R.Cfg.step(fx, Pos(e, Con{C.As.mask{m}, Fr.put(t, rest, ws)}, st0, base, ls, t, hi, lo, s)) == S.At(e, C.As.code(Fr.put(t, rest, ws), Nil{}), Con{_, Vals(st0, base)}, put(ls, t, S.V(H.W64(hi, lo))), s) : R.Cfg};
         S.const(fx, e, S.V(C.Mask.word(m)), C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(st0, base), put(ls, t, S.V(H.W64(hi, lo))), s)
         : {R.Cfg.step(fx, Pos(e, Con{C.As.mask{m}, Fr.put(t, rest, ws)}, st0, base, ls, t, hi, lo, s)) == Pos(e, Fr.put(t, rest, ws), Con{El.w{Mask.hi(m), Mask.lo(m)}, st0}, base, ls, t, hi, lo, s) : R.Cfg}),
        run(rest, fx, e, t, ws, Con{El.w{Mask.hi(m), Mask.lo(m)}, st0}, base, ls, hi, lo, s, m2, z, ht, eq))
    case Con{Fr.get{}, +rest} +st0:
      R.then(fx, Pos(e, Con{C.As.get{t}, Fr.put(t, rest, ws)}, st0, base, ls, t, hi, lo, s), Pos(e, Fr.put(t, rest, ws), Con{El.w{hi, lo}, st0}, base, ls, t, hi, lo, s), Done(m2, e, ws, base, ls, t, s), Co.Cost(Fr.put(t, rest, ws), z), Co.Cost(ws, z),
        S.get(fx, e, t, S.V(H.W64(hi, lo)), C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(st0, base), put(ls, t, S.V(H.W64(hi, lo))), s, Lc.at.put(ls, t, S.V(H.W64(hi, lo)), ht)),
        run(rest, fx, e, t, ws, Con{El.w{hi, lo}, st0}, base, ls, hi, lo, s, m2, z, ht, eq))
    case Con{Fr.tee{}, +rest} Con{El.w{+h, +l}, +st0}:
      R.then(fx, Pos(e, Con{C.As.tee{t}, Fr.put(t, rest, ws)}, Con{El.w{h, l}, st0}, base, ls, t, hi, lo, s), Pos(e, Fr.put(t, rest, ws), Con{El.w{h, l}, st0}, base, ls, t, h, l, s), Done(m2, e, ws, base, ls, t, s), Co.Cost(Fr.put(t, rest, ws), z), Co.Cost(ws, z),
        (%Lc.put.put(ls, t, S.V(H.W64(hi, lo)), S.V(H.W64(h, l))) : {R.Cfg.step(fx, Pos(e, Con{C.As.tee{t}, Fr.put(t, rest, ws)}, Con{El.w{h, l}, st0}, base, ls, t, hi, lo, s)) == S.At(e, C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(Con{El.w{h, l}, st0}, base), _, s) : R.Cfg};
         S.tee(fx, e, t, S.V(H.W64(h, l)), C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(st0, base), put(ls, t, S.V(H.W64(hi, lo))), s)
         : {R.Cfg.step(fx, Pos(e, Con{C.As.tee{t}, Fr.put(t, rest, ws)}, Con{El.w{h, l}, st0}, base, ls, t, hi, lo, s)) == Pos(e, Fr.put(t, rest, ws), Con{El.w{h, l}, st0}, base, ls, t, h, l, s) : R.Cfg}),
        run(rest, fx, e, t, ws, Con{El.w{h, l}, st0}, base, ls, h, l, s, m2, z, ht, eq))
    case Con{Fr.set{}, +rest} Con{El.w{+h, +l}, +st0}:
      R.then(fx, Pos(e, Con{C.As.set{t}, Fr.put(t, rest, ws)}, Con{El.w{h, l}, st0}, base, ls, t, hi, lo, s), Pos(e, Fr.put(t, rest, ws), st0, base, ls, t, h, l, s), Done(m2, e, ws, base, ls, t, s), Co.Cost(Fr.put(t, rest, ws), z), Co.Cost(ws, z),
        (%Lc.put.put(ls, t, S.V(H.W64(hi, lo)), S.V(H.W64(h, l))) : {R.Cfg.step(fx, Pos(e, Con{C.As.set{t}, Fr.put(t, rest, ws)}, Con{El.w{h, l}, st0}, base, ls, t, hi, lo, s)) == S.At(e, C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(st0, base), _, s) : R.Cfg};
         S.set(fx, e, t, S.V(H.W64(h, l)), C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(st0, base), put(ls, t, S.V(H.W64(hi, lo))), s)
         : {R.Cfg.step(fx, Pos(e, Con{C.As.set{t}, Fr.put(t, rest, ws)}, Con{El.w{h, l}, st0}, base, ls, t, hi, lo, s)) == Pos(e, Fr.put(t, rest, ws), st0, base, ls, t, h, l, s) : R.Cfg}),
        run(rest, fx, e, t, ws, st0, base, ls, h, l, s, m2, z, ht, eq))
    case Con{Fr.if{+a, +b}, +rest} Con{El.t{+c}, +st0}:
      +d = Env.block(e, C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(st0, base))
      if.run(Bool.pick(Maybe<&2, Mc>, c, Fr.exec(a, st0, hi, lo), Fr.exec(b, st0, hi, lo)), c, a, b, rest, fx, e, t, ws, st0, base, ls, hi, lo, s, m2, z, {==}, eq,
        m1 => q => run(a, fx, d, t, Nil{}, st0, base, ls, hi, lo, s, m1, z, ht, q), m1 => q => run(b, fx, d, t, Nil{}, st0, base, ls, hi, lo, s, m1, z, ht, q),
        st1 => h => l => q => run(rest, fx, e, t, ws, st1, base, ls, h, l, s, m2, z, ht, q))
    case Con{Fr.tee{}, +rest} Nil{}:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.tee{}, rest}, ws), Nil{}, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.tee{}, +rest} Con{El.u{+x}, +st0}:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.tee{}, rest}, ws), Con{El.u{x}, st0}, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.tee{}, +rest} Con{El.t{+b}, +st0}:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.tee{}, rest}, ws), Con{El.t{b}, st0}, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.set{}, +rest} Nil{}:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.set{}, rest}, ws), Nil{}, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.set{}, +rest} Con{El.u{+x}, +st0}:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.set{}, rest}, ws), Con{El.u{x}, st0}, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.set{}, +rest} Con{El.t{+b}, +st0}:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.set{}, rest}, ws), Con{El.t{b}, st0}, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.if{+a, +b}, +rest} Nil{}:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.if{a, b}, rest}, ws), Nil{}, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.if{+a, +b}, +rest} Con{El.u{+x}, +st0}:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.if{a, b}, rest}, ws), Con{El.u{x}, st0}, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.if{+a, +b}, +rest} Con{El.w{+h, +l}, +st0}:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.if{a, b}, rest}, ws), Con{El.w{h, l}, st0}, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.as{C.As.get{+i}}, +rest} +st0:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.get{i}}, rest}, ws), st0, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.as{C.As.set{+i}}, +rest} +st0:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.set{i}}, rest}, ws), st0, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.as{C.As.tee{+i}}, +rest} +st0:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.tee{i}}, rest}, ws), st0, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.as{C.As.reg{+i}}, +rest} +st0:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.reg{i}}, rest}, ws), st0, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.as{C.As.reg_set{+i}}, +rest} +st0:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.reg_set{i}}, rest}, ws), st0, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.as{C.As.load{+o}}, +rest} +st0:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.load{o}}, rest}, ws), st0, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.as{C.As.store{+o}}, +rest} +st0:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.store{o}}, rest}, ws), st0, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.as{C.As.load8{}}, +rest} +st0:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.load8{}}, rest}, ws), st0, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.as{C.As.store8{}}, +rest} +st0:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.store8{}}, rest}, ws), st0, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.as{C.As.grow{}}, +rest} +st0:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.grow{}}, rest}, ws), st0, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.as{C.As.far_load{}}, +rest} +st0:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.far_load{}}, rest}, ws), st0, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.as{C.As.far_store{}}, +rest} +st0:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.far_store{}}, rest}, ws), st0, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.as{C.As.far_grow{}}, +rest} +st0:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.far_grow{}}, rest}, ws), st0, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.as{C.As.call{+f}}, +rest} +st0:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.call{f}}, rest}, ws), st0, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.as{C.As.tail{+y, +f}}, +rest} +st0:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.tail{y, f}}, rest}, ws), st0, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.as{C.As.goto{+y}}, +rest} +st0:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.goto{y}}, rest}, ws), st0, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.as{C.As.if{+a, +b}}, +rest} +st0:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.if{a, b}}, rest}, ws), st0, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.as{C.As.when{+a}}, +rest} +st0:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.when{a}}, rest}, ws), st0, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.as{C.As.loop{+a}}, +rest} +st0:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.loop{a}}, rest}, ws), st0, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.as{C.As.br{+d}}, +rest} +st0:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.br{d}}, rest}, ws), st0, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.as{C.As.flo{+o, +i}}, +rest} +st0:
      K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.flo{o, i}}, rest}, ws), st0, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Con{Fr.flo{+o}, +rest} +st0:
      flo.run(F32.Flo.is_two(o), st0, o, rest, fx, e, t, ws, base, ls, hi, lo, s, m2, z, ht, {==}, eq, st1 => h => l => d => run(rest, fx, e, t, ws, st1, base, ls, h, l, s, m2, z, ht, d))
