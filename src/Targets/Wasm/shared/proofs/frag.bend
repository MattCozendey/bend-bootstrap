# Facts about Wasm: fragments that compute
# ========================================
#
# Most code of the emitter is short and has no loads: tests, arithmetic, masks,
# with one local t for a word that it uses twice. Fr is such code. Fr.exec is a
# small interpreter of it, on words in two halves: with known high halves it
# computes on unknown low ones. The model does the same (run).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../Model/shared/shared/syntax.bend as Sx
import ../../../../Shared/num/int.bend as In
import ../../Model/shared/exec.bend as Ex
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/shift.bend as Sh
import ./index.bend as I
import ./access.bend as A
import ./code.bend as C
import ./cost.bend as Co
import ./valid.bend as V
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/amount.bend as Am
import ./run.bend as R
import ./step.bend as S
import ./locals.bend as Lc
import ../../../../Shared/f32.bend as F32
import ../flo.bend as Fo
import ./blind.bend as Bl
import ./floats.bend as Fs
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nums.bend as Nu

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
    case El.w{hi, lo}: S.V(H.W64(hi, lo))
    case El.u{y}: S.I(y)
    case El.t{b}: S.T(b)

# the values st, top first, on the stack base
def Vals(st: Els(), base: Values()) -> Values():
  match st:
    case Nil{}: base
    case Con{x, rest}: Con{El.val(x), Vals(rest, base)}

# Shifts
# ------

def Shl.hi(+k: Nat, +h: U32, +l: U32) -> U32:
  Bool.pick(U32, Nat.is_lt(k, Nu.n32()), H.hi(Sd.Word.shl_by(Nu.n64(), k, H.W64(h, l))), U32.shln(l, Nat.sub(k, Nu.n32())))

def Shl.lo(+k: Nat, l: U32) -> U32:
  Bool.pick(U32, Nat.is_lt(k, Nu.n32()), U32.shln(l, k), 0)

def Shr.hi(+k: Nat, +h: U32, +l: U32) -> U32:
  Bool.pick(U32, Nat.is_lt(k, Nu.n32()), H.hi(Sd.Word.shr_by(Nu.n64(), k, H.W64(h, l))), 0)

def Shr.lo(+k: Nat, +h: U32, +l: U32) -> U32:
  Bool.pick(U32, Nat.is_lt(k, Nu.n32()), H.lo(Sd.Word.shr_by(Nu.n64(), k, H.W64(h, l))), U32.shrn(h, Nat.sub(k, Nu.n32())))

def rest.of(+k: Nat, h: {Nat.is_lt(k, Nu.n32()) == False{} : Bool}) -> {Nat.add(Nu.n32(), Nat.sub(k, Nu.n32())) == k : Nat}:
  K.le.sub(Nu.n32(), k, K.lt.not(k, Nu.n32(), h))

def shl.of(c: Bool, +k: Nat, +h: U32, +l: U32, +e: {Nat.is_lt(k, Nu.n32()) == c : Bool}) ->
  {Sd.Word.shl_by(Nu.n64(), k, H.W64(h, l)) == H.W64(Bool.pick(U32, c, H.hi(Sd.Word.shl_by(Nu.n64(), k, H.W64(h, l))), U32.shln(l, Nat.sub(k, Nu.n32()))), Bool.pick(U32, c, U32.shln(l, k), 0)) : Word(Nu.n64())}:
  match c:
    case True{}:
      +w = Sd.Word.shl_by(Nu.n64(), k, H.W64(h, l))
      %H.lo.of(h, l) : {w == H.W64(H.hi(w), U32.shln(_, k)) : Word(Nu.n64())}
      %Am.shl.low(k, H.W64(h, l)) : {w == H.W64(H.hi(w), _) : Word(Nu.n64())}
      Equal.sym(Word(Nu.n64()), H.W64(H.hi(w), H.lo(w)), w, H.eta(w))
    case False{}:
      +j = Nat.sub(k, Nu.n32())
      %rest.of(k, e) : {Sd.Word.shl_by(Nu.n64(), _, H.W64(h, l)) == H.W64(U32.shln(l, j), 0) : Word(Nu.n64())}
      Sh.shl(j, h, l)

def shl(+k: Nat, +h: U32, +l: U32) -> {Sd.Word.shl_by(Nu.n64(), k, H.W64(h, l)) == H.W64(Shl.hi(k, h, l), Shl.lo(k, l)) : Word(Nu.n64())}:
  shl.of(Nat.is_lt(k, Nu.n32()), k, h, l, {==})

def shr.of(c: Bool, +k: Nat, +h: U32, +l: U32, +e: {Nat.is_lt(k, Nu.n32()) == c : Bool}) ->
  {Sd.Word.shr_by(Nu.n64(), k, H.W64(h, l)) == H.W64(Bool.pick(U32, c, H.hi(Sd.Word.shr_by(Nu.n64(), k, H.W64(h, l))), 0), Bool.pick(U32, c, H.lo(Sd.Word.shr_by(Nu.n64(), k, H.W64(h, l))), U32.shrn(h, Nat.sub(k, Nu.n32())))) : Word(Nu.n64())}:
  match c:
    case True{}:
      +w = Sd.Word.shr_by(Nu.n64(), k, H.W64(h, l))
      Equal.sym(Word(Nu.n64()), H.W64(H.hi(w), H.lo(w)), w, H.eta(w))
    case False{}:
      +j = Nat.sub(k, Nu.n32())
      %rest.of(k, e) : {Sd.Word.shr_by(Nu.n64(), _, H.W64(h, l)) == H.W64(0, U32.shrn(h, j)) : Word(Nu.n64())}
      Sh.shr(j, h, l)

def shr(+k: Nat, +h: U32, +l: U32) -> {Sd.Word.shr_by(Nu.n64(), k, H.W64(h, l)) == H.W64(Shr.hi(k, h, l), Shr.lo(k, h, l)) : Word(Nu.n64())}:
  shr.of(Nat.is_lt(k, Nu.n32()), k, h, l, {==})

# the shifts of a number of 32 bits by any number
def shl.lo.of(c: Bool, +k: Nat, +l: U32, +e: {Nat.is_lt(k, Nu.n32()) == c : Bool}) -> {Bool.pick(U32, c, U32.shln(l, k), 0) == U32.shln(l, k) : U32}:
  match c:
    case True{}: {==}
    case False{}:
      %rest.of(k, e) : {0 == U32.shln(l, _) : U32}
      Equal.sym(U32, U32.shln(l, Nat.add(Nu.n32(), Nat.sub(k, Nu.n32()))), 0, Am.shln.big(l, Nat.sub(k, Nu.n32())))

def shl.lo(+k: Nat, +l: U32) -> {Shl.lo(k, l) == U32.shln(l, k) : U32}:
  shl.lo.of(Nat.is_lt(k, Nu.n32()), k, l, {==})

def shr.lo(+k: Nat, +l: U32) -> K.P2({Shr.hi(k, 0, l) == 0 : U32}, {Shr.lo(k, 0, l) == U32.shrn(l, k) : U32}):
  H.inj(Shr.hi(k, 0, l), Shr.lo(k, 0, l), 0, U32.shrn(l, k), Equal.trans(Word(Nu.n64()), H.W64(Shr.hi(k, 0, l), Shr.lo(k, 0, l)), Sd.Word.shr_by(Nu.n64(), k, H.W64(0, l)), H.W64(0, U32.shrn(l, k)),
    Equal.sym(Word(Nu.n64()), Sd.Word.shr_by(Nu.n64(), k, H.W64(0, l)), H.W64(Shr.hi(k, 0, l), Shr.lo(k, 0, l)), shr(k, 0, l)), Sh.shr.lo(k, l)))

# Operations
# ----------

def Amount(h: U32, l: U32) -> Nat:
  N.to(6n, Am.Six(Nu.n64(), H.W64(h, l)))

def amount.is(+h: U32, +l: U32) -> {Amount(h, l) == In.Int.mod_width(Nu.n64(), H.W64(h, l)) : Nat}:
  Equal.sym(Nat, In.Int.mod_width(Nu.n64(), H.W64(h, l)), Amount(h, l), Am.six.go(Nu.n64(), H.W64(h, l)))

# by a number k < 64 in the low half
def amount(+h: U32, +k: Nat, +g: {Nat.is_lt(k, Nu.n64()) == True{} : Bool}, +f: {N.fits(Nu.n32(), k) == True{} : Bool}) -> {Amount(h, U32.from_nat(k)) == k : Nat}:
  Equal.trans(Nat, Amount(h, U32.from_nat(k)), In.Int.mod_width(Nu.n64(), H.W64(h, U32.from_nat(k))), k, amount.is(h, U32.from_nat(k)), Am.amount(h, k, g, f))

# a division by 0 traps
def Div.exec(zero: Bool, x: El) -> Maybe<&2, El>:
  match zero:
    case True{}: None{}
    case False{}: Some{x}

# x o y, of the halves h1, l1 and h2, l2
def Bin.exec(o: Sx.Wasm.Binop, +h1: U32, +l1: U32, +h2: U32, +l2: U32) -> Maybe<&2, El>:
  match o:
    case Sx.Wasm.Binop.add{}: Some{El.w{H.plus(h1, h2, H.carry(l1, l2)), U32.add(l1, l2)}}
    case Sx.Wasm.Binop.sub{}: Some{El.w{H.minus(h1, h2, U32.is_ge(l1, l2)), U32.sub(l1, l2)}}
    case Sx.Wasm.Binop.mul{}: Some{El.w{H.hi(Word.mul(Nu.n64(), H.W64(h1, l1), H.W64(h2, l2))), H.lo(Word.mul(Nu.n64(), H.W64(h1, l1), H.W64(h2, l2)))}}
    case Sx.Wasm.Binop.div{False{}}: Div.exec(Bool.and(U32.is_zero(h2), U32.is_zero(l2)), El.w{H.hi(H.Quot(h1, l1, h2, l2)), H.lo(H.Quot(h1, l1, h2, l2))})
    case Sx.Wasm.Binop.rem{False{}}: Div.exec(Bool.and(U32.is_zero(h2), U32.is_zero(l2)), El.w{H.hi(H.Rest(h1, l1, h2, l2)), H.lo(H.Rest(h1, l1, h2, l2))})
    case Sx.Wasm.Binop.and{}: Some{El.w{U32.and(h1, h2), U32.and(l1, l2)}}
    case Sx.Wasm.Binop.or{}: Some{El.w{U32.or(h1, h2), U32.or(l1, l2)}}
    case Sx.Wasm.Binop.xor{}: Some{El.w{U32.xor(h1, h2), U32.xor(l1, l2)}}
    case Sx.Wasm.Binop.shl{}: Some{El.w{Shl.hi(Amount(h2, l2), h1, l1), Shl.lo(Amount(h2, l2), l1)}}
    case Sx.Wasm.Binop.shr{False{}}: Some{El.w{Shr.hi(Amount(h2, l2), h1, l1), Shr.lo(Amount(h2, l2), h1, l1)}}
    case _: None{}

def Rel.exec(o: Sx.Wasm.Relop, +h1: U32, +l1: U32, +h2: U32, +l2: U32) -> Bool:
  match o:
    case Sx.Wasm.Relop.eq{}: Bool.and(U32.is_eq(h1, h2), U32.is_eq(l1, l2))
    case Sx.Wasm.Relop.lt{False{}}: U321.Lt(h1, l1, h2, l2)
    case Sx.Wasm.Relop.ge{False{}}: Bool.not(U321.Lt(h1, l1, h2, l2))
    case o0: Ex.Wasm.irelop(Nu.n64(), o0, H.W64(h1, l1), H.W64(h2, l2))

def Bin32.exec(o: Sx.Wasm.Binop, +x: U32, +y: U32) -> Maybe<&2, El>:
  match o:
    case Sx.Wasm.Binop.add{}: Some{El.u{U32.add(x, y)}}
    case Sx.Wasm.Binop.sub{}: Some{El.u{U32.sub(x, y)}}
    case Sx.Wasm.Binop.mul{}: Some{El.u{U32.mul(x, y)}}
    case Sx.Wasm.Binop.and{}: Some{Bool.pick(El, U32.is_eq(y, 1), El.t{U321.Bit(x)}, El.u{U32.and(x, y)})}
    case Sx.Wasm.Binop.or{}: Some{El.u{U32.or(x, y)}}
    case Sx.Wasm.Binop.shl{}: Some{El.u{U32.shln(x, U32.to_nat(U32.and(y, 31)))}}
    case Sx.Wasm.Binop.shr{False{}}: Some{El.u{U32.shrn(x, U32.to_nat(U32.and(y, 31)))}}
    case _: None{}

def Tests.exec(o: Sx.Wasm.Binop, a: Bool, b: Bool) -> Maybe<&2, El>:
  match o:
    case Sx.Wasm.Binop.and{}: Some{El.t{Bool.and(a, b)}}
    case Sx.Wasm.Binop.or{}: Some{El.t{Bool.or(a, b)}}
    case _: None{}

def Un.exec(o: Sx.Wasm.Unop, w: Word(Nu.n64())) -> El:
  +x = Ex.Wasm.iunop64(o, w)
  El.w{H.hi(x), H.lo(x)}

def Pushed(r: Maybe<&2, El>, st: Els()) -> Maybe<&2, Els()>:
  match r:
    case Some{x}: Some{Con{x, st}}
    case None{}: None{}

# Stack poppers (shared across Op.exec, Flo.exec, Fr.exec)
# --------------------------------------------------------

def Pop.any(-R: Data, st: Els(), f: El -> Els() -> Maybe<&2, R>) -> Maybe<&2, R>:
  match st:
    case Con{x, r}: f(x, r)
    case Nil{}: None{}

def Pop.w(-R: Data, st: Els(), f: U32 -> U32 -> Els() -> Maybe<&2, R>) -> Maybe<&2, R>:
  match st:
    case Con{El.w{h, l}, r}: f(h, l, r)
    case _: None{}

def Pop.u(-R: Data, st: Els(), f: U32 -> Els() -> Maybe<&2, R>) -> Maybe<&2, R>:
  match st:
    case Con{El.u{x}, r}: f(x, r)
    case _: None{}

def Pop.t(-R: Data, st: Els(), f: Bool -> Els() -> Maybe<&2, R>) -> Maybe<&2, R>:
  match st:
    case Con{El.t{b}, r}: f(b, r)
    case _: None{}

def Pop.ww(-R: Data, st: Els(), f: U32 -> U32 -> U32 -> U32 -> Els() -> Maybe<&2, R>) -> Maybe<&2, R>:
  Pop.w(R, st, h2 => l2 => r1 => Pop.w(R, r1, h1 => l1 => r => f(h1, l1, h2, l2, r)))

def Pop.uu(-R: Data, st: Els(), f: U32 -> U32 -> Els() -> Maybe<&2, R>) -> Maybe<&2, R>:
  Pop.u(R, st, y => r1 => Pop.u(R, r1, x => r => f(x, y, r)))

def Pop.ut(-R: Data, st: Els(), fu: U32 -> Els() -> Maybe<&2, R>, ft: Bool -> Els() -> Maybe<&2, R>) -> Maybe<&2, R>:
  match st:
    case Con{El.u{x}, r}: fu(x, r)
    case Con{El.t{b}, r}: ft(b, r)
    case _: None{}

def Pop.uutt(-R: Data, st: Els(), fuu: U32 -> U32 -> Els() -> Maybe<&2, R>, ftt: Bool -> Bool -> Els() -> Maybe<&2, R>) -> Maybe<&2, R>:
  match st:
    case Con{El.u{y}, r1}: Pop.u(R, r1, x => r => fuu(x, y, r))
    case Con{El.t{b}, r1}: Pop.t(R, r1, a => r => ftt(a, b, r))
    case _: None{}

def pop.any.ok(-R: Data, st: Els(), -f: El -> Els() -> Maybe<&2, R>, -z: R, -G: Els() -> Type,
  h: {Pop.any(R, st, f) == Some{z} : Maybe<&2, R>},
  ok: @+x: El -> @+r: Els() -> {f(x, r) == Some{z} : Maybe<&2, R>} -> G(Con{x, r})) -> G(st):
  match st h:
    case Con{+x, +r} h0: ok(x, r, h0)
    case Nil{} h0: K.none.some(R, G(Nil{}), z, h0)

def pop.w.ok(-R: Data, st: Els(), -f: U32 -> U32 -> Els() -> Maybe<&2, R>, -z: R, -G: Els() -> Type,
  h: {Pop.w(R, st, f) == Some{z} : Maybe<&2, R>},
  ok: @+h0: U32 -> @+l0: U32 -> @+r: Els() -> {f(h0, l0, r) == Some{z} : Maybe<&2, R>} -> G(Con{El.w{h0, l0}, r})) -> G(st):
  match st h:
    case Con{El.w{+h0, +l0}, +r} eq: ok(h0, l0, r, eq)
    case Nil{} eq: K.none.some(R, G(Nil{}), z, eq)
    case Con{El.u{+x}, +r} eq: K.none.some(R, G(Con{El.u{x}, r}), z, eq)
    case Con{El.t{+b}, +r} eq: K.none.some(R, G(Con{El.t{b}, r}), z, eq)

def pop.u.ok(-R: Data, st: Els(), -f: U32 -> Els() -> Maybe<&2, R>, -z: R, -G: Els() -> Type,
  h: {Pop.u(R, st, f) == Some{z} : Maybe<&2, R>},
  ok: @+x: U32 -> @+r: Els() -> {f(x, r) == Some{z} : Maybe<&2, R>} -> G(Con{El.u{x}, r})) -> G(st):
  match st h:
    case Con{El.u{+x}, +r} eq: ok(x, r, eq)
    case Nil{} eq: K.none.some(R, G(Nil{}), z, eq)
    case Con{El.w{+h0, +l0}, +r} eq: K.none.some(R, G(Con{El.w{h0, l0}, r}), z, eq)
    case Con{El.t{+b}, +r} eq: K.none.some(R, G(Con{El.t{b}, r}), z, eq)

def pop.t.ok(-R: Data, st: Els(), -f: Bool -> Els() -> Maybe<&2, R>, -z: R, -G: Els() -> Type,
  h: {Pop.t(R, st, f) == Some{z} : Maybe<&2, R>},
  ok: @+b: Bool -> @+r: Els() -> {f(b, r) == Some{z} : Maybe<&2, R>} -> G(Con{El.t{b}, r})) -> G(st):
  match st h:
    case Con{El.t{+b}, +r} eq: ok(b, r, eq)
    case Nil{} eq: K.none.some(R, G(Nil{}), z, eq)
    case Con{El.w{+h0, +l0}, +r} eq: K.none.some(R, G(Con{El.w{h0, l0}, r}), z, eq)
    case Con{El.u{+x}, +r} eq: K.none.some(R, G(Con{El.u{x}, r}), z, eq)

def pop.ww.ok(-R: Data, st: Els(), -f: U32 -> U32 -> U32 -> U32 -> Els() -> Maybe<&2, R>, -z: R, -G: Els() -> Type,
  h: {Pop.ww(R, st, f) == Some{z} : Maybe<&2, R>},
  ok: @+h1: U32 -> @+l1: U32 -> @+h2: U32 -> @+l2: U32 -> @+r: Els() -> {f(h1, l1, h2, l2, r) == Some{z} : Maybe<&2, R>} -> G(Con{El.w{h2, l2}, Con{El.w{h1, l1}, r}})) -> G(st):
  pop.w.ok(R, st, h2 => l2 => r1 => Pop.w(R, r1, h1 => l1 => r => f(h1, l1, h2, l2, r)), z, G, h,
    +h2 => +l2 => +r1 => eq => pop.w.ok(R, r1, h1 => l1 => r => f(h1, l1, h2, l2, r), z, r0 => G(Con{El.w{h2, l2}, r0}), eq, +h1 => +l1 => +r => ok(h1, l1, h2, l2, r)))

def pop.uu.ok(-R: Data, st: Els(), -f: U32 -> U32 -> Els() -> Maybe<&2, R>, -z: R, -G: Els() -> Type,
  h: {Pop.uu(R, st, f) == Some{z} : Maybe<&2, R>},
  ok: @+x: U32 -> @+y: U32 -> @+r: Els() -> {f(x, y, r) == Some{z} : Maybe<&2, R>} -> G(Con{El.u{y}, Con{El.u{x}, r}})) -> G(st):
  pop.u.ok(R, st, y => r1 => Pop.u(R, r1, x => r => f(x, y, r)), z, G, h,
    +y => +r1 => eq => pop.u.ok(R, r1, x => r => f(x, y, r), z, r0 => G(Con{El.u{y}, r0}), eq, +x => +r => ok(x, y, r)))

def pop.ut.ok(-R: Data, st: Els(), -fu: U32 -> Els() -> Maybe<&2, R>, -ft: Bool -> Els() -> Maybe<&2, R>, -z: R, -G: Els() -> Type,
  h: {Pop.ut(R, st, fu, ft) == Some{z} : Maybe<&2, R>},
  oku: @+x: U32 -> @+r: Els() -> {fu(x, r) == Some{z} : Maybe<&2, R>} -> G(Con{El.u{x}, r}),
  okt: @+b: Bool -> @+r: Els() -> {ft(b, r) == Some{z} : Maybe<&2, R>} -> G(Con{El.t{b}, r})) -> G(st):
  match st h:
    case Con{El.u{+x}, +r} eq: oku(x, r, eq)
    case Con{El.t{+b}, +r} eq: okt(b, r, eq)
    case Nil{} eq: K.none.some(R, G(Nil{}), z, eq)
    case Con{El.w{+h0, +l0}, +r} eq: K.none.some(R, G(Con{El.w{h0, l0}, r}), z, eq)

def pop.uutt.ok(-R: Data, st: Els(), -fuu: U32 -> U32 -> Els() -> Maybe<&2, R>, -ftt: Bool -> Bool -> Els() -> Maybe<&2, R>, -z: R, -G: Els() -> Type,
  h: {Pop.uutt(R, st, fuu, ftt) == Some{z} : Maybe<&2, R>},
  okuu: @+x: U32 -> @+y: U32 -> @+r: Els() -> {fuu(x, y, r) == Some{z} : Maybe<&2, R>} -> G(Con{El.u{y}, Con{El.u{x}, r}}),
  oktt: @+a: Bool -> @+b: Bool -> @+r: Els() -> {ftt(a, b, r) == Some{z} : Maybe<&2, R>} -> G(Con{El.t{b}, Con{El.t{a}, r}})) -> G(st):
  match st h:
    case Con{El.u{+y}, +r1} eq: pop.u.ok(R, r1, x => r => fuu(x, y, r), z, r0 => G(Con{El.u{y}, r0}), eq, +x => +r => okuu(x, y, r))
    case Con{El.t{+b}, +r1} eq: pop.t.ok(R, r1, a => r => ftt(a, b, r), z, r0 => G(Con{El.t{b}, r0}), eq, +a => +r => oktt(a, b, r))
    case Nil{} eq: K.none.some(R, G(Nil{}), z, eq)
    case Con{El.w{+h0, +l0}, +r} eq: K.none.some(R, G(Con{El.w{h0, l0}, r}), z, eq)

# the stack after one operation
def Op.exec(o: C.Op, st: Els()) -> Maybe<&2, Els()>:
  match o:
    case C.Op.drop{}: Pop.any(Els(), st, _ => r => Some{r})
    case C.Op.select{}: Pop.t(Els(), st, +b => r1 => Pop.ww(Els(), r1, h1 => l1 => h2 => l2 => r => Some{Con{El.w{Bool.pick(U32, b, h1, h2), Bool.pick(U32, b, l1, l2)}, r}}))
    case C.Op.eqz{}: Pop.w(Els(), st, h => l => r => Some{Con{El.t{Bool.and(U32.is_zero(h), U32.is_zero(l))}, r}})
    case C.Op.bin{p}: Pop.ww(Els(), st, h1 => l1 => h2 => l2 => r => Pushed(Bin.exec(p, h1, l1, h2, l2), r))
    case C.Op.un{p}: Pop.w(Els(), st, h => l => r => Some{Con{Un.exec(p, H.W64(h, l)), r}})
    case C.Op.rel{p}: Pop.ww(Els(), st, h1 => l1 => h2 => l2 => r => Some{Con{El.t{Rel.exec(p, h1, l1, h2, l2)}, r}})
    case C.Op.eqz32{}: Pop.ut(Els(), st, x => r => Some{Con{El.t{U32.is_zero(x)}, r}}, b => r => Some{Con{El.t{Bool.not(b)}, r}})
    case C.Op.bin32{+p}: Pop.uutt(Els(), st, x => y => r => Pushed(Bin32.exec(p, x, y), r), a => b => r => Pushed(Tests.exec(p, a, b), r))
    case C.Op.rel32{p}: Pop.uu(Els(), st, x => y => r => Some{Con{El.t{Ex.Wasm.rel(p, x, y)}, r}})
    case C.Op.wrap{}: Pop.w(Els(), st, _ => l => r => Some{Con{El.u{l}, r}})
    case C.Op.extend{False{}}: Pop.ut(Els(), st, x => r => Some{Con{El.w{0, x}, r}}, b => r => Some{Con{El.w{0, Bool.to_u32(b)}, r}})
    case C.Op.extend{True{}}: Pop.u(Els(), st, +x => r => Some{Con{El.w{Bool.pick(U32, H.sign(x), 4294967295, 0), x}, r}})
    case C.Op.unreachable{}: None{}
    case C.Op.return{}: None{}

# What the model does
# -------------------

def El.word(x: El) -> Word(Nu.n64()):
  match x:
    case El.w{h, l}: H.W64(h, l)
    case _: Word.zero(Nu.n64())

def some.eq(-a: Word(Nu.n64()), -b: Word(Nu.n64()), h: {a == b : Word(Nu.n64())}) -> {Some{a} == Some{b} : Maybe<&2, Word(Nu.n64())>}:
  Equal.cong(Word(Nu.n64()), Maybe<&2, Word(Nu.n64())>, w => Some{w}, a, b, h)

def Bin.Goal(o: Sx.Wasm.Binop, h1: U32, l1: U32, h2: U32, l2: U32, x: El) -> Data:
  K.P2({Ex.Wasm.ibinop(Nu.n64(), o, H.W64(h1, l1), H.W64(h2, l2)) == Some{El.word(x)} : Maybe<&2, Word(Nu.n64())>}, {S.V(El.word(x)) == El.val(x) : Sx.Wasm.Value})

def bin.ok(-w: Word(Nu.n64()), +h: U32, +l: U32, +x: El, eq: {w == H.W64(h, l) : Word(Nu.n64())}, hs: {Some{El.w{h, l}} == Some{x} : Maybe<&2, El>}) ->
  K.P2({Some{w} == Some{El.word(x)} : Maybe<&2, Word(Nu.n64())>}, {S.V(El.word(x)) == El.val(x) : Sx.Wasm.Value}):
  %K.some.inj(El, El.w{h, l}, x, hs) : K.P2({Some{w} == Some{El.word(_)} : Maybe<&2, Word(Nu.n64())>}, {S.V(El.word(_)) == El.val(_) : Sx.Wasm.Value})
  (some.eq(w, H.W64(h, l), eq), {==})

def div.of(z: Bool, +h1: U32, +l1: U32, +h2: U32, +l2: U32, +x: El, e: {Sd.Word.is_zero(Nu.n64(), H.W64(h2, l2)) == z : Bool}, h: {Div.exec(z, El.w{H.hi(H.Quot(h1, l1, h2, l2)), H.lo(H.Quot(h1, l1, h2, l2))}) == Some{x} : Maybe<&2, El>}) -> Bin.Goal(Sx.Wasm.Binop.div{False{}}, h1, l1, h2, l2, x):
  match z:
    case True{}: K.none.some(El, Bin.Goal(Sx.Wasm.Binop.div{False{}}, h1, l1, h2, l2, x), x, h)
    case False{}:
      +w = H.Quot(h1, l1, h2, l2)
      %Equal.sym(Bool, Sd.Word.is_zero(Nu.n64(), H.W64(h2, l2)), False{}, e) : K.P2({In.Int.div_u.if(Nu.n64(), _, H.W64(h1, l1), H.W64(h2, l2)) == Some{El.word(x)} : Maybe<&2, Word(Nu.n64())>}, {S.V(El.word(x)) == El.val(x) : Sx.Wasm.Value})
      bin.ok(w, H.hi(w), H.lo(w), x, Equal.sym(Word(Nu.n64()), H.W64(H.hi(w), H.lo(w)), w, H.eta(w)), h)

def rem.of(z: Bool, +h1: U32, +l1: U32, +h2: U32, +l2: U32, +x: El, e: {Sd.Word.is_zero(Nu.n64(), H.W64(h2, l2)) == z : Bool}, h: {Div.exec(z, El.w{H.hi(H.Rest(h1, l1, h2, l2)), H.lo(H.Rest(h1, l1, h2, l2))}) == Some{x} : Maybe<&2, El>}) -> Bin.Goal(Sx.Wasm.Binop.rem{False{}}, h1, l1, h2, l2, x):
  match z:
    case True{}: K.none.some(El, Bin.Goal(Sx.Wasm.Binop.rem{False{}}, h1, l1, h2, l2, x), x, h)
    case False{}:
      +w = H.Rest(h1, l1, h2, l2)
      %Equal.sym(Bool, Sd.Word.is_zero(Nu.n64(), H.W64(h2, l2)), False{}, e) : K.P2({In.Int.rem_u.if(Nu.n64(), _, H.W64(h1, l1), H.W64(h2, l2)) == Some{El.word(x)} : Maybe<&2, Word(Nu.n64())>}, {S.V(El.word(x)) == El.val(x) : Sx.Wasm.Value})
      bin.ok(w, H.hi(w), H.lo(w), x, Equal.sym(Word(Nu.n64()), H.W64(H.hi(w), H.lo(w)), w, H.eta(w)), h)

def bin.of(o: Sx.Wasm.Binop, +h1: U32, +l1: U32, +h2: U32, +l2: U32, +x: El, h: {Bin.exec(o, h1, l1, h2, l2) == Some{x} : Maybe<&2, El>}) -> Bin.Goal(o, h1, l1, h2, l2, x):
  match o:
    case Sx.Wasm.Binop.add{}: bin.ok(Word.add(Nu.n64(), H.W64(h1, l1), H.W64(h2, l2)), H.plus(h1, h2, H.carry(l1, l2)), U32.add(l1, l2), x, H.add(h1, l1, h2, l2), h)
    case Sx.Wasm.Binop.sub{}: bin.ok(Word.sub(Nu.n64(), H.W64(h1, l1), H.W64(h2, l2)), H.minus(h1, h2, U32.is_ge(l1, l2)), U32.sub(l1, l2), x, H.sub(h1, l1, h2, l2), h)
    case Sx.Wasm.Binop.mul{}: +w = Word.mul(Nu.n64(), H.W64(h1, l1), H.W64(h2, l2)); bin.ok(w, H.hi(w), H.lo(w), x, Equal.sym(Word(Nu.n64()), H.W64(H.hi(w), H.lo(w)), w, H.eta(w)), h)
    case Sx.Wasm.Binop.div{False{}}: div.of(Bool.and(U32.is_zero(h2), U32.is_zero(l2)), h1, l1, h2, l2, x, H.is_zero(h2, l2), h)
    case Sx.Wasm.Binop.rem{False{}}: rem.of(Bool.and(U32.is_zero(h2), U32.is_zero(l2)), h1, l1, h2, l2, x, H.is_zero(h2, l2), h)
    case Sx.Wasm.Binop.and{}: bin.ok(Word.and(Nu.n64(), H.W64(h1, l1), H.W64(h2, l2)), U32.and(h1, h2), U32.and(l1, l2), x, H.and(h1, l1, h2, l2), h)
    case Sx.Wasm.Binop.or{}: bin.ok(Word.or(Nu.n64(), H.W64(h1, l1), H.W64(h2, l2)), U32.or(h1, h2), U32.or(l1, l2), x, H.or(h1, l1, h2, l2), h)
    case Sx.Wasm.Binop.xor{}: bin.ok(Word.xor(Nu.n64(), H.W64(h1, l1), H.W64(h2, l2)), U32.xor(h1, h2), U32.xor(l1, l2), x, H.xor(h1, l1, h2, l2), h)
    case Sx.Wasm.Binop.shl{}:
      %amount.is(h2, l2) : K.P2({Some{Sd.Word.shl_by(Nu.n64(), _, H.W64(h1, l1))} == Some{El.word(x)} : Maybe<&2, Word(Nu.n64())>}, {S.V(El.word(x)) == El.val(x) : Sx.Wasm.Value})
      bin.ok(Sd.Word.shl_by(Nu.n64(), Amount(h2, l2), H.W64(h1, l1)), Shl.hi(Amount(h2, l2), h1, l1), Shl.lo(Amount(h2, l2), l1), x, shl(Amount(h2, l2), h1, l1), h)
    case Sx.Wasm.Binop.shr{False{}}:
      %amount.is(h2, l2) : K.P2({Some{Sd.Word.shr_by(Nu.n64(), _, H.W64(h1, l1))} == Some{El.word(x)} : Maybe<&2, Word(Nu.n64())>}, {S.V(El.word(x)) == El.val(x) : Sx.Wasm.Value})
      bin.ok(Sd.Word.shr_by(Nu.n64(), Amount(h2, l2), H.W64(h1, l1)), Shr.hi(Amount(h2, l2), h1, l1), Shr.lo(Amount(h2, l2), h1, l1), x, shr(Amount(h2, l2), h1, l1), h)
    case Sx.Wasm.Binop.div{True{}}: K.none.some(El, Bin.Goal(Sx.Wasm.Binop.div{True{}}, h1, l1, h2, l2, x), x, h)
    case Sx.Wasm.Binop.rem{True{}}: K.none.some(El, Bin.Goal(Sx.Wasm.Binop.rem{True{}}, h1, l1, h2, l2, x), x, h)
    case Sx.Wasm.Binop.shr{True{}}: K.none.some(El, Bin.Goal(Sx.Wasm.Binop.shr{True{}}, h1, l1, h2, l2, x), x, h)
    case Sx.Wasm.Binop.rotl{}: K.none.some(El, Bin.Goal(Sx.Wasm.Binop.rotl{}, h1, l1, h2, l2, x), x, h)
    case Sx.Wasm.Binop.rotr{}: K.none.some(El, Bin.Goal(Sx.Wasm.Binop.rotr{}, h1, l1, h2, l2, x), x, h)
    case Sx.Wasm.Binop.fdiv{}: K.none.some(El, Bin.Goal(Sx.Wasm.Binop.fdiv{}, h1, l1, h2, l2, x), x, h)
    case Sx.Wasm.Binop.min{}: K.none.some(El, Bin.Goal(Sx.Wasm.Binop.min{}, h1, l1, h2, l2, x), x, h)
    case Sx.Wasm.Binop.max{}: K.none.some(El, Bin.Goal(Sx.Wasm.Binop.max{}, h1, l1, h2, l2, x), x, h)
    case Sx.Wasm.Binop.copysign{}: K.none.some(El, Bin.Goal(Sx.Wasm.Binop.copysign{}, h1, l1, h2, l2, x), x, h)

def ge.lt(c: Cmp) -> {Cmp.is_ge(c) == Bool.not(Cmp.is_lt(c)) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def rel.of(o: Sx.Wasm.Relop, +h1: U32, +l1: U32, +h2: U32, +l2: U32) -> {Ex.Wasm.irelop(Nu.n64(), o, H.W64(h1, l1), H.W64(h2, l2)) == Rel.exec(o, h1, l1, h2, l2) : Bool}:
  match o:
    case Sx.Wasm.Relop.eq{}: H.is_eq(h1, l1, h2, l2)
    case Sx.Wasm.Relop.lt{False{}}: H.is_lt(h1, l1, h2, l2)
    case Sx.Wasm.Relop.ge{False{}}:
      %H.is_lt(h1, l1, h2, l2) : {In.Int.is_ge_u(Nu.n64(), H.W64(h1, l1), H.W64(h2, l2)) == Bool.not(_) : Bool}
      ge.lt(Word.cmp(Nu.n64(), H.W64(h1, l1), H.W64(h2, l2)))
    case Sx.Wasm.Relop.ne{}: {==}
    case Sx.Wasm.Relop.lt{True{}}: {==}
    case Sx.Wasm.Relop.gt{True{}}: {==}
    case Sx.Wasm.Relop.gt{False{}}: {==}
    case Sx.Wasm.Relop.le{True{}}: {==}
    case Sx.Wasm.Relop.le{False{}}: {==}
    case Sx.Wasm.Relop.ge{True{}}: {==}
    case Sx.Wasm.Relop.flt{}: {==}
    case Sx.Wasm.Relop.fgt{}: {==}
    case Sx.Wasm.Relop.fle{}: {==}
    case Sx.Wasm.Relop.fge{}: {==}

def and.of(c: Bool, +x: U32, +y: U32, h: {U32.is_eq(y, 1) == c : Bool}) -> {S.I(U32.and(x, y)) == El.val(Bool.pick(El, c, El.t{U321.Bit(x)}, El.u{U32.and(x, y)})) : Sx.Wasm.Value}:
  match c:
    case False{}: {==}
    case True{}:
      %Equal.sym(U32, y, 1, U321.u32.eq(y, 1, h)) : {S.I(U32.and(x, _)) == S.T(U321.Bit(x)) : Sx.Wasm.Value}
      Equal.cong(U32, Sx.Wasm.Value, u => S.I(u), U32.and(x, 1), Bool.to_u32(U321.Bit(x)), U321.and.one(x))

def mul.of(x: U32, y: U32) -> {Ex.Wasm.op(Sx.Wasm.Binop.mul{}, x, y) == Some{U32.mul(x, y)} : Maybe<&2, U32>}:
  match x y:
    case U32{_} U32{_}: {==}

def Bin32.Goal(o: Sx.Wasm.Binop, x: U32, y: U32, z: El) -> Data:
  Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(o, x, y) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(z) : Sx.Wasm.Value})>

def bin32.ok(+u: U32, +z: El, h: {Some{El.u{u}} == Some{z} : Maybe<&2, El>}) -> Sigma<&2, &2, U32, v => K.P2({Some{u} == Some{v} : Maybe<&2, U32>}, {S.I(v) == El.val(z) : Sx.Wasm.Value})>:
  %K.some.inj(El, El.u{u}, z, h) : Sigma<&2, &2, U32, v => K.P2({Some{u} == Some{v} : Maybe<&2, U32>}, {S.I(v) == El.val(_) : Sx.Wasm.Value})>
  (u, ({==}, {==}))

def bin32.of(o: Sx.Wasm.Binop, +x: U32, +y: U32, +z: El, h: {Bin32.exec(o, x, y) == Some{z} : Maybe<&2, El>}) -> Bin32.Goal(o, x, y, z):
  match o:
    case Sx.Wasm.Binop.add{}: bin32.ok(U32.add(x, y), z, h)
    case Sx.Wasm.Binop.sub{}: bin32.ok(U32.sub(x, y), z, h)
    case Sx.Wasm.Binop.mul{}:
      %K.some.inj(El, El.u{U32.mul(x, y)}, z, h) : Sigma<&2, &2, U32, u => K.P2({Ex.Wasm.op(Sx.Wasm.Binop.mul{}, x, y) == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(_) : Sx.Wasm.Value})>
      (U32.mul(x, y), (mul.of(x, y), {==}))
    case Sx.Wasm.Binop.and{}:
      %K.some.inj(El, Bool.pick(El, U32.is_eq(y, 1), El.t{U321.Bit(x)}, El.u{U32.and(x, y)}), z, h) : Sigma<&2, &2, U32, u => K.P2({Some{U32.and(x, y)} == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(_) : Sx.Wasm.Value})>
      (U32.and(x, y), ({==}, and.of(U32.is_eq(y, 1), x, y, {==})))
    case Sx.Wasm.Binop.or{}: bin32.ok(U32.or(x, y), z, h)
    case Sx.Wasm.Binop.shl{}: bin32.ok(U32.shln(x, U32.to_nat(U32.and(y, 31))), z, h)
    case Sx.Wasm.Binop.shr{False{}}: bin32.ok(U32.shrn(x, U32.to_nat(U32.and(y, 31))), z, h)
    case Sx.Wasm.Binop.div{True{}}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.div{True{}}, x, y, z), z, h)
    case Sx.Wasm.Binop.div{False{}}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.div{False{}}, x, y, z), z, h)
    case Sx.Wasm.Binop.rem{True{}}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.rem{True{}}, x, y, z), z, h)
    case Sx.Wasm.Binop.rem{False{}}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.rem{False{}}, x, y, z), z, h)
    case Sx.Wasm.Binop.xor{}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.xor{}, x, y, z), z, h)
    case Sx.Wasm.Binop.shr{True{}}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.shr{True{}}, x, y, z), z, h)
    case Sx.Wasm.Binop.rotl{}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.rotl{}, x, y, z), z, h)
    case Sx.Wasm.Binop.rotr{}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.rotr{}, x, y, z), z, h)
    case Sx.Wasm.Binop.fdiv{}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.fdiv{}, x, y, z), z, h)
    case Sx.Wasm.Binop.min{}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.min{}, x, y, z), z, h)
    case Sx.Wasm.Binop.max{}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.max{}, x, y, z), z, h)
    case Sx.Wasm.Binop.copysign{}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.copysign{}, x, y, z), z, h)

def tests.of(o: Sx.Wasm.Binop, +a: Bool, +b: Bool, +z: El, h: {Tests.exec(o, a, b) == Some{z} : Maybe<&2, El>}) -> Bin32.Goal(o, Bool.to_u32(a), Bool.to_u32(b), z):
  match o:
    case Sx.Wasm.Binop.and{}:
      %K.some.inj(El, El.t{Bool.and(a, b)}, z, h) : Sigma<&2, &2, U32, u => K.P2({Some{U32.and(Bool.to_u32(a), Bool.to_u32(b))} == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(_) : Sx.Wasm.Value})>
      (U32.and(Bool.to_u32(a), Bool.to_u32(b)), ({==}, Equal.cong(U32, Sx.Wasm.Value, u => S.I(u), U32.and(Bool.to_u32(a), Bool.to_u32(b)), Bool.to_u32(Bool.and(a, b)), S.both(a, b))))
    case Sx.Wasm.Binop.or{}:
      %K.some.inj(El, El.t{Bool.or(a, b)}, z, h) : Sigma<&2, &2, U32, u => K.P2({Some{U32.or(Bool.to_u32(a), Bool.to_u32(b))} == Some{u} : Maybe<&2, U32>}, {S.I(u) == El.val(_) : Sx.Wasm.Value})>
      (U32.or(Bool.to_u32(a), Bool.to_u32(b)), ({==}, Equal.cong(U32, Sx.Wasm.Value, u => S.I(u), U32.or(Bool.to_u32(a), Bool.to_u32(b)), Bool.to_u32(Bool.or(a, b)), S.either(a, b))))
    case Sx.Wasm.Binop.add{}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.add{}, Bool.to_u32(a), Bool.to_u32(b), z), z, h)
    case Sx.Wasm.Binop.sub{}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.sub{}, Bool.to_u32(a), Bool.to_u32(b), z), z, h)
    case Sx.Wasm.Binop.mul{}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.mul{}, Bool.to_u32(a), Bool.to_u32(b), z), z, h)
    case Sx.Wasm.Binop.div{True{}}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.div{True{}}, Bool.to_u32(a), Bool.to_u32(b), z), z, h)
    case Sx.Wasm.Binop.div{False{}}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.div{False{}}, Bool.to_u32(a), Bool.to_u32(b), z), z, h)
    case Sx.Wasm.Binop.rem{True{}}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.rem{True{}}, Bool.to_u32(a), Bool.to_u32(b), z), z, h)
    case Sx.Wasm.Binop.rem{False{}}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.rem{False{}}, Bool.to_u32(a), Bool.to_u32(b), z), z, h)
    case Sx.Wasm.Binop.xor{}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.xor{}, Bool.to_u32(a), Bool.to_u32(b), z), z, h)
    case Sx.Wasm.Binop.shl{}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.shl{}, Bool.to_u32(a), Bool.to_u32(b), z), z, h)
    case Sx.Wasm.Binop.shr{True{}}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.shr{True{}}, Bool.to_u32(a), Bool.to_u32(b), z), z, h)
    case Sx.Wasm.Binop.shr{False{}}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.shr{False{}}, Bool.to_u32(a), Bool.to_u32(b), z), z, h)
    case Sx.Wasm.Binop.rotl{}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.rotl{}, Bool.to_u32(a), Bool.to_u32(b), z), z, h)
    case Sx.Wasm.Binop.rotr{}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.rotr{}, Bool.to_u32(a), Bool.to_u32(b), z), z, h)
    case Sx.Wasm.Binop.fdiv{}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.fdiv{}, Bool.to_u32(a), Bool.to_u32(b), z), z, h)
    case Sx.Wasm.Binop.min{}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.min{}, Bool.to_u32(a), Bool.to_u32(b), z), z, h)
    case Sx.Wasm.Binop.max{}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.max{}, Bool.to_u32(a), Bool.to_u32(b), z), z, h)
    case Sx.Wasm.Binop.copysign{}: K.none.some(El, Bin32.Goal(Sx.Wasm.Binop.copysign{}, Bool.to_u32(a), Bool.to_u32(b), z), z, h)

# one operation: the model gets from the stack st to st2
def Step(-fx: Ex.Wasm.Fixed, +e: S.Env, o: C.Op, +k: V.Code(), st: Els(), +base: Values(), +ls: Values(), +s: Ex.Wasm.Store, st2: Els()) -> Data:
  {R.Cfg.step(fx, S.At(e, Con{C.Op.instr(o), k}, Vals(st, base), ls, s)) == S.At(e, k, Vals(st2, base), ls, s) : R.Cfg}

def pick.word(b: Bool, -h1: U32, -l1: U32, -h2: U32, -l2: U32) -> {Bool.pick(Sx.Wasm.Value, b, S.V(H.W64(h1, l1)), S.V(H.W64(h2, l2))) == S.V(H.W64(Bool.pick(U32, b, h1, h2), Bool.pick(U32, b, l1, l2))) : Sx.Wasm.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def bin.got(-p: Sx.Wasm.Binop, -h1: U32, -l1: U32, -h2: U32, -l2: U32, -x: El, q: Bin.Goal(p, h1, l1, h2, l2, x),
  -fx: Ex.Wasm.Fixed, +e: S.Env, -k: V.Code(), -r: Els(), -base: Values(), -ls: Values(), +s: Ex.Wasm.Store) ->
  Step(fx, e, C.Op.bin{p}, k, Con{El.w{h2, l2}, Con{El.w{h1, l1}, r}}, base, ls, s, Con{x, r}):
  (q1, q2) = q
  %q2 : {R.Cfg.step(fx, S.At(e, Con{C.Op.instr(C.Op.bin{p}), k}, Con{S.V(H.W64(h2, l2)), Con{S.V(H.W64(h1, l1)), Vals(r, base)}}, ls, s)) == S.At(e, k, Con{_, Vals(r, base)}, ls, s) : R.Cfg}
  S.bin(fx, e, p, H.W64(h1, l1), H.W64(h2, l2), El.word(x), k, Vals(r, base), ls, s, q1)

def bin.run(m: Maybe<&2, El>, +p: Sx.Wasm.Binop, +h1: U32, +l1: U32, +h2: U32, +l2: U32, -fx: Ex.Wasm.Fixed, +e: S.Env, -k: V.Code(), +r: Els(), -base: Values(), -ls: Values(), +s: Ex.Wasm.Store, +st2: Els(),
  +q: {Bin.exec(p, h1, l1, h2, l2) == m : Maybe<&2, El>}, h: {Pushed(m, r) == Some{st2} : Maybe<&2, Els()>}) -> Step(fx, e, C.Op.bin{p}, k, Con{El.w{h2, l2}, Con{El.w{h1, l1}, r}}, base, ls, s, st2):
  match m:
    case None{}: K.none.some(Els(), Step(fx, e, C.Op.bin{p}, k, Con{El.w{h2, l2}, Con{El.w{h1, l1}, r}}, base, ls, s, st2), st2, h)
    case Some{+x}:
      %K.some.inj(Els(), Con{x, r}, st2, h) : Step(fx, e, C.Op.bin{p}, k, Con{El.w{h2, l2}, Con{El.w{h1, l1}, r}}, base, ls, s, _)
      bin.got(p, h1, l1, h2, l2, x, bin.of(p, h1, l1, h2, l2, x, q), fx, e, k, r, base, ls, s)

def bin32.got(-p: Sx.Wasm.Binop, -x: U32, -y: U32, -z: El, q: Bin32.Goal(p, x, y, z),
  -fx: Ex.Wasm.Fixed, +e: S.Env, -k: V.Code(), -st: Values(), -ls: Values(), +s: Ex.Wasm.Store) ->
  {R.Cfg.step(fx, S.At(e, Con{C.Op.instr(C.Op.bin32{p}), k}, Con{S.I(y), Con{S.I(x), st}}, ls, s)) == S.At(e, k, Con{El.val(z), st}, ls, s) : R.Cfg}:
  (u, r) = q
  (q1, q2) = r
  %q2 : {R.Cfg.step(fx, S.At(e, Con{C.Op.instr(C.Op.bin32{p}), k}, Con{S.I(y), Con{S.I(x), st}}, ls, s)) == S.At(e, k, Con{_, st}, ls, s) : R.Cfg}
  S.bin32(fx, e, p, x, y, u, k, st, ls, s, q1)

def bin32.run(m: Maybe<&2, El>, +p: Sx.Wasm.Binop, +x: U32, +y: U32, -fx: Ex.Wasm.Fixed, +e: S.Env, -k: V.Code(), +r: Els(), -base: Values(), -ls: Values(), +s: Ex.Wasm.Store, +st2: Els(),
  +q: {Bin32.exec(p, x, y) == m : Maybe<&2, El>}, h: {Pushed(m, r) == Some{st2} : Maybe<&2, Els()>}) -> Step(fx, e, C.Op.bin32{p}, k, Con{El.u{y}, Con{El.u{x}, r}}, base, ls, s, st2):
  match m:
    case None{}: K.none.some(Els(), Step(fx, e, C.Op.bin32{p}, k, Con{El.u{y}, Con{El.u{x}, r}}, base, ls, s, st2), st2, h)
    case Some{+z}:
      %K.some.inj(Els(), Con{z, r}, st2, h) : Step(fx, e, C.Op.bin32{p}, k, Con{El.u{y}, Con{El.u{x}, r}}, base, ls, s, _)
      bin32.got(p, x, y, z, bin32.of(p, x, y, z, q), fx, e, k, Vals(r, base), ls, s)

def tests.run(m: Maybe<&2, El>, +p: Sx.Wasm.Binop, +a: Bool, +b: Bool, -fx: Ex.Wasm.Fixed, +e: S.Env, -k: V.Code(), +r: Els(), -base: Values(), -ls: Values(), +s: Ex.Wasm.Store, +st2: Els(),
  +q: {Tests.exec(p, a, b) == m : Maybe<&2, El>}, h: {Pushed(m, r) == Some{st2} : Maybe<&2, Els()>}) -> Step(fx, e, C.Op.bin32{p}, k, Con{El.t{b}, Con{El.t{a}, r}}, base, ls, s, st2):
  match m:
    case None{}: K.none.some(Els(), Step(fx, e, C.Op.bin32{p}, k, Con{El.t{b}, Con{El.t{a}, r}}, base, ls, s, st2), st2, h)
    case Some{+z}:
      %K.some.inj(Els(), Con{z, r}, st2, h) : Step(fx, e, C.Op.bin32{p}, k, Con{El.t{b}, Con{El.t{a}, r}}, base, ls, s, _)
      bin32.got(p, Bool.to_u32(a), Bool.to_u32(b), z, tests.of(p, a, b, z, q), fx, e, k, Vals(r, base), ls, s)

def step.inj(-fx: Ex.Wasm.Fixed, +e: S.Env, -o: C.Op, -k: V.Code(), -st: Els(), -base: Values(), -ls: Values(), +s: Ex.Wasm.Store, +st1: Els(), +st2: Els(),
  eq: {Some{st1} == Some{st2} : Maybe<&2, Els()>}, p: Step(fx, e, o, k, st, base, ls, s, st1)) -> Step(fx, e, o, k, st, base, ls, s, st2):
  %K.some.inj(Els(), st1, st2, eq) : Step(fx, e, o, k, st, base, ls, s, _)
  p

def op.run(o: C.Op, st: Els(), -fx: Ex.Wasm.Fixed, +e: S.Env, -k: V.Code(), -base: Values(), -ls: Values(), +s: Ex.Wasm.Store, +st2: Els(), h: {Op.exec(o, st) == Some{st2} : Maybe<&2, Els()>}) -> Step(fx, e, o, k, st, base, ls, s, st2):
  match o h:
    case C.Op.drop{} h0:
      pop.any.ok(Els(), st, _ => r => Some{r}, st2, st0 => Step(fx, e, C.Op.drop{}, k, st0, base, ls, s, st2), h0,
        +x => +r => eq => step.inj(fx, e, C.Op.drop{}, k, Con{x, r}, base, ls, s, r, st2, eq, S.drop(fx, e, El.val(x), k, Vals(r, base), ls, s)))
    case C.Op.select{} h0:
      pop.t.ok(Els(), st, +b => r1 => Pop.ww(Els(), r1, h1 => l1 => h2 => l2 => r => Some{Con{El.w{Bool.pick(U32, b, h1, h2), Bool.pick(U32, b, l1, l2)}, r}}), st2, st0 => Step(fx, e, C.Op.select{}, k, st0, base, ls, s, st2), h0,
        +b => +r1 => eq1 => pop.ww.ok(Els(), r1, h1 => l1 => h2 => l2 => r => Some{Con{El.w{Bool.pick(U32, b, h1, h2), Bool.pick(U32, b, l1, l2)}, r}}, st2, r0 => Step(fx, e, C.Op.select{}, k, Con{El.t{b}, r0}, base, ls, s, st2), eq1,
          +h1 => +l1 => +h2 => +l2 => +r => eq => step.inj(fx, e, C.Op.select{}, k, Con{El.t{b}, Con{El.w{h2, l2}, Con{El.w{h1, l1}, r}}}, base, ls, s, Con{El.w{Bool.pick(U32, b, h1, h2), Bool.pick(U32, b, l1, l2)}, r}, st2, eq,
            (%pick.word(b, h1, l1, h2, l2) : {R.Cfg.step(fx, S.At(e, Con{C.Op.instr(C.Op.select{}), k}, Vals(Con{El.t{b}, Con{El.w{h2, l2}, Con{El.w{h1, l1}, r}}}, base), ls, s)) == S.At(e, k, Con{_, Vals(r, base)}, ls, s) : R.Cfg};
             S.select(fx, e, b, S.V(H.W64(h1, l1)), S.V(H.W64(h2, l2)), k, Vals(r, base), ls, s)))))
    case C.Op.eqz{} h0:
      pop.w.ok(Els(), st, h1 => l1 => r => Some{Con{El.t{Bool.and(U32.is_zero(h1), U32.is_zero(l1))}, r}}, st2, st0 => Step(fx, e, C.Op.eqz{}, k, st0, base, ls, s, st2), h0,
        +h1 => +l1 => +r => eq => step.inj(fx, e, C.Op.eqz{}, k, Con{El.w{h1, l1}, r}, base, ls, s, Con{El.t{Bool.and(U32.is_zero(h1), U32.is_zero(l1))}, r}, st2, eq,
          (%H.is_zero(h1, l1) : {R.Cfg.step(fx, S.At(e, Con{C.Op.instr(C.Op.eqz{}), k}, Vals(Con{El.w{h1, l1}, r}, base), ls, s)) == S.At(e, k, Con{S.T(_), Vals(r, base)}, ls, s) : R.Cfg}; S.eqz(fx, e, H.W64(h1, l1), k, Vals(r, base), ls, s))))
    case C.Op.rel{+p} h0:
      pop.ww.ok(Els(), st, h1 => l1 => h2 => l2 => r => Some{Con{El.t{Rel.exec(p, h1, l1, h2, l2)}, r}}, st2, st0 => Step(fx, e, C.Op.rel{p}, k, st0, base, ls, s, st2), h0,
        +h1 => +l1 => +h2 => +l2 => +r => eq => step.inj(fx, e, C.Op.rel{p}, k, Con{El.w{h2, l2}, Con{El.w{h1, l1}, r}}, base, ls, s, Con{El.t{Rel.exec(p, h1, l1, h2, l2)}, r}, st2, eq,
          (%rel.of(p, h1, l1, h2, l2) : {R.Cfg.step(fx, S.At(e, Con{C.Op.instr(C.Op.rel{p}), k}, Vals(Con{El.w{h2, l2}, Con{El.w{h1, l1}, r}}, base), ls, s)) == S.At(e, k, Con{S.T(_), Vals(r, base)}, ls, s) : R.Cfg}; S.rel(fx, e, p, H.W64(h1, l1), H.W64(h2, l2), k, Vals(r, base), ls, s))))
    case C.Op.eqz32{} h0:
      pop.ut.ok(Els(), st, x => r => Some{Con{El.t{U32.is_zero(x)}, r}}, b => r => Some{Con{El.t{Bool.not(b)}, r}}, st2, st0 => Step(fx, e, C.Op.eqz32{}, k, st0, base, ls, s, st2), h0,
        +x => +r => eq => step.inj(fx, e, C.Op.eqz32{}, k, Con{El.u{x}, r}, base, ls, s, Con{El.t{U32.is_zero(x)}, r}, st2, eq, S.eqz32(fx, e, x, k, Vals(r, base), ls, s)),
        +b => +r => eq => step.inj(fx, e, C.Op.eqz32{}, k, Con{El.t{b}, r}, base, ls, s, Con{El.t{Bool.not(b)}, r}, st2, eq, (%S.zero(b) : {R.Cfg.step(fx, S.At(e, Con{C.Op.instr(C.Op.eqz32{}), k}, Vals(Con{El.t{b}, r}, base), ls, s)) == S.At(e, k, Con{S.T(_), Vals(r, base)}, ls, s) : R.Cfg}; S.eqz32(fx, e, Bool.to_u32(b), k, Vals(r, base), ls, s))))
    case C.Op.rel32{+p} h0:
      pop.uu.ok(Els(), st, x => y => r => Some{Con{El.t{Ex.Wasm.rel(p, x, y)}, r}}, st2, st0 => Step(fx, e, C.Op.rel32{p}, k, st0, base, ls, s, st2), h0,
        +x => +y => +r => eq => step.inj(fx, e, C.Op.rel32{p}, k, Con{El.u{y}, Con{El.u{x}, r}}, base, ls, s, Con{El.t{Ex.Wasm.rel(p, x, y)}, r}, st2, eq, S.rel32(fx, e, p, x, y, k, Vals(r, base), ls, s)))
    case C.Op.un{+p} h0:
      pop.w.ok(Els(), st, h1 => l1 => r => Some{Con{Un.exec(p, H.W64(h1, l1)), r}}, st2, st0 => Step(fx, e, C.Op.un{p}, k, st0, base, ls, s, st2), h0,
        +h1 => +l1 => +r => eq => step.inj(fx, e, C.Op.un{p}, k, Con{El.w{h1, l1}, r}, base, ls, s, Con{Un.exec(p, H.W64(h1, l1)), r}, st2, eq,
          (+x = Ex.Wasm.iunop64(p, H.W64(h1, l1)); %Equal.sym(Word(Nu.n64()), H.W64(H.hi(x), H.lo(x)), x, H.eta(x)) : {R.Cfg.step(fx, S.At(e, Con{C.Op.instr(C.Op.un{p}), k}, Vals(Con{El.w{h1, l1}, r}, base), ls, s)) == S.At(e, k, Con{S.V(_), Vals(r, base)}, ls, s) : R.Cfg}; S.un(fx, e, p, H.W64(h1, l1), k, Vals(r, base), ls, s))))
    case C.Op.wrap{} h0:
      pop.w.ok(Els(), st, _ => l1 => r => Some{Con{El.u{l1}, r}}, st2, st0 => Step(fx, e, C.Op.wrap{}, k, st0, base, ls, s, st2), h0,
        +h1 => +l1 => +r => eq => step.inj(fx, e, C.Op.wrap{}, k, Con{El.w{h1, l1}, r}, base, ls, s, Con{El.u{l1}, r}, st2, eq,
          (%H.lo.of(h1, l1) : {R.Cfg.step(fx, S.At(e, Con{C.Op.instr(C.Op.wrap{}), k}, Vals(Con{El.w{h1, l1}, r}, base), ls, s)) == S.At(e, k, Con{S.I(_), Vals(r, base)}, ls, s) : R.Cfg}; S.wrap(fx, e, H.W64(h1, l1), k, Vals(r, base), ls, s))))
    case C.Op.extend{False{}} h0:
      pop.ut.ok(Els(), st, x => r => Some{Con{El.w{0, x}, r}}, b => r => Some{Con{El.w{0, Bool.to_u32(b)}, r}}, st2, st0 => Step(fx, e, C.Op.extend{False{}}, k, st0, base, ls, s, st2), h0,
        +x => +r => eq => step.inj(fx, e, C.Op.extend{False{}}, k, Con{El.u{x}, r}, base, ls, s, Con{El.w{0, x}, r}, st2, eq, S.extend(fx, e, x, k, Vals(r, base), ls, s)),
        +b => +r => eq => step.inj(fx, e, C.Op.extend{False{}}, k, Con{El.t{b}, r}, base, ls, s, Con{El.w{0, Bool.to_u32(b)}, r}, st2, eq, S.extend(fx, e, Bool.to_u32(b), k, Vals(r, base), ls, s)))
    case C.Op.extend{True{}} h0:
      pop.u.ok(Els(), st, +x => r => Some{Con{El.w{Bool.pick(U32, H.sign(x), 4294967295, 0), x}, r}}, st2, st0 => Step(fx, e, C.Op.extend{True{}}, k, st0, base, ls, s, st2), h0,
        +x => +r => eq => step.inj(fx, e, C.Op.extend{True{}}, k, Con{El.u{x}, r}, base, ls, s, Con{El.w{Bool.pick(U32, H.sign(x), 4294967295, 0), x}, r}, st2, eq, S.extend_s(fx, e, x, k, Vals(r, base), ls, s)))
    case C.Op.bin{+p} h0:
      pop.ww.ok(Els(), st, h1 => l1 => h2 => l2 => r => Pushed(Bin.exec(p, h1, l1, h2, l2), r), st2, st0 => Step(fx, e, C.Op.bin{p}, k, st0, base, ls, s, st2), h0,
        +h1 => +l1 => +h2 => +l2 => +r => eq => bin.run(Bin.exec(p, h1, l1, h2, l2), p, h1, l1, h2, l2, fx, e, k, r, base, ls, s, st2, {==}, eq))
    case C.Op.bin32{+p} h0:
      pop.uutt.ok(Els(), st, x => y => r => Pushed(Bin32.exec(p, x, y), r), a => b => r => Pushed(Tests.exec(p, a, b), r), st2, st0 => Step(fx, e, C.Op.bin32{p}, k, st0, base, ls, s, st2), h0,
        +x => +y => +r => eq => bin32.run(Bin32.exec(p, x, y), p, x, y, fx, e, k, r, base, ls, s, st2, {==}, eq),
        +a => +b => +r => eq => tests.run(Tests.exec(p, a, b), p, a, b, fx, e, k, r, base, ls, s, st2, {==}, eq))
    case C.Op.unreachable{} h0: K.none.some(Els(), Step(fx, e, C.Op.unreachable{}, k, st, base, ls, s, st2), st2, h0)
    case C.Op.return{} h0: K.none.some(Els(), Step(fx, e, C.Op.return{}, k, st, base, ls, s, st2), st2, h0)

# Fragments
# ---------

type Fr is Data:
  Fr.as{x: C.As}
  Fr.get{}
  Fr.tee{}
  Fr.set{}
  Fr.if{a: List<&2, Fr>, b: List<&2, Fr>}
  Fr.flo{o: F32.Flo}

def Fr.put(+t: U32, fs: List<&2, Fr>, ws: List<&2, C.As>) -> List<&2, C.As>:
  match fs:
    case Nil{}: ws
    case Con{Fr.as{x}, rest}: Con{x, Fr.put(t, rest, ws)}
    case Con{Fr.get{}, rest}: Con{C.As.get{t}, Fr.put(t, rest, ws)}
    case Con{Fr.tee{}, rest}: Con{C.As.tee{t}, Fr.put(t, rest, ws)}
    case Con{Fr.set{}, rest}: Con{C.As.set{t}, Fr.put(t, rest, ws)}
    case Con{Fr.if{a, b}, rest}: Con{C.As.if{Fr.put(t, a, Nil{}), Fr.put(t, b, Nil{})}, Fr.put(t, rest, ws)}
    case Con{Fr.flo{o}, rest}: Con{C.As.flo{o, t}, Fr.put(t, rest, ws)}

type Mc is Data:
  Mc{st: List<&2, El>, hi: U32, lo: U32}

def Mask.hi(m: C.Mask) -> U32:
  match m:
    case C.Mask.no_data{}: 4294967215
    case C.Mask.no_u{}: 4294967231
    case _: 4294967295

def Mask.lo(m: C.Mask) -> U32:
  match m:
    case C.Mask.ones{}: 4294967295
    case C.Mask.aligned{}: 4294967288
    case C.Mask.no_u{}: 4294967295
    case _: 0

def Then.st(r: Maybe<&2, Els()>, more: Els() -> Maybe<&2, Mc>) -> Maybe<&2, Mc>:
  match r:
    case Some{st}: more(st)
    case None{}: None{}

def Then.mc(r: Maybe<&2, Mc>, more: Els() -> U32 -> U32 -> Maybe<&2, Mc>) -> Maybe<&2, Mc>:
  match r:
    case Some{Mc{st, hi, lo}}: more(st, hi, lo)
    case None{}: None{}

def Flo.lo(o: F32.Flo, x: U32, y: U32) -> U32:
  match x y:
    case U32{a} U32{b}: U32{F32.Flo.run(o, a, b)}

def Flo.done(+x: U32, st: Els()) -> Maybe<&2, Mc>:
  Some{Mc{Con{El.w{0, x}, st}, 0, x}}

def Flo.exec(two: Bool, o: F32.Flo, st: Els()) -> Maybe<&2, Mc>:
  match two:
    case True{}: Pop.ww(Mc, st, _ => x => _ => y => r => Flo.done(Flo.lo(o, x, y), r))
    case False{}: Pop.w(Mc, st, _ => +x => r => Flo.done(Flo.lo(o, x, x), r))

def Fr.exec(fs: List<&2, Fr>, +st: Els(), +hi: U32, +lo: U32) -> Maybe<&2, Mc>:
  match fs:
    case Nil{}: Some{Mc{st, hi, lo}}
    case Con{Fr.as{C.As.op{o}}, rest}: Then.st(Op.exec(o, st), st1 => Fr.exec(rest, st1, hi, lo))
    case Con{Fr.as{C.As.i32{x}}, rest}: Fr.exec(rest, Con{El.u{x}, st}, hi, lo)
    case Con{Fr.as{C.As.i64{h, l}}, rest}: Fr.exec(rest, Con{El.w{h, l}, st}, hi, lo)
    case Con{Fr.as{C.As.ten{h, l}}, rest}: Fr.exec(rest, Con{El.w{h, l}, st}, hi, lo)
    case Con{Fr.as{C.As.low{h, l}}, rest}: Fr.exec(rest, Con{El.w{h, l}, st}, hi, lo)
    case Con{Fr.as{C.As.four{x}}, rest}: Fr.exec(rest, Con{El.w{0, x}, st}, hi, lo)
    case Con{Fr.as{C.As.mask{+m}}, rest}: Fr.exec(rest, Con{El.w{Mask.hi(m), Mask.lo(m)}, st}, hi, lo)
    case Con{Fr.get{}, rest}: Fr.exec(rest, Con{El.w{hi, lo}, st}, hi, lo)
    case Con{Fr.tee{}, rest}: Pop.w(Mc, st, +h => +l => st0 => Fr.exec(rest, Con{El.w{h, l}, st0}, h, l))
    case Con{Fr.set{}, rest}: Pop.w(Mc, st, +h => +l => st0 => Fr.exec(rest, st0, h, l))
    case Con{Fr.if{a, b}, rest}: Pop.t(Mc, st, c => +st0 => Then.mc(Bool.pick(Maybe<&2, Mc>, c, Fr.exec(a, st0, hi, lo), Fr.exec(b, st0, hi, lo)), st1 => h => l => Fr.exec(rest, st1, h, l)))
    case Con{Fr.flo{+o}, rest}: Then.mc(Flo.exec(F32.Flo.is_two(o), o, st), st1 => h => l => Fr.exec(rest, st1, h, l))
    case _: None{}

# The model on a fragment
# -----------------------

def put(+ls: Values(), +t: U32, v: Sx.Wasm.Value) -> Values():
  Lc.put(ls, t, v)

def InLocals(t: U32, ls: Values()) -> Data:
  Lc.InLocals(t, ls)

def Pos(e: S.Env, xs: List<&2, C.As>, st: Els(), base: Values(), +ls: Values(), +t: U32, hi: U32, lo: U32, s: Ex.Wasm.Store) -> R.Cfg:
  S.At(e, C.As.code(xs, Nil{}), Vals(st, base), put(ls, t, S.V(H.W64(hi, lo))), s)

def Done(m: Mc, e: S.Env, xs: List<&2, C.As>, base: Values(), +ls: Values(), +t: U32, s: Ex.Wasm.Store) -> R.Cfg:
  match m:
    case Mc{st, hi, lo}: Pos(e, xs, st, base, ls, t, hi, lo, s)

def Env.block(e: S.Env, k: V.Code(), st: Values()) -> S.Env:
  S.Env.in(e, 1n, k, Nat.sub(List.length(&2, Sx.Wasm.Value, st), 0n))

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
    case None{}: K.none.some(Mc, Gets(fx, e, Con{C.As.op{o}, Fr.put(t, rest, ws)}, st, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)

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
    R.wide(fx, Pos(e, Fr.put(t, rest, ws), st1, base, ls, t, h1, l1, s), Done(m2, e, ws, base, ls, t, s), w, Co.Cost(ws, z), r, Co.Cost(ws, z), q, K.le.right(j, w), K.le.refl(Co.Cost(ws, z))))

def if.run(m: Maybe<&2, Mc>, c: Bool, +a: List<&2, Fr>, +b: List<&2, Fr>, +rest: List<&2, Fr>, +fx: Ex.Wasm.Fixed, +e: S.Env, +t: U32, +ws: List<&2, C.As>, +st: Els(), +base: Values(), +ls: Values(), +hi: U32, +lo: U32, +s: Ex.Wasm.Store, +m2: Mc, +z: Nat,
  +q: {Bool.pick(Maybe<&2, Mc>, c, Fr.exec(a, st, hi, lo), Fr.exec(b, st, hi, lo)) == m : Maybe<&2, Mc>}, eq: {Then.mc(m, st1 => h => l => Fr.exec(rest, st1, h, l)) == Some{m2} : Maybe<&2, Mc>},
  iha: @m1: Mc -> @d: {Fr.exec(a, st, hi, lo) == Some{m1} : Maybe<&2, Mc>} -> Gets(fx, Env.block(e, C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(st, base)), Fr.put(t, a, Nil{}), st, base, ls, t, hi, lo, s, m1, Nil{}, z),
  ihb: @m1: Mc -> @d: {Fr.exec(b, st, hi, lo) == Some{m1} : Maybe<&2, Mc>} -> Gets(fx, Env.block(e, C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(st, base)), Fr.put(t, b, Nil{}), st, base, ls, t, hi, lo, s, m1, Nil{}, z),
  ih: @st1: Els() -> @h: U32 -> @l: U32 -> @d: {Fr.exec(rest, st1, h, l) == Some{m2} : Maybe<&2, Mc>} -> Gets(fx, e, Fr.put(t, rest, ws), st1, base, ls, t, h, l, s, m2, ws, z)) ->
  Gets(fx, e, Con{C.As.if{Fr.put(t, a, Nil{}), Fr.put(t, b, Nil{})}, Fr.put(t, rest, ws)}, Con{El.t{c}, st}, base, ls, t, hi, lo, s, m2, ws, z):
  match m c:
    case None{} +c0: K.none.some(Mc, Gets(fx, e, Con{C.As.if{Fr.put(t, a, Nil{}), Fr.put(t, b, Nil{})}, Fr.put(t, rest, ws)}, Con{El.t{c0}, st}, base, ls, t, hi, lo, s, m2, ws, z), m2, eq)
    case Some{Mc{+st1, +h1, +l1}} True{}:
      +k = C.As.code(Fr.put(t, rest, ws), Nil{}); +ca = Co.Cost(Fr.put(t, a, Nil{}), z); +cb = Co.Cost(Fr.put(t, b, Nil{}), z)
      R.then(fx, Pos(e, Con{C.As.if{Fr.put(t, a, Nil{}), Fr.put(t, b, Nil{})}, Fr.put(t, rest, ws)}, Con{El.t{True{}}, st}, base, ls, t, hi, lo, s), Pos(Env.block(e, k, Vals(st, base)), Fr.put(t, a, Nil{}), st, base, ls, t, hi, lo, s), Done(m2, e, ws, base, ls, t, s),
        Nat.add(ca, Nat.add(cb, Co.Cost(Fr.put(t, rest, ws), z))), Co.Cost(ws, z),
        S.if(fx, e, True{}, C.As.code(Fr.put(t, a, Nil{}), Nil{}), C.As.code(Fr.put(t, b, Nil{}), Nil{}), k, Vals(st, base), put(ls, t, S.V(H.W64(hi, lo))), s),
        branch(Fr.put(t, a, Nil{}), rest, fx, e, t, ws, st, base, ls, hi, lo, s, m2, z, cb, st1, h1, l1, iha(Mc{st1, h1, l1}, q), ih(st1, h1, l1, eq)))
    case Some{Mc{+st1, +h1, +l1}} False{}:
      +k = C.As.code(Fr.put(t, rest, ws), Nil{}); +ca = Co.Cost(Fr.put(t, a, Nil{}), z); +cb = Co.Cost(Fr.put(t, b, Nil{}), z)
      %K.add.swap(ca, cb, Co.Cost(Fr.put(t, rest, ws), z)) : R.Goes(fx, Pos(e, Con{C.As.if{Fr.put(t, a, Nil{}), Fr.put(t, b, Nil{})}, Fr.put(t, rest, ws)}, Con{El.t{False{}}, st}, base, ls, t, hi, lo, s), Done(m2, e, ws, base, ls, t, s), 1n+_, Co.Cost(ws, z))
      R.then(fx, Pos(e, Con{C.As.if{Fr.put(t, a, Nil{}), Fr.put(t, b, Nil{})}, Fr.put(t, rest, ws)}, Con{El.t{False{}}, st}, base, ls, t, hi, lo, s), Pos(Env.block(e, k, Vals(st, base)), Fr.put(t, b, Nil{}), st, base, ls, t, hi, lo, s), Done(m2, e, ws, base, ls, t, s),
        Nat.add(cb, Nat.add(ca, Co.Cost(Fr.put(t, rest, ws), z))), Co.Cost(ws, z),
        S.if(fx, e, False{}, C.As.code(Fr.put(t, a, Nil{}), Nil{}), C.As.code(Fr.put(t, b, Nil{}), Nil{}), k, Vals(st, base), put(ls, t, S.V(H.W64(hi, lo))), s),
        branch(Fr.put(t, b, Nil{}), rest, fx, e, t, ws, st, base, ls, hi, lo, s, m2, z, ca, st1, h1, l1, ihb(Mc{st1, h1, l1}, q), ih(st1, h1, l1, eq)))

# Operations on floats
# --------------------

def flo.wide(-fx: Ex.Wasm.Fixed, -c: R.Cfg, -d: R.Cfg, +j: Nat, +z: Nat, h: {Nat.is_le(j, Nu.n18()) == True{} : Bool}, p: R.Goes(fx, c, d, Nat.add(j, z), z)) -> R.Goes(fx, c, d, Nat.add(Nu.n18(), z), z):
  R.wide(fx, c, d, Nat.add(j, z), z, Nat.add(Nu.n18(), z), z, p, (%K.add.comm(z, j) : {Nat.is_le(_, Nat.add(Nu.n18(), z)) == True{} : Bool}; %K.add.comm(z, Nu.n18()) : {Nat.is_le(Nat.add(z, j), _) == True{} : Bool}; K.le.mono(z, j, Nu.n18(), h)), K.le.refl(z))

def Flo.Two(o: F32.Flo, h1: U32, a: Word(Nu.n32()), h2: U32, b: Word(Nu.n32()), fx: Ex.Wasm.Fixed, e: S.Env, t: U32, ws: List<&2, C.As>, r: Els(), base: Values(), ls: Values(), hi: U32, lo: U32, s: Ex.Wasm.Store, z: Nat) -> Data:
  R.Goes(fx, S.At(e, Bl.Is.code(Fo.Flo.code(o), t, C.As.code(ws, Nil{})), Con{S.V(H.W64(h2, U32{b})), Con{S.V(H.W64(h1, U32{a})), Vals(r, base)}}, put(ls, t, S.V(H.W64(hi, lo))), s), S.At(e, C.As.code(ws, Nil{}), Con{Fs.W(F32.Flo.run(o, a, b)), Vals(r, base)}, Lc.put(put(ls, t, S.V(H.W64(hi, lo))), t, Fs.W(F32.Flo.run(o, a, b))), s), Nat.add(Nu.n18(), z), z)

def Flo.One(o: F32.Flo, h1: U32, a: Word(Nu.n32()), fx: Ex.Wasm.Fixed, e: S.Env, t: U32, ws: List<&2, C.As>, r: Els(), base: Values(), ls: Values(), hi: U32, lo: U32, s: Ex.Wasm.Store, z: Nat) -> Data:
  R.Goes(fx, S.At(e, Bl.Is.code(Fo.Flo.code(o), t, C.As.code(ws, Nil{})), Con{S.V(H.W64(h1, U32{a})), Vals(r, base)}, put(ls, t, S.V(H.W64(hi, lo))), s), S.At(e, C.As.code(ws, Nil{}), Con{Fs.W(F32.Flo.run(o, a, a)), Vals(r, base)}, Lc.put(put(ls, t, S.V(H.W64(hi, lo))), t, Fs.W(F32.Flo.run(o, a, a))), s), Nat.add(Nu.n18(), z), z)

def flo.two(o: F32.Flo, +h1: U32, +a: Word(Nu.n32()), +h2: U32, +b: Word(Nu.n32()), +fx: Ex.Wasm.Fixed, +e: S.Env, +t: U32, +ws: List<&2, C.As>, +r: Els(), +base: Values(), +ls: Values(), +hi: U32, +lo: U32, +s: Ex.Wasm.Store, +z: Nat, +ht: InLocals(t, ls), h: {F32.Flo.is_two(o) == True{} : Bool}) -> Flo.Two(o, h1, a, h2, b, fx, e, t, ws, r, base, ls, hi, lo, s, z):
  match o:
    case F32.Flo.add{}: Fs.two(fx, e, t, F32.Flo.add{}, F32.Flo.run(F32.Flo.add{}, a, b), h1, a, h2, b, C.As.code(ws, Nil{}), Vals(r, base), put(ls, t, S.V(H.W64(hi, lo))), s, z, {==}, Lc.in.put(ls, t, S.V(H.W64(hi, lo)), ht))
    case F32.Flo.sub{}: Fs.two(fx, e, t, F32.Flo.sub{}, F32.Flo.run(F32.Flo.sub{}, a, b), h1, a, h2, b, C.As.code(ws, Nil{}), Vals(r, base), put(ls, t, S.V(H.W64(hi, lo))), s, z, {==}, Lc.in.put(ls, t, S.V(H.W64(hi, lo)), ht))
    case F32.Flo.mul{}: Fs.two(fx, e, t, F32.Flo.mul{}, F32.Flo.run(F32.Flo.mul{}, a, b), h1, a, h2, b, C.As.code(ws, Nil{}), Vals(r, base), put(ls, t, S.V(H.W64(hi, lo))), s, z, {==}, Lc.in.put(ls, t, S.V(H.W64(hi, lo)), ht))
    case F32.Flo.div{}: Fs.two(fx, e, t, F32.Flo.div{}, F32.Flo.run(F32.Flo.div{}, a, b), h1, a, h2, b, C.As.code(ws, Nil{}), Vals(r, base), put(ls, t, S.V(H.W64(hi, lo))), s, z, {==}, Lc.in.put(ls, t, S.V(H.W64(hi, lo)), ht))
    case F32.Flo.sqrt{}: K.ff(Flo.Two(F32.Flo.sqrt{}, h1, a, h2, b, fx, e, t, ws, r, base, ls, hi, lo, s, z), h)
    case F32.Flo.floor{}: K.ff(Flo.Two(F32.Flo.floor{}, h1, a, h2, b, fx, e, t, ws, r, base, ls, hi, lo, s, z), h)
    case F32.Flo.ceil{}: K.ff(Flo.Two(F32.Flo.ceil{}, h1, a, h2, b, fx, e, t, ws, r, base, ls, hi, lo, s, z), h)
    case F32.Flo.trunc{}: K.ff(Flo.Two(F32.Flo.trunc{}, h1, a, h2, b, fx, e, t, ws, r, base, ls, hi, lo, s, z), h)
    case F32.Flo.convert{}: K.ff(Flo.Two(F32.Flo.convert{}, h1, a, h2, b, fx, e, t, ws, r, base, ls, hi, lo, s, z), h)

def flo.one.go(+o: F32.Flo, +h1: U32, +a: Word(Nu.n32()), +fx: Ex.Wasm.Fixed, +e: S.Env, +t: U32, +ws: List<&2, C.As>, +r: Els(), +base: Values(), +ls: Values(), +hi: U32, +lo: U32, +s: Ex.Wasm.Store, +z: Nat, +ht: InLocals(t, ls), +j: Nat, hj: {Nat.is_le(j, Nu.n18()) == True{} : Bool},
  p: R.Goes(fx, S.At(e, Bl.Is.code(Fo.Flo.code(o), t, C.As.code(ws, Nil{})), Con{S.V(H.W64(h1, U32{a})), Vals(r, base)}, put(ls, t, S.V(H.W64(hi, lo))), s), S.At(e, C.As.code(ws, Nil{}), Con{Fs.W(F32.Flo.run(o, a, a)), Vals(r, base)}, Lc.put(put(ls, t, S.V(H.W64(hi, lo))), t, Fs.W(F32.Flo.run(o, a, a))), s), Nat.add(j, z), z)) -> Flo.One(o, h1, a, fx, e, t, ws, r, base, ls, hi, lo, s, z):
  flo.wide(fx, S.At(e, Bl.Is.code(Fo.Flo.code(o), t, C.As.code(ws, Nil{})), Con{S.V(H.W64(h1, U32{a})), Vals(r, base)}, put(ls, t, S.V(H.W64(hi, lo))), s), S.At(e, C.As.code(ws, Nil{}), Con{Fs.W(F32.Flo.run(o, a, a)), Vals(r, base)}, Lc.put(put(ls, t, S.V(H.W64(hi, lo))), t, Fs.W(F32.Flo.run(o, a, a))), s), j, z, hj, p)

def flo.one(o: F32.Flo, +h1: U32, +a: Word(Nu.n32()), +fx: Ex.Wasm.Fixed, +e: S.Env, +t: U32, +ws: List<&2, C.As>, +r: Els(), +base: Values(), +ls: Values(), +hi: U32, +lo: U32, +s: Ex.Wasm.Store, +z: Nat, +ht: InLocals(t, ls), h: {F32.Flo.is_two(o) == False{} : Bool}) -> Flo.One(o, h1, a, fx, e, t, ws, r, base, ls, hi, lo, s, z):
  match o:
    case F32.Flo.add{}: K.ft(Flo.One(F32.Flo.add{}, h1, a, fx, e, t, ws, r, base, ls, hi, lo, s, z), h)
    case F32.Flo.sub{}: K.ft(Flo.One(F32.Flo.sub{}, h1, a, fx, e, t, ws, r, base, ls, hi, lo, s, z), h)
    case F32.Flo.mul{}: K.ft(Flo.One(F32.Flo.mul{}, h1, a, fx, e, t, ws, r, base, ls, hi, lo, s, z), h)
    case F32.Flo.div{}: K.ft(Flo.One(F32.Flo.div{}, h1, a, fx, e, t, ws, r, base, ls, hi, lo, s, z), h)
    case F32.Flo.sqrt{}: flo.one.go(F32.Flo.sqrt{}, h1, a, fx, e, t, ws, r, base, ls, hi, lo, s, z, ht, 14n, {==}, Fs.one(fx, e, t, F32.Flo.sqrt{}, F32.Flo.run(F32.Flo.sqrt{}, a, a), S.V(H.W64(hi, lo)), h1, a, C.As.code(ws, Nil{}), Vals(r, base), Vals(r, base), put(ls, t, S.V(H.W64(hi, lo))), s, z, {==}, Lc.at.put(ls, t, S.V(H.W64(hi, lo)), ht)))
    case F32.Flo.floor{}: flo.one.go(F32.Flo.floor{}, h1, a, fx, e, t, ws, r, base, ls, hi, lo, s, z, ht, 14n, {==}, Fs.one(fx, e, t, F32.Flo.floor{}, F32.Flo.run(F32.Flo.floor{}, a, a), S.V(H.W64(hi, lo)), h1, a, C.As.code(ws, Nil{}), Vals(r, base), Vals(r, base), put(ls, t, S.V(H.W64(hi, lo))), s, z, {==}, Lc.at.put(ls, t, S.V(H.W64(hi, lo)), ht)))
    case F32.Flo.ceil{}: flo.one.go(F32.Flo.ceil{}, h1, a, fx, e, t, ws, r, base, ls, hi, lo, s, z, ht, 14n, {==}, Fs.one(fx, e, t, F32.Flo.ceil{}, F32.Flo.run(F32.Flo.ceil{}, a, a), S.V(H.W64(hi, lo)), h1, a, C.As.code(ws, Nil{}), Vals(r, base), Vals(r, base), put(ls, t, S.V(H.W64(hi, lo))), s, z, {==}, Lc.at.put(ls, t, S.V(H.W64(hi, lo)), ht)))
    case F32.Flo.trunc{}: flo.one.go(F32.Flo.trunc{}, h1, a, fx, e, t, ws, r, base, ls, hi, lo, s, z, ht, 14n, {==}, Fs.one(fx, e, t, F32.Flo.trunc{}, F32.Flo.run(F32.Flo.trunc{}, a, a), S.V(H.W64(hi, lo)), h1, a, C.As.code(ws, Nil{}), Vals(r, base), Vals(r, base), put(ls, t, S.V(H.W64(hi, lo))), s, z, {==}, Lc.at.put(ls, t, S.V(H.W64(hi, lo)), ht)))
    case F32.Flo.convert{}: flo.one.go(F32.Flo.convert{}, h1, a, fx, e, t, ws, r, base, ls, hi, lo, s, z, ht, 5n, {==}, Fs.number(fx, e, t, F32.Flo.run(F32.Flo.convert{}, a, a), h1, a, C.As.code(ws, Nil{}), Vals(r, base), put(ls, t, S.V(H.W64(hi, lo))), s, z, {==}))

def flo.step(+o: F32.Flo, +st: Els(), +r: Els(), +res: Word(Nu.n32()), +rest: List<&2, Fr>, +fx: Ex.Wasm.Fixed, +e: S.Env, +t: U32, +ws: List<&2, C.As>, +base: Values(), +ls: Values(), +hi: U32, +lo: U32, +s: Ex.Wasm.Store, +m2: Mc, +z: Nat,
  g1: R.Goes(fx, S.At(e, Bl.Is.code(Fo.Flo.code(o), t, C.As.code(Fr.put(t, rest, ws), Nil{})), Vals(st, base), put(ls, t, S.V(H.W64(hi, lo))), s), S.At(e, C.As.code(Fr.put(t, rest, ws), Nil{}), Con{Fs.W(res), Vals(r, base)}, Lc.put(put(ls, t, S.V(H.W64(hi, lo))), t, Fs.W(res)), s), Nat.add(Nu.n18(), Co.Cost(Fr.put(t, rest, ws), z)), Co.Cost(Fr.put(t, rest, ws), z)),
  g2: Gets(fx, e, Fr.put(t, rest, ws), Con{El.w{0, U32{res}}, r}, base, ls, t, 0, U32{res}, s, m2, ws, z)) -> Gets(fx, e, Con{C.As.flo{o, t}, Fr.put(t, rest, ws)}, st, base, ls, t, hi, lo, s, m2, ws, z):
  R.trans(fx, Pos(e, Con{C.As.flo{o, t}, Fr.put(t, rest, ws)}, st, base, ls, t, hi, lo, s), Pos(e, Fr.put(t, rest, ws), Con{El.w{0, U32{res}}, r}, base, ls, t, 0, U32{res}, s), Done(m2, e, ws, base, ls, t, s), Nat.add(Nu.n18(), Co.Cost(Fr.put(t, rest, ws), z)), Co.Cost(Fr.put(t, rest, ws), z), Co.Cost(ws, z),
    (%Lc.put.put(ls, t, S.V(H.W64(hi, lo)), Fs.W(res)) : R.Goes(fx, Pos(e, Con{C.As.flo{o, t}, Fr.put(t, rest, ws)}, st, base, ls, t, hi, lo, s), S.At(e, C.As.code(Fr.put(t, rest, ws), Nil{}), Con{Fs.W(res), Vals(r, base)}, _, s), Nat.add(Nu.n18(), Co.Cost(Fr.put(t, rest, ws), z)), Co.Cost(Fr.put(t, rest, ws), z)); g1), g2)

def flo.un2(x: U32, y: U32, +o: F32.Flo, +h1: U32, +h2: U32, +r: Els(), +rest: List<&2, Fr>, +fx: Ex.Wasm.Fixed, +e: S.Env, +t: U32, +ws: List<&2, C.As>, +base: Values(), +ls: Values(), +hi: U32, +lo: U32, +s: Ex.Wasm.Store, +m2: Mc, +z: Nat, +ht: InLocals(t, ls),
  h: {F32.Flo.is_two(o) == True{} : Bool}, eq: {Fr.exec(rest, Con{El.w{0, Flo.lo(o, x, y)}, r}, 0, Flo.lo(o, x, y)) == Some{m2} : Maybe<&2, Mc>},
  ih: @st1: Els() -> @h1: U32 -> @l1: U32 -> @d: {Fr.exec(rest, st1, h1, l1) == Some{m2} : Maybe<&2, Mc>} -> Gets(fx, e, Fr.put(t, rest, ws), st1, base, ls, t, h1, l1, s, m2, ws, z)) -> Gets(fx, e, Con{C.As.flo{o, t}, Fr.put(t, rest, ws)}, Con{El.w{h2, y}, Con{El.w{h1, x}, r}}, base, ls, t, hi, lo, s, m2, ws, z):
  match x y eq:
    case U32{+a} U32{+b} eq0:
      flo.step(o, Con{El.w{h2, U32{b}}, Con{El.w{h1, U32{a}}, r}}, r, F32.Flo.run(o, a, b), rest, fx, e, t, ws, base, ls, hi, lo, s, m2, z,
        flo.two(o, h1, a, h2, b, fx, e, t, Fr.put(t, rest, ws), r, base, ls, hi, lo, s, Co.Cost(Fr.put(t, rest, ws), z), ht, h),
        ih(Con{El.w{0, U32{F32.Flo.run(o, a, b)}}, r}, 0, U32{F32.Flo.run(o, a, b)}, eq0))

def flo.un1(x: U32, +o: F32.Flo, +h1: U32, +r: Els(), +rest: List<&2, Fr>, +fx: Ex.Wasm.Fixed, +e: S.Env, +t: U32, +ws: List<&2, C.As>, +base: Values(), +ls: Values(), +hi: U32, +lo: U32, +s: Ex.Wasm.Store, +m2: Mc, +z: Nat, +ht: InLocals(t, ls),
  h: {F32.Flo.is_two(o) == False{} : Bool}, eq: {Fr.exec(rest, Con{El.w{0, Flo.lo(o, x, x)}, r}, 0, Flo.lo(o, x, x)) == Some{m2} : Maybe<&2, Mc>},
  ih: @st1: Els() -> @h1: U32 -> @l1: U32 -> @d: {Fr.exec(rest, st1, h1, l1) == Some{m2} : Maybe<&2, Mc>} -> Gets(fx, e, Fr.put(t, rest, ws), st1, base, ls, t, h1, l1, s, m2, ws, z)) -> Gets(fx, e, Con{C.As.flo{o, t}, Fr.put(t, rest, ws)}, Con{El.w{h1, x}, r}, base, ls, t, hi, lo, s, m2, ws, z):
  match x eq:
    case U32{+a} eq0:
      flo.step(o, Con{El.w{h1, U32{a}}, r}, r, F32.Flo.run(o, a, a), rest, fx, e, t, ws, base, ls, hi, lo, s, m2, z,
        flo.one(o, h1, a, fx, e, t, Fr.put(t, rest, ws), r, base, ls, hi, lo, s, Co.Cost(Fr.put(t, rest, ws), z), ht, h),
        ih(Con{El.w{0, U32{F32.Flo.run(o, a, a)}}, r}, 0, U32{F32.Flo.run(o, a, a)}, eq0))

def then.mc.ok(m: Maybe<&2, Mc>, -more: Els() -> U32 -> U32 -> Maybe<&2, Mc>, -m2: Mc, -G: Type,
  eq: {Then.mc(m, more) == Some{m2} : Maybe<&2, Mc>},
  ok: @+st1: Els() -> @+h1: U32 -> @+l1: U32 -> {m == Some{Mc{st1, h1, l1}} : Maybe<&2, Mc>} -> {more(st1, h1, l1) == Some{m2} : Maybe<&2, Mc>} -> G) -> G:
  match m eq:
    case Some{Mc{+st1, +h1, +l1}} eq0: ok(st1, h1, l1, {==}, eq0)
    case None{} eq0: K.none.some(Mc, G, m2, eq0)

def match.mc(m: Mc, rest: List<&2, Fr>) -> Maybe<&2, Mc>:
  match m:
    case Mc{st, h, l}: Fr.exec(rest, st, h, l)

def flo.run.go(two: Bool, st: Els(), +o: F32.Flo, +rest: List<&2, Fr>, +fx: Ex.Wasm.Fixed, +e: S.Env, +t: U32, +ws: List<&2, C.As>, +base: Values(), +ls: Values(), +hi: U32, +lo: U32, +s: Ex.Wasm.Store, +m2: Mc, +z: Nat, +ht: InLocals(t, ls), +st1: Els(), +h1: U32, +l1: U32,
  h: {F32.Flo.is_two(o) == two : Bool}, q0: {Flo.exec(two, o, st) == Some{Mc{st1, h1, l1}} : Maybe<&2, Mc>}, eq1: {Fr.exec(rest, st1, h1, l1) == Some{m2} : Maybe<&2, Mc>},
  ih: @st0: Els() -> @h0: U32 -> @l0: U32 -> @d: {Fr.exec(rest, st0, h0, l0) == Some{m2} : Maybe<&2, Mc>} -> Gets(fx, e, Fr.put(t, rest, ws), st0, base, ls, t, h0, l0, s, m2, ws, z)) -> Gets(fx, e, Con{C.As.flo{o, t}, Fr.put(t, rest, ws)}, st, base, ls, t, hi, lo, s, m2, ws, z):
  match two h q0:
    case True{} h0 q1:
      pop.ww.ok(Mc, st, _ => x => _ => y => r => Flo.done(Flo.lo(o, x, y), r), Mc{st1, h1, l1}, st0 => Gets(fx, e, Con{C.As.flo{o, t}, Fr.put(t, rest, ws)}, st0, base, ls, t, hi, lo, s, m2, ws, z), q1,
        +ha => +x => +hb => +y => +r => q2 =>
          flo.un2(x, y, o, ha, hb, r, rest, fx, e, t, ws, base, ls, hi, lo, s, m2, z, ht, h0, (%Equal.sym(Mc, Mc{Con{El.w{0, Flo.lo(o, x, y)}, r}, 0, Flo.lo(o, x, y)}, Mc{st1, h1, l1}, K.some.inj(Mc, Mc{Con{El.w{0, Flo.lo(o, x, y)}, r}, 0, Flo.lo(o, x, y)}, Mc{st1, h1, l1}, q2)) : {match.mc(_, rest) == Some{m2} : Maybe<&2, Mc>}; eq1), ih))
    case False{} h0 q1:
      pop.w.ok(Mc, st, _ => +x => r => Flo.done(Flo.lo(o, x, x), r), Mc{st1, h1, l1}, st0 => Gets(fx, e, Con{C.As.flo{o, t}, Fr.put(t, rest, ws)}, st0, base, ls, t, hi, lo, s, m2, ws, z), q1,
        +ha => +x => +r => q2 =>
          flo.un1(x, o, ha, r, rest, fx, e, t, ws, base, ls, hi, lo, s, m2, z, ht, h0, (%Equal.sym(Mc, Mc{Con{El.w{0, Flo.lo(o, x, x)}, r}, 0, Flo.lo(o, x, x)}, Mc{st1, h1, l1}, K.some.inj(Mc, Mc{Con{El.w{0, Flo.lo(o, x, x)}, r}, 0, Flo.lo(o, x, x)}, Mc{st1, h1, l1}, q2)) : {match.mc(_, rest) == Some{m2} : Maybe<&2, Mc>}; eq1), ih))

def flo.run(+two: Bool, +st: Els(), +o: F32.Flo, +rest: List<&2, Fr>, +fx: Ex.Wasm.Fixed, +e: S.Env, +t: U32, +ws: List<&2, C.As>, +base: Values(), +ls: Values(), +hi: U32, +lo: U32, +s: Ex.Wasm.Store, +m2: Mc, +z: Nat, +ht: InLocals(t, ls),
  h: {F32.Flo.is_two(o) == two : Bool}, eq: {Then.mc(Flo.exec(two, o, st), st1 => h1 => l1 => Fr.exec(rest, st1, h1, l1)) == Some{m2} : Maybe<&2, Mc>},
  ih: @st1: Els() -> @h1: U32 -> @l1: U32 -> @d: {Fr.exec(rest, st1, h1, l1) == Some{m2} : Maybe<&2, Mc>} -> Gets(fx, e, Fr.put(t, rest, ws), st1, base, ls, t, h1, l1, s, m2, ws, z)) -> Gets(fx, e, Con{C.As.flo{o, t}, Fr.put(t, rest, ws)}, st, base, ls, t, hi, lo, s, m2, ws, z):
  then.mc.ok(Flo.exec(two, o, st), st1 => h1 => l1 => Fr.exec(rest, st1, h1, l1), m2, Gets(fx, e, Con{C.As.flo{o, t}, Fr.put(t, rest, ws)}, st, base, ls, t, hi, lo, s, m2, ws, z), eq,
    +st1 => +h1 => +l1 => q0 => eq1 => flo.run.go(two, st, o, rest, fx, e, t, ws, base, ls, hi, lo, s, m2, z, ht, st1, h1, l1, h, q0, eq1, ih))

def mask.word(m: C.Mask) -> {S.V(C.Mask.word(m)) == S.V(H.W64(Mask.hi(m), Mask.lo(m))) : Sx.Wasm.Value}:
  match m:
    case C.Mask.ones{}: {==}
    case C.Mask.aligned{}: {==}
    case C.Mask.high{}: {==}
    case C.Mask.no_data{}: {==}
    case C.Mask.no_u{}: {==}

def push.run(+a: C.As, +el: El, +rest: List<&2, Fr>, +fx: Ex.Wasm.Fixed, +e: S.Env, +t: U32, +ws: List<&2, C.As>, +st0: Els(), +base: Values(), +ls: Values(), +hi: U32, +lo: U32, +s: Ex.Wasm.Store, +m2: Mc, +z: Nat,
  st1: {R.Cfg.step(fx, Pos(e, Con{a, Fr.put(t, rest, ws)}, st0, base, ls, t, hi, lo, s)) == Pos(e, Fr.put(t, rest, ws), Con{el, st0}, base, ls, t, hi, lo, s) : R.Cfg},
  ih: Gets(fx, e, Fr.put(t, rest, ws), Con{el, st0}, base, ls, t, hi, lo, s, m2, ws, z)) -> R.Goes(fx, Pos(e, Con{a, Fr.put(t, rest, ws)}, st0, base, ls, t, hi, lo, s), Done(m2, e, ws, base, ls, t, s), 1n+Co.Cost(Fr.put(t, rest, ws), z), Co.Cost(ws, z)):
  R.then(fx, Pos(e, Con{a, Fr.put(t, rest, ws)}, st0, base, ls, t, hi, lo, s), Pos(e, Fr.put(t, rest, ws), Con{el, st0}, base, ls, t, hi, lo, s), Done(m2, e, ws, base, ls, t, s), Co.Cost(Fr.put(t, rest, ws), z), Co.Cost(ws, z), st1, ih)

def run(fs: List<&2, Fr>, +fx: Ex.Wasm.Fixed, +e: S.Env, +t: U32, +ws: List<&2, C.As>, +st: Els(), +base: Values(), +ls: Values(), +hi: U32, +lo: U32, +s: Ex.Wasm.Store, +m2: Mc, +z: Nat, +ht: InLocals(t, ls),
  +eq: {Fr.exec(fs, st, hi, lo) == Some{m2} : Maybe<&2, Mc>}) -> Gets(fx, e, Fr.put(t, fs, ws), st, base, ls, t, hi, lo, s, m2, ws, z):
  match fs eq:
    case Nil{} eq0:
      %K.some.inj(Mc, Mc{st, hi, lo}, m2, eq0) : Gets(fx, e, ws, st, base, ls, t, hi, lo, s, _, ws, z)
      R.here(fx, Pos(e, ws, st, base, ls, t, hi, lo, s), Co.Cost(ws, z))
    case Con{Fr.as{C.As.op{+o}}, +rest} eq0:
      st.run(Op.exec(o, st), o, rest, fx, e, t, ws, st, base, ls, hi, lo, s, m2, z, {==}, eq0, st1 => d => run(rest, fx, e, t, ws, st1, base, ls, hi, lo, s, m2, z, ht, d))
    case Con{Fr.as{C.As.i32{+x}}, +rest} eq0:
      push.run(C.As.i32{x}, El.u{x}, rest, fx, e, t, ws, st, base, ls, hi, lo, s, m2, z, S.const(fx, e, S.I(x), C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(st, base), put(ls, t, S.V(H.W64(hi, lo))), s), run(rest, fx, e, t, ws, Con{El.u{x}, st}, base, ls, hi, lo, s, m2, z, ht, eq0))
    case Con{Fr.as{C.As.i64{+h, +l}}, +rest} eq0:
      push.run(C.As.i64{h, l}, El.w{h, l}, rest, fx, e, t, ws, st, base, ls, hi, lo, s, m2, z, S.const(fx, e, S.V(H.W64(h, l)), C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(st, base), put(ls, t, S.V(H.W64(hi, lo))), s), run(rest, fx, e, t, ws, Con{El.w{h, l}, st}, base, ls, hi, lo, s, m2, z, ht, eq0))
    case Con{Fr.as{C.As.ten{+h, +l}}, +rest} eq0:
      push.run(C.As.ten{h, l}, El.w{h, l}, rest, fx, e, t, ws, st, base, ls, hi, lo, s, m2, z, S.const(fx, e, S.V(H.W64(h, l)), C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(st, base), put(ls, t, S.V(H.W64(hi, lo))), s), run(rest, fx, e, t, ws, Con{El.w{h, l}, st}, base, ls, hi, lo, s, m2, z, ht, eq0))
    case Con{Fr.as{C.As.low{+h, +l}}, +rest} eq0:
      push.run(C.As.low{h, l}, El.w{h, l}, rest, fx, e, t, ws, st, base, ls, hi, lo, s, m2, z, S.const(fx, e, S.V(H.W64(h, l)), C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(st, base), put(ls, t, S.V(H.W64(hi, lo))), s), run(rest, fx, e, t, ws, Con{El.w{h, l}, st}, base, ls, hi, lo, s, m2, z, ht, eq0))
    case Con{Fr.as{C.As.four{+x}}, +rest} eq0:
      push.run(C.As.four{x}, El.w{0, x}, rest, fx, e, t, ws, st, base, ls, hi, lo, s, m2, z, S.const(fx, e, S.V(H.W64(0, x)), C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(st, base), put(ls, t, S.V(H.W64(hi, lo))), s), run(rest, fx, e, t, ws, Con{El.w{0, x}, st}, base, ls, hi, lo, s, m2, z, ht, eq0))
    case Con{Fr.as{C.As.mask{+m}}, +rest} eq0:
      push.run(C.As.mask{m}, El.w{Mask.hi(m), Mask.lo(m)}, rest, fx, e, t, ws, st, base, ls, hi, lo, s, m2, z,
        (%mask.word(m) : {R.Cfg.step(fx, Pos(e, Con{C.As.mask{m}, Fr.put(t, rest, ws)}, st, base, ls, t, hi, lo, s)) == S.At(e, C.As.code(Fr.put(t, rest, ws), Nil{}), Con{_, Vals(st, base)}, put(ls, t, S.V(H.W64(hi, lo))), s) : R.Cfg}; S.const(fx, e, S.V(C.Mask.word(m)), C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(st, base), put(ls, t, S.V(H.W64(hi, lo))), s)),
        run(rest, fx, e, t, ws, Con{El.w{Mask.hi(m), Mask.lo(m)}, st}, base, ls, hi, lo, s, m2, z, ht, eq0))
    case Con{Fr.get{}, +rest} eq0:
      push.run(C.As.get{t}, El.w{hi, lo}, rest, fx, e, t, ws, st, base, ls, hi, lo, s, m2, z, S.get(fx, e, t, S.V(H.W64(hi, lo)), C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(st, base), put(ls, t, S.V(H.W64(hi, lo))), s, Lc.at.put(ls, t, S.V(H.W64(hi, lo)), ht)), run(rest, fx, e, t, ws, Con{El.w{hi, lo}, st}, base, ls, hi, lo, s, m2, z, ht, eq0))
    case Con{Fr.tee{}, +rest} eq0:
      pop.w.ok(Mc, st, +h => +l => st0 => Fr.exec(rest, Con{El.w{h, l}, st0}, h, l), m2, st1 => Gets(fx, e, Fr.put(t, Con{Fr.tee{}, rest}, ws), st1, base, ls, t, hi, lo, s, m2, ws, z), eq0,
        +h => +l => +st0 => eq1 => R.then(fx, Pos(e, Con{C.As.tee{t}, Fr.put(t, rest, ws)}, Con{El.w{h, l}, st0}, base, ls, t, hi, lo, s), Pos(e, Fr.put(t, rest, ws), Con{El.w{h, l}, st0}, base, ls, t, h, l, s), Done(m2, e, ws, base, ls, t, s), Co.Cost(Fr.put(t, rest, ws), z), Co.Cost(ws, z),
          (%Lc.put.put(ls, t, S.V(H.W64(hi, lo)), S.V(H.W64(h, l))) : {R.Cfg.step(fx, Pos(e, Con{C.As.tee{t}, Fr.put(t, rest, ws)}, Con{El.w{h, l}, st0}, base, ls, t, hi, lo, s)) == S.At(e, C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(Con{El.w{h, l}, st0}, base), _, s) : R.Cfg}; S.tee(fx, e, t, S.V(H.W64(h, l)), C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(st0, base), put(ls, t, S.V(H.W64(hi, lo))), s)),
          run(rest, fx, e, t, ws, Con{El.w{h, l}, st0}, base, ls, h, l, s, m2, z, ht, eq1)))
    case Con{Fr.set{}, +rest} eq0:
      pop.w.ok(Mc, st, +h => +l => st0 => Fr.exec(rest, st0, h, l), m2, st1 => Gets(fx, e, Fr.put(t, Con{Fr.set{}, rest}, ws), st1, base, ls, t, hi, lo, s, m2, ws, z), eq0,
        +h => +l => +st0 => eq1 => R.then(fx, Pos(e, Con{C.As.set{t}, Fr.put(t, rest, ws)}, Con{El.w{h, l}, st0}, base, ls, t, hi, lo, s), Pos(e, Fr.put(t, rest, ws), st0, base, ls, t, h, l, s), Done(m2, e, ws, base, ls, t, s), Co.Cost(Fr.put(t, rest, ws), z), Co.Cost(ws, z),
          (%Lc.put.put(ls, t, S.V(H.W64(hi, lo)), S.V(H.W64(h, l))) : {R.Cfg.step(fx, Pos(e, Con{C.As.set{t}, Fr.put(t, rest, ws)}, Con{El.w{h, l}, st0}, base, ls, t, hi, lo, s)) == S.At(e, C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(st0, base), _, s) : R.Cfg}; S.set(fx, e, t, S.V(H.W64(h, l)), C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(st0, base), put(ls, t, S.V(H.W64(hi, lo))), s)),
          run(rest, fx, e, t, ws, st0, base, ls, h, l, s, m2, z, ht, eq1)))
    case Con{Fr.if{+a, +b}, +rest} eq0:
      pop.t.ok(Mc, st, c => +st0 => Then.mc(Bool.pick(Maybe<&2, Mc>, c, Fr.exec(a, st0, hi, lo), Fr.exec(b, st0, hi, lo)), st1 => h => l => Fr.exec(rest, st1, h, l)), m2, st1 => Gets(fx, e, Fr.put(t, Con{Fr.if{a, b}, rest}, ws), st1, base, ls, t, hi, lo, s, m2, ws, z), eq0,
        +c => +st0 => eq1 =>
          +d = Env.block(e, C.As.code(Fr.put(t, rest, ws), Nil{}), Vals(st0, base))
          if.run(Bool.pick(Maybe<&2, Mc>, c, Fr.exec(a, st0, hi, lo), Fr.exec(b, st0, hi, lo)), c, a, b, rest, fx, e, t, ws, st0, base, ls, hi, lo, s, m2, z, {==}, eq1,
            m1 => q => run(a, fx, d, t, Nil{}, st0, base, ls, hi, lo, s, m1, z, ht, q), m1 => q => run(b, fx, d, t, Nil{}, st0, base, ls, hi, lo, s, m1, z, ht, q),
            st1 => h => l => q => run(rest, fx, e, t, ws, st1, base, ls, h, l, s, m2, z, ht, q)))
    case Con{Fr.flo{+o}, +rest} eq0:
      flo.run(F32.Flo.is_two(o), st, o, rest, fx, e, t, ws, base, ls, hi, lo, s, m2, z, ht, {==}, eq0, st1 => h => l => d => run(rest, fx, e, t, ws, st1, base, ls, h, l, s, m2, z, ht, d))
    case Con{Fr.as{C.As.get{+i}}, +rest} eq0: K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.get{i}}, rest}, ws), st, base, ls, t, hi, lo, s, m2, ws, z), m2, eq0)
    case Con{Fr.as{C.As.set{+i}}, +rest} eq0: K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.set{i}}, rest}, ws), st, base, ls, t, hi, lo, s, m2, ws, z), m2, eq0)
    case Con{Fr.as{C.As.tee{+i}}, +rest} eq0: K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.tee{i}}, rest}, ws), st, base, ls, t, hi, lo, s, m2, ws, z), m2, eq0)
    case Con{Fr.as{C.As.reg{+i}}, +rest} eq0: K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.reg{i}}, rest}, ws), st, base, ls, t, hi, lo, s, m2, ws, z), m2, eq0)
    case Con{Fr.as{C.As.reg_set{+i}}, +rest} eq0: K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.reg_set{i}}, rest}, ws), st, base, ls, t, hi, lo, s, m2, ws, z), m2, eq0)
    case Con{Fr.as{C.As.load{+o}}, +rest} eq0: K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.load{o}}, rest}, ws), st, base, ls, t, hi, lo, s, m2, ws, z), m2, eq0)
    case Con{Fr.as{C.As.store{+o}}, +rest} eq0: K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.store{o}}, rest}, ws), st, base, ls, t, hi, lo, s, m2, ws, z), m2, eq0)
    case Con{Fr.as{C.As.load8{}}, +rest} eq0: K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.load8{}}, rest}, ws), st, base, ls, t, hi, lo, s, m2, ws, z), m2, eq0)
    case Con{Fr.as{C.As.store8{}}, +rest} eq0: K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.store8{}}, rest}, ws), st, base, ls, t, hi, lo, s, m2, ws, z), m2, eq0)
    case Con{Fr.as{C.As.grow{}}, +rest} eq0: K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.grow{}}, rest}, ws), st, base, ls, t, hi, lo, s, m2, ws, z), m2, eq0)
    case Con{Fr.as{C.As.far_load{}}, +rest} eq0: K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.far_load{}}, rest}, ws), st, base, ls, t, hi, lo, s, m2, ws, z), m2, eq0)
    case Con{Fr.as{C.As.far_store{}}, +rest} eq0: K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.far_store{}}, rest}, ws), st, base, ls, t, hi, lo, s, m2, ws, z), m2, eq0)
    case Con{Fr.as{C.As.far_grow{}}, +rest} eq0: K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.far_grow{}}, rest}, ws), st, base, ls, t, hi, lo, s, m2, ws, z), m2, eq0)
    case Con{Fr.as{C.As.call{+f}}, +rest} eq0: K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.call{f}}, rest}, ws), st, base, ls, t, hi, lo, s, m2, ws, z), m2, eq0)
    case Con{Fr.as{C.As.tail{+y, +f}}, +rest} eq0: K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.tail{y, f}}, rest}, ws), st, base, ls, t, hi, lo, s, m2, ws, z), m2, eq0)
    case Con{Fr.as{C.As.goto{+y}}, +rest} eq0: K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.goto{y}}, rest}, ws), st, base, ls, t, hi, lo, s, m2, ws, z), m2, eq0)
    case Con{Fr.as{C.As.if{+a, +b}}, +rest} eq0: K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.if{a, b}}, rest}, ws), st, base, ls, t, hi, lo, s, m2, ws, z), m2, eq0)
    case Con{Fr.as{C.As.when{+a}}, +rest} eq0: K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.when{a}}, rest}, ws), st, base, ls, t, hi, lo, s, m2, ws, z), m2, eq0)
    case Con{Fr.as{C.As.loop{+a}}, +rest} eq0: K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.loop{a}}, rest}, ws), st, base, ls, t, hi, lo, s, m2, ws, z), m2, eq0)
    case Con{Fr.as{C.As.br{+d}}, +rest} eq0: K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.br{d}}, rest}, ws), st, base, ls, t, hi, lo, s, m2, ws, z), m2, eq0)
    case Con{Fr.as{C.As.flo{+o, +i}}, +rest} eq0: K.none.some(Mc, Gets(fx, e, Fr.put(t, Con{Fr.as{C.As.flo{o, i}}, rest}, ws), st, base, ls, t, hi, lo, s, m2, ws, z), m2, eq0)
