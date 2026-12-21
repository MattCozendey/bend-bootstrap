import Base
import ../../Shared/shared.bend as Sd
import ./shared/syntax.bend as Sx
import ./shared/memory.bend as Mm
import ./shared/num/int.bend as In
import ./shared/num/float.bend as Fl
import ./shared/num/simd.bend as Sm

# Execution
# =========
#
# Execution of a module's functions (spec 4.4): one step per instruction,
# and one more at the end of each block, as the model before it took them
# (Wasm/i32/impl.bend), so that a run of that model's modules takes the same steps.
# The state is the store (Wasm.Store), what instructions change; the
# module, what they read; and the call stack's frames.

# Lists by index
# --------------

def Wasm.at.if(-A: Data, zero: Bool, x: A, more: Unit -> Maybe<&2, A>) -> Maybe<&2, A>:
  match zero:
    case True{}:
      Some{x}
    case False{}:
      more(Unit{})

# the item of index i, which is a U32 (a large one never becomes a Nat)
def Wasm.at(-A: Data, xs: List<&2, A>, +i: U32) -> Maybe<&2, A>:
  match xs:
    case Nil{}:
      None{}
    case Con{x, rest}:
      Wasm.at.if(A, U32.is_zero(i), x, u => Wasm.at(A, rest, U32.sub(i, 1)))

def Wasm.put.if(-A: Data, zero: Bool, x: A, y: A, rest: List<&2, A>, more: Unit -> List<&2, A>) -> List<&2, A>:
  match zero:
    case True{}:
      Con{y, rest}
    case False{}:
      Con{x, more(Unit{})}

# the items with y at index i; the same when there is none
def Wasm.put(-A: Data, xs: List<&2, A>, +i: U32, +y: A) -> List<&2, A>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, +rest}:
      Wasm.put.if(A, U32.is_zero(i), x, y, rest, u => Wasm.put(A, rest, U32.sub(i, 1), y))

# Values
# ------

# the default value of a type (spec 4.2.1): zeros, and null for a nullable
# reference; a non-nullable reference has none, and validation makes sure
# that no local of such a type is read before it is set, so null stands in
def Wasm.default(t: Sx.Wasm.Valtype) -> Sx.Wasm.Value:
  match t:
    case Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}:
      Sx.Wasm.Value.i32{0}
    case Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}:
      Sx.Wasm.Value.i64{Word.zero(64n)}
    case Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f32{}}:
      Sx.Wasm.Value.f32{Word.zero(32n)}
    case Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f64{}}:
      Sx.Wasm.Value.f64{Word.zero(64n)}
    case Sx.Wasm.Valtype.v128{}:
      Sx.Wasm.Value.v128{Word.zero(128n)}
    case Sx.Wasm.Valtype.ref{_, ht}:
      Sx.Wasm.Value.null{ht}

def Wasm.defaults(ts: List<&2, Sx.Wasm.Valtype>) -> List<&2, Sx.Wasm.Value>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{t, rest}:
      Con{Wasm.default(t), Wasm.defaults(rest)}

# an i32 of a Bool: 1 or 0
def Wasm.bool(b: Bool) -> Sx.Wasm.Value:
  Sx.Wasm.Value.i32{Bool.to_u32(b)}

# whether a value is a null reference
def Wasm.is_null(v: Sx.Wasm.Value) -> Bool:
  match v:
    case Sx.Wasm.Value.null{_}:
      True{}
    case _:
      False{}

# an address, an offset, a size or an index of the value v: an i32 extended
# with 0 bits, as memory.bend takes them, or an i64
def Wasm.addr(v: Sx.Wasm.Value) -> Word(64n):
  match v:
    case Sx.Wasm.Value.i32{U32{w}}:
      Sd.Word.pad(32n, 32n, w)
    case Sx.Wasm.Value.i64{w}:
      w
    case _:
      Word.zero(64n)

# the value of a result of 64 bits for a memory or a table of 64-bit
# addresses (an i64), else of 32 (an i32, its low bits)
def Wasm.of_addr(is64: Bool, w: Word(64n)) -> Sx.Wasm.Value:
  match is64:
    case True{}:
      Sx.Wasm.Value.i64{w}
    case False{}:
      Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, w)}}

# Choices
# -------
#
# Where the spec leaves a value open, the engine's bits choose it (impl.bend:
# Wasm.Engine), read in order; past the list, each bit is False.

# the engine's next bit, and the bits after it
def Wasm.bit(bits: List<&2, Bool>) -> Bool & List<&2, Bool>:
  match bits:
    case Nil{}:
      (False{}, Nil{})
    case Con{b, rest}:
      (b, rest)

def Wasm.bits.con(-p: Nat, b: Bool, r: Word(p) & List<&2, Bool>) -> Word(1n+p) & List<&2, Bool>:
  (w, rest) = r
  (WCon{b, w}, rest)

# the engine's next n bits, as a word, the first lowest
def Wasm.bits(n: Nat, bits: List<&2, Bool>) -> Word(n) & List<&2, Bool>:
  match n:
    case 0n:
      (WNil{}, bits)
    case 1n+p:
      match bits:
        case Nil{}:
          Wasm.bits.con(p, False{}, Wasm.bits(p, Nil{}))
        case Con{b, rest}:
          Wasm.bits.con(p, b, Wasm.bits(p, rest))

def Wasm.nan.frac(+p: Nat, r: Word(p) & List<&2, Bool>) -> Word(1n+p) & List<&2, Bool>:
  (w, rest) = r
  (Sd.Word.push(p, True{}, w), rest)

# the NaN of the sign s and the fraction f, of m fraction bits and e
# exponent bits: its exponent field all ones (spec 4.3.1: fbits)
def Wasm.nan(+m: Nat, +e: Nat, s: Bool, f: Word(m)) -> Word(Fl.Float.width(m, e)):
  Fl.Float.pack(m, e, s, Sd.Word.cat(m, e, f, Word.not(e, Word.zero(e))))

def Wasm.out.frac(+p: Nat, +e: Nat, s: Bool, r: Word(1n+p) & List<&2, Bool>) -> Word(Fl.Float.width(1n+p, e)) & List<&2, Bool>:
  (f, rest) = r
  (Wasm.nan(1n+p, e, s, f), rest)

def Wasm.out.sign(+p: Nat, +e: Nat, arithmetic: Bool, s: Bool, bits: List<&2, Bool>) -> Word(Fl.Float.width(1n+p, e)) & List<&2, Bool>:
  match arithmetic:
    case True{}:
      Wasm.out.frac(p, e, s, Wasm.nan.frac(p, Wasm.bits(p, bits)))
    case False{}:
      (Wasm.nan(1n+p, e, s, Sd.Word.top(1n+p)), bits)

def Wasm.out.nan(+p: Nat, +e: Nat, arithmetic: Bool, r: Bool & List<&2, Bool>) -> Word(Fl.Float.width(1n+p, e)) & List<&2, Bool>:
  (s, rest) = r
  Wasm.out.sign(p, e, arithmetic, s, rest)

# a float result (Float.Out) of p + 1 fraction bits and e exponent bits:
# its bits; or a NaN (spec 4.3.3: nans), whose sign is the engine's next
# bit, and whose payload, when it may be any arithmetic one, has its top bit
# 1 and the engine's next p bits below it, else is canonical
def Wasm.out(+p: Nat, +e: Nat, o: Fl.Float.Out<Fl.Float.width(1n+p, e)>, bits: List<&2, Bool>) -> Word(Fl.Float.width(1n+p, e)) & List<&2, Bool>:
  match o:
    case Fl.Float.Out.val{w}:
      (w, bits)
    case Fl.Float.Out.nan{a}:
      Wasm.out.nan(p, e, a, Wasm.bit(bits))

# Numbers
# -------
#
# The numeric instructions (spec 4.4.1), on the operators of int.bend and
# float.bend: f32 is m = 23 fraction bits and e = 8 exponent bits, f64 is
# m = 52 and e = 11.

# a value an instruction gives, none for a trap, and the engine's bits after
# the choices it made
type Wasm.Got is Data:
  Wasm.Got{v: Maybe<&2, Sx.Wasm.Value>, bits: List<&2, Bool>}

def Wasm.got.i64(r: Maybe<&2, Word(64n)>, bits: List<&2, Bool>) -> Wasm.Got:
  match r:
    case None{}:
      Wasm.Got{None{}, bits}
    case Some{w}:
      Wasm.Got{Some{Sx.Wasm.Value.i64{w}}, bits}

def Wasm.got.f32(r: Word(32n) & List<&2, Bool>) -> Wasm.Got:
  (w, bits) = r
  Wasm.Got{Some{Sx.Wasm.Value.f32{w}}, bits}

def Wasm.got.f64(r: Word(64n) & List<&2, Bool>) -> Wasm.Got:
  (w, bits) = r
  Wasm.Got{Some{Sx.Wasm.Value.f64{w}}, bits}

# a unary operator on i32 (spec 4.3.2); extendM_s sign-extends the low M bits
def Wasm.iunop32(op: Sx.Wasm.Unop, +w: Word(32n)) -> Word(32n):
  match op:
    case Sx.Wasm.Unop.clz{}:
      In.Int.clz(32n, w)
    case Sx.Wasm.Unop.ctz{}:
      In.Int.ctz(32n, w)
    case Sx.Wasm.Unop.popcnt{}:
      In.Int.popcnt(32n, w)
    case Sx.Wasm.Unop.extend{k}:
      match k:
        case 8n:
          In.Int.extend_low_s(8n, 24n, w)
        case 16n:
          In.Int.extend_low_s(16n, 16n, w)
        case _:
          w
    case _:
      w

# a unary operator on i64 (spec 4.3.2)
def Wasm.iunop64(op: Sx.Wasm.Unop, +w: Word(64n)) -> Word(64n):
  match op:
    case Sx.Wasm.Unop.clz{}:
      In.Int.clz(64n, w)
    case Sx.Wasm.Unop.ctz{}:
      In.Int.ctz(64n, w)
    case Sx.Wasm.Unop.popcnt{}:
      In.Int.popcnt(64n, w)
    case Sx.Wasm.Unop.extend{k}:
      match k:
        case 8n:
          In.Int.extend_low_s(8n, 56n, w)
        case 16n:
          In.Int.extend_low_s(16n, 48n, w)
        case 32n:
          In.Int.extend_low_s(32n, 32n, w)
        case _:
          w
    case _:
      w

# a unary operator on floats (spec 4.3.3)
def Wasm.funop(+m: Nat, +e: Nat, op: Sx.Wasm.Unop, +w: Word(Fl.Float.width(m, e))) -> Fl.Float.Out<Fl.Float.width(m, e)>:
  match op:
    case Sx.Wasm.Unop.abs{}:
      Fl.Float.Out.val{Fl.Float.abs(m, e, w)}
    case Sx.Wasm.Unop.neg{}:
      Fl.Float.Out.val{Fl.Float.neg(m, e, w)}
    case Sx.Wasm.Unop.sqrt{}:
      Fl.Float.sqrt(m, e, w)
    case Sx.Wasm.Unop.ceil{}:
      Fl.Float.integral(Fl.Float.Dir.ceil{}, m, e, w)
    case Sx.Wasm.Unop.floor{}:
      Fl.Float.integral(Fl.Float.Dir.floor{}, m, e, w)
    case Sx.Wasm.Unop.trunc{}:
      Fl.Float.integral(Fl.Float.Dir.trunc{}, m, e, w)
    case Sx.Wasm.Unop.nearest{}:
      Fl.Float.integral(Fl.Float.Dir.nearest{}, m, e, w)
    case _:
      Fl.Float.Out.val{w}

# unop (spec 4.4.1) of the value v
def Wasm.unop(op: Sx.Wasm.Unop, v: Sx.Wasm.Value, bits: List<&2, Bool>) -> Wasm.Got:
  match v:
    case Sx.Wasm.Value.i32{U32{w}}:
      Wasm.Got{Some{Sx.Wasm.Value.i32{U32{Wasm.iunop32(op, w)}}}, bits}
    case Sx.Wasm.Value.i64{w}:
      Wasm.Got{Some{Sx.Wasm.Value.i64{Wasm.iunop64(op, w)}}, bits}
    case Sx.Wasm.Value.f32{w}:
      Wasm.got.f32(Wasm.out(22n, 8n, Wasm.funop(23n, 8n, op, w), bits))
    case Sx.Wasm.Value.f64{w}:
      Wasm.got.f64(Wasm.out(51n, 11n, Wasm.funop(52n, 11n, op, w), bits))
    case _:
      Wasm.Got{None{}, bits}

# a binary operator on iN (spec 4.3.2): none for a division by 0, or an
# overflow of div_s, which trap
def Wasm.ibinop(+n: Nat, op: Sx.Wasm.Binop, +a: Word(n), +b: Word(n)) -> Maybe<&2, Word(n)>:
  match op:
    case Sx.Wasm.Binop.add{}:
      Some{Word.add(n, a, b)}
    case Sx.Wasm.Binop.sub{}:
      Some{Word.sub(n, a, b)}
    case Sx.Wasm.Binop.mul{}:
      Some{Word.mul(n, a, b)}
    case Sx.Wasm.Binop.div{s}:
      match s:
        case True{}:
          In.Int.div_s(n, a, b)
        case False{}:
          In.Int.div_u(n, a, b)
    case Sx.Wasm.Binop.rem{s}:
      match s:
        case True{}:
          In.Int.rem_s(n, a, b)
        case False{}:
          In.Int.rem_u(n, a, b)
    case Sx.Wasm.Binop.and{}:
      Some{Word.and(n, a, b)}
    case Sx.Wasm.Binop.or{}:
      Some{Word.or(n, a, b)}
    case Sx.Wasm.Binop.xor{}:
      Some{Word.xor(n, a, b)}
    case Sx.Wasm.Binop.shl{}:
      Some{In.Int.shl(n, a, b)}
    case Sx.Wasm.Binop.shr{s}:
      match s:
        case True{}:
          Some{In.Int.shr_s(n, a, b)}
        case False{}:
          Some{In.Int.shr_u(n, a, b)}
    case Sx.Wasm.Binop.rotl{}:
      Some{In.Int.rotl(n, a, b)}
    case Sx.Wasm.Binop.rotr{}:
      Some{In.Int.rotr(n, a, b)}
    case _:
      None{}

def Wasm.op.of(r: Maybe<&2, Word(32n)>) -> Maybe<&2, U32>:
  match r:
    case None{}:
      None{}
    case Some{w}:
      Some{U32{w}}

def Wasm.op.shr(s: Bool, +a: U32, +b: U32) -> Maybe<&2, U32>:
  match s:
    case False{}:
      Some{U32.shrn(a, U32.to_nat(U32.and(b, 31)))}
    case True{}:
      match a b:
        case U32{x} U32{y}:
          Some{U32{In.Int.shr_s(32n, x, y)}}

# a binary operator on i32 (spec 4.3.2): add, sub, and, or, shl and shr_u as
# the model before this one computes them (Wasm/i32/impl.bend: Wasm.op), on U32s, which
# the Lean interpreter computes fast; the others as Wasm.ibinop
def Wasm.op(op: Sx.Wasm.Binop, +a: U32, +b: U32) -> Maybe<&2, U32>:
  match op:
    case Sx.Wasm.Binop.add{}:
      Some{U32.add(a, b)}
    case Sx.Wasm.Binop.sub{}:
      Some{U32.sub(a, b)}
    case Sx.Wasm.Binop.and{}:
      Some{U32.and(a, b)}
    case Sx.Wasm.Binop.or{}:
      Some{U32.or(a, b)}
    case Sx.Wasm.Binop.shl{}:
      Some{U32.shln(a, U32.to_nat(U32.and(b, 31)))}
    case Sx.Wasm.Binop.shr{s}:
      Wasm.op.shr(s, a, b)
    case o:
      match a b:
        case U32{x} U32{y}:
          Wasm.op.of(Wasm.ibinop(32n, o, x, y))

# a binary operator on floats (spec 4.3.3)
def Wasm.fbinop(+m: Nat, +e: Nat, op: Sx.Wasm.Binop, +a: Word(Fl.Float.width(m, e)), +b: Word(Fl.Float.width(m, e))) -> Fl.Float.Out<Fl.Float.width(m, e)>:
  match op:
    case Sx.Wasm.Binop.add{}:
      Fl.Float.add(m, e, a, b)
    case Sx.Wasm.Binop.sub{}:
      Fl.Float.sub(m, e, a, b)
    case Sx.Wasm.Binop.mul{}:
      Fl.Float.mul(m, e, a, b)
    case Sx.Wasm.Binop.fdiv{}:
      Fl.Float.div(m, e, a, b)
    case Sx.Wasm.Binop.min{}:
      Fl.Float.min(m, e, a, b)
    case Sx.Wasm.Binop.max{}:
      Fl.Float.max(m, e, a, b)
    case Sx.Wasm.Binop.copysign{}:
      Fl.Float.Out.val{Fl.Float.copysign(m, e, a, b)}
    case _:
      Fl.Float.Out.val{a}

# binop (spec 4.4.1) of the values a and b
def Wasm.binop(op: Sx.Wasm.Binop, a: Sx.Wasm.Value, b: Sx.Wasm.Value, bits: List<&2, Bool>) -> Wasm.Got:
  match a b:
    case Sx.Wasm.Value.i32{x} Sx.Wasm.Value.i32{y}:
      Wasm.Got{Maybe.map(&2, U32, Sx.Wasm.Value, u => Sx.Wasm.Value.i32{u}, Wasm.op(op, x, y)), bits}
    case Sx.Wasm.Value.i64{x} Sx.Wasm.Value.i64{y}:
      Wasm.got.i64(Wasm.ibinop(64n, op, x, y), bits)
    case Sx.Wasm.Value.f32{x} Sx.Wasm.Value.f32{y}:
      Wasm.got.f32(Wasm.out(22n, 8n, Wasm.fbinop(23n, 8n, op, x, y), bits))
    case Sx.Wasm.Value.f64{x} Sx.Wasm.Value.f64{y}:
      Wasm.got.f64(Wasm.out(51n, 11n, Wasm.fbinop(52n, 11n, op, x, y), bits))
    case _ _:
      Wasm.Got{None{}, bits}

# a comparison of iN (spec 4.3.2)
def Wasm.irelop(+n: Nat, op: Sx.Wasm.Relop, +a: Word(n), +b: Word(n)) -> Bool:
  match op:
    case Sx.Wasm.Relop.eq{}:
      In.Int.is_eq(n, a, b)
    case Sx.Wasm.Relop.ne{}:
      In.Int.is_ne(n, a, b)
    case Sx.Wasm.Relop.lt{s}:
      Bool.pick(Bool, s, In.Int.is_lt_s(n, a, b), In.Int.is_lt_u(n, a, b))
    case Sx.Wasm.Relop.gt{s}:
      Bool.pick(Bool, s, In.Int.is_gt_s(n, a, b), In.Int.is_gt_u(n, a, b))
    case Sx.Wasm.Relop.le{s}:
      Bool.pick(Bool, s, In.Int.is_le_s(n, a, b), In.Int.is_le_u(n, a, b))
    case Sx.Wasm.Relop.ge{s}:
      Bool.pick(Bool, s, In.Int.is_ge_s(n, a, b), In.Int.is_ge_u(n, a, b))
    case _:
      False{}

# a comparison of floats (spec 4.3.3)
def Wasm.frelop(+m: Nat, +e: Nat, op: Sx.Wasm.Relop, +a: Word(Fl.Float.width(m, e)), +b: Word(Fl.Float.width(m, e))) -> Bool:
  match op:
    case Sx.Wasm.Relop.eq{}:
      Fl.Float.eq(m, e, a, b)
    case Sx.Wasm.Relop.ne{}:
      Fl.Float.ne(m, e, a, b)
    case Sx.Wasm.Relop.flt{}:
      Fl.Float.lt(m, e, a, b)
    case Sx.Wasm.Relop.fgt{}:
      Fl.Float.gt(m, e, a, b)
    case Sx.Wasm.Relop.fle{}:
      Fl.Float.le(m, e, a, b)
    case Sx.Wasm.Relop.fge{}:
      Fl.Float.ge(m, e, a, b)
    case _:
      False{}

# a comparison of i32 (spec 4.3.2): eq, ne and the unsigned ones as the
# model before this one computes them (Wasm/i32/impl.bend: Wasm.op), on U32s; the
# signed ones as Wasm.irelop
def Wasm.rel(op: Sx.Wasm.Relop, +a: U32, +b: U32) -> Bool:
  match op:
    case Sx.Wasm.Relop.eq{}:
      U32.is_eq(a, b)
    case Sx.Wasm.Relop.ne{}:
      U32.is_ne(a, b)
    case Sx.Wasm.Relop.lt{False{}}:
      U32.is_lt(a, b)
    case Sx.Wasm.Relop.gt{False{}}:
      U32.is_gt(a, b)
    case Sx.Wasm.Relop.le{False{}}:
      U32.is_le(a, b)
    case Sx.Wasm.Relop.ge{False{}}:
      U32.is_ge(a, b)
    case o:
      match a b:
        case U32{x} U32{y}:
          Wasm.irelop(32n, o, x, y)

# relop (spec 4.4.1) of the values a and b: 1 when it holds, else 0
def Wasm.relop(op: Sx.Wasm.Relop, a: Sx.Wasm.Value, b: Sx.Wasm.Value) -> Maybe<&2, Sx.Wasm.Value>:
  match a b:
    case Sx.Wasm.Value.i32{x} Sx.Wasm.Value.i32{y}:
      Some{Wasm.bool(Wasm.rel(op, x, y))}
    case Sx.Wasm.Value.i64{x} Sx.Wasm.Value.i64{y}:
      Some{Wasm.bool(Wasm.irelop(64n, op, x, y))}
    case Sx.Wasm.Value.f32{x} Sx.Wasm.Value.f32{y}:
      Some{Wasm.bool(Wasm.frelop(23n, 8n, op, x, y))}
    case Sx.Wasm.Value.f64{x} Sx.Wasm.Value.f64{y}:
      Some{Wasm.bool(Wasm.frelop(52n, 11n, op, x, y))}
    case _ _:
      None{}

# eqz (spec 4.4.1, testop): 1 when the value is 0, else 0
def Wasm.eqz(v: Sx.Wasm.Value) -> Maybe<&2, Sx.Wasm.Value>:
  match v:
    case Sx.Wasm.Value.i32{u}:
      Some{Wasm.bool(U32.is_zero(u))}
    case Sx.Wasm.Value.i64{w}:
      Some{Wasm.bool(Sd.Word.is_zero(64n, w))}
    case _:
      None{}

def Wasm.convert.of(+m: Nat, +e: Nat, s: Bool, +n: Nat, +w: Word(n)) -> Word(Fl.Float.width(m, e)):
  match s:
    case True{}:
      Fl.Float.convert_s(m, e, n, w)
    case False{}:
      Fl.Float.convert_u(m, e, n, w)

# convert_sx (spec 4.3.4) of the value v to the type t
def Wasm.convert(t: Sx.Wasm.Numtype, s: Bool, v: Sx.Wasm.Value) -> Maybe<&2, Sx.Wasm.Value>:
  match t v:
    case Sx.Wasm.Numtype.f32{} Sx.Wasm.Value.i32{U32{w}}:
      Some{Sx.Wasm.Value.f32{Wasm.convert.of(23n, 8n, s, 32n, w)}}
    case Sx.Wasm.Numtype.f32{} Sx.Wasm.Value.i64{w}:
      Some{Sx.Wasm.Value.f32{Wasm.convert.of(23n, 8n, s, 64n, w)}}
    case Sx.Wasm.Numtype.f64{} Sx.Wasm.Value.i32{U32{w}}:
      Some{Sx.Wasm.Value.f64{Wasm.convert.of(52n, 11n, s, 32n, w)}}
    case Sx.Wasm.Numtype.f64{} Sx.Wasm.Value.i64{w}:
      Some{Sx.Wasm.Value.f64{Wasm.convert.of(52n, 11n, s, 64n, w)}}
    case _ _:
      None{}

def Wasm.trunc.of(+m: Nat, +e: Nat, s: Bool, +n: Nat, +w: Word(Fl.Float.width(m, e))) -> Maybe<&2, Word(n)>:
  match s:
    case True{}:
      Fl.Float.trunc_s(m, e, n, w)
    case False{}:
      Fl.Float.trunc_u(m, e, n, w)

# trunc_sx (spec 4.3.4) of the value v to the type t; none, a trap, when it
# is undefined
def Wasm.trunc(t: Sx.Wasm.Numtype, s: Bool, v: Sx.Wasm.Value) -> Maybe<&2, Sx.Wasm.Value>:
  match t v:
    case Sx.Wasm.Numtype.i32{} Sx.Wasm.Value.f32{w}:
      Maybe.map(&2, Word(32n), Sx.Wasm.Value, x => Sx.Wasm.Value.i32{U32{x}}, Wasm.trunc.of(23n, 8n, s, 32n, w))
    case Sx.Wasm.Numtype.i32{} Sx.Wasm.Value.f64{w}:
      Maybe.map(&2, Word(32n), Sx.Wasm.Value, x => Sx.Wasm.Value.i32{U32{x}}, Wasm.trunc.of(52n, 11n, s, 32n, w))
    case Sx.Wasm.Numtype.i64{} Sx.Wasm.Value.f32{w}:
      Maybe.map(&2, Word(64n), Sx.Wasm.Value, x => Sx.Wasm.Value.i64{x}, Wasm.trunc.of(23n, 8n, s, 64n, w))
    case Sx.Wasm.Numtype.i64{} Sx.Wasm.Value.f64{w}:
      Maybe.map(&2, Word(64n), Sx.Wasm.Value, x => Sx.Wasm.Value.i64{x}, Wasm.trunc.of(52n, 11n, s, 64n, w))
    case _ _:
      None{}

def Wasm.trunc_sat.of(+m: Nat, +e: Nat, s: Bool, +n: Nat, +w: Word(Fl.Float.width(m, e))) -> Word(n):
  match s:
    case True{}:
      Fl.Float.trunc_sat_s(m, e, n, w)
    case False{}:
      Fl.Float.trunc_sat_u(m, e, n, w)

# trunc_sat_sx (spec 4.3.4) of the value v to the type t
def Wasm.trunc_sat(t: Sx.Wasm.Numtype, s: Bool, v: Sx.Wasm.Value) -> Maybe<&2, Sx.Wasm.Value>:
  match t v:
    case Sx.Wasm.Numtype.i32{} Sx.Wasm.Value.f32{w}:
      Some{Sx.Wasm.Value.i32{U32{Wasm.trunc_sat.of(23n, 8n, s, 32n, w)}}}
    case Sx.Wasm.Numtype.i32{} Sx.Wasm.Value.f64{w}:
      Some{Sx.Wasm.Value.i32{U32{Wasm.trunc_sat.of(52n, 11n, s, 32n, w)}}}
    case Sx.Wasm.Numtype.i64{} Sx.Wasm.Value.f32{w}:
      Some{Sx.Wasm.Value.i64{Wasm.trunc_sat.of(23n, 8n, s, 64n, w)}}
    case Sx.Wasm.Numtype.i64{} Sx.Wasm.Value.f64{w}:
      Some{Sx.Wasm.Value.i64{Wasm.trunc_sat.of(52n, 11n, s, 64n, w)}}
    case _ _:
      None{}

# extend_sx (spec 4.3.4) of an i32 to an i64
def Wasm.extend(s: Bool, v: Sx.Wasm.Value) -> Maybe<&2, Sx.Wasm.Value>:
  match v:
    case Sx.Wasm.Value.i32{U32{+w}}:
      Some{Sx.Wasm.Value.i64{Sd.Word.extend(32n, 32n, s, w)}}
    case _:
      None{}

# wrap (spec 4.3.4) of an i64 to an i32: its low bits
def Wasm.wrap(v: Sx.Wasm.Value) -> Maybe<&2, Sx.Wasm.Value>:
  match v:
    case Sx.Wasm.Value.i64{w}:
      Some{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, w)}}}
    case _:
      None{}

# reinterpret (spec 4.3.4): the same bits, as the other type of their width
def Wasm.reinterpret(v: Sx.Wasm.Value) -> Maybe<&2, Sx.Wasm.Value>:
  match v:
    case Sx.Wasm.Value.i32{U32{w}}:
      Some{Sx.Wasm.Value.f32{w}}
    case Sx.Wasm.Value.i64{w}:
      Some{Sx.Wasm.Value.f64{w}}
    case Sx.Wasm.Value.f32{w}:
      Some{Sx.Wasm.Value.i32{U32{w}}}
    case Sx.Wasm.Value.f64{w}:
      Some{Sx.Wasm.Value.i64{w}}
    case _:
      None{}

# promote (spec 4.3.4) of an f32 to an f64
def Wasm.promote(v: Sx.Wasm.Value, bits: List<&2, Bool>) -> Wasm.Got:
  match v:
    case Sx.Wasm.Value.f32{w}:
      Wasm.got.f64(Wasm.out(51n, 11n, Fl.Float.to_format(23n, 8n, 52n, 11n, w), bits))
    case _:
      Wasm.Got{None{}, bits}

# demote (spec 4.3.4) of an f64 to an f32
def Wasm.demote(v: Sx.Wasm.Value, bits: List<&2, Bool>) -> Wasm.Got:
  match v:
    case Sx.Wasm.Value.f64{w}:
      Wasm.got.f32(Wasm.out(22n, 8n, Fl.Float.to_format(52n, 11n, 23n, 8n, w), bits))
    case _:
      Wasm.Got{None{}, bits}

# cvtop (spec 4.4.1) of the value v to the type t
def Wasm.cvtop(t: Sx.Wasm.Numtype, op: Sx.Wasm.Cvtop, v: Sx.Wasm.Value, bits: List<&2, Bool>) -> Wasm.Got:
  match op:
    case Sx.Wasm.Cvtop.extend{s}:
      Wasm.Got{Wasm.extend(s, v), bits}
    case Sx.Wasm.Cvtop.wrap{}:
      Wasm.Got{Wasm.wrap(v), bits}
    case Sx.Wasm.Cvtop.convert{s}:
      Wasm.Got{Wasm.convert(t, s, v), bits}
    case Sx.Wasm.Cvtop.reinterpret{}:
      Wasm.Got{Wasm.reinterpret(v), bits}
    case Sx.Wasm.Cvtop.trunc{s}:
      Wasm.Got{Wasm.trunc(t, s, v), bits}
    case Sx.Wasm.Cvtop.trunc_sat{s}:
      Wasm.Got{Wasm.trunc_sat(t, s, v), bits}
    case Sx.Wasm.Cvtop.promote{}:
      Wasm.promote(v, bits)
    case Sx.Wasm.Cvtop.demote{}:
      Wasm.demote(v, bits)

# Vectors
# -------
#
# The vector instructions (spec 4.4.2), on the templates of simd.bend with
# the operators of int.bend and float.bend. A shape of lanes of k bits has
# 128 / k lanes: i8x16, i16x8, i32x4, i64x2, f32x4, f64x2.

def Wasm.lanes.con(-c: Nat, -A: Data, x: A, r: Sm.Lanes(c, A) & List<&2, Bool>) -> Sm.Lanes(1n+c, A) & List<&2, Bool>:
  (t, bits) = r
  (Sm.Lanes.con{x, t}, bits)

def Wasm.lanes.next(
  -c: Nat, -A: Data, r: A & List<&2, Bool>, more: List<&2, Bool> -> Sm.Lanes(c, A) & List<&2, Bool>
) -> Sm.Lanes(1n+c, A) & List<&2, Bool>:
  (x, bits) = r
  Wasm.lanes.con(c, A, x, more(bits))

# the bits of each lane of float results, lane 0 first, NaNs as Wasm.out
# picks them
def Wasm.lanes.out(
  +p: Nat, +e: Nat, c: Nat, ls: Sm.Lanes(c, Fl.Float.Out<Fl.Float.width(1n+p, e)>), bits: List<&2, Bool>
) -> Sm.Lanes(c, Word(Fl.Float.width(1n+p, e))) & List<&2, Bool>:
  match c:
    case 0n:
      (Sm.Lanes.nil{}, bits)
    case 1n+q:
      match ls:
        case Sm.Lanes.con{o, t}:
          Wasm.lanes.next(q, Word(Fl.Float.width(1n+p, e)), Wasm.out(p, e, o, bits), bs => Wasm.lanes.out(p, e, q, t, bs))

# the vector of the lanes ls, and the engine's bits after them
def Wasm.v.joined(+c: Nat, +n: Nat, r: Sm.Lanes(c, Word(n)) & List<&2, Bool>) -> Word(Nat.mul(c, n)) & List<&2, Bool>:
  (ls, bits) = r
  (Sm.V128.from_lanes(c, n, ls), bits)

# iadd_N of each lane (spec 4.3.5, ivbinop)
def Wasm.v.iadd(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.ivbinop(~8n, ~(x => y => Word.add(8n, x, y)), 16n, a, b)
    case 16n:
      Sm.V128.ivbinop(~16n, ~(x => y => Word.add(16n, x, y)), 8n, a, b)
    case 32n:
      Sm.V128.ivbinop(~32n, ~(x => y => Word.add(32n, x, y)), 4n, a, b)
    case 64n:
      Sm.V128.ivbinop(~64n, ~(x => y => Word.add(64n, x, y)), 2n, a, b)
    case _:
      a

# isub_N of each lane
def Wasm.v.isub(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.ivbinop(~8n, ~(x => y => Word.sub(8n, x, y)), 16n, a, b)
    case 16n:
      Sm.V128.ivbinop(~16n, ~(x => y => Word.sub(16n, x, y)), 8n, a, b)
    case 32n:
      Sm.V128.ivbinop(~32n, ~(x => y => Word.sub(32n, x, y)), 4n, a, b)
    case 64n:
      Sm.V128.ivbinop(~64n, ~(x => y => Word.sub(64n, x, y)), 2n, a, b)
    case _:
      a

# imul_N of each lane
def Wasm.v.imul(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 16n:
      Sm.V128.ivbinop(~16n, ~(x => y => Word.mul(16n, x, y)), 8n, a, b)
    case 32n:
      Sm.V128.ivbinop(~32n, ~(x => y => Word.mul(32n, x, y)), 4n, a, b)
    case 64n:
      Sm.V128.ivbinop(~64n, ~(x => y => Word.mul(64n, x, y)), 2n, a, b)
    case _:
      a

# iadd_sat_s_N of each lane
def Wasm.v.add_sat_s(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.ivbinop(~8n, ~(x => y => In.Int.add_sat_s(8n, x, y)), 16n, a, b)
    case 16n:
      Sm.V128.ivbinop(~16n, ~(x => y => In.Int.add_sat_s(16n, x, y)), 8n, a, b)
    case _:
      a

# iadd_sat_u_N of each lane
def Wasm.v.add_sat_u(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.ivbinop(~8n, ~(x => y => In.Int.add_sat_u(8n, x, y)), 16n, a, b)
    case 16n:
      Sm.V128.ivbinop(~16n, ~(x => y => In.Int.add_sat_u(16n, x, y)), 8n, a, b)
    case _:
      a

# isub_sat_s_N of each lane
def Wasm.v.sub_sat_s(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.ivbinop(~8n, ~(x => y => In.Int.sub_sat_s(8n, x, y)), 16n, a, b)
    case 16n:
      Sm.V128.ivbinop(~16n, ~(x => y => In.Int.sub_sat_s(16n, x, y)), 8n, a, b)
    case _:
      a

# isub_sat_u_N of each lane
def Wasm.v.sub_sat_u(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.ivbinop(~8n, ~(x => y => In.Int.sub_sat_u(8n, x, y)), 16n, a, b)
    case 16n:
      Sm.V128.ivbinop(~16n, ~(x => y => In.Int.sub_sat_u(16n, x, y)), 8n, a, b)
    case _:
      a

# iavgr_u_N of each lane
def Wasm.v.avgr_u(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.ivbinop(~8n, ~(x => y => In.Int.avgr_u(8n, x, y)), 16n, a, b)
    case 16n:
      Sm.V128.ivbinop(~16n, ~(x => y => In.Int.avgr_u(16n, x, y)), 8n, a, b)
    case _:
      a

# imin_s_N of each lane
def Wasm.v.min_s(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.ivbinop(~8n, ~(x => y => In.Int.min_s(8n, x, y)), 16n, a, b)
    case 16n:
      Sm.V128.ivbinop(~16n, ~(x => y => In.Int.min_s(16n, x, y)), 8n, a, b)
    case 32n:
      Sm.V128.ivbinop(~32n, ~(x => y => In.Int.min_s(32n, x, y)), 4n, a, b)
    case _:
      a

# imin_u_N of each lane
def Wasm.v.min_u(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.ivbinop(~8n, ~(x => y => In.Int.min_u(8n, x, y)), 16n, a, b)
    case 16n:
      Sm.V128.ivbinop(~16n, ~(x => y => In.Int.min_u(16n, x, y)), 8n, a, b)
    case 32n:
      Sm.V128.ivbinop(~32n, ~(x => y => In.Int.min_u(32n, x, y)), 4n, a, b)
    case _:
      a

# imax_s_N of each lane
def Wasm.v.max_s(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.ivbinop(~8n, ~(x => y => In.Int.max_s(8n, x, y)), 16n, a, b)
    case 16n:
      Sm.V128.ivbinop(~16n, ~(x => y => In.Int.max_s(16n, x, y)), 8n, a, b)
    case 32n:
      Sm.V128.ivbinop(~32n, ~(x => y => In.Int.max_s(32n, x, y)), 4n, a, b)
    case _:
      a

# imax_u_N of each lane
def Wasm.v.max_u(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.ivbinop(~8n, ~(x => y => In.Int.max_u(8n, x, y)), 16n, a, b)
    case 16n:
      Sm.V128.ivbinop(~16n, ~(x => y => In.Int.max_u(16n, x, y)), 8n, a, b)
    case 32n:
      Sm.V128.ivbinop(~32n, ~(x => y => In.Int.max_u(32n, x, y)), 4n, a, b)
    case _:
      a

# iabs_N of each lane (spec 4.3.5, ivunop)
def Wasm.v.iabs(k: Nat, a: Word(128n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.ivunop(~8n, ~(x => In.Int.abs(8n, x)), 16n, a)
    case 16n:
      Sm.V128.ivunop(~16n, ~(x => In.Int.abs(16n, x)), 8n, a)
    case 32n:
      Sm.V128.ivunop(~32n, ~(x => In.Int.abs(32n, x)), 4n, a)
    case 64n:
      Sm.V128.ivunop(~64n, ~(x => In.Int.abs(64n, x)), 2n, a)
    case _:
      a

# ineg_N of each lane
def Wasm.v.ineg(k: Nat, a: Word(128n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.ivunop(~8n, ~(x => In.Int.neg(8n, x)), 16n, a)
    case 16n:
      Sm.V128.ivunop(~16n, ~(x => In.Int.neg(16n, x)), 8n, a)
    case 32n:
      Sm.V128.ivunop(~32n, ~(x => In.Int.neg(32n, x)), 4n, a)
    case 64n:
      Sm.V128.ivunop(~64n, ~(x => In.Int.neg(64n, x)), 2n, a)
    case _:
      a

# ipopcnt_N of each lane
def Wasm.v.popcnt(k: Nat, a: Word(128n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.ivunop(~8n, ~(x => In.Int.popcnt(8n, x)), 16n, a)
    case _:
      a

# ieq_N of each lane (spec 4.3.5, ivrelop)
def Wasm.v.ieq(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.relop(~8n, ~(x => y => In.Int.is_eq(8n, x, y)), 16n, a, b)
    case 16n:
      Sm.V128.relop(~16n, ~(x => y => In.Int.is_eq(16n, x, y)), 8n, a, b)
    case 32n:
      Sm.V128.relop(~32n, ~(x => y => In.Int.is_eq(32n, x, y)), 4n, a, b)
    case 64n:
      Sm.V128.relop(~64n, ~(x => y => In.Int.is_eq(64n, x, y)), 2n, a, b)
    case _:
      a

# ine_N of each lane
def Wasm.v.ine(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.relop(~8n, ~(x => y => In.Int.is_ne(8n, x, y)), 16n, a, b)
    case 16n:
      Sm.V128.relop(~16n, ~(x => y => In.Int.is_ne(16n, x, y)), 8n, a, b)
    case 32n:
      Sm.V128.relop(~32n, ~(x => y => In.Int.is_ne(32n, x, y)), 4n, a, b)
    case 64n:
      Sm.V128.relop(~64n, ~(x => y => In.Int.is_ne(64n, x, y)), 2n, a, b)
    case _:
      a

# ilt_s_N of each lane
def Wasm.v.ilt_s(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.relop(~8n, ~(x => y => In.Int.is_lt_s(8n, x, y)), 16n, a, b)
    case 16n:
      Sm.V128.relop(~16n, ~(x => y => In.Int.is_lt_s(16n, x, y)), 8n, a, b)
    case 32n:
      Sm.V128.relop(~32n, ~(x => y => In.Int.is_lt_s(32n, x, y)), 4n, a, b)
    case 64n:
      Sm.V128.relop(~64n, ~(x => y => In.Int.is_lt_s(64n, x, y)), 2n, a, b)
    case _:
      a

# ilt_u_N of each lane
def Wasm.v.ilt_u(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.relop(~8n, ~(x => y => In.Int.is_lt_u(8n, x, y)), 16n, a, b)
    case 16n:
      Sm.V128.relop(~16n, ~(x => y => In.Int.is_lt_u(16n, x, y)), 8n, a, b)
    case 32n:
      Sm.V128.relop(~32n, ~(x => y => In.Int.is_lt_u(32n, x, y)), 4n, a, b)
    case _:
      a

# igt_s_N of each lane
def Wasm.v.igt_s(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.relop(~8n, ~(x => y => In.Int.is_gt_s(8n, x, y)), 16n, a, b)
    case 16n:
      Sm.V128.relop(~16n, ~(x => y => In.Int.is_gt_s(16n, x, y)), 8n, a, b)
    case 32n:
      Sm.V128.relop(~32n, ~(x => y => In.Int.is_gt_s(32n, x, y)), 4n, a, b)
    case 64n:
      Sm.V128.relop(~64n, ~(x => y => In.Int.is_gt_s(64n, x, y)), 2n, a, b)
    case _:
      a

# igt_u_N of each lane
def Wasm.v.igt_u(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.relop(~8n, ~(x => y => In.Int.is_gt_u(8n, x, y)), 16n, a, b)
    case 16n:
      Sm.V128.relop(~16n, ~(x => y => In.Int.is_gt_u(16n, x, y)), 8n, a, b)
    case 32n:
      Sm.V128.relop(~32n, ~(x => y => In.Int.is_gt_u(32n, x, y)), 4n, a, b)
    case _:
      a

# ile_s_N of each lane
def Wasm.v.ile_s(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.relop(~8n, ~(x => y => In.Int.is_le_s(8n, x, y)), 16n, a, b)
    case 16n:
      Sm.V128.relop(~16n, ~(x => y => In.Int.is_le_s(16n, x, y)), 8n, a, b)
    case 32n:
      Sm.V128.relop(~32n, ~(x => y => In.Int.is_le_s(32n, x, y)), 4n, a, b)
    case 64n:
      Sm.V128.relop(~64n, ~(x => y => In.Int.is_le_s(64n, x, y)), 2n, a, b)
    case _:
      a

# ile_u_N of each lane
def Wasm.v.ile_u(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.relop(~8n, ~(x => y => In.Int.is_le_u(8n, x, y)), 16n, a, b)
    case 16n:
      Sm.V128.relop(~16n, ~(x => y => In.Int.is_le_u(16n, x, y)), 8n, a, b)
    case 32n:
      Sm.V128.relop(~32n, ~(x => y => In.Int.is_le_u(32n, x, y)), 4n, a, b)
    case _:
      a

# ige_s_N of each lane
def Wasm.v.ige_s(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.relop(~8n, ~(x => y => In.Int.is_ge_s(8n, x, y)), 16n, a, b)
    case 16n:
      Sm.V128.relop(~16n, ~(x => y => In.Int.is_ge_s(16n, x, y)), 8n, a, b)
    case 32n:
      Sm.V128.relop(~32n, ~(x => y => In.Int.is_ge_s(32n, x, y)), 4n, a, b)
    case 64n:
      Sm.V128.relop(~64n, ~(x => y => In.Int.is_ge_s(64n, x, y)), 2n, a, b)
    case _:
      a

# ige_u_N of each lane
def Wasm.v.ige_u(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.relop(~8n, ~(x => y => In.Int.is_ge_u(8n, x, y)), 16n, a, b)
    case 16n:
      Sm.V128.relop(~16n, ~(x => y => In.Int.is_ge_u(16n, x, y)), 8n, a, b)
    case 32n:
      Sm.V128.relop(~32n, ~(x => y => In.Int.is_ge_u(32n, x, y)), 4n, a, b)
    case _:
      a

# ishl_N of each lane and the count (spec 4.3.5, ivshiftop)
def Wasm.v.shl(k: Nat, a: Word(128n), n: Word(32n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.shiftop(~8n, ~(x => y => In.Int.shl(8n, x, y)), 16n, a, n)
    case 16n:
      Sm.V128.shiftop(~16n, ~(x => y => In.Int.shl(16n, x, y)), 8n, a, n)
    case 32n:
      Sm.V128.shiftop(~32n, ~(x => y => In.Int.shl(32n, x, y)), 4n, a, n)
    case 64n:
      Sm.V128.shiftop(~64n, ~(x => y => In.Int.shl(64n, x, y)), 2n, a, n)
    case _:
      a

# ishr_s_N of each lane and the count
def Wasm.v.shr_s(k: Nat, a: Word(128n), n: Word(32n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.shiftop(~8n, ~(x => y => In.Int.shr_s(8n, x, y)), 16n, a, n)
    case 16n:
      Sm.V128.shiftop(~16n, ~(x => y => In.Int.shr_s(16n, x, y)), 8n, a, n)
    case 32n:
      Sm.V128.shiftop(~32n, ~(x => y => In.Int.shr_s(32n, x, y)), 4n, a, n)
    case 64n:
      Sm.V128.shiftop(~64n, ~(x => y => In.Int.shr_s(64n, x, y)), 2n, a, n)
    case _:
      a

# ishr_u_N of each lane and the count
def Wasm.v.shr_u(k: Nat, a: Word(128n), n: Word(32n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.shiftop(~8n, ~(x => y => In.Int.shr_u(8n, x, y)), 16n, a, n)
    case 16n:
      Sm.V128.shiftop(~16n, ~(x => y => In.Int.shr_u(16n, x, y)), 8n, a, n)
    case 32n:
      Sm.V128.shiftop(~32n, ~(x => y => In.Int.shr_u(32n, x, y)), 4n, a, n)
    case 64n:
      Sm.V128.shiftop(~64n, ~(x => y => In.Int.shr_u(64n, x, y)), 2n, a, n)
    case _:
      a

def Wasm.v.add_sat(k: Nat, s: Bool, a: Word(128n), b: Word(128n)) -> Word(128n):
  match s:
    case True{}:
      Wasm.v.add_sat_s(k, a, b)
    case False{}:
      Wasm.v.add_sat_u(k, a, b)

def Wasm.v.sub_sat(k: Nat, s: Bool, a: Word(128n), b: Word(128n)) -> Word(128n):
  match s:
    case True{}:
      Wasm.v.sub_sat_s(k, a, b)
    case False{}:
      Wasm.v.sub_sat_u(k, a, b)

def Wasm.v.min(k: Nat, s: Bool, a: Word(128n), b: Word(128n)) -> Word(128n):
  match s:
    case True{}:
      Wasm.v.min_s(k, a, b)
    case False{}:
      Wasm.v.min_u(k, a, b)

def Wasm.v.max(k: Nat, s: Bool, a: Word(128n), b: Word(128n)) -> Word(128n):
  match s:
    case True{}:
      Wasm.v.max_s(k, a, b)
    case False{}:
      Wasm.v.max_u(k, a, b)

def Wasm.v.shr(k: Nat, s: Bool, a: Word(128n), n: Word(32n)) -> Word(128n):
  match s:
    case True{}:
      Wasm.v.shr_s(k, a, n)
    case False{}:
      Wasm.v.shr_u(k, a, n)

# all_true (spec 4.4.2, vtestop): no lane is 0
def Wasm.v.all_true(k: Nat, a: Word(128n)) -> Bool:
  match k:
    case 8n:
      Sm.V128.all_true(~8n, 16n, a)
    case 16n:
      Sm.V128.all_true(~16n, 8n, a)
    case 32n:
      Sm.V128.all_true(~32n, 4n, a)
    case 64n:
      Sm.V128.all_true(~64n, 2n, a)
    case _:
      False{}

# bitmask (spec 4.3.5, ivbitmask)
def Wasm.v.bitmask(k: Nat, a: Word(128n)) -> Word(32n):
  match k:
    case 8n:
      Sm.V128.bitmask(~8n, 16n, a)
    case 16n:
      Sm.V128.bitmask(~16n, 8n, a)
    case 32n:
      Sm.V128.bitmask(~32n, 4n, a)
    case 64n:
      Sm.V128.bitmask(~64n, 2n, a)
    case _:
      Word.zero(32n)

# relaxed_laneselect (spec 4.3.6) of each lane, of R_laneselect = r
def Wasm.v.laneselect(k: Nat, r: Bool, a: Word(128n), b: Word(128n), m: Word(128n)) -> Word(128n):
  match k:
    case 8n:
      In.Int.bitselect(128n, a, b, Sm.V128.relaxed_laneselect.mask(~8n, 16n, r, m))
    case 16n:
      In.Int.bitselect(128n, a, b, Sm.V128.relaxed_laneselect.mask(~16n, 8n, r, m))
    case 32n:
      In.Int.bitselect(128n, a, b, Sm.V128.relaxed_laneselect.mask(~32n, 4n, r, m))
    case 64n:
      In.Int.bitselect(128n, a, b, Sm.V128.relaxed_laneselect.mask(~64n, 2n, r, m))
    case _:
      a

# A template's lane operator is a def that first matches on its lane, so
# that `bend -o` keeps it whole in each copy of the template (unfolding its
# float operators at fixed widths makes copies of millions of nodes)

def Wasm.f32.abs(x: Word(32n)) -> Word(32n):
  match x:
    case WCon{b, r}:
      Fl.Float.abs(23n, 8n, WCon{b, r})

def Wasm.f32.neg(x: Word(32n)) -> Word(32n):
  match x:
    case WCon{b, r}:
      Fl.Float.neg(23n, 8n, WCon{b, r})

def Wasm.f32.sqrt(x: Word(32n)) -> Fl.Float.Out<32n>:
  match x:
    case WCon{b, r}:
      Fl.Float.sqrt(23n, 8n, WCon{b, r})

def Wasm.f32.ceil(x: Word(32n)) -> Fl.Float.Out<32n>:
  match x:
    case WCon{b, r}:
      Fl.Float.integral(Fl.Float.Dir.ceil{}, 23n, 8n, WCon{b, r})

def Wasm.f32.floor(x: Word(32n)) -> Fl.Float.Out<32n>:
  match x:
    case WCon{b, r}:
      Fl.Float.integral(Fl.Float.Dir.floor{}, 23n, 8n, WCon{b, r})

def Wasm.f32.trunc(x: Word(32n)) -> Fl.Float.Out<32n>:
  match x:
    case WCon{b, r}:
      Fl.Float.integral(Fl.Float.Dir.trunc{}, 23n, 8n, WCon{b, r})

def Wasm.f32.nearest(x: Word(32n)) -> Fl.Float.Out<32n>:
  match x:
    case WCon{b, r}:
      Fl.Float.integral(Fl.Float.Dir.nearest{}, 23n, 8n, WCon{b, r})

def Wasm.f32.add(x: Word(32n), y: Word(32n)) -> Fl.Float.Out<32n>:
  match x:
    case WCon{b, r}:
      Fl.Float.add(23n, 8n, WCon{b, r}, y)

def Wasm.f32.sub(x: Word(32n), y: Word(32n)) -> Fl.Float.Out<32n>:
  match x:
    case WCon{b, r}:
      Fl.Float.sub(23n, 8n, WCon{b, r}, y)

def Wasm.f32.mul(x: Word(32n), y: Word(32n)) -> Fl.Float.Out<32n>:
  match x:
    case WCon{b, r}:
      Fl.Float.mul(23n, 8n, WCon{b, r}, y)

def Wasm.f32.div(x: Word(32n), y: Word(32n)) -> Fl.Float.Out<32n>:
  match x:
    case WCon{b, r}:
      Fl.Float.div(23n, 8n, WCon{b, r}, y)

def Wasm.f32.min(x: Word(32n), y: Word(32n)) -> Fl.Float.Out<32n>:
  match x:
    case WCon{b, r}:
      Fl.Float.min(23n, 8n, WCon{b, r}, y)

def Wasm.f32.max(x: Word(32n), y: Word(32n)) -> Fl.Float.Out<32n>:
  match x:
    case WCon{b, r}:
      Fl.Float.max(23n, 8n, WCon{b, r}, y)

def Wasm.f32.pmin(x: Word(32n), y: Word(32n)) -> Word(32n):
  match x:
    case WCon{b, r}:
      Fl.Float.pmin(23n, 8n, WCon{b, r}, y)

def Wasm.f32.pmax(x: Word(32n), y: Word(32n)) -> Word(32n):
  match x:
    case WCon{b, r}:
      Fl.Float.pmax(23n, 8n, WCon{b, r}, y)

def Wasm.f32.eq(x: Word(32n), y: Word(32n)) -> Bool:
  match x:
    case WCon{b, r}:
      Fl.Float.eq(23n, 8n, WCon{b, r}, y)

def Wasm.f32.ne(x: Word(32n), y: Word(32n)) -> Bool:
  match x:
    case WCon{b, r}:
      Fl.Float.ne(23n, 8n, WCon{b, r}, y)

def Wasm.f32.lt(x: Word(32n), y: Word(32n)) -> Bool:
  match x:
    case WCon{b, r}:
      Fl.Float.lt(23n, 8n, WCon{b, r}, y)

def Wasm.f32.gt(x: Word(32n), y: Word(32n)) -> Bool:
  match x:
    case WCon{b, r}:
      Fl.Float.gt(23n, 8n, WCon{b, r}, y)

def Wasm.f32.le(x: Word(32n), y: Word(32n)) -> Bool:
  match x:
    case WCon{b, r}:
      Fl.Float.le(23n, 8n, WCon{b, r}, y)

def Wasm.f32.ge(x: Word(32n), y: Word(32n)) -> Bool:
  match x:
    case WCon{b, r}:
      Fl.Float.ge(23n, 8n, WCon{b, r}, y)

def Wasm.f32.fma(x: Word(32n), y: Word(32n), z: Word(32n)) -> Fl.Float.Out<32n>:
  match x:
    case WCon{b, r}:
      Fl.Float.fma(23n, 8n, WCon{b, r}, y, z)

def Wasm.f64.abs(x: Word(64n)) -> Word(64n):
  match x:
    case WCon{b, r}:
      Fl.Float.abs(52n, 11n, WCon{b, r})

def Wasm.f64.neg(x: Word(64n)) -> Word(64n):
  match x:
    case WCon{b, r}:
      Fl.Float.neg(52n, 11n, WCon{b, r})

def Wasm.f64.sqrt(x: Word(64n)) -> Fl.Float.Out<64n>:
  match x:
    case WCon{b, r}:
      Fl.Float.sqrt(52n, 11n, WCon{b, r})

def Wasm.f64.ceil(x: Word(64n)) -> Fl.Float.Out<64n>:
  match x:
    case WCon{b, r}:
      Fl.Float.integral(Fl.Float.Dir.ceil{}, 52n, 11n, WCon{b, r})

def Wasm.f64.floor(x: Word(64n)) -> Fl.Float.Out<64n>:
  match x:
    case WCon{b, r}:
      Fl.Float.integral(Fl.Float.Dir.floor{}, 52n, 11n, WCon{b, r})

def Wasm.f64.trunc(x: Word(64n)) -> Fl.Float.Out<64n>:
  match x:
    case WCon{b, r}:
      Fl.Float.integral(Fl.Float.Dir.trunc{}, 52n, 11n, WCon{b, r})

def Wasm.f64.nearest(x: Word(64n)) -> Fl.Float.Out<64n>:
  match x:
    case WCon{b, r}:
      Fl.Float.integral(Fl.Float.Dir.nearest{}, 52n, 11n, WCon{b, r})

def Wasm.f64.add(x: Word(64n), y: Word(64n)) -> Fl.Float.Out<64n>:
  match x:
    case WCon{b, r}:
      Fl.Float.add(52n, 11n, WCon{b, r}, y)

def Wasm.f64.sub(x: Word(64n), y: Word(64n)) -> Fl.Float.Out<64n>:
  match x:
    case WCon{b, r}:
      Fl.Float.sub(52n, 11n, WCon{b, r}, y)

def Wasm.f64.mul(x: Word(64n), y: Word(64n)) -> Fl.Float.Out<64n>:
  match x:
    case WCon{b, r}:
      Fl.Float.mul(52n, 11n, WCon{b, r}, y)

def Wasm.f64.div(x: Word(64n), y: Word(64n)) -> Fl.Float.Out<64n>:
  match x:
    case WCon{b, r}:
      Fl.Float.div(52n, 11n, WCon{b, r}, y)

def Wasm.f64.min(x: Word(64n), y: Word(64n)) -> Fl.Float.Out<64n>:
  match x:
    case WCon{b, r}:
      Fl.Float.min(52n, 11n, WCon{b, r}, y)

def Wasm.f64.max(x: Word(64n), y: Word(64n)) -> Fl.Float.Out<64n>:
  match x:
    case WCon{b, r}:
      Fl.Float.max(52n, 11n, WCon{b, r}, y)

def Wasm.f64.pmin(x: Word(64n), y: Word(64n)) -> Word(64n):
  match x:
    case WCon{b, r}:
      Fl.Float.pmin(52n, 11n, WCon{b, r}, y)

def Wasm.f64.pmax(x: Word(64n), y: Word(64n)) -> Word(64n):
  match x:
    case WCon{b, r}:
      Fl.Float.pmax(52n, 11n, WCon{b, r}, y)

def Wasm.f64.eq(x: Word(64n), y: Word(64n)) -> Bool:
  match x:
    case WCon{b, r}:
      Fl.Float.eq(52n, 11n, WCon{b, r}, y)

def Wasm.f64.ne(x: Word(64n), y: Word(64n)) -> Bool:
  match x:
    case WCon{b, r}:
      Fl.Float.ne(52n, 11n, WCon{b, r}, y)

def Wasm.f64.lt(x: Word(64n), y: Word(64n)) -> Bool:
  match x:
    case WCon{b, r}:
      Fl.Float.lt(52n, 11n, WCon{b, r}, y)

def Wasm.f64.gt(x: Word(64n), y: Word(64n)) -> Bool:
  match x:
    case WCon{b, r}:
      Fl.Float.gt(52n, 11n, WCon{b, r}, y)

def Wasm.f64.le(x: Word(64n), y: Word(64n)) -> Bool:
  match x:
    case WCon{b, r}:
      Fl.Float.le(52n, 11n, WCon{b, r}, y)

def Wasm.f64.ge(x: Word(64n), y: Word(64n)) -> Bool:
  match x:
    case WCon{b, r}:
      Fl.Float.ge(52n, 11n, WCon{b, r}, y)

def Wasm.f64.fma(x: Word(64n), y: Word(64n), z: Word(64n)) -> Fl.Float.Out<64n>:
  match x:
    case WCon{b, r}:
      Fl.Float.fma(52n, 11n, WCon{b, r}, y, z)

def Wasm.f32.convert_s(x: Word(32n)) -> Word(32n):
  match x:
    case WCon{b, r}:
      Fl.Float.convert_s(23n, 8n, 32n, WCon{b, r})

def Wasm.f32.convert_u(x: Word(32n)) -> Word(32n):
  match x:
    case WCon{b, r}:
      Fl.Float.convert_u(23n, 8n, 32n, WCon{b, r})

def Wasm.f64.convert_s(x: Word(32n)) -> Word(64n):
  match x:
    case WCon{b, r}:
      Fl.Float.convert_s(52n, 11n, 32n, WCon{b, r})

def Wasm.f64.convert_u(x: Word(32n)) -> Word(64n):
  match x:
    case WCon{b, r}:
      Fl.Float.convert_u(52n, 11n, 32n, WCon{b, r})

def Wasm.f32.trunc_sat_s(x: Word(32n)) -> Word(32n):
  match x:
    case WCon{b, r}:
      Fl.Float.trunc_sat_s(23n, 8n, 32n, WCon{b, r})

def Wasm.f32.trunc_s(x: Word(32n)) -> Maybe<&2, Word(32n)>:
  match x:
    case WCon{b, r}:
      Fl.Float.trunc_s(23n, 8n, 32n, WCon{b, r})

def Wasm.f32.trunc_sat_u(x: Word(32n)) -> Word(32n):
  match x:
    case WCon{b, r}:
      Fl.Float.trunc_sat_u(23n, 8n, 32n, WCon{b, r})

def Wasm.f32.trunc_u(x: Word(32n)) -> Maybe<&2, Word(32n)>:
  match x:
    case WCon{b, r}:
      Fl.Float.trunc_u(23n, 8n, 32n, WCon{b, r})

def Wasm.f64.trunc_sat_s(x: Word(64n)) -> Word(32n):
  match x:
    case WCon{b, r}:
      Fl.Float.trunc_sat_s(52n, 11n, 32n, WCon{b, r})

def Wasm.f64.trunc_s(x: Word(64n)) -> Maybe<&2, Word(32n)>:
  match x:
    case WCon{b, r}:
      Fl.Float.trunc_s(52n, 11n, 32n, WCon{b, r})

def Wasm.f64.trunc_sat_u(x: Word(64n)) -> Word(32n):
  match x:
    case WCon{b, r}:
      Fl.Float.trunc_sat_u(52n, 11n, 32n, WCon{b, r})

def Wasm.f64.trunc_u(x: Word(64n)) -> Maybe<&2, Word(32n)>:
  match x:
    case WCon{b, r}:
      Fl.Float.trunc_u(52n, 11n, 32n, WCon{b, r})

def Wasm.f64.demote(x: Word(64n)) -> Fl.Float.Out<32n>:
  match x:
    case WCon{b, r}:
      Fl.Float.to_format(52n, 11n, 23n, 8n, WCon{b, r})

def Wasm.f32.promote(x: Word(32n)) -> Fl.Float.Out<64n>:
  match x:
    case WCon{b, r}:
      Fl.Float.to_format(23n, 8n, 52n, 11n, WCon{b, r})

# fabs_N of each lane (spec 4.3.5, fvunop)
def Wasm.v.fabs(k: Nat, a: Word(128n)) -> Word(128n):
  match k:
    case 32n:
      Sm.V128.ivunop(~32n, ~(x => Wasm.f32.abs(x)), 4n, a)
    case 64n:
      Sm.V128.ivunop(~64n, ~(x => Wasm.f64.abs(x)), 2n, a)
    case _:
      a

# fneg_N of each lane
def Wasm.v.fneg(k: Nat, a: Word(128n)) -> Word(128n):
  match k:
    case 32n:
      Sm.V128.ivunop(~32n, ~(x => Wasm.f32.neg(x)), 4n, a)
    case 64n:
      Sm.V128.ivunop(~64n, ~(x => Wasm.f64.neg(x)), 2n, a)
    case _:
      a

# fsqrt_N of each lane, the NaNs the engine's (Wasm.out)
def Wasm.v.fsqrt(k: Nat, a: Word(128n), bits: List<&2, Bool>) -> Word(128n) & List<&2, Bool>:
  match k:
    case 32n:
      Wasm.v.joined(4n, 32n, Wasm.lanes.out(22n, 8n, 4n, Sm.V128.map(~32n, ~Fl.Float.Out<32n>, ~(x => Wasm.f32.sqrt(x)), 4n, a), bits))
    case 64n:
      Wasm.v.joined(2n, 64n, Wasm.lanes.out(51n, 11n, 2n, Sm.V128.map(~64n, ~Fl.Float.Out<64n>, ~(x => Wasm.f64.sqrt(x)), 2n, a), bits))
    case _:
      (a, bits)

# fceil_N of each lane
def Wasm.v.fceil(k: Nat, a: Word(128n), bits: List<&2, Bool>) -> Word(128n) & List<&2, Bool>:
  match k:
    case 32n:
      Wasm.v.joined(4n, 32n, Wasm.lanes.out(22n, 8n, 4n, Sm.V128.map(~32n, ~Fl.Float.Out<32n>, ~(x => Wasm.f32.ceil(x)), 4n, a), bits))
    case 64n:
      Wasm.v.joined(2n, 64n, Wasm.lanes.out(51n, 11n, 2n, Sm.V128.map(~64n, ~Fl.Float.Out<64n>, ~(x => Wasm.f64.ceil(x)), 2n, a), bits))
    case _:
      (a, bits)

# ffloor_N of each lane
def Wasm.v.ffloor(k: Nat, a: Word(128n), bits: List<&2, Bool>) -> Word(128n) & List<&2, Bool>:
  match k:
    case 32n:
      Wasm.v.joined(4n, 32n, Wasm.lanes.out(22n, 8n, 4n, Sm.V128.map(~32n, ~Fl.Float.Out<32n>, ~(x => Wasm.f32.floor(x)), 4n, a), bits))
    case 64n:
      Wasm.v.joined(2n, 64n, Wasm.lanes.out(51n, 11n, 2n, Sm.V128.map(~64n, ~Fl.Float.Out<64n>, ~(x => Wasm.f64.floor(x)), 2n, a), bits))
    case _:
      (a, bits)

# ftrunc_N of each lane
def Wasm.v.ftrunc(k: Nat, a: Word(128n), bits: List<&2, Bool>) -> Word(128n) & List<&2, Bool>:
  match k:
    case 32n:
      Wasm.v.joined(4n, 32n, Wasm.lanes.out(22n, 8n, 4n, Sm.V128.map(~32n, ~Fl.Float.Out<32n>, ~(x => Wasm.f32.trunc(x)), 4n, a), bits))
    case 64n:
      Wasm.v.joined(2n, 64n, Wasm.lanes.out(51n, 11n, 2n, Sm.V128.map(~64n, ~Fl.Float.Out<64n>, ~(x => Wasm.f64.trunc(x)), 2n, a), bits))
    case _:
      (a, bits)

# fnearest_N of each lane
def Wasm.v.fnearest(k: Nat, a: Word(128n), bits: List<&2, Bool>) -> Word(128n) & List<&2, Bool>:
  match k:
    case 32n:
      Wasm.v.joined(4n, 32n, Wasm.lanes.out(22n, 8n, 4n, Sm.V128.map(~32n, ~Fl.Float.Out<32n>, ~(x => Wasm.f32.nearest(x)), 4n, a), bits))
    case 64n:
      Wasm.v.joined(2n, 64n, Wasm.lanes.out(51n, 11n, 2n, Sm.V128.map(~64n, ~Fl.Float.Out<64n>, ~(x => Wasm.f64.nearest(x)), 2n, a), bits))
    case _:
      (a, bits)

# fadd_N of each lane (spec 4.3.5, fvbinop), the NaNs the engine's
def Wasm.v.fadd(k: Nat, a: Word(128n), b: Word(128n), bits: List<&2, Bool>) -> Word(128n) & List<&2, Bool>:
  match k:
    case 32n:
      Wasm.v.joined(4n, 32n, Wasm.lanes.out(22n, 8n, 4n, Sm.V128.zip(~32n, ~Fl.Float.Out<32n>, ~(x => y => Wasm.f32.add(x, y)), 4n, a, b), bits))
    case 64n:
      Wasm.v.joined(2n, 64n, Wasm.lanes.out(51n, 11n, 2n, Sm.V128.zip(~64n, ~Fl.Float.Out<64n>, ~(x => y => Wasm.f64.add(x, y)), 2n, a, b), bits))
    case _:
      (a, bits)

# fsub_N of each lane (spec 4.3.5, fvbinop), the NaNs the engine's
def Wasm.v.fsub(k: Nat, a: Word(128n), b: Word(128n), bits: List<&2, Bool>) -> Word(128n) & List<&2, Bool>:
  match k:
    case 32n:
      Wasm.v.joined(4n, 32n, Wasm.lanes.out(22n, 8n, 4n, Sm.V128.zip(~32n, ~Fl.Float.Out<32n>, ~(x => y => Wasm.f32.sub(x, y)), 4n, a, b), bits))
    case 64n:
      Wasm.v.joined(2n, 64n, Wasm.lanes.out(51n, 11n, 2n, Sm.V128.zip(~64n, ~Fl.Float.Out<64n>, ~(x => y => Wasm.f64.sub(x, y)), 2n, a, b), bits))
    case _:
      (a, bits)

# fmul_N of each lane (spec 4.3.5, fvbinop), the NaNs the engine's
def Wasm.v.fmul(k: Nat, a: Word(128n), b: Word(128n), bits: List<&2, Bool>) -> Word(128n) & List<&2, Bool>:
  match k:
    case 32n:
      Wasm.v.joined(4n, 32n, Wasm.lanes.out(22n, 8n, 4n, Sm.V128.zip(~32n, ~Fl.Float.Out<32n>, ~(x => y => Wasm.f32.mul(x, y)), 4n, a, b), bits))
    case 64n:
      Wasm.v.joined(2n, 64n, Wasm.lanes.out(51n, 11n, 2n, Sm.V128.zip(~64n, ~Fl.Float.Out<64n>, ~(x => y => Wasm.f64.mul(x, y)), 2n, a, b), bits))
    case _:
      (a, bits)

# fdiv_N of each lane (spec 4.3.5, fvbinop), the NaNs the engine's
def Wasm.v.fdiv(k: Nat, a: Word(128n), b: Word(128n), bits: List<&2, Bool>) -> Word(128n) & List<&2, Bool>:
  match k:
    case 32n:
      Wasm.v.joined(4n, 32n, Wasm.lanes.out(22n, 8n, 4n, Sm.V128.zip(~32n, ~Fl.Float.Out<32n>, ~(x => y => Wasm.f32.div(x, y)), 4n, a, b), bits))
    case 64n:
      Wasm.v.joined(2n, 64n, Wasm.lanes.out(51n, 11n, 2n, Sm.V128.zip(~64n, ~Fl.Float.Out<64n>, ~(x => y => Wasm.f64.div(x, y)), 2n, a, b), bits))
    case _:
      (a, bits)

# fmin_N of each lane (spec 4.3.5, fvbinop), the NaNs the engine's
def Wasm.v.fmin(k: Nat, a: Word(128n), b: Word(128n), bits: List<&2, Bool>) -> Word(128n) & List<&2, Bool>:
  match k:
    case 32n:
      Wasm.v.joined(4n, 32n, Wasm.lanes.out(22n, 8n, 4n, Sm.V128.zip(~32n, ~Fl.Float.Out<32n>, ~(x => y => Wasm.f32.min(x, y)), 4n, a, b), bits))
    case 64n:
      Wasm.v.joined(2n, 64n, Wasm.lanes.out(51n, 11n, 2n, Sm.V128.zip(~64n, ~Fl.Float.Out<64n>, ~(x => y => Wasm.f64.min(x, y)), 2n, a, b), bits))
    case _:
      (a, bits)

# fmax_N of each lane (spec 4.3.5, fvbinop), the NaNs the engine's
def Wasm.v.fmax(k: Nat, a: Word(128n), b: Word(128n), bits: List<&2, Bool>) -> Word(128n) & List<&2, Bool>:
  match k:
    case 32n:
      Wasm.v.joined(4n, 32n, Wasm.lanes.out(22n, 8n, 4n, Sm.V128.zip(~32n, ~Fl.Float.Out<32n>, ~(x => y => Wasm.f32.max(x, y)), 4n, a, b), bits))
    case 64n:
      Wasm.v.joined(2n, 64n, Wasm.lanes.out(51n, 11n, 2n, Sm.V128.zip(~64n, ~Fl.Float.Out<64n>, ~(x => y => Wasm.f64.max(x, y)), 2n, a, b), bits))
    case _:
      (a, bits)

# fpmin_N of each lane
def Wasm.v.pmin(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 32n:
      Sm.V128.ivbinop(~32n, ~(x => y => Wasm.f32.pmin(x, y)), 4n, a, b)
    case 64n:
      Sm.V128.ivbinop(~64n, ~(x => y => Wasm.f64.pmin(x, y)), 2n, a, b)
    case _:
      a

# fpmax_N of each lane
def Wasm.v.pmax(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 32n:
      Sm.V128.ivbinop(~32n, ~(x => y => Wasm.f32.pmax(x, y)), 4n, a, b)
    case 64n:
      Sm.V128.ivbinop(~64n, ~(x => y => Wasm.f64.pmax(x, y)), 2n, a, b)
    case _:
      a

# feq_N of each lane (spec 4.3.5, fvrelop)
def Wasm.v.feq(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 32n:
      Sm.V128.relop(~32n, ~(x => y => Wasm.f32.eq(x, y)), 4n, a, b)
    case 64n:
      Sm.V128.relop(~64n, ~(x => y => Wasm.f64.eq(x, y)), 2n, a, b)
    case _:
      a

# fne_N of each lane (spec 4.3.5, fvrelop)
def Wasm.v.fne(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 32n:
      Sm.V128.relop(~32n, ~(x => y => Wasm.f32.ne(x, y)), 4n, a, b)
    case 64n:
      Sm.V128.relop(~64n, ~(x => y => Wasm.f64.ne(x, y)), 2n, a, b)
    case _:
      a

# flt_N of each lane (spec 4.3.5, fvrelop)
def Wasm.v.flt(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 32n:
      Sm.V128.relop(~32n, ~(x => y => Wasm.f32.lt(x, y)), 4n, a, b)
    case 64n:
      Sm.V128.relop(~64n, ~(x => y => Wasm.f64.lt(x, y)), 2n, a, b)
    case _:
      a

# fgt_N of each lane (spec 4.3.5, fvrelop)
def Wasm.v.fgt(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 32n:
      Sm.V128.relop(~32n, ~(x => y => Wasm.f32.gt(x, y)), 4n, a, b)
    case 64n:
      Sm.V128.relop(~64n, ~(x => y => Wasm.f64.gt(x, y)), 2n, a, b)
    case _:
      a

# fle_N of each lane (spec 4.3.5, fvrelop)
def Wasm.v.fle(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 32n:
      Sm.V128.relop(~32n, ~(x => y => Wasm.f32.le(x, y)), 4n, a, b)
    case 64n:
      Sm.V128.relop(~64n, ~(x => y => Wasm.f64.le(x, y)), 2n, a, b)
    case _:
      a

# fge_N of each lane (spec 4.3.5, fvrelop)
def Wasm.v.fge(k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 32n:
      Sm.V128.relop(~32n, ~(x => y => Wasm.f32.ge(x, y)), 4n, a, b)
    case 64n:
      Sm.V128.relop(~64n, ~(x => y => Wasm.f64.ge(x, y)), 2n, a, b)
    case _:
      a

# the vector of the lanes ls, then as many lanes 0 (vcvtop with zero), and
# the engine's bits after them
def Wasm.v.joined_zero(+c: Nat, +n: Nat, r: Sm.Lanes(c, Word(n)) & List<&2, Bool>) -> Word(Nat.mul(Nat.add(c, c), n)) & List<&2, Bool>:
  (ls, bits) = r
  (Sm.V128.from_lanes_zero(c, n, ls), bits)

# the parameters of relaxed SIMD (spec 4.3.6: R_fmadd, R_fmin, R_fmax,
# R_idot, R_iq15mulr, R_trunc_u, R_trunc_s, R_swizzle, R_laneselect), which
# the engine fixes for the whole run (impl.bend: Wasm.Engine): a Bool is 0
# (False) or 1, a Nat is 0 to 3
type Wasm.Relaxed is Data:
  Wasm.Relaxed{
    fmadd: Bool, fmin: Nat, fmax: Nat, idot: Bool, iq15mulr: Bool, trunc_u: Bool, trunc_s: Bool, swizzle: Bool,
    laneselect: Bool}

# a float is a NaN
def Wasm.is_nan(+m: Nat, +e: Nat, w: Word(Fl.Float.width(m, e))) -> Bool:
  Fl.Float.Class.is_nan(Nat.add(m, 1n), Fl.Float.classify(m, e, w))

# a lane of relaxed_min or relaxed_max: a float result, or the NaN w, whose
# sign the engine picks (spec 4.3.6: NaN(n), of the payload n of w)
type Wasm.Lane<-n: Nat> is Data:
  Wasm.Lane.out{o: Fl.Float.Out<n>}
  Wasm.Lane.free{w: Word(n)}

def Wasm.lane.signed(+m: Nat, +e: Nat, s: Bool, sm: Bool & Word(Nat.add(m, e)), bits: List<&2, Bool>) -> Word(Fl.Float.width(m, e)) & List<&2, Bool>:
  (old, mag) = sm
  (Fl.Float.pack(m, e, s, mag), bits)

def Wasm.lane.sign(+m: Nat, +e: Nat, w: Word(Fl.Float.width(m, e)), r: Bool & List<&2, Bool>) -> Word(Fl.Float.width(m, e)) & List<&2, Bool>:
  (s, bits) = r
  Wasm.lane.signed(m, e, s, Fl.Float.unpack(m, e, w), bits)

# the bits of a lane (Wasm.Lane): a float result as Wasm.out picks it, or
# the NaN with the engine's next bit as its sign
def Wasm.lane(+p: Nat, +e: Nat, l: Wasm.Lane<Fl.Float.width(1n+p, e)>, bits: List<&2, Bool>) -> Word(Fl.Float.width(1n+p, e)) & List<&2, Bool>:
  match l:
    case Wasm.Lane.out{o}:
      Wasm.out(p, e, o, bits)
    case Wasm.Lane.free{w}:
      Wasm.lane.sign(1n+p, e, w, Wasm.bit(bits))

# the bits of each lane (Wasm.lane), lane 0 first
def Wasm.lanes.pick(
  +p: Nat, +e: Nat, c: Nat, ls: Sm.Lanes(c, Wasm.Lane<Fl.Float.width(1n+p, e)>), bits: List<&2, Bool>
) -> Sm.Lanes(c, Word(Fl.Float.width(1n+p, e))) & List<&2, Bool>:
  match c:
    case 0n:
      (Sm.Lanes.nil{}, bits)
    case 1n+q:
      match ls:
        case Sm.Lanes.con{l, t}:
          Wasm.lanes.next(q, Word(Fl.Float.width(1n+p, e)), Wasm.lane(p, e, l, bits), bs => Wasm.lanes.pick(p, e, q, t, bs))

# the result of frelaxed_min or frelaxed_max (spec 4.3.6) of R = r is its
# NaN(n): R = 1 and z1 a NaN (na), or R = 2, z1 not a NaN and z2 one
def Wasm.relaxed.is_nan_n(r: Nat, na: Bool) -> Bool:
  match r:
    case 0n:
      False{}
    case 1n+q:
      match q:
        case 0n:
          na
        case 1n+t:
          match t:
            case 0n:
              Bool.not(na)
            case 1n+u:
              False{}

# the lane l of relaxed_min or relaxed_max of R = r and z1 = x
# (V128.relaxed_minmax.lane), its NaN(n) a Wasm.Lane.free
def Wasm.relaxed.lane(+m: Nat, +e: Nat, r: Nat, +x: Word(Fl.Float.width(m, e)), l: Wasm.Lane<Fl.Float.width(m, e)>) -> Wasm.Lane<Fl.Float.width(m, e)>:
  match l:
    case Wasm.Lane.out{Fl.Float.Out.val{+w}}:
      Bool.pick(Wasm.Lane<Fl.Float.width(m, e)>, Wasm.is_nan(m, e, w) && Wasm.relaxed.is_nan_n(r, Wasm.is_nan(m, e, x)),
        Wasm.Lane.free{w}, Wasm.Lane.out{Fl.Float.Out.val{w}})
    case Wasm.Lane.out{Fl.Float.Out.nan{a}}:
      Wasm.Lane.out{Fl.Float.Out.nan{a}}
    case Wasm.Lane.free{w}:
      Wasm.Lane.free{w}

def Wasm.f32.is_nan(x: Word(32n)) -> Bool:
  match x:
    case WCon{b, r}:
      Wasm.is_nan(23n, 8n, WCon{b, r})

def Wasm.f32.relaxed(q: Nat, x: Word(32n), l: Wasm.Lane<32n>) -> Wasm.Lane<32n>:
  match x:
    case WCon{b, r}:
      Wasm.relaxed.lane(23n, 8n, q, WCon{b, r}, l)

def Wasm.f64.is_nan(x: Word(64n)) -> Bool:
  match x:
    case WCon{b, r}:
      Wasm.is_nan(52n, 11n, WCon{b, r})

def Wasm.f64.relaxed(q: Nat, x: Word(64n), l: Wasm.Lane<64n>) -> Wasm.Lane<64n>:
  match x:
    case WCon{b, r}:
      Wasm.relaxed.lane(52n, 11n, q, WCon{b, r}, l)

# relaxed_min (spec 4.3.6: frelaxed_min) of each lane, of R_fmin = r
def Wasm.v.relaxed_min(k: Nat, +r: Nat, +a: Word(128n), b: Word(128n), bits: List<&2, Bool>) -> Word(128n) & List<&2, Bool>:
  match k:
    case 32n:
      Wasm.v.joined(4n, 32n, Wasm.lanes.pick(22n, 8n, 4n,
        Sm.Lanes.zip3(~Nat, ~Word(32n), ~Wasm.Lane<32n>, ~Wasm.Lane<32n>, ~(q => x => l => Wasm.f32.relaxed(q, x, l)),
          4n, Sm.Lanes.fill(Nat, 4n, r), Sm.V128.to_lanes(4n, 32n, a),
          Sm.V128.relaxed_min(~32n, ~Wasm.Lane<32n>, ~(x => Wasm.f32.is_nan(x)),
            ~(x => y => Wasm.Lane.out{Wasm.f32.min(x, y)}), ~(w => Wasm.Lane.out{Fl.Float.Out.val{w}}), 4n, r, a, b)),
        bits))
    case 64n:
      Wasm.v.joined(2n, 64n, Wasm.lanes.pick(51n, 11n, 2n,
        Sm.Lanes.zip3(~Nat, ~Word(64n), ~Wasm.Lane<64n>, ~Wasm.Lane<64n>, ~(q => x => l => Wasm.f64.relaxed(q, x, l)),
          2n, Sm.Lanes.fill(Nat, 2n, r), Sm.V128.to_lanes(2n, 64n, a),
          Sm.V128.relaxed_min(~64n, ~Wasm.Lane<64n>, ~(x => Wasm.f64.is_nan(x)),
            ~(x => y => Wasm.Lane.out{Wasm.f64.min(x, y)}), ~(w => Wasm.Lane.out{Fl.Float.Out.val{w}}), 2n, r, a, b)),
        bits))
    case _:
      (a, bits)

# relaxed_max (spec 4.3.6: frelaxed_max) of each lane, of R_fmax = r
def Wasm.v.relaxed_max(k: Nat, +r: Nat, +a: Word(128n), b: Word(128n), bits: List<&2, Bool>) -> Word(128n) & List<&2, Bool>:
  match k:
    case 32n:
      Wasm.v.joined(4n, 32n, Wasm.lanes.pick(22n, 8n, 4n,
        Sm.Lanes.zip3(~Nat, ~Word(32n), ~Wasm.Lane<32n>, ~Wasm.Lane<32n>, ~(q => x => l => Wasm.f32.relaxed(q, x, l)),
          4n, Sm.Lanes.fill(Nat, 4n, r), Sm.V128.to_lanes(4n, 32n, a),
          Sm.V128.relaxed_max(~32n, ~Wasm.Lane<32n>, ~(x => Wasm.f32.is_nan(x)),
            ~(x => y => Wasm.Lane.out{Wasm.f32.max(x, y)}), ~(w => Wasm.Lane.out{Fl.Float.Out.val{w}}), 4n, r, a, b)),
        bits))
    case 64n:
      Wasm.v.joined(2n, 64n, Wasm.lanes.pick(51n, 11n, 2n,
        Sm.Lanes.zip3(~Nat, ~Word(64n), ~Wasm.Lane<64n>, ~Wasm.Lane<64n>, ~(q => x => l => Wasm.f64.relaxed(q, x, l)),
          2n, Sm.Lanes.fill(Nat, 2n, r), Sm.V128.to_lanes(2n, 64n, a),
          Sm.V128.relaxed_max(~64n, ~Wasm.Lane<64n>, ~(x => Wasm.f64.is_nan(x)),
            ~(x => y => Wasm.Lane.out{Wasm.f64.max(x, y)}), ~(w => Wasm.Lane.out{Fl.Float.Out.val{w}}), 2n, r, a, b)),
        bits))
    case _:
      (a, bits)

def Wasm.mul_add.of(+m: Nat, +e: Nat, o: Fl.Float.Out<Fl.Float.width(m, e)>, +z: Word(Fl.Float.width(m, e))) -> Fl.Float.Out<Fl.Float.width(m, e)>:
  match o:
    case Fl.Float.Out.val{w}:
      Fl.Float.add(m, e, w, z)
    case Fl.Float.Out.nan{a}:
      Fl.Float.Out.nan{a || Fl.Float.Class.is_arithmetic(Nat.add(m, 1n), Fl.Float.classify(m, e, z))}

# fadd_N(fmul_N(x, y), z) (spec 4.3.6: frelaxed_madd at R = 0): a NaN
# product is canonical, or any arithmetic NaN, and the sum of a NaN is
# canonical when each NaN in it is (spec 4.3.3: nans)
def Wasm.mul_add(+m: Nat, +e: Nat, x: Word(Fl.Float.width(m, e)), y: Word(Fl.Float.width(m, e)), +z: Word(Fl.Float.width(m, e))) -> Fl.Float.Out<Fl.Float.width(m, e)>:
  Wasm.mul_add.of(m, e, Fl.Float.mul(m, e, x, y), z)

def Wasm.f32.mul_add(x: Word(32n), y: Word(32n), z: Word(32n)) -> Fl.Float.Out<32n>:
  match x:
    case WCon{b, r}:
      Wasm.mul_add(23n, 8n, WCon{b, r}, y, z)

def Wasm.f64.mul_add(x: Word(64n), y: Word(64n), z: Word(64n)) -> Fl.Float.Out<64n>:
  match x:
    case WCon{b, r}:
      Wasm.mul_add(52n, 11n, WCon{b, r}, y, z)

# relaxed_madd (spec 4.3.6: frelaxed_madd) of each lane, of R_fmadd = r
def Wasm.v.relaxed_madd(k: Nat, r: Bool, +a: Word(128n), b: Word(128n), c: Word(128n), bits: List<&2, Bool>) -> Word(128n) & List<&2, Bool>:
  match k:
    case 32n:
      Wasm.v.joined(4n, 32n, Wasm.lanes.out(22n, 8n, 4n,
        Sm.V128.relaxed_madd(~32n, ~Fl.Float.Out<32n>, ~(x => y => z => Wasm.f32.mul_add(x, y, z)),
          ~(x => y => z => Wasm.f32.fma(x, y, z)), 4n, r, a, b, c), bits))
    case 64n:
      Wasm.v.joined(2n, 64n, Wasm.lanes.out(51n, 11n, 2n,
        Sm.V128.relaxed_madd(~64n, ~Fl.Float.Out<64n>, ~(x => y => z => Wasm.f64.mul_add(x, y, z)),
          ~(x => y => z => Wasm.f64.fma(x, y, z)), 2n, r, a, b, c), bits))
    case _:
      (a, bits)

# relaxed_nmadd (spec 4.3.6: frelaxed_nmadd) of each lane, of R_fmadd = r
def Wasm.v.relaxed_nmadd(k: Nat, r: Bool, +a: Word(128n), b: Word(128n), c: Word(128n), bits: List<&2, Bool>) -> Word(128n) & List<&2, Bool>:
  match k:
    case 32n:
      Wasm.v.joined(4n, 32n, Wasm.lanes.out(22n, 8n, 4n,
        Sm.V128.relaxed_nmadd(~32n, ~Fl.Float.Out<32n>, ~(x => Wasm.f32.neg(x)),
          ~(x => y => z => Wasm.f32.mul_add(x, y, z)), ~(x => y => z => Wasm.f32.fma(x, y, z)), 4n, r, a, b, c),
        bits))
    case 64n:
      Wasm.v.joined(2n, 64n, Wasm.lanes.out(51n, 11n, 2n,
        Sm.V128.relaxed_nmadd(~64n, ~Fl.Float.Out<64n>, ~(x => Wasm.f64.neg(x)),
          ~(x => y => z => Wasm.f64.mul_add(x, y, z)), ~(x => y => z => Wasm.f64.fma(x, y, z)), 2n, r, a, b, c),
        bits))
    case _:
      (a, bits)

def Wasm.relaxed.some(r: Word(32n) & List<&2, Bool>) -> Maybe<&2, Word(32n)> & List<&2, Bool>:
  (w, bits) = r
  (Some{w}, bits)

# the choice of relaxed_trunc (V128.relaxed_trunc) for a lane: where R
# gives any value (any), the engine's next 32 bits; else trunc_sat's result
def Wasm.relaxed.choice(any: Bool, bits: List<&2, Bool>) -> Maybe<&2, Word(32n)> & List<&2, Bool>:
  match any:
    case True{}:
      Wasm.relaxed.some(Wasm.bits(32n, bits))
    case False{}:
      (None{}, bits)

# the choices of relaxed_trunc for the lanes ls of a float of m fraction
# bits and e exponent bits, to 32 bits, signed when s, of R_trunc_s (s) or
# R_trunc_u = r: R = 1 gives any value for each lane that trunc leaves
# undefined (spec 4.3.6: relaxed_trunc)
def Wasm.relaxed.choices(
  +m: Nat, +e: Nat, +r: Bool, +s: Bool, c: Nat, ls: Sm.Lanes(c, Word(Fl.Float.width(m, e))), bits: List<&2, Bool>
) -> Sm.Lanes(c, Maybe<&2, Word(32n)>) & List<&2, Bool>:
  match c:
    case 0n:
      (Sm.Lanes.nil{}, bits)
    case 1n+q:
      match ls:
        case Sm.Lanes.con{z, t}:
          Wasm.lanes.next(q, Maybe<&2, Word(32n)>,
            Wasm.relaxed.choice(r && Maybe.is_none(&2, Word(32n), Wasm.trunc.of(m, e, s, 32n, z)), bits),
            bs => Wasm.relaxed.choices(m, e, r, s, q, t, bs))

def Wasm.v.relaxed_trunc.f32(s: Bool, a: Word(128n), r: Sm.Lanes(4n, Maybe<&2, Word(32n)>) & List<&2, Bool>) -> Word(128n) & List<&2, Bool>:
  match s:
    case True{}:
      (rs, bits) = r
      (Sm.V128.from_lanes(4n, 32n, Sm.V128.relaxed_trunc(~32n, ~32n, ~(z => Wasm.f32.trunc_s(z)),
        ~(z => Wasm.f32.trunc_sat_s(z)), 4n, rs, a)), bits)
    case False{}:
      (rs, bits) = r
      (Sm.V128.from_lanes(4n, 32n, Sm.V128.relaxed_trunc(~32n, ~32n, ~(z => Wasm.f32.trunc_u(z)),
        ~(z => Wasm.f32.trunc_sat_u(z)), 4n, rs, a)), bits)

def Wasm.v.relaxed_trunc.f64(s: Bool, a: Word(128n), r: Sm.Lanes(2n, Maybe<&2, Word(32n)>) & List<&2, Bool>) -> Word(128n) & List<&2, Bool>:
  match s:
    case True{}:
      (rs, bits) = r
      (Sm.V128.from_lanes_zero(2n, 32n, Sm.V128.relaxed_trunc(~64n, ~32n, ~(z => Wasm.f64.trunc_s(z)),
        ~(z => Wasm.f64.trunc_sat_s(z)), 2n, rs, a)), bits)
    case False{}:
      (rs, bits) = r
      (Sm.V128.from_lanes_zero(2n, 32n, Sm.V128.relaxed_trunc(~64n, ~32n, ~(z => Wasm.f64.trunc_u(z)),
        ~(z => Wasm.f64.trunc_sat_u(z)), 2n, rs, a)), bits)

# relaxed_trunc (spec 4.3.6) of the lanes of k bits (f32x4, or f64x2 to the
# low lanes), signed when s, of R_trunc_s or R_trunc_u = r
def Wasm.v.relaxed_trunc(k: Nat, +s: Bool, +r: Bool, +a: Word(128n), bits: List<&2, Bool>) -> Word(128n) & List<&2, Bool>:
  match k:
    case 32n:
      Wasm.v.relaxed_trunc.f32(s, a, Wasm.relaxed.choices(23n, 8n, r, s, 4n, Sm.V128.to_lanes(4n, 32n, a), bits))
    case 64n:
      Wasm.v.relaxed_trunc.f64(s, a, Wasm.relaxed.choices(52n, 11n, r, s, 2n, Sm.V128.to_lanes(2n, 64n, a), bits))
    case _:
      (a, bits)

# extadd_pairwise (spec 4.3.5: vextunop) of lanes of k bits, signed when s
def Wasm.v.extadd(k: Nat, s: Bool, a: Word(128n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.extadd_pairwise(~8n, ~8n, ~(x => y => Word.add(16n, x, y)), 8n, s, a)
    case 16n:
      Sm.V128.extadd_pairwise(~16n, ~16n, ~(x => y => Word.add(32n, x, y)), 4n, s, a)
    case _:
      a

# extend (spec 4.3.5: vcvtop extend half sx) of the low or high half of
# lanes of k bits
def Wasm.v.extend(k: Nat, high: Bool, s: Bool, a: Word(128n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.extend(~8n, ~8n, 8n, high, s, a)
    case 16n:
      Sm.V128.extend(~16n, ~16n, 4n, high, s, a)
    case 32n:
      Sm.V128.extend(~32n, ~32n, 2n, high, s, a)
    case _:
      a

# extmul (spec 4.3.5: vextbinop) of the low or high half of lanes of k bits
def Wasm.v.extmul(k: Nat, high: Bool, s: Bool, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 8n:
      Sm.V128.extmul(~8n, ~8n, ~(x => y => Word.mul(16n, x, y)), 8n, high, s, a, b)
    case 16n:
      Sm.V128.extmul(~16n, ~16n, ~(x => y => Word.mul(32n, x, y)), 4n, high, s, a, b)
    case 32n:
      Sm.V128.extmul(~32n, ~32n, ~(x => y => Word.mul(64n, x, y)), 2n, high, s, a, b)
    case _:
      a

# narrow (spec 4.3.5: vnarrowop) of lanes of k bits to k / 2
def Wasm.v.narrow(k: Nat, s: Bool, a: Word(128n), b: Word(128n)) -> Word(128n):
  match k:
    case 16n:
      Sm.V128.narrow(~8n, ~8n, ~(s => w => In.Int.narrow(8n, 8n, s, w)), 8n, s, a, b)
    case 32n:
      Sm.V128.narrow(~16n, ~16n, ~(s => w => In.Int.narrow(16n, 16n, s, w)), 4n, s, a, b)
    case _:
      a

# convert (spec 4.3.5: vcvtop convert half? sx) of i32x4 to lanes of k
# bits: f32x4, or f64x2 of the low lanes
def Wasm.v.convert(k: Nat, s: Bool, a: Word(128n)) -> Word(128n):
  match k s:
    case 32n True{}:
      Sm.V128.ivunop(~32n, ~(w => Wasm.f32.convert_s(w)), 4n, a)
    case 32n False{}:
      Sm.V128.ivunop(~32n, ~(w => Wasm.f32.convert_u(w)), 4n, a)
    case 64n True{}:
      Sm.V128.from_lanes(2n, 64n, Sm.Lanes.map(~Word(32n), ~Word(64n), ~(w => Wasm.f64.convert_s(w)), 2n,
        Sm.V128.half(2n, 32n, False{}, a)))
    case 64n False{}:
      Sm.V128.from_lanes(2n, 64n, Sm.Lanes.map(~Word(32n), ~Word(64n), ~(w => Wasm.f64.convert_u(w)), 2n,
        Sm.V128.half(2n, 32n, False{}, a)))
    case _ _:
      a

# trunc_sat (spec 4.3.5: vcvtop trunc_sat sx zero?) of lanes of k bits to
# i32x4: f32x4, or f64x2 to the low lanes
def Wasm.v.trunc_sat(k: Nat, s: Bool, a: Word(128n)) -> Word(128n):
  match k s:
    case 32n True{}:
      Sm.V128.ivunop(~32n, ~(w => Wasm.f32.trunc_sat_s(w)), 4n, a)
    case 32n False{}:
      Sm.V128.ivunop(~32n, ~(w => Wasm.f32.trunc_sat_u(w)), 4n, a)
    case 64n True{}:
      Sm.V128.from_lanes_zero(2n, 32n, Sm.V128.map(~64n, ~Word(32n), ~(w => Wasm.f64.trunc_sat_s(w)), 2n, a))
    case 64n False{}:
      Sm.V128.from_lanes_zero(2n, 32n, Sm.V128.map(~64n, ~Word(32n), ~(w => Wasm.f64.trunc_sat_u(w)), 2n, a))
    case _ _:
      a

# demote zero (spec 4.3.5: vcvtop) of f64x2 to the low lanes of f32x4
def Wasm.v.demote(a: Word(128n), bits: List<&2, Bool>) -> Word(128n) & List<&2, Bool>:
  Wasm.v.joined_zero(2n, 32n, Wasm.lanes.out(22n, 8n, 2n,
    Sm.V128.map(~64n, ~Fl.Float.Out<32n>, ~(w => Wasm.f64.demote(w)), 2n, a), bits))

# promote low (spec 4.3.5: vcvtop) of the low lanes of f32x4 to f64x2
def Wasm.v.promote(a: Word(128n), bits: List<&2, Bool>) -> Word(128n) & List<&2, Bool>:
  Wasm.v.joined(2n, 64n, Wasm.lanes.out(51n, 11n, 2n,
    Sm.Lanes.map(~Word(32n), ~Fl.Float.Out<64n>, ~(w => Wasm.f32.promote(w)), 2n,
      Sm.V128.half(2n, 32n, False{}, a)), bits))

# i32x4.dot_i16x8_s (spec 4.3.5: vextbinop dot)
def Wasm.v.dot(a: Word(128n), b: Word(128n)) -> Word(128n):
  Sm.V128.dot(~16n, ~16n, ~(x => y => Word.mul(32n, x, y)), ~(x => y => Word.add(32n, x, y)), 4n, a, b)

# i16x8.relaxed_dot_i8x16_i7x16_s (spec 4.3.6), of R_idot = r
def Wasm.v.relaxed_dot(r: Bool, a: Word(128n), b: Word(128n)) -> Word(128n):
  Sm.V128.relaxed_dot(~8n, ~8n, ~(x => y => Word.mul(16n, x, y)), ~(x => y => Word.add(16n, x, y)),
    ~(x => y => In.Int.add_sat_s(16n, x, y)), 8n, r, a, b)

# i32x4.relaxed_dot_i8x16_i7x16_add_s (spec 4.3.6), of R_idot = r
def Wasm.v.relaxed_dot_add(r: Bool, a: Word(128n), b: Word(128n), c: Word(128n)) -> Word(128n):
  Sm.V128.relaxed_dot_add(~(x => y => Word.mul(16n, x, y)), ~(x => y => Word.add(16n, x, y)),
    ~(x => y => In.Int.add_sat_s(16n, x, y)), ~(x => y => Word.add(32n, x, y)), r, a, b, c)

def Wasm.i16.q15mulr(x: Word(16n), y: Word(16n)) -> Word(16n):
  match x:
    case WCon{b, r}:
      In.Int.q15mulr_sat_s(16n, WCon{b, r}, y)

# i16x8.q15mulr_sat_s (spec 4.3.5)
def Wasm.v.q15mulr(a: Word(128n), b: Word(128n)) -> Word(128n):
  Sm.V128.ivbinop(~16n, ~(x => y => Wasm.i16.q15mulr(x, y)), 8n, a, b)

# i16x8.relaxed_q15mulr_s (spec 4.3.6), of R_iq15mulr = r
def Wasm.v.relaxed_q15mulr(r: Bool, a: Word(128n), b: Word(128n)) -> Word(128n):
  Sm.V128.relaxed_q15mulr_s(~16n, ~(x => y => Wasm.i16.q15mulr(x, y)), 8n, r, a, b)

def Wasm.v.iunop(op: Sx.Wasm.Unop, k: Nat, a: Word(128n)) -> Word(128n):
  match op:
    case Sx.Wasm.Unop.abs{}:
      Wasm.v.iabs(k, a)
    case Sx.Wasm.Unop.neg{}:
      Wasm.v.ineg(k, a)
    case Sx.Wasm.Unop.popcnt{}:
      Wasm.v.popcnt(k, a)
    case _:
      a

def Wasm.v.funop(op: Sx.Wasm.Unop, k: Nat, a: Word(128n), bits: List<&2, Bool>) -> Word(128n) & List<&2, Bool>:
  match op:
    case Sx.Wasm.Unop.abs{}:
      (Wasm.v.fabs(k, a), bits)
    case Sx.Wasm.Unop.neg{}:
      (Wasm.v.fneg(k, a), bits)
    case Sx.Wasm.Unop.sqrt{}:
      Wasm.v.fsqrt(k, a, bits)
    case Sx.Wasm.Unop.ceil{}:
      Wasm.v.fceil(k, a, bits)
    case Sx.Wasm.Unop.floor{}:
      Wasm.v.ffloor(k, a, bits)
    case Sx.Wasm.Unop.trunc{}:
      Wasm.v.ftrunc(k, a, bits)
    case Sx.Wasm.Unop.nearest{}:
      Wasm.v.fnearest(k, a, bits)
    case _:
      (a, bits)

# vunop (spec 4.3.5) of the shape sh
def Wasm.v.unop(sh: Sx.Wasm.Shape, op: Sx.Wasm.Unop, a: Word(128n), bits: List<&2, Bool>) -> Word(128n) & List<&2, Bool>:
  match sh:
    case Sx.Wasm.Shape{Sx.Wasm.Lanetype.int{k}, _}:
      (Wasm.v.iunop(op, k, a), bits)
    case Sx.Wasm.Shape{Sx.Wasm.Lanetype.float{k}, _}:
      Wasm.v.funop(op, k, a, bits)

def Wasm.v.ibinop(op: Sx.Wasm.Binop, k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match op:
    case Sx.Wasm.Binop.add{}:
      Wasm.v.iadd(k, a, b)
    case Sx.Wasm.Binop.sub{}:
      Wasm.v.isub(k, a, b)
    case Sx.Wasm.Binop.mul{}:
      Wasm.v.imul(k, a, b)
    case _:
      a

def Wasm.v.fbinop(op: Sx.Wasm.Binop, k: Nat, a: Word(128n), b: Word(128n), bits: List<&2, Bool>) -> Word(128n) & List<&2, Bool>:
  match op:
    case Sx.Wasm.Binop.add{}:
      Wasm.v.fadd(k, a, b, bits)
    case Sx.Wasm.Binop.sub{}:
      Wasm.v.fsub(k, a, b, bits)
    case Sx.Wasm.Binop.mul{}:
      Wasm.v.fmul(k, a, b, bits)
    case Sx.Wasm.Binop.fdiv{}:
      Wasm.v.fdiv(k, a, b, bits)
    case Sx.Wasm.Binop.min{}:
      Wasm.v.fmin(k, a, b, bits)
    case Sx.Wasm.Binop.max{}:
      Wasm.v.fmax(k, a, b, bits)
    case _:
      (a, bits)

# vbinop (spec 4.3.5) of the shape sh
def Wasm.v.binop(sh: Sx.Wasm.Shape, op: Sx.Wasm.Binop, a: Word(128n), b: Word(128n), bits: List<&2, Bool>) -> Word(128n) & List<&2, Bool>:
  match sh:
    case Sx.Wasm.Shape{Sx.Wasm.Lanetype.int{k}, _}:
      (Wasm.v.ibinop(op, k, a, b), bits)
    case Sx.Wasm.Shape{Sx.Wasm.Lanetype.float{k}, _}:
      Wasm.v.fbinop(op, k, a, b, bits)

def Wasm.v.irelop(op: Sx.Wasm.Relop, +k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match op:
    case Sx.Wasm.Relop.eq{}:
      Wasm.v.ieq(k, a, b)
    case Sx.Wasm.Relop.ne{}:
      Wasm.v.ine(k, a, b)
    case Sx.Wasm.Relop.lt{s}:
      match s:
        case True{}:
          Wasm.v.ilt_s(k, a, b)
        case False{}:
          Wasm.v.ilt_u(k, a, b)
    case Sx.Wasm.Relop.gt{s}:
      match s:
        case True{}:
          Wasm.v.igt_s(k, a, b)
        case False{}:
          Wasm.v.igt_u(k, a, b)
    case Sx.Wasm.Relop.le{s}:
      match s:
        case True{}:
          Wasm.v.ile_s(k, a, b)
        case False{}:
          Wasm.v.ile_u(k, a, b)
    case Sx.Wasm.Relop.ge{s}:
      match s:
        case True{}:
          Wasm.v.ige_s(k, a, b)
        case False{}:
          Wasm.v.ige_u(k, a, b)
    case _:
      a

def Wasm.v.frelop(op: Sx.Wasm.Relop, k: Nat, a: Word(128n), b: Word(128n)) -> Word(128n):
  match op:
    case Sx.Wasm.Relop.eq{}:
      Wasm.v.feq(k, a, b)
    case Sx.Wasm.Relop.ne{}:
      Wasm.v.fne(k, a, b)
    case Sx.Wasm.Relop.flt{}:
      Wasm.v.flt(k, a, b)
    case Sx.Wasm.Relop.fgt{}:
      Wasm.v.fgt(k, a, b)
    case Sx.Wasm.Relop.fle{}:
      Wasm.v.fle(k, a, b)
    case Sx.Wasm.Relop.fge{}:
      Wasm.v.fge(k, a, b)
    case _:
      a

# vrelop (spec 4.3.5) of the shape sh
def Wasm.v.relop(sh: Sx.Wasm.Shape, op: Sx.Wasm.Relop, a: Word(128n), b: Word(128n)) -> Word(128n):
  match sh:
    case Sx.Wasm.Shape{Sx.Wasm.Lanetype.int{k}, _}:
      Wasm.v.irelop(op, k, a, b)
    case Sx.Wasm.Shape{Sx.Wasm.Lanetype.float{k}, _}:
      Wasm.v.frelop(op, k, a, b)

def Wasm.Relaxed.trunc(r: Wasm.Relaxed, s: Bool) -> Bool:
  match r:
    case Wasm.Relaxed{_, _, _, _, _, u, t, _, _}:
      Bool.pick(Bool, s, t, u)

def Wasm.Relaxed.fmadd(r: Wasm.Relaxed) -> Bool:
  match r:
    case Wasm.Relaxed{x, _, _, _, _, _, _, _, _}:
      x

def Wasm.Relaxed.fmin(r: Wasm.Relaxed) -> Nat:
  match r:
    case Wasm.Relaxed{_, x, _, _, _, _, _, _, _}:
      x

def Wasm.Relaxed.fmax(r: Wasm.Relaxed) -> Nat:
  match r:
    case Wasm.Relaxed{_, _, x, _, _, _, _, _, _}:
      x

def Wasm.Relaxed.idot(r: Wasm.Relaxed) -> Bool:
  match r:
    case Wasm.Relaxed{_, _, _, x, _, _, _, _, _}:
      x

def Wasm.Relaxed.iq15mulr(r: Wasm.Relaxed) -> Bool:
  match r:
    case Wasm.Relaxed{_, _, _, _, x, _, _, _, _}:
      x

def Wasm.Relaxed.swizzle(r: Wasm.Relaxed) -> Bool:
  match r:
    case Wasm.Relaxed{_, _, _, _, _, _, _, x, _}:
      x

def Wasm.Relaxed.laneselect(r: Wasm.Relaxed) -> Bool:
  match r:
    case Wasm.Relaxed{_, _, _, _, _, _, _, _, x}:
      x

# a vector instruction of one v128 operand and a v128 result (spec 4.4.2),
# and the engine's bits after the choices it made
def Wasm.v1(r: Wasm.Relaxed, op: Sx.Wasm.Vecop, +a: Word(128n), bits: List<&2, Bool>) -> Word(128n) & List<&2, Bool>:
  match op:
    case Sx.Wasm.Vecop.vvnot{}:
      (Word.not(128n, a), bits)
    case Sx.Wasm.Vecop.unop{sh, o}:
      Wasm.v.unop(sh, o, a, bits)
    case Sx.Wasm.Vecop.extadd_pairwise{from, _, s}:
      (Wasm.v.extadd(Sx.Wasm.Shape.bits(from), s, a), bits)
    case Sx.Wasm.Vecop.extend{from, _, high, s}:
      (Wasm.v.extend(Sx.Wasm.Shape.bits(from), high, s, a), bits)
    case Sx.Wasm.Vecop.convert{_, to, _, s}:
      (Wasm.v.convert(Sx.Wasm.Shape.bits(to), s, a), bits)
    case Sx.Wasm.Vecop.trunc_sat{from, _, _, s}:
      (Wasm.v.trunc_sat(Sx.Wasm.Shape.bits(from), s, a), bits)
    case Sx.Wasm.Vecop.relaxed_trunc{from, _, _, +s}:
      Wasm.v.relaxed_trunc(Sx.Wasm.Shape.bits(from), s, Wasm.Relaxed.trunc(r, s), a, bits)
    case Sx.Wasm.Vecop.demote_zero{}:
      Wasm.v.demote(a, bits)
    case Sx.Wasm.Vecop.promote_low{}:
      Wasm.v.promote(a, bits)
    case _:
      (a, bits)

# a vector instruction of two v128 operands and a v128 result (spec 4.4.2)
def Wasm.v2(r: Wasm.Relaxed, op: Sx.Wasm.Vecop, +a: Word(128n), +b: Word(128n), bits: List<&2, Bool>) -> Word(128n) & List<&2, Bool>:
  match op:
    case Sx.Wasm.Vecop.vvand{}:
      (Word.and(128n, a, b), bits)
    case Sx.Wasm.Vecop.vvandnot{}:
      (In.Int.andnot(128n, a, b), bits)
    case Sx.Wasm.Vecop.vvor{}:
      (Word.or(128n, a, b), bits)
    case Sx.Wasm.Vecop.vvxor{}:
      (Word.xor(128n, a, b), bits)
    case Sx.Wasm.Vecop.binop{sh, o}:
      Wasm.v.binop(sh, o, a, b, bits)
    case Sx.Wasm.Vecop.add_sat{sh, s}:
      (Wasm.v.add_sat(Sx.Wasm.Shape.bits(sh), s, a, b), bits)
    case Sx.Wasm.Vecop.sub_sat{sh, s}:
      (Wasm.v.sub_sat(Sx.Wasm.Shape.bits(sh), s, a, b), bits)
    case Sx.Wasm.Vecop.avgr_u{sh}:
      (Wasm.v.avgr_u(Sx.Wasm.Shape.bits(sh), a, b), bits)
    case Sx.Wasm.Vecop.q15mulr_sat_s{}:
      (Wasm.v.q15mulr(a, b), bits)
    case Sx.Wasm.Vecop.relaxed_q15mulr_s{}:
      (Wasm.v.relaxed_q15mulr(Wasm.Relaxed.iq15mulr(r), a, b), bits)
    case Sx.Wasm.Vecop.imin{sh, s}:
      (Wasm.v.min(Sx.Wasm.Shape.bits(sh), s, a, b), bits)
    case Sx.Wasm.Vecop.imax{sh, s}:
      (Wasm.v.max(Sx.Wasm.Shape.bits(sh), s, a, b), bits)
    case Sx.Wasm.Vecop.pmin{sh}:
      (Wasm.v.pmin(Sx.Wasm.Shape.bits(sh), a, b), bits)
    case Sx.Wasm.Vecop.pmax{sh}:
      (Wasm.v.pmax(Sx.Wasm.Shape.bits(sh), a, b), bits)
    case Sx.Wasm.Vecop.relaxed_min{sh}:
      Wasm.v.relaxed_min(Sx.Wasm.Shape.bits(sh), Wasm.Relaxed.fmin(r), a, b, bits)
    case Sx.Wasm.Vecop.relaxed_max{sh}:
      Wasm.v.relaxed_max(Sx.Wasm.Shape.bits(sh), Wasm.Relaxed.fmax(r), a, b, bits)
    case Sx.Wasm.Vecop.relop{sh, o}:
      (Wasm.v.relop(sh, o, a, b), bits)
    case Sx.Wasm.Vecop.swizzle{}:
      (Sm.V128.swizzle(a, b), bits)
    case Sx.Wasm.Vecop.relaxed_swizzle{}:
      (Sm.V128.relaxed_swizzle(Wasm.Relaxed.swizzle(r), a, b), bits)
    case Sx.Wasm.Vecop.shuffle{ls}:
      (Sm.V128.shuffle(ls, a, b), bits)
    case Sx.Wasm.Vecop.extmul{from, _, high, s}:
      (Wasm.v.extmul(Sx.Wasm.Shape.bits(from), high, s, a, b), bits)
    case Sx.Wasm.Vecop.dot_s{}:
      (Wasm.v.dot(a, b), bits)
    case Sx.Wasm.Vecop.relaxed_dot_s{}:
      (Wasm.v.relaxed_dot(Wasm.Relaxed.idot(r), a, b), bits)
    case Sx.Wasm.Vecop.narrow{from, _, s}:
      (Wasm.v.narrow(Sx.Wasm.Shape.bits(from), s, a, b), bits)
    case _:
      (a, bits)

# a vector instruction of three v128 operands and a v128 result (spec
# 4.4.2)
def Wasm.v3(r: Wasm.Relaxed, op: Sx.Wasm.Vecop, +a: Word(128n), b: Word(128n), c: Word(128n), bits: List<&2, Bool>) -> Word(128n) & List<&2, Bool>:
  match op:
    case Sx.Wasm.Vecop.vvbitselect{}:
      (In.Int.bitselect(128n, a, b, c), bits)
    case Sx.Wasm.Vecop.relaxed_laneselect{sh}:
      (Wasm.v.laneselect(Sx.Wasm.Shape.bits(sh), Wasm.Relaxed.laneselect(r), a, b, c), bits)
    case Sx.Wasm.Vecop.relaxed_madd{sh}:
      Wasm.v.relaxed_madd(Sx.Wasm.Shape.bits(sh), Wasm.Relaxed.fmadd(r), a, b, c, bits)
    case Sx.Wasm.Vecop.relaxed_nmadd{sh}:
      Wasm.v.relaxed_nmadd(Sx.Wasm.Shape.bits(sh), Wasm.Relaxed.fmadd(r), a, b, c, bits)
    case Sx.Wasm.Vecop.relaxed_dot_add_s{}:
      (Wasm.v.relaxed_dot_add(Wasm.Relaxed.idot(r), a, b, c), bits)
    case _:
      (a, bits)

# extract_lane (spec 4.4.2) i of the shape sh; a lane of 8 or 16 bits
# extended to an i32, signed when s
def Wasm.v.extract(sh: Sx.Wasm.Shape, s: Bool, i: Nat, a: Word(128n)) -> Maybe<&2, Sx.Wasm.Value>:
  match sh:
    case Sx.Wasm.Shape{Sx.Wasm.Lanetype.int{k}, _}:
      match k:
        case 8n:
          Some{Sx.Wasm.Value.i32{U32{Sm.V128.extract_lane_sx(16n, 8n, 24n, s, a, i)}}}
        case 16n:
          Some{Sx.Wasm.Value.i32{U32{Sm.V128.extract_lane_sx(8n, 16n, 16n, s, a, i)}}}
        case 32n:
          Some{Sx.Wasm.Value.i32{U32{Sm.V128.extract_lane(4n, 32n, a, i)}}}
        case 64n:
          Some{Sx.Wasm.Value.i64{Sm.V128.extract_lane(2n, 64n, a, i)}}
        case _:
          None{}
    case Sx.Wasm.Shape{Sx.Wasm.Lanetype.float{k}, _}:
      match k:
        case 32n:
          Some{Sx.Wasm.Value.f32{Sm.V128.extract_lane(4n, 32n, a, i)}}
        case 64n:
          Some{Sx.Wasm.Value.f64{Sm.V128.extract_lane(2n, 64n, a, i)}}
        case _:
          None{}

# a vector instruction of one v128 operand and a number result (spec 4.4.2)
def Wasm.v.test(op: Sx.Wasm.Vecop, a: Word(128n)) -> Maybe<&2, Sx.Wasm.Value>:
  match op:
    case Sx.Wasm.Vecop.vvany_true{}:
      Some{Wasm.bool(Sm.V128.any_true(128n, a))}
    case Sx.Wasm.Vecop.all_true{sh}:
      Some{Wasm.bool(Wasm.v.all_true(Sx.Wasm.Shape.bits(sh), a))}
    case Sx.Wasm.Vecop.bitmask{sh}:
      Some{Sx.Wasm.Value.i32{U32{Wasm.v.bitmask(Sx.Wasm.Shape.bits(sh), a)}}}
    case Sx.Wasm.Vecop.extract_lane{sh, s, i}:
      Wasm.v.extract(sh, s, i, a)
    case _:
      None{}

# shl or shr (spec 4.4.2: vshiftop) of a v128 by the count n
def Wasm.v.shift(op: Sx.Wasm.Vecop, a: Word(128n), n: Word(32n)) -> Word(128n):
  match op:
    case Sx.Wasm.Vecop.shl{sh}:
      Wasm.v.shl(Sx.Wasm.Shape.bits(sh), a, n)
    case Sx.Wasm.Vecop.shr{sh, s}:
      Wasm.v.shr(Sx.Wasm.Shape.bits(sh), s, a, n)
    case _:
      a

def Wasm.v.splat.int(k: Nat, x: Sx.Wasm.Value) -> Maybe<&2, Sx.Wasm.Value>:
  match k x:
    case 8n Sx.Wasm.Value.i32{U32{w}}:
      Some{Sx.Wasm.Value.v128{Sm.V128.splat(16n, 8n, 32n, w)}}
    case 16n Sx.Wasm.Value.i32{U32{w}}:
      Some{Sx.Wasm.Value.v128{Sm.V128.splat(8n, 16n, 32n, w)}}
    case 32n Sx.Wasm.Value.i32{U32{w}}:
      Some{Sx.Wasm.Value.v128{Sm.V128.splat(4n, 32n, 32n, w)}}
    case 64n Sx.Wasm.Value.i64{w}:
      Some{Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}}
    case _ _:
      None{}

def Wasm.v.splat.float(x: Sx.Wasm.Value) -> Maybe<&2, Sx.Wasm.Value>:
  match x:
    case Sx.Wasm.Value.f32{w}:
      Some{Sx.Wasm.Value.v128{Sm.V128.splat(4n, 32n, 32n, w)}}
    case Sx.Wasm.Value.f64{w}:
      Some{Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}}
    case _:
      None{}

# splat (spec 4.4.2) of the value x to each lane of its shape
def Wasm.v.splat(op: Sx.Wasm.Vecop, x: Sx.Wasm.Value) -> Maybe<&2, Sx.Wasm.Value>:
  match op:
    case Sx.Wasm.Vecop.splat{Sx.Wasm.Shape{Sx.Wasm.Lanetype.int{k}, _}}:
      Wasm.v.splat.int(k, x)
    case Sx.Wasm.Vecop.splat{Sx.Wasm.Shape{Sx.Wasm.Lanetype.float{_}, _}}:
      Wasm.v.splat.float(x)
    case _:
      None{}

def Wasm.v.replace.int(k: Nat, i: Nat, a: Word(128n), x: Sx.Wasm.Value) -> Maybe<&2, Sx.Wasm.Value>:
  match k x:
    case 8n Sx.Wasm.Value.i32{U32{w}}:
      Some{Sx.Wasm.Value.v128{Sm.V128.replace_lane(16n, 8n, 32n, a, i, w)}}
    case 16n Sx.Wasm.Value.i32{U32{w}}:
      Some{Sx.Wasm.Value.v128{Sm.V128.replace_lane(8n, 16n, 32n, a, i, w)}}
    case 32n Sx.Wasm.Value.i32{U32{w}}:
      Some{Sx.Wasm.Value.v128{Sm.V128.replace_lane(4n, 32n, 32n, a, i, w)}}
    case 64n Sx.Wasm.Value.i64{w}:
      Some{Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, a, i, w)}}
    case _ _:
      None{}

def Wasm.v.replace.float(i: Nat, a: Word(128n), x: Sx.Wasm.Value) -> Maybe<&2, Sx.Wasm.Value>:
  match x:
    case Sx.Wasm.Value.f32{w}:
      Some{Sx.Wasm.Value.v128{Sm.V128.replace_lane(4n, 32n, 32n, a, i, w)}}
    case Sx.Wasm.Value.f64{w}:
      Some{Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, a, i, w)}}
    case _:
      None{}

# replace_lane (spec 4.4.2) i of a with the value x
def Wasm.v.replace(op: Sx.Wasm.Vecop, a: Word(128n), x: Sx.Wasm.Value) -> Maybe<&2, Sx.Wasm.Value>:
  match op:
    case Sx.Wasm.Vecop.replace_lane{Sx.Wasm.Shape{Sx.Wasm.Lanetype.int{k}, _}, i}:
      Wasm.v.replace.int(k, i, a, x)
    case Sx.Wasm.Vecop.replace_lane{Sx.Wasm.Shape{Sx.Wasm.Lanetype.float{_}, _}, i}:
      Wasm.v.replace.float(i, a, x)
    case _:
      None{}

# the operands of a vector instruction: 1, 2 or 3 v128s to a v128; 4, a
# v128 to a number; 5, a v128 and a shift count; 6, a number (splat); 7, a
# v128 and a number (replace_lane)
def Wasm.v.kind(op: Sx.Wasm.Vecop) -> Nat:
  match op:
    case Sx.Wasm.Vecop.vvnot{}:
      1n
    case Sx.Wasm.Vecop.unop{_, _}:
      1n
    case Sx.Wasm.Vecop.extadd_pairwise{_, _, _}:
      1n
    case Sx.Wasm.Vecop.extend{_, _, _, _}:
      1n
    case Sx.Wasm.Vecop.convert{_, _, _, _}:
      1n
    case Sx.Wasm.Vecop.trunc_sat{_, _, _, _}:
      1n
    case Sx.Wasm.Vecop.relaxed_trunc{_, _, _, _}:
      1n
    case Sx.Wasm.Vecop.demote_zero{}:
      1n
    case Sx.Wasm.Vecop.promote_low{}:
      1n
    case Sx.Wasm.Vecop.vvbitselect{}:
      3n
    case Sx.Wasm.Vecop.relaxed_laneselect{_}:
      3n
    case Sx.Wasm.Vecop.relaxed_madd{_}:
      3n
    case Sx.Wasm.Vecop.relaxed_nmadd{_}:
      3n
    case Sx.Wasm.Vecop.relaxed_dot_add_s{}:
      3n
    case Sx.Wasm.Vecop.vvany_true{}:
      4n
    case Sx.Wasm.Vecop.all_true{_}:
      4n
    case Sx.Wasm.Vecop.bitmask{_}:
      4n
    case Sx.Wasm.Vecop.extract_lane{_, _, _}:
      4n
    case Sx.Wasm.Vecop.shl{_}:
      5n
    case Sx.Wasm.Vecop.shr{_, _}:
      5n
    case Sx.Wasm.Vecop.splat{_}:
      6n
    case Sx.Wasm.Vecop.replace_lane{_, _}:
      7n
    case _:
      2n

# The store
# ---------

# an exception instance (spec 4.2): its tag, by index, and its values
type Wasm.Exn is Data:
  Wasm.Exn{tag: U32, fields: List<&2, Sx.Wasm.Value>}

# the references of a table: a tree over the 64 bits of an index, its
# highest bit first; all stands for a subtree whose references are all v
type Wasm.Refs is Data:
  Wasm.Refs.all{v: Sx.Wasm.Value}
  Wasm.Refs.node{lo: Wasm.Refs, hi: Wasm.Refs}

# a table instance (spec 4.2): whether its indices have 64 bits (else 32),
# its size and its maximum, and its references; those past its size are
# never read
type Wasm.Tab is Data:
  Wasm.Tab{is64: Bool, size: Word(64n), max: Maybe<&2, Word(64n)>, refs: Wasm.Refs}

# the store (spec 4.2) of an instance, whose addresses are its module's
# indices, as a module has no imports: its tables, memories, globals' values,
# element segments' references and data segments' bytes (a dropped one has
# none), and exception instances; and the engine's answers to grows
# (memory.grow and table.grow) and its bits (Choices), in order
type Wasm.Store is Data:
  Wasm.Store{
    tables: List<&2, Wasm.Tab>,
    mems: List<&2, Mm.Wasm.Mem>,
    globals: List<&2, Sx.Wasm.Value>,
    elems: List<&2, List<&2, Sx.Wasm.Value>>,
    datas: List<&2, List<&2, Word(8n)>>,
    exns: List<&2, Wasm.Exn>,
    grows: List<&2, Bool>,
    bits: List<&2, Bool>}

def Wasm.Store.bits(s: Wasm.Store) -> List<&2, Bool>:
  match s:
    case Wasm.Store{_, _, _, _, _, _, _, bits}:
      bits

def Wasm.Store.with_bits(s: Wasm.Store, bits: List<&2, Bool>) -> Wasm.Store:
  match s:
    case Wasm.Store{ts, ms, gs, es, ds, xs, ws, _}:
      Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}

def Wasm.Store.tables(s: Wasm.Store) -> List<&2, Wasm.Tab>:
  match s:
    case Wasm.Store{ts, _, _, _, _, _, _, _}:
      ts

def Wasm.Store.with_tables(s: Wasm.Store, ts: List<&2, Wasm.Tab>) -> Wasm.Store:
  match s:
    case Wasm.Store{_, ms, gs, es, ds, xs, ws, bits}:
      Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}

def Wasm.Store.mems(s: Wasm.Store) -> List<&2, Mm.Wasm.Mem>:
  match s:
    case Wasm.Store{_, ms, _, _, _, _, _, _}:
      ms

def Wasm.Store.with_mems(s: Wasm.Store, ms: List<&2, Mm.Wasm.Mem>) -> Wasm.Store:
  match s:
    case Wasm.Store{ts, _, gs, es, ds, xs, ws, bits}:
      Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}

def Wasm.Store.globals(s: Wasm.Store) -> List<&2, Sx.Wasm.Value>:
  match s:
    case Wasm.Store{_, _, gs, _, _, _, _, _}:
      gs

def Wasm.Store.with_globals(s: Wasm.Store, gs: List<&2, Sx.Wasm.Value>) -> Wasm.Store:
  match s:
    case Wasm.Store{ts, ms, _, es, ds, xs, ws, bits}:
      Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}

def Wasm.Store.elems(s: Wasm.Store) -> List<&2, List<&2, Sx.Wasm.Value>>:
  match s:
    case Wasm.Store{_, _, _, es, _, _, _, _}:
      es

def Wasm.Store.with_elems(s: Wasm.Store, es: List<&2, List<&2, Sx.Wasm.Value>>) -> Wasm.Store:
  match s:
    case Wasm.Store{ts, ms, gs, _, ds, xs, ws, bits}:
      Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}

def Wasm.Store.datas(s: Wasm.Store) -> List<&2, List<&2, Word(8n)>>:
  match s:
    case Wasm.Store{_, _, _, _, ds, _, _, _}:
      ds

def Wasm.Store.with_datas(s: Wasm.Store, ds: List<&2, List<&2, Word(8n)>>) -> Wasm.Store:
  match s:
    case Wasm.Store{ts, ms, gs, es, _, xs, ws, bits}:
      Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}

def Wasm.Store.exns(s: Wasm.Store) -> List<&2, Wasm.Exn>:
  match s:
    case Wasm.Store{_, _, _, _, _, xs, _, _}:
      xs

def Wasm.Store.with_exns(s: Wasm.Store, xs: List<&2, Wasm.Exn>) -> Wasm.Store:
  match s:
    case Wasm.Store{ts, ms, gs, es, ds, _, ws, bits}:
      Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}

def Wasm.Store.grows(s: Wasm.Store) -> List<&2, Bool>:
  match s:
    case Wasm.Store{_, _, _, _, _, _, ws, _}:
      ws

def Wasm.Store.with_grows(s: Wasm.Store, ws: List<&2, Bool>) -> Wasm.Store:
  match s:
    case Wasm.Store{ts, ms, gs, es, ds, xs, _, bits}:
      Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}

# the engine's answer to a grow within the limits: past its answers, it
# grants it
def Wasm.grants(gs: List<&2, Bool>) -> Bool:
  match gs:
    case Nil{}:
      True{}
    case Con{g, _}:
      g

# a grow within the limits (in) takes the engine's next answer, the store's
# first; past the limits, it fails and takes none
def Wasm.Store.grow(in: Bool, +s: Wasm.Store) -> Bool & Wasm.Store:
  match in:
    case True{}:
      (Wasm.grants(Wasm.Store.grows(s)), Wasm.Store.with_grows(s, List.drop(&2, Bool, Wasm.Store.grows(s), 1n)))
    case False{}:
      (False{}, s)

# i + n is at most size, as integers (spec 4.4.6, 4.4.7: the bounds of a
# table or a memory access)
def Wasm.fits64(size: Word(64n), i: Word(64n), n: Word(64n)) -> Bool:
  Cmp.is_le(Word.cmp(80n, Word.add(80n, Mm.Wasm.Mem.wide(i), Mm.Wasm.Mem.wide(n)), Mm.Wasm.Mem.wide(size)))

# 1, in 64 bits
def Wasm.one() -> Word(64n):
  Word.inc(64n, Word.zero(64n))

# Tables
# ------

def Wasm.Refs.get.go(n: Nat, w: Word(n), t: Wasm.Refs) -> Sx.Wasm.Value:
  match n:
    case 0n:
      match t:
        case Wasm.Refs.all{v}:
          v
        case Wasm.Refs.node{_, _}:
          Sx.Wasm.Value.null{Sx.Wasm.Heaptype.func{}}
    case 1n+p:
      match w t:
        case _ Wasm.Refs.all{v}:
          v
        case WCon{False{}, rest} Wasm.Refs.node{lo, _}:
          Wasm.Refs.get.go(p, rest, lo)
        case WCon{True{}, rest} Wasm.Refs.node{_, hi}:
          Wasm.Refs.get.go(p, rest, hi)

# the reference of index i
def Wasm.Refs.get(t: Wasm.Refs, i: Word(64n)) -> Sx.Wasm.Value:
  Wasm.Refs.get.go(64n, In.Int.rev(64n, i), t)

def Wasm.Refs.lo(t: Wasm.Refs) -> Wasm.Refs:
  match t:
    case Wasm.Refs.all{v}:
      Wasm.Refs.all{v}
    case Wasm.Refs.node{lo, _}:
      lo

def Wasm.Refs.hi(t: Wasm.Refs) -> Wasm.Refs:
  match t:
    case Wasm.Refs.all{v}:
      Wasm.Refs.all{v}
    case Wasm.Refs.node{_, hi}:
      hi

def Wasm.Refs.splice.go(n: Nat, w: Word(n), +a: Wasm.Refs, +b: Wasm.Refs) -> Wasm.Refs:
  match n:
    case 0n:
      b
    case 1n+p:
      match w:
        case WCon{False{}, rest}:
          Wasm.Refs.node{Wasm.Refs.splice.go(p, rest, Wasm.Refs.lo(a), Wasm.Refs.lo(b)), Wasm.Refs.hi(b)}
        case WCon{True{}, rest}:
          Wasm.Refs.node{Wasm.Refs.lo(a), Wasm.Refs.splice.go(p, rest, Wasm.Refs.hi(a), Wasm.Refs.hi(b))}

# the references of a below index i, and those of b from i on
def Wasm.Refs.splice(a: Wasm.Refs, b: Wasm.Refs, i: Word(64n)) -> Wasm.Refs:
  Wasm.Refs.splice.go(64n, In.Int.rev(64n, i), a, b)

# the references with v at index i
def Wasm.Refs.set(+t: Wasm.Refs, +i: Word(64n), v: Sx.Wasm.Value) -> Wasm.Refs:
  Wasm.Refs.splice(t, Wasm.Refs.splice(Wasm.Refs.all{v}, t, Word.inc(64n, i)), i)

# the references with v at the n indices from i, i + n at most 2^64 - 1
def Wasm.Refs.fill(+t: Wasm.Refs, +i: Word(64n), v: Sx.Wasm.Value, n: Word(64n)) -> Wasm.Refs:
  Wasm.Refs.splice(t, Wasm.Refs.splice(Wasm.Refs.all{v}, t, Word.add(64n, i, n)), i)

# the references with the values xs from i on
def Wasm.Refs.write(xs: List<&2, Sx.Wasm.Value>, +i: Word(64n), t: Wasm.Refs) -> Wasm.Refs:
  match xs:
    case Nil{}:
      t
    case Con{x, rest}:
      Wasm.Refs.write(rest, Word.inc(64n, i), Wasm.Refs.set(t, i, x))

# a copy under way: the indices of the next reference to write and to read,
# the references written so far, and those read
type Wasm.Copy is Data:
  Wasm.Copy{d: Word(64n), s: Word(64n), dst: Wasm.Refs, src: Wasm.Refs}

def Wasm.Copy.step(c: Wasm.Copy) -> Maybe<&2, Wasm.Copy>:
  match c:
    case Wasm.Copy{+d, +s, dst, +src}:
      Some{Wasm.Copy{Word.inc(64n, d), Word.inc(64n, s), Wasm.Refs.set(dst, d, Wasm.Refs.get(src, s)), src}}

def Wasm.Copy.done(c: Maybe<&2, Wasm.Copy>, t: Wasm.Refs) -> Wasm.Refs:
  match c:
    case None{}:
      t
    case Some{Wasm.Copy{_, _, dst, _}}:
      dst

# the references dst with the n references of src from s on, written from d
# on, as if through a buffer between them
def Wasm.Refs.copy(+dst: Wasm.Refs, d: Word(64n), src: Wasm.Refs, s: Word(64n), +n: Word(64n)) -> Wasm.Refs:
  Wasm.Copy.done(Sd.Word.times(~Wasm.Copy, ~Wasm.Copy.step, 64n, n, Some{Wasm.Copy{d, s, dst, src}}), dst)

# the items of xs after the first i; none when it has fewer
def Wasm.drop(-A: Data, xs: List<&2, A>, +i: U32) -> Maybe<&2, List<&2, A>>:
  match xs:
    case Nil{}:
      Bool.pick(Maybe<&2, List<&2, A>>, U32.is_zero(i), Some{Nil{}}, None{})
    case Con{x, +rest}:
      Wasm.at.if(List<&2, A>, U32.is_zero(i), Con{x, rest}, u => Wasm.drop(A, rest, U32.sub(i, 1)))

def Wasm.take.con(-A: Data, x: A, r: Maybe<&2, List<&2, A>>) -> Maybe<&2, List<&2, A>>:
  match r:
    case None{}:
      None{}
    case Some{xs}:
      Some{Con{x, xs}}

def Wasm.take.if(-A: Data, zero: Bool, more: Unit -> Maybe<&2, List<&2, A>>) -> Maybe<&2, List<&2, A>>:
  match zero:
    case True{}:
      Some{Nil{}}
    case False{}:
      more(Unit{})

# the first n items of xs; none when it has fewer
def Wasm.take(-A: Data, xs: List<&2, A>, +n: U32) -> Maybe<&2, List<&2, A>>:
  match xs:
    case Nil{}:
      Bool.pick(Maybe<&2, List<&2, A>>, U32.is_zero(n), Some{Nil{}}, None{})
    case Con{x, rest}:
      Wasm.take.if(A, U32.is_zero(n), u => Wasm.take.con(A, x, Wasm.take(A, rest, U32.sub(n, 1))))

# the n items of xs from j on (spec 4.4.6: table.init, of an element
# segment); none when they are past its end
def Wasm.segment(-A: Data, xs: List<&2, A>, j: U32, +n: U32) -> Maybe<&2, List<&2, A>>:
  Maybe.bind(&2, List<&2, A>, List<&2, A>, Wasm.drop(A, xs, j), ys => Wasm.take(A, ys, n))

# Instructions
# ------------
#
# The instructions that act on the stack and the store alone (spec 4.4):
# numbers, vectors, references, values, variables, tables and memories.

# what such an instruction gives: the stack and the store after it, or a
# trap, with the store
type Wasm.Plain is Data:
  Wasm.Plain.ok{stack: List<&2, Sx.Wasm.Value>, s: Wasm.Store}
  Wasm.Plain.trap{s: Wasm.Store}

# the value of g on the stack, the store with the engine's bits after it; or
# a trap
def Wasm.pushed(g: Wasm.Got, stack: List<&2, Sx.Wasm.Value>, s: Wasm.Store) -> Wasm.Plain:
  match g:
    case Wasm.Got{None{}, bits}:
      Wasm.Plain.trap{Wasm.Store.with_bits(s, bits)}
    case Wasm.Got{Some{v}, bits}:
      Wasm.Plain.ok{Con{v, stack}, Wasm.Store.with_bits(s, bits)}

# the value r on the stack; none is a trap
def Wasm.push(r: Maybe<&2, Sx.Wasm.Value>, stack: List<&2, Sx.Wasm.Value>, s: Wasm.Store) -> Wasm.Plain:
  match r:
    case None{}:
      Wasm.Plain.trap{s}
    case Some{v}:
      Wasm.Plain.ok{Con{v, stack}, s}

# the vector of r on the stack, the store with the engine's bits after it
def Wasm.vpushed(r: Word(128n) & List<&2, Bool>, stack: List<&2, Sx.Wasm.Value>, s: Wasm.Store) -> Wasm.Plain:
  (w, bits) = r
  Wasm.Plain.ok{Con{Sx.Wasm.Value.v128{w}, stack}, Wasm.Store.with_bits(s, bits)}

# unop (spec 4.4.1)
def Wasm.exec.unop(op: Sx.Wasm.Unop, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  match stack:
    case Con{a, rest}:
      Wasm.pushed(Wasm.unop(op, a, Wasm.Store.bits(s)), rest, s)
    case Nil{}:
      Wasm.Plain.trap{s}

# binop (spec 4.4.1)
def Wasm.exec.binop(op: Sx.Wasm.Binop, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  match stack:
    case Con{b, Con{a, rest}}:
      Wasm.pushed(Wasm.binop(op, a, b, Wasm.Store.bits(s)), rest, s)
    case _:
      Wasm.Plain.trap{s}

# eqz (spec 4.4.1)
def Wasm.exec.eqz(stack: List<&2, Sx.Wasm.Value>, s: Wasm.Store) -> Wasm.Plain:
  match stack:
    case Con{a, rest}:
      Wasm.push(Wasm.eqz(a), rest, s)
    case Nil{}:
      Wasm.Plain.trap{s}

# relop (spec 4.4.1)
def Wasm.exec.relop(op: Sx.Wasm.Relop, stack: List<&2, Sx.Wasm.Value>, s: Wasm.Store) -> Wasm.Plain:
  match stack:
    case Con{b, Con{a, rest}}:
      Wasm.push(Wasm.relop(op, a, b), rest, s)
    case _:
      Wasm.Plain.trap{s}

# cvtop (spec 4.4.1) to the type t
def Wasm.exec.cvtop(t: Sx.Wasm.Numtype, op: Sx.Wasm.Cvtop, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  match stack:
    case Con{a, rest}:
      Wasm.pushed(Wasm.cvtop(t, op, a, Wasm.Store.bits(s)), rest, s)
    case Nil{}:
      Wasm.Plain.trap{s}

def Wasm.exec.vec.of(k: Nat, r: Wasm.Relaxed, op: Sx.Wasm.Vecop, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  match k stack:
    case 1n Con{Sx.Wasm.Value.v128{a}, rest}:
      Wasm.vpushed(Wasm.v1(r, op, a, Wasm.Store.bits(s)), rest, s)
    case 2n Con{Sx.Wasm.Value.v128{b}, Con{Sx.Wasm.Value.v128{a}, rest}}:
      Wasm.vpushed(Wasm.v2(r, op, a, b, Wasm.Store.bits(s)), rest, s)
    case 3n Con{Sx.Wasm.Value.v128{c}, Con{Sx.Wasm.Value.v128{b}, Con{Sx.Wasm.Value.v128{a}, rest}}}:
      Wasm.vpushed(Wasm.v3(r, op, a, b, c, Wasm.Store.bits(s)), rest, s)
    case 4n Con{Sx.Wasm.Value.v128{a}, rest}:
      Wasm.push(Wasm.v.test(op, a), rest, s)
    case 5n Con{Sx.Wasm.Value.i32{U32{n}}, Con{Sx.Wasm.Value.v128{a}, rest}}:
      Wasm.Plain.ok{Con{Sx.Wasm.Value.v128{Wasm.v.shift(op, a, n)}, rest}, s}
    case 6n Con{x, rest}:
      Wasm.push(Wasm.v.splat(op, x), rest, s)
    case 7n Con{x, Con{Sx.Wasm.Value.v128{a}, rest}}:
      Wasm.push(Wasm.v.replace(op, a, x), rest, s)
    case _ _:
      Wasm.Plain.trap{s}

# a vector instruction (spec 4.4.2), of the relaxed parameters r
def Wasm.exec.vec(r: Wasm.Relaxed, +op: Sx.Wasm.Vecop, stack: List<&2, Sx.Wasm.Value>, s: Wasm.Store) -> Wasm.Plain:
  Wasm.exec.vec.of(Wasm.v.kind(op), r, op, stack, s)

# the instruction's end when its bounds hold (ok), else a trap
def Wasm.plain.if(ok: Bool, s: Wasm.Store, more: Wasm.Store -> Wasm.Plain) -> Wasm.Plain:
  match ok:
    case True{}:
      more(s)
    case False{}:
      Wasm.Plain.trap{s}

# ref.is_null (spec 4.4.3)
def Wasm.exec.is_null(stack: List<&2, Sx.Wasm.Value>, s: Wasm.Store) -> Wasm.Plain:
  match stack:
    case Con{v, rest}:
      Wasm.Plain.ok{Con{Wasm.bool(Wasm.is_null(v)), rest}, s}
    case Nil{}:
      Wasm.Plain.trap{s}

# ref.as_non_null (spec 4.4.3): a trap on null
def Wasm.exec.as_non_null(stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  match stack:
    case Con{+v, rest}:
      Bool.pick(Wasm.Plain, Wasm.is_null(v), Wasm.Plain.trap{s}, Wasm.Plain.ok{Con{v, rest}, s})
    case Nil{}:
      Wasm.Plain.trap{s}

# drop (spec 4.4.4)
def Wasm.exec.drop(stack: List<&2, Sx.Wasm.Value>, s: Wasm.Store) -> Wasm.Plain:
  match stack:
    case Con{_, rest}:
      Wasm.Plain.ok{rest, s}
    case Nil{}:
      Wasm.Plain.trap{s}

# select (spec 4.4.4): the first value unless the i32 is 0
def Wasm.exec.select(stack: List<&2, Sx.Wasm.Value>, s: Wasm.Store) -> Wasm.Plain:
  match stack:
    case Con{Sx.Wasm.Value.i32{c}, Con{b, Con{a, rest}}}:
      Wasm.Plain.ok{Con{Bool.pick(Sx.Wasm.Value, U32.is_zero(c), b, a), rest}, s}
    case _:
      Wasm.Plain.trap{s}

# global.get (spec 4.4.5)
def Wasm.exec.global_get(i: U32, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  Wasm.push(Wasm.at(Sx.Wasm.Value, Wasm.Store.globals(s), i), stack, s)

# global.set (spec 4.4.5)
def Wasm.exec.global_set(i: U32, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  match stack:
    case Con{v, rest}:
      Wasm.Plain.ok{rest, Wasm.Store.with_globals(s, Wasm.put(Sx.Wasm.Value, Wasm.Store.globals(s), i, v))}
    case Nil{}:
      Wasm.Plain.trap{s}

def Wasm.exec.table_get.of(t: Maybe<&2, Wasm.Tab>, +i: Word(64n), stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  match t:
    case Some{Wasm.Tab{_, size, _, refs}}:
      Bool.pick(Wasm.Plain, Wasm.fits64(size, i, Wasm.one()), Wasm.Plain.ok{Con{Wasm.Refs.get(refs, i), stack}, s}, Wasm.Plain.trap{s})
    case None{}:
      Wasm.Plain.trap{s}

# table.get (spec 4.4.6): a trap past the table's size
def Wasm.exec.table_get(x: U32, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  match stack:
    case Con{i, rest}:
      Wasm.exec.table_get.of(Wasm.at(Wasm.Tab, Wasm.Store.tables(s), x), Wasm.addr(i), rest, s)
    case Nil{}:
      Wasm.Plain.trap{s}

# the store with the table t at index x
def Wasm.Store.with_table(+s: Wasm.Store, x: U32, t: Wasm.Tab) -> Wasm.Store:
  Wasm.Store.with_tables(s, Wasm.put(Wasm.Tab, Wasm.Store.tables(s), x, t))

def Wasm.exec.table_set.of(
  t: Maybe<&2, Wasm.Tab>, x: U32, +i: Word(64n), v: Sx.Wasm.Value, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store
) -> Wasm.Plain:
  match t:
    case Some{Wasm.Tab{is64, +size, max, refs}}:
      Bool.pick(Wasm.Plain, Wasm.fits64(size, i, Wasm.one()),
        Wasm.Plain.ok{stack, Wasm.Store.with_table(s, x, Wasm.Tab{is64, size, max, Wasm.Refs.set(refs, i, v)})},
        Wasm.Plain.trap{s})
    case None{}:
      Wasm.Plain.trap{s}

# table.set (spec 4.4.6): a trap past the table's size
def Wasm.exec.table_set(+x: U32, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  match stack:
    case Con{v, Con{i, rest}}:
      Wasm.exec.table_set.of(Wasm.at(Wasm.Tab, Wasm.Store.tables(s), x), x, Wasm.addr(i), v, rest, s)
    case _:
      Wasm.Plain.trap{s}

def Wasm.exec.table_size.of(t: Maybe<&2, Wasm.Tab>, stack: List<&2, Sx.Wasm.Value>, s: Wasm.Store) -> Wasm.Plain:
  match t:
    case Some{Wasm.Tab{is64, size, _, _}}:
      Wasm.Plain.ok{Con{Wasm.of_addr(is64, size), stack}, s}
    case None{}:
      Wasm.Plain.trap{s}

# table.size (spec 4.4.6)
def Wasm.exec.table_size(x: U32, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  Wasm.exec.table_size.of(Wasm.at(Wasm.Tab, Wasm.Store.tables(s), x), stack, s)

# the most entries that a table has: 2^32 - 1 for 32-bit indices, 2^64 - 1
# for 64-bit ones (spec 4.5.3: growtable)
def Wasm.Tab.limit(is64: Bool) -> Word(80n):
  match is64:
    case True{}:
      Mm.Wasm.Mem.wide(Word.not(64n, Word.zero(64n)))
    case False{}:
      Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, Word.not(32n, Word.zero(32n))))

def Wasm.exec.table_grow.done(
  r: Bool & Wasm.Store, x: U32, +is64: Bool, +size: Word(64n), max: Maybe<&2, Word(64n)>, +refs: Wasm.Refs, n: Word(64n),
  v: Sx.Wasm.Value, stack: List<&2, Sx.Wasm.Value>
) -> Wasm.Plain:
  (ok, +s) = r
  match ok:
    case True{}:
      Wasm.Plain.ok{Con{Wasm.of_addr(is64, size), stack},
        Wasm.Store.with_table(s, x, Wasm.Tab{is64, Word.add(64n, size, n), max, Wasm.Refs.splice(refs, Wasm.Refs.all{v}, size)})}
    case False{}:
      Wasm.Plain.ok{Con{Wasm.of_addr(is64, Word.not(64n, Word.zero(64n))), stack}, s}

def Wasm.exec.table_grow.of(
  t: Maybe<&2, Wasm.Tab>, x: U32, +n: Word(64n), v: Sx.Wasm.Value, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store
) -> Wasm.Plain:
  match t:
    case Some{Wasm.Tab{+is64, +size, +max, refs}}:
      +new = Word.add(80n, Mm.Wasm.Mem.wide(size), Mm.Wasm.Mem.wide(n))
      Wasm.exec.table_grow.done(
        Wasm.Store.grow(Mm.Wasm.Mem.grow.max(new, max) && Cmp.is_le(Word.cmp(80n, new, Wasm.Tab.limit(is64))), s),
        x, is64, size, max, refs, n, v, stack)
    case None{}:
      Wasm.Plain.trap{s}

# table.grow (spec 4.4.6, 4.5.3: growtable): by n entries of the value, giving
# the old size, when the new size is within the maximum and the limit and the
# engine grants it; else -1, with no change. The spec lets an engine refuse
# any grow
def Wasm.exec.table_grow(+x: U32, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  match stack:
    case Con{n, Con{v, rest}}:
      Wasm.exec.table_grow.of(Wasm.at(Wasm.Tab, Wasm.Store.tables(s), x), x, Wasm.addr(n), v, rest, s)
    case _:
      Wasm.Plain.trap{s}

def Wasm.exec.table_fill.of(
  t: Maybe<&2, Wasm.Tab>, x: U32, +i: Word(64n), v: Sx.Wasm.Value, +n: Word(64n), stack: List<&2, Sx.Wasm.Value>,
  +s: Wasm.Store
) -> Wasm.Plain:
  match t:
    case Some{Wasm.Tab{is64, +size, max, refs}}:
      Bool.pick(Wasm.Plain, Wasm.fits64(size, i, n),
        Wasm.Plain.ok{stack, Wasm.Store.with_table(s, x, Wasm.Tab{is64, size, max, Wasm.Refs.fill(refs, i, v, n)})},
        Wasm.Plain.trap{s})
    case None{}:
      Wasm.Plain.trap{s}

# table.fill (spec 4.4.6): n entries of the value from i; a trap when they
# pass the table's size
def Wasm.exec.table_fill(+x: U32, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  match stack:
    case Con{n, Con{v, Con{i, rest}}}:
      Wasm.exec.table_fill.of(Wasm.at(Wasm.Tab, Wasm.Store.tables(s), x), x, Wasm.addr(i), v, Wasm.addr(n), rest, s)
    case _:
      Wasm.Plain.trap{s}

def Wasm.exec.table_copy.of(
  t: Maybe<&2, Wasm.Tab>, u: Maybe<&2, Wasm.Tab>, x: U32, +d: Word(64n), +i: Word(64n), +n: Word(64n),
  stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store
) -> Wasm.Plain:
  match t u:
    case Some{Wasm.Tab{is64, +size, max, refs}} Some{Wasm.Tab{_, +usize, _, urefs}}:
      Wasm.plain.if(Wasm.fits64(size, d, n) && Wasm.fits64(usize, i, n), s, s2 =>
        Wasm.Plain.ok{stack, Wasm.Store.with_table(s2, x, Wasm.Tab{is64, size, max, Wasm.Refs.copy(refs, d, urefs, i, n)})})
    case _ _:
      Wasm.Plain.trap{s}

# table.copy (spec 4.4.6): n entries of table y from i, to table x from d, as
# if through a buffer; a trap when they pass either table's size
def Wasm.exec.table_copy(+x: U32, y: U32, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  match stack:
    case Con{n, Con{i, Con{d, rest}}}:
      Wasm.exec.table_copy.of(Wasm.at(Wasm.Tab, Wasm.Store.tables(s), x), Wasm.at(Wasm.Tab, Wasm.Store.tables(s), y), x,
        Wasm.addr(d), Wasm.addr(i), Wasm.addr(n), rest, s)
    case _:
      Wasm.Plain.trap{s}

def Wasm.exec.table_init.of(
  t: Maybe<&2, Wasm.Tab>, xs: Maybe<&2, List<&2, Sx.Wasm.Value>>, x: U32, +i: Word(64n), n: Word(64n),
  stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store
) -> Wasm.Plain:
  match t xs:
    case Some{Wasm.Tab{is64, +size, max, refs}} Some{ys}:
      Bool.pick(Wasm.Plain, Wasm.fits64(size, i, n),
        Wasm.Plain.ok{stack, Wasm.Store.with_table(s, x, Wasm.Tab{is64, size, max, Wasm.Refs.write(ys, i, refs)})},
        Wasm.Plain.trap{s})
    case _ _:
      Wasm.Plain.trap{s}

# table.init (spec 4.4.6): n references of the element segment e from j, to
# table x from i; a trap when they pass the segment's end or the table's
# size
def Wasm.exec.table_init(+x: U32, e: U32, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  match stack:
    case Con{Sx.Wasm.Value.i32{+n}, Con{Sx.Wasm.Value.i32{j}, Con{i, rest}}}:
      Wasm.exec.table_init.of(Wasm.at(Wasm.Tab, Wasm.Store.tables(s), x),
        Wasm.segment(Sx.Wasm.Value,
          Maybe.default(&2, List<&2, Sx.Wasm.Value>, Wasm.at(List<&2, Sx.Wasm.Value>, Wasm.Store.elems(s), e), Nil{}), j, n),
        x, Wasm.addr(i), Wasm.addr(Sx.Wasm.Value.i32{n}), rest, s)
    case _:
      Wasm.Plain.trap{s}

# elem.drop (spec 4.4.6): the segment has no references after it
def Wasm.exec.elem_drop(e: U32, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  Wasm.Plain.ok{stack, Wasm.Store.with_elems(s, Wasm.put(List<&2, Sx.Wasm.Value>, Wasm.Store.elems(s), e, Nil{}))}

# 32-bit memories
# ---------------
#
# On a memory of 32-bit addresses, i32.load, i32.load8_u, i32.store,
# i32.store8 and memory.grow run the model before this one's functions
# (Wasm/i32/impl.bend), on U32 addresses, which the Lean interpreter computes fast; the
# bytes are memory.bend's, of the same shape.

# the memory of index x
def Wasm.Store.mem(s: Wasm.Store, x: U32) -> Maybe<&2, Mm.Wasm.Mem>:
  Wasm.at(Mm.Wasm.Mem, Wasm.Store.mems(s), x)

# the store with the memory m at index x
def Wasm.Store.with_mem(+s: Wasm.Store, x: U32, m: Mm.Wasm.Mem) -> Wasm.Store:
  Wasm.Store.with_mems(s, Wasm.put(Mm.Wasm.Mem, Wasm.Store.mems(s), x, m))

# a value read, and the bytes that it was read from
type Wasm.Peek<-A: Data> is Data:
  Wasm.Peek{v: A, m: Mm.Wasm.Bytes}

def Wasm.Bytes.peek.lo(r: Wasm.Peek<Word(8n)>, hi: Mm.Wasm.Bytes) -> Wasm.Peek<Word(8n)>:
  match r:
    case Wasm.Peek{b, lo}:
      Wasm.Peek{b, Mm.Wasm.Bytes.node{lo, hi}}

def Wasm.Bytes.peek.hi(lo: Mm.Wasm.Bytes, r: Wasm.Peek<Word(8n)>) -> Wasm.Peek<Word(8n)>:
  match r:
    case Wasm.Peek{b, hi}:
      Wasm.Peek{b, Mm.Wasm.Bytes.node{lo, hi}}

# the byte at the address of the n bits w, and the bytes again
def Wasm.Bytes.peek(n: Nat, w: Word(n), m: Mm.Wasm.Bytes) -> Wasm.Peek<Word(8n)>:
  match n:
    case 0n:
      match m:
        case Mm.Wasm.Bytes.byte{+b}:
          Wasm.Peek{b, Mm.Wasm.Bytes.byte{b}}
        case Mm.Wasm.Bytes.zero{}:
          Wasm.Peek{Word.zero(8n), Mm.Wasm.Bytes.zero{}}
        case Mm.Wasm.Bytes.node{lo, hi}:
          Wasm.Peek{Word.zero(8n), Mm.Wasm.Bytes.node{lo, hi}}
    case 1n+p:
      match w:
        case WCon{bit, t}:
          match bit:
            case False{}:
              match m:
                case Mm.Wasm.Bytes.node{lo, hi}:
                  Wasm.Bytes.peek.lo(Wasm.Bytes.peek(p, t, lo), hi)
                case Mm.Wasm.Bytes.zero{}:
                  Wasm.Peek{Word.zero(8n), Mm.Wasm.Bytes.zero{}}
                case Mm.Wasm.Bytes.byte{b}:
                  Wasm.Peek{Word.zero(8n), Mm.Wasm.Bytes.byte{b}}
            case True{}:
              match m:
                case Mm.Wasm.Bytes.node{lo, hi}:
                  Wasm.Bytes.peek.hi(lo, Wasm.Bytes.peek(p, t, hi))
                case Mm.Wasm.Bytes.zero{}:
                  Wasm.Peek{Word.zero(8n), Mm.Wasm.Bytes.zero{}}
                case Mm.Wasm.Bytes.byte{b}:
                  Wasm.Peek{Word.zero(8n), Mm.Wasm.Bytes.byte{b}}

# the bytes with b at the address of the n bits w
def Wasm.Bytes.set(n: Nat, w: Word(n), m: Mm.Wasm.Bytes, b: Word(8n)) -> Mm.Wasm.Bytes:
  match n:
    case 0n:
      Mm.Wasm.Bytes.byte{b}
    case 1n+p:
      match w:
        case WCon{bit, t}:
          match bit:
            case False{}:
              match m:
                case Mm.Wasm.Bytes.node{lo, hi}:
                  Mm.Wasm.Bytes.node{Wasm.Bytes.set(p, t, lo, b), hi}
                case _:
                  Mm.Wasm.Bytes.node{Wasm.Bytes.set(p, t, Mm.Wasm.Bytes.zero{}, b), Mm.Wasm.Bytes.zero{}}
            case True{}:
              match m:
                case Mm.Wasm.Bytes.node{lo, hi}:
                  Mm.Wasm.Bytes.node{lo, Wasm.Bytes.set(p, t, hi, b)}
                case _:
                  Mm.Wasm.Bytes.node{Mm.Wasm.Bytes.zero{}, Wasm.Bytes.set(p, t, Mm.Wasm.Bytes.zero{}, b)}

def Wasm.read8(m: Mm.Wasm.Bytes, a: U32) -> Wasm.Peek<Word(8n)>:
  match a:
    case U32{w}:
      Wasm.Bytes.peek(32n, w, m)

# a byte read, as its value: load8_u extends it with 0 bits
def Wasm.peek.value(r: Wasm.Peek<Word(8n)>) -> Wasm.Peek<U32>:
  match r:
    case Wasm.Peek{b, m}:
      Wasm.Peek{Sd.Byte.to_u32(b), m}

def Wasm.write8(m: Mm.Wasm.Bytes, a: U32, b: Word(8n)) -> Mm.Wasm.Bytes:
  match a:
    case U32{w}:
      Wasm.Bytes.set(32n, w, m, b)

def Wasm.read32.b3(v: U32, r: Wasm.Peek<Word(8n)>) -> Wasm.Peek<U32>:
  match r:
    case Wasm.Peek{b, m}:
      Wasm.Peek{U32.or(v, U32.shln(Sd.Byte.to_u32(b), 24n)), m}

def Wasm.read32.b2(v: U32, r: Wasm.Peek<Word(8n)>, +a: U32) -> Wasm.Peek<U32>:
  match r:
    case Wasm.Peek{b, m}:
      Wasm.read32.b3(U32.or(v, U32.shln(Sd.Byte.to_u32(b), 16n)), Wasm.read8(m, U32.add(a, 3)))

def Wasm.read32.b1(v: U32, r: Wasm.Peek<Word(8n)>, +a: U32) -> Wasm.Peek<U32>:
  match r:
    case Wasm.Peek{b, m}:
      Wasm.read32.b2(U32.or(v, U32.shln(Sd.Byte.to_u32(b), 8n)), Wasm.read8(m, U32.add(a, 2)), a)

def Wasm.read32.b0(r: Wasm.Peek<Word(8n)>, +a: U32) -> Wasm.Peek<U32>:
  match r:
    case Wasm.Peek{b, m}:
      Wasm.read32.b1(Sd.Byte.to_u32(b), Wasm.read8(m, U32.add(a, 1)), a)

# the 4 bytes from a, lowest first (little-endian), and the bytes
def Wasm.read32(m: Mm.Wasm.Bytes, +a: U32) -> Wasm.Peek<U32>:
  Wasm.read32.b0(Wasm.read8(m, a), a)

def Wasm.write32(m: Mm.Wasm.Bytes, +a: U32, +v: U32) -> Mm.Wasm.Bytes:
  Wasm.write8(
    Wasm.write8(
      Wasm.write8(Wasm.write8(m, a, Sd.Byte.from_u32(v)), U32.add(a, 1), Sd.Byte.from_u32(U32.shrn(v, 8n))),
      U32.add(a, 2), Sd.Byte.from_u32(U32.shrn(v, 16n))),
    U32.add(a, 3), Sd.Byte.from_u32(U32.shrn(v, 24n)))

def Wasm.read.bytes.of(r: Wasm.Peek<Word(8n)>, more: Mm.Wasm.Bytes -> List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match r:
    case Wasm.Peek{b, m}:
      Con{b, more(m)}

# the n bytes from a
def Wasm.read.bytes(n: Nat, m: Mm.Wasm.Bytes, +a: U32) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Wasm.read.bytes.of(Wasm.read8(m, a), m2 => Wasm.read.bytes(p, m2, U32.inc(a)))

# the bytes xs, written from a on
def Wasm.write.bytes(xs: List<&2, Word(8n)>, +a: U32, m: Mm.Wasm.Bytes) -> Mm.Wasm.Bytes:
  match xs:
    case Nil{}:
      m
    case Con{x, rest}:
      Wasm.write.bytes(rest, U32.inc(a), Wasm.write8(m, a, x))

# len bytes from start fit in p pages of 2^16 bytes: start + len, as an
# integer (spec 4.4.7), is at most p * 2^16. A sum that wraps is 2^32 only when
# it wraps to 0, and 2^32 bytes fit in 65536 pages
def Wasm.fits.end(wrap: Bool, +p: U32, +end: U32) -> Bool:
  match wrap:
    case True{}:
      U32.is_zero(end) && U32.is_le(65536, p)
    case False{}:
      U32.is_zero(end) || U32.is_lt(U32.shrn(U32.sub(end, 1), 16n), p)

def Wasm.fits(+p: U32, +start: U32, +len: U32) -> Bool:
  +end = U32.add(start, len)
  Wasm.fits.end(U32.is_lt(end, start), p, end)

# an access of w bytes at a + o is inside the memory of p pages (spec
# 4.4.7); the sum a + o does not wrap
def Wasm.inside(+p: U32, +a: U32, +o: U32, w: U32) -> Bool:
  +ea = U32.add(a, o)
  Bool.not(U32.is_lt(ea, a)) && Wasm.fits(p, ea, w)

# a U32 of the low 32 bits of a Word(64n): the size in pages of a 32-bit
# memory, at most 2^16, or an offset of its accesses, below 2^32
def Wasm.u32(w: Word(64n)) -> U32:
  U32{Sd.Word.low(32n, 32n, w)}

# the U32 n, in 64 bits
def Wasm.w64(n: U32) -> Word(64n):
  match n:
    case U32{w}:
      Sd.Word.pad(32n, 32n, w)

def Wasm.load.of(wide: Bool, m: Mm.Wasm.Bytes, a: U32) -> Wasm.Peek<U32>:
  match wide:
    case True{}:
      Wasm.read32(m, a)
    case False{}:
      Wasm.peek.value(Wasm.read8(m, a))

def Wasm.load32.peeked(
  r: Wasm.Peek<U32>, x: U32, pages: Word(64n), max: Maybe<&2, Word(64n)>, stack: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Plain:
  match r:
    case Wasm.Peek{v, bytes}:
      Wasm.Plain.ok{Con{Sx.Wasm.Value.i32{v}, stack}, Wasm.Store.with_mem(s, x, Mm.Wasm.Mem{False{}, pages, max, bytes})}

def Wasm.load32.loaded(
  ok: Bool, wide: Bool, ea: U32, x: U32, pages: Word(64n), max: Maybe<&2, Word(64n)>, bytes: Mm.Wasm.Bytes,
  stack: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Plain:
  match ok:
    case True{}:
      Wasm.load32.peeked(Wasm.load.of(wide, bytes, ea), x, pages, max, stack, s)
    case False{}:
      Wasm.Plain.trap{s}

# i32.load or i32.load8_u (spec 4.4.7) of a 32-bit memory: the w bytes at
# the address a plus the offset o, or a trap when they are outside the memory
def Wasm.load32(
  +w: U32, x: U32, +pages: Word(64n), max: Maybe<&2, Word(64n)>, bytes: Mm.Wasm.Bytes, +a: U32, +o: U32,
  stack: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Plain:
  Wasm.load32.loaded(Wasm.inside(Wasm.u32(pages), a, o, w), U32.is_eq(w, 4), U32.add(a, o), x, pages, max, bytes, stack, s)

def Wasm.store.of(wide: Bool, m: Mm.Wasm.Bytes, a: U32, v: U32) -> Mm.Wasm.Bytes:
  match wide:
    case True{}:
      Wasm.write32(m, a, v)
    case False{}:
      Wasm.write8(m, a, Sd.Byte.from_u32(v))

def Wasm.store32.stored(
  ok: Bool, wide: Bool, ea: U32, v: U32, x: U32, pages: Word(64n), max: Maybe<&2, Word(64n)>, bytes: Mm.Wasm.Bytes,
  stack: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Plain:
  match ok:
    case True{}:
      Wasm.Plain.ok{stack, Wasm.Store.with_mem(s, x, Mm.Wasm.Mem{False{}, pages, max, Wasm.store.of(wide, bytes, ea, v)})}
    case False{}:
      Wasm.Plain.trap{s}

# i32.store or i32.store8 (spec 4.4.7) of a 32-bit memory: the value's w low
# bytes at the address a plus the offset o, or a trap when they are outside
# the memory
def Wasm.store32(
  +w: U32, x: U32, +pages: Word(64n), max: Maybe<&2, Word(64n)>, bytes: Mm.Wasm.Bytes, +a: U32, +o: U32, v: U32,
  stack: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Plain:
  Wasm.store32.stored(Wasm.inside(Wasm.u32(pages), a, o, w), U32.is_eq(w, 4), U32.add(a, o), v, x, pages, max, bytes, stack, s)

def Wasm.min.if(le: Bool, a: U32, b: U32) -> U32:
  match le:
    case True{}:
      a
    case False{}:
      b

def Wasm.min(+a: U32, +b: U32) -> U32:
  Wasm.min.if(U32.is_le(a, b), a, b)

# the most pages of a 32-bit memory of the maximum max, on an engine of the
# page limit lim: at most 2^16 (spec 4.5.3: growmem)
def Wasm.limit32(+lim: Word(64n), max: Maybe<&2, Word(64n)>) -> U32:
  match max:
    case None{}:
      Bool.pick(U32, Cmp.is_le(Word.cmp(64n, lim, Wasm.w64(65536))), Wasm.u32(lim), 65536)
    case Some{+m}:
      Wasm.min(Bool.pick(U32, Cmp.is_le(Word.cmp(64n, lim, Wasm.w64(65536))), Wasm.u32(lim), 65536),
        Bool.pick(U32, Cmp.is_le(Word.cmp(64n, m, Wasm.w64(65536))), Wasm.u32(m), 65536))

def Wasm.grow32.done(
  r: Bool & Wasm.Store, x: U32, p: U32, n: U32, max: Maybe<&2, Word(64n)>, bytes: Mm.Wasm.Bytes, stack: List<&2, Sx.Wasm.Value>
) -> Wasm.Plain:
  (ok, s) = r
  match ok:
    case True{}:
      Wasm.Plain.ok{Con{Sx.Wasm.Value.i32{p}, stack}, Wasm.Store.with_mem(s, x, Mm.Wasm.Mem{False{}, Wasm.w64(n), max, bytes})}
    case False{}:
      Wasm.Plain.ok{Con{Sx.Wasm.Value.i32{4294967295}, stack}, Wasm.Store.with_mem(s, x, Mm.Wasm.Mem{False{}, Wasm.w64(p), max, bytes})}

# memory.grow (spec 4.4.7) of a 32-bit memory of p pages: by d pages, giving
# the old size, when the new size is within the limit (Wasm.limit32) and the
# engine grants it; else -1, with no change. The spec lets an engine refuse
# any grow
def Wasm.grow32(x: U32, +p: U32, +lim: U32, max: Maybe<&2, Word(64n)>, bytes: Mm.Wasm.Bytes, +d: U32, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  +n = U32.add(p, d)
  Wasm.grow32.done(Wasm.Store.grow(U32.is_ge(n, p) && U32.is_le(n, lim), s), x, p, n, max, bytes, stack)

# Memories
# --------

# the value f of the bits read, on the stack; none, out of bounds, is a trap
def Wasm.loaded(-n: Nat, r: Maybe<&2, Word(n)>, f: Word(n) -> Sx.Wasm.Value, stack: List<&2, Sx.Wasm.Value>, s: Wasm.Store) -> Wasm.Plain:
  match r:
    case None{}:
      Wasm.Plain.trap{s}
    case Some{w}:
      Wasm.Plain.ok{Con{f(w), stack}, s}

def Wasm.load.int(
  t: Sx.Wasm.Numtype, k: Nat, sx: Bool, +m: Mm.Wasm.Mem, +a: Word(64n), +o: Word(64n), stack: List<&2, Sx.Wasm.Value>,
  s: Wasm.Store
) -> Wasm.Plain:
  match t k:
    case Sx.Wasm.Numtype.i32{} 8n:
      Wasm.loaded(8n, Mm.Wasm.Mem.load(1n, m, a, o), w => Sx.Wasm.Value.i32{U32{Sd.Word.extend(8n, 24n, sx, w)}}, stack, s)
    case Sx.Wasm.Numtype.i32{} 16n:
      Wasm.loaded(16n, Mm.Wasm.Mem.load(2n, m, a, o), w => Sx.Wasm.Value.i32{U32{Sd.Word.extend(16n, 16n, sx, w)}}, stack, s)
    case Sx.Wasm.Numtype.i64{} 8n:
      Wasm.loaded(8n, Mm.Wasm.Mem.load(1n, m, a, o), w => Sx.Wasm.Value.i64{Sd.Word.extend(8n, 56n, sx, w)}, stack, s)
    case Sx.Wasm.Numtype.i64{} 16n:
      Wasm.loaded(16n, Mm.Wasm.Mem.load(2n, m, a, o), w => Sx.Wasm.Value.i64{Sd.Word.extend(16n, 48n, sx, w)}, stack, s)
    case Sx.Wasm.Numtype.i64{} 32n:
      Wasm.loaded(32n, Mm.Wasm.Mem.load(4n, m, a, o), w => Sx.Wasm.Value.i64{Sd.Word.extend(32n, 32n, sx, w)}, stack, s)
    case _ _:
      Wasm.Plain.trap{s}

def Wasm.load.at(
  mem: Maybe<&2, Mm.Wasm.Mem>, t: Sx.Wasm.Numtype, pack: Maybe<&2, Sx.Wasm.Pack>, +a: Word(64n), +o: Word(64n),
  stack: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Plain:
  match mem:
    case None{}:
      Wasm.Plain.trap{s}
    case Some{+m}:
      match t pack:
        case Sx.Wasm.Numtype.i32{} None{}:
          Wasm.loaded(32n, Mm.Wasm.Mem.load(4n, m, a, o), w => Sx.Wasm.Value.i32{U32{w}}, stack, s)
        case Sx.Wasm.Numtype.i64{} None{}:
          Wasm.loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.i64{w}, stack, s)
        case Sx.Wasm.Numtype.f32{} None{}:
          Wasm.loaded(32n, Mm.Wasm.Mem.load(4n, m, a, o), w => Sx.Wasm.Value.f32{w}, stack, s)
        case Sx.Wasm.Numtype.f64{} None{}:
          Wasm.loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.f64{w}, stack, s)
        case t Some{Sx.Wasm.Pack{k, sx}}:
          Wasm.load.int(t, k, sx, m, a, o, stack, s)

# the kind of a load that Wasm.load32 runs on a 32-bit memory: i32.load, of
# 4 bytes, or i32.load8_u, of 1; 0 for another
def Wasm.load.kind(t: Sx.Wasm.Numtype, pack: Maybe<&2, Sx.Wasm.Pack>) -> Nat:
  match t pack:
    case Sx.Wasm.Numtype.i32{} None{}:
      4n
    case Sx.Wasm.Numtype.i32{} Some{Sx.Wasm.Pack{k, sx}}:
      match k sx:
        case 8n False{}:
          1n
        case _ _:
          0n
    case _ _:
      0n

def Wasm.load.old(+w: U32, m: Mm.Wasm.Mem, x: U32, a: U32, o: Word(64n), stack: List<&2, Sx.Wasm.Value>, s: Wasm.Store) -> Wasm.Plain:
  match m:
    case Mm.Wasm.Mem{_, pages, max, bytes}:
      Wasm.load32(w, x, pages, max, bytes, a, Wasm.u32(o), stack, s)

def Wasm.load.by(
  k: Nat, a: Sx.Wasm.Value, +m: Mm.Wasm.Mem, x: U32, t: Sx.Wasm.Numtype, pack: Maybe<&2, Sx.Wasm.Pack>, +o: Word(64n),
  stack: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Plain:
  match k a:
    case 4n Sx.Wasm.Value.i32{av}:
      Wasm.load.old(4, m, x, av, o, stack, s)
    case 1n Sx.Wasm.Value.i32{av}:
      Wasm.load.old(1, m, x, av, o, stack, s)
    case _ a2:
      Wasm.load.at(Some{m}, t, pack, Wasm.addr(a2), o, stack, s)

def Wasm.load.mem(
  mem: Maybe<&2, Mm.Wasm.Mem>, x: U32, +t: Sx.Wasm.Numtype, +pack: Maybe<&2, Sx.Wasm.Pack>, a: Sx.Wasm.Value, o: Word(64n),
  stack: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Plain:
  match mem:
    case None{}:
      Wasm.Plain.trap{s}
    case Some{Mm.Wasm.Mem{+is64, pages, max, bytes}}:
      Wasm.load.by(Bool.pick(Nat, is64, 0n, Wasm.load.kind(t, pack)), a, Mm.Wasm.Mem{is64, pages, max, bytes}, x, t, pack, o,
        stack, s)

# load (spec 4.4.7): the bytes at the address plus the offset, the first
# lowest; a trap when they are outside the memory. A pack reads fewer bytes,
# and extends them, signed or not. On a 32-bit memory, i32.load and
# i32.load8_u run Wasm.load32
def Wasm.exec.load(t: Sx.Wasm.Numtype, pack: Maybe<&2, Sx.Wasm.Pack>, ma: Sx.Wasm.Memarg, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  match ma stack:
    case Sx.Wasm.Memarg{+x, _, o} Con{a, rest}:
      Wasm.load.mem(Wasm.Store.mem(s, x), x, t, pack, a, o, rest, s)
    case _ _:
      Wasm.Plain.trap{s}

# the store with the memory r at index x; none, out of bounds, is a trap
def Wasm.stored(r: Maybe<&2, Mm.Wasm.Mem>, x: U32, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  match r:
    case None{}:
      Wasm.Plain.trap{s}
    case Some{m}:
      Wasm.Plain.ok{stack, Wasm.Store.with_mem(s, x, m)}

def Wasm.store.at(
  bits: Maybe<&2, Nat>, v: Sx.Wasm.Value, mem: Maybe<&2, Mm.Wasm.Mem>, x: U32, +a: Word(64n), +o: Word(64n),
  stack: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Plain:
  match bits v mem:
    case None{} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      Wasm.stored(Mm.Wasm.Mem.store(4n, m, a, o, w), x, stack, s)
    case None{} Sx.Wasm.Value.i64{w} Some{m}:
      Wasm.stored(Mm.Wasm.Mem.store(8n, m, a, o, w), x, stack, s)
    case None{} Sx.Wasm.Value.f32{w} Some{m}:
      Wasm.stored(Mm.Wasm.Mem.store(4n, m, a, o, w), x, stack, s)
    case None{} Sx.Wasm.Value.f64{w} Some{m}:
      Wasm.stored(Mm.Wasm.Mem.store(8n, m, a, o, w), x, stack, s)
    case Some{8n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      Wasm.stored(Mm.Wasm.Mem.store(1n, m, a, o, Sd.Word.low(8n, 24n, w)), x, stack, s)
    case Some{16n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      Wasm.stored(Mm.Wasm.Mem.store(2n, m, a, o, Sd.Word.low(16n, 16n, w)), x, stack, s)
    case Some{8n} Sx.Wasm.Value.i64{w} Some{m}:
      Wasm.stored(Mm.Wasm.Mem.store(1n, m, a, o, Sd.Word.low(8n, 56n, w)), x, stack, s)
    case Some{16n} Sx.Wasm.Value.i64{w} Some{m}:
      Wasm.stored(Mm.Wasm.Mem.store(2n, m, a, o, Sd.Word.low(16n, 48n, w)), x, stack, s)
    case Some{32n} Sx.Wasm.Value.i64{w} Some{m}:
      Wasm.stored(Mm.Wasm.Mem.store(4n, m, a, o, Sd.Word.low(32n, 32n, w)), x, stack, s)
    case _ _ _:
      Wasm.Plain.trap{s}

# the kind of a store that Wasm.store32 runs on a 32-bit memory: i32.store,
# of 4 bytes, or i32.store8, of 1; 0 for another
def Wasm.store.kind.of(n: Nat, v: Sx.Wasm.Value) -> Nat:
  match v:
    case Sx.Wasm.Value.i32{_}:
      n
    case _:
      0n

def Wasm.store.kind(bits: Maybe<&2, Nat>, v: Sx.Wasm.Value) -> Nat:
  match bits:
    case None{}:
      Wasm.store.kind.of(4n, v)
    case Some{k}:
      match k:
        case 8n:
          Wasm.store.kind.of(1n, v)
        case _:
          0n

def Wasm.store.old(
  +w: U32, m: Mm.Wasm.Mem, x: U32, a: U32, o: Word(64n), v: U32, stack: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Plain:
  match m:
    case Mm.Wasm.Mem{_, pages, max, bytes}:
      Wasm.store32(w, x, pages, max, bytes, a, Wasm.u32(o), v, stack, s)

def Wasm.store.by(
  k: Nat, v: Sx.Wasm.Value, a: Sx.Wasm.Value, +m: Mm.Wasm.Mem, x: U32, bits: Maybe<&2, Nat>, +o: Word(64n),
  stack: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Plain:
  match k v a:
    case 4n Sx.Wasm.Value.i32{vv} Sx.Wasm.Value.i32{av}:
      Wasm.store.old(4, m, x, av, o, vv, stack, s)
    case 1n Sx.Wasm.Value.i32{vv} Sx.Wasm.Value.i32{av}:
      Wasm.store.old(1, m, x, av, o, vv, stack, s)
    case _ v2 a2:
      Wasm.store.at(bits, v2, Some{m}, x, Wasm.addr(a2), o, stack, s)

def Wasm.store.mem(
  mem: Maybe<&2, Mm.Wasm.Mem>, x: U32, +bits: Maybe<&2, Nat>, +v: Sx.Wasm.Value, a: Sx.Wasm.Value, o: Word(64n),
  stack: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Plain:
  match mem:
    case None{}:
      Wasm.Plain.trap{s}
    case Some{Mm.Wasm.Mem{+is64, pages, max, bytes}}:
      Wasm.store.by(Bool.pick(Nat, is64, 0n, Wasm.store.kind(bits, v)), v, a, Mm.Wasm.Mem{is64, pages, max, bytes}, x, bits, o,
        stack, s)

# store (spec 4.4.7): the value's bytes (with bits, its low ones) at the
# address plus the offset, the first lowest; a trap when they are outside
# the memory. On a 32-bit memory, i32.store and i32.store8 run Wasm.store32
def Wasm.exec.store(bits: Maybe<&2, Nat>, ma: Sx.Wasm.Memarg, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  match ma stack:
    case Sx.Wasm.Memarg{+x, _, o} Con{v, Con{a, rest}}:
      Wasm.store.mem(Wasm.Store.mem(s, x), x, bits, v, a, o, rest, s)
    case _ _:
      Wasm.Plain.trap{s}

def Wasm.vload.at(
  mem: Maybe<&2, Mm.Wasm.Mem>, how: Sx.Wasm.Vload, +a: Word(64n), +o: Word(64n), stack: List<&2, Sx.Wasm.Value>,
  s: Wasm.Store
) -> Wasm.Plain:
  match mem:
    case None{}:
      Wasm.Plain.trap{s}
    case Some{+m}:
      match how:
        case Sx.Wasm.Vload.full{}:
          Wasm.loaded(128n, Mm.Wasm.Mem.load(16n, m, a, o), w => Sx.Wasm.Value.v128{w}, stack, s)
        case Sx.Wasm.Vload.extend{k, _, sx}:
          match k:
            case 8n:
              Wasm.loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.load_extend(~8n, ~8n, 8n, sx, w)}, stack, s)
            case 16n:
              Wasm.loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.load_extend(~16n, ~16n, 4n, sx, w)}, stack, s)
            case _:
              Wasm.loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.load_extend(~32n, ~32n, 2n, sx, w)}, stack, s)
        case Sx.Wasm.Vload.splat{k}:
          match k:
            case 8n:
              Wasm.loaded(8n, Mm.Wasm.Mem.load(1n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(16n, 8n, 8n, w)}, stack, s)
            case 16n:
              Wasm.loaded(16n, Mm.Wasm.Mem.load(2n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(8n, 16n, 16n, w)}, stack, s)
            case 32n:
              Wasm.loaded(32n, Mm.Wasm.Mem.load(4n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(4n, 32n, 32n, w)}, stack, s)
            case _:
              Wasm.loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
        case Sx.Wasm.Vload.zero{k}:
          match k:
            case 32n:
              Wasm.loaded(32n, Mm.Wasm.Mem.load(4n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(32n, 128n, w)}, stack, s)
            case _:
              Wasm.loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)

# v128.load (spec 4.4.7): 16 bytes; 8 bytes of lanes, each extended; one
# lane, repeated; or one lane, the rest 0. A trap when they are outside the
# memory
def Wasm.exec.vload(how: Sx.Wasm.Vload, ma: Sx.Wasm.Memarg, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  match ma stack:
    case Sx.Wasm.Memarg{x, _, o} Con{a, rest}:
      Wasm.vload.at(Wasm.Store.mem(s, x), how, Wasm.addr(a), o, rest, s)
    case _ _:
      Wasm.Plain.trap{s}

def Wasm.vload_lane.at(
  mem: Maybe<&2, Mm.Wasm.Mem>, k: Nat, +a: Word(64n), +o: Word(64n), +i: Nat, +v: Word(128n), stack: List<&2, Sx.Wasm.Value>,
  s: Wasm.Store
) -> Wasm.Plain:
  match mem:
    case None{}:
      Wasm.Plain.trap{s}
    case Some{+m}:
      match k:
        case 8n:
          Wasm.loaded(8n, Mm.Wasm.Mem.load(1n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(16n, 8n, 8n, v, i, w)}, stack, s)
        case 16n:
          Wasm.loaded(16n, Mm.Wasm.Mem.load(2n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(8n, 16n, 16n, v, i, w)}, stack, s)
        case 32n:
          Wasm.loaded(32n, Mm.Wasm.Mem.load(4n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(4n, 32n, 32n, v, i, w)}, stack, s)
        case _:
          Wasm.loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)

# v128.loadN_lane (spec 4.4.7): the vector with lane i of N bits read; a
# trap when they are outside the memory
def Wasm.exec.vload_lane(k: Nat, ma: Sx.Wasm.Memarg, i: Nat, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  match ma stack:
    case Sx.Wasm.Memarg{x, _, o} Con{Sx.Wasm.Value.v128{v}, Con{a, rest}}:
      Wasm.vload_lane.at(Wasm.Store.mem(s, x), k, Wasm.addr(a), o, i, v, rest, s)
    case _ _:
      Wasm.Plain.trap{s}

# v128.store (spec 4.4.7): the 16 bytes of the vector
def Wasm.exec.vstore(ma: Sx.Wasm.Memarg, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  match ma stack:
    case Sx.Wasm.Memarg{+x, _, o} Con{Sx.Wasm.Value.v128{v}, Con{a, rest}}:
      Wasm.stored(Maybe.bind(&2, Mm.Wasm.Mem, Mm.Wasm.Mem, Wasm.Store.mem(s, x), m => Mm.Wasm.Mem.store(16n, m, Wasm.addr(a), o, v)), x, rest, s)
    case _ _:
      Wasm.Plain.trap{s}

def Wasm.vstore_lane.of(k: Nat, m: Mm.Wasm.Mem, +a: Word(64n), +o: Word(64n), +i: Nat, +v: Word(128n)) -> Maybe<&2, Mm.Wasm.Mem>:
  match k:
    case 8n:
      Mm.Wasm.Mem.store(1n, m, a, o, Sm.V128.extract_lane(16n, 8n, v, i))
    case 16n:
      Mm.Wasm.Mem.store(2n, m, a, o, Sm.V128.extract_lane(8n, 16n, v, i))
    case 32n:
      Mm.Wasm.Mem.store(4n, m, a, o, Sm.V128.extract_lane(4n, 32n, v, i))
    case _:
      Mm.Wasm.Mem.store(8n, m, a, o, Sm.V128.extract_lane(2n, 64n, v, i))

# v128.storeN_lane (spec 4.4.7): lane i of N bits of the vector
def Wasm.exec.vstore_lane(k: Nat, ma: Sx.Wasm.Memarg, i: Nat, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  match ma stack:
    case Sx.Wasm.Memarg{+x, _, o} Con{Sx.Wasm.Value.v128{v}, Con{a, rest}}:
      Wasm.stored(Maybe.bind(&2, Mm.Wasm.Mem, Mm.Wasm.Mem, Wasm.Store.mem(s, x), m => Wasm.vstore_lane.of(k, m, Wasm.addr(a), o, i, v)), x, rest, s)
    case _ _:
      Wasm.Plain.trap{s}

def Wasm.exec.memory_size.of(m: Maybe<&2, Mm.Wasm.Mem>, stack: List<&2, Sx.Wasm.Value>, s: Wasm.Store) -> Wasm.Plain:
  match m:
    case Some{Mm.Wasm.Mem{is64, pages, _, _}}:
      Wasm.Plain.ok{Con{Wasm.of_addr(is64, pages), stack}, s}
    case None{}:
      Wasm.Plain.trap{s}

# memory.size (spec 4.4.7): the size, in pages
def Wasm.exec.memory_size(x: U32, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  Wasm.exec.memory_size.of(Wasm.Store.mem(s, x), stack, s)

def Wasm.exec.memory_grow.grown(r: Mm.Wasm.Mem & Word(64n), x: U32, is64: Bool, stack: List<&2, Sx.Wasm.Value>, s: Wasm.Store) -> Wasm.Plain:
  (m, old) = r
  Wasm.Plain.ok{Con{Wasm.of_addr(is64, old), stack}, Wasm.Store.with_mem(s, x, m)}

def Wasm.exec.memory_grow.done(r: Bool & Wasm.Store, x: U32, m: Mm.Wasm.Mem, +is64: Bool, n: Word(64n), stack: List<&2, Sx.Wasm.Value>) -> Wasm.Plain:
  (ok, s) = r
  Wasm.exec.memory_grow.grown(Mm.Wasm.Mem.grow(m, n, ok), x, is64, stack, s)

def Wasm.exec.memory_grow.of(
  m: Maybe<&2, Mm.Wasm.Mem>, x: U32, +lim: Word(64n), +n: Word(64n), stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store
) -> Wasm.Plain:
  match m:
    case Some{Mm.Wasm.Mem{+is64, +pages, +max, bytes}}:
      +new = Word.add(80n, Mm.Wasm.Mem.wide(pages), Mm.Wasm.Mem.wide(n))
      Wasm.exec.memory_grow.done(
        Wasm.Store.grow(Mm.Wasm.Mem.grow.max(new, max) && Cmp.is_le(Word.cmp(80n, new, Mm.Wasm.Mem.grow.limit(is64)))
          && Cmp.is_le(Word.cmp(80n, new, Mm.Wasm.Mem.wide(lim))), s),
        x, Mm.Wasm.Mem{is64, pages, max, bytes}, is64, n, stack)
    case None{}:
      Wasm.Plain.trap{s}

# memory.grow of a 32-bit memory by an i32 runs Wasm.grow32; of a 64-bit
# one, memory.bend's growmem
def Wasm.exec.memory_grow.by(
  m: Maybe<&2, Mm.Wasm.Mem>, n: Sx.Wasm.Value, x: U32, +lim: Word(64n), stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store
) -> Wasm.Plain:
  match m n:
    case Some{Mm.Wasm.Mem{False{}, +pages, +max, bytes}} Sx.Wasm.Value.i32{d}:
      Wasm.grow32(x, Wasm.u32(pages), Wasm.limit32(lim, max), max, bytes, d, stack, s)
    case Some{mem} n2:
      Wasm.exec.memory_grow.of(Some{mem}, x, lim, Wasm.addr(n2), stack, s)
    case None{} _:
      Wasm.Plain.trap{s}

# memory.grow (spec 4.4.7, 4.5.3: growmem): by n pages, giving the old size,
# when the new size is within the maximum, the limit and the engine's page
# limit lim, and the engine grants it; else -1, with no change. The spec
# lets an engine refuse any grow
def Wasm.exec.memory_grow(+lim: Word(64n), +x: U32, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  match stack:
    case Con{n, rest}:
      Wasm.exec.memory_grow.by(Wasm.Store.mem(s, x), n, x, lim, rest, s)
    case Nil{}:
      Wasm.Plain.trap{s}

# memory.fill (spec 4.4.7): n bytes, the low byte of the value, from d; a
# trap when they pass the memory's end
def Wasm.exec.memory_fill(+x: U32, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  match stack:
    case Con{n, Con{Sx.Wasm.Value.i32{U32{b}}, Con{d, rest}}}:
      Wasm.stored(Maybe.bind(&2, Mm.Wasm.Mem, Mm.Wasm.Mem, Wasm.Store.mem(s, x),
        m => Mm.Wasm.Mem.fill(m, Wasm.addr(d), Sd.Word.low(8n, 24n, b), Wasm.addr(n))), x, rest, s)
    case _:
      Wasm.Plain.trap{s}

def Wasm.exec.memory_copy.of(
  m: Maybe<&2, Mm.Wasm.Mem>, src: Maybe<&2, Mm.Wasm.Mem>, x: U32, d: Word(64n), i: Word(64n), n: Word(64n),
  stack: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Plain:
  match m src:
    case Some{a} Some{b}:
      Wasm.stored(Mm.Wasm.Mem.copy(a, d, b, i, n), x, stack, s)
    case _ _:
      Wasm.Plain.trap{s}

# memory.copy (spec 4.4.7): n bytes of memory y from i, to memory x from d,
# as if through a buffer; a trap when they pass either memory's end
def Wasm.exec.memory_copy(+x: U32, y: U32, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  match stack:
    case Con{n, Con{i, Con{d, rest}}}:
      Wasm.exec.memory_copy.of(Wasm.Store.mem(s, x), Wasm.Store.mem(s, y), x, Wasm.addr(d), Wasm.addr(i), Wasm.addr(n), rest, s)
    case _:
      Wasm.Plain.trap{s}

# memory.init (spec 4.4.7): n bytes of the data segment d from j, to memory
# x from i; a trap when they pass the segment's end or the memory's
def Wasm.exec.memory_init(+x: U32, d: U32, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  match stack:
    case Con{Sx.Wasm.Value.i32{U32{n}}, Con{Sx.Wasm.Value.i32{U32{j}}, Con{i, rest}}}:
      Wasm.stored(Maybe.bind(&2, Mm.Wasm.Mem, Mm.Wasm.Mem, Wasm.Store.mem(s, x),
        m => Mm.Wasm.Mem.init(m, Wasm.addr(i),
          Maybe.default(&2, List<&2, Word(8n)>, Wasm.at(List<&2, Word(8n)>, Wasm.Store.datas(s), d), Nil{}), j, n)),
        x, rest, s)
    case _:
      Wasm.Plain.trap{s}

# data.drop (spec 4.4.7): the segment has no bytes after it
def Wasm.exec.data_drop(d: U32, stack: List<&2, Sx.Wasm.Value>, +s: Wasm.Store) -> Wasm.Plain:
  Wasm.Plain.ok{stack, Wasm.Store.with_datas(s, Wasm.put(List<&2, Word(8n)>, Wasm.Store.datas(s), d, Nil{}))}

# Running
# -------
#
# A step of a running function: one per instruction, and one more at the
# end of each block.

# what stays the same through a run: the module; the first index of the
# type that each type is the same as (valid.bend: Wasm.valid.canon); and the
# engine's page limit and relaxed parameters (impl.bend: Wasm.Engine)
type Wasm.Fixed is Data:
  Wasm.Fixed{module: Sx.Wasm.Module, canon: List<&2, U32>, pages: Word(64n), relaxed: Wasm.Relaxed}

def Wasm.Fixed.types(fx: Wasm.Fixed) -> List<&2, Sx.Wasm.Functype>:
  match fx:
    case Wasm.Fixed{Sx.Wasm.Module{ts, _, _, _, _, _, _, _, _, _}, _, _, _}:
      ts

def Wasm.Fixed.funcs(fx: Wasm.Fixed) -> List<&2, Sx.Wasm.Func>:
  match fx:
    case Wasm.Fixed{Sx.Wasm.Module{_, fs, _, _, _, _, _, _, _, _}, _, _, _}:
      fs

def Wasm.Fixed.tags(fx: Wasm.Fixed) -> List<&2, U32>:
  match fx:
    case Wasm.Fixed{Sx.Wasm.Module{_, _, _, _, _, tags, _, _, _, _}, _, _, _}:
      tags

def Wasm.Fixed.canon(fx: Wasm.Fixed) -> List<&2, U32>:
  match fx:
    case Wasm.Fixed{_, canon, _, _}:
      canon

def Wasm.Fixed.pages(fx: Wasm.Fixed) -> Word(64n):
  match fx:
    case Wasm.Fixed{_, _, pages, _}:
      pages

def Wasm.Fixed.relaxed(fx: Wasm.Fixed) -> Wasm.Relaxed:
  match fx:
    case Wasm.Fixed{_, _, _, r}:
      r

# a label (spec 4.2): its arity, the number of values that a branch to it
# takes; for a loop, its body, which a branch runs again; the instructions
# after its block; the stack's height below the block's parameters; and,
# for try_table, the catch clauses of its handler, just outside it
type Wasm.Label is Data:
  Wasm.Label{
    arity: Nat, loop: Maybe<&2, List<&2, Sx.Wasm.Instr>>, rest: List<&2, Sx.Wasm.Instr>, height: Nat,
    catches: List<&2, Sx.Wasm.Catch>}

# a running function (spec 4.2): the instructions left in its innermost
# block, its labels (innermost first), its number of results, its stack (top
# first) and its locals
type Wasm.Frame is Data:
  Wasm.Frame{
    code: List<&2, Sx.Wasm.Instr>,
    labels: List<&2, Wasm.Label>,
    results: Nat,
    stack: List<&2, Sx.Wasm.Value>,
    locals: List<&2, Sx.Wasm.Value>}

# the result of a step, with the store after it: the next frame; a call,
# whose callee runs on top of the caller; a tail call, whose callee takes
# the frame's place; the function's results; a trap; or an exception (by
# its address) that no handler of the frame catches
type Wasm.Step is Data:
  Wasm.Step.next{f: Wasm.Frame, s: Wasm.Store}
  Wasm.Step.call{callee: Wasm.Frame, caller: Wasm.Frame, s: Wasm.Store}
  Wasm.Step.tail{callee: Wasm.Frame, s: Wasm.Store}
  Wasm.Step.done{results: List<&2, Sx.Wasm.Value>, s: Wasm.Store}
  Wasm.Step.trap{s: Wasm.Store}
  Wasm.Step.throw{a: U32, s: Wasm.Store}

# a function's n results: the n values on top of the stack, which holds the
# top first; the first result first (spec 4.4.10)
def Wasm.results(stack: List<&2, Sx.Wasm.Value>, n: Nat) -> List<&2, Sx.Wasm.Value>:
  List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stack, n))

# the step of an instruction of the stack and the store alone (Wasm.Plain)
def Wasm.step.plain(
  p: Wasm.Plain, rest: List<&2, Sx.Wasm.Instr>, labels: List<&2, Wasm.Label>, results: Nat, locals: List<&2, Sx.Wasm.Value>
) -> Wasm.Step:
  match p:
    case Wasm.Plain.ok{stack, s}:
      Wasm.Step.next{Wasm.Frame{rest, labels, results, stack, locals}, s}
    case Wasm.Plain.trap{s}:
      Wasm.Step.trap{s}

# the end of a block (spec 4.4.8): its label goes, and the instructions after
# it run; at the end of the function, it gives its results
def Wasm.step.end(
  labels: List<&2, Wasm.Label>, +results: Nat, stack: List<&2, Sx.Wasm.Value>, locals: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Step:
  match labels:
    case Nil{}:
      Wasm.Step.done{Wasm.results(stack, results), s}
    case Con{Wasm.Label{_, _, after, _, _}, outer}:
      Wasm.Step.next{Wasm.Frame{after, outer, results, stack, locals}, s}

def Wasm.step.br.to(
  n: Nat, loop: Maybe<&2, List<&2, Sx.Wasm.Instr>>, after: List<&2, Sx.Wasm.Instr>, h: Nat, outer: List<&2, Wasm.Label>,
  results: Nat, kept: List<&2, Sx.Wasm.Value>, locals: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Step:
  match loop:
    case None{}:
      Wasm.Step.next{Wasm.Frame{after, outer, results, kept, locals}, s}
    case Some{+body}:
      Wasm.Step.next{Wasm.Frame{body, Con{Wasm.Label{n, Some{body}, after, h, Nil{}}, outer}, results, kept, locals}, s}

# a branch (spec 4.4.8) to the first label of ls: to the end of its block, or
# to the start of its loop again, with the label's values on top of the
# stack cut to the label's height; past every label, the function returns
# its results
def Wasm.step.br(
  ls: List<&2, Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, locals: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Step:
  match ls:
    case Nil{}:
      Wasm.Step.done{Wasm.results(stack, results), s}
    case Con{Wasm.Label{+n, loop, after, +h, _}, outer}:
      Wasm.step.br.to(n, loop, after, h, outer, results,
        List.append(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stack, n),
          List.drop(&2, Sx.Wasm.Value, stack, Nat.sub(List.length(&2, Sx.Wasm.Value, stack), h))),
        locals, s)

# local.set (spec 4.4.5)
def Wasm.step.set(
  i: U32, rest: List<&2, Sx.Wasm.Instr>, labels: List<&2, Wasm.Label>, results: Nat, stack: List<&2, Sx.Wasm.Value>,
  locals: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Step:
  match stack:
    case Con{v, rest_stack}:
      Wasm.Step.next{Wasm.Frame{rest, labels, results, rest_stack, Wasm.put(Sx.Wasm.Value, locals, i, v)}, s}
    case Nil{}:
      Wasm.Step.trap{s}

# local.tee (spec 4.4.5)
def Wasm.step.tee(
  i: U32, rest: List<&2, Sx.Wasm.Instr>, labels: List<&2, Wasm.Label>, results: Nat, stack: List<&2, Sx.Wasm.Value>,
  locals: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Step:
  match stack:
    case Con{+v, rest_stack}:
      Wasm.Step.next{Wasm.Frame{rest, labels, results, Con{v, rest_stack}, Wasm.put(Sx.Wasm.Value, locals, i, v)}, s}
    case Nil{}:
      Wasm.Step.trap{s}

# the function type of a block type (spec 4.4.8: blocktype), of the module's
# types
def Wasm.blocktype(types: List<&2, Sx.Wasm.Functype>, bt: Sx.Wasm.Blocktype) -> Maybe<&2, Sx.Wasm.Functype>:
  match bt:
    case Sx.Wasm.Blocktype.empty{}:
      Some{Sx.Wasm.Functype{Nil{}, Nil{}}}
    case Sx.Wasm.Blocktype.value{t}:
      Some{Sx.Wasm.Functype{Nil{}, [t]}}
    case Sx.Wasm.Blocktype.index{x}:
      Wasm.at(Sx.Wasm.Functype, types, x)

# the label of a block, or of a loop (Some of its body), of p parameters and
# q results, over the stack's height h below the parameters, with the catch
# clauses cs: a branch to a block takes its results, and one to a loop its
# parameters
def Wasm.label.of(
  loop: Maybe<&2, List<&2, Sx.Wasm.Instr>>, p: Nat, q: Nat, rest: List<&2, Sx.Wasm.Instr>, h: Nat, cs: List<&2, Sx.Wasm.Catch>
) -> Wasm.Label:
  match loop:
    case None{}:
      Wasm.Label{q, None{}, rest, h, cs}
    case Some{body}:
      Wasm.Label{p, Some{body}, rest, h, cs}

# a block, a loop, or a try_table with the catch clauses cs (spec 4.4.8), of
# the function type t: its body runs on the stack, whose top p values are
# its parameters, inside its label
def Wasm.step.block(
  t: Maybe<&2, Sx.Wasm.Functype>, loop: Maybe<&2, List<&2, Sx.Wasm.Instr>>, cs: List<&2, Sx.Wasm.Catch>,
  body: List<&2, Sx.Wasm.Instr>, rest: List<&2, Sx.Wasm.Instr>, labels: List<&2, Wasm.Label>, results: Nat,
  +stack: List<&2, Sx.Wasm.Value>, locals: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Step:
  match t:
    case None{}:
      Wasm.Step.trap{s}
    case Some{Sx.Wasm.Functype{ps, qs}}:
      +p = List.length(&2, Sx.Wasm.Valtype, ps)
      Wasm.Step.next{Wasm.Frame{body,
        Con{Wasm.label.of(loop, p, List.length(&2, Sx.Wasm.Valtype, qs), rest, Nat.sub(List.length(&2, Sx.Wasm.Value, stack), p), cs),
          labels},
        results, stack, locals}, s}

# if (spec 4.4.8): the block of the first body unless the i32 is 0, else of
# the second
def Wasm.step.if(
  t: Maybe<&2, Sx.Wasm.Functype>, then: List<&2, Sx.Wasm.Instr>, else: List<&2, Sx.Wasm.Instr>, rest: List<&2, Sx.Wasm.Instr>,
  labels: List<&2, Wasm.Label>, results: Nat, stack: List<&2, Sx.Wasm.Value>, locals: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Step:
  match stack:
    case Con{Sx.Wasm.Value.i32{c}, rest_stack}:
      Wasm.step.block(t, None{}, Nil{}, Bool.pick(List<&2, Sx.Wasm.Instr>, U32.is_zero(c), else, then), rest, labels, results,
        rest_stack, locals, s)
    case _:
      Wasm.Step.trap{s}

def Wasm.step.br_if.if(
  zero: Bool, l: U32, rest: List<&2, Sx.Wasm.Instr>, labels: List<&2, Wasm.Label>, results: Nat,
  stack: List<&2, Sx.Wasm.Value>, locals: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Step:
  match zero:
    case True{}:
      Wasm.Step.next{Wasm.Frame{rest, labels, results, stack, locals}, s}
    case False{}:
      Wasm.step.br(List.drop(&2, Wasm.Label, labels, U32.to_nat(l)), results, stack, locals, s)

# br_if l (spec 4.4.8): a branch to l unless the i32 is 0
def Wasm.step.br_if(
  l: U32, rest: List<&2, Sx.Wasm.Instr>, labels: List<&2, Wasm.Label>, results: Nat, stack: List<&2, Sx.Wasm.Value>,
  locals: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Step:
  match stack:
    case Con{Sx.Wasm.Value.i32{c}, rest_stack}:
      Wasm.step.br_if.if(U32.is_zero(c), l, rest, labels, results, rest_stack, locals, s)
    case _:
      Wasm.Step.trap{s}

def Wasm.br_table.target(ls: List<&2, U32>, +i: U32, +d: U32) -> U32:
  match ls:
    case Nil{}:
      d
    case Con{l, rest}:
      Bool.pick(U32, U32.is_zero(i), l, Wasm.br_table.target(rest, U32.sub(i, 1), d))

# br_table ls d (spec 4.4.8): a branch to ls[i] if i < len(ls), else to d
def Wasm.step.br_table(
  ls: List<&2, U32>, d: U32, labels: List<&2, Wasm.Label>, results: Nat, stack: List<&2, Sx.Wasm.Value>,
  locals: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Step:
  match stack:
    case Con{Sx.Wasm.Value.i32{i}, rest_stack}:
      Wasm.step.br(List.drop(&2, Wasm.Label, labels, U32.to_nat(Wasm.br_table.target(ls, i, d))), results, rest_stack, locals, s)
    case _:
      Wasm.Step.trap{s}

# br_on_null l (spec 4.4.8): a branch to l when the reference is null,
# which it drops; else it stays
def Wasm.step.br_on_null(
  l: U32, rest: List<&2, Sx.Wasm.Instr>, labels: List<&2, Wasm.Label>, results: Nat, stack: List<&2, Sx.Wasm.Value>,
  locals: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Step:
  match stack:
    case Con{+v, +rest_stack}:
      Wasm.step.br_if.if(Bool.not(Wasm.is_null(v)), l, rest, labels, results, Bool.pick(List<&2, Sx.Wasm.Value>,
        Wasm.is_null(v), rest_stack, Con{v, rest_stack}), locals, s)
    case Nil{}:
      Wasm.Step.trap{s}

# br_on_non_null l (spec 4.4.8): a branch to l with the reference when it is
# not null; else it goes
def Wasm.step.br_on_non_null(
  l: U32, rest: List<&2, Sx.Wasm.Instr>, labels: List<&2, Wasm.Label>, results: Nat, stack: List<&2, Sx.Wasm.Value>,
  locals: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Step:
  match stack:
    case Con{+v, +rest_stack}:
      Wasm.step.br_if.if(Wasm.is_null(v), l, rest, labels, results, Bool.pick(List<&2, Sx.Wasm.Value>,
        Wasm.is_null(v), rest_stack, Con{v, rest_stack}), locals, s)
    case Nil{}:
      Wasm.Step.trap{s}

# a call, or a tail call (tail), of the callee from the caller
def Wasm.step.called(tail: Bool, callee: Wasm.Frame, caller: Wasm.Frame, s: Wasm.Store) -> Wasm.Step:
  match tail:
    case True{}:
      Wasm.Step.tail{callee, s}
    case False{}:
      Wasm.Step.call{callee, caller, s}

def Wasm.step.invoke.of(
  t: Maybe<&2, Sx.Wasm.Functype>, ls: List<&2, Sx.Wasm.Valtype>, body: List<&2, Sx.Wasm.Instr>, tail: Bool,
  rest: List<&2, Sx.Wasm.Instr>, labels: List<&2, Wasm.Label>, results: Nat, +stack: List<&2, Sx.Wasm.Value>,
  locals: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Step:
  match t:
    case None{}:
      Wasm.Step.trap{s}
    case Some{Sx.Wasm.Functype{ps, qs}}:
      +p = List.length(&2, Sx.Wasm.Valtype, ps)
      Wasm.step.called(tail,
        Wasm.Frame{body, Nil{}, List.length(&2, Sx.Wasm.Valtype, qs), Nil{},
          List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stack, p)), Wasm.defaults(ls))},
        Wasm.Frame{rest, labels, results, List.drop(&2, Sx.Wasm.Value, stack, p), locals},
        s)

# a call of the function f (spec 4.4.10), or a tail call (tail), which
# takes the frame's place: its locals are its arguments, the values on top
# of the stack, then its own locals at their defaults
def Wasm.step.invoke(
  +fx: Wasm.Fixed, f: Maybe<&2, Sx.Wasm.Func>, tail: Bool, rest: List<&2, Sx.Wasm.Instr>, labels: List<&2, Wasm.Label>,
  results: Nat, stack: List<&2, Sx.Wasm.Value>, locals: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Step:
  match f:
    case None{}:
      Wasm.Step.trap{s}
    case Some{Sx.Wasm.Func{x, ls, body}}:
      Wasm.step.invoke.of(Wasm.at(Sx.Wasm.Functype, Wasm.Fixed.types(fx), x), ls, body, tail, rest, labels, results, stack, locals, s)

# call_ref (spec 4.4.10), or return_call_ref (tail): a call of the
# function of the reference; a trap on null
def Wasm.step.call_ref(
  +fx: Wasm.Fixed, tail: Bool, rest: List<&2, Sx.Wasm.Instr>, labels: List<&2, Wasm.Label>, results: Nat,
  stack: List<&2, Sx.Wasm.Value>, locals: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Step:
  match stack:
    case Con{Sx.Wasm.Value.func{a}, rest_stack}:
      Wasm.step.invoke(fx, Wasm.at(Sx.Wasm.Func, Wasm.Fixed.funcs(fx), a), tail, rest, labels, results, rest_stack, locals, s)
    case _:
      Wasm.Step.trap{s}

def Wasm.is_same.of(a: Maybe<&2, U32>, b: Maybe<&2, U32>) -> Bool:
  match a b:
    case Some{x} Some{y}:
      U32.is_eq(x, y)
    case _ _:
      False{}

# the types of indices x and y are the same (spec 3.3.10), as their first
# indices canon says (valid.bend: Wasm.valid.canon)
def Wasm.is_same(+canon: List<&2, U32>, x: U32, y: U32) -> Bool:
  Wasm.is_same.of(Wasm.at(U32, canon, x), Wasm.at(U32, canon, y))

def Wasm.step.checked.if(ok: Bool, s: Wasm.Store, more: Wasm.Store -> Wasm.Step) -> Wasm.Step:
  match ok:
    case True{}:
      more(s)
    case False{}:
      Wasm.Step.trap{s}

def Wasm.step.checked(
  +fx: Wasm.Fixed, f: Maybe<&2, Sx.Wasm.Func>, y: U32, tail: Bool, rest: List<&2, Sx.Wasm.Instr>, labels: List<&2, Wasm.Label>,
  results: Nat, stack: List<&2, Sx.Wasm.Value>, locals: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Step:
  match f:
    case Some{Sx.Wasm.Func{+x, ls, body}}:
      Wasm.step.checked.if(Wasm.is_same(Wasm.Fixed.canon(fx), x, y), s, s2 =>
        Wasm.step.invoke.of(Wasm.at(Sx.Wasm.Functype, Wasm.Fixed.types(fx), x), ls, body, tail, rest, labels, results, stack, locals, s2))
    case None{}:
      Wasm.Step.trap{s}

def Wasm.step.indirect(
  +fx: Wasm.Fixed, r: Maybe<&2, Sx.Wasm.Value>, y: U32, tail: Bool, rest: List<&2, Sx.Wasm.Instr>, labels: List<&2, Wasm.Label>,
  results: Nat, stack: List<&2, Sx.Wasm.Value>, locals: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Step:
  match r:
    case Some{Sx.Wasm.Value.func{a}}:
      Wasm.step.checked(fx, Wasm.at(Sx.Wasm.Func, Wasm.Fixed.funcs(fx), a), y, tail, rest, labels, results, stack, locals, s)
    case _:
      Wasm.Step.trap{s}

def Wasm.table.entry(t: Maybe<&2, Wasm.Tab>, +i: Word(64n)) -> Maybe<&2, Sx.Wasm.Value>:
  match t:
    case Some{Wasm.Tab{_, size, _, refs}}:
      Bool.pick(Maybe<&2, Sx.Wasm.Value>, Wasm.fits64(size, i, Wasm.one()), Some{Wasm.Refs.get(refs, i)}, None{})
    case None{}:
      None{}

# call_indirect (spec 4.4.10), or return_call_indirect (tail): a call of
# the function of the entry of the table x, whose type must be the same as
# the type y; a trap past the table's size, on null, or on another type
def Wasm.step.call_indirect(
  +fx: Wasm.Fixed, x: U32, y: U32, tail: Bool, rest: List<&2, Sx.Wasm.Instr>, labels: List<&2, Wasm.Label>, results: Nat,
  stack: List<&2, Sx.Wasm.Value>, locals: List<&2, Sx.Wasm.Value>, +s: Wasm.Store
) -> Wasm.Step:
  match stack:
    case Con{i, rest_stack}:
      Wasm.step.indirect(fx, Wasm.table.entry(Wasm.at(Wasm.Tab, Wasm.Store.tables(s), x), Wasm.addr(i)), y, tail, rest, labels,
        results, rest_stack, locals, s)
    case Nil{}:
      Wasm.Step.trap{s}

# the catch clause c catches an exception of the tag t (spec 4.4.9)
def Wasm.catch.is(+t: U32, c: Sx.Wasm.Catch) -> Bool:
  match c:
    case Sx.Wasm.Catch.tag{x, _}:
      U32.is_eq(x, t)
    case Sx.Wasm.Catch.tag_ref{x, _}:
      U32.is_eq(x, t)
    case Sx.Wasm.Catch.all{_}:
      True{}
    case Sx.Wasm.Catch.all_ref{_}:
      True{}

def Wasm.catch.find.if(hit: Bool, c: Sx.Wasm.Catch, more: Unit -> Maybe<&2, Sx.Wasm.Catch>) -> Maybe<&2, Sx.Wasm.Catch>:
  match hit:
    case True{}:
      Some{c}
    case False{}:
      more(Unit{})

# the first catch clause that catches an exception of the tag t
def Wasm.catch.find(+t: U32, cs: List<&2, Sx.Wasm.Catch>) -> Maybe<&2, Sx.Wasm.Catch>:
  match cs:
    case Nil{}:
      None{}
    case Con{+c, rest}:
      Wasm.catch.find.if(Wasm.catch.is(t, c), c, u => Wasm.catch.find(t, rest))

# the catch clause k's branch (Wasm.step.caught), on the stack base
def Wasm.step.catch(
  k: Sx.Wasm.Catch, a: U32, fields: List<&2, Sx.Wasm.Value>, base: List<&2, Sx.Wasm.Value>, outer: List<&2, Wasm.Label>,
  results: Nat, locals: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Step:
  match k:
    case Sx.Wasm.Catch.tag{_, l}:
      Wasm.step.br(List.drop(&2, Wasm.Label, outer, U32.to_nat(l)), results,
        List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, fields), base), locals, s)
    case Sx.Wasm.Catch.tag_ref{_, l}:
      Wasm.step.br(List.drop(&2, Wasm.Label, outer, U32.to_nat(l)), results,
        Con{Sx.Wasm.Value.exn{a}, List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, fields), base)}, locals, s)
    case Sx.Wasm.Catch.all{l}:
      Wasm.step.br(List.drop(&2, Wasm.Label, outer, U32.to_nat(l)), results, base, locals, s)
    case Sx.Wasm.Catch.all_ref{l}:
      Wasm.step.br(List.drop(&2, Wasm.Label, outer, U32.to_nat(l)), results, Con{Sx.Wasm.Value.exn{a}, base}, locals, s)

# the catch clause c, if any, of a handler outside the labels outer, whose
# label has the height h: a branch (spec 4.4.9: throw_ref) to its label, with
# the exception's values (catch, catch_ref) and its reference a (catch_ref,
# catch_all_ref) on the stack cut to h; else, more looks further out
def Wasm.step.caught(
  c: Maybe<&2, Sx.Wasm.Catch>, a: U32, fields: List<&2, Sx.Wasm.Value>, h: Nat, outer: List<&2, Wasm.Label>, results: Nat,
  +stack: List<&2, Sx.Wasm.Value>, locals: List<&2, Sx.Wasm.Value>, s: Wasm.Store, more: Unit -> Wasm.Step
) -> Wasm.Step:
  match c:
    case None{}:
      more(Unit{})
    case Some{k}:
      +base = List.drop(&2, Sx.Wasm.Value, stack, Nat.sub(List.length(&2, Sx.Wasm.Value, stack), h))
      Wasm.step.catch(k, a, fields, base, outer, results, locals, s)

# the exception of address a, of the tag t and the values fields, thrown
# inside the labels (spec 4.4.9: throw_ref): the first handler that catches
# it branches; with none, it leaves the frame
def Wasm.step.handle(
  +a: U32, +t: U32, +fields: List<&2, Sx.Wasm.Value>, labels: List<&2, Wasm.Label>, +results: Nat,
  +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Wasm.Store
) -> Wasm.Step:
  match labels:
    case Nil{}:
      Wasm.Step.throw{a, s}
    case Con{Wasm.Label{_, _, _, h, cs}, +outer}:
      Wasm.step.caught(Wasm.catch.find(t, cs), a, fields, h, outer, results, stack, locals, s,
        u => Wasm.step.handle(a, t, fields, outer, results, stack, locals, s))

def Wasm.step.throw.of(
  t: Maybe<&2, Sx.Wasm.Functype>, +x: U32, labels: List<&2, Wasm.Label>, results: Nat, +stack: List<&2, Sx.Wasm.Value>,
  locals: List<&2, Sx.Wasm.Value>, +s: Wasm.Store
) -> Wasm.Step:
  match t:
    case None{}:
      Wasm.Step.trap{s}
    case Some{Sx.Wasm.Functype{ps, _}}:
      +p = List.length(&2, Sx.Wasm.Valtype, ps)
      +fields = List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stack, p))
      Wasm.step.handle(U32.from_nat(List.length(&2, Wasm.Exn, Wasm.Store.exns(s))), x, fields, labels, results,
        List.drop(&2, Sx.Wasm.Value, stack, p), locals,
        Wasm.Store.with_exns(s, List.append(&2, Wasm.Exn, Wasm.Store.exns(s), [Wasm.Exn{x, fields}])))

# throw x (spec 4.4.9): a new exception of the tag x, of the values on top of
# the stack that its type takes
def Wasm.step.throw(
  +fx: Wasm.Fixed, +x: U32, labels: List<&2, Wasm.Label>, results: Nat, stack: List<&2, Sx.Wasm.Value>,
  locals: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Step:
  Wasm.step.throw.of(Maybe.bind(&2, U32, Sx.Wasm.Functype, Wasm.at(U32, Wasm.Fixed.tags(fx), x), i => Wasm.at(Sx.Wasm.Functype, Wasm.Fixed.types(fx), i)),
    x, labels, results, stack, locals, s)

def Wasm.step.thrown(
  e: Maybe<&2, Wasm.Exn>, a: U32, labels: List<&2, Wasm.Label>, results: Nat, stack: List<&2, Sx.Wasm.Value>,
  locals: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Step:
  match e:
    case Some{Wasm.Exn{t, fields}}:
      Wasm.step.handle(a, t, fields, labels, results, stack, locals, s)
    case None{}:
      Wasm.Step.trap{s}

# throw_ref (spec 4.4.9): the exception of the reference again; a trap on
# null
def Wasm.step.throw_ref(
  labels: List<&2, Wasm.Label>, results: Nat, stack: List<&2, Sx.Wasm.Value>, locals: List<&2, Sx.Wasm.Value>, +s: Wasm.Store
) -> Wasm.Step:
  match stack:
    case Con{Sx.Wasm.Value.exn{+a}, rest_stack}:
      Wasm.step.thrown(Wasm.at(Wasm.Exn, Wasm.Store.exns(s), a), a, labels, results, rest_stack, locals, s)
    case _:
      Wasm.Step.trap{s}

# one step of the instruction x, with the instructions rest after it in its
# block (spec 4.4)
def Wasm.step.instr(
  +fx: Wasm.Fixed, x: Sx.Wasm.Instr, rest: List<&2, Sx.Wasm.Instr>, labels: List<&2, Wasm.Label>, results: Nat,
  +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, s: Wasm.Store
) -> Wasm.Step:
  match x:
    case Sx.Wasm.Instr.const{v}:
      Wasm.Step.next{Wasm.Frame{rest, labels, results, Con{v, stack}, locals}, s}
    case Sx.Wasm.Instr.unop{_, op}:
      Wasm.step.plain(Wasm.exec.unop(op, stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.binop{_, op}:
      Wasm.step.plain(Wasm.exec.binop(op, stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.eqz{_}:
      Wasm.step.plain(Wasm.exec.eqz(stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.relop{_, op}:
      Wasm.step.plain(Wasm.exec.relop(op, stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.cvtop{t, op, _}:
      Wasm.step.plain(Wasm.exec.cvtop(t, op, stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.vec{op}:
      Wasm.step.plain(Wasm.exec.vec(Wasm.Fixed.relaxed(fx), op, stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.ref_null{ht}:
      Wasm.Step.next{Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.null{ht}, stack}, locals}, s}
    case Sx.Wasm.Instr.ref_is_null{}:
      Wasm.step.plain(Wasm.exec.is_null(stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.ref_as_non_null{}:
      Wasm.step.plain(Wasm.exec.as_non_null(stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.ref_func{f}:
      Wasm.Step.next{Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.func{f}, stack}, locals}, s}
    case Sx.Wasm.Instr.nop{}:
      Wasm.Step.next{Wasm.Frame{rest, labels, results, stack, locals}, s}
    case Sx.Wasm.Instr.unreachable{}:
      Wasm.Step.trap{s}
    case Sx.Wasm.Instr.drop{}:
      Wasm.step.plain(Wasm.exec.drop(stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.select{_}:
      Wasm.step.plain(Wasm.exec.select(stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.local_get{i}:
      Wasm.Step.next{Wasm.Frame{rest, labels, results,
        Con{Maybe.default(&2, Sx.Wasm.Value, Wasm.at(Sx.Wasm.Value, locals, i), Sx.Wasm.Value.i32{0}), stack}, locals}, s}
    case Sx.Wasm.Instr.local_set{i}:
      Wasm.step.set(i, rest, labels, results, stack, locals, s)
    case Sx.Wasm.Instr.local_tee{i}:
      Wasm.step.tee(i, rest, labels, results, stack, locals, s)
    case Sx.Wasm.Instr.global_get{i}:
      Wasm.step.plain(Wasm.exec.global_get(i, stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.global_set{i}:
      Wasm.step.plain(Wasm.exec.global_set(i, stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.table_get{t}:
      Wasm.step.plain(Wasm.exec.table_get(t, stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.table_set{t}:
      Wasm.step.plain(Wasm.exec.table_set(t, stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.table_size{t}:
      Wasm.step.plain(Wasm.exec.table_size(t, stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.table_grow{t}:
      Wasm.step.plain(Wasm.exec.table_grow(t, stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.table_fill{t}:
      Wasm.step.plain(Wasm.exec.table_fill(t, stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.table_copy{t, u}:
      Wasm.step.plain(Wasm.exec.table_copy(t, u, stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.table_init{t, e}:
      Wasm.step.plain(Wasm.exec.table_init(t, e, stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.elem_drop{e}:
      Wasm.step.plain(Wasm.exec.elem_drop(e, stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.load{t, pack, ma}:
      Wasm.step.plain(Wasm.exec.load(t, pack, ma, stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.store{_, bits, ma}:
      Wasm.step.plain(Wasm.exec.store(bits, ma, stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.vload{how, ma}:
      Wasm.step.plain(Wasm.exec.vload(how, ma, stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.vload_lane{k, ma, i}:
      Wasm.step.plain(Wasm.exec.vload_lane(k, ma, i, stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.vstore{ma}:
      Wasm.step.plain(Wasm.exec.vstore(ma, stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.vstore_lane{k, ma, i}:
      Wasm.step.plain(Wasm.exec.vstore_lane(k, ma, i, stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.memory_size{m}:
      Wasm.step.plain(Wasm.exec.memory_size(m, stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.memory_grow{m}:
      Wasm.step.plain(Wasm.exec.memory_grow(Wasm.Fixed.pages(fx), m, stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.memory_fill{m}:
      Wasm.step.plain(Wasm.exec.memory_fill(m, stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.memory_copy{m, n}:
      Wasm.step.plain(Wasm.exec.memory_copy(m, n, stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.memory_init{m, d}:
      Wasm.step.plain(Wasm.exec.memory_init(m, d, stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.data_drop{d}:
      Wasm.step.plain(Wasm.exec.data_drop(d, stack, s), rest, labels, results, locals)
    case Sx.Wasm.Instr.block{bt, body}:
      Wasm.step.block(Wasm.blocktype(Wasm.Fixed.types(fx), bt), None{}, Nil{}, body, rest, labels, results, stack, locals, s)
    case Sx.Wasm.Instr.loop{bt, +body}:
      Wasm.step.block(Wasm.blocktype(Wasm.Fixed.types(fx), bt), Some{body}, Nil{}, body, rest, labels, results, stack, locals, s)
    case Sx.Wasm.Instr.if{bt, then, else}:
      Wasm.step.if(Wasm.blocktype(Wasm.Fixed.types(fx), bt), then, else, rest, labels, results, stack, locals, s)
    case Sx.Wasm.Instr.try_table{bt, cs, body}:
      Wasm.step.block(Wasm.blocktype(Wasm.Fixed.types(fx), bt), None{}, cs, body, rest, labels, results, stack, locals, s)
    case Sx.Wasm.Instr.br{l}:
      Wasm.step.br(List.drop(&2, Wasm.Label, labels, U32.to_nat(l)), results, stack, locals, s)
    case Sx.Wasm.Instr.br_if{l}:
      Wasm.step.br_if(l, rest, labels, results, stack, locals, s)
    case Sx.Wasm.Instr.br_table{ls, d}:
      Wasm.step.br_table(ls, d, labels, results, stack, locals, s)
    case Sx.Wasm.Instr.br_on_null{l}:
      Wasm.step.br_on_null(l, rest, labels, results, stack, locals, s)
    case Sx.Wasm.Instr.br_on_non_null{l}:
      Wasm.step.br_on_non_null(l, rest, labels, results, stack, locals, s)
    case Sx.Wasm.Instr.return{}:
      Wasm.step.br(Nil{}, results, stack, locals, s)
    case Sx.Wasm.Instr.call{f}:
      Wasm.step.invoke(fx, Wasm.at(Sx.Wasm.Func, Wasm.Fixed.funcs(fx), f), False{}, rest, labels, results, stack, locals, s)
    case Sx.Wasm.Instr.call_ref{_}:
      Wasm.step.call_ref(fx, False{}, rest, labels, results, stack, locals, s)
    case Sx.Wasm.Instr.call_indirect{t, y}:
      Wasm.step.call_indirect(fx, t, y, False{}, rest, labels, results, stack, locals, s)
    case Sx.Wasm.Instr.return_call{f}:
      Wasm.step.invoke(fx, Wasm.at(Sx.Wasm.Func, Wasm.Fixed.funcs(fx), f), True{}, rest, labels, results, stack, locals, s)
    case Sx.Wasm.Instr.return_call_ref{_}:
      Wasm.step.call_ref(fx, True{}, rest, labels, results, stack, locals, s)
    case Sx.Wasm.Instr.return_call_indirect{t, y}:
      Wasm.step.call_indirect(fx, t, y, True{}, rest, labels, results, stack, locals, s)
    case Sx.Wasm.Instr.throw{t}:
      Wasm.step.throw(fx, t, labels, results, stack, locals, s)
    case Sx.Wasm.Instr.throw_ref{}:
      Wasm.step.throw_ref(labels, results, stack, locals, s)

# one step of a running function, of the run's fixed parts fx
def Wasm.step(fx: Wasm.Fixed, f: Wasm.Frame, s: Wasm.Store) -> Wasm.Step:
  match f:
    case Wasm.Frame{code, labels, results, stack, locals}:
      match code:
        case Nil{}:
          Wasm.step.end(labels, results, stack, locals, s)
        case Con{x, rest}:
          Wasm.step.instr(fx, x, rest, labels, results, stack, locals, s)
