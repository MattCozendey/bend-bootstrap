import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/num/int.bend as I
import ../../../../Shared/num/float.bend as Fl
import ../../../../Shared/f32.bend as F
import ./shared/syntax.bend as Sx

# Values
# ======
#
# What the instructions give that depend on their operands alone (spec 3.3.11 to 3.3.16). None is an instruction whose
# behavior the specs leave undefined, or that the model does not cover: also one that uses an undefined value.

# Parts
# -----

def U32.val(n: U32) -> Sx.Val:
  match n:
    case U32{w}:
      Sx.Val.w32{w}

# a value for each member, each leaf of which is undefined
def Val.blank(ms: List<&2, Sx.Member>) -> List<&2, Sx.Val>:
  match ms:
    case Nil{}:
      Nil{}
    case Con{Sx.Member{Sx.Ty{_, k}, _}, rest}:
      match k:
        case Sx.Shape.group{g, of}:
          match g:
            case Sx.Group.vector{n}:
              Con{Sx.Val.parts{List.concat(&2, Sx.Val, List.replicate(List<&2, Sx.Val>, U32.to_nat(n), Val.blank(of)))}, Val.blank(rest)}
            case Sx.Group.array{n, _}:
              Con{Sx.Val.parts{List.concat(&2, Sx.Val, List.replicate(List<&2, Sx.Val>, U32.to_nat(n), Val.blank(of)))}, Val.blank(rest)}
            case Sx.Group.runtime{_}:
              Con{Sx.Val.undef{}, Val.blank(rest)}
            case Sx.Group.struct{}:
              Con{Sx.Val.parts{Val.blank(of)}, Val.blank(rest)}
        case _:
          Con{Sx.Val.undef{}, Val.blank(rest)}

# the null value of each member (OpConstantNull)
def Val.null(ms: List<&2, Sx.Member>) -> List<&2, Sx.Val>:
  match ms:
    case Nil{}:
      Nil{}
    case Con{Sx.Member{Sx.Ty{_, k}, _}, rest}:
      match k:
        case Sx.Shape.bool{}:
          Con{Sx.Val.bool{False{}}, Val.null(rest)}
        case Sx.Shape.int{False{}, _}:
          Con{Sx.Val.w32{Word.zero(32n)}, Val.null(rest)}
        case Sx.Shape.int{True{}, _}:
          Con{Sx.Val.w64{Word.zero(64n)}, Val.null(rest)}
        case Sx.Shape.float{}:
          Con{Sx.Val.f32{Word.zero(32n)}, Val.null(rest)}
        case Sx.Shape.group{g, of}:
          match g:
            case Sx.Group.vector{n}:
              Con{Sx.Val.parts{List.concat(&2, Sx.Val, List.replicate(List<&2, Sx.Val>, U32.to_nat(n), Val.null(of)))}, Val.null(rest)}
            case Sx.Group.array{n, _}:
              Con{Sx.Val.parts{List.concat(&2, Sx.Val, List.replicate(List<&2, Sx.Val>, U32.to_nat(n), Val.null(of)))}, Val.null(rest)}
            case Sx.Group.runtime{_}:
              Con{Sx.Val.undef{}, Val.null(rest)}
            case Sx.Group.struct{}:
              Con{Sx.Val.parts{Val.null(of)}, Val.null(rest)}
        case _:
          Con{Sx.Val.undef{}, Val.null(rest)}

def Val.first(vs: List<&2, Sx.Val>) -> Sx.Val:
  match vs:
    case Con{v, _}:
      v
    case Nil{}:
      Sx.Val.undef{}

def Val.blank_of(t: Sx.Ty) -> Sx.Val:
  Val.first(Val.blank([Sx.Member{t, None{}}]))

def Val.null_of(t: Sx.Ty) -> Sx.Val:
  Val.first(Val.null([Sx.Member{t, None{}}]))

# the parts of a value that have no parts, in order, then more
def Val.leaves(vs: List<&2, Sx.Val>, more: List<&2, Sx.Val>) -> List<&2, Sx.Val>:
  match vs:
    case Nil{}:
      more
    case Con{Sx.Val.parts{xs}, rest}:
      Val.leaves(xs, Val.leaves(rest, more))
    case Con{v, rest}:
      Con{v, Val.leaves(rest, more)}

type Filled is Data:
  Filled{vs: List<&2, Sx.Val>, rest: List<&2, Sx.Val>}

def Filled.with(v: Sx.Val, r: Filled) -> Filled:
  match r:
    case Filled{vs, rest}:
      Filled{Con{v, vs}, rest}

def Filled.rest(r: Filled) -> List<&2, Sx.Val>:
  match r:
    case Filled{_, rest}:
      rest

def Filled.vals(r: Filled) -> List<&2, Sx.Val>:
  match r:
    case Filled{vs, _}:
      vs

# the values with the leaves ls in place of their own, and the leaves that are left
def Val.fill(vs: List<&2, Sx.Val>, ls: List<&2, Sx.Val>) -> Filled:
  match vs:
    case Nil{}:
      Filled{Nil{}, ls}
    case Con{v, more}:
      match v:
        case Sx.Val.parts{xs}:
          +r = Val.fill(xs, ls)
          Filled.with(Sx.Val.parts{Filled.vals(r)}, Val.fill(more, Filled.rest(r)))
        case v:
          match ls:
            case Con{l, rest}:
              Filled.with(l, Val.fill(more, rest))
            case Nil{}:
              Filled.with(v, Val.fill(more, Nil{}))

# the part at a path (OpCompositeExtract)
def Val.at(path: List<&2, U32>, v: Sx.Val) -> Maybe<&2, Sx.Val>:
  match path:
    case Nil{}:
      Some{v}
    case Con{n, rest}:
      match v:
        case Sx.Val.parts{xs}:
          Maybe.bind(&2, Sx.Val, Sx.Val, List.get(&2, Sx.Val, xs, U32.to_nat(n)), x => Val.at(rest, x))
        case _:
          None{}

def Val.put.parts(+xs: List<&2, Sx.Val>, +n: Nat, x: Maybe<&2, Sx.Val>) -> Maybe<&2, Sx.Val>:
  Maybe.map(&2, Sx.Val, Sx.Val, y => Sx.Val.parts{List.set(&2, Sx.Val, xs, n, y)}, x)

# the value with x in place of its part at a path (OpCompositeInsert)
def Val.put(path: List<&2, U32>, +x: Sx.Val, v: Sx.Val) -> Maybe<&2, Sx.Val>:
  match path:
    case Nil{}:
      Some{x}
    case Con{+n, +rest}:
      match v:
        case Sx.Val.parts{+xs}:
          Val.put.parts(xs, U32.to_nat(n),
            Maybe.bind(&2, Sx.Val, Sx.Val, List.get(&2, Sx.Val, xs, U32.to_nat(n)), y => Val.put(rest, x, y)))
        case _:
          None{}

# Integers
# --------

# whether neither is negative: else OpSRem and OpSMod are undefined in Vulkan without maintenance8
def Int.are_natural(+n: Nat, a: Word(n), b: Word(n)) -> Bool:
  Bool.not(Sd.Word.msb(n, a)) && Bool.not(Sd.Word.msb(n, b))

# an operation on two integers of n bits that gives one (spec 3.3.13, 3.3.14)
def Int.two(+n: Nat, o: Sx.Opc, +a: Word(n), +b: Word(n)) -> Maybe<&2, Word(n)>:
  match o:
    case Sx.Opc.IAdd{}:
      Some{Word.add(n, a, b)}
    case Sx.Opc.ISub{}:
      Some{Word.sub(n, a, b)}
    case Sx.Opc.IMul{}:
      Some{Word.mul(n, a, b)}
    case Sx.Opc.UDiv{}:
      I.Int.div_u(n, a, b)
    case Sx.Opc.SDiv{}:
      I.Int.div_s(n, a, b)
    case Sx.Opc.UMod{}:
      I.Int.rem_u(n, a, b)
    case Sx.Opc.SRem{}:
      Bool.pick(Maybe<&2, Word(n)>, Int.are_natural(n, a, b), I.Int.rem_u(n, a, b), None{})
    case Sx.Opc.SMod{}:
      Bool.pick(Maybe<&2, Word(n)>, Int.are_natural(n, a, b), I.Int.rem_u(n, a, b), None{})
    case Sx.Opc.BitwiseAnd{}:
      Some{Word.and(n, a, b)}
    case Sx.Opc.BitwiseOr{}:
      Some{Word.or(n, a, b)}
    case Sx.Opc.BitwiseXor{}:
      Some{Word.xor(n, a, b)}
    case _:
      None{}

# a comparison of two integers of n bits (spec 3.3.15)
def Int.test(+n: Nat, o: Sx.Opc, a: Word(n), b: Word(n)) -> Maybe<&2, Bool>:
  match o:
    case Sx.Opc.IEqual{}:
      Some{I.Int.is_eq(n, a, b)}
    case Sx.Opc.INotEqual{}:
      Some{I.Int.is_ne(n, a, b)}
    case Sx.Opc.ULessThan{}:
      Some{I.Int.is_lt_u(n, a, b)}
    case Sx.Opc.ULessThanEqual{}:
      Some{I.Int.is_le_u(n, a, b)}
    case Sx.Opc.UGreaterThan{}:
      Some{I.Int.is_gt_u(n, a, b)}
    case Sx.Opc.UGreaterThanEqual{}:
      Some{I.Int.is_ge_u(n, a, b)}
    case Sx.Opc.SLessThan{}:
      Some{I.Int.is_lt_s(n, a, b)}
    case Sx.Opc.SLessThanEqual{}:
      Some{I.Int.is_le_s(n, a, b)}
    case Sx.Opc.SGreaterThan{}:
      Some{I.Int.is_gt_s(n, a, b)}
    case Sx.Opc.SGreaterThanEqual{}:
      Some{I.Int.is_ge_s(n, a, b)}
    case _:
      None{}

def Int.shift.if(+n: Nat, small: Bool, o: Sx.Opc, a: Word(n), +k: Nat) -> Maybe<&2, Word(n)>:
  match small o:
    case True{} Sx.Opc.ShiftLeftLogical{}:
      Some{Sd.Word.shl_by(n, k, a)}
    case True{} Sx.Opc.ShiftRightLogical{}:
      Some{Sd.Word.shr_by(n, k, a)}
    case True{} Sx.Opc.ShiftRightArithmetic{}:
      Some{I.Int.shr_s.go(n, k, a)}
    case _ _:
      None{}

# a shift by k: undefined from the width on
def Int.shift(+n: Nat, o: Sx.Opc, a: Word(n), +k: Nat) -> Maybe<&2, Word(n)>:
  Int.shift.if(n, Nat.is_lt(k, n), o, a, k)

# Floats
# ------
#
# Of 32 bits, where the module asks for all that IEEE 754 says: NaN and the infinities, the sign of zeros, small numbers, and
# rounding to nearest. Which NaN an operation gives, the specs do not say.

def Float.is_nan(w: Word(32n)) -> Bool:
  Fl.Float.Class.is_nan(24n, Fl.Float.classify(23n, 8n, w))

# whether the exponent of w is of a normal number: no zero, small number, infinity or NaN
def Float.is_normal(+w: Word(32n)) -> Bool:
  +e = U32.and(U32{w}, 2139095040)
  Bool.not(U32.is_eq(e, 0)) && Bool.not(U32.is_eq(e, 2139095040))

def Float.two(o: Sx.Opc, +a: Word(32n), +b: Word(32n)) -> Maybe<&2, Sx.Val>:
  match o:
    case Sx.Opc.FAdd{}:
      Some{Sx.Val.f32{F.Float32.add(a, b)}}
    case Sx.Opc.FSub{}:
      Some{Sx.Val.f32{F.Float32.sub(a, b)}}
    case Sx.Opc.FMul{}:
      Some{Sx.Val.f32{F.Float32.mul(a, b)}}
    case Sx.Opc.FOrdEqual{}:
      Some{Sx.Val.bool{Fl.Float.order.is(Fl.Float.order(23n, 8n, a, b), False{}, True{}, False{})}}
    case Sx.Opc.FOrdNotEqual{}:
      Some{Sx.Val.bool{Fl.Float.order.is(Fl.Float.order(23n, 8n, a, b), True{}, False{}, True{})}}
    case Sx.Opc.FOrdLessThan{}:
      Some{Sx.Val.bool{Fl.Float.order.is(Fl.Float.order(23n, 8n, a, b), True{}, False{}, False{})}}
    case Sx.Opc.FOrdLessThanEqual{}:
      Some{Sx.Val.bool{Fl.Float.order.is(Fl.Float.order(23n, 8n, a, b), True{}, True{}, False{})}}
    case Sx.Opc.FOrdGreaterThan{}:
      Some{Sx.Val.bool{Fl.Float.order.is(Fl.Float.order(23n, 8n, a, b), False{}, False{}, True{})}}
    case Sx.Opc.FOrdGreaterThanEqual{}:
      Some{Sx.Val.bool{Fl.Float.order.is(Fl.Float.order(23n, 8n, a, b), False{}, True{}, True{})}}
    # an unordered comparison is so when its opposite, ordered, is not
    case Sx.Opc.FUnordEqual{}:
      Some{Sx.Val.bool{Bool.not(Fl.Float.order.is(Fl.Float.order(23n, 8n, a, b), True{}, False{}, True{}))}}
    case Sx.Opc.FUnordNotEqual{}:
      Some{Sx.Val.bool{Bool.not(Fl.Float.order.is(Fl.Float.order(23n, 8n, a, b), False{}, True{}, False{}))}}
    case Sx.Opc.FUnordLessThan{}:
      Some{Sx.Val.bool{Bool.not(Fl.Float.order.is(Fl.Float.order(23n, 8n, a, b), False{}, True{}, True{}))}}
    case Sx.Opc.FUnordLessThanEqual{}:
      Some{Sx.Val.bool{Bool.not(Fl.Float.order.is(Fl.Float.order(23n, 8n, a, b), False{}, False{}, True{}))}}
    case Sx.Opc.FUnordGreaterThan{}:
      Some{Sx.Val.bool{Bool.not(Fl.Float.order.is(Fl.Float.order(23n, 8n, a, b), True{}, True{}, False{}))}}
    case Sx.Opc.FUnordGreaterThanEqual{}:
      Some{Sx.Val.bool{Bool.not(Fl.Float.order.is(Fl.Float.order(23n, 8n, a, b), True{}, False{}, False{}))}}
    case _:
      None{}

# Without that: the specs let a driver take NaN, an infinity, the sign of a zero and a small number for something else, and round
# as it likes. So the result must be normal and exact, and each operand normal or a zero.

def Float.is_plain(+w: Word(32n)) -> Bool:
  Float.is_normal(w) || U32.is_eq(U32.and(U32{w}, 2147483647), 0)

def Float.sure(+r: Word(32n), exact: Bool) -> Maybe<&2, Sx.Val>:
  Bool.pick(Maybe<&2, Sx.Val>, exact && Float.is_normal(r), Some{Sx.Val.f32{r}}, None{})

def Float.negate(w: Word(32n)) -> Word(32n):
  Word.xor(32n, w, F.Float32.bits(2147483648))

# a sum is exact when each operand is the sum less the other one
def Float.sum(+a: Word(32n), +b: Word(32n), +r: Word(32n)) -> Maybe<&2, Sx.Val>:
  Float.sure(r, I.Int.is_eq(32n, F.Float32.sub(r, a), b) && I.Int.is_eq(32n, F.Float32.sub(r, b), a))

# how many of the bits after the point of w are 0 from the lowest on
def Float.spare(w: Word(32n)) -> Nat:
  Word.to_nat(32n, I.Int.ctz(32n, Word.or(32n, w, F.Float32.bits(8388608))))

# a product has no more bits than its factors have together
def Float.product(+a: Word(32n), +b: Word(32n)) -> Maybe<&2, Sx.Val>:
  Float.sure(F.Float32.mul(a, b), Bool.not(Nat.is_lt(Nat.add(Float.spare(a), Float.spare(b)), 24n)))

def Float.loose(o: Sx.Opc, +a: Word(32n), +b: Word(32n)) -> Maybe<&2, Sx.Val>:
  match o:
    case Sx.Opc.FAdd{}:
      Float.sum(a, b, F.Float32.add(a, b))
    case Sx.Opc.FSub{}:
      Float.sum(a, Float.negate(b), F.Float32.sub(a, b))
    case Sx.Opc.FMul{}:
      Float.product(a, b)
    case o:
      Float.two(o, a, b)

def Float.either(exact: Bool, o: Sx.Opc, +a: Word(32n), +b: Word(32n)) -> Maybe<&2, Sx.Val>:
  match exact:
    case True{}:
      Float.two(o, a, b)
    case False{}:
      Bool.pick(Maybe<&2, Sx.Val>, Float.is_plain(a) && Float.is_plain(b), Float.loose(o, a, b), None{})

# the float r that an integer gives; back: whether r gives that integer again
def Float.from(exact: Bool, back: Bool, r: Word(32n)) -> Maybe<&2, Sx.Val>:
  match exact:
    case True{}:
      Some{Sx.Val.f32{r}}
    case False{}:
      Float.sure(r, back)

# Scalars
# -------

def Val.of_word32(w: Maybe<&2, Word(32n)>) -> Maybe<&2, Sx.Val>:
  Maybe.map(&2, Word(32n), Sx.Val, x => Sx.Val.w32{x}, w)

def Val.of_word64(w: Maybe<&2, Word(64n)>) -> Maybe<&2, Sx.Val>:
  Maybe.map(&2, Word(64n), Sx.Val, x => Sx.Val.w64{x}, w)

def Val.of_bool(b: Maybe<&2, Bool>) -> Maybe<&2, Sx.Val>:
  Maybe.map(&2, Bool, Sx.Val, x => Sx.Val.bool{x}, b)

# the bits of a float that a bitcast gives or takes: it may take NaN, an infinity or the sign of a zero for something else
def Val.cast(w: Word(32n), is_normal: Bool, v: Sx.Val) -> Sx.Val:
  match is_normal:
    case True{}:
      v
    case False{}:
      Sx.Val.undef{}

def Bools.two(o: Sx.Opc, a: Bool, b: Bool) -> Maybe<&2, Sx.Val>:
  match o:
    case Sx.Opc.LogicalAnd{}:
      Some{Sx.Val.bool{Bool.and(a, b)}}
    case Sx.Opc.LogicalOr{}:
      Some{Sx.Val.bool{Bool.or(a, b)}}
    case Sx.Opc.LogicalEqual{}:
      Some{Sx.Val.bool{Bool.not(Bool.xor(a, b))}}
    case Sx.Opc.LogicalNotEqual{}:
      Some{Sx.Val.bool{Bool.xor(a, b)}}
    case _:
      None{}

# one operand; k: the shape of the result
def Scalar.one(o: Sx.Opc, a: Sx.Val, k: Sx.Shape, exact: Bool) -> Maybe<&2, Sx.Val>:
  match o a:
    case Sx.Opc.LogicalNot{} Sx.Val.bool{b}:
      Some{Sx.Val.bool{Bool.not(b)}}
    case Sx.Opc.Not{} Sx.Val.w32{w}:
      Some{Sx.Val.w32{Word.not(32n, w)}}
    case Sx.Opc.Not{} Sx.Val.w64{w}:
      Some{Sx.Val.w64{Word.not(64n, w)}}
    case Sx.Opc.SNegate{} Sx.Val.w32{w}:
      Some{Sx.Val.w32{I.Int.neg(32n, w)}}
    case Sx.Opc.SNegate{} Sx.Val.w64{w}:
      Some{Sx.Val.w64{I.Int.neg(64n, w)}}
    case Sx.Opc.BitCount{} Sx.Val.w32{w}:
      Some{Sx.Val.w32{I.Int.popcnt(32n, w)}}
    case Sx.Opc.UConvert{} Sx.Val.w32{w}:
      Some{Sx.Val.w64{Sd.Word.pad(32n, 32n, w)}}
    case Sx.Opc.UConvert{} Sx.Val.w64{w}:
      Some{Sx.Val.w32{Sd.Word.low(32n, 32n, w)}}
    case Sx.Opc.SConvert{} Sx.Val.w32{w}:
      Some{Sx.Val.w64{Sd.Word.extend(32n, 32n, True{}, w)}}
    case Sx.Opc.SConvert{} Sx.Val.w64{w}:
      Some{Sx.Val.w32{Sd.Word.low(32n, 32n, w)}}
    case Sx.Opc.FNegate{} Sx.Val.f32{+w}:
      Bool.pick(Maybe<&2, Sx.Val>, exact || Float.is_normal(w), Some{Sx.Val.f32{Float.negate(w)}}, None{})
    case Sx.Opc.ConvertUToF{} Sx.Val.w32{+w}:
      Float.from(exact, Maybe.default(&2, Bool, Maybe.map(&2, Word(32n), Bool, x => I.Int.is_eq(32n, x, w),
        Fl.Float.trunc_u(23n, 8n, 32n, Fl.Float.convert_u(23n, 8n, 32n, w))), False{}), Fl.Float.convert_u(23n, 8n, 32n, w))
    case Sx.Opc.ConvertUToF{} Sx.Val.w64{+w}:
      Float.from(exact, Maybe.default(&2, Bool, Maybe.map(&2, Word(64n), Bool, x => I.Int.is_eq(64n, x, w),
        Fl.Float.trunc_u(23n, 8n, 64n, Fl.Float.convert_u(23n, 8n, 64n, w))), False{}), Fl.Float.convert_u(23n, 8n, 64n, w))
    case Sx.Opc.ConvertSToF{} Sx.Val.w32{+w}:
      Float.from(exact, Maybe.default(&2, Bool, Maybe.map(&2, Word(32n), Bool, x => I.Int.is_eq(32n, x, w),
        Fl.Float.trunc_s(23n, 8n, 32n, Fl.Float.convert_s(23n, 8n, 32n, w))), False{}), Fl.Float.convert_s(23n, 8n, 32n, w))
    case Sx.Opc.ConvertSToF{} Sx.Val.w64{+w}:
      Float.from(exact, Maybe.default(&2, Bool, Maybe.map(&2, Word(64n), Bool, x => I.Int.is_eq(64n, x, w),
        Fl.Float.trunc_s(23n, 8n, 64n, Fl.Float.convert_s(23n, 8n, 64n, w))), False{}), Fl.Float.convert_s(23n, 8n, 64n, w))
    case Sx.Opc.ConvertFToU{} Sx.Val.f32{+w}:
      match k:
        case Sx.Shape.int{False{}, _}:
          Bool.pick(Maybe<&2, Sx.Val>, exact || Float.is_normal(w), Val.of_word32(Fl.Float.trunc_u(23n, 8n, 32n, w)), None{})
        case Sx.Shape.int{True{}, _}:
          Bool.pick(Maybe<&2, Sx.Val>, exact || Float.is_normal(w), Val.of_word64(Fl.Float.trunc_u(23n, 8n, 64n, w)), None{})
        case _:
          None{}
    case Sx.Opc.ConvertFToS{} Sx.Val.f32{+w}:
      match k:
        case Sx.Shape.int{False{}, _}:
          Bool.pick(Maybe<&2, Sx.Val>, exact || Float.is_normal(w), Val.of_word32(Fl.Float.trunc_s(23n, 8n, 32n, w)), None{})
        case Sx.Shape.int{True{}, _}:
          Bool.pick(Maybe<&2, Sx.Val>, exact || Float.is_normal(w), Val.of_word64(Fl.Float.trunc_s(23n, 8n, 64n, w)), None{})
        case _:
          None{}
    case Sx.Opc.Bitcast{} Sx.Val.w32{+w}:
      match k:
        case Sx.Shape.float{}:
          Some{Val.cast(w, exact || Float.is_normal(w), Sx.Val.f32{w})}
        case _:
          Some{Sx.Val.w32{w}}
    case _ _:
      None{}

def Scalar.two(o: Sx.Opc, exact: Bool, a: Sx.Val, b: Sx.Val) -> Maybe<&2, Sx.Val>:
  match a b:
    case Sx.Val.w32{+x} Sx.Val.w32{+y}:
      +op = o
      Maybe.or(&2, Sx.Val, Val.of_word32(Int.two(32n, op, x, y)), Maybe.or(&2, Sx.Val, Val.of_bool(Int.test(32n, op, x, y)),
        Val.of_word32(Int.shift(32n, op, x, Word.to_nat(32n, y)))))
    case Sx.Val.w64{+x} Sx.Val.w64{+y}:
      +op = o
      Maybe.or(&2, Sx.Val, Val.of_word64(Int.two(64n, op, x, y)), Maybe.or(&2, Sx.Val, Val.of_bool(Int.test(64n, op, x, y)),
        Val.of_word64(Int.shift(64n, op, x, U32.to_nat(U32{Sd.Word.low(32n, 32n, y)})))))
    case Sx.Val.w32{x} Sx.Val.w64{y}:
      Val.of_word32(Int.shift(32n, o, x, U32.to_nat(U32{Sd.Word.low(32n, 32n, y)})))
    case Sx.Val.w64{x} Sx.Val.w32{y}:
      Val.of_word64(Int.shift(64n, o, x, Word.to_nat(32n, y)))
    case Sx.Val.f32{x} Sx.Val.f32{y}:
      Float.either(exact, o, x, y)
    case Sx.Val.bool{x} Sx.Val.bool{y}:
      Bools.two(o, x, y)
    case _ _:
      None{}

# Whole values
# ------------

def Val.parts_of(v: Sx.Val) -> List<&2, Sx.Val>:
  match v:
    case Sx.Val.parts{xs}:
      xs
    case _:
      Nil{}

def Val.cons(v: Maybe<&2, Sx.Val>, vs: Maybe<&2, List<&2, Sx.Val>>) -> Maybe<&2, List<&2, Sx.Val>>:
  match v vs:
    case Some{x} Some{xs}:
      Some{Con{x, xs}}
    case _ _:
      None{}

def Val.group(vs: Maybe<&2, List<&2, Sx.Val>>) -> Maybe<&2, Sx.Val>:
  Maybe.map(&2, List<&2, Sx.Val>, Sx.Val, xs => Sx.Val.parts{xs}, vs)

# the shape of each part of a vector, else the shape
def Shape.part(+k: Sx.Shape) -> Sx.Shape:
  match k:
    case Sx.Shape.group{Sx.Group.vector{_}, Con{Sx.Member{Sx.Ty{_, p}, _}, _}}:
      p
    case k:
      k

def Vals.one(vs: List<&2, Sx.Val>, +o: Sx.Opc, +k: Sx.Shape, +exact: Bool) -> Maybe<&2, List<&2, Sx.Val>>:
  match vs:
    case Nil{}:
      Some{Nil{}}
    case Con{v, rest}:
      Val.cons(Scalar.one(o, v, k, exact), Vals.one(rest, o, k, exact))

def Vals.two(xs: List<&2, Sx.Val>, ys: List<&2, Sx.Val>, +o: Sx.Opc, +exact: Bool) -> Maybe<&2, List<&2, Sx.Val>>:
  match xs ys:
    case Nil{} Nil{}:
      Some{Nil{}}
    case Con{x, xr} Con{y, yr}:
      Val.cons(Scalar.two(o, exact, x, y), Vals.two(xr, yr, o, exact))
    case _ _:
      None{}

# the parts of xs or ys that cs choose (OpSelect)
def Vals.select(cs: List<&2, Sx.Val>, xs: List<&2, Sx.Val>, ys: List<&2, Sx.Val>) -> Maybe<&2, List<&2, Sx.Val>>:
  match cs xs ys:
    case Nil{} Nil{} Nil{}:
      Some{Nil{}}
    case Con{Sx.Val.bool{c}, cr} Con{x, xr} Con{y, yr}:
      Val.cons(Some{Bool.pick(Sx.Val, c, x, y)}, Vals.select(cr, xr, yr))
    case _ _ _:
      None{}

# the parts of vs with these numbers; the number of all ones chooses none (OpVectorShuffle)
def Vals.shuffle(ns: List<&2, U32>, +vs: List<&2, Sx.Val>) -> Maybe<&2, List<&2, Sx.Val>>:
  match ns:
    case Nil{}:
      Some{Nil{}}
    case Con{+n, rest}:
      Val.cons(Bool.pick(Maybe<&2, Sx.Val>, U32.is_eq(n, 4294967295), Some{Sx.Val.undef{}},
        Bool.pick(Maybe<&2, Sx.Val>, U32.is_lt(n, 64), List.get(&2, Sx.Val, vs, U32.to_nat(n)), None{})), Vals.shuffle(rest, vs))

# the values with the parts of each vector in its place (OpCompositeConstruct of a vector)
def Vals.flat(vs: List<&2, Sx.Val>) -> List<&2, Sx.Val>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{Sx.Val.parts{xs}, rest}:
      List.append(&2, Sx.Val, xs, Vals.flat(rest))
    case Con{v, rest}:
      Con{v, Vals.flat(rest)}

def Val.construct(k: Sx.Shape, vs: List<&2, Sx.Val>) -> Sx.Val:
  match k:
    case Sx.Shape.group{Sx.Group.vector{_}, _}:
      Sx.Val.parts{Vals.flat(vs)}
    case _:
      Sx.Val.parts{vs}

# the 32-bit halves of the parts, the lower one first; and the parts of 64 bits, or the floats, that such halves make
def Vals.halves(vs: List<&2, Sx.Val>) -> List<&2, Sx.Val>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{Sx.Val.w64{+w}, rest}:
      Con{Sx.Val.w32{Sd.Word.low(32n, 32n, w)}, Con{Sx.Val.w32{Sd.Word.high(32n, 32n, w)}, Vals.halves(rest)}}
    case Con{Sx.Val.f32{+w}, rest}:
      Con{Val.cast(w, Float.is_normal(w), Sx.Val.w32{w}), Vals.halves(rest)}
    case Con{v, rest}:
      Con{v, Vals.halves(rest)}

def Vals.wide(vs: List<&2, Sx.Val>) -> Maybe<&2, List<&2, Sx.Val>>:
  match vs:
    case Nil{}:
      Some{Nil{}}
    case Con{Sx.Val.w32{lo}, Con{Sx.Val.w32{hi}, rest}}:
      Val.cons(Some{Sx.Val.w64{Sd.Word.cat(32n, 32n, lo, hi)}}, Vals.wide(rest))
    case _:
      None{}

def Vals.one_or_all(+vs: List<&2, Sx.Val>, is_vector: Bool) -> Sx.Val:
  match is_vector:
    case True{}:
      Sx.Val.parts{vs}
    case False{}:
      Val.first(vs)

def Shape.is_vector(k: Sx.Shape) -> Bool:
  match k:
    case Sx.Shape.group{_, _}:
      True{}
    case _:
      False{}

# the same bits, lowest first, as another type
def Vals.bitcast(p: Sx.Shape, vs: List<&2, Sx.Val>, exact: Bool) -> Maybe<&2, List<&2, Sx.Val>>:
  match p:
    case Sx.Shape.int{True{}, _}:
      Vals.wide(vs)
    case p:
      Vals.one(vs, Sx.Opc.Bitcast{}, p, exact)

def Val.bitcast(+k: Sx.Shape, v: Sx.Val, exact: Bool) -> Maybe<&2, Sx.Val>:
  Maybe.map(&2, List<&2, Sx.Val>, Sx.Val, vs => Vals.one_or_all(vs, Shape.is_vector(k)),
    Vals.bitcast(Shape.part(k), Vals.halves(Val.leaves([v], Nil{})), exact))

# the result, of type t, of an instruction with these operands and numbers
def Val.apply(o: Sx.Opc, vs: List<&2, Sx.Val>, ns: List<&2, U32>, t: Sx.Ty, exact: Bool) -> Maybe<&2, Sx.Val>:
  match o vs:
    case Sx.Opc.Undef{} Nil{}:
      Some{Val.blank_of(t)}
    case Sx.Opc.Bitcast{} Con{v, Nil{}}:
      Val.bitcast(Sx.Ty.shape(t), v, exact)
    case Sx.Opc.CopyObject{} Con{v, Nil{}}:
      Some{v}
    case Sx.Opc.CompositeConstruct{} vs:
      Some{Val.construct(Sx.Ty.shape(t), vs)}
    case Sx.Opc.CompositeExtract{} Con{v, Nil{}}:
      Val.at(ns, v)
    case Sx.Opc.CompositeInsert{} Con{x, Con{v, Nil{}}}:
      Val.put(ns, x, v)
    case Sx.Opc.VectorShuffle{} Con{Sx.Val.parts{xs}, Con{Sx.Val.parts{ys}, Nil{}}}:
      Val.group(Vals.shuffle(ns, List.append(&2, Sx.Val, xs, ys)))
    case Sx.Opc.Select{} Con{Sx.Val.bool{c}, Con{x, Con{y, Nil{}}}}:
      Some{Bool.pick(Sx.Val, c, x, y)}
    case Sx.Opc.Select{} Con{Sx.Val.parts{cs}, Con{Sx.Val.parts{xs}, Con{Sx.Val.parts{ys}, Nil{}}}}:
      Val.group(Vals.select(cs, xs, ys))
    case o Con{Sx.Val.parts{xs}, Nil{}}:
      Val.group(Vals.one(xs, o, Shape.part(Sx.Ty.shape(t)), exact))
    case o Con{Sx.Val.parts{xs}, Con{Sx.Val.parts{ys}, Nil{}}}:
      Val.group(Vals.two(xs, ys, o, exact))
    case o Con{x, Nil{}}:
      Scalar.one(o, x, Sx.Ty.shape(t), exact)
    case o Con{x, Con{y, Nil{}}}:
      Scalar.two(o, exact, x, y)
    case _ _:
      None{}
