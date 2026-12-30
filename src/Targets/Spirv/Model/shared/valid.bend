import Base
import ../../../../Shared/shared.bend as Sd
import ./shared/syntax.bend as Sx
import ./shared/tree.bend as Tr
import ./value.bend as Vl
import ./decode.bend as De
import ./lane.bend as Ln

# Validity
# ========
#
# Module.is_valid: whether a module keeps the rules of the specs. A driver may do anything with one that breaks them, so our
# compiler must write none. The rules here are narrower than those of the specs, which keeps them short: they ask for the forms
# that our compiler writes.

def Maybe.holds(m: Maybe<&2, Bool>) -> Bool:
  Maybe.default(&2, Bool, m, False{})

def Shape.is_void(k: Sx.Shape) -> Bool:
  match k:
    case Sx.Shape.void{}:
      True{}
    case _:
      False{}

# whether a pointer may point at it
def Shape.is_target(k: Sx.Shape) -> Bool:
  match k:
    case Sx.Shape.void{}:
      False{}
    case Sx.Shape.pointer{_, _}:
      False{}
    case Sx.Shape.function{_, _}:
      False{}
    case _:
      True{}

def Group.is_plain(g: Sx.Group) -> Bool:
  match g:
    case Sx.Group.runtime{_}:
      False{}
    case Sx.Group.array{_, Some{_}}:
      False{}
    case _:
      True{}

# Types
# -----

def Tys.are_eq.go(xs: List<&2, Sx.Ty>, ys: List<&2, Sx.Ty>, ok: Bool) -> Bool:
  match xs ys ok:
    case _ _ False{}: False{}
    case Nil{} Nil{} True{}: True{}
    case Con{x, xr} Con{y, yr} True{}: Tys.are_eq.go(xr, yr, Sx.Ty.is_eq(x, y))
    case _ _ True{}: False{}

def Tys.are_eq(xs: List<&2, Sx.Ty>, ys: List<&2, Sx.Ty>) -> Bool:
  Tys.are_eq.go(xs, ys, True{})

# what a number is, whatever its sign: 0 a Bool, 1 an integer of 32 bits, 2 one of 64, 3 a float, 4 no number
def Shape.scalar(k: Sx.Shape) -> U32:
  match k:
    case Sx.Shape.bool{}:
      0
    case Sx.Shape.int{False{}, _}:
      1
    case Sx.Shape.int{True{}, _}:
      2
    case Sx.Shape.float{}:
      3
    case _:
      4

# a number, or a vector of n: what each part is; n is 1 for a number alone
type Form is Data:
  Form{s: U32, n: U32}

def Ty.form(t: Sx.Ty) -> Form:
  match t:
    case Sx.Ty{_, k}:
      match k:
        case Sx.Shape.group{Sx.Group.vector{n}, ms}:
          Form{Shape.scalar(Ln.Member.shape(ms)), n}
        case k:
          Form{Shape.scalar(k), 1}

def Form.is_eq(a: Form, b: Form) -> Bool:
  match a b:
    case Form{x, n} Form{y, m}:
      U32.is_eq(x, y) && U32.is_eq(n, m)

def Form.count(a: Form) -> U32:
  match a:
    case Form{_, n}:
      n

def Form.part(a: Form) -> U32:
  match a:
    case Form{s, _}:
      s

def Form.is_int(a: Form) -> Bool:
  match a:
    case Form{+s, _}:
      U32.is_eq(s, 1) || U32.is_eq(s, 2)

def Form.is_float(a: Form) -> Bool:
  U32.is_eq(Form.part(a), 3)

def Form.is_bool(a: Form) -> Bool:
  U32.is_eq(Form.part(a), 0)

def Form.is_number(a: Form) -> Bool:
  U32.is_lt(Form.part(a), 4)

# how many words of 32 bits
def Form.words(a: Form) -> U32:
  match a:
    case Form{s, +n}:
      Bool.pick(U32, U32.is_eq(s, 2), U32.add(n, n), n)

def Shape.is_unsigned(k: Sx.Shape) -> Bool:
  match k:
    case Sx.Shape.int{_, s}:
      Bool.not(s)
    case _:
      False{}

# whether each part is an integer without a sign
def Ty.is_unsigned(t: Sx.Ty) -> Bool:
  Shape.is_unsigned(Vl.Shape.part(Sx.Ty.shape(t)))

# whether a value of the type can be in a variable, a result or an operand: it has a number, or parts that have
def Ty.is_data(t: Sx.Ty) -> Bool:
  match t:
    case Sx.Ty{_, k}:
      match k:
        case Sx.Shape.group{g, _}:
          match g:
            case Sx.Group.runtime{_}:
              False{}
            case _:
              True{}
        case k:
          U32.is_lt(Shape.scalar(k), 4)

def Ty.is_result(+t: Sx.Ty) -> Bool:
  Ty.is_data(t) || Shape.is_void(Sx.Ty.shape(t))

def Tys.are_data.go(ts: List<&2, Sx.Ty>, ok: Bool) -> Bool:
  match ts ok:
    case _ False{}: False{}
    case Nil{} True{}: True{}
    case Con{t, rest} True{}: Tys.are_data.go(rest, Ty.is_data(t))

def Tys.are_data(ts: List<&2, Sx.Ty>) -> Bool:
  Tys.are_data.go(ts, True{})

# the members of a group are data; a struct may end with a runtime array
def Members.are_data.go(ms: List<&2, Sx.Member>, is_struct: Bool, ok: Bool) -> Bool:
  match ms is_struct ok:
    case _ _ False{}: False{}
    case Nil{} _ True{}: True{}
    case Con{Sx.Member{Sx.Ty{_, Sx.Shape.group{Sx.Group.runtime{_}, _}}, _}, Nil{}} True{} True{}: True{}
    case Con{Sx.Member{t, _}, rest} +b True{}: Members.are_data.go(rest, b, Ty.is_data(t))

def Members.are_data(ms: List<&2, Sx.Member>, is_struct: Bool) -> Bool:
  Members.are_data.go(ms, is_struct, True{})

def Storage.is_buffer(s: Sx.Storage) -> Bool:
  match s:
    case Sx.Storage.buffer{}:
      True{}
    case _:
      False{}

# whether no part has a place that a decoration gives, and none is a runtime array: so it may be in a variable of a lane
def Layout.is_plain(ms: List<&2, Sx.Member>) -> Bool:
  match ms:
    case Nil{}:
      True{}
    case Con{Sx.Member{Sx.Ty{_, k}, o}, rest}:
      match k:
        case Sx.Shape.group{g, of}:
          Maybe.is_none(&2, U32, o) && Group.is_plain(g) && Layout.is_plain(of) && Layout.is_plain(rest)
        case k:
          Maybe.is_none(&2, U32, o) && U32.is_lt(Shape.scalar(k), 4) && Layout.is_plain(rest)

# whether the type is well formed, given that those it names are. A struct that ends with a runtime array is a member of nothing:
# only a pointer names it, which Layout.is_plain and Layout.is_buffer see to
def Ty.is_formed(t: Sx.Ty) -> Bool:
  match t:
    case Sx.Ty{_, k}:
      match k:
        case Sx.Shape.group{g, +ms}:
          match g:
            case Sx.Group.vector{+n}:
              U32.is_lt(1, n) && U32.is_lt(n, 5) && U32.is_lt(Shape.scalar(Ln.Member.shape(ms)), 4)
            case Sx.Group.array{+n, _}:
              U32.is_lt(0, n) && U32.is_lt(n, 2147483648) && Members.are_data(ms, False{})
            case Sx.Group.runtime{_}:
              Members.are_data(ms, False{})
            case Sx.Group.struct{}:
              Bool.not(List.is_empty(&2, Sx.Member, ms)) && Members.are_data(ms, True{})
        case Sx.Shape.function{out, ins}:
          Ty.is_result(out) && Tys.are_data(ins)
        case Sx.Shape.pointer{s, +of}:
          Shape.is_target(Sx.Ty.shape(of)) && (Storage.is_buffer(s) || Layout.is_plain([Sx.Member{of, None{}}]))
        case _:
          True{}

# Layout
# ------

# how a type lies in a buffer: how many bytes it has, by which number its place must divide, and whether its parts keep the
# rules of storage buffers (Vulkan, Offset and Stride Assignment)
type Lie is Data:
  Lie{size: U32, align: U32, ok: Bool}

def U32.most(+a: U32, +b: U32) -> U32:
  Bool.pick(U32, U32.is_lt(a, b), b, a)

# whether the power of two m divides n
def U32.divides(m: U32, n: U32) -> Bool:
  U32.is_eq(U32.and(n, U32.sub(m, 1)), 0)

def Lie.times(l: Lie, n: U32, s: Maybe<&2, U32>) -> Lie:
  match l s:
    case Lie{z, +a, ok} Some{+t}:
      Lie{U32.mul(n, t), a, ok && U32.is_lt(0, t) && U32.divides(a, t) && Bool.not(U32.is_lt(t, z))}
    case Lie{z, a, _} None{}:
      Lie{z, a, False{}}

def Lie.vector(l: Lie, +n: U32) -> Lie:
  match l:
    case Lie{+z, _, ok}:
      Lie{U32.mul(n, z), U32.mul(z, Bool.pick(U32, U32.is_eq(n, 2), 2, 4)), ok}

# the members of a struct from the byte end on, each after the one before; l: what is known of those before
def Lie.member(l: Lie, m: Lie, o: Maybe<&2, U32>) -> Lie:
  match l m o:
    case Lie{+end, a, ok} Lie{+z, +b, ok2} Some{+at}:
      Lie{U32.add(at, z), U32.most(a, b), ok && ok2 && U32.divides(b, at) && Bool.not(U32.is_lt(at, end)) && U32.is_lt(at, 1073741824) && U32.is_lt(z, 1073741824)}
    case Lie{z, a, _} _ None{}:
      Lie{z, a, False{}}

# the size of a struct is a multiple of its alignment
def Lie.closed(l: Lie) -> Lie:
  match l:
    case Lie{z, +a, ok}:
      Lie{U32.and(U32.add(z, U32.sub(a, 1)), U32.sub(0, a)), a, ok}

def Lie.scalar(k: U32) -> Lie:
  match k:
    case 1:
      Lie{4, 4, True{}}
    case 2:
      Lie{8, 8, True{}}
    case 3:
      Lie{4, 4, True{}}
    case _:
      Lie{4, 4, False{}}

def Lie.next(in: Bool, l: Lie, m: Lie, o: Maybe<&2, U32>) -> Lie:
  match in:
    case True{}:
      Lie.member(l, m, o)
    case False{}:
      m

# in: whether the members are those of a struct, whose offsets count; else there is one, and the result is how it lies
def Layout.lie(ms: List<&2, Sx.Member>, +in: Bool, +l: Lie) -> Lie:
  match ms:
    case Nil{}:
      l
    case Con{Sx.Member{Sx.Ty{_, k}, o}, rest}:
      match k:
        case Sx.Shape.group{g, of}:
          match g:
            case Sx.Group.vector{n}:
              Layout.lie(rest, in, Lie.next(in, l, Lie.vector(Layout.lie(of, False{}, Lie{0, 1, True{}}), n), o))
            case Sx.Group.array{n, s}:
              Layout.lie(rest, in, Lie.next(in, l, Lie.times(Layout.lie(of, False{}, Lie{0, 1, True{}}), n, s), o))
            case Sx.Group.runtime{s}:
              Layout.lie(rest, in, Lie.next(in, l, Lie.times(Layout.lie(of, False{}, Lie{0, 1, True{}}), 1, s), o))
            case Sx.Group.struct{}:
              Layout.lie(rest, in, Lie.next(in, l, Lie.closed(Layout.lie(of, True{}, Lie{0, 1, True{}})), o))
        case k:
          Layout.lie(rest, in, Lie.next(in, l, Lie.scalar(Shape.scalar(k)), o))

# whether a buffer may have the type: a struct whose layout keeps the rules
def Lie.is_ok(l: Lie) -> Bool:
  match l:
    case Lie{_, _, ok}:
      ok

def Layout.is_buffer(t: Sx.Ty) -> Bool:
  match t:
    case Sx.Ty{_, Sx.Shape.group{Sx.Group.struct{}, ms}}:
      Lie.is_ok(Layout.lie(ms, True{}, Lie{0, 1, True{}}))
    case _:
      False{}

# Instructions
# ------------

# the types of the ids that an instruction may use at its place: those of the module, and those that lie before it on every way
# to it
def Env.type(vs: Tr.Tree<Sx.Ty>, id: U32) -> Maybe<&2, Sx.Ty>:
  Tr.Tree.get(Sx.Ty, vs, id)

def Env.types(ids: List<&2, U32>, +vs: Tr.Tree<Sx.Ty>) -> Maybe<&2, List<&2, Sx.Ty>>:
  match ids:
    case Nil{}:
      Some{Nil{}}
    case Con{x, rest}:
      Maybe.bind(&2, Sx.Ty, List<&2, Sx.Ty>, Env.type(vs, x),
        t => Maybe.map(&2, List<&2, Sx.Ty>, List<&2, Sx.Ty>, ts => Con{t, ts}, Env.types(rest, vs)))

# the type at a path of numbers (OpCompositeExtract, OpCompositeInsert)
def Ty.part(t: Sx.Ty, +n: U32) -> Maybe<&2, Sx.Ty>:
  match t:
    case Sx.Ty{_, Sx.Shape.group{g, ms}}:
      match g ms:
        case Sx.Group.struct{} ms:
          Bool.pick(Maybe<&2, Sx.Ty>, U32.is_lt(n, 16384), Maybe.map(&2, Sx.Member, Sx.Ty, m => Sx.Member.type(m), List.get(&2, Sx.Member, ms, U32.to_nat(n))), None{})
        case Sx.Group.vector{c} Con{m, _}:
          Bool.pick(Maybe<&2, Sx.Ty>, U32.is_lt(n, c), Some{Sx.Member.type(m)}, None{})
        case Sx.Group.array{c, _} Con{m, _}:
          Bool.pick(Maybe<&2, Sx.Ty>, U32.is_lt(n, c), Some{Sx.Member.type(m)}, None{})
        case _ _:
          None{}
    case _:
      None{}

def Ty.path(ns: List<&2, U32>, t: Sx.Ty) -> Maybe<&2, Sx.Ty>:
  match ns:
    case Nil{}:
      Some{t}
    case Con{n, rest}:
      Maybe.bind(&2, Sx.Ty, Sx.Ty, Ty.part(t, n), p => Ty.path(rest, p))

def Ty.has_part(+ns: List<&2, U32>, t: Sx.Ty, +p: Sx.Ty) -> Bool:
  Bool.not(List.is_empty(&2, U32, ns)) && Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, q => Sx.Ty.is_eq(q, p), Ty.path(ns, t)))

# whether the values are those that make one of the type t: a vector here takes numbers alone
def Members.take.go(ms: List<&2, Sx.Member>, ts: List<&2, Sx.Ty>, ok: Bool) -> Bool:
  match ms ts ok:
    case _ _ False{}: False{}
    case Nil{} Nil{} True{}: True{}
    case Con{m, mr} Con{t, tr} True{}: Members.take.go(mr, tr, Sx.Ty.is_eq(Sx.Member.type(m), t))
    case _ _ True{}: False{}

def Members.take(ms: List<&2, Sx.Member>, ts: List<&2, Sx.Ty>) -> Bool:
  Members.take.go(ms, ts, True{})

def Tys.count.go(ts: List<&2, Sx.Ty>, ok: Bool, +t: Sx.Ty, n: U32) -> Maybe<&2, U32>:
  match ts ok:
    case _ False{}: None{}
    case Nil{} True{}: Some{n}
    case Con{x, rest} True{}: Tys.count.go(rest, Sx.Ty.is_eq(x, t), t, U32.inc(n))

def Tys.count(ts: List<&2, Sx.Ty>, +t: Sx.Ty, n: U32) -> Maybe<&2, U32>:
  Tys.count.go(ts, True{}, t, n)

def Tys.are(ts: List<&2, Sx.Ty>, m: Sx.Member, +n: U32) -> Bool:
  Maybe.holds(Maybe.map(&2, U32, Bool, k => U32.is_eq(k, n), Tys.count(ts, Sx.Member.type(m), 0)))

def Ty.takes(t: Sx.Ty, ts: List<&2, Sx.Ty>) -> Bool:
  match t:
    case Sx.Ty{_, Sx.Shape.group{g, ms}}:
      match g ms:
        case Sx.Group.struct{} ms:
          Members.take(ms, ts)
        case Sx.Group.vector{n} Con{m, _}:
          Tys.are(ts, m, n)
        case Sx.Group.array{n, _} Con{m, _}:
          Tys.are(ts, m, n)
        case _ _:
          False{}
    case _:
      False{}

def Ty.is_formed_like(a: Sx.Ty, b: Sx.Ty) -> Bool:
  Form.is_eq(Ty.form(a), Ty.form(b))

def Numbers.below.go(ns: List<&2, U32>, ok: Bool, +m: U32) -> Bool:
  match ns ok:
    case _ False{}: False{}
    case Nil{} True{}: True{}
    case Con{n, rest} True{}: Numbers.below.go(rest, U32.is_lt(n, m), m)

def Numbers.below(ns: List<&2, U32>, +m: U32) -> Bool:
  Numbers.below.go(ns, True{}, m)

# an instruction that depends on its operands alone, of these types, by its kind
type Rule is Data:
  # integers like the result
  Rule.ints{}
  # integers without a sign, like the result
  Rule.unsigned{}
  Rule.shift{}
  Rule.bools{}
  Rule.floats{}
  # a comparison of integers, or of floats
  Rule.int_test{}
  Rule.float_test{}
  Rule.from_float{}
  Rule.to_float{}
  Rule.resize{}
  Rule.other{}

def Rule.of(o: Sx.Opc) -> Rule:
  match o:
    case Sx.Opc.SNegate{}:
      Rule.ints{}
    case Sx.Opc.Not{}:
      Rule.ints{}
    case Sx.Opc.IAdd{}:
      Rule.ints{}
    case Sx.Opc.ISub{}:
      Rule.ints{}
    case Sx.Opc.IMul{}:
      Rule.ints{}
    case Sx.Opc.SDiv{}:
      Rule.ints{}
    case Sx.Opc.SRem{}:
      Rule.ints{}
    case Sx.Opc.SMod{}:
      Rule.ints{}
    case Sx.Opc.BitwiseOr{}:
      Rule.ints{}
    case Sx.Opc.BitwiseXor{}:
      Rule.ints{}
    case Sx.Opc.BitwiseAnd{}:
      Rule.ints{}
    case Sx.Opc.UDiv{}:
      Rule.unsigned{}
    case Sx.Opc.UMod{}:
      Rule.unsigned{}
    case Sx.Opc.ShiftRightLogical{}:
      Rule.shift{}
    case Sx.Opc.ShiftRightArithmetic{}:
      Rule.shift{}
    case Sx.Opc.ShiftLeftLogical{}:
      Rule.shift{}
    case Sx.Opc.LogicalEqual{}:
      Rule.bools{}
    case Sx.Opc.LogicalNotEqual{}:
      Rule.bools{}
    case Sx.Opc.LogicalOr{}:
      Rule.bools{}
    case Sx.Opc.LogicalAnd{}:
      Rule.bools{}
    case Sx.Opc.LogicalNot{}:
      Rule.bools{}
    case Sx.Opc.FNegate{}:
      Rule.floats{}
    case Sx.Opc.FAdd{}:
      Rule.floats{}
    case Sx.Opc.FSub{}:
      Rule.floats{}
    case Sx.Opc.FMul{}:
      Rule.floats{}
    case Sx.Opc.IEqual{}:
      Rule.int_test{}
    case Sx.Opc.INotEqual{}:
      Rule.int_test{}
    case Sx.Opc.UGreaterThan{}:
      Rule.int_test{}
    case Sx.Opc.SGreaterThan{}:
      Rule.int_test{}
    case Sx.Opc.UGreaterThanEqual{}:
      Rule.int_test{}
    case Sx.Opc.SGreaterThanEqual{}:
      Rule.int_test{}
    case Sx.Opc.ULessThan{}:
      Rule.int_test{}
    case Sx.Opc.SLessThan{}:
      Rule.int_test{}
    case Sx.Opc.ULessThanEqual{}:
      Rule.int_test{}
    case Sx.Opc.SLessThanEqual{}:
      Rule.int_test{}
    case Sx.Opc.FOrdEqual{}:
      Rule.float_test{}
    case Sx.Opc.FUnordEqual{}:
      Rule.float_test{}
    case Sx.Opc.FOrdNotEqual{}:
      Rule.float_test{}
    case Sx.Opc.FUnordNotEqual{}:
      Rule.float_test{}
    case Sx.Opc.FOrdLessThan{}:
      Rule.float_test{}
    case Sx.Opc.FUnordLessThan{}:
      Rule.float_test{}
    case Sx.Opc.FOrdGreaterThan{}:
      Rule.float_test{}
    case Sx.Opc.FUnordGreaterThan{}:
      Rule.float_test{}
    case Sx.Opc.FOrdLessThanEqual{}:
      Rule.float_test{}
    case Sx.Opc.FUnordLessThanEqual{}:
      Rule.float_test{}
    case Sx.Opc.FOrdGreaterThanEqual{}:
      Rule.float_test{}
    case Sx.Opc.FUnordGreaterThanEqual{}:
      Rule.float_test{}
    case Sx.Opc.ConvertFToU{}:
      Rule.from_float{}
    case Sx.Opc.ConvertFToS{}:
      Rule.from_float{}
    case Sx.Opc.ConvertSToF{}:
      Rule.to_float{}
    case Sx.Opc.ConvertUToF{}:
      Rule.to_float{}
    case Sx.Opc.UConvert{}:
      Rule.resize{}
    case Sx.Opc.SConvert{}:
      Rule.resize{}
    case _:
      Rule.other{}

def Vector.shuffles(+a: Sx.Ty, +b: Sx.Ty, +t: Sx.Ty, +ns: List<&2, U32>) -> Bool:
  U32.is_lt(1, Form.count(Ty.form(a))) && U32.is_lt(1, Form.count(Ty.form(b))) && U32.is_lt(1, Form.count(Ty.form(t)))
    && Maybe.holds(Maybe.bind(&2, Sx.Ty, Bool, Ty.part(t, 0), +p => Some{Ty.has_part([0], a, p) && Ty.has_part([0], b, p)}))
    && Nat.is_eq(List.length(&2, U32, ns), U32.to_nat(Form.count(Ty.form(t))))
    && Numbers.below(ns, U32.add(Form.count(Ty.form(a)), Form.count(Ty.form(b))))

def Ty.selects(+c: Sx.Ty, +a: Sx.Ty, +b: Sx.Ty, +t: Sx.Ty) -> Bool:
  Sx.Ty.is_eq(a, t) && Sx.Ty.is_eq(b, t) && Form.is_number(Ty.form(t)) && Form.is_eq(Ty.form(c), Form{0, Form.count(Ty.form(t))})

def Pure.other(o: Sx.Opc, ts: List<&2, Sx.Ty>, +ns: List<&2, U32>, +t: Sx.Ty) -> Bool:
  match o ts:
    case Sx.Opc.Undef{} Nil{}:
      Ty.is_data(t)
    case Sx.Opc.CopyObject{} Con{a, Nil{}}:
      Sx.Ty.is_eq(a, t) && Ty.is_data(t)
    case Sx.Opc.BitCount{} Con{+a, Nil{}}:
      Ty.is_formed_like(a, t) && U32.is_eq(Form.part(Ty.form(a)), 1)
    case Sx.Opc.Bitcast{} Con{+a, Nil{}}:
      U32.is_eq(Form.words(Ty.form(a)), Form.words(Ty.form(t))) && Form.is_number(Ty.form(a)) && Form.is_number(Ty.form(t))
        && Bool.not(Form.is_bool(Ty.form(a))) && Bool.not(Form.is_bool(Ty.form(t))) && Bool.not(Sx.Ty.is_eq(a, t))
    case Sx.Opc.Select{} Con{c, Con{a, Con{b, Nil{}}}}:
      Ty.selects(c, a, b, t)
    case Sx.Opc.CompositeExtract{} Con{a, Nil{}}:
      Ty.has_part(ns, a, t)
    case Sx.Opc.CompositeInsert{} Con{x, Con{+a, Nil{}}}:
      Sx.Ty.is_eq(a, t) && Ty.has_part(ns, a, x)
    case Sx.Opc.CompositeConstruct{} ts:
      Ty.takes(t, ts)
    case Sx.Opc.VectorShuffle{} Con{a, Con{b, Nil{}}}:
      Vector.shuffles(a, b, t, ns)
    case _ _:
      False{}

# whether an instruction with one operand, or with two, keeps its rule. unsigned: whether it has the sign that it must have
def Rule.keeps_one(r: Rule, +a: Form, +t: Form, unsigned: Bool) -> Bool:
  match r:
    case Rule.ints{}:
      Form.is_int(t) && Form.is_eq(a, t)
    case Rule.bools{}:
      Form.is_bool(t) && Form.is_eq(a, t)
    case Rule.floats{}:
      Form.is_float(t) && Form.is_eq(a, t)
    case Rule.from_float{}:
      Form.is_float(a) && Form.is_int(t) && U32.is_eq(Form.count(a), Form.count(t)) && unsigned
    case Rule.to_float{}:
      Form.is_int(a) && Form.is_float(t) && U32.is_eq(Form.count(a), Form.count(t))
    case Rule.resize{}:
      Form.is_int(a) && Form.is_int(t) && Bool.not(U32.is_eq(Form.part(a), Form.part(t))) && U32.is_eq(Form.count(a), Form.count(t)) && unsigned
    case _:
      False{}

def Rule.keeps_two(r: Rule, +a: Form, +b: Form, +t: Form, unsigned: Bool) -> Bool:
  match r:
    case Rule.ints{}:
      Form.is_int(t) && Form.is_eq(a, t) && Form.is_eq(b, t)
    case Rule.unsigned{}:
      Form.is_int(t) && Form.is_eq(a, t) && Form.is_eq(b, t) && unsigned
    case Rule.shift{}:
      Form.is_int(t) && Form.is_eq(a, t) && Form.is_int(b) && U32.is_eq(Form.count(b), Form.count(t))
    case Rule.bools{}:
      Form.is_bool(t) && Form.is_eq(a, t) && Form.is_eq(b, t)
    case Rule.floats{}:
      Form.is_float(t) && Form.is_eq(a, t) && Form.is_eq(b, t)
    case Rule.int_test{}:
      Form.is_bool(t) && Form.is_int(a) && Form.is_eq(a, b) && U32.is_eq(Form.count(a), Form.count(t))
    case Rule.float_test{}:
      Form.is_bool(t) && Form.is_float(a) && Form.is_eq(a, b) && U32.is_eq(Form.count(a), Form.count(t))
    case _:
      False{}

# whether an instruction takes one operand: else two, when it has a rule
def Opc.is_unary(o: Sx.Opc) -> Bool:
  match o:
    case Sx.Opc.SNegate{}:
      True{}
    case Sx.Opc.Not{}:
      True{}
    case Sx.Opc.LogicalNot{}:
      True{}
    case Sx.Opc.FNegate{}:
      True{}
    case Sx.Opc.ConvertFToU{}:
      True{}
    case Sx.Opc.ConvertFToS{}:
      True{}
    case Sx.Opc.ConvertSToF{}:
      True{}
    case Sx.Opc.ConvertUToF{}:
      True{}
    case Sx.Opc.UConvert{}:
      True{}
    case Sx.Opc.SConvert{}:
      True{}
    case _:
      False{}

# whether the result may not have a sign: ConvertFToU, UConvert; UDiv, UMod: nor may the operands
def Opc.is_signless(o: Sx.Opc) -> Bool:
  match o:
    case Sx.Opc.ConvertFToU{}:
      True{}
    case Sx.Opc.UConvert{}:
      True{}
    case Sx.Opc.UDiv{}:
      True{}
    case Sx.Opc.UMod{}:
      True{}
    case _:
      False{}

def Pure.is_valid(+o: Sx.Opc, ts: List<&2, Sx.Ty>, +ns: List<&2, U32>, +t: Sx.Ty) -> Bool:
  match ts:
    case Con{+a, Nil{}}:
      Bool.pick(Bool, Opc.is_unary(o), Rule.keeps_one(Rule.of(o), Ty.form(a), Ty.form(t), Bool.not(Opc.is_signless(o)) || Ty.is_unsigned(t)),
        Pure.other(o, [a], ns, t))
    case Con{+a, Con{+b, Nil{}}}:
      Pure.other(o, [a, b], ns, t) || (Bool.not(Opc.is_unary(o)) && Rule.keeps_two(Rule.of(o), Ty.form(a), Ty.form(b), Ty.form(t),
        Bool.not(Opc.is_signless(o)) || (Ty.is_unsigned(t) && Ty.is_unsigned(a) && Ty.is_unsigned(b))))
    case ts:
      Pure.other(o, ts, ns, t)

# what an instruction may name besides values: the constants, the functions with their types and numbers, the entry point; and
# whether each call goes to a function with a higher number than its own (else to a lower one), so that none calls itself
type Known is Data:
  Known{consts: Tr.Tree<Sx.Const>, funs: Tr.Tree<Callee>, entry: U32, ahead: Bool}

type Callee is Data:
  Callee{t: Sx.Ty, n: U32}

def Known.number(k: Known, id: U32) -> Maybe<&2, U32>:
  match k:
    case Known{cs, _, _, _}:
      Maybe.bind(&2, Sx.Const, U32, Tr.Tree.get(Sx.Const, cs, id), c => De.Const.number(c))

def Known.is_const(k: Known, id: U32) -> Bool:
  match k:
    case Known{cs, _, _, _}:
      Tr.Tree.has(Sx.Const, cs, id)

def Known.callee(k: Known, +id: U32) -> Maybe<&2, Callee>:
  match k:
    case Known{_, fs, e, _}:
      Bool.pick(Maybe<&2, Callee>, U32.is_eq(e, id), None{}, Tr.Tree.get(Callee, fs, id))

def Known.is_after(k: Known, a: U32, b: U32) -> Bool:
  match k:
    case Known{_, _, _, ahead}:
      +x = a
      +y = b
      Bool.pick(Bool, ahead, U32.is_lt(x, y), U32.is_lt(y, x))

def Storage.number(s: Sx.Storage) -> U32:
  match s:
    case Sx.Storage.input{}:
      1
    case Sx.Storage.buffer{}:
      2
    case Sx.Storage.private{}:
      6
    case Sx.Storage.function{}:
      7

# a pointer type: its storage class and what it points at
type Points is Data:
  Points{s: U32, of: Sx.Ty}

def Ty.points(t: Sx.Ty) -> Maybe<&2, Points>:
  match t:
    case Sx.Ty{_, Sx.Shape.pointer{s, of}}:
      Some{Points{Storage.number(s), of}}
    case _:
      None{}

def Points.of(vs: Tr.Tree<Sx.Ty>, p: U32) -> Maybe<&2, Points>:
  Maybe.bind(&2, Sx.Ty, Points, Env.type(vs, p), t => Ty.points(t))

# whether an access may be so: non-private only in a buffer
def Points.may(+s: U32, shared: Bool) -> Bool:
  Bool.not(shared) || U32.is_eq(s, 2)

def Points.loads(p: Points, t: Sx.Ty, shared: Bool) -> Bool:
  match p:
    case Points{s, +of}:
      Sx.Ty.is_eq(of, t) && Ty.is_data(of) && Points.may(s, shared)

def Points.stores(p: Points, t: Sx.Ty, shared: Bool) -> Bool:
  match p:
    case Points{+s, +of}:
      Sx.Ty.is_eq(of, t) && Ty.is_data(of) && Points.may(s, shared) && Bool.not(U32.is_eq(s, 1))

def Points.copies(p: Points, q: Points) -> Bool:
  match p q:
    case Points{+s, +a} Points{_, b}:
      Sx.Ty.is_eq(a, b) && Ty.is_data(a) && Bool.not(U32.is_eq(s, 1))

def Ty.is_int(t: Sx.Ty) -> Bool:
  match t:
    case Sx.Ty{_, Sx.Shape.int{_, _}}:
      True{}
    case _:
      False{}

def Ty.is_word(t: Sx.Ty) -> Bool:
  match t:
    case Sx.Ty{_, Sx.Shape.int{False{}, _}}:
      True{}
    case _:
      False{}

# the type of the part that a value chooses: a struct takes a constant of 32 bits
def Ty.chosen(t: Sx.Ty, n: Maybe<&2, U32>) -> Maybe<&2, Sx.Ty>:
  match t:
    case Sx.Ty{+id, Sx.Shape.group{g, +ms}}:
      match g:
        case Sx.Group.struct{}:
          Maybe.bind(&2, U32, Sx.Ty, n, k => Ty.part(Sx.Ty{id, Sx.Shape.group{Sx.Group.struct{}, ms}}, k))
        case _:
          Maybe.map(&2, Sx.Member, Sx.Ty, m => Sx.Member.type(m), List.head(&2, Sx.Member, ms))
    case _:
      None{}

def Ty.chain(path: List<&2, U32>, t: Sx.Ty, +vs: Tr.Tree<Sx.Ty>, +k: Known) -> Maybe<&2, Sx.Ty>:
  match path:
    case Nil{}:
      Some{t}
    case Con{+x, rest}:
      Bool.pick(Maybe<&2, Sx.Ty>, Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, i => Ty.is_int(i), Env.type(vs, x))),
        Maybe.bind(&2, Sx.Ty, Sx.Ty, Ty.chosen(t, Known.number(k, x)), p => Ty.chain(rest, p, vs, k)), None{})

def Points.chains(p: Points, t: Points, path: List<&2, U32>, vs: Tr.Tree<Sx.Ty>, k: Known) -> Bool:
  match p t:
    case Points{s, a} Points{z, b}:
      U32.is_eq(s, z) && Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, q => Sx.Ty.is_eq(q, b), Ty.chain(path, a, vs, k)))

def Points.strikes(p: Points, t: Sx.Ty, xs: List<&2, Sx.Ty>) -> Bool:
  match p:
    case Points{s, +of}:
      U32.is_eq(s, 2) && Ty.is_word(of) && Sx.Ty.is_eq(of, t) && Maybe.is_some(&2, U32, Tys.count(xs, of, 0))

# whether the member m of the struct is its last one, and a runtime array
def Members.ends_with(ms: List<&2, Sx.Member>, m: Nat) -> Bool:
  match ms m:
    case Con{Sx.Member{Sx.Ty{_, Sx.Shape.group{Sx.Group.runtime{_}, _}}, _}, Nil{}} 0n:
      True{}
    case Con{_, rest} 1n+p:
      Members.ends_with(rest, p)
    case _ _:
      False{}

def Points.measures(p: Points, +t: Sx.Ty, +m: U32) -> Bool:
  match p:
    case Points{s, Sx.Ty{_, Sx.Shape.group{Sx.Group.struct{}, ms}}}:
      U32.is_eq(s, 2) && Ty.is_word(t) && Ty.is_unsigned(t) && U32.is_lt(m, 16384) && Members.ends_with(ms, U32.to_nat(m))
    case _:
      False{}

def Ty.is_called(f: Sx.Ty, t: Sx.Ty, xs: List<&2, Sx.Ty>) -> Bool:
  match f:
    case Sx.Ty{_, Sx.Shape.function{out, ins}}:
      Sx.Ty.is_eq(out, t) && Tys.are_eq(ins, xs)
    case _:
      False{}

def Callee.is_called(c: Callee, t: Sx.Ty, xs: List<&2, Sx.Ty>, k: Known, self: U32) -> Bool:
  match c:
    case Callee{f, n}:
      Ty.is_called(f, t, xs) && Known.is_after(k, self, n)

def Ins.starts(p: Points, x: Maybe<&2, U32>, +vs: Tr.Tree<Sx.Ty>, k: Known) -> Bool:
  match p x:
    case Points{s, Sx.Ty{t, +shape}} None{}:
      U32.is_eq(s, 7) && Layout.is_plain([Sx.Member{Sx.Ty{t, shape}, None{}}])
    case Points{s, +of} Some{+y}:
      U32.is_eq(s, 7) && Layout.is_plain([Sx.Member{of, None{}}]) && Known.is_const(k, y)
        && Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, t => Sx.Ty.is_eq(t, of), Env.type(vs, y)))

# whether an instruction of the function with the number self keeps the rules, but for where a variable stands
def Ins.is_valid(i: Sx.Ins, +vs: Tr.Tree<Sx.Ty>, +k: Known, self: U32) -> Bool:
  match i:
    case Sx.Ins.pure{_, t, o, xs, ns}:
      Maybe.holds(Maybe.map(&2, List<&2, Sx.Ty>, Bool, ts => Pure.is_valid(o, ts, ns, t), Env.types(xs, vs)))
    case Sx.Ins.load{_, t, p, s}:
      Maybe.holds(Maybe.map(&2, Points, Bool, q => Points.loads(q, t, s), Points.of(vs, p)))
    case Sx.Ins.store{p, x, s}:
      Maybe.holds(Maybe.bind(&2, Points, Bool, Points.of(vs, p), q => Maybe.map(&2, Sx.Ty, Bool, t => Points.stores(q, t, s), Env.type(vs, x))))
    case Sx.Ins.copy{p, q, s}:
      Bool.not(s) && Maybe.holds(Maybe.bind(&2, Points, Bool, Points.of(vs, p), a => Maybe.map(&2, Points, Bool, b => Points.copies(a, b), Points.of(vs, q))))
    case Sx.Ins.chain{_, t, p, +path}:
      Bool.not(List.is_empty(&2, U32, path)) && Maybe.holds(Maybe.bind(&2, Points, Bool, Points.of(vs, p),
        q => Maybe.map(&2, Points, Bool, r => Points.chains(q, r, path, vs, k), Ty.points(t))))
    case Sx.Ins.atomic{_, t, _, p, strict, xs}:
      strict && Maybe.holds(Maybe.bind(&2, Sx.Ty, Bool, t, r => Maybe.bind(&2, Points, Bool, Points.of(vs, p),
        q => Maybe.map(&2, List<&2, Sx.Ty>, Bool, ts => Points.strikes(q, r, ts), Env.types(xs, vs)))))
    case Sx.Ins.length{_, t, p, m}:
      Maybe.holds(Maybe.map(&2, Points, Bool, q => Points.measures(q, t, m), Points.of(vs, p)))
    case Sx.Ins.call{_, t, f, xs}:
      Maybe.holds(Maybe.bind(&2, Callee, Bool, Known.callee(k, f), c => Maybe.map(&2, List<&2, Sx.Ty>, Bool,
        ts => Callee.is_called(c, t, ts, k, self), Env.types(xs, vs))))
    case Sx.Ins.variable{_, t, x}:
      Maybe.holds(Maybe.map(&2, Points, Bool, p => Ins.starts(p, x, vs, k), Ty.points(t)))

# Blocks
# ------
#
# The blocks of a function stand in the order of their constructs: after a block that chooses, all of each arm, then the block
# where the arms meet; after the first block of a loop, all of its body, then the blocks from its continue target to the jump
# back, then the block after the loop. So one pass over the blocks sees each construct open and close. What lies before a
# construct and in its first block is known in all of it and after it; what lies in an arm is known in that arm only.

# an open construct: the blocks that begin its arms and are still to come, and the types known at the end of its first block
type Open is Data:
  Open.choice{to: U32, arms: List<&2, U32>, vs: Tr.Tree<Sx.Ty>}
  # turned: whether its continue target has come
  Open.loop{first: U32, to: U32, next: U32, arms: List<&2, U32>, vs: Tr.Tree<Sx.Ty>, turned: Bool}

type Edge is Data:
  Edge{from: U32, to: U32}

# next: the block that must come next, when the last one jumps to it. ends: the types known at the end of each block
type Walk is Data:
  Walk{open: List<&2, Open>, next: Maybe<&2, U32>, vs: Tr.Tree<Sx.Ty>, ends: Tr.Tree<Tr.Tree<Sx.Ty>>, edges: List<&2, Edge>}

def Numbers.has(ns: List<&2, U32>, +n: U32) -> Bool:
  match ns:
    case Nil{}:
      False{}
    case Con{m, rest}:
      U32.is_eq(m, n) || Numbers.has(rest, n)

def Numbers.con(drop: Bool, n: U32, ns: List<&2, U32>) -> List<&2, U32>:
  match drop:
    case True{}:
      ns
    case False{}:
      Con{n, ns}

# the numbers without n
def Numbers.less(ns: List<&2, U32>, +n: U32) -> List<&2, U32>:
  match ns:
    case Nil{}:
      Nil{}
    case Con{+m, rest}:
      Numbers.con(U32.is_eq(m, n), m, Numbers.less(rest, n))

def Numbers.once(ns: List<&2, U32>) -> List<&2, U32>:
  match ns:
    case Nil{}:
      Nil{}
    case Con{+m, rest}:
      Con{m, Numbers.less(Numbers.once(rest), m)}

def Numbers.are_distinct(+ns: List<&2, U32>) -> Bool:
  Nat.is_eq(List.length(&2, U32, ns), List.length(&2, U32, Numbers.once(ns)))

# the numbers of ns that ms has not
def Numbers.without(ms: List<&2, U32>, ns: List<&2, U32>) -> List<&2, U32>:
  match ms:
    case Nil{}:
      ns
    case Con{m, rest}:
      Numbers.without(rest, Numbers.less(ns, m))

def Numbers.are_all(+ms: List<&2, U32>, +ns: List<&2, U32>) -> Bool:
  List.is_empty(&2, U32, Numbers.without(ms, ns)) && List.is_empty(&2, U32, Numbers.without(ns, ms))

# the open constructs when the block b begins, and the types that it knows
type Begun is Data:
  Begun{open: List<&2, Open>, vs: Tr.Tree<Sx.Ty>}

def Open.begin(o: Open, +b: U32, +rest: List<&2, Open>) -> Maybe<&2, Begun>:
  match o:
    case Open.choice{+to, +arms, +vs}:
      Bool.pick(Maybe<&2, Begun>, Numbers.has(arms, b), Some{Begun{Con{Open.choice{to, Numbers.less(arms, b), vs}, rest}, vs}},
        Bool.pick(Maybe<&2, Begun>, List.is_empty(&2, U32, arms) && U32.is_eq(b, to), Some{Begun{rest, vs}}, None{}))
    case Open.loop{+f, +to, +next, +arms, +vs, +turned}:
      Bool.pick(Maybe<&2, Begun>, Numbers.has(arms, b), Some{Begun{Con{Open.loop{f, to, next, Numbers.less(arms, b), vs, turned}, rest}, vs}},
        Bool.pick(Maybe<&2, Begun>, Bool.not(List.is_empty(&2, U32, arms)), None{},
          Bool.pick(Maybe<&2, Begun>, Bool.not(turned) && U32.is_eq(b, next), Some{Begun{Con{Open.loop{f, to, next, Nil{}, vs, True{}}, rest}, vs}},
            Bool.pick(Maybe<&2, Begun>, turned && U32.is_eq(b, to), Some{Begun{rest, vs}}, None{}))))

def Open.begins(open: List<&2, Open>, +b: U32) -> Maybe<&2, Begun>:
  match open:
    case Nil{}:
      None{}
    case Con{o, rest}:
      Open.begin(o, b, rest)

def Walk.begin(w: Walk, +b: U32) -> Maybe<&2, Begun>:
  match w:
    case Walk{open, next, vs, _, _}:
      match next:
        case Some{n}:
          Bool.pick(Maybe<&2, Begun>, U32.is_eq(n, b), Some{Begun{open, vs}}, None{})
        case None{}:
          Open.begins(open, b)

# where a loop that is open lets a block jump: after it, and to its continue target
def Open.loop_exit(o: Open, more: List<&2, U32>) -> List<&2, U32>:
  match o:
    case Open.choice{_, _, _}:
      more
    case Open.loop{_, to, next, _, _, _}:
      [to, next]

def Open.loop_exits(open: List<&2, Open>) -> List<&2, U32>:
  match open:
    case Nil{}:
      Nil{}
    case Con{o, rest}:
      Open.loop_exit(o, Open.loop_exits(rest))

# where a block with one way out may jump: also to where the arms of the innermost choice meet
def Open.exit(o: Open, more: List<&2, U32>) -> List<&2, U32>:
  match o:
    case Open.choice{to, _, _}:
      Con{to, more}
    case Open.loop{_, to, next, _, _, _}:
      [to, next]

def Open.exits(open: List<&2, Open>) -> List<&2, U32>:
  match open:
    case Nil{}:
      Nil{}
    case Con{o, rest}:
      Open.exit(o, Open.loop_exits(rest))

# the open constructs after a block, and the block that must come next
type Ended is Data:
  Ended{open: List<&2, Open>, next: Maybe<&2, U32>}

def Case.targets(cs: List<&2, Sx.Case>) -> List<&2, U32>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{Sx.Case{_, to}, rest}:
      Con{to, Case.targets(rest)}

def Case.numbers(cs: List<&2, Sx.Case>) -> List<&2, U32>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{Sx.Case{w, _}, rest}:
      Con{U32{Sd.Word.low(32n, 32n, w)}, Case.numbers(rest)}

def Term.targets(t: Sx.Term) -> List<&2, U32>:
  match t:
    case Sx.Term.branch{b}:
      [b]
    case Sx.Term.cond{_, a, b}:
      [a, b]
    case Sx.Term.switch{_, d, cs}:
      Numbers.once(Con{d, Case.targets(cs)})
    case _:
      Nil{}

def Numbers.is_one_at_most(ns: List<&2, U32>) -> Bool:
  match ns:
    case Con{_, Con{_, _}}:
      False{}
    case _:
      True{}

def Term.is_switch(t: Sx.Term) -> Bool:
  match t:
    case Sx.Term.switch{_, _, _}:
      True{}
    case _:
      False{}

def Term.is_branch(t: Sx.Term) -> Bool:
  match t:
    case Sx.Term.branch{_}:
      True{}
    case _:
      False{}

# a block with no merge: it jumps out of constructs, or to the next block, or ends the function
def Term.end_plain(+t: Sx.Term, +open: List<&2, Open>) -> Maybe<&2, Ended>:
  +new = Numbers.without(Bool.pick(List<&2, U32>, Term.is_branch(t), Open.exits(open), Open.loop_exits(open)), Term.targets(t))
  Bool.pick(Maybe<&2, Ended>, Bool.not(Term.is_switch(t)) && Numbers.is_one_at_most(new) && Numbers.are_distinct(Term.targets(t)),
    Some{Ended{open, List.head(&2, U32, new)}}, None{})

# a block after the continue target: it jumps to the next one, or back, and may then leave the loop
def Term.end_turned(t: Sx.Term, +open: List<&2, Open>, +first: U32, +to: U32) -> Maybe<&2, Ended>:
  match t:
    case Sx.Term.branch{+b}:
      Some{Ended{open, Bool.pick(Maybe<&2, U32>, U32.is_eq(b, first), None{}, Some{b})}}
    case Sx.Term.cond{_, +a, +b}:
      Bool.pick(Maybe<&2, Ended>, (U32.is_eq(a, first) && U32.is_eq(b, to)) || (U32.is_eq(a, to) && U32.is_eq(b, first)), Some{Ended{open, None{}}}, None{})
    case _:
      None{}

def Term.end_free(+t: Sx.Term, m: Sx.Merge, +open: List<&2, Open>, +b: U32, +vs: Tr.Tree<Sx.Ty>) -> Maybe<&2, Ended>:
  match m:
    case Sx.Merge.none{}:
      Term.end_plain(t, open)
    case Sx.Merge.selection{+to}:
      +out = Bool.pick(List<&2, U32>, Term.is_switch(t), [to], Con{to, Open.loop_exits(open)})
      Bool.pick(Maybe<&2, Ended>, Numbers.are_distinct(Term.targets(t)) && Bool.not(Numbers.is_one_at_most(Term.targets(t))) && Bool.not(U32.is_eq(to, b)),
        Some{Ended{Con{Open.choice{to, Numbers.without(out, Term.targets(t)), vs}, open}, None{}}}, None{})
    case Sx.Merge.loop{+to, +next}:
      +arms = Numbers.without([to, next], Term.targets(t))
      Bool.pick(Maybe<&2, Ended>, Numbers.are_distinct([to, next, b]) && Bool.not(Term.is_switch(t)) && Bool.not(List.is_empty(&2, U32, Term.targets(t)))
        && Numbers.are_distinct(Term.targets(t)) && Numbers.is_one_at_most(arms),
        Some{Ended{Con{Open.loop{b, to, next, arms, vs, False{}}, open}, None{}}}, None{})

def Merge.is_none(m: Sx.Merge) -> Bool:
  match m:
    case Sx.Merge.none{}:
      True{}
    case _:
      False{}

# the first block of a loop whose continue target has come, and the block after the loop
def Open.turned_loop(o: Open) -> Maybe<&2, Edge>:
  match o:
    case Open.loop{f, to, _, _, _, True{}}:
      Some{Edge{f, to}}
    case _:
      None{}

def Term.end.if(turned: Maybe<&2, Edge>, open: List<&2, Open>, t: Sx.Term, m: Sx.Merge, b: U32, vs: Tr.Tree<Sx.Ty>) -> Maybe<&2, Ended>:
  match turned:
    case Some{Edge{f, to}}:
      Bool.pick(Maybe<&2, Ended>, Merge.is_none(m), Term.end_turned(t, open, f, to), None{})
    case None{}:
      Term.end_free(t, m, open, b, vs)

# that of the innermost construct, if it is one
def Open.turned(open: List<&2, Open>) -> Maybe<&2, Edge>:
  match open:
    case Con{o, _}:
      Open.turned_loop(o)
    case Nil{}:
      None{}

def Term.end(+open: List<&2, Open>, +t: Sx.Term, +m: Sx.Merge, b: U32, vs: Tr.Tree<Sx.Ty>) -> Maybe<&2, Ended>:
  Term.end.if(Open.turned(open), open, t, m, b, vs)

# Functions
# ---------

# the types with that of the result of an instruction, if it has one
def Ins.type(i: Sx.Ins, vs: Tr.Tree<Sx.Ty>) -> Tr.Tree<Sx.Ty>:
  match i:
    case Sx.Ins.pure{r, t, _, _, _}:
      Tr.Tree.set(Sx.Ty, vs, r, t)
    case Sx.Ins.load{r, t, _, _}:
      Tr.Tree.set(Sx.Ty, vs, r, t)
    case Sx.Ins.chain{r, t, _, _}:
      Tr.Tree.set(Sx.Ty, vs, r, t)
    case Sx.Ins.atomic{r, Some{t}, _, _, _, _}:
      Tr.Tree.set(Sx.Ty, vs, r, t)
    case Sx.Ins.length{r, t, _, _}:
      Tr.Tree.set(Sx.Ty, vs, r, t)
    case Sx.Ins.call{r, t, _, _}:
      Tr.Tree.set(Sx.Ty, vs, r, t)
    case Sx.Ins.variable{r, t, _}:
      Tr.Tree.set(Sx.Ty, vs, r, t)
    case _:
      vs

def Ins.is_variable(i: Sx.Ins) -> Bool:
  match i:
    case Sx.Ins.variable{_, _, _}:
      True{}
    case _:
      False{}

# the types after the instructions, when each keeps the rules; free: whether a variable may stand here, which is at the start of
# the first block alone
def Block.types(code: List<&2, Sx.Ins>, ok: Bool, free: Bool, +vs: Tr.Tree<Sx.Ty>, +k: Known, +self: U32) -> Maybe<&2, Tr.Tree<Sx.Ty>>:
  match code ok free:
    case _ False{} _:
      None{}
    case Nil{} True{} _:
      Some{vs}
    case Con{+i, rest} True{} +f:
      Block.types(rest, Ins.is_valid(i, vs, k, self) && (f || Bool.not(Ins.is_variable(i))), f && Ins.is_variable(i), Ins.type(i, vs), k, self)

def Phis.types(ps: List<&2, Sx.Phi>, vs: Tr.Tree<Sx.Ty>) -> Tr.Tree<Sx.Ty>:
  match ps:
    case Nil{}:
      vs
    case Con{Sx.Phi{r, t, _}, rest}:
      Phis.types(rest, Tr.Tree.set(Sx.Ty, vs, r, t))

def Edges.from(b: U32, tos: List<&2, U32>, es: List<&2, Edge>) -> List<&2, Edge>:
  match tos:
    case Nil{}:
      es
    case Con{to, rest}:
      +f = b
      Con{Edge{f, to}, Edges.from(f, rest, es)}

# whether the value that chooses is of the right type, and the one returned
def Term.is_typed(t: Sx.Term, +vs: Tr.Tree<Sx.Ty>, out: Sx.Ty) -> Bool:
  match t:
    case Sx.Term.cond{x, _, _}:
      Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, c => Form.is_eq(Ty.form(c), Form{0, 1}), Env.type(vs, x)))
    case Sx.Term.switch{x, _, cs}:
      Numbers.are_distinct(Case.numbers(cs)) && Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, c => Ty.is_word(c), Env.type(vs, x)))
    case Sx.Term.leave{}:
      Shape.is_void(Sx.Ty.shape(out))
    case Sx.Term.return_value{x}:
      Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, +c => Sx.Ty.is_eq(c, out) && Ty.is_data(c), Env.type(vs, x)))
    case _:
      True{}

def Walk.done(e: Maybe<&2, Ended>, w: Walk, +b: U32, +vs: Tr.Tree<Sx.Ty>, tos: List<&2, U32>) -> Maybe<&2, Walk>:
  match e w:
    case Some{Ended{open, next}} Walk{_, _, _, ends, es}:
      Some{Walk{open, next, vs, Tr.Tree.set(Tr.Tree<Sx.Ty>, ends, b, vs), Edges.from(b, tos, es)}}
    case None{} _:
      None{}

def Walk.end(w: Walk, open: List<&2, Open>, vs: Maybe<&2, Tr.Tree<Sx.Ty>>, +b: U32, m: Sx.Merge, +t: Sx.Term, out: Sx.Ty) -> Maybe<&2, Walk>:
  match vs:
    case None{}:
      None{}
    case Some{+ts}:
      Bool.pick(Maybe<&2, Walk>, Term.is_typed(t, ts, out), Walk.done(Term.end(open, t, m, b, ts), w, b, ts, Term.targets(t)), None{})

def Begun.block(g: Begun, w: Walk, +b: U32, ps: List<&2, Sx.Phi>, code: List<&2, Sx.Ins>, m: Sx.Merge, t: Sx.Term, first: Bool, +k: Known,
  self: U32, out: Sx.Ty) -> Maybe<&2, Walk>:
  match g:
    case Begun{open, vs}:
      Walk.end(w, open, Block.types(code, True{}, first, Phis.types(ps, vs), k, self), b, m, t, out)

def Walk.block(+w: Walk, x: Sx.Block, first: Bool, +k: Known, self: U32, out: Sx.Ty) -> Maybe<&2, Walk>:
  match x:
    case Sx.Block{+b, ps, code, m, t}:
      Maybe.bind(&2, Begun, Walk, Walk.begin(w, b), g => Begun.block(g, w, b, ps, code, m, t, first, k, self, out))

def Walk.go(bs: List<&2, Sx.Block>, w: Maybe<&2, Walk>, first: Bool, +k: Known, +self: U32, +out: Sx.Ty) -> Maybe<&2, Walk>:
  match bs w:
    case Nil{} w:
      w
    case Con{_, _} None{}:
      None{}
    case Con{b, rest} Some{x}:
      Walk.go(rest, Walk.block(x, b, first, k, self, out), False{}, k, self, out)

def Edges.to(es: List<&2, Edge>, +b: U32) -> List<&2, U32>:
  match es:
    case Nil{}:
      Nil{}
    case Con{Edge{f, t}, rest}:
      Numbers.con(Bool.not(U32.is_eq(t, b)), f, Edges.to(rest, b))

def From.blocks(xs: List<&2, Sx.From>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{Sx.From{_, b}, rest}:
      Con{b, From.blocks(rest)}

# whether each value of a phi has its type, and is known at the end of the block that it comes from
def From.are_typed(xs: List<&2, Sx.From>, +t: Sx.Ty, +ends: Tr.Tree<Tr.Tree<Sx.Ty>>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{Sx.From{x, b}, rest}:
      Maybe.holds(Maybe.bind(&2, Tr.Tree<Sx.Ty>, Bool, Tr.Tree.get(Tr.Tree<Sx.Ty>, ends, b), vs => Maybe.map(&2, Sx.Ty, Bool,
        y => Sx.Ty.is_eq(y, t), Env.type(vs, x)))) && From.are_typed(rest, t, ends)

def Phis.are_valid(ps: List<&2, Sx.Phi>, +before: List<&2, U32>, +ends: Tr.Tree<Tr.Tree<Sx.Ty>>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{Sx.Phi{_, +t, +xs}, rest}:
      Ty.is_data(t) && Bool.not(List.is_empty(&2, Sx.From, xs)) && Numbers.are_distinct(From.blocks(xs)) && Numbers.are_all(From.blocks(xs), before)
        && From.are_typed(xs, t, ends) && Phis.are_valid(rest, before, ends)

def Blocks.have_phis(bs: List<&2, Sx.Block>, +es: List<&2, Edge>, +ends: Tr.Tree<Tr.Tree<Sx.Ty>>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{Sx.Block{b, ps, _, _, _}, rest}:
      Phis.are_valid(ps, Edges.to(es, b), ends) && Blocks.have_phis(rest, es, ends)

# after the last block: no construct is open, no block is missing, and nothing jumps to the first one
def Walk.is_whole(w: Walk, +first: U32, bs: List<&2, Sx.Block>) -> Bool:
  match w:
    case Walk{open, next, _, +ends, +es}:
      List.is_empty(&2, Open, open) && Maybe.is_none(&2, U32, next) && List.is_empty(&2, U32, Edges.to(es, first)) && Blocks.have_phis(bs, es, ends)

def Params.types(ps: List<&2, Sx.Param>, vs: Tr.Tree<Sx.Ty>) -> Tr.Tree<Sx.Ty>:
  match ps:
    case Nil{}:
      vs
    case Con{Sx.Param{p, t}, rest}:
      Params.types(rest, Tr.Tree.set(Sx.Ty, vs, p, t))

def Params.fit(ps: List<&2, Sx.Param>, ts: List<&2, Sx.Ty>) -> Bool:
  match ps ts:
    case Nil{} Nil{}:
      True{}
    case Con{Sx.Param{_, t}, pr} Con{x, tr}:
      Sx.Ty.is_eq(t, x) && Params.fit(pr, tr)
    case _ _:
      False{}

def Block.label(b: Sx.Block) -> U32:
  match b:
    case Sx.Block{l, _, _, _, _}:
      l

# vs: the types of what the module has outside of its functions; self: the number of the function
def Fun.is_valid(f: Sx.Fun, +vs: Tr.Tree<Sx.Ty>, +k: Known, +self: U32) -> Bool:
  match f:
    case Sx.Fun{_, Sx.Ty{_, Sx.Shape.function{+out, ins}}, +ps, Con{+b, +bs}}:
      Params.fit(ps, ins) && Maybe.holds(Maybe.map(&2, Walk, Bool, w => Walk.is_whole(w, Block.label(b), Con{b, bs}),
        Walk.go(Con{b, bs}, Some{Walk{Nil{}, Some{Block.label(b)}, Params.types(ps, vs), Tr.Tree.none{}, Nil{}}}, True{}, k, self, out)))
    case _:
      False{}

def Funs.are_valid(fs: List<&2, Sx.Fun>, +vs: Tr.Tree<Sx.Ty>, +k: Known, +n: U32) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{f, rest}:
      Fun.is_valid(f, vs, k, n) && Funs.are_valid(rest, vs, k, U32.inc(n))

# Modules
# -------

# where an instruction stands in a module (spec 2.4), and which of its operands is its result: 0 for none. The model's own forms:
# nothing that a lane needs no rule for, no constant that the host may change, no extension
type Seat is Data:
  Seat{part: U32, result: U32}

# the part 10 is that of a variable: among the types and constants (5), or in a function (9), as those before it
def Part.after(+part: U32, was: U32) -> U32:
  Bool.pick(U32, U32.is_eq(part, 10), U32.most(was, 5), part)

def Opc.seat(o: Sx.Opc) -> Maybe<&2, Seat>:
  match o:
    case Sx.Opc.Capability{}:
      Some{Seat{0, 0}}
    case Sx.Opc.MemoryModel{}:
      Some{Seat{1, 0}}
    case Sx.Opc.EntryPoint{}:
      Some{Seat{2, 0}}
    case Sx.Opc.ExecutionMode{}:
      Some{Seat{3, 0}}
    case Sx.Opc.Decorate{}:
      Some{Seat{4, 0}}
    case Sx.Opc.MemberDecorate{}:
      Some{Seat{4, 0}}
    case Sx.Opc.TypeVoid{}:
      Some{Seat{5, 1}}
    case Sx.Opc.TypeBool{}:
      Some{Seat{5, 1}}
    case Sx.Opc.TypeInt{}:
      Some{Seat{5, 1}}
    case Sx.Opc.TypeFloat{}:
      Some{Seat{5, 1}}
    case Sx.Opc.TypeVector{}:
      Some{Seat{5, 1}}
    case Sx.Opc.TypeArray{}:
      Some{Seat{5, 1}}
    case Sx.Opc.TypeRuntimeArray{}:
      Some{Seat{5, 1}}
    case Sx.Opc.TypeStruct{}:
      Some{Seat{5, 1}}
    case Sx.Opc.TypePointer{}:
      Some{Seat{5, 1}}
    case Sx.Opc.TypeFunction{}:
      Some{Seat{5, 1}}
    case Sx.Opc.ConstantTrue{}:
      Some{Seat{5, 2}}
    case Sx.Opc.ConstantFalse{}:
      Some{Seat{5, 2}}
    case Sx.Opc.Constant{}:
      Some{Seat{5, 2}}
    case Sx.Opc.ConstantComposite{}:
      Some{Seat{5, 2}}
    case Sx.Opc.ConstantNull{}:
      Some{Seat{5, 2}}
    case Sx.Opc.Store{}:
      Some{Seat{9, 0}}
    case Sx.Opc.CopyMemory{}:
      Some{Seat{9, 0}}
    case Sx.Opc.AtomicStore{}:
      Some{Seat{9, 0}}
    case Sx.Opc.LoopMerge{}:
      Some{Seat{9, 0}}
    case Sx.Opc.SelectionMerge{}:
      Some{Seat{9, 0}}
    case Sx.Opc.Branch{}:
      Some{Seat{9, 0}}
    case Sx.Opc.BranchConditional{}:
      Some{Seat{9, 0}}
    case Sx.Opc.Switch{}:
      Some{Seat{9, 0}}
    case Sx.Opc.Return{}:
      Some{Seat{9, 0}}
    case Sx.Opc.ReturnValue{}:
      Some{Seat{9, 0}}
    case Sx.Opc.Unreachable{}:
      Some{Seat{9, 0}}
    case Sx.Opc.FunctionEnd{}:
      Some{Seat{9, 0}}
    case Sx.Opc.Label{}:
      Some{Seat{9, 1}}
    case Sx.Opc.Extension{}:
      None{}
    case Sx.Opc.ExtInstImport{}:
      None{}
    case Sx.Opc.SpecConstantTrue{}:
      None{}
    case Sx.Opc.SpecConstantFalse{}:
      None{}
    case Sx.Opc.SpecConstant{}:
      None{}
    case Sx.Opc.SpecConstantComposite{}:
      None{}
    case Sx.Opc.SpecConstantOp{}:
      None{}
    case Sx.Opc.Variable{}:
      Some{Seat{10, 2}}
    case o:
      Bool.pick(Maybe<&2, Seat>, De.Opc.is_note(o), None{}, Some{Seat{9, 2}})

# the number at a place in a list
def Numbers.at(ns: List<&2, U32>, n: U32) -> U32:
  Maybe.default(&2, U32, List.get(&2, U32, ns, U32.to_nat(n)), 0)

# the ids that have been made, each once and below the bound, while the parts of the module come in order
type Order is Data:
  Order{part: U32, ids: Tr.Tree<Sx.Opc>}

def Order.made(+ids: Tr.Tree<Sx.Opc>, +r: U32, o: Sx.Opc, +bound: U32, part: U32) -> Maybe<&2, Order>:
  Bool.pick(Maybe<&2, Order>, U32.is_lt(0, r) && U32.is_lt(r, bound),
    Maybe.map(&2, Tr.Tree<Sx.Opc>, Order, t => Order{part, t}, Tr.Tree.add(Sx.Opc, ids, r, o)), None{})

def Order.seat(back: Bool, none: Bool, part: U32, ids: Tr.Tree<Sx.Opc>, o: Sx.Opc, xs: List<&2, U32>, at: U32, bound: U32) -> Maybe<&2, Order>:
  match back none:
    case True{} _:
      None{}
    case False{} True{}:
      Some{Order{part, ids}}
    case False{} False{}:
      Order.made(ids, Numbers.at(xs, U32.sub(at, 1)), o, bound, part)

def Order.step(s: Order, r: De.Raw, e: Seat, bound: U32) -> Maybe<&2, Order>:
  match s r e:
    case Order{+was, ids} De.Raw{o, xs} Seat{+part, +at}:
      Order.seat(U32.is_lt(Part.after(part, was), was), U32.is_eq(at, 0), Part.after(part, was), ids, o, xs, at, bound)

def Order.go(rs: List<&2, De.Raw>, s: Maybe<&2, Order>, +bound: U32) -> Maybe<&2, Order>:
  match rs s:
    case Nil{} s:
      s
    case Con{_, _} None{}:
      None{}
    case Con{De.Raw{+o, xs}, rest} Some{x}:
      Order.go(rest, Maybe.bind(&2, Seat, Order, Opc.seat(o), e => Order.step(x, De.Raw{o, xs}, e, bound)), bound)

def Order.ids(s: Order) -> Tr.Tree<Sx.Opc>:
  match s:
    case Order{_, t}:
      t

# what one instruction may ask of the whole module: its version, whether it has the memory model of Vulkan, what is before its
# functions, and what made each id
type Whole is Data:
  Whole{version: U32, e: De.Env, ids: Tr.Tree<Sx.Opc>, entry: U32}

def Whole.env(w: Whole) -> De.Env:
  match w:
    case Whole{_, e, _, _}:
      e

# whether the version is 1.n or later
def Whole.since(w: Whole, n: U32) -> Bool:
  match w:
    case Whole{v, _, _, _}:
      Bool.not(U32.is_lt(v, U32.add(65536, U32.mul(n, 256))))

def Whole.maker(w: Whole, id: U32) -> Maybe<&2, Sx.Opc>:
  match w:
    case Whole{_, _, ids, _}:
      Tr.Tree.get(Sx.Opc, ids, id)

# before 1.3 a storage buffer has the class Uniform (2) and a struct with BufferBlock (3), and from then on the class
# StorageBuffer (12) and one with Block (2)
def Whole.is_class(+w: Whole, +s: U32) -> Bool:
  (Bool.not(U32.is_eq(s, 2)) || Bool.not(Whole.since(w, 3))) && (Bool.not(U32.is_eq(s, 12)) || Whole.since(w, 3))

def Whole.block(w: Whole) -> U32:
  Bool.pick(U32, Whole.since(w, 3), 2, 3)

# whether none of the ids is a struct that a buffer has: such a struct is no part of another type
def Whole.is_inner_one(b2: Bool, +x: U32, +e: De.Env) -> Bool:
  match b2:
    case True{}: False{}
    case False{}: Bool.not(De.Env.has(e, x, 3))

def Whole.are_inner.go(ids: List<&2, U32>, ok: Bool, +w: Whole) -> Bool:
  match ids ok:
    case _ False{}: False{}
    case Nil{} True{}: True{}
    case Con{+x, rest} True{}:
      Whole.are_inner.go(rest, Whole.is_inner_one(De.Env.has(Whole.env(w), x, 2), x, Whole.env(w)), w)

def Whole.are_inner(ids: List<&2, U32>, +w: Whole) -> Bool:
  Whole.are_inner.go(ids, True{}, w)

def Opc.is_array(o: Sx.Opc) -> Bool:
  match o:
    case Sx.Opc.TypeArray{}:
      True{}
    case Sx.Opc.TypeRuntimeArray{}:
      True{}
    case _:
      False{}

def Opc.is_struct(o: Sx.Opc) -> Bool:
  match o:
    case Sx.Opc.TypeStruct{}:
      True{}
    case _:
      False{}

def Opc.is_variable(o: Sx.Opc) -> Bool:
  match o:
    case Sx.Opc.Variable{}:
      True{}
    case _:
      False{}

def Opc.is_rounded(o: Sx.Opc) -> Bool:
  match o:
    case Sx.Opc.FAdd{}:
      True{}
    case Sx.Opc.FSub{}:
      True{}
    case Sx.Opc.FMul{}:
      True{}
    case _:
      False{}

# whether a decoration of the kind k, with its operands, may be on what the instruction o makes: Block and BufferBlock on a
# struct, ArrayStride (6) on an array, BuiltIn (11), Binding (33) and DescriptorSet (34) on a variable, NoContraction (42) on
# what rounds
def Deco.fits(xs: List<&2, U32>, o: Sx.Opc, k: U32) -> Bool:
  match xs:
    case Nil{}:
      match k:
        case 2:
          Opc.is_struct(o)
        case 3:
          Opc.is_struct(o)
        case 42:
          Opc.is_rounded(o)
        case _:
          False{}
    case Con{_, Nil{}}:
      match k:
        case 6:
          Opc.is_array(o)
        case 11:
          Opc.is_variable(o)
        case 33:
          Opc.is_variable(o)
        case 34:
          Opc.is_variable(o)
        case _:
          False{}
    case _:
      False{}

def Ty.members(t: Sx.Ty) -> Nat:
  match t:
    case Sx.Ty{_, Sx.Shape.group{_, ms}}:
      List.length(&2, Sx.Member, ms)
    case _:
      0n

def Numbers.are_zero.go(ns: List<&2, U32>, ok: Bool) -> Bool:
  match ns ok:
    case _ False{}: False{}
    case Nil{} True{}: True{}
    case Con{n, rest} True{}: Numbers.are_zero.go(rest, U32.is_eq(n, 0))

def Numbers.are_zero(ns: List<&2, U32>) -> Bool:
  Numbers.are_zero.go(ns, True{})

def Const.type(c: Sx.Const) -> Sx.Ty:
  match c:
    case Sx.Const{t, _}:
      t

def Const.types(ids: List<&2, U32>, +e: De.Env) -> Maybe<&2, List<&2, Sx.Ty>>:
  match ids:
    case Nil{}:
      Some{Nil{}}
    case Con{x, rest}:
      Maybe.bind(&2, Sx.Const, List<&2, Sx.Ty>, De.Env.const(e, x), c => Maybe.map(&2, List<&2, Sx.Ty>, List<&2, Sx.Ty>,
        ts => Con{Const.type(c), ts}, Const.types(rest, e)))

def Shape.pointer_class(k: Sx.Shape) -> U32:
  match k:
    case Sx.Shape.pointer{s, _}:
      Storage.number(s)
    case _:
      0

def Ty.gives(f: Sx.Ty, t: U32) -> Bool:
  match f:
    case Sx.Ty{_, Sx.Shape.function{out, _}}:
      U32.is_eq(Sx.Ty.id(out), t)
    case _:
      False{}

def Whole.type_is(w: Whole, t: U32, f: Sx.Ty -> Bool) -> Bool:
  Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, f, De.Env.type(Whole.env(w), t)))

# whether the memory operands of an access are none, or NonPrivatePointer alone with the memory model of Vulkan
def Whole.accesses(+w: Whole, ms: List<&2, U32>) -> Bool:
  match ms:
    case Nil{}:
      True{}
    case Con{m, Nil{}}:
      U32.is_eq(m, 32) && De.Env.vulkan(Whole.env(w))
    case _:
      False{}

# whether an instruction keeps the rules that its decoded form no longer shows
def Raw.is_valid(o: Sx.Opc, xs: List<&2, U32>, +w: Whole) -> Bool:
  match o xs:
    case Sx.Opc.Capability{} Con{+n, Nil{}}:
      (Bool.not(List.contains(~U32, ~U32.is_eq, [4464, 4466, 4467], n)) || Whole.since(w, 4)) && (Bool.not(List.contains(~U32, ~U32.is_eq, [5345, 5346], n)) || Whole.since(w, 5))
    case Sx.Opc.EntryPoint{} Con{_, Con{_, +ws}}:
      Numbers.are_distinct(De.Words.after(ws))
    case Sx.Opc.ExecutionMode{} Con{_, Con{+k, _}}:
      U32.is_eq(k, 17) || Whole.since(w, 4)
    case Sx.Opc.Decorate{} Con{x, Con{+k, ys}}:
      (Bool.not(U32.is_eq(k, 3)) || Bool.not(Whole.since(w, 3))) && Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Deco.fits(ys, p, k), Whole.maker(w, x)))
    case Sx.Opc.MemberDecorate{} Con{x, Con{+m, Con{35, Con{_, Nil{}}}}}:
      U32.is_lt(m, 16384) && Whole.type_is(w, x, t => Nat.is_lt(U32.to_nat(m), Ty.members(t)))
    case Sx.Opc.TypeInt{} Con{_, Con{_, Con{s, Nil{}}}}:
      U32.is_lt(s, 2)
    case Sx.Opc.TypeArray{} Con{_, Con{t, _}}:
      Whole.are_inner([t], w)
    case Sx.Opc.TypeRuntimeArray{} Con{_, Con{t, _}}:
      Whole.are_inner([t], w)
    case Sx.Opc.TypeStruct{} Con{_, ts}:
      Whole.are_inner(ts, w)
    case Sx.Opc.TypeFunction{} Con{_, ts}:
      Whole.are_inner(ts, w)
    case Sx.Opc.TypePointer{} Con{_, Con{+s, Con{t, Nil{}}}}:
      Whole.is_class(w, s) && (U32.is_eq(s, 2) || U32.is_eq(s, 12) || Whole.are_inner([t], w))
    case Sx.Opc.ConstantTrue{} Con{t, _}:
      Whole.type_is(w, t, x => U32.is_eq(Shape.scalar(Sx.Ty.shape(x)), 0))
    case Sx.Opc.ConstantFalse{} Con{t, _}:
      Whole.type_is(w, t, x => U32.is_eq(Shape.scalar(Sx.Ty.shape(x)), 0))
    case Sx.Opc.ConstantNull{} Con{t, _}:
      Whole.type_is(w, t, x => Ty.is_data(x))
    case Sx.Opc.Undef{} Con{t, _}:
      Whole.type_is(w, t, x => Ty.is_data(x))
    case Sx.Opc.ConstantComposite{} Con{t, Con{_, ys}}:
      Maybe.holds(Maybe.map(&2, List<&2, Sx.Ty>, Bool, ts => Whole.type_is(w, t, x => Ty.takes(x, ts)), Const.types(ys, Whole.env(w))))
    case Sx.Opc.Variable{} Con{t, Con{_, Con{+s, _}}}:
      Whole.is_class(w, s) && Whole.type_is(w, t, x => U32.is_eq(Shape.pointer_class(Sx.Ty.shape(x)), Bool.pick(U32, U32.is_eq(s, 12), 2, s)))
    case Sx.Opc.Function{} Con{t, Con{_, Con{c, Con{f, Nil{}}}}}:
      U32.is_eq(c, 0) && Whole.type_is(w, f, x => Ty.gives(x, t))
    case Sx.Opc.Load{} Con{_, Con{_, Con{_, ms}}}:
      Whole.accesses(w, ms)
    case Sx.Opc.Store{} Con{_, Con{_, ms}}:
      Whole.accesses(w, ms)
    case Sx.Opc.CopyMemory{} Con{_, Con{_, ms}}:
      List.is_empty(&2, U32, ms)
    case Sx.Opc.SelectionMerge{} Con{_, c}:
      Numbers.are_zero(c)
    case Sx.Opc.LoopMerge{} Con{_, Con{_, c}}:
      Numbers.are_zero(c)
    case Sx.Opc.BranchConditional{} Con{_, Con{_, Con{_, more}}}:
      List.is_empty(&2, U32, more)
    case Sx.Opc.Capability{} _:
      False{}
    case Sx.Opc.EntryPoint{} _:
      False{}
    case Sx.Opc.ExecutionMode{} _:
      False{}
    case Sx.Opc.Decorate{} _:
      False{}
    case Sx.Opc.MemberDecorate{} _:
      False{}
    case Sx.Opc.TypeInt{} _:
      False{}
    case Sx.Opc.TypeArray{} _:
      False{}
    case Sx.Opc.TypeRuntimeArray{} _:
      False{}
    case Sx.Opc.TypeStruct{} _:
      False{}
    case Sx.Opc.TypeFunction{} _:
      False{}
    case Sx.Opc.TypePointer{} _:
      False{}
    case Sx.Opc.ConstantTrue{} _:
      False{}
    case Sx.Opc.ConstantFalse{} _:
      False{}
    case Sx.Opc.ConstantNull{} _:
      False{}
    case Sx.Opc.Undef{} _:
      False{}
    case Sx.Opc.ConstantComposite{} _:
      False{}
    case Sx.Opc.Variable{} _:
      False{}
    case Sx.Opc.Function{} _:
      False{}
    case Sx.Opc.Load{} _:
      False{}
    case Sx.Opc.Store{} _:
      False{}
    case Sx.Opc.CopyMemory{} _:
      False{}
    case Sx.Opc.SelectionMerge{} _:
      False{}
    case Sx.Opc.LoopMerge{} _:
      False{}
    case Sx.Opc.BranchConditional{} _:
      False{}
    case _ _:
      True{}

def Raws.are_valid(rs: List<&2, De.Raw>, +w: Whole) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{De.Raw{o, xs}, rest}:
      Raw.is_valid(o, xs, w) && Raws.are_valid(rest, w)

# The whole
# ---------

# whether a declared name is there once: a decoration of an id, or of a member of it
def Decos.are_distinct(ds: List<&2, De.Deco>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{De.Deco{m, k, _}, +rest}:
      Maybe.is_none(&2, List<&2, U32>, De.Decos.find(rest, m, k)) && Decos.are_distinct(rest)

def Decos.are_valid(t: Tr.Tree<List<&2, De.Deco>>) -> Bool:
  match t:
    case Tr.Tree.none{}:
      True{}
    case Tr.Tree.leaf{ds}:
      Decos.are_distinct(ds)
    case Tr.Tree.node{a, b}:
      Decos.are_valid(a) && Decos.are_valid(b)

def Types.list(t: Tr.Tree<Sx.Ty>, more: List<&2, Sx.Ty>) -> List<&2, Sx.Ty>:
  match t:
    case Tr.Tree.none{}:
      more
    case Tr.Tree.leaf{x}:
      Con{x, more}
    case Tr.Tree.node{a, b}:
      Types.list(a, Types.list(b, more))

# whether two shapes with no parts that a decoration may tell apart are one: no two types may be so
def Shape.is_same(a: Sx.Shape, b: Sx.Shape) -> Bool:
  match a b:
    case Sx.Shape.void{} Sx.Shape.void{}:
      True{}
    case Sx.Shape.bool{} Sx.Shape.bool{}:
      True{}
    case Sx.Shape.float{} Sx.Shape.float{}:
      True{}
    case Sx.Shape.int{w, s} Sx.Shape.int{x, t}:
      Bool.not(Bool.xor(w, x)) && Bool.not(Bool.xor(s, t))
    case Sx.Shape.group{Sx.Group.vector{n}, Con{x, _}} Sx.Shape.group{Sx.Group.vector{m}, Con{y, _}}:
      U32.is_eq(n, m) && Sx.Ty.is_eq(Sx.Member.type(x), Sx.Member.type(y))
    case Sx.Shape.pointer{s, x} Sx.Shape.pointer{t, y}:
      U32.is_eq(Storage.number(s), Storage.number(t)) && Sx.Ty.is_eq(x, y)
    case Sx.Shape.function{x, xs} Sx.Shape.function{y, ys}:
      Sx.Ty.is_eq(x, y) && Tys.are_eq(xs, ys)
    case _ _:
      False{}

def Types.have(ts: List<&2, Sx.Ty>, +k: Sx.Shape) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case Con{t, rest}:
      Shape.is_same(Sx.Ty.shape(t), k) || Types.have(rest, k)

def Types.are_valid(ts: List<&2, Sx.Ty>) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{+t, +rest}:
      Ty.is_formed(t) && Bool.not(Types.have(rest, Sx.Ty.shape(t))) && Types.are_valid(rest)

def Numbers.of(n: Maybe<&2, U32>) -> List<&2, U32>:
  match n:
    case Some{x}:
      [x]
    case None{}:
      Nil{}

# a built-in input: three unsigned numbers, or one for LocalInvocationIndex (29)
def Ty.is_input(t: Sx.Ty, +n: U32) -> Bool:
  +x = t
  Ty.is_unsigned(x) && Form.is_eq(Ty.form(x), Form{1, Bool.pick(U32, U32.is_eq(n, 29), 1, 3)}) && List.contains(~U32, ~U32.is_eq, [24, 26, 27, 28, 29], n)

def Global.fits(s: Sx.Storage, id: U32, +t: Sx.Ty, binding: Maybe<&2, U32>, builtin: Maybe<&2, U32>, +w: Whole) -> Bool:
  match s:
    case Sx.Storage.buffer{}:
      Maybe.is_some(&2, U32, binding) && Maybe.is_none(&2, U32, builtin) && Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), De.Env.number(Whole.env(w), id, None{}, 34)))
        && De.Env.has(Whole.env(w), Sx.Ty.id(t), Whole.block(w)) && Layout.is_buffer(t)
    case Sx.Storage.input{}:
      Maybe.is_none(&2, U32, binding) && Bool.not(De.Env.has(Whole.env(w), id, 34)) && Maybe.holds(Maybe.map(&2, U32, Bool, n => Ty.is_input(t, n), builtin))
    case Sx.Storage.private{}:
      Maybe.is_none(&2, U32, binding) && Bool.not(De.Env.has(Whole.env(w), id, 34)) && Maybe.is_none(&2, U32, builtin) && Layout.is_plain([Sx.Member{t, None{}}])
    case Sx.Storage.function{}:
      False{}

def Global.is_valid(g: Sx.Global, +w: Whole) -> Bool:
  match g:
    case Sx.Global{+id, _, +t, s, init, +binding, +builtin}:
      Maybe.is_none(&2, Sx.Val, init) && Global.fits(s, id, t, binding, builtin, w)

def Globals.are_valid(gs: List<&2, Sx.Global>, +w: Whole) -> Bool:
  match gs:
    case Nil{}:
      True{}
    case Con{g, rest}:
      Global.is_valid(g, w) && Globals.are_valid(rest, w)

def Globals.bindings(gs: List<&2, Sx.Global>) -> List<&2, U32>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{Sx.Global{_, _, _, _, _, b, _}, rest}:
      match b:
        case Some{x}: Con{x, Globals.bindings(rest)}
        case None{}: Globals.bindings(rest)

def Globals.builtins(gs: List<&2, Sx.Global>) -> List<&2, U32>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{Sx.Global{_, _, _, _, _, _, b}, rest}:
      match b:
        case Some{x}: Con{x, Globals.builtins(rest)}
        case None{}: Globals.builtins(rest)

# the ids of the variables that the interface names: from 1.4 on all, before that the inputs
def Globals.interface(gs: List<&2, Sx.Global>, +all: Bool) -> List<&2, U32>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{Sx.Global{id, _, _, s, _, _, _}, rest}:
      Numbers.con(Bool.not(all || U32.is_eq(Storage.number(s), 1)), id, Globals.interface(rest, all))

def Raws.capabilities(rs: List<&2, De.Raw>) -> List<&2, U32>:
  match rs:
    case Con{De.Raw{Sx.Opc.Capability{}, xs}, rest}:
      List.append(&2, U32, xs, Raws.capabilities(rest))
    case _:
      Nil{}

def Raws.models(rs: List<&2, De.Raw>, n: Nat) -> Nat:
  match rs:
    case Nil{}:
      n
    case Con{De.Raw{Sx.Opc.MemoryModel{}, _}, rest}:
      Raws.models(rest, 1n+n)
    case Con{_, rest}:
      Raws.models(rest, n)

def Types.have_wide.go(ts: List<&2, Sx.Ty>, hit: Bool) -> Bool:
  match ts hit:
    case _ True{}: True{}
    case Nil{} False{}: False{}
    case Con{t, rest} False{}: Types.have_wide.go(rest, U32.is_eq(Shape.scalar(Sx.Ty.shape(t)), 2))

def Types.have_wide(ts: List<&2, Sx.Ty>) -> Bool:
  Types.have_wide.go(ts, False{})

# a mode of the entry point f: LocalSize (17), or one for floats of 32 bits with its capability
def Mode.fits(k: U32, +xs: List<&2, U32>, +caps: List<&2, U32>) -> Bool:
  match k:
    case 17:
      Nat.is_eq(List.length(&2, U32, xs), 3n)
    case 4459:
      De.Words.are_eq(xs, [32]) && Numbers.has(caps, 4464)
    case 4461:
      De.Words.are_eq(xs, [32]) && Numbers.has(caps, 4466)
    case 4462:
      De.Words.are_eq(xs, [32]) && Numbers.has(caps, 4467)
    case _:
      False{}

def Mode.is_valid(m: De.Mode, +f: U32, +caps: List<&2, U32>) -> Bool:
  match m:
    case De.Mode{g, k, xs}:
      U32.is_eq(g, f) && Mode.fits(k, xs, caps)

def Modes.are_valid.go(ms: List<&2, De.Mode>, ok: Bool, +f: U32, +caps: List<&2, U32>) -> Bool:
  match ms ok:
    case _ False{}: False{}
    case Nil{} True{}: True{}
    case Con{m, rest} True{}: Modes.are_valid.go(rest, Mode.is_valid(m, f, caps), f, caps)

def Modes.are_valid(ms: List<&2, De.Mode>, +f: U32, +caps: List<&2, U32>) -> Bool:
  Modes.are_valid.go(ms, True{}, f, caps)

def Modes.kinds(ms: List<&2, De.Mode>) -> List<&2, U32>:
  match ms:
    case Nil{}:
      Nil{}
    case Con{De.Mode{_, k, _}, rest}:
      Con{k, Modes.kinds(rest)}

# at most 128 lanes in a group, which each driver allows
def Three.is_size(t: Sx.Three) -> Bool:
  match t:
    case Sx.Three{+x, +y, +z}:
      U32.is_lt(0, x) && U32.is_lt(0, y) && U32.is_lt(0, z) && U32.is_lt(x, 129) && U32.is_lt(y, 129) && U32.is_lt(z, 65)
        && U32.is_lt(U32.mul(x, U32.mul(y, z)), 129)

def Funs.callees(fs: List<&2, Sx.Fun>, +n: U32, t: Tr.Tree<Callee>) -> Tr.Tree<Callee>:
  match fs:
    case Nil{}:
      t
    case Con{Sx.Fun{f, ty, _, _}, rest}:
      Funs.callees(rest, U32.inc(n), Tr.Tree.set(Callee, t, f, Callee{ty, n}))

def Ty.is_entry(t: Sx.Ty) -> Bool:
  match t:
    case Sx.Ty{_, Sx.Shape.function{out, Nil{}}}:
      Shape.is_void(Sx.Ty.shape(out))
    case _:
      False{}

def Funs.have_entry.go(fs: List<&2, Sx.Fun>, hit: Bool, +f: U32) -> Bool:
  match fs hit:
    case _ True{}: True{}
    case Nil{} False{}: False{}
    case Con{Sx.Fun{g, t, _, _}, rest} False{}:
      Funs.have_entry.go(rest, U32.is_eq(g, f) && Ty.is_entry(t), f)

def Funs.have_entry(fs: List<&2, Sx.Fun>, +f: U32) -> Bool:
  Funs.have_entry.go(fs, False{}, f)

def Consts.types(cs: Tr.Tree<Sx.Const>) -> Tr.Tree<Sx.Ty>:
  match cs:
    case Tr.Tree.none{}:
      Tr.Tree.none{}
    case Tr.Tree.leaf{c}:
      Tr.Tree.leaf{Const.type(c)}
    case Tr.Tree.node{a, b}:
      Tr.Tree.node{Consts.types(a), Consts.types(b)}

def Globals.types(gs: List<&2, Sx.Global>, vs: Tr.Tree<Sx.Ty>) -> Tr.Tree<Sx.Ty>:
  match gs:
    case Nil{}:
      vs
    case Con{Sx.Global{id, p, _, _, _, _, _}, rest}:
      Globals.types(rest, Tr.Tree.set(Sx.Ty, vs, id, p))

def Entries.ids(es: List<&2, De.Entry>) -> List<&2, U32>:
  match es:
    case Con{De.Entry{_, _, _, ids}, _}:
      ids
    case Nil{}:
      Nil{}

def Env.types_list(e: De.Env) -> List<&2, Sx.Ty>:
  match e:
    case De.Env{_, _, ts, _, _, _, _}:
      Types.list(ts, Nil{})

def Env.decorations(e: De.Env) -> Tr.Tree<List<&2, De.Deco>>:
  match e:
    case De.Env{_, ds, _, _, _, _, _}:
      ds

def Whole.has_types(+w: Whole, +caps: List<&2, U32>, +ts: List<&2, Sx.Ty>) -> Bool:
  Types.are_valid(ts) && (Bool.not(Types.have_wide(ts)) || Numbers.has(caps, 11)) && Decos.are_valid(Env.decorations(Whole.env(w)))

def Whole.has_globals(+w: Whole, +gs: List<&2, Sx.Global>) -> Bool:
  Globals.are_valid(gs, w) && Numbers.are_distinct(Globals.bindings(gs)) && Numbers.are_distinct(Globals.builtins(gs))
    && Numbers.are_all(Globals.interface(gs, Whole.since(w, 4)), Entries.ids(De.Env.entries(Whole.env(w))))

def Whole.has_modes(+w: Whole, +f: U32, +caps: List<&2, U32>, size: Sx.Three) -> Bool:
  Numbers.has(caps, 1) && Bool.not(Bool.xor(Numbers.has(caps, 5345), De.Env.vulkan(Whole.env(w)))) && Three.is_size(size)
    && Nat.is_eq(List.length(&2, De.Entry, De.Env.entries(Whole.env(w))), 1n) && Modes.are_valid(De.Env.modes(Whole.env(w)), f, caps)
    && Numbers.are_distinct(Modes.kinds(De.Env.modes(Whole.env(w))))

def Whole.has_funs.or(ok: Bool, fs: List<&2, Sx.Fun>, vs: Tr.Tree<Sx.Ty>, consts: Tr.Tree<Sx.Const>, cs: Tr.Tree<Callee>, f: U32) -> Bool:
  match ok:
    case True{}: True{}
    case False{}: Funs.are_valid(fs, vs, Known{consts, cs, f, False{}}, 0)

def Whole.has_funs(+w: Whole, +f: U32, +fs: List<&2, Sx.Fun>) -> Bool:
  +vs = Globals.types(De.Env.globals(Whole.env(w)), Consts.types(De.Env.consts(Whole.env(w))))
  +cs = Funs.callees(fs, 0, Tr.Tree.none{})
  Funs.have_entry(fs, f) && Whole.has_funs.or(Funs.are_valid(fs, vs, Known{De.Env.consts(Whole.env(w)), cs, f, True{}}, 0), fs, vs, De.Env.consts(Whole.env(w)), cs, f)

def Whole.is_valid(+w: Whole, +rs: List<&2, De.Raw>, m: Sx.Module) -> Bool:
  match m:
    case Sx.Module{_, +f, size, _, _, gs, fs}:
      Raws.are_valid(rs, w) && Nat.is_eq(Raws.models(rs, 0n), 1n) && Whole.has_types(w, Raws.capabilities(rs), Env.types_list(Whole.env(w)))
        && Whole.has_globals(w, gs) && Whole.has_modes(w, f, Raws.capabilities(rs), size) && Whole.has_funs(w, f, fs)

def Head.env(h: De.Head) -> De.Env:
  match h:
    case De.Head{e, _, _}:
      e

def Module.entry(m: Sx.Module) -> U32:
  match m:
    case Sx.Module{_, f, _, _, _, _, _}:
      f

# the instructions come from 1 on: the first one is none, which the decoder makes before it reads
def Module.check(+rs: List<&2, De.Raw>, v: U32, bound: U32, +m: Sx.Module) -> Bool:
  Maybe.holds(Maybe.bind(&2, De.Head, Bool, De.Head.go(rs, Some{De.Env.new()}, Nil{}), h => Maybe.map(&2, Order, Bool,
    o => Whole.is_valid(Whole{v, Head.env(h), Order.ids(o), Module.entry(m)}, rs, m), Order.go(rs, Some{Order{0, Tr.Tree.none{}}}, bound))))

def Raws.tail(rs: List<&2, De.Raw>) -> List<&2, De.Raw>:
  match rs:
    case Con{_, rest}:
      rest
    case Nil{}:
      Nil{}

# whether the words are a valid module with a compute entry point of the name
def Module.is_valid(+ws: List<&2, U32>, name: List<&2, U32>) -> Bool:
  match ws:
    case Con{m, Con{v, Con{g, Con{+bound, Con{z, +rest}}}}}:
      U32.is_lt(bound, 4194304) && Maybe.holds(Maybe.bind(&2, List<&2, De.Raw>, Bool, De.Module.raws(rest),
        rs => Maybe.map(&2, Sx.Module, Bool, x => Module.check(Raws.tail(rs), v, bound, x), De.Module.decode(Con{m, Con{v, Con{g, Con{bound, Con{z, rest}}}}}, name))))
    case _:
      False{}
