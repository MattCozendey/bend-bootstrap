import Base
import ../../Shared/shared.bend as Sd
import ./store.bend as S
import ./read.bend as R

# Known
# =====
#
# What the rules know of a book before it is read: some names, which have the first numbers, and the
# bodies of the five defs that take a whole number in one step (eval.bend, "Numbers"). A def has such a
# rule only when its body is the one here, whatever its name says.

# Names
# -----

# the names of the numbers 1 to 11: Q0, Q1, Q2, (), Succ, Zero, Nat.add, Nat.double, Nat.cmp, Nat.sub, Nat.mul
def Known.names() -> List<&2, List<&2, U32>>:
  [
    [81, 48],
    [81, 49],
    [81, 50],
    [40, 41],
    [83, 117, 99, 99],
    [90, 101, 114, 111],
    [78, 97, 116, 46, 97, 100, 100],
    [78, 97, 116, 46, 100, 111, 117, 98, 108, 101],
    [78, 97, 116, 46, 99, 109, 112],
    [78, 97, 116, 46, 115, 117, 98],
    [78, 97, 116, 46, 109, 117, 108]]

def Name.next(b: U32, r: R.Named) -> R.Named:
  match r:
    case R.Named{ns, k}:
      R.Name.byte(ns, b, k)

# the name with these bytes
def Name.of(bs: List<&2, U32>, ns: R.Names) -> R.Named:
  match bs:
    case Nil{}:
      R.Named{ns, 0}
    case Con{b, rest}:
      Name.next(b, Name.of(rest, ns))

def Named.names(r: R.Named) -> R.Names:
  match r:
    case R.Named{ns, _}:
      ns

def Named.dense(r: R.Named) -> R.Names:
  match r:
    case R.Named{ns, k}:
      Named.names(R.Name.dense(ns, k))

# numbers for the names ks, in their order
def Names.add(ks: List<&2, List<&2, U32>>, ns: R.Names) -> R.Names:
  match ks:
    case Nil{}:
      ns
    case Con{k, rest}:
      Names.add(rest, Named.dense(Name.of(k, ns)))

# Bodies
# ------
#
# The tokens of each body: 256 times the tag, and the argument.

type Known is Data:
  Known{add: U32, double: U32, cmp: U32, sub: U32, mul: U32}

# Nat.add
def Known.add() -> List<&2, U32>:
  [
    1280, 1647, 1650, 1637, 1626, 1280, 1577, 1576, 256, 768, 3584, 5376, 7424, 7168, 1280, 1635, 1635, 1653,
    1619, 256, 1280, 1577, 1576, 256, 256, 1280, 1635, 1635, 1653, 1619, 6912, 256, 256, 256, 1280, 1636, 1636,
    1633, 1582, 1652, 1633, 1614, 3840, 768, 1024, 3584, 5632, 768, 3584, 5632, 1280, 1577, 1576, 6912, 6144,
    6144, 5376, 7424, 7168, 5376, 6400, 7424, 7168, 7168, 6400]

# Nat.double
def Known.double() -> List<&2, U32>:
  [
    1280, 1647, 1650, 1637, 1626, 1280, 1577, 1576, 256, 1280, 1647, 1650, 1637, 1626, 6912, 1280, 1577, 1576,
    6912, 6144, 7424, 7168, 1280, 1635, 1635, 1653, 1619, 256, 1280, 1577, 1576, 256, 1280, 1635, 1635, 1653,
    1619, 6912, 256, 256, 1280, 1635, 1635, 1653, 1619, 6912, 256, 256, 1280, 1637, 1644, 1634, 1653, 1647,
    1636, 1582, 1652, 1633, 1614, 3840, 768, 3584, 5632, 1280, 1577, 1576, 6912, 6144, 6144, 1280, 1577, 1576,
    6912, 6144, 6144, 7424, 7168, 5376, 6400, 7424, 7168, 7168, 6400]

# Nat.cmp
def Known.cmp() -> List<&2, U32>:
  [
    1280, 1647, 1650, 1637, 1626, 1280, 1577, 1576, 1280, 1647, 1650, 1637, 1626, 1280, 1577, 1576, 256, 1280,
    1617, 1605, 6912, 1280, 1577, 1576, 6912, 6144, 7424, 7168, 1280, 1635, 1635, 1653, 1619, 256, 1280, 1577,
    1576, 256, 1280, 1620, 1612, 6912, 1280, 1577, 1576, 6912, 6144, 7424, 7168, 5376, 6400, 7424, 7168, 7168,
    6400, 7424, 7168, 1280, 1635, 1635, 1653, 1619, 256, 1280, 1577, 1576, 1280, 1647, 1650, 1637, 1626, 1280,
    1577, 1576, 256, 1280, 1620, 1607, 6912, 1280, 1577, 1576, 6912, 6144, 7424, 7168, 1280, 1635, 1635, 1653,
    1619, 256, 1280, 1577, 1576, 256, 256, 1280, 1648, 1645, 1635, 1582, 1652, 1633, 1614, 3840, 768, 1024,
    3584, 5632, 768, 3584, 5632, 7424, 7168, 5376, 6400, 7424, 7168, 7168, 6400, 7424, 7168, 5376, 6400, 7424,
    7168, 7168, 6400]

# Nat.sub
def Known.sub() -> List<&2, U32>:
  [
    1280, 1647, 1650, 1637, 1626, 1280, 1577, 1576, 256, 256, 1280, 1647, 1650, 1637, 1626, 6912, 1280, 1577,
    1576, 6912, 6144, 5376, 7424, 7168, 1280, 1635, 1635, 1653, 1619, 512, 1280, 1577, 1576, 1280, 1647, 1650,
    1637, 1626, 1280, 1577, 1576, 256, 1280, 1635, 1635, 1653, 1619, 6912, 256, 768, 3584, 1280, 1577, 1576,
    6912, 6144, 6144, 7424, 7168, 1280, 1635, 1635, 1653, 1619, 256, 1280, 1577, 1576, 256, 256, 1280, 1634,
    1653, 1651, 1582, 1652, 1633, 1614, 3840, 768, 1024, 3584, 5632, 768, 3584, 5632, 7424, 7168, 5376, 6400,
    7424, 7168, 7168, 6400, 7424, 7168, 5376, 6400, 7424, 7168, 7168, 6400]

# Nat.mul
def Known.mul() -> List<&2, U32>:
  [
    1280, 1647, 1650, 1637, 1626, 1280, 1577, 1576, 512, 256, 1280, 1647, 1650, 1637, 1626, 6912, 1280, 1577,
    1576, 6912, 6144, 5376, 7424, 7168, 1280, 1635, 1635, 1653, 1619, 256, 1280, 1577, 1576, 512, 256, 256,
    1280, 1636, 1636, 1633, 1582, 1652, 1633, 1614, 3840, 768, 3584, 5632, 512, 256, 1280, 1644, 1653, 1645,
    1582, 1652, 1633, 1614, 3840, 768, 1024, 3584, 5632, 768, 3584, 5632, 5632, 5376, 7424, 7168, 5376, 6400,
    7424, 7168, 7168, 6400]

def Reader.token(r: R.Reader, +x: U32) -> R.Reader:
  R.Reader.token(r, Sd.Byte.from_u32(U32.shrn(x, 8n)), Sd.Byte.from_u32(x))

def Reader.tokens(xs: List<&2, U32>, r: R.Reader) -> R.Reader:
  match xs:
    case Nil{}:
      r
    case Con{x, rest}:
      Reader.tokens(rest, Reader.token(r, x))

type Start is Type:
  Start{r: R.Reader, k: Known}

# the reader with nothing on its stack, and the bodies that were there
def Start.of(r: R.Reader) -> Start:
  match r:
    case R.Reader{s, ns, Con{mul, Con{sub, Con{cmp, Con{double, Con{add, Nil{}}}}}}, order, count, bad}:
      Start{R.Reader{s, ns, Nil{}, order, count, bad}, Known{add, double, cmp, sub, mul}}
    case R.Reader{s, ns, _, order, count, _}:
      Start{R.Reader{s, ns, Nil{}, order, count, True{}}, Known{0, 0, 0, 0, 0}}

def Start.new(r: R.Reader) -> Start:
  Start.of(
    Reader.tokens(
      Known.mul(),
      Reader.tokens(
        Known.sub(), Reader.tokens(Known.cmp(), Reader.tokens(Known.double(), Reader.tokens(Known.add(), r))))))

# Fast rules
# ----------

# the def x with the rule of the number f, when its body is the known one. ok: a def that the rule needs
# has its body too
type Rule is Type:
  Rule{defs: Array<S.Def>, ok: Bool}

def Rule.put(ok: Bool, defs: Array<S.Def>, k: U32, x: S.Def, f: U32) -> Rule:
  match ok x:
    case True{} S.Def{i, ty, v, o}:
      Rule{Array.set(S.Def, defs, k, S.Def{i, ty, v, U32.or(U32.shl(f), o)}), True{}}
    case False{} _:
      Rule{defs, False{}}

def Def.has(x: S.Def, body: U32) -> Bool:
  match x:
    case S.Def{i, _, v, _}:
      Bool.and(Bool.not(U32.is_zero(i)), U32.is_eq(v, body))

def Rule.at(r: Array<S.Def> & S.Def, ok: Bool, k: U32, body: U32, f: U32) -> Rule:
  (defs, +x) = r
  Rule.put(Bool.and(ok, Def.has(x, body)), defs, k, x, f)

def Rule.of(defs: Array<S.Def>, ok: Bool, +k: U32, body: U32, f: U32) -> Rule:
  Rule.at(Array.get(S.Def, defs, k), ok, k, body, f)

def Rule.defs(r: Rule) -> Array<S.Def>:
  match r:
    case Rule{defs, _}:
      defs

# a product is a sum of sums
def Rule.mul(r: Rule, body: U32) -> Array<S.Def>:
  match r:
    case Rule{defs, ok}:
      Rule.defs(Rule.of(defs, ok, 11, body, 5))

def Rules.of(defs: Array<S.Def>, k: Known) -> Array<S.Def>:
  match k:
    case Known{add, double, cmp, sub, mul}:
      Rule.mul(
        Rule.of(
          Rule.defs(Rule.of(Rule.defs(Rule.of(Rule.defs(Rule.of(defs, True{}, 8, double, 2)), True{}, 9, cmp, 3)), True{}, 10, sub, 4)),
          True{}, 7, add, 1),
        mul)

def World.rules(w: S.World, k: Known) -> S.World:
  match w:
    case S.World{book, bm, defs, same, seen, log, logged, turn, mark, open}:
      S.World{book, bm, Rules.of(defs, k), same, seen, log, logged, turn, mark, open}
