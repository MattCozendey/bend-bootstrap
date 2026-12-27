import Base
import ../../Shared/shared.bend as Sd
import ./store.bend as S
import ./read.bend as R

# Known
# =====
#
# What the rules know of a book before it is read: some names, which have the first numbers, and the
# bodies of the eight defs that take a whole number in one step (eval.bend, "Numbers"), and of those that
# they rest on. A def has such a rule only when these bodies are the ones here, whatever its name says.

# Names
# -----

# the names of the numbers 1 to 25: Q0, Q1, Q2, (), Succ, Zero, Nat.add, Nat.double, Nat.cmp, Nat.sub, Nat.mul,
# U32.from_nat, U32.inc, Word.inc, U32.lit0, U32, WCon, WNil, False, True, Word.zero, Word.from_nat of Shared, Tuple,
# Nat.divmod.go, Nat.divmod. A book writes _ as two of them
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
    [78, 97, 116, 46, 109, 117, 108],
    [85, 51, 50, 46, 102, 114, 111, 109, 95, 95, 110, 97, 116],
    [85, 51, 50, 46, 105, 110, 99],
    [87, 111, 114, 100, 46, 105, 110, 99],
    [85, 51, 50, 46, 108, 105, 116, 48],
    [85, 51, 50],
    [87, 67, 111, 110],
    [87, 78, 105, 108],
    [70, 97, 108, 115, 101],
    [84, 114, 117, 101],
    [87, 111, 114, 100, 46, 122, 101, 114, 111],
    [83, 104, 97, 114, 101, 100, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 51, 97, 95, 87, 111, 114, 100, 46, 102, 114, 111, 109, 95, 95, 110, 97, 116],
    [84, 117, 112, 108, 101],
    [78, 97, 116, 46, 100, 105, 118, 109, 111, 100, 46, 103, 111],
    [78, 97, 116, 46, 100, 105, 118, 109, 111, 100]]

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
  Known{add: U32, double: U32, cmp: U32, sub: U32, mul: U32, nat: U32, inc: U32, word: U32, zero: U32, wzero: U32, wnat: U32, go: U32, dm: U32}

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

# U32.from_nat
def Known.nat() -> List<&2, U32>:
  [
    1280, 1647, 1650, 1637, 1626, 1280, 1577, 1576, 1280, 1584, 1652, 1641, 1644, 1582, 1586, 1587, 1621,
    3840, 7424, 7168, 1280, 1635, 1635, 1653, 1619, 256, 1280, 1577, 1576, 256, 1280, 1635, 1646, 1641,
    1582, 1586, 1587, 1621, 3840, 256, 1280, 1652, 1633, 1646, 1631, 1631, 1645, 1647, 1650, 1638, 1582,
    1586, 1587, 1621, 3840, 768, 3584, 5632, 5632, 7424, 7168, 5376, 6400, 7424, 7168, 7168, 6400]

# n times as, before xs
def Toks.times(n: Nat, +as: List<&2, U32>, xs: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      xs
    case 1n+p:
      List.append(&2, U32, as, Toks.times(p, as, xs))

# start, n times as, mid, n times bs, end
def Toks.around(+n: Nat, as: List<&2, U32>, bs: List<&2, U32>, mid: List<&2, U32>, end: List<&2, U32>, start: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, start, Toks.times(n, as, List.append(&2, U32, mid, Toks.times(n, bs, end))))

# U32.inc. The width is 32 successors
def Known.inc() -> List<&2, U32>:
  Toks.around(
    32n,
    [
      256, 1280, 1635, 1635, 1653, 1619, 6912, 256],
    [
      6144, 1280, 1577, 1576, 6912, 6144],
    [
      256, 1280, 1647, 1650, 1637, 1626, 6912, 1280, 1577, 1576, 6912],
    [
      6144, 5632, 768, 3584, 5632, 1280, 1577, 1576, 6912, 6144, 6144, 7424, 7168, 5376, 6400, 7424, 7168,
      6400],
    [
      1280, 1586, 1587, 1621, 256, 1280, 1577, 1576, 256, 1280, 1586, 1587, 1621, 6912, 256, 256, 256, 1280,
      1635, 1646, 1641, 1582, 1636, 1650, 1647, 1623, 3840])

# Word.inc
def Known.word() -> List<&2, U32>:
  [
    1280, 1647, 1650, 1637, 1626, 1280, 1577, 1576, 256, 256, 1280, 1644, 1641, 1614, 1623, 6912, 1280,
    1577, 1576, 6912, 6144, 5376, 7424, 7168, 1280, 1635, 1635, 1653, 1619, 256, 1280, 1577, 1576, 1280,
    1646, 1647, 1603, 1623, 1280, 1637, 1651, 1644, 1633, 1606, 1280, 1577, 1576, 256, 1280, 1577, 1576,
    256, 1280, 1646, 1647, 1603, 1623, 6912, 256, 256, 1280, 1637, 1653, 1650, 1620, 6912, 1280, 1577, 1576,
    6912, 6144, 256, 768, 3584, 1280, 1577, 1576, 6912, 6144, 6144, 6144, 7424, 7168, 5376, 6400, 7424,
    7168, 1280, 1637, 1653, 1650, 1620, 1280, 1577, 1576, 256, 1280, 1577, 1576, 256, 1280, 1646, 1647,
    1603, 1623, 6912, 256, 256, 1280, 1637, 1651, 1644, 1633, 1606, 6912, 1280, 1577, 1576, 6912, 6144, 256,
    256, 256, 1280, 1635, 1646, 1641, 1582, 1636, 1650, 1647, 1623, 3840, 768, 1024, 3584, 5632, 768, 3584,
    5632, 1280, 1577, 1576, 6912, 6144, 6144, 6144, 7424, 7168, 5376, 6400, 7424, 7168, 7424, 7168, 7168,
    6400, 6400, 7424, 7168, 6400, 7424, 7168, 5376, 6400, 7424, 7168, 7168, 6400]

# U32.lit0, the literal 0
def Known.zero() -> List<&2, U32>:
  Toks.around(
    32n,
    [
      256, 256, 1280, 1646, 1647, 1603, 1623, 6912, 256, 256, 1280, 1637, 1651, 1644, 1633, 1606, 6912,
      1280, 1577, 1576, 6912, 6144],
    [
      6144, 1280, 1577, 1576, 6912, 6144, 6144],
    [
      256, 256, 1280, 1644, 1641, 1614, 1623, 6912, 1280, 1577, 1576, 6912],
    [
      6144, 1280, 1577, 1576, 6912, 6144, 6144],
    [
      256, 1280, 1586, 1587, 1621, 6912])

# Word.zero
def Known.wzero() -> List<&2, U32>:
  [
    1280, 1647, 1650, 1637, 1626, 1280, 1577, 1576, 256, 1280, 1644, 1641, 1614, 1623, 6912, 1280, 1577,
    1576, 6912, 6144, 7424, 7168, 1280, 1635, 1635, 1653, 1619, 256, 1280, 1577, 1576, 256, 1280, 1646,
    1647, 1603, 1623, 6912, 256, 256, 1280, 1637, 1651, 1644, 1633, 1606, 6912, 1280, 1577, 1576, 6912,
    6144, 256, 256, 1280, 1647, 1650, 1637, 1658, 1582, 1636, 1650, 1647, 1623, 3840, 768, 3584, 5632, 1280,
    1577, 1576, 6912, 6144, 6144, 6144, 7424, 7168, 5376, 6400, 7424, 7168, 7168, 6400]

# Word.from_nat of Shared
def Known.wnat() -> List<&2, U32>:
  [
    512, 1280, 1647, 1650, 1637, 1626, 1280, 1577, 1576, 256, 1280, 1647, 1650, 1637, 1658, 1582, 1636,
    1650, 1647, 1623, 3840, 768, 3584, 5632, 7424, 7168, 1280, 1635, 1635, 1653, 1619, 256, 1280, 1577,
    1576, 256, 256, 1280, 1635, 1646, 1641, 1582, 1636, 1650, 1647, 1623, 3840, 768, 1024, 3584, 5632, 256,
    512, 1280, 1652, 1633, 1646, 1631, 1631, 1645, 1647, 1650, 1638, 1582, 1636, 1650, 1647, 1623, 1631,
    1633, 1587, 1631, 1636, 1637, 1650, 1633, 1640, 1651, 1631, 1638, 1586, 1631, 1636, 1637, 1650, 1633,
    1640, 1619, 3840, 768, 1024, 3584, 5632, 768, 3584, 5632, 5632, 7424, 7168, 5376, 6400, 7424, 7168,
    7168, 6400, 5376]

# Nat.divmod.go
def Known.go() -> List<&2, U32>:
  [
    1280, 1647, 1650, 1637, 1626, 1280, 1577, 1576, 256, 256, 256, 256, 1280, 1637, 1644, 1648, 1653, 1620,
    6912, 256, 768, 1024, 3584, 256, 768, 3584, 1280, 1577, 1576, 6912, 6144, 6144, 6144, 5376, 5376, 5376,
    7424, 7168, 1280, 1635, 1635, 1653, 1619, 512, 1280, 1577, 1576, 1280, 1647, 1650, 1637, 1626, 1280, 1577,
    1576, 256, 256, 256, 256, 256, 256, 1280, 1647, 1639, 1582, 1636, 1647, 1645, 1654, 1641, 1636, 1582,
    1652, 1633, 1614, 3840, 768, 1024, 1024, 3584, 5632, 768, 3584, 5632, 256, 1280, 1635, 1635, 1653, 1619,
    6912, 256, 768, 1024, 3584, 1280, 1577, 1576, 6912, 6144, 6144, 5632, 256, 1280, 1647, 1650, 1637, 1626,
    6912, 1280, 1577, 1576, 6912, 6144, 5632, 5376, 5376, 7424, 7168, 1280, 1635, 1635, 1653, 1619, 256, 1280,
    1577, 1576, 256, 256, 256, 256, 256, 256, 1280, 1647, 1639, 1582, 1636, 1647, 1645, 1654, 1641, 1636,
    1582, 1652, 1633, 1614, 3840, 768, 1024, 1024, 1024, 3584, 5632, 768, 1024, 1024, 3584, 5632, 768, 1024,
    3584, 5632, 256, 1280, 1635, 1635, 1653, 1619, 6912, 256, 768, 3584, 1280, 1577, 1576, 6912, 6144, 6144,
    5632, 5376, 5376, 7424, 7168, 5376, 6400, 7424, 7168, 7168, 6400, 7424, 7168, 5376, 6400, 7424, 7168, 7168,
    6400]

# Nat.divmod
def Known.dm() -> List<&2, U32>:
  [
    512, 1280, 1647, 1650, 1637, 1626, 1280, 1577, 1576, 256, 1280, 1637, 1644, 1648, 1653, 1620, 6912, 256,
    256, 1280, 1647, 1650, 1637, 1626, 6912, 1280, 1577, 1576, 6912, 6144, 256, 768, 3584, 1280, 1577, 1576,
    6912, 6144, 6144, 6144, 7424, 7168, 1280, 1635, 1635, 1653, 1619, 256, 1280, 1577, 1576, 256, 256, 256,
    256, 1280, 1647, 1639, 1582, 1636, 1647, 1645, 1654, 1641, 1636, 1582, 1652, 1633, 1614, 3840, 768, 1024,
    3584, 5632, 768, 3584, 5632, 256, 1280, 1647, 1650, 1637, 1626, 6912, 1280, 1577, 1576, 6912, 6144, 5632,
    256, 1280, 1647, 1650, 1637, 1626, 6912, 1280, 1577, 1576, 6912, 6144, 5632, 7424, 7168, 5376, 6400, 7424,
    7168, 7168, 6400, 5376]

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
    case R.Reader{s, ns, Con{dm, Con{go, Con{wnat, Con{wzero, Con{zero, Con{word, Con{inc, Con{nat, Con{mul, Con{sub, Con{cmp, Con{double, Con{add, Nil{}}}}}}}}}}}}}}, order, count, bad}:
      Start{R.Reader{s, ns, Nil{}, order, count, bad}, Known{add, double, cmp, sub, mul, nat, inc, word, zero, wzero, wnat, go, dm}}
    case R.Reader{s, ns, _, order, count, _}:
      Start{R.Reader{s, ns, Nil{}, order, count, True{}}, Known{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}}

def Reader.sums(r: R.Reader) -> R.Reader:
  Reader.tokens(
    Known.mul(),
    Reader.tokens(Known.sub(), Reader.tokens(Known.cmp(), Reader.tokens(Known.double(), Reader.tokens(Known.add(), r)))))

# the bodies of U32.from_nat and those that it rests on, after the sums
def Reader.nats(r: R.Reader) -> R.Reader:
  Reader.tokens(Known.zero(), Reader.tokens(Known.word(), Reader.tokens(Known.inc(), Reader.tokens(Known.nat(), Reader.sums(r)))))

def Start.new(r: R.Reader) -> Start:
  Start.of(Reader.tokens(Known.dm(), Reader.tokens(Known.go(), Reader.tokens(Known.wnat(), Reader.tokens(Known.wzero(), Reader.nats(r))))))

# Fast rules
# ----------

# the def x with the rule of the number f, when its body is the known one. ok: a def that the rule needs
# has its body too, and is not opaque: a rule must not take a step that opens an opaque def. The number 0 is no rule, and
# what rests on it asks for the bodies at each use (Asked.inc of eval.bend)
type Rule is Type:
  Rule{defs: Array<S.Def>, ok: Bool}

def Rule.put(ok: Bool, defs: Array<S.Def>, k: U32, x: S.Def, f: U32) -> Rule:
  match ok x:
    case True{} S.Def{i, ty, v, +o}:
      +f = f
      Rule{Array.set(S.Def, defs, k, S.Def{i, ty, v, U32.or(U32.shl(f), o)}), Bool.or(U32.is_zero(f), U32.is_zero(U32.and(o, 1)))}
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

def Rule.look.at(r: Array<S.Def> & S.Def, ok: Bool, body: U32) -> Rule:
  (defs, +x) = r
  Rule{defs, Bool.and(ok, Def.has(x, body))}

# the def k has the body: the rule after it rests on it, and the def keeps its own rule
def Rule.look(r: Rule, +k: U32, body: U32) -> Rule:
  match r:
    case Rule{defs, ok}:
      Rule.look.at(Array.get(S.Def, defs, k), ok, body)

# the same for the next def, which rests on those before it
def Rule.next(r: Rule, k: U32, body: U32, f: U32) -> Rule:
  match r:
    case Rule{defs, ok}:
      Rule.of(defs, ok, k, body, f)

# Nat.mul rests on Nat.add
def Rules.sums(defs: Array<S.Def>, add: U32, double: U32, cmp: U32, sub: U32, mul: U32) -> Array<S.Def>:
  Rule.defs(
    Rule.next(
      Rule.of(
        Rule.defs(Rule.of(Rule.defs(Rule.of(Rule.defs(Rule.of(defs, True{}, 8, double, 2)), True{}, 9, cmp, 3)), True{}, 10, sub, 4)),
        True{}, 7, add, 1),
      11, mul, 5))

# U32.from_nat rests on U32.inc, Word.inc and the literal 0. The number 0 is no rule: it only looks at the body
def Rules.nat(defs: Array<S.Def>, nat: U32, inc: U32, word: U32, zero: U32) -> Array<S.Def>:
  Rule.defs(Rule.next(Rule.next(Rule.next(Rule.of(defs, True{}, 13, inc, 0), 14, word, 0), 15, zero, 0), 12, nat, 6))

# Word.from_nat of Shared rests on Word.inc, whose body the rule only looks at, as that of U32.from_nat put it, and on Word.zero
def Rules.wnat(defs: Array<S.Def>, word: U32, wzero: U32, wnat: U32) -> Array<S.Def>:
  Rule.defs(Rule.next(Rule.next(Rule.look(Rule{defs, True{}}, 14, word), 21, wzero, 0), 22, wnat, 7))

# Nat.divmod rests on Nat.divmod.go
def Rules.dm(defs: Array<S.Def>, go: U32, dm: U32) -> Array<S.Def>:
  Rule.defs(Rule.next(Rule.of(defs, True{}, 24, go, 0), 25, dm, 8))

def Rules.of(defs: Array<S.Def>, k: Known) -> Array<S.Def>:
  match k:
    case Known{add, double, cmp, sub, mul, nat, inc, +word, zero, wzero, wnat, go, dm}:
      Rules.dm(Rules.wnat(Rules.nat(Rules.sums(defs, add, double, cmp, sub, mul), nat, inc, word, zero), word, wzero, wnat), go, dm)

def World.rules(w: S.World, k: Known) -> S.World:
  match w:
    case S.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}:
      S.World{book, bm, Rules.of(defs, k), same, seen, log, logged, turn, mark, wtop, wera, open}
