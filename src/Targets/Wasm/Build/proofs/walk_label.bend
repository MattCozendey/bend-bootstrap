# Build: the name of a function says where it comes from
# ======================================================
#
# The name of a function of the def k is k, a sign for the side, and digits; so the last
# byte that is no digit tells the names apart, whatever bytes k has.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../shared/bytes.bend as By
import ../../../../Shared/proofs/kit.bend as Kt
import ../../shared/proofs/leb.bend as L
import ../../shared/proofs/parts.bend as Pt
import ../../shared/proofs/func.bend as F
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nu
import ../spec.bend as Sp
import ../../../../Compiler/Build/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nms

def Bs() -> Data:
  List<&2, Word(8n)>

# Digits
# ------

type Ten is Data:
  T0{}
  T1{}
  T2{}
  T3{}
  T4{}
  T5{}
  T6{}
  T7{}
  T8{}
  T9{}

def Ten.digit(t: Ten) -> U32:
  match t:
    case T0{}:
      48
    case T1{}:
      49
    case T2{}:
      50
    case T3{}:
      51
    case T4{}:
      52
    case T5{}:
      53
    case T6{}:
      54
    case T7{}:
      55
    case T8{}:
      56
    case T9{}:
      57

# each of ds is the digit of a number below ten
def Tens(ds: List<&2, U32>) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{d, rest}:
      K.P2(Sigma<&2, &2, Ten, t => {Ten.digit(t) == d : U32}>, Tens(rest))

def next.ten(t: Ten, +rest: List<&2, U32>, r: Tens(rest), f: @q: Tens(rest) -> Tens(Lk.Digits.next(rest))) -> Tens(Lk.Digits.next(Con{Ten.digit(t), rest})):
  match t:
    case T0{}:
      ((T1{}, {==}), r)
    case T1{}:
      ((T2{}, {==}), r)
    case T2{}:
      ((T3{}, {==}), r)
    case T3{}:
      ((T4{}, {==}), r)
    case T4{}:
      ((T5{}, {==}), r)
    case T5{}:
      ((T6{}, {==}), r)
    case T6{}:
      ((T7{}, {==}), r)
    case T7{}:
      ((T8{}, {==}), r)
    case T8{}:
      ((T9{}, {==}), r)
    case T9{}:
      ((T0{}, {==}), f(r))

def tens.next(ds: List<&2, U32>, h: Tens(ds)) -> Tens(Lk.Digits.next(ds)):
  match ds:
    case Nil{}:
      ((T1{}, {==}), Unit{})
    case Con{+d, +rest}:
      ((+t, e), r) = h
      %e : Tens(Lk.Digits.next(Con{_, rest}))
      next.ten(t, rest, r, q => tens.next(rest, q))

def tens.of(n: Nat) -> Tens(Nu.Digits.of(n)):
  match n:
    case 0n:
      ((T0{}, {==}), Unit{})
    case 1n+(+p):
      tens.next(Nu.Digits.of(p), tens.of(p))

# the digits as bytes, then r
def Digits.bytes(ds: List<&2, U32>, r: Bs()) -> Bs():
  match ds:
    case Nil{}:
      r
    case Con{d, rest}:
      By.Put(d, Digits.bytes(rest, r))

def back(bs: Bs(), r: Bs()) -> Bs():
  List.reverse.go(&2, Word(8n), bs, r)

def back.app(xs: Bs(), +ys: Bs(), +r: Bs()) -> {back(Pt.app(xs, ys), r) == back(ys, back(xs, r)) : Bs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      back.app(rest, ys, Con{x, r})

# Digits.put writes them the other way round
def digits.back(ds: List<&2, U32>, +s: Bs(), +r: Bs()) -> {back(Lk.Digits.put(ds, s), r) == back(s, Digits.bytes(ds, r)) : Bs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      digits.back(rest, By.Put(d, s), r)

def digit.home(t: Ten, +r: Bs()) -> {Sp.Name.home.back(By.Put(Ten.digit(t), r)) == Sp.Name.home.back(r) : Nt.Home}:
  match t:
    case T0{}:
      {==}
    case T1{}:
      {==}
    case T2{}:
      {==}
    case T3{}:
      {==}
    case T4{}:
      {==}
    case T5{}:
      {==}
    case T6{}:
      {==}
    case T7{}:
      {==}
    case T8{}:
      {==}
    case T9{}:
      {==}

# digits at the end of a name say nothing
def digits.home(ds: List<&2, U32>, +r: Bs(), h: Tens(ds)) -> {Sp.Name.home.back(Digits.bytes(ds, r)) == Sp.Name.home.back(r) : Nt.Home}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      ((+t, e), b) = h
      %e : {Sp.Name.home.back(By.Put(_, Digits.bytes(rest, r))) == Sp.Name.home.back(r) : Nt.Home}
      %Equal.sym(Nt.Home, Sp.Name.home.back(By.Put(Ten.digit(t), Digits.bytes(rest, r))), Sp.Name.home.back(Digits.bytes(rest, r)), digit.home(t, Digits.bytes(rest, r))) : {_ == Sp.Name.home.back(r) : Nt.Home}
      digits.home(rest, r, b)

# Names
# -----

def twice(+k: Bs()) -> {back(back(k, Nil{}), Nil{}) == k : Bs()}:
  Equal.trans(Bs(), back(back(k, Nil{}), Nil{}), Pt.app(k, Nil{}), k, Kt.rev.rev(Word(8n), k, Nil{}, Nil{}), Kt.app.nil(Word(8n), k))

def sign.home(s: Nt.Side, +k: Bs()) -> {Sp.Name.home.back(By.Put(Lk.Side.sign(s), back(k, Nil{}))) == Nt.Home.def{s, k} : Nt.Home}:
  match s:
    case Nt.Side.call{}:
      Equal.cong(Bs(), Nt.Home, j => Nt.Home.def{Nt.Side.call{}, j}, back(back(k, Nil{}), Nil{}), k, twice(k))
    case Nt.Side.value{}:
      Equal.cong(Bs(), Nt.Home, j => Nt.Home.def{Nt.Side.value{}, j}, back(back(k, Nil{}), Nil{}), k, twice(k))
    case Nt.Side.tree{}:
      Equal.cong(Bs(), Nt.Home, j => Nt.Home.def{Nt.Side.tree{}, j}, back(back(k, Nil{}), Nil{}), k, twice(k))

# the name of the function u of h
def Label(h: Nt.Home, u: Nat) -> Bs():
  Lk.Home.name(h, Nu.Digits.of(u), Nil{})

# FACT: a name says where its function comes from
def label.home(h: Nt.Home, +u: Nat) -> {Sp.Name.home(Label(h, u)) == h : Nt.Home}:
  match h:
    case Nt.Home.def{+s, +k}:
      +ds = Nu.Digits.of(u)
      +sg = Lk.Side.sign(s)
      +m = back(k, Nil{})
      %Equal.sym(Bs(), back(Pt.app(k, By.Put(sg, Lk.Digits.put(ds, Nil{}))), Nil{}), back(By.Put(sg, Lk.Digits.put(ds, Nil{})), m), back.app(k, By.Put(sg, Lk.Digits.put(ds, Nil{})), Nil{})) : {Sp.Name.home.back(_) == Nt.Home.def{s, k} : Nt.Home}
      %Equal.sym(Bs(), back(Lk.Digits.put(ds, Nil{}), By.Put(sg, m)), Digits.bytes(ds, By.Put(sg, m)), digits.back(ds, Nil{}, By.Put(sg, m))) : {Sp.Name.home.back(_) == Nt.Home.def{s, k} : Nt.Home}
      %Equal.sym(Nt.Home, Sp.Name.home.back(Digits.bytes(ds, By.Put(sg, m))), Sp.Name.home.back(By.Put(sg, m)), digits.home(ds, By.Put(sg, m), tens.of(u))) : {_ == Nt.Home.def{s, k} : Nt.Home}
      sign.home(s, k)
    case Nt.Home.rt{}:
      +ds = Nu.Digits.of(u)
      +m = By.Puts([40, 116, 114], Nil{})
      %Equal.sym(Bs(), back(Lk.Digits.put(ds, By.Put(41, Nil{})), m), back(By.Put(41, Nil{}), Digits.bytes(ds, m)), digits.back(ds, By.Put(41, Nil{}), m)) : {Sp.Name.home.back(_) == Nt.Home.rt{} : Nt.Home}
      {==}

# Numbers as names
# ----------------

def at.none(b: Bool, +x: U32, +n: Nat, -f: Nat -> Maybe<&2, Nat>, h: @+m: Nat -> {f(m) == None{} : Maybe<&2, Nat>}) -> {Sp.Name.number.at(b, x, n, f) == None{} : Maybe<&2, Nat>}:
  match b:
    case True{}:
      h(Nat.add(Nat.sub(U32.to_nat(x), Nms.n48()), Nat.mul(n, 10n)))
    case False{}:
      {==}

# the sign of a side is no digit
def sign.number(k: Bs(), s: Nt.Side, +r: Bs(), +n: Nat) -> {Sp.Name.number(Pt.app(k, By.Put(Lk.Side.sign(s), r)), n) == None{} : Maybe<&2, Nat>}:
  match k s:
    case Nil{} Nt.Side.call{}:
      {==}
    case Nil{} Nt.Side.value{}:
      {==}
    case Nil{} Nt.Side.tree{}:
      {==}
    case Con{+c, +rest} +t:
      +x = Sd.Byte.to_u32(c)
      at.none(U32.is_ge(x, 48) && U32.is_le(x, 57), x, n, m => Sp.Name.number(Pt.app(rest, By.Put(Lk.Side.sign(t), r)), m), m => sign.number(rest, t, r, m))

# FACT: a full name is no number
def label.number(h: Nt.Home, +u: Nat) -> {Sp.Name.number(Label(h, u), 0n) == None{} : Maybe<&2, Nat>}:
  match h:
    case Nt.Home.def{+s, +k}:
      sign.number(k, s, Lk.Digits.put(Nu.Digits.of(u), Nil{}), 0n)
    case Nt.Home.rt{}:
      {==}

# the number with the digits ds, the lowest one first, after those of n
def Value(ds: List<&2, U32>, n: Nat) -> Nat:
  match ds:
    case Nil{}:
      n
    case Con{d, rest}:
      Nat.add(Nat.sub(U32.to_nat(d), Nms.n48()), Nat.mul(Value(rest, n), 10n))

def digit.number(t: Ten, +r: Bs(), +n: Nat) -> {Sp.Name.number(By.Put(Ten.digit(t), r), n) == Sp.Name.number(r, Nat.add(Nat.sub(U32.to_nat(Ten.digit(t)), Nms.n48()), Nat.mul(n, 10n))) : Maybe<&2, Nat>}:
  match t:
    case T0{}:
      {==}
    case T1{}:
      {==}
    case T2{}:
      {==}
    case T3{}:
      {==}
    case T4{}:
      {==}
    case T5{}:
      {==}
    case T6{}:
      {==}
    case T7{}:
      {==}
    case T8{}:
      {==}
    case T9{}:
      {==}

def digits.number(ds: List<&2, U32>, +r: Bs(), +n: Nat, h: Tens(ds)) -> {Sp.Name.number(Lk.Digits.put(ds, r), n) == Sp.Name.number(r, Value(ds, n)) : Maybe<&2, Nat>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      ((+t, e), b) = h
      %e : {Sp.Name.number(Lk.Digits.put(rest, By.Put(_, r)), n) == Sp.Name.number(r, Nat.add(Nat.sub(U32.to_nat(_), Nms.n48()), Nat.mul(Value(rest, n), 10n))) : Maybe<&2, Nat>}
      Equal.trans(Maybe<&2, Nat>, Sp.Name.number(Lk.Digits.put(rest, By.Put(Ten.digit(t), r)), n), Sp.Name.number(By.Put(Ten.digit(t), r), Value(rest, n)), Sp.Name.number(r, Nat.add(Nat.sub(U32.to_nat(Ten.digit(t)), Nms.n48()), Nat.mul(Value(rest, n), 10n))),
        digits.number(rest, By.Put(Ten.digit(t), r), n, b), digit.number(t, r, Value(rest, n)))

def value.ten(t: Ten, +rest: List<&2, U32>, h: {Value(Lk.Digits.next(rest), 0n) == 1n+Value(rest, 0n) : Nat}) -> {Value(Lk.Digits.next(Con{Ten.digit(t), rest}), 0n) == 1n+Value(Con{Ten.digit(t), rest}, 0n) : Nat}:
  match t:
    case T0{}:
      {==}
    case T1{}:
      {==}
    case T2{}:
      {==}
    case T3{}:
      {==}
    case T4{}:
      {==}
    case T5{}:
      {==}
    case T6{}:
      {==}
    case T7{}:
      {==}
    case T8{}:
      {==}
    case T9{}:
      Equal.cong(Nat, Nat, x => Nat.mul(x, 10n), Value(Lk.Digits.next(rest), 0n), 1n+Value(rest, 0n), h)

def value.next(ds: List<&2, U32>, h: Tens(ds)) -> {Value(Lk.Digits.next(ds), 0n) == 1n+Value(ds, 0n) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      ((+t, e), b) = h
      %e : {Value(Lk.Digits.next(Con{_, rest}), 0n) == 1n+Value(Con{_, rest}, 0n) : Nat}
      value.ten(t, rest, value.next(rest, b))

def value.of(n: Nat) -> {Value(Nu.Digits.of(n), 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.trans(Nat, Value(Lk.Digits.next(Nu.Digits.of(p)), 0n), 1n+Value(Nu.Digits.of(p), 0n), 1n+p, value.next(Nu.Digits.of(p), tens.of(p)), Equal.cong(Nat, Nat, x => 1n+x, Value(Nu.Digits.of(p), 0n), p, value.of(p)))

# FACT: the digits of n, read back, are n
def short.number(+n: Nat) -> {Sp.Name.number(Lk.Digits.put(Nu.Digits.of(n), Nil{}), 0n) == Some{n} : Maybe<&2, Nat>}:
  Equal.trans(Maybe<&2, Nat>, Sp.Name.number(Lk.Digits.put(Nu.Digits.of(n), Nil{}), 0n), Some{Value(Nu.Digits.of(n), 0n)}, Some{n}, digits.number(Nu.Digits.of(n), Nil{}, 0n, tens.of(n)),
    Equal.cong(Nat, Maybe<&2, Nat>, x => Some{x}, Value(Nu.Digits.of(n), 0n), n, value.of(n)))

# The bytes of a name
# -------------------

def digits.app(ds: List<&2, U32>, +s: Bs(), +r: Bs()) -> {Lk.Digits.put(ds, Pt.app(s, r)) == Pt.app(Lk.Digits.put(ds, s), r) : Bs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      digits.app(rest, By.Put(d, s), r)

def digits.len(ds: List<&2, U32>, +r: Bs()) -> {F.len(Lk.Digits.put(ds, r)) == Nat.add(List.length(&2, U32, ds), F.len(r)) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      Equal.trans(Nat, F.len(Lk.Digits.put(rest, By.Put(d, r))), Nat.add(List.length(&2, U32, rest), 1n+F.len(r)), 1n+Nat.add(List.length(&2, U32, rest), F.len(r)), digits.len(rest, By.Put(d, r)), Kt.add.succ(List.length(&2, U32, rest), F.len(r)))

def name.app(h: Nt.Home, +ds: List<&2, U32>, +r: Bs()) -> {Lk.Home.name(h, ds, r) == Pt.app(Lk.Home.name(h, ds, Nil{}), r) : Bs()}:
  match h:
    case Nt.Home.def{+s, +k}:
      +sg = Lk.Side.sign(s)
      +d = Lk.Digits.put(ds, Nil{})
      %Equal.sym(Bs(), Lk.Digits.put(ds, r), Pt.app(d, r), digits.app(ds, Nil{}, r)) : {Pt.app(k, By.Put(sg, _)) == Pt.app(Pt.app(k, By.Put(sg, d)), r) : Bs()}
      Equal.sym(Bs(), Pt.app(Pt.app(k, By.Put(sg, d)), r), Pt.app(k, By.Put(sg, Pt.app(d, r))), Kt.app.assoc(Word(8n), k, By.Put(sg, d), r))
    case Nt.Home.rt{}:
      Equal.cong(Bs(), Bs(), x => By.Puts([114, 116, 40], x), Lk.Digits.put(ds, By.Put(41, r)), Pt.app(Lk.Digits.put(ds, By.Put(41, Nil{})), r), digits.app(ds, By.Put(41, Nil{}), r))

def name.len(h: Nt.Home, +ds: List<&2, U32>) -> {Nat.add(List.length(&2, U32, ds), Lk.Home.length(h)) == F.len(Lk.Home.name(h, ds, Nil{})) : Nat}:
  match h:
    case Nt.Home.def{+s, +k}:
      +n = List.length(&2, U32, ds)
      +m = F.len(k)
      +d = By.Put(Lk.Side.sign(s), Lk.Digits.put(ds, Nil{}))
      %Equal.sym(Nat, F.len(Pt.app(k, d)), Nat.add(m, F.len(d)), F.len.app(k, d)) : {Nat.add(n, 1n+m) == _ : Nat}
      %Equal.sym(Nat, F.len(Lk.Digits.put(ds, Nil{})), Nat.add(n, 0n), digits.len(ds, Nil{})) : {Nat.add(n, 1n+m) == Nat.add(m, 1n+_) : Nat}
      %Equal.sym(Nat, Nat.add(n, 0n), n, Kt.add.zero(n)) : {Nat.add(n, 1n+m) == Nat.add(m, 1n+_) : Nat}
      %Equal.sym(Nat, Nat.add(n, 1n+m), 1n+Nat.add(n, m), Kt.add.succ(n, m)) : {_ == Nat.add(m, 1n+n) : Nat}
      %Equal.sym(Nat, Nat.add(m, 1n+n), 1n+Nat.add(m, n), Kt.add.succ(m, n)) : {1n+Nat.add(n, m) == _ : Nat}
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(n, m), Nat.add(m, n), Kt.add.comm(n, m))
    case Nt.Home.rt{}:
      +n = List.length(&2, U32, ds)
      %Equal.sym(Nat, F.len(Lk.Digits.put(ds, By.Put(41, Nil{}))), Nat.add(n, 1n), digits.len(ds, By.Put(41, Nil{}))) : {Nat.add(n, 4n) == 3n+_ : Nat}
      %Equal.sym(Nat, Nat.add(n, 4n), Nat.add(4n, n), Kt.add.comm(n, 4n)) : {_ == 3n+Nat.add(n, 1n) : Nat}
      %Equal.sym(Nat, Nat.add(n, 1n), Nat.add(1n, n), Kt.add.comm(n, 1n)) : {4n+n == 3n+_ : Nat}
      {==}

# FACT: a name comes after its size
def name.sized(+h: Nt.Home, +ds: List<&2, U32>, +r: Bs()) -> {Nu.Name.bytes(h, ds, r) == F.Sized(Lk.Home.name(h, ds, Nil{}), r) : Bs()}:
  %name.len(h, ds) : {Nu.Name.bytes(h, ds, r) == L.Uleb(U32.from_nat(_), Pt.app(Lk.Home.name(h, ds, Nil{}), r)) : Bs()}
  Equal.cong(Bs(), Bs(), x => L.Uleb(U32.from_nat(Nat.add(List.length(&2, U32, ds), Lk.Home.length(h))), x), Lk.Home.name(h, ds, r), Pt.app(Lk.Home.name(h, ds, Nil{}), r), name.app(h, ds, r))
