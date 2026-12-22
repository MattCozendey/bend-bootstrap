# Link: codes that fit each other
# ===============================
#
# Most functions of Emit put some code before the code ps. Adds says what this code
# does to the check of the whole (T.As.typed, T.As.seen and C.As.ok): it takes the
# operands vs to us, and it is fine besides.

import Base
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/half.bend as H
import ../../shared/wasm/fixed.bend as Fx
import ../../shared/wasm/code.bend as C
import ../../shared/wasm/items.bend as It
import ../../shared/wasm/valid.bend as V
import ../../shared/wasm/typed.bend as T
import ./nums.bend as Nu
import ./low.bend as Lo

def Is() -> Data:
  List<&2, Em.Instr>

# operands: True{} for 64 bits
def Vs() -> Data:
  List<&2, Bool>

# where a code is: what the validator knows, the numbers of the module, and how many
# locals there are
type Cx is Data:
  Cx{cn: V.Cn, n: Nu.Nums, k: Nat}

def Cx.cn(c: Cx) -> V.Cn:
  match c:
    case Cx{cn, _, _}:
      cn

def Cx.n(c: Cx) -> Nu.Nums:
  match c:
    case Cx{_, n, _}:
      n

def Cx.k(c: Cx) -> Nat:
  match c:
    case Cx{_, _, k}:
      k

def Typed(xs: Is(), +c: Cx, vs: Vs()) -> Maybe<&2, T.Out>:
  T.As.typed(Lo.Low.code(xs, Cx.n(c)), Cx.cn(c), True{}, vs)

def Seen(xs: Is(), +c: Cx) -> Bool:
  T.As.seen(Lo.Low.code(xs, Cx.n(c)), Cx.cn(c), Cx.k(c))

def Fits(xs: Is(), +c: Cx) -> Bool:
  C.As.ok(Lo.Low.code(xs, Cx.n(c)))

def Adds(-xs: Is(), -ps: Is(), -vs: Vs(), -us: Vs(), -c: Cx) -> Data:
  K.P2({Typed(xs, c, vs) == Typed(ps, c, us) : Maybe<&2, T.Out>}, K.P2({Seen(xs, c) == Seen(ps, c) : Bool}, {Fits(xs, c) == Fits(ps, c) : Bool}))

def none(-xs: Is(), -vs: Vs(), -c: Cx) -> Adds(xs, xs, vs, vs, c):
  ({==}, ({==}, {==}))

def then(-xs: Is(), -ys: Is(), -zs: Is(), -vs: Vs(), -us: Vs(), -ws: Vs(), -c: Cx, p: Adds(xs, ys, vs, us, c), q: Adds(ys, zs, us, ws, c)) -> Adds(xs, zs, vs, ws, c):
  (p1, p2) = p
  (p3, p4) = p2
  (q1, q2) = q
  (q3, q4) = q2
  (Equal.trans(Maybe<&2, T.Out>, Typed(xs, c, vs), Typed(ys, c, us), Typed(zs, c, ws), p1, q1), (Equal.trans(Bool, Seen(xs, c), Seen(ys, c), Seen(zs, c), p3, q3), Equal.trans(Bool, Fits(xs, c), Fits(ys, c), Fits(zs, c), p4, q4)))

# a holds: it changes nothing
def and(a: Bool, -b: Bool, -c: Bool, h: {a == True{} : Bool}, e: {b == c : Bool}) -> {Bool.and(a, b) == c : Bool}:
  match a:
    case True{}:
      e
    case False{}:
      K.ff({Bool.and(False{}, b) == c : Bool}, h)

# the local i is there
def Has(-i: U32, -c: Cx) -> Data:
  {Nat.is_lt(U32.to_nat(i), Cx.k(c)) == True{} : Bool}

# Whole codes
# -----------

# the code xs gives a word, or ends the function; it leaves nothing
def Whole(-xs: Is(), -c: Cx) -> Data:
  K.P2({T.Ends.one(Typed(xs, c, Nil{}), True{}) == True{} : Bool}, K.P2({Seen(xs, c) == True{} : Bool}, {Fits(xs, c) == True{} : Bool}))

def Leaves(-xs: Is(), -c: Cx) -> Data:
  K.P2({T.Ends.none(Typed(xs, c, Nil{})) == True{} : Bool}, K.P2({Seen(xs, c) == True{} : Bool}, {Fits(xs, c) == True{} : Bool}))

def whole.of(-xs: Is(), -c: Cx, p: Adds(xs, Nil{}, Nil{}, [True{}], c)) -> Whole(xs, c):
  (p1, p2) = p
  (p3, p4) = p2
  (Equal.cong(Maybe<&2, T.Out>, Bool, m => T.Ends.one(m, True{}), Typed(xs, c, Nil{}), Some{T.Out.live{[True{}]}}, p1), (p3, p4))

def whole.add(-xs: Is(), -ps: Is(), -c: Cx, p: Adds(xs, ps, Nil{}, Nil{}, c), h: Whole(ps, c)) -> Whole(xs, c):
  (p1, p2) = p
  (p3, p4) = p2
  (h1, h2) = h
  (h3, h4) = h2
  (Equal.trans(Bool, T.Ends.one(Typed(xs, c, Nil{}), True{}), T.Ends.one(Typed(ps, c, Nil{}), True{}), True{}, Equal.cong(Maybe<&2, T.Out>, Bool, m => T.Ends.one(m, True{}), Typed(xs, c, Nil{}), Typed(ps, c, Nil{}), p1), h1),
    (Equal.trans(Bool, Seen(xs, c), Seen(ps, c), True{}, p3, h3), Equal.trans(Bool, Fits(xs, c), Fits(ps, c), True{}, p4, h4)))

def when.t(ok: Bool, -r: Maybe<&2, T.Out>, -s: Maybe<&2, T.Out>, h: {ok == True{} : Bool}, e: {r == s : Maybe<&2, T.Out>}) -> {T.when(ok, r) == s : Maybe<&2, T.Out>}:
  match ok:
    case True{}:
      e
    case False{}:
      K.ff({T.when(False{}, r) == s : Maybe<&2, T.Out>}, h)

# a or b
def if(+a: Is(), +b: Is(), -ps: Is(), -us: Vs(), +c: Cx, ha: Whole(a, c), hb: Whole(b, c)) -> Adds(Em.Put.if(a, b, ps), ps, Con{False{}, us}, Con{True{}, us}, c):
  (a1, a2) = ha
  (a3, a4) = a2
  (b1, b2) = hb
  (b3, b4) = b2
  (when.t(T.Ends.one(Typed(a, c, Nil{}), True{}), T.when(T.Ends.one(Typed(b, c, Nil{}), True{}), Typed(ps, c, Con{True{}, us})), Typed(ps, c, Con{True{}, us}), a1,
      when.t(T.Ends.one(Typed(b, c, Nil{}), True{}), Typed(ps, c, Con{True{}, us}), Typed(ps, c, Con{True{}, us}), b1, {==})),
    (and(Seen(a, c), Bool.and(Seen(b, c), Seen(ps, c)), Seen(ps, c), a3, and(Seen(b, c), Seen(ps, c), Seen(ps, c), b3, {==})),
      and(Bool.and(Fits(a, c), Fits(b, c)), Fits(ps, c), Fits(ps, c), K.and.i(Fits(a, c), Fits(b, c), a4, b4), {==})))

def when(+a: Is(), -ps: Is(), -us: Vs(), +c: Cx, ha: Leaves(a, c)) -> Adds(Con{Em.Instr.when{a}, ps}, ps, Con{False{}, us}, us, c):
  (a1, a2) = ha
  (a3, a4) = a2
  (when.t(T.Ends.none(Typed(a, c, Nil{})), Typed(ps, c, us), Typed(ps, c, us), a1, {==}),
    (and(Seen(a, c), Seen(ps, c), Seen(ps, c), a3, {==}), and(Fits(a, c), Fits(ps, c), Fits(ps, c), a4, {==})))
