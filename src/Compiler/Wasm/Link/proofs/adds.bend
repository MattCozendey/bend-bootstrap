# Link: codes that fit each other
# ===============================
#
# Most functions of Emit put some code before the code ps. Adds says what this code
# does to the checks of the whole: it takes the operands vs to us (Typed); the locals and
# registers that it uses are there (Seen); its numbers fit their forms (Fits); and it sets
# some locals (Sets).

import Base
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/valid.bend as V
import ../../shared/proofs/typed.bend as T
import ./nums.bend as Nu
import ./low.bend as Lo

def Is() -> Data:
  List<&2, Em.Instr>

# operands: True{} for 64 bits
def Vs() -> Data:
  List<&2, Bool>

# how many locals a code has; or it may use any, while we only count the ones that it sets
type Lim is Data:
  Lim.at{k: Nat}
  Lim.none{}

def Lim.has(l: Lim, i: U32) -> Bool:
  match l:
    case Lim.at{k}:
      Nat.is_lt(U32.to_nat(i), k)
    case Lim.none{}:
      True{}

# where a code is: what the validator knows, the numbers of the module, and the locals
type Cx is Data:
  Cx{cn: V.Cn, n: Nu.Nums, l: Lim, b: T.Labels()}

def Cx.cn(c: Cx) -> V.Cn:
  match c:
    case Cx{cn, _, _, _}:
      cn

def Cx.n(c: Cx) -> Nu.Nums:
  match c:
    case Cx{_, n, _, _}:
      n

def Cx.l(c: Cx) -> Lim:
  match c:
    case Cx{_, _, l, _}:
      l

# the blocks that the code is in: what a branch to each one takes
def Cx.b(c: Cx) -> T.Labels():
  match c:
    case Cx{_, _, _, b}:
      b

# in a block more, which gives a word
def Cx.in(+c: Cx) -> Cx:
  Cx{Cx.cn(c), Cx.n(c), Cx.l(c), Con{[C.i64()], Cx.b(c)}}

# in a loop
def Cx.again(+c: Cx) -> Cx:
  Cx{Cx.cn(c), Cx.n(c), Cx.l(c), Con{Nil{}, Cx.b(c)}}

# Checks
# ------

def Typed(xs: Is(), +c: Cx, vs: Vs()) -> Maybe<&2, T.Out>:
  T.As.typed(Lo.Low.code(xs, Cx.n(c)), Cx.cn(c), True{}, Cx.b(c), vs)

def Fits(xs: Is(), +c: Cx) -> Bool:
  C.As.ok(Lo.Low.code(xs, Cx.n(c)))

def Seen.at(xs: Is(), +cn: V.Cn, +l: Lim) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{Em.Instr.get{i}, rest}:
      Lim.has(l, i) && Seen.at(rest, cn, l)
    case Con{Em.Instr.set{i}, rest}:
      Lim.has(l, i) && Seen.at(rest, cn, l)
    case Con{Em.Instr.tee{i}, rest}:
      Lim.has(l, i) && Seen.at(rest, cn, l)
    case Con{Em.Instr.flo{_, i}, rest}:
      Lim.has(l, i) && Seen.at(rest, cn, l)
    case Con{Em.Instr.reg{i}, rest}:
      T.Reg.seen(i, cn) && Seen.at(rest, cn, l)
    case Con{Em.Instr.reg_set{i}, rest}:
      T.Reg.seen(i, cn) && Seen.at(rest, cn, l)
    case Con{Em.Instr.if{a, b}, rest}:
      Seen.at(a, cn, l) && (Seen.at(b, cn, l) && Seen.at(rest, cn, l))
    case Con{Em.Instr.when{a}, rest}:
      Seen.at(a, cn, l) && Seen.at(rest, cn, l)
    case Con{Em.Instr.loop{a}, rest}:
      Seen.at(a, cn, l) && Seen.at(rest, cn, l)
    case Con{_, rest}:
      Seen.at(rest, cn, l)

def Seen(xs: Is(), +c: Cx) -> Bool:
  Seen.at(xs, Cx.cn(c), Cx.l(c))

# how many times xs sets a local
def Sets(xs: Is()) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{Em.Instr.set{_}, rest}:
      1n+Sets(rest)
    case Con{Em.Instr.if{a, b}, rest}:
      Nat.add(Nat.add(Sets(a), Sets(b)), Sets(rest))
    case Con{Em.Instr.when{a}, rest}:
      Nat.add(Sets(a), Sets(rest))
    case Con{Em.Instr.loop{a}, rest}:
      Nat.add(Sets(a), Sets(rest))
    case Con{_, rest}:
      Sets(rest)

# xs is more than ps by some sets
def More(-xs: Is(), -ps: Is()) -> Data:
  Sigma<&2, &2, Nat, j => {Sets(xs) == Nat.add(j, Sets(ps)) : Nat}>

def Adds(-xs: Is(), -ps: Is(), -vs: Vs(), -us: Vs(), -c: Cx) -> Data:
  K.P2({Typed(xs, c, vs) == Typed(ps, c, us) : Maybe<&2, T.Out>}, K.P2({Seen(xs, c) == Seen(ps, c) : Bool}, K.P2({Fits(xs, c) == Fits(ps, c) : Bool}, More(xs, ps))))

def none(-xs: Is(), -vs: Vs(), -c: Cx) -> Adds(xs, xs, vs, vs, c):
  ({==}, ({==}, ({==}, (0n, {==}))))

def assoc(a: Nat, -b: Nat, -c: Nat) -> {Nat.add(a, Nat.add(b, c)) == Nat.add(Nat.add(a, b), c) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, Nat.add(b, c)), Nat.add(Nat.add(p, b), c), assoc(p, b, c))

def more.then(-xs: Is(), -ys: Is(), -zs: Is(), p: More(xs, ys), q: More(ys, zs)) -> More(xs, zs):
  (+i, e) = p
  (+j, f) = q
  (Nat.add(i, j), Equal.trans(Nat, Sets(xs), Nat.add(i, Sets(ys)), Nat.add(Nat.add(i, j), Sets(zs)), e,
    Equal.trans(Nat, Nat.add(i, Sets(ys)), Nat.add(i, Nat.add(j, Sets(zs))), Nat.add(Nat.add(i, j), Sets(zs)), Equal.cong(Nat, Nat, n => Nat.add(i, n), Sets(ys), Nat.add(j, Sets(zs)), f), assoc(i, j, Sets(zs)))))

def then(-xs: Is(), -ys: Is(), -zs: Is(), -vs: Vs(), -us: Vs(), -ws: Vs(), -c: Cx, p: Adds(xs, ys, vs, us, c), q: Adds(ys, zs, us, ws, c)) -> Adds(xs, zs, vs, ws, c):
  (p1, p2) = p
  (p3, p4) = p2
  (p5, p6) = p4
  (q1, q2) = q
  (q3, q4) = q2
  (q5, q6) = q4
  (Equal.trans(Maybe<&2, T.Out>, Typed(xs, c, vs), Typed(ys, c, us), Typed(zs, c, ws), p1, q1),
    (Equal.trans(Bool, Seen(xs, c), Seen(ys, c), Seen(zs, c), p3, q3), (Equal.trans(Bool, Fits(xs, c), Fits(ys, c), Fits(zs, c), p5, q5), more.then(xs, ys, zs, p6, q6))))

# a holds: it changes nothing
def and(a: Bool, -b: Bool, -c: Bool, h: {a == True{} : Bool}, e: {b == c : Bool}) -> {Bool.and(a, b) == c : Bool}:
  match a:
    case True{}:
      e
    case False{}:
      K.ff({Bool.and(False{}, b) == c : Bool}, h)

# the local i is there
def Has(-i: U32, -c: Cx) -> Data:
  {Lim.has(Cx.l(c), i) == True{} : Bool}

# Whole codes
# -----------

# the code xs gives a word, or ends the function; and it sets m locals or more
def Whole(-xs: Is(), -c: Cx, -m: Nat) -> Data:
  K.P2({T.Ends.one(Typed(xs, c, Nil{}), True{}) == True{} : Bool}, K.P2({Seen(xs, c) == True{} : Bool}, K.P2({Fits(xs, c) == True{} : Bool}, {Nat.is_le(m, Sets(xs)) == True{} : Bool})))

def le.more(j: Nat, +m: Nat, +n: Nat, h: {Nat.is_le(m, n) == True{} : Bool}) -> {Nat.is_le(m, Nat.add(j, n)) == True{} : Bool}:
  match j:
    case 0n:
      h
    case 1n++p:
      K.le.succ(m, Nat.add(p, n), le.more(p, m, n, h))

# the code xs is more than ps, which sets m locals or more
def more.le(-xs: Is(), +ps: Is(), +m: Nat, p: More(xs, ps), h: {Nat.is_le(m, Sets(ps)) == True{} : Bool}) -> {Nat.is_le(m, Sets(xs)) == True{} : Bool}:
  (+j, e) = p
  %Equal.sym(Nat, Sets(xs), Nat.add(j, Sets(ps)), e) : {Nat.is_le(m, _) == True{} : Bool}
  le.more(j, m, Sets(ps), h)

def whole.of(+xs: Is(), -c: Cx, p: Adds(xs, Nil{}, Nil{}, [True{}], c)) -> Whole(xs, c, 0n):
  (p1, p2) = p
  (p3, p4) = p2
  (p5, _) = p4
  (Equal.cong(Maybe<&2, T.Out>, Bool, m => T.Ends.one(m, True{}), Typed(xs, c, Nil{}), Some{T.Out.live{[True{}]}}, p1), (p3, (p5, K.le.of_zero(Sets(xs)))))

def whole.add(-xs: Is(), +ps: Is(), -c: Cx, +m: Nat, p: Adds(xs, ps, Nil{}, Nil{}, c), h: Whole(ps, c, m)) -> Whole(xs, c, m):
  (p1, p2) = p
  (p3, p4) = p2
  (p5, p6) = p4
  (h1, h2) = h
  (h3, h4) = h2
  (h5, h6) = h4
  (Equal.trans(Bool, T.Ends.one(Typed(xs, c, Nil{}), True{}), T.Ends.one(Typed(ps, c, Nil{}), True{}), True{}, Equal.cong(Maybe<&2, T.Out>, Bool, r => T.Ends.one(r, True{}), Typed(xs, c, Nil{}), Typed(ps, c, Nil{}), p1), h1),
    (Equal.trans(Bool, Seen(xs, c), Seen(ps, c), True{}, p3, h3), (Equal.trans(Bool, Fits(xs, c), Fits(ps, c), True{}, p5, h5), more.le(xs, ps, m, p6, h6))))

# the local i gets the word on the stack, then ps
def whole.bind(-xs: Is(), +i: U32, +ps: Is(), +c: Cx, +m: Nat, p: Adds(xs, Em.Put.set(i, ps), Nil{}, [True{}], c), e: Has(i, c), h: Whole(ps, c, m)) -> Whole(xs, c, 1n+m):
  (p1, p2) = p
  (p3, p4) = p2
  (p5, p6) = p4
  (h1, h2) = h
  (h3, h4) = h2
  (h5, h6) = h4
  +s = Em.Put.set(i, ps)
  (Equal.trans(Bool, T.Ends.one(Typed(xs, c, Nil{}), True{}), T.Ends.one(Typed(s, c, [True{}]), True{}), True{}, Equal.cong(Maybe<&2, T.Out>, Bool, r => T.Ends.one(r, True{}), Typed(xs, c, Nil{}), Typed(s, c, [True{}]), p1), h1),
    (Equal.trans(Bool, Seen(xs, c), Seen(s, c), True{}, p3, and(Lim.has(Cx.l(c), i), Seen(ps, c), True{}, e, h3)), (Equal.trans(Bool, Fits(xs, c), Fits(s, c), True{}, p5, h5), more.le(xs, s, 1n+m, p6, h6))))

def when.t(ok: Bool, -r: Maybe<&2, T.Out>, -s: Maybe<&2, T.Out>, h: {ok == True{} : Bool}, e: {r == s : Maybe<&2, T.Out>}) -> {T.when(ok, r) == s : Maybe<&2, T.Out>}:
  match ok:
    case True{}:
      e
    case False{}:
      K.ff({T.when(False{}, r) == s : Maybe<&2, T.Out>}, h)

# a or b
def if(+a: Is(), +b: Is(), -ps: Is(), -us: Vs(), +c: Cx, -m: Nat, -n: Nat, ha: Whole(a, Cx.in(c), m), hb: Whole(b, Cx.in(c), n)) -> Adds(Em.Put.if(a, b, ps), ps, Con{False{}, us}, Con{True{}, us}, c):
  (a1, a2) = ha
  (a3, a4) = a2
  (a5, _) = a4
  (b1, b2) = hb
  (b3, b4) = b2
  (b5, _) = b4
  (when.t(T.Ends.one(Typed(a, Cx.in(c), Nil{}), True{}), T.when(T.Ends.one(Typed(b, Cx.in(c), Nil{}), True{}), Typed(ps, c, Con{True{}, us})), Typed(ps, c, Con{True{}, us}), a1,
      when.t(T.Ends.one(Typed(b, Cx.in(c), Nil{}), True{}), Typed(ps, c, Con{True{}, us}), Typed(ps, c, Con{True{}, us}), b1, {==})),
    (and(Seen(a, c), Bool.and(Seen(b, c), Seen(ps, c)), Seen(ps, c), a3, and(Seen(b, c), Seen(ps, c), Seen(ps, c), b3, {==})),
      (and(Bool.and(Fits(a, c), Fits(b, c)), Fits(ps, c), Fits(ps, c), K.and.i(Fits(a, c), Fits(b, c), a5, b5), {==}), (Nat.add(Sets(a), Sets(b)), {==}))))

def sum.le(a: Nat, +b: Nat, c: Nat, +d: Nat, h: {Nat.is_le(a, c) == True{} : Bool}, +g: {Nat.is_le(b, d) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, b), Nat.add(c, d)) == True{} : Bool}:
  match a c:
    case 0n +c0:
      le.more(c0, b, d, g)
    case 1n++p 0n:
      K.ff({Nat.is_le(Nat.add(1n+p, b), Nat.add(0n, d)) == True{} : Bool}, h)
    case 1n++p 1n++q:
      sum.le(p, b, q, d, h, g)

def sum.sets(+a: Is(), +b: Is(), -c: Cx, +m: Nat, +n: Nat, ha: Whole(a, Cx.in(c), m), hb: Whole(b, Cx.in(c), n)) -> {Nat.is_le(Nat.add(m, n), Sets(Em.Put.if(a, b, Nil{}))) == True{} : Bool}:
  (_, a2) = ha
  (_, a4) = a2
  (_, a6) = a4
  (_, b2) = hb
  (_, b4) = b2
  (_, b6) = b4
  +x = Nat.add(Sets(a), Sets(b))
  %Equal.sym(Nat, Nat.add(x, 0n), x, K.add.zero(x)) : {Nat.is_le(Nat.add(m, n), _) == True{} : Bool}
  sum.le(m, n, Sets(a), Sets(b), a6, b6)

def whole.join(-xs: Is(), +ps: Is(), -c: Cx, +m: Nat, p: Adds(xs, ps, Nil{}, [False{}], c), q: Adds(ps, Nil{}, [False{}], [True{}], c), h: {Nat.is_le(m, Sets(ps)) == True{} : Bool}) -> Whole(xs, c, m):
  (p1, p2) = p
  (p3, p4) = p2
  (p5, p6) = p4
  (q1, q2) = q
  (q3, q4) = q2
  (q5, _) = q4
  (Equal.cong(Maybe<&2, T.Out>, Bool, r => T.Ends.one(r, True{}), Typed(xs, c, Nil{}), Some{T.Out.live{[True{}]}}, Equal.trans(Maybe<&2, T.Out>, Typed(xs, c, Nil{}), Typed(ps, c, [False{}]), Some{T.Out.live{[True{}]}}, p1, q1)),
    (Equal.trans(Bool, Seen(xs, c), Seen(ps, c), True{}, p3, q3), (Equal.trans(Bool, Fits(xs, c), Fits(ps, c), True{}, p5, q5), more.le(xs, ps, m, p6, h))))

# after the code xs, a or b, and nothing more
def whole.if(-xs: Is(), +a: Is(), +b: Is(), +c: Cx, +m: Nat, +n: Nat, p: Adds(xs, Em.Put.if(a, b, Nil{}), Nil{}, [False{}], c), +ha: Whole(a, Cx.in(c), m), +hb: Whole(b, Cx.in(c), n)) -> Whole(xs, c, Nat.add(m, n)):
  whole.join(xs, Em.Put.if(a, b, Nil{}), c, Nat.add(m, n), p, if(a, b, Nil{}, Nil{}, c, m, n, ha, hb), sum.sets(a, b, c, m, n, ha, hb))
