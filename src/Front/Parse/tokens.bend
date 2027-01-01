import Base
import ../../Shared/shared.bend as Sd
import ../Term/impl.bend as T
import ../Text/impl.bend as X
import ./state.bend as S

# Operators
# =========

# What an operator makes
type Act is Data:
  Act.arrow{}
  Act.less{}
  Act.min{}
  # a call of the def k
  Act.name{k: U32}
  # the constructor k
  Act.ctr{k: U32}
  # a call of the method k of the type that is named around it
  Act.type{k: U32}
  Act.none{}

type Infix is Data:
  Infix{s: String, prc: U32, right: Bool, act: Act}

# A longer operator comes before the ones that it starts with. "<-" makes nothing: it is here so that it is
# not read as "<"
def Infix.all() -> +List<Infix>:
  [Infix{"<&>", 5, True{}, Act.min{}},
    Infix{"<-", 0, False{}, Act.none{}},
    Infix{"<=", 4, False{}, Act.type{X.K.is_le}},
    Infix{"<>", 5, True{}, Act.ctr{X.K.Con}},
    Infix{"<<", 9, False{}, Act.type{X.K.shln}},
    Infix{"->", 0, True{}, Act.arrow{}},
    Infix{"&&", 3, False{}, Act.name{X.K.and}},
    Infix{"||", 2, False{}, Act.name{X.K.or}},
    Infix{">=", 4, False{}, Act.type{X.K.is_ge}},
    Infix{">>", 9, False{}, Act.type{X.K.shrn}},
    Infix{".|.", 6, False{}, Act.type{X.K.bit_or}},
    Infix{".^.", 7, False{}, Act.type{X.K.bit_xor}},
    Infix{".&.", 8, False{}, Act.type{X.K.bit_and}},
    Infix{"++", 5, True{}, Act.name{X.K.append}},
    Infix{"<", 4, False{}, Act.less{}},
    Infix{">", 4, False{}, Act.type{X.K.is_gt}},
    Infix{"-", 10, False{}, Act.type{X.K.sub}},
    Infix{"&", 1, True{}, Act.name{X.K.Pair}},
    Infix{"|", 1, True{}, Act.name{X.K.Or}},
    Infix{"+", 10, False{}, Act.type{X.K.add}},
    Infix{"*", 11, False{}, Act.type{X.K.mul}},
    Infix{"/", 11, False{}, Act.type{X.K.div}},
    Infix{"%", 11, False{}, Act.type{X.K.mod}}]

def Infix.find.if(hit: Bool, x: Infix, rest: Unit -> Maybe<&2, Infix>) -> Maybe<&2, Infix>:
  match hit:
    case True{}:
      Some{x}
    case False{}:
      rest(Unit{})

def Infix.find(xs: +List<Infix>, +c: X.Cur) -> Maybe<&2, Infix>:
  match xs:
    case Nil{}:
      None{}
    case Con{Infix{+s, prc, r, a}, xr}:
      Infix.find.if(X.Cur.has(c, s), Infix{s, prc, r, a}, u => Infix.find(xr, c))

# What comes after a term
type Next is Data:
  Next.stop{}
  Next.call{}
  Next.bang{}
  Next.index{}
  Next.lam{}
  Next.infix{n: Nat, prc: U32, right: Bool, act: Act}

def Next.if(hit: Bool, yes: Next, no: Unit -> Next) -> Next:
  match hit:
    case True{}:
      yes
    case False{}:
      no(Unit{})

# whether the operator whose head is o ends the term. x: the character after it; gl: no space is before it;
# low: it binds less than the term around it
def Infix.is_end(+o: U32, +one: Bool, +x: U32, +gl: Bool, low: Bool) -> Bool:
  Bool.or(Bool.and(low, Bool.not(Bool.and(Bool.and(one, U32.is_eq(o, 60)), gl))),
    Bool.or(Bool.and(Bool.and(one, Bool.or(U32.is_eq(o, 45), U32.is_eq(o, 43))), Bool.or(U32.is_eq(x, 62), X.Code.is_head(x))),
      Bool.or(Bool.and(U32.is_eq(o, 62), gl), Bool.and(U32.is_eq(o, 37), Bool.not(X.Code.is_space(x))))))

def Next.op(m: Maybe<&2, Infix>, +c: X.Cur, lvl: U32) -> Next:
  match m:
    case None{}:
      Next.stop{}
    case Some{Infix{_, _, _, Act.none{}}}:
      Next.stop{}
    case Some{Infix{s, +prc, r, act}}:
      +n = X.Text.len(s)
      Bool.pick(Next, Infix.is_end(X.Cur.peek(c), Nat.is_eq(n, 1n), X.Cur.peek(X.Cur.move(n, c)), Bool.not(X.Cur.sp(c)), U32.is_lt(prc, lvl)),
        Next.stop{}, Next.infix{n, prc, r, act})

# whether an operator of Infix.all can start with the character o
def Infix.is_head(+o: U32) -> Bool:
  Bool.or(Bool.or(Bool.or(U32.is_eq(o, 60), U32.is_eq(o, 45)), Bool.or(U32.is_eq(o, 38), U32.is_eq(o, 124))),
    Bool.or(Bool.or(Bool.or(U32.is_eq(o, 62), U32.is_eq(o, 46)), Bool.or(U32.is_eq(o, 43), U32.is_eq(o, 42))), Bool.or(U32.is_eq(o, 47), U32.is_eq(o, 37))))

# what comes after a term, by the character x where c is: ( or [ that opens a line ends the term
def Next.of.at(+x: U32, +c: X.Cur, +lvl: U32) -> Next:
  +par = U32.is_eq(x, 40)
  +ind = U32.is_eq(x, 91)
  Next.if(Bool.or(par, ind), Bool.pick(Next, X.Cur.nl(c), Next.stop{}, Bool.pick(Next, par, Next.call{}, Next.index{})),
    u => Next.if(U32.is_eq(x, 33), Bool.pick(Next, X.Cur.has(c, "!("), Next.bang{}, Next.stop{}),
      u => Next.if(U32.is_eq(x, 61), Bool.pick(Next, Bool.and(U32.is_zero(lvl), X.Cur.has(c, "=>")), Next.lam{}, Next.stop{}),
        u => Next.if(Bool.not(Infix.is_head(x)), Next.stop{}, u => Next.op(Infix.find(Infix.all, c), c, lvl)))))

def Next.of(+c: X.Cur, +lvl: U32) -> Next:
  Next.of.at(X.Cur.peek(c), c, lvl)

# Characters
# ==========

def Hex.digit(+c: U32) -> Maybe<&2, U32>:
  +d = U32.or(c, 32)
  Bool.pick(Maybe<&2, U32>, X.Code.is_digit(c), Some{U32.sub(c, 48)},
    Bool.pick(Maybe<&2, U32>, X.Code.in(d, 97, 102), Some{U32.sub(d, 87)}, None{}))

type Hex is Data:
  Hex{v: U32, n: Nat, c: X.Cur}

def Hex.read.if(d: Maybe<&2, U32>, old: Hex, more: U32 -> Hex) -> Hex:
  match d:
    case None{}:
      old
    case Some{x}:
      more(x)

# up to f hexadecimal digits. v: the value of the ones before; n: how many they are
def Hex.read(f: Nat, +c: X.Cur, +v: U32, +n: Nat) -> Hex:
  match f:
    case 0n:
      Hex{v, n, c}
    case 1n+p:
      Hex.read.if(Hex.digit(X.Cur.peek(c)), Hex{v, n, c}, x => Hex.read(p, X.Cur.next(c), U32.add(U32.shln(v, 4n), x), 1n+n))

def Char.hex(h: Hex) -> S.P(U32):
  match h:
    case Hex{v, 0n, _}:
      S.P.fail(U32, "an escape")
    case Hex{+v, 1n+_, +c}:
      do S.P<U32>:
        S.P.need(X.Cur.has(c, "}"), "an escape")
        S.P.move(X.Cur.next(c))
        return v

def Char.escape(+c: U32) -> Maybe<&2, U32>:
  Bool.pick(Maybe<&2, U32>, U32.is_eq(c, 110), Some{10},
    Bool.pick(Maybe<&2, U32>, U32.is_eq(c, 116), Some{9},
      Bool.pick(Maybe<&2, U32>, U32.is_eq(c, 114), Some{13},
        Bool.pick(Maybe<&2, U32>, U32.is_eq(c, 48), Some{0},
          Bool.pick(Maybe<&2, U32>, Bool.or(U32.is_eq(c, 92), Bool.or(U32.is_eq(c, 39), U32.is_eq(c, 34))), Some{c}, None{})))))

def Char.escaped(m: Maybe<&2, U32>) -> S.P(U32):
  match m:
    case None{}:
      S.P.fail(U32, "an escape")
    case Some{+c}:
      do S.P<U32>:
        S.P.step(1n)
        return c

# n more bytes of a character
def Char.tail(n: Nat, +v: U32) -> S.P(U32):
  match n:
    case 0n:
      S.P.pure(U32, v)
    case 1n+p:
      do S.P<U32>:
        +b : U32 <- S.P.peek
        S.P.need(X.Code.in(b, 128, 191), "a character")
        S.P.step(1n)
        Char.tail(p, U32.add(U32.shln(v, 6n), U32.sub(b, 128)))

def Char.utf8(+b: U32) -> S.P(U32):
  do S.P<U32>:
    S.P.need(Bool.or(U32.is_lt(b, 128), X.Code.in(b, 194, 244)), "a character")
    S.P.step(1n)
    S.P.if(U32, U32.is_lt(b, 128), u => S.P.pure(U32, b),
      u => S.P.if(U32, U32.is_lt(b, 224), u => Char.tail(1n, U32.sub(b, 192)),
        u => S.P.if(U32, U32.is_lt(b, 240), u => Char.tail(2n, U32.sub(b, 224)), u => Char.tail(3n, U32.sub(b, 240)))))

# a character of a text, or an escape
def Char.read() -> S.P(U32):
  do S.P<U32>:
    esc : Bool <- S.P.take("\\")
    +c : X.Cur <- S.P.cur
    S.P.if(U32, esc,
      u => S.P.if(U32, X.Cur.has(c, "u{"),
        u => Char.hex(Hex.read(8n, X.Cur.move(2n, c), 0, 0n)),
        u => Char.escaped(Char.escape(X.Cur.peek(c)))),
      u => Char.utf8(X.Cur.peek(c)))

# the characters up to the quote
def Char.text(n: Nat, +acc: +List<U32>) -> S.P(+List<U32>):
  match n:
    case 0n:
      S.P.fail(+List<U32>, "a shorter text")
    case 1n+p:
      do S.P<+List<U32>>:
        end : Bool <- S.P.take("\"")
        S.P.if(+List<U32>, end, u => S.P.pure(+List<U32>, List.reverse(&2, U32, acc)), u => do S.P<+List<U32>>:
          c : U32 <- Char.read
          Char.text(p, Con{c, acc}))

def Code.is_scalar(+c: U32) -> Bool:
  Bool.and(U32.is_le(c, 1114111), Bool.not(X.Code.in(c, 55296, 57343)))

def Text.is_plain(cs: +List<U32>) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{c, r}:
      Bool.and(Code.is_scalar(c), Text.is_plain(r))

def Text.chain(cs: +List<U32>) -> T.Term:
  match cs:
    case Nil{}:
      T.Ctr{X.K.SNil, T.End{}}
    case Con{c, r}:
      T.Ctr{X.K.SCon, T.Term.args2(T.Ctr{X.K.Chr, T.Term.args1(T.Wrd{X.K.U32, c})}, Text.chain(r))}

# the text cs: one literal, or its characters when one is no Unicode scalar value
def Text.term.if(plain: Bool, cs: +List<U32>) -> T.Term:
  match plain:
    case True{}:
      T.Str{cs}
    case False{}:
      Text.chain(cs)

def Text.term(+cs: +List<U32>) -> T.Term:
  Text.term.if(Text.is_plain(cs), cs)

# Numbers
# =======

type Digits is Data:
  Digits{ds: +List<U32>, c: X.Cur}

def Digits.read.go(n: Nat, hit: Bool, +c: X.Cur, d: U32, +acc: +List<U32>) -> Digits:
  match n hit:
    case 1n+p True{}:
      +c1 = X.Cur.next(c)
      +d1 = X.Cur.peek(c1)
      Digits.read.go(p, X.Code.is_digit(d1), c1, d1, Con{U32.sub(d, 48), acc})
    case _ _:
      Digits{List.reverse(&2, U32, acc), c}

# the digits from c on, before those of acc in reverse
def Digits.read(n: Nat, +c: X.Cur, acc: +List<U32>) -> Digits:
  +d = X.Cur.peek(c)
  Digits.read.go(n, X.Code.is_digit(d), c, d, acc)

def Num.value.go(ds: +List<U32>, ok: Bool, +v: U32) -> Maybe<&2, U32>:
  match ds ok:
    case _ False{}:
      None{}
    case Nil{} True{}:
      Some{v}
    case Con{+d, r} True{}:
      Num.value.go(r, Bool.not(Bool.or(U32.is_gt(v, 429496729), Bool.and(U32.is_eq(v, 429496729), U32.is_gt(d, 5)))), U32.add(U32.mul(v, 10), d))

# the number that the digits write, when it is a U32
def Num.value(ds: +List<U32>, v: U32) -> Maybe<&2, U32>:
  Num.value.go(ds, True{}, v)

# Floats
# ------
#
# A decimal is its digits, n of them before the point. It is halved or doubled until its whole part has the
# 24 bits of an F32, and then rounded once.

def Dec.halve(ds: +List<U32>, c: Bool) -> +List<U32>:
  match ds:
    case Nil{}:
      match c:
        case True{}:
          [5]
        case False{}:
          []
    case Con{d, r}:
      +x = U32.add(d, Bool.pick(U32, c, 10, 0))
      Con{U32.shr(x), Dec.halve(r, U32.is_eq(U32.and(x, 1), 1))}

type Twice is Data:
  Twice{c: U32, ds: +List<U32>}

def Twice.put(d: U32, r: Twice) -> Twice:
  match r:
    case Twice{c, +ds}:
      +x = U32.add(U32.shl(d), c)
      +o = U32.is_ge(x, 10)
      Twice{Bool.to_u32(o), Con{Bool.pick(U32, o, U32.sub(x, 10), x), ds}}

def Dec.twice(ds: +List<U32>) -> Twice:
  match ds:
    case Nil{}:
      Twice{0, Nil{}}
    case Con{d, r}:
      Twice.put(d, Dec.twice(r))

type Dec is Data:
  Dec{n: Nat, ds: +List<U32>}

def Dec.double.if(z: Bool, n: Nat, c: U32, ds: +List<U32>) -> Dec:
  match z:
    case True{}:
      Dec{n, ds}
    case False{}:
      Dec{1n+n, Con{c, ds}}

def Dec.double.at(+n: Nat, r: Twice) -> Dec:
  match r:
    case Twice{+c, ds}:
      Dec.double.if(U32.is_zero(c), n, c, ds)

# the whole part, or a large number for one with more than 9 digits
def Dec.whole(n: Nat, ds: +List<U32>, +v: U32) -> U32:
  match n ds:
    case 1n+p Con{d, r}:
      Dec.whole(p, r, Bool.pick(U32, U32.is_ge(v, 100000000), 999999999, U32.add(U32.mul(v, 10), d)))
    case 1n+p Nil{}:
      Dec.whole(p, Nil{}, Bool.pick(U32, U32.is_ge(v, 100000000), 999999999, U32.mul(v, 10)))
    case 0n _:
      v

def Dec.is_zero.go(ds: +List<U32>, ok: Bool) -> Bool:
  match ds ok:
    case _ False{}:
      False{}
    case Nil{} True{}:
      True{}
    case Con{d, r} True{}:
      Dec.is_zero.go(r, U32.is_zero(d))

def Dec.is_zero(ds: +List<U32>) -> Bool:
  Dec.is_zero.go(ds, True{})

def Dec.up.eq(eq: Bool, odd: Bool, r: +List<U32>) -> Bool:
  match eq odd:
    case True{} True{}:
      True{}
    case True{} False{}:
      Bool.not(Dec.is_zero(r))
    case False{} _:
      False{}

def Dec.up.gt(gt: Bool, d: U32, odd: Bool, r: +List<U32>) -> Bool:
  match gt:
    case True{}:
      True{}
    case False{}:
      Dec.up.eq(U32.is_eq(d, 5), odd, r)

# whether the part after the point rounds up, for a whole part that is odd or not
def Dec.up(ds: +List<U32>, odd: Bool) -> Bool:
  match ds:
    case Nil{}:
      False{}
    case Con{+d, r}:
      Dec.up.gt(U32.is_gt(d, 5), d, odd, r)

# the bits of w * 2^(k - 200), for a w that has 24 bits or, for the least k, less
def Bits.make(+w: U32, k: U32) -> U32:
  Bool.pick(U32, U32.is_lt(w, 8388608), w, U32.add(U32.shln(U32.sub(k, 50), 23n), U32.sub(w, 8388608)))

def Float.bits.done(over: Bool, +w: U32, n: Nat, ds: +List<U32>, k: U32) -> U32:
  match over:
    case True{}:
      2139095040
    case False{}:
      Bits.make(U32.add(w, Bool.to_u32(Dec.up(List.drop(&2, U32, ds, n), U32.is_eq(U32.and(w, 1), 1)))), k)

def Float.if(-A: Data, c: Bool, yes: Unit -> A, no: Unit -> A) -> A:
  match c:
    case True{}:
      yes(Unit{})
    case False{}:
      no(Unit{})

# the bits of the F32 that is the nearest to d * 2^(k - 200)
def Float.bits(f: Nat, d: Dec, +k: U32) -> U32:
  match f d:
    case 0n _:
      0
    case 1n+p Dec{+n, +ds}:
      +w = Dec.whole(n, ds, 0)
      +q = p
      Float.if(U32, U32.is_ge(w, 16777216), u => Float.bits(q, Dec{n, Dec.halve(ds, False{})}, U32.add(k, 1)),
        u => Float.if(U32, Bool.and(U32.is_lt(w, 8388608), U32.is_gt(k, 51)),
          u => Float.bits(q, Dec.double.at(n, Dec.twice(ds)), U32.sub(k, 1)),
          u => Float.bits.done(U32.is_ge(k, 305), w, n, ds, k)))

def Zeros.add(n: Nat, ds: +List<U32>) -> +List<U32>:
  match n:
    case 0n:
      ds
    case 1n+p:
      Con{0, Zeros.add(p, ds)}

# d * 10^e, or 10^-e
def Dec.shift(d: Dec, neg: Bool, +e: Nat) -> Dec:
  match d neg:
    case Dec{n, ds} False{}:
      Dec{Nat.add(n, e), ds}
    case Dec{+n, ds} True{}:
      Dec{Nat.sub(n, e), Zeros.add(Nat.sub(e, n), ds)}

def Float.term(+b: U32) -> S.P(T.Term):
  do S.P<T.Term>:
    S.P.need(U32.is_lt(b, 2139095040), "a float that an F32 can hold")
    return T.Wrd{X.K.F32, b}

def Digits.ds(d: Digits) -> +List<U32>:
  match d:
    case Digits{ds, _}:
      ds

def Digits.cur(d: Digits) -> X.Cur:
  match d:
    case Digits{_, c}:
      c

# the most that an exponent counts: no F32 has one of 1000
def Exp.value(ds: +List<U32>) -> Nat:
  U32.to_nat(U32.min(1000, Maybe.default(&2, U32, Num.value(ds, 0), 1000)))

def Float.exp.if(has: Bool, d: Dec, c: X.Cur, e: X.Cur, neg: Bool) -> S.P(T.Term):
  match has:
    case True{}:
      +x = Digits.read(1000000n, e, Nil{})
      do S.P<T.Term>:
        S.P.move(Digits.cur(x))
        Float.term(Float.bits(100000n, Dec.shift(d, neg, Exp.value(Digits.ds(x))), 200))
    case False{}:
      do S.P<T.Term>:
        S.P.move(c)
        Float.term(Float.bits(100000n, d, 200))

# the exponent at c, an e with or without a sign, of the number d
def Float.exp(d: Dec, +c: X.Cur, +e: X.Cur, neg: Bool) -> S.P(T.Term):
  Float.exp.if(Bool.and(U32.is_eq(U32.or(X.Cur.peek(c), 32), 101), X.Code.is_digit(X.Cur.peek(e))), d, c, e, neg)

# the float whose digits before the point are ds, and that goes on with the ones of f
def Float.read(ds: +List<U32>, f: Digits) -> S.P(T.Term):
  match f:
    case Digits{fs, +c}:
      +a = X.Cur.next(c)
      +s = X.Cur.peek(a)
      +neg = U32.is_eq(s, 45)
      +n = {ds : +List<U32>}
      Float.exp(Dec{List.length(&2, U32, n), List.append(&2, U32, n, fs)}, c,
        Bool.pick(X.Cur, Bool.or(neg, U32.is_eq(s, 43)), X.Cur.next(a), a), neg)
