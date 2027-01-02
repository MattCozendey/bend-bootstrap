# Facts about Wasm: the tools of the proofs
# =========================================

import Base
import ./split.bend as By

# Pairs
# -----

def P2(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, A, _ => B>

def P3(-A: Data, -B: Data, -C: Data) -> Data:
  P2(A, P2(B, C))

def P4(-A: Data, -B: Data, -C: Data, -E: Data) -> Data:
  P2(A, P3(B, C, E))

def Data.if(b: Bool, A: Data, B: Data) -> Data:
  match b:
    case True{}:
      A
    case False{}:
      B

# A if b, or B
def Alt(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, Bool, b => Data.if(b, A, B)>

def Lt(-a: Nat, -b: Nat) -> Data:
  {Nat.is_lt(a, b) == True{} : Bool}

def both(-A: Data, -B: Data, -G: Type, p: P2(A, B), f: @+a: A -> @+b: B -> G) -> G:
  (+a, b) = p
  f(a, b)

def p2.fst(-A: Data, -B: Data, p: P2(A, B)) -> A:
  (x, _) = p
  x

def p2.snd(-A: Data, -B: Data, p: P2(A, B)) -> B:
  (_, y) = p
  y

# Booleans
# --------

# b is True; b is False
def Yes(-b: Bool) -> Data:
  {b == True{} : Bool}

def Yes.of7(-p: Nat, -c: U32) -> Data:
  Yes(Nat.is_lt(p, U32.to_nat(c)))


def Yes.of6(-k: Nat, -b: Nat, -a: Nat) -> Data:
  Yes(Nat.is_le(Nat.add(k, b), a))


def Yes.of5(-a: Nat, -b: Nat, -c: Nat) -> Data:
  Yes(Nat.is_le(a, Nat.add(b, c)))


def Yes.of4(-max: U32) -> Data:
  Yes(U32.is_lt(max, 2147483648))


def Yes.of3(-most: U32) -> Data:
  Yes(Nat.is_lt(U32.to_nat(most), 65536n))


def Yes.of2(-z: Bool, -z2: Bool) -> Data:
  Yes(Bool.or(Bool.not(z), z2))


def absurd.of2(w: Empty) -> Yes(False{}):
  Empty.absurd(Yes(False{}), w)


def No(-b: Bool) -> Data:
  {b == False{} : Bool}

# A bool b that unfolds to c is c, where Bend compares no part of the two: Bend compares terms
# that are not written alike with all defs unfolded, so it would count up to a number that is in
# both. c is b unfolded until a variable stops it. The proof is always
#   unfold.eq(b, c, e => %e : Unfold(Bool.not(False{}), _); unfold.refl(Bool.not(False{}), c))
# The two ways to write True{} make Bend unfold b, but no more of it, in the place that it then
# compares with c as they are written
def Unfold(-u: Bool, p: P2(Bool, Bool)) -> Data:
  match p:
    case Tuple{True{}, c}:
      {True{} == c : Bool}
    case Tuple{False{}, c}:
      {False{} == c : Bool}

def Unfold.proof(p: P2(Bool, Bool)) -> Type:
  @e: {p == p : P2(Bool, Bool)} -> Unfold(True{}, p)

def unfold.refl(-u: Bool, b: Bool) -> Unfold(u, (b, b)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def unfold.eq(+b: Bool, -c: Bool, h: Unfold.proof((b, c))) -> {b == c : Bool}:
  By.bool(b, b2 => @h2: Unfold(True{}, (b2, c)) -> {b2 == c : Bool}, h2 => h2, h2 => h2)(h({==}))

def is_t(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def is_f(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

# b is True, as a type that has no value when it is not: a case that cannot be is then \{}
def So(b: Bool) -> Data:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def so(b: Bool, h: {b == True{} : Bool}) -> So(b):
  match b:
    case True{}:
      Unit{}
    case False{}:
      (%Equal.sym(Bool, False{}, True{}, h) : is_t(_); Unit{} : Empty)

def ff(-G: Type, e: {False{} == True{} : Bool}) -> G:
  Empty.absurd(G, (%Equal.sym(Bool, False{}, True{}, e) : is_t(_); Unit{} : Empty))

def ft(-G: Type, e: {True{} == False{} : Bool}) -> G:
  Empty.absurd(G, (%Equal.sym(Bool, True{}, False{}, e) : is_f(_); Unit{} : Empty))

def and.l(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def and.r(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      ff({b == True{} : Bool}, h)

def and.i(-a: Bool, -b: Bool, h: {a == True{} : Bool}, g: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, h) : {Bool.and(_, b) == True{} : Bool}
  g

def and.t(a: Bool) -> {Bool.and(a, True{}) == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def and.f(a: Bool) -> {Bool.and(a, False{}) == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def or.f(a: Bool) -> {Bool.or(a, False{}) == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def or.t(a: Bool) -> {Bool.or(a, True{}) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def not.t(a: Bool, h: {Bool.not(a) == True{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      ff({a == False{} : Bool}, h)
    case False{}:
      {==}

def t.l(+a: U32, ok: {Bool.and(Bool.not(U32.is_zero(a)), U32.is_lt(a, 2147483648)) == True{} : Bool}) -> {U32.is_zero(a) == False{} : Bool}:
  not.t(U32.is_zero(a), and.l(Bool.not(U32.is_zero(a)), U32.is_lt(a, 2147483648), ok))


# Maybe
# -----

def Maybe.is(-A: Data, m: Maybe<&2, A>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def is.of2() -> Bool:
  Maybe.is(List<&2, Word(8n)>, None{})


def Maybe.or_else(-A: Data, m: Maybe<&2, A>, d: A) -> A:
  match m:
    case Some{x}:
      x
    case None{}:
      d

def none.some(-A: Data, -G: Type, -x: A, h: {None{} == Some{x} : Maybe<&2, A>}) -> G:
  ff(G, (%h : {Maybe.is(A, None{}) == Maybe.is(A, _) : Bool}; {==}))

def some.none(-A: Data, -G: Type, -x: A, h: {Some{x} == None{} : Maybe<&2, A>}) -> G:
  ft(G, (%h : {Maybe.is(A, Some{x}) == Maybe.is(A, _) : Bool}; {==}))

# b holds and does not hold
def no.both(-G: Type, -b: Bool, h: {b == True{} : Bool}, g: {b == False{} : Bool}) -> G:
  ft(G, (%h : {_ == False{} : Bool}; g))

# P holds for what m has
def All(-A: Data, m: Maybe<&2, A>, P: A -> Type) -> Type:
  match m:
    case Some{x}:
      P(x)
    case None{}:
      Unit

def all.get(-A: Data, -m: Maybe<&2, A>, -x: A, -P: A -> Type, e: {m == Some{x} : Maybe<&2, A>}, h: All(A, m, P)) -> P(x):
  {%e : All(A, _, P); h : All(A, Some{x}, P)}

def some.inj(-A: Data, -x: A, -y: A, h: {Some{x} == Some{y} : Maybe<&2, A>}) -> {x == y : A}:
  %h : {Maybe.or_else(A, Some{x}, x) == Maybe.or_else(A, _, x) : A}
  {==}

def inj.of3(-b: Bool, e: {Some{True{}} == Some{b} : Maybe<&2, Bool>}) -> {( True{}) == ( b) : Bool}:
  some.inj(Bool, True{}, b, e)


def inj.of2(-b: Bool, e: {Some{False{}} == Some{b} : Maybe<&2, Bool>}) -> {( False{}) == ( b) : Bool}:
  some.inj(Bool, False{}, b, e)


# Naturals
# --------

def add.zero(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      %add.zero(p) : {1n+Nat.add(p, 0n) == 1n+_ : Nat}
      {==}

def add.succ(a: Nat, -b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      %add.succ(p, b) : {1n+Nat.add(p, 1n+b) == 1n+_ : Nat}
      {==}

def add.assoc(a: Nat, -b: Nat, -c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      %add.assoc(p, b, c) : {1n+Nat.add(Nat.add(p, b), c) == 1n+_ : Nat}
      {==}

def add.comm(a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, add.zero(b))
    case 1n++p:
      %Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), add.succ(b, p)) : {1n+Nat.add(p, b) == _ : Nat}
      %add.comm(p, b) : {1n+Nat.add(p, b) == 1n+_ : Nat}
      {==}

# b + (a + c) is a + (b + c)
def add.swap(+a: Nat, +b: Nat, -c: Nat) -> {Nat.add(b, Nat.add(a, c)) == Nat.add(a, Nat.add(b, c)) : Nat}:
  -t1 = Nat.add(b, Nat.add(a, c))
  %add.assoc(a, b, c) : {t1 == _ : Nat}
  %add.comm(b, a) : {t1 == Nat.add(_, c) : Nat}
  Equal.sym(Nat, Nat.add(Nat.add(b, a), c), t1, add.assoc(b, a, c))

def sub.zero(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def sub.add(a: Nat, +b: Nat) -> {Nat.sub(Nat.add(a, b), a) == b : Nat}:
  match a:
    case 0n:
      sub.zero(b)
    case 1n+p:
      sub.add(p, b)

def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def succ.inj(-a: Nat, -b: Nat, h: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  %h : {pred(1n+a) == pred(_) : Nat}
  {==}

def zero.succ(-G: Type, -a: Nat, h: {0n == 1n+a : Nat}) -> G:
  ff(G, Equal.cong(Nat, Bool, n => Nat.is_gt(n, 0n), 0n, 1n+a, h))

def succ.zero(-G: Type, -a: Nat, h: {1n+a == 0n : Nat}) -> G:
  zero.succ(G, a, Equal.sym(Nat, 1n+a, 0n, h))

def cmp.refl(a: Nat) -> {Nat.cmp(a, a) == EQ{} : Cmp}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      cmp.refl(p)

def eq.nat(a: Nat, b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n++q:
      ff({0n == 1n+q : Nat}, h)
    case 1n++p 0n:
      ff({1n+p == 0n : Nat}, h)
    case 1n++p 1n++q:
      %eq.nat(p, q, h) : {1n+p == 1n+_ : Nat}
      {==}

def eq.refl(+a: Nat) -> {Nat.is_eq(a, a) == True{} : Bool}:
  %cmp.refl(a) : {Cmp.is_eq(Nat.cmp(a, a)) == Cmp.is_eq(_) : Bool}
  {==}

def le.refl(+a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  %cmp.refl(a) : {Cmp.is_le(Nat.cmp(a, a)) == Cmp.is_le(_) : Bool}
  {==}

def le.both(-a: Nat, -b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(1n+a, 1n+b) == True{} : Bool}:
  h

def lt.cmp(-a: Nat, -b: Nat) -> {Cmp.is_lt(Nat.cmp(a, b)) == Nat.is_lt(a, b) : Bool}:
  {==}

# Two names of one large number are equal: {==} proves Prev of them with no count, since what is
# left once Bend has unfolded both to 1n+x is written alike
def Prev(a: Nat, b: Nat) -> Data:
  match a b:
    case 1n+x 1n+y:
      {x == y : Nat}
    case _ _:
      Empty

def prev.eq(a: Nat, b: Nat, h: Prev(a, b)) -> {a == b : Nat}:
  match a b:
    case 1n+x 1n+y:
      %h : {1n+x == 1n+_ : Nat}
      {==}
    case 0n 0n:
      Empty.absurd({0n == 0n : Nat}, h)
    case 0n 1n+y:
      Empty.absurd({0n == 1n+y : Nat}, h)
    case 1n+x 0n:
      Empty.absurd({1n+x == 0n : Nat}, h)

# Bend counts from one of these to the other, so the count is here only
def most.number() -> {U32.to_nat(65536) == 65536n : Nat}:
  prev.eq(U32.to_nat(65536), 65536n, {==})

# prev.eq for two names of one list that is not empty
def Heads(-A: Data, xs: List<&2, A>, ys: List<&2, A>) -> Data:
  match xs ys:
    case Con{_, _} Con{_, _}:
      {xs == ys : List<&2, A>}
    case _ _:
      Empty

def heads.eq(-A: Data, xs: List<&2, A>, ys: List<&2, A>, h: Heads(A, xs, ys)) -> {xs == ys : List<&2, A>}:
  match xs ys:
    case Con{_, _} Con{_, _}:
      h
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      Empty.absurd({xs == ys : List<&2, A>}, h)
    case Con{_, _} Nil{}:
      Empty.absurd({xs == ys : List<&2, A>}, h)

def le.zero(a: Nat, h: {Nat.is_le(a, 0n) == True{} : Bool}) -> {a == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      ff({1n+p == 0n : Nat}, h)

def le.succ(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n++p 0n:
      ff({Nat.is_le(1n+p, 1n) == True{} : Bool}, h)
    case 1n+p 1n+q:
      le.succ(p, q, h)

def succ.refl2(+mm: Nat) -> {Nat.is_le(mm, 1n+( mm)) == True{} : Bool}:
  le.succ(mm, mm, le.refl(mm))


def succ.succ(+z: Nat) -> {Nat.is_le(z, 1n+( 1n+z)) == True{} : Bool}:
  le.succ(z, 1n+z, le.succ(z, z, le.refl(z)))


def succ.refl(+m: Nat) -> {Nat.is_le((1n+m), 1n+( 1n+m)) == True{} : Bool}:
  le.succ(1n+m, 1n+m, le.refl(1n+m))


def le.trans(a: Nat, b: Nat, c: Nat, h: {Nat.is_le(a, b) == True{} : Bool}, g: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(a, c) == True{} : Bool}:
  match a b c:
    case 0n _ 0n:
      {==}
    case 0n _ 1n+_:
      {==}
    case 1n++p 0n +c0:
      ff({Nat.is_le(1n+p, c0) == True{} : Bool}, h)
    case 1n++p 1n+q 0n:
      ff({Nat.is_le(1n+p, 0n) == True{} : Bool}, g)
    case 1n+p 1n+q 1n+r:
      le.trans(p, q, r, h, g)

def trans.succ(+l: Nat, m: Nat, o: {Nat.is_le((1n+l), m) == True{} : Bool}) -> {Nat.is_le(l, ( m)) == True{} : Bool}:
  le.trans(l, 1n+l, m, le.succ(l, l, le.refl(l)), o)


# less is one more, at most
def lt.le(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_le(1n+a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      ff({Nat.is_le(1n, 0n) == True{} : Bool}, h)
    case 0n 1n+0n:
      {==}
    case 0n 1n+1n+_:
      {==}
    case 1n++p 0n:
      ff({Nat.is_le(2n+p, 0n) == True{} : Bool}, h)
    case 1n+p 1n+q:
      lt.le(p, q, h)

def le.lt(a: Nat, b: Nat, h: {Nat.is_le(1n+a, b) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case +a0 0n:
      ff({Nat.is_lt(a0, 0n) == True{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+p 1n+q:
      le.lt(p, q, h)

def lt.refl(+l: Nat) -> {Nat.is_lt(l, ( 1n+l)) == True{} : Bool}:
  le.lt(l, 1n+l, le.refl(1n+l))


def le.of_zero(b: Nat) -> {Nat.is_le(0n, b) == True{} : Bool}:
  match b:
    case 0n:
      {==}
    case 1n+_:
      {==}

def of_zero.of2(nw: Nat) -> {Nat.is_le(0n, Nat.mul(24n, 1n+nw)) == True{} : Bool}:
  le.of_zero(Nat.mul(24n, 1n+nw))


def le.add(a: Nat, +b: Nat) -> {Nat.is_le(a, Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n:
      le.of_zero(b)
    case 1n+p:
      le.add(p, b)

# b is a and what is left of it
def le.sub(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  match a b:
    case 0n +b0:
      sub.zero(b0)
    case 1n++p 0n:
      ff({Nat.add(1n+p, 0n) == 0n : Nat}, h)
    case 1n++p 1n++q:
      %le.sub(p, q, h) : {1n+Nat.add(p, Nat.sub(q, p)) == 1n+_ : Nat}
      {==}

def le.mono(a: Nat, -b: Nat, -c: Nat, h: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, b), Nat.add(a, c)) == True{} : Bool}:
  match a:
    case 0n:
      h
    case 1n+p:
      le.mono(p, b, c, h)

# either a < b, or not
def lt.not(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == False{} : Bool}) -> {Nat.is_le(b, a) == True{} : Bool}:
  match a b:
    case _ 0n:
      {==}
    case 0n 1n++q:
      ft({Nat.is_le(1n+q, 0n) == True{} : Bool}, h)
    case 1n+p 1n+q:
      lt.not(p, q, h)

def lt.zero(-G: Type, a: Nat, h: {Nat.is_lt(a, 0n) == True{} : Bool}) -> G:
  match a:
    case 0n:
      ff(G, h)
    case 1n+_:
      ff(G, h)

def lt.succ(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n++p 0n:
      ff({Nat.is_lt(1n+p, 1n) == True{} : Bool}, h)
    case 1n+p 1n+q:
      lt.succ(p, q, h)

def lt.pred(a: Nat, b: Nat, h: {Nat.is_lt(1n+a, b) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case +a0 0n:
      ff({Nat.is_lt(a0, 0n) == True{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+p 1n+q:
      lt.pred(p, q, h)

def lt.one(a: Nat, h: {Nat.is_lt(a, 1n) == True{} : Bool}) -> {a == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+0n:
      ff({1n == 0n : Nat}, h)
    case 2n++p:
      ff({2n+p == 0n : Nat}, h)

def lt.le.lt(a: Nat, b: Nat, c: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}, g: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case +a0 0n +c0:
      lt.zero({Nat.is_lt(a0, c0) == True{} : Bool}, a0, h)
    case +a0 1n++q 0n:
      ff({Nat.is_lt(a0, 0n) == True{} : Bool}, g)
    case 0n 1n+_ 1n+_:
      {==}
    case 1n+p 1n+q 1n+r:
      lt.le.lt(p, q, r, h, g)

def lt.weak(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  match a b:
    case 0n +b0:
      le.of_zero(b0)
    case 1n++p 0n:
      ff({Nat.is_le(1n+p, 0n) == True{} : Bool}, h)
    case 1n+p 1n+q:
      lt.weak(p, q, h)

def lt.ne(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_eq(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n:
      ff({True{} == False{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      ff({Nat.is_eq(1n+p, 0n) == False{} : Bool}, h)
    case 1n+p 1n+q:
      lt.ne(p, q, h)

# Lists
# -----

def len(-A: Data, xs: List<&2, A>) -> Nat:
  List.length(&2, A, xs)

def app(-A: Data, xs: List<&2, A>, ys: List<&2, A>) -> List<&2, A>:
  List.append(&2, A, xs, ys)

# the items of xs in the other order, then ys
def rev(-A: Data, xs: List<&2, A>, ys: List<&2, A>) -> List<&2, A>:
  List.reverse.go(&2, A, xs, ys)

def app.nil(-A: Data, xs: List<&2, A>) -> {app(A, xs, Nil{}) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %app.nil(A, rest) : {Con{x, app(A, rest, Nil{})} == Con{x, _} : List<&2, A>}
      {==}

def app.assoc(-A: Data, xs: List<&2, A>, -ys: List<&2, A>, -zs: List<&2, A>) ->
  {app(A, app(A, xs, ys), zs) == app(A, xs, app(A, ys, zs)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %app.assoc(A, rest, ys, zs) : {Con{x, app(A, app(A, rest, ys), zs)} == Con{x, _} : List<&2, A>}
      {==}

def len.app(-A: Data, xs: List<&2, A>, -ys: List<&2, A>) -> {len(A, app(A, xs, ys)) == Nat.add(len(A, xs), len(A, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %len.app(A, rest, ys) : {1n+len(A, app(A, rest, ys)) == 1n+_ : Nat}
      {==}

def rev.app(-A: Data, xs: List<&2, A>, -ys: List<&2, A>, -zs: List<&2, A>) ->
  {app(A, rev(A, xs, ys), zs) == rev(A, xs, app(A, ys, zs)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      rev.app(A, rest, Con{x, ys}, zs)

def rev.rev(-A: Data, xs: List<&2, A>, -ys: List<&2, A>, -zs: List<&2, A>) ->
  {rev(A, rev(A, xs, ys), zs) == rev(A, ys, app(A, xs, zs)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      rev.rev(A, rest, Con{x, ys}, zs)

def rev.len(-A: Data, xs: List<&2, A>, -ys: List<&2, A>) -> {len(A, rev(A, xs, ys)) == Nat.add(len(A, xs), len(A, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %add.succ(len(A, rest), len(A, ys)) : {len(A, rev(A, rest, Con{x, ys})) == _ : Nat}
      rev.len(A, rest, Con{x, ys})

def take.zero(-A: Data, xs: List<&2, A>) -> {List.take(&2, A, xs, 0n) == Nil{} : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def drop.zero(-A: Data, xs: List<&2, A>) -> {List.drop(&2, A, xs, 0n) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def drop.all(-A: Data, xs: List<&2, A>) -> {List.drop(&2, A, xs, List.length(&2, A, xs)) == Nil{} : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      drop.all(A, rest)

# the first |xs| items of xs then ys, and the others
def take.app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) -> {List.take(&2, A, app(A, xs, ys), len(A, xs)) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      take.zero(A, ys)
    case Con{+x, +rest}:
      %take.app(A, rest, ys) : {Con{x, List.take(&2, A, app(A, rest, ys), len(A, rest))} == Con{x, _} : List<&2, A>}
      {==}

def drop.app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) -> {List.drop(&2, A, app(A, xs, ys), len(A, xs)) == ys : List<&2, A>}:
  match xs:
    case Nil{}:
      drop.zero(A, ys)
    case Con{_, +rest}:
      drop.app(A, rest, ys)

def len.rep(-A: Data, n: Nat, -x: A) -> {len(A, List.replicate(A, n, x)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %len.rep(A, p, x) : {1n+len(A, List.replicate(A, p, x)) == 1n+_ : Nat}
      {==}

# n items x in the other order are the same
def rep.snoc(-A: Data, n: Nat, -x: A, -ys: List<&2, A>) ->
  {app(A, List.replicate(A, n, x), Con{x, ys}) == Con{x, app(A, List.replicate(A, n, x), ys)} : List<&2, A>}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %rep.snoc(A, p, x, ys) : {Con{x, app(A, List.replicate(A, p, x), Con{x, ys})} == Con{x, _} : List<&2, A>}
      {==}

def rep.rev(-A: Data, n: Nat, -x: A, -ys: List<&2, A>) ->
  {rev(A, List.replicate(A, n, x), ys) == app(A, List.replicate(A, n, x), ys) : List<&2, A>}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %rep.snoc(A, p, x, ys) : {rev(A, List.replicate(A, p, x), Con{x, ys}) == _ : List<&2, A>}
      rep.rev(A, p, x, Con{x, ys})

# a list with one more at the end
def app.snoc(-A: Data, xs: List<&2, A>, -y: A, -zs: List<&2, A>) -> {app(A, xs, Con{y, zs}) == app(A, app(A, xs, Con{y, Nil{}}), zs) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, +t}:
      %app.snoc(A, t, y, zs) : {Con{x, app(A, t, Con{y, zs})} == Con{x, _} : List<&2, A>}
      {==}

def len.snoc(-A: Data, xs: List<&2, A>, -y: A) -> {len(A, app(A, xs, Con{y, Nil{}})) == 1n+len(A, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +t}:
      %len.snoc(A, t, y) : {1n+len(A, app(A, t, Con{y, Nil{}})) == 1n+_ : Nat}
      {==}

# what is at j is in the list
def get.lt(-A: Data, xs: List<&2, A>, j: Nat, -x: A, h: {List.get(&2, A, xs, j) == Some{x} : Maybe<&2, A>}) -> {Nat.is_lt(j, len(A, xs)) == True{} : Bool}:
  match xs j:
    case Nil{} j:
      none.some(A, {Nat.is_lt(j, 0n) == True{} : Bool}, x, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, t} 1n+p:
      get.lt(A, t, p, x, h)

# one place holds one thing
def some.one(-A: Data, -m: Maybe<&2, A>, -x: A, -y: A, h: {m == Some{x} : Maybe<&2, A>}, g: {m == Some{y} : Maybe<&2, A>}) -> {x == y : A}:
  some.inj(A, x, y, (%h : {_ == Some{y} : Maybe<&2, A>}; g))

def some.eq(-A: Data, -x: A, -y: A, h: {x == y : A}) -> {Some{x} == Some{y} : Maybe<&2, A>}:
  %h : {Some{x} == Some{_} : Maybe<&2, A>}
  {==}

def eq.refl2(i: Nat) -> {Some{( Nat.is_eq(i, i))} == Some{( True{})} : Maybe<&2, Bool>}:
  some.eq(Bool, Nat.is_eq(i, i), True{}, eq.refl(i))


# the two ends of a chain of three
def across(-T: Data, -a: T, -b: T, -c: T, -d: T, e: {b == a : T}, f: {b == c : T}, g: {c == d : T}) -> {a == d : T}:
  %e : {_ == d : T}
  %g : {b == _ : T}
  f

# A finite number of cases
# ------------------------

# P holds for i, i + 1 and so on, up to m more
def Each(~P: Nat -> Bool, m: Nat, +i: Nat) -> Bool:
  match m:
    case 0n:
      P(i)
    case 1n+p:
      P(i) && Each(~P, p, 1n+i)

def each.go(~P: Nat -> Bool, m: Nat, +i: Nat, j: Nat, +h: {Each(~P, m, i) == True{} : Bool}, +e: {Nat.is_le(j, m) == True{} : Bool}) -> {P(Nat.add(j, i)) == True{} : Bool}:
  match m j:
    case 0n 0n:
      h
    case 1n+p 0n:
      and.l(P(i), Each(~P, p, 1n+i), h)
    case 0n 1n+q:
      ff({P(Nat.add(1n+q, i)) == True{} : Bool}, e)
    case 1n++p 1n++q:
      %add.succ(q, i) : {P(_) == True{} : Bool}
      each.go(~P, p, 1n+i, q, and.r(P(i), Each(~P, p, 1n+i), h), e)

# P holds for n <= m, as it does for each number up to m
def each(~P: Nat -> Bool, +m: Nat, +n: Nat, h: {Each(~P, m, 0n) == True{} : Bool}, e: {Nat.is_le(n, m) == True{} : Bool}) -> {P(n) == True{} : Bool}:
  %add.zero(n) : {P(_) == True{} : Bool}
  each.go(~P, m, 0n, n, h, e)


def le.more(k: Nat, +a: Nat, +b: Nat, h: Yes(Nat.is_le(a, b))) -> Yes.of5(a, k, b):
  match k:
    case 0n:
      h
    case 1n++m:
      le.succ(a, Nat.add(m, b), le.more(m, a, b, h))

def or_no(b: Bool, -d: Bool, h: Yes(Bool.or(Bool.not(b), d)), e: Yes(b)) -> Yes(d):
  match b:
    case True{}:
      h
    case False{}:
      ff(Yes(d), e)

def most_le(a: Nat, b: Nat, d: Nat, h: Yes(Nat.is_le(a, d)), g: Yes(Nat.is_le(b, d))) -> Yes(Nat.is_le(Nat.max(a, b), d)):
  match a b d:
    case 0n b d:
      g
    case 1n+a 0n d:
      h
    case 1n+a 1n+b 0n:
      h
    case 1n+a 1n+b 1n+d:
      most_le(a, b, d, h, g)

def count(+i: Nat, +m: Nat, +a: Nat) -> {Nat.add(1n+i, Nat.add(m, a)) == Nat.add(1n+m, Nat.add(i, a)) : Nat}:
  %add.swap(m, i, a) : {1n+Nat.add(i, Nat.add(m, a)) == 1n+_ : Nat}
  {==}

def and.t2(b: Bool, h: No(Bool.and(b, True{}))) -> No(b):
  match b:
    case True{}:
      h
    case False{}:
      {==}

def lt.with(i: Nat, n: Nat, +m: Nat, h: Yes(Nat.is_lt(i, n))) -> Yes(Nat.is_lt(i, Nat.add(n, m))):
  match i n:
    case 0n 0n:
      ff(Yes(Nat.is_lt(0n, m)), h)
    case 1n+(+j) 0n:
      ff(Yes(Nat.is_lt(1n+j, m)), h)
    case 0n 1n+_:
      {==}
    case 1n+j 1n+p:
      lt.with(j, p, m, h)

def other.next(x: Bool, c: Cmp, h: No(Cmp.is_eq(Word.cmp.fin(x, x, c)))) -> No(Cmp.is_eq(c)):
  match x c:
    case _ LT{}:
      {==}
    case _ GT{}:
      {==}
    case False{} EQ{}:
      h
    case True{} EQ{}:
      h

def nlt(a: Nat, b: Nat, h: Yes(Nat.is_le(b, a))) -> No(Nat.is_lt(a, b)):
  match a b:
    case _ 0n:
      {==}
    case 0n 1n++q:
      ff(No(Nat.is_lt(0n, 1n+q)), h)
    case 1n+p 1n+q:
      nlt(p, q, h)

def min.far(a: Nat, b: Nat, h: Yes(Nat.is_le(b, a))) -> {Nat.min(a, b) == b : Nat}:
  match a b:
    case _ 0n:
      {==}
    case 0n 1n+(+q):
      ff({Nat.min(0n, 1n+q) == 1n+q : Nat}, h)
    case 1n+(+p) 1n+(+q):
      %min.far(p, q, h) : {1n+Nat.min(p, q) == 1n+_ : Nat}
      {==}

def sub.no(z: Nat, n: Nat, h: No(Nat.is_le(z, n))) -> {Nat.sub(n, z) == 0n : Nat}:
  match z n:
    case _ 0n:
      {==}
    case 0n 1n+m:
      ft({Nat.sub(1n+m, 0n) == 0n : Nat}, h)
    case 1n+y 1n+m:
      sub.no(y, m, h)

def both.le(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h: Yes(Nat.is_le(a, c)), g: Yes(Nat.is_le(b, d))) -> Yes(Nat.is_le(Nat.add(a, b), Nat.add(c, d))):
  le.trans(Nat.add(a, b), Nat.add(a, d), Nat.add(c, d), le.mono(a, b, d, g),
    (%add.comm(d, a) : Yes(Nat.is_le(_, Nat.add(c, d))); %add.comm(d, c) : Yes(Nat.is_le(Nat.add(d, a), _)); le.mono(d, a, c, h) : Yes(Nat.is_le(Nat.add(a, d), Nat.add(c, d)))))

def le.pred(a: Nat, b: Nat, h: Yes(Nat.is_le(1n+a, b))) -> Yes(Nat.is_le(a, b)):
  match a b:
    case 0n _:
      le.of_zero(b)
    case 1n+p 0n:
      h
    case 1n+p 1n+q:
      le.pred(p, q, h)

def le.false.lt(a: Nat, b: Nat, h: No(Nat.is_le(a, b))) -> Yes(Nat.is_lt(b, a)):
  match a b:
    case 0n 0n:
      ft(Yes(False{}), h)
    case 0n 1n++q:
      ft(Yes(Nat.is_lt(1n+q, 0n)), h)
    case 1n++p 0n:
      {==}
    case 1n++p 1n++q:
      le.false.lt(p, q, h)

def not.back(a: Nat, b: Nat, h: Yes(Nat.is_lt(a, b))) -> No(Nat.is_eq(b, a)):
  match a b:
    case +a0 0n:
      lt.zero(No(Nat.is_eq(0n, a0)), a0, h)
    case 0n 1n+_:
      {==}
    case 1n+p 1n+q:
      not.back(p, q, h)

def and.turn(a: Bool, b: Bool) -> {Bool.and(a, b) == Bool.and(b, a) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case _ False{}:
      {==}
    case False{} True{}:
      {==}
def cmp_eq(n: Nat, i: Nat, e: {Nat.cmp(n, i) == EQ{} : Cmp}) -> {n == i : Nat}:
  match n i:
    case 0n 0n:
      {==}
    case 0n 1n++p:
      ff({0n == 1n+p : Nat}, (%e : {Cmp.is_eq(LT{}) == Cmp.is_eq(_) : Bool}; {==}))
    case 1n++p 0n:
      ff({1n+p == 0n : Nat}, (%e : {Cmp.is_eq(GT{}) == Cmp.is_eq(_) : Bool}; {==}))
    case 1n++p 1n++q:
      %cmp_eq(p, q, e) : {1n+p == 1n+_ : Nat}
      {==}

def left.le(+a: Nat, +b: Nat, +n: Nat, +x: Nat, h: Yes(Nat.is_le(Nat.add(Nat.add(a, b), n), x))) -> Yes.of6(a, n, x):
  le.trans(Nat.add(a, n), Nat.add(Nat.add(a, b), n), x, (%add.comm(n, a) : Yes(Nat.is_le(_, Nat.add(Nat.add(a, b), n))); %add.comm(n, Nat.add(a, b)) : Yes(Nat.is_le(Nat.add(n, a), _));
    le.mono(n, a, Nat.add(a, b), le.add(a, b)) : Yes(Nat.is_le(Nat.add(a, n), Nat.add(Nat.add(a, b), n)))), h)

def right.le(+a: Nat, +b: Nat, +n: Nat, +x: Nat, h: Yes(Nat.is_le(Nat.add(Nat.add(a, b), n), x))) -> Yes.of6(b, n, x):
  left.le(b, a, n, x, (%add.comm(a, b) : Yes(Nat.is_le(Nat.add(_, n), x)); h : Yes(Nat.is_le(Nat.add(Nat.add(b, a), n), x))))

def lt.not.le(a: Nat, b: Nat, h: Yes(Nat.is_lt(a, b))) -> No(Nat.is_le(b, a)):
  match a b:
    case 0n 0n:
      ff(No(True{}), h)
    case 0n 1n++_:
      {==}
    case 1n++p 0n:
      ff(No(Nat.is_le(0n, 1n+p)), h)
    case 1n++p 1n++q:
      lt.not.le(p, q, h)

def step.le(+x: Nat, +a: Nat, +y: Nat, +b: Nat, +c: Nat,
  hx: Yes.of5(x, a, y),
  hy: Yes.of5(y, b, c)) ->
  Yes(Nat.is_le(x, Nat.add(Nat.add(a, b), c))):
  %Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), add.assoc(a, b, c)) :
    Yes(Nat.is_le(x, _))
  le.trans(x, Nat.add(a, y), Nat.add(a, Nat.add(b, c)), hx, le.mono(a, y, Nat.add(b, c), hy))

def or_map(a: Bool, -b: Bool, -c: Bool, h: Yes(Bool.or(a, b)), g: Yes(b) -> Yes(c)) -> Yes(Bool.or(a, c)):
  match a:
    case True{}:
      {==}
    case False{}:
      g(h)

def le.add.r(+a: Nat, +b: Nat, +c: Nat, h: Yes(Nat.is_le(a, b))) -> Yes(Nat.is_le(Nat.add(a, c), Nat.add(b, c))):
  %add.comm(c, a) : Yes(Nat.is_le(_, Nat.add(b, c)))
  %add.comm(c, b) : Yes(Nat.is_le(Nat.add(c, a), _))
  le.mono(c, a, b, h)

def sub_le(k: Nat, a: Nat, d: Nat, h: Yes.of5(a, k, d)) -> Yes(Nat.is_le(Nat.sub(a, k), d)):
  match k a:
    case 0n +a:
      %Equal.sym(Nat, Nat.sub(a, 0n), a, sub.zero(a)) : Yes(Nat.is_le(_, d))
      h
    case 1n+k 0n:
      le.of_zero(d)
    case 1n+k 1n+a:
      sub_le(k, a, d, h)

def nat.next(f: Bool, g: Bool, h: Yes(f), e: No(Bool.and(f, Bool.not(g)))) -> Yes(g):
  match f g:
    case True{} True{}:
      {==}
    case True{} False{}:
      ft(Yes(g), e)
    case False{} _:
      ff(Yes(g), h)

def double_le(a: Nat, b: Nat, h: Yes(Nat.is_le(a, b))) -> Yes(Nat.is_le(Nat.double(a), Nat.double(b))):
  match a b:
    case 0n +b:
      le.of_zero(Nat.double(b))
    case 1n+a 0n:
      ff(Yes(Nat.is_le(Nat.double(1n+a), 0n)), h)
    case 1n+a 1n+b:
      double_le(a, b, h)

def or.false(a: Bool, -b: Bool, h: No(Bool.or(a, b))) -> P2(No(a), No(b)):
  match a:
    case True{}:
      ft(P2(No(a), No(b)), h)
    case False{}:
      ({==}, h)

def lt.two(n: Nat) -> Yes(Nat.is_lt(n, 2n+n)):
  match n:
    case 0n:
      {==}
    case 1n+p:
      lt.two(p)

def not.eq(a: Nat, b: Nat, h: No(Nat.is_eq(a, b))) -> No(Nat.is_eq(b, a)):
  match a b:
    case 0n 0n:
      h
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+a1 1n+b1:
      not.eq(a1, b1, h)

def both_in(a: Bool, -b: Bool, -c: Bool, -d: Bool, h: Yes(Bool.and(a, b)), l: Yes(a) -> Yes(c), r: Yes(b) -> Yes(d)) -> Yes(Bool.and(c, d)):
  match a:
    case True{}:
      %Equal.sym(Bool, c, a, l({==})) : Yes(Bool.and(_, d))
      r(h)
    case False{}:
      ff(Yes(Bool.and(c, d)), h)

def eq.bool(+a: Nat, -b: Nat, e: {a == b : Nat}) -> Yes(Nat.is_eq(a, b)):
  %e : Yes(Nat.is_eq(a, _))
  eq.refl(a)

def not_has(b: Bool, h: Yes(Bool.not(b))) -> No(b):
  match b:
    case True{}:
      ff(No(b), h)
    case False{}:
      {==}

def lt.one.fin(b: Bool, c: Cmp, +w: Word(7n), hge: Yes(Cmp.is_ge(c)),
  h: Yes(Cmp.is_lt(Word.cmp.fin(b, True{}, c)))) ->
  P2(No(b), {c == EQ{} : Cmp}):
  match b c hge h:
    case _ LT{} hge0 _:
      ff(P2(No(b), {c == EQ{} : Cmp}), hge0)
    case _ GT{} _ h0:
      ff(P2(No(b), {c == EQ{} : Cmp}), h0)
    case False{} EQ{} _ _:
      ({==}, {==})
    case True{} EQ{} _ h0:
      ff(P2(No(b), {c == c : Cmp}), h0)

def not_not(b: Bool, h: No(Bool.not(b))) -> Yes(b):
  match b:
    case True{}:
      {==}
    case False{}:
      ft(Yes(b), h)

def same(a: Bool, b: Bool, h: Yes(Bool.not(Bool.xor(a, b)))) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      ff({a == b : Bool}, h)
    case False{} True{}:
      ff({a == b : Bool}, h)

def u32.lt.ne(+a: U32, +b: U32, h: {U32.cmp(a, b) == LT{} : Cmp}) -> No(U32.is_eq(a, b)):
  %h : {Cmp.is_eq(U32.cmp(a, b)) == Cmp.is_eq(_) : Bool}
  {==}

def le_lt(+a: Nat, +b: Nat, +c: Nat, h: Yes(Nat.is_le(a, b)), g: Yes(Nat.is_lt(b, c))) -> Yes(Nat.is_lt(a, c)):
  le.lt(a, c, le.trans(1n+a, 1n+b, c, le.both(a, b, h), lt.le(b, c, g)))

def or_f(b: Bool, h: Yes(Bool.or(b, False{}))) -> Yes(b):
  match b:
    case True{}:
      {==}
    case False{}:
      h

def most_l(a: Nat, b: Nat, d: Nat, h: Yes(Nat.is_le(Nat.max(a, b), d))) -> Yes(Nat.is_le(a, d)):
  match a b d:
    case 0n b d:
      le.of_zero(d)
    case 1n+a 0n d:
      h
    case 1n+a 1n+b 0n:
      h
    case 1n+a 1n+b 1n+d:
      most_l(a, b, d, h)

def most_r(a: Nat, b: Nat, d: Nat, h: Yes(Nat.is_le(Nat.max(a, b), d))) -> Yes(Nat.is_le(b, d)):
  match a b d:
    case 0n b d:
      h
    case 1n+a 0n d:
      le.of_zero(d)
    case 1n+a 1n+b 0n:
      h
    case 1n+a 1n+b 1n+d:
      most_r(a, b, d, h)

def assoc(a: Bool, -b: Bool, -c: Bool) -> {Bool.and(Bool.and(a, b), c) == Bool.and(a, Bool.and(b, c)) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def or.l(a: Bool, -b: Bool, h: No(Bool.or(a, b))) -> No(a):
  match a:
    case False{}:
      {==}
    case True{}:
      h

def or.r(a: Bool, -b: Bool, h: No(Bool.or(a, b))) -> No(b):
  match a:
    case False{}:
      h
    case True{}:
      ft(No(b), h)

def not.f(-a: Bool, h: No(a)) -> Yes(Bool.not(a)):
  %h : {Bool.not(a) == Bool.not(_) : Bool}
  {==}

def lt_up(i: Nat, n: Nat, h: Yes(Nat.is_lt(i, 1n+n)), g: No(Nat.is_eq(i, n))) -> Yes(Nat.is_lt(i, n)):
  match i n:
    case 0n 0n:
      ff(Yes(Nat.is_lt(0n, 0n)), Equal.sym(Bool, True{}, False{}, g))
    case 0n 1n+_:
      {==}
    case 1n+0n 0n:
      ff(Yes(Nat.is_lt(1n, 0n)), h)
    case 1n+1n+a 0n:
      ff(Yes(Nat.is_lt(1n+1n+a, 0n)), h)
    case 1n+a 1n+b:
      lt_up(a, b, h, g)

