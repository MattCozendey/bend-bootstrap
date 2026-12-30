# Core proof tools
# ================

import Base

# Pairs
# -----

def P2(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, A, _ => B>

def p2.fst(-A: Data, -B: Data, p: P2(A, B)) -> A:
  (x, _) = p
  x

def p2.snd(-A: Data, -B: Data, p: P2(A, B)) -> B:
  (_, y) = p
  y

# Equality
# --------

def trans3(-A: Type, -a: A, -b: A, -c: A, -d: A,
  ab: {a == b : A}, bc: {b == c : A}, cd: {c == d : A}) -> {a == d : A}:
  Equal.trans(A, a, c, d, Equal.trans(A, a, b, c, ab, bc), cd)

def trans4(-A: Type, -a: A, -b: A, -c: A, -d: A, -e: A,
  ab: {a == b : A}, bc: {b == c : A}, cd: {c == d : A}, de: {d == e : A}) -> {a == e : A}:
  Equal.trans(A, a, d, e, trans3(A, a, b, c, d, ab, bc, cd), de)

def sym_trans(-A: Type, -a: A, -b: A, -c: A,
  ab: {a == b : A}, ac: {a == c : A}) -> {b == c : A}:
  Equal.trans(A, b, a, c, Equal.sym(A, a, b, ab), ac)

def cong2(-A: Type, -B: Type, -C: Type, -f: A -> B -> C,
  -a1: A, -a2: A, -b1: B, -b2: B,
  ea: {a1 == a2 : A}, eb: {b1 == b2 : B}) -> {f(a1, b1) == f(a2, b2) : C}:
  Equal.trans(C, f(a1, b1), f(a2, b1), f(a2, b2),
    Equal.cong(A, C, x => f(x, b1), a1, a2, ea),
    Equal.cong(B, C, y => f(a2, y), b1, b2, eb))

# Booleans
# --------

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

def unfold.get(-u: Bool, b: Bool, -c: Bool, h: Unfold(u, (b, c))) -> {b == c : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      h

def unfold.eq(+b: Bool, -c: Bool, h: Unfold.proof((b, c))) -> {b == c : Bool}:
  unfold.get(True{}, b, c, h({==}))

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

def and.i(a: Bool, -b: Bool, h: {a == True{} : Bool}, g: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  match a:
    case True{}:
      g
    case False{}:
      h

def and3.l(a: Bool, -b: Bool, -c: Bool, h: {Bool.and(a, Bool.and(b, c)) == True{} : Bool}) -> {a == True{} : Bool}:
  and.l(a, Bool.and(b, c), h)

def and3.m(a: Bool, b: Bool, -c: Bool, h: {Bool.and(a, Bool.and(b, c)) == True{} : Bool}) -> {b == True{} : Bool}:
  and.l(b, c, and.r(a, Bool.and(b, c), h))

def and3.r(a: Bool, b: Bool, -c: Bool, h: {Bool.and(a, Bool.and(b, c)) == True{} : Bool}) -> {c == True{} : Bool}:
  and.r(b, c, and.r(a, Bool.and(b, c), h))

def and4.a(a: Bool, -b: Bool, -c: Bool, -d: Bool, h: {Bool.and(a, Bool.and(b, Bool.and(c, d))) == True{} : Bool}) -> {a == True{} : Bool}:
  and.l(a, Bool.and(b, Bool.and(c, d)), h)

def and4.b(a: Bool, b: Bool, -c: Bool, -d: Bool, h: {Bool.and(a, Bool.and(b, Bool.and(c, d))) == True{} : Bool}) -> {b == True{} : Bool}:
  and.l(b, Bool.and(c, d), and.r(a, Bool.and(b, Bool.and(c, d)), h))

def and4.c(a: Bool, b: Bool, c: Bool, -d: Bool, h: {Bool.and(a, Bool.and(b, Bool.and(c, d))) == True{} : Bool}) -> {c == True{} : Bool}:
  and.l(c, d, and.r(b, Bool.and(c, d), and.r(a, Bool.and(b, Bool.and(c, d)), h)))

def and4.d(a: Bool, b: Bool, c: Bool, -d: Bool, h: {Bool.and(a, Bool.and(b, Bool.and(c, d))) == True{} : Bool}) -> {d == True{} : Bool}:
  and.r(c, d, and.r(b, Bool.and(c, d), and.r(a, Bool.and(b, Bool.and(c, d)), h)))

def and.map(a: Bool, -b: Bool, +c: Bool, -d: Bool,
  h: {Bool.and(a, b) == True{} : Bool},
  f: {a == True{} : Bool} -> {c == True{} : Bool},
  g: {b == True{} : Bool} -> {d == True{} : Bool}) -> {Bool.and(c, d) == True{} : Bool}:
  match a:
    case True{}:
      and.i(c, d, f({==}), g(h))
    case False{}:
      ff({Bool.and(c, d) == True{} : Bool}, h)

def and.map.r(a: Bool, -b: Bool, -c: Bool,
  h: {Bool.and(a, b) == True{} : Bool},
  g: {b == True{} : Bool} -> {c == True{} : Bool}) -> {Bool.and(a, c) == True{} : Bool}:
  match a:
    case True{}:
      g(h)
    case False{}:
      h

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
      ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# Maybe
# -----

def Maybe.is(-A: Data, m: Maybe<&2, A>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def Maybe.or_else(-A: Data, m: Maybe<&2, A>, d: A) -> A:
  match m:
    case Some{x}:
      x
    case None{}:
      d

def none.some(-A: Data, -G: Type, -x: A, h: {None{} == Some{x} : Maybe<&2, A>}) -> G:
  ff(G, Equal.cong(Maybe<&2, A>, Bool, m => Maybe.is(A, m), None{}, Some{x}, h))

def some.inj(-A: Data, +x: A, -y: A, h: {Some{x} == Some{y} : Maybe<&2, A>}) -> {x == y : A}:
  Equal.cong(Maybe<&2, A>, A, m => Maybe.or_else(A, m, x), Some{x}, Some{y}, h)

# Naturals
# --------

def add.zero(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, 0n), p, add.zero(p))

def add.succ(a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, 1n+b), 1n+Nat.add(p, b), add.succ(p, b))

def add.assoc(a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), add.assoc(p, b, c))

def add.comm(a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, add.zero(b))
    case 1n++p:
      Equal.trans(Nat, 1n+Nat.add(p, b), 1n+Nat.add(b, p), Nat.add(b, 1n+p),
        Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, b), Nat.add(b, p), add.comm(p, b)),
        Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), add.succ(b, p)))

# b + (a + c) is a + (b + c)
def add.swap(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(b, Nat.add(a, c)) == Nat.add(a, Nat.add(b, c)) : Nat}:
  %add.assoc(a, b, c) : {Nat.add(b, Nat.add(a, c)) == _ : Nat}
  %add.comm(b, a) : {Nat.add(b, Nat.add(a, c)) == Nat.add(_, c) : Nat}
  Equal.sym(Nat, Nat.add(Nat.add(b, a), c), Nat.add(b, Nat.add(a, c)), add.assoc(b, a, c))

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
  Equal.cong(Nat, Nat, n => pred(n), 1n+a, 1n+b, h)

def zero.succ(-G: Type, -a: Nat, h: {0n == 1n+a : Nat}) -> G:
  ff(G, Equal.cong(Nat, Bool, n => Nat.is_gt(n, 0n), 0n, 1n+a, h))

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
      Equal.cong(Nat, Nat, n => 1n+n, p, q, eq.nat(p, q, h))

def eq.refl(+a: Nat) -> {Nat.is_eq(a, a) == True{} : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Nat.cmp(a, a), EQ{}, cmp.refl(a))

def le.refl(+a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_le(c), Nat.cmp(a, a), EQ{}, cmp.refl(a))

def le.cmp(+a: Nat, +b: Nat) -> {Cmp.is_le(Nat.cmp(a, b)) == Nat.is_le(a, b) : Bool}:
  {==}

def le.both(-a: Nat, -b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(1n+a, 1n+b) == True{} : Bool}:
  h

def lt.cmp(+a: Nat, +b: Nat) -> {Cmp.is_lt(Nat.cmp(a, b)) == Nat.is_lt(a, b) : Bool}:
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
      Equal.cong(Nat, Nat, n => 1n+n, x, y, h)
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
    case Con{x, xs1} Con{y, ys1}:
      {Con{x, xs1} == Con{y, ys1} : List<&2, A>}
    case _ _:
      Empty

def heads.eq(-A: Data, xs: List<&2, A>, ys: List<&2, A>, h: Heads(A, xs, ys)) -> {xs == ys : List<&2, A>}:
  match xs ys:
    case Con{x, xs1} Con{y, ys1}:
      h
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{y, ys1}:
      Empty.absurd({Nil{} == Con{y, ys1} : List<&2, A>}, h)
    case Con{x, xs1} Nil{}:
      Empty.absurd({Con{x, xs1} == Nil{} : List<&2, A>}, h)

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

def le.of_zero(b: Nat) -> {Nat.is_le(0n, b) == True{} : Bool}:
  match b:
    case 0n:
      {==}
    case 1n+_:
      {==}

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
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, Nat.sub(q, p)), q, le.sub(p, q, h))

def le.mono(a: Nat, +b: Nat, +c: Nat, h: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, b), Nat.add(a, c)) == True{} : Bool}:
  match a:
    case 0n:
      h
    case 1n+p:
      le.mono(p, b, c, h)

# either a < b, or not
def lt.not(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == False{} : Bool}) -> {Nat.is_le(b, a) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n++q:
      ft({Nat.is_le(1n+q, 0n) == True{} : Bool}, h)
    case 1n+p 0n:
      {==}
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

def lt.trans(+a: Nat, +b: Nat, +c: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}, g: {Nat.is_lt(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  lt.le.lt(a, b, c, h, lt.weak(b, c, g))

def le.lt.lt(+a: Nat, +b: Nat, +c: Nat, h: {Nat.is_le(a, b) == True{} : Bool}, g: {Nat.is_lt(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  le.lt(a, c, le.trans(1n+a, 1n+b, c, h, lt.le(b, c, g)))

def le.right(a: Nat, +b: Nat) -> {Nat.is_le(b, Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n: le.refl(b)
    case 1n++p: le.succ(b, Nat.add(p, b), le.right(p, b))

def sub.le(a: Nat, b: Nat) -> {Nat.is_le(Nat.sub(a, b), a) == True{} : Bool}:
  match a b:
    case 0n _: {==}
    case 1n++p 0n: le.refl(p)
    case 1n++p 1n++q: le.succ(Nat.sub(p, q), p, sub.le(p, q))

def lt.next(a: Nat) -> {Nat.is_lt(a, 1n+a) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+p: lt.next(p)

def lt.none(a: Nat) -> {Nat.is_lt(a, 0n) == False{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+_: {==}

def lt.before(a: Nat, b: Nat, h: {Nat.is_lt(a, 1n+b) == True{} : Bool}, ne: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n: ft({False{} == True{} : Bool}, ne)
    case 0n 1n+_: {==}
    case 1n+p 0n: lt.zero({False{} == True{} : Bool}, p, h)
    case 1n+p 1n+q: lt.before(p, q, h, ne)

def lt.add(a: Nat, +b: Nat, +c: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(a, Nat.add(b, c)) == True{} : Bool}:
  lt.le.lt(a, b, Nat.add(b, c), h, le.add(b, c))

def double.le(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(Nat.double(a), Nat.double(b)) == True{} : Bool}:
  match a b:
    case 0n +b: le.of_zero(Nat.double(b))
    case 1n+p 0n: ff({Nat.is_le(Nat.double(1n+p), 0n) == True{} : Bool}, h)
    case 1n+p 1n+q: double.le(p, q, h)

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
      Equal.cong(List<&2, A>, List<&2, A>, l => Con{x, l}, app(A, rest, Nil{}), rest, app.nil(A, rest))

def app.assoc(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, +zs: List<&2, A>) ->
  {app(A, app(A, xs, ys), zs) == app(A, xs, app(A, ys, zs)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(List<&2, A>, List<&2, A>, l => Con{x, l}, app(A, app(A, rest, ys), zs), app(A, rest, app(A, ys, zs)), app.assoc(A, rest, ys, zs))

def len.app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) -> {len(A, app(A, xs, ys)) == Nat.add(len(A, xs), len(A, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, len(A, app(A, rest, ys)), Nat.add(len(A, rest), len(A, ys)), len.app(A, rest, ys))

def rev.app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, +zs: List<&2, A>) ->
  {app(A, rev(A, xs, ys), zs) == rev(A, xs, app(A, ys, zs)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      rev.app(A, rest, Con{x, ys}, zs)

def rev.rev(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, +zs: List<&2, A>) ->
  {rev(A, rev(A, xs, ys), zs) == rev(A, ys, app(A, xs, zs)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      rev.rev(A, rest, Con{x, ys}, zs)

def rev.len(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) -> {len(A, rev(A, xs, ys)) == Nat.add(len(A, xs), len(A, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.trans(Nat, len(A, rev(A, rest, Con{x, ys})), Nat.add(len(A, rest), 1n+len(A, ys)), 1n+Nat.add(len(A, rest), len(A, ys)),
        rev.len(A, rest, Con{x, ys}), add.succ(len(A, rest), len(A, ys)))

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
      Equal.cong(List<&2, A>, List<&2, A>, l => Con{x, l}, List.take(&2, A, app(A, rest, ys), len(A, rest)), rest, take.app(A, rest, ys))

def drop.app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) -> {List.drop(&2, A, app(A, xs, ys), len(A, xs)) == ys : List<&2, A>}:
  match xs:
    case Nil{}:
      drop.zero(A, ys)
    case Con{+x, +rest}:
      drop.app(A, rest, ys)

def len.rep(-A: Data, n: Nat, +x: A) -> {len(A, List.replicate(A, n, x)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, m => 1n+m, len(A, List.replicate(A, p, x)), p, len.rep(A, p, x))

# n items x in the other order are the same
def rep.snoc(-A: Data, n: Nat, +x: A, +ys: List<&2, A>) ->
  {app(A, List.replicate(A, n, x), Con{x, ys}) == Con{x, app(A, List.replicate(A, n, x), ys)} : List<&2, A>}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(List<&2, A>, List<&2, A>, l => Con{x, l}, app(A, List.replicate(A, p, x), Con{x, ys}), Con{x, app(A, List.replicate(A, p, x), ys)}, rep.snoc(A, p, x, ys))

def rep.rev(-A: Data, n: Nat, +x: A, +ys: List<&2, A>) ->
  {rev(A, List.replicate(A, n, x), ys) == app(A, List.replicate(A, n, x), ys) : List<&2, A>}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.trans(List<&2, A>, rev(A, List.replicate(A, p, x), Con{x, ys}), app(A, List.replicate(A, p, x), Con{x, ys}), Con{x, app(A, List.replicate(A, p, x), ys)},
        rep.rev(A, p, x, Con{x, ys}), rep.snoc(A, p, x, ys))
