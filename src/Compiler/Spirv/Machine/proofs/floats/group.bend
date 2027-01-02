import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Shared/proofs/numop.bend as No
import ../../../../../Shared/proofs/half.bend as H
import ../words.bend as W
import ../../../../../Shared/proofs/lin.bend as L
import ../../../../../Shared/proofs/u32.bend as U3

# Sums and differences of words
# =============================
#
# An equation between two sums and differences of words of 32 bits follows by a computation, as in
# linear.bend. Some of the words are the numbers that sums of linear.bend say.

# the number n in 32 bits
def U(n: Nat) -> U32:
  U32{N.from(32n, n)}

def add.of2(fe: U32, km: Nat) -> U32:
  U32.add(U32.add(fe, 65378), U(km))


def u.times2(a: Nat, rem: Nat) -> U32:
  U(Nat.add(No.times2(3n, a), rem))


type G is Data:
  G.v{i: Nat}
  G.n{e: L.E}
  G.k{c: U32}
  G.a{x: G, y: G}
  G.s{x: G, y: G}

def a.n() -> G:
  G.a{G.n{L.V{0n}}, G.k{65387}}


def Nth(i: Nat, xs: List<&2, U32>) -> U32:
  match i xs:
    case _ Nil{}:
      0
    case 0n Con{x, _}:
      x
    case 1n+p Con{_, rest}:
      Nth(p, rest)

def Ev(e: G, +ns: List<&2, Nat>, +us: List<&2, U32>) -> U32:
  match e:
    case G.v{i}:
      Nth(i, us)
    case G.n{x}:
      U(L.Ev(x, ns))
    case G.k{c}:
      c
    case G.a{x, y}:
      U32.add(Ev(x, ns, us), Ev(y, ns, us))
    case G.s{x, y}:
      U32.sub(Ev(x, ns, us), Ev(y, ns, us))

def Mul(n: Nat, +x: U32) -> U32:
  match n:
    case 0n:
      0
    case 1n+p:
      U32.add(x, Mul(p, x))

def Dot(cs: List<&2, Nat>, xs: List<&2, U32>) -> U32:
  match cs xs:
    case Nil{} _:
      0
    case Con{_, _} Nil{}:
      0
    case Con{c, r} Con{+x, s}:
      U32.add(Mul(c, x), Dot(r, s))

type Terms is Data:
  Terms{c: U32, n: L.Terms, u: List<&2, Nat>}

def Terms.add(a: Terms, b: Terms) -> Terms:
  match a b:
    case Terms{c, n, u} Terms{d, m, v}:
      Terms{U32.add(c, d), L.Terms.add(n, m), L.Plus(u, v)}

def Val(t: Terms, +ns: List<&2, Nat>, +us: List<&2, U32>) -> U32:
  match t:
    case Terms{c, n, u}:
      U32.add(c, U32.add(U(L.Val(n, ns)), Dot(u, us)))

def None() -> Terms:
  Terms{0, L.Terms{0n, Nil{}}, Nil{}}

# what is added, and what is taken away
def Both() -> Data:
  K.P2(Terms, Terms)

def Norm.a(a: Both(), b: Both()) -> Both():
  (p, n) = a
  (q, m) = b
  (Terms.add(p, q), Terms.add(n, m))

def Norm.s(a: Both(), b: Both()) -> Both():
  (p, n) = a
  (q, m) = b
  (Terms.add(p, m), Terms.add(n, q))

# a constant of a sum of numbers is a word
def Norm.n(t: L.Terms) -> Terms:
  match t:
    case L.Terms{c, cs}:
      Terms{U(c), L.Terms{0n, cs}, Nil{}}

def Norm(e: G) -> Both():
  match e:
    case G.v{i}:
      (Terms{0, L.Terms{0n, Nil{}}, L.One(i)}, None())
    case G.n{x}:
      (Norm.n(L.Norm(x)), None())
    case G.k{c}:
      (Terms{c, L.Terms{0n, Nil{}}, Nil{}}, None())
    case G.a{x, y}:
      Norm.a(Norm(x), Norm(y))
    case G.s{x, y}:
      Norm.s(Norm(x), Norm(y))

# The laws of sums
# ----------------

def Eq(-a: U32, -b: U32) -> Data:
  {a == b : U32}

def comm(+a: U32, +b: U32) -> Eq(U32.add(a, b), U32.add(b, a)):
  U32.add_comm(a, b)

def zero.l(+a: U32) -> Eq(U32.add(0, a), a):
  %comm(a, 0) : Eq(_, a)
  H.u32.add.zero(a)

def swap(+a: U32, +b: U32, +c: U32) -> Eq(U32.add(b, U32.add(a, c)), U32.add(a, U32.add(b, c))):
  %U3.add.assoc(b, a, c) : Eq(_, U32.add(a, U32.add(b, c)))
  %U3.add.assoc(a, b, c) : Eq(U32.add(U32.add(b, a), c), _)
  %comm(a, b) : Eq(U32.add(_, c), U32.add(U32.add(a, b), c))
  {==}

def four(+a: U32, +b: U32, +c: U32, +d: U32) -> Eq(U32.add(U32.add(a, b), U32.add(c, d)), U32.add(U32.add(a, c), U32.add(b, d))):
  -t1 = U32.add(a, U32.add(b, U32.add(c, d)))
  %Equal.sym(U32, U32.add(U32.add(a, b), U32.add(c, d)), t1, U3.add.assoc(a, b, U32.add(c, d))) : Eq(_, U32.add(U32.add(a, c), U32.add(b, d)))
  %Equal.sym(U32, U32.add(U32.add(a, c), U32.add(b, d)), U32.add(a, U32.add(c, U32.add(b, d))), U3.add.assoc(a, c, U32.add(b, d))) : Eq(t1, _)
  %swap(c, b, d) : {t1 == U32.add(a, _) : U32}
  {==}

def cancel(+a: U32, +b: U32, +c: U32, h: Eq(U32.add(a, c), U32.add(b, c))) -> Eq(a, b):
  %U3.add.sub(a, c) : Eq(_, b)
  %U3.add.sub(b, c) : Eq(U32.sub(U32.add(a, c), c), _)
  %h : {U32.sub(U32.add(a, c), c) == U32.sub(_, c) : U32}
  {==}

def nat(+a: Nat, +b: Nat) -> Eq(U(Nat.add(a, b)), U32.add(U(a), U(b))):
  Equal.sym(U32, U32.add(U(a), U(b)), U(Nat.add(a, b)), W.add.nat(a, b))

def mul.add(a: Nat, +b: Nat, +x: U32) -> Eq(Mul(Nat.add(a, b), x), U32.add(Mul(a, x), Mul(b, x))):
  match a:
    case 0n:
      Equal.sym(U32, U32.add(0, Mul(b, x)), Mul(b, x), zero.l(Mul(b, x)))
    case 1n++p:
      %Equal.sym(U32, Mul(Nat.add(p, b), x), U32.add(Mul(p, x), Mul(b, x)), mul.add(p, b, x)) : Eq(U32.add(x, _), U32.add(U32.add(x, Mul(p, x)), Mul(b, x)))
      Equal.sym(U32, U32.add(U32.add(x, Mul(p, x)), Mul(b, x)), U32.add(x, U32.add(Mul(p, x), Mul(b, x))), U3.add.assoc(x, Mul(p, x), Mul(b, x)))

def dot.plus(cs: List<&2, Nat>, ds: List<&2, Nat>, xs: List<&2, U32>) -> Eq(Dot(L.Plus(cs, ds), xs), U32.add(Dot(cs, xs), Dot(ds, xs))):
  match cs ds xs:
    case Nil{} +ds +xs:
      Equal.sym(U32, U32.add(0, Dot(ds, xs)), Dot(ds, xs), zero.l(Dot(ds, xs)))
    case Con{_, _} _ Nil{}:
      {==}
    case Con{+c, +r} Nil{} Con{+x, +t}:
      Equal.sym(U32, U32.add(Dot(cs, xs), 0), Dot(cs, xs), H.u32.add.zero(Dot(cs, xs)))
    case Con{+c, +r} Con{+d, +s} Con{+x, +t}:
      -t1 = U32.add(U32.add(Mul(c, x), Dot(r, t)), U32.add(Mul(d, x), Dot(s, t)))
      %Equal.sym(U32, Dot(L.Plus(r, s), t), U32.add(Dot(r, t), Dot(s, t)), dot.plus(r, s, t)) : Eq(U32.add(Mul(Nat.add(c, d), x), _), t1)
      %Equal.sym(U32, Mul(Nat.add(c, d), x), U32.add(Mul(c, x), Mul(d, x)), mul.add(c, d, x)) : Eq(U32.add(_, U32.add(Dot(r, t), Dot(s, t))), t1)
      four(Mul(c, x), Mul(d, x), Dot(r, t), Dot(s, t))

def dot.one(i: Nat, xs: List<&2, U32>) -> Eq(Dot(L.One(i), xs), Nth(i, xs)):
  match i xs:
    case _ Nil{}:
      {==}
    case 0n Con{+x, _}:
      %Equal.sym(U32, U32.add(U32.add(x, 0), 0), U32.add(x, 0), H.u32.add.zero(U32.add(x, 0))) : Eq(_, x)
      H.u32.add.zero(x)
    case 1n++p Con{_, +t}:
      %Equal.sym(U32, U32.add(0, Dot(L.One(p), t)), Dot(L.One(p), t), zero.l(Dot(L.One(p), t))) : Eq(_, Nth(p, t))
      dot.one(p, t)

def val.add(a: Terms, b: Terms, +ns: List<&2, Nat>, +us: List<&2, U32>) -> Eq(Val(Terms.add(a, b), ns, us), U32.add(Val(a, ns, us), Val(b, ns, us))):
  match a b:
    case Terms{+c, +n, +u} Terms{+d, +m, +v}:
      +t3 = U(L.Val(m, ns))
      +t2 = U(L.Val(n, ns))
      -t1 = U32.add(U32.add(c, U32.add(t2, Dot(u, us))), U32.add(d, U32.add(t3, Dot(v, us))))
      %Equal.sym(Nat, L.Val(L.Terms.add(n, m), ns), Nat.add(L.Val(n, ns), L.Val(m, ns)), L.val.add(n, m, ns)) :
        Eq(U32.add(U32.add(c, d), U32.add(U(_), Dot(L.Plus(u, v), us))), t1)
      %Equal.sym(U32, U(Nat.add(L.Val(n, ns), L.Val(m, ns))), U32.add(t2, t3), nat(L.Val(n, ns), L.Val(m, ns))) :
        Eq(U32.add(U32.add(c, d), U32.add(_, Dot(L.Plus(u, v), us))), t1)
      %Equal.sym(U32, Dot(L.Plus(u, v), us), U32.add(Dot(u, us), Dot(v, us)), dot.plus(u, v, us)) :
        Eq(U32.add(U32.add(c, d), U32.add(U32.add(t2, t3), _)), t1)
      (%Equal.sym(U32, U32.add(U32.add(t2, t3), U32.add(Dot(u, us), Dot(v, us))), U32.add(U32.add(t2, Dot(u, us)), U32.add(t3, Dot(v, us))), four(t2, t3, Dot(u, us), Dot(v, us))) : Eq(U32.add(U32.add(c, d), _), t1); four(c, d, U32.add(t2, Dot(u, us)), U32.add(t3, Dot(v, us))))

# e and what is taken away are what is added
def Means(p: Both(), -x: U32, +ns: List<&2, Nat>, +us: List<&2, U32>) -> Data:
  (a, b) = p
  Eq(U32.add(x, Val(b, ns, us)), Val(a, ns, us))

def means.none(+x: U32, +y: U32, +ns: List<&2, Nat>, +us: List<&2, U32>, h: Eq(x, y)) -> Eq(U32.add(x, Val(None(), ns, us)), y):
  %Equal.sym(U32, U32.add(x, 0), x, H.u32.add.zero(x)) : Eq(_, y)
  h

def means.a(p: Both(), q: Both(), +x: U32, +y: U32, +ns: List<&2, Nat>, +us: List<&2, U32>, h: Means(p, x, ns, us), g: Means(q, y, ns, us)) -> Means(Norm.a(p, q), U32.add(x, y), ns, us):
  match p q:
    case Tuple{+a, +n} Tuple{+b, +m}:
      -t1 = U32.add(U32.add(x, y), U32.add(Val(n, ns, us), Val(m, ns, us)))
      %Equal.sym(U32, Val(Terms.add(n, m), ns, us), U32.add(Val(n, ns, us), Val(m, ns, us)), val.add(n, m, ns, us)) : Eq(U32.add(U32.add(x, y), _), Val(Terms.add(a, b), ns, us))
      %Equal.sym(U32, Val(Terms.add(a, b), ns, us), U32.add(Val(a, ns, us), Val(b, ns, us)), val.add(a, b, ns, us)) : Eq(t1, _)
      %h : Eq(t1, U32.add(_, Val(b, ns, us)))
      %g : Eq(t1, U32.add(U32.add(x, Val(n, ns, us)), _))
      four(x, y, Val(n, ns, us), Val(m, ns, us))

def less(+x: U32, +y: U32, +n: U32, +m: U32, +a: U32, +b: U32, h: Eq(U32.add(x, n), a), g: Eq(U32.add(y, m), b)) -> Eq(U32.add(U32.sub(x, y), U32.add(n, b)), U32.add(a, m)):
  -t1 = U32.add(U32.add(x, n), m)
  %g : Eq(U32.add(U32.sub(x, y), U32.add(n, _)), U32.add(a, m))
  %h : Eq(U32.add(U32.sub(x, y), U32.add(n, U32.add(y, m))), U32.add(_, m))
  %swap(n, y, m) : Eq(U32.add(U32.sub(x, y), _), t1)
  %U3.add.assoc(U32.sub(x, y), y, U32.add(n, m)) : Eq(_, t1)
  %Equal.sym(U32, U32.add(U32.sub(x, y), y), x, {\{U32: v => \{U32: w => (%N.sub.add(32n, v, w, True{}) : {U32{Word.adc(32n, Word.adc(32n, v, w, True{}, True{}), w, False{}, False{})} == U32{_} : U32}; {==}); \{}}; \{}} : @a2: U32 -> @b2: U32 -> Eq(U32.add(U32.sub(a2, b2), b2), a2)}(x, y)) : Eq(U32.add(_, U32.add(n, m)), t1)
  Equal.sym(U32, t1, U32.add(x, U32.add(n, m)), U3.add.assoc(x, n, m))

def means.s(p: Both(), q: Both(), +x: U32, +y: U32, +ns: List<&2, Nat>, +us: List<&2, U32>, h: Means(p, x, ns, us), g: Means(q, y, ns, us)) -> Means(Norm.s(p, q), U32.sub(x, y), ns, us):
  match p q:
    case Tuple{+a, +n} Tuple{+b, +m}:
      %Equal.sym(U32, Val(Terms.add(n, b), ns, us), U32.add(Val(n, ns, us), Val(b, ns, us)), val.add(n, b, ns, us)) : Eq(U32.add(U32.sub(x, y), _), Val(Terms.add(a, m), ns, us))
      %Equal.sym(U32, Val(Terms.add(a, m), ns, us), U32.add(Val(a, ns, us), Val(m, ns, us)), val.add(a, m, ns, us)) : Eq(U32.add(U32.sub(x, y), U32.add(Val(n, ns, us), Val(b, ns, us))), _)
      less(x, y, Val(n, ns, us), Val(m, ns, us), Val(a, ns, us), Val(b, ns, us), h, g)

def means(e: G, +ns: List<&2, Nat>, +us: List<&2, U32>) -> Means(Norm(e), Ev(e, ns, us), ns, us):
  match e:
    case G.v{+i}:
      +t3 = Val(Terms{0, L.Terms{0n, Nil{}}, L.One(i)}, ns, us)
      +t1 = Dot(L.One(i), us)
      means.none(Nth(i, us), t3, ns, us,
        (%Equal.sym(U32, U32.add(0, U32.add(0, t1)), U32.add(0, t1), zero.l(U32.add(0, t1))) : Eq(Nth(i, us), _);
         %Equal.sym(U32, U32.add(0, t1), t1, zero.l(t1)) : Eq(Nth(i, us), _);
         Equal.sym(U32, t1, Nth(i, us), dot.one(i, us)) : Eq(Nth(i, us), t3)))
    case G.n{+x}:
      means.none(U(L.Ev(x, ns)), Val(Norm.n(L.Norm(x)), ns, us), ns, us,
        (%{\{L.Terms: +c2 => +cs => (%Equal.sym(U32, U32.add(U(L.Dot(cs, ns)), 0), U(L.Dot(cs, ns)), H.u32.add.zero(U(L.Dot(cs, ns)))) : Eq(U(Nat.add(c2, L.Dot(cs, ns))), U32.add(U(c2), _)); nat(c2, L.Dot(cs, ns))); \{}} : @t2: L.Terms -> Eq(U(L.Val(t2, ns)), Val(Norm.n(t2), ns, us))}(L.Norm(x)) : Eq(U(L.Ev(x, ns)), _);
         %Equal.sym(Nat, L.Val(L.Norm(x), ns), L.Ev(x, ns), L.ev(x, ns)) : Eq(U(L.Ev(x, ns)), U(_));
         {==} : Eq(U(L.Ev(x, ns)), Val(Norm.n(L.Norm(x)), ns, us))))
    case G.k{+c}:
      means.none(c, U32.add(c, 0), ns, us, Equal.sym(U32, U32.add(c, 0), c, H.u32.add.zero(c)))
    case G.a{+x, +y}:
      means.a(Norm(x), Norm(y), Ev(x, ns, us), Ev(y, ns, us), ns, us, means(x, ns, us), means(y, ns, us))
    case G.s{+x, +y}:
      means.s(Norm(x), Norm(y), Ev(x, ns, us), Ev(y, ns, us), ns, us, means(x, ns, us), means(y, ns, us))

# The same terms
# --------------

def Same(cs: List<&2, Nat>, ds: List<&2, Nat>) -> Bool:
  match cs ds:
    case Nil{} Nil{}:
      True{}
    case Nil{} Con{0n, s}:
      Same(cs, s)
    case Nil{} Con{1n+_, _}:
      False{}
    case Con{0n, r} Nil{}:
      Same(r, ds)
    case Con{1n+_, _} Nil{}:
      False{}
    case Con{c, r} Con{d, s}:
      Bool.and(Nat.is_eq(c, d), Same(r, s))

def Terms.same(a: Terms, b: Terms) -> Bool:
  match a b:
    case Terms{c, n, u} Terms{d, +m, +v}:
      Bool.and(U32.is_eq(c, d), Bool.and(L.Terms.less(n, m), Same(u, v)))

def same(cs: List<&2, Nat>, ds: List<&2, Nat>, xs: List<&2, U32>, h: K.Yes(Same(cs, ds))) -> Eq(Dot(cs, xs), Dot(ds, xs)):
  match cs ds xs:
    case Nil{} Nil{} _:
      {==}
    case Nil{} Con{0n, _} Nil{}:
      {==}
    case Nil{} Con{0n, +s} Con{_, +t}:
      %Equal.sym(U32, U32.add(0, Dot(s, t)), Dot(s, t), zero.l(Dot(s, t))) : Eq(0, _)
      same(cs, s, t, h)
    case Nil{} Con{1n+_, _} _:
      K.ff(Eq(0, Dot(ds, xs)), h)
    case Con{0n, _} Nil{} Nil{}:
      {==}
    case Con{0n, +r} Nil{} Con{_, +t}:
      %Equal.sym(U32, U32.add(0, Dot(r, t)), Dot(r, t), zero.l(Dot(r, t))) : Eq(_, 0)
      same(r, ds, t, h)
    case Con{1n+_, _} Nil{} _:
      K.ff(Eq(Dot(cs, xs), 0), h)
    case Con{_, _} Con{_, _} Nil{}:
      {==}
    case Con{+c, +r} Con{+d, +s} Con{+x, +t}:
      +g = {h : K.Yes(Bool.and(Nat.is_eq(c, d), Same(r, s)))}
      %K.eq.nat(c, d, K.and.l(Nat.is_eq(c, d), Same(r, s), g)) : Eq(U32.add(Mul(c, x), Dot(r, t)), U32.add(Mul(_, x), Dot(s, t)))
      %same(r, s, t, K.and.r(Nat.is_eq(c, d), Same(r, s), g)) : Eq(U32.add(Mul(c, x), Dot(r, t)), U32.add(Mul(c, x), _))
      {==}

def Sound.of(p: Both(), q: Both()) -> Bool:
  match p q:
    case Tuple{a, n} Tuple{b, m}:
      +x = {Terms.add(a, m) : Terms}
      +y = {Terms.add(b, n) : Terms}
      Bool.and(Terms.same(x, y), Terms.same(y, x))

def Sound(+a: G, +b: G) -> Bool:
  Sound.of(Norm(a), Norm(b))

def eq.of(p: Both(), q: Both(), +x: U32, +y: U32, +ns: List<&2, Nat>, +us: List<&2, U32>, h: Means(p, x, ns, us), g: Means(q, y, ns, us), c: K.Yes(Sound.of(p, q))) -> Eq(x, y):
  match p q:
    case Tuple{+a, +n} Tuple{+b, +m}:
      +t6 = Terms.add(b, n)
      +t4 = Terms.add(a, m)
      +t2 = Val(n, ns, us)
      +t1 = Val(m, ns, us)
      -t8 = U32.add(Val(a, ns, us), t1)
      -t7 = U32.add(y, U32.add(t2, t1))
      +c0 = {c : K.Yes(Bool.and(Terms.same(t4, t6), Terms.same(t6, t4)))}
      cancel(x, y, U32.add(t2, t1),
        (%U3.add.assoc(x, t2, t1) : Eq(_, t7);
         %Equal.sym(U32, U32.add(x, t2), Val(a, ns, us), h) : Eq(U32.add(_, t1), t7);
         %comm(t1, t2) : Eq(t8, U32.add(y, _));
         %U3.add.assoc(y, t1, t2) : Eq(t8, _);
         %Equal.sym(U32, U32.add(y, t1), Val(b, ns, us), g) : Eq(t8, U32.add(_, t2));
         %val.add(a, m, ns, us) : Eq(_, U32.add(Val(b, ns, us), t2));
         %val.add(b, n, ns, us) : Eq(Val(t4, ns, us), _);
         {\{Terms: +c2 => +n2 => +u => (-t3 = U32.add(c2, U32.add(U(L.Val(n2, ns)), Dot(u, us))); \{Terms: +d => +m2 => +v => h2 => g2 => (-t9 = Bool.and(L.Terms.less(m2, n2), Same(v, u)); (-t5 = Bool.and(L.Terms.less(n2, m2), Same(u, v)); (+h0 = {h2 : K.Yes(Bool.and(U32.is_eq(c2, d), t5))}; +g0 = {g2 : K.Yes(Bool.and(U32.is_eq(d, c2), t9))}; +h1 = K.and.r(U32.is_eq(c2, d), t5, h0); +g1 = K.and.r(U32.is_eq(d, c2), t9, g0); %No.eq.of(c2, d, K.and.l(U32.is_eq(c2, d), t5, h0)) : Eq(t3, U32.add(_, U32.add(U(L.Val(m2, ns)), Dot(v, us)))); %L.le.eq(L.Val(n2, ns), L.Val(m2, ns), L.terms.less(n2, m2, ns, K.and.l(L.Terms.less(n2, m2), Same(u, v), h1)), L.terms.less(m2, n2, ns, K.and.l(L.Terms.less(m2, n2), Same(v, u), g1))) : Eq(t3, U32.add(c2, U32.add(U(_), Dot(v, us)))); %same(u, v, us, K.and.r(L.Terms.less(n2, m2), Same(u, v), h1)) : Eq(t3, U32.add(c2, U32.add(U(L.Val(n2, ns)), _))); {==}))); \{}}); \{}} : @a2: Terms -> @b2: Terms -> @h2: K.Yes(Terms.same(a2, b2)) -> @g2: K.Yes(Terms.same(b2, a2)) -> Eq(Val(a2, ns, us), Val(b2, ns, us))}(t4, t6, K.and.l(Terms.same(t4, t6), Terms.same(t6, t4), c0), K.and.r(Terms.same(t4, t6), Terms.same(t6, t4), c0))
         : Eq(U32.add(x, U32.add(t2, t1)), t7)))

def eq(+ns: List<&2, Nat>, +us: List<&2, U32>, +a: G, +b: G, c: K.Yes(Sound(a, b))) -> Eq(Ev(a, ns, us), Ev(b, ns, us)):
  eq.of(Norm(a), Norm(b), Ev(a, ns, us), Ev(b, ns, us), ns, us, means(a, ns, us), means(b, ns, us), c)
