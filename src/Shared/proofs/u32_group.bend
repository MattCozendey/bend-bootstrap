import Base
import ./kit.bend as K
import ./num.bend as N
import ./numop.bend as No
import ./half.bend as H
import ./divide.bend as Dv
import ./lin.bend as Li
import ./nums.bend as Nu

# Sums and differences of words
# =============================
#
# An equation between two sums and differences of words of 32 bits follows by a computation, as in
# linear.bend. Some of the words are the numbers that sums of linear.bend say.

# the number n in 32 bits
def U(n: Nat) -> U32:
  U32{N.from(Nu.n32(), n)}

type G is Data:
  G.v{i: Nat}
  G.n{e: Li.E}
  G.k{c: U32}
  G.a{x: G, y: G}
  G.s{x: G, y: G}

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
      U(Li.Ev(x, ns))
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
  Terms{c: U32, n: Li.Terms, u: List<&2, Nat>}

def Terms.add(a: Terms, b: Terms) -> Terms:
  match a b:
    case Terms{c, n, u} Terms{d, m, v}:
      Terms{U32.add(c, d), Li.Terms.add(n, m), Li.vadd(u, v)}

def Val(t: Terms, +ns: List<&2, Nat>, +us: List<&2, U32>) -> U32:
  match t:
    case Terms{c, n, u}:
      U32.add(c, U32.add(U(Li.Val(n, ns)), Dot(u, us)))

def None() -> Terms:
  Terms{0, Li.Terms{0n, Nil{}}, Nil{}}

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
def Norm.n(t: Li.Terms) -> Terms:
  match t:
    case Li.Terms{c, cs}:
      Terms{U(c), Li.Terms{0n, cs}, Nil{}}

def Norm(e: G) -> Both():
  match e:
    case G.v{i}:
      (Terms{0, Li.Terms{0n, Nil{}}, Li.unit(i)}, None())
    case G.n{x}:
      (Norm.n(Li.Norm(x)), None())
    case G.k{c}:
      (Terms{c, Li.Terms{0n, Nil{}}, Nil{}}, None())
    case G.a{x, y}:
      Norm.a(Norm(x), Norm(y))
    case G.s{x, y}:
      Norm.s(Norm(x), Norm(y))

# The laws of sums
# ----------------

def Eq(-a: U32, -b: U32) -> Data:
  {a == b : U32}

def zero(a: U32) -> Eq(U32.add(a, 0), a):
  H.u32.add.zero(a)

def comm(+a: U32, +b: U32) -> Eq(U32.add(a, b), U32.add(b, a)):
  U32.add_comm(a, b)

def zero.l(+a: U32) -> Eq(U32.add(0, a), a):
  %comm(a, 0) : Eq(_, a)
  zero(a)

def add.nat(+a: Nat, +b: Nat) -> {U32.add(U32{N.from(Nu.n32(), a)}, U32{N.from(Nu.n32(), b)}) == U32{N.from(Nu.n32(), Nat.add(a, b))} : U32}:
  Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.add(Nu.n32(), N.from(Nu.n32(), a), N.from(Nu.n32(), b)), N.from(Nu.n32(), Nat.add(a, b)), N.add(a, b, Nu.n32()))

def assoc.nat(+a: Nat, +b: Nat, +c: Nat) -> {U32.add(U32.add(U32{N.from(Nu.n32(), a)}, U32{N.from(Nu.n32(), b)}), U32{N.from(Nu.n32(), c)}) == U32.add(U32{N.from(Nu.n32(), a)}, U32.add(U32{N.from(Nu.n32(), b)}, U32{N.from(Nu.n32(), c)})) : U32}:
  %Equal.sym(U32, U32.add(U32{N.from(Nu.n32(), a)}, U32{N.from(Nu.n32(), b)}), U32{N.from(Nu.n32(), Nat.add(a, b))}, add.nat(a, b)) : {U32.add(_, U32{N.from(Nu.n32(), c)}) == U32.add(U32{N.from(Nu.n32(), a)}, U32.add(U32{N.from(Nu.n32(), b)}, U32{N.from(Nu.n32(), c)})) : U32}
  %Equal.sym(U32, U32.add(U32{N.from(Nu.n32(), b)}, U32{N.from(Nu.n32(), c)}), U32{N.from(Nu.n32(), Nat.add(b, c))}, add.nat(b, c)) : {U32.add(U32{N.from(Nu.n32(), Nat.add(a, b))}, U32{N.from(Nu.n32(), c)}) == U32.add(U32{N.from(Nu.n32(), a)}, _) : U32}
  %Equal.sym(U32, U32.add(U32{N.from(Nu.n32(), Nat.add(a, b))}, U32{N.from(Nu.n32(), c)}), U32{N.from(Nu.n32(), Nat.add(Nat.add(a, b), c))}, add.nat(Nat.add(a, b), c)) : {_ == U32.add(U32{N.from(Nu.n32(), a)}, U32{N.from(Nu.n32(), Nat.add(b, c))}) : U32}
  %Equal.sym(U32, U32.add(U32{N.from(Nu.n32(), a)}, U32{N.from(Nu.n32(), Nat.add(b, c))}), U32{N.from(Nu.n32(), Nat.add(a, Nat.add(b, c)))}, add.nat(a, Nat.add(b, c))) : {U32{N.from(Nu.n32(), Nat.add(Nat.add(a, b), c))} == _ : U32}
  Equal.cong(Nat, U32, n => U32{N.from(Nu.n32(), n)}, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), K.add.assoc(a, b, c))

def assoc(+x: U32, +y: U32, +z: U32) -> {U32.add(U32.add(x, y), z) == U32.add(x, U32.add(y, z)) : U32}:
  %Equal.sym(U32, x, U32{N.from(Nu.n32(), U32.to_nat(x))}, Dv.U32.nat(x)) : {U32.add(U32.add(_, y), z) == U32.add(_, U32.add(y, z)) : U32}
  %Equal.sym(U32, y, U32{N.from(Nu.n32(), U32.to_nat(y))}, Dv.U32.nat(y)) : {U32.add(U32.add(U32{N.from(Nu.n32(), U32.to_nat(x))}, _), z) == U32.add(U32{N.from(Nu.n32(), U32.to_nat(x))}, U32.add(_, z)) : U32}
  %Equal.sym(U32, z, U32{N.from(Nu.n32(), U32.to_nat(z))}, Dv.U32.nat(z)) : {U32.add(U32.add(U32{N.from(Nu.n32(), U32.to_nat(x))}, U32{N.from(Nu.n32(), U32.to_nat(y))}), _) == U32.add(U32{N.from(Nu.n32(), U32.to_nat(x))}, U32.add(U32{N.from(Nu.n32(), U32.to_nat(y))}, _)) : U32}
  assoc.nat(U32.to_nat(x), U32.to_nat(y), U32.to_nat(z))

def swap(+a: U32, +b: U32, +c: U32) -> Eq(U32.add(b, U32.add(a, c)), U32.add(a, U32.add(b, c))):
  %assoc(b, a, c) : Eq(_, U32.add(a, U32.add(b, c)))
  %assoc(a, b, c) : Eq(U32.add(U32.add(b, a), c), _)
  %comm(a, b) : Eq(U32.add(_, c), U32.add(U32.add(a, b), c))
  {==}

def four(+a: U32, +b: U32, +c: U32, +d: U32) -> Eq(U32.add(U32.add(a, b), U32.add(c, d)), U32.add(U32.add(a, c), U32.add(b, d))):
  %Equal.sym(U32, U32.add(U32.add(a, b), U32.add(c, d)), U32.add(a, U32.add(b, U32.add(c, d))), assoc(a, b, U32.add(c, d))) : Eq(_, U32.add(U32.add(a, c), U32.add(b, d)))
  %Equal.sym(U32, U32.add(U32.add(a, c), U32.add(b, d)), U32.add(a, U32.add(c, U32.add(b, d))), assoc(a, c, U32.add(b, d))) : Eq(U32.add(a, U32.add(b, U32.add(c, d))), _)
  Equal.cong(U32, U32, n => U32.add(a, n), U32.add(b, U32.add(c, d)), U32.add(c, U32.add(b, d)), swap(c, b, d))

# a - b and b again
def back(a: U32, b: U32) -> Eq(U32.add(U32.sub(a, b), b), a):
  match a b:
    case U32{v} U32{w}:
      Equal.cong(Word(Nu.n32()), U32, x => U32{x}, Word.adc(Nu.n32(), Word.adc(Nu.n32(), v, w, True{}, True{}), w, False{}, False{}), v, N.sub.add(Nu.n32(), v, w, True{}))

def forth(a: U32, b: U32) -> Eq(U32.sub(U32.add(a, b), b), a):
  match a b:
    case U32{v} U32{w}:
      Equal.cong(Word(Nu.n32()), U32, x => U32{x}, Word.adc(Nu.n32(), Word.adc(Nu.n32(), v, w, False{}, False{}), w, True{}, True{}), v, N.add.sub(Nu.n32(), v, w, False{}))

def cancel(+a: U32, +b: U32, +c: U32, h: Eq(U32.add(a, c), U32.add(b, c))) -> Eq(a, b):
  %forth(a, c) : Eq(_, b)
  %forth(b, c) : Eq(U32.sub(U32.add(a, c), c), _)
  Equal.cong(U32, U32, x => U32.sub(x, c), U32.add(a, c), U32.add(b, c), h)

def nat(+a: Nat, +b: Nat) -> Eq(U(Nat.add(a, b)), U32.add(U(a), U(b))):
  Equal.sym(U32, U32.add(U(a), U(b)), U(Nat.add(a, b)), add.nat(a, b))

def mul.add(a: Nat, +b: Nat, +x: U32) -> Eq(Mul(Nat.add(a, b), x), U32.add(Mul(a, x), Mul(b, x))):
  match a:
    case 0n:
      Equal.sym(U32, U32.add(0, Mul(b, x)), Mul(b, x), zero.l(Mul(b, x)))
    case 1n++p:
      %Equal.sym(U32, Mul(Nat.add(p, b), x), U32.add(Mul(p, x), Mul(b, x)), mul.add(p, b, x)) : Eq(U32.add(x, _), U32.add(U32.add(x, Mul(p, x)), Mul(b, x)))
      Equal.sym(U32, U32.add(U32.add(x, Mul(p, x)), Mul(b, x)), U32.add(x, U32.add(Mul(p, x), Mul(b, x))), assoc(x, Mul(p, x), Mul(b, x)))

def dot.plus(cs: List<&2, Nat>, ds: List<&2, Nat>, xs: List<&2, U32>) -> Eq(Dot(Li.vadd(cs, ds), xs), U32.add(Dot(cs, xs), Dot(ds, xs))):
  match cs ds xs:
    case Nil{} +ds +xs:
      Equal.sym(U32, U32.add(0, Dot(ds, xs)), Dot(ds, xs), zero.l(Dot(ds, xs)))
    case Con{+c, +r} Nil{} Nil{}:
      {==}
    case Con{+c, +r} Nil{} Con{+x, +t}:
      Equal.sym(U32, U32.add(Dot(Con{c, r}, Con{x, t}), 0), Dot(Con{c, r}, Con{x, t}), zero(Dot(Con{c, r}, Con{x, t})))
    case Con{+c, +r} Con{+d, +s} Nil{}:
      {==}
    case Con{+c, +r} Con{+d, +s} Con{+x, +t}:
      %Equal.sym(U32, Dot(Li.vadd(r, s), t), U32.add(Dot(r, t), Dot(s, t)), dot.plus(r, s, t)) : Eq(U32.add(Mul(Nat.add(c, d), x), _), U32.add(U32.add(Mul(c, x), Dot(r, t)), U32.add(Mul(d, x), Dot(s, t))))
      %Equal.sym(U32, Mul(Nat.add(c, d), x), U32.add(Mul(c, x), Mul(d, x)), mul.add(c, d, x)) : Eq(U32.add(_, U32.add(Dot(r, t), Dot(s, t))), U32.add(U32.add(Mul(c, x), Dot(r, t)), U32.add(Mul(d, x), Dot(s, t))))
      four(Mul(c, x), Mul(d, x), Dot(r, t), Dot(s, t))

def dot.one(i: Nat, xs: List<&2, U32>) -> Eq(Dot(Li.unit(i), xs), Nth(i, xs)):
  match i xs:
    case 0n Nil{}:
      {==}
    case 0n Con{+x, +t}:
      %Equal.sym(U32, U32.add(U32.add(x, 0), 0), U32.add(x, 0), zero(U32.add(x, 0))) : Eq(_, x)
      zero(x)
    case 1n+p Nil{}:
      {==}
    case 1n++p Con{+x, +t}:
      %Equal.sym(U32, U32.add(0, Dot(Li.unit(p), t)), Dot(Li.unit(p), t), zero.l(Dot(Li.unit(p), t))) : Eq(_, Nth(p, t))
      dot.one(p, t)

def six(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +f: U32) -> Eq(U32.add(U32.add(a, b), U32.add(U32.add(c, d), U32.add(e, f))), U32.add(U32.add(a, U32.add(c, e)), U32.add(b, U32.add(d, f)))):
  %Equal.sym(U32, U32.add(U32.add(c, d), U32.add(e, f)), U32.add(U32.add(c, e), U32.add(d, f)), four(c, d, e, f)) : Eq(U32.add(U32.add(a, b), _), U32.add(U32.add(a, U32.add(c, e)), U32.add(b, U32.add(d, f))))
  four(a, b, U32.add(c, e), U32.add(d, f))

def val.add(a: Terms, b: Terms, +ns: List<&2, Nat>, +us: List<&2, U32>) -> Eq(Val(Terms.add(a, b), ns, us), U32.add(Val(a, ns, us), Val(b, ns, us))):
  match a b:
    case Terms{+c, +n, +u} Terms{+d, +m, +v}:
      %Equal.sym(Nat, Li.Val(Li.Terms.add(n, m), ns), Nat.add(Li.Val(n, ns), Li.Val(m, ns)), Li.val.add(n, m, ns)) :
        Eq(U32.add(U32.add(c, d), U32.add(U(_), Dot(Li.vadd(u, v), us))), U32.add(U32.add(c, U32.add(U(Li.Val(n, ns)), Dot(u, us))), U32.add(d, U32.add(U(Li.Val(m, ns)), Dot(v, us)))))
      %Equal.sym(U32, U(Nat.add(Li.Val(n, ns), Li.Val(m, ns))), U32.add(U(Li.Val(n, ns)), U(Li.Val(m, ns))), nat(Li.Val(n, ns), Li.Val(m, ns))) :
        Eq(U32.add(U32.add(c, d), U32.add(_, Dot(Li.vadd(u, v), us))), U32.add(U32.add(c, U32.add(U(Li.Val(n, ns)), Dot(u, us))), U32.add(d, U32.add(U(Li.Val(m, ns)), Dot(v, us)))))
      %Equal.sym(U32, Dot(Li.vadd(u, v), us), U32.add(Dot(u, us), Dot(v, us)), dot.plus(u, v, us)) :
        Eq(U32.add(U32.add(c, d), U32.add(U32.add(U(Li.Val(n, ns)), U(Li.Val(m, ns))), _)), U32.add(U32.add(c, U32.add(U(Li.Val(n, ns)), Dot(u, us))), U32.add(d, U32.add(U(Li.Val(m, ns)), Dot(v, us)))))
      six(c, d, U(Li.Val(n, ns)), U(Li.Val(m, ns)), Dot(u, us), Dot(v, us))

# e and what is taken away are what is added
def Means(p: Both(), -x: U32, +ns: List<&2, Nat>, +us: List<&2, U32>) -> Data:
  (a, b) = p
  Eq(U32.add(x, Val(b, ns, us)), Val(a, ns, us))

def means.none(+x: U32, +y: U32, +ns: List<&2, Nat>, +us: List<&2, U32>, h: Eq(x, y)) -> Eq(U32.add(x, Val(None(), ns, us)), y):
  %Equal.sym(U32, U32.add(x, 0), x, zero(x)) : Eq(_, y)
  h

def means.a(p: Both(), q: Both(), +x: U32, +y: U32, +ns: List<&2, Nat>, +us: List<&2, U32>, h: Means(p, x, ns, us), g: Means(q, y, ns, us)) -> Means(Norm.a(p, q), U32.add(x, y), ns, us):
  match p q:
    case Tuple{+a, +n} Tuple{+b, +m}:
      %Equal.sym(U32, Val(Terms.add(n, m), ns, us), U32.add(Val(n, ns, us), Val(m, ns, us)), val.add(n, m, ns, us)) : Eq(U32.add(U32.add(x, y), _), Val(Terms.add(a, b), ns, us))
      %Equal.sym(U32, Val(Terms.add(a, b), ns, us), U32.add(Val(a, ns, us), Val(b, ns, us)), val.add(a, b, ns, us)) : Eq(U32.add(U32.add(x, y), U32.add(Val(n, ns, us), Val(m, ns, us))), _)
      %h : Eq(U32.add(U32.add(x, y), U32.add(Val(n, ns, us), Val(m, ns, us))), U32.add(_, Val(b, ns, us)))
      %g : Eq(U32.add(U32.add(x, y), U32.add(Val(n, ns, us), Val(m, ns, us))), U32.add(U32.add(x, Val(n, ns, us)), _))
      four(x, y, Val(n, ns, us), Val(m, ns, us))

def less(+x: U32, +y: U32, +n: U32, +m: U32, +a: U32, +b: U32, h: Eq(U32.add(x, n), a), g: Eq(U32.add(y, m), b)) -> Eq(U32.add(U32.sub(x, y), U32.add(n, b)), U32.add(a, m)):
  %g : Eq(U32.add(U32.sub(x, y), U32.add(n, _)), U32.add(a, m))
  %h : Eq(U32.add(U32.sub(x, y), U32.add(n, U32.add(y, m))), U32.add(_, m))
  %swap(n, y, m) : Eq(U32.add(U32.sub(x, y), _), U32.add(U32.add(x, n), m))
  %assoc(U32.sub(x, y), y, U32.add(n, m)) : Eq(_, U32.add(U32.add(x, n), m))
  %Equal.sym(U32, U32.add(U32.sub(x, y), y), x, back(x, y)) : Eq(U32.add(_, U32.add(n, m)), U32.add(U32.add(x, n), m))
  Equal.sym(U32, U32.add(U32.add(x, n), m), U32.add(x, U32.add(n, m)), assoc(x, n, m))

def means.s(p: Both(), q: Both(), +x: U32, +y: U32, +ns: List<&2, Nat>, +us: List<&2, U32>, h: Means(p, x, ns, us), g: Means(q, y, ns, us)) -> Means(Norm.s(p, q), U32.sub(x, y), ns, us):
  match p q:
    case Tuple{+a, +n} Tuple{+b, +m}:
      %Equal.sym(U32, Val(Terms.add(n, b), ns, us), U32.add(Val(n, ns, us), Val(b, ns, us)), val.add(n, b, ns, us)) : Eq(U32.add(U32.sub(x, y), _), Val(Terms.add(a, m), ns, us))
      %Equal.sym(U32, Val(Terms.add(a, m), ns, us), U32.add(Val(a, ns, us), Val(m, ns, us)), val.add(a, m, ns, us)) : Eq(U32.add(U32.sub(x, y), U32.add(Val(n, ns, us), Val(b, ns, us))), _)
      less(x, y, Val(n, ns, us), Val(m, ns, us), Val(a, ns, us), Val(b, ns, us), h, g)

def norm.n(t: Li.Terms, +ns: List<&2, Nat>, +us: List<&2, U32>) -> Eq(U(Li.Val(t, ns)), Val(Norm.n(t), ns, us)):
  match t:
    case Li.Terms{+c, +cs}:
      %Equal.sym(U32, U32.add(U(Li.dot(cs, ns)), 0), U(Li.dot(cs, ns)), zero(U(Li.dot(cs, ns)))) : Eq(U(Nat.add(c, Li.dot(cs, ns))), U32.add(U(c), _))
      nat(c, Li.dot(cs, ns))

def means(e: G, +ns: List<&2, Nat>, +us: List<&2, U32>) -> Means(Norm(e), Ev(e, ns, us), ns, us):
  match e:
    case G.v{+i}:
      means.none(Nth(i, us), Val(Terms{0, Li.Terms{0n, Nil{}}, Li.unit(i)}, ns, us), ns, us,
        (%Equal.sym(U32, U32.add(0, U32.add(0, Dot(Li.unit(i), us))), U32.add(0, Dot(Li.unit(i), us)), zero.l(U32.add(0, Dot(Li.unit(i), us)))) : Eq(Nth(i, us), _);
         %Equal.sym(U32, U32.add(0, Dot(Li.unit(i), us)), Dot(Li.unit(i), us), zero.l(Dot(Li.unit(i), us))) : Eq(Nth(i, us), _);
         Equal.sym(U32, Dot(Li.unit(i), us), Nth(i, us), dot.one(i, us)) : Eq(Nth(i, us), Val(Terms{0, Li.Terms{0n, Nil{}}, Li.unit(i)}, ns, us))))
    case G.n{+x}:
      means.none(U(Li.Ev(x, ns)), Val(Norm.n(Li.Norm(x)), ns, us), ns, us,
        (%norm.n(Li.Norm(x), ns, us) : Eq(U(Li.Ev(x, ns)), _);
         %Equal.sym(Nat, Li.Val(Li.Norm(x), ns), Li.Ev(x, ns), Li.ev.e(x, ns)) : Eq(U(Li.Ev(x, ns)), U(_));
         {==} : Eq(U(Li.Ev(x, ns)), Val(Norm.n(Li.Norm(x)), ns, us))))
    case G.k{+c}:
      means.none(c, U32.add(c, 0), ns, us, Equal.sym(U32, U32.add(c, 0), c, zero(c)))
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
      Same(Nil{}, s)
    case Nil{} Con{1n+_, _}:
      False{}
    case Con{0n, r} Nil{}:
      Same(r, Nil{})
    case Con{1n+_, _} Nil{}:
      False{}
    case Con{c, r} Con{d, s}:
      Bool.and(Nat.is_eq(c, d), Same(r, s))

def Terms.same(a: Terms, b: Terms) -> Bool:
  match a b:
    case Terms{c, n, u} Terms{d, +m, +v}:
      Bool.and(U32.is_eq(c, d), Bool.and(Li.Terms.less(n, m), Same(u, v)))

def same(cs: List<&2, Nat>, ds: List<&2, Nat>, xs: List<&2, U32>, h: {Same(cs, ds) == True{} : Bool}) -> Eq(Dot(cs, xs), Dot(ds, xs)):
  match cs ds xs:
    case Nil{} Nil{} _:
      {==}
    case Nil{} Con{0n, _} Nil{}:
      {==}
    case Nil{} Con{0n, +s} Con{_, +t}:
      %Equal.sym(U32, U32.add(0, Dot(s, t)), Dot(s, t), zero.l(Dot(s, t))) : Eq(0, _)
      same(Nil{}, s, t, h)
    case Nil{} Con{1n+_, _} _:
      K.ff(Eq(0, Dot(ds, xs)), h)
    case Con{0n, _} Nil{} Nil{}:
      {==}
    case Con{0n, +r} Nil{} Con{_, +t}:
      %Equal.sym(U32, U32.add(0, Dot(r, t)), Dot(r, t), zero.l(Dot(r, t))) : Eq(_, 0)
      same(r, Nil{}, t, h)
    case Con{1n+_, _} Nil{} _:
      K.ff(Eq(Dot(cs, xs), 0), h)
    case Con{_, _} Con{_, _} Nil{}:
      {==}
    case Con{+c, +r} Con{+d, +s} Con{+x, +t}:
      +g = {h : {Bool.and(Nat.is_eq(c, d), Same(r, s)) == True{} : Bool}}
      %K.eq.nat(c, d, K.and.l(Nat.is_eq(c, d), Same(r, s), g)) : Eq(U32.add(Mul(c, x), Dot(r, t)), U32.add(Mul(_, x), Dot(s, t)))
      %same(r, s, t, K.and.r(Nat.is_eq(c, d), Same(r, s), g)) : Eq(U32.add(Mul(c, x), Dot(r, t)), U32.add(Mul(c, x), _))
      {==}

def terms.same(a: Terms, b: Terms, +ns: List<&2, Nat>, +us: List<&2, U32>, h: {Terms.same(a, b) == True{} : Bool}, g: {Terms.same(b, a) == True{} : Bool}) -> Eq(Val(a, ns, us), Val(b, ns, us)):
  match a b:
    case Terms{+c, +n, +u} Terms{+d, +m, +v}:
      +h0 = {h : {Bool.and(U32.is_eq(c, d), Bool.and(Li.Terms.less(n, m), Same(u, v))) == True{} : Bool}}
      +g0 = {g : {Bool.and(U32.is_eq(d, c), Bool.and(Li.Terms.less(m, n), Same(v, u))) == True{} : Bool}}
      +h1 = K.and.r(U32.is_eq(c, d), Bool.and(Li.Terms.less(n, m), Same(u, v)), h0)
      +g1 = K.and.r(U32.is_eq(d, c), Bool.and(Li.Terms.less(m, n), Same(v, u)), g0)
      %No.eq.of(c, d, K.and.l(U32.is_eq(c, d), Bool.and(Li.Terms.less(n, m), Same(u, v)), h0)) : Eq(U32.add(c, U32.add(U(Li.Val(n, ns)), Dot(u, us))), U32.add(_, U32.add(U(Li.Val(m, ns)), Dot(v, us))))
      %Li.le.eq(Li.Val(n, ns), Li.Val(m, ns), Li.terms.less(n, m, ns, K.and.l(Li.Terms.less(n, m), Same(u, v), h1)), Li.terms.less(m, n, ns, K.and.l(Li.Terms.less(m, n), Same(v, u), g1))) : Eq(U32.add(c, U32.add(U(Li.Val(n, ns)), Dot(u, us))), U32.add(c, U32.add(U(_), Dot(v, us))))
      %same(u, v, us, K.and.r(Li.Terms.less(n, m), Same(u, v), h1)) : Eq(U32.add(c, U32.add(U(Li.Val(n, ns)), Dot(u, us))), U32.add(c, U32.add(U(Li.Val(n, ns)), _)))
      {==}

def Sound.of(p: Both(), q: Both()) -> Bool:
  match p q:
    case Tuple{a, n} Tuple{b, m}:
      +x = {Terms.add(a, m) : Terms}
      +y = {Terms.add(b, n) : Terms}
      Bool.and(Terms.same(x, y), Terms.same(y, x))

def Sound(+a: G, +b: G) -> Bool:
  Sound.of(Norm(a), Norm(b))

def eq.of(p: Both(), q: Both(), +x: U32, +y: U32, +ns: List<&2, Nat>, +us: List<&2, U32>, h: Means(p, x, ns, us), g: Means(q, y, ns, us), c: {Sound.of(p, q) == True{} : Bool}) -> Eq(x, y):
  match p q:
    case Tuple{+a, +n} Tuple{+b, +m}:
      +c0 = {c : {Bool.and(Terms.same(Terms.add(a, m), Terms.add(b, n)), Terms.same(Terms.add(b, n), Terms.add(a, m))) == True{} : Bool}}
      cancel(x, y, U32.add(Val(n, ns, us), Val(m, ns, us)),
        (%assoc(x, Val(n, ns, us), Val(m, ns, us)) : Eq(_, U32.add(y, U32.add(Val(n, ns, us), Val(m, ns, us))));
         %Equal.sym(U32, U32.add(x, Val(n, ns, us)), Val(a, ns, us), h) : Eq(U32.add(_, Val(m, ns, us)), U32.add(y, U32.add(Val(n, ns, us), Val(m, ns, us))));
         %comm(Val(m, ns, us), Val(n, ns, us)) : Eq(U32.add(Val(a, ns, us), Val(m, ns, us)), U32.add(y, _));
         %assoc(y, Val(m, ns, us), Val(n, ns, us)) : Eq(U32.add(Val(a, ns, us), Val(m, ns, us)), _);
         %Equal.sym(U32, U32.add(y, Val(m, ns, us)), Val(b, ns, us), g) : Eq(U32.add(Val(a, ns, us), Val(m, ns, us)), U32.add(_, Val(n, ns, us)));
         %val.add(a, m, ns, us) : Eq(_, U32.add(Val(b, ns, us), Val(n, ns, us)));
         %val.add(b, n, ns, us) : Eq(Val(Terms.add(a, m), ns, us), _);
         terms.same(Terms.add(a, m), Terms.add(b, n), ns, us, K.and.l(Terms.same(Terms.add(a, m), Terms.add(b, n)), Terms.same(Terms.add(b, n), Terms.add(a, m)), c0), K.and.r(Terms.same(Terms.add(a, m), Terms.add(b, n)), Terms.same(Terms.add(b, n), Terms.add(a, m)), c0))
         : Eq(U32.add(x, U32.add(Val(n, ns, us), Val(m, ns, us))), U32.add(y, U32.add(Val(n, ns, us), Val(m, ns, us))))))

def eq(+ns: List<&2, Nat>, +us: List<&2, U32>, +a: G, +b: G, c: {Sound(a, b) == True{} : Bool}) -> Eq(Ev(a, ns, us), Ev(b, ns, us)):
  eq.of(Norm(a), Norm(b), Ev(a, ns, us), Ev(b, ns, us), ns, us, means(a, ns, us), means(b, ns, us), c)
