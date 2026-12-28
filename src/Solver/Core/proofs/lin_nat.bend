# Linear inequalities
# ===================
#
# Compiler/Naive/proofs/lin.bend on the kit of Wasm, so that the solver's proofs do not reach the laws of Naive.
# lin proves L <= R from other inequalities: it compares the coefficients of the
# two sides. An expression Ex names its numbers by their places in a list.

import Base
import ../../../Compiler/shared/wasm/kit.bend as K

def Le(-a: Nat, -b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# Numbers
# -------

def swap(+a: Nat, +b: Nat, +c: Nat, +d: Nat) -> {Nat.add(Nat.add(a, b), Nat.add(c, d)) == Nat.add(Nat.add(a, c), Nat.add(b, d)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(a, b), Nat.add(c, d)), Nat.add(a, Nat.add(b, Nat.add(c, d))), Nat.add(Nat.add(a, c), Nat.add(b, d)), K.add.assoc(a, b, Nat.add(c, d)),
    Equal.trans(Nat, Nat.add(a, Nat.add(b, Nat.add(c, d))), Nat.add(a, Nat.add(c, Nat.add(b, d))), Nat.add(Nat.add(a, c), Nat.add(b, d)),
      Equal.cong(Nat, Nat, n => Nat.add(a, n), Nat.add(b, Nat.add(c, d)), Nat.add(c, Nat.add(b, d)),
        Equal.trans(Nat, Nat.add(b, Nat.add(c, d)), Nat.add(Nat.add(b, c), d), Nat.add(c, Nat.add(b, d)), Equal.sym(Nat, Nat.add(Nat.add(b, c), d), Nat.add(b, Nat.add(c, d)), K.add.assoc(b, c, d)),
          Equal.trans(Nat, Nat.add(Nat.add(b, c), d), Nat.add(Nat.add(c, b), d), Nat.add(c, Nat.add(b, d)), Equal.cong(Nat, Nat, n => Nat.add(n, d), Nat.add(b, c), Nat.add(c, b), K.add.comm(b, c)), K.add.assoc(c, b, d)))),
      Equal.sym(Nat, Nat.add(Nat.add(a, c), Nat.add(b, d)), Nat.add(a, Nat.add(c, Nat.add(b, d))), K.add.assoc(a, c, Nat.add(b, d)))))

def mul.zero(n: Nat) -> {Nat.mul(n, 0n) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      mul.zero(p)

def mul.one(n: Nat) -> {Nat.mul(n, 1n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, m => 1n+m, Nat.mul(p, 1n), p, mul.one(p))

def mul.add.l(a: Nat, +b: Nat, +x: Nat) -> {Nat.mul(Nat.add(a, b), x) == Nat.add(Nat.mul(a, x), Nat.mul(b, x)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      Equal.trans(Nat, Nat.add(x, Nat.mul(Nat.add(p, b), x)), Nat.add(x, Nat.add(Nat.mul(p, x), Nat.mul(b, x))), Nat.add(Nat.add(x, Nat.mul(p, x)), Nat.mul(b, x)),
        Equal.cong(Nat, Nat, n => Nat.add(x, n), Nat.mul(Nat.add(p, b), x), Nat.add(Nat.mul(p, x), Nat.mul(b, x)), mul.add.l(p, b, x)),
        Equal.sym(Nat, Nat.add(Nat.add(x, Nat.mul(p, x)), Nat.mul(b, x)), Nat.add(x, Nat.add(Nat.mul(p, x), Nat.mul(b, x))), K.add.assoc(x, Nat.mul(p, x), Nat.mul(b, x))))

def mul.add.r(n: Nat, +a: Nat, +b: Nat) -> {Nat.mul(n, Nat.add(a, b)) == Nat.add(Nat.mul(n, a), Nat.mul(n, b)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.trans(Nat, Nat.add(Nat.add(a, b), Nat.mul(p, Nat.add(a, b))), Nat.add(Nat.add(a, b), Nat.add(Nat.mul(p, a), Nat.mul(p, b))), Nat.add(Nat.add(a, Nat.mul(p, a)), Nat.add(b, Nat.mul(p, b))),
        Equal.cong(Nat, Nat, m => Nat.add(Nat.add(a, b), m), Nat.mul(p, Nat.add(a, b)), Nat.add(Nat.mul(p, a), Nat.mul(p, b)), mul.add.r(p, a, b)), swap(a, b, Nat.mul(p, a), Nat.mul(p, b)))

def mul.succ(+n: Nat, +a: Nat) -> {Nat.mul(n, 1n+a) == Nat.add(n, Nat.mul(n, a)) : Nat}:
  Equal.trans(Nat, Nat.mul(n, 1n+a), Nat.add(Nat.mul(n, 1n), Nat.mul(n, a)), Nat.add(n, Nat.mul(n, a)), mul.add.r(n, 1n, a),
    Equal.cong(Nat, Nat, m => Nat.add(m, Nat.mul(n, a)), Nat.mul(n, 1n), n, mul.one(n)))

def mul.flip(+n: Nat, a: Nat) -> {Nat.mul(n, a) == Nat.mul(a, n) : Nat}:
  match a:
    case 0n:
      mul.zero(n)
    case 1n++p:
      Equal.trans(Nat, Nat.mul(n, 1n+p), Nat.add(n, Nat.mul(n, p)), Nat.add(n, Nat.mul(p, n)), mul.succ(n, p), Equal.cong(Nat, Nat, m => Nat.add(n, m), Nat.mul(n, p), Nat.mul(p, n), mul.flip(n, p)))

def mul.mul(n: Nat, +c: Nat, +x: Nat) -> {Nat.mul(n, Nat.mul(c, x)) == Nat.mul(Nat.mul(n, c), x) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.trans(Nat, Nat.add(Nat.mul(c, x), Nat.mul(p, Nat.mul(c, x))), Nat.add(Nat.mul(c, x), Nat.mul(Nat.mul(p, c), x)), Nat.mul(Nat.add(c, Nat.mul(p, c)), x),
        Equal.cong(Nat, Nat, m => Nat.add(Nat.mul(c, x), m), Nat.mul(p, Nat.mul(c, x)), Nat.mul(Nat.mul(p, c), x), mul.mul(p, c, x)),
        Equal.sym(Nat, Nat.mul(Nat.add(c, Nat.mul(p, c)), x), Nat.add(Nat.mul(c, x), Nat.mul(Nat.mul(p, c), x)), mul.add.l(c, Nat.mul(p, c), x)))

def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def cancel(c: Nat, +x: Nat, +y: Nat, e: {Nat.add(x, c) == Nat.add(y, c) : Nat}) -> {x == y : Nat}:
  match c:
    case 0n:
      Equal.trans(Nat, x, Nat.add(x, 0n), y, Equal.sym(Nat, Nat.add(x, 0n), x, K.add.zero(x)), Equal.trans(Nat, Nat.add(x, 0n), Nat.add(y, 0n), y, e, K.add.zero(y)))
    case 1n++p:
      cancel(p, x, y, Equal.cong(Nat, Nat, n => pred(n), 1n+Nat.add(x, p), 1n+Nat.add(y, p),
        Equal.trans(Nat, 1n+Nat.add(x, p), Nat.add(x, 1n+p), 1n+Nat.add(y, p), Equal.sym(Nat, Nat.add(x, 1n+p), 1n+Nat.add(x, p), K.add.succ(x, p)), Equal.trans(Nat, Nat.add(x, 1n+p), Nat.add(y, 1n+p), 1n+Nat.add(y, p), e, K.add.succ(y, p)))))

# Inequalities, with their difference
# -----------------------------------

def D(-a: Nat, -b: Nat) -> Data:
  Sigma<&2, &2, Nat, d => {Nat.add(a, d) == b : Nat}>

def d.s(-p: Nat, -q: Nat, h: D(p, q)) -> D(1n+p, 1n+q):
  (d, e) = h
  (d, Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, d), q, e))

def d.of(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> D(a, b):
  match a b:
    case 0n +b0:
      (b0, {==})
    case 1n++p 1n++q:
      d.s(p, q, d.of(p, q, h))
    case 1n++p 0n:
      K.ff(D(1n+p, 0n), h)

def le.zero(b: Nat) -> {Nat.is_le(0n, b) == True{} : Bool}:
  match b:
    case 0n:
      {==}
    case 1n+_:
      {==}

def le.add(a: Nat, +d: Nat) -> {Nat.is_le(a, Nat.add(a, d)) == True{} : Bool}:
  match a:
    case 0n:
      le.zero(d)
    case 1n+p:
      le.add(p, d)

def le.of(+a: Nat, -b: Nat, h: D(a, b)) -> {Nat.is_le(a, b) == True{} : Bool}:
  (+d, e) = h
  %e : {Nat.is_le(a, _) == True{} : Bool}
  le.add(a, d)

def d.trans(+a: Nat, -b: Nat, -c: Nat, p: D(a, b), q: D(b, c)) -> D(a, c):
  (+d, e) = p
  (+f, g) = q
  (Nat.add(d, f), Equal.trans(Nat, Nat.add(a, Nat.add(d, f)), Nat.add(Nat.add(a, d), f), c, Equal.sym(Nat, Nat.add(Nat.add(a, d), f), Nat.add(a, Nat.add(d, f)), K.add.assoc(a, d, f)), Equal.trans(Nat, Nat.add(Nat.add(a, d), f), Nat.add(b, f), c, Equal.cong(Nat, Nat, n => Nat.add(n, f), Nat.add(a, d), b, e), g)))

def d.add(+a: Nat, -b: Nat, +c: Nat, -e: Nat, p: D(a, b), q: D(c, e)) -> D(Nat.add(a, c), Nat.add(b, e)):
  (+d, h) = p
  (+f, g) = q
  (Nat.add(d, f), Equal.trans(Nat, Nat.add(Nat.add(a, c), Nat.add(d, f)), Nat.add(Nat.add(a, d), Nat.add(c, f)), Nat.add(b, e), swap(a, c, d, f),
    (%h : {Nat.add(Nat.add(a, d), Nat.add(c, f)) == Nat.add(_, e) : Nat}; (%g : {Nat.add(Nat.add(a, d), Nat.add(c, f)) == Nat.add(Nat.add(a, d), _) : Nat}; {==} : {Nat.add(Nat.add(a, d), Nat.add(c, f)) == Nat.add(Nat.add(a, d), e) : Nat}) : {Nat.add(Nat.add(a, d), Nat.add(c, f)) == Nat.add(b, e) : Nat})))

def d.mul(+a: Nat, -b: Nat, +x: Nat, p: D(a, b)) -> D(Nat.mul(a, x), Nat.mul(b, x)):
  (+d, e) = p
  %e : D(Nat.mul(a, x), Nat.mul(_, x))
  (Nat.mul(d, x), Equal.sym(Nat, Nat.mul(Nat.add(a, d), x), Nat.add(Nat.mul(a, x), Nat.mul(d, x)), mul.add.l(a, d, x)))

def d.mul.l(+n: Nat, +a: Nat, -b: Nat, p: D(a, b)) -> D(Nat.mul(n, a), Nat.mul(n, b)):
  (+d, e) = p
  %e : D(Nat.mul(n, a), Nat.mul(n, _))
  (Nat.mul(n, d), Equal.sym(Nat, Nat.mul(n, Nat.add(a, d)), Nat.add(Nat.mul(n, a), Nat.mul(n, d)), mul.add.r(n, a, d)))

# a + c <= b + c
def d.cancel(+a: Nat, +b: Nat, +c: Nat, p: D(Nat.add(a, c), Nat.add(b, c))) -> D(a, b):
  (+d, e) = p
  (d, cancel(c, Nat.add(a, d), b, Equal.trans(Nat, Nat.add(Nat.add(a, d), c), Nat.add(Nat.add(a, c), d), Nat.add(b, c),
    Equal.trans(Nat, Nat.add(Nat.add(a, d), c), Nat.add(a, Nat.add(d, c)), Nat.add(Nat.add(a, c), d), K.add.assoc(a, d, c),
      Equal.trans(Nat, Nat.add(a, Nat.add(d, c)), Nat.add(a, Nat.add(c, d)), Nat.add(Nat.add(a, c), d), Equal.cong(Nat, Nat, n => Nat.add(a, n), Nat.add(d, c), Nat.add(c, d), K.add.comm(d, c)), Equal.sym(Nat, Nat.add(Nat.add(a, c), d), Nat.add(a, Nat.add(c, d)), K.add.assoc(a, c, d)))), e)))

# Vectors of coefficients
# -----------------------

def vadd(a: List<&2, Nat>, b: List<&2, Nat>) -> List<&2, Nat>:
  match a b:
    case Nil{} b0:
      b0
    case Con{x, r} Nil{}:
      Con{x, r}
    case Con{x, r} Con{y, t}:
      Con{Nat.add(x, y), vadd(r, t)}

def vmul(+n: Nat, a: List<&2, Nat>) -> List<&2, Nat>:
  match a:
    case Nil{}:
      Nil{}
    case Con{x, r}:
      Con{Nat.mul(n, x), vmul(n, r)}

def unit(i: Nat) -> List<&2, Nat>:
  match i:
    case 0n:
      [1n]
    case 1n+j:
      Con{0n, unit(j)}

def vle(a: List<&2, Nat>, b: List<&2, Nat>) -> Bool:
  match a b:
    case Nil{} _:
      True{}
    case Con{x, r} Nil{}:
      Bool.and(Nat.is_le(x, 0n), vle(r, Nil{}))
    case Con{x, r} Con{y, t}:
      Bool.and(Nat.is_le(x, y), vle(r, t))

def dot(c: List<&2, Nat>, env: List<&2, Nat>) -> Nat:
  match c env:
    case Con{x, r} Con{+v, t}:
      Nat.add(Nat.mul(x, v), dot(r, t))
    case Nil{} _:
      0n
    case Con{_, _} Nil{}:
      0n

def nth(env: List<&2, Nat>, i: Nat) -> Nat:
  match env i:
    case Nil{} _:
      0n
    case Con{x, _} 0n:
      x
    case Con{_, r} 1n+j:
      nth(r, j)

def dot.add(a: List<&2, Nat>, b: List<&2, Nat>, env: List<&2, Nat>) -> {dot(vadd(a, b), env) == Nat.add(dot(a, env), dot(b, env)) : Nat}:
  match a b env:
    case Nil{} _ _:
      {==}
    case Con{+x, +r} Nil{} Nil{}:
      {==}
    case Con{+x, +r} Nil{} Con{+v, +t}:
      Equal.sym(Nat, Nat.add(Nat.add(Nat.mul(x, v), dot(r, t)), 0n), Nat.add(Nat.mul(x, v), dot(r, t)), K.add.zero(Nat.add(Nat.mul(x, v), dot(r, t))))
    case Con{+x, +r} Con{+y, +s} Nil{}:
      {==}
    case Con{+x, +r} Con{+y, +s} Con{+v, +t}:
      Equal.trans(Nat, Nat.add(Nat.mul(Nat.add(x, y), v), dot(vadd(r, s), t)), Nat.add(Nat.add(Nat.mul(x, v), Nat.mul(y, v)), Nat.add(dot(r, t), dot(s, t))), Nat.add(Nat.add(Nat.mul(x, v), dot(r, t)), Nat.add(Nat.mul(y, v), dot(s, t))),
        (%mul.add.l(x, y, v) : {Nat.add(Nat.mul(Nat.add(x, y), v), dot(vadd(r, s), t)) == Nat.add(_, Nat.add(dot(r, t), dot(s, t))) : Nat};
          (%dot.add(r, s, t) : {Nat.add(Nat.mul(Nat.add(x, y), v), dot(vadd(r, s), t)) == Nat.add(Nat.mul(Nat.add(x, y), v), _) : Nat}; {==}
            : {Nat.add(Nat.mul(Nat.add(x, y), v), dot(vadd(r, s), t)) == Nat.add(Nat.mul(Nat.add(x, y), v), Nat.add(dot(r, t), dot(s, t))) : Nat})
          : {Nat.add(Nat.mul(Nat.add(x, y), v), dot(vadd(r, s), t)) == Nat.add(Nat.add(Nat.mul(x, v), Nat.mul(y, v)), Nat.add(dot(r, t), dot(s, t))) : Nat}),
        swap(Nat.mul(x, v), Nat.mul(y, v), dot(r, t), dot(s, t)))

def dot.mul(a: List<&2, Nat>, +n: Nat, env: List<&2, Nat>) -> {dot(vmul(n, a), env) == Nat.mul(n, dot(a, env)) : Nat}:
  match a env:
    case Nil{} _:
      Equal.sym(Nat, Nat.mul(n, 0n), 0n, mul.zero(n))
    case Con{+x, +r} Nil{}:
      Equal.sym(Nat, Nat.mul(n, 0n), 0n, mul.zero(n))
    case Con{+x, +r} Con{+v, +t}:
      Equal.trans(Nat, Nat.add(Nat.mul(Nat.mul(n, x), v), dot(vmul(n, r), t)), Nat.add(Nat.mul(n, Nat.mul(x, v)), Nat.mul(n, dot(r, t))), Nat.mul(n, Nat.add(Nat.mul(x, v), dot(r, t))),
        (%Equal.sym(Nat, Nat.mul(n, Nat.mul(x, v)), Nat.mul(Nat.mul(n, x), v), mul.mul(n, x, v)) : {Nat.add(Nat.mul(Nat.mul(n, x), v), dot(vmul(n, r), t)) == Nat.add(_, Nat.mul(n, dot(r, t))) : Nat};
          (%dot.mul(r, n, t) : {Nat.add(Nat.mul(Nat.mul(n, x), v), dot(vmul(n, r), t)) == Nat.add(Nat.mul(Nat.mul(n, x), v), _) : Nat}; {==}
            : {Nat.add(Nat.mul(Nat.mul(n, x), v), dot(vmul(n, r), t)) == Nat.add(Nat.mul(Nat.mul(n, x), v), Nat.mul(n, dot(r, t))) : Nat})
          : {Nat.add(Nat.mul(Nat.mul(n, x), v), dot(vmul(n, r), t)) == Nat.add(Nat.mul(n, Nat.mul(x, v)), Nat.mul(n, dot(r, t))) : Nat}),
        Equal.sym(Nat, Nat.mul(n, Nat.add(Nat.mul(x, v), dot(r, t))), Nat.add(Nat.mul(n, Nat.mul(x, v)), Nat.mul(n, dot(r, t))), mul.add.r(n, Nat.mul(x, v), dot(r, t))))

def dot.unit(i: Nat, env: List<&2, Nat>) -> {dot(unit(i), env) == nth(env, i) : Nat}:
  match i env:
    case 0n Nil{}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 0n Con{+v, _}:
      Equal.trans(Nat, Nat.add(Nat.add(v, 0n), 0n), Nat.add(v, 0n), v, K.add.zero(Nat.add(v, 0n)), K.add.zero(v))
    case 1n+j Con{_, t}:
      dot.unit(j, t)

def dot.le(a: List<&2, Nat>, b: List<&2, Nat>, env: List<&2, Nat>, +h: {vle(a, b) == True{} : Bool}) -> D(dot(a, env), dot(b, env)):
  match a b env:
    case Nil{} +b0 +e0:
      (dot(b0, e0), {==})
    case Con{+x, +r} +b Nil{}:
      (dot(b, Nil{}), {==})
    case Con{+x, +r} Nil{} Con{+v, +t}:
      d.add(Nat.mul(x, v), 0n, dot(r, t), 0n, d.mul(x, 0n, v, d.of(x, 0n, K.and.l(Nat.is_le(x, 0n), vle(r, Nil{}), h))), dot.le(r, Nil{}, t, K.and.r(Nat.is_le(x, 0n), vle(r, Nil{}), h)))
    case Con{+x, +r} Con{+y, +s} Con{+v, +t}:
      d.add(Nat.mul(x, v), Nat.mul(y, v), dot(r, t), dot(s, t), d.mul(x, y, v, d.of(x, y, K.and.l(Nat.is_le(x, y), vle(r, s), h))), dot.le(r, s, t, K.and.r(Nat.is_le(x, y), vle(r, s), h)))

# Expressions
# -----------

type Ex is Data:
  Ex.v{i: Nat}
  Ex.k{n: Nat}
  Ex.add{a: Ex, b: Ex}
  Ex.mul{n: Nat, a: Ex}
  # the same with n on the right: over a number that is not known, Bend does not count to n
  Ex.by{n: Nat, a: Ex}

def ev(e: Ex, +env: List<&2, Nat>) -> Nat:
  match e:
    case Ex.v{i}:
      nth(env, i)
    case Ex.k{n}:
      n
    case Ex.add{a, b}:
      Nat.add(ev(a, env), ev(b, env))
    case Ex.mul{n, a}:
      Nat.mul(n, ev(a, env))
    case Ex.by{n, a}:
      Nat.mul(ev(a, env), n)

# the first coefficient is the constant
def nf(e: Ex) -> List<&2, Nat>:
  match e:
    case Ex.v{i}:
      Con{0n, unit(i)}
    case Ex.k{n}:
      [n]
    case Ex.add{a, b}:
      vadd(nf(a), nf(b))
    case Ex.mul{n, a}:
      vmul(n, nf(a))
    case Ex.by{n, a}:
      vmul(n, nf(a))

def nf.ok(e: Ex, +env: List<&2, Nat>) -> {dot(nf(e), Con{1n, env}) == ev(e, env) : Nat}:
  match e:
    case Ex.v{i}:
      dot.unit(i, env)
    case Ex.k{+n}:
      Equal.trans(Nat, Nat.add(Nat.mul(n, 1n), 0n), Nat.mul(n, 1n), n, K.add.zero(Nat.mul(n, 1n)), mul.one(n))
    case Ex.add{+a, +b}:
      Equal.trans(Nat, dot(vadd(nf(a), nf(b)), Con{1n, env}), Nat.add(dot(nf(a), Con{1n, env}), dot(nf(b), Con{1n, env})), Nat.add(ev(a, env), ev(b, env)), dot.add(nf(a), nf(b), Con{1n, env}),
        (%nf.ok(a, env) : {Nat.add(dot(nf(a), Con{1n, env}), dot(nf(b), Con{1n, env})) == Nat.add(_, ev(b, env)) : Nat};
          (%nf.ok(b, env) : {Nat.add(dot(nf(a), Con{1n, env}), dot(nf(b), Con{1n, env})) == Nat.add(dot(nf(a), Con{1n, env}), _) : Nat}; {==}
            : {Nat.add(dot(nf(a), Con{1n, env}), dot(nf(b), Con{1n, env})) == Nat.add(dot(nf(a), Con{1n, env}), ev(b, env)) : Nat})
          : {Nat.add(dot(nf(a), Con{1n, env}), dot(nf(b), Con{1n, env})) == Nat.add(ev(a, env), ev(b, env)) : Nat}))
    case Ex.mul{+n, +a}:
      Equal.trans(Nat, dot(vmul(n, nf(a)), Con{1n, env}), Nat.mul(n, dot(nf(a), Con{1n, env})), Nat.mul(n, ev(a, env)), dot.mul(nf(a), n, Con{1n, env}), Equal.cong(Nat, Nat, m => Nat.mul(n, m), dot(nf(a), Con{1n, env}), ev(a, env), nf.ok(a, env)))
    case Ex.by{+n, +a}:
      %mul.flip(n, ev(a, env)) : {dot(vmul(n, nf(a)), Con{1n, env}) == _ : Nat}
      Equal.trans(Nat, dot(vmul(n, nf(a)), Con{1n, env}), Nat.mul(n, dot(nf(a), Con{1n, env})), Nat.mul(n, ev(a, env)), dot.mul(nf(a), n, Con{1n, env}), Equal.cong(Nat, Nat, m => Nat.mul(n, m), dot(nf(a), Con{1n, env}), ev(a, env), nf.ok(a, env)))

# Constants
# ---------
#
# A check reads a number one by one, and a sum of large ones copies each of them again and
# again. So the constants of a side stay a list, and those of the other side take them away.

def total(xs: List<&2, Nat>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{x, r}:
      Nat.add(x, total(r))

# what is left of a and b when the smaller one goes from both
type Cut is Data:
  Cut.l{d: Nat}
  Cut.r{d: Nat}

def cut(a: Nat, b: Nat) -> Cut:
  match a b:
    case 0n b0:
      Cut.r{b0}
    case 1n+p 0n:
      Cut.l{1n+p}
    case 1n+p 1n+q:
      cut(p, q)

def take.if(c: Cut, r: List<&2, Nat>, f: Nat -> List<&2, Nat>) -> List<&2, Nat>:
  match c:
    case Cut.l{d}:
      Con{d, r}
    case Cut.r{d}:
      f(d)

# xs without b
def take(xs: List<&2, Nat>, b: Nat) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{a, +r}:
      take.if(cut(a, b), r, d => take(r, d))

def zeros(xs: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{0n, r}:
      zeros(r)
    case Con{1n+_, _}:
      False{}

# the sum of xs is at most that of ys
def fits(ys: List<&2, Nat>, xs: List<&2, Nat>) -> Bool:
  match ys:
    case Nil{}:
      zeros(xs)
    case Con{b, s}:
      fits(s, take(xs, b))

def Cut.is(c: Cut, -a: Nat, -b: Nat) -> Data:
  match c:
    case Cut.l{d}:
      {a == Nat.add(b, d) : Nat}
    case Cut.r{d}:
      {Nat.add(a, d) == b : Nat}

def cut.s(c: Cut, -a: Nat, -b: Nat, h: Cut.is(c, a, b)) -> Cut.is(c, 1n+a, 1n+b):
  match c:
    case Cut.l{+d}:
      Equal.cong(Nat, Nat, n => 1n+n, a, Nat.add(b, d), h)
    case Cut.r{+d}:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(a, d), b, h)

def cut.is(a: Nat, b: Nat) -> Cut.is(cut(a, b), a, b):
  match a b:
    case 0n +b0:
      {==}
    case 1n++p 0n:
      {==}
    case 1n++p 1n++q:
      cut.s(cut(p, q), p, q, cut.is(p, q))

def take.on(c: Cut, +a: Nat, +b: Nat, +r: List<&2, Nat>, h: Cut.is(c, a, b), ih: @+d: Nat -> D(total(r), Nat.add(d, total(take(r, d))))) -> D(Nat.add(a, total(r)), Nat.add(b, total(take.if(c, r, d => take(r, d))))):
  match c:
    case Cut.l{+d}:
      (0n, Equal.trans(Nat, Nat.add(Nat.add(a, total(r)), 0n), Nat.add(a, total(r)), Nat.add(b, Nat.add(d, total(r))), K.add.zero(Nat.add(a, total(r))),
        (%Equal.sym(Nat, a, Nat.add(b, d), h) : {Nat.add(_, total(r)) == Nat.add(b, Nat.add(d, total(r))) : Nat}; K.add.assoc(b, d, total(r)))))
    case Cut.r{+d}:
      %h : D(Nat.add(a, total(r)), Nat.add(_, total(take(r, d))))
      %Equal.sym(Nat, Nat.add(Nat.add(a, d), total(take(r, d))), Nat.add(a, Nat.add(d, total(take(r, d)))), K.add.assoc(a, d, total(take(r, d)))) : D(Nat.add(a, total(r)), _)
      d.add(a, a, total(r), Nat.add(d, total(take(r, d))), (0n, K.add.zero(a)), ih(d))

def take.is(xs: List<&2, Nat>, +b: Nat) -> D(total(xs), Nat.add(b, total(take(xs, b)))):
  match xs:
    case Nil{}:
      (Nat.add(b, 0n), {==})
    case Con{+a, +r}:
      take.on(cut(a, b), a, b, r, cut.is(a, b), +d => take.is(r, d))

def zeros.is(xs: List<&2, Nat>, h: {zeros(xs) == True{} : Bool}) -> D(total(xs), 0n):
  match xs:
    case Nil{}:
      (0n, {==})
    case Con{0n, +r}:
      zeros.is(r, h)
    case Con{1n++x, +r}:
      K.ff(D(total(Con{1n+x, r}), 0n), h)

def fits.is(ys: List<&2, Nat>, +xs: List<&2, Nat>, h: {fits(ys, xs) == True{} : Bool}) -> D(total(xs), total(ys)):
  match ys:
    case Nil{}:
      zeros.is(xs, h)
    case Con{+b, +s}:
      d.trans(total(xs), Nat.add(b, total(take(xs, b))), Nat.add(b, total(s)), take.is(xs, b),
        d.add(b, b, total(take(xs, b)), total(s), (0n, K.add.zero(b)), fits.is(s, take(xs, b), h)))

def total.app(xs: List<&2, Nat>, +ys: List<&2, Nat>) -> {total(List.append(&2, Nat, xs, ys)) == Nat.add(total(xs), total(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Equal.trans(Nat, Nat.add(x, total(List.append(&2, Nat, r, ys))), Nat.add(x, Nat.add(total(r), total(ys))), Nat.add(Nat.add(x, total(r)), total(ys)),
        Equal.cong(Nat, Nat, n => Nat.add(x, n), total(List.append(&2, Nat, r, ys)), Nat.add(total(r), total(ys)), total.app(r, ys)),
        Equal.sym(Nat, Nat.add(Nat.add(x, total(r)), total(ys)), Nat.add(x, Nat.add(total(r), total(ys))), K.add.assoc(x, total(r), total(ys))))

def times(n: Nat, +xs: List<&2, Nat>) -> List<&2, Nat>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      List.append(&2, Nat, xs, times(p, xs))

def times.is(n: Nat, +xs: List<&2, Nat>) -> {total(times(n, xs)) == Nat.mul(n, total(xs)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.trans(Nat, total(List.append(&2, Nat, xs, times(p, xs))), Nat.add(total(xs), total(times(p, xs))), Nat.add(total(xs), Nat.mul(p, total(xs))), total.app(xs, times(p, xs)),
        Equal.cong(Nat, Nat, m => Nat.add(total(xs), m), total(times(p, xs)), Nat.mul(p, total(xs)), times.is(p, xs)))

# n times the list; a side has many products without a constant
def copies(n: Nat, xs: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, +r}:
      times(n, Con{x, r})

def copies.is(+n: Nat, xs: List<&2, Nat>) -> {total(copies(n, xs)) == Nat.mul(n, total(xs)) : Nat}:
  match xs:
    case Nil{}:
      Equal.sym(Nat, Nat.mul(n, 0n), 0n, mul.zero(n))
    case Con{+x, +r}:
      times.is(n, Con{x, r})

def consts(e: Ex) -> List<&2, Nat>:
  match e:
    case Ex.v{_}:
      Nil{}
    case Ex.k{n}:
      [n]
    case Ex.add{a, b}:
      List.append(&2, Nat, consts(a), consts(b))
    case Ex.mul{n, a}:
      copies(n, consts(a))
    case Ex.by{n, a}:
      copies(n, consts(a))

# the coefficients of the variables
def vars(e: Ex) -> List<&2, Nat>:
  match e:
    case Ex.v{i}:
      unit(i)
    case Ex.k{_}:
      Nil{}
    case Ex.add{a, b}:
      vadd(vars(a), vars(b))
    case Ex.mul{n, a}:
      vmul(n, vars(a))
    case Ex.by{n, a}:
      vmul(n, vars(a))

def Parts(+e: Ex, +env: List<&2, Nat>) -> Nat:
  Nat.add(total(consts(e)), dot(vars(e), env))

def parts(e: Ex, +env: List<&2, Nat>) -> {Parts(e, env) == ev(e, env) : Nat}:
  match e:
    case Ex.v{i}:
      dot.unit(i, env)
    case Ex.k{+n}:
      Equal.trans(Nat, Nat.add(Nat.add(n, 0n), 0n), Nat.add(n, 0n), n, K.add.zero(Nat.add(n, 0n)), K.add.zero(n))
    case Ex.add{+a, +b}:
      +p = total(consts(a))
      +q = total(consts(b))
      +x = dot(vars(a), env)
      +y = dot(vars(b), env)
      %parts(a, env) : {Parts(Ex.add{a, b}, env) == Nat.add(_, ev(b, env)) : Nat}
      %parts(b, env) : {Parts(Ex.add{a, b}, env) == Nat.add(Nat.add(p, x), _) : Nat}
      %swap(p, q, x, y) : {Parts(Ex.add{a, b}, env) == _ : Nat}
      %total.app(consts(a), consts(b)) : {Parts(Ex.add{a, b}, env) == Nat.add(_, Nat.add(x, y)) : Nat}
      %dot.add(vars(a), vars(b), env) : {Parts(Ex.add{a, b}, env) == Nat.add(total(List.append(&2, Nat, consts(a), consts(b))), _) : Nat}
      {==}
    case Ex.mul{+n, +a}:
      +p = total(consts(a))
      +x = dot(vars(a), env)
      %parts(a, env) : {Parts(Ex.mul{n, a}, env) == Nat.mul(n, _) : Nat}
      %Equal.sym(Nat, Nat.mul(n, Nat.add(p, x)), Nat.add(Nat.mul(n, p), Nat.mul(n, x)), mul.add.r(n, p, x)) : {Parts(Ex.mul{n, a}, env) == _ : Nat}
      %copies.is(n, consts(a)) : {Parts(Ex.mul{n, a}, env) == Nat.add(_, Nat.mul(n, x)) : Nat}
      %dot.mul(vars(a), n, env) : {Parts(Ex.mul{n, a}, env) == Nat.add(total(copies(n, consts(a))), _) : Nat}
      {==}
    case Ex.by{+n, +a}:
      %mul.flip(n, ev(a, env)) : {Parts(Ex.by{n, a}, env) == _ : Nat}
      +p = total(consts(a))
      +x = dot(vars(a), env)
      %parts(a, env) : {Parts(Ex.by{n, a}, env) == Nat.mul(n, _) : Nat}
      %Equal.sym(Nat, Nat.mul(n, Nat.add(p, x)), Nat.add(Nat.mul(n, p), Nat.mul(n, x)), mul.add.r(n, p, x)) : {Parts(Ex.by{n, a}, env) == _ : Nat}
      %copies.is(n, consts(a)) : {Parts(Ex.by{n, a}, env) == Nat.add(_, Nat.mul(n, x)) : Nat}
      %dot.mul(vars(a), n, env) : {Parts(Ex.by{n, a}, env) == Nat.add(total(copies(n, consts(a))), _) : Nat}
      {==}

def le(+l: Ex, +r: Ex) -> Bool:
  Bool.and(fits(consts(r), consts(l)), vle(vars(l), vars(r)))

def le.is(+l: Ex, +r: Ex, +env: List<&2, Nat>, +h: {le(l, r) == True{} : Bool}) -> D(ev(l, env), ev(r, env)):
  %parts(l, env) : D(_, ev(r, env))
  %parts(r, env) : D(Parts(l, env), _)
  d.add(total(consts(l)), total(consts(r)), dot(vars(l), env), dot(vars(r), env), fits.is(consts(r), consts(l), K.and.l(fits(consts(r), consts(l)), vle(vars(l), vars(r)), h)),
    dot.le(vars(l), vars(r), env, K.and.r(fits(consts(r), consts(l)), vle(vars(l), vars(r)), h)))

# a hypothesis a <= b, that counts n times
type Hy is Data:
  Hy{n: Nat, a: Ex, b: Ex}

def Hys(hs: List<&2, Hy>, +env: List<&2, Nat>) -> Data:
  match hs:
    case Nil{}:
      {0n == 0n : Nat}
    case Con{Hy{_, a, b}, rest}:
      K.P2({Nat.is_le(ev(a, env), ev(b, env)) == True{} : Bool}, Hys(rest, env))

def lows(hs: List<&2, Hy>) -> Ex:
  match hs:
    case Nil{}:
      Ex.k{0n}
    case Con{Hy{n, a, _}, rest}:
      Ex.add{Ex.mul{n, a}, lows(rest)}

def highs(hs: List<&2, Hy>) -> Ex:
  match hs:
    case Nil{}:
      Ex.k{0n}
    case Con{Hy{n, _, b}, rest}:
      Ex.add{Ex.mul{n, b}, highs(rest)}

def sums(hs: List<&2, Hy>, +env: List<&2, Nat>, h: Hys(hs, env)) -> D(ev(lows(hs), env), ev(highs(hs), env)):
  match hs:
    case Nil{}:
      (0n, {==})
    case Con{Hy{+n, +a, +b}, +rest}:
      (h1, h2) = h
      d.add(Nat.mul(n, ev(a, env)), Nat.mul(n, ev(b, env)), ev(lows(rest), env), ev(highs(rest), env), d.mul.l(n, ev(a, env), ev(b, env), d.of(ev(a, env), ev(b, env), h1)), sums(rest, env, h2))

# the coefficients of l and of the high sides are at most those of r and of the low sides
def ok(+hs: List<&2, Hy>, l: Ex, r: Ex) -> Bool:
  le(Ex.add{l, highs(hs)}, Ex.add{r, lows(hs)})

def lin(+env: List<&2, Nat>, +hs: List<&2, Hy>, +l: Ex, +r: Ex, c: {ok(hs, l, r) == True{} : Bool}, h: Hys(hs, env)) -> {Nat.is_le(ev(l, env), ev(r, env)) == True{} : Bool}:
  +H = ev(highs(hs), env)
  +L = ev(lows(hs), env)
  +x = ev(l, env)
  +y = ev(r, env)
  le.of(x, y, d.cancel(x, y, H, d.trans(Nat.add(x, H), Nat.add(y, L), Nat.add(y, H), le.is(Ex.add{l, highs(hs)}, Ex.add{r, lows(hs)}, env, c),
    d.add(y, y, L, H, (0n, K.add.zero(y)), sums(hs, env, h)))))

# two sides with the same coefficients
def lineq(+env: List<&2, Nat>, +l: Ex, +r: Ex, e: {nf(l) == nf(r) : List<&2, Nat>}) -> {ev(l, env) == ev(r, env) : Nat}:
  Equal.trans(Nat, ev(l, env), dot(nf(l), Con{1n, env}), ev(r, env), Equal.sym(Nat, dot(nf(l), Con{1n, env}), ev(l, env), nf.ok(l, env)),
    Equal.trans(Nat, dot(nf(l), Con{1n, env}), dot(nf(r), Con{1n, env}), ev(r, env), Equal.cong(List<&2, Nat>, Nat, c => dot(c, Con{1n, env}), nf(l), nf(r), e), nf.ok(r, env)))
