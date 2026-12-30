# collector: sums and their order (thin adapter over Shared/proofs/lin.bend)
# ==========================================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/lin.bend as Li
import ./gc_spec.bend as Sp

def fst(-A: Data, -B: Data, p: Sp.And(A, B)) -> A: (a, _) = p; a
def snd(-A: Data, -B: Data, p: Sp.And(A, B)) -> B: (_, b) = p; b

# Sums & facts
# ------------

type E is Data:
  V{i: Nat}
  C{n: Nat}
  P{a: E, b: E}

def E.at(env: List<&2, Nat>, i: Nat) -> Nat: Li.nth(env, i)

def E.val(e: E, +env: List<&2, Nat>) -> Nat:
  match e:
    case V{i}: Li.nth(env, i)
    case C{n}: n
    case P{a, b}: Nat.add(E.val(a, env), E.val(b, env))

def E.ex(e: E) -> Li.Ex:
  match e:
    case V{i}: Li.Ex.v{i}
    case C{n}: Li.Ex.k{n}
    case P{a, b}: Li.Ex.add{E.ex(a), E.ex(b)}

def ev.eq(e: E, +env: List<&2, Nat>) -> {Li.ev(E.ex(e), env) == E.val(e, env) : Nat}:
  match e:
    case V{_}: {==}
    case C{_}: {==}
    case P{+a, +b}:
      %ev.eq(a, env) : {Nat.add(Li.ev(E.ex(a), env), Li.ev(E.ex(b), env)) == Nat.add(_, E.val(b, env)) : Nat}
      %ev.eq(b, env) : {Nat.add(Li.ev(E.ex(a), env), Li.ev(E.ex(b), env)) == Nat.add(Li.ev(E.ex(a), env), _) : Nat}
      {==}

type F is Data:
  F{p: E, q: E}

def Facts(fs: List<&2, F>, +env: List<&2, Nat>) -> Data:
  match fs:
    case Nil{}: Unit
    case Con{F{+p, +q}, rest}: Sp.And(Sp.Le(E.val(p, env), E.val(q, env)), Facts(rest, env))

def Facts.low(fs: List<&2, F>) -> E:
  match fs:
    case Nil{}: C{0n}
    case Con{F{p, _}, rest}: P{p, Facts.low(rest)}

def Facts.high(fs: List<&2, F>) -> E:
  match fs:
    case Nil{}: C{0n}
    case Con{F{_, q}, rest}: P{q, Facts.high(rest)}

def E.is_le(+a: E, +b: E) -> Bool: Li.le(E.ex(a), E.ex(b))

def ex.le(+a: E, +b: E, +env: List<&2, Nat>, +ok: {E.is_le(a, b) == True{} : Bool}) -> Sp.Le(E.val(a, env), E.val(b, env)):
  %ev.eq(a, env) : Sp.Le(_, E.val(b, env))
  %ev.eq(b, env) : Sp.Le(Li.ev(E.ex(a), env), _)
  Li.le.of(Li.ev(E.ex(a), env), Li.ev(E.ex(b), env), Li.le.is(E.ex(a), E.ex(b), env, ok))

# Facts on numbers
# ----------------

def mul.add(c: Nat, +d: Nat, +x: Nat) -> {Nat.mul(Nat.add(c, d), x) == Nat.add(Nat.mul(c, x), Nat.mul(d, x)) : Nat}:
  Li.mul.add.l(c, d, x)

def le.up(+b: Nat, +c: Nat) -> Sp.Le(c, Nat.add(b, c)):
  %K.add.comm(c, b) : Sp.Le(c, _)
  Li.le.add(c, b)

def tr(+a: Nat, +b: Nat, +c: Nat, h: Sp.Le(a, b), g: Sp.Le(b, c)) -> Sp.Le(a, c): K.le.trans(a, b, c, h, g)

def le.right(+a: Nat, +b: Nat, +c: Nat, h: Sp.Le(a, b)) -> Sp.Le(Nat.add(a, c), Nat.add(b, c)):
  Li.le.of(Nat.add(a, c), Nat.add(b, c), Li.d.add(a, b, c, c, Li.d.of(a, b, h), (0n, K.add.zero(c))))

def le.both(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h: Sp.Le(a, b), g: Sp.Le(c, d)) -> Sp.Le(Nat.add(a, c), Nat.add(b, d)):
  Li.le.of(Nat.add(a, c), Nat.add(b, d), Li.d.add(a, b, c, d, Li.d.of(a, b, h), Li.d.of(c, d, g)))

def le.mul(+c: Nat, +d: Nat, +x: Nat, h: Sp.Le(c, d)) -> Sp.Le(Nat.mul(c, x), Nat.mul(d, x)):
  Li.le.of(Nat.mul(c, x), Nat.mul(d, x), Li.d.mul(c, d, x, Li.d.of(c, d, h)))

def le.less(+a: Nat, +b: Nat, +c: Nat, h: Sp.Le(Nat.add(a, b), Nat.add(a, c))) -> Sp.Le(b, c):
  +h0 = {(%K.add.comm(a, b) : Sp.Le(_, Nat.add(c, a)); %K.add.comm(a, c) : Sp.Le(Nat.add(a, b), _); h) : Sp.Le(Nat.add(b, a), Nat.add(c, a))}
  Li.le.of(b, c, Li.d.cancel(b, c, a, Li.d.of(Nat.add(b, a), Nat.add(c, a), h0)))

def le.eq(+a: Nat, -b: Nat, e: {a == b : Nat}) -> Sp.Le(a, b):
  %e : Sp.Le(a, _)
  K.le.refl(a)

def eq.le(+b: Nat, -a: Nat, e: {a == b : Nat}) -> Sp.Le(b, a):
  %Equal.sym(Nat, a, b, e) : Sp.Le(b, _)
  K.le.refl(b)

def le.anti(a: Nat, b: Nat, h: Sp.Le(a, b), g: Sp.Le(b, a)) -> {a == b : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+q: K.ff({0n == 1n+q : Nat}, g)
    case 1n+p 0n: K.ff({1n+p == 0n : Nat}, h)
    case 1n+(+p) 1n+(+q): Equal.cong(Nat, Nat, n => 1n+n, p, q, le.anti(p, q, h, g))

def facts.le(fs: List<&2, F>, +env: List<&2, Nat>, h: Facts(fs, env)) -> Sp.Le(E.val(Facts.low(fs), env), E.val(Facts.high(fs), env)):
  match fs:
    case Nil{}: {==}
    case Con{F{+p, +q}, +rest}:
      (a, b) = h
      le.both(E.val(p, env), E.val(q, env), E.val(Facts.low(rest), env), E.val(Facts.high(rest), env), a, facts.le(rest, env, b))

# a <= b from the facts fs
def lin(+env: List<&2, Nat>, +a: E, +b: E, +fs: List<&2, F>, h: Facts(fs, env), +ok: {E.is_le(P{Facts.high(fs), a}, P{Facts.low(fs), b}) == True{} : Bool}) ->
  Sp.Le(E.val(a, env), E.val(b, env)):
  +low = E.val(Facts.low(fs), env)
  +high = E.val(Facts.high(fs), env)
  +x = E.val(a, env)
  +z = E.val(b, env)
  le.less(high, x, z, K.le.trans(Nat.add(high, x), Nat.add(low, z), Nat.add(high, z),
    ex.le(P{Facts.high(fs), a}, P{Facts.low(fs), b}, env, ok), le.right(low, high, z, facts.le(fs, env, h))))

# a and b have the same summands
def ring(+env: List<&2, Nat>, +a: E, +b: E, g: {E.is_le(a, b) == True{} : Bool}, h: {E.is_le(b, a) == True{} : Bool}) -> {E.val(a, env) == E.val(b, env) : Nat}:
  le.anti(E.val(a, env), E.val(b, env), ex.le(a, b, env, g), ex.le(b, a, env, h))
