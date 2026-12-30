# collector: sums and their order (shorthand adapter over Shared/proofs/lin.bend)
# ==============================================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/lin.bend as Li

def fst(-A: Data, -B: Data, p: K.P2(A, B)) -> A: (a, _) = p; a
def snd(-A: Data, -B: Data, p: K.P2(A, B)) -> B: (_, b) = p; b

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
    case P{+a, +b}: (%ev.eq(a, env) : {Nat.add(Li.ev(E.ex(a), env), Li.ev(E.ex(b), env)) == Nat.add(_, E.val(b, env)) : Nat}; %ev.eq(b, env) : {Nat.add(Li.ev(E.ex(a), env), Li.ev(E.ex(b), env)) == Nat.add(Li.ev(E.ex(a), env), _) : Nat}; {==})

type F is Data:
  F{p: E, q: E}

def Facts(fs: List<&2, F>, +env: List<&2, Nat>) -> Data:
  match fs:
    case Nil{}: Unit
    case Con{F{+p, +q}, rest}: K.P2(Li.Le(E.val(p, env), E.val(q, env)), Facts(rest, env))

def Facts.low(fs: List<&2, F>) -> E:
  match fs:
    case Nil{}: C{0n}
    case Con{F{p, _}, rest}: P{p, Facts.low(rest)}

def Facts.high(fs: List<&2, F>) -> E:
  match fs:
    case Nil{}: C{0n}
    case Con{F{_, q}, rest}: P{q, Facts.high(rest)}

def E.is_le(+a: E, +b: E) -> Bool: Li.is_le(E.ex(a), E.ex(b))

def ex.le(+a: E, +b: E, +env: List<&2, Nat>, +ok: {E.is_le(a, b) == True{} : Bool}) -> Li.Le(E.val(a, env), E.val(b, env)):
  %ev.eq(a, env) : Li.Le(_, E.val(b, env))
  %ev.eq(b, env) : Li.Le(Li.ev(E.ex(a), env), _)
  Li.le.of(Li.ev(E.ex(a), env), Li.ev(E.ex(b), env), Li.le.is(E.ex(a), E.ex(b), env, ok))

def mul.add(c: Nat, +d: Nat, +x: Nat) -> {Nat.mul(Nat.add(c, d), x) == Nat.add(Nat.mul(c, x), Nat.mul(d, x)) : Nat}: Li.mul.add.l(c, d, x)
def le.up(+b: Nat, +c: Nat) -> Li.Le(c, Nat.add(b, c)): (%K.add.comm(c, b) : Li.Le(c, _); Li.le.add(c, b))
def tr(+a: Nat, +b: Nat, +c: Nat, h: Li.Le(a, b), g: Li.Le(b, c)) -> Li.Le(a, c): K.le.trans(a, b, c, h, g)
def le.right(+a: Nat, +b: Nat, +c: Nat, h: Li.Le(a, b)) -> Li.Le(Nat.add(a, c), Nat.add(b, c)): Li.le.of(Nat.add(a, c), Nat.add(b, c), Li.d.add(a, b, c, c, Li.d.of(a, b, h), (0n, K.add.zero(c))))
def le.both(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h: Li.Le(a, b), g: Li.Le(c, d)) -> Li.Le(Nat.add(a, c), Nat.add(b, d)): Li.le.of(Nat.add(a, c), Nat.add(b, d), Li.d.add(a, b, c, d, Li.d.of(a, b, h), Li.d.of(c, d, g)))
def le.mul(+c: Nat, +d: Nat, +x: Nat, h: Li.Le(c, d)) -> Li.Le(Nat.mul(c, x), Nat.mul(d, x)): Li.le.of(Nat.mul(c, x), Nat.mul(d, x), Li.d.mul(c, d, x, Li.d.of(c, d, h)))
def le.less(+a: Nat, +b: Nat, +c: Nat, h: Li.Le(Nat.add(a, b), Nat.add(a, c))) -> Li.Le(b, c): Li.le.of(b, c, Li.d.cancel(b, c, a, Li.d.of(Nat.add(b, a), Nat.add(c, a), (%K.add.comm(a, b) : Li.Le(_, Nat.add(c, a)); %K.add.comm(a, c) : Li.Le(Nat.add(a, b), _); h))))
def le.eq(+a: Nat, -b: Nat, e: {a == b : Nat}) -> Li.Le(a, b): Li.eq.le(a, b, e)
def eq.le(+b: Nat, -a: Nat, e: {a == b : Nat}) -> Li.Le(b, a): Li.eq.le(b, a, Equal.sym(Nat, a, b, e))
def le.anti(a: Nat, b: Nat, h: Li.Le(a, b), g: Li.Le(b, a)) -> {a == b : Nat}: Li.le.eq(a, b, h, g)

def facts.le(fs: List<&2, F>, +env: List<&2, Nat>, h: Facts(fs, env)) -> Li.Le(E.val(Facts.low(fs), env), E.val(Facts.high(fs), env)):
  match fs:
    case Nil{}: {==}
    case Con{F{+p, +q}, +rest}:
      (a, b) = h
      le.both(E.val(p, env), E.val(q, env), E.val(Facts.low(rest), env), E.val(Facts.high(rest), env), a, facts.le(rest, env, b))

def lin(+env: List<&2, Nat>, +a: E, +b: E, +fs: List<&2, F>, h: Facts(fs, env), +ok: {E.is_le(P{Facts.high(fs), a}, P{Facts.low(fs), b}) == True{} : Bool}) -> Li.Le(E.val(a, env), E.val(b, env)):
  +low = E.val(Facts.low(fs), env)
  +high = E.val(Facts.high(fs), env)
  +x = E.val(a, env)
  +z = E.val(b, env)
  le.less(high, x, z, K.le.trans(Nat.add(high, x), Nat.add(low, z), Nat.add(high, z), ex.le(P{Facts.high(fs), a}, P{Facts.low(fs), b}, env, ok), le.right(low, high, z, facts.le(fs, env, h))))

def ring(+env: List<&2, Nat>, +a: E, +b: E, g: {E.is_le(a, b) == True{} : Bool}, h: {E.is_le(b, a) == True{} : Bool}) -> {E.val(a, env) == E.val(b, env) : Nat}:
  Li.le.eq(E.val(a, env), E.val(b, env), ex.le(a, b, env, g), ex.le(b, a, env, h))

# Array and heap intervals
# ------------------------
#
# Each block occupies one interval. Its header fields lie before the
# end, and shifting a field by the base preserves its strict upper bound.

def le.trim(+lo: Nat, +hi: Nat, +base: Nat, +end: Nat, order: Li.Le(lo, hi), h: Li.Le(Nat.add(hi, base), end)) ->
  Li.Le(Nat.add(lo, base), end):
  tr(Nat.add(lo, base), Nat.add(hi, base), end, le.right(lo, hi, base, order), h)

def le.skip(+offset: Nat, +gap: Nat, +base: Nat, +end: Nat, h: Li.Le(Nat.add(offset, Nat.add(gap, base)), end)) ->
  Li.Le(Nat.add(offset, base), end):
  tr(Nat.add(offset, base), Nat.add(offset, Nat.add(gap, base)), end,
    K.le.mono(offset, base, Nat.add(gap, base), le.up(gap, base)), h)

def le.regroup(+a: Nat, +b: Nat, +c: Nat, +end: Nat, h: Li.Le(Nat.add(Nat.add(a, b), c), end)) ->
  Li.Le(Nat.add(a, Nat.add(b, c)), end):
  %K.add.assoc(a, b, c) : Li.Le(_, end)
  h

def le.slide(+offset: Nat, +base: Nat, +i: Nat, +end: Nat, h: Li.Le(Nat.add(Nat.add(offset, base), i), end)) ->
  Li.Le(Nat.add(base, Nat.add(offset, i)), end):
  %K.add.swap(base, offset, i) : Li.Le(_, end)
  le.regroup(offset, base, i, end, h)

def le.inside(+i: Nat, +n: Nat, +base: Nat, +end: Nat, idx: Li.Le(1n+i, n), fits: Li.Le(Nat.add(n, base), end)) ->
  Li.Le(1n+Nat.add(i, base), end):
  le.trim(1n+i, n, base, end, idx, fits)

def le.cycle(+a: Nat, +b: Nat, h: Li.Le(1n+a, b), g: Li.Le(b, a)) -> Li.Le(1n, 0n):
  lin([a, b], C{1n}, C{0n}, [F{P{C{1n}, V{0n}}, V{1n}}, F{V{1n}, V{0n}}], (h, (g, Unit{})), {==})
