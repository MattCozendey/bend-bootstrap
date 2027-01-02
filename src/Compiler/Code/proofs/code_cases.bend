# The cases of Code (Shared/proofs/cases.bend). Made by its list of constructors
# ======================================================================

import Base
import ../../../Shared/proofs/cases.bend as Z
import ../../../Book/impl.bend as Bk
import ../impl.bend as Cd

# the numbers: 0 ret, 1 lit, 2 eval, 3 app, 4 apply, 5 call, 6 jump, 7 push, 8 tup, 9 con, 10 clo, 11 exp, 12 pap, 13 open, 14 split, 15 unpair, 16 data, 17 mat, 18 case, 19 rfl, 20 min, 21 cut, 22 more, 23 stuck
def Arm(i: Nat, P: Cd.Code -> Type) -> Type:
  match i:
    case 0n:
      @+a: Cd.Atom -> P(Cd.Code.ret{a})
    case 1n:
      @+v: Cd.Val -> P(Cd.Code.lit{v})
    case 2n:
      @+a: Cd.Atom -> P(Cd.Code.eval{a})
    case 3n:
      @+d: Bool -> @+f: Cd.Atom -> @+x: Cd.Atom -> P(Cd.Code.app{d, f, x})
    case 4n:
      @+t: Bool -> @+f: Cd.Atom -> @+p: Cd.Atom -> P(Cd.Code.apply{t, f, p})
    case 5n:
      @+k: List<&2, Word(8n)> -> @+as: List<&2, Cd.Atom> -> P(Cd.Code.call{k, as})
    case 6n:
      @+k: List<&2, Word(8n)> -> P(Cd.Code.jump{k})
    case 7n:
      @+f: Cd.Code -> @+as: List<&2, Cd.Atom> -> @+c: Cd.Code -> P(Cd.Code.push{f, as, c})
    case 8n:
      @+q: Bk.Quan -> @+a: Cd.Atom -> @+b: Cd.Atom -> @+c: Cd.Code -> P(Cd.Code.tup{q, a, b, c})
    case 9n:
      @+a: Cd.Atom -> @+b: Cd.Atom -> @+c: Cd.Code -> P(Cd.Code.con{a, b, c})
    case 10n:
      @+d: Bool -> @+f: Cd.Code -> @+as: List<&2, Cd.Atom> -> @+c: Cd.Code -> P(Cd.Code.clo{d, f, as, c})
    case 11n:
      @+f: Cd.Code -> @+as: List<&2, Cd.Atom> -> @+c: Cd.Code -> P(Cd.Code.exp{f, as, c})
    case 12n:
      @+k: List<&2, Word(8n)> -> @+d: Bool -> @+a: Cd.Atom -> @+c: Cd.Code -> P(Cd.Code.pap{k, d, a, c})
    case 13n:
      @+a: Cd.Atom -> @+c: Cd.Code -> P(Cd.Code.open{a, c})
    case 14n:
      @+d: Bool -> @+a: Cd.Atom -> @+c: Cd.Code -> P(Cd.Code.split{d, a, c})
    case 15n:
      @+a: Cd.Atom -> @+c: Cd.Code -> P(Cd.Code.unpair{a, c})
    case 16n:
      @+a: Cd.Atom -> @+c: Cd.Code -> P(Cd.Code.data{a, c})
    case 17n:
      @+a: Cd.Atom -> @+k: List<&2, Word(8n)> -> @+h: Cd.Code -> @+m: Cd.Code -> P(Cd.Code.mat{a, k, h, m})
    case 18n:
      @+a: Cd.Atom -> @+k: List<&2, Word(8n)> -> @+n: Nat -> @+h: Cd.Code -> @+m: Cd.Code -> P(Cd.Code.case{a, k, n, h, m})
    case 19n:
      @+a: Cd.Atom -> @+c: Cd.Code -> P(Cd.Code.rfl{a, c})
    case 20n:
      @+a: Cd.Atom -> @+b: Cd.Atom -> P(Cd.Code.min{a, b})
    case 21n:
      @+as: List<&2, Cd.Atom> -> @+c: Cd.Code -> P(Cd.Code.cut{as, c})
    case 22n:
      @+a: Cd.Atom -> @+h: Cd.Code -> @+m: Cd.Code -> P(Cd.Code.more{a, h, m})
    case 23n:
      P(Cd.Code.stuck{})
    case _:
      Unit

def same(i: Nat, -C: Type, c0: C) -> Arm(i, _ => C):
  match i:
    case 0n:
      _ => c0
    case 1n:
      _ => c0
    case 2n:
      _ => c0
    case 3n:
      _ => _ => _ => c0
    case 4n:
      _ => _ => _ => c0
    case 5n:
      _ => _ => c0
    case 6n:
      _ => c0
    case 7n:
      _ => _ => _ => c0
    case 8n:
      _ => _ => _ => _ => c0
    case 9n:
      _ => _ => _ => c0
    case 10n:
      _ => _ => _ => _ => c0
    case 11n:
      _ => _ => _ => c0
    case 12n:
      _ => _ => _ => _ => c0
    case 13n:
      _ => _ => c0
    case 14n:
      _ => _ => _ => c0
    case 15n:
      _ => _ => c0
    case 16n:
      _ => _ => c0
    case 17n:
      _ => _ => _ => _ => c0
    case 18n:
      _ => _ => _ => _ => _ => c0
    case 19n:
      _ => _ => c0
    case 20n:
      _ => _ => c0
    case 21n:
      _ => _ => c0
    case 22n:
      _ => _ => _ => c0
    case 23n:
      c0
    case 24n+_:
      Unit{}

def offs(m: Nat, +o: Z.Off, +ks: List<&2, Nat>, +i: Nat) -> Z.But(j => Arm(j, _ => @+h0: Z.Off.type(o) -> Empty), ks, i, m):
  match m:
    case 0n:
      Unit{}
    case 1n+p:
      (Z.hole(Z.has(ks, i), Arm(i, _ => @+h0: Z.Off.type(o) -> Empty), same(i, @+h0: Z.Off.type(o) -> Empty, h0 => Z.Off.not(o, h0))), offs(p, o, ks, 1n+i))

def sames(m: Nat, -C: Data, +c0: C, +ks: List<&2, Nat>, +i: Nat) -> Z.But(j => Arm(j, _ => C), ks, i, m):
  match m:
    case 0n:
      Unit{}
    case 1n+p:
      (Z.hole(Z.has(ks, i), Arm(i, _ => C), same(i, C, c0)), sames(p, C, c0, ks, 1n+i))

def lift(j: Nat, -H: Cd.Code -> Data, -G: Cd.Code -> Type, f0: Arm(j, v => @+h0: H(v) -> Empty)) -> Arm(j, v => @+h0: H(v) -> G(v)):
  match j:
    case 0n:
      +a => +h0 => Empty.absurd(G(Cd.Code.ret{a}), f0(a)(h0))
    case 1n:
      +v => +h0 => Empty.absurd(G(Cd.Code.lit{v}), f0(v)(h0))
    case 2n:
      +a => +h0 => Empty.absurd(G(Cd.Code.eval{a}), f0(a)(h0))
    case 3n:
      +d => +f => +x => +h0 => Empty.absurd(G(Cd.Code.app{d, f, x}), f0(d)(f)(x)(h0))
    case 4n:
      +t => +f => +p => +h0 => Empty.absurd(G(Cd.Code.apply{t, f, p}), f0(t)(f)(p)(h0))
    case 5n:
      +k => +as => +h0 => Empty.absurd(G(Cd.Code.call{k, as}), f0(k)(as)(h0))
    case 6n:
      +k => +h0 => Empty.absurd(G(Cd.Code.jump{k}), f0(k)(h0))
    case 7n:
      +f => +as => +c => +h0 => Empty.absurd(G(Cd.Code.push{f, as, c}), f0(f)(as)(c)(h0))
    case 8n:
      +q => +a => +b => +c => +h0 => Empty.absurd(G(Cd.Code.tup{q, a, b, c}), f0(q)(a)(b)(c)(h0))
    case 9n:
      +a => +b => +c => +h0 => Empty.absurd(G(Cd.Code.con{a, b, c}), f0(a)(b)(c)(h0))
    case 10n:
      +d => +f => +as => +c => +h0 => Empty.absurd(G(Cd.Code.clo{d, f, as, c}), f0(d)(f)(as)(c)(h0))
    case 11n:
      +f => +as => +c => +h0 => Empty.absurd(G(Cd.Code.exp{f, as, c}), f0(f)(as)(c)(h0))
    case 12n:
      +k => +d => +a => +c => +h0 => Empty.absurd(G(Cd.Code.pap{k, d, a, c}), f0(k)(d)(a)(c)(h0))
    case 13n:
      +a => +c => +h0 => Empty.absurd(G(Cd.Code.open{a, c}), f0(a)(c)(h0))
    case 14n:
      +d => +a => +c => +h0 => Empty.absurd(G(Cd.Code.split{d, a, c}), f0(d)(a)(c)(h0))
    case 15n:
      +a => +c => +h0 => Empty.absurd(G(Cd.Code.unpair{a, c}), f0(a)(c)(h0))
    case 16n:
      +a => +c => +h0 => Empty.absurd(G(Cd.Code.data{a, c}), f0(a)(c)(h0))
    case 17n:
      +a => +k => +h => +m => +h0 => Empty.absurd(G(Cd.Code.mat{a, k, h, m}), f0(a)(k)(h)(m)(h0))
    case 18n:
      +a => +k => +n => +h => +m => +h0 => Empty.absurd(G(Cd.Code.case{a, k, n, h, m}), f0(a)(k)(n)(h)(m)(h0))
    case 19n:
      +a => +c => +h0 => Empty.absurd(G(Cd.Code.rfl{a, c}), f0(a)(c)(h0))
    case 20n:
      +a => +b => +h0 => Empty.absurd(G(Cd.Code.min{a, b}), f0(a)(b)(h0))
    case 21n:
      +as => +c => +h0 => Empty.absurd(G(Cd.Code.cut{as, c}), f0(as)(c)(h0))
    case 22n:
      +a => +h => +m => +h0 => Empty.absurd(G(Cd.Code.more{a, h, m}), f0(a)(h)(m)(h0))
    case 23n:
      h0 => Empty.absurd(G(Cd.Code.stuck{}), f0(h0))
    case 24n+_:
      Unit{}

def arm(j: Nat, -P: Cd.Code -> Type, -B: Nat -> Type, f0: @+j: Nat -> B(j) -> Arm(j, P), +ks: List<&2, Nat>, rest: Z.But(B, ks, 0n, 24n), arms: Z.Arms(j => Arm(j, P), ks)) -> Z.Nth(24n, j, j => Arm(j, P), 0n):
  Z.arm(24n, j, j => Arm(j, P), B, ks, f0, 0n, rest, arms)

def all(v: Cd.Code, -P: Cd.Code -> Type, -B: Nat -> Type, f0: @+j: Nat -> B(j) -> Arm(j, P), +ks: List<&2, Nat>, rest: Z.But(B, ks, 0n, 24n), arms: Z.Arms(j => Arm(j, P), ks)) -> P(v):
  match v:
    case Cd.Code.ret{+a}:
      arm(0n, P, B, f0, ks, rest, arms)(a)
    case Cd.Code.lit{+v}:
      arm(1n, P, B, f0, ks, rest, arms)(v)
    case Cd.Code.eval{+a}:
      arm(2n, P, B, f0, ks, rest, arms)(a)
    case Cd.Code.app{+d, +f, +x}:
      arm(3n, P, B, f0, ks, rest, arms)(d)(f)(x)
    case Cd.Code.apply{+t, +f, +p}:
      arm(4n, P, B, f0, ks, rest, arms)(t)(f)(p)
    case Cd.Code.call{+k, +as}:
      arm(5n, P, B, f0, ks, rest, arms)(k)(as)
    case Cd.Code.jump{+k}:
      arm(6n, P, B, f0, ks, rest, arms)(k)
    case Cd.Code.push{+f, +as, +c}:
      arm(7n, P, B, f0, ks, rest, arms)(f)(as)(c)
    case Cd.Code.tup{+q, +a, +b, +c}:
      arm(8n, P, B, f0, ks, rest, arms)(q)(a)(b)(c)
    case Cd.Code.con{+a, +b, +c}:
      arm(9n, P, B, f0, ks, rest, arms)(a)(b)(c)
    case Cd.Code.clo{+d, +f, +as, +c}:
      arm(10n, P, B, f0, ks, rest, arms)(d)(f)(as)(c)
    case Cd.Code.exp{+f, +as, +c}:
      arm(11n, P, B, f0, ks, rest, arms)(f)(as)(c)
    case Cd.Code.pap{+k, +d, +a, +c}:
      arm(12n, P, B, f0, ks, rest, arms)(k)(d)(a)(c)
    case Cd.Code.open{+a, +c}:
      arm(13n, P, B, f0, ks, rest, arms)(a)(c)
    case Cd.Code.split{+d, +a, +c}:
      arm(14n, P, B, f0, ks, rest, arms)(d)(a)(c)
    case Cd.Code.unpair{+a, +c}:
      arm(15n, P, B, f0, ks, rest, arms)(a)(c)
    case Cd.Code.data{+a, +c}:
      arm(16n, P, B, f0, ks, rest, arms)(a)(c)
    case Cd.Code.mat{+a, +k, +h, +m}:
      arm(17n, P, B, f0, ks, rest, arms)(a)(k)(h)(m)
    case Cd.Code.case{+a, +k, +n, +h, +m}:
      arm(18n, P, B, f0, ks, rest, arms)(a)(k)(n)(h)(m)
    case Cd.Code.rfl{+a, +c}:
      arm(19n, P, B, f0, ks, rest, arms)(a)(c)
    case Cd.Code.min{+a, +b}:
      arm(20n, P, B, f0, ks, rest, arms)(a)(b)
    case Cd.Code.cut{+as, +c}:
      arm(21n, P, B, f0, ks, rest, arms)(as)(c)
    case Cd.Code.more{+a, +h, +m}:
      arm(22n, P, B, f0, ks, rest, arms)(a)(h)(m)
    case Cd.Code.stuck{}:
      arm(23n, P, B, f0, ks, rest, arms)

# v is a constructor of ks, by h0: for the others, h0 is no more than a premise that cannot be
def only(+v: Cd.Code, -H: Cd.Code -> Data, -G: Cd.Code -> Type, +ks: List<&2, Nat>, rest: Z.But(j => Arm(j, w => @+h0: H(w) -> Empty), ks, 0n, 24n), arms: Z.Arms(j => Arm(j, w => @+h0: H(w) -> G(w)), ks), +h: H(v)) -> G(v):
  all(v, w => @+h0: H(w) -> G(w), j => Arm(j, w => @+h0: H(w) -> Empty), j => x => lift(j, H, G, x), ks, rest, arms)(h)

def off(+o: Z.Off, +ks: List<&2, Nat>) -> Z.But(j => Arm(j, _ => @+h0: Z.Off.type(o) -> Empty), ks, 0n, 24n):
  offs(24n, o, ks, 0n)

# P(v), where c0 proves it for each constructor that is not of ks
def rest(+v: Cd.Code, -P: Cd.Code -> Type, +ks: List<&2, Nat>, rest: Z.But(j => Arm(j, P), ks, 0n, 24n), arms: Z.Arms(j => Arm(j, P), ks)) -> P(v):
  all(v, P, j => Arm(j, P), _ => x => x, ks, rest, arms)

def one(-C: Data, +c0: C, +ks: List<&2, Nat>) -> Z.But(j => Arm(j, _ => C), ks, 0n, 24n):
  sames(24n, C, c0, ks, 0n)

# a test t is sound for the constructor a, of the number k, when it is for the two of them
def eq(-t: Cd.Code -> Cd.Code -> Bool, +a: Cd.Code, +k: Nat, +b: Cd.Code, rest: Z.But(j => Arm(j, w => @+h0: {t(a, w) == True{} : Bool} -> Empty), [k], 0n, 24n), arm: Arm(k, w => @+h0: {t(a, w) == True{} : Bool} -> {a == w : Cd.Code}), +h: {t(a, b) == True{} : Bool}) -> {a == b : Cd.Code}:
  only(b, w => {t(a, w) == True{} : Bool}, w => {a == w : Cd.Code}, [k], rest, (arm, Unit{}), h)
