# The cases of Code (Shared/proofs/cases.bend). Made by its list of constructors
# ======================================================================

import Base
import ../../../Shared/proofs/cases.bend as Z
import ../../Native/impl.bend as Nt
import ../impl.bend as Fl

# the numbers: 0 op, 1 push, 2 open, 3 split, 4 unpair, 5 pair, 6 data, 7 rfl, 8 mat, 9 norm, 10 arm, 11 more, 12 num, 13 test, 14 len, 15 at, 16 put, 17 ret, 18 eval, 19 app, 20 apply, 21 jump, 22 min, 23 stuck
def Arm(i: Nat, P: Fl.Code -> Type) -> Type:
  match i:
    case 0n:
      @+o: Fl.Op -> @+c: Fl.Code -> P(Fl.Code.op{o, c})
    case 1n:
      @+f: Nt.Fn -> @+as: List<&2, Fl.Atom> -> @+c: Fl.Code -> P(Fl.Code.push{f, as, c})
    case 2n:
      @+a: Fl.Atom -> @+c: Fl.Code -> P(Fl.Code.open{a, c})
    case 3n:
      @+d: Bool -> @+a: Fl.Atom -> @+c: Fl.Code -> P(Fl.Code.split{d, a, c})
    case 4n:
      @+a: Fl.Atom -> @+c: Fl.Code -> P(Fl.Code.unpair{a, c})
    case 5n:
      @+d: Bool -> @+a: Fl.Atom -> @+c: Fl.Code -> P(Fl.Code.pair{d, a, c})
    case 6n:
      @+a: Fl.Atom -> @+c: Fl.Code -> P(Fl.Code.data{a, c})
    case 7n:
      @+a: Fl.Atom -> @+c: Fl.Code -> P(Fl.Code.rfl{a, c})
    case 8n:
      @+a: Fl.Atom -> @+k: List<&2, Word(8n)> -> @+h: Fl.Code -> @+m: Fl.Code -> P(Fl.Code.mat{a, k, h, m})
    case 9n:
      @+a: Fl.Atom -> @+c: Fl.Code -> P(Fl.Code.norm{a, c})
    case 10n:
      @+a: Fl.Atom -> @+k: List<&2, Word(8n)> -> @+n: Nat -> @+h: Fl.Code -> @+o: Fl.Code -> @+m: Fl.Code -> P(Fl.Code.arm{a, k, n, h, o, m})
    case 11n:
      @+a: Fl.Atom -> @+h: Fl.Code -> @+m: Fl.Code -> P(Fl.Code.more{a, h, m})
    case 12n:
      @+t: Nt.Num -> @+a: Fl.Atom -> @+h: Fl.Code -> @+m: Fl.Code -> P(Fl.Code.num{t, a, h, m})
    case 13n:
      @+r: Nt.Rel -> @+a: Fl.Atom -> @+b: Fl.Atom -> @+h: Fl.Code -> @+m: Fl.Code -> P(Fl.Code.test{r, a, b, h, m})
    case 14n:
      @+a: Fl.Atom -> @+h: Fl.Code -> @+m: Fl.Code -> P(Fl.Code.len{a, h, m})
    case 15n:
      @+a: Fl.Atom -> @+n: Fl.Atom -> @+i: Fl.Atom -> @+h: Fl.Code -> @+m: Fl.Code -> P(Fl.Code.at{a, n, i, h, m})
    case 16n:
      @+a: Fl.Atom -> @+n: Fl.Atom -> @+i: Fl.Atom -> @+x: Fl.Atom -> @+h: Fl.Code -> @+m: Fl.Code -> P(Fl.Code.put{a, n, i, x, h, m})
    case 17n:
      @+a: Fl.Atom -> P(Fl.Code.ret{a})
    case 18n:
      @+a: Fl.Atom -> P(Fl.Code.eval{a})
    case 19n:
      @+d: Bool -> @+f: Fl.Atom -> @+x: Fl.Atom -> P(Fl.Code.app{d, f, x})
    case 20n:
      @+t: Bool -> @+f: Fl.Atom -> @+p: Fl.Atom -> P(Fl.Code.apply{t, f, p})
    case 21n:
      @+f: Nt.Fn -> @+as: List<&2, Fl.Atom> -> P(Fl.Code.jump{f, as})
    case 22n:
      @+a: Fl.Atom -> @+b: Fl.Atom -> P(Fl.Code.min{a, b})
    case 23n:
      P(Fl.Code.stuck{})
    case _:
      Unit

def same(i: Nat, -C: Type, c0: C) -> Arm(i, _ => C):
  match i:
    case 0n:
      _ => _ => c0
    case 1n:
      _ => _ => _ => c0
    case 2n:
      _ => _ => c0
    case 3n:
      _ => _ => _ => c0
    case 4n:
      _ => _ => c0
    case 5n:
      _ => _ => _ => c0
    case 6n:
      _ => _ => c0
    case 7n:
      _ => _ => c0
    case 8n:
      _ => _ => _ => _ => c0
    case 9n:
      _ => _ => c0
    case 10n:
      _ => _ => _ => _ => _ => _ => c0
    case 11n:
      _ => _ => _ => c0
    case 12n:
      _ => _ => _ => _ => c0
    case 13n:
      _ => _ => _ => _ => _ => c0
    case 14n:
      _ => _ => _ => c0
    case 15n:
      _ => _ => _ => _ => _ => c0
    case 16n:
      _ => _ => _ => _ => _ => _ => c0
    case 17n:
      _ => c0
    case 18n:
      _ => c0
    case 19n:
      _ => _ => _ => c0
    case 20n:
      _ => _ => _ => c0
    case 21n:
      _ => _ => c0
    case 22n:
      _ => _ => c0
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

def lift(j: Nat, -H: Fl.Code -> Data, -G: Fl.Code -> Type, f0: Arm(j, v => @+h0: H(v) -> Empty)) -> Arm(j, v => @+h0: H(v) -> G(v)):
  match j:
    case 0n:
      +o => +c => +h0 => Empty.absurd(G(Fl.Code.op{o, c}), f0(o)(c)(h0))
    case 1n:
      +f => +as => +c => +h0 => Empty.absurd(G(Fl.Code.push{f, as, c}), f0(f)(as)(c)(h0))
    case 2n:
      +a => +c => +h0 => Empty.absurd(G(Fl.Code.open{a, c}), f0(a)(c)(h0))
    case 3n:
      +d => +a => +c => +h0 => Empty.absurd(G(Fl.Code.split{d, a, c}), f0(d)(a)(c)(h0))
    case 4n:
      +a => +c => +h0 => Empty.absurd(G(Fl.Code.unpair{a, c}), f0(a)(c)(h0))
    case 5n:
      +d => +a => +c => +h0 => Empty.absurd(G(Fl.Code.pair{d, a, c}), f0(d)(a)(c)(h0))
    case 6n:
      +a => +c => +h0 => Empty.absurd(G(Fl.Code.data{a, c}), f0(a)(c)(h0))
    case 7n:
      +a => +c => +h0 => Empty.absurd(G(Fl.Code.rfl{a, c}), f0(a)(c)(h0))
    case 8n:
      +a => +k => +h => +m => +h0 => Empty.absurd(G(Fl.Code.mat{a, k, h, m}), f0(a)(k)(h)(m)(h0))
    case 9n:
      +a => +c => +h0 => Empty.absurd(G(Fl.Code.norm{a, c}), f0(a)(c)(h0))
    case 10n:
      +a => +k => +n => +h => +o => +m => +h0 => Empty.absurd(G(Fl.Code.arm{a, k, n, h, o, m}), f0(a)(k)(n)(h)(o)(m)(h0))
    case 11n:
      +a => +h => +m => +h0 => Empty.absurd(G(Fl.Code.more{a, h, m}), f0(a)(h)(m)(h0))
    case 12n:
      +t => +a => +h => +m => +h0 => Empty.absurd(G(Fl.Code.num{t, a, h, m}), f0(t)(a)(h)(m)(h0))
    case 13n:
      +r => +a => +b => +h => +m => +h0 => Empty.absurd(G(Fl.Code.test{r, a, b, h, m}), f0(r)(a)(b)(h)(m)(h0))
    case 14n:
      +a => +h => +m => +h0 => Empty.absurd(G(Fl.Code.len{a, h, m}), f0(a)(h)(m)(h0))
    case 15n:
      +a => +n => +i => +h => +m => +h0 => Empty.absurd(G(Fl.Code.at{a, n, i, h, m}), f0(a)(n)(i)(h)(m)(h0))
    case 16n:
      +a => +n => +i => +x => +h => +m => +h0 => Empty.absurd(G(Fl.Code.put{a, n, i, x, h, m}), f0(a)(n)(i)(x)(h)(m)(h0))
    case 17n:
      +a => +h0 => Empty.absurd(G(Fl.Code.ret{a}), f0(a)(h0))
    case 18n:
      +a => +h0 => Empty.absurd(G(Fl.Code.eval{a}), f0(a)(h0))
    case 19n:
      +d => +f => +x => +h0 => Empty.absurd(G(Fl.Code.app{d, f, x}), f0(d)(f)(x)(h0))
    case 20n:
      +t => +f => +p => +h0 => Empty.absurd(G(Fl.Code.apply{t, f, p}), f0(t)(f)(p)(h0))
    case 21n:
      +f => +as => +h0 => Empty.absurd(G(Fl.Code.jump{f, as}), f0(f)(as)(h0))
    case 22n:
      +a => +b => +h0 => Empty.absurd(G(Fl.Code.min{a, b}), f0(a)(b)(h0))
    case 23n:
      h0 => Empty.absurd(G(Fl.Code.stuck{}), f0(h0))
    case 24n+_:
      Unit{}

def arm(j: Nat, -P: Fl.Code -> Type, -B: Nat -> Type, f0: @+j: Nat -> B(j) -> Arm(j, P), +ks: List<&2, Nat>, rest: Z.But(B, ks, 0n, 24n), arms: Z.Arms(j => Arm(j, P), ks)) -> Z.Nth(24n, j, j => Arm(j, P), 0n):
  Z.arm(24n, j, j => Arm(j, P), B, ks, f0, 0n, rest, arms)

def all(v: Fl.Code, -P: Fl.Code -> Type, -B: Nat -> Type, f0: @+j: Nat -> B(j) -> Arm(j, P), +ks: List<&2, Nat>, rest: Z.But(B, ks, 0n, 24n), arms: Z.Arms(j => Arm(j, P), ks)) -> P(v):
  match v:
    case Fl.Code.op{+o, +c}:
      arm(0n, P, B, f0, ks, rest, arms)(o)(c)
    case Fl.Code.push{+f, +as, +c}:
      arm(1n, P, B, f0, ks, rest, arms)(f)(as)(c)
    case Fl.Code.open{+a, +c}:
      arm(2n, P, B, f0, ks, rest, arms)(a)(c)
    case Fl.Code.split{+d, +a, +c}:
      arm(3n, P, B, f0, ks, rest, arms)(d)(a)(c)
    case Fl.Code.unpair{+a, +c}:
      arm(4n, P, B, f0, ks, rest, arms)(a)(c)
    case Fl.Code.pair{+d, +a, +c}:
      arm(5n, P, B, f0, ks, rest, arms)(d)(a)(c)
    case Fl.Code.data{+a, +c}:
      arm(6n, P, B, f0, ks, rest, arms)(a)(c)
    case Fl.Code.rfl{+a, +c}:
      arm(7n, P, B, f0, ks, rest, arms)(a)(c)
    case Fl.Code.mat{+a, +k, +h, +m}:
      arm(8n, P, B, f0, ks, rest, arms)(a)(k)(h)(m)
    case Fl.Code.norm{+a, +c}:
      arm(9n, P, B, f0, ks, rest, arms)(a)(c)
    case Fl.Code.arm{+a, +k, +n, +h, +o, +m}:
      arm(10n, P, B, f0, ks, rest, arms)(a)(k)(n)(h)(o)(m)
    case Fl.Code.more{+a, +h, +m}:
      arm(11n, P, B, f0, ks, rest, arms)(a)(h)(m)
    case Fl.Code.num{+t, +a, +h, +m}:
      arm(12n, P, B, f0, ks, rest, arms)(t)(a)(h)(m)
    case Fl.Code.test{+r, +a, +b, +h, +m}:
      arm(13n, P, B, f0, ks, rest, arms)(r)(a)(b)(h)(m)
    case Fl.Code.len{+a, +h, +m}:
      arm(14n, P, B, f0, ks, rest, arms)(a)(h)(m)
    case Fl.Code.at{+a, +n, +i, +h, +m}:
      arm(15n, P, B, f0, ks, rest, arms)(a)(n)(i)(h)(m)
    case Fl.Code.put{+a, +n, +i, +x, +h, +m}:
      arm(16n, P, B, f0, ks, rest, arms)(a)(n)(i)(x)(h)(m)
    case Fl.Code.ret{+a}:
      arm(17n, P, B, f0, ks, rest, arms)(a)
    case Fl.Code.eval{+a}:
      arm(18n, P, B, f0, ks, rest, arms)(a)
    case Fl.Code.app{+d, +f, +x}:
      arm(19n, P, B, f0, ks, rest, arms)(d)(f)(x)
    case Fl.Code.apply{+t, +f, +p}:
      arm(20n, P, B, f0, ks, rest, arms)(t)(f)(p)
    case Fl.Code.jump{+f, +as}:
      arm(21n, P, B, f0, ks, rest, arms)(f)(as)
    case Fl.Code.min{+a, +b}:
      arm(22n, P, B, f0, ks, rest, arms)(a)(b)
    case Fl.Code.stuck{}:
      arm(23n, P, B, f0, ks, rest, arms)

# v is a constructor of ks, by h0: for the others, h0 is no more than a premise that cannot be
def only(+v: Fl.Code, -H: Fl.Code -> Data, -G: Fl.Code -> Type, +ks: List<&2, Nat>, rest: Z.But(j => Arm(j, w => @+h0: H(w) -> Empty), ks, 0n, 24n), arms: Z.Arms(j => Arm(j, w => @+h0: H(w) -> G(w)), ks), +h: H(v)) -> G(v):
  all(v, w => @+h0: H(w) -> G(w), j => Arm(j, w => @+h0: H(w) -> Empty), j => x => lift(j, H, G, x), ks, rest, arms)(h)

def off(+o: Z.Off, +ks: List<&2, Nat>) -> Z.But(j => Arm(j, _ => @+h0: Z.Off.type(o) -> Empty), ks, 0n, 24n):
  offs(24n, o, ks, 0n)

# P(v), where c0 proves it for each constructor that is not of ks
def rest(+v: Fl.Code, -P: Fl.Code -> Type, +ks: List<&2, Nat>, rest: Z.But(j => Arm(j, P), ks, 0n, 24n), arms: Z.Arms(j => Arm(j, P), ks)) -> P(v):
  all(v, P, j => Arm(j, P), _ => x => x, ks, rest, arms)

def one(-C: Data, +c0: C, +ks: List<&2, Nat>) -> Z.But(j => Arm(j, _ => C), ks, 0n, 24n):
  sames(24n, C, c0, ks, 0n)
