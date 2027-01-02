# The cases of Val (Shared/proofs/cases.bend). Made by its list of constructors
# =====================================================================

import Base
import ../../../Shared/proofs/cases.bend as Z
import ../../../Book/impl.bend as Bk
import ../../Native/impl.bend as Nt
import ../impl.bend as Fl

# the numbers: 0 lab, 1 rfl, 2 opq, 3 tup, 4 ctor, 5 nat, 6 u32, 7 word, 8 odd, 9 fun, 10 exp, 11 nil, 12 con
def Arm(i: Nat, P: Fl.Val -> Type) -> Type:
  match i:
    case 0n:
      @+k: List<&2, Word(8n)> -> P(Fl.Val.lab{k})
    case 1n:
      P(Fl.Val.rfl{})
    case 2n:
      P(Fl.Val.opq{})
    case 3n:
      @+q: Bk.Quan -> @+a: Fl.Val -> @+b: Fl.Val -> P(Fl.Val.tup{q, a, b})
    case 4n:
      @+k: List<&2, Word(8n)> -> @+vs: Fl.Val -> P(Fl.Val.ctor{k, vs})
    case 5n:
      @+n: Nat -> P(Fl.Val.nat{n})
    case 6n:
      @+x: U32 -> P(Fl.Val.u32{x})
    case 7n:
      @+n: Nat -> @+w: Word(n) -> P(Fl.Val.word{n, w})
    case 8n:
      @+k: List<&2, Word(8n)> -> P(Fl.Val.odd{k})
    case 9n:
      @+f: Nt.Fn -> @+vs: Fl.Val -> P(Fl.Val.fun{f, vs})
    case 10n:
      @+f: Nt.Fn -> @+vs: Fl.Val -> P(Fl.Val.exp{f, vs})
    case 11n:
      P(Fl.Val.nil{})
    case 12n:
      @+a: Fl.Val -> @+b: Fl.Val -> P(Fl.Val.con{a, b})
    case _:
      Unit

def same(i: Nat, -C: Type, c0: C) -> Arm(i, _ => C):
  match i:
    case 0n:
      _ => c0
    case 1n:
      c0
    case 2n:
      c0
    case 3n:
      _ => _ => _ => c0
    case 4n:
      _ => _ => c0
    case 5n:
      _ => c0
    case 6n:
      _ => c0
    case 7n:
      _ => _ => c0
    case 8n:
      _ => c0
    case 9n:
      _ => _ => c0
    case 10n:
      _ => _ => c0
    case 11n:
      c0
    case 12n:
      _ => _ => c0
    case 13n+_:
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

def lift(j: Nat, -H: Fl.Val -> Data, -G: Fl.Val -> Type, f0: Arm(j, v => @+h0: H(v) -> Empty)) -> Arm(j, v => @+h0: H(v) -> G(v)):
  match j:
    case 0n:
      +k => +h0 => Empty.absurd(G(Fl.Val.lab{k}), f0(k)(h0))
    case 1n:
      +h0 => Empty.absurd(G(Fl.Val.rfl{}), f0(h0))
    case 2n:
      +h0 => Empty.absurd(G(Fl.Val.opq{}), f0(h0))
    case 3n:
      +q => +a => +b => +h0 => Empty.absurd(G(Fl.Val.tup{q, a, b}), f0(q)(a)(b)(h0))
    case 4n:
      +k => +vs => +h0 => Empty.absurd(G(Fl.Val.ctor{k, vs}), f0(k)(vs)(h0))
    case 5n:
      +n => +h0 => Empty.absurd(G(Fl.Val.nat{n}), f0(n)(h0))
    case 6n:
      +x => +h0 => Empty.absurd(G(Fl.Val.u32{x}), f0(x)(h0))
    case 7n:
      +n => +w => +h0 => Empty.absurd(G(Fl.Val.word{n, w}), f0(n)(w)(h0))
    case 8n:
      +k => +h0 => Empty.absurd(G(Fl.Val.odd{k}), f0(k)(h0))
    case 9n:
      +f => +vs => +h0 => Empty.absurd(G(Fl.Val.fun{f, vs}), f0(f)(vs)(h0))
    case 10n:
      +f => +vs => +h0 => Empty.absurd(G(Fl.Val.exp{f, vs}), f0(f)(vs)(h0))
    case 11n:
      +h0 => Empty.absurd(G(Fl.Val.nil{}), f0(h0))
    case 12n:
      +a => +b => h0 => Empty.absurd(G(Fl.Val.con{a, b}), f0(a)(b)(h0))
    case 13n+_:
      Unit{}

def arm(j: Nat, -P: Fl.Val -> Type, -B: Nat -> Type, f0: @+j: Nat -> B(j) -> Arm(j, P), +ks: List<&2, Nat>, rest: Z.But(B, ks, 0n, 13n), arms: Z.Arms(j => Arm(j, P), ks)) -> Z.Nth(13n, j, j => Arm(j, P), 0n):
  Z.arm(13n, j, j => Arm(j, P), B, ks, f0, 0n, rest, arms)

def all(v: Fl.Val, -P: Fl.Val -> Type, -B: Nat -> Type, f0: @+j: Nat -> B(j) -> Arm(j, P), +ks: List<&2, Nat>, rest: Z.But(B, ks, 0n, 13n), arms: Z.Arms(j => Arm(j, P), ks)) -> P(v):
  match v:
    case Fl.Val.lab{+k}:
      arm(0n, P, B, f0, ks, rest, arms)(k)
    case Fl.Val.rfl{}:
      arm(1n, P, B, f0, ks, rest, arms)
    case Fl.Val.opq{}:
      arm(2n, P, B, f0, ks, rest, arms)
    case Fl.Val.tup{+q, +a, +b}:
      arm(3n, P, B, f0, ks, rest, arms)(q)(a)(b)
    case Fl.Val.ctor{+k, +vs}:
      arm(4n, P, B, f0, ks, rest, arms)(k)(vs)
    case Fl.Val.nat{+n}:
      arm(5n, P, B, f0, ks, rest, arms)(n)
    case Fl.Val.u32{+x}:
      arm(6n, P, B, f0, ks, rest, arms)(x)
    case Fl.Val.word{+n, +w}:
      arm(7n, P, B, f0, ks, rest, arms)(n)(w)
    case Fl.Val.odd{+k}:
      arm(8n, P, B, f0, ks, rest, arms)(k)
    case Fl.Val.fun{+f, +vs}:
      arm(9n, P, B, f0, ks, rest, arms)(f)(vs)
    case Fl.Val.exp{+f, +vs}:
      arm(10n, P, B, f0, ks, rest, arms)(f)(vs)
    case Fl.Val.nil{}:
      arm(11n, P, B, f0, ks, rest, arms)
    case Fl.Val.con{+a, +b}:
      arm(12n, P, B, f0, ks, rest, arms)(a)(b)

# v is a constructor of ks, by h0: for the others, h0 is no more than a premise that cannot be
def only(+v: Fl.Val, -H: Fl.Val -> Data, -G: Fl.Val -> Type, +ks: List<&2, Nat>, rest: Z.But(j => Arm(j, w => @+h0: H(w) -> Empty), ks, 0n, 13n), arms: Z.Arms(j => Arm(j, w => @+h0: H(w) -> G(w)), ks), +h: H(v)) -> G(v):
  all(v, w => @+h0: H(w) -> G(w), j => Arm(j, w => @+h0: H(w) -> Empty), j => x => lift(j, H, G, x), ks, rest, arms)(h)

def off(+o: Z.Off, +ks: List<&2, Nat>) -> Z.But(j => Arm(j, _ => @+h0: Z.Off.type(o) -> Empty), ks, 0n, 13n):
  offs(13n, o, ks, 0n)

# P(v), where c0 proves it for each constructor that is not of ks
def rest(+v: Fl.Val, -P: Fl.Val -> Type, +ks: List<&2, Nat>, rest: Z.But(j => Arm(j, P), ks, 0n, 13n), arms: Z.Arms(j => Arm(j, P), ks)) -> P(v):
  all(v, P, j => Arm(j, P), _ => x => x, ks, rest, arms)

def one(-C: Data, +c0: C, +ks: List<&2, Nat>) -> Z.But(j => Arm(j, _ => C), ks, 0n, 13n):
  sames(13n, C, c0, ks, 0n)

# a test t is sound for the constructor a, of the number k, when it is for the two of them
def eq(-t: Fl.Val -> Fl.Val -> Bool, +a: Fl.Val, +k: Nat, +b: Fl.Val, rest: Z.But(j => Arm(j, w => @+h0: {t(a, w) == True{} : Bool} -> Empty), [k], 0n, 13n), arm: Arm(k, w => @+h0: {t(a, w) == True{} : Bool} -> {a == w : Fl.Val}), +h: {t(a, b) == True{} : Bool}) -> {a == b : Fl.Val}:
  only(b, w => {t(a, w) == True{} : Bool}, w => {a == w : Fl.Val}, [k], rest, (arm, Unit{}), h)
