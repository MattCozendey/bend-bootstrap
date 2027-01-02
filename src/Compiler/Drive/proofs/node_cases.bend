# The cases of Node (Shared/proofs/cases.bend). Made by its list of constructors
# ======================================================================

import Base
import ../../../Shared/proofs/cases.bend as Z
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../../Native/impl.bend as Nt
import ../impl.bend as Dr

# the numbers: 0 any, 1 tup, 2 row, 3 ctor, 4 norm, 5 view, 6 two, 7 fun, 8 pap, 9 exp, 10 part, 11 rest, 12 tail, 13 open, 14 prim, 15 pick
def Arm(i: Nat, P: Dr.Node -> Type) -> Type:
  match i:
    case 0n:
      P(Dr.Node.any{})
    case 1n:
      @+q: Bk.Quan -> @+a: Dr.Sym -> @+b: Dr.Sym -> P(Dr.Node.tup{q, a, b})
    case 2n:
      @+as: List<&2, Dr.Sym> -> P(Dr.Node.row{as})
    case 3n:
      @+k: List<&2, Word(8n)> -> @+as: List<&2, Dr.Sym> -> P(Dr.Node.ctor{k, as})
    case 4n:
      @+a: Fl.Atom -> P(Dr.Node.norm{a})
    case 5n:
      @+k: List<&2, Word(8n)> -> @+as: List<&2, Dr.Sym> -> P(Dr.Node.view{k, as})
    case 6n:
      @+l: Dr.Sym -> @+a: Dr.Sym -> @+b: Dr.Sym -> P(Dr.Node.two{l, a, b})
    case 7n:
      @+d: Bool -> @+f: Cd.Code -> @+vs: List<&2, Dr.Sym> -> P(Dr.Node.fun{d, f, vs})
    case 8n:
      @+k: List<&2, Word(8n)> -> @+d: Bool -> @+p: Dr.Sym -> P(Dr.Node.pap{k, d, p})
    case 9n:
      @+f: Cd.Code -> @+vs: List<&2, Dr.Sym> -> P(Dr.Node.exp{f, vs})
    case 10n:
      @+x: Dr.Sym -> @+fst: Bool -> @+j: Maybe<&2, Nat> -> P(Dr.Node.part{x, fst, j})
    case 11n:
      @+x: Dr.Sym -> @+i: Nat -> P(Dr.Node.rest{x, i})
    case 12n:
      @+x: Dr.Sym -> @+i: Nat -> @+as: List<&2, Dr.Sym> -> P(Dr.Node.tail{x, i, as})
    case 13n:
      @+i: Nat -> P(Dr.Node.open{i})
    case 14n:
      @+p: Nt.Prim -> @+a: Dr.Sym -> @+b: Dr.Sym -> P(Dr.Node.prim{p, a, b})
    case 15n:
      @+r: Nt.Rel -> @+a: Dr.Sym -> @+b: Dr.Sym -> @+x: Dr.Sym -> @+y: Dr.Sym -> P(Dr.Node.pick{r, a, b, x, y})
    case _:
      Unit

def same(i: Nat, -C: Type, c0: C) -> Arm(i, _ => C):
  match i:
    case 0n:
      c0
    case 1n:
      _ => _ => _ => c0
    case 2n:
      _ => c0
    case 3n:
      _ => _ => c0
    case 4n:
      _ => c0
    case 5n:
      _ => _ => c0
    case 6n:
      _ => _ => _ => c0
    case 7n:
      _ => _ => _ => c0
    case 8n:
      _ => _ => _ => c0
    case 9n:
      _ => _ => c0
    case 10n:
      _ => _ => _ => c0
    case 11n:
      _ => _ => c0
    case 12n:
      _ => _ => _ => c0
    case 13n:
      _ => c0
    case 14n:
      _ => _ => _ => c0
    case 15n:
      _ => _ => _ => _ => _ => c0
    case 16n+_:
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

def lift(j: Nat, -H: Dr.Node -> Data, -G: Dr.Node -> Type, f0: Arm(j, v => @+h0: H(v) -> Empty)) -> Arm(j, v => @+h0: H(v) -> G(v)):
  match j:
    case 0n:
      +h0 => Empty.absurd(G(Dr.Node.any{}), f0(h0))
    case 1n:
      +q => +a => +b => +h0 => Empty.absurd(G(Dr.Node.tup{q, a, b}), f0(q)(a)(b)(h0))
    case 2n:
      +as => +h0 => Empty.absurd(G(Dr.Node.row{as}), f0(as)(h0))
    case 3n:
      +k => +as => +h0 => Empty.absurd(G(Dr.Node.ctor{k, as}), f0(k)(as)(h0))
    case 4n:
      +a => +h0 => Empty.absurd(G(Dr.Node.norm{a}), f0(a)(h0))
    case 5n:
      +k => +as => +h0 => Empty.absurd(G(Dr.Node.view{k, as}), f0(k)(as)(h0))
    case 6n:
      +l => +a => +b => +h0 => Empty.absurd(G(Dr.Node.two{l, a, b}), f0(l)(a)(b)(h0))
    case 7n:
      +d => +f => +vs => +h0 => Empty.absurd(G(Dr.Node.fun{d, f, vs}), f0(d)(f)(vs)(h0))
    case 8n:
      +k => +d => +p => +h0 => Empty.absurd(G(Dr.Node.pap{k, d, p}), f0(k)(d)(p)(h0))
    case 9n:
      +f => +vs => +h0 => Empty.absurd(G(Dr.Node.exp{f, vs}), f0(f)(vs)(h0))
    case 10n:
      +x => +fst => +j => +h0 => Empty.absurd(G(Dr.Node.part{x, fst, j}), f0(x)(fst)(j)(h0))
    case 11n:
      +x => +i => +h0 => Empty.absurd(G(Dr.Node.rest{x, i}), f0(x)(i)(h0))
    case 12n:
      +x => +i => +as => +h0 => Empty.absurd(G(Dr.Node.tail{x, i, as}), f0(x)(i)(as)(h0))
    case 13n:
      +i => +h0 => Empty.absurd(G(Dr.Node.open{i}), f0(i)(h0))
    case 14n:
      +p => +a => +b => +h0 => Empty.absurd(G(Dr.Node.prim{p, a, b}), f0(p)(a)(b)(h0))
    case 15n:
      +r => +a => +b => +x => +y => h0 => Empty.absurd(G(Dr.Node.pick{r, a, b, x, y}), f0(r)(a)(b)(x)(y)(h0))
    case 16n+_:
      Unit{}

def arm(j: Nat, -P: Dr.Node -> Type, -B: Nat -> Type, f0: @+j: Nat -> B(j) -> Arm(j, P), +ks: List<&2, Nat>, rest: Z.But(B, ks, 0n, 16n), arms: Z.Arms(j => Arm(j, P), ks)) -> Z.Nth(16n, j, j => Arm(j, P), 0n):
  Z.arm(16n, j, j => Arm(j, P), B, ks, f0, 0n, rest, arms)

def all(v: Dr.Node, -P: Dr.Node -> Type, -B: Nat -> Type, f0: @+j: Nat -> B(j) -> Arm(j, P), +ks: List<&2, Nat>, rest: Z.But(B, ks, 0n, 16n), arms: Z.Arms(j => Arm(j, P), ks)) -> P(v):
  match v:
    case Dr.Node.any{}:
      arm(0n, P, B, f0, ks, rest, arms)
    case Dr.Node.tup{+q, +a, +b}:
      arm(1n, P, B, f0, ks, rest, arms)(q)(a)(b)
    case Dr.Node.row{+as}:
      arm(2n, P, B, f0, ks, rest, arms)(as)
    case Dr.Node.ctor{+k, +as}:
      arm(3n, P, B, f0, ks, rest, arms)(k)(as)
    case Dr.Node.norm{+a}:
      arm(4n, P, B, f0, ks, rest, arms)(a)
    case Dr.Node.view{+k, +as}:
      arm(5n, P, B, f0, ks, rest, arms)(k)(as)
    case Dr.Node.two{+l, +a, +b}:
      arm(6n, P, B, f0, ks, rest, arms)(l)(a)(b)
    case Dr.Node.fun{+d, +f, +vs}:
      arm(7n, P, B, f0, ks, rest, arms)(d)(f)(vs)
    case Dr.Node.pap{+k, +d, +p}:
      arm(8n, P, B, f0, ks, rest, arms)(k)(d)(p)
    case Dr.Node.exp{+f, +vs}:
      arm(9n, P, B, f0, ks, rest, arms)(f)(vs)
    case Dr.Node.part{+x, +fst, +j}:
      arm(10n, P, B, f0, ks, rest, arms)(x)(fst)(j)
    case Dr.Node.rest{+x, +i}:
      arm(11n, P, B, f0, ks, rest, arms)(x)(i)
    case Dr.Node.tail{+x, +i, +as}:
      arm(12n, P, B, f0, ks, rest, arms)(x)(i)(as)
    case Dr.Node.open{+i}:
      arm(13n, P, B, f0, ks, rest, arms)(i)
    case Dr.Node.prim{+p, +a, +b}:
      arm(14n, P, B, f0, ks, rest, arms)(p)(a)(b)
    case Dr.Node.pick{+r, +a, +b, +x, +y}:
      arm(15n, P, B, f0, ks, rest, arms)(r)(a)(b)(x)(y)

# v is a constructor of ks, by h0: for the others, h0 is no more than a premise that cannot be
def only(+v: Dr.Node, -H: Dr.Node -> Data, -G: Dr.Node -> Type, +ks: List<&2, Nat>, rest: Z.But(j => Arm(j, w => @+h0: H(w) -> Empty), ks, 0n, 16n), arms: Z.Arms(j => Arm(j, w => @+h0: H(w) -> G(w)), ks), +h: H(v)) -> G(v):
  all(v, w => @+h0: H(w) -> G(w), j => Arm(j, w => @+h0: H(w) -> Empty), j => x => lift(j, H, G, x), ks, rest, arms)(h)

def off(+o: Z.Off, +ks: List<&2, Nat>) -> Z.But(j => Arm(j, _ => @+h0: Z.Off.type(o) -> Empty), ks, 0n, 16n):
  offs(16n, o, ks, 0n)

# P(v), where c0 proves it for each constructor that is not of ks
def rest(+v: Dr.Node, -P: Dr.Node -> Type, +ks: List<&2, Nat>, rest: Z.But(j => Arm(j, P), ks, 0n, 16n), arms: Z.Arms(j => Arm(j, P), ks)) -> P(v):
  all(v, P, j => Arm(j, P), _ => x => x, ks, rest, arms)

def one(-C: Data, +c0: C, +ks: List<&2, Nat>) -> Z.But(j => Arm(j, _ => C), ks, 0n, 16n):
  sames(16n, C, c0, ks, 0n)

# a test t is sound for the constructor a, of the number k, when it is for the two of them
def eq(-t: Dr.Node -> Dr.Node -> Bool, +a: Dr.Node, +k: Nat, +b: Dr.Node, rest: Z.But(j => Arm(j, w => @+h0: {t(a, w) == True{} : Bool} -> Empty), [k], 0n, 16n), arm: Arm(k, w => @+h0: {t(a, w) == True{} : Bool} -> {a == w : Dr.Node}), +h: {t(a, b) == True{} : Bool}) -> {a == b : Dr.Node}:
  only(b, w => {t(a, w) == True{} : Bool}, w => {a == w : Dr.Node}, [k], rest, (arm, Unit{}), h)
