# flat: each plain block has the name of its place
# ================================================
#
# Code.flat puts the new blocks in front of those that are there, so the last one comes
# first, and each block gets the next number.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/shared.bend as Sd
import ../../Prims/proofs/kit.bend as Pk
import ../../shared/wasm/kit.bend as K
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ../impl.bend as Fa
import ./plain.bend as Pl
import ./spec.bend as Sp

def Ok(b: Bool) -> Data:
  {b == True{} : Bool}

# bs, the last one first, are the blocks of h with the numbers from m up to below u
def Down(bs: List<&2, Fl.Block>, +h: Nt.Home, +m: Nat, u: Nat) -> Data:
  match bs u:
    case Nil{} u0:
      {m == u0 : Nat}
    case Con{_, _} 0n:
      Ok(False{})
    case Con{b, rest} 1n+(+v):
      K.P2(Ok(Fl.Block.is_at(b, Nt.Home.fn(h, v))), Down(rest, h, m, v))

def Is(r: Fa.Flat, +h: Nt.Home, +m: Nat) -> Data:
  match r:
    case Fa.Flat{_, bs, u}:
      Down(bs, h, m, u)

# Names
# -----

def side.refl(s: Nt.Side) -> Ok(Nt.Side.is_eq(s, s)):
  match s:
    case Nt.Side.call{}:
      {==}
    case Nt.Side.value{}:
      {==}
    case Nt.Side.tree{}:
      {==}

def fn.def(+s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat) -> Ok(Nt.Fn.is_eq(Nt.Fn.def{s, k, u}, Nt.Fn.def{s, k, u})):
  K.and.i(Bool.and(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k)), Nat.is_eq(u, u), K.and.i(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k), side.refl(s), Pk.name.refl(k)), K.eq.refl(u))

def fn.refl(h: Nt.Home, +u: Nat) -> Ok(Nt.Fn.is_eq(Nt.Home.fn(h, u), Nt.Home.fn(h, u))):
  match h:
    case Nt.Home.rt{}:
      K.eq.refl(u)
    case Nt.Home.def{+s, +k}:
      fn.def(s, k, u)

# The parts of Code.flat
# ----------------------

def with.is(r: Fa.Flat, -f: Fl.Code -> Fl.Code, -h: Nt.Home, -m: Nat, x: Is(r, h, m)) -> Is(Fa.Flat.with(r, f), h, m):
  match r:
    case Fa.Flat{_, _, _}:
      x

def or.of.is(r: Fa.Flat, -c: Fl.Code, -f: Fl.Code -> Fl.Code -> Fl.Code, -h: Nt.Home, -m: Nat, x: Is(r, h, m)) -> Is(Fa.Flat.or.of(r, c, f), h, m):
  match r:
    case Fa.Flat{_, _, _}:
      x

def or.is(r: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, -f: Fl.Code -> Fl.Code -> Fl.Code, -h: Nt.Home, -m: Nat, x: Is(r, h, m),
  g: @+bs: List<&2, Fl.Block> -> @+u: Nat -> Down(bs, h, m, u) -> Is(next(bs, u), h, m)) -> Is(Fa.Flat.or(r, next, f), h, m):
  match r:
    case Fa.Flat{c, +bs, +u}:
      or.of.is(next(bs, u), c, f, h, m, g(bs, u, x))

def block.is(r: Fa.Flat, +h: Nt.Home, -ns: Nm.Trie<Fc.Info>, w: Fl.Way, n: Nat, -next: Nt.Fn -> List<&2, Fl.Block> -> Nat -> Fa.Flat, -m: Nat, x: Is(r, h, m),
  g: @+f: Nt.Fn -> @+bs: List<&2, Fl.Block> -> @+u: Nat -> Down(bs, h, m, u) -> Is(next(f, bs, u), h, m)) -> Is(Fa.Flat.block(r, Fa.Place{h, ns}, w, n, next), h, m):
  match r:
    case Fa.Flat{+c, +bs, +u}:
      g(Nt.Home.fn(h, u), Con{Fl.Block{Nt.Home.fn(h, u), w, n, c}, bs}, 1n+u, (fn.refl(h, u), x))

def push.is(r: Fa.Caps, +h: Nt.Home, -ns: Nm.Trie<Fc.Info>, body: List<&2, Fl.Atom> -> Nat -> Fa.Flat, rest: List<&2, Fl.Block> -> Nat -> Fa.Flat, -m: Nat,
  x: @+as: List<&2, Fl.Atom> -> @+n: Nat -> Is(body(as, n), h, m), g: @+bs: List<&2, Fl.Block> -> @+u: Nat -> Down(bs, h, m, u) -> Is(rest(bs, u), h, m)) -> Is(Fa.Flat.push(r, Fa.Place{h, ns}, body, rest), h, m):
  match r:
    case Fa.Caps{+as, +env}:
      +n = Nat.add(1n, List.length(&2, Fl.Atom, as))
      block.is(body(env, n), h, ns, Fl.Way.frame{}, n, f => bs => u => Fa.Flat.with(rest(bs, u), c => Fl.Code.push{f, as, c}), m, x(env, n),
        +f => +bs => +u => y => with.is(rest(bs, u), c => Fl.Code.push{f, as, c}, h, m, g(bs, u, y)))

def hold.is(as: List<&2, Fl.Atom>, -w: Fl.Val, -o: Fl.Op, +n: Nat, rest: Fl.Atom -> Nat -> Fa.Flat, -h: Nt.Home, -m: Nat, g: @+a: Fl.Atom -> @+k: Nat -> Is(rest(a, k), h, m)) -> Is(Fa.Flat.hold(as, w, o, n, rest), h, m):
  match as:
    case Nil{}:
      g(Fl.Atom.imm{w}, n)
    case Con{_, _}:
      with.is(rest(Fl.Atom.loc{n}, 1n+n), c => Fl.Code.op{o, c}, h, m, g(Fl.Atom.loc{n}, 1n+n))
