# frames in time: the table of a home
# ===================================
#
# What Home.hoists knows: each entry is a block that pushes a frame first, and the frame that it pushes has no entry.

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/bittree.bend as Bp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Same
import ../../../../Compiler/Drive/proofs/prog_find.bend as P
import ../../../../Compiler/Drive/proofs/run_blocks.bend as Rb
import ../../../../Compiler/Select/forks.bend as Fk
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Drive/impl.bend as Dr
import ../group.bend as Gb
import ./hoist_spec.bend as H

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Bls() -> Data:
  List<&2, Fl.Block>

def May() -> Data:
  Maybe<&2, Fl.Block>

def Hm() -> Data:
  Maybe<&2, Gb.Hoist>

# The entry of a block
# --------------------

def Start(b: Fl.Block) -> Hm():
  match b:
    case Fl.Block{f, Fl.Way.frame{}, _, Fl.Code.push{g, as, _}}:
      Some{Gb.Hoist{f, g, as}}
    case _:
      None{}

# how many values it gets
def Size(b: Fl.Block) -> Nat:
  match b:
    case Fl.Block{_, _, n, _}:
      n

def Is.fine(+n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>) -> Bool:
  Bool.and(Nt.Nat.fits(Sl.Fn.num(f)), Gb.Atoms.are_early(as, n))

def Is.last(+n: Nat, +a: Gb.Hoists(), +f: Nt.Fn, +g: Nt.Fn, +as: List<&2, Fl.Atom>) -> Bool:
  Bool.and(Nt.Nat.fits(Sl.Fn.num(f)), Bool.and(Gb.Atoms.are_early(as, n), Maybe.is_none(&2, Gb.Hoist, Gb.Hoists.get(a, g))))

# the forks of the home
def Forks() -> Data:
  Bt.BitTree<Fk.Entry>

# and the frame g is a fork
def Is.now(+n: Nat, +a: Gb.Hoists(), +k: Forks(), +f: Nt.Fn, +g: Nt.Fn, +as: List<&2, Fl.Atom>) -> Bool:
  Bool.and(Bool.and(Nt.Nat.fits(Sl.Fn.num(f)), Gb.Entry.is_some(Fk.Frames.at(k, g))), Bool.and(Gb.Atoms.are_early(as, n), Maybe.is_none(&2, Gb.Hoist, Gb.Hoists.get(a, g))))

def and.skip(x: Bool, k: Bool, y: Bool, h: T(Bool.and(Bool.and(x, k), y))) -> T(Bool.and(x, y)):
  match x k:
    case True{} True{}:
      h
    case True{} False{}:
      K.ff(T(y), h)
    case False{} _:
      h

def Step.all(h: Hm(), +n: Nat, t: Gb.Hoists()) -> Gb.Hoists():
  match h:
    case Some{Gb.Hoist{+f, +g, +as}}:
      Gb.Hoists.add(Is.fine(n, f, as), Sl.Fn.num(f), Gb.Hoist{f, g, as}, t)
    case None{}:
      t

def Step.of(h: Hm(), +n: Nat, +a: Gb.Hoists(), +k: Forks(), t: Gb.Hoists()) -> Gb.Hoists():
  match h:
    case Some{Gb.Hoist{+f, +g, +as}}:
      Gb.Hoists.add(Is.now(n, a, k, f, g, as), Sl.Fn.num(f), Gb.Hoist{f, g, as}, t)
    case None{}:
      t

def all.con(b: Fl.Block, +rest: Bls(), +t: Gb.Hoists()) -> {Gb.Hoists.all(Con{b, rest}, t) == Gb.Hoists.all(rest, Step.all(Start(b), Size(b), t)) : Gb.Hoists()}:
  match b:
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.push{+g, +as, +d}}:
      {==}
    case Fl.Block{+f, Fl.Way.run{}, +n, +c}:
      {==}
    case Fl.Block{+f, Fl.Way.fun{_}, +n, +c}:
      {==}
    case Fl.Block{+f, Fl.Way.exp{}, +n, +c}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.op{+x1, +x2}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.open{+x1, +x2}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.split{+x1, +x2, +x3}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.unpair{+x1, +x2}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.pair{+x1, +x2, +x3}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.data{+x1, +x2}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.rfl{+x1, +x2}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.mat{+x1, +x2, +x3, +x4}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.norm{+x1, +x2}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.arm{+x1, +x2, +x3, +x4, +x5, +x6}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.more{+x1, +x2, +x3}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.num{+x1, +x2, +x3, +x4}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.test{+x1, +x2, +x3, +x4, +x5}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.len{+x1, +x2, +x3}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.at{+x1, +x2, +x3, +x4, +x5}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.put{+x1, +x2, +x3, +x4, +x5, +x6}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.ret{+x1}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.eval{+x1}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.app{+x1, +x2, +x3}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.apply{+x1, +x2, +x3}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.jump{+x1, +x2}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.min{+x1, +x2}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.stuck{}}:
      {==}

def of.con(b: Fl.Block, +rest: Bls(), +a: Gb.Hoists(), +fk: Forks(), +t: Gb.Hoists()) -> {Gb.Hoists.of(Con{b, rest}, a, fk, t) == Gb.Hoists.of(rest, a, fk, Step.of(Start(b), Size(b), a, fk, t)) : Gb.Hoists()}:
  match b:
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.push{+g, +as, +d}}:
      {==}
    case Fl.Block{+f, Fl.Way.run{}, +n, +c}:
      {==}
    case Fl.Block{+f, Fl.Way.fun{_}, +n, +c}:
      {==}
    case Fl.Block{+f, Fl.Way.exp{}, +n, +c}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.op{+x1, +x2}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.open{+x1, +x2}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.split{+x1, +x2, +x3}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.unpair{+x1, +x2}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.pair{+x1, +x2, +x3}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.data{+x1, +x2}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.rfl{+x1, +x2}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.mat{+x1, +x2, +x3, +x4}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.norm{+x1, +x2}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.arm{+x1, +x2, +x3, +x4, +x5, +x6}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.more{+x1, +x2, +x3}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.num{+x1, +x2, +x3, +x4}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.test{+x1, +x2, +x3, +x4, +x5}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.len{+x1, +x2, +x3}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.at{+x1, +x2, +x3, +x4, +x5}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.put{+x1, +x2, +x3, +x4, +x5, +x6}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.ret{+x1}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.eval{+x1}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.app{+x1, +x2, +x3}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.apply{+x1, +x2, +x3}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.jump{+x1, +x2}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.min{+x1, +x2}}:
      {==}
    case Fl.Block{+f, Fl.Way.frame{}, +n, Fl.Code.stuck{}}:
      {==}

def Hoist.block(h: Gb.Hoist, n: Nat, d: Fl.Code) -> Fl.Block:
  match h:
    case Gb.Hoist{f, g, as}:
      Fl.Block{f, Fl.Way.frame{}, n, Fl.Code.push{g, as, d}}

def start.to(-G: Fl.Block -> Type, +f1: Nt.Fn, +g1: Nt.Fn, +as1: List<&2, Fl.Atom>, +f: Nt.Fn, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +n: Nat, +d: Fl.Code, e: {Gb.Hoist{f1, g1, as1} == Gb.Hoist{f, g, as} : Gb.Hoist},
  k: @+n: Nat -> @+d: Fl.Code -> G(Fl.Block{f, Fl.Way.frame{}, n, Fl.Code.push{g, as, d}})) -> G(Fl.Block{f1, Fl.Way.frame{}, n, Fl.Code.push{g1, as1, d}}):
  %Equal.sym(Gb.Hoist, Gb.Hoist{f1, g1, as1}, Gb.Hoist{f, g, as}, e) : G(Hoist.block(_, n, d))
  k(n, d)

# a block with an entry pushes first
def start.is(b: Fl.Block, -G: Fl.Block -> Type, +f: Nt.Fn, +g: Nt.Fn, +as: List<&2, Fl.Atom>, e: {Start(b) == Some{Gb.Hoist{f, g, as}} : Hm()},
  k: @+n: Nat -> @+d: Fl.Code -> G(Fl.Block{f, Fl.Way.frame{}, n, Fl.Code.push{g, as, d}})) -> G(b):
  match b:
    case Fl.Block{+f1, Fl.Way.frame{}, +n, Fl.Code.push{+g1, +as1, +d}}:
      start.to(G, f1, g1, as1, f, g, as, n, d, K.some.inj(Gb.Hoist, Gb.Hoist{f1, g1, as1}, Gb.Hoist{f, g, as}, e), k)
    case Fl.Block{+f0, Fl.Way.run{}, +n, +c}:
      K.none.some(Gb.Hoist, G(Fl.Block{f0, Fl.Way.run{}, n, c}), Gb.Hoist{f, g, as}, e)
    case Fl.Block{+f0, Fl.Way.fun{+q}, +n, +c}:
      K.none.some(Gb.Hoist, G(Fl.Block{f0, Fl.Way.fun{q}, n, c}), Gb.Hoist{f, g, as}, e)
    case Fl.Block{+f0, Fl.Way.exp{}, +n, +c}:
      K.none.some(Gb.Hoist, G(Fl.Block{f0, Fl.Way.exp{}, n, c}), Gb.Hoist{f, g, as}, e)
    case Fl.Block{+f0, Fl.Way.frame{}, +n, Fl.Code.op{+x1, +x2}}:
      K.none.some(Gb.Hoist, G(Fl.Block{f0, Fl.Way.frame{}, n, Fl.Code.op{x1, x2}}), Gb.Hoist{f, g, as}, e)
    case Fl.Block{+f0, Fl.Way.frame{}, +n, Fl.Code.open{+x1, +x2}}:
      K.none.some(Gb.Hoist, G(Fl.Block{f0, Fl.Way.frame{}, n, Fl.Code.open{x1, x2}}), Gb.Hoist{f, g, as}, e)
    case Fl.Block{+f0, Fl.Way.frame{}, +n, Fl.Code.split{+x1, +x2, +x3}}:
      K.none.some(Gb.Hoist, G(Fl.Block{f0, Fl.Way.frame{}, n, Fl.Code.split{x1, x2, x3}}), Gb.Hoist{f, g, as}, e)
    case Fl.Block{+f0, Fl.Way.frame{}, +n, Fl.Code.unpair{+x1, +x2}}:
      K.none.some(Gb.Hoist, G(Fl.Block{f0, Fl.Way.frame{}, n, Fl.Code.unpair{x1, x2}}), Gb.Hoist{f, g, as}, e)
    case Fl.Block{+f0, Fl.Way.frame{}, +n, Fl.Code.pair{+x1, +x2, +x3}}:
      K.none.some(Gb.Hoist, G(Fl.Block{f0, Fl.Way.frame{}, n, Fl.Code.pair{x1, x2, x3}}), Gb.Hoist{f, g, as}, e)
    case Fl.Block{+f0, Fl.Way.frame{}, +n, Fl.Code.data{+x1, +x2}}:
      K.none.some(Gb.Hoist, G(Fl.Block{f0, Fl.Way.frame{}, n, Fl.Code.data{x1, x2}}), Gb.Hoist{f, g, as}, e)
    case Fl.Block{+f0, Fl.Way.frame{}, +n, Fl.Code.rfl{+x1, +x2}}:
      K.none.some(Gb.Hoist, G(Fl.Block{f0, Fl.Way.frame{}, n, Fl.Code.rfl{x1, x2}}), Gb.Hoist{f, g, as}, e)
    case Fl.Block{+f0, Fl.Way.frame{}, +n, Fl.Code.mat{+x1, +x2, +x3, +x4}}:
      K.none.some(Gb.Hoist, G(Fl.Block{f0, Fl.Way.frame{}, n, Fl.Code.mat{x1, x2, x3, x4}}), Gb.Hoist{f, g, as}, e)
    case Fl.Block{+f0, Fl.Way.frame{}, +n, Fl.Code.norm{+x1, +x2}}:
      K.none.some(Gb.Hoist, G(Fl.Block{f0, Fl.Way.frame{}, n, Fl.Code.norm{x1, x2}}), Gb.Hoist{f, g, as}, e)
    case Fl.Block{+f0, Fl.Way.frame{}, +n, Fl.Code.arm{+x1, +x2, +x3, +x4, +x5, +x6}}:
      K.none.some(Gb.Hoist, G(Fl.Block{f0, Fl.Way.frame{}, n, Fl.Code.arm{x1, x2, x3, x4, x5, x6}}), Gb.Hoist{f, g, as}, e)
    case Fl.Block{+f0, Fl.Way.frame{}, +n, Fl.Code.more{+x1, +x2, +x3}}:
      K.none.some(Gb.Hoist, G(Fl.Block{f0, Fl.Way.frame{}, n, Fl.Code.more{x1, x2, x3}}), Gb.Hoist{f, g, as}, e)
    case Fl.Block{+f0, Fl.Way.frame{}, +n, Fl.Code.num{+x1, +x2, +x3, +x4}}:
      K.none.some(Gb.Hoist, G(Fl.Block{f0, Fl.Way.frame{}, n, Fl.Code.num{x1, x2, x3, x4}}), Gb.Hoist{f, g, as}, e)
    case Fl.Block{+f0, Fl.Way.frame{}, +n, Fl.Code.test{+x1, +x2, +x3, +x4, +x5}}:
      K.none.some(Gb.Hoist, G(Fl.Block{f0, Fl.Way.frame{}, n, Fl.Code.test{x1, x2, x3, x4, x5}}), Gb.Hoist{f, g, as}, e)
    case Fl.Block{+f0, Fl.Way.frame{}, +n, Fl.Code.len{+x1, +x2, +x3}}:
      K.none.some(Gb.Hoist, G(Fl.Block{f0, Fl.Way.frame{}, n, Fl.Code.len{x1, x2, x3}}), Gb.Hoist{f, g, as}, e)
    case Fl.Block{+f0, Fl.Way.frame{}, +n, Fl.Code.at{+x1, +x2, +x3, +x4, +x5}}:
      K.none.some(Gb.Hoist, G(Fl.Block{f0, Fl.Way.frame{}, n, Fl.Code.at{x1, x2, x3, x4, x5}}), Gb.Hoist{f, g, as}, e)
    case Fl.Block{+f0, Fl.Way.frame{}, +n, Fl.Code.put{+x1, +x2, +x3, +x4, +x5, +x6}}:
      K.none.some(Gb.Hoist, G(Fl.Block{f0, Fl.Way.frame{}, n, Fl.Code.put{x1, x2, x3, x4, x5, x6}}), Gb.Hoist{f, g, as}, e)
    case Fl.Block{+f0, Fl.Way.frame{}, +n, Fl.Code.ret{+x1}}:
      K.none.some(Gb.Hoist, G(Fl.Block{f0, Fl.Way.frame{}, n, Fl.Code.ret{x1}}), Gb.Hoist{f, g, as}, e)
    case Fl.Block{+f0, Fl.Way.frame{}, +n, Fl.Code.eval{+x1}}:
      K.none.some(Gb.Hoist, G(Fl.Block{f0, Fl.Way.frame{}, n, Fl.Code.eval{x1}}), Gb.Hoist{f, g, as}, e)
    case Fl.Block{+f0, Fl.Way.frame{}, +n, Fl.Code.app{+x1, +x2, +x3}}:
      K.none.some(Gb.Hoist, G(Fl.Block{f0, Fl.Way.frame{}, n, Fl.Code.app{x1, x2, x3}}), Gb.Hoist{f, g, as}, e)
    case Fl.Block{+f0, Fl.Way.frame{}, +n, Fl.Code.apply{+x1, +x2, +x3}}:
      K.none.some(Gb.Hoist, G(Fl.Block{f0, Fl.Way.frame{}, n, Fl.Code.apply{x1, x2, x3}}), Gb.Hoist{f, g, as}, e)
    case Fl.Block{+f0, Fl.Way.frame{}, +n, Fl.Code.jump{+x1, +x2}}:
      K.none.some(Gb.Hoist, G(Fl.Block{f0, Fl.Way.frame{}, n, Fl.Code.jump{x1, x2}}), Gb.Hoist{f, g, as}, e)
    case Fl.Block{+f0, Fl.Way.frame{}, +n, Fl.Code.min{+x1, +x2}}:
      K.none.some(Gb.Hoist, G(Fl.Block{f0, Fl.Way.frame{}, n, Fl.Code.min{x1, x2}}), Gb.Hoist{f, g, as}, e)
    case Fl.Block{+f0, Fl.Way.frame{}, +n, Fl.Code.stuck{}}:
      K.none.some(Gb.Hoist, G(Fl.Block{f0, Fl.Way.frame{}, n, Fl.Code.stuck{}}), Gb.Hoist{f, g, as}, e)

# The blocks of the rest of a home
# --------------------------------

# each block of cs is the one that all has for its name
def Sub(cs: Bls(), +all: Bls()) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{+b, rest}:
      K.P2({Fl.Block.find(all, Jb.Name.of(b)) == Some{b} : May()}, Sub(rest, all))

# the block c, which has the number u, has not the name of a later one
def other(+c: Fl.Block, +b: Fl.Block, +h: Nt.Home, +u: Nat, +i: Nat, a: T(Fl.Block.is_at(c, Nt.Home.fn(h, u))), +o: T(Fl.Block.is_at(b, Nt.Home.fn(h, 1n+Nat.add(i, u))))) -> {Fl.Block.is_at(c, Jb.Name.of(b)) == False{} : Bool}:
  %Equal.sym(Nt.Fn, Jb.Name.of(b), Nt.Home.fn(h, 1n+Nat.add(i, u)), Jb.at.name(b, Nt.Home.fn(h, 1n+Nat.add(i, u)), o)) : {Fl.Block.is_at(c, _) == False{} : Bool}
  Equal.trans(Bool, Fl.Block.is_at(c, Nt.Home.fn(h, 1n+Nat.add(i, u))), Nt.Fn.is_eq(Nt.Home.fn(h, u), Nt.Home.fn(h, 1n+Nat.add(i, u))), False{}, P.at.name(c, Nt.Home.fn(h, u), Nt.Home.fn(h, 1n+Nat.add(i, u)), a),
    Equal.trans(Bool, Nt.Fn.is_eq(Nt.Home.fn(h, u), Nt.Home.fn(h, 1n+Nat.add(i, u))), Nat.is_eq(u, 1n+Nat.add(i, u)), False{}, Rb.fn.number(h, u, 1n+Nat.add(i, u)), Jb.lt.add(i, u)))

def sub.up(cs: Bls(), +all: Bls(), +c: Fl.Block, +h: Nt.Home, +u: Nat, +i: Nat, +a: T(Fl.Block.is_at(c, Nt.Home.fn(h, u))), +o: T(Fs.Blocks.are_of(cs, h, 1n+Nat.add(i, u))), s: Sub(cs, all)) -> Sub(cs, Con{c, all}):
  match cs:
    case Nil{}:
      Unit{}
    case Con{+b, +rest}:
      (x, y) = s
      ((%Equal.sym(Bool, Fl.Block.is_at(c, Jb.Name.of(b)), False{}, other(c, b, h, u, i, a, K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, 1n+Nat.add(i, u))), Fs.Blocks.are_of(rest, h, 2n+Nat.add(i, u)), o))) : {Fl.Block.find.if(_, c, v => Fl.Block.find(all, Jb.Name.of(b))) == Some{b} : May()}; x),
        sub.up(rest, all, c, h, u, 1n+i, a, K.and.r(Fl.Block.is_at(b, Nt.Home.fn(h, 1n+Nat.add(i, u))), Fs.Blocks.are_of(rest, h, 2n+Nat.add(i, u)), o), y))

def is_at.self(b: Fl.Block) -> T(Fl.Block.is_at(b, Jb.Name.of(b))):
  match b:
    case Fl.Block{+f, _, _, _}:
      Same.fn.refl(f)

def sub.refl(bs: Bls(), +h: Nt.Home, +u: Nat, +o: T(Fs.Blocks.are_of(bs, h, u))) -> Sub(bs, bs):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +rest}:
      +r = K.and.r(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), o)
      ((%Equal.sym(Bool, Fl.Block.is_at(b, Jb.Name.of(b)), True{}, is_at.self(b)) : {Fl.Block.find.if(_, b, v => Fl.Block.find(rest, Jb.Name.of(b))) == Some{b} : May()}; {==}),
        sub.up(rest, rest, b, h, u, 0n, K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), o), r, sub.refl(rest, h, 1n+u, r)))

# Numbers and keys
# ----------------

def Key(+f: Nt.Fn) -> U32:
  U32.from_nat(Sl.Fn.num(f))

def ne.if(z: Bool, +v: Nat, +i: Nat, +q: {U32.is_eq(U32.from_nat(v), U32.from_nat(1n+Nat.add(i, v))) == z : Bool}, +a: T(Nt.Nat.fits(v)), +b: T(Nt.Nat.fits(1n+Nat.add(i, v)))) -> {z == False{} : Bool}:
  match z:
    case False{}:
      {==}
    case True{}:
      +w = {1n+Nat.add(i, v) : Nat}
      +e = {Equal.trans(Nat, v, U32.to_nat(U32.from_nat(v)), w, Equal.sym(Nat, U32.to_nat(U32.from_nat(v)), v, K.eq.nat(U32.to_nat(U32.from_nat(v)), v, a)),
        Equal.trans(Nat, U32.to_nat(U32.from_nat(v)), U32.to_nat(U32.from_nat(w)), w, Equal.cong(U32, Nat, x => U32.to_nat(x), U32.from_nat(v), U32.from_nat(w), U.u32.eq(U32.from_nat(v), U32.from_nat(w), q)), K.eq.nat(U32.to_nat(U32.from_nat(w)), w, b))) : {v == 1n+Nat.add(i, v) : Nat}}
      Equal.trans(Bool, True{}, Nat.is_eq(v, 1n+Nat.add(i, v)), False{}, (%e : {True{} == Nat.is_eq(v, _) : Bool}; Equal.sym(Bool, Nat.is_eq(v, v), True{}, K.eq.refl(v))), Jb.lt.add(i, v))

def ne(+v: Nat, +i: Nat, +a: T(Nt.Nat.fits(v)), +b: T(Nt.Nat.fits(1n+Nat.add(i, v)))) -> {U32.is_eq(U32.from_nat(v), U32.from_nat(1n+Nat.add(i, v))) == False{} : Bool}:
  ne.if(U32.is_eq(U32.from_nat(v), U32.from_nat(1n+Nat.add(i, v))), v, i, {==}, a, b)

def num.fn(h: Nt.Home, +u: Nat) -> {Sl.Fn.num(Nt.Home.fn(h, u)) == u : Nat}:
  match h:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      {==}

def start.name(+b: Fl.Block, +f: Nt.Fn, +g: Nt.Fn, +as: List<&2, Fl.Atom>, e: {Start(b) == Some{Gb.Hoist{f, g, as}} : Hm()}) -> {Jb.Name.of(b) == f : Nt.Fn}:
  start.is(b, x => {Jb.Name.of(x) == f : Nt.Fn}, f, g, as, e, n => d => {==})

# The table of all blocks that could do it
# ----------------------------------------

def Get(t: Gb.Hoists(), k: U32) -> Hm():
  Bt.BitTree.get32(Gb.Hoist, t, k)

def not.no(b: Bool, h: {Bool.not(b) == False{} : Bool}) -> T(b):
  match b:
    case True{}:
      {==}
    case False{}:
      K.ft(T(False{}), h)

def add.keep(ok: Bool, +w: Nat, +v: Nat, +i: Nat, +x: Gb.Hoist, +t: Gb.Hoists(), +e: {w == 1n+Nat.add(i, v) : Nat}, +a: T(Nt.Nat.fits(v)), +b: {Bool.and(ok, Bool.not(Nt.Nat.fits(w))) == False{} : Bool}) -> {Get(Gb.Hoists.add(ok, w, x, t), U32.from_nat(v)) == Get(t, U32.from_nat(v)) : Hm()}:
  match ok:
    case False{}:
      {==}
    case True{}:
      Bp.get32.other(Gb.Hoist, U32.from_nat(v), U32.from_nat(w), x, t,
        (%Equal.sym(Nat, w, 1n+Nat.add(i, v), e) : {U32.is_eq(U32.from_nat(v), U32.from_nat(_)) == False{} : Bool}; ne(v, i, a, (%e : T(Nt.Nat.fits(_)); not.no(Nt.Nat.fits(w), b)))))

def fine.no(a: Bool, +c: Bool) -> {Bool.and(Bool.and(a, c), Bool.not(a)) == False{} : Bool}:
  match a:
    case True{}:
      K.and.f(c)
    case False{}:
      {==}

def step.keep(m: Hm(), +b: Fl.Block, +t: Gb.Hoists(), +h: Nt.Home, +v: Nat, +i: Nat, +e: {Start(b) == m : Hm()}, +n: T(Fl.Block.is_at(b, Nt.Home.fn(h, 1n+Nat.add(i, v)))), +a: T(Nt.Nat.fits(v))) -> {Get(Step.all(m, Size(b), t), U32.from_nat(v)) == Get(t, U32.from_nat(v)) : Hm()}:
  match m:
    case None{}:
      {==}
    case Some{Gb.Hoist{+f, +g, +as}}:
      +w = {1n+Nat.add(i, v) : Nat}
      add.keep(Is.fine(Size(b), f, as), Sl.Fn.num(f), v, i, Gb.Hoist{f, g, as}, t,
        Equal.trans(Nat, Sl.Fn.num(f), Sl.Fn.num(Nt.Home.fn(h, w)), w, Equal.cong(Nt.Fn, Nat, x => Sl.Fn.num(x), f, Nt.Home.fn(h, w), Equal.trans(Nt.Fn, f, Jb.Name.of(b), Nt.Home.fn(h, w), Equal.sym(Nt.Fn, Jb.Name.of(b), f, start.name(b, f, g, as, e)), Jb.at.name(b, Nt.Home.fn(h, w), n))), num.fn(h, w)),
        a, fine.no(Nt.Nat.fits(Sl.Fn.num(f)), Gb.Atoms.are_early(as, Size(b))))

def keep(cs: Bls(), +t: Gb.Hoists(), +h: Nt.Home, +v: Nat, +i: Nat, +o: T(Fs.Blocks.are_of(cs, h, 1n+Nat.add(i, v))), +a: T(Nt.Nat.fits(v))) -> {Get(Gb.Hoists.all(cs, t), U32.from_nat(v)) == Get(t, U32.from_nat(v)) : Hm()}:
  match cs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %Equal.sym(Gb.Hoists(), Gb.Hoists.all(Con{b, rest}, t), Gb.Hoists.all(rest, Step.all(Start(b), Size(b), t)), all.con(b, rest, t)) : {Get(_, U32.from_nat(v)) == Get(t, U32.from_nat(v)) : Hm()}
      Equal.trans(Hm(), Get(Gb.Hoists.all(rest, Step.all(Start(b), Size(b), t)), U32.from_nat(v)), Get(Step.all(Start(b), Size(b), t), U32.from_nat(v)), Get(t, U32.from_nat(v)),
        keep(rest, Step.all(Start(b), Size(b), t), h, v, 1n+i, K.and.r(Fl.Block.is_at(b, Nt.Home.fn(h, 1n+Nat.add(i, v))), Fs.Blocks.are_of(rest, h, 2n+Nat.add(i, v)), o), a),
        step.keep(Start(b), b, t, h, v, i, {==}, K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, 1n+Nat.add(i, v))), Fs.Blocks.are_of(rest, h, 2n+Nat.add(i, v)), o), a))

def get.self(+t: Gb.Hoists(), +f: Nt.Fn, +g: Nt.Fn, +as: List<&2, Fl.Atom>, e: {Get(t, Key(f)) == Some{Gb.Hoist{f, g, as}} : Hm()}) -> {Gb.Hoists.get(t, f) == Some{Gb.Hoist{f, g, as}} : Hm()}:
  %Equal.sym(Hm(), Get(t, Key(f)), Some{Gb.Hoist{f, g, as}}, e) : {Gb.Hoist.at(_, f) == Some{Gb.Hoist{f, g, as}} : Hm()}
  %Equal.sym(Bool, Nt.Fn.is_eq(f, f), True{}, Same.fn.refl(f)) : {Bool.pick(Hm(), _, Some{Gb.Hoist{f, g, as}}, None{}) == Some{Gb.Hoist{f, g, as}} : Hm()}
  {==}

def has.here(+c: Fl.Block, +rest: Bls(), +t: Gb.Hoists(), +h: Nt.Home, +u: Nat, +o: T(Fs.Blocks.are_of(Con{c, rest}, h, u)), +f: Nt.Fn, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +n: {f == Nt.Home.fn(h, u) : Nt.Fn}, +s: {Start(c) == Some{Gb.Hoist{f, g, as}} : Hm()}, +fine: T(Is.fine(Size(c), f, as))) ->
  {Gb.Hoists.get(Gb.Hoists.all(rest, Step.all(Start(c), Size(c), t)), f) == Some{Gb.Hoist{f, g, as}} : Hm()}:
  +x = {Gb.Hoist{f, g, as} : Gb.Hoist}
  +t2 = Bt.BitTree.set32(Gb.Hoist, t, Key(f), x)
  +fu = {Equal.trans(Nat, Sl.Fn.num(f), Sl.Fn.num(Nt.Home.fn(h, u)), u, Equal.cong(Nt.Fn, Nat, y => Sl.Fn.num(y), f, Nt.Home.fn(h, u), n), num.fn(h, u)) : {Sl.Fn.num(f) == u : Nat}}
  %Equal.sym(Hm(), Start(c), Some{x}, s) : {Gb.Hoists.get(Gb.Hoists.all(rest, Step.all(_, Size(c), t)), f) == Some{x} : Hm()}
  %Equal.sym(Bool, Is.fine(Size(c), f, as), True{}, fine) : {Gb.Hoists.get(Gb.Hoists.all(rest, Gb.Hoists.add(_, Sl.Fn.num(f), x, t)), f) == Some{x} : Hm()}
  get.self(Gb.Hoists.all(rest, t2), f, g, as, Equal.trans(Hm(), Get(Gb.Hoists.all(rest, t2), Key(f)), Get(t2, Key(f)), Some{x},
    keep(rest, t2, h, Sl.Fn.num(f), 0n, (%Equal.sym(Nat, Sl.Fn.num(f), u, fu) : T(Fs.Blocks.are_of(rest, h, 1n+_)); K.and.r(Fl.Block.is_at(c, Nt.Home.fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), o)), K.and.l(Nt.Nat.fits(Sl.Fn.num(f)), Gb.Atoms.are_early(as, Size(c)), fine)),
    Bp.get32.set(Gb.Hoist, Key(f), x, t)))

def has.if(z: Bool, +c: Fl.Block, +rest: Bls(), +t: Gb.Hoists(), +h: Nt.Home, +u: Nat, +o: T(Fs.Blocks.are_of(Con{c, rest}, h, u)), +f: Nt.Fn, +b: Fl.Block, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +q: {Fl.Block.is_at(c, f) == z : Bool}, +e: {Fl.Block.find.if(z, c, v => Fl.Block.find(rest, f)) == Some{b} : May()}, +s: {Start(b) == Some{Gb.Hoist{f, g, as}} : Hm()}, +fine: T(Is.fine(Size(b), f, as)),
  ih: @e: {Fl.Block.find(rest, f) == Some{b} : May()} -> {Gb.Hoists.get(Gb.Hoists.all(rest, Step.all(Start(c), Size(c), t)), f) == Some{Gb.Hoist{f, g, as}} : Hm()}) -> {Gb.Hoists.get(Gb.Hoists.all(rest, Step.all(Start(c), Size(c), t)), f) == Some{Gb.Hoist{f, g, as}} : Hm()}:
  match z:
    case False{}:
      ih(e)
    case True{}:
      has.here(c, rest, t, h, u, o, f, g, as, Equal.trans(Nt.Fn, f, Jb.Name.of(c), Nt.Home.fn(h, u), Equal.sym(Nt.Fn, Jb.Name.of(c), f, Jb.at.name(c, f, q)), Jb.at.name(c, Nt.Home.fn(h, u), K.and.l(Fl.Block.is_at(c, Nt.Home.fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), o))),
        (%Equal.sym(Fl.Block, c, b, K.some.inj(Fl.Block, c, b, e)) : {Start(_) == Some{Gb.Hoist{f, g, as}} : Hm()}; s), (%Equal.sym(Fl.Block, c, b, K.some.inj(Fl.Block, c, b, e)) : T(Is.fine(Size(_), f, as)); fine))

def all.has(cs: Bls(), +t: Gb.Hoists(), +h: Nt.Home, +u: Nat, +o: T(Fs.Blocks.are_of(cs, h, u)), +f: Nt.Fn, +b: Fl.Block, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +e: {Fl.Block.find(cs, f) == Some{b} : May()}, +s: {Start(b) == Some{Gb.Hoist{f, g, as}} : Hm()}, +fine: T(Is.fine(Size(b), f, as))) ->
  {Gb.Hoists.get(Gb.Hoists.all(cs, t), f) == Some{Gb.Hoist{f, g, as}} : Hm()}:
  match cs:
    case Nil{}:
      K.none.some(Fl.Block, {Gb.Hoists.get(Gb.Hoists.all(Nil{}, t), f) == Some{Gb.Hoist{f, g, as}} : Hm()}, b, e)
    case Con{+c, +rest}:
      %Equal.sym(Gb.Hoists(), Gb.Hoists.all(Con{c, rest}, t), Gb.Hoists.all(rest, Step.all(Start(c), Size(c), t)), all.con(c, rest, t)) : {Gb.Hoists.get(_, f) == Some{Gb.Hoist{f, g, as}} : Hm()}
      has.if(Fl.Block.is_at(c, f), c, rest, t, h, u, o, f, b, g, as, {==}, e, s, fine, e2 => all.has(rest, Step.all(Start(c), Size(c), t), h, 1n+u, K.and.r(Fl.Block.is_at(c, Nt.Home.fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), o), f, b, g, as, e2, s, fine))

# The table of those that do it
# -----------------------------

# what an entry says of the blocks all of its home; a: the table of all that could do it
def Entry(+all: Bls(), +a: Gb.Hoists(), x: Gb.Hoist) -> Data:
  match x:
    case Gb.Hoist{+f, +g, +as}:
      Sigma<&2, &2, Fl.Block, +b => K.P2({Fl.Block.find(all, f) == Some{b} : May()}, K.P2({Start(b) == Some{Gb.Hoist{f, g, as}} : Hm()}, T(Is.last(Size(b), a, f, g, as))))>

def Inv(+all: Bls(), +a: Gb.Hoists(), +t: Gb.Hoists()) -> Type:
  @+k: U32 -> @+x: Gb.Hoist -> @e: {Get(t, k) == Some{x} : Hm()} -> Entry(all, a, x)

def set.inv(z: Bool, +all: Bls(), +a: Gb.Hoists(), +t: Gb.Hoists(), +y: Gb.Hoist, +j: U32, +k: U32, +x: Gb.Hoist, +q: {U32.is_eq(k, j) == z : Bool}, +e: {Get(Bt.BitTree.set32(Gb.Hoist, t, j, y), k) == Some{x} : Hm()}, y1: Entry(all, a, y), inv: Inv(all, a, t)) -> Entry(all, a, x):
  match z:
    case False{}:
      inv(k, x, (%Bp.get32.other(Gb.Hoist, k, j, y, t, q) : {_ == Some{x} : Hm()}; e))
    case True{}:
      %K.some.inj(Gb.Hoist, y, x, Equal.trans(Hm(), Some{y}, Get(Bt.BitTree.set32(Gb.Hoist, t, j, y), k), Some{x}, (%Equal.sym(U32, k, j, U.u32.eq(k, j, q)) : {Some{y} == Get(Bt.BitTree.set32(Gb.Hoist, t, j, y), _) : Hm()}; Equal.sym(Hm(), Get(Bt.BitTree.set32(Gb.Hoist, t, j, y), j), Some{y}, Bp.get32.set(Gb.Hoist, j, y, t))), e)) : Entry(all, a, _)
      y1

def add.inv(ok: Bool, +w: Nat, +all: Bls(), +a: Gb.Hoists(), +t: Gb.Hoists(), +f: Nt.Fn, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +b: Fl.Block, +fk: Forks(), +q: {Is.now(Size(b), a, fk, f, g, as) == ok : Bool}, +e: {Fl.Block.find(all, f) == Some{b} : May()}, +s: {Start(b) == Some{Gb.Hoist{f, g, as}} : Hm()}, inv: Inv(all, a, t)) -> Inv(all, a, Gb.Hoists.add(ok, w, Gb.Hoist{f, g, as}, t)):
  match ok:
    case False{}:
      inv
    case True{}:
      k => x => +h => set.inv(U32.is_eq(k, U32.from_nat(w)), all, a, t, Gb.Hoist{f, g, as}, U32.from_nat(w), k, x, {==}, h, (b, (e, (s, and.skip(Nt.Nat.fits(Sl.Fn.num(f)), Gb.Entry.is_some(Fk.Frames.at(fk, g)), Bool.and(Gb.Atoms.are_early(as, Size(b)), Maybe.is_none(&2, Gb.Hoist, Gb.Hoists.get(a, g))), q)))), inv)

def step.inv(m: Hm(), +all: Bls(), +a: Gb.Hoists(), +fk: Forks(), +t: Gb.Hoists(), +b: Fl.Block, +q: {Start(b) == m : Hm()}, +e: {Fl.Block.find(all, Jb.Name.of(b)) == Some{b} : May()}, inv: Inv(all, a, t)) -> Inv(all, a, Step.of(m, Size(b), a, fk, t)):
  match m:
    case None{}:
      inv
    case Some{Gb.Hoist{+f, +g, +as}}:
      add.inv(Is.now(Size(b), a, fk, f, g, as), Sl.Fn.num(f), all, a, t, f, g, as, b, fk, {==}, (%start.name(b, f, g, as, q) : {Fl.Block.find(all, _) == Some{b} : May()}; e), q, inv)

def of.inv(cs: Bls(), +all: Bls(), +a: Gb.Hoists(), +fk: Forks(), +t: Gb.Hoists(), s: Sub(cs, all), inv: Inv(all, a, t)) -> Inv(all, a, Gb.Hoists.of(cs, a, fk, t)):
  match cs:
    case Nil{}:
      inv
    case Con{+b, +rest}:
      (x, y) = s
      %Equal.sym(Gb.Hoists(), Gb.Hoists.of(Con{b, rest}, a, fk, t), Gb.Hoists.of(rest, a, fk, Step.of(Start(b), Size(b), a, fk, t)), of.con(b, rest, a, fk, t)) : Inv(all, a, _)
      of.inv(rest, all, a, fk, Step.of(Start(b), Size(b), a, fk, t), y, step.inv(Start(b), all, a, fk, t, b, {==}, x, inv))

def none.inv(+all: Bls(), +a: Gb.Hoists()) -> Inv(all, a, Bt.BitTree.none{}):
  k => x => e => K.none.some(Gb.Hoist, Entry(all, a, x), x, (%Bp.get32.none(Gb.Hoist, k) : {_ == Some{x} : Hm()}; e))

def All(+bs: Bls()) -> Gb.Hoists():
  Gb.Hoists.all(bs, Bt.BitTree.none{})

def table.if(low: Bool, +bs: Bls(), +h: Nt.Home, +o: T(Fs.Blocks.are_of(bs, h, 0n))) -> Inv(bs, All(bs), Gb.Blocks.hoists.if(low, bs)):
  match low:
    case False{}:
      none.inv(bs, All(bs))
    case True{}:
      of.inv(bs, bs, All(bs), Fk.Frames.index(bs, Bt.BitTree.none{}), Bt.BitTree.none{}, sub.refl(bs, h, 0n, o), none.inv(bs, All(bs)))

# a table whose new blocks do not fit has no entry
def fit.if(fit: Bool, +bs: Bls(), +t: Gb.Hoists(), i: Inv(bs, All(bs), t)) -> Inv(bs, All(bs), Gb.Hoists.if(fit, t)):
  match fit:
    case True{}:
      i
    case False{}:
      none.inv(bs, All(bs))

def table.inv(+bs: Bls(), +h: Nt.Home, +o: T(Fs.Blocks.are_of(bs, h, 0n))) -> Inv(bs, All(bs), H.Home.hoists(bs)):
  +low = Bool.and(Nat.is_lt(List.length(&2, Fl.Block, bs), U32.to_nat(1048576)), Gb.Blocks.are_low(bs))
  +t = Gb.Blocks.hoists.if(low, bs)
  fit.if(Dr.Blocks.fit(Gb.Blocks.early(bs, t)), bs, t, table.if(low, bs, h, o))

def Hoist.name(x: Gb.Hoist) -> Nt.Fn:
  match x:
    case Gb.Hoist{f, _, _}:
      f

# an entry has the name that it is looked for
def at.if(z: Bool, +e: Nt.Fn, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +f: Nt.Fn, +x: Gb.Hoist, +q: {Nt.Fn.is_eq(e, f) == z : Bool}, h: {Bool.pick(Hm(), z, Some{Gb.Hoist{e, g, as}}, None{}) == Some{x} : Hm()}) -> K.P2({Hoist.name(x) == f : Nt.Fn}, {Some{Gb.Hoist{e, g, as}} == Some{x} : Hm()}):
  match z:
    case False{}:
      K.none.some(Gb.Hoist, K.P2({Hoist.name(x) == f : Nt.Fn}, {Some{Gb.Hoist{e, g, as}} == Some{x} : Hm()}), x, h)
    case True{}:
      +i = {h : {Some{Gb.Hoist{e, g, as}} == Some{x} : Hm()}}
      ((%K.some.inj(Gb.Hoist, Gb.Hoist{e, g, as}, x, i) : {Hoist.name(_) == f : Nt.Fn}; Same.fn.eq(e, f, q)), i)

def at.is(m: Hm(), +f: Nt.Fn, +x: Gb.Hoist, h: {Gb.Hoist.at(m, f) == Some{x} : Hm()}) -> K.P2({Hoist.name(x) == f : Nt.Fn}, {m == Some{x} : Hm()}):
  match m:
    case None{}:
      K.none.some(Gb.Hoist, K.P2({Hoist.name(x) == f : Nt.Fn}, {None{} == Some{x} : Hm()}), x, h)
    case Some{Gb.Hoist{+e, +g, +as}}:
      at.if(Nt.Fn.is_eq(e, f), e, g, as, f, x, {==}, h)

# LAW: an entry of the table is a block that pushes first
def entry(+bs: Bls(), +h: Nt.Home, +o: T(Fs.Blocks.are_of(bs, h, 0n)), +f: Nt.Fn, +x: Gb.Hoist, +e: {Gb.Hoists.get(H.Home.hoists(bs), f) == Some{x} : Hm()}) -> K.P2({Hoist.name(x) == f : Nt.Fn}, Entry(bs, All(bs), x)):
  +w = at.is(Get(H.Home.hoists(bs), Key(f)), f, x, e)
  (K.p2.fst({Hoist.name(x) == f : Nt.Fn}, {Get(H.Home.hoists(bs), Key(f)) == Some{x} : Hm()}, w), table.inv(bs, h, o)(Key(f), x, K.p2.snd({Hoist.name(x) == f : Nt.Fn}, {Get(H.Home.hoists(bs), Key(f)) == Some{x} : Hm()}, w)))

def last.fine(a: Bool, b: Bool, -c: Bool, h: T(Bool.and(a, Bool.and(b, c)))) -> T(Bool.and(a, b)):
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      h
    case False{} _:
      h

def none.some(+bs: Bls(), +h: Nt.Home, +o: T(Fs.Blocks.are_of(bs, h, 0n)), +g: Nt.Fn, +g0: Nt.Fn, +k: Nt.Fn, +as: List<&2, Fl.Atom>, +n: T(Maybe.is_none(&2, Gb.Hoist, Gb.Hoists.get(All(bs), g))), w: K.P2({g0 == g : Nt.Fn}, Entry(bs, All(bs), Gb.Hoist{g0, k, as}))) -> {Some{Gb.Hoist{g0, k, as}} == None{} : Hm()}:
  (+e, r) = w
  (+b, r1) = r
  (+f1, r2) = r1
  (+s, +l) = r2
  +y = all.has(bs, Bt.BitTree.none{}, h, 0n, o, g0, b, k, as, f1, s, last.fine(Nt.Nat.fits(Sl.Fn.num(g0)), Gb.Atoms.are_early(as, Size(b)), Maybe.is_none(&2, Gb.Hoist, Gb.Hoists.get(All(bs), k)), l))
  K.ff({Some{Gb.Hoist{g0, k, as}} == None{} : Hm()}, (%y : T(Maybe.is_none(&2, Gb.Hoist, _)); (%Equal.sym(Nt.Fn, g0, g, e) : T(Maybe.is_none(&2, Gb.Hoist, Gb.Hoists.get(All(bs), _))); n)))

def none.if(m: Hm(), +bs: Bls(), +h: Nt.Home, +o: T(Fs.Blocks.are_of(bs, h, 0n)), +g: Nt.Fn, +q: {Gb.Hoists.get(H.Home.hoists(bs), g) == m : Hm()}, +n: T(Maybe.is_none(&2, Gb.Hoist, Gb.Hoists.get(All(bs), g)))) -> {m == None{} : Hm()}:
  match m:
    case None{}:
      {==}
    case Some{Gb.Hoist{+g0, +k, +as}}:
      none.some(bs, h, o, g, g0, k, as, n, entry(bs, h, o, g, Gb.Hoist{g0, k, as}, q))

def last.none(a: Bool, b: Bool, -c: Bool, h: T(Bool.and(a, Bool.and(b, c)))) -> T(c):
  match a b:
    case True{} True{}:
      h
    case True{} False{}:
      K.ff(T(c), h)
    case False{} _:
      K.ff(T(c), h)

# LAW: the frame that an entry pushes has none
def entry.last(+n: Nat, +bs: Bls(), +h: Nt.Home, +o: T(Fs.Blocks.are_of(bs, h, 0n)), +f: Nt.Fn, +g: Nt.Fn, +as: List<&2, Fl.Atom>, l: T(Is.last(n, All(bs), f, g, as))) -> {Gb.Hoists.get(H.Home.hoists(bs), g) == None{} : Hm()}:
  none.if(Gb.Hoists.get(H.Home.hoists(bs), g), bs, h, o, g, {==}, last.none(Nt.Nat.fits(Sl.Fn.num(f)), Gb.Atoms.are_early(as, n), Maybe.is_none(&2, Gb.Hoist, Gb.Hoists.get(All(bs), g)), l))
