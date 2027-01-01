# flat: the bounds of the codes that make a block
# ===============================================
#
# A frame, a function and a thunk hold a block. It captures no value, or one: a constant is not
# in the cell, and any other value is a word of it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../../../Compiler/Flat/proofs/bytes.bend as By
import ./bytes_env.bend as En
import ./bytes_piece.bend as Pi
import ./bytes_fits.bend as Fi
import ./bytes_flat.bend as Ft
import ./bytes_fun.bend as Fu
import ./bytes_state.bend as Sa
import ./bytes_load.bend as Ld
import ./bytes_block.bend as Bk
import ../../../../Shared/proofs/nums.bend as Nu

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# Blocks
# ------

def Body(+f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, +z: Fi.Cls, +l2: Nat, +k2: Nt.Exp, +nk2: Nat) -> Type:
  @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> ->
    @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, l2, Fi.Cls.r(z)) -> @+hk: En.Near(k2, nk2, l2, Fi.Cls.r(z)) ->
    @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Fa.Code.flat(f, o, Fa.Env.of(e2), n2, bs, u), z, n2, es2, k2, l2, t, w, 0n, Nat.add(By.Code.cost(f, Fi.Cls.r(z), Fi.Cls.o(z), kn2, nk2, False{}), Fi.Load(bs)))

def BlkCost(+f: Cd.Code, +kn: List<&2, By.Know>, +l2: Nat, +nk2: Nat) -> Nat:
  By.Block.cost(f, kn, l2, nk2, By.Code.cost(f, 1n, 2n, kn, nk2, False{}), By.Code.cost(f, 2n, 3n, kn, nk2, False{}), By.Code.cost(f, 5n, 5n, kn, nk2, False{}))

def PushC1(rest: List<&2, Fl.Block> -> Nat -> Fa.Flat, +z: Fi.Cls, +n: Nat, +es: List<&2, Nt.Exp>, +l: Nat, +t: U32, +w: Pi.Reg, +x: Nat) -> Type:
  @+p1: Nat -> @+c: Fi.Cells(True{}, 1n+l, p1) -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(rest(bs2, u2), z, n, es, Nt.Exp.loc{l}, 1n+l, t, w, p1, Nat.add(x, Fi.Load(bs2)))

def HoldC0(rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>) -> Type:
  @+v: Fl.Val -> @+hv: {Nat.is_le(En.Imm(v), 8n) == True{} : Bool} -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(rest(bs2, u2, Fl.Atom.imm{v}, n), z, n, es, k, l, t, w, p, Nat.add(By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.imm{}]), nk, late), Fi.Load(bs2)))

def HoldC1(rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>) -> Type:
  @+p1: Nat -> @+c: Fi.Cells(True{}, 1n+l, p1) -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, p1, Nat.add(By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z))]), nk, True{}), Fi.Load(bs2)))

# the block of the code of r for the way v, which starts with n values, and the blocks of r
def Loads(r: Fa.Flat, f: Nt.Fn, v: Fl.Way, n: Nat, b: Nat) -> Data:
  match r:
    case Fa.Flat{c, bs, _}:
      {Nat.is_le(Fi.Load(Con{Fl.Block{f, v, n, c}, bs}), b) == True{} : Bool}

# a new block goes in front of the others
def block.next(r: Fa.Flat, +o: Fa.Place, +v: Fl.Way, +n2: Nat, -next: Nt.Fn -> List<&2, Fl.Block> -> Nat -> Fa.Flat, +z: Fi.Cls, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +b: Nat, +c: Nat,
  h: @+f: Nt.Fn -> Loads(r, f, v, n2, c), go: @+f: Nt.Fn -> @+bs: List<&2, Fl.Block> -> @+u: Nat -> @+e: {Nat.is_le(Fi.Load(bs), c) == True{} : Bool} -> Fi.Fits(next(f, bs, u), z, n, es, k, l, t, w, p, b)) -> Fi.Fits(Fa.Flat.block(r, o, v, n2, next), z, n, es, k, l, t, w, p, b):
  match r:
    case Fa.Flat{+d, +bs, +u}:
      +f = Fa.Place.fn(o, u)
      go(f, Con{Fl.Block{f, v, n2, d}, bs}, 1n+u, h(f))

def run.blk(+f: Cd.Code, +o: Fa.Place, +l2: Nat, +ok: Ld.Four(l2), +g: Nt.Fn, +e2: List<&2, Fl.Atom>, +kn2: List<&2, By.Know>, +n2: Nat, +es2: List<&2, Nt.Exp>, +k2: Nt.Exp, +nk2: Nat, +bs: List<&2, Fl.Block>, +u: Nat,
  +s1: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, l2, 1n), s2: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, l2, 2n), s5: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, l2, 5n),
  +h1: En.Near(k2, nk2, l2, 1n), h2: En.Near(k2, nk2, l2, 2n), h5: En.Near(k2, nk2, l2, 5n),
  b1: Body(f, o, bs, u, Fi.Cls.small{}, l2, k2, nk2), b2: Body(f, o, bs, u, Fi.Cls.mid{}, l2, k2, nk2), b3: Body(f, o, bs, u, Fi.Cls.large{}, l2, k2, nk2)) ->
  Bk.Holds(Fa.Code.flat(f, o, Fa.Env.of(e2), n2, bs, u), g, l2, n2, es2, k2, Nat.add(BlkCost(f, kn2, l2, nk2), Fi.Load(bs))):
  Bk.block(f, o, l2, ok, g, Fa.Env.of(e2), kn2, n2, es2, k2, nk2, bs, u,
    By.Code.cost(f, 1n, 2n, kn2, nk2, False{}), By.Code.cost(f, 2n, 3n, kn2, nk2, False{}), By.Code.cost(f, 5n, 5n, kn2, nk2, False{}),
    s1, h1, t => w => b1(e2, n2, kn2, es2, s1, h1, t, w), t => w => b2(e2, n2, kn2, es2, s2, h2, t, w), t => w => b3(e2, n2, kn2, es2, s5, h5, t, w))

# what Select starts a block with, for each way
def loads.frame.none(r: Fa.Flat, -f: Nt.Fn, -b: Nat, h: Bk.Holds(r, f, 2n, 1n, [Nt.Exp.loc{0n}], Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, b)) -> Loads(r, f, Fl.Way.frame{}, 1n, b):
  match r:
    case Fa.Flat{_, _, _}:
      h

def loads.frame.value(r: Fa.Flat, -f: Nt.Fn, -b: Nat, h: Bk.Holds(r, f, 2n, 2n, [Nt.Exp.load{Nt.Exp.loc{1n}, 2n}, Nt.Exp.loc{0n}], Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, b)) -> Loads(r, f, Fl.Way.frame{}, 2n, b):
  match r:
    case Fa.Flat{_, _, _}:
      h

def loads.live.none(r: Fa.Flat, -f: Nt.Fn, -b: Nat, h: Bk.Holds(r, f, 3n, 1n, [Nt.Exp.loc{1n}], Nt.Exp.loc{2n}, b)) -> Loads(r, f, Fl.Way.fun{False{}}, 1n, b):
  match r:
    case Fa.Flat{_, _, _}:
      h

def loads.live.value(r: Fa.Flat, -f: Nt.Fn, -b: Nat, h: Bk.Holds(r, f, 3n, 2n, [Nt.Exp.load{Nt.Exp.loc{0n}, 1n}, Nt.Exp.loc{1n}], Nt.Exp.loc{2n}, b)) -> Loads(r, f, Fl.Way.fun{False{}}, 2n, b):
  match r:
    case Fa.Flat{_, _, _}:
      h

def loads.dead.none(r: Fa.Flat, -f: Nt.Fn, -b: Nat, h: Bk.Holds(r, f, 4n, 1n, [Nt.Exp.loc{1n}], Nt.Exp.loc{2n}, b)) -> Loads(r, f, Fl.Way.fun{True{}}, 1n, b):
  match r:
    case Fa.Flat{_, _, _}:
      h

def loads.dead.value(r: Fa.Flat, -f: Nt.Fn, -b: Nat, h: Bk.Holds(r, f, 4n, 2n, [Nt.Exp.load{Nt.Exp.loc{0n}, 1n}, Nt.Exp.loc{1n}], Nt.Exp.loc{2n}, b)) -> Loads(r, f, Fl.Way.fun{True{}}, 2n, b):
  match r:
    case Fa.Flat{_, _, _}:
      h

def loads.exp.none(r: Fa.Flat, -f: Nt.Fn, -b: Nat, h: Bk.Holds(r, f, 2n, 0n, Nil{}, Nt.Exp.loc{1n}, b)) -> Loads(r, f, Fl.Way.exp{}, 0n, b):
  match r:
    case Fa.Flat{_, _, _}:
      h

def loads.exp.value(r: Fa.Flat, -f: Nt.Fn, -b: Nat, h: Bk.Holds(r, f, 2n, 1n, [Nt.Exp.load{Nt.Exp.loc{0n}, 1n}], Nt.Exp.loc{1n}, b)) -> Loads(r, f, Fl.Way.exp{}, 1n, b):
  match r:
    case Fa.Flat{_, _, _}:
      h

# the bytes of the cells after one cell more
def cells.more(-late: Bool, +l: Nat, +p: Nat, cs: Fi.Cells(late, l, p)) -> Fi.Cells(True{}, 1n+l, Nat.add(p, Nu.n16())):
  (_, h) = cs
  (Unit{}, Li.lin([p, l], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{Nu.n24(), Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{Nu.n16()}}, Li.Ex.mul{Nu.n24(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, (h, {==})))

def cells.most(-late: Bool, +l: Nat, +p: Nat, cs: Fi.Cells(late, l, p)) -> Fi.Cells(True{}, 1n+l, Nat.add(p, Nu.n24())):
  (_, h) = cs
  (Unit{}, Li.lin([p, l], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{Nu.n24(), Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{Nu.n24()}}, Li.Ex.mul{Nu.n24(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, (h, {==})))

# Frames
# ------

# the frame in front of the next code: s2 are the bytes of the blocks with this one, c is its cost
def push.step.none(+rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +x: Nat, +s2: Nat, +c: Nat, +b: Nat, +g: Nt.Fn, +cs: Fi.Cells(late, l, p), +hk: En.Near(k, nk, l, Fi.Cls.r(z)), h: Fi.Fits(rr, z, n, es, Nt.Exp.loc{l}, 1n+l, t, w, Nat.add(p, Nu.n16()), Nat.add(x, s2)), e: Le(s2, Nat.add(c, b))) ->
  Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.push{g, Nil{}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), Nat.add(nk, Nat.add(0n, Nat.add(c, x)))), b)):
  Fi.up(Fa.Flat.with(rr, d => Fl.Code.push{g, Nil{}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), nk), Nat.add(x, s2)), Nat.add(Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), Nat.add(nk, Nat.add(0n, Nat.add(c, x)))), b), Ft.push0(rr, z, late, n, es, k, l, t, w, p, g, nk, Nat.add(x, s2), cs, hk, h), Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), nk, 0n, x, s2, c, b], [Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{4n}}}}}, Li.Ex.v{7n}}, {==}, (e, {==})))

def push.step.value(+rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +j: Nat, +na: Nat, +ha: En.Near(Ft.Wd(n, es, Fl.Atom.loc{j}), na, l, Fi.Cls.r(z)), +x: Nat, +s2: Nat, +c: Nat, +b: Nat, +g: Nt.Fn, +cs: Fi.Cells(late, l, p), +hk: En.Near(k, nk, l, Fi.Cls.r(z)), h: Fi.Fits(rr, z, n, es, Nt.Exp.loc{l}, 1n+l, t, w, Nat.add(p, Nu.n24()), Nat.add(x, s2)), e: Le(s2, Nat.add(c, b))) ->
  Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.push{g, [Fl.Atom.loc{j}], d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), Nat.add(nk, Nat.add(Nat.add(Nat.add(4n, Nat.add(Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(na, 0n)), Nat.add(c, x)))), b)):
  Fi.up(Fa.Flat.with(rr, d => Fl.Code.push{g, [Fl.Atom.loc{j}], d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nu.n31(), Nat.add(Nat.mul(5n, Fi.Cls.r(z)), Nat.mul(3n, Fi.Cls.o(z)))), Nat.add(nk, na)), Nat.add(x, s2)), Nat.add(Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), Nat.add(nk, Nat.add(Nat.add(Nat.add(4n, Nat.add(Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(na, 0n)), Nat.add(c, x)))), b), Ft.push1(rr, z, late, n, es, k, l, t, w, p, g, Fl.Atom.loc{j}, nk, na, Nat.add(x, s2), cs, hk, ha, h), Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), nk, na, x, s2, c, b], [Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n31()}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{0n}}, Li.Ex.mul{3n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{4n}}}}}, Li.Ex.v{7n}}, {==}, (e, {==})))

def push.none(+f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: Body(f, o, bs, u, Fi.Cls.small{}, 2n, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 6n), b2: Body(f, o, bs, u, Fi.Cls.mid{}, 2n, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 6n), b3: Body(f, o, bs, u, Fi.Cls.large{}, 2n, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 6n), rest: List<&2, Fl.Block> -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +x: Nat, +cs: Fi.Cells(late, l, p), +hk: En.Near(k, nk, l, Fi.Cls.r(z)), c1: PushC1(rest, z, n, es, l, t, w, x)) ->
  Fi.Fits(Fa.Flat.block(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, bs, u), o, Fl.Way.frame{}, 1n, g => bs2 => u2 => Fa.Flat.with(rest(bs2, u2), d => Fl.Code.push{g, Nil{}, d})), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), Nat.add(nk, Nat.add(0n, Nat.add(BlkCost(f, [By.Know.at{2n}], 2n, 6n), x)))), Fi.Load(bs))):
  +bc = BlkCost(f, [By.Know.at{2n}], 2n, 6n)
  block.next(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, bs, u), o, Fl.Way.frame{}, 1n, g => bs2 => u2 => Fa.Flat.with(rest(bs2, u2), d => Fl.Code.push{g, Nil{}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), Nat.add(nk, Nat.add(0n, Nat.add(bc, x)))), Fi.Load(bs)), Nat.add(bc, Fi.Load(bs)),
    g => loads.frame.none(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, bs, u), g, Nat.add(bc, Fi.Load(bs)), run.blk(f, o, 2n, Unit{}, g, [Fl.Atom.loc{0n}], [By.Know.at{2n}], 1n, [Nt.Exp.loc{0n}], Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 6n, bs, u, Sa.frame.none(1n), Sa.frame.none(2n), Sa.frame.none(5n), ({==}, ({==}, Sa.near.first(1n))), ({==}, ({==}, Sa.near.first(2n))), ({==}, ({==}, Sa.near.first(5n))), b1, b2, b3)),
    g => bs2 => u2 => e => push.step.none(rest(bs2, u2), z, late, n, es, k, l, t, w, p, nk, x, Fi.Load(bs2), bc, Fi.Load(bs), g, cs, hk, c1(Nat.add(p, Nu.n16()), cells.more(late, l, p, cs), bs2, u2), e))

def push.const(+f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: Body(f, o, bs, u, Fi.Cls.small{}, 2n, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 6n), b2: Body(f, o, bs, u, Fi.Cls.mid{}, 2n, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 6n), b3: Body(f, o, bs, u, Fi.Cls.large{}, 2n, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 6n), rest: List<&2, Fl.Block> -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +x: Nat, +v: Fl.Val, +kc: By.Know, +hc: Sa.Const(kc, v), +cs: Fi.Cells(late, l, p), +hk: En.Near(k, nk, l, Fi.Cls.r(z)), c1: PushC1(rest, z, n, es, l, t, w, x)) ->
  Fi.Fits(Fa.Flat.block(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.imm{v}, Fl.Atom.loc{0n}]), 1n, bs, u), o, Fl.Way.frame{}, 1n, g => bs2 => u2 => Fa.Flat.with(rest(bs2, u2), d => Fl.Code.push{g, Nil{}, d})), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), Nat.add(nk, Nat.add(0n, Nat.add(BlkCost(f, [kc, By.Know.at{2n}], 2n, 6n), x)))), Fi.Load(bs))):
  +bc = BlkCost(f, [kc, By.Know.at{2n}], 2n, 6n)
  block.next(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.imm{v}, Fl.Atom.loc{0n}]), 1n, bs, u), o, Fl.Way.frame{}, 1n, g => bs2 => u2 => Fa.Flat.with(rest(bs2, u2), d => Fl.Code.push{g, Nil{}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), Nat.add(nk, Nat.add(0n, Nat.add(bc, x)))), Fi.Load(bs)), Nat.add(bc, Fi.Load(bs)),
    g => loads.frame.none(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.imm{v}, Fl.Atom.loc{0n}]), 1n, bs, u), g, Nat.add(bc, Fi.Load(bs)), run.blk(f, o, 2n, Unit{}, g, [Fl.Atom.imm{v}, Fl.Atom.loc{0n}], [kc, By.Know.at{2n}], 1n, [Nt.Exp.loc{0n}], Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 6n, bs, u, Sa.frame.const(1n, kc, v, hc), Sa.frame.const(2n, kc, v, hc), Sa.frame.const(5n, kc, v, hc), ({==}, ({==}, Sa.near.first(1n))), ({==}, ({==}, Sa.near.first(2n))), ({==}, ({==}, Sa.near.first(5n))), b1, b2, b3)),
    g => bs2 => u2 => e => push.step.none(rest(bs2, u2), z, late, n, es, k, l, t, w, p, nk, x, Fi.Load(bs2), bc, Fi.Load(bs), g, cs, hk, c1(Nat.add(p, Nu.n16()), cells.more(late, l, p, cs), bs2, u2), e))

def push.value(+f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: Body(f, o, bs, u, Fi.Cls.small{}, 2n, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 6n), b2: Body(f, o, bs, u, Fi.Cls.mid{}, 2n, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 6n), b3: Body(f, o, bs, u, Fi.Cls.large{}, 2n, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 6n), rest: List<&2, Fl.Block> -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +x: Nat, +j: Nat, +na: Nat, +ha: En.Near(Ft.Wd(n, es, Fl.Atom.loc{j}), na, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p), +hk: En.Near(k, nk, l, Fi.Cls.r(z)), c1: PushC1(rest, z, n, es, l, t, w, x)) ->
  Fi.Fits(Fa.Flat.block(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{1n}, Fl.Atom.loc{0n}]), 2n, bs, u), o, Fl.Way.frame{}, 2n, g => bs2 => u2 => Fa.Flat.with(rest(bs2, u2), d => Fl.Code.push{g, [Fl.Atom.loc{j}], d})), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), Nat.add(nk, Nat.add(Nat.add(Nat.add(4n, Nat.add(Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(na, 0n)), Nat.add(BlkCost(f, [By.Know.at{6n}, By.Know.at{2n}], 2n, 6n), x)))), Fi.Load(bs))):
  +bc = BlkCost(f, [By.Know.at{6n}, By.Know.at{2n}], 2n, 6n)
  block.next(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{1n}, Fl.Atom.loc{0n}]), 2n, bs, u), o, Fl.Way.frame{}, 2n, g => bs2 => u2 => Fa.Flat.with(rest(bs2, u2), d => Fl.Code.push{g, [Fl.Atom.loc{j}], d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), Nat.add(nk, Nat.add(Nat.add(Nat.add(4n, Nat.add(Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(na, 0n)), Nat.add(bc, x)))), Fi.Load(bs)), Nat.add(bc, Fi.Load(bs)),
    g => loads.frame.value(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{1n}, Fl.Atom.loc{0n}]), 2n, bs, u), g, Nat.add(bc, Fi.Load(bs)), run.blk(f, o, 2n, Unit{}, g, [Fl.Atom.loc{1n}, Fl.Atom.loc{0n}], [By.Know.at{6n}, By.Know.at{2n}], 2n, [Nt.Exp.load{Nt.Exp.loc{1n}, 2n}, Nt.Exp.loc{0n}], Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 6n, bs, u, Sa.frame.value(1n), Sa.frame.value(2n), Sa.frame.value(5n), ({==}, ({==}, Sa.near.first(1n))), ({==}, ({==}, Sa.near.first(2n))), ({==}, ({==}, Sa.near.first(5n))), b1, b2, b3)),
    g => bs2 => u2 => e => push.step.value(rest(bs2, u2), z, late, n, es, k, l, t, w, p, nk, j, na, ha, x, Fi.Load(bs2), bc, Fi.Load(bs), g, cs, hk, c1(Nat.add(p, Nu.n24()), cells.most(late, l, p, cs), bs2, u2), e))

# Functions and thunks
# --------------------

# a constant in place of the cell: the next code has it
def hold.none(rr: Fa.Flat, +z: Fi.Cls, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +x: Nat, +s2: Nat, +c: Nat, +b: Nat, h: Fi.Fits(rr, z, n, es, k, l, t, w, p, Nat.add(x, s2)), e: Le(s2, Nat.add(c, b))) -> Fi.Fits(rr, z, n, es, k, l, t, w, p, Nat.add(Nat.add(0n, Nat.add(c, x)), b)):
  Fi.up(rr, z, n, es, k, l, t, w, p, Nat.add(x, s2), Nat.add(Nat.add(0n, Nat.add(c, x)), b), h, Li.lin([x, s2, c, b], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}}, Li.Ex.v{3n}}, {==}, (e, {==})))

def hold.le(+r: Nat, +o: Nat, +na: Nat, +x: Nat, +s2: Nat, +c: Nat, +b: Nat, e: Le(s2, Nat.add(c, b))) ->
  Le(Nat.add(Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, r), Nat.mul(2n, o))), na), Nat.add(x, s2)), Nat.add(Nat.add(Nat.add(Nat.add(Nu.n23(), Nat.add(Nat.mul(3n, r), o)), Nat.add(Nat.add(4n, Nat.add(r, o)), Nat.add(na, 0n))), Nat.add(c, x)), b)):
  Li.lin([r, o, na, x, s2, c, b], [Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n23()}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{3n}}}, Li.Ex.v{6n}}, {==}, (e, {==}))

def hold.fun(+rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +g: Nt.Fn, +j: Nat, +na: Nat, +ha: En.Near(Ft.Wd(n, es, Fl.Atom.loc{j}), na, l, Fi.Cls.r(z)), +x: Nat, +s2: Nat, +c: Nat, +b: Nat, +cs: Fi.Cells(late, l, p), h: Fi.Fits(rr, z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, Nat.add(p, Nu.n16()), Nat.add(x, s2)), e: Le(s2, Nat.add(c, b))) -> Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.op{Fl.Op.fun{g, [Fl.Atom.loc{j}]}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nat.add(Nu.n23(), Nat.add(Nat.mul(3n, Fi.Cls.r(z)), Fi.Cls.o(z))), Nat.add(Nat.add(4n, Nat.add(Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(na, 0n))), Nat.add(c, x)), b)):
  Fi.up(Fa.Flat.with(rr, d => Fl.Code.op{Fl.Op.fun{g, [Fl.Atom.loc{j}]}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), na), Nat.add(x, s2)), Nat.add(Nat.add(Nat.add(Nat.add(Nu.n23(), Nat.add(Nat.mul(3n, Fi.Cls.r(z)), Fi.Cls.o(z))), Nat.add(Nat.add(4n, Nat.add(Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(na, 0n))), Nat.add(c, x)), b), Ft.fn(rr, z, late, n, es, k, l, t, w, p, g, Fl.Atom.loc{j}, na, Nat.add(x, s2), cs, ha, h), hold.le(Fi.Cls.r(z), Fi.Cls.o(z), na, x, s2, c, b, e))

def hold.exp(+rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +g: Nt.Fn, +j: Nat, +na: Nat, +ha: En.Near(Ft.Wd(n, es, Fl.Atom.loc{j}), na, l, Fi.Cls.r(z)), +x: Nat, +s2: Nat, +c: Nat, +b: Nat, +cs: Fi.Cells(late, l, p), h: Fi.Fits(rr, z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, Nat.add(p, Nu.n16()), Nat.add(x, s2)), e: Le(s2, Nat.add(c, b))) -> Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.op{Fl.Op.exp{g, [Fl.Atom.loc{j}]}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nat.add(Nu.n23(), Nat.add(Nat.mul(3n, Fi.Cls.r(z)), Fi.Cls.o(z))), Nat.add(Nat.add(4n, Nat.add(Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(na, 0n))), Nat.add(c, x)), b)):
  Fi.up(Fa.Flat.with(rr, d => Fl.Code.op{Fl.Op.exp{g, [Fl.Atom.loc{j}]}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), na), Nat.add(x, s2)), Nat.add(Nat.add(Nat.add(Nat.add(Nu.n23(), Nat.add(Nat.mul(3n, Fi.Cls.r(z)), Fi.Cls.o(z))), Nat.add(Nat.add(4n, Nat.add(Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(na, 0n))), Nat.add(c, x)), b), Ft.thunk(rr, z, late, n, es, k, l, t, w, p, g, Fl.Atom.loc{j}, na, Nat.add(x, s2), cs, ha, h), hold.le(Fi.Cls.r(z), Fi.Cls.o(z), na, x, s2, c, b, e))

def live.none(+f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: Body(f, o, bs, u, Fi.Cls.small{}, 3n, Nt.Exp.loc{2n}, 2n), b2: Body(f, o, bs, u, Fi.Cls.mid{}, 3n, Nt.Exp.loc{2n}, 2n), b3: Body(f, o, bs, u, Fi.Cls.large{}, 3n, Nt.Exp.loc{2n}, 2n), rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>, +cs: Fi.Cells(late, l, p), c0: HoldC0(rest, z, late, n, es, k, l, t, w, p, nk, d, kn)) ->
  Fi.Fits(Fa.Flat.block(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, bs, u), o, Fl.Way.fun{False{}}, 1n, g => bs2 => u2 => rest(bs2, u2, Fl.Atom.imm{Fl.Val.fun{g, Fl.Val.nil{}}}, n)), z, n, es, k, l, t, w, p, Nat.add(Nat.add(0n, Nat.add(BlkCost(f, [By.Know.at{2n}], 3n, 2n), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.imm{}]), nk, late))), Fi.Load(bs))):
  +bc = BlkCost(f, [By.Know.at{2n}], 3n, 2n)
  +dc = By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.imm{}]), nk, late)
  block.next(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, bs, u), o, Fl.Way.fun{False{}}, 1n, g => bs2 => u2 => rest(bs2, u2, Fl.Atom.imm{Fl.Val.fun{g, Fl.Val.nil{}}}, n), z, n, es, k, l, t, w, p, Nat.add(Nat.add(0n, Nat.add(bc, dc)), Fi.Load(bs)), Nat.add(bc, Fi.Load(bs)),
    g => loads.live.none(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, bs, u), g, Nat.add(bc, Fi.Load(bs)), run.blk(f, o, 3n, Unit{}, g, [Fl.Atom.loc{0n}], [By.Know.at{2n}], 1n, [Nt.Exp.loc{1n}], Nt.Exp.loc{2n}, 2n, bs, u, Sa.fun.none.live(1n), Sa.fun.none.live(2n), Sa.fun.none.live(5n), ({==}, Sa.near.first(1n)), ({==}, Sa.near.first(2n)), ({==}, Sa.near.first(5n)), b1, b2, b3)),
    g => bs2 => u2 => e => hold.none(rest(bs2, u2, Fl.Atom.imm{Fl.Val.fun{g, Fl.Val.nil{}}}, n), z, n, es, k, l, t, w, p, dc, Fi.Load(bs2), bc, Fi.Load(bs), c0(Fl.Val.fun{g, Fl.Val.nil{}}, Fu.fun.word(g), bs2, u2), e))

def live.const(+f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: Body(f, o, bs, u, Fi.Cls.small{}, 3n, Nt.Exp.loc{2n}, 2n), b2: Body(f, o, bs, u, Fi.Cls.mid{}, 3n, Nt.Exp.loc{2n}, 2n), b3: Body(f, o, bs, u, Fi.Cls.large{}, 3n, Nt.Exp.loc{2n}, 2n), rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>, +v: Fl.Val, +kc: By.Know, +hc: Sa.Const(kc, v), +cs: Fi.Cells(late, l, p), c0: HoldC0(rest, z, late, n, es, k, l, t, w, p, nk, d, kn)) ->
  Fi.Fits(Fa.Flat.block(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.imm{v}, Fl.Atom.loc{0n}]), 1n, bs, u), o, Fl.Way.fun{False{}}, 1n, g => bs2 => u2 => rest(bs2, u2, Fl.Atom.imm{Fl.Val.fun{g, Fl.Val.nil{}}}, n)), z, n, es, k, l, t, w, p, Nat.add(Nat.add(0n, Nat.add(BlkCost(f, [kc, By.Know.at{2n}], 3n, 2n), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.imm{}]), nk, late))), Fi.Load(bs))):
  +bc = BlkCost(f, [kc, By.Know.at{2n}], 3n, 2n)
  +dc = By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.imm{}]), nk, late)
  block.next(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.imm{v}, Fl.Atom.loc{0n}]), 1n, bs, u), o, Fl.Way.fun{False{}}, 1n, g => bs2 => u2 => rest(bs2, u2, Fl.Atom.imm{Fl.Val.fun{g, Fl.Val.nil{}}}, n), z, n, es, k, l, t, w, p, Nat.add(Nat.add(0n, Nat.add(bc, dc)), Fi.Load(bs)), Nat.add(bc, Fi.Load(bs)),
    g => loads.live.none(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.imm{v}, Fl.Atom.loc{0n}]), 1n, bs, u), g, Nat.add(bc, Fi.Load(bs)), run.blk(f, o, 3n, Unit{}, g, [Fl.Atom.imm{v}, Fl.Atom.loc{0n}], [kc, By.Know.at{2n}], 1n, [Nt.Exp.loc{1n}], Nt.Exp.loc{2n}, 2n, bs, u, Sa.fun.const.live(1n, kc, v, hc), Sa.fun.const.live(2n, kc, v, hc), Sa.fun.const.live(5n, kc, v, hc), ({==}, Sa.near.first(1n)), ({==}, Sa.near.first(2n)), ({==}, Sa.near.first(5n)), b1, b2, b3)),
    g => bs2 => u2 => e => hold.none(rest(bs2, u2, Fl.Atom.imm{Fl.Val.fun{g, Fl.Val.nil{}}}, n), z, n, es, k, l, t, w, p, dc, Fi.Load(bs2), bc, Fi.Load(bs), c0(Fl.Val.fun{g, Fl.Val.nil{}}, Fu.fun.word(g), bs2, u2), e))

def live.value(+f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: Body(f, o, bs, u, Fi.Cls.small{}, 3n, Nt.Exp.loc{2n}, 2n), b2: Body(f, o, bs, u, Fi.Cls.mid{}, 3n, Nt.Exp.loc{2n}, 2n), b3: Body(f, o, bs, u, Fi.Cls.large{}, 3n, Nt.Exp.loc{2n}, 2n), rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>, +j: Nat, +na: Nat, +ha: En.Near(Ft.Wd(n, es, Fl.Atom.loc{j}), na, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p), c1: HoldC1(rest, z, n, es, k, l, t, w, nk, d, kn)) ->
  Fi.Fits(Fa.Flat.block(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{1n}, Fl.Atom.loc{0n}]), 2n, bs, u), o, Fl.Way.fun{False{}}, 2n, g => bs2 => u2 => Fa.Flat.with(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), d => Fl.Code.op{Fl.Op.fun{g, [Fl.Atom.loc{j}]}, d})), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nat.add(Nu.n23(), Nat.add(Nat.mul(3n, Fi.Cls.r(z)), Fi.Cls.o(z))), Nat.add(Nat.add(4n, Nat.add(Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(na, 0n))), Nat.add(BlkCost(f, [By.Know.at{6n}, By.Know.at{2n}], 3n, 2n), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z))]), nk, True{}))), Fi.Load(bs))):
  +bc = BlkCost(f, [By.Know.at{6n}, By.Know.at{2n}], 3n, 2n)
  +dc = By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z))]), nk, True{})
  block.next(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{1n}, Fl.Atom.loc{0n}]), 2n, bs, u), o, Fl.Way.fun{False{}}, 2n, g => bs2 => u2 => Fa.Flat.with(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), d => Fl.Code.op{Fl.Op.fun{g, [Fl.Atom.loc{j}]}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nat.add(Nu.n23(), Nat.add(Nat.mul(3n, Fi.Cls.r(z)), Fi.Cls.o(z))), Nat.add(Nat.add(4n, Nat.add(Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(na, 0n))), Nat.add(bc, dc)), Fi.Load(bs)), Nat.add(bc, Fi.Load(bs)),
    g => loads.live.value(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{1n}, Fl.Atom.loc{0n}]), 2n, bs, u), g, Nat.add(bc, Fi.Load(bs)), run.blk(f, o, 3n, Unit{}, g, [Fl.Atom.loc{1n}, Fl.Atom.loc{0n}], [By.Know.at{6n}, By.Know.at{2n}], 2n, [Nt.Exp.load{Nt.Exp.loc{0n}, 1n}, Nt.Exp.loc{1n}], Nt.Exp.loc{2n}, 2n, bs, u, Sa.fun.value.live(1n), Sa.fun.value.live(2n), Sa.fun.value.live(5n), ({==}, Sa.near.first(1n)), ({==}, Sa.near.first(2n)), ({==}, Sa.near.first(5n)), b1, b2, b3)),
    g => bs2 => u2 => e => hold.fun(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), z, late, n, es, k, l, t, w, p, g, j, na, ha, dc, Fi.Load(bs2), bc, Fi.Load(bs), cs, c1(Nat.add(p, Nu.n16()), cells.more(late, l, p, cs), bs2, u2), e))

def dead.none(+f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: Body(f, o, bs, u, Fi.Cls.small{}, 4n, Nt.Exp.loc{2n}, 2n), b2: Body(f, o, bs, u, Fi.Cls.mid{}, 4n, Nt.Exp.loc{2n}, 2n), b3: Body(f, o, bs, u, Fi.Cls.large{}, 4n, Nt.Exp.loc{2n}, 2n), rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>, +cs: Fi.Cells(late, l, p), c0: HoldC0(rest, z, late, n, es, k, l, t, w, p, nk, d, kn)) ->
  Fi.Fits(Fa.Flat.block(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, bs, u), o, Fl.Way.fun{True{}}, 1n, g => bs2 => u2 => rest(bs2, u2, Fl.Atom.imm{Fl.Val.fun{g, Fl.Val.nil{}}}, n)), z, n, es, k, l, t, w, p, Nat.add(Nat.add(0n, Nat.add(BlkCost(f, [By.Know.at{2n}], 4n, 2n), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.imm{}]), nk, late))), Fi.Load(bs))):
  +bc = BlkCost(f, [By.Know.at{2n}], 4n, 2n)
  +dc = By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.imm{}]), nk, late)
  block.next(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, bs, u), o, Fl.Way.fun{True{}}, 1n, g => bs2 => u2 => rest(bs2, u2, Fl.Atom.imm{Fl.Val.fun{g, Fl.Val.nil{}}}, n), z, n, es, k, l, t, w, p, Nat.add(Nat.add(0n, Nat.add(bc, dc)), Fi.Load(bs)), Nat.add(bc, Fi.Load(bs)),
    g => loads.dead.none(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, bs, u), g, Nat.add(bc, Fi.Load(bs)), run.blk(f, o, 4n, Unit{}, g, [Fl.Atom.loc{0n}], [By.Know.at{2n}], 1n, [Nt.Exp.loc{1n}], Nt.Exp.loc{2n}, 2n, bs, u, Sa.fun.none.dead(1n), Sa.fun.none.dead(2n), Sa.fun.none.dead(5n), ({==}, Sa.near.first(1n)), ({==}, Sa.near.first(2n)), ({==}, Sa.near.first(5n)), b1, b2, b3)),
    g => bs2 => u2 => e => hold.none(rest(bs2, u2, Fl.Atom.imm{Fl.Val.fun{g, Fl.Val.nil{}}}, n), z, n, es, k, l, t, w, p, dc, Fi.Load(bs2), bc, Fi.Load(bs), c0(Fl.Val.fun{g, Fl.Val.nil{}}, Fu.fun.word(g), bs2, u2), e))

def dead.const(+f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: Body(f, o, bs, u, Fi.Cls.small{}, 4n, Nt.Exp.loc{2n}, 2n), b2: Body(f, o, bs, u, Fi.Cls.mid{}, 4n, Nt.Exp.loc{2n}, 2n), b3: Body(f, o, bs, u, Fi.Cls.large{}, 4n, Nt.Exp.loc{2n}, 2n), rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>, +v: Fl.Val, +kc: By.Know, +hc: Sa.Const(kc, v), +cs: Fi.Cells(late, l, p), c0: HoldC0(rest, z, late, n, es, k, l, t, w, p, nk, d, kn)) ->
  Fi.Fits(Fa.Flat.block(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.imm{v}, Fl.Atom.loc{0n}]), 1n, bs, u), o, Fl.Way.fun{True{}}, 1n, g => bs2 => u2 => rest(bs2, u2, Fl.Atom.imm{Fl.Val.fun{g, Fl.Val.nil{}}}, n)), z, n, es, k, l, t, w, p, Nat.add(Nat.add(0n, Nat.add(BlkCost(f, [kc, By.Know.at{2n}], 4n, 2n), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.imm{}]), nk, late))), Fi.Load(bs))):
  +bc = BlkCost(f, [kc, By.Know.at{2n}], 4n, 2n)
  +dc = By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.imm{}]), nk, late)
  block.next(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.imm{v}, Fl.Atom.loc{0n}]), 1n, bs, u), o, Fl.Way.fun{True{}}, 1n, g => bs2 => u2 => rest(bs2, u2, Fl.Atom.imm{Fl.Val.fun{g, Fl.Val.nil{}}}, n), z, n, es, k, l, t, w, p, Nat.add(Nat.add(0n, Nat.add(bc, dc)), Fi.Load(bs)), Nat.add(bc, Fi.Load(bs)),
    g => loads.dead.none(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.imm{v}, Fl.Atom.loc{0n}]), 1n, bs, u), g, Nat.add(bc, Fi.Load(bs)), run.blk(f, o, 4n, Unit{}, g, [Fl.Atom.imm{v}, Fl.Atom.loc{0n}], [kc, By.Know.at{2n}], 1n, [Nt.Exp.loc{1n}], Nt.Exp.loc{2n}, 2n, bs, u, Sa.fun.const.dead(1n, kc, v, hc), Sa.fun.const.dead(2n, kc, v, hc), Sa.fun.const.dead(5n, kc, v, hc), ({==}, Sa.near.first(1n)), ({==}, Sa.near.first(2n)), ({==}, Sa.near.first(5n)), b1, b2, b3)),
    g => bs2 => u2 => e => hold.none(rest(bs2, u2, Fl.Atom.imm{Fl.Val.fun{g, Fl.Val.nil{}}}, n), z, n, es, k, l, t, w, p, dc, Fi.Load(bs2), bc, Fi.Load(bs), c0(Fl.Val.fun{g, Fl.Val.nil{}}, Fu.fun.word(g), bs2, u2), e))

def dead.value(+f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: Body(f, o, bs, u, Fi.Cls.small{}, 4n, Nt.Exp.loc{2n}, 2n), b2: Body(f, o, bs, u, Fi.Cls.mid{}, 4n, Nt.Exp.loc{2n}, 2n), b3: Body(f, o, bs, u, Fi.Cls.large{}, 4n, Nt.Exp.loc{2n}, 2n), rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>, +j: Nat, +na: Nat, +ha: En.Near(Ft.Wd(n, es, Fl.Atom.loc{j}), na, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p), c1: HoldC1(rest, z, n, es, k, l, t, w, nk, d, kn)) ->
  Fi.Fits(Fa.Flat.block(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{1n}, Fl.Atom.loc{0n}]), 2n, bs, u), o, Fl.Way.fun{True{}}, 2n, g => bs2 => u2 => Fa.Flat.with(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), d => Fl.Code.op{Fl.Op.fun{g, [Fl.Atom.loc{j}]}, d})), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nat.add(Nu.n23(), Nat.add(Nat.mul(3n, Fi.Cls.r(z)), Fi.Cls.o(z))), Nat.add(Nat.add(4n, Nat.add(Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(na, 0n))), Nat.add(BlkCost(f, [By.Know.at{6n}, By.Know.at{2n}], 4n, 2n), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z))]), nk, True{}))), Fi.Load(bs))):
  +bc = BlkCost(f, [By.Know.at{6n}, By.Know.at{2n}], 4n, 2n)
  +dc = By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z))]), nk, True{})
  block.next(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{1n}, Fl.Atom.loc{0n}]), 2n, bs, u), o, Fl.Way.fun{True{}}, 2n, g => bs2 => u2 => Fa.Flat.with(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), d => Fl.Code.op{Fl.Op.fun{g, [Fl.Atom.loc{j}]}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nat.add(Nu.n23(), Nat.add(Nat.mul(3n, Fi.Cls.r(z)), Fi.Cls.o(z))), Nat.add(Nat.add(4n, Nat.add(Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(na, 0n))), Nat.add(bc, dc)), Fi.Load(bs)), Nat.add(bc, Fi.Load(bs)),
    g => loads.dead.value(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{1n}, Fl.Atom.loc{0n}]), 2n, bs, u), g, Nat.add(bc, Fi.Load(bs)), run.blk(f, o, 4n, Unit{}, g, [Fl.Atom.loc{1n}, Fl.Atom.loc{0n}], [By.Know.at{6n}, By.Know.at{2n}], 2n, [Nt.Exp.load{Nt.Exp.loc{0n}, 1n}, Nt.Exp.loc{1n}], Nt.Exp.loc{2n}, 2n, bs, u, Sa.fun.value.dead(1n), Sa.fun.value.dead(2n), Sa.fun.value.dead(5n), ({==}, Sa.near.first(1n)), ({==}, Sa.near.first(2n)), ({==}, Sa.near.first(5n)), b1, b2, b3)),
    g => bs2 => u2 => e => hold.fun(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), z, late, n, es, k, l, t, w, p, g, j, na, ha, dc, Fi.Load(bs2), bc, Fi.Load(bs), cs, c1(Nat.add(p, Nu.n16()), cells.more(late, l, p, cs), bs2, u2), e))

def exp.none(+f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: Body(f, o, bs, u, Fi.Cls.small{}, 2n, Nt.Exp.loc{1n}, 2n), b2: Body(f, o, bs, u, Fi.Cls.mid{}, 2n, Nt.Exp.loc{1n}, 2n), b3: Body(f, o, bs, u, Fi.Cls.large{}, 2n, Nt.Exp.loc{1n}, 2n), rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>, +cs: Fi.Cells(late, l, p), c0: HoldC0(rest, z, late, n, es, k, l, t, w, p, nk, d, kn)) ->
  Fi.Fits(Fa.Flat.block(Fa.Code.flat(f, o, Fa.Env.of(Nil{}), 0n, bs, u), o, Fl.Way.exp{}, 0n, g => bs2 => u2 => rest(bs2, u2, Fl.Atom.imm{Fl.Val.exp{g, Fl.Val.nil{}}}, n)), z, n, es, k, l, t, w, p, Nat.add(Nat.add(0n, Nat.add(BlkCost(f, Nil{}, 2n, 2n), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.imm{}]), nk, late))), Fi.Load(bs))):
  +bc = BlkCost(f, Nil{}, 2n, 2n)
  +dc = By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.imm{}]), nk, late)
  block.next(Fa.Code.flat(f, o, Fa.Env.of(Nil{}), 0n, bs, u), o, Fl.Way.exp{}, 0n, g => bs2 => u2 => rest(bs2, u2, Fl.Atom.imm{Fl.Val.exp{g, Fl.Val.nil{}}}, n), z, n, es, k, l, t, w, p, Nat.add(Nat.add(0n, Nat.add(bc, dc)), Fi.Load(bs)), Nat.add(bc, Fi.Load(bs)),
    g => loads.exp.none(Fa.Code.flat(f, o, Fa.Env.of(Nil{}), 0n, bs, u), g, Nat.add(bc, Fi.Load(bs)), run.blk(f, o, 2n, Unit{}, g, Nil{}, Nil{}, 0n, Nil{}, Nt.Exp.loc{1n}, 2n, bs, u, Sa.exp.none(1n), Sa.exp.none(2n), Sa.exp.none(5n), ({==}, Sa.near.first(1n)), ({==}, Sa.near.first(2n)), ({==}, Sa.near.first(5n)), b1, b2, b3)),
    g => bs2 => u2 => e => hold.none(rest(bs2, u2, Fl.Atom.imm{Fl.Val.exp{g, Fl.Val.nil{}}}, n), z, n, es, k, l, t, w, p, dc, Fi.Load(bs2), bc, Fi.Load(bs), c0(Fl.Val.exp{g, Fl.Val.nil{}}, Fu.exp.word(g), bs2, u2), e))

def exp.const(+f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: Body(f, o, bs, u, Fi.Cls.small{}, 2n, Nt.Exp.loc{1n}, 2n), b2: Body(f, o, bs, u, Fi.Cls.mid{}, 2n, Nt.Exp.loc{1n}, 2n), b3: Body(f, o, bs, u, Fi.Cls.large{}, 2n, Nt.Exp.loc{1n}, 2n), rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>, +v: Fl.Val, +kc: By.Know, +hc: Sa.Const(kc, v), +cs: Fi.Cells(late, l, p), c0: HoldC0(rest, z, late, n, es, k, l, t, w, p, nk, d, kn)) ->
  Fi.Fits(Fa.Flat.block(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.imm{v}]), 0n, bs, u), o, Fl.Way.exp{}, 0n, g => bs2 => u2 => rest(bs2, u2, Fl.Atom.imm{Fl.Val.exp{g, Fl.Val.nil{}}}, n)), z, n, es, k, l, t, w, p, Nat.add(Nat.add(0n, Nat.add(BlkCost(f, [kc], 2n, 2n), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.imm{}]), nk, late))), Fi.Load(bs))):
  +bc = BlkCost(f, [kc], 2n, 2n)
  +dc = By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.imm{}]), nk, late)
  block.next(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.imm{v}]), 0n, bs, u), o, Fl.Way.exp{}, 0n, g => bs2 => u2 => rest(bs2, u2, Fl.Atom.imm{Fl.Val.exp{g, Fl.Val.nil{}}}, n), z, n, es, k, l, t, w, p, Nat.add(Nat.add(0n, Nat.add(bc, dc)), Fi.Load(bs)), Nat.add(bc, Fi.Load(bs)),
    g => loads.exp.none(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.imm{v}]), 0n, bs, u), g, Nat.add(bc, Fi.Load(bs)), run.blk(f, o, 2n, Unit{}, g, [Fl.Atom.imm{v}], [kc], 0n, Nil{}, Nt.Exp.loc{1n}, 2n, bs, u, Sa.exp.const(1n, kc, v, hc), Sa.exp.const(2n, kc, v, hc), Sa.exp.const(5n, kc, v, hc), ({==}, Sa.near.first(1n)), ({==}, Sa.near.first(2n)), ({==}, Sa.near.first(5n)), b1, b2, b3)),
    g => bs2 => u2 => e => hold.none(rest(bs2, u2, Fl.Atom.imm{Fl.Val.exp{g, Fl.Val.nil{}}}, n), z, n, es, k, l, t, w, p, dc, Fi.Load(bs2), bc, Fi.Load(bs), c0(Fl.Val.exp{g, Fl.Val.nil{}}, Fu.exp.word(g), bs2, u2), e))

def exp.value(+f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: Body(f, o, bs, u, Fi.Cls.small{}, 2n, Nt.Exp.loc{1n}, 2n), b2: Body(f, o, bs, u, Fi.Cls.mid{}, 2n, Nt.Exp.loc{1n}, 2n), b3: Body(f, o, bs, u, Fi.Cls.large{}, 2n, Nt.Exp.loc{1n}, 2n), rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>, +j: Nat, +na: Nat, +ha: En.Near(Ft.Wd(n, es, Fl.Atom.loc{j}), na, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p), c1: HoldC1(rest, z, n, es, k, l, t, w, nk, d, kn)) ->
  Fi.Fits(Fa.Flat.block(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, bs, u), o, Fl.Way.exp{}, 1n, g => bs2 => u2 => Fa.Flat.with(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), d => Fl.Code.op{Fl.Op.exp{g, [Fl.Atom.loc{j}]}, d})), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nat.add(Nu.n23(), Nat.add(Nat.mul(3n, Fi.Cls.r(z)), Fi.Cls.o(z))), Nat.add(Nat.add(4n, Nat.add(Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(na, 0n))), Nat.add(BlkCost(f, [By.Know.at{6n}], 2n, 2n), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z))]), nk, True{}))), Fi.Load(bs))):
  +bc = BlkCost(f, [By.Know.at{6n}], 2n, 2n)
  +dc = By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z))]), nk, True{})
  block.next(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, bs, u), o, Fl.Way.exp{}, 1n, g => bs2 => u2 => Fa.Flat.with(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), d => Fl.Code.op{Fl.Op.exp{g, [Fl.Atom.loc{j}]}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nat.add(Nu.n23(), Nat.add(Nat.mul(3n, Fi.Cls.r(z)), Fi.Cls.o(z))), Nat.add(Nat.add(4n, Nat.add(Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(na, 0n))), Nat.add(bc, dc)), Fi.Load(bs)), Nat.add(bc, Fi.Load(bs)),
    g => loads.exp.value(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, bs, u), g, Nat.add(bc, Fi.Load(bs)), run.blk(f, o, 2n, Unit{}, g, [Fl.Atom.loc{0n}], [By.Know.at{6n}], 1n, [Nt.Exp.load{Nt.Exp.loc{0n}, 1n}], Nt.Exp.loc{1n}, 2n, bs, u, Sa.exp.value(1n), Sa.exp.value(2n), Sa.exp.value(5n), ({==}, Sa.near.first(1n)), ({==}, Sa.near.first(2n)), ({==}, Sa.near.first(5n)), b1, b2, b3)),
    g => bs2 => u2 => e => hold.exp(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), z, late, n, es, k, l, t, w, p, g, j, na, ha, dc, Fi.Load(bs2), bc, Fi.Load(bs), cs, c1(Nat.add(p, Nu.n16()), cells.more(late, l, p, cs), bs2, u2), e))

# Any captured value
# ------------------

def push.one(kk: By.Know, s: Fa.Sym, +f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: Body(f, o, bs, u, Fi.Cls.small{}, 2n, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 6n), b2: Body(f, o, bs, u, Fi.Cls.mid{}, 2n, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 6n), b3: Body(f, o, bs, u, Fi.Cls.large{}, 2n, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 6n), rest: List<&2, Fl.Block> -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +x: Nat, hs: En.Know.fits(kk, s, n, es, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p), +hk: En.Near(k, nk, l, Fi.Cls.r(z)), c1: PushC1(rest, z, n, es, l, t, w, x)) ->
  Fi.Fits(Fa.Flat.push(Fa.Caps.of([Fa.Sym.at(s)], 1n, [Fl.Atom.loc{0n}]), o, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), rest), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), Nat.add(nk, Nat.add(By.Caps.cost([kk], Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(BlkCost(f, By.Caps.know([kk], [By.Know.at{2n}]), 2n, 6n), x)))), Fi.Load(bs))):
  En.know.elim(k0 => s0 => @rs: (List<&2, Fl.Block> -> Nat -> Fa.Flat) -> @q1: Body(f, o, bs, u, Fi.Cls.small{}, 2n, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 6n) -> @q2: Body(f, o, bs, u, Fi.Cls.mid{}, 2n, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 6n) -> @q3: Body(f, o, bs, u, Fi.Cls.large{}, 2n, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 6n) -> @qc1: PushC1(rs, z, n, es, l, t, w, x) -> Fi.Fits(Fa.Flat.push(Fa.Caps.of([Fa.Sym.at(s0)], 1n, [Fl.Atom.loc{0n}]), o, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), rs), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), Nat.add(nk, Nat.add(By.Caps.cost([k0], Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(BlkCost(f, By.Caps.know([k0], [By.Know.at{2n}]), 2n, 6n), x)))), Fi.Load(bs))), kk, s, n, es, l, Fi.Cls.r(z), hs,
    +x0 => +j => _ => ha => rs => q1 => q2 => q3 => qc1 => push.value(f, o, bs, u, q1, q2, q3, rs, z, late, n, es, k, l, t, w, p, nk, x, j, x0, ha, cs, hk, qc1),
    +a => +b => +j => +y0 => +z0 => _ => ha => _ => _ => rs => q1 => q2 => q3 => qc1 => push.value(f, o, bs, u, q1, q2, q3, rs, z, late, n, es, k, l, t, w, p, nk, x, j, 1n+Fi.Cls.r(z), ha, cs, hk, qc1),
    +v => hb => rs => q1 => q2 => q3 => qc1 => push.const(f, o, bs, u, q1, q2, q3, rs, z, late, n, es, k, l, t, w, p, nk, x, v, By.Know.lab{}, hb, cs, hk, qc1),
    +v => hn => rs => q1 => q2 => q3 => qc1 => push.const(f, o, bs, u, q1, q2, q3, rs, z, late, n, es, k, l, t, w, p, nk, x, v, By.Know.nil{}, hn, cs, hk, qc1),
    +v => hi => rs => q1 => q2 => q3 => qc1 => push.const(f, o, bs, u, q1, q2, q3, rs, z, late, n, es, k, l, t, w, p, nk, x, v, By.Know.imm{}, hi, cs, hk, qc1))(rest, b1, b2, b3, c1)

def live.one(kk: By.Know, s: Fa.Sym, +f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: Body(f, o, bs, u, Fi.Cls.small{}, 3n, Nt.Exp.loc{2n}, 2n), b2: Body(f, o, bs, u, Fi.Cls.mid{}, 3n, Nt.Exp.loc{2n}, 2n), b3: Body(f, o, bs, u, Fi.Cls.large{}, 3n, Nt.Exp.loc{2n}, 2n), rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>, hs: En.Know.fits(kk, s, n, es, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p), c0: HoldC0(rest, z, late, n, es, k, l, t, w, p, nk, d, kn), c1: HoldC1(rest, z, n, es, k, l, t, w, nk, d, kn)) ->
  Fi.Fits(Fa.Flat.clo(Fa.Caps.of([Fa.Sym.at(s)], 1n, [Fl.Atom.loc{0n}]), o, False{}, n, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), rest), z, n, es, k, l, t, w, p, Nat.add(Nat.add(By.Hold.cost(By.Caps.count([kk]), Fi.Cls.r(z), Fi.Cls.o(z), [kk]), Nat.add(BlkCost(f, By.Caps.know([kk], [By.Know.at{2n}]), 3n, 2n), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Hold.know(By.Caps.count([kk]), Fi.Cls.r(z))]), nk, By.Hold.late(By.Caps.count([kk]), late)))), Fi.Load(bs))):
  En.know.elim(k0 => s0 => @rs: (List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat) -> @q1: Body(f, o, bs, u, Fi.Cls.small{}, 3n, Nt.Exp.loc{2n}, 2n) -> @q2: Body(f, o, bs, u, Fi.Cls.mid{}, 3n, Nt.Exp.loc{2n}, 2n) -> @q3: Body(f, o, bs, u, Fi.Cls.large{}, 3n, Nt.Exp.loc{2n}, 2n) -> @qc0: HoldC0(rs, z, late, n, es, k, l, t, w, p, nk, d, kn) -> @qc1: HoldC1(rs, z, n, es, k, l, t, w, nk, d, kn) -> Fi.Fits(Fa.Flat.clo(Fa.Caps.of([Fa.Sym.at(s0)], 1n, [Fl.Atom.loc{0n}]), o, False{}, n, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), rs), z, n, es, k, l, t, w, p, Nat.add(Nat.add(By.Hold.cost(By.Caps.count([k0]), Fi.Cls.r(z), Fi.Cls.o(z), [k0]), Nat.add(BlkCost(f, By.Caps.know([k0], [By.Know.at{2n}]), 3n, 2n), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Hold.know(By.Caps.count([k0]), Fi.Cls.r(z))]), nk, By.Hold.late(By.Caps.count([k0]), late)))), Fi.Load(bs))), kk, s, n, es, l, Fi.Cls.r(z), hs,
    +x0 => +j => _ => ha => rs => q1 => q2 => q3 => _ => qc1 => live.value(f, o, bs, u, q1, q2, q3, rs, z, late, n, es, k, l, t, w, p, nk, d, kn, j, x0, ha, cs, qc1),
    +a => +b => +j => +y0 => +z0 => _ => ha => _ => _ => rs => q1 => q2 => q3 => _ => qc1 => live.value(f, o, bs, u, q1, q2, q3, rs, z, late, n, es, k, l, t, w, p, nk, d, kn, j, 1n+Fi.Cls.r(z), ha, cs, qc1),
    +v => hb => rs => q1 => q2 => q3 => qc0 => _ => live.const(f, o, bs, u, q1, q2, q3, rs, z, late, n, es, k, l, t, w, p, nk, d, kn, v, By.Know.lab{}, hb, cs, qc0),
    +v => hn => rs => q1 => q2 => q3 => qc0 => _ => live.const(f, o, bs, u, q1, q2, q3, rs, z, late, n, es, k, l, t, w, p, nk, d, kn, v, By.Know.nil{}, hn, cs, qc0),
    +v => hi => rs => q1 => q2 => q3 => qc0 => _ => live.const(f, o, bs, u, q1, q2, q3, rs, z, late, n, es, k, l, t, w, p, nk, d, kn, v, By.Know.imm{}, hi, cs, qc0))(rest, b1, b2, b3, c0, c1)

def dead.one(kk: By.Know, s: Fa.Sym, +f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: Body(f, o, bs, u, Fi.Cls.small{}, 4n, Nt.Exp.loc{2n}, 2n), b2: Body(f, o, bs, u, Fi.Cls.mid{}, 4n, Nt.Exp.loc{2n}, 2n), b3: Body(f, o, bs, u, Fi.Cls.large{}, 4n, Nt.Exp.loc{2n}, 2n), rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>, hs: En.Know.fits(kk, s, n, es, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p), c0: HoldC0(rest, z, late, n, es, k, l, t, w, p, nk, d, kn), c1: HoldC1(rest, z, n, es, k, l, t, w, nk, d, kn)) ->
  Fi.Fits(Fa.Flat.clo(Fa.Caps.of([Fa.Sym.at(s)], 1n, [Fl.Atom.loc{0n}]), o, True{}, n, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), rest), z, n, es, k, l, t, w, p, Nat.add(Nat.add(By.Hold.cost(By.Caps.count([kk]), Fi.Cls.r(z), Fi.Cls.o(z), [kk]), Nat.add(BlkCost(f, By.Caps.know([kk], [By.Know.at{2n}]), 4n, 2n), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Hold.know(By.Caps.count([kk]), Fi.Cls.r(z))]), nk, By.Hold.late(By.Caps.count([kk]), late)))), Fi.Load(bs))):
  En.know.elim(k0 => s0 => @rs: (List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat) -> @q1: Body(f, o, bs, u, Fi.Cls.small{}, 4n, Nt.Exp.loc{2n}, 2n) -> @q2: Body(f, o, bs, u, Fi.Cls.mid{}, 4n, Nt.Exp.loc{2n}, 2n) -> @q3: Body(f, o, bs, u, Fi.Cls.large{}, 4n, Nt.Exp.loc{2n}, 2n) -> @qc0: HoldC0(rs, z, late, n, es, k, l, t, w, p, nk, d, kn) -> @qc1: HoldC1(rs, z, n, es, k, l, t, w, nk, d, kn) -> Fi.Fits(Fa.Flat.clo(Fa.Caps.of([Fa.Sym.at(s0)], 1n, [Fl.Atom.loc{0n}]), o, True{}, n, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), rs), z, n, es, k, l, t, w, p, Nat.add(Nat.add(By.Hold.cost(By.Caps.count([k0]), Fi.Cls.r(z), Fi.Cls.o(z), [k0]), Nat.add(BlkCost(f, By.Caps.know([k0], [By.Know.at{2n}]), 4n, 2n), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Hold.know(By.Caps.count([k0]), Fi.Cls.r(z))]), nk, By.Hold.late(By.Caps.count([k0]), late)))), Fi.Load(bs))), kk, s, n, es, l, Fi.Cls.r(z), hs,
    +x0 => +j => _ => ha => rs => q1 => q2 => q3 => _ => qc1 => dead.value(f, o, bs, u, q1, q2, q3, rs, z, late, n, es, k, l, t, w, p, nk, d, kn, j, x0, ha, cs, qc1),
    +a => +b => +j => +y0 => +z0 => _ => ha => _ => _ => rs => q1 => q2 => q3 => _ => qc1 => dead.value(f, o, bs, u, q1, q2, q3, rs, z, late, n, es, k, l, t, w, p, nk, d, kn, j, 1n+Fi.Cls.r(z), ha, cs, qc1),
    +v => hb => rs => q1 => q2 => q3 => qc0 => _ => dead.const(f, o, bs, u, q1, q2, q3, rs, z, late, n, es, k, l, t, w, p, nk, d, kn, v, By.Know.lab{}, hb, cs, qc0),
    +v => hn => rs => q1 => q2 => q3 => qc0 => _ => dead.const(f, o, bs, u, q1, q2, q3, rs, z, late, n, es, k, l, t, w, p, nk, d, kn, v, By.Know.nil{}, hn, cs, qc0),
    +v => hi => rs => q1 => q2 => q3 => qc0 => _ => dead.const(f, o, bs, u, q1, q2, q3, rs, z, late, n, es, k, l, t, w, p, nk, d, kn, v, By.Know.imm{}, hi, cs, qc0))(rest, b1, b2, b3, c0, c1)

def exp.one(kk: By.Know, s: Fa.Sym, +f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: Body(f, o, bs, u, Fi.Cls.small{}, 2n, Nt.Exp.loc{1n}, 2n), b2: Body(f, o, bs, u, Fi.Cls.mid{}, 2n, Nt.Exp.loc{1n}, 2n), b3: Body(f, o, bs, u, Fi.Cls.large{}, 2n, Nt.Exp.loc{1n}, 2n), rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>, hs: En.Know.fits(kk, s, n, es, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p), c0: HoldC0(rest, z, late, n, es, k, l, t, w, p, nk, d, kn), c1: HoldC1(rest, z, n, es, k, l, t, w, nk, d, kn)) ->
  Fi.Fits(Fa.Flat.exp(Fa.Caps.of([Fa.Sym.at(s)], 0n, Nil{}), o, n, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), rest), z, n, es, k, l, t, w, p, Nat.add(Nat.add(By.Hold.cost(By.Caps.count([kk]), Fi.Cls.r(z), Fi.Cls.o(z), [kk]), Nat.add(BlkCost(f, By.Caps.know([kk], Nil{}), 2n, 2n), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Hold.know(By.Caps.count([kk]), Fi.Cls.r(z))]), nk, By.Hold.late(By.Caps.count([kk]), late)))), Fi.Load(bs))):
  En.know.elim(k0 => s0 => @rs: (List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat) -> @q1: Body(f, o, bs, u, Fi.Cls.small{}, 2n, Nt.Exp.loc{1n}, 2n) -> @q2: Body(f, o, bs, u, Fi.Cls.mid{}, 2n, Nt.Exp.loc{1n}, 2n) -> @q3: Body(f, o, bs, u, Fi.Cls.large{}, 2n, Nt.Exp.loc{1n}, 2n) -> @qc0: HoldC0(rs, z, late, n, es, k, l, t, w, p, nk, d, kn) -> @qc1: HoldC1(rs, z, n, es, k, l, t, w, nk, d, kn) -> Fi.Fits(Fa.Flat.exp(Fa.Caps.of([Fa.Sym.at(s0)], 0n, Nil{}), o, n, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), rs), z, n, es, k, l, t, w, p, Nat.add(Nat.add(By.Hold.cost(By.Caps.count([k0]), Fi.Cls.r(z), Fi.Cls.o(z), [k0]), Nat.add(BlkCost(f, By.Caps.know([k0], Nil{}), 2n, 2n), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Hold.know(By.Caps.count([k0]), Fi.Cls.r(z))]), nk, By.Hold.late(By.Caps.count([k0]), late)))), Fi.Load(bs))), kk, s, n, es, l, Fi.Cls.r(z), hs,
    +x0 => +j => _ => ha => rs => q1 => q2 => q3 => _ => qc1 => exp.value(f, o, bs, u, q1, q2, q3, rs, z, late, n, es, k, l, t, w, p, nk, d, kn, j, x0, ha, cs, qc1),
    +a => +b => +j => +y0 => +z0 => _ => ha => _ => _ => rs => q1 => q2 => q3 => _ => qc1 => exp.value(f, o, bs, u, q1, q2, q3, rs, z, late, n, es, k, l, t, w, p, nk, d, kn, j, 1n+Fi.Cls.r(z), ha, cs, qc1),
    +v => hb => rs => q1 => q2 => q3 => qc0 => _ => exp.const(f, o, bs, u, q1, q2, q3, rs, z, late, n, es, k, l, t, w, p, nk, d, kn, v, By.Know.lab{}, hb, cs, qc0),
    +v => hn => rs => q1 => q2 => q3 => qc0 => _ => exp.const(f, o, bs, u, q1, q2, q3, rs, z, late, n, es, k, l, t, w, p, nk, d, kn, v, By.Know.nil{}, hn, cs, qc0),
    +v => hi => rs => q1 => q2 => q3 => qc0 => _ => exp.const(f, o, bs, u, q1, q2, q3, rs, z, late, n, es, k, l, t, w, p, nk, d, kn, v, By.Know.imm{}, hi, cs, qc0))(rest, b1, b2, b3, c0, c1)

# FACT: a frame, a function and a thunk with at most one value, before the next code
def push(as: List<&2, Cd.Atom>, +f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: Body(f, o, bs, u, Fi.Cls.small{}, 2n, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 6n), b2: Body(f, o, bs, u, Fi.Cls.mid{}, 2n, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 6n), b3: Body(f, o, bs, u, Fi.Cls.large{}, 2n, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 6n), rest: List<&2, Fl.Block> -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +x: Nat, +kn: List<&2, By.Know>, +env: Fa.Env(), +st: Sa.Is(env, kn, n, es, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p), +hk: En.Near(k, nk, l, Fi.Cls.r(z)), c1: PushC1(rest, z, n, es, l, t, w, x), ok: By.One(as)) ->
  Fi.Fits(Fa.Flat.push(Fa.Caps.of(Fa.Atoms.flat(env, as), 1n, [Fl.Atom.loc{0n}]), o, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), rest), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), Nat.add(nk, Nat.add(By.Caps.cost(By.Atoms.know(as, kn), Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(BlkCost(f, By.Caps.know(By.Atoms.know(as, kn), [By.Know.at{2n}]), 2n, 6n), x)))), Fi.Load(bs))):
  match as:
    case Nil{}:
      push.none(f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, x, cs, hk, c1)
    case Con{+a, Nil{}}:
      push.one(By.Atom.know(a, kn), Fa.Env.sym(env, a), f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, x, Sa.atom.know(a, env, kn, n, es, l, Fi.Cls.r(z), st), cs, hk, c1)
    case Con{+a, Con{+b, +more}}:
      K.lt.zero(Fi.Fits(Fa.Flat.push(Fa.Caps.of(Fa.Atoms.flat(env, Con{a, Con{b, more}}), 1n, [Fl.Atom.loc{0n}]), o, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), rest), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), Nat.add(nk, Nat.add(By.Caps.cost(By.Atoms.know(Con{a, Con{b, more}}, kn), Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(BlkCost(f, By.Caps.know(By.Atoms.know(Con{a, Con{b, more}}, kn), [By.Know.at{2n}]), 2n, 6n), x)))), Fi.Load(bs))), List.length(&2, Cd.Atom, more), ok)

def live(as: List<&2, Cd.Atom>, +f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: Body(f, o, bs, u, Fi.Cls.small{}, 3n, Nt.Exp.loc{2n}, 2n), b2: Body(f, o, bs, u, Fi.Cls.mid{}, 3n, Nt.Exp.loc{2n}, 2n), b3: Body(f, o, bs, u, Fi.Cls.large{}, 3n, Nt.Exp.loc{2n}, 2n), rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>, +env: Fa.Env(), +st: Sa.Is(env, kn, n, es, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p), c0: HoldC0(rest, z, late, n, es, k, l, t, w, p, nk, d, kn), c1: HoldC1(rest, z, n, es, k, l, t, w, nk, d, kn), ok: By.One(as)) ->
  Fi.Fits(Fa.Flat.clo(Fa.Caps.of(Fa.Atoms.flat(env, as), 1n, [Fl.Atom.loc{0n}]), o, False{}, n, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), rest), z, n, es, k, l, t, w, p, Nat.add(Nat.add(By.Hold.cost(By.Caps.count(By.Atoms.know(as, kn)), Fi.Cls.r(z), Fi.Cls.o(z), By.Atoms.know(as, kn)), Nat.add(BlkCost(f, By.Caps.know(By.Atoms.know(as, kn), [By.Know.at{2n}]), 3n, 2n), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Hold.know(By.Caps.count(By.Atoms.know(as, kn)), Fi.Cls.r(z))]), nk, By.Hold.late(By.Caps.count(By.Atoms.know(as, kn)), late)))), Fi.Load(bs))):
  match as:
    case Nil{}:
      live.none(f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, d, kn, cs, c0)
    case Con{+a, Nil{}}:
      live.one(By.Atom.know(a, kn), Fa.Env.sym(env, a), f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, d, kn, Sa.atom.know(a, env, kn, n, es, l, Fi.Cls.r(z), st), cs, c0, c1)
    case Con{+a, Con{+b, +more}}:
      K.lt.zero(Fi.Fits(Fa.Flat.clo(Fa.Caps.of(Fa.Atoms.flat(env, Con{a, Con{b, more}}), 1n, [Fl.Atom.loc{0n}]), o, False{}, n, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), rest), z, n, es, k, l, t, w, p, Nat.add(Nat.add(By.Hold.cost(By.Caps.count(By.Atoms.know(Con{a, Con{b, more}}, kn)), Fi.Cls.r(z), Fi.Cls.o(z), By.Atoms.know(Con{a, Con{b, more}}, kn)), Nat.add(BlkCost(f, By.Caps.know(By.Atoms.know(Con{a, Con{b, more}}, kn), [By.Know.at{2n}]), 3n, 2n), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Hold.know(By.Caps.count(By.Atoms.know(Con{a, Con{b, more}}, kn)), Fi.Cls.r(z))]), nk, By.Hold.late(By.Caps.count(By.Atoms.know(Con{a, Con{b, more}}, kn)), late)))), Fi.Load(bs))), List.length(&2, Cd.Atom, more), ok)

def dead(as: List<&2, Cd.Atom>, +f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: Body(f, o, bs, u, Fi.Cls.small{}, 4n, Nt.Exp.loc{2n}, 2n), b2: Body(f, o, bs, u, Fi.Cls.mid{}, 4n, Nt.Exp.loc{2n}, 2n), b3: Body(f, o, bs, u, Fi.Cls.large{}, 4n, Nt.Exp.loc{2n}, 2n), rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>, +env: Fa.Env(), +st: Sa.Is(env, kn, n, es, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p), c0: HoldC0(rest, z, late, n, es, k, l, t, w, p, nk, d, kn), c1: HoldC1(rest, z, n, es, k, l, t, w, nk, d, kn), ok: By.One(as)) ->
  Fi.Fits(Fa.Flat.clo(Fa.Caps.of(Fa.Atoms.flat(env, as), 1n, [Fl.Atom.loc{0n}]), o, True{}, n, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), rest), z, n, es, k, l, t, w, p, Nat.add(Nat.add(By.Hold.cost(By.Caps.count(By.Atoms.know(as, kn)), Fi.Cls.r(z), Fi.Cls.o(z), By.Atoms.know(as, kn)), Nat.add(BlkCost(f, By.Caps.know(By.Atoms.know(as, kn), [By.Know.at{2n}]), 4n, 2n), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Hold.know(By.Caps.count(By.Atoms.know(as, kn)), Fi.Cls.r(z))]), nk, By.Hold.late(By.Caps.count(By.Atoms.know(as, kn)), late)))), Fi.Load(bs))):
  match as:
    case Nil{}:
      dead.none(f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, d, kn, cs, c0)
    case Con{+a, Nil{}}:
      dead.one(By.Atom.know(a, kn), Fa.Env.sym(env, a), f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, d, kn, Sa.atom.know(a, env, kn, n, es, l, Fi.Cls.r(z), st), cs, c0, c1)
    case Con{+a, Con{+b, +more}}:
      K.lt.zero(Fi.Fits(Fa.Flat.clo(Fa.Caps.of(Fa.Atoms.flat(env, Con{a, Con{b, more}}), 1n, [Fl.Atom.loc{0n}]), o, True{}, n, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), rest), z, n, es, k, l, t, w, p, Nat.add(Nat.add(By.Hold.cost(By.Caps.count(By.Atoms.know(Con{a, Con{b, more}}, kn)), Fi.Cls.r(z), Fi.Cls.o(z), By.Atoms.know(Con{a, Con{b, more}}, kn)), Nat.add(BlkCost(f, By.Caps.know(By.Atoms.know(Con{a, Con{b, more}}, kn), [By.Know.at{2n}]), 4n, 2n), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Hold.know(By.Caps.count(By.Atoms.know(Con{a, Con{b, more}}, kn)), Fi.Cls.r(z))]), nk, By.Hold.late(By.Caps.count(By.Atoms.know(Con{a, Con{b, more}}, kn)), late)))), Fi.Load(bs))), List.length(&2, Cd.Atom, more), ok)

def exp(as: List<&2, Cd.Atom>, +f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: Body(f, o, bs, u, Fi.Cls.small{}, 2n, Nt.Exp.loc{1n}, 2n), b2: Body(f, o, bs, u, Fi.Cls.mid{}, 2n, Nt.Exp.loc{1n}, 2n), b3: Body(f, o, bs, u, Fi.Cls.large{}, 2n, Nt.Exp.loc{1n}, 2n), rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>, +env: Fa.Env(), +st: Sa.Is(env, kn, n, es, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p), c0: HoldC0(rest, z, late, n, es, k, l, t, w, p, nk, d, kn), c1: HoldC1(rest, z, n, es, k, l, t, w, nk, d, kn), ok: By.One(as)) ->
  Fi.Fits(Fa.Flat.exp(Fa.Caps.of(Fa.Atoms.flat(env, as), 0n, Nil{}), o, n, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), rest), z, n, es, k, l, t, w, p, Nat.add(Nat.add(By.Hold.cost(By.Caps.count(By.Atoms.know(as, kn)), Fi.Cls.r(z), Fi.Cls.o(z), By.Atoms.know(as, kn)), Nat.add(BlkCost(f, By.Caps.know(By.Atoms.know(as, kn), Nil{}), 2n, 2n), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Hold.know(By.Caps.count(By.Atoms.know(as, kn)), Fi.Cls.r(z))]), nk, By.Hold.late(By.Caps.count(By.Atoms.know(as, kn)), late)))), Fi.Load(bs))):
  match as:
    case Nil{}:
      exp.none(f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, d, kn, cs, c0)
    case Con{+a, Nil{}}:
      exp.one(By.Atom.know(a, kn), Fa.Env.sym(env, a), f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, d, kn, Sa.atom.know(a, env, kn, n, es, l, Fi.Cls.r(z), st), cs, c0, c1)
    case Con{+a, Con{+b, +more}}:
      K.lt.zero(Fi.Fits(Fa.Flat.exp(Fa.Caps.of(Fa.Atoms.flat(env, Con{a, Con{b, more}}), 0n, Nil{}), o, n, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), rest), z, n, es, k, l, t, w, p, Nat.add(Nat.add(By.Hold.cost(By.Caps.count(By.Atoms.know(Con{a, Con{b, more}}, kn)), Fi.Cls.r(z), Fi.Cls.o(z), By.Atoms.know(Con{a, Con{b, more}}, kn)), Nat.add(BlkCost(f, By.Caps.know(By.Atoms.know(Con{a, Con{b, more}}, kn), Nil{}), 2n, 2n), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Hold.know(By.Caps.count(By.Atoms.know(Con{a, Con{b, more}}, kn)), Fi.Cls.r(z))]), nk, By.Hold.late(By.Caps.count(By.Atoms.know(Con{a, Con{b, more}}, kn)), late)))), Fi.Load(bs))), List.length(&2, Cd.Atom, more), ok)
