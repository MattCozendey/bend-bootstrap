# flat: the bounds of the codes that make a block
# ===============================================
#
# A frame, a function and a thunk hold a block. It captures no value, or one: a constant is not
# in the cell, and any other value is a word of it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../Code/impl.bend as Cd
import ../../../Native/impl.bend as Nt
import ../../../Flow/impl.bend as Fl
import ../../../../Shared/proofs/lin.bend as L
import ../../../Flat/impl.bend as Fa
import ../../../Flat/proofs/bytes.bend as By
import ./bytes_env.bend as En
import ./bytes_piece.bend as Pi
import ./bytes_fits.bend as Fi
import ./bytes_flat.bend as Ft
import ./bytes_fun.bend as Fu
import ./bytes_state.bend as Sa
import ./bytes_block.bend as Bk
import ../../../../Shared/proofs/arith.bend as A
import ./bytes_args.bend as Sbytes_
import ./bytes_step.bend as Byt
import ../../../Select/impl.bend as Imp
import ./bytes_ins.bend as Byt2
import ../../Emit/impl.bend as Imp2
import ./terms.bend as Te

# Blocks
# ------

# the block of the code of r for the way v, which starts with n values, and the blocks of r
def cost.count(+as: List<&2, Cd.Atom>, +kn: List<&2, By.Know>, +z: Fi.Cls) -> Nat:
  By.Hold.cost(By.Caps.count(By.Atoms.know(as, kn)), Fi.Cls.r(z), Fi.Cls.o(z), By.Atoms.know(as, kn))

def cost.cost3(+f: Cd.Code) -> Nat:
  By.Block.cost(f, Nil{}, 2n, 2n, By.Code.cost(f, 1n, 2n, Nil{}, 2n, False{}), By.Code.cost(f, 2n, 3n, Nil{}, 2n, False{}), By.Code.cost(f, 5n, 5n, Nil{}, 2n, False{}))

def cost.cost2(+f: Cd.Code, +kc: By.Know) -> Nat:
  By.Block.cost(f, [kc], 2n, 2n, By.Code.cost(f, 1n, 2n, [kc], 2n, False{}), By.Code.cost(f, 2n, 3n, [kc], 2n, False{}), By.Code.cost(f, 5n, 5n, [kc], 2n, False{}))

def cost.at9(+f: Cd.Code) -> Nat:
  By.Block.cost(f, [By.Know.at{2n}], 4n, 2n, By.Code.cost(f, 1n, 2n, [By.Know.at{2n}], 2n, False{}), By.Code.cost(f, 2n, 3n, [By.Know.at{2n}], 2n, False{}), By.Code.cost(f, 5n, 5n, [By.Know.at{2n}], 2n, False{}))

def cost.at8(+f: Cd.Code) -> Nat:
  By.Block.cost(f, [By.Know.at{2n}], 3n, 2n, By.Code.cost(f, 1n, 2n, [By.Know.at{2n}], 2n, False{}), By.Code.cost(f, 2n, 3n, [By.Know.at{2n}], 2n, False{}), By.Code.cost(f, 5n, 5n, [By.Know.at{2n}], 2n, False{}))

def cost.at7(+f: Cd.Code) -> Nat:
  By.Block.cost(f, [By.Know.at{2n}], 2n, 6n, By.Code.cost(f, 1n, 2n, [By.Know.at{2n}], 6n, False{}), By.Code.cost(f, 2n, 3n, [By.Know.at{2n}], 6n, False{}), By.Code.cost(f, 5n, 5n, [By.Know.at{2n}], 6n, False{}))

def cost.o(d: Cd.Code, +z: Fi.Cls, +kn: List<&2, By.Know>, +as: List<&2, Cd.Atom>, nk: Nat, late: Bool) -> Nat:
  By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Hold.know(By.Caps.count(By.Atoms.know(as, kn)), Fi.Cls.r(z))]), nk, By.Hold.late(By.Caps.count(By.Atoms.know(as, kn)), late))

def know.know(as: List<&2, Cd.Atom>, kn: List<&2, By.Know>) -> List<&2, By.Know>:
  By.Caps.know(By.Atoms.know(as, kn), [By.Know.at{2n}])

def cost.at6(+f: Cd.Code, +kc: By.Know) -> Nat:
  By.Block.cost(f, [kc, By.Know.at{2n}], 4n, 2n, By.Code.cost(f, 1n, 2n, [kc, By.Know.at{2n}], 2n, False{}), By.Code.cost(f, 2n, 3n, [kc, By.Know.at{2n}], 2n, False{}), By.Code.cost(f, 5n, 5n, [kc, By.Know.at{2n}], 2n, False{}))

def cost.at5(+f: Cd.Code, +kc: By.Know) -> Nat:
  By.Block.cost(f, [kc, By.Know.at{2n}], 3n, 2n, By.Code.cost(f, 1n, 2n, [kc, By.Know.at{2n}], 2n, False{}), By.Code.cost(f, 2n, 3n, [kc, By.Know.at{2n}], 2n, False{}), By.Code.cost(f, 5n, 5n, [kc, By.Know.at{2n}], 2n, False{}))

def cost.at4(+f: Cd.Code, +kc: By.Know) -> Nat:
  By.Block.cost(f, [kc, By.Know.at{2n}], 2n, 6n, By.Code.cost(f, 1n, 2n, [kc, By.Know.at{2n}], 6n, False{}), By.Code.cost(f, 2n, 3n, [kc, By.Know.at{2n}], 6n, False{}), By.Code.cost(f, 5n, 5n, [kc, By.Know.at{2n}], 6n, False{}))

def add.o(+z: Fi.Cls, na: Nat) -> Nat:
  Nat.add(Nat.add(23n, Nat.add(Nat.mul(3n, Fi.Cls.r(z)), Fi.Cls.o(z))), Nat.add(Nat.add(4n, Nat.add(Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(na, 0n)))

def cost.at2(+f: Cd.Code) -> Nat:
  By.Block.cost(f, [By.Know.at{6n}, By.Know.at{2n}], 4n, 2n, By.Code.cost(f, 1n, 2n, [By.Know.at{6n}, By.Know.at{2n}], 2n, False{}), By.Code.cost(f, 2n, 3n, [By.Know.at{6n}, By.Know.at{2n}], 2n, False{}), By.Code.cost(f, 5n, 5n, [By.Know.at{6n}, By.Know.at{2n}], 2n, False{}))

def cost.cost(+f: Cd.Code) -> Nat:
  By.Block.cost(f, [By.Know.at{6n}, By.Know.at{2n}], 3n, 2n, By.Code.cost(f, 1n, 2n, [By.Know.at{6n}, By.Know.at{2n}], 2n, False{}), By.Code.cost(f, 2n, 3n, [By.Know.at{6n}, By.Know.at{2n}], 2n, False{}), By.Code.cost(f, 5n, 5n, [By.Know.at{6n}, By.Know.at{2n}], 2n, False{}))

def cost.r(d: Cd.Code, +z: Fi.Cls, kn: List<&2, By.Know>, nk: Nat, late: Bool) -> Nat:
  By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.imm{}]), nk, late)

def Loads(r: Fa.Flat, f: Nt.Fn, v: Fl.Way, n: Nat, b: Nat) -> Data:
  match r:
    case Fa.Flat{c, bs, _}:
      K.Yes(Nat.is_le(Fi.Load(Con{Fl.Block{f, v, n, c}, bs}), b))

# a new block goes in front of the others
def block.next(r: Fa.Flat, +o: Fa.Place, +v: Fl.Way, +n2: Nat, -next: Nt.Fn -> List<&2, Fl.Block> -> Nat -> Fa.Flat, +z: Fi.Cls, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +b: Nat, +c: Nat,
  h: @+f: Nt.Fn -> Loads(r, f, v, n2, c), go: @+f: Nt.Fn -> @+bs: List<&2, Fl.Block> -> @+u: Nat -> @+e: K.Yes(Nat.is_le(Fi.Load(bs), c)) -> Fi.Fits(next(f, bs, u), z, n, es, k, l, t, w, p, b)) -> Fi.Fits(Fa.Flat.block(r, o, v, n2, next), z, n, es, k, l, t, w, p, b):
  match r:
    case Fa.Flat{+d, +bs, +u}:
      +f = Fa.Place.fn(o, u)
      go(f, Con{Fl.Block{f, v, n2, d}, bs}, 1n+u, h(f))

# what Select starts a block with, for each way
def loads.frame.none(r: Fa.Flat, -f: Nt.Fn, -b: Nat, h: Bk.Holds(r, f, 2n, 1n, [Nt.Exp.loc{0n}], Te.load.loc(), b)) -> Loads(r, f, Fl.Way.frame{}, 1n, b):
  match r:
    case Fa.Flat{_, _, _}:
      h

def loads.frame.value(r: Fa.Flat, -f: Nt.Fn, -b: Nat, h: Bk.Holds(r, f, 2n, 2n, [Nt.Exp.load{Nt.Exp.loc{1n}, 2n}, Nt.Exp.loc{0n}], Te.load.loc(), b)) -> Loads(r, f, Fl.Way.frame{}, 2n, b):
  match r:
    case Fa.Flat{_, _, _}:
      h

def loads.live.none(r: Fa.Flat, -f: Nt.Fn, -b: Nat, h: Bk.Holds(r, f, 3n, 1n, [Nt.Exp.loc{1n}], Nt.Exp.loc{2n}, b)) -> Loads(r, f, Fl.Way.fun{False{}}, 1n, b):
  match r:
    case Fa.Flat{_, _, _}:
      h

def loads.live.value(r: Fa.Flat, -f: Nt.Fn, -b: Nat, h: Bk.Holds(r, f, 3n, 2n, [Te.load.loc2(), Nt.Exp.loc{1n}], Nt.Exp.loc{2n}, b)) -> Loads(r, f, Fl.Way.fun{False{}}, 2n, b):
  match r:
    case Fa.Flat{_, _, _}:
      h

def loads.dead.none(r: Fa.Flat, -f: Nt.Fn, -b: Nat, h: Bk.Holds(r, f, 4n, 1n, [Nt.Exp.loc{1n}], Nt.Exp.loc{2n}, b)) -> Loads(r, f, Fl.Way.fun{True{}}, 1n, b):
  match r:
    case Fa.Flat{_, _, _}:
      h

def loads.dead.value(r: Fa.Flat, -f: Nt.Fn, -b: Nat, h: Bk.Holds(r, f, 4n, 2n, [Te.load.loc2(), Nt.Exp.loc{1n}], Nt.Exp.loc{2n}, b)) -> Loads(r, f, Fl.Way.fun{True{}}, 2n, b):
  match r:
    case Fa.Flat{_, _, _}:
      h

def loads.exp.none(r: Fa.Flat, -f: Nt.Fn, -b: Nat, h: Bk.Holds(r, f, 2n, 0n, Nil{}, Nt.Exp.loc{1n}, b)) -> Loads(r, f, Fl.Way.exp{}, 0n, b):
  match r:
    case Fa.Flat{_, _, _}:
      h

def loads.exp.value(r: Fa.Flat, -f: Nt.Fn, -b: Nat, h: Bk.Holds(r, f, 2n, 1n, [Te.load.loc2()], Nt.Exp.loc{1n}, b)) -> Loads(r, f, Fl.Way.exp{}, 1n, b):
  match r:
    case Fa.Flat{_, _, _}:
      h

# the bytes of the cells after one cell more

def cells.most(-late: Bool, +l: Nat, +p: Nat, cs: Fi.Cells(late, l, p)) -> Fi.Cells(True{}, 1n+l, Nat.add(p, 24n)):
  (_, h) = cs
  (Unit{}, L.le([p, l], [L.F{L.V{0n}, L.M{24n, L.V{1n}}}], L.P{L.V{0n}, L.C{24n}}, L.M{24n, L.P{L.C{1n}, L.V{1n}}}, (h, {==})))

# Frames
# ------

# the frame in front of the next code: s2 are the bytes of the blocks with this one, c is its cost
def push.step.none(+rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +x: Nat, +s2: Nat, +c: Nat, +b: Nat, +g: Nt.Fn, +cs: Fi.Cells(late, l, p), +hk: En.Near(k, nk, l, Fi.Cls.r(z)), h: Fi.Fits(rr, z, n, es, Nt.Exp.loc{l}, 1n+l, t, w, Nat.add(p, 16n), Nat.add(x, s2)), e: K.Yes.of5(s2, c, b)) ->
  Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.push{g, Nil{}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Fi.add.o(z), Nat.add(nk, Nat.add(0n, Nat.add(c, x)))), b)):
  +t1: Byt.Pre = Byt.Pre.push{2n, g, k, Nil{}}
  Fi.up(Fa.Flat.with(rr, d => Fl.Code.push{g, Nil{}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Fi.add.o(z), nk), Nat.add(x, s2)), Nat.add(Nat.add(Fi.add.o(z), Nat.add(nk, Nat.add(0n, Nat.add(c, x)))), b), Byt.with.fits(rr, d => Fl.Code.push{g, Nil{}, d}, z, late, n, es, k, l, n, es, Nt.Exp.loc{l}, 1n+l, t, w, p, Nat.add(p, 16n), Nat.add(Fi.add.o(z), nk), Nat.add(x, s2), h, cs, L.le([Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.r(late, z), nk], [L.F{L.V{2n}, L.p.C9()}], L.P{L.C{2n}, L.V{2n}}, L.P{L.p.C8(), L.V{3n}}, (Ft.late.le(late, Fi.Cls.r(z), Fi.Cls.o(z)), {==})), d => s => g2 => Byt.pre.fits(Imp.Code.gen(d, Imp.Env{n, es}, Nt.Exp.loc{l}, 1n+l), t1, 2n, z, l, 1n+l, t, w, p, Nat.add(p, 16n), s, Nat.add(Fi.add.o(z), nk), Nat.add(x, s2), g2, L.le([l], Nil{}, L.P{L.C{2n}, L.M{32n, L.V{0n}}}, L.m.P(), {==}), i => {==}, i => (+m = Fi.Top(i, 1n+l); +o = Fi.top.ge(i, 1n+l); +t2 = K.trans.succ(l, m, o); Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(Byt2.Z(Imp2.Ins.put(Byt.Pre.ins(t1, i), U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, m)), Nat.add(Nat.add(Fi.add.o(z), nk), Nat.add(Byt2.z.Here(i, l, t, w, p), Fi.Gain(z, 1n+l, m)))), +g2 => L.le([Byt2.Z(Imp2.Ins.put(Byt.Pre.ins(t1, i), U32.from_nat(l), Pi.Here(t, w, p))), Byt2.z.Here(i, l, t, w, p), Fi.Gain(z, l, m), Fi.Gain(z, 1n+l, m), Byt2.Dx(l), Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.r(late, z), nk], [L.F{L.V{0n}, L.P{L.P{L.C{27n}, L.P{L.M{3n, L.V{5n}}, L.M{2n, L.V{6n}}}}, L.P{L.V{8n}, L.P{L.V{4n}, L.V{1n}}}}}, L.f.P4()], L.P{L.V{0n}, L.V{2n}}, L.P{L.P{L.P{L.C{27n}, L.P{L.M{4n, L.V{5n}}, L.M{2n, L.V{6n}}}}, L.V{8n}}, L.P{L.V{1n}, L.V{3n}}}, (Byt2.frame0(w, Fi.Cls.r(z), Fi.Cls.o(z), late, l, t, p, g, k, i, nk, Fi.ctx(z, late, l, m, t, w, p, g2, t2, cs), En.real(k, nk, l, z, m, t, w, g2, t2, hk)), (Fi.pay(z, l, m, t, w, g2, t2), {==}))))))), L.le([Fi.Cls.r(z), Fi.Cls.o(z), nk, 0n, x, s2, c, b], [L.F{L.V{5n}, L.P{L.V{6n}, L.V{7n}}}], L.P{L.P{L.p.C8(), L.V{2n}}, L.P{L.V{4n}, L.V{5n}}}, L.P{L.P{L.p.C8(), L.P{L.V{2n}, L.P{L.C{0n}, L.P{L.V{6n}, L.V{4n}}}}}, L.V{7n}}, (e, {==})))

def push.const(+f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 2n, 1n) -> @+hk: En.Near(Te.load.loc(), 6n, 2n, 1n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.small{}, n2, es2, Te.load.loc(), 2n, t, w, 0n, Nat.add(By.Code.cost(f, 1n, 2n, kn2, 6n, False{}), Fi.Load(bs))), b2: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 2n, 2n) -> @+hk: En.Near(Te.load.loc(), 6n, 2n, 2n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.mid{}, n2, es2, Te.load.loc(), 2n, t, w, 0n, Nat.add(By.Code.cost(f, 2n, 3n, kn2, 6n, False{}), Fi.Load(bs))), b3: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 2n, 5n) -> @+hk: En.Near(Te.load.loc(), 6n, 2n, 5n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.large{}, n2, es2, Te.load.loc(), 2n, t, w, 0n, Nat.add(By.Code.cost(f, 5n, 5n, kn2, 6n, False{}), Fi.Load(bs))), rest: List<&2, Fl.Block> -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +x: Nat, +v: Fl.Val, +kc: By.Know, +hc: Sa.Const(kc, v), +cs: Fi.Cells(late, l, p), +hk: En.Near(k, nk, l, Fi.Cls.r(z)),
  c1: @+p1: Nat -> @+c: Fi.Cells(True{}, 1n+l, p1) -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(rest(bs2, u2), z, n, es, Nt.Exp.loc{l}, 1n+l, t, w, p1, Nat.add(x, Fi.Load(bs2)))) ->
  Fi.Fits(Fa.Flat.block(Fa.Code.flat(f, o, Te.of.imm(v), 1n, bs, u), o, Fl.Way.frame{}, 1n, g => bs2 => u2 => Fa.Flat.with(rest(bs2, u2), d => Fl.Code.push{g, Nil{}, d})), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Fi.add.o(z), Nat.add(nk, Nat.add(0n, Nat.add(cost.at4(f, kc), x)))), Fi.Load(bs))):
  +t2 = Fa.Code.flat(f, o, Te.of.imm(v), 1n, bs, u)
  +t1: By.Know = By.Know.at{2n}
  block.next(t2, o, Fl.Way.frame{}, 1n, g => bs2 => u2 => Fa.Flat.with(rest(bs2, u2), d => Fl.Code.push{g, Nil{}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Fi.add.o(z), Nat.add(nk, Nat.add(0n, Nat.add(cost.at4(f, kc), x)))), Fi.Load(bs)), Nat.add(cost.at4(f, kc), Fi.Load(bs)), g => loads.frame.none(t2, g, Nat.add(cost.at4(f, kc), Fi.Load(bs)), Bk.block(f, o, 2n, Unit{}, g, Te.of.imm(v), [kc, t1], 1n, [Nt.Exp.loc{0n}], Te.load.loc(), 6n, bs, u, By.Code.cost(f, 1n, 2n, [kc, t1], 6n, False{}), By.Code.cost(f, 2n, 3n, [kc, t1], 6n, False{}), By.Code.cost(f, 5n, 5n, [kc, t1], 6n, False{}), Sa.frame.const(1n, kc, v, hc), ({==}, ({==}, A.min.l(1n, 1n))), t => w => b1([Fl.Atom.imm{v}, Fl.Atom.loc{0n}], 1n, [kc, t1], [Nt.Exp.loc{0n}], Sa.frame.const(1n, kc, v, hc), ({==}, ({==}, A.min.l(1n, 1n))), t, w), t => w => b2([Fl.Atom.imm{v}, Fl.Atom.loc{0n}], 1n, [kc, t1], [Nt.Exp.loc{0n}], Sa.frame.const(2n, kc, v, hc), ({==}, ({==}, A.min.l(1n, 2n))), t, w), t => w => b3([Fl.Atom.imm{v}, Fl.Atom.loc{0n}], 1n, [kc, t1], [Nt.Exp.loc{0n}], Sa.frame.const(5n, kc, v, hc), ({==}, ({==}, A.min.l(1n, 5n))), t, w))), g => bs2 => u2 => e => push.step.none(rest(bs2, u2), z, late, n, es, k, l, t, w, p, nk, x, Fi.Load(bs2), cost.at4(f, kc), Fi.Load(bs), g, cs, hk, c1(Nat.add(p, 16n), Sbytes_.cells.more(late, l, p, cs), bs2, u2), e))

# the frame in front of the next code: s2 are the bytes of the blocks with this one, c is its cost
def push.step.value(+rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +j: Nat, +na: Nat, +ha: En.Near(Ft.Wd(n, es, Fl.Atom.loc{j}), na, l, Fi.Cls.r(z)), +x: Nat, +s2: Nat, +c: Nat, +b: Nat, +g: Nt.Fn, +cs: Fi.Cells(late, l, p), +hk: En.Near(k, nk, l, Fi.Cls.r(z)), h: Fi.Fits(rr, z, n, es, Nt.Exp.loc{l}, 1n+l, t, w, Nat.add(p, 24n), Nat.add(x, s2)), e: K.Yes(Nat.is_le(s2, Nat.add(c, b)))) ->
  Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.push{g, [Fl.Atom.loc{j}], d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(27n, Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), Nat.add(nk, Nat.add(Nat.add(Nat.add(4n, Nat.add(Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(na, 0n)), Nat.add(c, x)))), b)):
  Fi.up(Fa.Flat.with(rr, d => Fl.Code.push{g, [Fl.Atom.loc{j}], d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(31n, Nat.add(Nat.mul(5n, Fi.Cls.r(z)), Nat.mul(3n, Fi.Cls.o(z)))), Nat.add(nk, na)), Nat.add(x, s2)), Nat.add(Nat.add(Nat.add(27n, Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), Nat.add(nk, Nat.add(Nat.add(Nat.add(4n, Nat.add(Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(na, 0n)), Nat.add(c, x)))), b), Byt.with.fits(rr, d => Fl.Code.push{g, [Fl.Atom.loc{j}], d}, z, late, n, es, k, l, n, es, Nt.Exp.loc{l}, 1n+l, t, w, p, Nat.add(p, 24n), Nat.add(Nat.add(31n, Nat.add(Nat.mul(5n, Fi.Cls.r(z)), Nat.mul(3n, Fi.Cls.o(z)))), Nat.add(nk, na)), Nat.add(x, s2), h, cs, L.le([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), nk, na], [L.F{L.V{2n}, L.P{L.C{5n}, L.P{L.V{0n}, L.V{1n}}}}], L.P{L.C{2n}, L.V{2n}}, L.P{L.P{L.C{31n}, L.P{L.M{5n, L.V{0n}}, L.M{3n, L.V{1n}}}}, L.P{L.V{3n}, L.V{4n}}}, (Ft.late.le(late, Fi.Cls.r(z), Fi.Cls.o(z)), {==})), d => s => g2 => Byt.pre.fits(Imp.Code.gen(d, Imp.Env{n, es}, Nt.Exp.loc{l}, 1n+l), Byt.Pre.push{3n, g, k, [Ft.Wd(n, es, Fl.Atom.loc{j})]}, 3n, z, l, 1n+l, t, w, p, Nat.add(p, 24n), s, Nat.add(Nat.add(31n, Nat.add(Nat.mul(5n, Fi.Cls.r(z)), Nat.mul(3n, Fi.Cls.o(z)))), Nat.add(nk, na)), Nat.add(x, s2), g2, L.le([l], Nil{}, L.P{L.C{3n}, L.M{32n, L.V{0n}}}, L.M{32n, L.P{L.C{1n}, L.V{0n}}}, {==}), i => {==}, i => (+m = Fi.Top(i, 1n+l); +o = Fi.top.ge(i, 1n+l); Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(Byt2.Z(Imp2.Ins.put(Byt.Pre.ins(Byt.Pre.push{3n, g, k, [Ft.Wd(n, es, Fl.Atom.loc{j})]}, i), U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, m)), Nat.add(Nat.add(Nat.add(31n, Nat.add(Nat.mul(5n, Fi.Cls.r(z)), Nat.mul(3n, Fi.Cls.o(z)))), Nat.add(nk, na)), Nat.add(Byt2.Z(Imp2.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, Nat.add(p, 24n)))), Fi.Gain(z, 1n+l, m)))), +g2 => L.le([Byt2.Z(Imp2.Ins.put(Byt.Pre.ins(Byt.Pre.push{3n, g, k, [Ft.Wd(n, es, Fl.Atom.loc{j})]}, i), U32.from_nat(l), Pi.Here(t, w, p))), Byt2.Z(Imp2.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, Nat.add(p, 24n)))), Fi.Gain(z, l, m), Fi.Gain(z, 1n+l, m), Byt2.Dx(l), Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), nk, na], [L.F{L.V{0n}, L.P{L.P{L.C{31n}, L.P{L.M{4n, L.V{5n}}, L.M{3n, L.V{6n}}}}, L.P{L.V{8n}, L.P{L.V{9n}, L.P{L.V{4n}, L.V{1n}}}}}}, L.F{L.P{L.P{L.C{1n}, L.V{4n}}, L.V{2n}}, L.P{L.P{L.C{1n}, L.V{5n}}, L.V{3n}}}], L.P{L.V{0n}, L.V{2n}}, L.P{L.P{L.P{L.C{31n}, L.P{L.M{5n, L.V{5n}}, L.M{3n, L.V{6n}}}}, L.P{L.V{8n}, L.V{9n}}}, L.P{L.V{1n}, L.V{3n}}}, (Byt2.frame1(w, Fi.Cls.r(z), Fi.Cls.o(z), late, l, t, p, g, k, Ft.Wd(n, es, Fl.Atom.loc{j}), i, nk, na, Fi.ctx(z, late, l, m, t, w, p, g2, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), cs), En.real(k, nk, l, z, m, t, w, g2, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), hk), En.real(Ft.Wd(n, es, Fl.Atom.loc{j}), na, l, z, m, t, w, g2, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), ha)), (Fi.pay(z, l, m, t, w, g2, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o)), {==}))))))), L.le([Fi.Cls.r(z), Fi.Cls.o(z), nk, na, x, s2, c, b], [L.F{L.V{5n}, L.P{L.V{6n}, L.V{7n}}}], L.P{L.P{L.P{L.C{31n}, L.P{L.M{5n, L.V{0n}}, L.M{3n, L.V{1n}}}}, L.P{L.V{2n}, L.V{3n}}}, L.P{L.V{4n}, L.V{5n}}}, L.P{L.P{L.P{L.C{27n}, L.P{L.M{4n, L.V{0n}}, L.M{2n, L.V{1n}}}}, L.P{L.V{2n}, L.P{L.P{L.P{L.C{4n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.V{3n}, L.C{0n}}}, L.P{L.V{6n}, L.V{4n}}}}}, L.V{7n}}, (e, {==})))

def push.value(+f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 2n, 1n) -> @+hk: En.Near(Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 6n, 2n, 1n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Fa.Code.flat(f, o, Fa.Env.of(e2), n2, bs, u), Fi.Cls.small{}, n2, es2, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n, t, w, 0n, Nat.add(By.Code.cost(f, 1n, 2n, kn2, 6n, False{}), Fi.Load(bs))), b2: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 2n, 2n) -> @+hk: En.Near(Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 6n, 2n, 2n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Fa.Code.flat(f, o, Fa.Env.of(e2), n2, bs, u), Fi.Cls.mid{}, n2, es2, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n, t, w, 0n, Nat.add(By.Code.cost(f, 2n, 3n, kn2, 6n, False{}), Fi.Load(bs))), b3: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 2n, 5n) -> @+hk: En.Near(Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 6n, 2n, 5n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Fa.Code.flat(f, o, Fa.Env.of(e2), n2, bs, u), Fi.Cls.large{}, n2, es2, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n, t, w, 0n, Nat.add(By.Code.cost(f, 5n, 5n, kn2, 6n, False{}), Fi.Load(bs))), rest: List<&2, Fl.Block> -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +x: Nat, +j: Nat, +na: Nat, +ha: En.Near(Ft.Wd(n, es, Fl.Atom.loc{j}), na, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p), +hk: En.Near(k, nk, l, Fi.Cls.r(z)),
  c1: @+p1: Nat -> @+c: Fi.Cells(True{}, 1n+l, p1) -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(rest(bs2, u2), z, n, es, Nt.Exp.loc{l}, 1n+l, t, w, p1, Nat.add(x, Fi.Load(bs2)))) ->
  Fi.Fits(Fa.Flat.block(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{1n}, Fl.Atom.loc{0n}]), 2n, bs, u), o, Fl.Way.frame{}, 2n, g => bs2 => u2 => Fa.Flat.with(rest(bs2, u2), d => Fl.Code.push{g, [Fl.Atom.loc{j}], d})), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(27n, Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), Nat.add(nk, Nat.add(Nat.add(Nat.add(4n, Nat.add(Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(na, 0n)), Nat.add(By.Block.cost(f, [By.Know.at{6n}, By.Know.at{2n}], 2n, 6n, By.Code.cost(f, 1n, 2n, [By.Know.at{6n}, By.Know.at{2n}], 6n, False{}), By.Code.cost(f, 2n, 3n, [By.Know.at{6n}, By.Know.at{2n}], 6n, False{}), By.Code.cost(f, 5n, 5n, [By.Know.at{6n}, By.Know.at{2n}], 6n, False{})), x)))), Fi.Load(bs))):
  block.next(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{1n}, Fl.Atom.loc{0n}]), 2n, bs, u), o, Fl.Way.frame{}, 2n, g => bs2 => u2 => Fa.Flat.with(rest(bs2, u2), d => Fl.Code.push{g, [Fl.Atom.loc{j}], d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(27n, Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), Nat.add(nk, Nat.add(Nat.add(Nat.add(4n, Nat.add(Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(na, 0n)), Nat.add(By.Block.cost(f, [By.Know.at{6n}, By.Know.at{2n}], 2n, 6n, By.Code.cost(f, 1n, 2n, [By.Know.at{6n}, By.Know.at{2n}], 6n, False{}), By.Code.cost(f, 2n, 3n, [By.Know.at{6n}, By.Know.at{2n}], 6n, False{}), By.Code.cost(f, 5n, 5n, [By.Know.at{6n}, By.Know.at{2n}], 6n, False{})), x)))), Fi.Load(bs)), Nat.add(By.Block.cost(f, [By.Know.at{6n}, By.Know.at{2n}], 2n, 6n, By.Code.cost(f, 1n, 2n, [By.Know.at{6n}, By.Know.at{2n}], 6n, False{}), By.Code.cost(f, 2n, 3n, [By.Know.at{6n}, By.Know.at{2n}], 6n, False{}), By.Code.cost(f, 5n, 5n, [By.Know.at{6n}, By.Know.at{2n}], 6n, False{})), Fi.Load(bs)), g => loads.frame.value(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{1n}, Fl.Atom.loc{0n}]), 2n, bs, u), g, Nat.add(By.Block.cost(f, [By.Know.at{6n}, By.Know.at{2n}], 2n, 6n, By.Code.cost(f, 1n, 2n, [By.Know.at{6n}, By.Know.at{2n}], 6n, False{}), By.Code.cost(f, 2n, 3n, [By.Know.at{6n}, By.Know.at{2n}], 6n, False{}), By.Code.cost(f, 5n, 5n, [By.Know.at{6n}, By.Know.at{2n}], 6n, False{})), Fi.Load(bs)), Bk.block(f, o, 2n, Unit{}, g, Fa.Env.of([Fl.Atom.loc{1n}, Fl.Atom.loc{0n}]), [By.Know.at{6n}, By.Know.at{2n}], 2n, [Nt.Exp.load{Nt.Exp.loc{1n}, 2n}, Nt.Exp.loc{0n}], Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 6n, bs, u, By.Code.cost(f, 1n, 2n, [By.Know.at{6n}, By.Know.at{2n}], 6n, False{}), By.Code.cost(f, 2n, 3n, [By.Know.at{6n}, By.Know.at{2n}], 6n, False{}), By.Code.cost(f, 5n, 5n, [By.Know.at{6n}, By.Know.at{2n}], 6n, False{}), Sa.frame.value(1n), ({==}, ({==}, A.min.l(1n, 1n))), t => w => b1([Fl.Atom.loc{1n}, Fl.Atom.loc{0n}], 2n, [By.Know.at{6n}, By.Know.at{2n}], [Nt.Exp.load{Nt.Exp.loc{1n}, 2n}, Nt.Exp.loc{0n}], Sa.frame.value(1n), ({==}, ({==}, A.min.l(1n, 1n))), t, w), t => w => b2([Fl.Atom.loc{1n}, Fl.Atom.loc{0n}], 2n, [By.Know.at{6n}, By.Know.at{2n}], [Nt.Exp.load{Nt.Exp.loc{1n}, 2n}, Nt.Exp.loc{0n}], Sa.frame.value(2n), ({==}, ({==}, A.min.l(1n, 2n))), t, w), t => w => b3([Fl.Atom.loc{1n}, Fl.Atom.loc{0n}], 2n, [By.Know.at{6n}, By.Know.at{2n}], [Nt.Exp.load{Nt.Exp.loc{1n}, 2n}, Nt.Exp.loc{0n}], Sa.frame.value(5n), ({==}, ({==}, A.min.l(1n, 5n))), t, w))), g => bs2 => u2 => e => push.step.value(rest(bs2, u2), z, late, n, es, k, l, t, w, p, nk, j, na, ha, x, Fi.Load(bs2), By.Block.cost(f, [By.Know.at{6n}, By.Know.at{2n}], 2n, 6n, By.Code.cost(f, 1n, 2n, [By.Know.at{6n}, By.Know.at{2n}], 6n, False{}), By.Code.cost(f, 2n, 3n, [By.Know.at{6n}, By.Know.at{2n}], 6n, False{}), By.Code.cost(f, 5n, 5n, [By.Know.at{6n}, By.Know.at{2n}], 6n, False{})), Fi.Load(bs), g, cs, hk, c1(Nat.add(p, 24n), cells.most(late, l, p, cs), bs2, u2), e))

# Functions and thunks
# --------------------

# a constant in place of the cell: the next code has it
def hold.none(rr: Fa.Flat, +z: Fi.Cls, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +x: Nat, +s2: Nat, +c: Nat, +b: Nat, h: Fi.Fits(rr, z, n, es, k, l, t, w, p, Nat.add(x, s2)), e: K.Yes.of5(s2, c, b)) -> Fi.Fits(rr, z, n, es, k, l, t, w, p, Nat.add(Nat.add(0n, Nat.add(c, x)), b)):
  Fi.up(rr, z, n, es, k, l, t, w, p, Nat.add(x, s2), Nat.add(Nat.add(0n, Nat.add(c, x)), b), h, L.le([x, s2, c, b], [L.f.V6()], L.P{L.V{0n}, L.V{1n}}, L.P{L.P{L.C{0n}, L.P{L.V{2n}, L.V{0n}}}, L.V{3n}}, (e, {==})))

def hold.fun(+rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +g: Nt.Fn, +j: Nat, +na: Nat, +ha: En.Near(Ft.Wd(n, es, Fl.Atom.loc{j}), na, l, Fi.Cls.r(z)), +x: Nat, +s2: Nat, +c: Nat, +b: Nat, +cs: Fi.Cells(late, l, p), h: Fi.Fits(rr, z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, Nat.add(p, 16n), Nat.add(x, s2)), e: K.Yes.of5(s2, c, b)) -> Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.op{Fl.Op.fun{g, [Fl.Atom.loc{j}]}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(add.o(z, na), Nat.add(c, x)), b)):
  Fi.up(Fa.Flat.with(rr, d => Fl.Code.op{Fl.Op.fun{g, [Fl.Atom.loc{j}]}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Fi.add.o(z), na), Nat.add(x, s2)), Nat.add(Nat.add(add.o(z, na), Nat.add(c, x)), b), Ft.fn(rr, z, late, n, es, k, l, t, w, p, g, Fl.Atom.loc{j}, na, Nat.add(x, s2), cs, ha, h), L.le([Fi.Cls.r(z), Fi.Cls.o(z), na, x, s2, c, b], [L.F{L.V{4n}, L.P{L.V{5n}, L.V{6n}}}], L.P{L.P{L.p.C8(), L.V{2n}}, L.P{L.V{3n}, L.V{4n}}}, L.P{L.P{L.P{L.P{L.C{23n}, L.p.M3()}, L.P{L.P{L.C{4n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.V{2n}, L.C{0n}}}}, L.P{L.V{5n}, L.V{3n}}}, L.V{6n}}, (e, {==})))

def live.const(+f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 3n, 1n) -> @+hk: En.Near(Nt.Exp.loc{2n}, 2n, 3n, 1n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.small{}, n2, es2, Nt.Exp.loc{2n}, 3n, t, w, 0n, Nat.add(By.cost.of2(f, kn2), Fi.Load(bs))), b2: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 3n, 2n) -> @+hk: En.Near(Nt.Exp.loc{2n}, 2n, 3n, 2n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.mid{}, n2, es2, Nt.Exp.loc{2n}, 3n, t, w, 0n, Nat.add(By.cost.of3(f, kn2), Fi.Load(bs))), b3: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 3n, 5n) -> @+hk: En.Near(Nt.Exp.loc{2n}, 2n, 3n, 5n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.large{}, n2, es2, Nt.Exp.loc{2n}, 3n, t, w, 0n, Nat.add(By.cost.of4(f, kn2), Fi.Load(bs))), rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>, +v: Fl.Val, +kc: By.Know, +hc: Sa.Const(kc, v), +cs: Fi.Cells(late, l, p),
  c0: @+v: Fl.Val -> @+hv: K.Yes(Nat.is_le(En.Imm(v), 8n)) -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(rest(bs2, u2, Fl.Atom.imm{v}, n), z, n, es, k, l, t, w, p, Nat.add(cost.r(d, z, kn, nk, late), Fi.Load(bs2)))) ->
  Fi.Fits(Fa.Flat.block(Fa.Code.flat(f, o, Te.of.imm(v), 1n, bs, u), o, Fl.Way.fun{False{}}, 1n, g => bs2 => u2 => rest(bs2, u2, Te.imm.fun(g), n)), z, n, es, k, l, t, w, p, Nat.add(Nat.add(0n, Nat.add(cost.at5(f, kc), cost.r(d, z, kn, nk, late))), Fi.Load(bs))):
  +t2 = Fa.Code.flat(f, o, Te.of.imm(v), 1n, bs, u)
  +t1: By.Know = By.Know.at{2n}
  block.next(t2, o, Fl.Way.fun{False{}}, 1n, g => bs2 => u2 => rest(bs2, u2, Te.imm.fun(g), n), z, n, es, k, l, t, w, p, Nat.add(Nat.add(0n, Nat.add(cost.at5(f, kc), cost.r(d, z, kn, nk, late))), Fi.Load(bs)), Nat.add(cost.at5(f, kc), Fi.Load(bs)), g => loads.live.none(t2, g, Nat.add(cost.at5(f, kc), Fi.Load(bs)), Bk.block(f, o, 3n, Unit{}, g, Te.of.imm(v), [kc, t1], 1n, [Nt.Exp.loc{1n}], Nt.Exp.loc{2n}, 2n, bs, u, By.Code.cost(f, 1n, 2n, [kc, t1], 2n, False{}), By.Code.cost(f, 2n, 3n, [kc, t1], 2n, False{}), By.Code.cost(f, 5n, 5n, [kc, t1], 2n, False{}), Sa.fun.const.live(1n, kc, v, hc), ({==}, A.min.l(1n, 1n)), t => w => b1([Fl.Atom.imm{v}, Fl.Atom.loc{0n}], 1n, [kc, t1], [Nt.Exp.loc{1n}], Sa.fun.const.live(1n, kc, v, hc), ({==}, A.min.l(1n, 1n)), t, w), t => w => b2([Fl.Atom.imm{v}, Fl.Atom.loc{0n}], 1n, [kc, t1], [Nt.Exp.loc{1n}], Sa.fun.const.live(2n, kc, v, hc), ({==}, A.min.l(1n, 2n)), t, w), t => w => b3([Fl.Atom.imm{v}, Fl.Atom.loc{0n}], 1n, [kc, t1], [Nt.Exp.loc{1n}], Sa.fun.const.live(5n, kc, v, hc), ({==}, A.min.l(1n, 5n)), t, w))), g => bs2 => u2 => e => hold.none(rest(bs2, u2, Te.imm.fun(g), n), z, n, es, k, l, t, w, p, cost.r(d, z, kn, nk, late), Fi.Load(bs2), cost.at5(f, kc), Fi.Load(bs), c0(Fl.Val.fun{g, Fl.Val.nil{}}, Fu.fun.word(g), bs2, u2), e))

def live.value(+f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 3n, 1n) -> @+hk: En.Near(Nt.Exp.loc{2n}, 2n, 3n, 1n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.small{}, n2, es2, Nt.Exp.loc{2n}, 3n, t, w, 0n, Nat.add(By.cost.of2(f, kn2), Fi.Load(bs))), b2: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 3n, 2n) -> @+hk: En.Near(Nt.Exp.loc{2n}, 2n, 3n, 2n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.mid{}, n2, es2, Nt.Exp.loc{2n}, 3n, t, w, 0n, Nat.add(By.cost.of3(f, kn2), Fi.Load(bs))), b3: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 3n, 5n) -> @+hk: En.Near(Nt.Exp.loc{2n}, 2n, 3n, 5n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.large{}, n2, es2, Nt.Exp.loc{2n}, 3n, t, w, 0n, Nat.add(By.cost.of4(f, kn2), Fi.Load(bs))), rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>, +j: Nat, +na: Nat, +ha: En.Near(Ft.Wd(n, es, Fl.Atom.loc{j}), na, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p),
  c1: @+p1: Nat -> @+c: Fi.Cells(True{}, 1n+l, p1) -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, p1, Nat.add(Fi.cost.r(d, z, kn, nk), Fi.Load(bs2)))) ->
  Fi.Fits(Fa.Flat.block(Fa.Code.flat(f, o, Te.of.loc(), 2n, bs, u), o, Fl.Way.fun{False{}}, 2n, g => bs2 => u2 => Fa.Flat.with(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), d => Fl.Code.op{Fl.Op.fun{g, [Fl.Atom.loc{j}]}, d})), z, n, es, k, l, t, w, p, Nat.add(Nat.add(add.o(z, na), Nat.add(cost.cost(f), Fi.cost.r(d, z, kn, nk))), Fi.Load(bs))):
  +t3 = Fa.Code.flat(f, o, Te.of.loc(), 2n, bs, u)
  +t2: By.Know = By.Know.at{2n}
  +t1: By.Know = By.Know.at{6n}
  block.next(t3, o, Fl.Way.fun{False{}}, 2n, g => bs2 => u2 => Fa.Flat.with(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), d => Fl.Code.op{Fl.Op.fun{g, [Fl.Atom.loc{j}]}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(add.o(z, na), Nat.add(cost.cost(f), Fi.cost.r(d, z, kn, nk))), Fi.Load(bs)), Nat.add(cost.cost(f), Fi.Load(bs)), g => loads.live.value(t3, g, Nat.add(cost.cost(f), Fi.Load(bs)), Bk.block(f, o, 3n, Unit{}, g, Te.of.loc(), [t1, t2], 2n, [Te.load.loc2(), Nt.Exp.loc{1n}], Nt.Exp.loc{2n}, 2n, bs, u, By.Code.cost(f, 1n, 2n, [t1, t2], 2n, False{}), By.Code.cost(f, 2n, 3n, [t1, t2], 2n, False{}), By.Code.cost(f, 5n, 5n, [t1, t2], 2n, False{}), Sa.fun.value.live(1n), ({==}, A.min.l(1n, 1n)), t => w => b1([Fl.Atom.loc{1n}, Fl.Atom.loc{0n}], 2n, [t1, t2], [Te.load.loc2(), Nt.Exp.loc{1n}], Sa.fun.value.live(1n), ({==}, A.min.l(1n, 1n)), t, w), t => w => b2([Fl.Atom.loc{1n}, Fl.Atom.loc{0n}], 2n, [t1, t2], [Te.load.loc2(), Nt.Exp.loc{1n}], Sa.fun.value.live(2n), ({==}, A.min.l(1n, 2n)), t, w), t => w => b3([Fl.Atom.loc{1n}, Fl.Atom.loc{0n}], 2n, [t1, t2], [Te.load.loc2(), Nt.Exp.loc{1n}], Sa.fun.value.live(5n), ({==}, A.min.l(1n, 5n)), t, w))), g => bs2 => u2 => e => hold.fun(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), z, late, n, es, k, l, t, w, p, g, j, na, ha, Fi.cost.r(d, z, kn, nk), Fi.Load(bs2), cost.cost(f), Fi.Load(bs), cs, c1(Nat.add(p, 16n), Sbytes_.cells.more(late, l, p, cs), bs2, u2), e))

def dead.const(+f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 4n, 1n) -> @+hk: En.Near(Nt.Exp.loc{2n}, 2n, 4n, 1n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.small{}, n2, es2, Nt.Exp.loc{2n}, 4n, t, w, 0n, Nat.add(By.cost.of2(f, kn2), Fi.Load(bs))), b2: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 4n, 2n) -> @+hk: En.Near(Nt.Exp.loc{2n}, 2n, 4n, 2n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.mid{}, n2, es2, Nt.Exp.loc{2n}, 4n, t, w, 0n, Nat.add(By.cost.of3(f, kn2), Fi.Load(bs))), b3: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 4n, 5n) -> @+hk: En.Near(Nt.Exp.loc{2n}, 2n, 4n, 5n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.large{}, n2, es2, Nt.Exp.loc{2n}, 4n, t, w, 0n, Nat.add(By.cost.of4(f, kn2), Fi.Load(bs))), rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>, +v: Fl.Val, +kc: By.Know, +hc: Sa.Const(kc, v), +cs: Fi.Cells(late, l, p),
  c0: @+v: Fl.Val -> @+hv: K.Yes(Nat.is_le(En.Imm(v), 8n)) -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(rest(bs2, u2, Fl.Atom.imm{v}, n), z, n, es, k, l, t, w, p, Nat.add(cost.r(d, z, kn, nk, late), Fi.Load(bs2)))) ->
  Fi.Fits(Fa.Flat.block(Fa.Code.flat(f, o, Te.of.imm(v), 1n, bs, u), o, Fl.Way.fun{True{}}, 1n, g => bs2 => u2 => rest(bs2, u2, Te.imm.fun(g), n)), z, n, es, k, l, t, w, p, Nat.add(Nat.add(0n, Nat.add(cost.at6(f, kc), cost.r(d, z, kn, nk, late))), Fi.Load(bs))):
  +t2 = Fa.Code.flat(f, o, Te.of.imm(v), 1n, bs, u)
  +t1: By.Know = By.Know.at{2n}
  block.next(t2, o, Fl.Way.fun{True{}}, 1n, g => bs2 => u2 => rest(bs2, u2, Te.imm.fun(g), n), z, n, es, k, l, t, w, p, Nat.add(Nat.add(0n, Nat.add(cost.at6(f, kc), cost.r(d, z, kn, nk, late))), Fi.Load(bs)), Nat.add(cost.at6(f, kc), Fi.Load(bs)), g => loads.dead.none(t2, g, Nat.add(cost.at6(f, kc), Fi.Load(bs)), Bk.block(f, o, 4n, Unit{}, g, Te.of.imm(v), [kc, t1], 1n, [Nt.Exp.loc{1n}], Nt.Exp.loc{2n}, 2n, bs, u, By.Code.cost(f, 1n, 2n, [kc, t1], 2n, False{}), By.Code.cost(f, 2n, 3n, [kc, t1], 2n, False{}), By.Code.cost(f, 5n, 5n, [kc, t1], 2n, False{}), Sa.fun.const.dead(1n, kc, v, hc), ({==}, A.min.l(1n, 1n)), t => w => b1([Fl.Atom.imm{v}, Fl.Atom.loc{0n}], 1n, [kc, t1], [Nt.Exp.loc{1n}], Sa.fun.const.dead(1n, kc, v, hc), ({==}, A.min.l(1n, 1n)), t, w), t => w => b2([Fl.Atom.imm{v}, Fl.Atom.loc{0n}], 1n, [kc, t1], [Nt.Exp.loc{1n}], Sa.fun.const.dead(2n, kc, v, hc), ({==}, A.min.l(1n, 2n)), t, w), t => w => b3([Fl.Atom.imm{v}, Fl.Atom.loc{0n}], 1n, [kc, t1], [Nt.Exp.loc{1n}], Sa.fun.const.dead(5n, kc, v, hc), ({==}, A.min.l(1n, 5n)), t, w))), g => bs2 => u2 => e => hold.none(rest(bs2, u2, Te.imm.fun(g), n), z, n, es, k, l, t, w, p, cost.r(d, z, kn, nk, late), Fi.Load(bs2), cost.at6(f, kc), Fi.Load(bs), c0(Fl.Val.fun{g, Fl.Val.nil{}}, Fu.fun.word(g), bs2, u2), e))

def dead.value(+f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 4n, 1n) -> @+hk: En.Near(Nt.Exp.loc{2n}, 2n, 4n, 1n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.small{}, n2, es2, Nt.Exp.loc{2n}, 4n, t, w, 0n, Nat.add(By.cost.of2(f, kn2), Fi.Load(bs))), b2: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 4n, 2n) -> @+hk: En.Near(Nt.Exp.loc{2n}, 2n, 4n, 2n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.mid{}, n2, es2, Nt.Exp.loc{2n}, 4n, t, w, 0n, Nat.add(By.cost.of3(f, kn2), Fi.Load(bs))), b3: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 4n, 5n) -> @+hk: En.Near(Nt.Exp.loc{2n}, 2n, 4n, 5n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.large{}, n2, es2, Nt.Exp.loc{2n}, 4n, t, w, 0n, Nat.add(By.cost.of4(f, kn2), Fi.Load(bs))), rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>, +j: Nat, +na: Nat, +ha: En.Near(Ft.Wd(n, es, Fl.Atom.loc{j}), na, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p),
  c1: @+p1: Nat -> @+c: Fi.Cells(True{}, 1n+l, p1) -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, p1, Nat.add(Fi.cost.r(d, z, kn, nk), Fi.Load(bs2)))) ->
  Fi.Fits(Fa.Flat.block(Fa.Code.flat(f, o, Te.of.loc(), 2n, bs, u), o, Fl.Way.fun{True{}}, 2n, g => bs2 => u2 => Fa.Flat.with(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), d => Fl.Code.op{Fl.Op.fun{g, [Fl.Atom.loc{j}]}, d})), z, n, es, k, l, t, w, p, Nat.add(Nat.add(add.o(z, na), Nat.add(cost.at2(f), Fi.cost.r(d, z, kn, nk))), Fi.Load(bs))):
  +t3 = Fa.Code.flat(f, o, Te.of.loc(), 2n, bs, u)
  +t2: By.Know = By.Know.at{2n}
  +t1: By.Know = By.Know.at{6n}
  block.next(t3, o, Fl.Way.fun{True{}}, 2n, g => bs2 => u2 => Fa.Flat.with(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), d => Fl.Code.op{Fl.Op.fun{g, [Fl.Atom.loc{j}]}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(add.o(z, na), Nat.add(cost.at2(f), Fi.cost.r(d, z, kn, nk))), Fi.Load(bs)), Nat.add(cost.at2(f), Fi.Load(bs)), g => loads.dead.value(t3, g, Nat.add(cost.at2(f), Fi.Load(bs)), Bk.block(f, o, 4n, Unit{}, g, Te.of.loc(), [t1, t2], 2n, [Te.load.loc2(), Nt.Exp.loc{1n}], Nt.Exp.loc{2n}, 2n, bs, u, By.Code.cost(f, 1n, 2n, [t1, t2], 2n, False{}), By.Code.cost(f, 2n, 3n, [t1, t2], 2n, False{}), By.Code.cost(f, 5n, 5n, [t1, t2], 2n, False{}), Sa.fun.value.dead(1n), ({==}, A.min.l(1n, 1n)), t => w => b1([Fl.Atom.loc{1n}, Fl.Atom.loc{0n}], 2n, [t1, t2], [Te.load.loc2(), Nt.Exp.loc{1n}], Sa.fun.value.dead(1n), ({==}, A.min.l(1n, 1n)), t, w), t => w => b2([Fl.Atom.loc{1n}, Fl.Atom.loc{0n}], 2n, [t1, t2], [Te.load.loc2(), Nt.Exp.loc{1n}], Sa.fun.value.dead(2n), ({==}, A.min.l(1n, 2n)), t, w), t => w => b3([Fl.Atom.loc{1n}, Fl.Atom.loc{0n}], 2n, [t1, t2], [Te.load.loc2(), Nt.Exp.loc{1n}], Sa.fun.value.dead(5n), ({==}, A.min.l(1n, 5n)), t, w))), g => bs2 => u2 => e => hold.fun(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), z, late, n, es, k, l, t, w, p, g, j, na, ha, Fi.cost.r(d, z, kn, nk), Fi.Load(bs2), cost.at2(f), Fi.Load(bs), cs, c1(Nat.add(p, 16n), Sbytes_.cells.more(late, l, p, cs), bs2, u2), e))

def exp.const(+f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 2n, 1n) -> @+hk: En.Near(Nt.Exp.loc{1n}, 2n, 2n, 1n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.small{}, n2, es2, Nt.Exp.loc{1n}, 2n, t, w, 0n, Nat.add(By.cost.of2(f, kn2), Fi.Load(bs))), b2: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 2n, 2n) -> @+hk: En.Near(Nt.Exp.loc{1n}, 2n, 2n, 2n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.mid{}, n2, es2, Nt.Exp.loc{1n}, 2n, t, w, 0n, Nat.add(By.cost.of3(f, kn2), Fi.Load(bs))), b3: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 2n, 5n) -> @+hk: En.Near(Nt.Exp.loc{1n}, 2n, 2n, 5n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.large{}, n2, es2, Nt.Exp.loc{1n}, 2n, t, w, 0n, Nat.add(By.cost.of4(f, kn2), Fi.Load(bs))), rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>, +v: Fl.Val, +kc: By.Know, +hc: Sa.Const(kc, v), +cs: Fi.Cells(late, l, p),
  c0: @+v: Fl.Val -> @+hv: K.Yes(Nat.is_le(En.Imm(v), 8n)) -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(rest(bs2, u2, Fl.Atom.imm{v}, n), z, n, es, k, l, t, w, p, Nat.add(cost.r(d, z, kn, nk, late), Fi.Load(bs2)))) ->
  Fi.Fits(Fa.Flat.block(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.imm{v}]), 0n, bs, u), o, Fl.Way.exp{}, 0n, g => bs2 => u2 => rest(bs2, u2, Fl.Atom.imm{Fl.Val.exp{g, Fl.Val.nil{}}}, n)), z, n, es, k, l, t, w, p, Nat.add(Nat.add(0n, Nat.add(cost.cost2(f, kc), cost.r(d, z, kn, nk, late))), Fi.Load(bs))):
  +t1 = Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.imm{v}]), 0n, bs, u)
  block.next(t1, o, Fl.Way.exp{}, 0n, g => bs2 => u2 => rest(bs2, u2, Fl.Atom.imm{Fl.Val.exp{g, Fl.Val.nil{}}}, n), z, n, es, k, l, t, w, p, Nat.add(Nat.add(0n, Nat.add(cost.cost2(f, kc), cost.r(d, z, kn, nk, late))), Fi.Load(bs)), Nat.add(cost.cost2(f, kc), Fi.Load(bs)), g => loads.exp.none(t1, g, Nat.add(cost.cost2(f, kc), Fi.Load(bs)), Bk.block(f, o, 2n, Unit{}, g, Fa.Env.of([Fl.Atom.imm{v}]), [kc], 0n, Nil{}, Nt.Exp.loc{1n}, 2n, bs, u, By.Code.cost(f, 1n, 2n, [kc], 2n, False{}), By.Code.cost(f, 2n, 3n, [kc], 2n, False{}), By.Code.cost(f, 5n, 5n, [kc], 2n, False{}), Sa.exp.const(1n, kc, v, hc), ({==}, A.min.l(1n, 1n)), t => w => b1([Fl.Atom.imm{v}], 0n, [kc], Nil{}, Sa.exp.const(1n, kc, v, hc), ({==}, A.min.l(1n, 1n)), t, w), t => w => b2([Fl.Atom.imm{v}], 0n, [kc], Nil{}, Sa.exp.const(2n, kc, v, hc), ({==}, A.min.l(1n, 2n)), t, w), t => w => b3([Fl.Atom.imm{v}], 0n, [kc], Nil{}, Sa.exp.const(5n, kc, v, hc), ({==}, A.min.l(1n, 5n)), t, w))), g => bs2 => u2 => e => hold.none(rest(bs2, u2, Fl.Atom.imm{Fl.Val.exp{g, Fl.Val.nil{}}}, n), z, n, es, k, l, t, w, p, cost.r(d, z, kn, nk, late), Fi.Load(bs2), cost.cost2(f, kc), Fi.Load(bs), c0(Fl.Val.exp{g, Fl.Val.nil{}}, Fu.exp.word(g), bs2, u2), e))

def hold.exp(+rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +g: Nt.Fn, +j: Nat, +na: Nat, +ha: En.Near(Ft.Wd(n, es, Fl.Atom.loc{j}), na, l, Fi.Cls.r(z)), +x: Nat, +s2: Nat, +c: Nat, +b: Nat, +cs: Fi.Cells(late, l, p), h: Fi.Fits(rr, z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, Nat.add(p, 16n), Nat.add(x, s2)), e: K.Yes(Nat.is_le(s2, Nat.add(c, b)))) -> Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.op{Fl.Op.exp{g, [Fl.Atom.loc{j}]}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nat.add(23n, Nat.add(Nat.mul(3n, Fi.Cls.r(z)), Fi.Cls.o(z))), Nat.add(Nat.add(4n, Nat.add(Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(na, 0n))), Nat.add(c, x)), b)):
  Fi.up(Fa.Flat.with(rr, d => Fl.Code.op{Fl.Op.exp{g, [Fl.Atom.loc{j}]}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(27n, Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), na), Nat.add(x, s2)), Nat.add(Nat.add(Nat.add(Nat.add(23n, Nat.add(Nat.mul(3n, Fi.Cls.r(z)), Fi.Cls.o(z))), Nat.add(Nat.add(4n, Nat.add(Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(na, 0n))), Nat.add(c, x)), b), Byt.with.fits(rr, d => Fl.Code.op{Fl.Op.exp{g, [Fl.Atom.loc{j}]}, d}, z, late, n, es, k, l, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, p, Nat.add(p, 16n), Nat.add(Nat.add(27n, Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), na), Nat.add(x, s2), h, cs, L.le([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na], [L.F{L.V{2n}, L.P{L.C{5n}, L.P{L.V{0n}, L.V{1n}}}}], L.P{L.C{2n}, L.V{2n}}, L.P{L.P{L.C{27n}, L.P{L.M{4n, L.V{0n}}, L.M{2n, L.V{1n}}}}, L.V{3n}}, (Ft.late.le(late, Fi.Cls.r(z), Fi.Cls.o(z)), {==})), d => s => g2 => Byt.pre.fits(Imp.Code.gen(d, Imp.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, k, 1n+l), Byt.Pre.thunk{g, Ft.Wd(n, es, Fl.Atom.loc{j})}, 2n, z, l, 1n+l, t, w, p, Nat.add(p, 16n), s, Nat.add(Nat.add(27n, Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), na), Nat.add(x, s2), g2, L.le([l], Nil{}, L.P{L.C{2n}, L.M{32n, L.V{0n}}}, L.M{32n, L.P{L.C{1n}, L.V{0n}}}, {==}), i => {==}, i => (+m = Fi.Top(i, 1n+l); +o = Fi.top.ge(i, 1n+l); Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(Byt2.Z(Imp2.Ins.put(Byt.Pre.ins(Byt.Pre.thunk{g, Ft.Wd(n, es, Fl.Atom.loc{j})}, i), U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, m)), Nat.add(Nat.add(Nat.add(27n, Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), na), Nat.add(Byt2.Z(Imp2.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, Nat.add(p, 16n)))), Fi.Gain(z, 1n+l, m)))), +g2 => L.le([Byt2.Z(Imp2.Ins.put(Byt.Pre.ins(Byt.Pre.thunk{g, Ft.Wd(n, es, Fl.Atom.loc{j})}, i), U32.from_nat(l), Pi.Here(t, w, p))), Byt2.Z(Imp2.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, Nat.add(p, 16n)))), Fi.Gain(z, l, m), Fi.Gain(z, 1n+l, m), Byt2.Dx(l), Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na], [L.F{L.V{0n}, L.P{L.P{L.C{27n}, L.P{L.M{3n, L.V{5n}}, L.M{2n, L.V{6n}}}}, L.P{L.V{8n}, L.P{L.V{4n}, L.V{1n}}}}}, L.F{L.P{L.P{L.C{1n}, L.V{4n}}, L.V{2n}}, L.P{L.P{L.C{1n}, L.V{5n}}, L.V{3n}}}], L.P{L.V{0n}, L.V{2n}}, L.P{L.P{L.P{L.C{27n}, L.P{L.M{4n, L.V{5n}}, L.M{2n, L.V{6n}}}}, L.V{8n}}, L.P{L.V{1n}, L.V{3n}}}, (Byt2.thunk(w, Fi.Cls.r(z), Fi.Cls.o(z), late, l, t, p, g, Ft.Wd(n, es, Fl.Atom.loc{j}), i, na, Fi.ctx(z, late, l, m, t, w, p, g2, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), cs), En.real(Ft.Wd(n, es, Fl.Atom.loc{j}), na, l, z, m, t, w, g2, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), ha)), (Fi.pay(z, l, m, t, w, g2, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o)), {==}))))))), L.le([Fi.Cls.r(z), Fi.Cls.o(z), na, x, s2, c, b], [L.F{L.V{4n}, L.P{L.V{5n}, L.V{6n}}}], L.P{L.P{L.P{L.C{27n}, L.P{L.M{4n, L.V{0n}}, L.M{2n, L.V{1n}}}}, L.V{2n}}, L.P{L.V{3n}, L.V{4n}}}, L.P{L.P{L.P{L.P{L.C{23n}, L.P{L.M{3n, L.V{0n}}, L.V{1n}}}, L.P{L.P{L.C{4n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.V{2n}, L.C{0n}}}}, L.P{L.V{5n}, L.V{3n}}}, L.V{6n}}, (e, {==})))

def exp.value(+f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 2n, 1n) -> @+hk: En.Near(Nt.Exp.loc{1n}, 2n, 2n, 1n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Fa.Code.flat(f, o, Fa.Env.of(e2), n2, bs, u), Fi.Cls.small{}, n2, es2, Nt.Exp.loc{1n}, 2n, t, w, 0n, Nat.add(By.Code.cost(f, 1n, 2n, kn2, 2n, False{}), Fi.Load(bs))), b2: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 2n, 2n) -> @+hk: En.Near(Nt.Exp.loc{1n}, 2n, 2n, 2n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Fa.Code.flat(f, o, Fa.Env.of(e2), n2, bs, u), Fi.Cls.mid{}, n2, es2, Nt.Exp.loc{1n}, 2n, t, w, 0n, Nat.add(By.Code.cost(f, 2n, 3n, kn2, 2n, False{}), Fi.Load(bs))), b3: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 2n, 5n) -> @+hk: En.Near(Nt.Exp.loc{1n}, 2n, 2n, 5n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Fa.Code.flat(f, o, Fa.Env.of(e2), n2, bs, u), Fi.Cls.large{}, n2, es2, Nt.Exp.loc{1n}, 2n, t, w, 0n, Nat.add(By.Code.cost(f, 5n, 5n, kn2, 2n, False{}), Fi.Load(bs))), rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>, +j: Nat, +na: Nat, +ha: En.Near(Ft.Wd(n, es, Fl.Atom.loc{j}), na, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p),
  c1: @+p1: Nat -> @+c: Fi.Cells(True{}, 1n+l, p1) -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, p1, Nat.add(By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z))]), nk, True{}), Fi.Load(bs2)))) ->
  Fi.Fits(Fa.Flat.block(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, bs, u), o, Fl.Way.exp{}, 1n, g => bs2 => u2 => Fa.Flat.with(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), d => Fl.Code.op{Fl.Op.exp{g, [Fl.Atom.loc{j}]}, d})), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nat.add(23n, Nat.add(Nat.mul(3n, Fi.Cls.r(z)), Fi.Cls.o(z))), Nat.add(Nat.add(4n, Nat.add(Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(na, 0n))), Nat.add(By.Block.cost(f, [By.Know.at{6n}], 2n, 2n, By.Code.cost(f, 1n, 2n, [By.Know.at{6n}], 2n, False{}), By.Code.cost(f, 2n, 3n, [By.Know.at{6n}], 2n, False{}), By.Code.cost(f, 5n, 5n, [By.Know.at{6n}], 2n, False{})), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z))]), nk, True{}))), Fi.Load(bs))):
  block.next(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, bs, u), o, Fl.Way.exp{}, 1n, g => bs2 => u2 => Fa.Flat.with(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), d => Fl.Code.op{Fl.Op.exp{g, [Fl.Atom.loc{j}]}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nat.add(23n, Nat.add(Nat.mul(3n, Fi.Cls.r(z)), Fi.Cls.o(z))), Nat.add(Nat.add(4n, Nat.add(Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(na, 0n))), Nat.add(By.Block.cost(f, [By.Know.at{6n}], 2n, 2n, By.Code.cost(f, 1n, 2n, [By.Know.at{6n}], 2n, False{}), By.Code.cost(f, 2n, 3n, [By.Know.at{6n}], 2n, False{}), By.Code.cost(f, 5n, 5n, [By.Know.at{6n}], 2n, False{})), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z))]), nk, True{}))), Fi.Load(bs)), Nat.add(By.Block.cost(f, [By.Know.at{6n}], 2n, 2n, By.Code.cost(f, 1n, 2n, [By.Know.at{6n}], 2n, False{}), By.Code.cost(f, 2n, 3n, [By.Know.at{6n}], 2n, False{}), By.Code.cost(f, 5n, 5n, [By.Know.at{6n}], 2n, False{})), Fi.Load(bs)), g => loads.exp.value(Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, bs, u), g, Nat.add(By.Block.cost(f, [By.Know.at{6n}], 2n, 2n, By.Code.cost(f, 1n, 2n, [By.Know.at{6n}], 2n, False{}), By.Code.cost(f, 2n, 3n, [By.Know.at{6n}], 2n, False{}), By.Code.cost(f, 5n, 5n, [By.Know.at{6n}], 2n, False{})), Fi.Load(bs)), Bk.block(f, o, 2n, Unit{}, g, Fa.Env.of([Fl.Atom.loc{0n}]), [By.Know.at{6n}], 1n, [Nt.Exp.load{Nt.Exp.loc{0n}, 1n}], Nt.Exp.loc{1n}, 2n, bs, u, By.Code.cost(f, 1n, 2n, [By.Know.at{6n}], 2n, False{}), By.Code.cost(f, 2n, 3n, [By.Know.at{6n}], 2n, False{}), By.Code.cost(f, 5n, 5n, [By.Know.at{6n}], 2n, False{}), Sa.exp.value(1n), ({==}, A.min.l(1n, 1n)), t => w => b1([Fl.Atom.loc{0n}], 1n, [By.Know.at{6n}], [Nt.Exp.load{Nt.Exp.loc{0n}, 1n}], Sa.exp.value(1n), ({==}, A.min.l(1n, 1n)), t, w), t => w => b2([Fl.Atom.loc{0n}], 1n, [By.Know.at{6n}], [Nt.Exp.load{Nt.Exp.loc{0n}, 1n}], Sa.exp.value(2n), ({==}, A.min.l(1n, 2n)), t, w), t => w => b3([Fl.Atom.loc{0n}], 1n, [By.Know.at{6n}], [Nt.Exp.load{Nt.Exp.loc{0n}, 1n}], Sa.exp.value(5n), ({==}, A.min.l(1n, 5n)), t, w))), g => bs2 => u2 => e => hold.exp(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), z, late, n, es, k, l, t, w, p, g, j, na, ha, By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z))]), nk, True{}), Fi.Load(bs2), By.Block.cost(f, [By.Know.at{6n}], 2n, 2n, By.Code.cost(f, 1n, 2n, [By.Know.at{6n}], 2n, False{}), By.Code.cost(f, 2n, 3n, [By.Know.at{6n}], 2n, False{}), By.Code.cost(f, 5n, 5n, [By.Know.at{6n}], 2n, False{})), Fi.Load(bs), cs, c1(Nat.add(p, 16n), Sbytes_.cells.more(late, l, p, cs), bs2, u2), e))

# Any captured value
# ------------------

def push.one(kk: By.Know, s: Fa.Sym, +f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 2n, 1n) -> @+hk: En.Near(Te.load.loc(), 6n, 2n, 1n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.small{}, n2, es2, Te.load.loc(), 2n, t, w, 0n, Nat.add(By.Code.cost(f, 1n, 2n, kn2, 6n, False{}), Fi.Load(bs))), b2: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 2n, 2n) -> @+hk: En.Near(Te.load.loc(), 6n, 2n, 2n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.mid{}, n2, es2, Te.load.loc(), 2n, t, w, 0n, Nat.add(By.Code.cost(f, 2n, 3n, kn2, 6n, False{}), Fi.Load(bs))), b3: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 2n, 5n) -> @+hk: En.Near(Te.load.loc(), 6n, 2n, 5n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.large{}, n2, es2, Te.load.loc(), 2n, t, w, 0n, Nat.add(By.Code.cost(f, 5n, 5n, kn2, 6n, False{}), Fi.Load(bs))), rest: List<&2, Fl.Block> -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +x: Nat, hs: En.Know.fits(kk, s, n, es, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p), +hk: En.Near(k, nk, l, Fi.Cls.r(z)), c1: @+p1: Nat -> @+c: Fi.Cells(True{}, 1n+l, p1) -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(rest(bs2, u2), z, n, es, Nt.Exp.loc{l}, 1n+l, t, w, p1, Nat.add(x, Fi.Load(bs2)))) ->
  Fi.Fits(Fa.Flat.push(Fa.Caps.of([Fa.Sym.at(s)], 1n, [Fl.Atom.loc{0n}]), o, as2 => n2 => Te.flat.of(f, o, as2, n2, bs, u), rest), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Fi.add.o(z), Nat.add(nk, Nat.add(By.Caps.cost([kk], Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(By.Block.cost(f, By.know.at(kk), 2n, 6n, By.Code.cost(f, 1n, 2n, By.know.at(kk), 6n, False{}), By.Code.cost(f, 2n, 3n, By.know.at(kk), 6n, False{}), By.Code.cost(f, 5n, 5n, By.know.at(kk), 6n, False{})), x)))), Fi.Load(bs))):
  match kk s:
    case By.Know.at{+x0} Fa.Sym.atom{Fl.Atom.loc{+j}}:
      (_, ha) = hs
      push.value(f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, x, j, x0, ha, cs, hk, c1)
    case By.Know.at{_} Fa.Sym.atom{Fl.Atom.imm{_}}:
      match hs:
    case By.Know.at{_} Fa.Sym.list{_, _, _}:
      match hs:
    case By.Know.list{_, _} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.list{_, _} Fa.Sym.atom{Fl.Atom.imm{_}}:
      match hs:
    case By.Know.list{_, _} Fa.Sym.list{+j, _, _}:
      (h1, _) = hs
      (_, ha) = h1
      push.value(f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, x, j, 1n+Fi.Cls.r(z), ha, cs, hk, c1)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{+v}}:
      push.const(f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, x, v, kk, hs, cs, hk, c1)
    case By.Know.lab{} Fa.Sym.list{_, _, _}:
      match hs:
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{+v}}:
      push.const(f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, x, v, kk, hs, cs, hk, c1)
    case By.Know.nil{} Fa.Sym.list{_, _, _}:
      match hs:
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.imm{+v}}:
      push.const(f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, x, v, kk, hs, cs, hk, c1)
    case By.Know.imm{} Fa.Sym.list{_, _, _}:
      match hs:

def live.one(kk: By.Know, s: Fa.Sym, +f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 3n, 1n) -> @+hk: En.Near(Nt.Exp.loc{2n}, 2n, 3n, 1n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.small{}, n2, es2, Nt.Exp.loc{2n}, 3n, t, w, 0n, Nat.add(By.cost.of2(f, kn2), Fi.Load(bs))), b2: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 3n, 2n) -> @+hk: En.Near(Nt.Exp.loc{2n}, 2n, 3n, 2n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.mid{}, n2, es2, Nt.Exp.loc{2n}, 3n, t, w, 0n, Nat.add(By.cost.of3(f, kn2), Fi.Load(bs))), b3: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 3n, 5n) -> @+hk: En.Near(Nt.Exp.loc{2n}, 2n, 3n, 5n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.large{}, n2, es2, Nt.Exp.loc{2n}, 3n, t, w, 0n, Nat.add(By.cost.of4(f, kn2), Fi.Load(bs))), rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>, hs: En.Know.fits(kk, s, n, es, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p), c0: @+v: Fl.Val -> @+hv: K.Yes(Nat.is_le(En.Imm(v), 8n)) -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(rest(bs2, u2, Fl.Atom.imm{v}, n), z, n, es, k, l, t, w, p, Nat.add(cost.r(d, z, kn, nk, late), Fi.Load(bs2))), c1: @+p1: Nat -> @+c: Fi.Cells(True{}, 1n+l, p1) -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, p1, Nat.add(Fi.cost.r(d, z, kn, nk), Fi.Load(bs2)))) ->
  Fi.Fits(Fa.Flat.clo(Fa.Caps.of([Fa.Sym.at(s)], 1n, [Fl.Atom.loc{0n}]), o, False{}, n, as2 => n2 => Te.flat.of(f, o, as2, n2, bs, u), rest), z, n, es, k, l, t, w, p, Nat.add(Nat.add(By.Hold.cost(By.Caps.count([kk]), Fi.Cls.r(z), Fi.Cls.o(z), [kk]), Nat.add(By.Block.cost(f, By.know.at(kk), 3n, 2n, By.Code.cost(f, 1n, 2n, By.know.at(kk), 2n, False{}), By.Code.cost(f, 2n, 3n, By.know.at(kk), 2n, False{}), By.Code.cost(f, 5n, 5n, By.know.at(kk), 2n, False{})), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Hold.know(By.Caps.count([kk]), Fi.Cls.r(z))]), nk, By.Hold.late(By.Caps.count([kk]), late)))), Fi.Load(bs))):
  match kk s:
    case By.Know.at{+x0} Fa.Sym.atom{Fl.Atom.loc{+j}}:
      (_, ha) = hs
      live.value(f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, d, kn, j, x0, ha, cs, c1)
    case By.Know.at{_} Fa.Sym.atom{Fl.Atom.imm{_}}:
      match hs:
    case By.Know.at{_} Fa.Sym.list{_, _, _}:
      match hs:
    case By.Know.list{_, _} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.list{_, _} Fa.Sym.atom{Fl.Atom.imm{_}}:
      match hs:
    case By.Know.list{_, _} Fa.Sym.list{+j, _, _}:
      (h1, _) = hs
      (_, ha) = h1
      live.value(f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, d, kn, j, 1n+Fi.Cls.r(z), ha, cs, c1)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{+v}}:
      live.const(f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, d, kn, v, kk, hs, cs, c0)
    case By.Know.lab{} Fa.Sym.list{_, _, _}:
      match hs:
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{+v}}:
      live.const(f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, d, kn, v, kk, hs, cs, c0)
    case By.Know.nil{} Fa.Sym.list{_, _, _}:
      match hs:
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.imm{+v}}:
      live.const(f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, d, kn, v, kk, hs, cs, c0)
    case By.Know.imm{} Fa.Sym.list{_, _, _}:
      match hs:

def dead.one(kk: By.Know, s: Fa.Sym, +f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 4n, 1n) -> @+hk: En.Near(Nt.Exp.loc{2n}, 2n, 4n, 1n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.small{}, n2, es2, Nt.Exp.loc{2n}, 4n, t, w, 0n, Nat.add(By.cost.of2(f, kn2), Fi.Load(bs))), b2: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 4n, 2n) -> @+hk: En.Near(Nt.Exp.loc{2n}, 2n, 4n, 2n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.mid{}, n2, es2, Nt.Exp.loc{2n}, 4n, t, w, 0n, Nat.add(By.cost.of3(f, kn2), Fi.Load(bs))), b3: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 4n, 5n) -> @+hk: En.Near(Nt.Exp.loc{2n}, 2n, 4n, 5n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.large{}, n2, es2, Nt.Exp.loc{2n}, 4n, t, w, 0n, Nat.add(By.cost.of4(f, kn2), Fi.Load(bs))), rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>, hs: En.Know.fits(kk, s, n, es, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p), c0: @+v: Fl.Val -> @+hv: K.Yes(Nat.is_le(En.Imm(v), 8n)) -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(rest(bs2, u2, Fl.Atom.imm{v}, n), z, n, es, k, l, t, w, p, Nat.add(cost.r(d, z, kn, nk, late), Fi.Load(bs2))), c1: @+p1: Nat -> @+c: Fi.Cells(True{}, 1n+l, p1) -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, p1, Nat.add(Fi.cost.r(d, z, kn, nk), Fi.Load(bs2)))) ->
  Fi.Fits(Fa.Flat.clo(Fa.Caps.of([Fa.Sym.at(s)], 1n, [Fl.Atom.loc{0n}]), o, True{}, n, as2 => n2 => Te.flat.of(f, o, as2, n2, bs, u), rest), z, n, es, k, l, t, w, p, Nat.add(Nat.add(By.Hold.cost(By.Caps.count([kk]), Fi.Cls.r(z), Fi.Cls.o(z), [kk]), Nat.add(By.Block.cost(f, By.know.at(kk), 4n, 2n, By.Code.cost(f, 1n, 2n, By.know.at(kk), 2n, False{}), By.Code.cost(f, 2n, 3n, By.know.at(kk), 2n, False{}), By.Code.cost(f, 5n, 5n, By.know.at(kk), 2n, False{})), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Hold.know(By.Caps.count([kk]), Fi.Cls.r(z))]), nk, By.Hold.late(By.Caps.count([kk]), late)))), Fi.Load(bs))):
  match kk s:
    case By.Know.at{+x0} Fa.Sym.atom{Fl.Atom.loc{+j}}:
      (_, ha) = hs
      dead.value(f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, d, kn, j, x0, ha, cs, c1)
    case By.Know.at{_} Fa.Sym.atom{Fl.Atom.imm{_}}:
      match hs:
    case By.Know.at{_} Fa.Sym.list{_, _, _}:
      match hs:
    case By.Know.list{_, _} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.list{_, _} Fa.Sym.atom{Fl.Atom.imm{_}}:
      match hs:
    case By.Know.list{_, _} Fa.Sym.list{+j, _, _}:
      (h1, _) = hs
      (_, ha) = h1
      dead.value(f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, d, kn, j, 1n+Fi.Cls.r(z), ha, cs, c1)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{+v}}:
      dead.const(f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, d, kn, v, kk, hs, cs, c0)
    case By.Know.lab{} Fa.Sym.list{_, _, _}:
      match hs:
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{+v}}:
      dead.const(f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, d, kn, v, kk, hs, cs, c0)
    case By.Know.nil{} Fa.Sym.list{_, _, _}:
      match hs:
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.imm{+v}}:
      dead.const(f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, d, kn, v, kk, hs, cs, c0)
    case By.Know.imm{} Fa.Sym.list{_, _, _}:
      match hs:

def exp.one(kk: By.Know, s: Fa.Sym, +f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 2n, 1n) -> @+hk: En.Near(Nt.Exp.loc{1n}, 2n, 2n, 1n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.small{}, n2, es2, Nt.Exp.loc{1n}, 2n, t, w, 0n, Nat.add(By.cost.of2(f, kn2), Fi.Load(bs))), b2: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 2n, 2n) -> @+hk: En.Near(Nt.Exp.loc{1n}, 2n, 2n, 2n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.mid{}, n2, es2, Nt.Exp.loc{1n}, 2n, t, w, 0n, Nat.add(By.cost.of3(f, kn2), Fi.Load(bs))), b3: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 2n, 5n) -> @+hk: En.Near(Nt.Exp.loc{1n}, 2n, 2n, 5n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.large{}, n2, es2, Nt.Exp.loc{1n}, 2n, t, w, 0n, Nat.add(By.cost.of4(f, kn2), Fi.Load(bs))), rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>, hs: En.Know.fits(kk, s, n, es, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p), c0: @+v: Fl.Val -> @+hv: K.Yes(Nat.is_le(En.Imm(v), 8n)) -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(rest(bs2, u2, Fl.Atom.imm{v}, n), z, n, es, k, l, t, w, p, Nat.add(cost.r(d, z, kn, nk, late), Fi.Load(bs2))), c1: @+p1: Nat -> @+c: Fi.Cells(True{}, 1n+l, p1) -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, p1, Nat.add(Fi.cost.r(d, z, kn, nk), Fi.Load(bs2)))) ->
  Fi.Fits(Fa.Flat.exp(Fa.Caps.of([Fa.Sym.at(s)], 0n, Nil{}), o, n, as2 => n2 => Te.flat.of(f, o, as2, n2, bs, u), rest), z, n, es, k, l, t, w, p, Nat.add(Nat.add(By.Hold.cost(By.Caps.count([kk]), Fi.Cls.r(z), Fi.Cls.o(z), [kk]), Nat.add(By.Block.cost(f, By.Caps.know([kk], Nil{}), 2n, 2n, By.Code.cost(f, 1n, 2n, By.Caps.know([kk], Nil{}), 2n, False{}), By.Code.cost(f, 2n, 3n, By.Caps.know([kk], Nil{}), 2n, False{}), By.Code.cost(f, 5n, 5n, By.Caps.know([kk], Nil{}), 2n, False{})), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Hold.know(By.Caps.count([kk]), Fi.Cls.r(z))]), nk, By.Hold.late(By.Caps.count([kk]), late)))), Fi.Load(bs))):
  match kk s:
    case By.Know.at{+x0} Fa.Sym.atom{Fl.Atom.loc{+j}}:
      (_, ha) = hs
      exp.value(f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, d, kn, j, x0, ha, cs, c1)
    case By.Know.at{_} Fa.Sym.atom{Fl.Atom.imm{_}}:
      match hs:
    case By.Know.at{_} Fa.Sym.list{_, _, _}:
      match hs:
    case By.Know.list{_, _} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.list{_, _} Fa.Sym.atom{Fl.Atom.imm{_}}:
      match hs:
    case By.Know.list{_, _} Fa.Sym.list{+j, _, _}:
      (h1, _) = hs
      (_, ha) = h1
      exp.value(f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, d, kn, j, 1n+Fi.Cls.r(z), ha, cs, c1)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{+v}}:
      exp.const(f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, d, kn, v, kk, hs, cs, c0)
    case By.Know.lab{} Fa.Sym.list{_, _, _}:
      match hs:
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{+v}}:
      exp.const(f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, d, kn, v, kk, hs, cs, c0)
    case By.Know.nil{} Fa.Sym.list{_, _, _}:
      match hs:
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.imm{+v}}:
      exp.const(f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, d, kn, v, kk, hs, cs, c0)
    case By.Know.imm{} Fa.Sym.list{_, _, _}:
      match hs:

# FACT: a frame, a function and a thunk with at most one value, before the next code
def push(as: List<&2, Cd.Atom>, +f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 2n, 1n) -> @+hk: En.Near(Te.load.loc(), 6n, 2n, 1n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.small{}, n2, es2, Te.load.loc(), 2n, t, w, 0n, Nat.add(By.Code.cost(f, 1n, 2n, kn2, 6n, False{}), Fi.Load(bs))), b2: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 2n, 2n) -> @+hk: En.Near(Te.load.loc(), 6n, 2n, 2n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.mid{}, n2, es2, Te.load.loc(), 2n, t, w, 0n, Nat.add(By.Code.cost(f, 2n, 3n, kn2, 6n, False{}), Fi.Load(bs))), b3: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 2n, 5n) -> @+hk: En.Near(Te.load.loc(), 6n, 2n, 5n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.large{}, n2, es2, Te.load.loc(), 2n, t, w, 0n, Nat.add(By.Code.cost(f, 5n, 5n, kn2, 6n, False{}), Fi.Load(bs))), rest: List<&2, Fl.Block> -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +x: Nat, +kn: List<&2, By.Know>, +env: Fa.Env(), +st: Sa.Is(env, kn, n, es, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p), +hk: En.Near(k, nk, l, Fi.Cls.r(z)), c1: @+p1: Nat -> @+c: Fi.Cells(True{}, 1n+l, p1) -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(rest(bs2, u2), z, n, es, Nt.Exp.loc{l}, 1n+l, t, w, p1, Nat.add(x, Fi.Load(bs2))), ok: By.One(as)) ->
  Fi.Fits(Fa.Flat.push(Te.of.flat(env, as), o, as2 => n2 => Te.flat.of(f, o, as2, n2, bs, u), rest), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Fi.add.o(z), Nat.add(nk, Nat.add(By.Caps.cost(By.Atoms.know(as, kn), Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(By.Block.cost(f, know.know(as, kn), 2n, 6n, By.Code.cost(f, 1n, 2n, know.know(as, kn), 6n, False{}), By.Code.cost(f, 2n, 3n, know.know(as, kn), 6n, False{}), By.Code.cost(f, 5n, 5n, know.know(as, kn), 6n, False{})), x)))), Fi.Load(bs))):
  match as:
    case Nil{}:
      +t3 = Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, bs, u)
      +t1: By.Know = By.Know.at{2n}
      block.next(t3, o, Fl.Way.frame{}, 1n, g => bs22 => u22 => Fa.Flat.with(rest(bs22, u22), d => Fl.Code.push{g, Nil{}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Fi.add.o(z), Nat.add(nk, Nat.add(0n, Nat.add(cost.at7(f), x)))), Fi.Load(bs)), Nat.add(cost.at7(f), Fi.Load(bs)), g => loads.frame.none(t3, g, Nat.add(cost.at7(f), Fi.Load(bs)), Bk.block(f, o, 2n, Unit{}, g, Fa.Env.of([Fl.Atom.loc{0n}]), [t1], 1n, [Nt.Exp.loc{0n}], Te.load.loc(), 6n, bs, u, By.Code.cost(f, 1n, 2n, [t1], 6n, False{}), By.Code.cost(f, 2n, 3n, [t1], 6n, False{}), By.Code.cost(f, 5n, 5n, [t1], 6n, False{}), Sa.frame.none(1n), ({==}, ({==}, A.min.l(1n, 1n))), t2 => w2 => b1([Fl.Atom.loc{0n}], 1n, [t1], [Nt.Exp.loc{0n}], Sa.frame.none(1n), ({==}, ({==}, A.min.l(1n, 1n))), t2, w2), t2 => w2 => b2([Fl.Atom.loc{0n}], 1n, [t1], [Nt.Exp.loc{0n}], Sa.frame.none(2n), ({==}, ({==}, A.min.l(1n, 2n))), t2, w2), t2 => w2 => b3([Fl.Atom.loc{0n}], 1n, [t1], [Nt.Exp.loc{0n}], Sa.frame.none(5n), ({==}, ({==}, A.min.l(1n, 5n))), t2, w2))), g => bs22 => u22 => e => push.step.none(rest(bs22, u22), z, late, n, es, k, l, t, w, p, nk, x, Fi.Load(bs22), cost.at7(f), Fi.Load(bs), g, cs, hk, c1(Nat.add(p, 16n), Sbytes_.cells.more(late, l, p, cs), bs22, u22), e))
    case Con{+a, Nil{}}:
      push.one(By.Atom.know(a, kn), Fa.Env.sym(env, a), f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, x, Sa.atom.know(a, env, kn, n, es, l, Fi.Cls.r(z), st), cs, hk, c1)
    case Con{+a, Con{+b, +more}}:
      -t4 = know.know(as, kn)
      K.lt.zero(Fi.Fits(Fa.Flat.push(Te.of.flat(env, as), o, as2 => n2 => Te.flat.of(f, o, as2, n2, bs, u), rest), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Fi.add.o(z), Nat.add(nk, Nat.add(By.Caps.cost(By.Atoms.know(as, kn), Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(By.Block.cost(f, t4, 2n, 6n, By.Code.cost(f, 1n, 2n, t4, 6n, False{}), By.Code.cost(f, 2n, 3n, t4, 6n, False{}), By.Code.cost(f, 5n, 5n, t4, 6n, False{})), x)))), Fi.Load(bs))), List.length(&2, Cd.Atom, more), ok)

def live(as: List<&2, Cd.Atom>, +f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 3n, 1n) -> @+hk: En.Near(Nt.Exp.loc{2n}, 2n, 3n, 1n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.small{}, n2, es2, Nt.Exp.loc{2n}, 3n, t, w, 0n, Nat.add(By.cost.of2(f, kn2), Fi.Load(bs))), b2: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 3n, 2n) -> @+hk: En.Near(Nt.Exp.loc{2n}, 2n, 3n, 2n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.mid{}, n2, es2, Nt.Exp.loc{2n}, 3n, t, w, 0n, Nat.add(By.cost.of3(f, kn2), Fi.Load(bs))), b3: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 3n, 5n) -> @+hk: En.Near(Nt.Exp.loc{2n}, 2n, 3n, 5n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.large{}, n2, es2, Nt.Exp.loc{2n}, 3n, t, w, 0n, Nat.add(By.cost.of4(f, kn2), Fi.Load(bs))), rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>, +env: Fa.Env(), +st: Sa.Is(env, kn, n, es, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p), c0: @+v: Fl.Val -> @+hv: K.Yes(Nat.is_le(En.Imm(v), 8n)) -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(rest(bs2, u2, Fl.Atom.imm{v}, n), z, n, es, k, l, t, w, p, Nat.add(cost.r(d, z, kn, nk, late), Fi.Load(bs2))), c1: @+p1: Nat -> @+c: Fi.Cells(True{}, 1n+l, p1) -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, p1, Nat.add(Fi.cost.r(d, z, kn, nk), Fi.Load(bs2))), ok: By.One(as)) ->
  Fi.Fits(Fa.Flat.clo(Te.of.flat(env, as), o, False{}, n, as2 => n2 => Te.flat.of(f, o, as2, n2, bs, u), rest), z, n, es, k, l, t, w, p, Nat.add(Nat.add(cost.count(as, kn, z), Nat.add(By.Block.cost(f, know.know(as, kn), 3n, 2n, By.Code.cost(f, 1n, 2n, know.know(as, kn), 2n, False{}), By.Code.cost(f, 2n, 3n, know.know(as, kn), 2n, False{}), By.Code.cost(f, 5n, 5n, know.know(as, kn), 2n, False{})), cost.o(d, z, kn, as, nk, late))), Fi.Load(bs))):
  match as:
    case Nil{}:
      +t3 = Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, bs, u)
      +t1: By.Know = By.Know.at{2n}
      block.next(t3, o, Fl.Way.fun{False{}}, 1n, g => bs22 => u22 => rest(bs22, u22, Te.imm.fun(g), n), z, n, es, k, l, t, w, p, Nat.add(Nat.add(0n, Nat.add(cost.at8(f), cost.r(d, z, kn, nk, late))), Fi.Load(bs)), Nat.add(cost.at8(f), Fi.Load(bs)), g => loads.live.none(t3, g, Nat.add(cost.at8(f), Fi.Load(bs)), Bk.block(f, o, 3n, Unit{}, g, Fa.Env.of([Fl.Atom.loc{0n}]), [t1], 1n, [Nt.Exp.loc{1n}], Nt.Exp.loc{2n}, 2n, bs, u, By.Code.cost(f, 1n, 2n, [t1], 2n, False{}), By.Code.cost(f, 2n, 3n, [t1], 2n, False{}), By.Code.cost(f, 5n, 5n, [t1], 2n, False{}), Sa.fun.none.live(1n), ({==}, A.min.l(1n, 1n)), t2 => w2 => b1([Fl.Atom.loc{0n}], 1n, [t1], [Nt.Exp.loc{1n}], Sa.fun.none.live(1n), ({==}, A.min.l(1n, 1n)), t2, w2), t2 => w2 => b2([Fl.Atom.loc{0n}], 1n, [t1], [Nt.Exp.loc{1n}], Sa.fun.none.live(2n), ({==}, A.min.l(1n, 2n)), t2, w2), t2 => w2 => b3([Fl.Atom.loc{0n}], 1n, [t1], [Nt.Exp.loc{1n}], Sa.fun.none.live(5n), ({==}, A.min.l(1n, 5n)), t2, w2))), g => bs22 => u22 => e => hold.none(rest(bs22, u22, Te.imm.fun(g), n), z, n, es, k, l, t, w, p, cost.r(d, z, kn, nk, late), Fi.Load(bs22), cost.at8(f), Fi.Load(bs), c0(Fl.Val.fun{g, Fl.Val.nil{}}, Fu.fun.word(g), bs22, u22), e))
    case Con{+a, Nil{}}:
      live.one(By.Atom.know(a, kn), Fa.Env.sym(env, a), f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, d, kn, Sa.atom.know(a, env, kn, n, es, l, Fi.Cls.r(z), st), cs, c0, c1)
    case Con{+a, Con{+b, +more}}:
      -t4 = know.know(as, kn)
      K.lt.zero(Fi.Fits(Fa.Flat.clo(Te.of.flat(env, as), o, False{}, n, as2 => n2 => Te.flat.of(f, o, as2, n2, bs, u), rest), z, n, es, k, l, t, w, p, Nat.add(Nat.add(cost.count(as, kn, z), Nat.add(By.Block.cost(f, t4, 3n, 2n, By.Code.cost(f, 1n, 2n, t4, 2n, False{}), By.Code.cost(f, 2n, 3n, t4, 2n, False{}), By.Code.cost(f, 5n, 5n, t4, 2n, False{})), cost.o(d, z, kn, as, nk, late))), Fi.Load(bs))), List.length(&2, Cd.Atom, more), ok)

def dead(as: List<&2, Cd.Atom>, +f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 4n, 1n) -> @+hk: En.Near(Nt.Exp.loc{2n}, 2n, 4n, 1n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.small{}, n2, es2, Nt.Exp.loc{2n}, 4n, t, w, 0n, Nat.add(By.cost.of2(f, kn2), Fi.Load(bs))), b2: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 4n, 2n) -> @+hk: En.Near(Nt.Exp.loc{2n}, 2n, 4n, 2n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.mid{}, n2, es2, Nt.Exp.loc{2n}, 4n, t, w, 0n, Nat.add(By.cost.of3(f, kn2), Fi.Load(bs))), b3: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 4n, 5n) -> @+hk: En.Near(Nt.Exp.loc{2n}, 2n, 4n, 5n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.large{}, n2, es2, Nt.Exp.loc{2n}, 4n, t, w, 0n, Nat.add(By.cost.of4(f, kn2), Fi.Load(bs))), rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>, +env: Fa.Env(), +st: Sa.Is(env, kn, n, es, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p), c0: @+v: Fl.Val -> @+hv: K.Yes(Nat.is_le(En.Imm(v), 8n)) -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(rest(bs2, u2, Fl.Atom.imm{v}, n), z, n, es, k, l, t, w, p, Nat.add(cost.r(d, z, kn, nk, late), Fi.Load(bs2))), c1: @+p1: Nat -> @+c: Fi.Cells(True{}, 1n+l, p1) -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, p1, Nat.add(Fi.cost.r(d, z, kn, nk), Fi.Load(bs2))), ok: By.One(as)) ->
  Fi.Fits(Fa.Flat.clo(Te.of.flat(env, as), o, True{}, n, as2 => n2 => Te.flat.of(f, o, as2, n2, bs, u), rest), z, n, es, k, l, t, w, p, Nat.add(Nat.add(cost.count(as, kn, z), Nat.add(By.Block.cost(f, know.know(as, kn), 4n, 2n, By.Code.cost(f, 1n, 2n, know.know(as, kn), 2n, False{}), By.Code.cost(f, 2n, 3n, know.know(as, kn), 2n, False{}), By.Code.cost(f, 5n, 5n, know.know(as, kn), 2n, False{})), cost.o(d, z, kn, as, nk, late))), Fi.Load(bs))):
  match as:
    case Nil{}:
      +t3 = Fa.Code.flat(f, o, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, bs, u)
      +t1: By.Know = By.Know.at{2n}
      block.next(t3, o, Fl.Way.fun{True{}}, 1n, g => bs22 => u22 => rest(bs22, u22, Te.imm.fun(g), n), z, n, es, k, l, t, w, p, Nat.add(Nat.add(0n, Nat.add(cost.at9(f), cost.r(d, z, kn, nk, late))), Fi.Load(bs)), Nat.add(cost.at9(f), Fi.Load(bs)), g => loads.dead.none(t3, g, Nat.add(cost.at9(f), Fi.Load(bs)), Bk.block(f, o, 4n, Unit{}, g, Fa.Env.of([Fl.Atom.loc{0n}]), [t1], 1n, [Nt.Exp.loc{1n}], Nt.Exp.loc{2n}, 2n, bs, u, By.Code.cost(f, 1n, 2n, [t1], 2n, False{}), By.Code.cost(f, 2n, 3n, [t1], 2n, False{}), By.Code.cost(f, 5n, 5n, [t1], 2n, False{}), Sa.fun.none.dead(1n), ({==}, A.min.l(1n, 1n)), t2 => w2 => b1([Fl.Atom.loc{0n}], 1n, [t1], [Nt.Exp.loc{1n}], Sa.fun.none.dead(1n), ({==}, A.min.l(1n, 1n)), t2, w2), t2 => w2 => b2([Fl.Atom.loc{0n}], 1n, [t1], [Nt.Exp.loc{1n}], Sa.fun.none.dead(2n), ({==}, A.min.l(1n, 2n)), t2, w2), t2 => w2 => b3([Fl.Atom.loc{0n}], 1n, [t1], [Nt.Exp.loc{1n}], Sa.fun.none.dead(5n), ({==}, A.min.l(1n, 5n)), t2, w2))), g => bs22 => u22 => e => hold.none(rest(bs22, u22, Te.imm.fun(g), n), z, n, es, k, l, t, w, p, cost.r(d, z, kn, nk, late), Fi.Load(bs22), cost.at9(f), Fi.Load(bs), c0(Fl.Val.fun{g, Fl.Val.nil{}}, Fu.fun.word(g), bs22, u22), e))
    case Con{+a, Nil{}}:
      dead.one(By.Atom.know(a, kn), Fa.Env.sym(env, a), f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, d, kn, Sa.atom.know(a, env, kn, n, es, l, Fi.Cls.r(z), st), cs, c0, c1)
    case Con{+a, Con{+b, +more}}:
      -t4 = know.know(as, kn)
      K.lt.zero(Fi.Fits(Fa.Flat.clo(Te.of.flat(env, as), o, True{}, n, as2 => n2 => Te.flat.of(f, o, as2, n2, bs, u), rest), z, n, es, k, l, t, w, p, Nat.add(Nat.add(cost.count(as, kn, z), Nat.add(By.Block.cost(f, t4, 4n, 2n, By.Code.cost(f, 1n, 2n, t4, 2n, False{}), By.Code.cost(f, 2n, 3n, t4, 2n, False{}), By.Code.cost(f, 5n, 5n, t4, 2n, False{})), cost.o(d, z, kn, as, nk, late))), Fi.Load(bs))), List.length(&2, Cd.Atom, more), ok)

def exp(as: List<&2, Cd.Atom>, +f: Cd.Code, +o: Fa.Place, +bs: List<&2, Fl.Block>, +u: Nat, b1: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 2n, 1n) -> @+hk: En.Near(Nt.Exp.loc{1n}, 2n, 2n, 1n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.small{}, n2, es2, Nt.Exp.loc{1n}, 2n, t, w, 0n, Nat.add(By.cost.of2(f, kn2), Fi.Load(bs))), b2: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 2n, 2n) -> @+hk: En.Near(Nt.Exp.loc{1n}, 2n, 2n, 2n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.mid{}, n2, es2, Nt.Exp.loc{1n}, 2n, t, w, 0n, Nat.add(By.cost.of3(f, kn2), Fi.Load(bs))), b3: @+e2: List<&2, Fl.Atom> -> @+n2: Nat -> @+kn2: List<&2, By.Know> -> @+es2: List<&2, Nt.Exp> -> @+st: Sa.Is(Fa.Env.of(e2), kn2, n2, es2, 2n, 5n) -> @+hk: En.Near(Nt.Exp.loc{1n}, 2n, 2n, 5n) -> @+t: U32 -> @+w: Pi.Reg ->
    Fi.Fits(Te.flat.of(f, o, e2, n2, bs, u), Fi.Cls.large{}, n2, es2, Nt.Exp.loc{1n}, 2n, t, w, 0n, Nat.add(By.cost.of4(f, kn2), Fi.Load(bs))), rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +d: Cd.Code, +kn: List<&2, By.Know>, +env: Fa.Env(), +st: Sa.Is(env, kn, n, es, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p), c0: @+v: Fl.Val -> @+hv: K.Yes(Nat.is_le(En.Imm(v), 8n)) -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(rest(bs2, u2, Fl.Atom.imm{v}, n), z, n, es, k, l, t, w, p, Nat.add(cost.r(d, z, kn, nk, late), Fi.Load(bs2))), c1: @+p1: Nat -> @+c: Fi.Cells(True{}, 1n+l, p1) -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(rest(bs2, u2, Fl.Atom.loc{n}, 1n+n), z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, p1, Nat.add(Fi.cost.r(d, z, kn, nk), Fi.Load(bs2))), ok: By.One(as)) ->
  Fi.Fits(Fa.Flat.exp(Fa.Caps.of(Fa.Atoms.flat(env, as), 0n, Nil{}), o, n, as2 => n2 => Te.flat.of(f, o, as2, n2, bs, u), rest), z, n, es, k, l, t, w, p, Nat.add(Nat.add(cost.count(as, kn, z), Nat.add(By.Block.cost(f, By.Caps.know(By.Atoms.know(as, kn), Nil{}), 2n, 2n, By.Code.cost(f, 1n, 2n, By.Caps.know(By.Atoms.know(as, kn), Nil{}), 2n, False{}), By.Code.cost(f, 2n, 3n, By.Caps.know(By.Atoms.know(as, kn), Nil{}), 2n, False{}), By.Code.cost(f, 5n, 5n, By.Caps.know(By.Atoms.know(as, kn), Nil{}), 2n, False{})), cost.o(d, z, kn, as, nk, late))), Fi.Load(bs))):
  match as:
    case Nil{}:
      +t1 = Fa.Code.flat(f, o, Fa.Env.of(Nil{}), 0n, bs, u)
      block.next(t1, o, Fl.Way.exp{}, 0n, g => bs22 => u22 => rest(bs22, u22, Fl.Atom.imm{Fl.Val.exp{g, Fl.Val.nil{}}}, n), z, n, es, k, l, t, w, p, Nat.add(Nat.add(0n, Nat.add(cost.cost3(f), cost.r(d, z, kn, nk, late))), Fi.Load(bs)), Nat.add(cost.cost3(f), Fi.Load(bs)), g => loads.exp.none(t1, g, Nat.add(cost.cost3(f), Fi.Load(bs)), Bk.block(f, o, 2n, Unit{}, g, Fa.Env.of(Nil{}), Nil{}, 0n, Nil{}, Nt.Exp.loc{1n}, 2n, bs, u, By.Code.cost(f, 1n, 2n, Nil{}, 2n, False{}), By.Code.cost(f, 2n, 3n, Nil{}, 2n, False{}), By.Code.cost(f, 5n, 5n, Nil{}, 2n, False{}), Sa.exp.none(1n), ({==}, A.min.l(1n, 1n)), t2 => w2 => b1(Nil{}, 0n, Nil{}, Nil{}, Sa.exp.none(1n), ({==}, A.min.l(1n, 1n)), t2, w2), t2 => w2 => b2(Nil{}, 0n, Nil{}, Nil{}, Sa.exp.none(2n), ({==}, A.min.l(1n, 2n)), t2, w2), t2 => w2 => b3(Nil{}, 0n, Nil{}, Nil{}, Sa.exp.none(5n), ({==}, A.min.l(1n, 5n)), t2, w2))), g => bs22 => u22 => e => hold.none(rest(bs22, u22, Fl.Atom.imm{Fl.Val.exp{g, Fl.Val.nil{}}}, n), z, n, es, k, l, t, w, p, cost.r(d, z, kn, nk, late), Fi.Load(bs22), cost.cost3(f), Fi.Load(bs), c0(Fl.Val.exp{g, Fl.Val.nil{}}, Fu.exp.word(g), bs22, u22), e))
    case Con{+a, Nil{}}:
      exp.one(By.Atom.know(a, kn), Fa.Env.sym(env, a), f, o, bs, u, b1, b2, b3, rest, z, late, n, es, k, l, t, w, p, nk, d, kn, Sa.atom.know(a, env, kn, n, es, l, Fi.Cls.r(z), st), cs, c0, c1)
    case Con{+a, Con{+b, +more}}:
      -t3 = By.Caps.know(By.Atoms.know(as, kn), Nil{})
      K.lt.zero(Fi.Fits(Fa.Flat.exp(Fa.Caps.of(Fa.Atoms.flat(env, as), 0n, Nil{}), o, n, as2 => n2 => Te.flat.of(f, o, as2, n2, bs, u), rest), z, n, es, k, l, t, w, p, Nat.add(Nat.add(cost.count(as, kn, z), Nat.add(By.Block.cost(f, t3, 2n, 2n, By.Code.cost(f, 1n, 2n, t3, 2n, False{}), By.Code.cost(f, 2n, 3n, t3, 2n, False{}), By.Code.cost(f, 5n, 5n, t3, 2n, False{})), cost.o(d, z, kn, as, nk, late))), Fi.Load(bs))), List.length(&2, Cd.Atom, more), ok)
