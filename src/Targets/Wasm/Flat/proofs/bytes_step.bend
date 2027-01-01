# flat: the bounds of the instructions before a code
# ==================================================
#
# When the code of r fits its bound, so does the one that has an instruction in front, with the
# price of this instruction (bytes.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../../../Book/impl.bend as Bk
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../../../Compiler/Flat/proofs/kit.bend as Fk
import ../../../../Compiler/Flat/proofs/bytes.bend as By
import ./bytes_env.bend as En
import ./bytes_piece.bend as Pi
import ./bytes_ins.bend as In
import ./bytes_fits.bend as Fi
import ../../../../Shared/proofs/nums.bend as Nu

# Select
# ------

# the instructions before one code: e, a and b are words, l is the next local
type Pre is Data:
  # a frame of m words
  Pre.push{m: Nat, f: Nt.Fn, k: Nt.Exp, es: List<&2, Nt.Exp>}
  Pre.tup{q: Bk.Quan, a: Nt.Exp, b: Nt.Exp}
  # a function or a thunk with one value
  Pre.fn{f: Nt.Fn, e: Nt.Exp}
  Pre.thunk{f: Nt.Fn, e: Nt.Exp}
  Pre.cons{a: Nt.Exp, b: Nt.Exp}
  # the label that two labels meet at
  Pre.least{a: Nt.Exp, b: Nt.Exp}
  Pre.open{e: Nt.Exp}
  # the components of a pair of the quantity q; the same, when it is stored; and both quantities
  Pre.split{q: Bool, e: Nt.Exp, l: Nat}
  Pre.pair{q: Bool, e: Nt.Exp, l: Nat}
  Pre.unpair{e: Nt.Exp, l: Nat}
  # a test
  Pre.data{e: Nt.Exp}
  Pre.rfl{e: Nt.Exp}

def Pre.ins(q: Pre, c: Nt.Ins) -> Nt.Ins:
  match q:
    case Pre.push{m, f, k, es}:
      Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{m, f}}, Con{k, es}}, c}
    case Pre.tup{q0, a, b}:
      Nt.Ins.cell{Nt.Cell.pair{q0}, [a, b], c}
    case Pre.fn{f, e}:
      Nt.Ins.cell{Nt.Cell.fun{}, [Nt.Exp.imm{Nt.Wd.hdr{2n, f}}, e], c}
    case Pre.thunk{f, e}:
      Nt.Ins.cell{Nt.Cell.exp{}, [Nt.Exp.imm{Nt.Wd.hdr{2n, f}}, e], c}
    case Pre.cons{a, b}:
      Nt.Ins.call{Sl.Rt.cons(), [a, b], c}
    case Pre.least{a, b}:
      Nt.Ins.call{Sl.Rt.min(), [a, b], c}
    case Pre.open{+e}:
      Nt.Ins.call{Sl.Rt.head(), [e], Nt.Ins.call{Sl.Rt.tail(), [e], c}}
    case Pre.split{q0, e, +l}:
      Sl.Ins.pair(e, Nt.Ins.if{Sl.Test.first(q0), Nt.Exp.loc{l}, Sl.Exp.any(), c, Sl.Ins.stuck()})
    case Pre.pair{q0, e, +l}:
      Nt.Ins.let{e, Nt.Ins.if{Sl.Test.first(q0), Nt.Exp.loc{l}, Sl.Exp.any(), c, Sl.Ins.stuck()}}
    case Pre.unpair{e, l}:
      Sl.Ins.pair(e, Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{l}), c})
    case Pre.data{e}:
      Nt.Ins.if{Nt.Test.data{}, e, Sl.Exp.any(), c, Sl.Ins.stuck()}
    case Pre.rfl{e}:
      Nt.Ins.if{Nt.Test.rfl{}, e, Sl.Exp.any(), c, Sl.Ins.stuck()}

def pre.fits(g: Sl.Gen, +q: Pre, +a: Nat, +z: Fi.Cls, +l: Nat, +l1: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +p1: Nat, +s: Nat, +c: Nat, +b: Nat, h: Fi.Gen.fits(g, z, l1, t, w, p1, s, b), r: {Nat.is_le(Nat.add(a, Nat.mul(Nu.n32(), l)), Nat.mul(Nu.n32(), l1)) == True{} : Bool},
  e: @+i: Nt.Ins -> {Fi.Top(Pre.ins(q, i), l) == Fi.Top(i, l1) : Nat}, st: @+i: Nt.Ins -> Fi.Step(z, l, l1, Fi.Top(i, l1), t, w, In.Z(Em.Ins.put(Pre.ins(q, i), U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(i, U32.from_nat(l1), Pi.Here(t, w, p1))), c)) -> Fi.Gen.fits(Sl.Gen.with(g, a, i => Pre.ins(q, i)), z, l, t, w, p, s, Nat.add(c, b)):
  match g:
    case Sl.Gen{+i, +m}:
      %Equal.sym(Nat, Fi.Top(Pre.ins(q, i), l), Fi.Top(i, l1), e(i)) : Fi.Within(Nat.add(a, m), _, In.Z(Em.Ins.put(Pre.ins(q, i), U32.from_nat(l), Pi.Here(t, w, p))), z, l, t, w, s, Nat.add(c, b))
      Fi.within.next(a, m, z, l, l1, Fi.Top(i, l1), t, w, In.Z(Em.Ins.put(Pre.ins(q, i), U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(i, U32.from_nat(l1), Pi.Here(t, w, p1))), s, c, b, h, r, st(i))

# Flat
# ----

# a code with an instruction in front: it is stuck when the code is
def with.fits(rr: Fa.Flat, -f: Fl.Code -> Fl.Code, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +n1: Nat, +es1: List<&2, Nt.Exp>, +k1: Nt.Exp, +l1: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +p1: Nat, +c: Nat, +b: Nat,
  +h: Fi.Fits(rr, z, n1, es1, k1, l1, t, w, p1, b), +cs: Fi.Cells(late, l, p), +e: {Nat.is_le(Nat.add(2n, By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z))), c) == True{} : Bool},
  go: @+d: Fl.Code -> @+s: Nat -> @+g: Fi.Gen.fits(Sl.Code.gen(d, Sl.Env{n1, es1}, k1, l1), z, l1, t, w, p1, s, b) -> Fi.Gen.fits(Sl.Code.gen(f(d), Sl.Env{n, es}, k, l), z, l, t, w, p, s, Nat.add(c, b))) ->
  Fi.Fits(Fa.Flat.with(rr, f), z, n, es, k, l, t, w, p, Nat.add(c, b)):
  match rr:
    case Fa.Flat{+d, +bs, _}:
      +s = Fi.Load(bs)
      Fk.with.any(y => Fi.Gen.fits(Sl.Code.gen(y, Sl.Env{n, es}, k, l), z, l, t, w, p, s, Nat.add(c, b)), d, f,
        Fi.stuck.fits(z, late, l, t, w, p, s, Nat.add(c, b), cs, Li.lin([Nat.add(2n, By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z))), c, s, b], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}, {==}, (e, (Fi.load.of(Sl.Code.gen(d, Sl.Env{n1, es1}, k1, l1), z, l1, t, w, p1, s, b, h), {==})))),
        go(d, s, h))

# The price of each instruction
# -----------------------------

# a new local is a cheap word
def loc.cheap(+z: Fi.Cls, +l: Nat, +m: Nat, +t: U32, +w: Pi.Reg, h: Fi.Ok(Fi.Go(z, m, t, w)), g: {Nat.is_le(l, m) == True{} : Bool}) -> Pi.Cheap(Nt.Exp.loc{l}, 1n+Fi.Cls.r(z)):
  Fi.dx.le(z, l, m, t, w, h, g)

def step.push0(+z: Fi.Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +f: Nt.Fn, +k: Nt.Exp, +b: Nat, +cs: Fi.Cells(late, l, p), +hk: En.Near(k, b, l, Fi.Cls.r(z)), +i: Nt.Ins) ->
  Fi.Step(z, l, 1n+l, Fi.Top(i, 1n+l), t, w, In.Z(Em.Ins.put(Pre.ins(Pre.push{2n, f, k, Nil{}}, i), U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, Nat.add(p, Nu.n16())))), Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), b)):
  +m = Fi.Top(i, 1n+l)
  +o = Fi.top.ge(i, 1n+l)
  Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(In.Z(Em.Ins.put(Pre.ins(Pre.push{2n, f, k, Nil{}}, i), U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, m)), Nat.add(Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), b), Nat.add(In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, Nat.add(p, Nu.n16())))), Fi.Gain(z, 1n+l, m)))), +g =>
    Li.lin([In.Z(Em.Ins.put(Pre.ins(Pre.push{2n, f, k, Nil{}}, i), U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, Nat.add(p, Nu.n16())))), Fi.Gain(z, l, m), Fi.Gain(z, 1n+l, m), In.Dx(l), Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), b], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{5n}}, Li.Ex.mul{2n, Li.Ex.v{6n}}}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{5n}}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{5n}}, Li.Ex.mul{2n, Li.Ex.v{6n}}}}, Li.Ex.v{8n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, {==}, (In.frame0(w, Fi.Cls.r(z), Fi.Cls.o(z), late, l, t, p, f, k, i, b, Fi.ctx(z, late, l, m, t, w, p, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), cs), En.real(k, b, l, z, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), hk)), (Fi.pay(z, l, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o)), {==}))))

def step.push1(+z: Fi.Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +f: Nt.Fn, +k: Nt.Exp, +e: Nt.Exp, +b: Nat, +a: Nat, +cs: Fi.Cells(late, l, p), +hk: En.Near(k, b, l, Fi.Cls.r(z)), +he: En.Near(e, a, l, Fi.Cls.r(z)), +i: Nt.Ins) ->
  Fi.Step(z, l, 1n+l, Fi.Top(i, 1n+l), t, w, In.Z(Em.Ins.put(Pre.ins(Pre.push{3n, f, k, [e]}, i), U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, Nat.add(p, Nu.n24())))), Nat.add(Nat.add(Nu.n31(), Nat.add(Nat.mul(5n, Fi.Cls.r(z)), Nat.mul(3n, Fi.Cls.o(z)))), Nat.add(b, a))):
  +m = Fi.Top(i, 1n+l)
  +o = Fi.top.ge(i, 1n+l)
  Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(In.Z(Em.Ins.put(Pre.ins(Pre.push{3n, f, k, [e]}, i), U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, m)), Nat.add(Nat.add(Nat.add(Nu.n31(), Nat.add(Nat.mul(5n, Fi.Cls.r(z)), Nat.mul(3n, Fi.Cls.o(z)))), Nat.add(b, a)), Nat.add(In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, Nat.add(p, Nu.n24())))), Fi.Gain(z, 1n+l, m)))), +g =>
    Li.lin([In.Z(Em.Ins.put(Pre.ins(Pre.push{3n, f, k, [e]}, i), U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, Nat.add(p, Nu.n24())))), Fi.Gain(z, l, m), Fi.Gain(z, 1n+l, m), In.Dx(l), Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), b, a], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n31()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{5n}}, Li.Ex.mul{3n, Li.Ex.v{6n}}}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{5n}}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n31()}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{5n}}, Li.Ex.mul{3n, Li.Ex.v{6n}}}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{9n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, {==}, (In.frame1(w, Fi.Cls.r(z), Fi.Cls.o(z), late, l, t, p, f, k, e, i, b, a, Fi.ctx(z, late, l, m, t, w, p, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), cs), En.real(k, b, l, z, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), hk), En.real(e, a, l, z, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), he)), (Fi.pay(z, l, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o)), {==}))))

def step.tup(+z: Fi.Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +q: Bk.Quan, +x: Nt.Exp, +y: Nt.Exp, +a: Nat, +b: Nat, +cs: Fi.Cells(late, l, p), +hx: En.Near(x, a, l, Fi.Cls.r(z)), +hy: En.Near(y, b, l, Fi.Cls.r(z)), +i: Nt.Ins) ->
  Fi.Step(z, l, 1n+l, Fi.Top(i, 1n+l), t, w, In.Z(Em.Ins.put(Pre.ins(Pre.tup{q, x, y}, i), U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, Nat.add(p, Nu.n16())))), Nat.add(Nat.add(Nu.n37(), Nat.add(Nat.mul(6n, Fi.Cls.r(z)), Nat.mul(4n, Fi.Cls.o(z)))), Nat.add(a, b))):
  +m = Fi.Top(i, 1n+l)
  +o = Fi.top.ge(i, 1n+l)
  Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(In.Z(Em.Ins.put(Pre.ins(Pre.tup{q, x, y}, i), U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, m)), Nat.add(Nat.add(Nat.add(Nu.n37(), Nat.add(Nat.mul(6n, Fi.Cls.r(z)), Nat.mul(4n, Fi.Cls.o(z)))), Nat.add(a, b)), Nat.add(In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, Nat.add(p, Nu.n16())))), Fi.Gain(z, 1n+l, m)))), +g =>
    Li.lin([In.Z(Em.Ins.put(Pre.ins(Pre.tup{q, x, y}, i), U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, Nat.add(p, Nu.n16())))), Fi.Gain(z, l, m), Fi.Gain(z, 1n+l, m), In.Dx(l), Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), a, b], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{5n}}, Li.Ex.mul{2n, Li.Ex.v{6n}}}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n28()}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{5n}}, Li.Ex.mul{2n, Li.Ex.v{6n}}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}}}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{5n}}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n37()}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{5n}}, Li.Ex.mul{4n, Li.Ex.v{6n}}}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{9n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, {==}, (In.tup(w, Fi.Cls.r(z), Fi.Cls.o(z), late, l, t, p, q, x, y, i, a, b, Fi.ctx(z, late, l, m, t, w, p, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), cs), En.real(x, a, l, z, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), hx), En.real(y, b, l, z, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), hy)), (Fi.pay(z, l, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o)), {==}))))

def step.fn(+z: Fi.Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +f: Nt.Fn, +e: Nt.Exp, +a: Nat, +cs: Fi.Cells(late, l, p), +he: En.Near(e, a, l, Fi.Cls.r(z)), +i: Nt.Ins) ->
  Fi.Step(z, l, 1n+l, Fi.Top(i, 1n+l), t, w, In.Z(Em.Ins.put(Pre.ins(Pre.fn{f, e}, i), U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, Nat.add(p, Nu.n16())))), Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), a)):
  +m = Fi.Top(i, 1n+l)
  +o = Fi.top.ge(i, 1n+l)
  Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(In.Z(Em.Ins.put(Pre.ins(Pre.fn{f, e}, i), U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, m)), Nat.add(Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), a), Nat.add(In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, Nat.add(p, Nu.n16())))), Fi.Gain(z, 1n+l, m)))), +g =>
    Li.lin([In.Z(Em.Ins.put(Pre.ins(Pre.fn{f, e}, i), U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, Nat.add(p, Nu.n16())))), Fi.Gain(z, l, m), Fi.Gain(z, 1n+l, m), In.Dx(l), Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), a], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{5n}}, Li.Ex.mul{2n, Li.Ex.v{6n}}}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{5n}}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{5n}}, Li.Ex.mul{2n, Li.Ex.v{6n}}}}, Li.Ex.v{8n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, {==}, (In.fn(w, Fi.Cls.r(z), Fi.Cls.o(z), late, l, t, p, f, e, i, a, Fi.ctx(z, late, l, m, t, w, p, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), cs), En.real(e, a, l, z, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), he)), (Fi.pay(z, l, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o)), {==}))))

def step.thunk(+z: Fi.Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +f: Nt.Fn, +e: Nt.Exp, +a: Nat, +cs: Fi.Cells(late, l, p), +he: En.Near(e, a, l, Fi.Cls.r(z)), +i: Nt.Ins) ->
  Fi.Step(z, l, 1n+l, Fi.Top(i, 1n+l), t, w, In.Z(Em.Ins.put(Pre.ins(Pre.thunk{f, e}, i), U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, Nat.add(p, Nu.n16())))), Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), a)):
  +m = Fi.Top(i, 1n+l)
  +o = Fi.top.ge(i, 1n+l)
  Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(In.Z(Em.Ins.put(Pre.ins(Pre.thunk{f, e}, i), U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, m)), Nat.add(Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), a), Nat.add(In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, Nat.add(p, Nu.n16())))), Fi.Gain(z, 1n+l, m)))), +g =>
    Li.lin([In.Z(Em.Ins.put(Pre.ins(Pre.thunk{f, e}, i), U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, Nat.add(p, Nu.n16())))), Fi.Gain(z, l, m), Fi.Gain(z, 1n+l, m), In.Dx(l), Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), a], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{5n}}, Li.Ex.mul{2n, Li.Ex.v{6n}}}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{5n}}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{5n}}, Li.Ex.mul{2n, Li.Ex.v{6n}}}}, Li.Ex.v{8n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, {==}, (In.thunk(w, Fi.Cls.r(z), Fi.Cls.o(z), late, l, t, p, f, e, i, a, Fi.ctx(z, late, l, m, t, w, p, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), cs), En.real(e, a, l, z, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), he)), (Fi.pay(z, l, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o)), {==}))))

def step.cons(+z: Fi.Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +x: Nt.Exp, +y: Nt.Exp, +a: Nat, +b: Nat, +cs: Fi.Cells(late, l, p), +hx: En.Near(x, a, l, Fi.Cls.r(z)), +hy: En.Near(y, b, l, Fi.Cls.r(z)), +i: Nt.Ins) ->
  Fi.Step(z, l, 1n+l, Fi.Top(i, 1n+l), t, w, In.Z(Em.Ins.put(Pre.ins(Pre.cons{x, y}, i), U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), Nat.add(Nat.add(6n, Nat.mul(2n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(a, b)))):
  +m = Fi.Top(i, 1n+l)
  +o = Fi.top.ge(i, 1n+l)
  Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(In.Z(Em.Ins.put(Pre.ins(Pre.cons{x, y}, i), U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, m)), Nat.add(Nat.add(Nat.add(6n, Nat.mul(2n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(a, b))), Nat.add(In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), Fi.Gain(z, 1n+l, m)))), +g =>
    Li.lin([In.Z(Em.Ins.put(Pre.ins(Pre.cons{x, y}, i), U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), Fi.Gain(z, l, m), Fi.Gain(z, 1n+l, m), In.Dx(l), Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), a, b], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{5n}}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{9n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, {==}, (In.cons(Fi.Cls.r(z), Fi.Cls.o(z), late, l, t, w, p, x, y, i, a, b, Fi.ctx(z, late, l, m, t, w, p, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), cs), En.real(x, a, l, z, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), hx), En.real(y, b, l, z, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), hy)), (Fi.pay(z, l, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o)), {==}))))

def step.least(+z: Fi.Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +x: Nt.Exp, +y: Nt.Exp, +a: Nat, +b: Nat, +cs: Fi.Cells(late, l, p), +hx: En.Near(x, a, l, Fi.Cls.r(z)), +hy: En.Near(y, b, l, Fi.Cls.r(z)), +i: Nt.Ins) ->
  Fi.Step(z, l, 1n+l, Fi.Top(i, 1n+l), t, w, In.Z(Em.Ins.put(Pre.ins(Pre.least{x, y}, i), U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), Nat.add(Nat.add(6n, Nat.mul(2n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(a, b)))):
  +m = Fi.Top(i, 1n+l)
  +o = Fi.top.ge(i, 1n+l)
  Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(In.Z(Em.Ins.put(Pre.ins(Pre.least{x, y}, i), U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, m)), Nat.add(Nat.add(Nat.add(6n, Nat.mul(2n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(a, b))), Nat.add(In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), Fi.Gain(z, 1n+l, m)))), +g =>
    Li.lin([In.Z(Em.Ins.put(Pre.ins(Pre.least{x, y}, i), U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), Fi.Gain(z, l, m), Fi.Gain(z, 1n+l, m), In.Dx(l), Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), a, b], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{5n}}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{9n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, {==}, (In.least(Fi.Cls.r(z), Fi.Cls.o(z), late, l, t, w, p, x, y, i, a, b, Fi.ctx(z, late, l, m, t, w, p, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), cs), En.real(x, a, l, z, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), hx), En.real(y, b, l, z, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), hy)), (Fi.pay(z, l, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o)), {==}))))

def step.open(+z: Fi.Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +e: Nt.Exp, +a: Nat, +cs: Fi.Cells(late, l, p), +he: En.Near(e, a, l, Fi.Cls.r(z)), +i: Nt.Ins) ->
  Fi.Step(z, l, 2n+l, Fi.Top(i, 2n+l), t, w, In.Z(Em.Ins.put(Pre.ins(Pre.open{e}, i), U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(i, U32.from_nat(2n+l), Pi.Here(t, w, 0n))), Nat.add(Nat.add(12n, Nat.mul(4n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.mul(2n, a)))):
  +m = Fi.Top(i, 2n+l)
  +o = Fi.top.ge(i, 2n+l)
  Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(In.Z(Em.Ins.put(Pre.ins(Pre.open{e}, i), U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, m)), Nat.add(Nat.add(Nat.add(12n, Nat.mul(4n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.mul(2n, a))), Nat.add(In.Z(Em.Ins.put(i, U32.from_nat(2n+l), Pi.Here(t, w, 0n))), Fi.Gain(z, 2n+l, m)))), +g =>
    Li.lin([In.Z(Em.Ins.put(Pre.ins(Pre.open{e}, i), U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(i, U32.from_nat(2n+l), Pi.Here(t, w, 0n))), Fi.Gain(z, l, m), Fi.Gain(z, 1n+l, m), Fi.Gain(z, 2n+l, m), In.Dx(l), In.Dx(1n+l), Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), a, In.Z(Em.Ins.put(Nt.Ins.call{Sl.Rt.tail(), [e], i}, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z))], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.add{Li.Ex.v{10n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{11n}}}}}}, Li.Hy{1n, Li.Ex.v{11n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.v{12n}, Li.Ex.add{Li.Ex.v{10n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{1n}}}}}}, Li.Hy{1n, Li.Ex.v{12n}, Li.Ex.k{0n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{5n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{7n}}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{6n}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{7n}}, Li.Ex.v{4n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{7n}}}, Li.Ex.add{Li.Ex.v{9n}, Li.Ex.mul{2n, Li.Ex.v{10n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}, {==}, (In.head(Fi.Cls.r(z), Fi.Cls.o(z), late, l, t, w, p, e, Nt.Ins.call{Sl.Rt.tail(), [e], i}, a, Fi.ctx(z, late, l, m, t, w, p, g, K.le.trans(l, 2n+l, m, K.le.succ(l, 1n+l, K.le.succ(l, l, K.le.refl(l))), o), cs), En.real(e, a, l, z, m, t, w, g, K.le.trans(l, 2n+l, m, K.le.succ(l, 1n+l, K.le.succ(l, l, K.le.refl(l))), o), he)), (In.rest(Fi.Cls.r(z), Fi.Cls.o(z), False{}, 1n+l, t, w, 0n, e, i, a, Fi.ctx(z, False{}, 1n+l, m, t, w, 0n, g, K.le.trans(1n+l, 2n+l, m, K.le.succ(1n+l, 1n+l, K.le.refl(1n+l)), o), ({==}, K.le.of_zero(Nat.mul(Nu.n24(), 1n+l)))), En.real(e, a, l, z, m, t, w, g, K.le.trans(l, 2n+l, m, K.le.succ(l, 1n+l, K.le.succ(l, l, K.le.refl(l))), o), he)), ({==}, (Fi.pay(z, l, m, t, w, g, K.le.trans(l, 2n+l, m, K.le.succ(l, 1n+l, K.le.succ(l, l, K.le.refl(l))), o)), (Fi.pay(z, 1n+l, m, t, w, g, K.le.trans(1n+l, 2n+l, m, K.le.succ(1n+l, 1n+l, K.le.refl(1n+l)), o)), {==})))))))

def step.split.live(+z: Fi.Cls, +l: Nat, +t: U32, +w: Pi.Reg, +e: Nt.Exp, +a: Nat, +cs: Fi.Cells(False{}, l, 0n), +he: En.Near(e, a, l, Fi.Cls.r(z)), +i: Nt.Ins) ->
  Fi.Step(z, l, 1n+l, Fi.Top(i, 1n+l), t, w, In.Z(Em.Ins.put(Pre.ins(Pre.split{False{}, e, l}, i), U32.from_nat(l), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), Nat.add(Nat.add(Nu.n46(), Nat.mul(5n, Fi.Cls.r(z))), Nat.mul(3n, a))):
  +m = Fi.Top(i, 1n+l)
  +o = Fi.top.ge(i, 1n+l)
  Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(In.Z(Em.Ins.put(Pre.ins(Pre.split{False{}, e, l}, i), U32.from_nat(l), Pi.Here(t, w, 0n))), Fi.Gain(z, l, m)), Nat.add(Nat.add(Nat.add(Nu.n46(), Nat.mul(5n, Fi.Cls.r(z))), Nat.mul(3n, a)), Nat.add(In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), Fi.Gain(z, 1n+l, m)))), +g =>
    Li.lin([In.Z(Em.Ins.put(Pre.ins(Pre.split{False{}, e, l}, i), U32.from_nat(l), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), Fi.Gain(z, l, m), Fi.Gain(z, 1n+l, m), In.Dx(l), Fi.Cls.r(z), Fi.Cls.o(z), By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z)), a, In.Z(Em.Ins.put(Nt.Ins.if{Sl.Test.first(False{}), Nt.Exp.loc{l}, Sl.Exp.any(), i, Sl.Ins.stuck()}, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z))], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n30()}, Li.Ex.mul{3n, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.v{10n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{8n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{9n}}}}}}, Li.Hy{1n, Li.Ex.v{9n}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.v{10n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{1n}}}}}}, Li.Hy{2n, Li.Ex.v{10n}, Li.Ex.k{0n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{5n}}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n46()}, Li.Ex.mul{5n, Li.Ex.v{5n}}}, Li.Ex.mul{3n, Li.Ex.v{8n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, {==}, (In.pair.of(Fi.Cls.r(z), Fi.Cls.o(z), l, t, w, e, Nt.Ins.if{Sl.Test.first(False{}), Nt.Exp.loc{l}, Sl.Exp.any(), i, Sl.Ins.stuck()}, a, Fi.ctx(z, False{}, l, m, t, w, 0n, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), cs), En.real(e, a, l, z, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), he)), (In.first.live(Fi.Cls.r(z), Fi.Cls.o(z), False{}, 1n+l, t, w, 0n, Nt.Exp.loc{l}, i, 1n+Fi.Cls.r(z), Fi.ctx(z, False{}, 1n+l, m, t, w, 0n, g, o, ({==}, K.le.of_zero(Nat.mul(Nu.n24(), 1n+l)))), loc.cheap(z, l, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o))), ({==}, (Fi.pay(z, l, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o)), {==}))))))

def step.pair.live(+z: Fi.Cls, +l: Nat, +t: U32, +w: Pi.Reg, +e: Nt.Exp, +a: Nat, +cs: Fi.Cells(False{}, l, 0n), +he: En.Near(e, a, l, Fi.Cls.r(z)), +i: Nt.Ins) ->
  Fi.Step(z, l, 1n+l, Fi.Top(i, 1n+l), t, w, In.Z(Em.Ins.put(Pre.ins(Pre.pair{False{}, e, l}, i), U32.from_nat(l), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), Nat.add(Nat.add(Nu.n46(), Nat.mul(5n, Fi.Cls.r(z))), Nat.mul(3n, a))):
  +m = Fi.Top(i, 1n+l)
  +o = Fi.top.ge(i, 1n+l)
  Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(In.Z(Em.Ins.put(Pre.ins(Pre.pair{False{}, e, l}, i), U32.from_nat(l), Pi.Here(t, w, 0n))), Fi.Gain(z, l, m)), Nat.add(Nat.add(Nat.add(Nu.n46(), Nat.mul(5n, Fi.Cls.r(z))), Nat.mul(3n, a)), Nat.add(In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), Fi.Gain(z, 1n+l, m)))), +g =>
    Li.lin([In.Z(Em.Ins.put(Pre.ins(Pre.pair{False{}, e, l}, i), U32.from_nat(l), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), Fi.Gain(z, l, m), Fi.Gain(z, 1n+l, m), In.Dx(l), Fi.Cls.r(z), Fi.Cls.o(z), By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z)), a, In.Z(Em.Ins.put(Nt.Ins.if{Sl.Test.first(False{}), Nt.Exp.loc{l}, Sl.Exp.any(), i, Sl.Ins.stuck()}, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z))], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{9n}}}}}, Li.Hy{1n, Li.Ex.v{9n}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.v{10n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{1n}}}}}}, Li.Hy{1n, Li.Ex.v{10n}, Li.Ex.k{0n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{5n}}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n46()}, Li.Ex.mul{5n, Li.Ex.v{5n}}}, Li.Ex.mul{3n, Li.Ex.v{8n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, {==}, (In.let.of(Fi.Cls.r(z), Fi.Cls.o(z), False{}, l, t, w, 0n, e, Nt.Ins.if{Sl.Test.first(False{}), Nt.Exp.loc{l}, Sl.Exp.any(), i, Sl.Ins.stuck()}, a, Fi.ctx(z, False{}, l, m, t, w, 0n, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), cs), En.real(e, a, l, z, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), he)), (In.first.live(Fi.Cls.r(z), Fi.Cls.o(z), False{}, 1n+l, t, w, 0n, Nt.Exp.loc{l}, i, 1n+Fi.Cls.r(z), Fi.ctx(z, False{}, 1n+l, m, t, w, 0n, g, o, ({==}, K.le.of_zero(Nat.mul(Nu.n24(), 1n+l)))), loc.cheap(z, l, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o))), ({==}, (Fi.pay(z, l, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o)), {==}))))))

def step.split.dead(+z: Fi.Cls, +l: Nat, +t: U32, +w: Pi.Reg, +e: Nt.Exp, +a: Nat, +cs: Fi.Cells(False{}, l, 0n), +he: En.Near(e, a, l, Fi.Cls.r(z)), +i: Nt.Ins) ->
  Fi.Step(z, l, 1n+l, Fi.Top(i, 1n+l), t, w, In.Z(Em.Ins.put(Pre.ins(Pre.split{True{}, e, l}, i), U32.from_nat(l), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), Nat.add(Nat.add(Nu.n46(), Nat.mul(5n, Fi.Cls.r(z))), Nat.mul(3n, a))):
  +m = Fi.Top(i, 1n+l)
  +o = Fi.top.ge(i, 1n+l)
  Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(In.Z(Em.Ins.put(Pre.ins(Pre.split{True{}, e, l}, i), U32.from_nat(l), Pi.Here(t, w, 0n))), Fi.Gain(z, l, m)), Nat.add(Nat.add(Nat.add(Nu.n46(), Nat.mul(5n, Fi.Cls.r(z))), Nat.mul(3n, a)), Nat.add(In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), Fi.Gain(z, 1n+l, m)))), +g =>
    Li.lin([In.Z(Em.Ins.put(Pre.ins(Pre.split{True{}, e, l}, i), U32.from_nat(l), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), Fi.Gain(z, l, m), Fi.Gain(z, 1n+l, m), In.Dx(l), Fi.Cls.r(z), Fi.Cls.o(z), By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z)), a, In.Z(Em.Ins.put(Nt.Ins.if{Sl.Test.first(True{}), Nt.Exp.loc{l}, Sl.Exp.any(), i, Sl.Ins.stuck()}, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z))], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n30()}, Li.Ex.mul{3n, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.v{10n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{8n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{9n}}}}}}, Li.Hy{1n, Li.Ex.v{9n}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{10n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{1n}}}}}}, Li.Hy{2n, Li.Ex.v{10n}, Li.Ex.k{0n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{5n}}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n46()}, Li.Ex.mul{5n, Li.Ex.v{5n}}}, Li.Ex.mul{3n, Li.Ex.v{8n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, {==}, (In.pair.of(Fi.Cls.r(z), Fi.Cls.o(z), l, t, w, e, Nt.Ins.if{Sl.Test.first(True{}), Nt.Exp.loc{l}, Sl.Exp.any(), i, Sl.Ins.stuck()}, a, Fi.ctx(z, False{}, l, m, t, w, 0n, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), cs), En.real(e, a, l, z, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), he)), (In.first.dead(Fi.Cls.r(z), Fi.Cls.o(z), False{}, 1n+l, t, w, 0n, Nt.Exp.loc{l}, i, 1n+Fi.Cls.r(z), Fi.ctx(z, False{}, 1n+l, m, t, w, 0n, g, o, ({==}, K.le.of_zero(Nat.mul(Nu.n24(), 1n+l)))), loc.cheap(z, l, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o))), ({==}, (Fi.pay(z, l, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o)), {==}))))))

def step.pair.dead(+z: Fi.Cls, +l: Nat, +t: U32, +w: Pi.Reg, +e: Nt.Exp, +a: Nat, +cs: Fi.Cells(False{}, l, 0n), +he: En.Near(e, a, l, Fi.Cls.r(z)), +i: Nt.Ins) ->
  Fi.Step(z, l, 1n+l, Fi.Top(i, 1n+l), t, w, In.Z(Em.Ins.put(Pre.ins(Pre.pair{True{}, e, l}, i), U32.from_nat(l), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), Nat.add(Nat.add(Nu.n46(), Nat.mul(5n, Fi.Cls.r(z))), Nat.mul(3n, a))):
  +m = Fi.Top(i, 1n+l)
  +o = Fi.top.ge(i, 1n+l)
  Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(In.Z(Em.Ins.put(Pre.ins(Pre.pair{True{}, e, l}, i), U32.from_nat(l), Pi.Here(t, w, 0n))), Fi.Gain(z, l, m)), Nat.add(Nat.add(Nat.add(Nu.n46(), Nat.mul(5n, Fi.Cls.r(z))), Nat.mul(3n, a)), Nat.add(In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), Fi.Gain(z, 1n+l, m)))), +g =>
    Li.lin([In.Z(Em.Ins.put(Pre.ins(Pre.pair{True{}, e, l}, i), U32.from_nat(l), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), Fi.Gain(z, l, m), Fi.Gain(z, 1n+l, m), In.Dx(l), Fi.Cls.r(z), Fi.Cls.o(z), By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z)), a, In.Z(Em.Ins.put(Nt.Ins.if{Sl.Test.first(True{}), Nt.Exp.loc{l}, Sl.Exp.any(), i, Sl.Ins.stuck()}, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z))], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{9n}}}}}, Li.Hy{1n, Li.Ex.v{9n}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{10n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{1n}}}}}}, Li.Hy{1n, Li.Ex.v{10n}, Li.Ex.k{0n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{5n}}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n46()}, Li.Ex.mul{5n, Li.Ex.v{5n}}}, Li.Ex.mul{3n, Li.Ex.v{8n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, {==}, (In.let.of(Fi.Cls.r(z), Fi.Cls.o(z), False{}, l, t, w, 0n, e, Nt.Ins.if{Sl.Test.first(True{}), Nt.Exp.loc{l}, Sl.Exp.any(), i, Sl.Ins.stuck()}, a, Fi.ctx(z, False{}, l, m, t, w, 0n, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), cs), En.real(e, a, l, z, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o), he)), (In.first.dead(Fi.Cls.r(z), Fi.Cls.o(z), False{}, 1n+l, t, w, 0n, Nt.Exp.loc{l}, i, 1n+Fi.Cls.r(z), Fi.ctx(z, False{}, 1n+l, m, t, w, 0n, g, o, ({==}, K.le.of_zero(Nat.mul(Nu.n24(), 1n+l)))), loc.cheap(z, l, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o))), ({==}, (Fi.pay(z, l, m, t, w, g, K.le.trans(l, 1n+l, m, K.le.succ(l, l, K.le.refl(l)), o)), {==}))))))

def step.unpair(+z: Fi.Cls, +l: Nat, +t: U32, +w: Pi.Reg, +e: Nt.Exp, +a: Nat, +cs: Fi.Cells(False{}, l, 0n), +he: En.Near(e, a, l, Fi.Cls.r(z)), +i: Nt.Ins) ->
  Fi.Step(z, l, 2n+l, Fi.Top(i, 2n+l), t, w, In.Z(Em.Ins.put(Pre.ins(Pre.unpair{e, l}, i), U32.from_nat(l), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(i, U32.from_nat(2n+l), Pi.Here(t, w, 0n))), Nat.add(Nat.add(Nu.n58(), Nat.mul(6n, Fi.Cls.r(z))), Nat.mul(3n, a))):
  +m = Fi.Top(i, 2n+l)
  +o = Fi.top.ge(i, 2n+l)
  Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(In.Z(Em.Ins.put(Pre.ins(Pre.unpair{e, l}, i), U32.from_nat(l), Pi.Here(t, w, 0n))), Fi.Gain(z, l, m)), Nat.add(Nat.add(Nat.add(Nu.n58(), Nat.mul(6n, Fi.Cls.r(z))), Nat.mul(3n, a)), Nat.add(In.Z(Em.Ins.put(i, U32.from_nat(2n+l), Pi.Here(t, w, 0n))), Fi.Gain(z, 2n+l, m)))), +g =>
    Li.lin([In.Z(Em.Ins.put(Pre.ins(Pre.unpair{e, l}, i), U32.from_nat(l), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(i, U32.from_nat(2n+l), Pi.Here(t, w, 0n))), Fi.Gain(z, l, m), Fi.Gain(z, 1n+l, m), Fi.Gain(z, 2n+l, m), In.Dx(l), In.Dx(1n+l), Fi.Cls.r(z), Fi.Cls.o(z), By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z)), a, In.Z(Em.Ins.put(Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{l}), i}, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z))], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n30()}, Li.Ex.mul{3n, Li.Ex.v{7n}}}, Li.Ex.add{Li.Ex.v{12n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{10n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{11n}}}}}}, Li.Hy{1n, Li.Ex.v{11n}, Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{1n}}}}}}, Li.Hy{1n, Li.Ex.v{12n}, Li.Ex.k{0n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{5n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{7n}}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{6n}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{7n}}, Li.Ex.v{4n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n58()}, Li.Ex.mul{6n, Li.Ex.v{7n}}}, Li.Ex.mul{3n, Li.Ex.v{10n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}, {==}, (In.pair.of(Fi.Cls.r(z), Fi.Cls.o(z), l, t, w, e, Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{l}), i}, a, Fi.ctx(z, False{}, l, m, t, w, 0n, g, K.le.trans(l, 2n+l, m, K.le.succ(l, 1n+l, K.le.succ(l, l, K.le.refl(l))), o), cs), En.real(e, a, l, z, m, t, w, g, K.le.trans(l, 2n+l, m, K.le.succ(l, 1n+l, K.le.succ(l, l, K.le.refl(l))), o), he)), (In.flag(Fi.Cls.r(z), Fi.Cls.o(z), False{}, 1n+l, t, w, 0n, Nt.Exp.loc{l}, i, 1n+Fi.Cls.r(z), Fi.ctx(z, False{}, 1n+l, m, t, w, 0n, g, K.le.trans(1n+l, 2n+l, m, K.le.succ(1n+l, 1n+l, K.le.refl(1n+l)), o), ({==}, K.le.of_zero(Nat.mul(Nu.n24(), 1n+l)))), loc.cheap(z, l, m, t, w, g, K.le.trans(l, 2n+l, m, K.le.succ(l, 1n+l, K.le.succ(l, l, K.le.refl(l))), o))), ({==}, (Fi.pay(z, l, m, t, w, g, K.le.trans(l, 2n+l, m, K.le.succ(l, 1n+l, K.le.succ(l, l, K.le.refl(l))), o)), (Fi.pay(z, 1n+l, m, t, w, g, K.le.trans(1n+l, 2n+l, m, K.le.succ(1n+l, 1n+l, K.le.refl(1n+l)), o)), {==})))))))

def step.data(+z: Fi.Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +e: Nt.Exp, +a: Nat, +cs: Fi.Cells(late, l, p), +he: En.Near(e, a, l, Fi.Cls.r(z)), +i: Nt.Ins) ->
  Fi.Step(z, l, l, Fi.Top(i, l), t, w, In.Z(Em.Ins.put(Pre.ins(Pre.data{e}, i), U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(i, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(13n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), a))):
  +m = Fi.Top(i, l)
  +o = Fi.top.ge(i, l)
  Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(In.Z(Em.Ins.put(Pre.ins(Pre.data{e}, i), U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, m)), Nat.add(Nat.add(13n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), a)), Nat.add(In.Z(Em.Ins.put(i, U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, m)))), +g =>
    Li.lin([In.Z(Em.Ins.put(Pre.ins(Pre.data{e}, i), U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(i, U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, m), Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), a], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{1n}}}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, {==}, (In.data(Fi.Cls.r(z), Fi.Cls.o(z), late, l, t, w, p, e, i, a, Fi.ctx(z, late, l, m, t, w, p, g, o, cs), En.real(e, a, l, z, m, t, w, g, o, he)), {==})))

def step.rfl(+z: Fi.Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +e: Nt.Exp, +a: Nat, +cs: Fi.Cells(late, l, p), +he: En.Near(e, a, l, Fi.Cls.r(z)), +i: Nt.Ins) ->
  Fi.Step(z, l, l, Fi.Top(i, l), t, w, In.Z(Em.Ins.put(Pre.ins(Pre.rfl{e}, i), U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(i, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(14n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), a))):
  +m = Fi.Top(i, l)
  +o = Fi.top.ge(i, l)
  Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(In.Z(Em.Ins.put(Pre.ins(Pre.rfl{e}, i), U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, m)), Nat.add(Nat.add(14n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), a)), Nat.add(In.Z(Em.Ins.put(i, U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, m)))), +g =>
    Li.lin([In.Z(Em.Ins.put(Pre.ins(Pre.rfl{e}, i), U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Em.Ins.put(i, U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, m), Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), a], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{1n}}}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, {==}, (In.refl(Fi.Cls.r(z), Fi.Cls.o(z), late, l, t, w, p, e, i, a, Fi.ctx(z, late, l, m, t, w, p, g, o, cs), En.real(e, a, l, z, m, t, w, g, o, he)), {==})))
