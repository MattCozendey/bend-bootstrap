# flat: the bounds of the instructions before a code
# ==================================================
#
# When the code of r fits its bound, so does the one that has an instruction in front, with the
# price of this instruction (bytes.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../Native/impl.bend as Nt
import ../../../Flow/impl.bend as Fl
import ../../../Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../../../Book/impl.bend as Bk
import ../../../../Shared/proofs/lin.bend as L
import ../../../Flat/impl.bend as Fa
import ../../../Flat/proofs/kit.bend as Fk
import ../../../Flat/proofs/bytes.bend as By
import ./bytes_env.bend as En
import ./bytes_piece.bend as Pi
import ./bytes_ins.bend as In
import ./bytes_fits.bend as Fi
import ../../../Spirv/Build/proofs/terms.bend as Te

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
      Sl.Ins.pair(e, Te.if.first(q0, l, c))
    case Pre.pair{q0, e, +l}:
      Nt.Ins.let{e, Te.if.first(q0, l, c)}
    case Pre.unpair{e, l}:
      Sl.Ins.pair(e, Te.let.flag(l, c))
    case Pre.data{e}:
      Te.if.data(e, c)
    case Pre.rfl{e}:
      Te.if.rfl(e, c)

def pre.fits(g: Sl.Gen, +q: Pre, +a: Nat, +z: Fi.Cls, +l: Nat, +l1: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +p1: Nat, +s: Nat, +c: Nat, +b: Nat, h: Fi.Gen.fits(g, z, l1, t, w, p1, s, b), r: K.Yes(Nat.is_le(Nat.add(a, Nat.mul(32n, l)), Nat.mul(32n, l1))),
  e: @+i: Nt.Ins -> {Fi.Top(Pre.ins(q, i), l) == Fi.Top(i, l1) : Nat}, st: @+i: Nt.Ins -> Fi.Step(z, l, l1, Fi.Top(i, l1), t, w, In.Z(Em.Ins.put(Pre.ins(q, i), U32.from_nat(l), Pi.Here(t, w, p))), In.z.put(i, l1, t, w, p1), c)) -> Fi.Gen.fits(Sl.Gen.with(g, a, i => Pre.ins(q, i)), z, l, t, w, p, s, Nat.add(c, b)):
  match g:
    case Sl.Gen{+i, +m}:
      +t1 = Em.Ins.put(Pre.ins(q, i), U32.from_nat(l), Pi.Here(t, w, p))
      %Equal.sym(Nat, Fi.Top(Pre.ins(q, i), l), Fi.Top(i, l1), e(i)) : Fi.Within(Nat.add(a, m), _, In.Z(t1), z, l, t, w, s, Nat.add(c, b))
      Fi.within.next(a, m, z, l, l1, Fi.Top(i, l1), t, w, In.Z(t1), In.z.put(i, l1, t, w, p1), s, c, b, h, r, st(i))

# Flat
# ----

# a code with an instruction in front: it is stuck when the code is
def with.fits(rr: Fa.Flat, -f: Fl.Code -> Fl.Code, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +n1: Nat, +es1: List<&2, Nt.Exp>, +k1: Nt.Exp, +l1: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +p1: Nat, +c: Nat, +b: Nat,
  +h: Fi.Fits(rr, z, n1, es1, k1, l1, t, w, p1, b), +cs: Fi.Cells(late, l, p), +e: K.Yes(Nat.is_le(Nat.add(2n, Fi.Late.r(late, z)), c)),
  go: @+d: Fl.Code -> @+s: Nat -> @+g: Fi.Gen.fits(Sl.Code.gen(d, Sl.Env{n1, es1}, k1, l1), z, l1, t, w, p1, s, b) -> Fi.Gen.fits(Sl.Code.gen(f(d), Sl.Env{n, es}, k, l), z, l, t, w, p, s, Nat.add(c, b))) ->
  Fi.Fits(Fa.Flat.with(rr, f), z, n, es, k, l, t, w, p, Nat.add(c, b)):
  match rr:
    case Fa.Flat{+d, +bs, _}:
      +s = Fi.Load(bs)
      Fk.with.any(y => Fi.Gen.fits(Sl.Code.gen(y, Sl.Env{n, es}, k, l), z, l, t, w, p, s, Nat.add(c, b)), d, f,
        Fi.stuck.fits(z, late, l, t, w, p, s, Nat.add(c, b), cs, L.le([Nat.add(2n, Fi.Late.r(late, z)), c, s, b], [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{2n}, L.V{3n}}], L.P{L.V{0n}, L.V{2n}}, L.P{L.V{1n}, L.V{3n}}, (e, (Fi.load.of(Sl.Code.gen(d, Sl.Env{n1, es1}, k1, l1), z, l1, t, w, p1, s, b, h), {==})))),
        go(d, s, h))

# The price of each instruction
# -----------------------------

# a new local is a cheap word
def loc.cheap(+z: Fi.Cls, +l: Nat, +m: Nat, +t: U32, +w: Pi.Reg, h: K.Yes(Fi.Go(z, m, t, w)), g: K.Yes(Nat.is_le(l, m))) -> Pi.Cheap(Nt.Exp.loc{l}, 1n+Fi.Cls.r(z)):
  Fi.dx.le(z, l, m, t, w, h, g)

def step.tup(+z: Fi.Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +q: Bk.Quan, +x: Nt.Exp, +y: Nt.Exp, +a: Nat, +b: Nat, +cs: Fi.Cells(late, l, p), +hx: En.Near(x, a, l, Fi.Cls.r(z)), +hy: En.Near(y, b, l, Fi.Cls.r(z)), +i: Nt.Ins) ->
  Fi.Step(z, l, 1n+l, Fi.Top(i, 1n+l), t, w, In.Z(Em.Ins.put(Pre.ins(Pre.tup{q, x, y}, i), U32.from_nat(l), Pi.Here(t, w, p))), In.z.Here(i, l, t, w, p), Nat.add(Fi.add.o2(z), Nat.add(a, b))):
  +t1 = Em.Ins.put(Pre.ins(Pre.tup{q, x, y}, i), U32.from_nat(l), Pi.Here(t, w, p))
  +m = Fi.Top(i, 1n+l)
  +o = Fi.top.ge(i, 1n+l)
  +t2 = K.trans.succ(l, m, o)
  Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(In.Z(t1), Fi.Gain(z, l, m)), Nat.add(Nat.add(Fi.add.o2(z), Nat.add(a, b)), Nat.add(In.z.Here(i, l, t, w, p), Fi.Gain(z, 1n+l, m)))), +g =>
    L.le([In.Z(t1), In.z.Here(i, l, t, w, p), Fi.Gain(z, l, m), Fi.Gain(z, 1n+l, m), In.Dx(l), Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.r(late, z), a, b], [L.F{L.V{0n}, L.P{L.P{L.C{8n}, L.P{L.M{2n, L.V{5n}}, L.M{2n, L.V{6n}}}}, L.P{L.V{8n}, L.P{L.V{9n}, L.P{L.P{L.C{28n}, L.P{L.M{3n, L.V{5n}}, L.M{2n, L.V{6n}}}}, L.P{L.C{1n}, L.P{L.V{4n}, L.V{1n}}}}}}}}, L.f.P4()], L.P{L.V{0n}, L.V{2n}}, L.P{L.P{L.P{L.C{37n}, L.P{L.M{6n, L.V{5n}}, L.M{4n, L.V{6n}}}}, L.P{L.V{8n}, L.V{9n}}}, L.P{L.V{1n}, L.V{3n}}}, (In.tup(w, Fi.Cls.r(z), Fi.Cls.o(z), late, l, t, p, q, x, y, i, a, b, Fi.ctx(z, late, l, m, t, w, p, g, t2, cs), En.real(x, a, l, z, m, t, w, g, t2, hx), En.real(y, b, l, z, m, t, w, g, t2, hy)), (Fi.pay(z, l, m, t, w, g, t2), {==}))))

def step.cons(+z: Fi.Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +x: Nt.Exp, +y: Nt.Exp, +a: Nat, +b: Nat, +cs: Fi.Cells(late, l, p), +hx: En.Near(x, a, l, Fi.Cls.r(z)), +hy: En.Near(y, b, l, Fi.Cls.r(z)), +i: Nt.Ins) ->
  Fi.Step(z, l, 1n+l, Fi.Top(i, 1n+l), t, w, In.Z(Em.Ins.put(Pre.ins(Pre.cons{x, y}, i), U32.from_nat(l), Pi.Here(t, w, p))), In.Z(Pi.put.Here(i, l, t, w)), Nat.add(Fi.add.of2(z), Fi.add.of3(late, z, a, b))):
  +t3 = Pi.put.Here(i, l, t, w)
  +t1 = Em.Ins.put(Pre.ins(Pre.cons{x, y}, i), U32.from_nat(l), Pi.Here(t, w, p))
  +m = Fi.Top(i, 1n+l)
  +o = Fi.top.ge(i, 1n+l)
  +t2 = K.trans.succ(l, m, o)
  Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(In.Z(t1), Fi.Gain(z, l, m)), Nat.add(Nat.add(Fi.add.of2(z), Fi.add.of3(late, z, a, b)), Nat.add(In.Z(t3), Fi.Gain(z, 1n+l, m)))), +g =>
    L.le([In.Z(t1), In.Z(t3), Fi.Gain(z, l, m), Fi.Gain(z, 1n+l, m), In.Dx(l), Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.r(late, z), a, b], [L.F{L.V{0n}, L.P{L.P{L.C{6n}, L.V{5n}}, L.P{L.V{7n}, L.P{L.V{8n}, L.P{L.V{9n}, L.P{L.V{4n}, L.V{1n}}}}}}}, L.f.P4()], L.P{L.V{0n}, L.V{2n}}, L.P{L.P{L.P{L.C{6n}, L.M{2n, L.V{5n}}}, L.P{L.V{7n}, L.P{L.V{8n}, L.V{9n}}}}, L.P{L.V{1n}, L.V{3n}}}, (In.node([Pi.Pc.save{}, Pi.Pc.exp{x, 3n}, Pi.Pc.exp{y, 4n}, Pi.Pc.call{U32.from_nat(71n)}, Pi.Pc.back{}, Pi.Pc.bind{l, 5n}, Pi.Pc.code{Em.Ins.put(i, U32.from_nat(1n+l), Em.At.whole(Pi.Here(t, w, p))), 6n}], Fi.Cls.r(z), Fi.Cls.o(z), late, t, w, p, [a, b, In.Dx(l), In.Z(t3)], Fi.ctx(z, late, l, m, t, w, p, g, t2, cs), L.P{L.P{L.C{6n}, L.V{1n}}, L.P{L.V{0n}, L.P{L.V{3n}, L.p.V5()}}}, (En.real(x, a, l, z, m, t, w, g, t2, hx), (En.real(y, b, l, z, m, t, w, g, t2, hy), ({==}, In.whole(i, U32.from_nat(1n+l), t, w, p)))), {==}), (Fi.pay(z, l, m, t, w, g, t2), {==}))))
