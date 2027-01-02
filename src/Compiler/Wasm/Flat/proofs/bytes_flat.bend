# flat: the bounds of the codes that Flat makes from one code
# ===========================================================
#
# One lemma for each instruction of Flow that has one code after it: the code with the
# instruction in front costs the price of the instruction more. For split and pair: bytes_ways.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../Native/impl.bend as Nt
import ../../../Flow/impl.bend as Fl
import ../../../Select/impl.bend as Sl
import ../../../../Shared/proofs/lin.bend as L
import ../../../Flat/impl.bend as Fa
import ../../../Flat/proofs/bytes.bend as By
import ./bytes_env.bend as En
import ./bytes_piece.bend as Pi
import ./bytes_fits.bend as Fi
import ./bytes_step.bend as St
import ./bytes_ins.bend as Byt
import ../../Emit/impl.bend as Imp
import ../../../Code/impl.bend as Im

# the word that Select has for the atom a, in the environment of the n words es
def Wd(n: Nat, es: List<&2, Nt.Exp>, a: Fl.Atom) -> Nt.Exp:
  Sl.Atom.exp(Sl.Env{n, es}, a)

def wd.flat(n: Nat, es: List<&2, Nt.Exp>, env: Fa.Env(), p1: Im.Atom) -> Nt.Exp:
  Wd(n, es, Fa.Atom.flat(env, p1))

def jump.rt(p0: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +env: Fa.Env(), p1: Im.Atom, p2: Im.Atom, k: Nt.Exp) -> Nt.Ins:
  Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.apply(p0)}, [wd.flat(n, es, env, p1), wd.flat(n, es, env, p2), k]}


# what new cells take at most before a call
def late.le(late: Bool, +r: Nat, +o: Nat) -> K.Yes(Nat.is_le(By.Late(late, r, o), 5n+Nat.add(r, o))):
  match late:
    case False{}:
      {==}
    case True{}:
      K.le.refl(5n+Nat.add(r, o))

# a function with a value
def fn(rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +f: Nt.Fn, +a: Fl.Atom, +na: Nat, +x: Nat, +cs: Fi.Cells(late, l, p), +ha: En.Near(Wd(n, es, a), na, l, Fi.Cls.r(z)),
  +h: Fi.Fits(rr, z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, Nat.add(p, 16n), x)) -> Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.op{Fl.Op.fun{f, [a]}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Fi.add.o(z), na), x)):
  St.with.fits(rr, d => Fl.Code.op{Fl.Op.fun{f, [a]}, d}, z, late, n, es, k, l, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, p, Nat.add(p, 16n), Nat.add(Fi.add.o(z), na), x, h, cs, L.le([Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.r(late, z), na], [L.F{L.V{2n}, L.p.C9()}], L.P{L.C{2n}, L.V{2n}}, L.P{L.p.C8(), L.V{3n}}, (late.le(late, Fi.Cls.r(z), Fi.Cls.o(z)), {==})),
    d => s => g => St.pre.fits(Sl.Code.gen(d, Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, k, 1n+l), St.Pre.fn{f, Wd(n, es, a)}, 2n, z, l, 1n+l, t, w, p, Nat.add(p, 16n), s, Nat.add(Fi.add.o(z), na), x, g, L.le([l], Nil{}, L.P{L.C{2n}, L.M{32n, L.V{0n}}}, L.m.P(), {==}), i => {==}, i => (+m = Fi.Top(i, 1n+l); +o = Fi.top.ge(i, 1n+l); +t1 = K.trans.succ(l, m, o); Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(Byt.Z(Imp.Ins.put(St.Pre.ins(St.Pre.fn{f, Wd(n, es, a)}, i), U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, m)), Nat.add(Nat.add(Fi.add.o(z), na), Nat.add(Byt.z.Here(i, l, t, w, p), Fi.Gain(z, 1n+l, m)))), +g => L.le([Byt.Z(Imp.Ins.put(St.Pre.ins(St.Pre.fn{f, Wd(n, es, a)}, i), U32.from_nat(l), Pi.Here(t, w, p))), Byt.z.Here(i, l, t, w, p), Fi.Gain(z, l, m), Fi.Gain(z, 1n+l, m), Byt.Dx(l), Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.r(late, z), na], [L.F{L.V{0n}, L.P{L.P{L.C{27n}, L.P{L.M{3n, L.V{5n}}, L.M{2n, L.V{6n}}}}, L.P{L.V{8n}, L.P{L.V{4n}, L.V{1n}}}}}, L.f.P4()], L.P{L.V{0n}, L.V{2n}}, L.P{L.P{L.P{L.C{27n}, L.P{L.M{4n, L.V{5n}}, L.M{2n, L.V{6n}}}}, L.V{8n}}, L.P{L.V{1n}, L.V{3n}}}, (Byt.fn(w, Fi.Cls.r(z), Fi.Cls.o(z), late, l, t, p, f, Wd(n, es, a), i, na, Fi.ctx(z, late, l, m, t, w, p, g, t1, cs), En.real(Wd(n, es, a), na, l, z, m, t, w, g, t1, ha)), (Fi.pay(z, l, m, t, w, g, t1), {==})))))))
