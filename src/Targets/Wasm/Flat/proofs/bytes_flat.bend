# flat: the bounds of the codes that Flat makes from one code
# ===========================================================
#
# One lemma for each instruction of Flow that has one code after it: the code with the
# instruction in front costs the price of the instruction more. For split and pair: bytes_ways.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../../../Compiler/Flat/proofs/bytes.bend as By
import ./bytes_env.bend as En
import ./bytes_piece.bend as Pi
import ./bytes_fits.bend as Fi
import ./bytes_step.bend as St
import ../../../../Shared/proofs/nums.bend as Nu

# the word that Select has for the atom a, in the environment of the n words es
def Wd(n: Nat, es: List<&2, Nt.Exp>, a: Fl.Atom) -> Nt.Exp:
  Sl.Atom.exp(Sl.Env{n, es}, a)

# what new cells take at most before a call
def late.le(late: Bool, +r: Nat, +o: Nat) -> {Nat.is_le(By.Late(late, r, o), 5n+Nat.add(r, o)) == True{} : Bool}:
  match late:
    case False{}:
      {==}
    case True{}:
      K.le.refl(5n+Nat.add(r, o))

# a new list
def con(rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +a: Fl.Atom, +b: Fl.Atom, +na: Nat, +nb: Nat, +x: Nat, +cs: Fi.Cells(late, l, p), +ha: En.Near(Wd(n, es, a), na, l, Fi.Cls.r(z)), +hb: En.Near(Wd(n, es, b), nb, l, Fi.Cls.r(z)),
  +h: Fi.Fits(rr, z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, 0n, x)) -> Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.op{Fl.Op.con{a, b}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(6n, Nat.mul(2n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(na, nb))), x)):
  St.with.fits(rr, d => Fl.Code.op{Fl.Op.con{a, b}, d}, z, late, n, es, k, l, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, p, 0n, Nat.add(Nat.add(6n, Nat.mul(2n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(na, nb))), x, h, cs, Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na, nb], Nil{}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, {==}, {==}),
    d => s => g => St.pre.fits(Sl.Code.gen(d, Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, k, 1n+l), St.Pre.cons{Wd(n, es, a), Wd(n, es, b)}, 2n, z, l, 1n+l, t, w, p, 0n, s, Nat.add(Nat.add(6n, Nat.mul(2n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(na, nb))), x, g, Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.mul{Nu.n32(), Li.Ex.v{0n}}}, Li.Ex.mul{Nu.n32(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==}), i => {==}, i => St.step.cons(z, late, l, t, w, p, Wd(n, es, a), Wd(n, es, b), na, nb, cs, ha, hb, i)))

# a pair
def tup(rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +q: Bk.Quan, +a: Fl.Atom, +b: Fl.Atom, +na: Nat, +nb: Nat, +x: Nat, +cs: Fi.Cells(late, l, p), +ha: En.Near(Wd(n, es, a), na, l, Fi.Cls.r(z)), +hb: En.Near(Wd(n, es, b), nb, l, Fi.Cls.r(z)),
  +h: Fi.Fits(rr, z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, Nat.add(p, Nu.n16()), x)) -> Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.op{Fl.Op.tup{q, a, b}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nu.n37(), Nat.add(Nat.mul(6n, Fi.Cls.r(z)), Nat.mul(4n, Fi.Cls.o(z)))), Nat.add(na, nb)), x)):
  St.with.fits(rr, d => Fl.Code.op{Fl.Op.tup{q, a, b}, d}, z, late, n, es, k, l, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, p, Nat.add(p, Nu.n16()), Nat.add(Nat.add(Nu.n37(), Nat.add(Nat.mul(6n, Fi.Cls.r(z)), Nat.mul(4n, Fi.Cls.o(z)))), Nat.add(na, nb)), x, h, cs, Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na, nb], [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n37()}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, {==}, (late.le(late, Fi.Cls.r(z), Fi.Cls.o(z)), {==})),
    d => s => g => St.pre.fits(Sl.Code.gen(d, Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, k, 1n+l), St.Pre.tup{q, Wd(n, es, a), Wd(n, es, b)}, 2n, z, l, 1n+l, t, w, p, Nat.add(p, Nu.n16()), s, Nat.add(Nat.add(Nu.n37(), Nat.add(Nat.mul(6n, Fi.Cls.r(z)), Nat.mul(4n, Fi.Cls.o(z)))), Nat.add(na, nb)), x, g, Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.mul{Nu.n32(), Li.Ex.v{0n}}}, Li.Ex.mul{Nu.n32(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==}), i => {==}, i => St.step.tup(z, late, l, t, w, p, q, Wd(n, es, a), Wd(n, es, b), na, nb, cs, ha, hb, i)))

# a function with a value
def fn(rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +f: Nt.Fn, +a: Fl.Atom, +na: Nat, +x: Nat, +cs: Fi.Cells(late, l, p), +ha: En.Near(Wd(n, es, a), na, l, Fi.Cls.r(z)),
  +h: Fi.Fits(rr, z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, Nat.add(p, Nu.n16()), x)) -> Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.op{Fl.Op.fun{f, [a]}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), na), x)):
  St.with.fits(rr, d => Fl.Code.op{Fl.Op.fun{f, [a]}, d}, z, late, n, es, k, l, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, p, Nat.add(p, Nu.n16()), Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), na), x, h, cs, Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na], [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.v{3n}}, {==}, (late.le(late, Fi.Cls.r(z), Fi.Cls.o(z)), {==})),
    d => s => g => St.pre.fits(Sl.Code.gen(d, Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, k, 1n+l), St.Pre.fn{f, Wd(n, es, a)}, 2n, z, l, 1n+l, t, w, p, Nat.add(p, Nu.n16()), s, Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), na), x, g, Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.mul{Nu.n32(), Li.Ex.v{0n}}}, Li.Ex.mul{Nu.n32(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==}), i => {==}, i => St.step.fn(z, late, l, t, w, p, f, Wd(n, es, a), na, cs, ha, i)))

# a thunk with a value
def thunk(rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +f: Nt.Fn, +a: Fl.Atom, +na: Nat, +x: Nat, +cs: Fi.Cells(late, l, p), +ha: En.Near(Wd(n, es, a), na, l, Fi.Cls.r(z)),
  +h: Fi.Fits(rr, z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, Nat.add(p, Nu.n16()), x)) -> Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.op{Fl.Op.exp{f, [a]}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), na), x)):
  St.with.fits(rr, d => Fl.Code.op{Fl.Op.exp{f, [a]}, d}, z, late, n, es, k, l, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, p, Nat.add(p, Nu.n16()), Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), na), x, h, cs, Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na], [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.v{3n}}, {==}, (late.le(late, Fi.Cls.r(z), Fi.Cls.o(z)), {==})),
    d => s => g => St.pre.fits(Sl.Code.gen(d, Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, k, 1n+l), St.Pre.thunk{f, Wd(n, es, a)}, 2n, z, l, 1n+l, t, w, p, Nat.add(p, Nu.n16()), s, Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), na), x, g, Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.mul{Nu.n32(), Li.Ex.v{0n}}}, Li.Ex.mul{Nu.n32(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==}), i => {==}, i => St.step.thunk(z, late, l, t, w, p, f, Wd(n, es, a), na, cs, ha, i)))

# a frame with no value, and with one
def push0(rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +f: Nt.Fn, +nk: Nat, +x: Nat, +cs: Fi.Cells(late, l, p), +hk: En.Near(k, nk, l, Fi.Cls.r(z)),
  +h: Fi.Fits(rr, z, n, es, Nt.Exp.loc{l}, 1n+l, t, w, Nat.add(p, Nu.n16()), x)) -> Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.push{f, Nil{}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), nk), x)):
  St.with.fits(rr, d => Fl.Code.push{f, Nil{}, d}, z, late, n, es, k, l, n, es, Nt.Exp.loc{l}, 1n+l, t, w, p, Nat.add(p, Nu.n16()), Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), nk), x, h, cs, Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), nk], [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.v{3n}}, {==}, (late.le(late, Fi.Cls.r(z), Fi.Cls.o(z)), {==})),
    d => s => g => St.pre.fits(Sl.Code.gen(d, Sl.Env{n, es}, Nt.Exp.loc{l}, 1n+l), St.Pre.push{2n, f, k, Nil{}}, 2n, z, l, 1n+l, t, w, p, Nat.add(p, Nu.n16()), s, Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), nk), x, g, Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.mul{Nu.n32(), Li.Ex.v{0n}}}, Li.Ex.mul{Nu.n32(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==}), i => {==}, i => St.step.push0(z, late, l, t, w, p, f, k, nk, cs, hk, i)))

def push1(rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +f: Nt.Fn, +a: Fl.Atom, +nk: Nat, +na: Nat, +x: Nat, +cs: Fi.Cells(late, l, p), +hk: En.Near(k, nk, l, Fi.Cls.r(z)), +ha: En.Near(Wd(n, es, a), na, l, Fi.Cls.r(z)),
  +h: Fi.Fits(rr, z, n, es, Nt.Exp.loc{l}, 1n+l, t, w, Nat.add(p, Nu.n24()), x)) -> Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.push{f, [a], d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nu.n31(), Nat.add(Nat.mul(5n, Fi.Cls.r(z)), Nat.mul(3n, Fi.Cls.o(z)))), Nat.add(nk, na)), x)):
  St.with.fits(rr, d => Fl.Code.push{f, [a], d}, z, late, n, es, k, l, n, es, Nt.Exp.loc{l}, 1n+l, t, w, p, Nat.add(p, Nu.n24()), Nat.add(Nat.add(Nu.n31(), Nat.add(Nat.mul(5n, Fi.Cls.r(z)), Nat.mul(3n, Fi.Cls.o(z)))), Nat.add(nk, na)), x, h, cs, Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), nk, na], [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n31()}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{0n}}, Li.Ex.mul{3n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, {==}, (late.le(late, Fi.Cls.r(z), Fi.Cls.o(z)), {==})),
    d => s => g => St.pre.fits(Sl.Code.gen(d, Sl.Env{n, es}, Nt.Exp.loc{l}, 1n+l), St.Pre.push{3n, f, k, [Wd(n, es, a)]}, 3n, z, l, 1n+l, t, w, p, Nat.add(p, Nu.n24()), s, Nat.add(Nat.add(Nu.n31(), Nat.add(Nat.mul(5n, Fi.Cls.r(z)), Nat.mul(3n, Fi.Cls.o(z)))), Nat.add(nk, na)), x, g, Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.mul{Nu.n32(), Li.Ex.v{0n}}}, Li.Ex.mul{Nu.n32(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==}), i => {==}, i => St.step.push1(z, late, l, t, w, p, f, k, Wd(n, es, a), nk, na, cs, hk, ha, i)))

# the head and the tail of a list
def open(rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +a: Fl.Atom, +na: Nat, +x: Nat, +cs: Fi.Cells(late, l, p), +ha: En.Near(Wd(n, es, a), na, l, Fi.Cls.r(z)),
  +h: Fi.Fits(rr, z, 2n+n, Con{Nt.Exp.loc{1n+l}, Con{Nt.Exp.loc{l}, es}}, k, 2n+l, t, w, 0n, x)) -> Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.open{a, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(12n, Nat.mul(4n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.mul(2n, na))), x)):
  St.with.fits(rr, d => Fl.Code.open{a, d}, z, late, n, es, k, l, 2n+n, Con{Nt.Exp.loc{1n+l}, Con{Nt.Exp.loc{l}, es}}, k, 2n+l, t, w, p, 0n, Nat.add(Nat.add(12n, Nat.mul(4n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.mul(2n, na))), x, h, cs, Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na], Nil{}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}}, {==}, {==}),
    d => s => g => St.pre.fits(Sl.Code.gen(d, Sl.Env{2n+n, Con{Nt.Exp.loc{1n+l}, Con{Nt.Exp.loc{l}, es}}}, k, 2n+l), St.Pre.open{Wd(n, es, a)}, 0n, z, l, 2n+l, t, w, p, 0n, s, Nat.add(Nat.add(12n, Nat.mul(4n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.mul(2n, na))), x, g, Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.mul{Nu.n32(), Li.Ex.v{0n}}}, Li.Ex.mul{Nu.n32(), Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, {==}, {==}), i => {==}, i => St.step.open(z, late, l, t, w, p, Wd(n, es, a), na, cs, ha, i)))

# its components, and the label of its quantity
def unpair(rr: Fa.Flat, +z: Fi.Cls, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +a: Fl.Atom, +na: Nat, +x: Nat, +cs: Fi.Cells(False{}, l, 0n), +ha: En.Near(Wd(n, es, a), na, l, Fi.Cls.r(z)),
  +h: Fi.Fits(rr, z, 3n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Con{Nt.Exp.loc{1n+l}, es}}}, k, 2n+l, t, w, 0n, x)) -> Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.unpair{a, d}), z, n, es, k, l, t, w, 0n, Nat.add(Nat.add(Nat.add(Nu.n58(), Nat.mul(6n, Fi.Cls.r(z))), Nat.mul(3n, na)), x)):
  St.with.fits(rr, d => Fl.Code.unpair{a, d}, z, False{}, n, es, k, l, 3n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Con{Nt.Exp.loc{1n+l}, es}}}, k, 2n+l, t, w, 0n, 0n, Nat.add(Nat.add(Nu.n58(), Nat.mul(6n, Fi.Cls.r(z))), Nat.mul(3n, na)), x, h, cs, Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z)), na], [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.k{0n}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n58()}, Li.Ex.mul{6n, Li.Ex.v{0n}}}, Li.Ex.mul{3n, Li.Ex.v{3n}}}, {==}, ({==}, {==})),
    d => s => g => St.pre.fits(Sl.Code.gen(d, Sl.Env{3n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Con{Nt.Exp.loc{1n+l}, es}}}}, k, 2n+l), St.Pre.unpair{Wd(n, es, a), l}, Nu.n32(), z, l, 2n+l, t, w, 0n, 0n, s, Nat.add(Nat.add(Nu.n58(), Nat.mul(6n, Fi.Cls.r(z))), Nat.mul(3n, na)), x, g, Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{Nu.n32()}, Li.Ex.mul{Nu.n32(), Li.Ex.v{0n}}}, Li.Ex.mul{Nu.n32(), Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, {==}, {==}), i => {==}, i => St.step.unpair(z, l, t, w, Wd(n, es, a), na, cs, ha, i)))

# a test
def data(rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +a: Fl.Atom, +na: Nat, +x: Nat, +cs: Fi.Cells(late, l, p), +ha: En.Near(Wd(n, es, a), na, l, Fi.Cls.r(z)),
  +h: Fi.Fits(rr, z, n, es, k, l, t, w, p, x)) -> Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.data{a, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(13n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na)), x)):
  St.with.fits(rr, d => Fl.Code.data{a, d}, z, late, n, es, k, l, n, es, k, l, t, w, p, p, Nat.add(13n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na)), x, h, cs, Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na], Nil{}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, {==}, {==}),
    d => s => g => St.pre.fits(Sl.Code.gen(d, Sl.Env{n, es}, k, l), St.Pre.data{Wd(n, es, a)}, 0n, z, l, l, t, w, p, p, s, Nat.add(13n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na)), x, g, Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.mul{Nu.n32(), Li.Ex.v{0n}}}, Li.Ex.mul{Nu.n32(), Li.Ex.v{0n}}, {==}, {==}), i => Fi.top.first(Nt.Test.data{}, Wd(n, es, a), Sl.Exp.any(), i, l), i => St.step.data(z, late, l, t, w, p, Wd(n, es, a), na, cs, ha, i)))

def rfl(rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +a: Fl.Atom, +na: Nat, +x: Nat, +cs: Fi.Cells(late, l, p), +ha: En.Near(Wd(n, es, a), na, l, Fi.Cls.r(z)),
  +h: Fi.Fits(rr, z, n, es, k, l, t, w, p, x)) -> Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.rfl{a, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(14n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na)), x)):
  St.with.fits(rr, d => Fl.Code.rfl{a, d}, z, late, n, es, k, l, n, es, k, l, t, w, p, p, Nat.add(14n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na)), x, h, cs, Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na], Nil{}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, {==}, {==}),
    d => s => g => St.pre.fits(Sl.Code.gen(d, Sl.Env{n, es}, k, l), St.Pre.rfl{Wd(n, es, a)}, 0n, z, l, l, t, w, p, p, s, Nat.add(14n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na)), x, g, Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.mul{Nu.n32(), Li.Ex.v{0n}}}, Li.Ex.mul{Nu.n32(), Li.Ex.v{0n}}, {==}, {==}), i => Fi.top.first(Nt.Test.rfl{}, Wd(n, es, a), Sl.Exp.any(), i, l), i => St.step.rfl(z, late, l, t, w, p, Wd(n, es, a), na, cs, ha, i)))
