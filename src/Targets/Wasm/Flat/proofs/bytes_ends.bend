# flat: the bounds of the instructions that end a code
# ====================================================

import Base
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Flat/proofs/bytes.bend as By
import ./bytes_env.bend as En
import ./bytes_piece.bend as Pi
import ./bytes_ins.bend as In
import ./bytes_fits.bend as Fi
import ./bytes_step.bend as St
import ../../../../Shared/proofs/nums.bend as Nu

# no local more
def max.same(l: Nat) -> {Nat.max(l, Nat.max(l, 0n)) == Nat.max(l, 0n) : Nat}:
  match l:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, x => 1n+x, Nat.max(p, p), p, Mx.max.less(p, p, K.le.refl(p)))

def max.thrice(+l: Nat) -> {Nat.max(l, Nat.max(l, Nat.max(l, 0n))) == Nat.max(l, 0n) : Nat}:
  %Equal.sym(Nat, Nat.max(l, Nat.max(l, 0n)), Nat.max(l, 0n), max.same(l)) : {Nat.max(l, _) == Nat.max(l, 0n) : Nat}
  max.same(l)

# Calls of functions
# ------------------

# select calls a function that it knows without a test
def app.any(-P: Nt.Ins -> Data, f: Nt.Exp, -d: Bool, -x: Nt.Exp, -k: Nt.Exp, a: P(Nt.Ins.if{Nt.Test.fun{}, f, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(f), Sl.Call.words(d, f, x, k)}, Sl.Ins.stuck()}), b: @+g: Nt.Fn -> @e: {f == Nt.Exp.imm{Nt.Wd.fun{g}} : Nt.Exp} -> P(Nt.Ins.goto{Nt.Exp.imm{Nt.Wd.fun{g}}, Sl.Call.words(d, Nt.Exp.imm{Nt.Wd.fun{g}}, x, k)})) -> P(Sl.Ins.app(d, f, x, k)):
  match f:
    case Nt.Exp.imm{Nt.Wd.fun{+g}}:
      b(g, {==})
    case Nt.Exp.loc{_}:
      a
    case Nt.Exp.reg{_}:
      a
    case Nt.Exp.load{_, _}:
      a
    case Nt.Exp.field{_, _, _}:
      a
    case Nt.Exp.byte{_, _}:
      a
    case Nt.Exp.op{_, _, _}:
      a
    case Nt.Exp.if{_, _, _, _, _}:
      a
    case Nt.Exp.imm{Nt.Wd.ptr{_, _, _, _}}:
      a
    case Nt.Exp.imm{Nt.Wd.ctor{_}}:
      a
    case Nt.Exp.imm{Nt.Wd.odd{_}}:
      a
    case Nt.Exp.imm{Nt.Wd.lab{_}}:
      a
    case Nt.Exp.imm{Nt.Wd.rfl{}}:
      a
    case Nt.Exp.imm{Nt.Wd.opq{}}:
      a
    case Nt.Exp.imm{Nt.Wd.nil{}}:
      a
    case Nt.Exp.imm{Nt.Wd.nat{_}}:
      a
    case Nt.Exp.imm{Nt.Wd.word{_, _}}:
      a
    case Nt.Exp.imm{Nt.Wd.u32{_}}:
      a
    case Nt.Exp.imm{Nt.Wd.exp{_}}:
      a
    case Nt.Exp.imm{Nt.Wd.none{}}:
      a
    case Nt.Exp.imm{Nt.Wd.hdr{_, _}}:
      a
    case Nt.Exp.imm{Nt.Wd.fwd{_}}:
      a
    case Nt.Exp.imm{Nt.Wd.adr{_}}:
      a
    case Nt.Exp.imm{Nt.Wd.num{_}}:
      a
    case Nt.Exp.imm{Nt.Wd.slot{_, _}}:
      a
    case Nt.Exp.imm{Nt.Wd.raw{_}}:
      a
    case Nt.Exp.imm{Nt.Wd.flat{_, _}}:
      a
    case Nt.Exp.imm{Nt.Wd.arr{_, _, _, _}}:
      a

def app.put(+f: Nt.Exp, d: Bool, +r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +x: Nt.Exp, +k: Nt.Exp, +a: Nat, +b: Nat, +c: Nat, +cx: In.Ctx(r, o, late, t, w, p), +hf: Pi.Cheap(f, a), +hx: Pi.Cheap(x, c), +hk: Pi.Cheap(k, b)) ->
  {Nat.is_le(In.Z(Em.Ins.put(Sl.Ins.app(d, f, x, k), U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(By.Two(d, Nu.n31(), Nu.n39()), Nat.add(Nat.mul(2n, By.Late(late, r, o)), Nat.add(b, Nat.add(Nat.mul(5n, a), c))))) == True{} : Bool}:
  match d:
    case False{}:
      app.any(i => {Nat.is_le(In.Z(Em.Ins.put(i, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(Nu.n31(), Nat.add(Nat.mul(2n, By.Late(late, r, o)), Nat.add(b, Nat.add(Nat.mul(5n, a), c))))) == True{} : Bool}, f, False{}, x, k, In.app.live(r, o, late, l, t, w, p, f, x, k, a, b, c, cx, hf, hx, hk),
        g => q => In.fun.live(r, o, late, l, t, w, p, g, x, k, a, b, c, cx, (%q : Pi.Cheap(_, a); hf : Pi.Cheap(Nt.Exp.imm{Nt.Wd.fun{g}}, a)), hx, hk))
    case True{}:
      app.any(i => {Nat.is_le(In.Z(Em.Ins.put(i, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(Nu.n39(), Nat.add(Nat.mul(2n, By.Late(late, r, o)), Nat.add(b, Nat.add(Nat.mul(5n, a), c))))) == True{} : Bool}, f, True{}, x, k, In.app.dead(r, o, late, l, t, w, p, f, x, k, a, b, c, cx, hf, hx, hk),
        g => q => In.fun.dead(r, o, late, l, t, w, p, g, x, k, a, b, c, cx, (%q : Pi.Cheap(_, a); hf : Pi.Cheap(Nt.Exp.imm{Nt.Wd.fun{g}}, a)), hx, hk))

def app.top(f: Nt.Exp, -d: Bool, -x: Nt.Exp, -k: Nt.Exp, +l: Nat) -> {Fi.Top(Sl.Ins.app(d, f, x, k), l) == Nat.max(l, 0n) : Nat}:
  match f:
    case Nt.Exp.imm{Nt.Wd.fun{_}}:
      {==}
    case Nt.Exp.loc{_}:
      max.same(l)
    case Nt.Exp.reg{_}:
      max.same(l)
    case Nt.Exp.load{_, _}:
      max.same(l)
    case Nt.Exp.field{_, _, _}:
      max.same(l)
    case Nt.Exp.byte{_, _}:
      max.same(l)
    case Nt.Exp.op{_, _, _}:
      max.same(l)
    case Nt.Exp.if{_, _, _, _, _}:
      max.same(l)
    case Nt.Exp.imm{Nt.Wd.ptr{_, _, _, _}}:
      max.same(l)
    case Nt.Exp.imm{Nt.Wd.ctor{_}}:
      max.same(l)
    case Nt.Exp.imm{Nt.Wd.odd{_}}:
      max.same(l)
    case Nt.Exp.imm{Nt.Wd.lab{_}}:
      max.same(l)
    case Nt.Exp.imm{Nt.Wd.rfl{}}:
      max.same(l)
    case Nt.Exp.imm{Nt.Wd.opq{}}:
      max.same(l)
    case Nt.Exp.imm{Nt.Wd.nil{}}:
      max.same(l)
    case Nt.Exp.imm{Nt.Wd.nat{_}}:
      max.same(l)
    case Nt.Exp.imm{Nt.Wd.word{_, _}}:
      max.same(l)
    case Nt.Exp.imm{Nt.Wd.u32{_}}:
      max.same(l)
    case Nt.Exp.imm{Nt.Wd.exp{_}}:
      max.same(l)
    case Nt.Exp.imm{Nt.Wd.none{}}:
      max.same(l)
    case Nt.Exp.imm{Nt.Wd.hdr{_, _}}:
      max.same(l)
    case Nt.Exp.imm{Nt.Wd.fwd{_}}:
      max.same(l)
    case Nt.Exp.imm{Nt.Wd.adr{_}}:
      max.same(l)
    case Nt.Exp.imm{Nt.Wd.num{_}}:
      max.same(l)
    case Nt.Exp.imm{Nt.Wd.slot{_, _}}:
      max.same(l)
    case Nt.Exp.imm{Nt.Wd.raw{_}}:
      max.same(l)
    case Nt.Exp.imm{Nt.Wd.flat{_, _}}:
      max.same(l)
    case Nt.Exp.imm{Nt.Wd.arr{_, _, _, _}}:
      max.same(l)

# In Select
# ---------

# the word e for the frame k
def give(+z: Fi.Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nat, +e: Nt.Exp, +k: Nt.Exp, +a: Nat, +b: Nat, +cs: Fi.Cells(late, l, p), +he: En.Near(e, a, l, Fi.Cls.r(z)), +hk: En.Near(k, b, l, Fi.Cls.r(z))) ->
  Fi.Gen.fits(Sl.Gen{Sl.Ins.give(e, k), 0n}, z, l, t, w, p, s, Nat.add(Nat.add(8n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(Nat.mul(2n, b), a))), s)):
  Fi.end.fits(Sl.Ins.give(e, k), z, l, t, w, p, s, Nat.add(8n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(Nat.mul(2n, b), a))), {==}, g => In.give(Fi.Cls.r(z), Fi.Cls.o(z), late, l, t, w, p, e, k, a, b, Fi.ctx(z, late, l, l, t, w, p, g, K.le.refl(l), cs), En.real(e, a, l, z, l, t, w, g, K.le.refl(l), he), En.real(k, b, l, z, l, t, w, g, K.le.refl(l), hk)))

# run the word e
def eval(+z: Fi.Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nat, +e: Nt.Exp, +k: Nt.Exp, +a: Nat, +b: Nat, +cs: Fi.Cells(late, l, p), +he: En.Near(e, a, l, Fi.Cls.r(z)), +hk: En.Near(k, b, l, Fi.Cls.r(z))) ->
  Fi.Gen.fits(Sl.Gen{Sl.Ins.eval(e, k), 0n}, z, l, t, w, p, s, Nat.add(Nat.add(Nu.n50(), Nat.add(Nat.mul(3n, By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(Nat.mul(4n, b), Nat.mul(8n, a)))), s)):
  Fi.end.fits(Sl.Ins.eval(e, k), z, l, t, w, p, s, Nat.add(Nu.n50(), Nat.add(Nat.mul(3n, By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(Nat.mul(4n, b), Nat.mul(8n, a)))), max.thrice(l), g => In.eval(Fi.Cls.r(z), Fi.Cls.o(z), late, l, t, w, p, e, k, a, b, Fi.ctx(z, late, l, l, t, w, p, g, K.le.refl(l), cs), En.real(e, a, l, z, l, t, w, g, K.le.refl(l), he), En.real(k, b, l, z, l, t, w, g, K.le.refl(l), hk)))

# call the function f, whose argument is dead (d) or not
def app(+z: Fi.Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nat, +d: Bool, +f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp, +a: Nat, +b: Nat, +c: Nat, +cs: Fi.Cells(late, l, p), +hf: En.Near(f, a, l, Fi.Cls.r(z)), +hx: En.Near(x, c, l, Fi.Cls.r(z)), +hk: En.Near(k, b, l, Fi.Cls.r(z))) ->
  Fi.Gen.fits(Sl.Gen{Sl.Ins.app(d, f, x, k), 0n}, z, l, t, w, p, s, Nat.add(Nat.add(By.Two(d, Nu.n31(), Nu.n39()), Nat.add(Nat.mul(2n, By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(b, Nat.add(Nat.mul(5n, a), c)))), s)):
  Fi.end.fits(Sl.Ins.app(d, f, x, k), z, l, t, w, p, s, Nat.add(By.Two(d, Nu.n31(), Nu.n39()), Nat.add(Nat.mul(2n, By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(b, Nat.add(Nat.mul(5n, a), c)))), app.top(f, d, x, k, l), g => app.put(f, d, Fi.Cls.r(z), Fi.Cls.o(z), late, l, t, w, p, x, k, a, b, c, Fi.ctx(z, late, l, l, t, w, p, g, K.le.refl(l), cs), En.real(f, a, l, z, l, t, w, g, K.le.refl(l), hf), En.real(x, c, l, z, l, t, w, g, K.le.refl(l), hx), En.real(k, b, l, z, l, t, w, g, K.le.refl(l), hk)))

# call f with a list of arguments
def apply(+z: Fi.Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nat, +q: Bool, +f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp, +a: Nat, +b: Nat, +c: Nat, +cs: Fi.Cells(late, l, p), +hf: En.Near(f, a, l, Fi.Cls.r(z)), +hx: En.Near(x, c, l, Fi.Cls.r(z)), +hk: En.Near(k, b, l, Fi.Cls.r(z))) ->
  Fi.Gen.fits(Sl.Gen{Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.apply(q)}, [f, x, k]}, 0n}, z, l, t, w, p, s, Nat.add(Nat.add(2n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(b, Nat.add(a, c)))), s)):
  Fi.end.fits(Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.apply(q)}, [f, x, k]}, z, l, t, w, p, s, Nat.add(2n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(b, Nat.add(a, c)))), {==}, g => In.apply(Fi.Cls.r(z), Fi.Cls.o(z), late, l, t, w, p, q, f, x, k, a, b, c, Fi.ctx(z, late, l, l, t, w, p, g, K.le.refl(l), cs), En.real(f, a, l, z, l, t, w, g, K.le.refl(l), hf), En.real(x, c, l, z, l, t, w, g, K.le.refl(l), hx), En.real(k, b, l, z, l, t, w, g, K.le.refl(l), hk)))

# go on with a function of a def that has no arguments, or one
def jump0(+z: Fi.Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nat, +j: Nt.Side, +q: List<&2, Word(8n)>, +u: Nat, +k: Nt.Exp, +b: Nat, +cs: Fi.Cells(late, l, p), +hk: En.Near(k, b, l, Fi.Cls.r(z))) ->
  Fi.Gen.fits(Sl.Gen{Nt.Ins.jump{Nt.Fn.def{j, q, u}, [k]}, 0n}, z, l, t, w, p, s, Nat.add(Nat.add(5n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), b)), s)):
  Fi.end.fits(Nt.Ins.jump{Nt.Fn.def{j, q, u}, [k]}, z, l, t, w, p, s, Nat.add(5n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), b)), {==}, g => In.jump0(Fi.Cls.r(z), Fi.Cls.o(z), late, l, t, w, p, j, q, u, k, b, Fi.ctx(z, late, l, l, t, w, p, g, K.le.refl(l), cs), En.real(k, b, l, z, l, t, w, g, K.le.refl(l), hk)))

def jump1(+z: Fi.Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nat, +j: Nt.Side, +q: List<&2, Word(8n)>, +u: Nat, +e: Nt.Exp, +k: Nt.Exp, +a: Nat, +b: Nat, +cs: Fi.Cells(late, l, p), +he: En.Near(e, a, l, Fi.Cls.r(z)), +hk: En.Near(k, b, l, Fi.Cls.r(z))) ->
  Fi.Gen.fits(Sl.Gen{Nt.Ins.jump{Nt.Fn.def{j, q, u}, [e, k]}, 0n}, z, l, t, w, p, s, Nat.add(Nat.add(5n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(a, b))), s)):
  Fi.end.fits(Nt.Ins.jump{Nt.Fn.def{j, q, u}, [e, k]}, z, l, t, w, p, s, Nat.add(5n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(a, b))), {==}, g => In.jump1(Fi.Cls.r(z), Fi.Cls.o(z), late, l, t, w, p, j, q, u, e, k, a, b, Fi.ctx(z, late, l, l, t, w, p, g, K.le.refl(l), cs), En.real(e, a, l, z, l, t, w, g, K.le.refl(l), he), En.real(k, b, l, z, l, t, w, g, K.le.refl(l), hk)))

# the word e for the frame k, unless e is none
def found(+z: Fi.Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nat, +e: Nt.Exp, +k: Nt.Exp, +a: Nat, +b: Nat, +cs: Fi.Cells(late, l, p), +he: En.Near(e, a, l, Fi.Cls.r(z)), +hk: En.Near(k, b, l, Fi.Cls.r(z))) ->
  Fi.Gen.fits(Sl.Gen{Nt.Ins.if{Nt.Test.none{}, e, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(e, k)}, 0n}, z, l, t, w, p, s, Nat.add(Nat.add(Nu.n17(), Nat.add(Nat.mul(2n, By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(Nat.mul(2n, a), Nat.mul(2n, b)))), s)):
  Fi.end.fits(Nt.Ins.if{Nt.Test.none{}, e, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(e, k)}, z, l, t, w, p, s, Nat.add(Nu.n17(), Nat.add(Nat.mul(2n, By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(Nat.mul(2n, a), Nat.mul(2n, b)))), max.same(l), g => In.found(Fi.Cls.r(z), Fi.Cls.o(z), late, l, t, w, p, e, k, a, b, Fi.ctx(z, late, l, l, t, w, p, g, K.le.refl(l), cs), En.real(e, a, l, z, l, t, w, g, K.le.refl(l), he), En.real(k, b, l, z, l, t, w, g, K.le.refl(l), hk)))

# the label that a and b meet at, for the frame k
def least(+z: Fi.Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nat, +a: Nt.Exp, +b: Nt.Exp, +k: Nt.Exp, +na: Nat, +nb: Nat, +nk: Nat, +cs: Fi.Cells(late, l, p), +ha: En.Near(a, na, l, Fi.Cls.r(z)), +hb: En.Near(b, nb, l, Fi.Cls.r(z)), +hk: En.Near(k, nk, l, Fi.Cls.r(z))) ->
  Fi.Gen.fits(Sl.Gen{Nt.Ins.call{Sl.Rt.min(), [a, b], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{l}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{l}, k)}}, 0n}, z, l, t, w, p, s, Nat.add(Nat.add(Nat.add(Nu.n25(), Nat.mul(4n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(Nat.mul(2n, nk), Nat.add(na, nb)))), s)):
  Fi.gen.up(Sl.Gen{Nt.Ins.call{Sl.Rt.min(), [a, b], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{l}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{l}, k)}}, 0n}, z, l, t, w, p, s, Nat.add(Nat.add(Nat.add(6n, Nat.mul(2n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(na, nb))), Nat.add(Nat.add(Nu.n17(), Nat.add(Nat.mul(2n, By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(Nat.mul(2n, 1n+Fi.Cls.r(z)), Nat.mul(2n, nk)))), s)), Nat.add(Nat.add(Nat.add(Nu.n25(), Nat.mul(4n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(Nat.mul(2n, nk), Nat.add(na, nb)))), s),
    St.pre.fits(Sl.Gen{Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{l}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{l}, k)}, 0n}, St.Pre.least{a, b}, 0n, z, l, 1n+l, t, w, p, 0n, s, Nat.add(Nat.add(6n, Nat.mul(2n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(na, nb))), Nat.add(Nat.add(Nu.n17(), Nat.add(Nat.mul(2n, By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z))), Nat.add(Nat.mul(2n, 1n+Fi.Cls.r(z)), Nat.mul(2n, nk)))), s),
      found(z, False{}, 1n+l, t, w, 0n, s, Nt.Exp.loc{l}, k, 1n+Fi.Cls.r(z), nk, ({==}, K.le.of_zero(Nat.mul(Nu.n24(), 1n+l))), En.near.loc(l, Fi.Cls.r(z)), En.near.up(k, nk, l, 1n+l, Fi.Cls.r(z), K.le.succ(l, l, K.le.refl(l)), hk)),
      Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.mul{Nu.n32(), Li.Ex.v{0n}}}, Li.Ex.mul{Nu.n32(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==}), i => {==}, i => St.step.least(z, late, l, t, w, p, a, b, na, nb, cs, ha, hb, i)),
    Li.lin([Fi.Cls.r(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na, nb, nk, s, By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z))], [Li.Hy{2n, Li.Ex.v{6n}, Li.Ex.k{0n}}], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n17()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.mul{2n, Li.Ex.v{4n}}}}}, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n25()}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, Li.Ex.v{5n}}, {==}, ({==}, {==})))
