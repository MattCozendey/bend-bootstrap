# flat: the bounds of the instructions that end a code
# ====================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../Native/impl.bend as Nt
import ../../../Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/lin.bend as L
import ../../../Flat/proofs/bytes.bend as By
import ./bytes_env.bend as En
import ./bytes_piece.bend as Pi
import ./bytes_ins.bend as In
import ./bytes_fits.bend as Fi
import ./bytes_step.bend as St
import ../../../../Shared/proofs/arith.bend as A
import ./terms.bend as Te

# no local more
def max.same(l: Nat) -> {Nat.max(l, Nat.max(l, 0n)) == Nat.max(l, 0n) : Nat}:
  match l:
    case 0n:
      {==}
    case 1n+(+p):
      %A.max.is(p, p, K.le.refl(p)) : {1n+Nat.max(p, p) == 1n+_ : Nat}
      {==}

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
  K.Yes(Nat.is_le(In.Z(Em.Ins.put(Sl.Ins.app(d, f, x, k), U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(By.Two(d, 31n, 39n), Nat.add(Nat.mul(2n, By.Late(late, r, o)), Nat.add(b, Nat.add(Nat.mul(5n, a), c)))))):
  match d:
    case False{}:
      app.any(i => K.Yes(Nat.is_le(In.Z(Em.Ins.put(i, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(31n, Nat.add(Nat.mul(2n, By.Late(late, r, o)), Nat.add(b, Nat.add(Nat.mul(5n, a), c)))))), f, d, x, k, In.app.live(r, o, late, l, t, w, p, f, x, k, a, b, c, cx, hf, hx, hk),
        g => q => In.fun.live(r, o, late, l, t, w, p, g, x, k, a, b, c, cx, (%q : Pi.Cheap(_, a); hf : Pi.Cheap(Nt.Exp.imm{Nt.Wd.fun{g}}, a)), hx, hk))
    case True{}:
      app.any(i => {Nat.is_le(In.Z(Em.Ins.put(i, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(39n, Nat.add(Nat.mul(2n, By.Late(late, r, o)), Nat.add(b, Nat.add(Nat.mul(5n, a), c))))) == d : Bool}, f, d, x, k, In.app.dead(r, o, late, l, t, w, p, f, x, k, a, b, c, cx, hf, hx, hk),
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
  Fi.Gen.fits(Sl.Gen{Sl.Ins.give(e, k), 0n}, z, l, t, w, p, s, Nat.add(Nat.add(8n, Nat.add(Fi.Late.r(late, z), Nat.add(Nat.mul(2n, b), a))), s)):
  Fi.end.fits(Sl.Ins.give(e, k), z, l, t, w, p, s, Nat.add(8n, Nat.add(Fi.Late.r(late, z), Nat.add(Nat.mul(2n, b), a))), {==}, g => In.node([Pi.Pc.save{}, Pi.Pc.exp{e, 3n}, Pi.Pc.exp{k, 4n}, Pi.Pc.exp{k, 4n}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(0n), 1n}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.goto{Em.Type.words(2n)}], Fi.Cls.r(z), Fi.Cls.o(z), late, t, w, p, [a, b], Fi.ctx(z, late, l, l, t, w, p, g, K.le.refl(l), cs), L.P{L.C{8n}, L.P{L.V{0n}, L.P{L.M{2n, L.V{4n}}, L.V{3n}}}}, (En.real(e, a, l, z, l, t, w, g, K.le.refl(l), he), (En.real(k, b, l, z, l, t, w, g, K.le.refl(l), hk), (En.real(k, b, l, z, l, t, w, g, K.le.refl(l), hk), ({==}, Unit{})))), {==}))
