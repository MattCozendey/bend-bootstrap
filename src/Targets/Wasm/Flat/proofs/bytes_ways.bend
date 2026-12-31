# flat: the bound of each naive instruction
# =========================================
#
# Flat decides a test of a constant, takes a list of the block apart for free, and gives no code
# where a constant is no pair. One lemma for each instruction: its code fits its price, when the
# codes after it do.

import Base
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../../../Compiler/Flat/proofs/kit.bend as Fk
import ../../../../Compiler/Flat/proofs/bytes.bend as By
import ../../../../Compiler/Flat/proofs/bytes_walk.bend as Bw
import ./bytes_env.bend as En
import ./bytes_piece.bend as Pi
import ./bytes_fits.bend as Fi
import ./bytes_step.bend as St
import ./bytes_flat.bend as Ft
import ./bytes_two.bend as Tw
import ./bytes_case.bend as Ca
import ../../../../Shared/proofs/nums.bend as Nu

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Lt(a: Nat, b: Nat) -> Data:
  {Nat.is_lt(a, b) == True{} : Bool}

# a test of a list. kk: what the count knows of it, s: what Flat does. rh and rm: the two codes
def more.imm(+v0: Fl.Val, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +cs: Fi.Cells(late, l, p), +hi: {Nat.is_le(En.Imm(v0), 8n) == True{} : Bool}, +rh: Fa.Flat, +rm: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, +x: Nat, +y: Nat, hh: Fi.Fits(rh, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs))), hm: Fi.Fits(rm, z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs))), go: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(next(bs2, u2), z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs2)))) ->
  Fi.Fits(Fa.Flat.more(Fa.Sym.atom{Fl.Atom.imm{v0}}, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.more{Fa.Sym.at(Fa.Sym.atom{Fl.Atom.imm{v0}}), ch, cm})), z, n, es, k, l, t, w, p, Nat.add(Nat.add(13n, Nat.add(8n, Nat.add(x, y))), Fi.Load(bs))):
  +c = Nat.add(Nat.add(13n, Nat.add(8n, Nat.add(x, y))), Fi.Load(bs))
  Fk.more.imm(r => Fi.Fits(r, z, n, es, k, l, t, w, p, c), v0, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.more{Fa.Sym.at(Fa.Sym.atom{Fl.Atom.imm{v0}}), ch, cm}),
    Fi.up(rm, z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs)), c, hm, Li.lin([x, y, Fi.Load(bs)], Nil{}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}, {==}, {==})),
    Tw.more.fits(rh, next, z, late, n, es, k, l, t, w, p, Fa.Sym.at(Fa.Sym.atom{Fl.Atom.imm{v0}}), 8n, c, Nat.add(x, Fi.Load(bs)), y, Li.lin([8n, x, y, Fi.Load(bs)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}, {==}, {==}), cs, hi, hh, go))

def more(kk: By.Know, s: Fa.Sym, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +cs: Fi.Cells(late, l, p), hs: En.Know.fits(kk, s, n, es, l, Fi.Cls.r(z)), +rh: Fa.Flat, +rm: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, +x: Nat, +y: Nat, hh: Fi.Fits(rh, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs))), hm: Fi.Fits(rm, z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs))), go: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(next(bs2, u2), z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs2)))) -> Fi.Fits(Fa.Flat.more(s, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.more{Fa.Sym.at(s), ch, cm})), z, n, es, k, l, t, w, p, Nat.add(By.More.cost(kk, Fi.Cls.r(z), x, y), Fi.Load(bs))):
  En.know.elim(k0 => s0 => @nx: (List<&2, Fl.Block> -> Nat -> Fa.Flat) -> @hh0: Fi.Fits(rh, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs))) -> @hm0: Fi.Fits(rm, z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs))) -> @go0: (@+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(nx(bs2, u2), z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs2)))) -> Fi.Fits(Fa.Flat.more(s0, v => rh, v => rm, v => Fa.Flat.or(rh, nx, ch => cm => Fl.Code.more{Fa.Sym.at(s0), ch, cm})), z, n, es, k, l, t, w, p, Nat.add(By.More.cost(k0, Fi.Cls.r(z), x, y), Fi.Load(bs))), kk, s, n, es, l, Fi.Cls.r(z), hs,
    +x0 => +i => _ => ha => nx => hh0 => _ => go0 => Tw.more.fits(rh, nx, z, late, n, es, k, l, t, w, p, Fa.Sym.at(Fa.Sym.atom{Fl.Atom.loc{i}}), x0, Nat.add(Nat.add(13n, Nat.add(x0, Nat.add(x, y))), Fi.Load(bs)), Nat.add(x, Fi.Load(bs)), y, Li.lin([x0, x, y, Fi.Load(bs)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}, {==}, {==}), cs, ha, hh0, go0),
    +a => +b => +i => +y0 => +z0 => _ => _ => _ => _ => _ => hh0 => _ => _ => hh0,
    +v0 => hb => nx => hh0 => hm0 => go0 => more.imm(v0, z, late, n, es, k, l, t, w, p, bs, cs, En.lab.imm(v0, hb), rh, rm, nx, x, y, hh0, hm0, go0),
    +v0 => hn => nx => _ => hm0 => _ => (%Equal.sym(Fl.Val, v0, Fl.Val.nil{}, hn) : Fi.Fits(Fa.Flat.more(Fa.Sym.atom{Fl.Atom.imm{_}}, v => rh, v => rm, v => Fa.Flat.or(rh, nx, ch => cm => Fl.Code.more{Fa.Sym.at(Fa.Sym.atom{Fl.Atom.imm{_}}), ch, cm})), z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs))); hm0),
    +v0 => hi => nx => hh0 => hm0 => go0 => more.imm(v0, z, late, n, es, k, l, t, w, p, bs, cs, hi, rh, rm, nx, x, y, hh0, hm0, go0))(next, hh, hm, go)

# a label that is known decides the test
def mat.lab(v0: Fl.Val, +z: Fi.Cls, -late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +j: List<&2, Word(8n)>, e: {Bw.Val.is_lab(v0) == True{} : Bool}, +rh: Fa.Flat, +rm: Fa.Flat, -next: List<&2, Fl.Block> -> Nat -> Fa.Flat, +x: Nat, +y: Nat, hh: Fi.Fits(rh, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs))), hm: Fi.Fits(rm, z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.mat(Fl.Atom.imm{v0}, j, bs, u, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.mat{Fl.Atom.imm{v0}, j, ch, cm})), z, n, es, k, l, t, w, p, Nat.add(Nat.max(x, y), Fi.Load(bs))):
  +c = Nat.add(Nat.max(x, y), Fi.Load(bs))
  Bw.lab.elim(v1 => Fi.Fits(Fa.Flat.mat(Fl.Atom.imm{v1}, j, bs, u, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.mat{Fl.Atom.imm{v1}, j, ch, cm})), z, n, es, k, l, t, w, p, c), v0, e,
    +q => Fk.if.any(r => Fi.Fits(r, z, n, es, k, l, t, w, p, c), Sd.Name.is_eq(q, j), v => rh, v => rm,
      Fi.up(rh, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs)), c, hh, Li.lin([x, y, Fi.Load(bs), Nat.max(x, y)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}, {==}, (Mx.max.l(x, y), {==}))),
      Fi.up(rm, z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs)), c, hm, Li.lin([x, y, Fi.Load(bs), Nat.max(x, y)], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}, {==}, (Mx.max.r(x, y), {==})))))

def mat.at(+i: Nat, +x0: Nat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +cs: Fi.Cells(late, l, p), +j: List<&2, Word(8n)>, ha: En.Near(Bw.At(n, es, i), x0, l, Fi.Cls.r(z)), +rh: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, +x: Nat, +y: Nat, hh: Fi.Fits(rh, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs))), go: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(next(bs2, u2), z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs2)))) ->
  Fi.Fits(Fa.Flat.or(rh, next, ch => cm => Fl.Code.mat{Fl.Atom.loc{i}, j, ch, cm}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nu.n25(), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(Nat.mul(2n, x0), Nat.add(x, y)))), Fi.Load(bs))):
  Tw.mat.fits(rh, next, z, late, n, es, k, l, t, w, p, Fl.Atom.loc{i}, j, x0, Nat.add(Nat.add(Nu.n25(), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(Nat.mul(2n, x0), Nat.add(x, y)))), Fi.Load(bs)), Nat.add(x, Fi.Load(bs)), y, Li.lin([By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), x0, x, y, Fi.Load(bs)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n25()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n25()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, Li.Ex.v{4n}}, {==}, {==}), cs, ha, hh, go)

def mat.imm(+v0: Fl.Val, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +cs: Fi.Cells(late, l, p), +j: List<&2, Word(8n)>, +rh: Fa.Flat, +rm: Fa.Flat, -next: List<&2, Fl.Block> -> Nat -> Fa.Flat, +x: Nat, +y: Nat, hh: Fi.Fits(rh, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs))), hm: Fi.Fits(rm, z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.mat(Fl.Atom.imm{v0}, j, bs, u, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.mat{Fl.Atom.imm{v0}, j, ch, cm})), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nu.n25(), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(Nat.mul(2n, 8n), Nat.add(x, y)))), Fi.Load(bs))):
  +c = Nat.add(Nat.add(Nu.n25(), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(Nat.mul(2n, 8n), Nat.add(x, y)))), Fi.Load(bs))
  Fk.mat.imm(r => Fi.Fits(r, z, n, es, k, l, t, w, p, c), v0, j, bs, u, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.mat{Fl.Atom.imm{v0}, j, ch, cm}),
    Fi.stuck.fits(z, late, l, t, w, p, Fi.Load(bs), c, cs, Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Fi.Load(bs), x, y], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n25()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{Nu.n16()}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}}, Li.Ex.v{3n}}, {==}, {==})),
    Fi.up(rh, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs)), c, hh, Li.lin([x, y, Fi.Load(bs), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z))], Nil{}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n25()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{Nu.n16()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}}, Li.Ex.v{2n}}, {==}, {==})),
    Fi.up(rm, z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs)), c, hm, Li.lin([x, y, Fi.Load(bs), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z))], Nil{}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n25()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{Nu.n16()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}}, Li.Ex.v{2n}}, {==}, {==})))

# a test of a label
def mat(kk: By.Know, s: Fa.Sym, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +cs: Fi.Cells(late, l, p), +j: List<&2, Word(8n)>, hs: En.Know.fits(kk, s, n, es, l, Fi.Cls.r(z)), +rh: Fa.Flat, +rm: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, +x: Nat, +y: Nat, hh: Fi.Fits(rh, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs))), hm: Fi.Fits(rm, z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs))), go: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(next(bs2, u2), z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs2)))) -> Fi.Fits(Fa.Flat.mat(Fa.Sym.at(s), j, bs, u, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.mat{Fa.Sym.at(s), j, ch, cm})), z, n, es, k, l, t, w, p, Nat.add(By.Mat.cost(kk, Fi.Cls.r(z), Fi.Cls.o(z), late, x, y), Fi.Load(bs))):
  En.know.elim(k0 => s0 => @nx: (List<&2, Fl.Block> -> Nat -> Fa.Flat) -> @hh0: Fi.Fits(rh, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs))) -> @hm0: Fi.Fits(rm, z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs))) -> @go0: (@+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(nx(bs2, u2), z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs2)))) -> Fi.Fits(Fa.Flat.mat(Fa.Sym.at(s0), j, bs, u, v => rh, v => rm, v => Fa.Flat.or(rh, nx, ch => cm => Fl.Code.mat{Fa.Sym.at(s0), j, ch, cm})), z, n, es, k, l, t, w, p, Nat.add(By.Mat.cost(k0, Fi.Cls.r(z), Fi.Cls.o(z), late, x, y), Fi.Load(bs))), kk, s, n, es, l, Fi.Cls.r(z), hs,
    +x0 => +i => _ => ha => nx => hh0 => _ => go0 => mat.at(i, x0, z, late, n, es, k, l, t, w, p, bs, cs, j, ha, rh, nx, x, y, hh0, go0),
    +a => +b => +i => +y0 => +z0 => _ => ha => _ => _ => nx => hh0 => _ => go0 => mat.at(i, 1n+Fi.Cls.r(z), z, late, n, es, k, l, t, w, p, bs, cs, j, ha, rh, nx, x, y, hh0, go0),
    +v0 => hb => nx => hh0 => hm0 => _ => mat.lab(v0, z, late, n, es, k, l, t, w, p, bs, u, j, hb, rh, rm, nx, x, y, hh0, hm0),
    +v0 => _ => nx => hh0 => hm0 => _ => mat.imm(v0, z, late, n, es, k, l, t, w, p, bs, u, cs, j, rh, rm, nx, x, y, hh0, hm0),
    +v0 => _ => nx => hh0 => hm0 => _ => mat.imm(v0, z, late, n, es, k, l, t, w, p, bs, u, cs, j, rh, rm, nx, x, y, hh0, hm0))(next, hh, hm, go)

# One code after the instruction
# ------------------------------

# a pair, a list, and a def with its first argument
def tup(+rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +cs: Fi.Cells(late, l, p), +q: Bk.Quan, +a: Fl.Atom, +b: Fl.Atom, +na: Nat, +nb: Nat, +x: Nat, +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), +hb: En.Near(Ft.Wd(n, es, b), nb, l, Fi.Cls.r(z)), h: Fi.Fits(rr, z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, Nat.add(p, Nu.n16()), Nat.add(x, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.op{Fl.Op.tup{q, a, b}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nu.n37(), Nat.add(Nat.mul(6n, Fi.Cls.r(z)), Nat.mul(4n, Fi.Cls.o(z)))), Nat.add(na, Nat.add(nb, x))), Fi.Load(bs))):
  Fi.up(Fa.Flat.with(rr, d => Fl.Code.op{Fl.Op.tup{q, a, b}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nu.n37(), Nat.add(Nat.mul(6n, Fi.Cls.r(z)), Nat.mul(4n, Fi.Cls.o(z)))), Nat.add(na, nb)), Nat.add(x, Fi.Load(bs))), Nat.add(Nat.add(Nat.add(Nu.n37(), Nat.add(Nat.mul(6n, Fi.Cls.r(z)), Nat.mul(4n, Fi.Cls.o(z)))), Nat.add(na, Nat.add(nb, x))), Fi.Load(bs)), Ft.tup(rr, z, late, n, es, k, l, t, w, p, q, a, b, na, nb, Nat.add(x, Fi.Load(bs)), cs, ha, hb, h), Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na, nb, x, Fi.Load(bs)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n37()}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n37()}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}, Li.Ex.v{6n}}, {==}, {==}))

def con(+rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +cs: Fi.Cells(late, l, p), +a: Fl.Atom, +b: Fl.Atom, +na: Nat, +nb: Nat, +x: Nat, +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), +hb: En.Near(Ft.Wd(n, es, b), nb, l, Fi.Cls.r(z)), h: Fi.Fits(rr, z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, 0n, Nat.add(x, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.op{Fl.Op.con{a, b}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(6n, Nat.mul(2n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(na, Nat.add(nb, x)))), Fi.Load(bs))):
  Fi.up(Fa.Flat.with(rr, d => Fl.Code.op{Fl.Op.con{a, b}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(6n, Nat.mul(2n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(na, nb))), Nat.add(x, Fi.Load(bs))), Nat.add(Nat.add(Nat.add(6n, Nat.mul(2n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(na, Nat.add(nb, x)))), Fi.Load(bs)), Ft.con(rr, z, late, n, es, k, l, t, w, p, a, b, na, nb, Nat.add(x, Fi.Load(bs)), cs, ha, hb, h), Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na, nb, x, Fi.Load(bs)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}}, Li.Ex.v{6n}}, {==}, {==}))

def pap(+rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +cs: Fi.Cells(late, l, p), +f: Nt.Fn, +a: Fl.Atom, +na: Nat, +x: Nat, +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), h: Fi.Fits(rr, z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, Nat.add(p, Nu.n16()), Nat.add(x, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.op{Fl.Op.fun{f, [a]}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), Nat.add(na, x)), Fi.Load(bs))):
  Fi.up(Fa.Flat.with(rr, d => Fl.Code.op{Fl.Op.fun{f, [a]}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), na), Nat.add(x, Fi.Load(bs))), Nat.add(Nat.add(Nat.add(Nu.n27(), Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), Nat.add(na, x)), Fi.Load(bs)), Ft.fn(rr, z, late, n, es, k, l, t, w, p, f, a, na, Nat.add(x, Fi.Load(bs)), cs, ha, h), Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na, x, Fi.Load(bs)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.v{5n}}, {==}, {==}))

# a list taken apart, that the block did not make
def open.new(+rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +cs: Fi.Cells(late, l, p), +a: Fl.Atom, +na: Nat, +x: Nat, +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), h: Fi.Fits(rr, z, 2n+n, Con{Nt.Exp.loc{1n+l}, Con{Nt.Exp.loc{l}, es}}, k, 2n+l, t, w, 0n, Nat.add(x, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.open{a, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(12n, Nat.mul(4n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(Nat.mul(2n, na), x))), Fi.Load(bs))):
  Fi.up(Fa.Flat.with(rr, d => Fl.Code.open{a, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(12n, Nat.mul(4n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.mul(2n, na))), Nat.add(x, Fi.Load(bs))), Nat.add(Nat.add(Nat.add(12n, Nat.mul(4n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(Nat.mul(2n, na), x))), Fi.Load(bs)), Ft.open(rr, z, late, n, es, k, l, t, w, p, a, na, Nat.add(x, Fi.Load(bs)), cs, ha, h), Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na, x, Fi.Load(bs)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{4n}}}}, Li.Ex.v{5n}}, {==}, {==}))

# a test of one value
def test.one(+base: Nat, pred: Fl.Val -> Bool, wrap: Fl.Code -> Fl.Code, +rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +cs: Fi.Cells(late, l, p), +a: Fl.Atom, +na: Nat, +x: Nat, +le: Le(2n, base), +h: Fi.Fits(rr, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs))),
  step: Fi.Fits(Fa.Flat.with(rr, wrap), z, n, es, k, l, t, w, p, Nat.add(Nat.add(base, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na)), Nat.add(x, Fi.Load(bs))))) ->
  Fi.Fits(Fa.Flat.test(a, pred, bs, u, v => rr, wrap), z, n, es, k, l, t, w, p, Nat.add(Nat.add(base, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(na, x))), Fi.Load(bs))):
  +c = Nat.add(Nat.add(base, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(na, x))), Fi.Load(bs))
  Fk.test.any(r => Fi.Fits(r, z, n, es, k, l, t, w, p, c), a, pred, bs, u, v => rr, wrap,
    Fi.stuck.fits(z, late, l, t, w, p, Fi.Load(bs), c, cs, Li.lin([base, By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Fi.Load(bs), na, x], [Li.Hy{1n, Li.Ex.k{2n}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, Li.Ex.v{2n}}, {==}, (le, {==}))),
    Fi.up(rr, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs)), c, h, Li.lin([base, By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na, x, Fi.Load(bs)], Nil{}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.v{4n}}, {==}, {==})),
    Fi.up(Fa.Flat.with(rr, wrap), z, n, es, k, l, t, w, p, Nat.add(Nat.add(base, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na)), Nat.add(x, Fi.Load(bs))), c, step, Li.lin([base, By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na, x, Fi.Load(bs)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.v{4n}}, {==}, {==})))

def data(+rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +cs: Fi.Cells(late, l, p), +a: Fl.Atom, +na: Nat, +x: Nat, +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), +h: Fi.Fits(rr, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.test(a, v => Fl.Val.is_data(v), bs, u, v => rr, d => Fl.Code.data{a, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(13n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(na, x))), Fi.Load(bs))):
  test.one(13n, v => Fl.Val.is_data(v), d => Fl.Code.data{a, d}, rr, z, late, n, es, k, l, t, w, p, bs, u, cs, a, na, x, {==}, h, Ft.data(rr, z, late, n, es, k, l, t, w, p, a, na, Nat.add(x, Fi.Load(bs)), cs, ha, h))

def rfl(+rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +cs: Fi.Cells(late, l, p), +a: Fl.Atom, +na: Nat, +x: Nat, +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), +h: Fi.Fits(rr, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.test(a, v => Fa.Val.is_rfl(v), bs, u, v => rr, d => Fl.Code.rfl{a, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(14n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(na, x))), Fi.Load(bs))):
  test.one(14n, v => Fa.Val.is_rfl(v), d => Fl.Code.rfl{a, d}, rr, z, late, n, es, k, l, t, w, p, bs, u, cs, a, na, x, {==}, h, Ft.rfl(rr, z, late, n, es, k, l, t, w, p, a, na, Nat.add(x, Fi.Load(bs)), cs, ha, h))

def open(kk: By.Know, s: Fa.Sym, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +cs: Fi.Cells(late, l, p), hs: En.Know.fits(kk, s, n, es, l, Fi.Cls.r(z)), +d: Cd.Code, +o: Fa.Place, +env: Fa.Env(), +kn: List<&2, By.Know>, +nk: Nat,
  c1: @+ka: By.Know -> @+kb: By.Know -> @+x: Fa.Sym -> @+y: Fa.Sym -> @f: En.Know.fits(ka, x, n, es, l, Fi.Cls.r(z)) -> @g: En.Know.fits(kb, y, n, es, l, Fi.Cls.r(z)) -> Fi.Fits(Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(env, x), y), n, bs, u), z, n, es, k, l, t, w, p, Nat.add(By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [ka, kb]), nk, late), Fi.Load(bs))),
  c2: Fi.Fits(Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(env, Fa.Sym.atom{Fl.Atom.loc{n}}), Fa.Sym.atom{Fl.Atom.loc{1n+n}}), 2n+n, bs, u), z, 2n+n, Con{Nt.Exp.loc{1n+l}, Con{Nt.Exp.loc{l}, es}}, k, 2n+l, t, w, 0n, Nat.add(By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z)), By.Know.loc(Fi.Cls.r(z))]), nk, False{}), Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.open(s, n, x => y => m => Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(env, x), y), m, bs, u)), z, n, es, k, l, t, w, p, Nat.add(By.Open.cost(kk, Fi.Cls.r(z), Fi.Cls.o(z), late, x => y => c => By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [x, y]), nk, c)), Fi.Load(bs))):
  +rr = Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(env, Fa.Sym.atom{Fl.Atom.loc{n}}), Fa.Sym.atom{Fl.Atom.loc{1n+n}}), 2n+n, bs, u)
  +cx = By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z)), By.Know.loc(Fi.Cls.r(z))]), nk, False{})
  En.know.elim(k0 => s0 => @q1: (@+ka: By.Know -> @+kb: By.Know -> @+x: Fa.Sym -> @+y: Fa.Sym -> @f: En.Know.fits(ka, x, n, es, l, Fi.Cls.r(z)) -> @g: En.Know.fits(kb, y, n, es, l, Fi.Cls.r(z)) -> Fi.Fits(Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(env, x), y), n, bs, u), z, n, es, k, l, t, w, p, Nat.add(By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [ka, kb]), nk, late), Fi.Load(bs)))) -> @q2: Fi.Fits(rr, z, 2n+n, Con{Nt.Exp.loc{1n+l}, Con{Nt.Exp.loc{l}, es}}, k, 2n+l, t, w, 0n, Nat.add(cx, Fi.Load(bs))) -> Fi.Fits(Fa.Flat.open(s0, n, x => y => m => Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(env, x), y), m, bs, u)), z, n, es, k, l, t, w, p, Nat.add(By.Open.cost(k0, Fi.Cls.r(z), Fi.Cls.o(z), late, x => y => c => By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [x, y]), nk, c)), Fi.Load(bs))), kk, s, n, es, l, Fi.Cls.r(z), hs,
    +x0 => +i => _ => ha => _ => q2 => open.new(rr, z, late, n, es, k, l, t, w, p, bs, cs, Fl.Atom.loc{i}, x0, cx, ha, q2),
    +ka => +kb => _ => +x0 => +y0 => _ => _ => f => g => q1 => _ => q1(ka, kb, x0, y0, f, g),
    +v0 => hb => _ => q2 => open.new(rr, z, late, n, es, k, l, t, w, p, bs, cs, Fl.Atom.imm{v0}, 8n, cx, En.lab.imm(v0, hb), q2),
    +v0 => hn => _ => q2 => open.new(rr, z, late, n, es, k, l, t, w, p, bs, cs, Fl.Atom.imm{v0}, 8n, cx, (%Equal.sym(Fl.Val, v0, Fl.Val.nil{}, hn) : {Nat.is_le(En.Imm(_), 8n) == True{} : Bool}; {==} : {Nat.is_le(En.Imm(v0), 8n) == True{} : Bool}), q2),
    +v0 => hi => _ => q2 => open.new(rr, z, late, n, es, k, l, t, w, p, bs, cs, Fl.Atom.imm{v0}, 8n, cx, hi, q2))(c1, c2)

# Pairs and constructors
# ----------------------

# a value split as any pair, or as a stored one (b)
def split.pick(b: Bool, q: Bool, +d: Fl.Code, +z: Fi.Cls, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +a: Fl.Atom, +na: Nat, +x: Nat, +s: Nat, +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), g: Fi.Gen.fits(Sl.Code.gen(d, Sl.Env{2n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Nt.Exp.load{Nt.Exp.loc{l}, 0n}, es}}}, k, 1n+l), z, 1n+l, t, w, 0n, s, x)) ->
  Fi.Gen.fits(Sl.Code.gen(Fa.Split.code.if(b, q, a, d), Sl.Env{n, es}, k, l), z, l, t, w, 0n, s, Nat.add(Nat.add(Nat.add(Nu.n46(), Nat.mul(5n, Fi.Cls.r(z))), Nat.mul(3n, na)), x)):
  match b q:
    case True{} False{}:
      St.pre.fits(Sl.Code.gen(d, Sl.Env{2n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Nt.Exp.load{Nt.Exp.loc{l}, 0n}, es}}}, k, 1n+l), St.Pre.pair{False{}, Ft.Wd(n, es, a), l}, 0n, z, l, 1n+l, t, w, 0n, 0n, s, Nat.add(Nat.add(Nu.n46(), Nat.mul(5n, Fi.Cls.r(z))), Nat.mul(3n, na)), x, g, Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.mul{Nu.n32(), Li.Ex.v{0n}}}, Li.Ex.mul{Nu.n32(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==}), i => Fi.top.first(Sl.Test.first(False{}), Nt.Exp.loc{l}, Sl.Exp.any(), i, 1n+l), i => St.step.pair.live(z, l, t, w, Ft.Wd(n, es, a), na, ({==}, K.le.of_zero(Nat.mul(Nu.n24(), l))), ha, i))
    case True{} True{}:
      St.pre.fits(Sl.Code.gen(d, Sl.Env{2n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Nt.Exp.load{Nt.Exp.loc{l}, 0n}, es}}}, k, 1n+l), St.Pre.pair{True{}, Ft.Wd(n, es, a), l}, 0n, z, l, 1n+l, t, w, 0n, 0n, s, Nat.add(Nat.add(Nu.n46(), Nat.mul(5n, Fi.Cls.r(z))), Nat.mul(3n, na)), x, g, Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.mul{Nu.n32(), Li.Ex.v{0n}}}, Li.Ex.mul{Nu.n32(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==}), i => Fi.top.first(Sl.Test.first(True{}), Nt.Exp.loc{l}, Sl.Exp.any(), i, 1n+l), i => St.step.pair.dead(z, l, t, w, Ft.Wd(n, es, a), na, ({==}, K.le.of_zero(Nat.mul(Nu.n24(), l))), ha, i))
    case False{} False{}:
      St.pre.fits(Sl.Code.gen(d, Sl.Env{2n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Nt.Exp.load{Nt.Exp.loc{l}, 0n}, es}}}, k, 1n+l), St.Pre.split{False{}, Ft.Wd(n, es, a), l}, Nu.n32(), z, l, 1n+l, t, w, 0n, 0n, s, Nat.add(Nat.add(Nu.n46(), Nat.mul(5n, Fi.Cls.r(z))), Nat.mul(3n, na)), x, g, Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{Nu.n32()}, Li.Ex.mul{Nu.n32(), Li.Ex.v{0n}}}, Li.Ex.mul{Nu.n32(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==}), i => Fi.top.first(Sl.Test.first(False{}), Nt.Exp.loc{l}, Sl.Exp.any(), i, 1n+l), i => St.step.split.live(z, l, t, w, Ft.Wd(n, es, a), na, ({==}, K.le.of_zero(Nat.mul(Nu.n24(), l))), ha, i))
    case False{} True{}:
      St.pre.fits(Sl.Code.gen(d, Sl.Env{2n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Nt.Exp.load{Nt.Exp.loc{l}, 0n}, es}}}, k, 1n+l), St.Pre.split{True{}, Ft.Wd(n, es, a), l}, Nu.n32(), z, l, 1n+l, t, w, 0n, 0n, s, Nat.add(Nat.add(Nu.n46(), Nat.mul(5n, Fi.Cls.r(z))), Nat.mul(3n, na)), x, g, Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{Nu.n32()}, Li.Ex.mul{Nu.n32(), Li.Ex.v{0n}}}, Li.Ex.mul{Nu.n32(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==}), i => Fi.top.first(Sl.Test.first(True{}), Nt.Exp.loc{l}, Sl.Exp.any(), i, 1n+l), i => St.step.split.dead(z, l, t, w, Ft.Wd(n, es, a), na, ({==}, K.le.of_zero(Nat.mul(Nu.n24(), l))), ha, i))

# the components of a pair
def split(+rr: Fa.Flat, +z: Fi.Cls, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +bs: List<&2, Fl.Block>, +u: Nat, +q: Bool, +a: Fl.Atom, +na: Nat, +x: Nat, +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), +h: Fi.Fits(rr, z, 2n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Nt.Exp.load{Nt.Exp.loc{l}, 0n}, es}}, k, 1n+l, t, w, 0n, Nat.add(x, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.apart(a, bs, u, v => Fa.Flat.with(rr, d => Fa.Split.code(q, a, n, d))), z, n, es, k, l, t, w, 0n, Nat.add(Nat.add(Nat.add(Nu.n46(), Nat.mul(5n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), x)), Fi.Load(bs))):
  Fk.apart.any(r => Fi.Fits(r, z, n, es, k, l, t, w, 0n, Nat.add(Nat.add(Nat.add(Nu.n46(), Nat.mul(5n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), x)), Fi.Load(bs))), a, bs, u, v => Fa.Flat.with(rr, d => Fa.Split.code(q, a, n, d)), Fi.stuck.fits(z, False{}, l, t, w, 0n, Fi.Load(bs), Nat.add(Nat.add(Nat.add(Nu.n46(), Nat.mul(5n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), x)), Fi.Load(bs)), ({==}, K.le.of_zero(Nat.mul(Nu.n24(), l))), Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z)), Fi.Load(bs), na, x], [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.k{0n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n46()}, Li.Ex.mul{5n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{4n}}, Li.Ex.v{5n}}}, Li.Ex.v{3n}}, {==}, ({==}, {==}))),
    Fi.up(Fa.Flat.with(rr, d => Fa.Split.code(q, a, n, d)), z, n, es, k, l, t, w, 0n, Nat.add(Nat.add(Nat.add(Nu.n46(), Nat.mul(5n, Fi.Cls.r(z))), Nat.mul(3n, na)), Nat.add(x, Fi.Load(bs))), Nat.add(Nat.add(Nat.add(Nu.n46(), Nat.mul(5n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), x)), Fi.Load(bs)), St.with.fits(rr, d => Fa.Split.code(q, a, n, d), z, False{}, n, es, k, l, 2n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Nt.Exp.load{Nt.Exp.loc{l}, 0n}, es}}, k, 1n+l, t, w, 0n, 0n, Nat.add(Nat.add(Nu.n46(), Nat.mul(5n, Fi.Cls.r(z))), Nat.mul(3n, na)), Nat.add(x, Fi.Load(bs)), h, ({==}, K.le.of_zero(Nat.mul(Nu.n24(), l))), Li.lin([Fi.Cls.r(z), By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z)), na], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{0n}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n46()}, Li.Ex.mul{5n, Li.Ex.v{0n}}}, Li.Ex.mul{3n, Li.Ex.v{2n}}}, {==}, ({==}, {==})), d => c => g => split.pick(Fa.Code.needs_pair(d, n, 8n), q, d, z, n, es, k, l, t, w, a, na, Nat.add(x, Fi.Load(bs)), c, ha, g)), Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z)), Fi.Load(bs), na, x], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n46()}, Li.Ex.mul{5n, Li.Ex.v{0n}}}, Li.Ex.mul{3n, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n46()}, Li.Ex.mul{5n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{4n}}, Li.Ex.v{5n}}}, Li.Ex.v{3n}}, {==}, {==})))

def unpair(+rr: Fa.Flat, +z: Fi.Cls, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +bs: List<&2, Fl.Block>, +u: Nat, +a: Fl.Atom, +na: Nat, +x: Nat, +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), +h: Fi.Fits(rr, z, 3n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Con{Nt.Exp.loc{1n+l}, es}}}, k, 2n+l, t, w, 0n, Nat.add(x, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.apart(a, bs, u, v => Fa.Flat.with(rr, d => Fl.Code.unpair{a, d})), z, n, es, k, l, t, w, 0n, Nat.add(Nat.add(Nat.add(Nu.n58(), Nat.mul(6n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), x)), Fi.Load(bs))):
  Fk.apart.any(r => Fi.Fits(r, z, n, es, k, l, t, w, 0n, Nat.add(Nat.add(Nat.add(Nu.n58(), Nat.mul(6n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), x)), Fi.Load(bs))), a, bs, u, v => Fa.Flat.with(rr, d => Fl.Code.unpair{a, d}), Fi.stuck.fits(z, False{}, l, t, w, 0n, Fi.Load(bs), Nat.add(Nat.add(Nat.add(Nu.n58(), Nat.mul(6n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), x)), Fi.Load(bs)), ({==}, K.le.of_zero(Nat.mul(Nu.n24(), l))), Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z)), Fi.Load(bs), na, x], [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.k{0n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n58()}, Li.Ex.mul{6n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{4n}}, Li.Ex.v{5n}}}, Li.Ex.v{3n}}, {==}, ({==}, {==}))),
    Fi.up(Fa.Flat.with(rr, d => Fl.Code.unpair{a, d}), z, n, es, k, l, t, w, 0n, Nat.add(Nat.add(Nat.add(Nu.n58(), Nat.mul(6n, Fi.Cls.r(z))), Nat.mul(3n, na)), Nat.add(x, Fi.Load(bs))), Nat.add(Nat.add(Nat.add(Nu.n58(), Nat.mul(6n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), x)), Fi.Load(bs)), Ft.unpair(rr, z, n, es, k, l, t, w, a, na, Nat.add(x, Fi.Load(bs)), ({==}, K.le.of_zero(Nat.mul(Nu.n24(), l))), ha, h), Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z)), Fi.Load(bs), na, x], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n58()}, Li.Ex.mul{6n, Li.Ex.v{0n}}}, Li.Ex.mul{3n, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n58()}, Li.Ex.mul{6n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{4n}}, Li.Ex.v{5n}}}, Li.Ex.v{3n}}, {==}, {==})))

# the name of an array pays what its test and its fields cost more
def Tree.sub(t: Sl.Tree, u: Sl.Tree) -> Data:
  match t u:
    case Sl.Tree.none{} _:
      Unit
    case _ Sl.Tree.none{}:
      Empty
    case _ _:
      Unit

def sub.leaf(a: Bool, b: Bool) -> Tree.sub(Sl.Tree.if(a, Sl.Tree.leaf{}), Sl.Tree.or(Sl.Tree.if(a, Sl.Tree.leaf{}), Sl.Tree.if(b, Sl.Tree.node{}))):
  match a b:
    case True{} _:
      Unit{}
    case False{} True{}:
      Unit{}
    case False{} False{}:
      Unit{}

def sub.none(u: Sl.Tree) -> Tree.sub(Sl.Tree.none{}, u):
  match u:
    case Sl.Tree.none{}:
      Unit{}
    case Sl.Tree.leaf{}:
      Unit{}
    case Sl.Tree.node{}:
      Unit{}

def sub.node(a: Bool, b: Bool) -> Tree.sub(Sl.Tree.if(b, Sl.Tree.node{}), Sl.Tree.or(Sl.Tree.if(a, Sl.Tree.leaf{}), Sl.Tree.if(b, Sl.Tree.node{}))):
  match a b:
    case True{} True{}:
      Unit{}
    case True{} False{}:
      Unit{}
    case False{} True{}:
      Unit{}
    case False{} False{}:
      Unit{}

def sub.of(+j: List<&2, Word(8n)>, r: Nat) -> Tree.sub(Sl.Tree.of(j, r), Sl.Tree.named(j)):
  match r:
    case 0n:
      sub.none(Sl.Tree.named(j))
    case 1n:
      sub.leaf(Sd.Name.same(j, Sl.Name.leaf()), Sd.Name.same(j, Sl.Name.node()))
    case 2n:
      sub.node(Sd.Name.same(j, Sl.Name.leaf()), Sd.Name.same(j, Sl.Name.node()))
    case 3n+_:
      sub.none(Sl.Tree.named(j))

def five(z: Fi.Cls) -> {Nat.is_le(Fi.Cls.r(z), 5n) == True{} : Bool}:
  match z:
    case Fi.Cls.small{}:
      {==}
    case Fi.Cls.mid{}:
      {==}
    case Fi.Cls.large{}:
      {==}

def pays.none(+r: Nat, +x: Nat, +h: Le(r, 5n)) -> Le(Nat.add(Nat.mul(2n, Nat.add(Nu.n100(), Nat.mul(3n, r))), x), Nat.add(x, Nu.n1000())):
  Li.lin([r, x], [Li.Hy{Nu.n24(), Li.Ex.v{0n}, Li.Ex.k{5n}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{Nu.n100()}, Li.Ex.mul{3n, Li.Ex.v{0n}}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n1000()}}, {==}, (h, {==}))

def pays.both(+r: Nat, +x: Nat, +h: Le(r, 5n)) -> Le(Nat.add(Nat.mul(2n, Nat.add(Nu.n100(), Nat.mul(3n, r))), Nat.add(Nu.n120(), Nat.mul(Nu.n18(), r))), Nat.add(x, Nu.n1000())):
  Li.lin([r, x], [Li.Hy{Nu.n24(), Li.Ex.v{0n}, Li.Ex.k{5n}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{Nu.n100()}, Li.Ex.mul{3n, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n120()}, Li.Ex.mul{Nu.n18(), Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n1000()}}, {==}, (h, {==}))

# x: what the fields cost, when they are not those of an array
def tree.pays(t: Sl.Tree, u: Sl.Tree, +f: Sl.Fields, +n: Nat, +r: Nat, +h: {Nat.is_le(r, 5n) == True{} : Bool}, g: Tree.sub(t, u)) -> {Nat.is_le(Nat.add(Nat.mul(2n, Ca.Seen(u, r)), Ca.Arm.cost(t, f, n, r)), Nat.add(Bw.Lets(f, n, r), By.Tree.cost(u))) == True{} : Bool}:
  match t u:
    case Sl.Tree.none{} Sl.Tree.none{}:
      Li.lin([r, Bw.Lets(f, n, r)], Nil{}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}, {==}, {==})
    case Sl.Tree.none{} Sl.Tree.leaf{}:
      pays.none(r, Bw.Lets(f, n, r), h)
    case Sl.Tree.none{} Sl.Tree.node{}:
      pays.none(r, Bw.Lets(f, n, r), h)
    case Sl.Tree.leaf{} Sl.Tree.none{}:
      match g:
    case Sl.Tree.leaf{} Sl.Tree.leaf{}:
      pays.both(r, Bw.Lets(f, n, r), h)
    case Sl.Tree.leaf{} Sl.Tree.node{}:
      pays.both(r, Bw.Lets(f, n, r), h)
    case Sl.Tree.node{} Sl.Tree.none{}:
      match g:
    case Sl.Tree.node{} Sl.Tree.leaf{}:
      pays.both(r, Bw.Lets(f, n, r), h)
    case Sl.Tree.node{} Sl.Tree.node{}:
      pays.both(r, Bw.Lets(f, n, r), h)

def ctor.room(+j: List<&2, Word(8n)>, +r: Nat, +z: Fi.Cls, +na: Nat, +x: Nat, +y: Nat, +w: Nat) -> {Nat.is_le(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nu.n96(), Nat.mul(10n, Fi.Cls.r(z))), Nat.mul(3n, na)), Nat.mul(2n, Ca.Seen(Sl.Tree.named(j), Fi.Cls.r(z)))), Ca.Arm.cost(Sl.Tree.of(j, r), Sl.Fields.of(Nt.Special.of(j)), r, Fi.Cls.r(z))), Nat.add(Nat.add(x, w), y)), Nat.add(Nat.add(Nat.add(Nu.n96(), Nat.mul(10n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), Nat.add(Nat.add(By.Fields.cost(Nt.Special.of(j), r, Fi.Cls.r(z)), By.Tree.cost(Sl.Tree.named(j))), Nat.add(x, y)))), w)) == True{} : Bool}:
  %Equal.sym(Nat, By.Fields.cost(Nt.Special.of(j), r, Fi.Cls.r(z)), Bw.Lets(Sl.Fields.of(Nt.Special.of(j)), r, Fi.Cls.r(z)), Bw.lets.cost(Nt.Special.of(j), r, Fi.Cls.r(z))) : {Nat.is_le(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nu.n96(), Nat.mul(10n, Fi.Cls.r(z))), Nat.mul(3n, na)), Nat.mul(2n, Ca.Seen(Sl.Tree.named(j), Fi.Cls.r(z)))), Ca.Arm.cost(Sl.Tree.of(j, r), Sl.Fields.of(Nt.Special.of(j)), r, Fi.Cls.r(z))), Nat.add(Nat.add(x, w), y)), Nat.add(Nat.add(Nat.add(Nu.n96(), Nat.mul(10n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), Nat.add(Nat.add(_, By.Tree.cost(Sl.Tree.named(j))), Nat.add(x, y)))), w)) == True{} : Bool}
  Li.lin([Fi.Cls.r(z), na, Ca.Seen(Sl.Tree.named(j), Fi.Cls.r(z)), Ca.Arm.cost(Sl.Tree.of(j, r), Sl.Fields.of(Nt.Special.of(j)), r, Fi.Cls.r(z)), Bw.Lets(Sl.Fields.of(Nt.Special.of(j)), r, Fi.Cls.r(z)), By.Tree.cost(Sl.Tree.named(j)), x, w, y], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}],
    Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n96()}, Li.Ex.mul{10n, Li.Ex.v{0n}}}, Li.Ex.mul{3n, Li.Ex.v{1n}}}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}, Li.Ex.v{8n}}},
    Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n96()}, Li.Ex.mul{10n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{8n}}}}}, Li.Ex.v{7n}}, {==},
    (tree.pays(Sl.Tree.of(j, r), Sl.Tree.named(j), Sl.Fields.of(Nt.Special.of(j)), r, Fi.Cls.r(z), five(z), sub.of(j, r)), {==}))

# a constructor with r fields, and any other value
def ctor(rh: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, +z: Fi.Cls, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +bs: List<&2, Fl.Block>, +u: Nat, +a: Fl.Atom, +j: List<&2, Word(8n)>, +r: Nat, +na: Nat, +x: Nat, +y: Nat, +few: Lt(r, Nu.n16()), +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), +hh: Fi.Fits(rh, z, Nat.add(r, 1n+n), Bw.Arm.es(Bw.Arm.f(j, r), r, l, es), k, Bw.Arm.l(Bw.Arm.f(j, r), r, l), t, w, 0n, Nat.add(x, Fi.Load(bs))),
  go: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(next(bs2, u2), z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, 0n, Nat.add(y, Fi.Load(bs2)))) ->
  Fi.Fits(Fa.Flat.apart(a, bs, u, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.norm{a, Fl.Code.arm{Fl.Atom.loc{n}, j, r, ch, Fl.Code.stuck{}, cm}})), z, n, es, k, l, t, w, 0n, Nat.add(Nat.add(Nat.add(Nu.n96(), Nat.mul(10n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), Nat.add(Nat.add(By.Fields.cost(Nt.Special.of(j), r, Fi.Cls.r(z)), By.Tree.cost(Sl.Tree.named(j))), Nat.add(x, y)))), Fi.Load(bs))):
  Fk.apart.any(r0 => Fi.Fits(r0, z, n, es, k, l, t, w, 0n, Nat.add(Nat.add(Nat.add(Nu.n96(), Nat.mul(10n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), Nat.add(Nat.add(By.Fields.cost(Nt.Special.of(j), r, Fi.Cls.r(z)), By.Tree.cost(Sl.Tree.named(j))), Nat.add(x, y)))), Fi.Load(bs))), a, bs, u, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.norm{a, Fl.Code.arm{Fl.Atom.loc{n}, j, r, ch, Fl.Code.stuck{}, cm}}), Fi.stuck.fits(z, False{}, l, t, w, 0n, Fi.Load(bs), Nat.add(Nat.add(Nat.add(Nu.n96(), Nat.mul(10n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), Nat.add(Nat.add(By.Fields.cost(Nt.Special.of(j), r, Fi.Cls.r(z)), By.Tree.cost(Sl.Tree.named(j))), Nat.add(x, y)))), Fi.Load(bs)), ({==}, K.le.of_zero(Nat.mul(Nu.n24(), l))), Li.lin([Fi.Cls.r(z), By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z)), Fi.Load(bs), na, Nat.add(By.Fields.cost(Nt.Special.of(j), r, Fi.Cls.r(z)), By.Tree.cost(Sl.Tree.named(j))), x, y], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{0n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n96()}, Li.Ex.mul{10n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}}, Li.Ex.v{2n}}, {==}, ({==}, {==}))),
    Ca.case.fits(rh, next, z, n, es, k, l, t, w, a, j, r, na, Nat.add(Nat.add(Nat.add(Nu.n96(), Nat.mul(10n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), Nat.add(Nat.add(By.Fields.cost(Nt.Special.of(j), r, Fi.Cls.r(z)), By.Tree.cost(Sl.Tree.named(j))), Nat.add(x, y)))), Fi.Load(bs)), Nat.add(x, Fi.Load(bs)), y, ctor.room(j, r, z, na, x, y, Fi.Load(bs)), few, ha, hh, go))
