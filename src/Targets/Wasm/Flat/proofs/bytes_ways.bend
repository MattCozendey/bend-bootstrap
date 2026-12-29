# flat: the bound of each naive instruction
# =========================================
#
# Flat decides a test of a constant, takes a list of the block apart for free, and gives no code
# where a constant is no pair. One lemma for each instruction: its code fits its price, when the
# codes after it do.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Link/proofs/locals.bend as Lc
import ../../../../Compiler/Naive/proofs/lin.bend as Li
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../../../Compiler/Flat/proofs/kit.bend as Fk
import ../../../../Compiler/Flat/proofs/bytes.bend as By
import ./bytes_env.bend as En
import ./bytes_piece.bend as Pi
import ./bytes_fits.bend as Fi
import ./bytes_step.bend as St
import ./bytes_flat.bend as Ft
import ./bytes_two.bend as Tw
import ./bytes_case.bend as Ca

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Lt(a: Nat, b: Nat) -> Data:
  {Nat.is_lt(a, b) == True{} : Bool}

# a test of a list. kk: what the count knows of it, s: what Flat does. rh and rm: the two codes
def more(kk: By.Know, s: Fa.Sym, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +cs: Fi.Cells(late, l, p), hs: En.Know.fits(kk, s, n, es, l, Fi.Cls.r(z)), +rh: Fa.Flat, +rm: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, +x: Nat, +y: Nat, hh: Fi.Fits(rh, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs))), hm: Fi.Fits(rm, z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs))), go: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(next(bs2, u2), z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs2)))) -> Fi.Fits(Fa.Flat.more(s, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.more{Fa.Sym.at(s), ch, cm})), z, n, es, k, l, t, w, p, Nat.add(By.More.cost(kk, Fi.Cls.r(z), x, y), Fi.Load(bs))):
  match kk s:
    case By.Know.at{+x0} Fa.Sym.atom{Fl.Atom.loc{+i}}:
      (_, ha) = hs
      Tw.more.fits(rh, next, z, late, n, es, k, l, t, w, p, Fa.Sym.at(Fa.Sym.atom{Fl.Atom.loc{i}}), x0, Nat.add(Nat.add(13n, Nat.add(x0, Nat.add(x, y))), Fi.Load(bs)), Nat.add(x, Fi.Load(bs)), y, Li.lin([x0, x, y, Fi.Load(bs)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}, {==}, {==}), cs, ha, hh, go)
    case By.Know.at{_} Fa.Sym.atom{Fl.Atom.imm{_}}:
      match hs:
    case By.Know.at{_} Fa.Sym.list{_, _, _}:
      match hs:
    case By.Know.list{_, _} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.list{_, _} Fa.Sym.atom{Fl.Atom.imm{_}}:
      match hs:
    case By.Know.list{_, _} Fa.Sym.list{_, _, _}:
      hh
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{+v0}}:
      Fk.more.imm(r => Fi.Fits(r, z, n, es, k, l, t, w, p, Nat.add(Nat.add(13n, Nat.add(8n, Nat.add(x, y))), Fi.Load(bs))), v0, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.more{Fa.Sym.at(Fa.Sym.atom{Fl.Atom.imm{v0}}), ch, cm}),
        Fi.up(rm, z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs)), Nat.add(Nat.add(13n, Nat.add(8n, Nat.add(x, y))), Fi.Load(bs)), hm, Li.lin([x, y, Fi.Load(bs)], Nil{}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}, {==}, {==})),
        Tw.more.fits(rh, next, z, late, n, es, k, l, t, w, p, Fa.Sym.at(Fa.Sym.atom{Fl.Atom.imm{v0}}), 8n, Nat.add(Nat.add(13n, Nat.add(8n, Nat.add(x, y))), Fi.Load(bs)), Nat.add(x, Fi.Load(bs)), y, Li.lin([8n, x, y, Fi.Load(bs)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}, {==}, {==}), cs, En.lab.imm(v0, hs), hh, go))
    case By.Know.lab{} Fa.Sym.list{_, _, _}:
      match hs:
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{+v0}}:
      %Equal.sym(Fl.Val, v0, Fl.Val.nil{}, hs) : Fi.Fits(Fa.Flat.more(Fa.Sym.atom{Fl.Atom.imm{_}}, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.more{Fa.Sym.at(Fa.Sym.atom{Fl.Atom.imm{_}}), ch, cm})), z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs)))
      hm
    case By.Know.nil{} Fa.Sym.list{_, _, _}:
      match hs:
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.imm{+v0}}:
      Fk.more.imm(r => Fi.Fits(r, z, n, es, k, l, t, w, p, Nat.add(Nat.add(13n, Nat.add(8n, Nat.add(x, y))), Fi.Load(bs))), v0, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.more{Fa.Sym.at(Fa.Sym.atom{Fl.Atom.imm{v0}}), ch, cm}),
        Fi.up(rm, z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs)), Nat.add(Nat.add(13n, Nat.add(8n, Nat.add(x, y))), Fi.Load(bs)), hm, Li.lin([x, y, Fi.Load(bs)], Nil{}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}, {==}, {==})),
        Tw.more.fits(rh, next, z, late, n, es, k, l, t, w, p, Fa.Sym.at(Fa.Sym.atom{Fl.Atom.imm{v0}}), 8n, Nat.add(Nat.add(13n, Nat.add(8n, Nat.add(x, y))), Fi.Load(bs)), Nat.add(x, Fi.Load(bs)), y, Li.lin([8n, x, y, Fi.Load(bs)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}, {==}, {==}), cs, hs, hh, go))
    case By.Know.imm{} Fa.Sym.list{_, _, _}:
      match hs:

# a label that is known decides the test
def mat.lab(v0: Fl.Val, +z: Fi.Cls, -late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +j: List<&2, Word(8n)>, e: {En.Val.is_lab(v0) == True{} : Bool}, +rh: Fa.Flat, +rm: Fa.Flat, -next: List<&2, Fl.Block> -> Nat -> Fa.Flat, +x: Nat, +y: Nat, hh: Fi.Fits(rh, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs))), hm: Fi.Fits(rm, z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.mat(Fl.Atom.imm{v0}, j, bs, u, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.mat{Fl.Atom.imm{v0}, j, ch, cm})), z, n, es, k, l, t, w, p, Nat.add(Nat.max(x, y), Fi.Load(bs))):
  match v0:
    case Fl.Val.lab{+q}:
      Fk.if.any(r => Fi.Fits(r, z, n, es, k, l, t, w, p, Nat.add(Nat.max(x, y), Fi.Load(bs))), Sd.Name.is_eq(q, j), v => rh, v => rm, Fi.up(rh, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs)), Nat.add(Nat.max(x, y), Fi.Load(bs)), hh, Li.lin([x, y, Fi.Load(bs), Nat.max(x, y)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}, {==}, (Lc.max.l(x, y), {==}))), Fi.up(rm, z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs)), Nat.add(Nat.max(x, y), Fi.Load(bs)), hm, Li.lin([x, y, Fi.Load(bs), Nat.max(x, y)], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}, {==}, (Lc.max.r(x, y), {==}))))
    case Fl.Val.rfl{}:
      K.ff(Fi.Fits(Fa.Flat.mat(Fl.Atom.imm{Fl.Val.rfl{}}, j, bs, u, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.mat{Fl.Atom.imm{Fl.Val.rfl{}}, j, ch, cm})), z, n, es, k, l, t, w, p, Nat.add(Nat.max(x, y), Fi.Load(bs))), e)
    case Fl.Val.opq{}:
      K.ff(Fi.Fits(Fa.Flat.mat(Fl.Atom.imm{Fl.Val.opq{}}, j, bs, u, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.mat{Fl.Atom.imm{Fl.Val.opq{}}, j, ch, cm})), z, n, es, k, l, t, w, p, Nat.add(Nat.max(x, y), Fi.Load(bs))), e)
    case Fl.Val.tup{+a0, +a1, +a2}:
      K.ff(Fi.Fits(Fa.Flat.mat(Fl.Atom.imm{Fl.Val.tup{a0, a1, a2}}, j, bs, u, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.mat{Fl.Atom.imm{Fl.Val.tup{a0, a1, a2}}, j, ch, cm})), z, n, es, k, l, t, w, p, Nat.add(Nat.max(x, y), Fi.Load(bs))), e)
    case Fl.Val.ctor{+a0, +a1}:
      K.ff(Fi.Fits(Fa.Flat.mat(Fl.Atom.imm{Fl.Val.ctor{a0, a1}}, j, bs, u, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.mat{Fl.Atom.imm{Fl.Val.ctor{a0, a1}}, j, ch, cm})), z, n, es, k, l, t, w, p, Nat.add(Nat.max(x, y), Fi.Load(bs))), e)
    case Fl.Val.nat{+a0}:
      K.ff(Fi.Fits(Fa.Flat.mat(Fl.Atom.imm{Fl.Val.nat{a0}}, j, bs, u, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.mat{Fl.Atom.imm{Fl.Val.nat{a0}}, j, ch, cm})), z, n, es, k, l, t, w, p, Nat.add(Nat.max(x, y), Fi.Load(bs))), e)
    case Fl.Val.u32{+a0}:
      K.ff(Fi.Fits(Fa.Flat.mat(Fl.Atom.imm{Fl.Val.u32{a0}}, j, bs, u, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.mat{Fl.Atom.imm{Fl.Val.u32{a0}}, j, ch, cm})), z, n, es, k, l, t, w, p, Nat.add(Nat.max(x, y), Fi.Load(bs))), e)
    case Fl.Val.word{+a0, +a1}:
      K.ff(Fi.Fits(Fa.Flat.mat(Fl.Atom.imm{Fl.Val.word{a0, a1}}, j, bs, u, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.mat{Fl.Atom.imm{Fl.Val.word{a0, a1}}, j, ch, cm})), z, n, es, k, l, t, w, p, Nat.add(Nat.max(x, y), Fi.Load(bs))), e)
    case Fl.Val.odd{+a0}:
      K.ff(Fi.Fits(Fa.Flat.mat(Fl.Atom.imm{Fl.Val.odd{a0}}, j, bs, u, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.mat{Fl.Atom.imm{Fl.Val.odd{a0}}, j, ch, cm})), z, n, es, k, l, t, w, p, Nat.add(Nat.max(x, y), Fi.Load(bs))), e)
    case Fl.Val.fun{+a0, +a1}:
      K.ff(Fi.Fits(Fa.Flat.mat(Fl.Atom.imm{Fl.Val.fun{a0, a1}}, j, bs, u, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.mat{Fl.Atom.imm{Fl.Val.fun{a0, a1}}, j, ch, cm})), z, n, es, k, l, t, w, p, Nat.add(Nat.max(x, y), Fi.Load(bs))), e)
    case Fl.Val.exp{+a0, +a1}:
      K.ff(Fi.Fits(Fa.Flat.mat(Fl.Atom.imm{Fl.Val.exp{a0, a1}}, j, bs, u, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.mat{Fl.Atom.imm{Fl.Val.exp{a0, a1}}, j, ch, cm})), z, n, es, k, l, t, w, p, Nat.add(Nat.max(x, y), Fi.Load(bs))), e)
    case Fl.Val.nil{}:
      K.ff(Fi.Fits(Fa.Flat.mat(Fl.Atom.imm{Fl.Val.nil{}}, j, bs, u, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.mat{Fl.Atom.imm{Fl.Val.nil{}}, j, ch, cm})), z, n, es, k, l, t, w, p, Nat.add(Nat.max(x, y), Fi.Load(bs))), e)
    case Fl.Val.con{+a0, +a1}:
      K.ff(Fi.Fits(Fa.Flat.mat(Fl.Atom.imm{Fl.Val.con{a0, a1}}, j, bs, u, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.mat{Fl.Atom.imm{Fl.Val.con{a0, a1}}, j, ch, cm})), z, n, es, k, l, t, w, p, Nat.add(Nat.max(x, y), Fi.Load(bs))), e)

# a test of a label
def mat(kk: By.Know, s: Fa.Sym, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +cs: Fi.Cells(late, l, p), +j: List<&2, Word(8n)>, hs: En.Know.fits(kk, s, n, es, l, Fi.Cls.r(z)), +rh: Fa.Flat, +rm: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, +x: Nat, +y: Nat, hh: Fi.Fits(rh, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs))), hm: Fi.Fits(rm, z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs))), go: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(next(bs2, u2), z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs2)))) -> Fi.Fits(Fa.Flat.mat(Fa.Sym.at(s), j, bs, u, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.mat{Fa.Sym.at(s), j, ch, cm})), z, n, es, k, l, t, w, p, Nat.add(By.Mat.cost(kk, Fi.Cls.r(z), Fi.Cls.o(z), late, x, y), Fi.Load(bs))):
  match kk s:
    case By.Know.at{+x0} Fa.Sym.atom{Fl.Atom.loc{+i}}:
      (_, ha) = hs
      Tw.mat.fits(rh, next, z, late, n, es, k, l, t, w, p, Fl.Atom.loc{i}, j, x0, Nat.add(Nat.add(25n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(Nat.mul(2n, x0), Nat.add(x, y)))), Fi.Load(bs)), Nat.add(x, Fi.Load(bs)), y, Li.lin([By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), x0, x, y, Fi.Load(bs)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, Li.Ex.v{4n}}, {==}, {==}), cs, ha, hh, go)
    case By.Know.at{_} Fa.Sym.atom{Fl.Atom.imm{_}}:
      match hs:
    case By.Know.at{_} Fa.Sym.list{_, _, _}:
      match hs:
    case By.Know.list{_, _} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.list{_, _} Fa.Sym.atom{Fl.Atom.imm{_}}:
      match hs:
    case By.Know.list{_, _} Fa.Sym.list{+i, _, _}:
      (h1, _) = hs
      (_, ha) = h1
      Tw.mat.fits(rh, next, z, late, n, es, k, l, t, w, p, Fl.Atom.loc{i}, j, 1n+Fi.Cls.r(z), Nat.add(Nat.add(25n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(Nat.mul(2n, 1n+Fi.Cls.r(z)), Nat.add(x, y)))), Fi.Load(bs)), Nat.add(x, Fi.Load(bs)), y, Li.lin([By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), 1n+Fi.Cls.r(z), x, y, Fi.Load(bs)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, Li.Ex.v{4n}}, {==}, {==}), cs, ha, hh, go)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{+v0}}:
      mat.lab(v0, z, late, n, es, k, l, t, w, p, bs, u, j, hs, rh, rm, next, x, y, hh, hm)
    case By.Know.lab{} Fa.Sym.list{_, _, _}:
      match hs:
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{+v0}}:
      Fk.mat.imm(r => Fi.Fits(r, z, n, es, k, l, t, w, p, Nat.add(Nat.add(25n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(Nat.mul(2n, 8n), Nat.add(x, y)))), Fi.Load(bs))), v0, j, bs, u, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.mat{Fl.Atom.imm{v0}, j, ch, cm}),
        Fi.stuck.fits(z, late, l, t, w, p, Fi.Load(bs), Nat.add(Nat.add(25n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(Nat.mul(2n, 8n), Nat.add(x, y)))), Fi.Load(bs)), cs, Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Fi.Load(bs), x, y], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}}, Li.Ex.v{3n}}, {==}, {==})),
        Fi.up(rh, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs)), Nat.add(Nat.add(25n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(Nat.mul(2n, 8n), Nat.add(x, y)))), Fi.Load(bs)), hh, Li.lin([x, y, Fi.Load(bs), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z))], Nil{}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}}, Li.Ex.v{2n}}, {==}, {==})),
        Fi.up(rm, z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs)), Nat.add(Nat.add(25n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(Nat.mul(2n, 8n), Nat.add(x, y)))), Fi.Load(bs)), hm, Li.lin([x, y, Fi.Load(bs), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z))], Nil{}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}}, Li.Ex.v{2n}}, {==}, {==})))
    case By.Know.nil{} Fa.Sym.list{_, _, _}:
      match hs:
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.imm{+v0}}:
      Fk.mat.imm(r => Fi.Fits(r, z, n, es, k, l, t, w, p, Nat.add(Nat.add(25n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(Nat.mul(2n, 8n), Nat.add(x, y)))), Fi.Load(bs))), v0, j, bs, u, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.mat{Fl.Atom.imm{v0}, j, ch, cm}),
        Fi.stuck.fits(z, late, l, t, w, p, Fi.Load(bs), Nat.add(Nat.add(25n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(Nat.mul(2n, 8n), Nat.add(x, y)))), Fi.Load(bs)), cs, Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Fi.Load(bs), x, y], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}}, Li.Ex.v{3n}}, {==}, {==})),
        Fi.up(rh, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs)), Nat.add(Nat.add(25n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(Nat.mul(2n, 8n), Nat.add(x, y)))), Fi.Load(bs)), hh, Li.lin([x, y, Fi.Load(bs), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z))], Nil{}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}}, Li.Ex.v{2n}}, {==}, {==})),
        Fi.up(rm, z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs)), Nat.add(Nat.add(25n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(Nat.mul(2n, 8n), Nat.add(x, y)))), Fi.Load(bs)), hm, Li.lin([x, y, Fi.Load(bs), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z))], Nil{}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}}, Li.Ex.v{2n}}, {==}, {==})))
    case By.Know.imm{} Fa.Sym.list{_, _, _}:
      match hs:

# One code after the instruction
# ------------------------------

# a pair, a list, and a def with its first argument
def tup(+rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +cs: Fi.Cells(late, l, p), +q: Bk.Quan, +a: Fl.Atom, +b: Fl.Atom, +na: Nat, +nb: Nat, +x: Nat, +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), +hb: En.Near(Ft.Wd(n, es, b), nb, l, Fi.Cls.r(z)), h: Fi.Fits(rr, z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, Nat.add(p, 16n), Nat.add(x, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.op{Fl.Op.tup{q, a, b}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(37n, Nat.add(Nat.mul(6n, Fi.Cls.r(z)), Nat.mul(4n, Fi.Cls.o(z)))), Nat.add(na, Nat.add(nb, x))), Fi.Load(bs))):
  Fi.up(Fa.Flat.with(rr, d => Fl.Code.op{Fl.Op.tup{q, a, b}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(37n, Nat.add(Nat.mul(6n, Fi.Cls.r(z)), Nat.mul(4n, Fi.Cls.o(z)))), Nat.add(na, nb)), Nat.add(x, Fi.Load(bs))), Nat.add(Nat.add(Nat.add(37n, Nat.add(Nat.mul(6n, Fi.Cls.r(z)), Nat.mul(4n, Fi.Cls.o(z)))), Nat.add(na, Nat.add(nb, x))), Fi.Load(bs)), Ft.tup(rr, z, late, n, es, k, l, t, w, p, q, a, b, na, nb, Nat.add(x, Fi.Load(bs)), cs, ha, hb, h), Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na, nb, x, Fi.Load(bs)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{37n}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}, Li.Ex.v{6n}}, {==}, {==}))

def con(+rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +cs: Fi.Cells(late, l, p), +a: Fl.Atom, +b: Fl.Atom, +na: Nat, +nb: Nat, +x: Nat, +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), +hb: En.Near(Ft.Wd(n, es, b), nb, l, Fi.Cls.r(z)), h: Fi.Fits(rr, z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, 0n, Nat.add(x, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.op{Fl.Op.con{a, b}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(6n, Nat.mul(2n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(na, Nat.add(nb, x)))), Fi.Load(bs))):
  Fi.up(Fa.Flat.with(rr, d => Fl.Code.op{Fl.Op.con{a, b}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(6n, Nat.mul(2n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(na, nb))), Nat.add(x, Fi.Load(bs))), Nat.add(Nat.add(Nat.add(6n, Nat.mul(2n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(na, Nat.add(nb, x)))), Fi.Load(bs)), Ft.con(rr, z, late, n, es, k, l, t, w, p, a, b, na, nb, Nat.add(x, Fi.Load(bs)), cs, ha, hb, h), Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na, nb, x, Fi.Load(bs)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}}, Li.Ex.v{6n}}, {==}, {==}))

def pap(+rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +cs: Fi.Cells(late, l, p), +f: Nt.Fn, +a: Fl.Atom, +na: Nat, +x: Nat, +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), h: Fi.Fits(rr, z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, Nat.add(p, 16n), Nat.add(x, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.op{Fl.Op.fun{f, [a]}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(27n, Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), Nat.add(na, x)), Fi.Load(bs))):
  Fi.up(Fa.Flat.with(rr, d => Fl.Code.op{Fl.Op.fun{f, [a]}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(27n, Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), na), Nat.add(x, Fi.Load(bs))), Nat.add(Nat.add(Nat.add(27n, Nat.add(Nat.mul(4n, Fi.Cls.r(z)), Nat.mul(2n, Fi.Cls.o(z)))), Nat.add(na, x)), Fi.Load(bs)), Ft.fn(rr, z, late, n, es, k, l, t, w, p, f, a, na, Nat.add(x, Fi.Load(bs)), cs, ha, h), Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na, x, Fi.Load(bs)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{27n}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{27n}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.v{5n}}, {==}, {==}))

# a list taken apart, that the block did not make
def open.new(+rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +cs: Fi.Cells(late, l, p), +a: Fl.Atom, +na: Nat, +x: Nat, +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), h: Fi.Fits(rr, z, 2n+n, Con{Nt.Exp.loc{1n+l}, Con{Nt.Exp.loc{l}, es}}, k, 2n+l, t, w, 0n, Nat.add(x, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.open{a, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(12n, Nat.mul(4n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(Nat.mul(2n, na), x))), Fi.Load(bs))):
  Fi.up(Fa.Flat.with(rr, d => Fl.Code.open{a, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(12n, Nat.mul(4n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.mul(2n, na))), Nat.add(x, Fi.Load(bs))), Nat.add(Nat.add(Nat.add(12n, Nat.mul(4n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(Nat.mul(2n, na), x))), Fi.Load(bs)), Ft.open(rr, z, late, n, es, k, l, t, w, p, a, na, Nat.add(x, Fi.Load(bs)), cs, ha, h), Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na, x, Fi.Load(bs)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{4n}}}}, Li.Ex.v{5n}}, {==}, {==}))

# a test of one value
def data.new(+rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +cs: Fi.Cells(late, l, p), +a: Fl.Atom, +na: Nat, +x: Nat, +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), h: Fi.Fits(rr, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.data{a, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(13n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(na, x))), Fi.Load(bs))):
  Fi.up(Fa.Flat.with(rr, d => Fl.Code.data{a, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(13n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na)), Nat.add(x, Fi.Load(bs))), Nat.add(Nat.add(13n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(na, x))), Fi.Load(bs)), Ft.data(rr, z, late, n, es, k, l, t, w, p, a, na, Nat.add(x, Fi.Load(bs)), cs, ha, h), Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na, x, Fi.Load(bs)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, Li.Ex.v{5n}}, {==}, {==}))

def rfl.new(+rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +cs: Fi.Cells(late, l, p), +a: Fl.Atom, +na: Nat, +x: Nat, +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), h: Fi.Fits(rr, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.rfl{a, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(14n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(na, x))), Fi.Load(bs))):
  Fi.up(Fa.Flat.with(rr, d => Fl.Code.rfl{a, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(14n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na)), Nat.add(x, Fi.Load(bs))), Nat.add(Nat.add(14n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(na, x))), Fi.Load(bs)), Ft.rfl(rr, z, late, n, es, k, l, t, w, p, a, na, Nat.add(x, Fi.Load(bs)), cs, ha, h), Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na, x, Fi.Load(bs)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, Li.Ex.v{5n}}, {==}, {==}))

def data(+rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +cs: Fi.Cells(late, l, p), +a: Fl.Atom, +na: Nat, +x: Nat, +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), +h: Fi.Fits(rr, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.test(a, v => Fl.Val.is_data(v), bs, u, v => rr, d => Fl.Code.data{a, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(13n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(na, x))), Fi.Load(bs))):
  Fk.test.any(r => Fi.Fits(r, z, n, es, k, l, t, w, p, Nat.add(Nat.add(13n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(na, x))), Fi.Load(bs))), a, v => Fl.Val.is_data(v), bs, u, v => rr, d => Fl.Code.data{a, d}, Fi.stuck.fits(z, late, l, t, w, p, Fi.Load(bs), Nat.add(Nat.add(13n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(na, x))), Fi.Load(bs)), cs, Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Fi.Load(bs), na, x], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}, Li.Ex.v{3n}}, {==}, {==})), Fi.up(rr, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs)), Nat.add(Nat.add(13n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(na, x))), Fi.Load(bs)), h, Li.lin([By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na, x, Fi.Load(bs)], Nil{}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}, {==}, {==})),
    data.new(rr, z, late, n, es, k, l, t, w, p, bs, cs, a, na, x, ha, h))

def rfl(+rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +cs: Fi.Cells(late, l, p), +a: Fl.Atom, +na: Nat, +x: Nat, +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), +h: Fi.Fits(rr, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.test(a, v => Fa.Val.is_rfl(v), bs, u, v => rr, d => Fl.Code.rfl{a, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(14n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(na, x))), Fi.Load(bs))):
  Fk.test.any(r => Fi.Fits(r, z, n, es, k, l, t, w, p, Nat.add(Nat.add(14n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(na, x))), Fi.Load(bs))), a, v => Fa.Val.is_rfl(v), bs, u, v => rr, d => Fl.Code.rfl{a, d}, Fi.stuck.fits(z, late, l, t, w, p, Fi.Load(bs), Nat.add(Nat.add(14n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(na, x))), Fi.Load(bs)), cs, Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Fi.Load(bs), na, x], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}, Li.Ex.v{3n}}, {==}, {==})), Fi.up(rr, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs)), Nat.add(Nat.add(14n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(na, x))), Fi.Load(bs)), h, Li.lin([By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), na, x, Fi.Load(bs)], Nil{}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}, {==}, {==})),
    rfl.new(rr, z, late, n, es, k, l, t, w, p, bs, cs, a, na, x, ha, h))

def open(kk: By.Know, s: Fa.Sym, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +cs: Fi.Cells(late, l, p), hs: En.Know.fits(kk, s, n, es, l, Fi.Cls.r(z)), +d: Cd.Code, +o: Fa.Place, +env: Fa.Env(), +kn: List<&2, By.Know>, +nk: Nat,
  c1: @+ka: By.Know -> @+kb: By.Know -> @+x: Fa.Sym -> @+y: Fa.Sym -> @f: En.Know.fits(ka, x, n, es, l, Fi.Cls.r(z)) -> @g: En.Know.fits(kb, y, n, es, l, Fi.Cls.r(z)) -> Fi.Fits(Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(env, x), y), n, bs, u), z, n, es, k, l, t, w, p, Nat.add(By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [ka, kb]), nk, late), Fi.Load(bs))),
  c2: Fi.Fits(Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(env, Fa.Sym.atom{Fl.Atom.loc{n}}), Fa.Sym.atom{Fl.Atom.loc{1n+n}}), 2n+n, bs, u), z, 2n+n, Con{Nt.Exp.loc{1n+l}, Con{Nt.Exp.loc{l}, es}}, k, 2n+l, t, w, 0n, Nat.add(By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z)), By.Know.loc(Fi.Cls.r(z))]), nk, False{}), Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.open(s, n, x => y => m => Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(env, x), y), m, bs, u)), z, n, es, k, l, t, w, p, Nat.add(By.Open.cost(kk, Fi.Cls.r(z), Fi.Cls.o(z), late, x => y => c => By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [x, y]), nk, c)), Fi.Load(bs))):
  match kk s:
    case By.Know.at{+x0} Fa.Sym.atom{Fl.Atom.loc{+i}}:
      (_, ha) = hs
      open.new(Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(env, Fa.Sym.atom{Fl.Atom.loc{n}}), Fa.Sym.atom{Fl.Atom.loc{1n+n}}), 2n+n, bs, u), z, late, n, es, k, l, t, w, p, bs, cs, Fl.Atom.loc{i}, x0, By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z)), By.Know.loc(Fi.Cls.r(z))]), nk, False{}), ha, c2)
    case By.Know.at{_} Fa.Sym.atom{Fl.Atom.imm{_}}:
      match hs:
    case By.Know.at{_} Fa.Sym.list{_, _, _}:
      match hs:
    case By.Know.list{_, _} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.list{_, _} Fa.Sym.atom{Fl.Atom.imm{_}}:
      match hs:
    case By.Know.list{+ka, +kb} Fa.Sym.list{_, +x0, +y0}:
      (_, q) = hs
      (f, g) = q
      c1(ka, kb, x0, y0, f, g)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{+v0}}:
      open.new(Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(env, Fa.Sym.atom{Fl.Atom.loc{n}}), Fa.Sym.atom{Fl.Atom.loc{1n+n}}), 2n+n, bs, u), z, late, n, es, k, l, t, w, p, bs, cs, Fl.Atom.imm{v0}, 8n, By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z)), By.Know.loc(Fi.Cls.r(z))]), nk, False{}), En.lab.imm(v0, hs), c2)
    case By.Know.lab{} Fa.Sym.list{_, _, _}:
      match hs:
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{+v0}}:
      open.new(Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(env, Fa.Sym.atom{Fl.Atom.loc{n}}), Fa.Sym.atom{Fl.Atom.loc{1n+n}}), 2n+n, bs, u), z, late, n, es, k, l, t, w, p, bs, cs, Fl.Atom.imm{v0}, 8n, By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z)), By.Know.loc(Fi.Cls.r(z))]), nk, False{}), (%Equal.sym(Fl.Val, v0, Fl.Val.nil{}, hs) : {Nat.is_le(En.Imm(_), 8n) == True{} : Bool}; {==} : {Nat.is_le(En.Imm(v0), 8n) == True{} : Bool}), c2)
    case By.Know.nil{} Fa.Sym.list{_, _, _}:
      match hs:
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.imm{+v0}}:
      open.new(Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(env, Fa.Sym.atom{Fl.Atom.loc{n}}), Fa.Sym.atom{Fl.Atom.loc{1n+n}}), 2n+n, bs, u), z, late, n, es, k, l, t, w, p, bs, cs, Fl.Atom.imm{v0}, 8n, By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z)), By.Know.loc(Fi.Cls.r(z))]), nk, False{}), hs, c2)
    case By.Know.imm{} Fa.Sym.list{_, _, _}:
      match hs:

# Pairs and constructors
# ----------------------

# a value split as any pair, or as a stored one (b)
def split.pick(b: Bool, q: Bool, +d: Fl.Code, +z: Fi.Cls, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +a: Fl.Atom, +na: Nat, +x: Nat, +s: Nat, +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), g: Fi.Gen.fits(Sl.Code.gen(d, Sl.Env{2n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Nt.Exp.load{Nt.Exp.loc{l}, 0n}, es}}}, k, 1n+l), z, 1n+l, t, w, 0n, s, x)) ->
  Fi.Gen.fits(Sl.Code.gen(Fa.Split.code.if(b, q, a, d), Sl.Env{n, es}, k, l), z, l, t, w, 0n, s, Nat.add(Nat.add(Nat.add(46n, Nat.mul(5n, Fi.Cls.r(z))), Nat.mul(3n, na)), x)):
  match b q:
    case True{} False{}:
      St.pre.fits(Sl.Code.gen(d, Sl.Env{2n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Nt.Exp.load{Nt.Exp.loc{l}, 0n}, es}}}, k, 1n+l), St.Pre.pair{False{}, Ft.Wd(n, es, a), l}, 0n, z, l, 1n+l, t, w, 0n, 0n, s, Nat.add(Nat.add(46n, Nat.mul(5n, Fi.Cls.r(z))), Nat.mul(3n, na)), x, g, Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.mul{32n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==}), i => Fi.top.first(Sl.Test.first(False{}), Nt.Exp.loc{l}, Sl.Exp.any(), i, 1n+l), i => St.step.pair.live(z, l, t, w, Ft.Wd(n, es, a), na, ({==}, K.le.of_zero(Nat.mul(24n, l))), ha, i))
    case True{} True{}:
      St.pre.fits(Sl.Code.gen(d, Sl.Env{2n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Nt.Exp.load{Nt.Exp.loc{l}, 0n}, es}}}, k, 1n+l), St.Pre.pair{True{}, Ft.Wd(n, es, a), l}, 0n, z, l, 1n+l, t, w, 0n, 0n, s, Nat.add(Nat.add(46n, Nat.mul(5n, Fi.Cls.r(z))), Nat.mul(3n, na)), x, g, Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.mul{32n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==}), i => Fi.top.first(Sl.Test.first(True{}), Nt.Exp.loc{l}, Sl.Exp.any(), i, 1n+l), i => St.step.pair.dead(z, l, t, w, Ft.Wd(n, es, a), na, ({==}, K.le.of_zero(Nat.mul(24n, l))), ha, i))
    case False{} False{}:
      St.pre.fits(Sl.Code.gen(d, Sl.Env{2n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Nt.Exp.load{Nt.Exp.loc{l}, 0n}, es}}}, k, 1n+l), St.Pre.split{False{}, Ft.Wd(n, es, a), l}, 32n, z, l, 1n+l, t, w, 0n, 0n, s, Nat.add(Nat.add(46n, Nat.mul(5n, Fi.Cls.r(z))), Nat.mul(3n, na)), x, g, Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.mul{32n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==}), i => Fi.top.first(Sl.Test.first(False{}), Nt.Exp.loc{l}, Sl.Exp.any(), i, 1n+l), i => St.step.split.live(z, l, t, w, Ft.Wd(n, es, a), na, ({==}, K.le.of_zero(Nat.mul(24n, l))), ha, i))
    case False{} True{}:
      St.pre.fits(Sl.Code.gen(d, Sl.Env{2n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Nt.Exp.load{Nt.Exp.loc{l}, 0n}, es}}}, k, 1n+l), St.Pre.split{True{}, Ft.Wd(n, es, a), l}, 32n, z, l, 1n+l, t, w, 0n, 0n, s, Nat.add(Nat.add(46n, Nat.mul(5n, Fi.Cls.r(z))), Nat.mul(3n, na)), x, g, Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.mul{32n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==}), i => Fi.top.first(Sl.Test.first(True{}), Nt.Exp.loc{l}, Sl.Exp.any(), i, 1n+l), i => St.step.split.dead(z, l, t, w, Ft.Wd(n, es, a), na, ({==}, K.le.of_zero(Nat.mul(24n, l))), ha, i))
# the components of a pair
def split(+rr: Fa.Flat, +z: Fi.Cls, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +bs: List<&2, Fl.Block>, +u: Nat, +q: Bool, +a: Fl.Atom, +na: Nat, +x: Nat, +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), +h: Fi.Fits(rr, z, 2n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Nt.Exp.load{Nt.Exp.loc{l}, 0n}, es}}, k, 1n+l, t, w, 0n, Nat.add(x, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.apart(a, bs, u, v => Fa.Flat.with(rr, d => Fa.Split.code(q, a, n, d))), z, n, es, k, l, t, w, 0n, Nat.add(Nat.add(Nat.add(46n, Nat.mul(5n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), x)), Fi.Load(bs))):
  Fk.apart.any(r => Fi.Fits(r, z, n, es, k, l, t, w, 0n, Nat.add(Nat.add(Nat.add(46n, Nat.mul(5n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), x)), Fi.Load(bs))), a, bs, u, v => Fa.Flat.with(rr, d => Fa.Split.code(q, a, n, d)), Fi.stuck.fits(z, False{}, l, t, w, 0n, Fi.Load(bs), Nat.add(Nat.add(Nat.add(46n, Nat.mul(5n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), x)), Fi.Load(bs)), ({==}, K.le.of_zero(Nat.mul(24n, l))), Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z)), Fi.Load(bs), na, x], [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.k{0n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{46n}, Li.Ex.mul{5n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{4n}}, Li.Ex.v{5n}}}, Li.Ex.v{3n}}, {==}, ({==}, {==}))),
    Fi.up(Fa.Flat.with(rr, d => Fa.Split.code(q, a, n, d)), z, n, es, k, l, t, w, 0n, Nat.add(Nat.add(Nat.add(46n, Nat.mul(5n, Fi.Cls.r(z))), Nat.mul(3n, na)), Nat.add(x, Fi.Load(bs))), Nat.add(Nat.add(Nat.add(46n, Nat.mul(5n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), x)), Fi.Load(bs)), St.with.fits(rr, d => Fa.Split.code(q, a, n, d), z, False{}, n, es, k, l, 2n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Nt.Exp.load{Nt.Exp.loc{l}, 0n}, es}}, k, 1n+l, t, w, 0n, 0n, Nat.add(Nat.add(46n, Nat.mul(5n, Fi.Cls.r(z))), Nat.mul(3n, na)), Nat.add(x, Fi.Load(bs)), h, ({==}, K.le.of_zero(Nat.mul(24n, l))), Li.lin([Fi.Cls.r(z), By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z)), na], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{0n}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{46n}, Li.Ex.mul{5n, Li.Ex.v{0n}}}, Li.Ex.mul{3n, Li.Ex.v{2n}}}, {==}, ({==}, {==})), d => c => g => split.pick(Fa.Code.needs_pair(d, n, 8n), q, d, z, n, es, k, l, t, w, a, na, Nat.add(x, Fi.Load(bs)), c, ha, g)), Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z)), Fi.Load(bs), na, x], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{46n}, Li.Ex.mul{5n, Li.Ex.v{0n}}}, Li.Ex.mul{3n, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{46n}, Li.Ex.mul{5n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{4n}}, Li.Ex.v{5n}}}, Li.Ex.v{3n}}, {==}, {==})))

def unpair(+rr: Fa.Flat, +z: Fi.Cls, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +bs: List<&2, Fl.Block>, +u: Nat, +a: Fl.Atom, +na: Nat, +x: Nat, +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), +h: Fi.Fits(rr, z, 3n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Con{Nt.Exp.loc{1n+l}, es}}}, k, 2n+l, t, w, 0n, Nat.add(x, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.apart(a, bs, u, v => Fa.Flat.with(rr, d => Fl.Code.unpair{a, d})), z, n, es, k, l, t, w, 0n, Nat.add(Nat.add(Nat.add(58n, Nat.mul(6n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), x)), Fi.Load(bs))):
  Fk.apart.any(r => Fi.Fits(r, z, n, es, k, l, t, w, 0n, Nat.add(Nat.add(Nat.add(58n, Nat.mul(6n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), x)), Fi.Load(bs))), a, bs, u, v => Fa.Flat.with(rr, d => Fl.Code.unpair{a, d}), Fi.stuck.fits(z, False{}, l, t, w, 0n, Fi.Load(bs), Nat.add(Nat.add(Nat.add(58n, Nat.mul(6n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), x)), Fi.Load(bs)), ({==}, K.le.of_zero(Nat.mul(24n, l))), Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z)), Fi.Load(bs), na, x], [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.k{0n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{58n}, Li.Ex.mul{6n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{4n}}, Li.Ex.v{5n}}}, Li.Ex.v{3n}}, {==}, ({==}, {==}))),
    Fi.up(Fa.Flat.with(rr, d => Fl.Code.unpair{a, d}), z, n, es, k, l, t, w, 0n, Nat.add(Nat.add(Nat.add(58n, Nat.mul(6n, Fi.Cls.r(z))), Nat.mul(3n, na)), Nat.add(x, Fi.Load(bs))), Nat.add(Nat.add(Nat.add(58n, Nat.mul(6n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), x)), Fi.Load(bs)), Ft.unpair(rr, z, n, es, k, l, t, w, a, na, Nat.add(x, Fi.Load(bs)), ({==}, K.le.of_zero(Nat.mul(24n, l))), ha, h), Li.lin([Fi.Cls.r(z), Fi.Cls.o(z), By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z)), Fi.Load(bs), na, x], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{58n}, Li.Ex.mul{6n, Li.Ex.v{0n}}}, Li.Ex.mul{3n, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{58n}, Li.Ex.mul{6n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{4n}}, Li.Ex.v{5n}}}, Li.Ex.v{3n}}, {==}, {==})))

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
      sub.leaf(Nm.Name.same(j, Sl.Name.leaf()), Nm.Name.same(j, Sl.Name.node()))
    case 2n:
      sub.node(Nm.Name.same(j, Sl.Name.leaf()), Nm.Name.same(j, Sl.Name.node()))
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

# x: what the fields cost, when they are not those of an array
def tree.pays(t: Sl.Tree, u: Sl.Tree, +f: Sl.Fields, +n: Nat, +r: Nat, +h: {Nat.is_le(r, 5n) == True{} : Bool}, g: Tree.sub(t, u)) -> {Nat.is_le(Nat.add(Nat.mul(2n, Ca.Seen(u, r)), Ca.Arm.cost(t, f, n, r)), Nat.add(Ca.Lets(f, n, r), By.Tree.cost(u))) == True{} : Bool}:
  match t u:
    case Sl.Tree.none{} Sl.Tree.none{}:
      Li.lin([r, Ca.Lets(f, n, r)], Nil{}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}, {==}, {==})
    case Sl.Tree.none{} Sl.Tree.leaf{}:
      Li.lin([r, Ca.Lets(f, n, r)], [Li.Hy{24n, Li.Ex.v{0n}, Li.Ex.k{5n}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{100n}, Li.Ex.mul{3n, Li.Ex.v{0n}}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{1000n}}, {==}, (h, {==}))
    case Sl.Tree.none{} Sl.Tree.node{}:
      Li.lin([r, Ca.Lets(f, n, r)], [Li.Hy{24n, Li.Ex.v{0n}, Li.Ex.k{5n}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{100n}, Li.Ex.mul{3n, Li.Ex.v{0n}}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{1000n}}, {==}, (h, {==}))
    case Sl.Tree.leaf{} Sl.Tree.none{}:
      match g:
    case Sl.Tree.leaf{} Sl.Tree.leaf{}:
      Li.lin([r, Ca.Lets(f, n, r)], [Li.Hy{24n, Li.Ex.v{0n}, Li.Ex.k{5n}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{100n}, Li.Ex.mul{3n, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{120n}, Li.Ex.mul{18n, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{1000n}}, {==}, (h, {==}))
    case Sl.Tree.leaf{} Sl.Tree.node{}:
      Li.lin([r, Ca.Lets(f, n, r)], [Li.Hy{24n, Li.Ex.v{0n}, Li.Ex.k{5n}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{100n}, Li.Ex.mul{3n, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{120n}, Li.Ex.mul{18n, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{1000n}}, {==}, (h, {==}))
    case Sl.Tree.node{} Sl.Tree.none{}:
      match g:
    case Sl.Tree.node{} Sl.Tree.leaf{}:
      Li.lin([r, Ca.Lets(f, n, r)], [Li.Hy{24n, Li.Ex.v{0n}, Li.Ex.k{5n}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{100n}, Li.Ex.mul{3n, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{120n}, Li.Ex.mul{18n, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{1000n}}, {==}, (h, {==}))
    case Sl.Tree.node{} Sl.Tree.node{}:
      Li.lin([r, Ca.Lets(f, n, r)], [Li.Hy{24n, Li.Ex.v{0n}, Li.Ex.k{5n}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{100n}, Li.Ex.mul{3n, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{120n}, Li.Ex.mul{18n, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{1000n}}, {==}, (h, {==}))

def ctor.room(+j: List<&2, Word(8n)>, +r: Nat, +z: Fi.Cls, +na: Nat, +x: Nat, +y: Nat, +w: Nat) -> {Nat.is_le(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(96n, Nat.mul(10n, Fi.Cls.r(z))), Nat.mul(3n, na)), Nat.mul(2n, Ca.Seen(Sl.Tree.named(j), Fi.Cls.r(z)))), Ca.Arm.cost(Sl.Tree.of(j, r), Sl.Fields.of(Nt.Special.of(j)), r, Fi.Cls.r(z))), Nat.add(Nat.add(x, w), y)), Nat.add(Nat.add(Nat.add(96n, Nat.mul(10n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), Nat.add(Nat.add(By.Fields.cost(Nt.Special.of(j), r, Fi.Cls.r(z)), By.Tree.cost(Sl.Tree.named(j))), Nat.add(x, y)))), w)) == True{} : Bool}:
  %Equal.sym(Nat, By.Fields.cost(Nt.Special.of(j), r, Fi.Cls.r(z)), Ca.Lets(Sl.Fields.of(Nt.Special.of(j)), r, Fi.Cls.r(z)), Ca.lets.cost(Nt.Special.of(j), r, Fi.Cls.r(z))) : {Nat.is_le(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(96n, Nat.mul(10n, Fi.Cls.r(z))), Nat.mul(3n, na)), Nat.mul(2n, Ca.Seen(Sl.Tree.named(j), Fi.Cls.r(z)))), Ca.Arm.cost(Sl.Tree.of(j, r), Sl.Fields.of(Nt.Special.of(j)), r, Fi.Cls.r(z))), Nat.add(Nat.add(x, w), y)), Nat.add(Nat.add(Nat.add(96n, Nat.mul(10n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), Nat.add(Nat.add(_, By.Tree.cost(Sl.Tree.named(j))), Nat.add(x, y)))), w)) == True{} : Bool}
  Li.lin([Fi.Cls.r(z), na, Ca.Seen(Sl.Tree.named(j), Fi.Cls.r(z)), Ca.Arm.cost(Sl.Tree.of(j, r), Sl.Fields.of(Nt.Special.of(j)), r, Fi.Cls.r(z)), Ca.Lets(Sl.Fields.of(Nt.Special.of(j)), r, Fi.Cls.r(z)), By.Tree.cost(Sl.Tree.named(j)), x, w, y], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}],
    Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{96n}, Li.Ex.mul{10n, Li.Ex.v{0n}}}, Li.Ex.mul{3n, Li.Ex.v{1n}}}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}, Li.Ex.v{8n}}},
    Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{96n}, Li.Ex.mul{10n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{8n}}}}}, Li.Ex.v{7n}}, {==},
    (tree.pays(Sl.Tree.of(j, r), Sl.Tree.named(j), Sl.Fields.of(Nt.Special.of(j)), r, Fi.Cls.r(z), five(z), sub.of(j, r)), {==}))

# a constructor with r fields, and any other value
def ctor(rh: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, +z: Fi.Cls, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +bs: List<&2, Fl.Block>, +u: Nat, +a: Fl.Atom, +j: List<&2, Word(8n)>, +r: Nat, +na: Nat, +x: Nat, +y: Nat, +few: Lt(r, 16n), +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), +hh: Fi.Fits(rh, z, Nat.add(r, 1n+n), Ca.Arm.es(Ca.Arm.f(j, r), r, l, es), k, Ca.Arm.l(Ca.Arm.f(j, r), r, l), t, w, 0n, Nat.add(x, Fi.Load(bs))),
  go: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(next(bs2, u2), z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, 0n, Nat.add(y, Fi.Load(bs2)))) ->
  Fi.Fits(Fa.Flat.apart(a, bs, u, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.norm{a, Fl.Code.arm{Fl.Atom.loc{n}, j, r, ch, Fl.Code.stuck{}, cm}})), z, n, es, k, l, t, w, 0n, Nat.add(Nat.add(Nat.add(96n, Nat.mul(10n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), Nat.add(Nat.add(By.Fields.cost(Nt.Special.of(j), r, Fi.Cls.r(z)), By.Tree.cost(Sl.Tree.named(j))), Nat.add(x, y)))), Fi.Load(bs))):
  Fk.apart.any(r0 => Fi.Fits(r0, z, n, es, k, l, t, w, 0n, Nat.add(Nat.add(Nat.add(96n, Nat.mul(10n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), Nat.add(Nat.add(By.Fields.cost(Nt.Special.of(j), r, Fi.Cls.r(z)), By.Tree.cost(Sl.Tree.named(j))), Nat.add(x, y)))), Fi.Load(bs))), a, bs, u, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.norm{a, Fl.Code.arm{Fl.Atom.loc{n}, j, r, ch, Fl.Code.stuck{}, cm}}), Fi.stuck.fits(z, False{}, l, t, w, 0n, Fi.Load(bs), Nat.add(Nat.add(Nat.add(96n, Nat.mul(10n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), Nat.add(Nat.add(By.Fields.cost(Nt.Special.of(j), r, Fi.Cls.r(z)), By.Tree.cost(Sl.Tree.named(j))), Nat.add(x, y)))), Fi.Load(bs)), ({==}, K.le.of_zero(Nat.mul(24n, l))), Li.lin([Fi.Cls.r(z), By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z)), Fi.Load(bs), na, Nat.add(By.Fields.cost(Nt.Special.of(j), r, Fi.Cls.r(z)), By.Tree.cost(Sl.Tree.named(j))), x, y], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{0n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{96n}, Li.Ex.mul{10n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}}, Li.Ex.v{2n}}, {==}, ({==}, {==}))),
    Ca.case.fits(rh, next, z, n, es, k, l, t, w, a, j, r, na, Nat.add(Nat.add(Nat.add(96n, Nat.mul(10n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), Nat.add(Nat.add(By.Fields.cost(Nt.Special.of(j), r, Fi.Cls.r(z)), By.Tree.cost(Sl.Tree.named(j))), Nat.add(x, y)))), Fi.Load(bs)), Nat.add(x, Fi.Load(bs)), y, ctor.room(j, r, z, na, x, y, Fi.Load(bs)), few, ha, hh, go))
