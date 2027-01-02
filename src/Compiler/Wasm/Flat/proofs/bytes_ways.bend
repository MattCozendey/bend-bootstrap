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
import ../../../Code/impl.bend as Cd
import ../../../Names/impl.bend as Nm
import ../../../Native/impl.bend as Nt
import ../../../Flow/impl.bend as Fl
import ../../../Select/impl.bend as Sl
import ../../../../Shared/proofs/lin.bend as L
import ../../../Flat/impl.bend as Fa
import ../../../Flat/proofs/kit.bend as Fk
import ../../../Flat/proofs/bytes.bend as By
import ./bytes_env.bend as En
import ./bytes_piece.bend as Pi
import ./bytes_fits.bend as Fi
import ./bytes_step.bend as St
import ./bytes_flat.bend as Ft
import ./bytes_two.bend as Tw
import ./bytes_case.bend as Ca
import ../../../../Shared/proofs/split.bend as Sz
import ../../../../Shared/proofs/arith.bend as A
import ./bytes_ins.bend as Byt
import ../../Emit/impl.bend as Imp
import ../../../Flat/proofs/terms.bend as Te
import ../../../Select/proofs/terms.bend as Te2
import ./terms.bend as Te3
import ../../../Spirv/Build/proofs/terms.bend as Te4

def add.cost(+z: Fi.Cls, na: Nat, +j: List<&2, Word(8n)>, r: Nat, x: Nat, y: Nat, bs: List<&2, Fl.Block>) -> Nat:
  Nat.add(Nat.add(Nat.add(96n, Nat.mul(10n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), Nat.add(Nat.add(By.Fields.cost(Nt.Special.of(j), r, Fi.Cls.r(z)), By.cost.named(j)), Nat.add(x, y)))), Fi.Load(bs))

def add.Load(late: Bool, z: Fi.Cls, x: Nat, y: Nat, bs: List<&2, Fl.Block>) -> Nat:
  Nat.add(Nat.add(25n, Nat.add(Fi.Late.r(late, z), Nat.add(Nat.mul(2n, 8n), Nat.add(x, y)))), Fi.Load(bs))

def or.mat(rh: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, v0: Fl.Val, j: List<&2, Word(8n)>) -> Fa.Flat:
  Fa.Flat.or(rh, next, ch2 => cm2 => Fl.Code.mat{Fl.Atom.imm{v0}, j, ch2, cm2})

def add.of2(z: Fi.Cls, na: Nat) -> Nat:
  Nat.add(Nat.add(46n, Nat.mul(5n, Fi.Cls.r(z))), Nat.mul(3n, na))

def Lt(a: Nat, b: Nat) -> Data:
  K.Yes(Nat.is_lt(a, b))

# a test of a list. kk: what the count knows of it, s: what Flat does. rh and rm: the two codes
def more(kk: By.Know, s: Fa.Sym, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +cs: Fi.Cells(late, l, p), hs: En.Know.fits(kk, s, n, es, l, Fi.Cls.r(z)), +rh: Fa.Flat, +rm: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, +x: Nat, +y: Nat, hh: Fi.Fits(rh, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs))), hm: Fi.Fits(rm, z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs))), go: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(next(bs2, u2), z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs2)))) -> Fi.Fits(Fa.Flat.more(s, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.more{Fa.Sym.at(s), ch, cm})), z, n, es, k, l, t, w, p, Nat.add(By.More.cost(kk, Fi.Cls.r(z), x, y), Fi.Load(bs))):
  match kk s:
    case By.Know.at{+x0} Fa.Sym.atom{Fl.Atom.loc{+i}}:
      (_, ha) = hs
      Tw.more.fits(rh, next, z, late, n, es, k, l, t, w, p, Fa.Sym.at(s), x0, Nat.add(Nat.add(13n, Nat.add(x0, Nat.add(x, y))), Fi.Load(bs)), Nat.add(x, Fi.Load(bs)), y, L.le([x0, x, y, Fi.Load(bs)], Nil{}, L.P{L.P{L.C{13n}, L.V{0n}}, L.P{L.P{L.V{1n}, L.V{3n}}, L.V{2n}}}, L.P{L.P{L.C{13n}, L.p.V()}, L.V{3n}}, {==}), cs, ha, hh, go)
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
      Fk.more.imm(r => Fi.Fits(r, z, n, es, k, l, t, w, p, Nat.add(Te4.add.of3(x, y), Fi.Load(bs))), v0, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.more{Fa.Sym.at(s), ch, cm}),
        Fi.up(rm, z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs)), Nat.add(Te4.add.of3(x, y), Fi.Load(bs)), hm, L.le([x, y, Fi.Load(bs)], Nil{}, L.P{L.V{1n}, L.V{2n}}, L.P{L.P{L.C{13n}, L.P{L.C{8n}, L.P{L.V{0n}, L.V{1n}}}}, L.V{2n}}, {==})),
        Tw.more.fits(rh, next, z, late, n, es, k, l, t, w, p, Fa.Sym.at(s), 8n, Nat.add(Te4.add.of3(x, y), Fi.Load(bs)), Nat.add(x, Fi.Load(bs)), y, L.le([8n, x, y, Fi.Load(bs)], Nil{}, L.P{L.P{L.C{13n}, L.V{0n}}, L.P{L.P{L.V{1n}, L.V{3n}}, L.V{2n}}}, L.P{L.P{L.C{13n}, L.p.V()}, L.V{3n}}, {==}), cs, En.lab.imm(v0, hs), hh, go))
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
      Fk.more.imm(r => Fi.Fits(r, z, n, es, k, l, t, w, p, Nat.add(Te4.add.of3(x, y), Fi.Load(bs))), v0, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.more{Fa.Sym.at(s), ch, cm}),
        Fi.up(rm, z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs)), Nat.add(Te4.add.of3(x, y), Fi.Load(bs)), hm, L.le([x, y, Fi.Load(bs)], Nil{}, L.P{L.V{1n}, L.V{2n}}, L.P{L.P{L.C{13n}, L.P{L.C{8n}, L.P{L.V{0n}, L.V{1n}}}}, L.V{2n}}, {==})),
        Tw.more.fits(rh, next, z, late, n, es, k, l, t, w, p, Fa.Sym.at(s), 8n, Nat.add(Te4.add.of3(x, y), Fi.Load(bs)), Nat.add(x, Fi.Load(bs)), y, L.le([8n, x, y, Fi.Load(bs)], Nil{}, L.P{L.P{L.C{13n}, L.V{0n}}, L.P{L.P{L.V{1n}, L.V{3n}}, L.V{2n}}}, L.P{L.P{L.C{13n}, L.p.V()}, L.V{3n}}, {==}), cs, hs, hh, go))
    case By.Know.imm{} Fa.Sym.list{_, _, _}:
      match hs:

# a test of a label
def mat(kk: By.Know, s: Fa.Sym, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +cs: Fi.Cells(late, l, p), +j: List<&2, Word(8n)>, hs: En.Know.fits(kk, s, n, es, l, Fi.Cls.r(z)), +rh: Fa.Flat, +rm: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, +x: Nat, +y: Nat, hh: Fi.Fits(rh, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs))), hm: Fi.Fits(rm, z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs))), go: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(next(bs2, u2), z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs2)))) -> Fi.Fits(Fa.Flat.mat(Fa.Sym.at(s), j, bs, u, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.mat{Fa.Sym.at(s), j, ch, cm})), z, n, es, k, l, t, w, p, Nat.add(By.Mat.cost(kk, Fi.Cls.r(z), Fi.Cls.o(z), late, x, y), Fi.Load(bs))):
  match kk s:
    case By.Know.at{+x0} Fa.Sym.atom{Fl.Atom.loc{+i}}:
      (_, ha) = hs
      Tw.mat.fits(rh, next, z, late, n, es, k, l, t, w, p, Fl.Atom.loc{i}, j, x0, Nat.add(Nat.add(25n, Nat.add(Fi.Late.r(late, z), Nat.add(Nat.mul(2n, x0), Nat.add(x, y)))), Fi.Load(bs)), Nat.add(x, Fi.Load(bs)), y, L.le([Fi.Late.r(late, z), x0, x, y, Fi.Load(bs)], Nil{}, L.P{L.P{L.C{25n}, L.P{L.V{0n}, L.M{2n, L.V{1n}}}}, L.P{L.P{L.V{2n}, L.V{4n}}, L.V{3n}}}, L.P{L.p.C13(), L.V{4n}}, {==}), cs, ha, hh, go)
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
      Tw.mat.fits(rh, next, z, late, n, es, k, l, t, w, p, Fl.Atom.loc{i}, j, 1n+Fi.Cls.r(z), Nat.add(Nat.add(25n, Nat.add(Fi.Late.r(late, z), Nat.add(Nat.mul(2n, 1n+Fi.Cls.r(z)), Nat.add(x, y)))), Fi.Load(bs)), Nat.add(x, Fi.Load(bs)), y, L.le([Fi.Late.r(late, z), 1n+Fi.Cls.r(z), x, y, Fi.Load(bs)], Nil{}, L.P{L.P{L.C{25n}, L.P{L.V{0n}, L.M{2n, L.V{1n}}}}, L.P{L.P{L.V{2n}, L.V{4n}}, L.V{3n}}}, L.P{L.p.C13(), L.V{4n}}, {==}), cs, ha, hh, go)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{+v0}}:
      match v0:
        case Fl.Val.lab{+q}:
          Fk.if.any(r2 => Fi.Fits(r2, z, n, es, k, l, t, w, p, Nat.add(Nat.max(x, y), Fi.Load(bs))), Sd.Name.is_eq(q, j), v2 => rh, v2 => rm, Fi.up(rh, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs)), Nat.add(Nat.max(x, y), Fi.Load(bs)), hh, L.le([x, y, Fi.Load(bs), Nat.max(x, y)], [L.F{L.V{0n}, L.V{3n}}], L.P{L.V{0n}, L.V{2n}}, L.P{L.V{3n}, L.V{2n}}, (A.max.l(x, y), {==}))), Fi.up(rm, z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs)), Nat.add(Nat.max(x, y), Fi.Load(bs)), hm, L.le([x, y, Fi.Load(bs), Nat.max(x, y)], [L.F{L.V{1n}, L.V{3n}}], L.P{L.V{1n}, L.V{2n}}, L.P{L.V{3n}, L.V{2n}}, (A.max.r(x, y), {==}))))
        case Fl.Val.rfl{}:
          K.ff(Fi.Fits(Fa.Flat.mat(Fl.Atom.imm{v0}, j, bs, u, v2 => rh, v2 => rm, v2 => or.mat(rh, next, v0, j)), z, n, es, k, l, t, w, p, Nat.add(Nat.max(x, y), Fi.Load(bs))), hs)
        case Fl.Val.opq{}:
          K.ff(Fi.Fits(Fa.Flat.mat(Fl.Atom.imm{v0}, j, bs, u, v2 => rh, v2 => rm, v2 => or.mat(rh, next, v0, j)), z, n, es, k, l, t, w, p, Nat.add(Nat.max(x, y), Fi.Load(bs))), hs)
        case Fl.Val.tup{_, _, _}:
          K.ff(Fi.Fits(Fa.Flat.mat(Fl.Atom.imm{v0}, j, bs, u, v2 => rh, v2 => rm, v2 => or.mat(rh, next, v0, j)), z, n, es, k, l, t, w, p, Nat.add(Nat.max(x, y), Fi.Load(bs))), hs)
        case Fl.Val.ctor{_, _}:
          K.ff(Fi.Fits(Fa.Flat.mat(Fl.Atom.imm{v0}, j, bs, u, v2 => rh, v2 => rm, v2 => or.mat(rh, next, v0, j)), z, n, es, k, l, t, w, p, Nat.add(Nat.max(x, y), Fi.Load(bs))), hs)
        case Fl.Val.nat{_}:
          K.ff(Fi.Fits(Fa.Flat.mat(Fl.Atom.imm{v0}, j, bs, u, v2 => rh, v2 => rm, v2 => or.mat(rh, next, v0, j)), z, n, es, k, l, t, w, p, Nat.add(Nat.max(x, y), Fi.Load(bs))), hs)
        case Fl.Val.u32{_}:
          K.ff(Fi.Fits(Fa.Flat.mat(Fl.Atom.imm{v0}, j, bs, u, v2 => rh, v2 => rm, v2 => or.mat(rh, next, v0, j)), z, n, es, k, l, t, w, p, Nat.add(Nat.max(x, y), Fi.Load(bs))), hs)
        case Fl.Val.word{_, _}:
          K.ff(Fi.Fits(Fa.Flat.mat(Fl.Atom.imm{v0}, j, bs, u, v2 => rh, v2 => rm, v2 => or.mat(rh, next, v0, j)), z, n, es, k, l, t, w, p, Nat.add(Nat.max(x, y), Fi.Load(bs))), hs)
        case Fl.Val.odd{_}:
          K.ff(Fi.Fits(Fa.Flat.mat(Fl.Atom.imm{v0}, j, bs, u, v2 => rh, v2 => rm, v2 => or.mat(rh, next, v0, j)), z, n, es, k, l, t, w, p, Nat.add(Nat.max(x, y), Fi.Load(bs))), hs)
        case Fl.Val.fun{_, _}:
          K.ff(Fi.Fits(Fa.Flat.mat(Fl.Atom.imm{v0}, j, bs, u, v2 => rh, v2 => rm, v2 => or.mat(rh, next, v0, j)), z, n, es, k, l, t, w, p, Nat.add(Nat.max(x, y), Fi.Load(bs))), hs)
        case Fl.Val.exp{_, _}:
          K.ff(Fi.Fits(Fa.Flat.mat(Fl.Atom.imm{v0}, j, bs, u, v2 => rh, v2 => rm, v2 => or.mat(rh, next, v0, j)), z, n, es, k, l, t, w, p, Nat.add(Nat.max(x, y), Fi.Load(bs))), hs)
        case Fl.Val.nil{}:
          K.ff(Fi.Fits(Fa.Flat.mat(Fl.Atom.imm{v0}, j, bs, u, v2 => rh, v2 => rm, v2 => or.mat(rh, next, v0, j)), z, n, es, k, l, t, w, p, Nat.add(Nat.max(x, y), Fi.Load(bs))), hs)
        case Fl.Val.con{_, _}:
          K.ff(Fi.Fits(Fa.Flat.mat(Fl.Atom.imm{v0}, j, bs, u, v2 => rh, v2 => rm, v2 => or.mat(rh, next, v0, j)), z, n, es, k, l, t, w, p, Nat.add(Nat.max(x, y), Fi.Load(bs))), hs)
    case By.Know.lab{} Fa.Sym.list{_, _, _}:
      match hs:
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{+v0}}:
      +t1: L.E = L.P{L.P{L.C{25n}, L.P{L.V{3n}, L.P{L.C{16n}, L.P{L.V{0n}, L.V{1n}}}}}, L.V{2n}}
      Fk.mat.imm(r => Fi.Fits(r, z, n, es, k, l, t, w, p, add.Load(late, z, x, y, bs)), v0, j, bs, u, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.mat{Fl.Atom.imm{v0}, j, ch, cm}),
        Fi.stuck.fits(z, late, l, t, w, p, Fi.Load(bs), add.Load(late, z, x, y, bs), cs, L.le([Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.r(late, z), Fi.Load(bs), x, y], Nil{}, L.P{L.P{L.C{2n}, L.V{2n}}, L.V{3n}}, L.P{L.P{L.C{25n}, L.P{L.V{2n}, L.P{L.C{16n}, L.P{L.V{4n}, L.V{5n}}}}}, L.V{3n}}, {==})),
        Fi.up(rh, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs)), add.Load(late, z, x, y, bs), hh, L.le([x, y, Fi.Load(bs), Fi.Late.r(late, z)], Nil{}, L.P{L.V{0n}, L.V{2n}}, t1, {==})),
        Fi.up(rm, z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs)), add.Load(late, z, x, y, bs), hm, L.le([x, y, Fi.Load(bs), Fi.Late.r(late, z)], Nil{}, L.P{L.V{1n}, L.V{2n}}, t1, {==})))
    case By.Know.nil{} Fa.Sym.list{_, _, _}:
      match hs:
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.imm{+v0}}:
      +t2: L.E = L.P{L.P{L.C{25n}, L.P{L.V{3n}, L.P{L.C{16n}, L.P{L.V{0n}, L.V{1n}}}}}, L.V{2n}}
      Fk.mat.imm(r => Fi.Fits(r, z, n, es, k, l, t, w, p, add.Load(late, z, x, y, bs)), v0, j, bs, u, v => rh, v => rm, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.mat{Fl.Atom.imm{v0}, j, ch, cm}),
        Fi.stuck.fits(z, late, l, t, w, p, Fi.Load(bs), add.Load(late, z, x, y, bs), cs, L.le([Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.r(late, z), Fi.Load(bs), x, y], Nil{}, L.P{L.P{L.C{2n}, L.V{2n}}, L.V{3n}}, L.P{L.P{L.C{25n}, L.P{L.V{2n}, L.P{L.C{16n}, L.P{L.V{4n}, L.V{5n}}}}}, L.V{3n}}, {==})),
        Fi.up(rh, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs)), add.Load(late, z, x, y, bs), hh, L.le([x, y, Fi.Load(bs), Fi.Late.r(late, z)], Nil{}, L.P{L.V{0n}, L.V{2n}}, t2, {==})),
        Fi.up(rm, z, n, es, k, l, t, w, p, Nat.add(y, Fi.Load(bs)), add.Load(late, z, x, y, bs), hm, L.le([x, y, Fi.Load(bs), Fi.Late.r(late, z)], Nil{}, L.P{L.V{1n}, L.V{2n}}, t2, {==})))
    case By.Know.imm{} Fa.Sym.list{_, _, _}:
      match hs:
# One code after the instruction
# ------------------------------


def con(+rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +cs: Fi.Cells(late, l, p), +a: Fl.Atom, +b: Fl.Atom, +na: Nat, +nb: Nat, +x: Nat, +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), +hb: En.Near(Ft.Wd(n, es, b), nb, l, Fi.Cls.r(z)), h: Fi.Fits(rr, z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, 0n, Nat.add(x, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.op{Fl.Op.con{a, b}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Fi.add.of2(z), Nat.add(Fi.Late.r(late, z), Nat.add(na, Nat.add(nb, x)))), Fi.Load(bs))):
  +t1: L.E = L.P{L.C{6n}, L.M{2n, L.V{0n}}}
  Fi.up(Fa.Flat.with(rr, d => Fl.Code.op{Fl.Op.con{a, b}, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Fi.add.of2(z), Fi.add.of3(late, z, na, nb)), Nat.add(x, Fi.Load(bs))), Nat.add(Nat.add(Fi.add.of2(z), Nat.add(Fi.Late.r(late, z), Nat.add(na, Nat.add(nb, x)))), Fi.Load(bs)), St.with.fits(rr, d => Fl.Code.op{Fl.Op.con{a, b}, d}, z, late, n, es, k, l, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, p, 0n, Nat.add(Fi.add.of2(z), Fi.add.of3(late, z, na, nb)), Nat.add(x, Fi.Load(bs)), h, cs, L.le([Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.r(late, z), na, nb], Nil{}, L.P{L.C{2n}, L.V{2n}}, L.P{t1, L.p.V6()}, {==}), d => s => g => St.pre.fits(Sl.Code.gen(d, Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, k, 1n+l), St.Pre.cons{Ft.Wd(n, es, a), Ft.Wd(n, es, b)}, 2n, z, l, 1n+l, t, w, p, 0n, s, Nat.add(Fi.add.of2(z), Fi.add.of3(late, z, na, nb)), Nat.add(x, Fi.Load(bs)), g, L.le([l], Nil{}, L.P{L.C{2n}, L.M{32n, L.V{0n}}}, L.m.P(), {==}), i => {==}, i => St.step.cons(z, late, l, t, w, p, Ft.Wd(n, es, a), Ft.Wd(n, es, b), na, nb, cs, ha, hb, i))), L.le([Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.r(late, z), na, nb, x, Fi.Load(bs)], Nil{}, L.P{L.P{t1, L.p.V6()}, L.P{L.V{5n}, L.V{6n}}}, L.P{L.P{t1, L.P{L.V{2n}, L.p.V2()}}, L.V{6n}}, {==}))

# a list taken apart, that the block did not make
def open.new(+rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +cs: Fi.Cells(late, l, p), +a: Fl.Atom, +na: Nat, +x: Nat, +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), h: Fi.Fits(rr, z, 2n+n, Con{Nt.Exp.loc{1n+l}, Con{Nt.Exp.loc{l}, es}}, k, 2n+l, t, w, 0n, Nat.add(x, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.with(rr, d => Fl.Code.open{a, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(12n, Nat.mul(4n, Fi.Cls.r(z))), Nat.add(Fi.Late.r(late, z), Nat.add(Nat.mul(2n, na), x))), Fi.Load(bs))):
  +t6: L.E = L.P{L.P{L.C{6n}, L.V{1n}}, L.P{L.V{0n}, L.p.V2()}}
  +t4: L.E = L.P{L.P{L.C{12n}, L.M{4n, L.V{0n}}}, L.P{L.V{2n}, L.M{2n, L.V{3n}}}}
  +t3 = Pi.Here(t, w, 0n)
  +t1 = Ft.Wd(n, es, a)
  Fi.up(Fa.Flat.with(rr, d => Fl.Code.open{a, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Nat.add(12n, Nat.mul(4n, Fi.Cls.r(z))), Nat.add(Fi.Late.r(late, z), Nat.mul(2n, na))), Nat.add(x, Fi.Load(bs))), Nat.add(Nat.add(Nat.add(12n, Nat.mul(4n, Fi.Cls.r(z))), Nat.add(Fi.Late.r(late, z), Nat.add(Nat.mul(2n, na), x))), Fi.Load(bs)), St.with.fits(rr, d => Fl.Code.open{a, d}, z, late, n, es, k, l, 2n+n, Con{Nt.Exp.loc{1n+l}, Con{Nt.Exp.loc{l}, es}}, k, 2n+l, t, w, p, 0n, Nat.add(Nat.add(12n, Nat.mul(4n, Fi.Cls.r(z))), Nat.add(Fi.Late.r(late, z), Nat.mul(2n, na))), Nat.add(x, Fi.Load(bs)), h, cs, L.le([Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.r(late, z), na], Nil{}, L.P{L.C{2n}, L.V{2n}}, t4, {==}), d => s => g => St.pre.fits(Sl.Code.gen(d, Sl.Env{2n+n, Con{Nt.Exp.loc{1n+l}, Con{Nt.Exp.loc{l}, es}}}, k, 2n+l), St.Pre.open{t1}, 0n, z, l, 2n+l, t, w, p, 0n, s, Nat.add(Nat.add(12n, Nat.mul(4n, Fi.Cls.r(z))), Nat.add(Fi.Late.r(late, z), Nat.mul(2n, na))), Nat.add(x, Fi.Load(bs)), g, L.le([l], Nil{}, L.P{L.C{0n}, L.M{32n, L.V{0n}}}, L.M{32n, L.P{L.C{2n}, L.V{0n}}}, {==}), i => {==}, i => (+m = Fi.Top(i, 2n+l); +o = Fi.top.ge(i, 2n+l); +t5 = K.le.trans(1n+l, 2n+l, m, K.succ.refl(l), o); +t2 = K.le.trans(l, 2n+l, m, K.succ.succ(l), o); Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(Byt.Z(Imp.Ins.put(St.Pre.ins(St.Pre.open{t1}, i), U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, m)), Nat.add(Nat.add(Nat.add(12n, Nat.mul(4n, Fi.Cls.r(z))), Nat.add(Fi.Late.r(late, z), Nat.mul(2n, na))), Nat.add(Byt.Z(Imp.Ins.put(i, U32.from_nat(2n+l), t3)), Fi.Gain(z, 2n+l, m)))), +g => (+t7 = En.real(t1, na, l, z, m, t, w, g, t2, ha); L.le([Byt.Z(Imp.Ins.put(St.Pre.ins(St.Pre.open{t1}, i), U32.from_nat(l), Pi.Here(t, w, p))), Byt.Z(Imp.Ins.put(i, U32.from_nat(2n+l), t3)), Fi.Gain(z, l, m), Fi.Gain(z, 1n+l, m), Fi.Gain(z, 2n+l, m), Byt.Dx(l), Byt.Dx(1n+l), Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.r(late, z), na, Byt.Z(Imp.Ins.put(Nt.Ins.call{Sl.Rt.tail(), [t1], i}, U32.from_nat(1n+l), t3)), Fi.Late.o(z)], [L.F{L.V{0n}, L.P{L.P{L.C{6n}, L.V{7n}}, L.P{L.V{9n}, L.P{L.V{10n}, L.P{L.V{5n}, L.V{11n}}}}}}, L.F{L.V{11n}, L.P{L.P{L.C{6n}, L.V{7n}}, L.P{L.V{12n}, L.P{L.V{10n}, L.P{L.V{6n}, L.V{1n}}}}}}, L.F{L.V{12n}, L.C{0n}}, L.F{L.P{L.P{L.C{1n}, L.V{5n}}, L.V{2n}}, L.P{L.P{L.C{1n}, L.V{7n}}, L.V{3n}}}, L.F{L.P{L.P{L.C{1n}, L.V{6n}}, L.V{3n}}, L.P{L.P{L.C{1n}, L.V{7n}}, L.V{4n}}}], L.P{L.V{0n}, L.V{2n}}, L.P{L.P{L.P{L.C{12n}, L.M{4n, L.V{7n}}}, L.P{L.V{9n}, L.M{2n, L.V{10n}}}}, L.P{L.V{1n}, L.V{4n}}}, (Byt.node([Pi.Pc.save{}, Pi.Pc.exp{t1, 3n}, Pi.Pc.call{U32.from_nat(69n)}, Pi.Pc.back{}, Pi.Pc.bind{l, 4n}, Pi.Pc.code{Imp.Ins.put(Nt.Ins.call{Sl.Rt.tail(), [t1], i}, U32.from_nat(1n+l), Imp.At.whole(Pi.Here(t, w, p))), 5n}], Fi.Cls.r(z), Fi.Cls.o(z), late, t, w, p, [na, Byt.Dx(l), Byt.Z(Imp.Ins.put(Nt.Ins.call{Sl.Rt.tail(), [t1], i}, U32.from_nat(1n+l), t3))], Fi.ctx(z, late, l, m, t, w, p, g, t2, cs), t6, (t7, ({==}, Byt.whole(Nt.Ins.call{Sl.Rt.tail(), [t1], i}, U32.from_nat(1n+l), t, w, p))), {==}), (Byt.node([Pi.Pc.save{}, Pi.Pc.exp{t1, 3n}, Pi.Pc.call{U32.from_nat(70n)}, Pi.Pc.back{}, Pi.Pc.bind{1n+l, 4n}, Pi.Pc.code{Imp.Ins.put(i, U32.from_nat(1n+1n+l), Imp.At.whole(t3)), 5n}], Fi.Cls.r(z), Fi.Cls.o(z), False{}, t, w, 0n, [na, Byt.Dx(1n+l), Byt.Z(Imp.Ins.put(i, U32.from_nat(1n+1n+l), t3))], Fi.ctx(z, False{}, 1n+l, m, t, w, 0n, g, t5, ({==}, K.of_zero.of2(l))), t6, (t7, ({==}, Byt.whole(i, U32.from_nat(1n+1n+l), t, w, 0n))), {==}), ({==}, (Fi.pay(z, l, m, t, w, g, t2), (Fi.pay(z, 1n+l, m, t, w, g, t5), {==}))))))))))), L.le([Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.r(late, z), na, x, Fi.Load(bs)], Nil{}, L.P{t4, L.P{L.V{4n}, L.V{5n}}}, L.P{L.P{L.P{L.C{12n}, L.M{4n, L.V{0n}}}, L.P{L.V{2n}, L.P{L.M{2n, L.V{3n}}, L.V{4n}}}}, L.V{5n}}, {==}))

def data(+rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +cs: Fi.Cells(late, l, p), +a: Fl.Atom, +na: Nat, +x: Nat, +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), +h: Fi.Fits(rr, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.test(a, v => Fl.Val.is_data(v), bs, u, v => rr, d => Fl.Code.data{a, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(13n, Fi.add.of3(late, z, na, x)), Fi.Load(bs))):
  +t1 = Ft.Wd(n, es, a)
  Fk.test.any(r => Fi.Fits(r, z, n, es, k, l, t, w, p, Nat.add(Nat.add(13n, Fi.add.of3(late, z, na, x)), Fi.Load(bs))), a, v => Fl.Val.is_data(v), bs, u, v => rr, d => Fl.Code.data{a, d}, Fi.stuck.fits(z, late, l, t, w, p, Fi.Load(bs), Nat.add(Nat.add(13n, Fi.add.of3(late, z, na, x)), Fi.Load(bs)), cs, L.le([Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.r(late, z), Fi.Load(bs), na, x], Nil{}, L.P{L.P{L.C{2n}, L.V{2n}}, L.V{3n}}, L.P{L.P{L.C{13n}, L.P{L.V{2n}, L.P{L.V{4n}, L.V{5n}}}}, L.V{3n}}, {==})), Fi.up(rr, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs)), Nat.add(Nat.add(13n, Fi.add.of3(late, z, na, x)), Fi.Load(bs)), h, L.le([Fi.Late.r(late, z), na, x, Fi.Load(bs)], Nil{}, L.P{L.V{2n}, L.V{3n}}, L.P{L.P{L.C{13n}, L.p.V()}, L.V{3n}}, {==})),
    Fi.up(Fa.Flat.with(rr, d2 => Fl.Code.data{a, d2}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(13n, Nat.add(Fi.Late.r(late, z), na)), Nat.add(x, Fi.Load(bs))), Nat.add(Nat.add(13n, Fi.add.of3(late, z, na, x)), Fi.Load(bs)), St.with.fits(rr, d => Fl.Code.data{a, d}, z, late, n, es, k, l, n, es, k, l, t, w, p, p, Nat.add(13n, Nat.add(Fi.Late.r(late, z), na)), Nat.add(x, Fi.Load(bs)), h, cs, L.le([Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.r(late, z), na], Nil{}, L.P{L.C{2n}, L.V{2n}}, L.P{L.C{13n}, L.P{L.V{2n}, L.V{3n}}}, {==}), d => s => g => St.pre.fits(Sl.Code.gen(d, Sl.Env{n, es}, k, l), St.Pre.data{t1}, 0n, z, l, l, t, w, p, p, s, Nat.add(13n, Nat.add(Fi.Late.r(late, z), na)), Nat.add(x, Fi.Load(bs)), g, L.le([l], Nil{}, L.P{L.C{0n}, L.M{32n, L.V{0n}}}, L.M{32n, L.V{0n}}, {==}), i => Fi.top.first(Nt.Test.data{}, t1, Sl.Exp.any(), i, l), i => (+m = Fi.Top(i, l); +o = Fi.top.ge(i, l); Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(Byt.Z(Imp.Ins.put(St.Pre.ins(St.Pre.data{t1}, i), U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, m)), Nat.add(Nat.add(13n, Nat.add(Fi.Late.r(late, z), na)), Nat.add(Byt.z.put(i, l, t, w, p), Fi.Gain(z, l, m)))), +g => L.le([Byt.Z(Imp.Ins.put(St.Pre.ins(St.Pre.data{t1}, i), U32.from_nat(l), Pi.Here(t, w, p))), Byt.z.put(i, l, t, w, p), Fi.Gain(z, l, m), Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.r(late, z), na], [L.F{L.V{0n}, L.P{L.C{13n}, L.P{L.V{5n}, L.P{L.V{6n}, L.V{1n}}}}}], L.P{L.V{0n}, L.V{2n}}, L.P{L.P{L.C{13n}, L.P{L.V{5n}, L.V{6n}}}, L.P{L.V{1n}, L.V{2n}}}, (Byt.node([Pi.Pc.exp{t1, 3n}, Pi.Pc.i64{0, 36}, Pi.Pc.op{Imp.Opcode.shr{}}, Pi.Pc.op{Imp.Opcode.wrap{}}, Pi.Pc.i32{1}, Pi.Pc.op{Imp.Opcode.and32{}}, Pi.Pc.if{[Pi.Pc.code{Imp.Ins.put(i, U32.from_nat(l), Pi.Here(t, w, p)), 4n}], [Pi.Pc.save{}, Pi.Pc.i64{0, 2}]}], Fi.Cls.r(z), Fi.Cls.o(z), late, t, w, p, [na, Byt.z.put(i, l, t, w, p)], Fi.ctx(z, late, l, m, t, w, p, g, o, cs), L.P{L.C{13n}, L.P{L.V{0n}, L.P{L.V{3n}, L.V{4n}}}}, (En.real(t1, na, l, z, m, t, w, g, o, ha), (K.le.refl(Byt.z.put(i, l, t, w, p)), (Unit{}, Unit{}))), {==}), {==})))))), L.le([Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.r(late, z), na, x, Fi.Load(bs)], Nil{}, L.P{L.P{L.C{13n}, L.P{L.V{2n}, L.V{3n}}}, L.P{L.V{4n}, L.V{5n}}}, L.P{L.P{L.C{13n}, L.p.V6()}, L.V{5n}}, {==})))

def rfl(+rr: Fa.Flat, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +cs: Fi.Cells(late, l, p), +a: Fl.Atom, +na: Nat, +x: Nat, +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), +h: Fi.Fits(rr, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.test(a, v => Fa.Val.is_rfl(v), bs, u, v => rr, d => Fl.Code.rfl{a, d}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(14n, Fi.add.of3(late, z, na, x)), Fi.Load(bs))):
  +t2 = Pi.Here(t, w, p)
  +t1 = Ft.Wd(n, es, a)
  Fk.test.any(r => Fi.Fits(r, z, n, es, k, l, t, w, p, Nat.add(Nat.add(14n, Fi.add.of3(late, z, na, x)), Fi.Load(bs))), a, v => Fa.Val.is_rfl(v), bs, u, v => rr, d => Fl.Code.rfl{a, d}, Fi.stuck.fits(z, late, l, t, w, p, Fi.Load(bs), Nat.add(Nat.add(14n, Fi.add.of3(late, z, na, x)), Fi.Load(bs)), cs, L.le([Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.r(late, z), Fi.Load(bs), na, x], Nil{}, L.P{L.P{L.C{2n}, L.V{2n}}, L.V{3n}}, L.P{L.P{L.C{14n}, L.P{L.V{2n}, L.P{L.V{4n}, L.V{5n}}}}, L.V{3n}}, {==})), Fi.up(rr, z, n, es, k, l, t, w, p, Nat.add(x, Fi.Load(bs)), Nat.add(Nat.add(14n, Fi.add.of3(late, z, na, x)), Fi.Load(bs)), h, L.le([Fi.Late.r(late, z), na, x, Fi.Load(bs)], Nil{}, L.P{L.V{2n}, L.V{3n}}, L.P{L.P{L.C{14n}, L.p.V()}, L.V{3n}}, {==})),
    Fi.up(Fa.Flat.with(rr, d2 => Fl.Code.rfl{a, d2}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(14n, Nat.add(Fi.Late.r(late, z), na)), Nat.add(x, Fi.Load(bs))), Nat.add(Nat.add(14n, Fi.add.of3(late, z, na, x)), Fi.Load(bs)), St.with.fits(rr, d => Fl.Code.rfl{a, d}, z, late, n, es, k, l, n, es, k, l, t, w, p, p, Nat.add(14n, Nat.add(Fi.Late.r(late, z), na)), Nat.add(x, Fi.Load(bs)), h, cs, L.le([Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.r(late, z), na], Nil{}, L.P{L.C{2n}, L.V{2n}}, L.P{L.C{14n}, L.P{L.V{2n}, L.V{3n}}}, {==}), d => s => g => St.pre.fits(Sl.Code.gen(d, Sl.Env{n, es}, k, l), St.Pre.rfl{t1}, 0n, z, l, l, t, w, p, p, s, Nat.add(14n, Nat.add(Fi.Late.r(late, z), na)), Nat.add(x, Fi.Load(bs)), g, L.le([l], Nil{}, L.P{L.C{0n}, L.M{32n, L.V{0n}}}, L.M{32n, L.V{0n}}, {==}), i => Fi.top.first(Nt.Test.rfl{}, t1, Sl.Exp.any(), i, l), i => (+m = Fi.Top(i, l); +o = Fi.top.ge(i, l); Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(Byt.Z(Imp.Ins.put(St.Pre.ins(St.Pre.rfl{t1}, i), U32.from_nat(l), t2)), Fi.Gain(z, l, m)), Nat.add(Nat.add(14n, Nat.add(Fi.Late.r(late, z), na)), Nat.add(Byt.z.put(i, l, t, w, p), Fi.Gain(z, l, m)))), +g => L.le([Byt.Z(Imp.Ins.put(St.Pre.ins(St.Pre.rfl{t1}, i), U32.from_nat(l), t2)), Byt.z.put(i, l, t, w, p), Fi.Gain(z, l, m), Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.r(late, z), na], [L.F{L.V{0n}, L.P{L.C{14n}, L.P{L.V{5n}, L.P{L.V{6n}, L.V{1n}}}}}], L.P{L.V{0n}, L.V{2n}}, L.P{L.P{L.C{14n}, L.P{L.V{5n}, L.V{6n}}}, L.P{L.V{1n}, L.V{2n}}}, (Byt.nodes(Imp.Ins.put(Nt.Ins.if{Nt.Test.rfl{}, t1, Sl.Exp.any(), i, Sl.Ins.stuck()}, U32.from_nat(l), t2), Nat.add(14n, Nat.add(Fi.Late.r(late, z), Nat.add(na, Byt.z.put(i, l, t, w, p)))), [Pi.Pc.exp{t1, 3n}, Pi.Pc.word{Nt.Wd.rfl{}, 7n}, Pi.Pc.op{Imp.Opcode.eq{}}, Pi.Pc.if{[Pi.Pc.code{Imp.Ins.put(i, U32.from_nat(l), t2), 4n}], [Pi.Pc.save{}, Pi.Pc.i64{0, 2}]}], Fi.Cls.r(z), Fi.Cls.o(z), late, t, w, p, [na, Byt.z.put(i, l, t, w, p)], Fi.ctx(z, late, l, m, t, w, p, g, o, cs), L.P{L.C{14n}, L.P{L.V{0n}, L.P{L.V{3n}, L.V{4n}}}}, (En.real(t1, na, l, z, m, t, w, g, o, ha), ({==}, (K.le.refl(Byt.z.put(i, l, t, w, p)), (Unit{}, Unit{})))), {==}, {==}, {==}), {==})))))), L.le([Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.r(late, z), na, x, Fi.Load(bs)], Nil{}, L.P{L.P{L.C{14n}, L.P{L.V{2n}, L.V{3n}}}, L.P{L.V{4n}, L.V{5n}}}, L.P{L.P{L.C{14n}, L.p.V6()}, L.V{5n}}, {==})))

def open(kk: By.Know, s: Fa.Sym, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +cs: Fi.Cells(late, l, p), hs: En.Know.fits(kk, s, n, es, l, Fi.Cls.r(z)), +d: Cd.Code, +o: Fa.Place, +env: Fa.Env(), +kn: List<&2, By.Know>, +nk: Nat,
  c1: @+ka: By.Know -> @+kb: By.Know -> @+x: Fa.Sym -> @+y: Fa.Sym -> @f: En.Know.fits(ka, x, n, es, l, Fi.Cls.r(z)) -> @g: En.Know.fits(kb, y, n, es, l, Fi.Cls.r(z)) -> Fi.Fits(Fa.Code.flat(d, o, Te.push.push(env, x, y), n, bs, u), z, n, es, k, l, t, w, p, Nat.add(By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [ka, kb]), nk, late), Fi.Load(bs))),
  c2: Fi.Fits(Fa.Code.flat(d, o, Te3.push.push(env, n), 2n+n, bs, u), z, 2n+n, Con{Nt.Exp.loc{1n+l}, Con{Nt.Exp.loc{l}, es}}, k, 2n+l, t, w, 0n, Nat.add(By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z)), By.Know.loc(Fi.Cls.r(z))]), nk, False{}), Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.open(s, n, x => y => m => Fa.Code.flat(d, o, Te.push.push(env, x, y), m, bs, u)), z, n, es, k, l, t, w, p, Nat.add(By.Open.cost(kk, Fi.Cls.r(z), Fi.Cls.o(z), late, x => y => c => By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [x, y]), nk, c)), Fi.Load(bs))):
  match kk s:
    case By.Know.at{+x0} Fa.Sym.atom{Fl.Atom.loc{+i}}:
      (_, ha) = hs
      open.new(Fa.Code.flat(d, o, Te3.push.push(env, n), 2n+n, bs, u), z, late, n, es, k, l, t, w, p, bs, cs, Fl.Atom.loc{i}, x0, By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z)), By.Know.loc(Fi.Cls.r(z))]), nk, False{}), ha, c2)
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
      open.new(Fa.Code.flat(d, o, Te3.push.push(env, n), 2n+n, bs, u), z, late, n, es, k, l, t, w, p, bs, cs, Fl.Atom.imm{v0}, 8n, By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z)), By.Know.loc(Fi.Cls.r(z))]), nk, False{}), En.lab.imm(v0, hs), c2)
    case By.Know.lab{} Fa.Sym.list{_, _, _}:
      match hs:
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{+v0}}:
      open.new(Fa.Code.flat(d, o, Te3.push.push(env, n), 2n+n, bs, u), z, late, n, es, k, l, t, w, p, bs, cs, Fl.Atom.imm{v0}, 8n, By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z)), By.Know.loc(Fi.Cls.r(z))]), nk, False{}), (%Equal.sym(Fl.Val, v0, Fl.Val.nil{}, hs) : K.Yes(Nat.is_le(En.Imm(_), 8n)); {==} : K.Yes(Nat.is_le(En.Imm(v0), 8n))), c2)
    case By.Know.nil{} Fa.Sym.list{_, _, _}:
      match hs:
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match hs:
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.imm{+v0}}:
      open.new(Fa.Code.flat(d, o, Te3.push.push(env, n), 2n+n, bs, u), z, late, n, es, k, l, t, w, p, bs, cs, Fl.Atom.imm{v0}, 8n, By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z)), By.Know.loc(Fi.Cls.r(z))]), nk, False{}), hs, c2)
    case By.Know.imm{} Fa.Sym.list{_, _, _}:
      match hs:
# the components of a pair
def split(+rr: Fa.Flat, +z: Fi.Cls, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +bs: List<&2, Fl.Block>, +u: Nat, +q: Bool, +a: Fl.Atom, +na: Nat, +x: Nat, +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), +h: Fi.Fits(rr, z, 2n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Te2.load.loc(l), es}}, k, 1n+l, t, w, 0n, Nat.add(x, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.apart(a, bs, u, v => Fa.Flat.with(rr, d => Fa.Split.code(q, a, n, d))), z, n, es, k, l, t, w, 0n, Nat.add(Nat.add(Nat.add(46n, Nat.mul(5n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), x)), Fi.Load(bs))):
  +t21 = K.of_zero.of2(l)
  +t19: L.E = L.P{L.V{0n}, L.V{2n}}
  +t18: L.Hy = L.F{L.V{0n}, L.P{L.C{1n}, L.P{L.V{8n}, L.P{L.V{4n}, L.V{9n}}}}}
  +t13 = L.le([l], Nil{}, L.P{L.C{0n}, L.M{32n, L.V{0n}}}, L.m.P(), {==})
  +t12 = L.le([l], Nil{}, L.P{L.C{32n}, L.M{32n, L.V{0n}}}, L.m.P(), {==})
  +t11: L.E = L.P{L.C{46n}, L.M{5n, L.V{0n}}}
  +t20: L.E = L.P{L.P{t11, L.P{L.M{3n, L.V{4n}}, L.V{5n}}}, L.V{3n}}
  +t10 = Sl.Ins.stuck()
  +t9 = Sl.Test.first(True{})
  +t8: L.Hy = L.F{L.V{0n}, L.P{L.P{L.C{30n}, L.M{3n, L.V{5n}}}, L.P{L.V{10n}, L.P{L.M{3n, L.V{8n}}, L.P{L.V{4n}, L.V{9n}}}}}}
  +t7 = Sl.Test.first(False{})
  +t6 = K.le.of_zero(Nat.mul(24n, l))
  +t5: L.E = L.P{L.V{10n}, L.P{L.C{1n}, L.P{L.V{5n}, L.V{1n}}}}
  +t4 = Pi.Here(t, w, 0n)
  +t3: Sl.Env = Sl.Env{2n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Te2.load.loc(l), es}}}
  +t2: L.E = L.P{L.P{L.P{L.C{46n}, L.M{5n, L.V{5n}}}, L.M{3n, L.V{8n}}}, L.P{L.V{1n}, L.V{3n}}}
  +t1 = Ft.Wd(n, es, a)
  +t24: St.Pre = St.Pre.split{True{}, t1, l}
  +t23: St.Pre = St.Pre.pair{False{}, t1, l}
  +t22: St.Pre = St.Pre.split{False{}, t1, l}
  Fk.apart.any(r => Fi.Fits(r, z, n, es, k, l, t, w, 0n, Nat.add(Nat.add(Nat.add(46n, Nat.mul(5n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), x)), Fi.Load(bs))), a, bs, u, v => Fa.Flat.with(rr, d => Fa.Split.code(q, a, n, d)), Fi.stuck.fits(z, False{}, l, t, w, 0n, Fi.Load(bs), Nat.add(Nat.add(Nat.add(46n, Nat.mul(5n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), x)), Fi.Load(bs)), ({==}, t6), L.le([Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.o(z), Fi.Load(bs), na, x], [L.F{L.V{2n}, L.C{0n}}], L.P{L.P{L.C{2n}, L.V{2n}}, L.V{3n}}, t20, ({==}, {==}))),
    Fi.up(Fa.Flat.with(rr, d => Fa.Split.code(q, a, n, d)), z, n, es, k, l, t, w, 0n, Nat.add(add.of2(z, na), Nat.add(x, Fi.Load(bs))), Nat.add(Nat.add(Nat.add(46n, Nat.mul(5n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), x)), Fi.Load(bs)), St.with.fits(rr, d => Fa.Split.code(q, a, n, d), z, False{}, n, es, k, l, 2n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Te2.load.loc(l), es}}, k, 1n+l, t, w, 0n, 0n, add.of2(z, na), Nat.add(x, Fi.Load(bs)), h, ({==}, t6), L.le([Fi.Cls.r(z), Fi.Late.o(z), na], [L.F{L.V{1n}, L.C{0n}}], L.P{L.C{2n}, L.V{1n}}, L.P{t11, L.M{3n, L.V{2n}}}, ({==}, {==})), d => c => g => Sz.bool(Fa.Code.needs_pair(d, n, 8n), b => Fi.Gen.fits(Sl.Code.gen(Fa.Split.code.if(b, q, a, d), Sl.Env{n, es}, k, l), z, l, t, w, 0n, c, Nat.add(add.of2(z, na), Nat.add(x, Fi.Load(bs)))), Sz.bool(q, q2 => Fi.Gen.fits(Sl.Code.gen(Fa.Split.code.if(True{}, q2, a, d), Sl.Env{n, es}, k, l), z, l, t, w, 0n, c, Nat.add(add.of2(z, na), Nat.add(x, Fi.Load(bs)))), St.pre.fits(Sl.Code.gen(d, t3, k, 1n+l), St.Pre.pair{True{}, t1, l}, 0n, z, l, 1n+l, t, w, 0n, 0n, c, add.of2(z, na), Nat.add(x, Fi.Load(bs)), g, t13, i => Fi.top.first(t9, Nt.Exp.loc{l}, Sl.Exp.any(), i, 1n+l), i => (+m = Fi.Top(i, 1n+l); +o = Fi.top.ge(i, 1n+l); +t14 = K.trans.succ(l, m, o); Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(Byt.Z(Imp.Ins.put(St.Pre.ins(St.Pre.pair{True{}, t1, l}, i), U32.from_nat(l), t4)), Fi.Gain(z, l, m)), Nat.add(add.of2(z, na), Nat.add(Byt.Z(Pi.put.Here(i, l, t, w)), Fi.Gain(z, 1n+l, m)))), +g => L.le([Byt.Z(Imp.Ins.put(St.Pre.ins(St.Pre.pair{True{}, t1, l}, i), U32.from_nat(l), t4)), Byt.Z(Pi.put.Here(i, l, t, w)), Fi.Gain(z, l, m), Fi.Gain(z, 1n+l, m), Byt.Dx(l), Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.o(z), na, Byt.Z(Imp.Ins.put(Nt.Ins.if{t9, Nt.Exp.loc{l}, Sl.Exp.any(), i, t10}, U32.from_nat(1n+l), t4)), Fi.Late.o(z)], [t18, L.F{L.V{9n}, L.P{L.C{12n}, t5}}, L.F{L.V{10n}, L.C{0n}}, L.f.P4()], t19, t2, (Byt.let.of(Fi.Cls.r(z), Fi.Cls.o(z), False{}, l, t, w, 0n, t1, Nt.Ins.if{t9, Nt.Exp.loc{l}, Sl.Exp.any(), i, t10}, na, Fi.ctx(z, False{}, l, m, t, w, 0n, g, t14, ({==}, t6)), En.real(t1, na, l, z, m, t, w, g, t14, ha)), (Byt.first.dead(Fi.Cls.r(z), Fi.Cls.o(z), False{}, 1n+l, t, w, 0n, Nt.Exp.loc{l}, i, 1n+Fi.Cls.r(z), Fi.ctx(z, False{}, 1n+l, m, t, w, 0n, g, o, ({==}, t21)), St.loc.cheap(z, l, m, t, w, g, t14)), ({==}, (Fi.pay(z, l, m, t, w, g, t14), {==})))))))), St.pre.fits(Sl.Code.gen(d, t3, k, 1n+l), t23, 0n, z, l, 1n+l, t, w, 0n, 0n, c, add.of2(z, na), Nat.add(x, Fi.Load(bs)), g, t13, i => Fi.top.first(t7, Nt.Exp.loc{l}, Sl.Exp.any(), i, 1n+l), i => (+m = Fi.Top(i, 1n+l); +o = Fi.top.ge(i, 1n+l); +t15 = K.trans.succ(l, m, o); Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(Byt.Z(Imp.Ins.put(St.Pre.ins(t23, i), U32.from_nat(l), t4)), Fi.Gain(z, l, m)), Nat.add(add.of2(z, na), Nat.add(Byt.Z(Pi.put.Here(i, l, t, w)), Fi.Gain(z, 1n+l, m)))), +g => L.le([Byt.Z(Imp.Ins.put(St.Pre.ins(t23, i), U32.from_nat(l), t4)), Byt.Z(Pi.put.Here(i, l, t, w)), Fi.Gain(z, l, m), Fi.Gain(z, 1n+l, m), Byt.Dx(l), Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.o(z), na, Byt.Z(Imp.Ins.put(Nt.Ins.if{t7, Nt.Exp.loc{l}, Sl.Exp.any(), i, t10}, U32.from_nat(1n+l), t4)), Fi.Late.o(z)], [t18, L.F{L.V{9n}, L.P{L.C{15n}, t5}}, L.F{L.V{10n}, L.C{0n}}, L.f.P4()], t19, t2, (Byt.let.of(Fi.Cls.r(z), Fi.Cls.o(z), False{}, l, t, w, 0n, t1, Nt.Ins.if{t7, Nt.Exp.loc{l}, Sl.Exp.any(), i, t10}, na, Fi.ctx(z, False{}, l, m, t, w, 0n, g, t15, ({==}, t6)), En.real(t1, na, l, z, m, t, w, g, t15, ha)), (Byt.first.live(Fi.Cls.r(z), Fi.Cls.o(z), False{}, 1n+l, t, w, 0n, Nt.Exp.loc{l}, i, 1n+Fi.Cls.r(z), Fi.ctx(z, False{}, 1n+l, m, t, w, 0n, g, o, ({==}, t21)), St.loc.cheap(z, l, m, t, w, g, t15)), ({==}, (Fi.pay(z, l, m, t, w, g, t15), {==}))))))))), Sz.bool(q, q2 => Fi.Gen.fits(Sl.Code.gen(Fa.Split.code.if(False{}, q2, a, d), Sl.Env{n, es}, k, l), z, l, t, w, 0n, c, Nat.add(add.of2(z, na), Nat.add(x, Fi.Load(bs)))), St.pre.fits(Sl.Code.gen(d, t3, k, 1n+l), t24, 32n, z, l, 1n+l, t, w, 0n, 0n, c, add.of2(z, na), Nat.add(x, Fi.Load(bs)), g, t12, i => Fi.top.first(t9, Nt.Exp.loc{l}, Sl.Exp.any(), i, 1n+l), i => (+m = Fi.Top(i, 1n+l); +o = Fi.top.ge(i, 1n+l); +t16 = K.trans.succ(l, m, o); Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(Byt.Z(Imp.Ins.put(St.Pre.ins(t24, i), U32.from_nat(l), t4)), Fi.Gain(z, l, m)), Nat.add(add.of2(z, na), Nat.add(Byt.Z(Pi.put.Here(i, l, t, w)), Fi.Gain(z, 1n+l, m)))), +g => L.le([Byt.Z(Imp.Ins.put(St.Pre.ins(t24, i), U32.from_nat(l), t4)), Byt.Z(Pi.put.Here(i, l, t, w)), Fi.Gain(z, l, m), Fi.Gain(z, 1n+l, m), Byt.Dx(l), Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.o(z), na, Byt.Z(Imp.Ins.put(Nt.Ins.if{t9, Nt.Exp.loc{l}, Sl.Exp.any(), i, t10}, U32.from_nat(1n+l), t4)), Fi.Late.o(z)], [t8, L.F{L.V{9n}, L.P{L.C{12n}, t5}}, L.W{2n, L.V{10n}, L.C{0n}}, L.f.P4()], t19, t2, (Byt.pair.of(Fi.Cls.r(z), Fi.Cls.o(z), l, t, w, t1, Nt.Ins.if{t9, Nt.Exp.loc{l}, Sl.Exp.any(), i, t10}, na, Fi.ctx(z, False{}, l, m, t, w, 0n, g, t16, ({==}, t6)), En.real(t1, na, l, z, m, t, w, g, t16, ha)), (Byt.first.dead(Fi.Cls.r(z), Fi.Cls.o(z), False{}, 1n+l, t, w, 0n, Nt.Exp.loc{l}, i, 1n+Fi.Cls.r(z), Fi.ctx(z, False{}, 1n+l, m, t, w, 0n, g, o, ({==}, t21)), St.loc.cheap(z, l, m, t, w, g, t16)), ({==}, (Fi.pay(z, l, m, t, w, g, t16), {==})))))))), St.pre.fits(Sl.Code.gen(d, t3, k, 1n+l), t22, 32n, z, l, 1n+l, t, w, 0n, 0n, c, add.of2(z, na), Nat.add(x, Fi.Load(bs)), g, t12, i => Fi.top.first(t7, Nt.Exp.loc{l}, Sl.Exp.any(), i, 1n+l), i => (+m = Fi.Top(i, 1n+l); +o = Fi.top.ge(i, 1n+l); +t17 = K.trans.succ(l, m, o); Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(Byt.Z(Imp.Ins.put(St.Pre.ins(t22, i), U32.from_nat(l), t4)), Fi.Gain(z, l, m)), Nat.add(add.of2(z, na), Nat.add(Byt.Z(Pi.put.Here(i, l, t, w)), Fi.Gain(z, 1n+l, m)))), +g => L.le([Byt.Z(Imp.Ins.put(St.Pre.ins(t22, i), U32.from_nat(l), t4)), Byt.Z(Pi.put.Here(i, l, t, w)), Fi.Gain(z, l, m), Fi.Gain(z, 1n+l, m), Byt.Dx(l), Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.o(z), na, Byt.Z(Imp.Ins.put(Nt.Ins.if{t7, Nt.Exp.loc{l}, Sl.Exp.any(), i, t10}, U32.from_nat(1n+l), t4)), Fi.Late.o(z)], [t8, L.F{L.V{9n}, L.P{L.C{15n}, t5}}, L.W{2n, L.V{10n}, L.C{0n}}, L.f.P4()], t19, t2, (Byt.pair.of(Fi.Cls.r(z), Fi.Cls.o(z), l, t, w, t1, Nt.Ins.if{t7, Nt.Exp.loc{l}, Sl.Exp.any(), i, t10}, na, Fi.ctx(z, False{}, l, m, t, w, 0n, g, t17, ({==}, t6)), En.real(t1, na, l, z, m, t, w, g, t17, ha)), (Byt.first.live(Fi.Cls.r(z), Fi.Cls.o(z), False{}, 1n+l, t, w, 0n, Nt.Exp.loc{l}, i, 1n+Fi.Cls.r(z), Fi.ctx(z, False{}, 1n+l, m, t, w, 0n, g, o, ({==}, t21)), St.loc.cheap(z, l, m, t, w, g, t17)), ({==}, (Fi.pay(z, l, m, t, w, g, t17), {==}))))))))))), L.le([Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.o(z), Fi.Load(bs), na, x], Nil{}, L.P{L.P{t11, L.M{3n, L.V{4n}}}, L.P{L.V{5n}, L.V{3n}}}, t20, {==})))

def unpair(+rr: Fa.Flat, +z: Fi.Cls, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +bs: List<&2, Fl.Block>, +u: Nat, +a: Fl.Atom, +na: Nat, +x: Nat, +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), +h: Fi.Fits(rr, z, 3n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Te2.load.loc(l), Con{Nt.Exp.loc{1n+l}, es}}}, k, 2n+l, t, w, 0n, Nat.add(x, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.apart(a, bs, u, v => Fa.Flat.with(rr, d => Fl.Code.unpair{a, d})), z, n, es, k, l, t, w, 0n, Nat.add(Nat.add(Nat.add(58n, Nat.mul(6n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), x)), Fi.Load(bs))):
  +t5 = Ft.Wd(n, es, a)
  +t4 = K.le.of_zero(Nat.mul(24n, l))
  +t3: L.E = L.P{L.C{58n}, L.M{6n, L.V{0n}}}
  +t6: L.E = L.P{L.P{t3, L.P{L.M{3n, L.V{4n}}, L.V{5n}}}, L.V{3n}}
  +t2 = Pi.Here(t, w, 0n)
  Fk.apart.any(r => Fi.Fits(r, z, n, es, k, l, t, w, 0n, Nat.add(Nat.add(Nat.add(58n, Nat.mul(6n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), x)), Fi.Load(bs))), a, bs, u, v => Fa.Flat.with(rr, d => Fl.Code.unpair{a, d}), Fi.stuck.fits(z, False{}, l, t, w, 0n, Fi.Load(bs), Nat.add(Nat.add(Nat.add(58n, Nat.mul(6n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), x)), Fi.Load(bs)), ({==}, t4), L.le([Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.o(z), Fi.Load(bs), na, x], [L.F{L.V{2n}, L.C{0n}}], L.P{L.P{L.C{2n}, L.V{2n}}, L.V{3n}}, t6, ({==}, {==}))),
    Fi.up(Fa.Flat.with(rr, d => Fl.Code.unpair{a, d}), z, n, es, k, l, t, w, 0n, Nat.add(Nat.add(Nat.add(58n, Nat.mul(6n, Fi.Cls.r(z))), Nat.mul(3n, na)), Nat.add(x, Fi.Load(bs))), Nat.add(Nat.add(Nat.add(58n, Nat.mul(6n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), x)), Fi.Load(bs)), St.with.fits(rr, d => Fl.Code.unpair{a, d}, z, False{}, n, es, k, l, 3n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Te2.load.loc(l), Con{Nt.Exp.loc{1n+l}, es}}}, k, 2n+l, t, w, 0n, 0n, Nat.add(Nat.add(58n, Nat.mul(6n, Fi.Cls.r(z))), Nat.mul(3n, na)), Nat.add(x, Fi.Load(bs)), h, ({==}, t4), L.le([Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.o(z), na], [L.F{L.V{2n}, L.C{0n}}], L.P{L.C{2n}, L.V{2n}}, L.P{t3, L.M{3n, L.V{3n}}}, ({==}, {==})), d => s => g => St.pre.fits(Sl.Code.gen(d, Sl.Env{3n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Te2.load.loc(l), Con{Nt.Exp.loc{1n+l}, es}}}}, k, 2n+l), St.Pre.unpair{t5, l}, 32n, z, l, 2n+l, t, w, 0n, 0n, s, Nat.add(Nat.add(58n, Nat.mul(6n, Fi.Cls.r(z))), Nat.mul(3n, na)), Nat.add(x, Fi.Load(bs)), g, L.le([l], Nil{}, L.P{L.C{32n}, L.M{32n, L.V{0n}}}, L.M{32n, L.P{L.C{2n}, L.V{0n}}}, {==}), i => {==}, i => (+m = Fi.Top(i, 2n+l); +o = Fi.top.ge(i, 2n+l); +t7 = K.le.trans(1n+l, 2n+l, m, K.succ.refl(l), o); +t1 = K.le.trans(l, 2n+l, m, K.succ.succ(l), o); Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(Byt.Z(Imp.Ins.put(St.Pre.ins(St.Pre.unpair{t5, l}, i), U32.from_nat(l), t2)), Fi.Gain(z, l, m)), Nat.add(Nat.add(Nat.add(58n, Nat.mul(6n, Fi.Cls.r(z))), Nat.mul(3n, na)), Nat.add(Byt.Z(Imp.Ins.put(i, U32.from_nat(2n+l), t2)), Fi.Gain(z, 2n+l, m)))), +g => L.le([Byt.Z(Imp.Ins.put(St.Pre.ins(St.Pre.unpair{t5, l}, i), U32.from_nat(l), t2)), Byt.Z(Imp.Ins.put(i, U32.from_nat(2n+l), t2)), Fi.Gain(z, l, m), Fi.Gain(z, 1n+l, m), Fi.Gain(z, 2n+l, m), Byt.Dx(l), Byt.Dx(1n+l), Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.o(z), na, Byt.Z(Imp.Ins.put(Te4.let.flag(l, i), U32.from_nat(1n+l), t2)), Fi.Late.o(z)], [L.F{L.V{0n}, L.P{L.P{L.C{30n}, L.M{3n, L.V{7n}}}, L.P{L.V{12n}, L.P{L.M{3n, L.V{10n}}, L.P{L.V{5n}, L.V{11n}}}}}}, L.F{L.V{11n}, L.P{L.C{27n}, L.P{L.C{1n}, L.P{L.V{7n}, L.P{L.V{6n}, L.V{1n}}}}}}, L.F{L.V{12n}, L.C{0n}}, L.F{L.P{L.P{L.C{1n}, L.V{5n}}, L.V{2n}}, L.P{L.P{L.C{1n}, L.V{7n}}, L.V{3n}}}, L.F{L.P{L.P{L.C{1n}, L.V{6n}}, L.V{3n}}, L.P{L.P{L.C{1n}, L.V{7n}}, L.V{4n}}}], L.P{L.V{0n}, L.V{2n}}, L.P{L.P{L.P{L.C{58n}, L.M{6n, L.V{7n}}}, L.M{3n, L.V{10n}}}, L.P{L.V{1n}, L.V{4n}}}, (Byt.pair.of(Fi.Cls.r(z), Fi.Cls.o(z), l, t, w, t5, Te4.let.flag(l, i), na, Fi.ctx(z, False{}, l, m, t, w, 0n, g, t1, ({==}, t4)), En.real(t5, na, l, z, m, t, w, g, t1, ha)), (Byt.node([Pi.Pc.exp{Nt.Exp.loc{l}, 3n}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Imp.Opcode.shr{}}, Pi.Pc.i64{0, 6}, Pi.Pc.op{Imp.Opcode.eq{}}, Pi.Pc.if{[Pi.Pc.word{Te2.lab.quan3(), 8n}], [Pi.Pc.word{Te2.lab.quan2(), 8n}]}, Pi.Pc.bind{1n+l, 4n}, Pi.Pc.code{Imp.Ins.put(i, U32.from_nat(1n+1n+l), t2), 5n}], Fi.Cls.r(z), Fi.Cls.o(z), False{}, t, w, 0n, [(1n+Fi.Cls.r(z)), Byt.Dx(1n+l), Byt.Z(Imp.Ins.put(i, U32.from_nat(1n+1n+l), t2))], Fi.ctx(z, False{}, 1n+l, m, t, w, 0n, g, t7, ({==}, K.of_zero.of2(l))), L.P{L.C{27n}, L.p.V2()}, (St.loc.cheap(z, l, m, t, w, g, t1), (({==}, Unit{}), (({==}, Unit{}), ({==}, K.le.refl(Byt.Z(Imp.Ins.put(i, U32.from_nat(1n+1n+l), t2))))))), {==}), ({==}, (Fi.pay(z, l, m, t, w, g, t1), (Fi.pay(z, 1n+l, m, t, w, g, t7), {==})))))))))), L.le([Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.o(z), Fi.Load(bs), na, x], Nil{}, L.P{L.P{t3, L.M{3n, L.V{4n}}}, L.P{L.V{5n}, L.V{3n}}}, t6, {==})))

# the name of an array pays what its test and its fields cost more
def Tree.sub(t: Sl.Tree, u: Sl.Tree) -> Data:
  match t u:
    case Sl.Tree.none{} _:
      Unit
    case _ Sl.Tree.none{}:
      Empty
    case _ _:
      Unit

def sub.none(u: Sl.Tree) -> Tree.sub(Sl.Tree.none{}, u):
  match u:
    case Sl.Tree.none{}:
      Unit{}
    case Sl.Tree.leaf{}:
      Unit{}
    case Sl.Tree.node{}:
      Unit{}

def sub.of(+j: List<&2, Word(8n)>, r: Nat) -> Tree.sub(Sl.Tree.of(j, r), Sl.Tree.named(j)):
  match r:
    case 0n:
      sub.none(Sl.Tree.named(j))
    case 1n:
      {\{True: _ => Unit{}; \{False: \{True: Unit{}; \{False: Unit{}; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> Tree.sub(Sl.Tree.if(a2, Sl.Tree.leaf{}), Sl.Tree.or(Sl.Tree.if(a2, Sl.Tree.leaf{}), Sl.Tree.if(b2, Sl.Tree.node{})))}(Te2.same.leaf(j), Te2.same.node(j))
    case 2n:
      {\{True: \{True: Unit{}; \{False: Unit{}; \{}}}; \{False: \{True: Unit{}; \{False: Unit{}; \{}}}; \{}}} : @a3: Bool -> @b3: Bool -> Tree.sub(Sl.Tree.if(b3, Sl.Tree.node{}), Sl.Tree.or(Sl.Tree.if(a3, Sl.Tree.leaf{}), Sl.Tree.if(b3, Sl.Tree.node{})))}(Te2.same.leaf(j), Te2.same.node(j))
    case 3n+_:
      sub.none(Sl.Tree.named(j))

# x: what the fields cost, when they are not those of an array
def tree.pays(t: Sl.Tree, u: Sl.Tree, +f: Sl.Fields, +n: Nat, +r: Nat, +h: K.Yes(Nat.is_le(r, 5n)), g: Tree.sub(t, u)) -> K.Yes(Nat.is_le(Nat.add(Nat.mul(2n, Ca.Seen(u, r)), Ca.Arm.cost(t, f, n, r)), Nat.add(Ca.Lets(f, n, r), By.Tree.cost(u)))):
  match t u:
    case Sl.Tree.none{} Sl.Tree.none{}:
      L.le([r, Ca.Lets(f, n, r)], Nil{}, L.P{L.C{0n}, L.V{1n}}, L.P{L.V{1n}, L.C{0n}}, {==})
    case Sl.Tree.none{} Sl.Tree.leaf{}:
      L.le([r, Ca.Lets(f, n, r)], [L.W{24n, L.V{0n}, L.C{5n}}], L.P{L.M{2n, L.P{L.C{100n}, L.M{3n, L.V{0n}}}}, L.V{1n}}, L.P{L.V{1n}, L.C{1000n}}, (h, {==}))
    case Sl.Tree.none{} Sl.Tree.node{}:
      L.le([r, Ca.Lets(f, n, r)], [L.W{24n, L.V{0n}, L.C{5n}}], L.P{L.M{2n, L.P{L.C{100n}, L.M{3n, L.V{0n}}}}, L.V{1n}}, L.P{L.V{1n}, L.C{1000n}}, (h, {==}))
    case Sl.Tree.leaf{} Sl.Tree.none{}:
      match g:
    case Sl.Tree.leaf{} Sl.Tree.leaf{}:
      L.le([r, Ca.Lets(f, n, r)], [L.W{24n, L.V{0n}, L.C{5n}}], L.P{L.M{2n, L.P{L.C{100n}, L.M{3n, L.V{0n}}}}, L.P{L.C{120n}, L.M{18n, L.V{0n}}}}, L.P{L.V{1n}, L.C{1000n}}, (h, {==}))
    case Sl.Tree.leaf{} Sl.Tree.node{}:
      L.le([r, Ca.Lets(f, n, r)], [L.W{24n, L.V{0n}, L.C{5n}}], L.P{L.M{2n, L.P{L.C{100n}, L.M{3n, L.V{0n}}}}, L.P{L.C{120n}, L.M{18n, L.V{0n}}}}, L.P{L.V{1n}, L.C{1000n}}, (h, {==}))
    case Sl.Tree.node{} Sl.Tree.none{}:
      match g:
    case Sl.Tree.node{} Sl.Tree.leaf{}:
      L.le([r, Ca.Lets(f, n, r)], [L.W{24n, L.V{0n}, L.C{5n}}], L.P{L.M{2n, L.P{L.C{100n}, L.M{3n, L.V{0n}}}}, L.P{L.C{120n}, L.M{18n, L.V{0n}}}}, L.P{L.V{1n}, L.C{1000n}}, (h, {==}))
    case Sl.Tree.node{} Sl.Tree.node{}:
      L.le([r, Ca.Lets(f, n, r)], [L.W{24n, L.V{0n}, L.C{5n}}], L.P{L.M{2n, L.P{L.C{100n}, L.M{3n, L.V{0n}}}}, L.P{L.C{120n}, L.M{18n, L.V{0n}}}}, L.P{L.V{1n}, L.C{1000n}}, (h, {==}))

# a constructor with r fields, and any other value
def ctor(rh: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, +z: Fi.Cls, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +bs: List<&2, Fl.Block>, +u: Nat, +a: Fl.Atom, +j: List<&2, Word(8n)>, +r: Nat, +na: Nat, +x: Nat, +y: Nat, +few: Lt(r, 16n), +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)), +hh: Fi.Fits(rh, z, Nat.add(r, 1n+n), Ca.Arm.es(Ca.Arm.f(j, r), r, l, es), k, Ca.Arm.l(Ca.Arm.f(j, r), r, l), t, w, 0n, Nat.add(x, Fi.Load(bs))),
  go: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Fi.Fits(next(bs2, u2), z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, 0n, Nat.add(y, Fi.Load(bs2)))) ->
  Fi.Fits(Fa.Flat.apart(a, bs, u, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.norm{a, Te.arm.loc(n, j, r, ch, cm)})), z, n, es, k, l, t, w, 0n, add.cost(z, na, j, r, x, y, bs)):
  +t1: L.E = L.P{L.C{96n}, L.M{10n, L.V{0n}}}
  Fk.apart.any(r0 => Fi.Fits(r0, z, n, es, k, l, t, w, 0n, add.cost(z, na, j, r, x, y, bs)), a, bs, u, v => Fa.Flat.or(rh, next, ch => cm => Fl.Code.norm{a, Te.arm.loc(n, j, r, ch, cm)}), Fi.stuck.fits(z, False{}, l, t, w, 0n, Fi.Load(bs), add.cost(z, na, j, r, x, y, bs), ({==}, K.le.of_zero(Nat.mul(24n, l))), L.le([Fi.Cls.r(z), Fi.Late.o(z), Fi.Load(bs), na, Nat.add(By.Fields.cost(Nt.Special.of(j), r, Fi.Cls.r(z)), By.cost.named(j)), x, y], [L.F{L.V{1n}, L.C{0n}}], L.P{L.P{L.C{2n}, L.V{1n}}, L.V{2n}}, L.P{L.P{t1, L.P{L.M{3n, L.V{3n}}, L.p.V5()}}, L.V{2n}}, ({==}, {==}))),
    Ca.case.fits(rh, next, z, n, es, k, l, t, w, a, j, r, na, add.cost(z, na, j, r, x, y, bs), Nat.add(x, Fi.Load(bs)), y, (%Equal.sym(Nat, By.Fields.cost(Nt.Special.of(j), r, Fi.Cls.r(z)), Ca.Lets(Te2.of.of(j), r, Fi.Cls.r(z)), Ca.lets.cost(Nt.Special.of(j), r, Fi.Cls.r(z))) : K.Yes(Nat.is_le(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(96n, Nat.mul(10n, Fi.Cls.r(z))), Nat.mul(3n, na)), Nat.mul(2n, Ca.Seen(Sl.Tree.named(j), Fi.Cls.r(z)))), Ca.Arm.cost(Sl.Tree.of(j, r), Te2.of.of(j), r, Fi.Cls.r(z))), Nat.add(Nat.add(x, Fi.Load(bs)), y)), Nat.add(Nat.add(Nat.add(96n, Nat.mul(10n, Fi.Cls.r(z))), Nat.add(Nat.mul(3n, na), Nat.add(Nat.add(_, By.cost.named(j)), Nat.add(x, y)))), Fi.Load(bs)))); L.le([Fi.Cls.r(z), na, Ca.Seen(Sl.Tree.named(j), Fi.Cls.r(z)), Ca.Arm.cost(Sl.Tree.of(j, r), Te2.of.of(j), r, Fi.Cls.r(z)), Ca.Lets(Te2.of.of(j), r, Fi.Cls.r(z)), By.cost.named(j), x, Fi.Load(bs), y], [L.F{L.P{L.M{2n, L.V{2n}}, L.V{3n}}, L.P{L.V{4n}, L.V{5n}}}], L.P{L.P{L.P{L.P{t1, L.M{3n, L.V{1n}}}, L.M{2n, L.V{2n}}}, L.V{3n}}, L.P{L.P{L.V{6n}, L.V{7n}}, L.V{8n}}}, L.P{L.P{t1, L.P{L.M{3n, L.V{1n}}, L.P{L.P{L.V{4n}, L.V{5n}}, L.P{L.V{6n}, L.V{8n}}}}}, L.V{7n}}, (tree.pays(Sl.Tree.of(j, r), Sl.Tree.named(j), Te2.of.of(j), r, Fi.Cls.r(z), {\{Fi.Cls.small: {==}; \{Fi.Cls.mid: {==}; \{Fi.Cls.large: {==}; \{}}}} : @z2: Fi.Cls -> K.Yes(Nat.is_le(Fi.Cls.r(z2), 5n))}(z), sub.of(j, r)), {==}))), few, ha, hh, go))
