# Link: the room for a new cell
# =============================
#
# View: what the local for the register hp says of the address of the next cell.

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/memstep.bend as Ms
import ./nums.bend as Nu
import ./rel.bend as Re
import ./compare.bend as Cm
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./sim_op.bend as Op
import ./sim_read.bend as Sr
import ../../../../Book/impl.bend as Bk
import ./new_args.bend as Ar
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/arith.bend as A1
import ../../../../Shared/proofs/lin.bend as L
import ../../../../Shared/proofs/bools.bend as Bo

# Numbers
# -------

# the room of a memory, as Native counts it

# the first word of the new cell is in the memory
def first.has(us: Sa.Wds(), +y: Nt.Cell, +i: Nat, +a: Nat, +pages: Nat, ft: K.Yes(Nt.Cell.fits(y, Sa.Len(us), us)), bd: Sa.Yes.words(us, i, a, pages)) -> A.Has(pages, Nat.add(i, a)):
  match us:
    case Nil{}:
      K.ff(A.Has(pages, Nat.add(i, a)), {\{Nt.Cell.ctor: _ => +m0 => h2 => K.and.r(Nat.is_eq(m0, 0n), False{}, K.and.l(Nat.is_eq(m0, 0n) && False{}, True{}, K.and.l(Nat.is_eq(m0, 0n) && False{} && True{}, True{}, h2))); \{Nt.Cell.pair: \{Bk.Quan.Q0: h2 => h2; \{Bk.Quan.Q1: h2 => h2; \{Bk.Quan.Q2: h2 => h2; \{}}}}; \{Nt.Cell.con: h2 => h2; \{Nt.Cell.fun: h2 => h2; \{Nt.Cell.exp: h2 => h2; \{Nt.Cell.frame: h2 => h2; \{}}}}}}} : @y2: Nt.Cell -> @h2: K.Yes(Nt.Cell.fits(y2, 0n, Nil{})) -> K.Yes(False{})}(y, ft))
    case Con{_, +ur}:
      A1.lt.back(Sa.Len(ur), Nat.add(i, a), A.Pages.words(pages), bd)

# what the local for the register hp says: the address a is in it, and the register is at the
# address b, i words after a
def View(+j: U32, +k0: U32, +b: Nat, +ls: Pc.Values()) -> Data:
  Sigma<&2, &2, Nat, i => Sigma<&2, &2, Nat, a => K.P2({Nat.add(i, a) == b : Nat}, K.P2({k0 == Ar.Off(i) : U32}, K.P2(Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), K.P2(K.Yes(N.fits(32n, a)), K.Yes(Nat.is_lt(0n, a))))))>>

def view.at(+a: Nat, +ls: Pc.Values(), +j: U32, -n: Nu.Nums, +hi: U32, +lo: U32, +e: Sa.At(ls, U32.to_nat(j), Ps.Value(hi, lo)), r: Re.Is(n, Nt.Wd.adr{a}, hi, lo)) -> K.P2(Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), K.Yes(N.fits(32n, a))):
  (+ok, q) = r
  (eh, el) = q
  ((%eh : Sa.At(ls, U32.to_nat(j), Ps.Value(_, Op.Al(a))); %el : Sa.At(ls, U32.to_nat(j), Ps.Value(hi, _)); e : Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a)))), Cm.adr.fits(a, n, ok))

def adr.of(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.adr{a}:
      a
    case _:
      0n

def first(-a: Nat, -ls: Pc.Values(), -j: U32, h: K.P2(Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), K.Yes(N.fits(32n, a))), p: K.Yes(Nat.is_lt(0n, a))) -> K.P2(Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), K.P2(K.Yes(N.fits(32n, a)), K.Yes(Nat.is_lt(0n, a)))):
  (x, y) = h
  (x, (y, p))

def view(i: Nat, +j: U32, +k0: U32, +b: Nat, +ls: Pc.Values(), -n: Nu.Nums, +ek: {k0 == Ar.Off(i) : U32}, +pb: K.Yes(Nat.is_lt(0n, b)), h: Sa.Hold.of(i, Nt.Wd.adr{b}, U32.to_nat(j), ls, n)) -> View(j, k0, b, ls):
  match i:
    case 0n:
      (+hi, h1) = h
      (+lo, h2) = h1
      (+e, r) = h2
      (0n, (b, ({==}, (ek, first(b, ls, j, view.at(b, ls, j, n, hi, lo, e, r), pb)))))
    case 1n++q:
      (+a, h1) = h
      (h2, h3) = h1
      (e1, h4) = h2
      (_, pa) = h4
      (+hi, k1) = h3
      (+lo, k2) = k1
      (+e, r) = k2
      (1n+q, (a, (Equal.sym(Nat, b, Nat.add(1n+q, a), (%e1 : {adr.of(Nt.Wd.adr{b}) == adr.of(_) : Nat}; {==})), (ek, first(a, ls, j, view.at(a, ls, j, n, hi, lo, e, r), pa)))))

# what the global has, when the local has all of the register
def regs.when(-j: U32, -k0: U32, -g: Nt.Wd, -rest: Sa.Wds(), -x: Sx.Wasm.Value, -us: Pc.Values(), -ls: Pc.Values(), -n: Nu.Nums, h: Sa.Regs(Em.Hp.local{j, k0}, Con{g, rest}, Con{x, us}, ls, n)) -> L.When(U32.is_zero(k0), Sa.At(ls, U32.to_nat(j), x)):
  (a, _) = h
  (b, _) = a
  b
