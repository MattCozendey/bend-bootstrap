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
import ./new_mem.bend as Nm
import ./new_args.bend as Ar
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/split.bend as By

# Numbers
# -------

# the room of a memory, as Native counts it
def words.same(+pages: Nat) -> {Nat.mul(pages, Nt.Page.words()) == A.Pages.words(pages) : Nat}:
  {==}

# the first word of the new cell is in the memory
def first.has(us: Sa.Wds(), +y: Nt.Cell, +i: Nat, +a: Nat, +pages: Nat, ft: {Nt.Cell.fits(y, Sa.Len(us), us) == True{} : Bool}, bd: {Nat.is_le(Nat.add(Sa.Len(us), Nat.add(i, a)), A.Pages.words(pages)) == True{} : Bool}) -> A.Has(pages, Nat.add(i, a)):
  match us:
    case Nil{}:
      K.ff(A.Has(pages, Nat.add(i, a)), {\{Nt.Cell.ctor: _ => +m0 => h2 => K.and.r(Nat.is_eq(m0, 0n), False{}, K.and.l(Nat.is_eq(m0, 0n) && False{}, True{}, K.and.l(Nat.is_eq(m0, 0n) && False{} && True{}, True{}, h2))); \{Nt.Cell.pair: \{Bk.Quan.Q0: h2 => h2; \{Bk.Quan.Q1: h2 => h2; \{Bk.Quan.Q2: h2 => h2; \{}}}}; \{Nt.Cell.con: h2 => h2; \{Nt.Cell.fun: h2 => h2; \{Nt.Cell.exp: h2 => h2; \{Nt.Cell.frame: h2 => h2; \{}}}}}}} : @y2: Nt.Cell -> @h2: {Nt.Cell.fits(y2, 0n, Nil{}) == True{} : Bool} -> {False{} == True{} : Bool}}(y, ft))
    case Con{_, +ur}:
      Nm.bound.has(Sa.Len(ur), i, a, pages, bd)

# what the local for the register hp says: the address a is in it, and the register is at the
# address b, i words after a
def View(+j: U32, +k0: U32, +b: Nat, +ls: Pc.Values()) -> Data:
  Sigma<&2, &2, Nat, i => Sigma<&2, &2, Nat, a => K.P2({Nat.add(i, a) == b : Nat}, K.P2({k0 == Ar.Off(i) : U32}, K.P2(Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), K.P2({N.fits(32n, a) == True{} : Bool}, {Nat.is_lt(0n, a) == True{} : Bool}))))>>

def view.at(+a: Nat, +ls: Pc.Values(), +j: U32, -n: Nu.Nums, +hi: U32, +lo: U32, +e: Sa.At(ls, U32.to_nat(j), Ps.Value(hi, lo)), r: Re.Is(n, Nt.Wd.adr{a}, hi, lo)) -> K.P2(Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), {N.fits(32n, a) == True{} : Bool}):
  (+ok, q) = r
  (eh, el) = q
  ((%eh : Sa.At(ls, U32.to_nat(j), Ps.Value(_, Op.Al(a))); %el : Sa.At(ls, U32.to_nat(j), Ps.Value(hi, _)); e : Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a)))), Cm.adr.fits(a, n, ok))

def adr.of(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.adr{a}:
      a
    case _:
      0n

def first(-a: Nat, -ls: Pc.Values(), -j: U32, h: K.P2(Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), {N.fits(32n, a) == True{} : Bool}), p: {Nat.is_lt(0n, a) == True{} : Bool}) -> K.P2(Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), K.P2({N.fits(32n, a) == True{} : Bool}, {Nat.is_lt(0n, a) == True{} : Bool})):
  (x, y) = h
  (x, (y, p))

def view(i: Nat, +j: U32, +k0: U32, +b: Nat, +ls: Pc.Values(), -n: Nu.Nums, +ek: {k0 == Ar.Off(i) : U32}, +pb: {Nat.is_lt(0n, b) == True{} : Bool}, h: Sa.Hold.of(i, Nt.Wd.adr{b}, U32.to_nat(j), ls, n)) -> View(j, k0, b, ls):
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
      (1n+q, (a, (Equal.sym(Nat, b, Nat.add(1n+q, a), Equal.cong(Nt.Wd, Nat, w => adr.of(w), Nt.Wd.adr{b}, Nt.Wd.adr{Nat.add(1n+q, a)}, e1)), (ek, first(a, ls, j, view.at(a, ls, j, n, hi, lo, e, r), pa)))))

# what the global has, when the local has all of the register
def regs.when(-j: U32, -k0: U32, -g: Nt.Wd, -rest: Sa.Wds(), -x: Sx.Wasm.Value, -us: Pc.Values(), -ls: Pc.Values(), -n: Nu.Nums, h: Sa.Regs(Em.Hp.local{j, k0}, Con{g, rest}, Con{x, us}, ls, n)) -> Sa.When(U32.is_zero(k0), Sa.At(ls, U32.to_nat(j), x)):
  (a, _) = h
  (b, _) = a
  b

# the register after the new cell of c words
def hold.next(+j: U32, +k0: U32, +c: Nat, +l: Nat, +i: Nat, +a: Nat, +pages: Nat, +ls: Pc.Values(), -x: Sx.Wasm.Value, -n: Nu.Nums, +few: A.Few(pages), +ec: {l == c : Nat}, +ek: {k0 == Ar.Off(i) : U32}, +at: Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), +fa: {N.fits(32n, a) == True{} : Bool}, +pa: {Nat.is_lt(0n, a) == True{} : Bool},
  +bd: {Nat.is_le(Nat.add(c, Nat.add(i, a)), A.Pages.words(pages)) == True{} : Bool}, hw: Sa.When(U32.is_zero(k0), Sa.At(ls, U32.to_nat(j), x))) -> Sa.Hold(Em.Hp.past(Em.Hp.local{j, k0}, l), Nt.Wd.adr{Nat.add(c, Nat.add(i, a))}, x, ls, n):
  +q = Nat.add(c, i)
  +eq = {K.add.assoc(c, i, a) : {Nat.add(Nat.add(c, i), a) == Nat.add(c, Nat.add(i, a)) : Nat}}
  +be = {(%Equal.sym(Nat, Nat.add(q, a), Nat.add(c, Nat.add(i, a)), eq) : {Nat.is_le(_, A.Pages.words(pages)) == True{} : Bool}; bd : {Nat.is_le(Nat.add(q, a), A.Pages.words(pages)) == True{} : Bool}) : {Nat.is_le(Nat.add(q, a), A.Pages.words(pages)) == True{} : Bool}}
  +f8 = {Ms.has.fits(pages, q, few, K.lt.le.lt(q, Nat.add(q, a), A.Pages.words(pages), K.le.lt(q, Nat.add(q, a), (%K.add.comm(q, 1n) : {Nat.is_le(_, Nat.add(q, a)) == True{} : Bool}; K.le.mono(q, 1n, a, K.lt.le(0n, a, pa)) : {Nat.is_le(1n+q, Nat.add(q, a)) == True{} : Bool})), be)) : {N.fits(32n, Q.times2(3n, q)) == True{} : Bool}}
  +e8 = {A.times2.add(3n, c, i) : {Q.times2(3n, Nat.add(c, i)) == Nat.add(Q.times2(3n, c), Q.times2(3n, i)) : Nat}}
  +fc = {N.fits.add(32n, Q.times2(3n, c), Q.times2(3n, i), (%e8 : {N.fits(32n, _) == True{} : Bool}; f8 : {N.fits(32n, Nat.add(Q.times2(3n, c), Q.times2(3n, i))) == True{} : Bool})) : {N.fits(32n, Q.times2(3n, c)) == True{} : Bool}}
  %eq : Sa.Hold(Em.Hp.past(Em.Hp.local{j, k0}, l), Nt.Wd.adr{_}, x, ls, n)
  +ek2 = {(%Equal.sym(Nat, l, c, ec) : {U32.add(k0, Em.Eight(_)) == Ar.Off(q) : U32};
      %Equal.sym(U32, k0, Ar.Off(i), ek) : {U32.add(_, Em.Eight(c)) == Ar.Off(q) : U32};
      %Equal.sym(U32, Em.Eight(c), Ar.Off(c), Ps.eight(c, fc)) : {U32.add(Ar.Off(i), _) == Ar.Off(q) : U32};
      Equal.trans(U32, U32.add(Ar.Off(i), Ar.Off(c)), U.U(Nat.add(Q.times2(3n, i), Q.times2(3n, c))), Ar.Off(q), U.add(Q.times2(3n, i), Q.times2(3n, c)),
        Equal.cong(Nat, U32, y => U.U(y), Nat.add(Q.times2(3n, i), Q.times2(3n, c)), Q.times2(3n, q), Equal.trans(Nat, Nat.add(Q.times2(3n, i), Q.times2(3n, c)), Nat.add(Q.times2(3n, c), Q.times2(3n, i)), Q.times2(3n, q), K.add.comm(Q.times2(3n, i), Q.times2(3n, c)), Equal.sym(Nat, Q.times2(3n, q), Nat.add(Q.times2(3n, c), Q.times2(3n, i)), e8))))
      : {U32.add(k0, Em.Eight(l)) == Ar.Off(q) : U32}) : {U32.add(k0, Em.Eight(l)) == Ar.Off(q) : U32}}
  (By.nat(q, q3 => @+ek3: {U32.add(k0, Em.Eight(l)) == Ar.Off(q3) : U32} -> @+f2: {N.fits(32n, Q.times2(3n, q3)) == True{} : Bool} -> @ei: ({q3 == 0n : Nat} -> {i == 0n : Nat}) -> Sa.When(U32.is_zero(U32.add(k0, Em.Eight(l))), Sa.At(ls, U32.to_nat(j), x)), +ek3 => +f2 => ei => (%Equal.sym(U32, U32.add(k0, Em.Eight(l)), 0, ek3) : Sa.When(U32.is_zero(_), Sa.At(ls, U32.to_nat(j), x)); (%Equal.trans(U32, k0, Ar.Off(i), 0, ek, Equal.cong(Nat, U32, m => Ar.Off(m), i, 0n, ei({==}))) : Sa.When(U32.is_zero(_), Sa.At(ls, U32.to_nat(j), x)); hw)), +r => +ek3 => +f2 => ei => (%Equal.sym(U32, U32.add(k0, Em.Eight(l)), Ar.Off(1n+r), ek3) : Sa.When(U32.is_zero(_), Sa.At(ls, U32.to_nat(j), x)); %Equal.sym(Bool, U32.is_zero(Ar.Off(1n+r)), False{}, Sr.more.zero(r, f2)) : Sa.When(_, Sa.At(ls, U32.to_nat(j), x)); Unit{}))(ek2)(f8)(e => By.nat(c, c2 => @e2: {Nat.add(c2, i) == 0n : Nat} -> {i == 0n : Nat}, e2 => e2, +p => e2 => K.zero.succ({i == 0n : Nat}, Nat.add(p, i), Equal.sym(Nat, 1n+Nat.add(p, i), 0n, e2)))(e)), (q, (ek2, (f8, By.nat(q, j2 => @+f: {N.fits(32n, Nat.add(j2, a)) == True{} : Bool} -> Sa.Hold.of(j2, Nt.Wd.adr{Nat.add(j2, a)}, U32.to_nat(j), ls, n), +f => (Op.Ah(a), (Op.Al(a), (at, Sr.adr.ok(n, a, fa)))), +q2 => +f => (a, (({==}, (f, pa)), (Op.Ah(a), (Op.Al(a), (at, Sr.adr.ok(n, a, fa)))))))(N.fits.le(32n, Nat.add(q, a), A.Pages.words(pages), be, (%Equal.sym(Nat, A.Pages.words(pages), Q.times2(13n, pages), A.pages.words(pages)) : {N.fits(32n, _) == True{} : Bool}; Dou.fits.times2(13n, 19n, pages, N.fits.le(19n, pages, Q.times2(16n, 1n), (%A.most() : {Nat.is_le(pages, _) == True{} : Bool}; A.few.le(pages, few) : {Nat.is_le(pages, Q.times2(16n, 1n)) == True{} : Bool}), Dou.fits.times2(16n, 3n, 1n, {==}))))))))))
