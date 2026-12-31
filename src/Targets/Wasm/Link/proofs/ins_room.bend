# Link: the room for a new cell
# =============================
#
# View: what the local for the register hp says of the address of the next cell.

import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../../../Compiler/Native/impl.bend as Nt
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
import ../../../../Shared/proofs/nums.bend as Nms

# Numbers
# -------

def more.bits(-n: Nat, h: {N.fits(Nat.add(13n, Nms.n19()), n) == True{} : Bool}) -> {N.fits(Nms.n32(), n) == True{} : Bool}:
  h

def few.bits(-n: Nat, h: {N.fits(Nat.add(Nms.n16(), 3n), n) == True{} : Bool}) -> {N.fits(Nms.n19(), n) == True{} : Bool}:
  h

# a memory has at most 2^29 words
def words.fit(+pages: Nat, +few: A.Few(pages)) -> {N.fits(Nms.n32(), A.Pages.words(pages)) == True{} : Bool}:
  %Equal.sym(Nat, A.Pages.words(pages), Q.times2(13n, pages), A.pages.words(pages)) : {N.fits(Nms.n32(), _) == True{} : Bool}
  more.bits(Q.times2(13n, pages), Dou.fits.times2(13n, Nms.n19(), pages, N.fits.le(Nms.n19(), pages, Q.times2(Nms.n16(), 1n), (%A.most() : {Nat.is_le(pages, _) == True{} : Bool}; A.few.le(pages, few) : {Nat.is_le(pages, Q.times2(Nms.n16(), 1n)) == True{} : Bool}), few.bits(Q.times2(Nms.n16(), 1n), Dou.fits.times2(Nms.n16(), 3n, 1n, {==})))))

# the room of a memory, as Native counts it
def words.same(+pages: Nat) -> {Nat.mul(pages, Nt.Page.words()) == A.Pages.words(pages) : Nat}:
  {==}

# a cell has a word
def none.fits(y: Nt.Cell, h: {Nt.Cell.fits(y, 0n, Nil{}) == True{} : Bool}) -> {False{} == True{} : Bool}:
  match y:
    case Nt.Cell.ctor{+k, +m0}:
      K.and.r(Nat.is_eq(m0, 0n), False{}, K.and.l(Nat.is_eq(m0, 0n) && False{}, True{}, K.and.l(Nat.is_eq(m0, 0n) && False{} && True{}, True{}, h)))
    case Nt.Cell.pair{Bk.Quan.Q0{}}:
      h
    case Nt.Cell.pair{Bk.Quan.Q1{}}:
      h
    case Nt.Cell.pair{Bk.Quan.Q2{}}:
      h
    case Nt.Cell.con{}:
      h
    case Nt.Cell.fun{}:
      h
    case Nt.Cell.exp{}:
      h
    case Nt.Cell.frame{}:
      h

# the first word of the new cell is in the memory
def first.has(us: Sa.Wds(), +y: Nt.Cell, +i: Nat, +a: Nat, +pages: Nat, ft: {Nt.Cell.fits(y, Sa.Len(us), us) == True{} : Bool}, bd: {Nat.is_le(Nat.add(Sa.Len(us), Nat.add(i, a)), A.Pages.words(pages)) == True{} : Bool}) -> A.Has(pages, Nat.add(i, a)):
  match us:
    case Nil{}:
      K.ff(A.Has(pages, Nat.add(i, a)), none.fits(y, ft))
    case Con{_, +ur}:
      Nm.bound.has(Sa.Len(ur), i, a, pages, bd)

# b words more, and a, which is not 0, are in the memory: so b more are
def rest.has(+b: Nat, +a: Nat, +pages: Nat, +pa: {Nat.is_lt(0n, a) == True{} : Bool}, h: {Nat.is_le(Nat.add(b, a), A.Pages.words(pages)) == True{} : Bool}) -> A.Has(pages, b):
  K.lt.le.lt(b, Nat.add(b, a), A.Pages.words(pages), K.le.lt(b, Nat.add(b, a), (%K.add.comm(b, 1n) : {Nat.is_le(_, Nat.add(b, a)) == True{} : Bool}; K.le.mono(b, 1n, a, K.lt.le(0n, a, pa)) : {Nat.is_le(1n+b, Nat.add(b, a)) == True{} : Bool})), h)

# The register hp
# ---------------

# the local has the address a, and the register is j words after it
def hold.make(j: Nat, +a: Nat, +h: Nat, +ls: Pc.Values(), -n: Nu.Nums, +f: {N.fits(Nms.n32(), Nat.add(j, a)) == True{} : Bool}, +fa: {N.fits(Nms.n32(), a) == True{} : Bool}, +pa: {Nat.is_lt(0n, a) == True{} : Bool}, +at: Sa.At(ls, h, Ps.Value(Op.Ah(a), Op.Al(a)))) -> Sa.Hold.of(j, Nt.Wd.adr{Nat.add(j, a)}, h, ls, n):
  match j:
    case 0n:
      (Op.Ah(a), (Op.Al(a), (at, Sr.adr.ok(n, a, fa))))
    case 1n++q:
      (a, (({==}, (f, pa)), (Op.Ah(a), (Op.Al(a), (at, Sr.adr.ok(n, a, fa))))))

# what the local for the register hp says: the address a is in it, and the register is at the
# address b, i words after a
def View(+j: U32, +k0: U32, +b: Nat, +ls: Pc.Values()) -> Data:
  Sigma<&2, &2, Nat, i => Sigma<&2, &2, Nat, a => K.P2({Nat.add(i, a) == b : Nat}, K.P2({k0 == Ar.Off(i) : U32}, K.P2(Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), K.P2({N.fits(Nms.n32(), a) == True{} : Bool}, {Nat.is_lt(0n, a) == True{} : Bool}))))>>

def view.at(+a: Nat, +ls: Pc.Values(), +j: U32, -n: Nu.Nums, +hi: U32, +lo: U32, +e: Sa.At(ls, U32.to_nat(j), Ps.Value(hi, lo)), r: Re.Is(n, Nt.Wd.adr{a}, hi, lo)) -> K.P2(Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), {N.fits(Nms.n32(), a) == True{} : Bool}):
  (+ok, q) = r
  (eh, el) = q
  ((%eh : Sa.At(ls, U32.to_nat(j), Ps.Value(_, Op.Al(a))); %el : Sa.At(ls, U32.to_nat(j), Ps.Value(hi, _)); e : Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a)))), Cm.adr.fits(a, n, ok))

def adr.of(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.adr{a}:
      a
    case _:
      0n

def first(-a: Nat, -ls: Pc.Values(), -j: U32, h: K.P2(Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), {N.fits(Nms.n32(), a) == True{} : Bool}), p: {Nat.is_lt(0n, a) == True{} : Bool}) -> K.P2(Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), K.P2({N.fits(Nms.n32(), a) == True{} : Bool}, {Nat.is_lt(0n, a) == True{} : Bool})):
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

def zero.right(c: Nat, +i: Nat, e: {Nat.add(c, i) == 0n : Nat}) -> {i == 0n : Nat}:
  match c:
    case 0n:
      e
    case 1n++p:
      K.zero.succ({i == 0n : Nat}, Nat.add(p, i), Equal.sym(Nat, 1n+Nat.add(p, i), 0n, e))

# only a cell of no words leaves the register in the local
def when.next(q: Nat, +i: Nat, +k: U32, +k0: U32, -p: Data, +ek: {k == Ar.Off(q) : U32}, +e0: {k0 == Ar.Off(i) : U32}, +f: {N.fits(Nms.n32(), Q.times2(3n, q)) == True{} : Bool}, ei: {q == 0n : Nat} -> {i == 0n : Nat}, h: Sa.When(U32.is_zero(k0), p)) -> Sa.When(U32.is_zero(k), p):
  match q:
    case 0n:
      %Equal.sym(U32, k, 0, ek) : Sa.When(U32.is_zero(_), p)
      (%Equal.trans(U32, k0, Ar.Off(i), 0, e0, Equal.cong(Nat, U32, m => Ar.Off(m), i, 0n, ei({==}))) : Sa.When(U32.is_zero(_), p); h)
    case 1n++r:
      %Equal.sym(U32, k, Ar.Off(1n+r), ek) : Sa.When(U32.is_zero(_), p)
      %Equal.sym(Bool, U32.is_zero(Ar.Off(1n+r)), False{}, Sr.more.zero(r, f)) : Sa.When(_, p)
      Unit{}

# the register after the new cell of c words
def hold.next(+j: U32, +k0: U32, +c: Nat, +l: Nat, +i: Nat, +a: Nat, +pages: Nat, +ls: Pc.Values(), -x: Sx.Wasm.Value, -n: Nu.Nums, +few: A.Few(pages), +ec: {l == c : Nat}, +ek: {k0 == Ar.Off(i) : U32}, +at: Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), +fa: {N.fits(Nms.n32(), a) == True{} : Bool}, +pa: {Nat.is_lt(0n, a) == True{} : Bool},
  +bd: {Nat.is_le(Nat.add(c, Nat.add(i, a)), A.Pages.words(pages)) == True{} : Bool}, hw: Sa.When(U32.is_zero(k0), Sa.At(ls, U32.to_nat(j), x))) -> Sa.Hold(Em.Hp.past(Em.Hp.local{j, k0}, l), Nt.Wd.adr{Nat.add(c, Nat.add(i, a))}, x, ls, n):
  +q = Nat.add(c, i)
  +eq = {K.add.assoc(c, i, a) : {Nat.add(Nat.add(c, i), a) == Nat.add(c, Nat.add(i, a)) : Nat}}
  +be = {(%Equal.sym(Nat, Nat.add(q, a), Nat.add(c, Nat.add(i, a)), eq) : {Nat.is_le(_, A.Pages.words(pages)) == True{} : Bool}; bd : {Nat.is_le(Nat.add(q, a), A.Pages.words(pages)) == True{} : Bool}) : {Nat.is_le(Nat.add(q, a), A.Pages.words(pages)) == True{} : Bool}}
  +f8 = {Ms.has.fits(pages, q, few, rest.has(q, a, pages, pa, be)) : {N.fits(Nms.n32(), Q.times2(3n, q)) == True{} : Bool}}
  +e8 = {A.times2.add(3n, c, i) : {Q.times2(3n, Nat.add(c, i)) == Nat.add(Q.times2(3n, c), Q.times2(3n, i)) : Nat}}
  +fc = {N.fits.add(Nms.n32(), Q.times2(3n, c), Q.times2(3n, i), (%e8 : {N.fits(Nms.n32(), _) == True{} : Bool}; f8 : {N.fits(Nms.n32(), Nat.add(Q.times2(3n, c), Q.times2(3n, i))) == True{} : Bool})) : {N.fits(Nms.n32(), Q.times2(3n, c)) == True{} : Bool}}
  %eq : Sa.Hold(Em.Hp.past(Em.Hp.local{j, k0}, l), Nt.Wd.adr{_}, x, ls, n)
  +ek2 = {(%Equal.sym(Nat, l, c, ec) : {U32.add(k0, Em.Eight(_)) == Ar.Off(q) : U32};
      %Equal.sym(U32, k0, Ar.Off(i), ek) : {U32.add(_, Em.Eight(c)) == Ar.Off(q) : U32};
      %Equal.sym(U32, Em.Eight(c), Ar.Off(c), Ps.eight(c, fc)) : {U32.add(Ar.Off(i), _) == Ar.Off(q) : U32};
      Equal.trans(U32, U32.add(Ar.Off(i), Ar.Off(c)), U.U(Nat.add(Q.times2(3n, i), Q.times2(3n, c))), Ar.Off(q), U.add(Q.times2(3n, i), Q.times2(3n, c)),
        Equal.cong(Nat, U32, y => U.U(y), Nat.add(Q.times2(3n, i), Q.times2(3n, c)), Q.times2(3n, q), Equal.trans(Nat, Nat.add(Q.times2(3n, i), Q.times2(3n, c)), Nat.add(Q.times2(3n, c), Q.times2(3n, i)), Q.times2(3n, q), K.add.comm(Q.times2(3n, i), Q.times2(3n, c)), Equal.sym(Nat, Q.times2(3n, q), Nat.add(Q.times2(3n, c), Q.times2(3n, i)), e8))))
      : {U32.add(k0, Em.Eight(l)) == Ar.Off(q) : U32}) : {U32.add(k0, Em.Eight(l)) == Ar.Off(q) : U32}}
  (when.next(q, i, U32.add(k0, Em.Eight(l)), k0, Sa.At(ls, U32.to_nat(j), x), ek2, ek, f8, e => zero.right(c, i, e), hw), (q, (ek2, (f8, hold.make(q, a, U32.to_nat(j), ls, n, N.fits.le(Nms.n32(), Nat.add(q, a), A.Pages.words(pages), be, words.fit(pages, few)), fa, pa, at)))))
