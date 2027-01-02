# Link: the locals that Emit declares are enough
# ==============================================
#
# Emit counts the locals of a code in 32 bits (Em.Ins.seen). When they fit, this is their
# number (Last), and each local that the code binds is below it (room).

import Base
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ./adds.bend as Ad
import ./codes.bend as Co
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/arith.bend as A

# Counts
# ------

# how many locals there are at the end of the longest way of c, or m
def Last(c: Nt.Ins, +n: Nat, +m: Nat) -> Nat:
  match c:
    case Nt.Ins.let{_, c2}:
      Last(c2, 1n+n, m)
    case Nt.Ins.if{_, _, _, h, k}:
      Last(k, n, Last(h, n, m))
    case Nt.Ins.cell{_, _, c2}:
      Last(c2, 1n+n, m)
    case Nt.Ins.call{_, _, c2}:
      Last(c2, 1n+n, m)
    case Nt.Ins.fix{_, _, _, _, _, _, c2}:
      Last(c2, 1n+n, m)
    case Nt.Ins.store{_, _, _, c2}:
      Last(c2, n, m)
    case Nt.Ins.set{_, _, c2}:
      Last(c2, n, m)
    case Nt.Ins.put{_, _, _, c2}:
      Last(c2, n, m)
    case Nt.Ins.grow{_, c2}:
      Last(c2, 1n+n, m)
    case Nt.Ins.flat_get{_, c2}:
      Last(c2, 1n+n, m)
    case Nt.Ins.flat_set{_, _, c2}:
      Last(c2, n, m)
    case Nt.Ins.flat_grow{_, c2}:
      Last(c2, 1n+n, m)
    case _:
      Nat.max(n, m)

# whether c makes a cell, or b
def Cells(c: Nt.Ins, b: Bool) -> Bool:
  match c:
    case Nt.Ins.let{_, c2}:
      Cells(c2, b)
    case Nt.Ins.if{_, _, _, h, k}:
      Cells(k, Cells(h, b))
    case Nt.Ins.cell{_, _, c2}:
      Cells(c2, True{})
    case Nt.Ins.call{_, _, c2}:
      Cells(c2, b)
    case Nt.Ins.fix{_, _, _, _, _, _, c2}:
      Cells(c2, b)
    case Nt.Ins.store{_, _, _, c2}:
      Cells(c2, b)
    case Nt.Ins.set{_, _, c2}:
      Cells(c2, b)
    case Nt.Ins.put{_, _, _, c2}:
      Cells(c2, b)
    case Nt.Ins.grow{_, c2}:
      Cells(c2, b)
    case Nt.Ins.flat_get{_, c2}:
      Cells(c2, b)
    case Nt.Ins.flat_set{_, _, c2}:
      Cells(c2, b)
    case Nt.Ins.flat_grow{_, c2}:
      Cells(c2, b)
    case _:
      b

def Seen.cells(r: Em.Seen) -> Bool:
  match r:
    case Em.Seen{_, b}:
      b

def with.cells(r: Em.Seen, -n: U32) -> {Seen.cells(Em.Seen.with(r, n)) == Seen.cells(r) : Bool}:
  match r:
    case Em.Seen{_, _}:
      {==}

# Emit says the same of the cells
def seen.cells(c: Nt.Ins, +n: U32, +r: Em.Seen) -> {Seen.cells(Em.Ins.seen(c, n, r)) == Cells(c, Seen.cells(r)) : Bool}:
  match c:
    case Nt.Ins.let{_, +c2}:
      seen.cells(c2, U32.inc(n), r)
    case Nt.Ins.if{_, _, _, +h, +k}:
      %seen.cells(h, n, r) : {Seen.cells(Em.Ins.seen(k, n, Em.Ins.seen(h, n, r))) == Cells(k, _) : Bool}
      seen.cells(k, n, Em.Ins.seen(h, n, r))
    case Nt.Ins.cell{_, _, +c2}:
      %Equal.cong(Bool, Bool, b => Cells(c2, b), Seen.cells(Em.Seen.cell(r)), True{}, {\{Em.Seen: _ => _ => {==}; \{}} : @r2: Em.Seen -> K.Yes(Seen.cells(Em.Seen.cell(r2)))}(r)) : {Seen.cells(Em.Ins.seen(c2, U32.inc(n), Em.Seen.cell(r))) == _ : Bool}
      seen.cells(c2, U32.inc(n), Em.Seen.cell(r))
    case Nt.Ins.call{_, _, +c2}:
      seen.cells(c2, U32.inc(n), r)
    case Nt.Ins.fix{_, _, _, _, _, _, +c2}:
      seen.cells(c2, U32.inc(n), r)
    case Nt.Ins.store{_, _, _, +c2}:
      seen.cells(c2, n, r)
    case Nt.Ins.set{_, _, +c2}:
      seen.cells(c2, n, r)
    case Nt.Ins.put{_, _, _, +c2}:
      seen.cells(c2, n, r)
    case Nt.Ins.grow{_, +c2}:
      seen.cells(c2, U32.inc(n), r)
    case Nt.Ins.jump{_, _}:
      with.cells(r, n)
    case Nt.Ins.goto{_, _}:
      with.cells(r, n)
    case Nt.Ins.ret{_}:
      with.cells(r, n)
    case Nt.Ins.trap{}:
      with.cells(r, n)
    case Nt.Ins.flat_grow{_, +c2}:
      seen.cells(c2, U32.inc(n), r)
    case Nt.Ins.flat_set{_, _, +c2}:
      seen.cells(c2, n, r)
    case Nt.Ins.flat_get{_, +c2}:
      seen.cells(c2, U32.inc(n), r)

# Bounds
# ------

# n and m are no more than Last
def last.n(c: Nt.Ins, +n: Nat, +m: Nat) -> K.Yes(Nat.is_le(n, Last(c, n, m))):
  match c:
    case Nt.Ins.let{_, +c2}:
      K.le.trans(n, 1n+n, Last(c2, 1n+n, m), K.le.succ(n, n, K.le.refl(n)), last.n(c2, 1n+n, m))
    case Nt.Ins.if{_, _, _, +h, +k}:
      last.n(k, n, Last(h, n, m))
    case Nt.Ins.cell{_, _, +c2}:
      K.le.trans(n, 1n+n, Last(c2, 1n+n, m), K.le.succ(n, n, K.le.refl(n)), last.n(c2, 1n+n, m))
    case Nt.Ins.call{_, _, +c2}:
      K.le.trans(n, 1n+n, Last(c2, 1n+n, m), K.le.succ(n, n, K.le.refl(n)), last.n(c2, 1n+n, m))
    case Nt.Ins.fix{_, _, _, _, _, _, +c2}:
      K.le.trans(n, 1n+n, Last(c2, 1n+n, m), K.le.succ(n, n, K.le.refl(n)), last.n(c2, 1n+n, m))
    case Nt.Ins.store{_, _, _, +c2}:
      last.n(c2, n, m)
    case Nt.Ins.set{_, _, +c2}:
      last.n(c2, n, m)
    case Nt.Ins.put{_, _, _, +c2}:
      last.n(c2, n, m)
    case Nt.Ins.grow{_, +c2}:
      K.le.trans(n, 1n+n, Last(c2, 1n+n, m), K.le.succ(n, n, K.le.refl(n)), last.n(c2, 1n+n, m))
    case Nt.Ins.jump{_, _}:
      A.max.l(n, m)
    case Nt.Ins.goto{_, _}:
      A.max.l(n, m)
    case Nt.Ins.ret{_}:
      A.max.l(n, m)
    case Nt.Ins.trap{}:
      A.max.l(n, m)
    case Nt.Ins.flat_grow{_, +c2}:
      K.le.trans(n, 1n+n, Last(c2, 1n+n, m), K.le.succ(n, n, K.le.refl(n)), last.n(c2, 1n+n, m))
    case Nt.Ins.flat_set{_, _, +c2}:
      last.n(c2, n, m)
    case Nt.Ins.flat_get{_, +c2}:
      K.le.trans(n, 1n+n, Last(c2, 1n+n, m), K.le.succ(n, n, K.le.refl(n)), last.n(c2, 1n+n, m))

def last.m(c: Nt.Ins, +n: Nat, +m: Nat) -> K.Yes(Nat.is_le(m, Last(c, n, m))):
  match c:
    case Nt.Ins.let{_, +c2}:
      last.m(c2, 1n+n, m)
    case Nt.Ins.if{_, _, _, +h, +k}:
      K.le.trans(m, Last(h, n, m), Last(k, n, Last(h, n, m)), last.m(h, n, m), last.m(k, n, Last(h, n, m)))
    case Nt.Ins.cell{_, _, +c2}:
      last.m(c2, 1n+n, m)
    case Nt.Ins.call{_, _, +c2}:
      last.m(c2, 1n+n, m)
    case Nt.Ins.fix{_, _, _, _, _, _, +c2}:
      last.m(c2, 1n+n, m)
    case Nt.Ins.store{_, _, _, +c2}:
      last.m(c2, n, m)
    case Nt.Ins.set{_, _, +c2}:
      last.m(c2, n, m)
    case Nt.Ins.put{_, _, _, +c2}:
      last.m(c2, n, m)
    case Nt.Ins.grow{_, +c2}:
      last.m(c2, 1n+n, m)
    case Nt.Ins.jump{_, _}:
      A.max.r(n, m)
    case Nt.Ins.goto{_, _}:
      A.max.r(n, m)
    case Nt.Ins.ret{_}:
      A.max.r(n, m)
    case Nt.Ins.trap{}:
      A.max.r(n, m)
    case Nt.Ins.flat_grow{_, +c2}:
      last.m(c2, 1n+n, m)
    case Nt.Ins.flat_set{_, _, +c2}:
      last.m(c2, n, m)
    case Nt.Ins.flat_get{_, +c2}:
      last.m(c2, 1n+n, m)

# it is no more than x, when n with the locals that c binds is, and m
def bind.le(-c: Nt.Ins, +b: Nat, +n: Nat, +x: Nat, h: K.Yes(Nat.is_le(Nat.add(1n+b, n), x))) -> K.Yes(Nat.is_le(Nat.add(b, 1n+n), x)):
  %Equal.sym(Nat, Nat.add(b, 1n+n), 1n+Nat.add(b, n), K.add.succ(b, n)) : K.Yes(Nat.is_le(_, x))
  h

def last.le(c: Nt.Ins, +n: Nat, +m: Nat, +x: Nat, +e: K.Yes(Nat.is_le(Nat.add(Co.Ins.binds(c), n), x)), +g: K.Yes(Nat.is_le(m, x))) -> K.Yes(Nat.is_le(Last(c, n, m), x)):
  match c:
    case Nt.Ins.let{_, +c2}:
      last.le(c2, 1n+n, m, x, bind.le(c2, Co.Ins.binds(c2), n, x, e), g)
    case Nt.Ins.if{_, _, _, +h, +k}:
      last.le(k, n, Last(h, n, m), x, K.right.le(Co.Ins.binds(h), Co.Ins.binds(k), n, x, e), last.le(h, n, m, x, K.left.le(Co.Ins.binds(h), Co.Ins.binds(k), n, x, e), g))
    case Nt.Ins.cell{_, _, +c2}:
      last.le(c2, 1n+n, m, x, bind.le(c2, Co.Ins.binds(c2), n, x, e), g)
    case Nt.Ins.call{_, _, +c2}:
      last.le(c2, 1n+n, m, x, bind.le(c2, Co.Ins.binds(c2), n, x, e), g)
    case Nt.Ins.fix{_, _, _, _, _, _, +c2}:
      last.le(c2, 1n+n, m, x, bind.le(c2, Co.Ins.binds(c2), n, x, e), g)
    case Nt.Ins.store{_, _, _, +c2}:
      last.le(c2, n, m, x, e, g)
    case Nt.Ins.set{_, _, +c2}:
      last.le(c2, n, m, x, e, g)
    case Nt.Ins.put{_, _, _, +c2}:
      last.le(c2, n, m, x, e, g)
    case Nt.Ins.grow{_, +c2}:
      last.le(c2, 1n+n, m, x, bind.le(c2, Co.Ins.binds(c2), n, x, e), g)
    case Nt.Ins.jump{_, _}:
      A.max.le(n, m, x, e, g)
    case Nt.Ins.goto{_, _}:
      A.max.le(n, m, x, e, g)
    case Nt.Ins.ret{_}:
      A.max.le(n, m, x, e, g)
    case Nt.Ins.trap{}:
      A.max.le(n, m, x, e, g)
    case Nt.Ins.flat_grow{_, +c2}:
      last.le(c2, 1n+n, m, x, bind.le(c2, Co.Ins.binds(c2), n, x, e), g)
    case Nt.Ins.flat_set{_, _, +c2}:
      last.le(c2, n, m, x, e, g)
    case Nt.Ins.flat_get{_, +c2}:
      last.le(c2, 1n+n, m, x, bind.le(c2, Co.Ins.binds(c2), n, x, e), g)

# Numbers
# -------

def max.lt(x: Nat, y: Nat, e: K.Yes(Nat.is_lt(x, y))) -> {y == Nat.max(x, y) : Nat}:
  match x y:
    case 0n _:
      {==}
    case 1n++p 0n:
      K.ff({0n == Nat.max(1n+p, 0n) : Nat}, e)
    case 1n++p 1n++q:
      %max.lt(p, q, e) : {1n+q == 1n+_ : Nat}
      {==}

def max.ge(x: Nat, y: Nat, e: K.No(Nat.is_lt(x, y))) -> {x == Nat.max(x, y) : Nat}:
  match x y:
    case _ 0n:
      {==}
    case 0n 1n++q:
      K.ft({0n == Nat.max(0n, 1n+q) : Nat}, e)
    case 1n++p 1n++q:
      %max.ge(p, q, e) : {1n+p == 1n+_ : Nat}
      {==}

def max(+x: Nat, +y: Nat, +hx: K.Yes(N.fits(32n, x)), +hy: K.Yes(N.fits(32n, y))) -> {U32.max(U32.from_nat(x), U32.from_nat(y)) == U32.from_nat(Nat.max(x, y)) : U32}:
  -t4 = N.from(32n, Nat.max(x, y))
  -t3 = U32.from_nat(Nat.max(x, y))
  -t2 = N.from(32n, y)
  -t1 = N.from(32n, x)
  %Equal.sym(U32, U32.from_nat(x), U32{t1}, N.u32.from(x)) : {U32.max(_, U32.from_nat(y)) == t3 : U32}
  %Equal.sym(U32, U32.from_nat(y), U32{t2}, N.u32.from(y)) : {U32.max(U32{t1}, _) == t3 : U32}
  %Equal.sym(U32, t3, U32{t4}, N.u32.from(Nat.max(x, y))) : {U32.max(U32{t1}, U32{t2}) == _ : U32}
  %Equal.sym(Cmp, Word.cmp(32n, t1, t2), Nat.cmp(x, y), Q.cmp(32n, x, y, hx, hy)) :
    {Bool.pick(U32, Cmp.is_lt(_), U32{t2}, U32{t1}) == U32{t4} : U32}
  By.bool.of(Nat.is_lt(x, y), b => {Bool.pick(U32, b, U32{t2}, U32{t1}) == U32{t4} : U32}, e => (%max.lt(x, y, e) : {U32{t2} == U32{N.from(32n, _)} : U32}; {==}), e => (%max.ge(x, y, e) : {U32{t1} == U32{N.from(32n, _)} : U32}; {==}))

# what Emit counts
def count(c: Nt.Ins, +n: Nat, +m: Nat, +b: Bool, +x: Nat, +e: K.Yes(Nat.is_le(Nat.add(Co.Ins.binds(c), n), x)), +g: K.Yes(Nat.is_le(m, x)), +f: K.Yes(N.fits(32n, x))) ->
  {Em.Ins.seen(c, U32.from_nat(n), Em.Seen{U32.from_nat(m), b}) == Em.Seen{U32.from_nat(Last(c, n, m)), Cells(c, b)} : Em.Seen}:
  match c:
    case Nt.Ins.let{_, +c2}:
      count(c2, 1n+n, m, b, x, bind.le(c2, Co.Ins.binds(c2), n, x, e), g, f)
    case Nt.Ins.if{_, _, _, +h, +k}:
      +t2 = K.left.le(Co.Ins.binds(h), Co.Ins.binds(k), n, x, e)
      -t1 = Em.Ins.seen(k, U32.from_nat(n), Em.Ins.seen(h, U32.from_nat(n), Em.Seen{U32.from_nat(m), b}))
      %count(k, n, Last(h, n, m), Cells(h, b), x, K.right.le(Co.Ins.binds(h), Co.Ins.binds(k), n, x, e), last.le(h, n, m, x, t2, g), f) : {t1 == _ : Em.Seen}
      %count(h, n, m, b, x, t2, g, f) : {t1 == Em.Ins.seen(k, U32.from_nat(n), _) : Em.Seen}
      {==}
    case Nt.Ins.cell{_, _, +c2}:
      count(c2, 1n+n, m, True{}, x, bind.le(c2, Co.Ins.binds(c2), n, x, e), g, f)
    case Nt.Ins.call{_, _, +c2}:
      count(c2, 1n+n, m, b, x, bind.le(c2, Co.Ins.binds(c2), n, x, e), g, f)
    case Nt.Ins.fix{_, _, _, _, _, _, +c2}:
      count(c2, 1n+n, m, b, x, bind.le(c2, Co.Ins.binds(c2), n, x, e), g, f)
    case Nt.Ins.store{_, _, _, +c2}:
      count(c2, n, m, b, x, e, g, f)
    case Nt.Ins.set{_, _, +c2}:
      count(c2, n, m, b, x, e, g, f)
    case Nt.Ins.put{_, _, _, +c2}:
      count(c2, n, m, b, x, e, g, f)
    case Nt.Ins.grow{_, +c2}:
      count(c2, 1n+n, m, b, x, bind.le(c2, Co.Ins.binds(c2), n, x, e), g, f)
    case Nt.Ins.jump{_, _}:
      %max(n, m, N.fits.le(32n, n, x, e, f), N.fits.le(32n, m, x, g, f)) : {Em.Seen{U32.max(U32.from_nat(n), U32.from_nat(m)), b} == Em.Seen{_, b} : Em.Seen}
      {==}
    case Nt.Ins.goto{_, _}:
      %max(n, m, N.fits.le(32n, n, x, e, f), N.fits.le(32n, m, x, g, f)) : {Em.Seen{U32.max(U32.from_nat(n), U32.from_nat(m)), b} == Em.Seen{_, b} : Em.Seen}
      {==}
    case Nt.Ins.ret{_}:
      %max(n, m, N.fits.le(32n, n, x, e, f), N.fits.le(32n, m, x, g, f)) : {Em.Seen{U32.max(U32.from_nat(n), U32.from_nat(m)), b} == Em.Seen{_, b} : Em.Seen}
      {==}
    case Nt.Ins.trap{}:
      %max(n, m, N.fits.le(32n, n, x, e, f), N.fits.le(32n, m, x, g, f)) : {Em.Seen{U32.max(U32.from_nat(n), U32.from_nat(m)), b} == Em.Seen{_, b} : Em.Seen}
      {==}
    case Nt.Ins.flat_grow{_, +c2}:
      count(c2, 1n+n, m, b, x, bind.le(c2, Co.Ins.binds(c2), n, x, e), g, f)
    case Nt.Ins.flat_set{_, _, +c2}:
      count(c2, n, m, b, x, e, g, f)
    case Nt.Ins.flat_get{_, +c2}:
      count(c2, 1n+n, m, b, x, bind.le(c2, Co.Ins.binds(c2), n, x, e), g, f)

# Room
# ----

# a code that makes cells has the register hp in a local
def Imp(a: Bool, b: Bool) -> Bool:
  Bool.or(Bool.not(a), b)

def cells.t(c: Nt.Ins) -> K.Yes(Cells(c, True{})):
  match c:
    case Nt.Ins.let{_, +c2}:
      cells.t(c2)
    case Nt.Ins.if{_, _, _, +h, +k}:
      %cells.t(k) : {Cells(k, Cells(h, True{})) == _ : Bool}
      %cells.t(h) : {Cells(k, Cells(h, True{})) == Cells(k, _) : Bool}
      {==}
    case Nt.Ins.cell{_, _, +c2}:
      cells.t(c2)
    case Nt.Ins.call{_, _, +c2}:
      cells.t(c2)
    case Nt.Ins.fix{_, _, _, _, _, _, +c2}:
      cells.t(c2)
    case Nt.Ins.store{_, _, _, +c2}:
      cells.t(c2)
    case Nt.Ins.set{_, _, +c2}:
      cells.t(c2)
    case Nt.Ins.put{_, _, _, +c2}:
      cells.t(c2)
    case Nt.Ins.grow{_, +c2}:
      cells.t(c2)
    case Nt.Ins.jump{_, _}:
      {==}
    case Nt.Ins.goto{_, _}:
      {==}
    case Nt.Ins.ret{_}:
      {==}
    case Nt.Ins.trap{}:
      {==}
    case Nt.Ins.flat_grow{_, +c2}:
      cells.t(c2)
    case Nt.Ins.flat_set{_, _, +c2}:
      cells.t(c2)
    case Nt.Ins.flat_get{_, +c2}:
      cells.t(c2)

def imp.first(b: Bool, +c: Nt.Ins, -l: Bool, h: K.Yes(Imp(Cells(c, b), l))) -> K.Yes(Imp(b, l)):
  match b:
    case True{}:
      %cells.t(c) : {Imp(_, l) == b : Bool}
      h
    case False{}:
      {==}

def imp.t(+c: Nt.Ins, -l: Bool, h: K.Yes(Imp(Cells(c, True{}), l))) -> K.Yes(l):
  imp.first(True{}, c, l, h)

def below(+n: Nat, +l: Nat, +k: Nat, e: K.Yes(Nat.is_le(1n+n, l)), h: K.Yes(Nat.is_le(l, k))) -> K.Yes(Nat.is_lt(n, k)):
  K.lt.le.lt(n, l, k, K.le.lt(n, l, e), h)

# each local that c binds is below k, when Last is not above it
def room(c: Nt.Ins, +n: Nat, +m: Nat, +b: Bool, +k: Nat, +l: Bool, +e: K.Yes(Nat.is_le(Last(c, n, m), k)), +g: K.Yes(Imp(Cells(c, b), l))) -> K.Yes(Co.Ins.room(c, n, Ad.Lim.at{k}, l)):
  match c:
    case Nt.Ins.let{_, +c2}:
      K.and.i(Nat.is_lt(n, k), Co.Ins.room(c2, 1n+n, Ad.Lim.at{k}, l), below(n, Last(c2, 1n+n, m), k, last.n(c2, 1n+n, m), e), room(c2, 1n+n, m, b, k, l, e, g))
    case Nt.Ins.if{_, _, _, +h, +k0}:
      K.and.i(Co.Ins.room(h, n, Ad.Lim.at{k}, l), Co.Ins.room(k0, n, Ad.Lim.at{k}, l), room(h, n, m, b, k, l, K.le.trans(Last(h, n, m), Last(k0, n, Last(h, n, m)), k, last.m(k0, n, Last(h, n, m)), e), imp.first(Cells(h, b), k0, l, g)), room(k0, n, Last(h, n, m), Cells(h, b), k, l, e, g))
    case Nt.Ins.cell{_, _, +c2}:
      K.and.i(l, Nat.is_lt(n, k) && Co.Ins.room(c2, 1n+n, Ad.Lim.at{k}, l), imp.t(c2, l, g), K.and.i(Nat.is_lt(n, k), Co.Ins.room(c2, 1n+n, Ad.Lim.at{k}, l), below(n, Last(c2, 1n+n, m), k, last.n(c2, 1n+n, m), e), room(c2, 1n+n, m, True{}, k, l, e, g)))
    case Nt.Ins.call{_, _, +c2}:
      K.and.i(Nat.is_lt(n, k), Co.Ins.room(c2, 1n+n, Ad.Lim.at{k}, l), below(n, Last(c2, 1n+n, m), k, last.n(c2, 1n+n, m), e), room(c2, 1n+n, m, b, k, l, e, g))
    case Nt.Ins.fix{_, _, _, _, _, _, +c2}:
      K.and.i(Nat.is_lt(n, k), Co.Ins.room(c2, 1n+n, Ad.Lim.at{k}, l), below(n, Last(c2, 1n+n, m), k, last.n(c2, 1n+n, m), e), room(c2, 1n+n, m, b, k, l, e, g))
    case Nt.Ins.store{_, _, _, +c2}:
      room(c2, n, m, b, k, l, e, g)
    case Nt.Ins.set{_, _, +c2}:
      room(c2, n, m, b, k, l, e, g)
    case Nt.Ins.put{_, _, _, +c2}:
      room(c2, n, m, b, k, l, e, g)
    case Nt.Ins.grow{_, +c2}:
      K.and.i(Nat.is_lt(n, k), Co.Ins.room(c2, 1n+n, Ad.Lim.at{k}, l), below(n, Last(c2, 1n+n, m), k, last.n(c2, 1n+n, m), e), room(c2, 1n+n, m, b, k, l, e, g))
    case Nt.Ins.jump{_, _}:
      {==}
    case Nt.Ins.goto{_, _}:
      {==}
    case Nt.Ins.ret{_}:
      {==}
    case Nt.Ins.trap{}:
      {==}
    case Nt.Ins.flat_grow{_, +c2}:
      K.and.i(Nat.is_lt(n, k), Co.Ins.room(c2, 1n+n, Ad.Lim.at{k}, l), below(n, Last(c2, 1n+n, m), k, last.n(c2, 1n+n, m), e), room(c2, 1n+n, m, b, k, l, e, g))
    case Nt.Ins.flat_set{_, _, +c2}:
      room(c2, n, m, b, k, l, e, g)
    case Nt.Ins.flat_get{_, +c2}:
      K.and.i(Nat.is_lt(n, k), Co.Ins.room(c2, 1n+n, Ad.Lim.at{k}, l), below(n, Last(c2, 1n+n, m), k, last.n(c2, 1n+n, m), e), room(c2, 1n+n, m, b, k, l, e, g))

# while nothing is known of their number
def free(c: Nt.Ins, +n: Nat, +b: Bool, +l: Bool, +g: K.Yes(Imp(Cells(c, b), l))) -> K.Yes(Co.Ins.room(c, n, Ad.Lim.none{}, l)):
  match c:
    case Nt.Ins.let{_, +c2}:
      free(c2, 1n+n, b, l, g)
    case Nt.Ins.if{_, _, _, +h, +k}:
      K.and.i(Co.Ins.room(h, n, Ad.Lim.none{}, l), Co.Ins.room(k, n, Ad.Lim.none{}, l), free(h, n, b, l, imp.first(Cells(h, b), k, l, g)), free(k, n, Cells(h, b), l, g))
    case Nt.Ins.cell{_, _, +c2}:
      K.and.i(l, Co.Ins.room(c2, 1n+n, Ad.Lim.none{}, l), imp.t(c2, l, g), free(c2, 1n+n, True{}, l, g))
    case Nt.Ins.call{_, _, +c2}:
      free(c2, 1n+n, b, l, g)
    case Nt.Ins.fix{_, _, _, _, _, _, +c2}:
      free(c2, 1n+n, b, l, g)
    case Nt.Ins.store{_, _, _, +c2}:
      free(c2, n, b, l, g)
    case Nt.Ins.set{_, _, +c2}:
      free(c2, n, b, l, g)
    case Nt.Ins.put{_, _, _, +c2}:
      free(c2, n, b, l, g)
    case Nt.Ins.grow{_, +c2}:
      free(c2, 1n+n, b, l, g)
    case Nt.Ins.jump{_, _}:
      {==}
    case Nt.Ins.goto{_, _}:
      {==}
    case Nt.Ins.ret{_}:
      {==}
    case Nt.Ins.trap{}:
      {==}
    case Nt.Ins.flat_grow{_, +c2}:
      free(c2, 1n+n, b, l, g)
    case Nt.Ins.flat_set{_, _, +c2}:
      free(c2, n, b, l, g)
    case Nt.Ins.flat_get{_, +c2}:
      free(c2, 1n+n, b, l, g)
