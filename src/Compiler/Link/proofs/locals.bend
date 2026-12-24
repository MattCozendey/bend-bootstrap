# Link: the locals that Emit declares are enough
# ==============================================
#
# Emit counts the locals of a code in 32 bits (Em.Ins.seen). When they fit, this is their
# number (Last), and each local that the code binds is below it (room).

import Base
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q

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

def cell.cells(r: Em.Seen) -> {Seen.cells(Em.Seen.cell(r)) == True{} : Bool}:
  match r:
    case Em.Seen{_, _}:
      {==}

# Emit says the same of the cells
def seen.cells(c: Nt.Ins, +n: U32, +r: Em.Seen) -> {Seen.cells(Em.Ins.seen(c, n, r)) == Cells(c, Seen.cells(r)) : Bool}:
  match c:
    case Nt.Ins.let{_, +c2}:
      seen.cells(c2, U32.inc(n), r)
    case Nt.Ins.if{_, _, _, +h, +k}:
      Equal.trans(Bool, Seen.cells(Em.Ins.seen(k, n, Em.Ins.seen(h, n, r))), Cells(k, Seen.cells(Em.Ins.seen(h, n, r))), Cells(k, Cells(h, Seen.cells(r))), seen.cells(k, n, Em.Ins.seen(h, n, r)),
        Equal.cong(Bool, Bool, b => Cells(k, b), Seen.cells(Em.Ins.seen(h, n, r)), Cells(h, Seen.cells(r)), seen.cells(h, n, r)))
    case Nt.Ins.cell{_, _, +c2}:
      Equal.trans(Bool, Seen.cells(Em.Ins.seen(c2, U32.inc(n), Em.Seen.cell(r))), Cells(c2, Seen.cells(Em.Seen.cell(r))), Cells(c2, True{}), seen.cells(c2, U32.inc(n), Em.Seen.cell(r)),
        Equal.cong(Bool, Bool, b => Cells(c2, b), Seen.cells(Em.Seen.cell(r)), True{}, cell.cells(r)))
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

def max.l(a: Nat, b: Nat) -> {Nat.is_le(a, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n +c:
      K.le.of_zero(c)
    case 1n++p 0n:
      K.le.refl(1n+p)
    case 1n+p 1n+q:
      max.l(p, q)

def max.r(a: Nat, b: Nat) -> {Nat.is_le(b, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n +c:
      K.le.refl(c)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      max.r(p, q)

def max.le(a: Nat, b: Nat, x: Nat, h: {Nat.is_le(a, x) == True{} : Bool}, g: {Nat.is_le(b, x) == True{} : Bool}) -> {Nat.is_le(Nat.max(a, b), x) == True{} : Bool}:
  match a b x:
    case 0n _ _:
      g
    case 1n+_ 0n _:
      h
    case 1n++p 1n++q 0n:
      K.ff({Nat.is_le(Nat.max(1n+p, 1n+q), 0n) == True{} : Bool}, h)
    case 1n+p 1n+q 1n+y:
      max.le(p, q, y, h, g)

# n and m are no more than Last
def last.n(c: Nt.Ins, +n: Nat, +m: Nat) -> {Nat.is_le(n, Last(c, n, m)) == True{} : Bool}:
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
      max.l(n, m)
    case Nt.Ins.goto{_, _}:
      max.l(n, m)
    case Nt.Ins.ret{_}:
      max.l(n, m)
    case Nt.Ins.trap{}:
      max.l(n, m)
    case Nt.Ins.flat_grow{_, +c2}:
      K.le.trans(n, 1n+n, Last(c2, 1n+n, m), K.le.succ(n, n, K.le.refl(n)), last.n(c2, 1n+n, m))
    case Nt.Ins.flat_set{_, _, +c2}:
      last.n(c2, n, m)
    case Nt.Ins.flat_get{_, +c2}:
      K.le.trans(n, 1n+n, Last(c2, 1n+n, m), K.le.succ(n, n, K.le.refl(n)), last.n(c2, 1n+n, m))

def last.m(c: Nt.Ins, +n: Nat, +m: Nat) -> {Nat.is_le(m, Last(c, n, m)) == True{} : Bool}:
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
      max.r(n, m)
    case Nt.Ins.goto{_, _}:
      max.r(n, m)
    case Nt.Ins.ret{_}:
      max.r(n, m)
    case Nt.Ins.trap{}:
      max.r(n, m)
    case Nt.Ins.flat_grow{_, +c2}:
      last.m(c2, 1n+n, m)
    case Nt.Ins.flat_set{_, _, +c2}:
      last.m(c2, n, m)
    case Nt.Ins.flat_get{_, +c2}:
      last.m(c2, 1n+n, m)

# it is no more than x, when n with the locals that c binds is, and m
def bind.le(-c: Nt.Ins, +b: Nat, +n: Nat, +x: Nat, h: {Nat.is_le(Nat.add(1n+b, n), x) == True{} : Bool}) -> {Nat.is_le(Nat.add(b, 1n+n), x) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(b, 1n+n), 1n+Nat.add(b, n), K.add.succ(b, n)) : {Nat.is_le(_, x) == True{} : Bool}
  h

def left.le(+a: Nat, +b: Nat, +n: Nat, +x: Nat, h: {Nat.is_le(Nat.add(Nat.add(a, b), n), x) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, n), x) == True{} : Bool}:
  K.le.trans(Nat.add(a, n), Nat.add(Nat.add(a, b), n), x, (%K.add.comm(n, a) : {Nat.is_le(_, Nat.add(Nat.add(a, b), n)) == True{} : Bool}; %K.add.comm(n, Nat.add(a, b)) : {Nat.is_le(Nat.add(n, a), _) == True{} : Bool};
    K.le.mono(n, a, Nat.add(a, b), K.le.add(a, b)) : {Nat.is_le(Nat.add(a, n), Nat.add(Nat.add(a, b), n)) == True{} : Bool}), h)

def right.le(+a: Nat, +b: Nat, +n: Nat, +x: Nat, h: {Nat.is_le(Nat.add(Nat.add(a, b), n), x) == True{} : Bool}) -> {Nat.is_le(Nat.add(b, n), x) == True{} : Bool}:
  left.le(b, a, n, x, (%K.add.comm(a, b) : {Nat.is_le(Nat.add(_, n), x) == True{} : Bool}; h : {Nat.is_le(Nat.add(Nat.add(b, a), n), x) == True{} : Bool}))

def Ins.binds(c: Nt.Ins) -> Nat:
  match c:
    case Nt.Ins.let{_, c2}:
      1n+Ins.binds(c2)
    case Nt.Ins.if{_, _, _, h, m}:
      Nat.add(Ins.binds(h), Ins.binds(m))
    case Nt.Ins.cell{_, _, c2}:
      1n+Ins.binds(c2)
    case Nt.Ins.call{_, _, c2}:
      1n+Ins.binds(c2)
    case Nt.Ins.fix{_, _, _, _, _, _, c2}:
      1n+Ins.binds(c2)
    case Nt.Ins.store{_, _, _, c2}:
      Ins.binds(c2)
    case Nt.Ins.set{_, _, c2}:
      Ins.binds(c2)
    case Nt.Ins.put{_, _, _, c2}:
      Ins.binds(c2)
    case Nt.Ins.grow{_, c2}:
      1n+Ins.binds(c2)
    case Nt.Ins.flat_get{_, c2}:
      1n+Ins.binds(c2)
    case Nt.Ins.flat_set{_, _, c2}:
      Ins.binds(c2)
    case Nt.Ins.flat_grow{_, c2}:
      1n+Ins.binds(c2)
    case _:
      0n

def last.le(c: Nt.Ins, +n: Nat, +m: Nat, +x: Nat, +e: {Nat.is_le(Nat.add(Ins.binds(c), n), x) == True{} : Bool}, +g: {Nat.is_le(m, x) == True{} : Bool}) -> {Nat.is_le(Last(c, n, m), x) == True{} : Bool}:
  match c:
    case Nt.Ins.let{_, +c2}:
      last.le(c2, 1n+n, m, x, bind.le(c2, Ins.binds(c2), n, x, e), g)
    case Nt.Ins.if{_, _, _, +h, +k}:
      last.le(k, n, Last(h, n, m), x, right.le(Ins.binds(h), Ins.binds(k), n, x, e), last.le(h, n, m, x, left.le(Ins.binds(h), Ins.binds(k), n, x, e), g))
    case Nt.Ins.cell{_, _, +c2}:
      last.le(c2, 1n+n, m, x, bind.le(c2, Ins.binds(c2), n, x, e), g)
    case Nt.Ins.call{_, _, +c2}:
      last.le(c2, 1n+n, m, x, bind.le(c2, Ins.binds(c2), n, x, e), g)
    case Nt.Ins.fix{_, _, _, _, _, _, +c2}:
      last.le(c2, 1n+n, m, x, bind.le(c2, Ins.binds(c2), n, x, e), g)
    case Nt.Ins.store{_, _, _, +c2}:
      last.le(c2, n, m, x, e, g)
    case Nt.Ins.set{_, _, +c2}:
      last.le(c2, n, m, x, e, g)
    case Nt.Ins.put{_, _, _, +c2}:
      last.le(c2, n, m, x, e, g)
    case Nt.Ins.grow{_, +c2}:
      last.le(c2, 1n+n, m, x, bind.le(c2, Ins.binds(c2), n, x, e), g)
    case Nt.Ins.jump{_, _}:
      max.le(n, m, x, e, g)
    case Nt.Ins.goto{_, _}:
      max.le(n, m, x, e, g)
    case Nt.Ins.ret{_}:
      max.le(n, m, x, e, g)
    case Nt.Ins.trap{}:
      max.le(n, m, x, e, g)
    case Nt.Ins.flat_grow{_, +c2}:
      last.le(c2, 1n+n, m, x, bind.le(c2, Ins.binds(c2), n, x, e), g)
    case Nt.Ins.flat_set{_, _, +c2}:
      last.le(c2, n, m, x, e, g)
    case Nt.Ins.flat_get{_, +c2}:
      last.le(c2, 1n+n, m, x, bind.le(c2, Ins.binds(c2), n, x, e), g)

# Numbers
# -------

def max.lt(x: Nat, y: Nat, e: {Nat.is_lt(x, y) == True{} : Bool}) -> {y == Nat.max(x, y) : Nat}:
  match x y:
    case 0n _:
      {==}
    case 1n++p 0n:
      K.ff({0n == Nat.max(1n+p, 0n) : Nat}, e)
    case 1n++p 1n++q:
      Equal.cong(Nat, Nat, n => 1n+n, q, Nat.max(p, q), max.lt(p, q, e))

def max.ge(x: Nat, y: Nat, e: {Nat.is_lt(x, y) == False{} : Bool}) -> {x == Nat.max(x, y) : Nat}:
  match x y:
    case 0n 0n:
      {==}
    case 0n 1n++q:
      K.ft({0n == Nat.max(0n, 1n+q) : Nat}, e)
    case 1n+_ 0n:
      {==}
    case 1n++p 1n++q:
      Equal.cong(Nat, Nat, n => 1n+n, p, Nat.max(p, q), max.ge(p, q, e))

def pick.max(b: Bool, +x: Nat, +y: Nat, e: {Nat.is_lt(x, y) == b : Bool}) -> {Bool.pick(U32, b, U32{N.from(32n, y)}, U32{N.from(32n, x)}) == U32{N.from(32n, Nat.max(x, y))} : U32}:
  match b:
    case True{}:
      Equal.cong(Nat, U32, n => U32{N.from(32n, n)}, y, Nat.max(x, y), max.lt(x, y, e))
    case False{}:
      Equal.cong(Nat, U32, n => U32{N.from(32n, n)}, x, Nat.max(x, y), max.ge(x, y, e))

def max(+x: Nat, +y: Nat, +hx: {N.fits(32n, x) == True{} : Bool}, +hy: {N.fits(32n, y) == True{} : Bool}) -> {U32.max(U32.from_nat(x), U32.from_nat(y)) == U32.from_nat(Nat.max(x, y)) : U32}:
  %Equal.sym(U32, U32.from_nat(x), U32{N.from(32n, x)}, N.u32.from(x)) : {U32.max(_, U32.from_nat(y)) == U32.from_nat(Nat.max(x, y)) : U32}
  %Equal.sym(U32, U32.from_nat(y), U32{N.from(32n, y)}, N.u32.from(y)) : {U32.max(U32{N.from(32n, x)}, _) == U32.from_nat(Nat.max(x, y)) : U32}
  %Equal.sym(U32, U32.from_nat(Nat.max(x, y)), U32{N.from(32n, Nat.max(x, y))}, N.u32.from(Nat.max(x, y))) : {U32.max(U32{N.from(32n, x)}, U32{N.from(32n, y)}) == _ : U32}
  %Equal.sym(Cmp, Word.cmp(32n, N.from(32n, x), N.from(32n, y)), Nat.cmp(x, y), Q.cmp(32n, x, y, hx, hy)) :
    {Bool.pick(U32, Cmp.is_lt(_), U32{N.from(32n, y)}, U32{N.from(32n, x)}) == U32{N.from(32n, Nat.max(x, y))} : U32}
  pick.max(Nat.is_lt(x, y), x, y, {==})

# what Emit counts
def count(c: Nt.Ins, +n: Nat, +m: Nat, +b: Bool, +x: Nat, +e: {Nat.is_le(Nat.add(Ins.binds(c), n), x) == True{} : Bool}, +g: {Nat.is_le(m, x) == True{} : Bool}, +f: {N.fits(32n, x) == True{} : Bool}) ->
  {Em.Ins.seen(c, U32.from_nat(n), Em.Seen{U32.from_nat(m), b}) == Em.Seen{U32.from_nat(Last(c, n, m)), Cells(c, b)} : Em.Seen}:
  match c:
    case Nt.Ins.let{_, +c2}:
      count(c2, 1n+n, m, b, x, bind.le(c2, Ins.binds(c2), n, x, e), g, f)
    case Nt.Ins.if{_, _, _, +h, +k}:
      Equal.trans(Em.Seen, Em.Ins.seen(k, U32.from_nat(n), Em.Ins.seen(h, U32.from_nat(n), Em.Seen{U32.from_nat(m), b})), Em.Ins.seen(k, U32.from_nat(n), Em.Seen{U32.from_nat(Last(h, n, m)), Cells(h, b)}), Em.Seen{U32.from_nat(Last(k, n, Last(h, n, m))), Cells(k, Cells(h, b))},
        Equal.cong(Em.Seen, Em.Seen, r => Em.Ins.seen(k, U32.from_nat(n), r), Em.Ins.seen(h, U32.from_nat(n), Em.Seen{U32.from_nat(m), b}), Em.Seen{U32.from_nat(Last(h, n, m)), Cells(h, b)}, count(h, n, m, b, x, left.le(Ins.binds(h), Ins.binds(k), n, x, e), g, f)),
        count(k, n, Last(h, n, m), Cells(h, b), x, right.le(Ins.binds(h), Ins.binds(k), n, x, e), last.le(h, n, m, x, left.le(Ins.binds(h), Ins.binds(k), n, x, e), g), f))
    case Nt.Ins.cell{_, _, +c2}:
      count(c2, 1n+n, m, True{}, x, bind.le(c2, Ins.binds(c2), n, x, e), g, f)
    case Nt.Ins.call{_, _, +c2}:
      count(c2, 1n+n, m, b, x, bind.le(c2, Ins.binds(c2), n, x, e), g, f)
    case Nt.Ins.fix{_, _, _, _, _, _, +c2}:
      count(c2, 1n+n, m, b, x, bind.le(c2, Ins.binds(c2), n, x, e), g, f)
    case Nt.Ins.store{_, _, _, +c2}:
      count(c2, n, m, b, x, e, g, f)
    case Nt.Ins.set{_, _, +c2}:
      count(c2, n, m, b, x, e, g, f)
    case Nt.Ins.put{_, _, _, +c2}:
      count(c2, n, m, b, x, e, g, f)
    case Nt.Ins.grow{_, +c2}:
      count(c2, 1n+n, m, b, x, bind.le(c2, Ins.binds(c2), n, x, e), g, f)
    case Nt.Ins.jump{_, _}:
      Equal.cong(U32, Em.Seen, z => Em.Seen{z, b}, U32.max(U32.from_nat(n), U32.from_nat(m)), U32.from_nat(Nat.max(n, m)), max(n, m, N.fits.le(32n, n, x, e, f), N.fits.le(32n, m, x, g, f)))
    case Nt.Ins.goto{_, _}:
      Equal.cong(U32, Em.Seen, z => Em.Seen{z, b}, U32.max(U32.from_nat(n), U32.from_nat(m)), U32.from_nat(Nat.max(n, m)), max(n, m, N.fits.le(32n, n, x, e, f), N.fits.le(32n, m, x, g, f)))
    case Nt.Ins.ret{_}:
      Equal.cong(U32, Em.Seen, z => Em.Seen{z, b}, U32.max(U32.from_nat(n), U32.from_nat(m)), U32.from_nat(Nat.max(n, m)), max(n, m, N.fits.le(32n, n, x, e, f), N.fits.le(32n, m, x, g, f)))
    case Nt.Ins.trap{}:
      Equal.cong(U32, Em.Seen, z => Em.Seen{z, b}, U32.max(U32.from_nat(n), U32.from_nat(m)), U32.from_nat(Nat.max(n, m)), max(n, m, N.fits.le(32n, n, x, e, f), N.fits.le(32n, m, x, g, f)))
    case Nt.Ins.flat_grow{_, +c2}:
      count(c2, 1n+n, m, b, x, bind.le(c2, Ins.binds(c2), n, x, e), g, f)
    case Nt.Ins.flat_set{_, _, +c2}:
      count(c2, n, m, b, x, e, g, f)
    case Nt.Ins.flat_get{_, +c2}:
      count(c2, 1n+n, m, b, x, bind.le(c2, Ins.binds(c2), n, x, e), g, f)

# Room
# ----

# a code that makes cells has the register hp in a local
def Imp(a: Bool, b: Bool) -> Bool:
  Bool.or(Bool.not(a), b)

def cells.t(c: Nt.Ins) -> {Cells(c, True{}) == True{} : Bool}:
  match c:
    case Nt.Ins.let{_, +c2}:
      cells.t(c2)
    case Nt.Ins.if{_, _, _, +h, +k}:
      Equal.trans(Bool, Cells(k, Cells(h, True{})), Cells(k, True{}), True{}, Equal.cong(Bool, Bool, b => Cells(k, b), Cells(h, True{}), True{}, cells.t(h)), cells.t(k))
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

def imp.first(b: Bool, +c: Nt.Ins, -l: Bool, h: {Imp(Cells(c, b), l) == True{} : Bool}) -> {Imp(b, l) == True{} : Bool}:
  match b:
    case True{}:
      %cells.t(c) : {Imp(_, l) == True{} : Bool}
      h
    case False{}:
      {==}

def imp.t(+c: Nt.Ins, -l: Bool, h: {Imp(Cells(c, True{}), l) == True{} : Bool}) -> {l == True{} : Bool}:
  imp.first(True{}, c, l, h)

def below(+n: Nat, +l: Nat, +k: Nat, e: {Nat.is_le(1n+n, l) == True{} : Bool}, h: {Nat.is_le(l, k) == True{} : Bool}) -> {Nat.is_lt(n, k) == True{} : Bool}:
  K.lt.le.lt(n, l, k, K.le.lt(n, l, e), h)

type Lim is Data:
  Lim.at{k: Nat}
  Lim.none{}

def Lim.at_n(l: Lim, n: Nat) -> Bool:
  match l:
    case Lim.at{k}:
      Nat.is_lt(n, k)
    case Lim.none{}:
      True{}

def Ins.room(c: Nt.Ins, +n: Nat, +l: Lim, +hp: Bool) -> Bool:
  match c:
    case Nt.Ins.let{_, c2}:
      Lim.at_n(l, n) && Ins.room(c2, 1n+n, l, hp)
    case Nt.Ins.if{_, _, _, h, m}:
      Ins.room(h, n, l, hp) && Ins.room(m, n, l, hp)
    case Nt.Ins.cell{_, _, c2}:
      hp && (Lim.at_n(l, n) && Ins.room(c2, 1n+n, l, hp))
    case Nt.Ins.call{_, _, c2}:
      Lim.at_n(l, n) && Ins.room(c2, 1n+n, l, hp)
    case Nt.Ins.fix{_, _, _, _, _, _, c2}:
      Lim.at_n(l, n) && Ins.room(c2, 1n+n, l, hp)
    case Nt.Ins.store{_, _, _, c2}:
      Ins.room(c2, n, l, hp)
    case Nt.Ins.set{_, _, c2}:
      Ins.room(c2, n, l, hp)
    case Nt.Ins.put{_, _, _, c2}:
      Ins.room(c2, n, l, hp)
    case Nt.Ins.grow{_, c2}:
      Lim.at_n(l, n) && Ins.room(c2, 1n+n, l, hp)
    case Nt.Ins.flat_get{_, c2}:
      Lim.at_n(l, n) && Ins.room(c2, 1n+n, l, hp)
    case Nt.Ins.flat_set{_, _, c2}:
      Ins.room(c2, n, l, hp)
    case Nt.Ins.flat_grow{_, c2}:
      Lim.at_n(l, n) && Ins.room(c2, 1n+n, l, hp)
    case _:
      True{}

# each local that c binds is below k, when Last is not above it
def room(c: Nt.Ins, +n: Nat, +m: Nat, +b: Bool, +k: Nat, +l: Bool, +e: {Nat.is_le(Last(c, n, m), k) == True{} : Bool}, +g: {Imp(Cells(c, b), l) == True{} : Bool}) -> {Ins.room(c, n, Lim.at{k}, l) == True{} : Bool}:
  match c:
    case Nt.Ins.let{_, +c2}:
      K.and.i(Nat.is_lt(n, k), Ins.room(c2, 1n+n, Lim.at{k}, l), below(n, Last(c2, 1n+n, m), k, last.n(c2, 1n+n, m), e), room(c2, 1n+n, m, b, k, l, e, g))
    case Nt.Ins.if{_, _, _, +h, +k0}:
      K.and.i(Ins.room(h, n, Lim.at{k}, l), Ins.room(k0, n, Lim.at{k}, l), room(h, n, m, b, k, l, K.le.trans(Last(h, n, m), Last(k0, n, Last(h, n, m)), k, last.m(k0, n, Last(h, n, m)), e), imp.first(Cells(h, b), k0, l, g)), room(k0, n, Last(h, n, m), Cells(h, b), k, l, e, g))
    case Nt.Ins.cell{_, _, +c2}:
      K.and.i(l, Nat.is_lt(n, k) && Ins.room(c2, 1n+n, Lim.at{k}, l), imp.t(c2, l, g), K.and.i(Nat.is_lt(n, k), Ins.room(c2, 1n+n, Lim.at{k}, l), below(n, Last(c2, 1n+n, m), k, last.n(c2, 1n+n, m), e), room(c2, 1n+n, m, True{}, k, l, e, g)))
    case Nt.Ins.call{_, _, +c2}:
      K.and.i(Nat.is_lt(n, k), Ins.room(c2, 1n+n, Lim.at{k}, l), below(n, Last(c2, 1n+n, m), k, last.n(c2, 1n+n, m), e), room(c2, 1n+n, m, b, k, l, e, g))
    case Nt.Ins.fix{_, _, _, _, _, _, +c2}:
      K.and.i(Nat.is_lt(n, k), Ins.room(c2, 1n+n, Lim.at{k}, l), below(n, Last(c2, 1n+n, m), k, last.n(c2, 1n+n, m), e), room(c2, 1n+n, m, b, k, l, e, g))
    case Nt.Ins.store{_, _, _, +c2}:
      room(c2, n, m, b, k, l, e, g)
    case Nt.Ins.set{_, _, +c2}:
      room(c2, n, m, b, k, l, e, g)
    case Nt.Ins.put{_, _, _, +c2}:
      room(c2, n, m, b, k, l, e, g)
    case Nt.Ins.grow{_, +c2}:
      K.and.i(Nat.is_lt(n, k), Ins.room(c2, 1n+n, Lim.at{k}, l), below(n, Last(c2, 1n+n, m), k, last.n(c2, 1n+n, m), e), room(c2, 1n+n, m, b, k, l, e, g))
    case Nt.Ins.jump{_, _}:
      {==}
    case Nt.Ins.goto{_, _}:
      {==}
    case Nt.Ins.ret{_}:
      {==}
    case Nt.Ins.trap{}:
      {==}
    case Nt.Ins.flat_grow{_, +c2}:
      K.and.i(Nat.is_lt(n, k), Ins.room(c2, 1n+n, Lim.at{k}, l), below(n, Last(c2, 1n+n, m), k, last.n(c2, 1n+n, m), e), room(c2, 1n+n, m, b, k, l, e, g))
    case Nt.Ins.flat_set{_, _, +c2}:
      room(c2, n, m, b, k, l, e, g)
    case Nt.Ins.flat_get{_, +c2}:
      K.and.i(Nat.is_lt(n, k), Ins.room(c2, 1n+n, Lim.at{k}, l), below(n, Last(c2, 1n+n, m), k, last.n(c2, 1n+n, m), e), room(c2, 1n+n, m, b, k, l, e, g))

# while nothing is known of their number
def free(c: Nt.Ins, +n: Nat, +b: Bool, +l: Bool, +g: {Imp(Cells(c, b), l) == True{} : Bool}) -> {Ins.room(c, n, Lim.none{}, l) == True{} : Bool}:
  match c:
    case Nt.Ins.let{_, +c2}:
      free(c2, 1n+n, b, l, g)
    case Nt.Ins.if{_, _, _, +h, +k}:
      K.and.i(Ins.room(h, n, Lim.none{}, l), Ins.room(k, n, Lim.none{}, l), free(h, n, b, l, imp.first(Cells(h, b), k, l, g)), free(k, n, Cells(h, b), l, g))
    case Nt.Ins.cell{_, _, +c2}:
      K.and.i(l, Ins.room(c2, 1n+n, Lim.none{}, l), imp.t(c2, l, g), free(c2, 1n+n, True{}, l, g))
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
