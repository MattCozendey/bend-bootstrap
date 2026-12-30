# collector: the layout of a module
# =================================
#
# Each fact is proven for any layout and any bound k, from a test on U32 that
# Bend evaluates for each layout, so no large number is ever counted.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/half.bend as H
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_num.bend as M

# Sums
# ----

def Sum.fits(a: U32, b: U32) -> Bool:
  Bool.not(H.carry(a, b))

# the number of a + b, from those of a and b
def sum(+a: U32, +b: U32, -x: Nat, -y: Nat, h: {Sum.fits(a, b) == True{} : Bool}, ea: {U32.to_nat(a) == x : Nat}, eb: {U32.to_nat(b) == y : Nat}) ->
  {U32.to_nat(U32.add(a, b)) == Nat.add(x, y) : Nat}:
  %ea : {U32.to_nat(U32.add(a, b)) == Nat.add(_, y) : Nat}
  %eb : {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), _) : Nat}
  Equal.sym(Nat, Nat.add(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(U32.add(a, b)), M.lit.add(a, b, K.not.t(H.carry(a, b), h)))

def times(+n: Nat, +a: U32, h: {M.Times.fits(n, a) == True{} : Bool}) -> {U32.to_nat(M.Times(n, a)) == Nat.mul(n, U32.to_nat(a)) : Nat}:
  Equal.sym(Nat, Nat.mul(n, U32.to_nat(a)), U32.to_nat(M.Times(n, a)), M.lit.mul(n, a, h))

def page() -> {U32.to_nat(8192) == Nt.Page.words() : Nat}:
  {==}

# n pages
def Pages.words(n: Nat) -> U32:
  M.Times(n, 8192)

def pages(+n: Nat, h: {M.Times.fits(n, 8192) == True{} : Bool}) -> {U32.to_nat(Pages.words(n)) == Nat.mul(n, Nt.Page.words()) : Nat}:
  %page() : {U32.to_nat(Pages.words(n)) == Nat.mul(n, _) : Nat}
  times(n, 8192, h)

# The facts of Layout.fine
# ------------------------

def Start.test(y: Rt.Layout) -> Bool:
  match y:
    case Rt.Layout{a, _, _, _, _, _, _, _}:
      U32.is_le(32, a)

def start.le(y: Rt.Layout, h: {Start.test(y) == True{} : Bool}) -> Sp.Le(Nat.add(Fl.Norm.room(), Rt.Strict.fields()), Rt.Layout.start(y)):
  match y:
    case Rt.Layout{+a, _, _, _, _, _, _, _}:
      M.lit.le(32, a, h)

def Spare.test(y: Rt.Layout) -> Bool:
  match y:
    case Rt.Layout{_, _, c, _, _, _, _, _}:
      U32.is_le(32, c)

def spare.le(y: Rt.Layout, h: {Spare.test(y) == True{} : Bool}) -> Sp.Le(Fl.Split.room(), Rt.Layout.spare(y)):
  match y:
    case Rt.Layout{_, _, +c, _, _, _, _, _}:
      M.lit.le(32, c, h)

def Nursery.test(y: Rt.Layout) -> Bool:
  match y:
    case Rt.Layout{_, b, c, _, _, _, _, _}:
      U32.is_le(c, b)

def nursery.le(y: Rt.Layout, h: {Nursery.test(y) == True{} : Bool}) -> Sp.Le(Rt.Layout.spare(y), Rt.Layout.nursery(y)):
  match y:
    case Rt.Layout{_, +b, +c, _, _, _, _, _}:
      M.lit.le(c, b, h)

def Old.test(y: Rt.Layout) -> Bool:
  match y:
    case Rt.Layout{+a, +b, _, _, +e, _, _, _}:
      +n = U32.to_nat(e)
      Sum.fits(a, b) && (M.Times.fits(n, 8192) && U32.is_le(U32.add(a, b), Pages.words(n)))

def old.le(y: Rt.Layout, +h: {Old.test(y) == True{} : Bool}) -> Sp.Le(Rt.Layout.old(y), Nat.mul(Rt.Layout.pages(y), Nt.Page.words())):
  match y:
    case Rt.Layout{+a, +b, _, _, +e, _, _, _}:
      +n = U32.to_nat(e)
      +t = M.Times.fits(n, 8192)
      +u = U32.is_le(U32.add(a, b), Pages.words(n))
      +g = K.and.r(Sum.fits(a, b), t && u, h)
      %sum(a, b, U32.to_nat(a), U32.to_nat(b), K.and.l(Sum.fits(a, b), t && u, h), {==}, {==}) : {Nat.is_le(_, Nat.mul(n, Nt.Page.words())) == True{} : Bool}
      %pages(n, K.and.l(t, u, g)) : {Nat.is_le(U32.to_nat(U32.add(a, b)), _) == True{} : Bool}
      M.lit.le(U32.add(a, b), Pages.words(n), K.and.r(t, u, g))

def Grow.test(y: Rt.Layout) -> Bool:
  match y:
    case Rt.Layout{_, _, _, _, _, f, _, _}:
      U32.is_lt(0, f)

def grow.lt(y: Rt.Layout, h: {Grow.test(y) == True{} : Bool}) -> Sp.Lt(0n, Rt.Layout.grow(y)):
  match y:
    case Rt.Layout{_, _, _, _, _, +f, _, _}:
      M.lit.lt(0, f, h)

def Slack.test(y: Rt.Layout, k: U32) -> Bool:
  match y:
    case Rt.Layout{_, _, _, d, _, _, _, _}:
      U32.is_le(d, k)

def slack.le(y: Rt.Layout, +k: U32, h: {Slack.test(y, k) == True{} : Bool}) -> Sp.Le(Rt.Layout.slack(y), U32.to_nat(k)):
  match y:
    case Rt.Layout{_, _, _, +d, _, _, _, _}:
      M.lit.le(d, k, h)

def le.up(b: Nat, +c: Nat) -> Sp.Le(c, Nat.add(b, c)):
  match b:
    case 0n:
      K.le.refl(c)
    case 1n+(+p):
      K.le.succ(c, Nat.add(p, c), le.up(p, c))

def le.right(a: Nat, b: Nat, +c: Nat, h: Sp.Le(a, b)) -> Sp.Le(Nat.add(a, c), Nat.add(b, c)):
  match a b:
    case 0n +b0:
      le.up(b0, c)
    case 1n+(+p) 0n:
      K.ff(Sp.Le(Nat.add(1n+p, c), c), h)
    case 1n+p 1n+q:
      le.right(p, q, c, h)

# b bytes take at most b words
def bytes.le(b: Nat) -> Sp.Le(Nt.Byte.words(b), b):
  match b:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n+(+p):
      K.le.trans(Nt.Byte.words(p), p, 7n+p, bytes.le(p), le.up(7n, p))

def Input.test(y: Rt.Layout, k: U32) -> Bool:
  match y:
    case Rt.Layout{_, _, _, _, _, _, +g, _}:
      Sum.fits(g, g) && (Sum.fits(g, U32.add(g, g)) && U32.is_le(U32.add(g, U32.add(g, g)), k))

def input.le(y: Rt.Layout, +k: U32, +h: {Input.test(y, k) == True{} : Bool}) -> Sp.Le(Sp.Alloc.words(Rt.Layout.input(y)), U32.to_nat(k)):
  match y:
    case Rt.Layout{_, _, _, _, _, _, +g, _}:
      +b = U32.to_nat(g)
      +two = U32.add(g, g)
      +t = Sum.fits(g, two)
      +u = U32.is_le(U32.add(g, two), k)
      +r = K.and.r(Sum.fits(g, g), t && u, h)
      K.le.trans(Nat.add(Nt.Byte.words(b), Nat.add(b, b)), Nat.add(b, Nat.add(b, b)), U32.to_nat(k),
        le.right(Nt.Byte.words(b), b, Nat.add(b, b), bytes.le(b)),
        (%sum(g, two, b, Nat.add(b, b), K.and.l(t, u, r), {==}, sum(g, g, b, b, K.and.l(Sum.fits(g, g), t && u, h), {==}, {==})) : {Nat.is_le(_, U32.to_nat(k)) == True{} : Bool};
         M.lit.le(U32.add(g, two), k, K.and.r(t, u, r)) : Sp.Le(Nat.add(b, Nat.add(b, b)), U32.to_nat(k))))

# Pages
# -----

# 4 (1 + the most bytes of the host), and whether its sums have 32 bits
def Bytes.u32(y: Rt.Layout) -> U32:
  match y:
    case Rt.Layout{_, _, _, _, _, _, g, _}:
      +u = U32.add(1, g)
      U32.add(u, U32.add(u, U32.add(u, u)))

def Bytes.fits(y: Rt.Layout) -> Bool:
  match y:
    case Rt.Layout{_, _, _, _, _, _, +g, _}:
      +u = U32.add(1, g)
      Sum.fits(1, g) && (Sum.fits(u, u) && (Sum.fits(u, U32.add(u, u)) && Sum.fits(u, U32.add(u, U32.add(u, u)))))

def bytes.eq(y: Rt.Layout, +h: {Bytes.fits(y) == True{} : Bool}) -> {U32.to_nat(Bytes.u32(y)) == Nat.mul(4n, 1n+Rt.Layout.input(y)) : Nat}:
  match y:
    case Rt.Layout{_, _, _, _, _, _, +g, _}:
      +u = U32.add(1, g)
      +x = {1n+U32.to_nat(g) : Nat}
      +t1 = Sum.fits(1, g)
      +t2 = Sum.fits(u, u)
      +t3 = Sum.fits(u, U32.add(u, u))
      +t4 = Sum.fits(u, U32.add(u, U32.add(u, u)))
      +r1 = K.and.r(t1, t2 && (t3 && t4), h)
      +r2 = K.and.r(t2, t3 && t4, r1)
      +e = sum(1, g, 1n, U32.to_nat(g), K.and.l(t1, t2 && (t3 && t4), h), {==}, {==})
      sum(u, U32.add(u, U32.add(u, u)), x, Nat.add(x, Nat.add(x, Nat.add(x, 0n))), K.and.r(t3, t4, r2), e,
        sum(u, U32.add(u, u), x, Nat.add(x, Nat.add(x, 0n)), K.and.l(t3, t4, r2), e,
          sum(u, u, x, Nat.add(x, 0n), K.and.l(t2, t3 && t4, r1), e, Equal.trans(Nat, U32.to_nat(u), x, Nat.add(x, 0n), e, Equal.sym(Nat, Nat.add(x, 0n), x, K.add.zero(x))))))

def Most.test(+y: Rt.Layout, +k: U32) -> Bool:
  Bytes.fits(y) && (M.Twice.fits(13n, k) && U32.is_le(M.Twice(13n, k), Bytes.u32(y)))

# k pages have no more words than 4 (1 + the most bytes of the host)
def most.le(+y: Rt.Layout, +k: U32, +h: {Most.test(y, k) == True{} : Bool}) -> Sp.Le(Nat.mul(U32.to_nat(k), Nt.Page.words()), Nat.mul(4n, 1n+Rt.Layout.input(y))):
  +t = M.Twice.fits(13n, k)
  +u = U32.is_le(M.Twice(13n, k), Bytes.u32(y))
  +r = K.and.r(Bytes.fits(y), t && u, h)
  %bytes.eq(y, K.and.l(Bytes.fits(y), t && u, h)) : {Nat.is_le(Nat.mul(U32.to_nat(k), Nt.Page.words()), _) == True{} : Bool}
  %M.pages.twice(U32.to_nat(k)) : {Nat.is_le(_, U32.to_nat(Bytes.u32(y))) == True{} : Bool}
  %M.lit.twice(13n, k, K.and.l(t, u, r)) : {Nat.is_le(_, U32.to_nat(Bytes.u32(y))) == True{} : Bool}
  M.lit.le(M.Twice(13n, k), Bytes.u32(y), K.and.r(t, u, r))

# The nursery
# -----------

def Double.eq(+b: U32, +n: Nat, +h: {Sum.fits(b, b) == True{} : Bool}, +e: {U32.to_nat(b) == n : Nat}) -> {U32.to_nat(U32.add(b, b)) == Nat.mul(2n, n) : Nat}:
  sum(b, b, n, Nat.add(n, 0n), h, e, Equal.trans(Nat, U32.to_nat(b), n, Nat.add(n, 0n), e, Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n))))

def Turn.test(y: Rt.Layout) -> Bool:
  match y:
    case Rt.Layout{_, +b, _, _, _, +f, _, _}:
      M.Twice.fits(13n, f) && (Sum.fits(b, b) && U32.is_le(M.Twice(13n, f), U32.add(b, b)))

# a grow has at most twice the words of the nursery
def turn.le(y: Rt.Layout, +h: {Turn.test(y) == True{} : Bool}) -> Sp.Le(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nat.mul(2n, Rt.Layout.nursery(y))):
  match y:
    case Rt.Layout{_, +b, _, _, _, +f, _, _}:
      +t = M.Twice.fits(13n, f)
      +u = Sum.fits(b, b)
      +v = U32.is_le(M.Twice(13n, f), U32.add(b, b))
      +r = K.and.r(t, u && v, h)
      %Double.eq(b, U32.to_nat(b), K.and.l(u, v, r), {==}) : {Nat.is_le(Nat.mul(U32.to_nat(f), Nt.Page.words()), _) == True{} : Bool}
      %M.pages.twice(U32.to_nat(f)) : {Nat.is_le(_, U32.to_nat(U32.add(b, b))) == True{} : Bool}
      %M.lit.twice(13n, f, K.and.l(t, u && v, h)) : {Nat.is_le(_, U32.to_nat(U32.add(b, b))) == True{} : Bool}
      M.lit.le(M.Twice(13n, f), U32.add(b, b), K.and.r(u, v, r))

def Again.u32(+b: U32, +c: U32) -> U32:
  +s = U32.add(b, c)
  U32.add(U32.add(s, s), 126)

def Again.test(y: Rt.Layout, +k: U32) -> Bool:
  match y:
    case Rt.Layout{_, +b, +c, _, _, _, _, _}:
      +s = U32.add(b, c)
      Sum.fits(b, c) && (Sum.fits(s, s) && (Sum.fits(U32.add(s, s), 126) && U32.is_le(Again.u32(b, c), k)))

def again.le(y: Rt.Layout, +k: U32, +h: {Again.test(y, k) == True{} : Bool}) -> Sp.Le(Rt.Layout.again(y), U32.to_nat(k)):
  match y:
    case Rt.Layout{_, +b, +c, _, _, _, _, _}:
      +s = U32.add(b, c)
      +n = Nat.add(U32.to_nat(b), U32.to_nat(c))
      +t1 = Sum.fits(b, c)
      +t2 = Sum.fits(s, s)
      +t3 = Sum.fits(U32.add(s, s), 126)
      +t4 = U32.is_le(Again.u32(b, c), k)
      +r1 = K.and.r(t1, t2 && (t3 && t4), h)
      +r2 = K.and.r(t2, t3 && t4, r1)
      +e = sum(b, c, U32.to_nat(b), U32.to_nat(c), K.and.l(t1, t2 && (t3 && t4), h), {==}, {==})
      %sum(U32.add(s, s), 126, Nat.mul(2n, n), 126n, K.and.l(t3, t4, r2), Double.eq(s, n, K.and.l(t2, t3 && t4, r1), e), {==}) : {Nat.is_le(_, U32.to_nat(k)) == True{} : Bool}
      M.lit.le(Again.u32(b, c), k, K.and.r(t3, t4, r2))

def fine(+y: Rt.Layout, h1: {Start.test(y) == True{} : Bool}, h2: {Spare.test(y) == True{} : Bool}, h3: {Nursery.test(y) == True{} : Bool}, h4: {Old.test(y) == True{} : Bool},
  h5: {Grow.test(y) == True{} : Bool}, h6: {Slack.test(y, Sp.Ask.most()) == True{} : Bool}, h7: {Input.test(y, Sp.Ask.most()) == True{} : Bool}, h8: {Most.test(y, Sp.Pages.most()) == True{} : Bool},
  h9: {Turn.test(y) == True{} : Bool}, h10: {Again.test(y, Sp.Again.most()) == True{} : Bool}) -> Sp.Layout.fine(y):
  (start.le(y, h1), (spare.le(y, h2), (nursery.le(y, h3), (old.le(y, h4), (grow.lt(y, h5), (slack.le(y, Sp.Ask.most(), h6), (input.le(y, Sp.Ask.most(), h7), (most.le(y, Sp.Pages.most(), h8),
    (turn.le(y, h9), again.le(y, Sp.Again.most(), h10))))))))))

def fine.main(~memory: Rt.Layout) -> Sp.Layout.fine(memory):
  fine(memory, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

# The words that every run needs
# ------------------------------

# Need.fixed, and whether its sums have 32 bits
def Fixed.u32(y: Rt.Layout) -> U32:
  match y:
    case Rt.Layout{+a, +b, +c, +d, _, +f, _, _}:
      +s = U32.add(d, U32.add(b, c))
      U32.add(U32.add(a, b), U32.add(U32.add(s, s), U32.add(240, Pages.words(U32.to_nat(f)))))

def Fixed.test(y: Rt.Layout) -> Bool:
  match y:
    case Rt.Layout{+a, +b, +c, +d, _, +f, _, _}:
      +s = U32.add(d, U32.add(b, c))
      +g = Pages.words(U32.to_nat(f))
      Sum.fits(U32.add(a, b), U32.add(U32.add(s, s), U32.add(240, g))) && (Sum.fits(a, b) && (Sum.fits(U32.add(s, s), U32.add(240, g)) &&
        (Sum.fits(s, s) && (Sum.fits(d, U32.add(b, c)) && (Sum.fits(b, c) && (Sum.fits(240, g) && M.Times.fits(U32.to_nat(f), 8192)))))))

def fixed.eq(y: Rt.Layout, +h: {Fixed.test(y) == True{} : Bool}) -> {U32.to_nat(Fixed.u32(y)) == Sp.Need.fixed(y) : Nat}:
  match y:
    case Rt.Layout{+a, +b, +c, +d, _, +f, _, _}:
      +s = U32.add(d, U32.add(b, c))
      +n = U32.to_nat(f)
      +g = Pages.words(n)
      +t1 = Sum.fits(U32.add(a, b), U32.add(U32.add(s, s), U32.add(240, g)))
      +t2 = Sum.fits(a, b)
      +t3 = Sum.fits(U32.add(s, s), U32.add(240, g))
      +t4 = Sum.fits(s, s)
      +t5 = Sum.fits(d, U32.add(b, c))
      +t6 = Sum.fits(b, c)
      +t7 = Sum.fits(240, g)
      +t8 = M.Times.fits(n, 8192)
      +r1 = K.and.r(t1, t2 && (t3 && (t4 && (t5 && (t6 && (t7 && t8))))), h)
      +r2 = K.and.r(t2, t3 && (t4 && (t5 && (t6 && (t7 && t8)))), r1)
      +r3 = K.and.r(t3, t4 && (t5 && (t6 && (t7 && t8))), r2)
      +r4 = K.and.r(t4, t5 && (t6 && (t7 && t8)), r3)
      +r5 = K.and.r(t5, t6 && (t7 && t8), r4)
      +r6 = K.and.r(t6, t7 && t8, r5)
      +old = Nat.add(U32.to_nat(a), U32.to_nat(b))
      +x = Nat.add(U32.to_nat(d), Nat.add(U32.to_nat(b), U32.to_nat(c)))
      +z = Nat.mul(n, Nt.Page.words())
      +ex = sum(d, U32.add(b, c), U32.to_nat(d), Nat.add(U32.to_nat(b), U32.to_nat(c)), K.and.l(t5, t6 && (t7 && t8), r4), {==},
        sum(b, c, U32.to_nat(b), U32.to_nat(c), K.and.l(t6, t7 && t8, r5), {==}, {==}))
      sum(U32.add(a, b), U32.add(U32.add(s, s), U32.add(240, g)), old, Nat.add(Nat.mul(2n, x), Nat.add(Nat.mul(6n, Sp.Roots.most()), z)),
        K.and.l(t1, t2 && (t3 && (t4 && (t5 && (t6 && (t7 && t8))))), h),
        sum(a, b, U32.to_nat(a), U32.to_nat(b), K.and.l(t2, t3 && (t4 && (t5 && (t6 && (t7 && t8)))), r1), {==}, {==}),
        sum(U32.add(s, s), U32.add(240, g), Nat.mul(2n, x), Nat.add(Nat.mul(6n, Sp.Roots.most()), z), K.and.l(t3, t4 && (t5 && (t6 && (t7 && t8))), r2),
          sum(s, s, x, Nat.add(x, 0n), K.and.l(t4, t5 && (t6 && (t7 && t8)), r3), ex, Equal.trans(Nat, U32.to_nat(s), x, Nat.add(x, 0n), ex, Equal.sym(Nat, Nat.add(x, 0n), x, K.add.zero(x)))),
          sum(240, g, Nat.mul(6n, Sp.Roots.most()), z, K.and.l(t7, t8, r6), {==}, pages(n, K.and.r(t7, t8, r6)))))

def fixed.le(+y: Rt.Layout, +k: U32, +h: {Fixed.test(y) == True{} : Bool}, g: {U32.is_le(Fixed.u32(y), k) == True{} : Bool}) -> Sp.Le(Sp.Need.fixed(y), U32.to_nat(k)):
  %fixed.eq(y, h) : {Nat.is_le(_, U32.to_nat(k)) == True{} : Bool}
  M.lit.le(Fixed.u32(y), k, g)

def Sp.layout(memory):
  (fine.main(~memory), fixed.le(memory, 1050000, {==}, {==}))
