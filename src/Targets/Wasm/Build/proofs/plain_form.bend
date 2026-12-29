# Build: how many numbers a program has
# =====================================
#
# A page has 2^w numbers, and there are b pages. For n functions, 16 b 2^w is at most
# 19 n + 2047, and 9 n more when there are fewer than 2^21 functions; and there are fewer than
# 2^21 pages. The functions that find no place in their page come after the pages.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Compiler/Naive/proofs/lin.bend as Li
import ../../Link/impl.bend as Lk
import ../../Link/proofs/num_form.bend as Fo
import ../../Link/proofs/num_slots.bend as L
import ../../Link/proofs/num_whole.bend as W
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32.bend as U321

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# Powers of two
# -------------

def two.up(+x: Nat) -> {Nat.is_le(Nat.add(x, x), Nat.double(x)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.double(x), Nat.add(x, x), Q.twice(x)) : {Nat.is_le(Nat.add(x, x), _) == True{} : Bool}
  K.le.refl(Nat.add(x, x))

def two.down(+x: Nat) -> {Nat.is_le(Nat.double(x), Nat.add(x, x)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.double(x), Nat.add(x, x), Q.twice(x)) : {Nat.is_le(_, Nat.add(x, x)) == True{} : Bool}
  K.le.refl(Nat.add(x, x))

def eight.up(+x: Nat) -> {Nat.is_le(Nat.mul(8n, x), Q.times2(3n, x)) == True{} : Bool}:
  +a = Nat.double(x)
  +b = Nat.double(a)
  +c = Nat.double(b)
  Li.lin([x, a, b, c], [Li.Hy{4n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{2n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}], Li.Ex.mul{8n, Li.Ex.v{0n}}, Li.Ex.v{3n}, {==}, (two.up(x), (two.up(a), (two.up(b), {==}))))

def eight.down(+x: Nat) -> {Nat.is_le(Q.times2(3n, x), Nat.mul(8n, x)) == True{} : Bool}:
  +a = Nat.double(x)
  +b = Nat.double(a)
  +c = Nat.double(b)
  Li.lin([a, x, b, c], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}}], Li.Ex.v{3n}, Li.Ex.mul{8n, Li.Ex.v{1n}}, {==}, (two.down(x), (two.down(a), (two.down(b), {==}))))

def sixteen.up(+x: Nat) -> {Nat.is_le(Nat.mul(16n, x), Q.times2(4n, x)) == True{} : Bool}:
  +a = Q.times2(3n, x)
  Li.lin([x, a, Nat.double(a)], [Li.Hy{2n, Li.Ex.mul{8n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.mul{16n, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (eight.up(x), (two.up(a), {==})))

# 64 x fits into 6 bits more than x
def sixty.up(+x: Nat) -> {Nat.is_le(Nat.mul(64n, x), Q.times2(6n, x)) == True{} : Bool}:
  +a = Q.times2(3n, x)
  Li.lin([x, a, Q.times2(3n, a)], [Li.Hy{8n, Li.Ex.mul{8n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.mul{8n, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.mul{64n, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (eight.up(x), (eight.up(a), {==})))

def bit.up(b: Bool, +m: Nat) -> {Nat.is_le(Nat.double(m), Q.bit(b, m)) == True{} : Bool}:
  match b:
    case True{}:
      Li.lin([Nat.double(m)], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, {==}, {==})
    case False{}:
      K.le.refl(Nat.double(m))

# n halved k times, and then doubled k times
def back(k: Nat, +n: Nat) -> {Nat.is_le(Q.times2(k, Q.halved(k, n)), n) == True{} : Bool}:
  match k:
    case 0n:
      K.le.refl(n)
    case 1n++j:
      +m = Q.half(n)
      %Q.times2.out(j, Q.halved(j, m)) : {Nat.is_le(_, n) == True{} : Bool}
      K.le.trans(Nat.double(Q.times2(j, Q.halved(j, m))), Nat.double(m), n, Dou.times2.le(1n, Q.times2(j, Q.halved(j, m)), m, back(j, m)), (%Q.halves(n) : {Nat.is_le(Nat.double(m), _) == True{} : Bool}; bit.up(Q.odd(n), m)))

def halved.fits(k: Nat, +w: Nat, +n: Nat, h: {N.fits(Nat.add(k, w), n) == True{} : Bool}) -> {N.fits(w, Q.halved(k, n)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n++j:
      halved.fits(j, w, Q.half(n), Q.fits.half(n, Nat.add(j, w), h))

def nineteen(n: Nat) -> {Nat.is_le(Nat.mul(n, 19n), Nat.mul(19n, n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++m:
      Li.lin([Nat.mul(m, 19n), m], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{19n, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.k{19n}, Li.Ex.v{0n}}, Li.Ex.mul{19n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, (nineteen(m), {==}))

def twenty_eight(n: Nat) -> {Nat.is_le(Nat.mul(n, 28n), Nat.mul(28n, n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++m:
      Li.lin([Nat.mul(m, 28n), m], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{28n, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.k{28n}, Li.Ex.v{0n}}, Li.Ex.mul{28n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, (twenty_eight(m), {==}))

# The pages
# ---------

# how many pages there are, when each one has 2^w numbers, with j numbers for 16 functions. i
# is j, and k is 2^(4 + w) - 1
def Many(+n: Nat, +i: U32, +c: U32, +w: Nat) -> Nat:
  U32.to_nat(U32.shrn(U32.add(U32.mul(U32.from_nat(n), i), c), Nat.add(4n, w)))

def many.is(+n: Nat, +j: Nat, +i: U32, +k: Nat, +e: Nat, +c: U32, +w: Nat, ei: {i == U32.from_nat(j) : U32}, ec: {c == U32.from_nat(k) : U32}, ew: {e == Nat.add(4n, w) : Nat}, +hn: {N.fits(27n, n) == True{} : Bool}, +hx: {N.fits(32n, Nat.add(Nat.mul(n, j), k)) == True{} : Bool}) -> {Many(n, i, c, w) == Q.halved(e, Nat.add(Nat.mul(n, j), k)) : Nat}:
  +x = Nat.add(Nat.mul(n, j), k)
  %ew : {U32.to_nat(U32.shrn(U32.add(U32.mul(U32.from_nat(n), i), c), _)) == Q.halved(e, x) : Nat}
  %Equal.sym(U32, c, U32.from_nat(k), ec) : {U32.to_nat(U32.shrn(U32.add(U32.mul(U32.from_nat(n), i), _), e)) == Q.halved(e, x) : Nat}
  %Equal.sym(U32, i, U32.from_nat(j), ei) : {U32.to_nat(U32.shrn(U32.add(U32.mul(U32.from_nat(n), _), U32.from_nat(k)), e)) == Q.halved(e, x) : Nat}
  %Equal.sym(U32, U32.mul(U32.from_nat(n), U32.from_nat(j)), U32.from_nat(Nat.mul(n, j)), Fo.mul.u32(n, j, N.fits.more(27n, 5n, n, hn))) : {U32.to_nat(U32.shrn(U32.add(_, U32.from_nat(k)), e)) == Q.halved(e, x) : Nat}
  %Equal.sym(U32, U32.add(U32.from_nat(Nat.mul(n, j)), U32.from_nat(k)), U32.from_nat(x), U.add(Nat.mul(n, j), k)) : {U32.to_nat(U32.shrn(_, e)) == Q.halved(e, x) : Nat}
  %Equal.sym(U32, U32.shrn(U32.from_nat(x), e), U32.from_nat(Q.halved(e, x)), U321.shrn(e, x, hx)) : {U32.to_nat(_) == Q.halved(e, x) : Nat}
  U321.to.from(Q.halved(e, x), N.fits.le(32n, Q.halved(e, x), x, Fo.halved.le(e, x), hx))

def numbers.of(+n: Nat, +j: Nat, +i: U32, +k: Nat, +e: Nat, +c: U32, +w: Nat, ei: {i == U32.from_nat(j) : U32}, ec: {c == U32.from_nat(k) : U32}, ew: {e == Nat.add(4n, w) : Nat}, +hn: {N.fits(27n, n) == True{} : Bool}, +hx: {N.fits(32n, Nat.add(Nat.mul(n, j), k)) == True{} : Bool}) -> {Nat.is_le(Q.times2(e, Many(n, i, c, w)), Nat.add(Nat.mul(n, j), k)) == True{} : Bool}:
  +x = Nat.add(Nat.mul(n, j), k)
  %Equal.sym(Nat, Many(n, i, c, w), Q.halved(e, x), many.is(n, j, i, k, e, c, w, ei, ec, ew, hn, hx)) : {Nat.is_le(Q.times2(e, _), x) == True{} : Bool}
  back(e, x)

# what a program of few functions has more, 16 times: 28 numbers for 16 functions, not 19
def More(few: Bool, n: Nat) -> Nat:
  match few:
    case True{}:
      Nat.mul(9n, n)
    case False{}:
      0n

def more.le(b: Bool, +n: Nat) -> {Nat.is_le(More(b, n), Nat.mul(9n, n)) == True{} : Bool}:
  match b:
    case True{}:
      K.le.refl(Nat.mul(9n, n))
    case False{}:
      K.le.of_zero(Nat.mul(9n, n))

def Extra(+l: Lk.Linked) -> Nat:
  More(Fo.Few(Lk.Linked.count(l)), Lk.Linked.count(l))

def few.fits(+n: Nat, +hn: {N.fits(27n, n) == True{} : Bool}, eb: {Fo.Few(n) == True{} : Bool}) -> {N.fits(27n, Nat.add(Nat.mul(n, 28n), 511n)) == True{} : Bool}:
  Fo.few.sum(n, 511n, Fo.few.bits(n, hn, eb), {==})

def numbers.if(b: Bool, +n: Nat, +hn: {N.fits(27n, n) == True{} : Bool}, eb: {Fo.Few(n) == b : Bool}) ->
  {Nat.is_le(Nat.mul(16n, Q.times2(Lk.Form.places(Lk.Form.pick(b, U32.from_nat(n))), U32.to_nat(Lk.Form.count(Lk.Form.pick(b, U32.from_nat(n)))))), Nat.add(Nat.add(Nat.mul(19n, n), 2047n), More(b, n))) == True{} : Bool}:
  match b:
    case True{}:
      +x = Q.times2(5n, Many(n, 28, 511, 5n))
      Li.lin([x, Q.times2(4n, x), Nat.mul(n, 28n), n], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{511n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.mul{28n, Li.Ex.v{3n}}}], Li.Ex.mul{16n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{19n, Li.Ex.v{3n}}, Li.Ex.k{2047n}}, Li.Ex.mul{9n, Li.Ex.v{3n}}}, {==},
        (sixteen.up(x), (numbers.of(n, 28n, 28, 511n, 9n, 511, 5n, {==}, {==}, {==}, hn, N.fits.more(27n, 5n, Nat.add(Nat.mul(n, 28n), 511n), few.fits(n, hn, eb))), (twenty_eight(n), {==}))))
    case False{}:
      +x = Q.times2(7n, Many(n, 19, 2047, 7n))
      Li.lin([x, Q.times2(4n, x), Nat.mul(n, 19n), n], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{2047n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.mul{19n, Li.Ex.v{3n}}}], Li.Ex.mul{16n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{19n, Li.Ex.v{3n}}, Li.Ex.k{2047n}}, Li.Ex.k{0n}}, {==},
        (sixteen.up(x), (numbers.of(n, 19n, 19, 2047n, 11n, 2047, 7n, {==}, {==}, {==}, hn, Fo.sum.fits(n, 2047n, hn, {==})), (nineteen(n), {==}))))

# FACT: how many numbers the pages have
def numbers(+l: Lk.Linked, +h: {N.fits(27n, Lk.Linked.count(l)) == True{} : Bool}) -> {Nat.is_le(Nat.mul(16n, Q.times2(W.W(l), W.Wide(l))), Nat.add(Nat.add(Nat.mul(19n, Lk.Linked.count(l)), 2047n), Extra(l))) == True{} : Bool}:
  +n = Lk.Linked.count(l)
  numbers.if(Fo.Few(n), n, h, {==})

# Few pages
# ---------

def wide.if(b: Bool, +n: Nat, +hn: {N.fits(27n, n) == True{} : Bool}, eb: {Fo.Few(n) == b : Bool}) -> {N.fits(21n, U32.to_nat(Lk.Form.count(Lk.Form.pick(b, U32.from_nat(n))))) == True{} : Bool}:
  match b:
    case True{}:
      +x = Nat.add(Nat.mul(n, 28n), 511n)
      +hx = few.fits(n, hn, eb)
      %Equal.sym(Nat, Many(n, 28, 511, 5n), Q.halved(9n, x), many.is(n, 28n, 28, 511n, 9n, 511, 5n, {==}, {==}, {==}, hn, N.fits.more(27n, 5n, x, hx))) : {N.fits(21n, _) == True{} : Bool}
      N.fits.more(18n, 3n, Q.halved(9n, x), halved.fits(9n, 18n, x, hx))
    case False{}:
      +x = Nat.add(Nat.mul(n, 19n), 2047n)
      %Equal.sym(Nat, Many(n, 19, 2047, 7n), Q.halved(11n, x), many.is(n, 19n, 19, 2047n, 11n, 2047, 7n, {==}, {==}, {==}, hn, Fo.sum.fits(n, 2047n, hn, {==}))) : {N.fits(21n, _) == True{} : Bool}
      halved.fits(11n, 21n, x, Fo.sum.fits(n, 2047n, hn, {==}))

# FACT: there are fewer than 2^21 pages
def wide(+l: Lk.Linked, +h: {N.fits(27n, Lk.Linked.count(l)) == True{} : Bool}) -> {N.fits(21n, W.Wide(l)) == True{} : Bool}:
  +n = Lk.Linked.count(l)
  wide.if(Fo.Few(n), n, h, {==})

# All numbers
# -----------

# FACT: how many numbers there are
def size(+l: Lk.Linked, +h: {N.fits(27n, Lk.Linked.count(l)) == True{} : Bool}) -> {Nat.is_le(Nat.mul(16n, Lk.Linked.size(l)), Nat.add(Nat.mul(16n, W.End(l)), Nat.add(Nat.add(Nat.add(Nat.mul(19n, Lk.Linked.count(l)), 2047n), Extra(l)), Nat.mul(16n, L.Len(W.Over(l)))))) == True{} : Bool}:
  +p = Q.times2(W.W(l), W.Wide(l))
  +q = Nat.mul(W.Wide(l), Lk.Pages.half(W.W(l)))
  +e = W.End(l)
  +o = L.Len(W.Over(l))
  +n = Lk.Linked.count(l)
  +v = Extra(l)
  %Equal.sym(Nat, q, p, W.pages.len(l)) : {Nat.is_le(Nat.mul(16n, Nat.add(e, Nat.add(_, o))), Nat.add(Nat.mul(16n, e), Nat.add(Nat.add(Nat.add(Nat.mul(19n, n), 2047n), v), Nat.mul(16n, o)))) == True{} : Bool}
  Li.lin([p, n, e, o, v], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{19n, Li.Ex.v{1n}}, Li.Ex.k{2047n}}, Li.Ex.v{4n}}}], Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}},
    Li.Ex.add{Li.Ex.mul{16n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.mul{19n, Li.Ex.v{1n}}, Li.Ex.k{2047n}}, Li.Ex.v{4n}}, Li.Ex.mul{16n, Li.Ex.v{3n}}}}, {==}, (numbers(l, h), {==}))
