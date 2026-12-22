# Build: how many numbers a program has
# =====================================
#
# A page has 2^w numbers, and there are b pages. For n functions, 16 b 2^w is at most
# 19 n + 2047; and there are fewer than 2^21 pages. The functions that find no place in their
# page come after the pages.

import Base
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/sums.bend as U
import ../../shared/wasm/index.bend as Ix
import ../../shared/wasm/host.bend as H
import ../../shared/wasm/access.bend as A
import ../../Naive/proofs/lin.bend as Li
import ../../Link/impl.bend as Lk
import ../../Link/proofs/num_form.bend as Fo
import ../../Link/proofs/num_slots.bend as L
import ../../Link/proofs/num_whole.bend as W

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# Powers of two
# -------------

def two.up(+x: Nat) -> Le(Nat.add(x, x), Nat.double(x)):
  %Equal.sym(Nat, Nat.double(x), Nat.add(x, x), Q.twice(x)) : Le(Nat.add(x, x), _)
  K.le.refl(Nat.add(x, x))

def two.down(+x: Nat) -> Le(Nat.double(x), Nat.add(x, x)):
  %Equal.sym(Nat, Nat.double(x), Nat.add(x, x), Q.twice(x)) : Le(_, Nat.add(x, x))
  K.le.refl(Nat.add(x, x))

def eight.up(+x: Nat) -> Le(Nat.mul(8n, x), Q.times2(3n, x)):
  +a = Nat.double(x)
  +b = Nat.double(a)
  +c = Nat.double(b)
  Li.lin([x, a, b, c], [Li.Hy{4n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{2n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}], Li.Ex.mul{8n, Li.Ex.v{0n}}, Li.Ex.v{3n}, {==}, (two.up(x), (two.up(a), (two.up(b), {==}))))

def eight.down(+x: Nat) -> Le(Q.times2(3n, x), Nat.mul(8n, x)):
  +a = Nat.double(x)
  +b = Nat.double(a)
  +c = Nat.double(b)
  Li.lin([a, x, b, c], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}}], Li.Ex.v{3n}, Li.Ex.mul{8n, Li.Ex.v{1n}}, {==}, (two.down(x), (two.down(a), (two.down(b), {==}))))

def sixteen.up(+x: Nat) -> Le(Nat.mul(16n, x), Q.times2(4n, x)):
  +a = Q.times2(3n, x)
  Li.lin([x, a, Nat.double(a)], [Li.Hy{2n, Li.Ex.mul{8n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.mul{16n, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (eight.up(x), (two.up(a), {==})))

# 64 x fits into 6 bits more than x
def sixty.up(+x: Nat) -> Le(Nat.mul(64n, x), Q.times2(6n, x)):
  +a = Q.times2(3n, x)
  Li.lin([x, a, Q.times2(3n, a)], [Li.Hy{8n, Li.Ex.mul{8n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.mul{8n, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.mul{64n, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (eight.up(x), (eight.up(a), {==})))

def bit.up(b: Bool, +m: Nat) -> Le(Nat.double(m), Q.bit(b, m)):
  match b:
    case True{}:
      Li.lin([Nat.double(m)], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, {==}, {==})
    case False{}:
      K.le.refl(Nat.double(m))

# n halved k times, and then doubled k times
def back(k: Nat, +n: Nat) -> Le(Q.times2(k, Q.halved(k, n)), n):
  match k:
    case 0n:
      K.le.refl(n)
    case 1n++j:
      +m = Q.half(n)
      %Q.times2.out(j, Q.halved(j, m)) : Le(_, n)
      K.le.trans(Nat.double(Q.times2(j, Q.halved(j, m))), Nat.double(m), n, A.times2.le(1n, Q.times2(j, Q.halved(j, m)), m, back(j, m)), (%Q.halves(n) : Le(Nat.double(m), _); bit.up(Q.odd(n), m)))

def halved.fits(k: Nat, +w: Nat, +n: Nat, h: {N.fits(Nat.add(k, w), n) == True{} : Bool}) -> {N.fits(w, Q.halved(k, n)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n++j:
      halved.fits(j, w, Q.half(n), Q.fits.half(n, Nat.add(j, w), h))

def nineteen(n: Nat) -> Le(Nat.mul(n, 19n), Nat.mul(19n, n)):
  match n:
    case 0n:
      {==}
    case 1n++m:
      Li.lin([Nat.mul(m, 19n), m], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{19n, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.k{19n}, Li.Ex.v{0n}}, Li.Ex.mul{19n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, (nineteen(m), {==}))

# The pages
# ---------

# how many pages there are, when each one has 2^w numbers: k is 2^(4 + w) - 1
def Many(+n: Nat, +c: U32, +w: Nat) -> Nat:
  U32.to_nat(U32.shrn(U32.add(U32.mul(U32.from_nat(n), 19), c), Nat.add(4n, w)))

def many.is(+n: Nat, +k: Nat, +e: Nat, +c: U32, +w: Nat, ec: {c == U32.from_nat(k) : U32}, ew: {e == Nat.add(4n, w) : Nat}, +hn: {N.fits(27n, n) == True{} : Bool}, +hk: {N.fits(29n, k) == True{} : Bool}) -> {Many(n, c, w) == Q.halved(e, Nat.add(Nat.mul(n, 19n), k)) : Nat}:
  +x = Nat.add(Nat.mul(n, 19n), k)
  +hx = Fo.sum.fits(n, k, hn, hk)
  %ew : {U32.to_nat(U32.shrn(U32.add(U32.mul(U32.from_nat(n), 19), c), _)) == Q.halved(e, x) : Nat}
  %Equal.sym(U32, c, U32.from_nat(k), ec) : {U32.to_nat(U32.shrn(U32.add(U32.mul(U32.from_nat(n), 19), _), e)) == Q.halved(e, x) : Nat}
  %Equal.sym(U32, U32.mul(U32.from_nat(n), U32.from_nat(19n)), U32.from_nat(Nat.mul(n, 19n)), Fo.mul.u32(n, 19n, N.fits.more(27n, 5n, n, hn))) : {U32.to_nat(U32.shrn(U32.add(_, U32.from_nat(k)), e)) == Q.halved(e, x) : Nat}
  %Equal.sym(U32, U32.add(U32.from_nat(Nat.mul(n, 19n)), U32.from_nat(k)), U32.from_nat(x), U.add(Nat.mul(n, 19n), k)) : {U32.to_nat(U32.shrn(_, e)) == Q.halved(e, x) : Nat}
  %Equal.sym(U32, U32.shrn(U32.from_nat(x), e), U32.from_nat(Q.halved(e, x)), H.shrn(e, x, hx)) : {U32.to_nat(_) == Q.halved(e, x) : Nat}
  Ix.to.from(Q.halved(e, x), N.fits.le(32n, Q.halved(e, x), x, Fo.halved.le(e, x), hx))

def numbers.of(+n: Nat, +k: Nat, +e: Nat, +c: U32, +w: Nat, ec: {c == U32.from_nat(k) : U32}, ew: {e == Nat.add(4n, w) : Nat}, +hn: {N.fits(27n, n) == True{} : Bool}, +hk: {N.fits(29n, k) == True{} : Bool}) -> Le(Q.times2(e, Many(n, c, w)), Nat.add(Nat.mul(n, 19n), k)):
  +x = Nat.add(Nat.mul(n, 19n), k)
  %Equal.sym(Nat, Many(n, c, w), Q.halved(e, x), many.is(n, k, e, c, w, ec, ew, hn, hk)) : Le(Q.times2(e, _), x)
  back(e, x)

def numbers.if(a: Bool, b: Bool, c: Bool, +n: Nat, +hn: {N.fits(27n, n) == True{} : Bool}) ->
  Le(Nat.mul(16n, Q.times2(Lk.Form.places(Lk.Form.pick(a, b, c, U32.from_nat(n))), U32.to_nat(Lk.Form.count(Lk.Form.pick(a, b, c, U32.from_nat(n)))))), Nat.add(Nat.mul(19n, n), 2047n)):
  match a b c:
    case True{} _ _:
      +x = Q.times2(4n, Many(n, 255, 4n))
      Li.lin([x, Q.times2(4n, x), Nat.mul(n, 19n), n], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{255n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.mul{19n, Li.Ex.v{3n}}}], Li.Ex.mul{16n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{19n, Li.Ex.v{3n}}, Li.Ex.k{2047n}}, {==}, (sixteen.up(x), (numbers.of(n, 255n, 8n, 255, 4n, {==}, {==}, hn, {==}), (nineteen(n), {==}))))
    case False{} True{} _:
      +x = Q.times2(5n, Many(n, 511, 5n))
      Li.lin([x, Q.times2(4n, x), Nat.mul(n, 19n), n], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{511n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.mul{19n, Li.Ex.v{3n}}}], Li.Ex.mul{16n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{19n, Li.Ex.v{3n}}, Li.Ex.k{2047n}}, {==}, (sixteen.up(x), (numbers.of(n, 511n, 9n, 511, 5n, {==}, {==}, hn, {==}), (nineteen(n), {==}))))
    case False{} False{} True{}:
      +x = Q.times2(6n, Many(n, 1023, 6n))
      Li.lin([x, Q.times2(4n, x), Nat.mul(n, 19n), n], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{1023n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.mul{19n, Li.Ex.v{3n}}}], Li.Ex.mul{16n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{19n, Li.Ex.v{3n}}, Li.Ex.k{2047n}}, {==}, (sixteen.up(x), (numbers.of(n, 1023n, 10n, 1023, 6n, {==}, {==}, hn, {==}), (nineteen(n), {==}))))
    case False{} False{} False{}:
      +x = Q.times2(7n, Many(n, 2047, 7n))
      Li.lin([x, Q.times2(4n, x), Nat.mul(n, 19n), n], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{2047n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.mul{19n, Li.Ex.v{3n}}}], Li.Ex.mul{16n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{19n, Li.Ex.v{3n}}, Li.Ex.k{2047n}}, {==}, (sixteen.up(x), (numbers.of(n, 2047n, 11n, 2047, 7n, {==}, {==}, hn, {==}), (nineteen(n), {==}))))

# FACT: how many numbers the pages have
def numbers(+l: Lk.Linked, +h: {N.fits(27n, Lk.Linked.count(l)) == True{} : Bool}) -> Le(Nat.mul(16n, Q.times2(W.W(l), W.Wide(l))), Nat.add(Nat.mul(19n, Lk.Linked.count(l)), 2047n)):
  +n = Lk.Linked.count(l)
  numbers.if(U32.is_lt(U32.from_nat(n), 217), U32.is_lt(U32.from_nat(n), 433), U32.is_lt(U32.from_nat(n), 865), n, h)

# Few pages
# ---------

# fewer than 865 functions
def small(+n: Nat, +hn: {N.fits(27n, n) == True{} : Bool}, h: {U32.is_lt(U32.from_nat(n), 865) == True{} : Bool}) -> {N.fits(10n, n) == True{} : Bool}:
  A.fits.lt(10n, n, K.lt.le.lt(n, U32.to_nat(865), Q.times2(10n, 1n), (%Ix.to.from(n, N.fits.more(27n, 5n, n, hn)) : {Nat.is_lt(_, U32.to_nat(865)) == True{} : Bool}; Q.lt.nat(U32.from_nat(n), 865, h)), {==}))

def tiny.fits(+n: Nat, +k: Nat, +e: Nat, +c: U32, +w: Nat, ec: {c == U32.from_nat(k) : U32}, ew: {e == Nat.add(4n, w) : Nat}, +hn: {N.fits(27n, n) == True{} : Bool}, +hk: {N.fits(15n, k) == True{} : Bool}, +h: {N.fits(10n, n) == True{} : Bool}) -> {N.fits(21n, Many(n, c, w)) == True{} : Bool}:
  +x = Nat.add(Nat.mul(n, 19n), k)
  %Equal.sym(Nat, Many(n, c, w), Q.halved(e, x), many.is(n, k, e, c, w, ec, ew, hn, N.fits.more(15n, 14n, k, hk))) : {N.fits(21n, _) == True{} : Bool}
  N.fits.le(21n, Q.halved(e, x), x, Fo.halved.le(e, x), N.fits.more(16n, 5n, x, U.fits.sum(Nat.mul(n, 19n), k, 15n, U.fits.mul(10n, 5n, n, 19n, h, {==}), hk)))

def wide.if(a: Bool, b: Bool, c: Bool, +n: Nat, +hn: {N.fits(27n, n) == True{} : Bool}, ea: {U32.is_lt(U32.from_nat(n), 217) == a : Bool}, eb: {U32.is_lt(U32.from_nat(n), 433) == b : Bool}, ec: {U32.is_lt(U32.from_nat(n), 865) == c : Bool}) ->
  {N.fits(21n, U32.to_nat(Lk.Form.count(Lk.Form.pick(a, b, c, U32.from_nat(n))))) == True{} : Bool}:
  match a b c:
    case True{} _ _:
      tiny.fits(n, 255n, 8n, 255, 4n, {==}, {==}, hn, {==}, small(n, hn, Q.lt.trans(U32.from_nat(n), 217, 865, ea, {==})))
    case False{} True{} _:
      tiny.fits(n, 511n, 9n, 511, 5n, {==}, {==}, hn, {==}, small(n, hn, Q.lt.trans(U32.from_nat(n), 433, 865, eb, {==})))
    case False{} False{} True{}:
      tiny.fits(n, 1023n, 10n, 1023, 6n, {==}, {==}, hn, {==}, small(n, hn, ec))
    case False{} False{} False{}:
      +x = Nat.add(Nat.mul(n, 19n), 2047n)
      %Equal.sym(Nat, Many(n, 2047, 7n), Q.halved(11n, x), many.is(n, 2047n, 11n, 2047, 7n, {==}, {==}, hn, {==})) : {N.fits(21n, _) == True{} : Bool}
      halved.fits(11n, 21n, x, Fo.sum.fits(n, 2047n, hn, {==}))

# FACT: there are fewer than 2^21 pages
def wide(+l: Lk.Linked, +h: {N.fits(27n, Lk.Linked.count(l)) == True{} : Bool}) -> {N.fits(21n, W.Wide(l)) == True{} : Bool}:
  +n = Lk.Linked.count(l)
  wide.if(U32.is_lt(U32.from_nat(n), 217), U32.is_lt(U32.from_nat(n), 433), U32.is_lt(U32.from_nat(n), 865), n, h, {==}, {==}, {==})

# All numbers
# -----------

# FACT: how many numbers there are
def size(+l: Lk.Linked, +h: {N.fits(27n, Lk.Linked.count(l)) == True{} : Bool}) -> Le(Nat.mul(16n, Lk.Linked.size(l)), Nat.add(Nat.mul(16n, W.End(l)), Nat.add(Nat.add(Nat.mul(19n, Lk.Linked.count(l)), 2047n), Nat.mul(16n, L.Len(W.Over(l)))))):
  +p = Q.times2(W.W(l), W.Wide(l))
  +q = Nat.mul(W.Wide(l), Lk.Pages.half(W.W(l)))
  +e = W.End(l)
  +o = L.Len(W.Over(l))
  +n = Lk.Linked.count(l)
  %Equal.sym(Nat, q, p, W.pages.len(l)) : Le(Nat.mul(16n, Nat.add(e, Nat.add(_, o))), Nat.add(Nat.mul(16n, e), Nat.add(Nat.add(Nat.mul(19n, n), 2047n), Nat.mul(16n, o))))
  Li.lin([p, n, e, o], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{19n, Li.Ex.v{1n}}, Li.Ex.k{2047n}}}], Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{19n, Li.Ex.v{1n}}, Li.Ex.k{2047n}}, Li.Ex.mul{16n, Li.Ex.v{3n}}}}, {==}, (numbers(l, h), {==}))
