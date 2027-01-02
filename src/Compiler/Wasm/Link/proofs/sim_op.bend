# Link: the code of an operation
# ==============================
#
# For each operation, what its two parts (Em.Op.mid, Em.Op.fin) compute on the halves of the
# words that it takes. The sums of addresses are sums of numbers in 64 bits.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Book/impl.bend as Bk
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../shared/proofs/access.bend as A
import ../../../../Shared/proofs/eight.bend as Ei
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/frag.bend as Fg
import ./place.bend as Pc
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../Spirv/Link/proofs/terms.bend as Te

# Results
# -------

# the code xs leaves the word of the halves a and b
def Gives(-p: Pc.Pl, -xs: Pc.Is(), -su: Pc.Els(), -h: U32, -l: U32, -ps: Pc.Is(), -a: U32, -b: U32, -st: Pc.Els()) -> Data:
  Pc.Runs(p, xs, su, h, l, ps, Con{Fg.El.w{a, b}, st})

def as(-p: Pc.Pl, -xs: Pc.Is(), -su: Pc.Els(), -h: U32, -l: U32, -ps: Pc.Is(), -st: Pc.Els(), -a: U32, -b: U32, -c: U32, -d: U32, ea: {a == c : U32}, eb: {b == d : U32}, g: Gives(p, xs, su, h, l, ps, a, b, st)) -> Gives(p, xs, su, h, l, ps, c, d, st):
  %ea : Gives(p, xs, su, h, l, ps, _, d, st)
  %eb : Gives(p, xs, su, h, l, ps, a, _, st)
  g

def both(-p: Pc.Pl, -xs: Pc.Is(), -su: Pc.Els(), -h: U32, -l: U32, -ps: Pc.Is(), -st: Pc.Els(), -a: U32, -b: U32, -c: U32, -d: U32, e: K.P2({a == c : U32}, {b == d : U32}), g: Gives(p, xs, su, h, l, ps, a, b, st)) -> Gives(p, xs, su, h, l, ps, c, d, st):
  (ea, eb) = e
  as(p, xs, su, h, l, ps, st, a, b, c, d, ea, eb, g)

# the same, from the words of 64 bits
def word(-p: Pc.Pl, -xs: Pc.Is(), -su: Pc.Els(), -h: U32, -l: U32, -ps: Pc.Is(), -st: Pc.Els(), +a: U32, +b: U32, +c: U32, +d: U32, e: {H.W64(a, b) == H.W64(c, d) : Word(64n)}, g: Gives(p, xs, su, h, l, ps, a, b, st)) -> Gives(p, xs, su, h, l, ps, c, d, st):
  both(p, xs, su, h, l, ps, st, a, b, c, d, H.inj(a, b, c, d, e), g)

# the two halves of 8 a
def Ah(a: Nat) -> U32:
  Te.shrn.of2(a)

def Al(a: Nat) -> U32:
  U32.shln(U32.from_nat(a), 3n)

# Sums
# ----

# the halves of a sum, and of a difference
def sum(+h1: U32, +l1: U32, +n: Nat, +h2: U32, +l2: U32, +m: Nat, a: {H.W64(h1, l1) == N.from(64n, n) : Word(64n)}, b: {H.W64(h2, l2) == N.from(64n, m) : Word(64n)}) ->
  {H.W64(H.plus(h1, h2, H.carry(l1, l2)), U32.add(l1, l2)) == N.from(64n, Nat.add(n, m)) : Word(64n)}:
  -t1 = N.from(64n, Nat.add(n, m))
  %H.add(h1, l1, h2, l2) : {_ == t1 : Word(64n)}
  %Equal.sym(Word(64n), H.W64(h1, l1), N.from(64n, n), a) : {Word.add(64n, _, H.W64(h2, l2)) == t1 : Word(64n)}
  %Equal.sym(Word(64n), H.W64(h2, l2), N.from(64n, m), b) : {Word.add(64n, N.from(64n, n), _) == t1 : Word(64n)}
  N.add(n, m, 64n)

def num(+n: Nat, f: K.Yes(N.fits(32n, n))) -> {H.W64(0, U.U(n)) == N.from(64n, n) : Word(64n)}:
  Q.wide(n, f)

# to a number, or to an address, of a run
def to.num(+n: Nat, -v: Word(64n), +f: K.Yes(N.fits(32n, n)), e: {v == N.from(64n, n) : Word(64n)}) -> {v == H.W64(0, U.U(n)) : Word(64n)}:
  %Equal.sym(Word(64n), H.W64(0, U.U(n)), N.from(64n, n), num(n, f)) : {v == _ : Word(64n)}
  e

# Numbers and addresses
# ---------------------

def add(+p: Pc.Pl, +ps: Pc.Is(), +a: Nat, +i: Nat, +fa: K.Yes(N.fits(32n, a)), +fi: K.Yes(N.fits(32n, i)), +f: K.Yes(N.fits(32n, Nat.add(i, a))), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Gives(p, Em.Op.fin(Nt.Op.add{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(i)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, ps, 0, U32.from_nat(Nat.add(i, a)), st):
  word(p, Em.Op.fin(Nt.Op.add{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(i)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, ps, st, H.plus(0, 0, H.carry(U32.from_nat(a), U32.from_nat(i))), U32.add(U32.from_nat(a), U32.from_nat(i)), 0, U32.from_nat(Nat.add(i, a)), to.num(Nat.add(i, a), H.W64(H.plus(0, 0, H.carry(U32.from_nat(a), U32.from_nat(i))), U32.add(U32.from_nat(a), U32.from_nat(i))), f, (%K.add.comm(a, i) : {H.W64(H.plus(0, 0, H.carry(U32.from_nat(a), U32.from_nat(i))), U32.add(U32.from_nat(a), U32.from_nat(i))) == N.from(64n, _) : Word(64n)}; sum(0, U.U(a), a, 0, U.U(i), i, num(a, fa), num(i, fi)) : {H.W64(H.plus(0, 0, H.carry(U32.from_nat(a), U32.from_nat(i))), U32.add(U32.from_nat(a), U32.from_nat(i))) == N.from(64n, Nat.add(i, a)) : Word(64n)})),
    Pc.frag(p, Em.Op.fin(Nt.Op.add{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}], Con{Fg.El.w{0, U32.from_nat(i)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, Con{Fg.El.w{H.plus(0, 0, H.carry(U32.from_nat(a), U32.from_nat(i))), U32.add(U32.from_nat(a), U32.from_nat(i))}, st}, h, l, r, {==}, {==}))

def add.of2(b: Nat, c: Nat) -> U32:
  U32.add(Al(b), U32.from_nat(c))


def Ew(a: Nat) -> Word(64n):
  N.from(64n, Q.times2(3n, a))

def eight(+a: Nat, f: K.Yes(N.fits(32n, a))) -> {H.W64(Ah(a), Al(a)) == Ew(a) : Word(64n)}:
  Ei.word(a, f)

def less(+h1: U32, +l1: U32, +n: Nat, +h2: U32, +l2: U32, +m: Nat, a: {H.W64(h1, l1) == N.from(64n, n) : Word(64n)}, b: {H.W64(h2, l2) == N.from(64n, m) : Word(64n)}, +g: K.Yes(Nat.is_le(m, n))) ->
  {H.W64(H.minus(h1, h2, U32.is_ge(l1, l2)), U32.sub(l1, l2)) == N.from(64n, Nat.sub(n, m)) : Word(64n)}:
  -t1 = N.from(64n, Nat.sub(n, m))
  %H.sub(h1, l1, h2, l2) : {_ == t1 : Word(64n)}
  %Equal.sym(Word(64n), H.W64(h1, l1), N.from(64n, n), a) : {Word.sub(64n, _, H.W64(h2, l2)) == t1 : Word(64n)}
  %Equal.sym(Word(64n), H.W64(h2, l2), N.from(64n, m), b) : {Word.sub(64n, N.from(64n, n), _) == t1 : Word(64n)}
  N.sub.le(n, m, 64n, g)

# a shift to the left and to the right by k bits
def left(+k: Nat, +h: U32, +l: U32, +n: Nat, a: {H.W64(h, l) == N.from(64n, n) : Word(64n)}) -> {H.W64(Fg.Shl.hi(k, h, l), Fg.Shl.lo(k, l)) == N.from(64n, Q.times2(k, n)) : Word(64n)}:
  %Fg.shl(k, h, l) : {_ == N.from(64n, Q.times2(k, n)) : Word(64n)}
  %Equal.sym(Word(64n), H.W64(h, l), N.from(64n, n), a) : {Sd.Word.shl_by(64n, k, _) == N.from(64n, Q.times2(k, n)) : Word(64n)}
  Q.shl(k, 64n, n)

def right(+k: Nat, +h: U32, +l: U32, +n: Nat, a: {H.W64(h, l) == N.from(64n, n) : Word(64n)}, +f: K.Yes(N.fits(64n, n))) -> {H.W64(Fg.Shr.hi(k, h, l), Fg.Shr.lo(k, h, l)) == N.from(64n, Q.halved(k, n)) : Word(64n)}:
  %Fg.shr(k, h, l) : {_ == N.from(64n, Q.halved(k, n)) : Word(64n)}
  %Equal.sym(Word(64n), H.W64(h, l), N.from(64n, n), a) : {Sd.Word.shr_by(64n, k, _) == N.from(64n, Q.halved(k, n)) : Word(64n)}
  Q.shr(k, n, 63n, f)

def to.adr(+a: Nat, -v: Word(64n), +f: K.Yes(N.fits(32n, a)), e: {v == Ew(a) : Word(64n)}) -> {v == H.W64(Ah(a), Al(a)) : Word(64n)}:
  %Equal.sym(Word(64n), H.W64(Ah(a), Al(a)), Ew(a), eight(a, f)) : {v == _ : Word(64n)}
  e
# Numbers and addresses
# ---------------------


def plus.of(+a: Nat, +i: Nat, +h: U32, +l: U32, +fa: K.Yes(N.fits(32n, a)), e: {H.W64(h, l) == N.from(64n, Q.times2(3n, i)) : Word(64n)}) -> {H.W64(H.plus(Ah(a), h, H.carry(Al(a), l)), U32.add(Al(a), l)) == Ew(Nat.add(i, a)) : Word(64n)}:
  -t1 = H.W64(H.plus(Ah(a), h, H.carry(Al(a), l)), U32.add(Al(a), l))
  %K.add.comm(a, i) : {t1 == Ew(_) : Word(64n)}
  %Equal.sym(Nat, Q.times2(3n, Nat.add(a, i)), Nat.add(Q.times2(3n, a), Q.times2(3n, i)), Dou.times2.sum(3n, a, i)) : {t1 == N.from(64n, _) : Word(64n)}
  sum(Ah(a), Al(a), Q.times2(3n, a), h, l, Q.times2(3n, i), eight(a, fa), e)

def plus(+p: Pc.Pl, +ps: Pc.Is(), +a: Nat, +i: Nat, +fa: K.Yes(N.fits(32n, a)), +fi: K.Yes(N.fits(32n, i)), +f: K.Yes(N.fits(32n, Nat.add(i, a))), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Gives(p, Em.Op.fin(Nt.Op.plus{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(i)}, Con{Fg.El.w{Ah(a), Al(a)}, st}}, h, l, ps, Ah(Nat.add(i, a)), Al(Nat.add(i, a)), st):
  word(p, Em.Op.fin(Nt.Op.plus{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(i)}, Con{Fg.El.w{Ah(a), Al(a)}, st}}, h, l, ps, st, H.plus(Ah(a), Fg.Shl.hi(3n, 0, U32.from_nat(i)), H.carry(Al(a), Fg.Shl.lo(3n, U32.from_nat(i)))), U32.add(Al(a), Fg.Shl.lo(3n, U32.from_nat(i))), Ah(Nat.add(i, a)), Al(Nat.add(i, a)), to.adr(Nat.add(i, a), H.W64(H.plus(Ah(a), Fg.Shl.hi(3n, 0, U32.from_nat(i)), H.carry(Al(a), Fg.Shl.lo(3n, U32.from_nat(i)))), U32.add(Al(a), Fg.Shl.lo(3n, U32.from_nat(i)))), f, plus.of(a, i, Fg.Shl.hi(3n, 0, U32.from_nat(i)), Fg.Shl.lo(3n, U32.from_nat(i)), fa, left(3n, 0, U.U(i), i, num(i, fi)))),
    Pc.frag(p, Em.Op.fin(Nt.Op.plus{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 3}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shl{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}], Con{Fg.El.w{0, U32.from_nat(i)}, Con{Fg.El.w{Ah(a), Al(a)}, st}}, h, l, Con{Fg.El.w{H.plus(Ah(a), Fg.Shl.hi(3n, 0, U32.from_nat(i)), H.carry(Al(a), Fg.Shl.lo(3n, U32.from_nat(i)))), U32.add(Al(a), Fg.Shl.lo(3n, U32.from_nat(i)))}, st}, h, l, r, {==}, {==}))

def minus.of(+a: Nat, +i: Nat, +h: U32, +l: U32, +fa: K.Yes(N.fits(32n, a)), +g: K.Yes(Nat.is_le(i, a)), e: {H.W64(h, l) == N.from(64n, Q.times2(3n, i)) : Word(64n)}) -> {H.W64(H.minus(Ah(a), h, U32.is_ge(Al(a), l)), U32.sub(Al(a), l)) == Ew(Nat.sub(a, i)) : Word(64n)}:
  %Equal.sym(Nat, Q.times2(3n, Nat.sub(a, i)), Nat.sub(Q.times2(3n, a), Q.times2(3n, i)), (+d = Nat.sub(a, i); -t1 = Nat.add(Q.times2(3n, i), Q.times2(3n, d)); %K.le.sub(i, a, g) : {Q.times2(3n, d) == Nat.sub(Q.times2(3n, _), Q.times2(3n, i)) : Nat}; %Equal.sym(Nat, Q.times2(3n, Nat.add(i, d)), t1, Dou.times2.sum(3n, i, d)) : {Q.times2(3n, d) == Nat.sub(_, Q.times2(3n, i)) : Nat}; Equal.sym(Nat, Nat.sub(t1, Q.times2(3n, i)), Q.times2(3n, d), K.sub.add(Q.times2(3n, i), Q.times2(3n, d))))) : {H.W64(H.minus(Ah(a), h, U32.is_ge(Al(a), l)), U32.sub(Al(a), l)) == N.from(64n, _) : Word(64n)}
  less(Ah(a), Al(a), Q.times2(3n, a), h, l, Q.times2(3n, i), eight(a, fa), e, Dou.times2.le(3n, i, a, g))

def minus(+p: Pc.Pl, +ps: Pc.Is(), +a: Nat, +i: Nat, +fa: K.Yes(N.fits(32n, a)), +fi: K.Yes(N.fits(32n, i)), +g: K.Yes(Nat.is_le(i, a)), +f: K.Yes(N.fits(32n, Nat.sub(a, i))), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Gives(p, Em.Op.fin(Nt.Op.minus{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(i)}, Con{Fg.El.w{Ah(a), Al(a)}, st}}, h, l, ps, Ah(Nat.sub(a, i)), Al(Nat.sub(a, i)), st):
  word(p, Em.Op.fin(Nt.Op.minus{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(i)}, Con{Fg.El.w{Ah(a), Al(a)}, st}}, h, l, ps, st, H.minus(Ah(a), Fg.Shl.hi(3n, 0, U32.from_nat(i)), U32.is_ge(Al(a), Fg.Shl.lo(3n, U32.from_nat(i)))), U32.sub(Al(a), Fg.Shl.lo(3n, U32.from_nat(i))), Ah(Nat.sub(a, i)), Al(Nat.sub(a, i)), to.adr(Nat.sub(a, i), H.W64(H.minus(Ah(a), Fg.Shl.hi(3n, 0, U32.from_nat(i)), U32.is_ge(Al(a), Fg.Shl.lo(3n, U32.from_nat(i)))), U32.sub(Al(a), Fg.Shl.lo(3n, U32.from_nat(i)))), f, minus.of(a, i, Fg.Shl.hi(3n, 0, U32.from_nat(i)), Fg.Shl.lo(3n, U32.from_nat(i)), fa, g, left(3n, 0, U.U(i), i, num(i, fi)))),
    Pc.frag(p, Em.Op.fin(Nt.Op.minus{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 3}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shl{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}], Con{Fg.El.w{0, U32.from_nat(i)}, Con{Fg.El.w{Ah(a), Al(a)}, st}}, h, l, Con{Fg.El.w{H.minus(Ah(a), Fg.Shl.hi(3n, 0, U32.from_nat(i)), U32.is_ge(Al(a), Fg.Shl.lo(3n, U32.from_nat(i)))), U32.sub(Al(a), Fg.Shl.lo(3n, U32.from_nat(i)))}, st}, h, l, r, {==}, {==}))

# Halves
# ------

def half.eq(n: Nat) -> {Q.half(n) == Nt.Nat.half(n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n++m:
      %half.eq(m) : {1n+Q.half(m) == 1n+_ : Nat}
      {==}

def half(+p: Pc.Pl, +ps: Pc.Is(), +a: Nat, +fa: K.Yes(N.fits(32n, a)), +f: K.Yes(N.fits(32n, Nt.Nat.half(a))), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Gives(p, Em.Op.fin(Nt.Op.half{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(a)}, st}, h, l, ps, 0, U32.from_nat(Nt.Nat.half(a)), st):
  word(p, Em.Op.fin(Nt.Op.half{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(a)}, st}, h, l, ps, st, Fg.Shr.hi(1n, 0, U32.from_nat(a)), Fg.Shr.lo(1n, 0, U32.from_nat(a)), 0, U32.from_nat(Nt.Nat.half(a)), to.num(Nt.Nat.half(a), H.W64(Fg.Shr.hi(1n, 0, U32.from_nat(a)), Fg.Shr.lo(1n, 0, U32.from_nat(a))), f, (%half.eq(a) : {H.W64(Fg.Shr.hi(1n, 0, U32.from_nat(a)), Fg.Shr.lo(1n, 0, U32.from_nat(a))) == N.from(64n, _) : Word(64n)}; right(1n, 0, U.U(a), a, num(a, fa), Dv.wide(a, fa)) : {H.W64(Fg.Shr.hi(1n, 0, U32.from_nat(a)), Fg.Shr.lo(1n, 0, U32.from_nat(a))) == N.from(64n, Nt.Nat.half(a)) : Word(64n)})),
    Pc.frag(p, Em.Op.fin(Nt.Op.half{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 1}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}], Con{Fg.El.w{0, U32.from_nat(a)}, st}, h, l, Con{Fg.El.w{Fg.Shr.hi(1n, 0, U32.from_nat(a)), Fg.Shr.lo(1n, 0, U32.from_nat(a))}, st}, h, l, r, {==}, {==}))

# the words that n bytes take
def words.eq(n: Nat) -> {Q.halved(3n, 7n+n) == Nt.Byte.words(n) : Nat}:
  match n:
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
    case 8n++p:
      %words.eq(p) : {1n+Q.halved(3n, 7n+p) == 1n+_ : Nat}
      {==}

def words(+p: Pc.Pl, +ps: Pc.Is(), +a: Nat, +fa: K.Yes(N.fits(32n, a)), +f: K.Yes(N.fits(32n, Nt.Byte.words(a))), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Gives(p, Em.Op.fin(Nt.Op.words{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(a)}, st}, h, l, ps, 0, U32.from_nat(Nt.Byte.words(a)), st):
  word(p, Em.Op.fin(Nt.Op.words{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(a)}, st}, h, l, ps, st, Fg.Shr.hi(3n, H.plus(0, 0, H.carry(U32.from_nat(a), 7)), U32.add(U32.from_nat(a), 7)), Fg.Shr.lo(3n, H.plus(0, 0, H.carry(U32.from_nat(a), 7)), U32.add(U32.from_nat(a), 7)), 0, U32.from_nat(Nt.Byte.words(a)), to.num(Nt.Byte.words(a), H.W64(Fg.Shr.hi(3n, H.plus(0, 0, H.carry(U32.from_nat(a), 7)), U32.add(U32.from_nat(a), 7)), Fg.Shr.lo(3n, H.plus(0, 0, H.carry(U32.from_nat(a), 7)), U32.add(U32.from_nat(a), 7))), f, (%words.eq(a) : {H.W64(Fg.Shr.hi(3n, H.plus(0, 0, H.carry(U32.from_nat(a), 7)), U32.add(U32.from_nat(a), 7)), Fg.Shr.lo(3n, H.plus(0, 0, H.carry(U32.from_nat(a), 7)), U32.add(U32.from_nat(a), 7))) == N.from(64n, _) : Word(64n)}; %K.add.comm(a, 7n) : {H.W64(Fg.Shr.hi(3n, H.plus(0, 0, H.carry(U32.from_nat(a), 7)), U32.add(U32.from_nat(a), 7)), Fg.Shr.lo(3n, H.plus(0, 0, H.carry(U32.from_nat(a), 7)), U32.add(U32.from_nat(a), 7))) == N.from(64n, Q.halved(3n, _)) : Word(64n)}; right(3n, H.plus(0, 0, H.carry(U32.from_nat(a), 7)), U32.add(U32.from_nat(a), 7), Nat.add(a, 7n), sum(0, U.U(a), a, 0, 7, 7n, num(a, fa), num(7n, {==})), U.fits.sum64(a, 7n, fa, {==})))),
    Pc.frag(p, Em.Op.fin(Nt.Op.words{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 7}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}, Fg.Fr.as{C.As.i64{0, 3}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}], Con{Fg.El.w{0, U32.from_nat(a)}, st}, h, l, Con{Fg.El.w{Fg.Shr.hi(3n, H.plus(0, 0, H.carry(U32.from_nat(a), 7)), U32.add(U32.from_nat(a), 7)), Fg.Shr.lo(3n, H.plus(0, 0, H.carry(U32.from_nat(a), 7)), U32.add(U32.from_nat(a), 7))}, st}, h, l, r, {==}, {==}))

# the byte i from the address a on
def Place.word(p: Nt.Place) -> Nat:
  match p:
    case Nt.Place{a, _}:
      a

def Place.rest(p: Nt.Place) -> Nat:
  match p:
    case Nt.Place{_, i}:
      i

def place.sum(x: Nat, +a: Nat) -> {Nat.add(x, Q.times2(3n, a)) == Nat.add(Place.rest(Nt.Place.of(x, a)), Q.times2(3n, Place.word(Nt.Place.of(x, a)))) : Nat}:
  match x:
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
    case 8n++p:
      %place.sum(p, 1n+a) : {Nat.add(8n+p, Q.times2(3n, a)) == _ : Nat}
      Equal.sym(Nat, Nat.add(p, 8n+Q.times2(3n, a)), 8n+Nat.add(p, Q.times2(3n, a)), K.add.swap(8n, p, Q.times2(3n, a)))

def place.few(x: Nat, +a: Nat) -> K.Yes(Nat.is_lt(Place.rest(Nt.Place.of(x, a)), 8n)):
  match x:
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
    case 8n++p:
      place.few(p, 1n+a)

def aligned.bits(b0: Bool, b1: Bool, b2: Bool, +w: Word(61n)) -> {Word.and(64n, WCon{b0, WCon{b1, WCon{b2, w}}}, H.W64(4294967295, 4294967288)) == WCon{False{}, WCon{False{}, WCon{False{}, w}}} : Word(64n)}:
  match b0 b1 b2:
    case False{} False{} False{}:
      Equal.cong(Word(61n), Word(64n), x => WCon{b0, WCon{b0, WCon{b0, x}}}, Word.and(61n, w, W.ones(61n)), w, W.and.ones(61n, w))
    case True{} False{} False{}:
      Equal.cong(Word(61n), Word(64n), x => WCon{b1, WCon{b1, WCon{b1, x}}}, Word.and(61n, w, W.ones(61n)), w, W.and.ones(61n, w))
    case False{} True{} False{}:
      Equal.cong(Word(61n), Word(64n), x => WCon{b0, WCon{b0, WCon{b0, x}}}, Word.and(61n, w, W.ones(61n)), w, W.and.ones(61n, w))
    case True{} True{} False{}:
      Equal.cong(Word(61n), Word(64n), x => WCon{b2, WCon{b2, WCon{b2, x}}}, Word.and(61n, w, W.ones(61n)), w, W.and.ones(61n, w))
    case False{} False{} True{}:
      Equal.cong(Word(61n), Word(64n), x => WCon{b0, WCon{b0, WCon{b0, x}}}, Word.and(61n, w, W.ones(61n)), w, W.and.ones(61n, w))
    case True{} False{} True{}:
      Equal.cong(Word(61n), Word(64n), x => WCon{b1, WCon{b1, WCon{b1, x}}}, Word.and(61n, w, W.ones(61n)), w, W.and.ones(61n, w))
    case False{} True{} True{}:
      Equal.cong(Word(61n), Word(64n), x => WCon{b0, WCon{b0, WCon{b0, x}}}, Word.and(61n, w, W.ones(61n)), w, W.and.ones(61n, w))
    case True{} True{} True{}:
      Equal.cong(Word(61n), Word(64n), x => WCon{False{}, WCon{False{}, WCon{False{}, x}}}, Word.and(61n, w, W.ones(61n)), w, W.and.ones(61n, w))
# the mask of an address of 8 bytes
def aligned.of(+b0: Bool, +b1: Bool, +b2: Bool, +q: Nat) -> {Word.and(64n, N.from(64n, A.Addr(b0, b1, b2, q)), H.W64(4294967295, 4294967288)) == Ew(q) : Word(64n)}:
  -t3 = N.from(63n, Q.bit(False{}, Q.bit(False{}, q)))
  -t2 = H.W64(4294967295, 4294967288)
  -t1 = Word.and(64n, WCon{b0, WCon{b1, WCon{b2, N.from(61n, q)}}}, t2)
  %Equal.sym(Word(64n), N.from(64n, A.Addr(b0, b1, b2, q)), WCon{b0, N.from(63n, Q.bit(b1, Q.bit(b2, q)))}, Q.from.bit(b0, Q.bit(b1, Q.bit(b2, q)), 63n)) : {Word.and(64n, _, t2) == Ew(q) : Word(64n)}
  %Equal.sym(Word(63n), N.from(63n, Q.bit(b1, Q.bit(b2, q))), WCon{b1, N.from(62n, Q.bit(b2, q))}, Q.from.bit(b1, Q.bit(b2, q), 62n)) : {Word.and(64n, WCon{b0, _}, t2) == Ew(q) : Word(64n)}
  %Equal.sym(Word(62n), N.from(62n, Q.bit(b2, q)), WCon{b2, N.from(61n, q)}, Q.from.bit(b2, q, 61n)) : {Word.and(64n, WCon{b0, WCon{b1, _}}, t2) == Ew(q) : Word(64n)}
  %Equal.sym(Word(64n), Ew(q), WCon{False{}, t3}, Q.from.bit(False{}, Q.bit(False{}, Q.bit(False{}, q)), 63n)) : {t1 == _ : Word(64n)}
  %Equal.sym(Word(63n), t3, WCon{False{}, N.from(62n, Q.bit(False{}, q))}, Q.from.bit(False{}, Q.bit(False{}, q), 62n)) : {t1 == WCon{False{}, _} : Word(64n)}
  %Equal.sym(Word(62n), N.from(62n, Q.bit(False{}, q)), WCon{False{}, N.from(61n, q)}, Q.from.bit(False{}, q, 61n)) : {t1 == WCon{False{}, WCon{False{}, _}} : Word(64n)}
  aligned.bits(b0, b1, b2, N.from(61n, q))

def aligned(r: Nat, +q: Nat, h: K.Yes(Nat.is_lt(r, 8n))) -> {Word.and(64n, N.from(64n, Nat.add(r, Q.times2(3n, q))), H.W64(4294967295, 4294967288)) == Ew(q) : Word(64n)}:
  match r:
    case 0n:
      %{{==} : {A.Addr(False{}, False{}, False{}, q) == Nat.add(0n, Q.times2(3n, q)) : Nat}} : {Word.and(64n, N.from(64n, _), H.W64(4294967295, 4294967288)) == Ew(q) : Word(64n)}
      aligned.of(False{}, False{}, False{}, q)
    case 1n:
      %{{==} : {A.Addr(True{}, False{}, False{}, q) == Nat.add(1n, Q.times2(3n, q)) : Nat}} : {Word.and(64n, N.from(64n, _), H.W64(4294967295, 4294967288)) == Ew(q) : Word(64n)}
      aligned.of(True{}, False{}, False{}, q)
    case 2n:
      %{{==} : {A.Addr(False{}, True{}, False{}, q) == Nat.add(2n, Q.times2(3n, q)) : Nat}} : {Word.and(64n, N.from(64n, _), H.W64(4294967295, 4294967288)) == Ew(q) : Word(64n)}
      aligned.of(False{}, True{}, False{}, q)
    case 3n:
      %{{==} : {A.Addr(True{}, True{}, False{}, q) == Nat.add(3n, Q.times2(3n, q)) : Nat}} : {Word.and(64n, N.from(64n, _), H.W64(4294967295, 4294967288)) == Ew(q) : Word(64n)}
      aligned.of(True{}, True{}, False{}, q)
    case 4n:
      %{{==} : {A.Addr(False{}, False{}, True{}, q) == Nat.add(4n, Q.times2(3n, q)) : Nat}} : {Word.and(64n, N.from(64n, _), H.W64(4294967295, 4294967288)) == Ew(q) : Word(64n)}
      aligned.of(False{}, False{}, True{}, q)
    case 5n:
      %{{==} : {A.Addr(True{}, False{}, True{}, q) == Nat.add(5n, Q.times2(3n, q)) : Nat}} : {Word.and(64n, N.from(64n, _), H.W64(4294967295, 4294967288)) == Ew(q) : Word(64n)}
      aligned.of(True{}, False{}, True{}, q)
    case 6n:
      %{{==} : {A.Addr(False{}, True{}, True{}, q) == Nat.add(6n, Q.times2(3n, q)) : Nat}} : {Word.and(64n, N.from(64n, _), H.W64(4294967295, 4294967288)) == Ew(q) : Word(64n)}
      aligned.of(False{}, True{}, True{}, q)
    case 7n:
      %{{==} : {A.Addr(True{}, True{}, True{}, q) == Nat.add(7n, Q.times2(3n, q)) : Nat}} : {Word.and(64n, N.from(64n, _), H.W64(4294967295, 4294967288)) == Ew(q) : Word(64n)}
      aligned.of(True{}, True{}, True{}, q)
    case 8n++j:
      K.lt.zero({Word.and(64n, N.from(64n, Nat.add(8n+j, Q.times2(3n, q))), H.W64(4294967295, 4294967288)) == Ew(q) : Word(64n)}, j, h)

def at(+p: Pc.Pl, +ps: Pc.Is(), +a: Nat, +i: Nat, +fa: K.Yes(N.fits(32n, a)), +fi: K.Yes(N.fits(32n, i)), +f: K.Yes(N.fits(32n, Place.word(Nt.Place.of(i, a)))), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Gives(p, Em.Op.fin(Nt.Op.at{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(i)}, Con{Fg.El.w{Ah(a), Al(a)}, st}}, h, l, ps, Ah(Place.word(Nt.Place.of(i, a))), Al(Place.word(Nt.Place.of(i, a))), st):
  word(p, Em.Op.fin(Nt.Op.at{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(i)}, Con{Fg.El.w{Ah(a), Al(a)}, st}}, h, l, ps, st, U32.and(H.plus(Ah(a), 0, H.carry(Al(a), U32.from_nat(i))), 4294967295), U32.and(U32.add(Al(a), U32.from_nat(i)), 4294967288), Ah(Place.word(Nt.Place.of(i, a))), Al(Place.word(Nt.Place.of(i, a))), to.adr(Place.word(Nt.Place.of(i, a)), H.W64(U32.and(H.plus(Ah(a), 0, H.carry(Al(a), U32.from_nat(i))), 4294967295), U32.and(U32.add(Al(a), U32.from_nat(i)), 4294967288)), f, (%H.and(H.plus(Ah(a), 0, H.carry(Al(a), U32.from_nat(i))), U32.add(Al(a), U32.from_nat(i)), 4294967295, 4294967288) : {_ == Ew(Place.word(Nt.Place.of(i, a))) : Word(64n)}; %Equal.sym(Word(64n), H.W64(H.plus(Ah(a), 0, H.carry(Al(a), U32.from_nat(i))), U32.add(Al(a), U32.from_nat(i))), N.from(64n, Nat.add(Q.times2(3n, a), i)), sum(Ah(a), Al(a), Q.times2(3n, a), 0, U.U(i), i, eight(a, fa), num(i, fi))) : {Word.and(64n, _, H.W64(4294967295, 4294967288)) == Ew(Place.word(Nt.Place.of(i, a))) : Word(64n)}; %K.add.comm(i, Q.times2(3n, a)) : {Word.and(64n, N.from(64n, _), H.W64(4294967295, 4294967288)) == Ew(Place.word(Nt.Place.of(i, a))) : Word(64n)}; %Equal.sym(Nat, Nat.add(i, Q.times2(3n, a)), Nat.add(Place.rest(Nt.Place.of(i, a)), Q.times2(3n, Place.word(Nt.Place.of(i, a)))), place.sum(i, a)) : {Word.and(64n, N.from(64n, _), H.W64(4294967295, 4294967288)) == Ew(Place.word(Nt.Place.of(i, a))) : Word(64n)}; aligned(Place.rest(Nt.Place.of(i, a)), Place.word(Nt.Place.of(i, a)), place.few(i, a)))),
    Pc.frag(p, Em.Op.fin(Nt.Op.at{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}, Fg.Fr.as{C.As.mask{C.Mask.aligned{}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{0, U32.from_nat(i)}, Con{Fg.El.w{Ah(a), Al(a)}, st}}, h, l, Con{Fg.El.w{U32.and(H.plus(Ah(a), 0, H.carry(Al(a), U32.from_nat(i))), 4294967295), U32.and(U32.add(Al(a), U32.from_nat(i)), 4294967288)}, st}, h, l, r, {==}, {==}))

def sub(+p: Pc.Pl, +ps: Pc.Is(), +a: Nat, +i: Nat, +fa: K.Yes(N.fits(32n, a)), +fi: K.Yes(N.fits(32n, i)), +g: K.Yes(Nat.is_le(i, a)), +f: K.Yes(N.fits(32n, Nat.sub(a, i))), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Gives(p, Em.Op.fin(Nt.Op.sub{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(i)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, ps, 0, U32.from_nat(Nat.sub(a, i)), st):
  word(p, Em.Op.fin(Nt.Op.sub{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(i)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, ps, st, H.minus(0, 0, U32.is_ge(U32.from_nat(a), U32.from_nat(i))), U32.sub(U32.from_nat(a), U32.from_nat(i)), 0, U32.from_nat(Nat.sub(a, i)), to.num(Nat.sub(a, i), H.W64(H.minus(0, 0, U32.is_ge(U32.from_nat(a), U32.from_nat(i))), U32.sub(U32.from_nat(a), U32.from_nat(i))), f, less(0, U.U(a), a, 0, U.U(i), i, num(a, fa), num(i, fi), g)),
    Pc.frag(p, Em.Op.fin(Nt.Op.sub{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}], Con{Fg.El.w{0, U32.from_nat(i)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, Con{Fg.El.w{H.minus(0, 0, U32.is_ge(U32.from_nat(a), U32.from_nat(i))), U32.sub(U32.from_nat(a), U32.from_nat(i))}, st}, h, l, r, {==}, {==}))

def span(+p: Pc.Pl, +ps: Pc.Is(), +a: Nat, +c: Nat, +fa: K.Yes(N.fits(32n, a)), +fc: K.Yes(N.fits(32n, c)), +g: K.Yes(Nat.is_le(c, a)), +f: K.Yes(N.fits(32n, Nat.sub(a, c))), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Gives(p, Em.Op.fin(Nt.Op.span{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Ah(c), Al(c)}, Con{Fg.El.w{Ah(a), Al(a)}, st}}, h, l, ps, 0, U32.from_nat(Nat.sub(a, c)), st):
  word(p, Em.Op.fin(Nt.Op.span{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Ah(c), Al(c)}, Con{Fg.El.w{Ah(a), Al(a)}, st}}, h, l, ps, st, Fg.Shr.hi(3n, H.minus(Ah(a), Ah(c), U32.is_ge(Al(a), Al(c))), U32.sub(Al(a), Al(c))), Fg.Shr.lo(3n, H.minus(Ah(a), Ah(c), U32.is_ge(Al(a), Al(c))), U32.sub(Al(a), Al(c))), 0, U32.from_nat(Nat.sub(a, c)), to.num(Nat.sub(a, c), H.W64(Fg.Shr.hi(3n, H.minus(Ah(a), Ah(c), U32.is_ge(Al(a), Al(c))), U32.sub(Al(a), Al(c))), Fg.Shr.lo(3n, H.minus(Ah(a), Ah(c), U32.is_ge(Al(a), Al(c))), U32.sub(Al(a), Al(c)))), f, (+n = Nat.sub(a, c); %Dou.halved.times2(3n, n) : {H.W64(Fg.Shr.hi(3n, H.minus(Ah(a), Ah(c), U32.is_ge(Al(a), Al(c))), U32.sub(Al(a), Al(c))), Fg.Shr.lo(3n, H.minus(Ah(a), Ah(c), U32.is_ge(Al(a), Al(c))), U32.sub(Al(a), Al(c)))) == N.from(64n, _) : Word(64n)}; right(3n, H.minus(Ah(a), Ah(c), U32.is_ge(Al(a), Al(c))), U32.sub(Al(a), Al(c)), Q.times2(3n, n), minus.of(a, c, Ah(c), Al(c), fa, g, eight(c, fc)), Dou.fits.times2(3n, 61n, n, N.fits.more(32n, 29n, n, f))))),
    Pc.frag(p, Em.Op.fin(Nt.Op.span{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.i64{0, 3}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}], Con{Fg.El.w{Ah(c), Al(c)}, Con{Fg.El.w{Ah(a), Al(a)}, st}}, h, l, Con{Fg.El.w{Fg.Shr.hi(3n, H.minus(Ah(a), Ah(c), U32.is_ge(Al(a), Al(c))), U32.sub(Al(a), Al(c))), Fg.Shr.lo(3n, H.minus(Ah(a), Ah(c), U32.is_ge(Al(a), Al(c))), U32.sub(Al(a), Al(c)))}, st}, h, l, r, {==}, {==}))
