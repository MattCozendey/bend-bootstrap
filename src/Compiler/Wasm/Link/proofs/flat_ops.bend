# Link: halves of the kind of a flat array
# ========================================
#
# What the code of Op.left, Op.right, Op.from and Op.count computes from the kind.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../shared/proofs/frag.bend as Fg
import ./sim_op.bend as Op
import ./flat.bend as Ft
import ./flat_num.bend as Fn
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../Spirv/Link/proofs/terms.bend as Te

# The computed halves, from the kind x
# ------------------------------------

def Rh(+x: U32) -> U32:
  U32.and(0, H.minus(0, 0, U32.is_ge(x, 1)))

def Rl(+x: U32) -> U32:
  U32.and(x, U32.sub(x, 1))

def Lh(+x: U32) -> U32:
  H.minus(0, Rh(x), U32.is_ge(x, Rl(x)))

def Ll(+x: U32) -> U32:
  U32.sub(x, Rl(x))

# the least bit of n is q, and r is the rest
def rest(+n: Nat, +r: Nat, +f: K.Yes(N.fits(32n, n)), +o: K.Yes(Nat.is_le(1n, n)), c: Fn.Clears(64n, n, r)) -> {H.W64(Rh(U.U(n)), Rl(U.U(n))) == N.from(64n, r) : Word(64n)}:
  %H.and(0, U.U(n), H.minus(0, 0, U32.is_ge(U.U(n), 1)), U32.sub(U.U(n), 1)) : {_ == N.from(64n, r) : Word(64n)}
  %Equal.sym(Word(64n), H.W64(H.minus(0, 0, U32.is_ge(U.U(n), 1)), U32.sub(U.U(n), 1)), N.from(64n, Nat.sub(n, 1n)), Op.less(0, U.U(n), n, 0, 1, 1n, Q.wide(n, f), {==}, o)) : {Word.and(64n, H.W64(0, U.U(n)), _) == N.from(64n, r) : Word(64n)}
  %Equal.sym(Word(64n), H.W64(0, U.U(n)), N.from(64n, n), Q.wide(n, f)) : {Word.and(64n, _, N.from(64n, Nat.sub(n, 1n))) == N.from(64n, r) : Word(64n)}
  c

def last(+n: Nat, +r: Nat, +q: Nat, +e: {n == Nat.add(r, q) : Nat}, +f: K.Yes(N.fits(32n, n)), +o: K.Yes(Nat.is_le(1n, n)), +c: Fn.Clears(64n, n, r)) -> K.P2({Lh(U.U(n)) == 0 : U32}, {Ll(U.U(n)) == U.U(q) : U32}):
  +g = {(%Equal.sym(Nat, n, Nat.add(r, q), e) : K.Yes(Nat.is_le(r, _)); K.le.add(r, q)) : K.Yes(Nat.is_le(r, n))}
  +d = {(%Equal.sym(Nat, n, Nat.add(r, q), e) : {Nat.sub(_, r) == q : Nat}; K.sub.add(r, q)) : {Nat.sub(n, r) == q : Nat}}
  +fq = {N.fits.part(r, 32n, q, (%e : K.Yes(N.fits(32n, _)); f)) : K.Yes(N.fits(32n, q))}
  H.inj(Lh(U.U(n)), Ll(U.U(n)), 0, U.U(q), Op.to.num(q, H.W64(Lh(U.U(n)), Ll(U.U(n))), fq, (%d : {H.W64(Lh(U.U(n)), Ll(U.U(n))) == N.from(64n, _) : Word(64n)}; Op.less(0, U.U(n), n, Rh(U.U(n)), Rl(U.U(n)), r, Q.wide(n, f), rest(n, r, f, o, c), g))))

# Of the kind
# -----------

def size.one(k: Nat) -> K.Yes(Nat.is_le(1n, Nt.Flat.size(k))):
  match k:
    case 0n:
      {==}
    case 1n++j:
      %Equal.sym(Nat, Nat.double(Nt.Flat.size(j)), Nat.add(Nt.Flat.size(j), Nt.Flat.size(j)), Q.twice(Nt.Flat.size(j))) : K.Yes(Nat.is_le(1n, _))
      K.le.trans(1n, Nt.Flat.size(j), Nat.add(Nt.Flat.size(j), Nt.Flat.size(j)), size.one(j), K.le.add(Nt.Flat.size(j), Nt.Flat.size(j)))

def num.one(+t: Nat, +s: Nat, +k: Nat) -> K.Yes(Nat.is_le(1n, Fn.Num(t, s, k))):
  %Equal.sym(Nat, Fn.Num(t, s, k), Nat.add(Nt.Flat.size(k), Fn.Rest(t, s)), K.add.assoc(Nt.Flat.size(k), Nat.double(s), t)) : K.Yes(Nat.is_le(1n, _))
  K.le.trans(1n, Nt.Flat.size(k), Nat.add(Nt.Flat.size(k), Fn.Rest(t, s)), size.one(k), K.le.add(Nt.Flat.size(k), Fn.Rest(t, s)))

def clear(+t: Nat, +u: Nat, +z: Nat, +s: Nat, +k: Nat, et: {t == Nat.double(u) : Nat}, eu: {u == Q.times2(23n, z) : Nat}, +h: K.Yes(Nt.Flat.fits(s, k))) -> Fn.Clears(64n, Fn.Num(t, s, k), Fn.Rest(t, s)):
  +m = Nat.add(Fn.Part(k, s), Q.times2(Nat.sub(23n, k), z))
  +er = {(%Equal.sym(Nat, Fn.Rest(t, s), Nat.double(Nat.add(s, u)), Fn.rest.of(t, u, s, et)) : {_ == Q.times2(k, Nat.double(m)) : Nat}; %Equal.sym(Nat, u, Q.times2(k, Q.times2(Nat.sub(23n, k), z)), (%Equal.sym(Nat, u, Q.times2(23n, z), eu) : {_ == Q.times2(k, Q.times2(Nat.sub(23n, k), z)) : Nat}; %Dou.times2.add(Nat.sub(23n, k), k, z) : {Q.times2(23n, z) == _ : Nat}; %K.add.comm(k, Nat.sub(23n, k)) : {Q.times2(23n, z) == Q.times2(_, z) : Nat}; %Equal.sym(Nat, Nat.add(k, Nat.sub(23n, k)), 23n, K.le.sub(k, 23n, (+a = Nat.is_le(k, Nt.Flat.depth()); +b = Nt.Flat.is_at(k, s); +x = Te.is_lt.of3(s, k); +z2 = Nt.Nat.fits(Nt.Flat.code(s, k)); K.and.l(a, b, K.and.l(a && b, x, K.and.l((a && b) && x, z2, h)))))) : {Q.times2(23n, z) == Q.times2(_, z) : Nat}; {==})) : {Nat.double(Nat.add(s, _)) == Q.times2(k, Nat.double(m)) : Nat}; %Fn.part(k, s, (+a2 = Nat.is_le(k, Nt.Flat.depth()); +b2 = Nt.Flat.is_at(k, s); +x2 = Te.is_lt.of3(s, k); +z3 = Nt.Nat.fits(Nt.Flat.code(s, k)); K.and.r(a2, b2, K.and.l(a2 && b2, x2, K.and.l((a2 && b2) && x2, z3, h))))) : {Nat.double(Nat.add(_, Q.times2(k, Q.times2(Nat.sub(23n, k), z)))) == Q.times2(k, Nat.double(m)) : Nat}; %Dou.times2.sum(k, Fn.Part(k, s), Q.times2(Nat.sub(23n, k), z)) : {Nat.double(_) == Q.times2(k, Nat.double(m)) : Nat}; Q.times2.out(k, m)) : {Fn.Rest(t, s) == Q.times2(k, Nat.double(m)) : Nat}}
  +ex = {(%Equal.sym(Nat, Fn.Num(t, s, k), Nat.add(Nt.Flat.size(k), Fn.Rest(t, s)), K.add.assoc(Nt.Flat.size(k), Nat.double(s), t)) : {_ == Q.times2(k, 1n+Nat.double(m)) : Nat}; %Equal.sym(Nat, Fn.Rest(t, s), Q.times2(k, Nat.double(m)), er) : {Nat.add(Nt.Flat.size(k), _) == Q.times2(k, 1n+Nat.double(m)) : Nat}; %Equal.sym(Nat, Nt.Flat.size(k), Q.times2(k, 1n), Fn.size(k)) : {Nat.add(_, Q.times2(k, Nat.double(m))) == Q.times2(k, 1n+Nat.double(m)) : Nat}; Equal.sym(Nat, Q.times2(k, 1n+Nat.double(m)), Nat.add(Q.times2(k, 1n), Q.times2(k, Nat.double(m))), Dou.times2.sum(k, 1n, Nat.double(m)))) : {Fn.Num(t, s, k) == Q.times2(k, 1n+Nat.double(m)) : Nat}}
  %Equal.sym(Nat, Fn.Num(t, s, k), Q.times2(k, 1n+Nat.double(m)), ex) : Fn.Clears(64n, _, Fn.Rest(t, s))
  %Equal.sym(Nat, Fn.Rest(t, s), Q.times2(k, Nat.double(m)), er) : Fn.Clears(64n, Q.times2(k, 1n+Nat.double(m)), _)
  Fn.clears(k, 64n, m)

# Op.count: the least bit
def Count(+s: Nat, +k: Nat) -> Data:
  K.P2({Lh(Em.Flat.kind(s, k)) == 0 : U32}, {Ll(Em.Flat.kind(s, k)) == U.U(Nt.Flat.size(k)) : U32})

# Op.left and Op.right: half of the least bit less, or more
def num.less(+t: Nat, +s: Nat, +j: Nat) -> {Fn.Num(t, s, 1n+j) == Nat.add(Nt.Flat.size(j), Fn.Num(t, s, j)) : Nat}:
  +q = Nt.Flat.size(j)
  +d = Nat.double(s)
  %Equal.sym(Nat, Nat.double(q), Nat.add(q, q), Q.twice(q)) : {Nat.add(Nat.add(_, d), t) == Nat.add(q, Nat.add(Nat.add(q, d), t)) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(q, q), d), Nat.add(q, Nat.add(q, d)), K.add.assoc(q, q, d)) : {Nat.add(_, t) == Nat.add(q, Nat.add(Nat.add(q, d), t)) : Nat}
  K.add.assoc(q, Nat.add(q, d), t)

def num.more(+t: Nat, +s: Nat, +j: Nat) -> {Fn.Num(t, Nat.add(Nt.Flat.size(j), s), j) == Nat.add(Nt.Flat.size(j), Fn.Num(t, s, 1n+j)) : Nat}:
  +q = Nt.Flat.size(j)
  %Equal.sym(Nat, Nat.double(Nat.add(q, s)), Te.add.of4(q, s), Dou.double.add(q, s)) : {Nat.add(Nat.add(q, _), t) == Nat.add(q, Nat.add(Te.add.of4(q, s), t)) : Nat}
  K.add.assoc(q, Te.add.of4(q, s), t)

def up(+q: Nat, +n: Nat) -> {Fn.Up(Nat.add(q, n)) == Nat.add(Q.times2(7n, q), Fn.Up(n)) : Nat}:
  %Equal.sym(Nat, Q.times2(7n, Nat.add(q, n)), Nat.add(Q.times2(7n, q), Q.times2(7n, n)), Dou.times2.sum(7n, q, n)) : {Nat.add(_, 16n) == Nat.add(Q.times2(7n, q), Fn.Up(n)) : Nat}
  K.add.assoc(Q.times2(7n, q), Q.times2(7n, n), 16n)

def Step(+k: Nat) -> U32:
  U32.shln(U.U(Nt.Flat.size(k)), 6n)

def step(+j: Nat) -> {Step(1n+j) == U.U(Q.times2(7n, Nt.Flat.size(j))) : U32}:
  Q.u32.shl(6n, Nat.double(Nt.Flat.size(j)))

# Op.from: the bits above the least one, without the top
def Fl(+x: U32) -> U32:
  U32.and(Fg.Shr.lo(1n, Rh(x), Rl(x)), 8388607)

def High() -> Word(9n):
  Sd.Word.high(23n, 9n, H.bits(8388608))

# For every array
# ---------------

def Tops() -> Data:
  Sigma<&2, &2, Nat, t => Sigma<&2, &2, Nat, u => Sigma<&2, &2, Nat, z => Fn.Top(t, u, z)>>>

def tops() -> Tops():
  (Nat.double(Q.times2(23n, 1n)), (Q.times2(23n, 1n), (1n, (({==}, {==}), ((%Equal.sym(Nat, Nat.double(Q.times2(23n, 1n)), Q.times2(24n, 1n), Q.times2.out(23n, 1n)) : {U32.from_nat(_) == 16777216 : U32}; %Q.u32.shl(24n, 1n) : {_ == 16777216 : U32}; {==}), ({==}, (%Q.u32.shl(23n, 1n) : {_ == 8388608 : U32}; {==})))))))

def count(+s: Nat, +k: Nat, +h: K.Yes(Nt.Flat.fits(s, k))) -> Count(s, k):
  {\{Tuple: +t => \{Tuple: +u => \{Tuple: +z => \{Tuple: +a => \{Tuple: e => \{Tuple: fz => _ => (+et = {K.p2.fst({t == Nat.double(u) : Nat}, {u == Q.times2(23n, z) : Nat}, a) : {t == Nat.double(u) : Nat}}; +eu = {K.p2.snd({t == Nat.double(u) : Nat}, {u == Q.times2(23n, z) : Nat}, a) : {u == Q.times2(23n, z) : Nat}}; %Equal.sym(U32, Em.Flat.kind(s, k), U.U(Fn.Num(t, s, k)), Fn.kind(t, s, k, e, h)) : K.P2({Lh(_) == 0 : U32}, {Ll(_) == U.U(Nt.Flat.size(k)) : U32}); last(Fn.Num(t, s, k), Fn.Rest(t, s), Nt.Flat.size(k), Fn.num.rest(t, s, k), Fn.num.fits(t, u, s, k, et, z, eu, fz, h), num.one(t, s, k), clear(t, u, z, s, k, et, eu, h))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @p2: Tops() -> Count(s, k)}(tops())

# the same for an array with the bit of one owner (flags 80)
def up80(+q: Nat, +n: Nat) -> {Fn.Up80(Nat.add(q, n)) == Nat.add(Q.times2(7n, q), Fn.Up80(n)) : Nat}:
  %Equal.sym(Nat, Q.times2(7n, Nat.add(q, n)), Nat.add(Q.times2(7n, q), Q.times2(7n, n)), Dou.times2.sum(7n, q, n)) : {Nat.add(_, 80n) == Nat.add(Q.times2(7n, q), Fn.Up80(n)) : Nat}
  K.add.assoc(Q.times2(7n, q), Q.times2(7n, n), 80n)
