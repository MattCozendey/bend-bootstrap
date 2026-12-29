# Link: a Word with one more bit
# ==============================
#
# A Word of c bits is a number v below 2^c in the low half, and its kind counts its bits. The
# bit b before it makes b + 2 v, and the bit b after it v + 2^c b.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../Model/shared/shared/syntax.bend as Sx
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/frag.bend as Fg
import ./place.bend as Pc
import ./rels.bend as Rl
import ./sim_op.bend as Op
import ../../../../Shared/proofs/double.bend as Dou

# Words as numbers
# ----------------

def Low(+c: Nat, x: Word(c)) -> U32:
  U32{Sd.Word.resize(c, 32n, x)}

def low(+c: Nat, +x: Word(c), +h: {Nat.is_le(c, 32n) == True{} : Bool}) -> {Low(c, x) == U.U(N.to(c, x)) : U32}:
  +y = Sd.Word.resize(c, 32n, x)
  %Q.resize(c, 32n, x, h) : {U32{y} == U.U(_) : U32}
  %Equal.sym(U32, U.U(N.to(32n, y)), U32{N.from(32n, N.to(32n, y))}, N.u32.from(N.to(32n, y))) : {U32{y} == _ : U32}
  Equal.cong(Word(32n), U32, w => U32{w}, y, N.from(32n, N.to(32n, y)), Equal.sym(Word(32n), N.from(32n, N.to(32n, y)), y, Q.inc.to(32n, y)))

def fits(+c: Nat, +x: Word(c), +h: {Nat.is_le(c, 32n) == True{} : Bool}) -> {N.fits(32n, N.to(c, x)) == True{} : Bool}:
  %Q.resize(c, 32n, x, h) : {N.fits(32n, _) == True{} : Bool}
  Dou.fits.to(32n, Sd.Word.resize(c, 32n, x))

# a bit as a number
def Bt(b: Bool) -> Nat:
  match b:
    case True{}:
      1n
    case False{}:
      0n

def bt(b: Bool) -> {Bool.to_u32(b) == U.U(Bt(b)) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def no_carry(+a: Nat, +b: Nat, +f: {N.fits(32n, Nat.add(a, b)) == True{} : Bool}) -> {H.carry(U.U(a), U.U(b)) == False{} : Bool}:
  %Equal.sym(Bool, H.carry(U.U(a), U.U(b)), Bool.not(N.fits(32n, Nat.add(a, b))), U.carry(a, b, N.fits.add(32n, a, b, f), N.fits.part(a, 32n, b, f))) : {_ == False{} : Bool}
  %Equal.sym(Bool, N.fits(32n, Nat.add(a, b)), True{}, f) : {Bool.not(_) == False{} : Bool}
  {==}

# the kind of a Word with one more bit
def more(c: Nat, h: {Nat.is_lt(c, 32n) == True{} : Bool}) -> {H.plus(Rl.Hw(c), 128, False{}) == Rl.Hw(1n+c) : U32}:
  match c:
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
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      {==}
    case 20n:
      {==}
    case 21n:
      {==}
    case 22n:
      {==}
    case 23n:
      {==}
    case 24n:
      {==}
    case 25n:
      {==}
    case 26n:
      {==}
    case 27n:
      {==}
    case 28n:
      {==}
    case 29n:
      {==}
    case 30n:
      {==}
    case 31n:
      {==}
    case 32n++j:
      K.lt.zero({H.plus(Rl.Hw(32n+j), 128, False{}) == Rl.Hw(33n+j) : U32}, j, h)

def plus.zero(+h: U32) -> {H.plus(0, h, False{}) == h : U32}:
  %Equal.sym(U32, H.plus(0, h, False{}), U32.add(0, h), H.plus.f(0, h)) : {_ == h : U32}
  %Equal.sym(U32, U32.add(0, h), U32.add(h, 0), U32.add_comm(0, h)) : {_ == h : U32}
  H.u32.add.zero(h)

def zero.plus(+h: U32) -> {H.plus(h, 0, False{}) == h : U32}:
  %Equal.sym(U32, H.plus(h, 0, False{}), U32.add(h, 0), H.plus.f(h, 0)) : {_ == h : U32}
  H.u32.add.zero(h)

# The bit before
# --------------

def Cons.hi(+hy: U32, +ly: U32, +b: U32) -> U32:
  H.plus(H.plus(H.plus(0, hy, H.carry(b, ly)), U32.and(hy, 0), H.carry(U32.add(b, ly), U32.and(ly, 4294967295))), 128, H.carry(U32.add(U32.add(b, ly), U32.and(ly, 4294967295)), 0))

def Cons.lo(+hy: U32, +ly: U32, +b: U32) -> U32:
  U32.add(U32.add(U32.add(b, ly), U32.and(ly, 4294967295)), 0)

def bit.sum(b: Bool, +v: Nat) -> {Q.bit(b, v) == Nat.add(Nat.add(Bt(b), v), v) : Nat}:
  match b:
    case True{}:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.double(v), Nat.add(v, v), Q.twice(v))
    case False{}:
      Q.twice(v)

def cons.of(+hy: U32, +b: Nat, +v: Nat, +f: {N.fits(32n, Nat.add(Nat.add(b, v), v)) == True{} : Bool}) -> K.P2({Cons.hi(hy, U.U(v), U.U(b)) == H.plus(hy, 128, False{}) : U32}, {Cons.lo(hy, U.U(v), U.U(b)) == U.U(Nat.add(Nat.add(b, v), v)) : U32}):
  +e1 = {no_carry(b, v, N.fits.add(32n, Nat.add(b, v), v, f)) : {H.carry(U.U(b), U.U(v)) == False{} : Bool}}
  +e2 = {no_carry(Nat.add(b, v), v, f) : {H.carry(U.U(Nat.add(b, v)), U.U(v)) == False{} : Bool}}
  +a1 = {U.add(b, v) : {U32.add(U.U(b), U.U(v)) == U.U(Nat.add(b, v)) : U32}}
  +a2 = {U.add(Nat.add(b, v), v) : {U32.add(U.U(Nat.add(b, v)), U.U(v)) == U.U(Nat.add(Nat.add(b, v), v)) : U32}}
  +w = U.U(Nat.add(Nat.add(b, v), v))
  ((%Equal.sym(U32, U32.and(U.U(v), 4294967295), U.U(v), H.u32.and.ones(U.U(v))) : {H.plus(H.plus(H.plus(0, hy, H.carry(U.U(b), U.U(v))), U32.and(hy, 0), H.carry(U32.add(U.U(b), U.U(v)), _)), 128, H.carry(U32.add(U32.add(U.U(b), U.U(v)), _), 0)) == H.plus(hy, 128, False{}) : U32};
    %Equal.sym(U32, U32.and(hy, 0), 0, H.u32.and.zero(hy)) : {H.plus(H.plus(H.plus(0, hy, H.carry(U.U(b), U.U(v))), _, H.carry(U32.add(U.U(b), U.U(v)), U.U(v))), 128, H.carry(U32.add(U32.add(U.U(b), U.U(v)), U.U(v)), 0)) == H.plus(hy, 128, False{}) : U32};
    %Equal.sym(Bool, H.carry(U32.add(U32.add(U.U(b), U.U(v)), U.U(v)), 0), False{}, H.carry.zero(U32.add(U32.add(U.U(b), U.U(v)), U.U(v)))) : {H.plus(H.plus(H.plus(0, hy, H.carry(U.U(b), U.U(v))), 0, H.carry(U32.add(U.U(b), U.U(v)), U.U(v))), 128, _) == H.plus(hy, 128, False{}) : U32};
    %Equal.sym(U32, U32.add(U.U(b), U.U(v)), U.U(Nat.add(b, v)), a1) : {H.plus(H.plus(H.plus(0, hy, H.carry(U.U(b), U.U(v))), 0, H.carry(_, U.U(v))), 128, False{}) == H.plus(hy, 128, False{}) : U32};
    %Equal.sym(Bool, H.carry(U.U(Nat.add(b, v)), U.U(v)), False{}, e2) : {H.plus(H.plus(H.plus(0, hy, H.carry(U.U(b), U.U(v))), 0, _), 128, False{}) == H.plus(hy, 128, False{}) : U32};
    %Equal.sym(Bool, H.carry(U.U(b), U.U(v)), False{}, e1) : {H.plus(H.plus(H.plus(0, hy, _), 0, False{}), 128, False{}) == H.plus(hy, 128, False{}) : U32};
    %Equal.sym(U32, H.plus(0, hy, False{}), hy, plus.zero(hy)) : {H.plus(H.plus(_, 0, False{}), 128, False{}) == H.plus(hy, 128, False{}) : U32};
    Equal.cong(U32, U32, x => H.plus(x, 128, False{}), H.plus(hy, 0, False{}), hy, zero.plus(hy))
    : {Cons.hi(hy, U.U(v), U.U(b)) == H.plus(hy, 128, False{}) : U32}),
   (%Equal.sym(U32, U32.and(U.U(v), 4294967295), U.U(v), H.u32.and.ones(U.U(v))) : {U32.add(U32.add(U32.add(U.U(b), U.U(v)), _), 0) == w : U32};
    %Equal.sym(U32, U32.add(U.U(b), U.U(v)), U.U(Nat.add(b, v)), a1) : {U32.add(U32.add(_, U.U(v)), 0) == w : U32};
    %Equal.sym(U32, U32.add(U.U(Nat.add(b, v)), U.U(v)), w, a2) : {U32.add(_, 0) == w : U32};
    H.u32.add.zero(w)
    : {Cons.lo(hy, U.U(v), U.U(b)) == w : U32}))

def con.sum(+b: Bool, +c: Nat, +x: Word(c)) -> {N.to(1n+c, WCon{b, x}) == Nat.add(Nat.add(Bt(b), N.to(c, x)), N.to(c, x)) : Nat}:
  Equal.trans(Nat, N.to(1n+c, WCon{b, x}), Q.bit(b, N.to(c, x)), Nat.add(Nat.add(Bt(b), N.to(c, x)), N.to(c, x)), Q.to.bit(c, b, x), bit.sum(b, N.to(c, x)))

def cons.eq(+b: Bool, +c: Nat, +x: Word(c), +h: {Nat.is_lt(c, 32n) == True{} : Bool}) -> K.P2({Cons.hi(Rl.Hw(c), Low(c, x), Bool.to_u32(b)) == Rl.Hw(1n+c) : U32}, {Cons.lo(Rl.Hw(c), Low(c, x), Bool.to_u32(b)) == Low(1n+c, WCon{b, x}) : U32}):
  +v = N.to(c, x)
  +n = Nat.add(Nat.add(Bt(b), v), v)
  +g = K.lt.le(c, 32n, h)
  +f = {(%con.sum(b, c, x) : {N.fits(32n, _) == True{} : Bool}; fits(1n+c, WCon{b, x}, g) : {N.fits(32n, n) == True{} : Bool}) : {N.fits(32n, n) == True{} : Bool}}
  %Equal.sym(U32, Low(c, x), U.U(v), low(c, x, K.lt.weak(c, 32n, h))) : K.P2({Cons.hi(Rl.Hw(c), _, Bool.to_u32(b)) == Rl.Hw(1n+c) : U32}, {Cons.lo(Rl.Hw(c), _, Bool.to_u32(b)) == Low(1n+c, WCon{b, x}) : U32})
  %Equal.sym(U32, Bool.to_u32(b), U.U(Bt(b)), bt(b)) : K.P2({Cons.hi(Rl.Hw(c), U.U(v), _) == Rl.Hw(1n+c) : U32}, {Cons.lo(Rl.Hw(c), U.U(v), _) == Low(1n+c, WCon{b, x}) : U32})
  %Equal.sym(U32, Low(1n+c, WCon{b, x}), U.U(N.to(1n+c, WCon{b, x})), low(1n+c, WCon{b, x}, g)) : K.P2({Cons.hi(Rl.Hw(c), U.U(v), U.U(Bt(b))) == Rl.Hw(1n+c) : U32}, {Cons.lo(Rl.Hw(c), U.U(v), U.U(Bt(b))) == _ : U32})
  %Equal.sym(Nat, N.to(1n+c, WCon{b, x}), n, con.sum(b, c, x)) : K.P2({Cons.hi(Rl.Hw(c), U.U(v), U.U(Bt(b))) == Rl.Hw(1n+c) : U32}, {Cons.lo(Rl.Hw(c), U.U(v), U.U(Bt(b))) == U.U(_) : U32})
  %more(c, h) : K.P2({Cons.hi(Rl.Hw(c), U.U(v), U.U(Bt(b))) == _ : U32}, {Cons.lo(Rl.Hw(c), U.U(v), U.U(Bt(b))) == U.U(n) : U32})
  cons.of(Rl.Hw(c), Bt(b), v, f)

def cons(+p: Pc.Pl, +ps: Pc.Is(), +b: Bool, +c: Nat, +x: Word(c), +g: {Nat.is_lt(c, 32n) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Rl.Hw(c), Low(c, x)}, Con{Fg.El.w{0, Bool.to_u32(b)}, st}}, h, l, ps, Rl.Hw(1n+c), Low(1n+c, WCon{b, x}), st):
  Op.both(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Rl.Hw(c), Low(c, x)}, Con{Fg.El.w{0, Bool.to_u32(b)}, st}}, h, l, ps, st, Cons.hi(Rl.Hw(c), Low(c, x), Bool.to_u32(b)), Cons.lo(Rl.Hw(c), Low(c, x), Bool.to_u32(b)), Rl.Hw(1n+c), Low(1n+c, WCon{b, x}), cons.eq(b, c, x, g),
    Pc.frag(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}, Fg.Fr.as{C.As.i64{128, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}], Con{Fg.El.w{Rl.Hw(c), Low(c, x)}, Con{Fg.El.w{0, Bool.to_u32(b)}, st}}, h, l, Con{Fg.El.w{Cons.hi(Rl.Hw(c), Low(c, x), Bool.to_u32(b)), Cons.lo(Rl.Hw(c), Low(c, x), Bool.to_u32(b))}, st}, Rl.Hw(c), Low(c, x), r, {==}, {==}))

# The bit after
# -------------

def bit.zero(b: Bool) -> {Q.bit(b, 0n) == Bt(b) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def bit.add(d: Bool, +a: Nat, +b: Nat) -> {Q.bit(d, Nat.add(a, b)) == Nat.add(Q.bit(d, a), Nat.double(b)) : Nat}:
  match d:
    case True{}:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.double(Nat.add(a, b)), Nat.add(Nat.double(a), Nat.double(b)), Dou.double.add(a, b))
    case False{}:
      Dou.double.add(a, b)

def snoc.sum(c: Nat, x: Word(c), +b: Bool) -> {N.to(1n+c, Nt.Word.snoc(c, x, b)) == Nat.add(N.to(c, x), Q.times2(c, Bt(b))) : Nat}:
  match c x:
    case 0n WNil{}:
      %Equal.sym(Nat, N.to(1n, WCon{b, WNil{}}), Q.bit(b, 0n), Q.to.bit(0n, b, WNil{})) : {_ == Bt(b) : Nat}
      bit.zero(b)
    case 1n++p WCon{+d, +t}:
      +s = Nt.Word.snoc(p, t, b)
      %Equal.sym(Nat, N.to(2n+p, WCon{d, s}), Q.bit(d, N.to(1n+p, s)), Q.to.bit(1n+p, d, s)) : {_ == Nat.add(N.to(1n+p, WCon{d, t}), Q.times2(1n+p, Bt(b))) : Nat}
      %Equal.sym(Nat, N.to(1n+p, s), Nat.add(N.to(p, t), Q.times2(p, Bt(b))), snoc.sum(p, t, b)) : {Q.bit(d, _) == Nat.add(N.to(1n+p, WCon{d, t}), Q.times2(1n+p, Bt(b))) : Nat}
      %Equal.sym(Nat, N.to(1n+p, WCon{d, t}), Q.bit(d, N.to(p, t)), Q.to.bit(p, d, t)) : {Q.bit(d, Nat.add(N.to(p, t), Q.times2(p, Bt(b)))) == Nat.add(_, Q.times2(1n+p, Bt(b))) : Nat}
      %Q.times2.out(p, Bt(b)) : {Q.bit(d, Nat.add(N.to(p, t), Q.times2(p, Bt(b)))) == Nat.add(Q.bit(d, N.to(p, t)), _) : Nat}
      bit.add(d, N.to(p, t), Q.times2(p, Bt(b)))

def Snoc.hi(+hy: U32, +ly: U32, +b: U32, +a: Nat) -> U32:
  H.plus(H.plus(Fg.Shl.hi(a, 0, b), hy, H.carry(Fg.Shl.lo(a, b), ly)), 128, H.carry(U32.add(Fg.Shl.lo(a, b), ly), 0))

def Snoc.lo(+hy: U32, +ly: U32, +b: U32, +a: Nat) -> U32:
  U32.add(U32.add(Fg.Shl.lo(a, b), ly), 0)

# the code finds how many bits the Word has
def amount(c: Nat, h: {Nat.is_lt(c, 32n) == True{} : Bool}) -> {Fg.Amount(H.minus(0, 0, U32.is_ge(U32.shrn(Rl.Hw(c), 7n), 18)), U32.sub(U32.shrn(Rl.Hw(c), 7n), 18)) == c : Nat}:
  match c:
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
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      {==}
    case 20n:
      {==}
    case 21n:
      {==}
    case 22n:
      {==}
    case 23n:
      {==}
    case 24n:
      {==}
    case 25n:
      {==}
    case 26n:
      {==}
    case 27n:
      {==}
    case 28n:
      {==}
    case 29n:
      {==}
    case 30n:
      {==}
    case 31n:
      {==}
    case 32n++j:
      K.lt.zero({Fg.Amount(H.minus(0, 0, U32.is_ge(U32.shrn(Rl.Hw(32n+j), 7n), 18)), U32.sub(U32.shrn(Rl.Hw(32n+j), 7n), 18)) == 32n+j : Nat}, j, h)

def snoc.of(+hy: U32, +c: Nat, +b: Nat, +v: Nat, +fb: {N.fits(32n, b) == True{} : Bool}, +f: {N.fits(32n, Nat.add(v, Q.times2(c, b))) == True{} : Bool}) ->
  K.P2({Snoc.hi(hy, U.U(v), U.U(b), c) == H.plus(hy, 128, False{}) : U32}, {Snoc.lo(hy, U.U(v), U.U(b), c) == U.U(Nat.add(v, Q.times2(c, b))) : U32}):
  +s = Q.times2(c, b)
  +fs = N.fits.part(v, 32n, s, f)
  +e = {H.inj(Fg.Shl.hi(c, 0, U.U(b)), Fg.Shl.lo(c, U.U(b)), 0, U.U(s), Op.to.num(s, H.W64(Fg.Shl.hi(c, 0, U.U(b)), Fg.Shl.lo(c, U.U(b))), fs, Op.left(c, 0, U.U(b), b, Op.num(b, fb)))) : K.P2({Fg.Shl.hi(c, 0, U.U(b)) == 0 : U32}, {Fg.Shl.lo(c, U.U(b)) == U.U(s) : U32})}
  +e1 = K.p2.fst({Fg.Shl.hi(c, 0, U.U(b)) == 0 : U32}, {Fg.Shl.lo(c, U.U(b)) == U.U(s) : U32}, e)
  +e2 = K.p2.snd({Fg.Shl.hi(c, 0, U.U(b)) == 0 : U32}, {Fg.Shl.lo(c, U.U(b)) == U.U(s) : U32}, e)
  +g = {(%K.add.comm(v, s) : {N.fits(32n, _) == True{} : Bool}; f : {N.fits(32n, Nat.add(s, v)) == True{} : Bool}) : {N.fits(32n, Nat.add(s, v)) == True{} : Bool}}
  ((%Equal.sym(Bool, H.carry(U32.add(Fg.Shl.lo(c, U.U(b)), U.U(v)), 0), False{}, H.carry.zero(U32.add(Fg.Shl.lo(c, U.U(b)), U.U(v)))) : {H.plus(H.plus(Fg.Shl.hi(c, 0, U.U(b)), hy, H.carry(Fg.Shl.lo(c, U.U(b)), U.U(v))), 128, _) == H.plus(hy, 128, False{}) : U32};
    %Equal.sym(U32, Fg.Shl.hi(c, 0, U.U(b)), 0, e1) : {H.plus(H.plus(_, hy, H.carry(Fg.Shl.lo(c, U.U(b)), U.U(v))), 128, False{}) == H.plus(hy, 128, False{}) : U32};
    %Equal.sym(U32, Fg.Shl.lo(c, U.U(b)), U.U(s), e2) : {H.plus(H.plus(0, hy, H.carry(_, U.U(v))), 128, False{}) == H.plus(hy, 128, False{}) : U32};
    %Equal.sym(Bool, H.carry(U.U(s), U.U(v)), False{}, no_carry(s, v, g)) : {H.plus(H.plus(0, hy, _), 128, False{}) == H.plus(hy, 128, False{}) : U32};
    Equal.cong(U32, U32, x => H.plus(x, 128, False{}), H.plus(0, hy, False{}), hy, plus.zero(hy))
    : {Snoc.hi(hy, U.U(v), U.U(b), c) == H.plus(hy, 128, False{}) : U32}),
   (%Equal.sym(U32, Fg.Shl.lo(c, U.U(b)), U.U(s), e2) : {U32.add(U32.add(_, U.U(v)), 0) == U.U(Nat.add(v, s)) : U32};
    %Equal.sym(U32, U32.add(U.U(s), U.U(v)), U.U(Nat.add(s, v)), U.add(s, v)) : {U32.add(_, 0) == U.U(Nat.add(v, s)) : U32};
    %K.add.comm(s, v) : {U32.add(U.U(Nat.add(s, v)), 0) == U.U(_) : U32};
    H.u32.add.zero(U.U(Nat.add(s, v)))
    : {Snoc.lo(hy, U.U(v), U.U(b), c) == U.U(Nat.add(v, s)) : U32}))

def bt.fits(b: Bool) -> {N.fits(32n, Bt(b)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def snoc.eq(+b: Bool, +c: Nat, +x: Word(c), +a: Nat, +ea: {a == c : Nat}, +h: {Nat.is_lt(c, 32n) == True{} : Bool}) ->
  K.P2({Snoc.hi(Rl.Hw(c), Low(c, x), Bool.to_u32(b), a) == Rl.Hw(1n+c) : U32}, {Snoc.lo(Rl.Hw(c), Low(c, x), Bool.to_u32(b), a) == Low(1n+c, Nt.Word.snoc(c, x, b)) : U32}):
  +v = N.to(c, x)
  +y = Nt.Word.snoc(c, x, b)
  +n = Nat.add(v, Q.times2(c, Bt(b)))
  +g = K.lt.le(c, 32n, h)
  +f = {(%snoc.sum(c, x, b) : {N.fits(32n, _) == True{} : Bool}; fits(1n+c, y, g) : {N.fits(32n, n) == True{} : Bool}) : {N.fits(32n, n) == True{} : Bool}}
  %Equal.sym(Nat, a, c, ea) : K.P2({Snoc.hi(Rl.Hw(c), Low(c, x), Bool.to_u32(b), _) == Rl.Hw(1n+c) : U32}, {Snoc.lo(Rl.Hw(c), Low(c, x), Bool.to_u32(b), _) == Low(1n+c, y) : U32})
  %Equal.sym(U32, Low(c, x), U.U(v), low(c, x, K.lt.weak(c, 32n, h))) : K.P2({Snoc.hi(Rl.Hw(c), _, Bool.to_u32(b), c) == Rl.Hw(1n+c) : U32}, {Snoc.lo(Rl.Hw(c), _, Bool.to_u32(b), c) == Low(1n+c, y) : U32})
  %Equal.sym(U32, Bool.to_u32(b), U.U(Bt(b)), bt(b)) : K.P2({Snoc.hi(Rl.Hw(c), U.U(v), _, c) == Rl.Hw(1n+c) : U32}, {Snoc.lo(Rl.Hw(c), U.U(v), _, c) == Low(1n+c, y) : U32})
  %Equal.sym(U32, Low(1n+c, y), U.U(N.to(1n+c, y)), low(1n+c, y, g)) : K.P2({Snoc.hi(Rl.Hw(c), U.U(v), U.U(Bt(b)), c) == Rl.Hw(1n+c) : U32}, {Snoc.lo(Rl.Hw(c), U.U(v), U.U(Bt(b)), c) == _ : U32})
  %Equal.sym(Nat, N.to(1n+c, y), n, snoc.sum(c, x, b)) : K.P2({Snoc.hi(Rl.Hw(c), U.U(v), U.U(Bt(b)), c) == Rl.Hw(1n+c) : U32}, {Snoc.lo(Rl.Hw(c), U.U(v), U.U(Bt(b)), c) == U.U(_) : U32})
  %more(c, h) : K.P2({Snoc.hi(Rl.Hw(c), U.U(v), U.U(Bt(b)), c) == _ : U32}, {Snoc.lo(Rl.Hw(c), U.U(v), U.U(Bt(b)), c) == U.U(n) : U32})
  snoc.of(Rl.Hw(c), c, Bt(b), v, bt.fits(b), f)

def snoc(+p: Pc.Pl, +ps: Pc.Is(), +b: Bool, +c: Nat, +x: Word(c), +g: {Nat.is_lt(c, 32n) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Rl.Hw(c), Low(c, x)}, Con{Fg.El.w{0, Bool.to_u32(b)}, st}}, h, l, ps, Rl.Hw(1n+c), Low(1n+c, Nt.Word.snoc(c, x, b)), st):
  Op.both(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Rl.Hw(c), Low(c, x)}, Con{Fg.El.w{0, Bool.to_u32(b)}, st}}, h, l, ps, st, Snoc.hi(Rl.Hw(c), Low(c, x), Bool.to_u32(b), Fg.Amount(H.minus(0, 0, U32.is_ge(U32.shrn(Rl.Hw(c), 7n), 18)), U32.sub(U32.shrn(Rl.Hw(c), 7n), 18))), Snoc.lo(Rl.Hw(c), Low(c, x), Bool.to_u32(b), Fg.Amount(H.minus(0, 0, U32.is_ge(U32.shrn(Rl.Hw(c), 7n), 18)), U32.sub(U32.shrn(Rl.Hw(c), 7n), 18))), Rl.Hw(1n+c), Low(1n+c, Nt.Word.snoc(c, x, b)), snoc.eq(b, c, x, Fg.Amount(H.minus(0, 0, U32.is_ge(U32.shrn(Rl.Hw(c), 7n), 18)), U32.sub(U32.shrn(Rl.Hw(c), 7n), 18)), amount(c, g), g),
    Pc.frag(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 18}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shl{}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}, Fg.Fr.as{C.As.i64{128, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}], Con{Fg.El.w{Rl.Hw(c), Low(c, x)}, Con{Fg.El.w{0, Bool.to_u32(b)}, st}}, h, l, Con{Fg.El.w{Snoc.hi(Rl.Hw(c), Low(c, x), Bool.to_u32(b), Fg.Amount(H.minus(0, 0, U32.is_ge(U32.shrn(Rl.Hw(c), 7n), 18)), U32.sub(U32.shrn(Rl.Hw(c), 7n), 18))), Snoc.lo(Rl.Hw(c), Low(c, x), Bool.to_u32(b), Fg.Amount(H.minus(0, 0, U32.is_ge(U32.shrn(Rl.Hw(c), 7n), 18)), U32.sub(U32.shrn(Rl.Hw(c), 7n), 18)))}, st}, Rl.Hw(c), Low(c, x), r, {==}, {==}))
