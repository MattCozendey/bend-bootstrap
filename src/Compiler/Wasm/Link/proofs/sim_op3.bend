# Link: a Word with one more bit
# ==============================
#
# A Word of c bits is a number v below 2^c in the low half, and its kind counts its bits. The
# bit b before it makes b + 2 v, and the bit b after it v + 2^c b.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Native/impl.bend as Nt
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
import ../../../../Shared/proofs/split.bend as By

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

# The bit before
# --------------

def Cons.hi(+hy: U32, +ly: U32, +b: U32) -> U32:
  H.plus(H.plus(H.plus(0, hy, H.carry(b, ly)), U32.and(hy, 0), H.carry(U32.add(b, ly), U32.and(ly, 4294967295))), 128, H.carry(U32.add(U32.add(b, ly), U32.and(ly, 4294967295)), 0))

def Cons.lo(+hy: U32, +ly: U32, +b: U32) -> U32:
  U32.add(U32.add(U32.add(b, ly), U32.and(ly, 4294967295)), 0)

def con.sum(+b: Bool, +c: Nat, +x: Word(c)) -> {N.to(1n+c, WCon{b, x}) == Nat.add(Nat.add(Bt(b), N.to(c, x)), N.to(c, x)) : Nat}:
  Equal.trans(Nat, N.to(1n+c, WCon{b, x}), Q.bit(b, N.to(c, x)), Nat.add(Nat.add(Bt(b), N.to(c, x)), N.to(c, x)), Q.to.bit(c, b, x), By.bool(b, b2 => {Q.bit(b2, N.to(c, x)) == Nat.add(Nat.add(Bt(b2), N.to(c, x)), N.to(c, x)) : Nat}, Equal.cong(Nat, Nat, n => 1n+n, Nat.double(N.to(c, x)), Nat.add(N.to(c, x), N.to(c, x)), Q.twice(N.to(c, x))), Q.twice(N.to(c, x))))

def cons(+p: Pc.Pl, +ps: Pc.Is(), +b: Bool, +c: Nat, +x: Word(c), +g: {Nat.is_lt(c, 32n) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Rl.Hw(c), Low(c, x)}, Con{Fg.El.w{0, Bool.to_u32(b)}, st}}, h, l, ps, Rl.Hw(1n+c), Low(1n+c, WCon{b, x}), st):
  Op.both(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Rl.Hw(c), Low(c, x)}, Con{Fg.El.w{0, Bool.to_u32(b)}, st}}, h, l, ps, st, Cons.hi(Rl.Hw(c), Low(c, x), Bool.to_u32(b)), Cons.lo(Rl.Hw(c), Low(c, x), Bool.to_u32(b)), Rl.Hw(1n+c), Low(1n+c, WCon{b, x}), (+v = N.to(c, x); +n = Nat.add(Nat.add(Bt(b), v), v); +g2 = K.lt.le(c, 32n, g); +f = {(%con.sum(b, c, x) : {N.fits(32n, _) == True{} : Bool}; fits(1n+c, WCon{b, x}, g2) : {N.fits(32n, n) == True{} : Bool}) : {N.fits(32n, n) == True{} : Bool}}; %Equal.sym(U32, Low(c, x), U.U(v), low(c, x, K.lt.weak(c, 32n, g))) : K.P2({Cons.hi(Rl.Hw(c), _, Bool.to_u32(b)) == Rl.Hw(1n+c) : U32}, {Cons.lo(Rl.Hw(c), _, Bool.to_u32(b)) == Low(1n+c, WCon{b, x}) : U32}); %Equal.sym(U32, Bool.to_u32(b), U.U(Bt(b)), bt(b)) : K.P2({Cons.hi(Rl.Hw(c), U.U(v), _) == Rl.Hw(1n+c) : U32}, {Cons.lo(Rl.Hw(c), U.U(v), _) == Low(1n+c, WCon{b, x}) : U32}); %Equal.sym(U32, Low(1n+c, WCon{b, x}), U.U(N.to(1n+c, WCon{b, x})), low(1n+c, WCon{b, x}, g2)) : K.P2({Cons.hi(Rl.Hw(c), U.U(v), U.U(Bt(b))) == Rl.Hw(1n+c) : U32}, {Cons.lo(Rl.Hw(c), U.U(v), U.U(Bt(b))) == _ : U32}); %Equal.sym(Nat, N.to(1n+c, WCon{b, x}), n, con.sum(b, c, x)) : K.P2({Cons.hi(Rl.Hw(c), U.U(v), U.U(Bt(b))) == Rl.Hw(1n+c) : U32}, {Cons.lo(Rl.Hw(c), U.U(v), U.U(Bt(b))) == U.U(_) : U32}); %more(c, g) : K.P2({Cons.hi(Rl.Hw(c), U.U(v), U.U(Bt(b))) == _ : U32}, {Cons.lo(Rl.Hw(c), U.U(v), U.U(Bt(b))) == U.U(n) : U32}); +e1 = {no_carry(Bt(b), v, N.fits.add(32n, Nat.add(Bt(b), v), v, f)) : {H.carry(U.U(Bt(b)), U.U(v)) == False{} : Bool}}; +e2 = {no_carry(Nat.add(Bt(b), v), v, f) : {H.carry(U.U(Nat.add(Bt(b), v)), U.U(v)) == False{} : Bool}}; +a1 = {U.add(Bt(b), v) : {U32.add(U.U(Bt(b)), U.U(v)) == U.U(Nat.add(Bt(b), v)) : U32}}; +a2 = {U.add(Nat.add(Bt(b), v), v) : {U32.add(U.U(Nat.add(Bt(b), v)), U.U(v)) == U.U(Nat.add(Nat.add(Bt(b), v), v)) : U32}}; +w = U.U(Nat.add(Nat.add(Bt(b), v), v)); ((%Equal.sym(U32, U32.and(U.U(v), 4294967295), U.U(v), H.u32.and.ones(U.U(v))) : {H.plus(H.plus(H.plus(0, Rl.Hw(c), H.carry(U.U(Bt(b)), U.U(v))), U32.and(Rl.Hw(c), 0), H.carry(U32.add(U.U(Bt(b)), U.U(v)), _)), 128, H.carry(U32.add(U32.add(U.U(Bt(b)), U.U(v)), _), 0)) == H.plus(Rl.Hw(c), 128, False{}) : U32}; %Equal.sym(U32, U32.and(Rl.Hw(c), 0), 0, H.u32.and.zero(Rl.Hw(c))) : {H.plus(H.plus(H.plus(0, Rl.Hw(c), H.carry(U.U(Bt(b)), U.U(v))), _, H.carry(U32.add(U.U(Bt(b)), U.U(v)), U.U(v))), 128, H.carry(U32.add(U32.add(U.U(Bt(b)), U.U(v)), U.U(v)), 0)) == H.plus(Rl.Hw(c), 128, False{}) : U32}; %Equal.sym(Bool, H.carry(U32.add(U32.add(U.U(Bt(b)), U.U(v)), U.U(v)), 0), False{}, H.carry.zero(U32.add(U32.add(U.U(Bt(b)), U.U(v)), U.U(v)))) : {H.plus(H.plus(H.plus(0, Rl.Hw(c), H.carry(U.U(Bt(b)), U.U(v))), 0, H.carry(U32.add(U.U(Bt(b)), U.U(v)), U.U(v))), 128, _) == H.plus(Rl.Hw(c), 128, False{}) : U32}; %Equal.sym(U32, U32.add(U.U(Bt(b)), U.U(v)), U.U(Nat.add(Bt(b), v)), a1) : {H.plus(H.plus(H.plus(0, Rl.Hw(c), H.carry(U.U(Bt(b)), U.U(v))), 0, H.carry(_, U.U(v))), 128, False{}) == H.plus(Rl.Hw(c), 128, False{}) : U32}; %Equal.sym(Bool, H.carry(U.U(Nat.add(Bt(b), v)), U.U(v)), False{}, e2) : {H.plus(H.plus(H.plus(0, Rl.Hw(c), H.carry(U.U(Bt(b)), U.U(v))), 0, _), 128, False{}) == H.plus(Rl.Hw(c), 128, False{}) : U32}; %Equal.sym(Bool, H.carry(U.U(Bt(b)), U.U(v)), False{}, e1) : {H.plus(H.plus(H.plus(0, Rl.Hw(c), _), 0, False{}), 128, False{}) == H.plus(Rl.Hw(c), 128, False{}) : U32}; %Equal.sym(U32, H.plus(0, Rl.Hw(c), False{}), Rl.Hw(c), plus.zero(Rl.Hw(c))) : {H.plus(H.plus(_, 0, False{}), 128, False{}) == H.plus(Rl.Hw(c), 128, False{}) : U32}; Equal.cong(U32, U32, x2 => H.plus(x2, 128, False{}), H.plus(Rl.Hw(c), 0, False{}), Rl.Hw(c), (%Equal.sym(U32, H.plus(Rl.Hw(c), 0, False{}), U32.add(Rl.Hw(c), 0), H.plus.f(Rl.Hw(c), 0)) : {_ == Rl.Hw(c) : U32}; H.u32.add.zero(Rl.Hw(c)))) : {Cons.hi(Rl.Hw(c), U.U(v), U.U(Bt(b))) == H.plus(Rl.Hw(c), 128, False{}) : U32}), (%Equal.sym(U32, U32.and(U.U(v), 4294967295), U.U(v), H.u32.and.ones(U.U(v))) : {U32.add(U32.add(U32.add(U.U(Bt(b)), U.U(v)), _), 0) == w : U32}; %Equal.sym(U32, U32.add(U.U(Bt(b)), U.U(v)), U.U(Nat.add(Bt(b), v)), a1) : {U32.add(U32.add(_, U.U(v)), 0) == w : U32}; %Equal.sym(U32, U32.add(U.U(Nat.add(Bt(b), v)), U.U(v)), w, a2) : {U32.add(_, 0) == w : U32}; H.u32.add.zero(w) : {Cons.lo(Rl.Hw(c), U.U(v), U.U(Bt(b))) == w : U32}))),
    Pc.frag(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}, Fg.Fr.as{C.As.i64{128, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}], Con{Fg.El.w{Rl.Hw(c), Low(c, x)}, Con{Fg.El.w{0, Bool.to_u32(b)}, st}}, h, l, Con{Fg.El.w{Cons.hi(Rl.Hw(c), Low(c, x), Bool.to_u32(b)), Cons.lo(Rl.Hw(c), Low(c, x), Bool.to_u32(b))}, st}, Rl.Hw(c), Low(c, x), r, {==}, {==}))

def bit.add(d: Bool, +a: Nat, +b: Nat) -> {Q.bit(d, Nat.add(a, b)) == Nat.add(Q.bit(d, a), Nat.double(b)) : Nat}:
  match d:
    case True{}:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.double(Nat.add(a, b)), Nat.add(Nat.double(a), Nat.double(b)), Dou.double.add(a, b))
    case False{}:
      Dou.double.add(a, b)

def snoc.sum(c: Nat, x: Word(c), +b: Bool) -> {N.to(1n+c, Nt.Word.snoc(c, x, b)) == Nat.add(N.to(c, x), Q.times2(c, Bt(b))) : Nat}:
  match c x:
    case 0n WNil{}:
      %Equal.sym(Nat, N.to(1n, WCon{b, x}), Q.bit(b, 0n), Q.to.bit(0n, b, x)) : {_ == Bt(b) : Nat}
      By.bool(b, b2 => {Q.bit(b2, 0n) == Bt(b2) : Nat}, {==}, {==})
    case 1n++p WCon{+d, +t}:
      +s = Nt.Word.snoc(p, t, b)
      %Equal.sym(Nat, N.to(2n+p, WCon{d, s}), Q.bit(d, N.to(1n+p, s)), Q.to.bit(1n+p, d, s)) : {_ == Nat.add(N.to(1n+p, x), Q.times2(1n+p, Bt(b))) : Nat}
      %Equal.sym(Nat, N.to(1n+p, s), Nat.add(N.to(p, t), Q.times2(p, Bt(b))), snoc.sum(p, t, b)) : {Q.bit(d, _) == Nat.add(N.to(1n+p, x), Q.times2(1n+p, Bt(b))) : Nat}
      %Equal.sym(Nat, N.to(1n+p, x), Q.bit(d, N.to(p, t)), Q.to.bit(p, d, t)) : {Q.bit(d, Nat.add(N.to(p, t), Q.times2(p, Bt(b)))) == Nat.add(_, Q.times2(1n+p, Bt(b))) : Nat}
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

def snoc(+p: Pc.Pl, +ps: Pc.Is(), +b: Bool, +c: Nat, +x: Word(c), +g: {Nat.is_lt(c, 32n) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Rl.Hw(c), Low(c, x)}, Con{Fg.El.w{0, Bool.to_u32(b)}, st}}, h, l, ps, Rl.Hw(1n+c), Low(1n+c, Nt.Word.snoc(c, x, b)), st):
  Op.both(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Rl.Hw(c), Low(c, x)}, Con{Fg.El.w{0, Bool.to_u32(b)}, st}}, h, l, ps, st, Snoc.hi(Rl.Hw(c), Low(c, x), Bool.to_u32(b), Fg.Amount(H.minus(0, 0, U32.is_ge(U32.shrn(Rl.Hw(c), 7n), 18)), U32.sub(U32.shrn(Rl.Hw(c), 7n), 18))), Snoc.lo(Rl.Hw(c), Low(c, x), Bool.to_u32(b), Fg.Amount(H.minus(0, 0, U32.is_ge(U32.shrn(Rl.Hw(c), 7n), 18)), U32.sub(U32.shrn(Rl.Hw(c), 7n), 18))), Rl.Hw(1n+c), Low(1n+c, Nt.Word.snoc(c, x, b)), (+v = N.to(c, x); +y = Nt.Word.snoc(c, x, b); +n = Nat.add(v, Q.times2(c, Bt(b))); +g3 = K.lt.le(c, 32n, g); +f = {(%snoc.sum(c, x, b) : {N.fits(32n, _) == True{} : Bool}; fits(1n+c, y, g3) : {N.fits(32n, n) == True{} : Bool}) : {N.fits(32n, n) == True{} : Bool}}; %Equal.sym(Nat, Fg.Amount(H.minus(0, 0, U32.is_ge(U32.shrn(Rl.Hw(c), 7n), 18)), U32.sub(U32.shrn(Rl.Hw(c), 7n), 18)), c, amount(c, g)) : K.P2({Snoc.hi(Rl.Hw(c), Low(c, x), Bool.to_u32(b), _) == Rl.Hw(1n+c) : U32}, {Snoc.lo(Rl.Hw(c), Low(c, x), Bool.to_u32(b), _) == Low(1n+c, y) : U32}); %Equal.sym(U32, Low(c, x), U.U(v), low(c, x, K.lt.weak(c, 32n, g))) : K.P2({Snoc.hi(Rl.Hw(c), _, Bool.to_u32(b), c) == Rl.Hw(1n+c) : U32}, {Snoc.lo(Rl.Hw(c), _, Bool.to_u32(b), c) == Low(1n+c, y) : U32}); %Equal.sym(U32, Bool.to_u32(b), U.U(Bt(b)), bt(b)) : K.P2({Snoc.hi(Rl.Hw(c), U.U(v), _, c) == Rl.Hw(1n+c) : U32}, {Snoc.lo(Rl.Hw(c), U.U(v), _, c) == Low(1n+c, y) : U32}); %Equal.sym(U32, Low(1n+c, y), U.U(N.to(1n+c, y)), low(1n+c, y, g3)) : K.P2({Snoc.hi(Rl.Hw(c), U.U(v), U.U(Bt(b)), c) == Rl.Hw(1n+c) : U32}, {Snoc.lo(Rl.Hw(c), U.U(v), U.U(Bt(b)), c) == _ : U32}); %Equal.sym(Nat, N.to(1n+c, y), n, snoc.sum(c, x, b)) : K.P2({Snoc.hi(Rl.Hw(c), U.U(v), U.U(Bt(b)), c) == Rl.Hw(1n+c) : U32}, {Snoc.lo(Rl.Hw(c), U.U(v), U.U(Bt(b)), c) == U.U(_) : U32}); %more(c, g) : K.P2({Snoc.hi(Rl.Hw(c), U.U(v), U.U(Bt(b)), c) == _ : U32}, {Snoc.lo(Rl.Hw(c), U.U(v), U.U(Bt(b)), c) == U.U(n) : U32}); +s = Q.times2(c, Bt(b)); +fs = N.fits.part(v, 32n, s, f); +e = {H.inj(Fg.Shl.hi(c, 0, U.U(Bt(b))), Fg.Shl.lo(c, U.U(Bt(b))), 0, U.U(s), Op.to.num(s, H.W64(Fg.Shl.hi(c, 0, U.U(Bt(b))), Fg.Shl.lo(c, U.U(Bt(b)))), fs, Op.left(c, 0, U.U(Bt(b)), Bt(b), Op.num(Bt(b), By.bool(b, b2 => {N.fits(32n, Bt(b2)) == True{} : Bool}, {==}, {==}))))) : K.P2({Fg.Shl.hi(c, 0, U.U(Bt(b))) == 0 : U32}, {Fg.Shl.lo(c, U.U(Bt(b))) == U.U(s) : U32})}; +e1 = K.p2.fst({Fg.Shl.hi(c, 0, U.U(Bt(b))) == 0 : U32}, {Fg.Shl.lo(c, U.U(Bt(b))) == U.U(s) : U32}, e); +e2 = K.p2.snd({Fg.Shl.hi(c, 0, U.U(Bt(b))) == 0 : U32}, {Fg.Shl.lo(c, U.U(Bt(b))) == U.U(s) : U32}, e); +g2 = {(%K.add.comm(v, s) : {N.fits(32n, _) == True{} : Bool}; f : {N.fits(32n, Nat.add(s, v)) == True{} : Bool}) : {N.fits(32n, Nat.add(s, v)) == True{} : Bool}}; ((%Equal.sym(Bool, H.carry(U32.add(Fg.Shl.lo(c, U.U(Bt(b))), U.U(v)), 0), False{}, H.carry.zero(U32.add(Fg.Shl.lo(c, U.U(Bt(b))), U.U(v)))) : {H.plus(H.plus(Fg.Shl.hi(c, 0, U.U(Bt(b))), Rl.Hw(c), H.carry(Fg.Shl.lo(c, U.U(Bt(b))), U.U(v))), 128, _) == H.plus(Rl.Hw(c), 128, False{}) : U32}; %Equal.sym(U32, Fg.Shl.hi(c, 0, U.U(Bt(b))), 0, e1) : {H.plus(H.plus(_, Rl.Hw(c), H.carry(Fg.Shl.lo(c, U.U(Bt(b))), U.U(v))), 128, False{}) == H.plus(Rl.Hw(c), 128, False{}) : U32}; %Equal.sym(U32, Fg.Shl.lo(c, U.U(Bt(b))), U.U(s), e2) : {H.plus(H.plus(0, Rl.Hw(c), H.carry(_, U.U(v))), 128, False{}) == H.plus(Rl.Hw(c), 128, False{}) : U32}; %Equal.sym(Bool, H.carry(U.U(s), U.U(v)), False{}, no_carry(s, v, g2)) : {H.plus(H.plus(0, Rl.Hw(c), _), 128, False{}) == H.plus(Rl.Hw(c), 128, False{}) : U32}; Equal.cong(U32, U32, x2 => H.plus(x2, 128, False{}), H.plus(0, Rl.Hw(c), False{}), Rl.Hw(c), plus.zero(Rl.Hw(c))) : {Snoc.hi(Rl.Hw(c), U.U(v), U.U(Bt(b)), c) == H.plus(Rl.Hw(c), 128, False{}) : U32}), (%Equal.sym(U32, Fg.Shl.lo(c, U.U(Bt(b))), U.U(s), e2) : {U32.add(U32.add(_, U.U(v)), 0) == U.U(Nat.add(v, s)) : U32}; %Equal.sym(U32, U32.add(U.U(s), U.U(v)), U.U(Nat.add(s, v)), U.add(s, v)) : {U32.add(_, 0) == U.U(Nat.add(v, s)) : U32}; %K.add.comm(s, v) : {U32.add(U.U(Nat.add(s, v)), 0) == U.U(_) : U32}; H.u32.add.zero(U.U(Nat.add(s, v))) : {Snoc.lo(Rl.Hw(c), U.U(v), U.U(Bt(b)), c) == U.U(Nat.add(v, s)) : U32}))),
    Pc.frag(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 18}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shl{}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}, Fg.Fr.as{C.As.i64{128, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}], Con{Fg.El.w{Rl.Hw(c), Low(c, x)}, Con{Fg.El.w{0, Bool.to_u32(b)}, st}}, h, l, Con{Fg.El.w{Snoc.hi(Rl.Hw(c), Low(c, x), Bool.to_u32(b), Fg.Amount(H.minus(0, 0, U32.is_ge(U32.shrn(Rl.Hw(c), 7n), 18)), U32.sub(U32.shrn(Rl.Hw(c), 7n), 18))), Snoc.lo(Rl.Hw(c), Low(c, x), Bool.to_u32(b), Fg.Amount(H.minus(0, 0, U32.is_ge(U32.shrn(Rl.Hw(c), 7n), 18)), U32.sub(U32.shrn(Rl.Hw(c), 7n), 18)))}, st}, Rl.Hw(c), Low(c, x), r, {==}, {==}))
