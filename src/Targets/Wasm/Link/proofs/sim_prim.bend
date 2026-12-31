# Link: the code of arithmetic
# ============================
#
# A number is in the low half of its word, and the high half says its kind. The operations
# on Nats give none{} when 32 bits do not hold the result.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../Model/shared/shared/syntax.bend as Sx
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/num/int.bend as In
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/amount.bend as Am
import ../../../../Compiler/Native/proofs/limits.bend as Lm
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/frag.bend as Fg
import ./place.bend as Pc
import ./sim_op.bend as Op
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/nums.bend as Nu

# Nats
# ----

# the halves of the Nat m, or of none{}
def Nh(b: Bool) -> U32:
  Bool.pick(U32, b, 2064, 4294967295)

def Nl(b: Bool, m: Nat) -> U32:
  Bool.pick(U32, b, U32.from_nat(m), 4294967295)

# a sum s of the halves of a Nat, or none{} when it passed 32 bits
def sum.if(k: Bool, +s: U32) -> K.P2({Bool.pick(U32, U32.is_eq(H.plus(2064, 0, k), 2064), H.plus(2064, 0, k), 4294967295) == Nh(Bool.not(k)) : U32}, {Bool.pick(U32, U32.is_eq(H.plus(2064, 0, k), 2064), s, 4294967295) == Bool.pick(U32, Bool.not(k), s, 4294967295) : U32}):
  match k:
    case True{}:
      ({==}, {==})
    case False{}:
      ({==}, {==})

def Sum.hi(+a: Nat, +y: U32) -> U32:
  +k = H.carry(U32.from_nat(a), y)
  Bool.pick(U32, U32.is_eq(H.plus(2064, 0, k), 2064), H.plus(2064, 0, k), 4294967295)

def Sum.lo(+a: Nat, +y: U32) -> U32:
  Bool.pick(U32, U32.is_eq(H.plus(2064, 0, H.carry(U32.from_nat(a), y)), 2064), U32.add(U32.from_nat(a), y), 4294967295)

def sum.of(+a: Nat, +c: Nat, +y: U32, +ey: {y == U32.from_nat(c) : U32}, +fa: {N.fits(Nu.n32(), a) == True{} : Bool}, +fc: {N.fits(Nu.n32(), c) == True{} : Bool}) ->
  K.P2({Sum.hi(a, y) == Nh(Nt.Nat.fits(Nat.add(a, c))) : U32}, {Sum.lo(a, y) == Nl(Nt.Nat.fits(Nat.add(a, c)), Nat.add(a, c)) : U32}):
  +m = Nat.add(a, c)
  %Equal.sym(U32, y, U.U(c), ey) : K.P2({Sum.hi(a, _) == Nh(Nt.Nat.fits(m)) : U32}, {Sum.lo(a, _) == Nl(Nt.Nat.fits(m), m) : U32})
  %Equal.sym(Bool, Nt.Nat.fits(m), N.fits(Nu.n32(), m), Lm.fits.eq(m)) : K.P2({Sum.hi(a, U.U(c)) == Nh(_) : U32}, {Sum.lo(a, U.U(c)) == Nl(_, m) : U32})
  %Bo.not.not(N.fits(Nu.n32(), m)) : K.P2({Sum.hi(a, U.U(c)) == Nh(_) : U32}, {Sum.lo(a, U.U(c)) == Nl(_, m) : U32})
  %U.carry(a, c, fa, fc) : K.P2({Sum.hi(a, U.U(c)) == Nh(Bool.not(_)) : U32}, {Sum.lo(a, U.U(c)) == Nl(Bool.not(_), m) : U32})
  %U.add(a, c) : K.P2({Sum.hi(a, U.U(c)) == Nh(Bool.not(H.carry(U.U(a), U.U(c)))) : U32}, {Sum.lo(a, U.U(c)) == Bool.pick(U32, Bool.not(H.carry(U.U(a), U.U(c))), _, 4294967295) : U32})
  sum.if(H.carry(U.U(a), U.U(c)), U32.add(U.U(a), U.U(c)))

def nat_add(+p: Pc.Pl, +ps: Pc.Is(), +a: Nat, +c: Nat, +fa: {N.fits(Nu.n32(), a) == True{} : Bool}, +fc: {N.fits(Nu.n32(), c) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(c)}, Con{Fg.El.w{2064, U32.from_nat(a)}, st}}, h, l, ps, Nh(Nt.Nat.fits(Nat.add(a, c))), Nl(Nt.Nat.fits(Nat.add(a, c)), Nat.add(a, c)), st):
  Op.both(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(c)}, Con{Fg.El.w{2064, U32.from_nat(a)}, st}}, h, l, ps, st, Sum.hi(a, U32.and(U32.from_nat(c), 4294967295)), Sum.lo(a, U32.and(U32.from_nat(c), 4294967295)), Nh(Nt.Nat.fits(Nat.add(a, c))), Nl(Nt.Nat.fits(Nat.add(a, c)), Nat.add(a, c)), sum.of(a, c, U32.and(U32.from_nat(c), 4294967295), H.u32.and.ones(U32.from_nat(c)), fa, fc),
    Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_add{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}, Fg.Fr.tee{}, Fg.Fr.as{C.As.mask{C.Mask.ones{}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 2064}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.select{}}}], Con{Fg.El.w{2064, U32.from_nat(c)}, Con{Fg.El.w{2064, U32.from_nat(a)}, st}}, h, l, Con{Fg.El.w{Sum.hi(a, U32.and(U32.from_nat(c), 4294967295)), Sum.lo(a, U32.and(U32.from_nat(c), 4294967295))}, st}, H.plus(2064, 0, H.carry(U32.from_nat(a), U32.and(U32.from_nat(c), 4294967295))), U32.add(U32.from_nat(a), U32.and(U32.from_nat(c), 4294967295)), r, {==}, {==}))

def nat_double(+p: Pc.Pl, +ps: Pc.Is(), +a: Nat, +fa: {N.fits(Nu.n32(), a) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_double{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(a)}, st}, h, l, ps, Nh(Nt.Nat.fits(Nat.double(a))), Nl(Nt.Nat.fits(Nat.double(a)), Nat.double(a)), st):
  Op.both(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_double{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(a)}, st}, h, l, ps, st, Sum.hi(a, U32.and(U32.from_nat(a), 4294967295)), Sum.lo(a, U32.and(U32.from_nat(a), 4294967295)), Nh(Nt.Nat.fits(Nat.double(a))), Nl(Nt.Nat.fits(Nat.double(a)), Nat.double(a)), (%Equal.sym(Nat, Nat.double(a), Nat.add(a, a), Q.twice(a)) : K.P2({Sum.hi(a, U32.and(U32.from_nat(a), 4294967295)) == Nh(Nt.Nat.fits(_)) : U32}, {Sum.lo(a, U32.and(U32.from_nat(a), 4294967295)) == Nl(Nt.Nat.fits(_), _) : U32}); sum.of(a, a, U32.and(U32.from_nat(a), 4294967295), H.u32.and.ones(U32.from_nat(a)), fa, fa) : K.P2({Sum.hi(a, U32.and(U32.from_nat(a), 4294967295)) == Nh(Nt.Nat.fits(Nat.double(a))) : U32}, {Sum.lo(a, U32.and(U32.from_nat(a), 4294967295)) == Nl(Nt.Nat.fits(Nat.double(a)), Nat.double(a)) : U32})),
    Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_double{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}, Fg.Fr.tee{}, Fg.Fr.as{C.As.mask{C.Mask.ones{}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 2064}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.select{}}}], Con{Fg.El.w{2064, U32.from_nat(a)}, st}, h, l, Con{Fg.El.w{Sum.hi(a, U32.and(U32.from_nat(a), 4294967295)), Sum.lo(a, U32.and(U32.from_nat(a), 4294967295))}, st}, H.plus(2064, 0, H.carry(U32.from_nat(a), U32.and(U32.from_nat(a), 4294967295))), U32.add(U32.from_nat(a), U32.and(U32.from_nat(a), 4294967295)), r, {==}, {==}))

def ge.zero(a: Nat) -> {Cmp.is_ge(Nat.cmp(a, 0n)) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def pred.ge(+a: Nat, +f: {N.fits(Nu.n32(), 1n+a) == True{} : Bool}) -> {U32.is_ge(U.U(1n+a), 1) == True{} : Bool}:
  %Equal.sym(Cmp, U32.cmp(U.U(1n+a), U.U(1n)), Nat.cmp(1n+a, 1n), U.cmp(1n+a, 1n, f, {==})) : {Cmp.is_ge(_) == True{} : Bool}
  ge.zero(a)

def nat_pred(+p: Pc.Pl, +ps: Pc.Is(), +a: Nat, +f: {N.fits(Nu.n32(), 1n+a) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_pred{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(1n+a)}, st}, h, l, ps, 2064, U32.from_nat(a), st):
  Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_pred{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(1n+a)}, st}, h, l, ps, st, H.minus(2064, 0, U32.is_ge(U32.from_nat(1n+a), 1)), U32.sub(U32.from_nat(1n+a), 1), 2064, U32.from_nat(a), (%Equal.sym(Bool, U32.is_ge(U.U(1n+a), 1), True{}, pred.ge(a, f)) : {H.minus(2064, 0, _) == 2064 : U32}; {==} : {H.minus(2064, 0, U32.is_ge(U32.from_nat(1n+a), 1)) == 2064 : U32}), U321.succ.pred(a),
    Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_pred{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 1}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}], Con{Fg.El.w{2064, U32.from_nat(1n+a)}, st}, h, l, Con{Fg.El.w{H.minus(2064, 0, U32.is_ge(U32.from_nat(1n+a), 1)), U32.sub(U32.from_nat(1n+a), 1)}, st}, h, l, r, {==}, {==}))

# a - c, or 0
def Diff.hi(+a: Nat, +c: Nat) -> U32:
  U32.or(Bool.pick(U32, In.Int.is_ge_s(Nu.n64(), H.W64(H.minus(2064, 2064, U32.is_ge(U32.from_nat(a), U32.from_nat(c))), U32.sub(U32.from_nat(a), U32.from_nat(c))), H.W64(0, 0)), H.minus(2064, 2064, U32.is_ge(U32.from_nat(a), U32.from_nat(c))), 0), 2064)

def Diff.lo(+a: Nat, +c: Nat) -> U32:
  U32.or(Bool.pick(U32, In.Int.is_ge_s(Nu.n64(), H.W64(H.minus(2064, 2064, U32.is_ge(U32.from_nat(a), U32.from_nat(c))), U32.sub(U32.from_nat(a), U32.from_nat(c))), H.W64(0, 0)), U32.sub(U32.from_nat(a), U32.from_nat(c)), 0), 0)

def sub.none(a: Nat, c: Nat, h: {Nat.is_le(c, a) == False{} : Bool}) -> {Nat.sub(a, c) == 0n : Nat}:
  match a c:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n++p 0n:
      K.ft({Nat.sub(1n+p, 0n) == 0n : Nat}, h)
    case 1n+p 1n+q:
      sub.none(p, q, h)

def diff.if(b: Bool, +a: Nat, +c: Nat, +e: {Nat.is_le(c, a) == b : Bool}) ->
  K.P2({U32.or(Bool.pick(U32, Bool.not(H.sign(Bool.pick(U32, b, 0, 4294967295))), Bool.pick(U32, b, 0, 4294967295), 0), 2064) == 2064 : U32}, {U32.or(Bool.pick(U32, Bool.not(H.sign(Bool.pick(U32, b, 0, 4294967295))), U32.sub(U32.from_nat(a), U32.from_nat(c)), 0), 0) == U32.from_nat(Nat.sub(a, c)) : U32}):
  match b:
    case True{}:
      ({==}, Equal.trans(U32, U32.or(U32.sub(U32.from_nat(a), U32.from_nat(c)), 0), U32.sub(U32.from_nat(a), U32.from_nat(c)), U.U(Nat.sub(a, c)), H.u32.or.zero(U32.sub(U32.from_nat(a), U32.from_nat(c))), U.sub(a, c, e)))
    case False{}:
      ({==}, Equal.cong(Nat, U32, n => U.U(n), 0n, Nat.sub(a, c), Equal.sym(Nat, Nat.sub(a, c), 0n, sub.none(a, c, e))))

def ge.le(a: Nat, c: Nat) -> {Cmp.is_ge(Nat.cmp(a, c)) == Nat.is_le(c, a) : Bool}:
  match a c:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      ge.le(p, q)

def diff(+a: Nat, +c: Nat, +fa: {N.fits(Nu.n32(), a) == True{} : Bool}, +fc: {N.fits(Nu.n32(), c) == True{} : Bool}) -> K.P2({Diff.hi(a, c) == 2064 : U32}, {Diff.lo(a, c) == U32.from_nat(Nat.sub(a, c)) : U32}):
  %Equal.sym(Bool, In.Int.is_ge_s(Nu.n64(), H.W64(H.minus(2064, 2064, U32.is_ge(U32.from_nat(a), U32.from_nat(c))), U32.sub(U32.from_nat(a), U32.from_nat(c))), H.W64(0, 0)), Bool.not(H.sign(H.minus(2064, 2064, U32.is_ge(U32.from_nat(a), U32.from_nat(c))))), Am.is_ge.zero(H.minus(2064, 2064, U32.is_ge(U32.from_nat(a), U32.from_nat(c))), U32.sub(U32.from_nat(a), U32.from_nat(c)))) :
    K.P2({U32.or(Bool.pick(U32, _, H.minus(2064, 2064, U32.is_ge(U32.from_nat(a), U32.from_nat(c))), 0), 2064) == 2064 : U32}, {U32.or(Bool.pick(U32, _, U32.sub(U32.from_nat(a), U32.from_nat(c)), 0), 0) == U32.from_nat(Nat.sub(a, c)) : U32})
  %Equal.sym(U32, H.minus(2064, 2064, U32.is_ge(U32.from_nat(a), U32.from_nat(c))), Bool.pick(U32, U32.is_ge(U.U(a), U.U(c)), 0, 4294967295), Am.minus.same(2064, U32.is_ge(U.U(a), U.U(c)))) :
    K.P2({U32.or(Bool.pick(U32, Bool.not(H.sign(_)), _, 0), 2064) == 2064 : U32}, {U32.or(Bool.pick(U32, Bool.not(H.sign(_)), U32.sub(U32.from_nat(a), U32.from_nat(c)), 0), 0) == U32.from_nat(Nat.sub(a, c)) : U32})
  %Equal.sym(Cmp, U32.cmp(U.U(a), U.U(c)), Nat.cmp(a, c), U.cmp(a, c, fa, fc)) :
    K.P2({U32.or(Bool.pick(U32, Bool.not(H.sign(Bool.pick(U32, Cmp.is_ge(_), 0, 4294967295))), Bool.pick(U32, Cmp.is_ge(_), 0, 4294967295), 0), 2064) == 2064 : U32}, {U32.or(Bool.pick(U32, Bool.not(H.sign(Bool.pick(U32, Cmp.is_ge(_), 0, 4294967295))), U32.sub(U32.from_nat(a), U32.from_nat(c)), 0), 0) == U32.from_nat(Nat.sub(a, c)) : U32})
  %Equal.sym(Bool, Cmp.is_ge(Nat.cmp(a, c)), Nat.is_le(c, a), ge.le(a, c)) :
    K.P2({U32.or(Bool.pick(U32, Bool.not(H.sign(Bool.pick(U32, _, 0, 4294967295))), Bool.pick(U32, _, 0, 4294967295), 0), 2064) == 2064 : U32}, {U32.or(Bool.pick(U32, Bool.not(H.sign(Bool.pick(U32, _, 0, 4294967295))), U32.sub(U32.from_nat(a), U32.from_nat(c)), 0), 0) == U32.from_nat(Nat.sub(a, c)) : U32})
  diff.if(Nat.is_le(c, a), a, c, {==})

def nat_sub(+p: Pc.Pl, +ps: Pc.Is(), +a: Nat, +c: Nat, +fa: {N.fits(Nu.n32(), a) == True{} : Bool}, +fc: {N.fits(Nu.n32(), c) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(c)}, Con{Fg.El.w{2064, U32.from_nat(a)}, st}}, h, l, ps, 2064, U32.from_nat(Nat.sub(a, c)), st):
  Op.both(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(c)}, Con{Fg.El.w{2064, U32.from_nat(a)}, st}}, h, l, ps, st, Diff.hi(a, c), Diff.lo(a, c), 2064, U32.from_nat(Nat.sub(a, c)), diff(a, c, fa, fc),
    Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_sub{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{0, 0}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.ge{True{}}}}}, Fg.Fr.as{C.As.op{C.Op.select{}}}, Fg.Fr.as{C.As.i64{2064, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2064, U32.from_nat(c)}, Con{Fg.El.w{2064, U32.from_nat(a)}, st}}, h, l, Con{Fg.El.w{Diff.hi(a, c), Diff.lo(a, c)}, st}, H.minus(2064, 2064, U32.is_ge(U32.from_nat(a), U32.from_nat(c))), U32.sub(U32.from_nat(a), U32.from_nat(c)), r, {==}, {==}))

# a product of 64 bits, or none{}
def Prod(x: U32, y: U32) -> Word(Nu.n64()):
  Word.mul(Nu.n64(), H.W64(0, x), H.W64(0, y))

def prod.if(b: Bool, +p: Nat, +w: Word(Nu.n64()), +ew: {w == N.from(Nu.n64(), p) : Word(Nu.n64())}, +e: {N.fits(Nu.n32(), p) == b : Bool}) ->
  K.P2({Bool.pick(U32, b, U32.or(H.hi(w), 2064), 4294967295) == Nh(b) : U32}, {Bool.pick(U32, b, U32.or(H.lo(w), 0), 4294967295) == Nl(b, p) : U32}):
  match b:
    case True{}:
      ((%Equal.sym(Word(Nu.n64()), w, N.from(Nu.n64(), p), ew) : {U32.or(H.hi(_), 2064) == 2064 : U32};
        %Q.wide(p, e) : {U32.or(H.hi(_), 2064) == 2064 : U32};
        %Equal.sym(U32, H.hi(H.W64(0, U.U(p))), 0, H.hi.of(0, U.U(p))) : {U32.or(_, 2064) == 2064 : U32}; {==} : {U32.or(H.hi(w), 2064) == 2064 : U32}),
       Equal.trans(U32, U32.or(H.lo(w), 0), H.lo(w), U.U(p), H.u32.or.zero(H.lo(w)), (%Equal.sym(Word(Nu.n64()), w, N.from(Nu.n64(), p), ew) : {H.lo(_) == U.U(p) : U32}; Q.wide.lo(p) : {H.lo(w) == U.U(p) : U32})))
    case False{}:
      ({==}, {==})

def prod.of(+a: Nat, +c: Nat, +x: U32, +y: U32, +ex: {x == U32.from_nat(a) : U32}, +ey: {y == U32.from_nat(c) : U32}, +fa: {N.fits(Nu.n32(), a) == True{} : Bool}, +fc: {N.fits(Nu.n32(), c) == True{} : Bool}) ->
  K.P2({Bool.pick(U32, U32.is_zero(H.hi(Prod(x, y))), U32.or(H.hi(Prod(x, y)), 2064), 4294967295) == Nh(Nt.Nat.fits(Nat.mul(a, c))) : U32}, {Bool.pick(U32, U32.is_zero(H.hi(Prod(x, y))), U32.or(H.lo(Prod(x, y)), 0), 4294967295) == Nl(Nt.Nat.fits(Nat.mul(a, c)), Nat.mul(a, c)) : U32}):
  +p = Nat.mul(a, c)
  +g = U.fits.mul(Nu.n32(), Nu.n32(), a, c, fa, fc)
  +w = Prod(x, y)
  +ew = {(%Equal.sym(U32, x, U.U(a), ex) : {Prod(_, y) == N.from(Nu.n64(), p) : Word(Nu.n64())}; %Equal.sym(U32, y, U.U(c), ey) : {Prod(U.U(a), _) == N.from(Nu.n64(), p) : Word(Nu.n64())}; U.mul64(a, c, fa, fc) : {w == N.from(Nu.n64(), p) : Word(Nu.n64())}) : {w == N.from(Nu.n64(), p) : Word(Nu.n64())}}
  +z = {(%Equal.sym(Word(Nu.n64()), w, N.from(Nu.n64(), p), ew) : {U32.is_zero(H.hi(_)) == N.fits(Nu.n32(), p) : Bool}; U.hi.zero(p, g) : {U32.is_zero(H.hi(w)) == N.fits(Nu.n32(), p) : Bool}) : {U32.is_zero(H.hi(w)) == N.fits(Nu.n32(), p) : Bool}}
  %Equal.sym(Bool, U32.is_zero(H.hi(w)), N.fits(Nu.n32(), p), z) : K.P2({Bool.pick(U32, _, U32.or(H.hi(w), 2064), 4294967295) == Nh(Nt.Nat.fits(p)) : U32}, {Bool.pick(U32, _, U32.or(H.lo(w), 0), 4294967295) == Nl(Nt.Nat.fits(p), p) : U32})
  %Equal.sym(Bool, Nt.Nat.fits(p), N.fits(Nu.n32(), p), Lm.fits.eq(p)) : K.P2({Bool.pick(U32, N.fits(Nu.n32(), p), U32.or(H.hi(w), 2064), 4294967295) == Nh(_) : U32}, {Bool.pick(U32, N.fits(Nu.n32(), p), U32.or(H.lo(w), 0), 4294967295) == Nl(_, p) : U32})
  prod.if(N.fits(Nu.n32(), p), p, w, ew, {==})

def low.mid(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Put.low(ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, 0, lx, st):
  Op.as(p, Em.Put.low(ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, U32.and(hx, 0), U32.and(lx, 4294967295), 0, lx, H.u32.and.zero(hx), H.u32.and.ones(lx),
    Pc.frag(p, Em.Put.low(ps), ps, [Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.w{U32.and(hx, 0), U32.and(lx, 4294967295)}, st}, h, l, r, {==}, {==}))

def nat_mul(+p: Pc.Pl, +ps: Pc.Is(), +a: Nat, +c: Nat, +fa: {N.fits(Nu.n32(), a) == True{} : Bool}, +fc: {N.fits(Nu.n32(), c) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(c)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, ps, Nh(Nt.Nat.fits(Nat.mul(a, c))), Nl(Nt.Nat.fits(Nat.mul(a, c)), Nat.mul(a, c)), st):
  Op.both(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(c)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, ps, st, Bool.pick(U32, U32.is_zero(H.hi(Prod(U32.from_nat(a), U32.and(U32.from_nat(c), 4294967295)))), U32.or(H.hi(Prod(U32.from_nat(a), U32.and(U32.from_nat(c), 4294967295))), 2064), 4294967295), Bool.pick(U32, U32.is_zero(H.hi(Prod(U32.from_nat(a), U32.and(U32.from_nat(c), 4294967295)))), U32.or(H.lo(Prod(U32.from_nat(a), U32.and(U32.from_nat(c), 4294967295))), 0), 4294967295), Nh(Nt.Nat.fits(Nat.mul(a, c))), Nl(Nt.Nat.fits(Nat.mul(a, c)), Nat.mul(a, c)), prod.of(a, c, U32.from_nat(a), U32.and(U32.from_nat(c), 4294967295), {==}, H.u32.and.ones(U32.from_nat(c)), fa, fc),
    Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_mul{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.mul{}}}}, Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{2064, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}, Fg.Fr.as{C.As.mask{C.Mask.ones{}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.eqz{}}}, Fg.Fr.as{C.As.op{C.Op.select{}}}], Con{Fg.El.w{2064, U32.from_nat(c)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, Con{Fg.El.w{Bool.pick(U32, U32.is_zero(H.hi(Prod(U32.from_nat(a), U32.and(U32.from_nat(c), 4294967295)))), U32.or(H.hi(Prod(U32.from_nat(a), U32.and(U32.from_nat(c), 4294967295))), 2064), 4294967295), Bool.pick(U32, U32.is_zero(H.hi(Prod(U32.from_nat(a), U32.and(U32.from_nat(c), 4294967295)))), U32.or(H.lo(Prod(U32.from_nat(a), U32.and(U32.from_nat(c), 4294967295))), 0), 4294967295)}, st}, H.hi(Prod(U32.from_nat(a), U32.and(U32.from_nat(c), 4294967295))), H.lo(Prod(U32.from_nat(a), U32.and(U32.from_nat(c), 4294967295))), r, {==}, {==}))
