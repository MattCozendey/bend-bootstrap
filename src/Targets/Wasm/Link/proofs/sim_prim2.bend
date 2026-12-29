# Link: the code of arithmetic on 32 bits
# =======================================
#
# A U32 and a Word are their own bits in the low half. Many operations take the low halves as
# numbers of 32 bits, and put the kind of the result over them.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../Model/shared/shared/syntax.bend as Sx
import ../../../../Shared/num/int.bend as In
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/counts.bend as Ct
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/amount.bend as Am
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/frag.bend as Fg
import ./place.bend as Pc
import ./rels.bend as Rl
import ./sim_op.bend as Op
import ./sim_op3.bend as Wo
import ../../../../Shared/proofs/u32.bend as U321

# Low halves
# ----------

def wrap(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Pc.Runs(p, Em.Put.wrap(ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Fg.El.u{lx}, st}):
  Pc.frag(p, Em.Put.wrap(ps), ps, [Fg.Fr.as{C.As.op{C.Op.wrap{}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.u{lx}, st}, h, l, r, {==}, {==})

def u32_add(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, 2192, U32.add(lx, ly), st):
  Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, st, 2192, U32.or(U32.add(lx, ly), 0), 2192, U32.add(lx, ly), {==}, H.u32.or.zero(U32.add(lx, ly)),
    Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.op{C.Op.wrap{}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.add{}}}}, Fg.Fr.as{C.As.op{C.Op.extend{False{}}}}, Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2192, ly}, Con{Fg.El.u{lx}, st}}, h, l, Con{Fg.El.w{2192, U32.or(U32.add(lx, ly), 0)}, st}, h, l, r, {==}, {==}))

def u32_sub(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, 2192, U32.sub(lx, ly), st):
  Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, st, 2192, U32.or(U32.sub(lx, ly), 0), 2192, U32.sub(lx, ly), {==}, H.u32.or.zero(U32.sub(lx, ly)),
    Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.op{C.Op.wrap{}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.op{C.Op.extend{False{}}}}, Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2192, ly}, Con{Fg.El.u{lx}, st}}, h, l, Con{Fg.El.w{2192, U32.or(U32.sub(lx, ly), 0)}, st}, h, l, r, {==}, {==}))

def u32_mul(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, 2192, U32.mul(lx, ly), st):
  Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, st, 2192, U32.or(U32.mul(lx, ly), 0), 2192, U32.mul(lx, ly), {==}, H.u32.or.zero(U32.mul(lx, ly)),
    Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.op{C.Op.wrap{}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.mul{}}}}, Fg.Fr.as{C.As.op{C.Op.extend{False{}}}}, Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2192, ly}, Con{Fg.El.u{lx}, st}}, h, l, Con{Fg.El.w{2192, U32.or(U32.mul(lx, ly), 0)}, st}, h, l, r, {==}, {==}))

def u32_and(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, ly}, Con{Fg.El.w{2192, lx}, st}}, h, l, ps, 2192, U32.and(lx, ly), st):
  Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{2192, ly}, Con{Fg.El.w{2192, lx}, st}}, h, l, Con{Fg.El.w{2192, U32.and(lx, ly)}, st}, h, l, r, {==}, {==})

def u32_or(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, ly}, Con{Fg.El.w{2192, lx}, st}}, h, l, ps, 2192, U32.or(lx, ly), st):
  Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2192, ly}, Con{Fg.El.w{2192, lx}, st}}, h, l, Con{Fg.El.w{2192, U32.or(lx, ly)}, st}, h, l, r, {==}, {==})

def u32_xor(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, ly}, Con{Fg.El.w{2192, lx}, st}}, h, l, ps, 2192, U32.xor(lx, ly), st):
  Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, ly}, Con{Fg.El.w{2192, lx}, st}}, h, l, ps, st, 2192, U32.or(U32.xor(lx, ly), 0), 2192, U32.xor(lx, ly), {==}, H.u32.or.zero(U32.xor(lx, ly)),
    Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.xor{}}}}, Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2192, ly}, Con{Fg.El.w{2192, lx}, st}}, h, l, Con{Fg.El.w{2192, U32.or(U32.xor(lx, ly), 0)}, st}, h, l, r, {==}, {==}))

def not.bits(n: Nat, w: Word(n)) -> {Word.xor(n, w, W.ones(n)) == Word.not(n, w) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{True{}, +t}:
      W.con.eq(p, False{}, Word.xor(p, t, W.ones(p)), Word.not(p, t), not.bits(p, t))
    case 1n++p WCon{False{}, +t}:
      W.con.eq(p, True{}, Word.xor(p, t, W.ones(p)), Word.not(p, t), not.bits(p, t))

def not.xor(x: U32) -> {U32.xor(x, 4294967295) == U32.not(x) : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, y => U32{y}, Word.xor(32n, w, W.ones(32n)), Word.not(32n, w), not.bits(32n, w))

def inc.add(x: U32) -> {U32.add(x, 1) == U32.inc(x) : U32}:
  match x:
    case U32{+w}:
      Equal.trans(U32, U32.add(U32{w}, 1), U32.add(1, U32{w}), U32.inc(U32{w}), U32.add_comm(U32{w}, 1),
        Equal.cong(Word(32n), U32, y => U32{y}, Word.adc(32n, Word.inc(32n, Word.zero(32n)), w, False{}, False{}), Word.inc(32n, w),
          Equal.trans(Word(32n), Word.adc(32n, Word.inc(32n, Word.zero(32n)), w, False{}, False{}), Word.inc(32n, Word.adc(32n, Word.zero(32n), w, False{}, False{})), Word.inc(32n, w), N.inc.add(32n, Word.zero(32n), w),
            Equal.cong(Word(32n), Word(32n), y => Word.inc(32n, y), Word.adc(32n, Word.zero(32n), w, False{}, False{}), w, N.zero.add(32n, w)))))

def u32_not(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, 2192, U32.not(lx), st):
  Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, st, 2192, U32.xor(lx, 4294967295), 2192, U32.not(lx), {==}, not.xor(lx),
    Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.xor{}}}}], Con{Fg.El.w{2192, lx}, st}, h, l, Con{Fg.El.w{2192, U32.xor(lx, 4294967295)}, st}, h, l, r, {==}, {==}))

def u32_inc(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, 2192, U32.inc(lx), st):
  Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, st, 2192, U32.or(U32.add(lx, 1), 0), 2192, U32.inc(lx), {==}, Equal.trans(U32, U32.or(U32.add(lx, 1), 0), U32.add(lx, 1), U32.inc(lx), H.u32.or.zero(U32.add(lx, 1)), inc.add(lx)),
    Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.op{C.Op.wrap{}}}, Fg.Fr.as{C.As.i32{1}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.add{}}}}, Fg.Fr.as{C.As.op{C.Op.extend{False{}}}}, Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2192, lx}, st}, h, l, Con{Fg.El.w{2192, U32.or(U32.add(lx, 1), 0)}, st}, h, l, r, {==}, {==}))

def u32_shl(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, 2192, U32.shl(lx), st):
  Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, st, 2192, U32.or(U32.shl(lx), 0), 2192, U32.shl(lx), {==}, H.u32.or.zero(U32.shl(lx)),
    Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.op{C.Op.wrap{}}}, Fg.Fr.as{C.As.i32{1}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.shl{}}}}, Fg.Fr.as{C.As.op{C.Op.extend{False{}}}}, Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2192, lx}, st}, h, l, Con{Fg.El.w{2192, U32.or(U32.shl(lx), 0)}, st}, h, l, r, {==}, {==}))

def u32_shr(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, 2192, U32.shr(lx), st):
  Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, st, 2192, U32.or(U32.shr(lx), 0), 2192, U32.shr(lx), {==}, H.u32.or.zero(U32.shr(lx)),
    Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.op{C.Op.wrap{}}}, Fg.Fr.as{C.As.i32{1}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.extend{False{}}}}, Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2192, lx}, st}, h, l, Con{Fg.El.w{2192, U32.or(U32.shr(lx), 0)}, st}, h, l, r, {==}, {==}))

# Shifts by a Nat
# ---------------

def lt64(+c: Nat, +f: {N.fits(32n, c) == True{} : Bool}) -> {U32.is_lt(U.U(c), 64) == Nat.is_lt(c, 64n) : Bool}:
  U321.lt.nat(c, 64n, f, {==})

def past64(+c: Nat, h: {Nat.is_lt(c, 64n) == False{} : Bool}) -> {Nat.add(32n, Nat.sub(c, 32n)) == c : Nat}:
  K.le.sub(32n, c, K.le.trans(32n, 64n, c, {==}, K.lt.not(c, 64n, h)))

def shln.if(b: Bool, +c: Nat, +lx: U32, +f: {N.fits(32n, c) == True{} : Bool}, +e: {Nat.is_lt(c, 64n) == b : Bool}) -> {U32.or(Bool.pick(U32, b, Fg.Shl.lo(Fg.Amount(2064, U.U(c)), lx), 0), 0) == U32.shln(lx, c) : U32}:
  match b:
    case True{}:
      %Equal.sym(Nat, Fg.Amount(2064, U.U(c)), c, Fg.amount(2064, c, e, f)) : {U32.or(Fg.Shl.lo(_, lx), 0) == U32.shln(lx, c) : U32}
      Equal.trans(U32, U32.or(Fg.Shl.lo(c, lx), 0), Fg.Shl.lo(c, lx), U32.shln(lx, c), H.u32.or.zero(Fg.Shl.lo(c, lx)), Fg.shl.lo(c, lx))
    case False{}:
      %past64(c, e) : {0 == U32.shln(lx, _) : U32}
      Equal.sym(U32, U32.shln(lx, Nat.add(32n, Nat.sub(c, 32n))), 0, Am.shln.big(lx, Nat.sub(c, 32n)))

def shln.of(+c: Nat, +lx: U32, +f: {N.fits(32n, c) == True{} : Bool}) -> {U32.or(Bool.pick(U32, U32.is_lt(U32.and(U32.from_nat(c), 4294967295), 64), Fg.Shl.lo(Fg.Amount(2064, U32.from_nat(c)), lx), 0), 0) == U32.shln(lx, c) : U32}:
  %Equal.sym(U32, U32.and(U32.from_nat(c), 4294967295), U32.from_nat(c), H.u32.and.ones(U32.from_nat(c))) : {U32.or(Bool.pick(U32, U32.is_lt(_, 64), Fg.Shl.lo(Fg.Amount(2064, U32.from_nat(c)), lx), 0), 0) == U32.shln(lx, c) : U32}
  %Equal.sym(Bool, U32.is_lt(U.U(c), 64), Nat.is_lt(c, 64n), lt64(c, f)) : {U32.or(Bool.pick(U32, _, Fg.Shl.lo(Fg.Amount(2064, U32.from_nat(c)), lx), 0), 0) == U32.shln(lx, c) : U32}
  shln.if(Nat.is_lt(c, 64n), c, lx, f, {==})

def u32_shln(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +c: Nat, +fc: {N.fits(32n, c) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(c)}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, 2192, U32.shln(lx, c), st):
  Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(c)}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, st, 2192, U32.or(Bool.pick(U32, U32.is_lt(U32.and(U32.from_nat(c), 4294967295), 64), Fg.Shl.lo(Fg.Amount(2064, U32.from_nat(c)), lx), 0), 0), 2192, U32.shln(lx, c), {==}, shln.of(c, lx, fc),
    Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shl{}}}}, Fg.Fr.as{C.As.i64{0, 0}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, 64}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.select{}}}, Fg.Fr.as{C.As.op{C.Op.wrap{}}}, Fg.Fr.as{C.As.op{C.Op.extend{False{}}}}, Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2064, U32.from_nat(c)}, Con{Fg.El.w{0, lx}, st}}, h, l, Con{Fg.El.w{2192, U32.or(Bool.pick(U32, U32.is_lt(U32.and(U32.from_nat(c), 4294967295), 64), Fg.Shl.lo(Fg.Amount(2064, U32.from_nat(c)), lx), 0), 0)}, st}, 2064, U32.from_nat(c), r, {==}, {==}))

# by a constant
def u32_shln.by(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +c: Nat, +hc: {Nat.is_lt(c, 32n) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Shift.by(True{}, Em.Opcode.shl32{}, U32.from_nat(c), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, 2192, U32.shln(lx, c), st):
  Op.as(p, Em.Shift.by(True{}, Em.Opcode.shl32{}, U32.from_nat(c), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, st, 2192, U32.or(U32.shln(lx, U32.to_nat(U32.and(U32.from_nat(c), 31))), 0), 2192, U32.shln(lx, c), {==}, (%Equal.sym(Nat, U32.to_nat(U32.and(U32.from_nat(c), 31)), c, Am.amount32(c, hc)) : {U32.or(U32.shln(lx, _), 0) == U32.shln(lx, c) : U32}; H.u32.or.zero(U32.shln(lx, c)) : {U32.or(U32.shln(lx, U32.to_nat(U32.and(U32.from_nat(c), 31))), 0) == U32.shln(lx, c) : U32}),
    Pc.frag(p, Em.Shift.by(True{}, Em.Opcode.shl32{}, U32.from_nat(c), ps), ps, [Fg.Fr.as{C.As.op{C.Op.wrap{}}}, Fg.Fr.as{C.As.i32{U32.from_nat(c)}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.shl{}}}}, Fg.Fr.as{C.As.op{C.Op.extend{False{}}}}, Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2192, lx}, st}, h, l, Con{Fg.El.w{2192, U32.or(U32.shln(lx, U32.to_nat(U32.and(U32.from_nat(c), 31))), 0)}, st}, h, l, r, {==}, {==}))

def u32_shln.past(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +c: Nat, +hc: {Nat.is_lt(c, 32n) == False{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Shift.by(False{}, Em.Opcode.shl32{}, U32.from_nat(c), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, 2192, U32.shln(lx, c), st):
  Op.as(p, Em.Shift.by(False{}, Em.Opcode.shl32{}, U32.from_nat(c), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, st, 2192, U32.or(U32.and(lx, 0), 0), 2192, U32.shln(lx, c), {==}, (%Equal.sym(U32, U32.and(lx, 0), 0, H.u32.and.zero(lx)) : {U32.or(_, 0) == U32.shln(lx, c) : U32}; %K.le.sub(32n, c, K.lt.not(c, 32n, hc)) : {0 == U32.shln(lx, _) : U32}; Equal.sym(U32, U32.shln(lx, Nat.add(32n, Nat.sub(c, 32n))), 0, Am.shln.big(lx, Nat.sub(c, 32n))) : {U32.or(U32.and(lx, 0), 0) == U32.shln(lx, c) : U32}),
    Pc.frag(p, Em.Shift.by(False{}, Em.Opcode.shl32{}, U32.from_nat(c), ps), ps, [Fg.Fr.as{C.As.i64{0, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.op{C.Op.wrap{}}}, Fg.Fr.as{C.As.op{C.Op.extend{False{}}}}, Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2192, lx}, st}, h, l, Con{Fg.El.w{2192, U32.or(U32.and(lx, 0), 0)}, st}, h, l, r, {==}, {==}))

def shrn.if(b: Bool, +c: Nat, +lx: U32, +f: {N.fits(32n, c) == True{} : Bool}, +e: {Nat.is_lt(c, 64n) == b : Bool}) -> {U32.or(Bool.pick(U32, b, Fg.Shr.lo(Fg.Amount(2064, U.U(c)), 0, lx), 0), 0) == U32.shrn(lx, c) : U32}:
  match b:
    case True{}:
      %Equal.sym(Nat, Fg.Amount(2064, U.U(c)), c, Fg.amount(2064, c, e, f)) : {U32.or(Fg.Shr.lo(_, 0, lx), 0) == U32.shrn(lx, c) : U32}
      Equal.trans(U32, U32.or(Fg.Shr.lo(c, 0, lx), 0), Fg.Shr.lo(c, 0, lx), U32.shrn(lx, c), H.u32.or.zero(Fg.Shr.lo(c, 0, lx)), K.p2.snd({Fg.Shr.hi(c, 0, lx) == 0 : U32}, {Fg.Shr.lo(c, 0, lx) == U32.shrn(lx, c) : U32}, Fg.shr.lo(c, lx)))
    case False{}:
      %past64(c, e) : {0 == U32.shrn(lx, _) : U32}
      Equal.sym(U32, U32.shrn(lx, Nat.add(32n, Nat.sub(c, 32n))), 0, Am.shrn.big(lx, Nat.sub(c, 32n)))

def shrn.of(+c: Nat, +lx: U32, +f: {N.fits(32n, c) == True{} : Bool}) -> {U32.or(Bool.pick(U32, U32.is_lt(U32.and(U32.from_nat(c), 4294967295), 64), Fg.Shr.lo(Fg.Amount(2064, U32.from_nat(c)), 0, lx), 0), 0) == U32.shrn(lx, c) : U32}:
  %Equal.sym(U32, U32.and(U32.from_nat(c), 4294967295), U32.from_nat(c), H.u32.and.ones(U32.from_nat(c))) : {U32.or(Bool.pick(U32, U32.is_lt(_, 64), Fg.Shr.lo(Fg.Amount(2064, U32.from_nat(c)), 0, lx), 0), 0) == U32.shrn(lx, c) : U32}
  %Equal.sym(Bool, U32.is_lt(U.U(c), 64), Nat.is_lt(c, 64n), lt64(c, f)) : {U32.or(Bool.pick(U32, _, Fg.Shr.lo(Fg.Amount(2064, U32.from_nat(c)), 0, lx), 0), 0) == U32.shrn(lx, c) : U32}
  shrn.if(Nat.is_lt(c, 64n), c, lx, f, {==})

def u32_shrn(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +c: Nat, +fc: {N.fits(32n, c) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(c)}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, 2192, U32.shrn(lx, c), st):
  Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(c)}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, st, 2192, U32.or(Bool.pick(U32, U32.is_lt(U32.and(U32.from_nat(c), 4294967295), 64), Fg.Shr.lo(Fg.Amount(2064, U32.from_nat(c)), 0, lx), 0), 0), 2192, U32.shrn(lx, c), {==}, shrn.of(c, lx, fc),
    Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 0}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, 64}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.select{}}}, Fg.Fr.as{C.As.op{C.Op.wrap{}}}, Fg.Fr.as{C.As.op{C.Op.extend{False{}}}}, Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2064, U32.from_nat(c)}, Con{Fg.El.w{0, lx}, st}}, h, l, Con{Fg.El.w{2192, U32.or(Bool.pick(U32, U32.is_lt(U32.and(U32.from_nat(c), 4294967295), 64), Fg.Shr.lo(Fg.Amount(2064, U32.from_nat(c)), 0, lx), 0), 0)}, st}, 2064, U32.from_nat(c), r, {==}, {==}))

# by a constant
def u32_shrn.by(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +c: Nat, +hc: {Nat.is_lt(c, 32n) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Shift.by(True{}, Em.Opcode.shr32{}, U32.from_nat(c), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, 2192, U32.shrn(lx, c), st):
  Op.as(p, Em.Shift.by(True{}, Em.Opcode.shr32{}, U32.from_nat(c), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, st, 2192, U32.or(U32.shrn(lx, U32.to_nat(U32.and(U32.from_nat(c), 31))), 0), 2192, U32.shrn(lx, c), {==}, (%Equal.sym(Nat, U32.to_nat(U32.and(U32.from_nat(c), 31)), c, Am.amount32(c, hc)) : {U32.or(U32.shrn(lx, _), 0) == U32.shrn(lx, c) : U32}; H.u32.or.zero(U32.shrn(lx, c)) : {U32.or(U32.shrn(lx, U32.to_nat(U32.and(U32.from_nat(c), 31))), 0) == U32.shrn(lx, c) : U32}),
    Pc.frag(p, Em.Shift.by(True{}, Em.Opcode.shr32{}, U32.from_nat(c), ps), ps, [Fg.Fr.as{C.As.op{C.Op.wrap{}}}, Fg.Fr.as{C.As.i32{U32.from_nat(c)}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.extend{False{}}}}, Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2192, lx}, st}, h, l, Con{Fg.El.w{2192, U32.or(U32.shrn(lx, U32.to_nat(U32.and(U32.from_nat(c), 31))), 0)}, st}, h, l, r, {==}, {==}))

def u32_shrn.past(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +c: Nat, +hc: {Nat.is_lt(c, 32n) == False{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Shift.by(False{}, Em.Opcode.shr32{}, U32.from_nat(c), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, 2192, U32.shrn(lx, c), st):
  Op.as(p, Em.Shift.by(False{}, Em.Opcode.shr32{}, U32.from_nat(c), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, st, 2192, U32.or(U32.and(lx, 0), 0), 2192, U32.shrn(lx, c), {==}, (%Equal.sym(U32, U32.and(lx, 0), 0, H.u32.and.zero(lx)) : {U32.or(_, 0) == U32.shrn(lx, c) : U32}; %K.le.sub(32n, c, K.lt.not(c, 32n, hc)) : {0 == U32.shrn(lx, _) : U32}; Equal.sym(U32, U32.shrn(lx, Nat.add(32n, Nat.sub(c, 32n))), 0, Am.shrn.big(lx, Nat.sub(c, 32n))) : {U32.or(U32.and(lx, 0), 0) == U32.shrn(lx, c) : U32}),
    Pc.frag(p, Em.Shift.by(False{}, Em.Opcode.shr32{}, U32.from_nat(c), ps), ps, [Fg.Fr.as{C.As.i64{0, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.op{C.Op.wrap{}}}, Fg.Fr.as{C.As.op{C.Op.extend{False{}}}}, Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2192, lx}, st}, h, l, Con{Fg.El.w{2192, U32.or(U32.and(lx, 0), 0)}, st}, h, l, r, {==}, {==}))

# Other kinds
# -----------

def down(+h: U32, +k: U32, +g: U32, +l: U32, e: {H.minus(h, k, True{}) == g : U32}) -> {H.minus(h, k, U32.is_ge(l, 0)) == g : U32}:
  %Equal.sym(Bool, U32.is_ge(l, 0), True{}, H.ge.zero(l)) : {H.minus(h, k, _) == g : U32}
  e

def up(+h: U32, +k: U32, +g: U32, +l: U32, e: {H.plus(h, k, False{}) == g : U32}) -> {H.plus(h, k, H.carry(l, 0)) == g : U32}:
  %Equal.sym(Bool, H.carry(l, 0), False{}, H.carry.zero(l)) : {H.plus(h, k, _) == g : U32}
  e

def u32_to_nat(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, 2064, lx, st):
  Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, st, H.minus(2192, 128, U32.is_ge(lx, 0)), U32.sub(lx, 0), 2064, lx, down(2192, 128, 2064, lx, {==}), H.u32.sub.zero(lx),
    Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{128, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}], Con{Fg.El.w{2192, lx}, st}, h, l, Con{Fg.El.w{H.minus(2192, 128, U32.is_ge(lx, 0)), U32.sub(lx, 0)}, st}, h, l, r, {==}, {==}))

def u32_count.ones(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{Nt.Count.ones{}}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, 2064, U32.from_nat(Nt.Count.get(Nt.Count.ones{}, lx)), st):
  Op.both(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{Nt.Count.ones{}}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, st, U32.or(H.hi(In.Int.popcnt(64n, H.W64(0, U32.xor(lx, 0)))), 2064), U32.or(H.lo(In.Int.popcnt(64n, H.W64(0, U32.xor(lx, 0)))), 0), 2064, U32.from_nat(Nt.Count.get(Nt.Count.ones{}, lx)), Ct.ones(lx),
    Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{Nt.Count.ones{}}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.xor{}}}}, Fg.Fr.as{C.As.op{C.Op.un{Sx.Wasm.Unop.popcnt{}}}}, Fg.Fr.as{C.As.i64{2064, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2192, lx}, st}, h, l, Con{Fg.El.w{U32.or(H.hi(In.Int.popcnt(64n, H.W64(0, U32.xor(lx, 0)))), 2064), U32.or(H.lo(In.Int.popcnt(64n, H.W64(0, U32.xor(lx, 0)))), 0)}, st}, h, l, r, {==}, {==}))

def u32_count.zeros(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{Nt.Count.zeros{}}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, 2064, U32.from_nat(Nt.Count.get(Nt.Count.zeros{}, lx)), st):
  Op.both(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{Nt.Count.zeros{}}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, st, U32.or(H.hi(In.Int.ctz(64n, H.W64(1, U32.xor(lx, 0)))), 2064), U32.or(H.lo(In.Int.ctz(64n, H.W64(1, U32.xor(lx, 0)))), 0), 2064, U32.from_nat(Nt.Count.get(Nt.Count.zeros{}, lx)), Ct.zeros(lx),
    Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{Nt.Count.zeros{}}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{2193, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.xor{}}}}, Fg.Fr.as{C.As.op{C.Op.un{Sx.Wasm.Unop.ctz{}}}}, Fg.Fr.as{C.As.i64{2064, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2192, lx}, st}, h, l, Con{Fg.El.w{U32.or(H.hi(In.Int.ctz(64n, H.W64(1, U32.xor(lx, 0)))), 2064), U32.or(H.lo(In.Int.ctz(64n, H.W64(1, U32.xor(lx, 0)))), 0)}, st}, h, l, r, {==}, {==}))

def u32_count.log(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{Nt.Count.log{}}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, 2064, U32.from_nat(Nt.Count.get(Nt.Count.log{}, lx)), st):
  Op.both(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{Nt.Count.log{}}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, st, U32.xor(H.hi(In.Int.clz(64n, H.W64(0, U32.or(U32.xor(lx, 0), 1)))), 2064), U32.xor(H.lo(In.Int.clz(64n, H.W64(0, U32.or(U32.xor(lx, 0), 1)))), 63), 2064, U32.from_nat(Nt.Count.get(Nt.Count.log{}, lx)), Ct.log(lx),
    Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{Nt.Count.log{}}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.xor{}}}}, Fg.Fr.as{C.As.i64{0, 1}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}, Fg.Fr.as{C.As.op{C.Op.un{Sx.Wasm.Unop.clz{}}}}, Fg.Fr.as{C.As.i64{2064, 63}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.xor{}}}}], Con{Fg.El.w{2192, lx}, st}, h, l, Con{Fg.El.w{U32.xor(H.hi(In.Int.clz(64n, H.W64(0, U32.or(U32.xor(lx, 0), 1)))), 2064), U32.xor(H.lo(In.Int.clz(64n, H.W64(0, U32.or(U32.xor(lx, 0), 1)))), 63)}, st}, h, l, r, {==}, {==}))

def u32_count(c: Nt.Count, +p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, 2064, U32.from_nat(Nt.Count.get(c, lx)), st):
  match c:
    case Nt.Count.ones{}:
      u32_count.ones(p, ps, lx, st, h, l, r)
    case Nt.Count.zeros{}:
      u32_count.zeros(p, ps, lx, st, h, l, r)
    case Nt.Count.log{}:
      u32_count.log(p, ps, lx, st, h, l, r)

def u32_from_nat(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, lx}, st}, h, l, ps, 2192, lx, st):
  Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, lx}, st}, h, l, ps, st, H.plus(2064, 128, H.carry(lx, 0)), U32.add(lx, 0), 2192, lx, up(2064, 128, 2192, lx, {==}), H.u32.add.zero(lx),
    Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{128, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}], Con{Fg.El.w{2064, lx}, st}, h, l, Con{Fg.El.w{H.plus(2064, 128, H.carry(lx, 0)), U32.add(lx, 0)}, st}, h, l, r, {==}, {==}))

def u32_word(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, 6416, lx, st):
  Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, st, H.plus(2192, 4224, H.carry(lx, 0)), U32.add(lx, 0), 6416, lx, up(2192, 4224, 6416, lx, {==}), H.u32.add.zero(lx),
    Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{4224, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}], Con{Fg.El.w{2192, lx}, st}, h, l, Con{Fg.El.w{H.plus(2192, 4224, H.carry(lx, 0)), U32.add(lx, 0)}, st}, h, l, r, {==}, {==}))

def nat.down(c: Nat, h: {Nat.is_le(c, 32n) == True{} : Bool}) -> {H.minus(Rl.Hw(c), Em.Hi(U32.add(2, U32.from_nat(c)), 0), True{}) == 2064 : U32}:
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
    case 32n:
      {==}
    case 33n++j:
      K.ff({H.minus(Rl.Hw(33n+j), Em.Hi(U32.add(2, U32.from_nat(33n+j)), 0), True{}) == 2064 : U32}, h)

def word_nat(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +c: Nat, +g: {Nat.is_le(c, 32n) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{Rl.Hw(c), lx}, st}, h, l, ps, 2064, lx, st):
  Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{Rl.Hw(c), lx}, st}, h, l, ps, st, H.minus(Rl.Hw(c), Em.Hi(U32.add(2, U32.from_nat(c)), 0), U32.is_ge(lx, 0)), U32.sub(lx, 0), 2064, lx, down(Rl.Hw(c), Em.Hi(U32.add(2, U32.from_nat(c)), 0), 2064, lx, nat.down(c, g)), H.u32.sub.zero(lx),
    Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{c}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{Em.Hi(U32.add(2, U32.from_nat(c)), 0), 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}], Con{Fg.El.w{Rl.Hw(c), lx}, st}, h, l, Con{Fg.El.w{H.minus(Rl.Hw(c), Em.Hi(U32.add(2, U32.from_nat(c)), 0), U32.is_ge(lx, 0)), U32.sub(lx, 0)}, st}, h, l, r, {==}, {==}))

def u32.down(c: Nat, h: {Nat.is_le(c, 32n) == True{} : Bool}) -> {H.minus(Rl.Hw(c), Em.Hi(U32.add(1, U32.from_nat(c)), 0), True{}) == 2192 : U32}:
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
    case 32n:
      {==}
    case 33n++j:
      K.ff({H.minus(Rl.Hw(33n+j), Em.Hi(U32.add(1, U32.from_nat(33n+j)), 0), True{}) == 2192 : U32}, h)

def word_u32(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +c: Nat, +g: {Nat.is_le(c, 32n) == True{} : Bool}, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{Rl.Hw(c), lx}, st}, h, l, ps, 2192, lx, st):
  Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{Rl.Hw(c), lx}, st}, h, l, ps, st, H.minus(Rl.Hw(c), Em.Hi(U32.add(1, U32.from_nat(c)), 0), U32.is_ge(lx, 0)), U32.sub(lx, 0), 2192, lx, down(Rl.Hw(c), Em.Hi(U32.add(1, U32.from_nat(c)), 0), 2192, lx, u32.down(c, g)), H.u32.sub.zero(lx),
    Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{c}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{Em.Hi(U32.add(1, U32.from_nat(c)), 0), 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}], Con{Fg.El.w{Rl.Hw(c), lx}, st}, h, l, Con{Fg.El.w{H.minus(Rl.Hw(c), Em.Hi(U32.add(1, U32.from_nat(c)), 0), U32.is_ge(lx, 0)), U32.sub(lx, 0)}, st}, h, l, r, {==}, {==}))

# the low 8 bits

def mask.con(b: Bool, +q: Nat, +x: Word(q), +y: Word(q), h: {x == y : Word(q)}) -> {WCon{Bool.and(b, True{}), x} == WCon{b, y} : Word(1n+q)}:
  match b:
    case True{}:
      W.con.eq(q, True{}, x, y, h)
    case False{}:
      W.con.eq(q, False{}, x, y, h)

# the bits of w that a word of c bits has
def mask.and(n: Nat, c: Nat, w: Word(n)) -> {Word.and(n, w, Sd.Word.resize(c, n, W.ones(c))) == Sd.Word.resize(c, n, Sd.Word.resize(n, c, w)) : Word(n)}:
  match n c w:
    case 0n 0n WNil{}:
      {==}
    case 0n 1n+_ WNil{}:
      {==}
    case 1n++q 0n +w0:
      W.and.zero(1n+q, w0)
    case 1n++q 1n++p WCon{+b, +t}:
      mask.con(b, q, Word.and(q, t, Sd.Word.resize(p, q, W.ones(p))), Sd.Word.resize(p, q, Sd.Word.resize(q, p, t)), mask.and(q, p, t))

def mask.low(+c: Nat, +w: Word(32n)) -> {U32.or(U32.and(U32{w}, Em.Kind.mask(c)), 0) == Wo.Low(c, Sd.Word.resize(32n, c, w)) : U32}:
  Equal.trans(U32, U32.or(U32.and(U32{w}, Em.Kind.mask(c)), 0), U32.and(U32{w}, Em.Kind.mask(c)), Wo.Low(c, Sd.Word.resize(32n, c, w)), H.u32.or.zero(U32.and(U32{w}, Em.Kind.mask(c))),
    Equal.cong(Word(32n), U32, x => U32{x}, Word.and(32n, w, Sd.Word.resize(c, 32n, W.ones(c))), Sd.Word.resize(c, 32n, Sd.Word.resize(32n, c, w)), mask.and(32n, c, w)))

def u32_fit(+p: Pc.Pl, +ps: Pc.Is(), +w: Word(32n), +c: Nat, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, U32{w}}, st}, h, l, ps, Rl.Hw(c), Wo.Low(c, Sd.Word.resize(32n, c, w)), st):
  Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, U32{w}}, st}, h, l, ps, st, U32.or(0, Rl.Hw(c)), U32.or(U32.and(U32{w}, Em.Kind.mask(c)), 0), Rl.Hw(c), Wo.Low(c, Sd.Word.resize(32n, c, w)), H.u32.zero.or(Rl.Hw(c)), mask.low(c, w),
    Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{c}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, Em.Kind.mask(c)}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{Rl.Hw(c), 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2192, U32{w}}, st}, h, l, Con{Fg.El.w{U32.or(0, Rl.Hw(c)), U32.or(U32.and(U32{w}, Em.Kind.mask(c)), 0)}, st}, h, l, r, {==}, {==}))

# all bits but the first
def tail.pad(c: Nat, m: Nat, w: Word(c), h: {Nat.is_le(c, m) == True{} : Bool}) -> {Word.shr.pad(m, Sd.Word.resize(c, m, w)) == Sd.Word.resize(c, 1n+m, w) : Word(1n+m)}:
  match c m w:
    case 0n 0n WNil{}:
      {==}
    case 0n 1n++q WNil{}:
      W.con.eq(1n+q, False{}, Word.shr.pad(q, Word.zero(q)), Word.zero(1n+q), Q.pad1.zero(q))
    case 1n++p 0n +w0:
      K.ff({Word.shr.pad(0n, Sd.Word.resize(1n+p, 0n, w0)) == Sd.Word.resize(1n+p, 1n, w0) : Word(1n)}, h)
    case 1n++p 1n++q WCon{+b, +t}:
      W.con.eq(1n+q, b, Word.shr.pad(q, Sd.Word.resize(p, q, t)), Sd.Word.resize(p, 1n+q, t), tail.pad(p, q, t, h))

def tail.low(+b: Bool, +c: Nat, +w: Word(c), h: {Nat.is_lt(c, 32n) == True{} : Bool}) -> {U32.shr(Wo.Low(1n+c, WCon{b, w})) == Wo.Low(c, w) : U32}:
  Equal.cong(Word(32n), U32, x => U32{x}, Word.shr.pad(31n, Sd.Word.resize(c, 31n, w)), Sd.Word.resize(c, 32n, w), tail.pad(c, 31n, w, K.lt.le(c, 32n, h)))

def tail.of(+hx: U32, +lx: U32, +k: U32) -> K.P2({U32.or(Fg.Shr.hi(1n, U32.and(hx, 0), U32.and(lx, 4294967295)), k) == k : U32}, {U32.or(Fg.Shr.lo(1n, U32.and(hx, 0), U32.and(lx, 4294967295)), 0) == U32.shr(lx) : U32}):
  %Equal.sym(U32, U32.and(hx, 0), 0, H.u32.and.zero(hx)) : K.P2({U32.or(Fg.Shr.hi(1n, _, U32.and(lx, 4294967295)), k) == k : U32}, {U32.or(Fg.Shr.lo(1n, _, U32.and(lx, 4294967295)), 0) == U32.shr(lx) : U32})
  %Equal.sym(U32, U32.and(lx, 4294967295), lx, H.u32.and.ones(lx)) : K.P2({U32.or(Fg.Shr.hi(1n, 0, _), k) == k : U32}, {U32.or(Fg.Shr.lo(1n, 0, _), 0) == U32.shr(lx) : U32})
  +e = {Fg.shr.lo(1n, lx) : K.P2({Fg.Shr.hi(1n, 0, lx) == 0 : U32}, {Fg.Shr.lo(1n, 0, lx) == U32.shrn(lx, 1n) : U32})}
  %Equal.sym(U32, Fg.Shr.hi(1n, 0, lx), 0, K.p2.fst({Fg.Shr.hi(1n, 0, lx) == 0 : U32}, {Fg.Shr.lo(1n, 0, lx) == U32.shrn(lx, 1n) : U32}, e)) : K.P2({U32.or(_, k) == k : U32}, {U32.or(Fg.Shr.lo(1n, 0, lx), 0) == U32.shr(lx) : U32})
  %Equal.sym(U32, Fg.Shr.lo(1n, 0, lx), U32.shr(lx), K.p2.snd({Fg.Shr.hi(1n, 0, lx) == 0 : U32}, {Fg.Shr.lo(1n, 0, lx) == U32.shrn(lx, 1n) : U32}, e)) : K.P2({U32.or(0, k) == k : U32}, {U32.or(_, 0) == U32.shr(lx) : U32})
  (H.u32.zero.or(k), H.u32.or.zero(U32.shr(lx)))

def word_tail(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +c: Nat, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Rl.Hw(c), U32.shr(lx), st):
  Op.both(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, U32.or(Fg.Shr.hi(1n, U32.and(hx, 0), U32.and(lx, 4294967295)), Rl.Hw(c)), U32.or(Fg.Shr.lo(1n, U32.and(hx, 0), U32.and(lx, 4294967295)), 0), Rl.Hw(c), U32.shr(lx), tail.of(hx, lx, Rl.Hw(c)),
    Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{c}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, 1}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{Rl.Hw(c), 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.w{U32.or(Fg.Shr.hi(1n, U32.and(hx, 0), U32.and(lx, 4294967295)), Rl.Hw(c)), U32.or(Fg.Shr.lo(1n, U32.and(hx, 0), U32.and(lx, 4294967295)), 0)}, st}, h, l, r, {==}, {==}))
