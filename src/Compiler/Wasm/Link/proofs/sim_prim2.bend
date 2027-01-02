# Link: the code of arithmetic on 32 bits
# =======================================
#
# A U32 and a Word are their own bits in the low half. Many operations take the low halves as
# numbers of 32 bits, and put the kind of the result over them.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Shared/num/int.bend as In
import ../../../Native/impl.bend as Nt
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
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/logic.bend as Lo
import ../../../../Shared/proofs/bits.bend as Bit

# Low halves
# ----------

def wrap(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Pc.Runs(p, Em.Put.wrap(ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Fg.El.u{lx}, st}):
  Pc.frag(p, Em.Put.wrap(ps), ps, [Fg.as.wrap()], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.u{lx}, st}, h, l, r, {==}, {==})

# Shifts by a Nat
# ---------------

def lt64(+c: Nat, +f: K.Yes(N.fits(32n, c))) -> {U32.is_lt(U.U(c), 64) == Nat.is_lt(c, 64n) : Bool}:
  U321.lt.nat(c, 64n, f, {==})

def past64(+c: Nat, h: K.No(Nat.is_lt(c, 64n))) -> {Nat.add(32n, Nat.sub(c, 32n)) == c : Nat}:
  K.le.sub(32n, c, K.le.trans(32n, 64n, c, {==}, K.lt.not(c, 64n, h)))

# Other kinds
# -----------

def down(+h: U32, +k: U32, +g: U32, +l: U32, e: {H.minus(h, k, True{}) == g : U32}) -> {H.minus(h, k, U32.is_ge(l, 0)) == g : U32}:
  %Equal.sym(Bool, U32.is_ge(l, 0), True{}, H.ge.zero(l)) : {H.minus(h, k, _) == g : U32}
  e

def up(+h: U32, +k: U32, +g: U32, +l: U32, e: {H.plus(h, k, False{}) == g : U32}) -> {H.plus(h, k, H.carry(l, 0)) == g : U32}:
  %Equal.sym(Bool, H.carry(l, 0), False{}, H.carry.zero(l)) : {H.plus(h, k, _) == g : U32}
  e

def u32_count(c: Nt.Count, +p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, 2064, U32.from_nat(Nt.Count.get(c, lx)), st):
  match c:
    case Nt.Count.ones{}:
      -t4 = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{Nt.Count.ones{}}}, Pc.Pl.t(p), ps)
      -t3 = In.Int.popcnt(64n, H.W64(0, lx))
      +t1 = In.Int.popcnt(64n, H.W64(0, U32.xor(lx, 0)))
      Op.both(p, t4, Con{Fg.El.w{2192, lx}, st}, h, l, ps, st, U32.or(H.hi(t1), 2064), U32.or(H.lo(t1), 0), 2064, U32.from_nat(Nt.Count.get(Nt.Count.ones{}, lx)), (+n = U32.from_nat(U32.popcount(lx)); %Equal.sym(U32, U32.xor(lx, 0), lx, Lo.u32.xor.zero(lx)) : Ct.Nat.of(In.Int.popcnt(64n, H.W64(0, _)), n); %Equal.sym(Word(64n), t3, H.W64(0, n), (+w = H.bits(lx); +n = Bit.Ones(32n, w); %Equal.sym(Nat, U32.popcount(lx), n, Bit.popcount.is_ones(lx)) : {t3 == H.W64(0, U32.from_nat(_)) : Word(64n)}; %Bit.out64(n, Bit.ones.le(32n, w)) : {t3 == _ : Word(64n)}; %K.add.zero(n) : {t3 == N.from(64n, _) : Word(64n)}; %Bit.ones.cat(32n, 32n, w, Word.zero(32n)) : {t3 == N.from(64n, _) : Word(64n)}; Bit.popcnt.is(64n, H.W64(0, lx)))) : Ct.Nat.of(_, n); Ct.nat.of(n)), Pc.frag(p, t4, ps, [Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.xor{}}}}, Fg.Fr.as{C.As.op{C.Op.un{Sx.Wasm.Unop.popcnt{}}}}, Fg.Fr.as{C.As.i64{2064, 0}}, Fg.as.bin()], Con{Fg.El.w{2192, lx}, st}, h, l, Con{Fg.El.w{U32.or(H.hi(t1), 2064), U32.or(H.lo(t1), 0)}, st}, h, l, r, {==}, {==}))
    case Nt.Count.zeros{}:
      -t7 = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{Nt.Count.zeros{}}}, Pc.Pl.t(p), ps)
      -t6 = In.Int.ctz(64n, H.W64(1, lx))
      +t5 = In.Int.ctz(64n, H.W64(1, U32.xor(lx, 0)))
      Op.both(p, t7, Con{Fg.El.w{2192, lx}, st}, h, l, ps, st, U32.or(H.hi(t5), 2064), U32.or(H.lo(t5), 0), 2064, U32.from_nat(Nt.Count.get(Nt.Count.zeros{}, lx)), (+n = U32.from_nat(U32.ctz(lx)); %Equal.sym(U32, U32.xor(lx, 0), lx, Lo.u32.xor.zero(lx)) : Ct.Nat.of(In.Int.ctz(64n, H.W64(1, _)), n); %Equal.sym(Word(64n), t6, H.W64(0, n), (+w = H.bits(lx); %Equal.sym(Nat, U32.ctz(lx), Bit.Tz(32n, w), Bit.ctz.is_tz(lx)) : {t6 == H.W64(0, U32.from_nat(_)) : Word(64n)}; %Bit.out64(Bit.Tz(32n, w), Bit.tz.le(32n, w)) : {t6 == _ : Word(64n)}; %Bit.tz.cat(32n, 31n, w) : {t6 == N.from(64n, _) : Word(64n)}; Bit.ctz.is(64n, H.W64(1, lx)))) : Ct.Nat.of(_, n); Ct.nat.of(n)), Pc.frag(p, t7, ps, [Fg.Fr.as{C.As.i64{2193, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.xor{}}}}, Fg.Fr.as{C.As.op{C.Op.un{Sx.Wasm.Unop.ctz{}}}}, Fg.Fr.as{C.As.i64{2064, 0}}, Fg.as.bin()], Con{Fg.El.w{2192, lx}, st}, h, l, Con{Fg.El.w{U32.or(H.hi(t5), 2064), U32.or(H.lo(t5), 0)}, st}, h, l, r, {==}, {==}))
    case Nt.Count.log{}:
      -t9 = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{Nt.Count.log{}}}, Pc.Pl.t(p), ps)
      +t8 = In.Int.clz(64n, H.W64(0, U32.or(U32.xor(lx, 0), 1)))
      Op.both(p, t9, Con{Fg.El.w{2192, lx}, st}, h, l, ps, st, U32.xor(H.hi(t8), 2064), U32.xor(H.lo(t8), 63), 2064, U32.from_nat(Nt.Count.get(Nt.Count.log{}, lx)), (+n = U32.from_nat(U32.log2(lx)); +m = U32.xor(63, n); %Equal.sym(U32, U32.xor(lx, 0), lx, Lo.u32.xor.zero(lx)) : Ct.Log.of(In.Int.clz(64n, H.W64(0, U32.or(_, 1))), n); %Equal.sym(Word(64n), In.Int.clz(64n, H.W64(0, U32.or(lx, 1))), H.W64(0, m), (+x = H.W64(0, U32.or(lx, 1)); +k = K.pred(Bit.Le32(lx)); +t = Bit.Tz(64n, In.Int.rev(64n, x)); %Equal.sym(Nat, U32.log2(lx), k, Bit.log2.is(lx)) : {In.Int.clz(64n, x) == H.W64(0, U32.xor(63, U32.from_nat(_))) : Word(64n)}; %{(+x2 = U32.xor(63, U32.from_nat(k)); +s = Nat.sub(63n, k); %Equal.sym(Nat, t, s, (%K.sub.add(1n+k, t) : {_ == s : Nat}; (%K.add.comm(t, 1n+k) : {Nat.sub(_, 1n+k) == s : Nat}; %Equal.sym(Nat, Nat.add(t, 1n+k), 64n, (%{\{U32: \{WCon: +b => +t2 => (%Equal.sym(Word(31n), Word.or(31n, t2, Word.zero(31n)), t2, W.or.zero(31n, t2)) : {Bit.Len.if(Bit.Len(31n, _), Bool.or(b, True{})) == 1n+K.pred(Bit.Len.if(Bit.Len(31n, t2), b)) : Nat}; {\{Zero: \{False: {==}; \{True: {==}; \{}}}; \{Succ: _ => \{False: {==}; \{True: {==}; \{}}}; \{}}} : @k2: Nat -> @b2: Bool -> {Bit.Len.if(k2, Bool.or(b2, True{})) == 1n+K.pred(Bit.Len.if(k2, b2)) : Nat}}(Bit.Len(31n, t2), b)); \{}}; \{}} : @u2: U32 -> {Bit.Le32(U32.or(u2, 1)) == 1n+K.pred(Bit.Le32(u2)) : Nat}}(lx) : {Nat.add(t, _) == 64n : Nat}; %Bit.len.cat(32n, 32n, H.bits(U32.or(lx, 1))) : {Nat.add(t, _) == 64n : Nat}; Bit.rev.sum(64n, x))) : {Nat.sub(_, 1n+k) == s : Nat}; {==}))) : {N.from(64n, _) == H.W64(0, x2) : Word(64n)}; %U321.back(x2) : {N.from(64n, s) == H.W64(0, _) : Word(64n)}; %K.eq.nat(s, U32.to_nat(x2), K.each(~q => Nat.is_eq(Nat.sub(63n, q), U32.to_nat(U32.xor(63, U32.from_nat(q)))), 31n, k, {==}, (%Bit.log2.is(lx) : K.Yes(Nat.is_le(_, 31n)); Bit.log2.le(lx)))) : {N.from(64n, s) == H.W64(0, U32.from_nat(_)) : Word(64n)}; Equal.sym(Word(64n), H.W64(0, U32.from_nat(s)), N.from(64n, s), Q.wide(s, K.each(~q => N.fits(32n, Nat.sub(63n, q)), 31n, k, {==}, (%Bit.log2.is(lx) : K.Yes(Nat.is_le(_, 31n)); Bit.log2.le(lx)))))) : {N.from(64n, t) == H.W64(0, U32.xor(63, U32.from_nat(k))) : Word(64n)}} : {In.Int.clz(64n, x) == _ : Word(64n)}; Bit.ctz.is(64n, In.Int.rev(64n, x)))) : Ct.Log.of(_, n); (Equal.cong(U32, U32, h => U32.xor(h, 2064), H.hi(H.W64(0, m)), 0, H.hi.of(0, m)), (%Lo.u32.xor.back(63, n) : {U32.xor(H.lo(H.W64(0, m)), 63) == _ : U32}; Equal.cong(U32, U32, l => U32.xor(l, 63), H.lo(H.W64(0, m)), m, H.lo.of(0, m))))), Pc.frag(p, t9, ps, [Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.xor{}}}}, Fg.Fr.as{C.As.i64{0, 1}}, Fg.as.bin(), Fg.Fr.as{C.As.op{C.Op.un{Sx.Wasm.Unop.clz{}}}}, Fg.Fr.as{C.As.i64{2064, 63}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.xor{}}}}], Con{Fg.El.w{2192, lx}, st}, h, l, Con{Fg.El.w{U32.xor(H.hi(t8), 2064), U32.xor(H.lo(t8), 63)}, st}, h, l, r, {==}, {==}))

def u32_word(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, lx}, st}, h, l, ps, 6416, lx, st):
  -t1 = Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps)
  Op.as(p, t1, Con{Fg.El.w{2192, lx}, st}, h, l, ps, st, H.plus(2192, 4224, H.carry(lx, 0)), U32.add(lx, 0), 6416, lx, up(2192, 4224, 6416, lx, {==}), H.u32.add.zero(lx),
    Pc.frag(p, t1, ps, [Fg.Fr.as{C.As.i64{4224, 0}}, Fg.as.add()], Con{Fg.El.w{2192, lx}, st}, h, l, Con{Fg.El.w{H.plus(2192, 4224, H.carry(lx, 0)), U32.add(lx, 0)}, st}, h, l, r, {==}, {==}))

def nat.down(c: Nat, h: K.Yes(Nat.is_le(c, 32n))) -> {H.minus(Rl.Hw(c), Em.Hi(U32.add(2, U32.from_nat(c)), 0), True{}) == 2064 : U32}:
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

def u32.down(c: Nat, h: K.Yes(Nat.is_le(c, 32n))) -> {H.minus(Rl.Hw(c), Em.Hi(U32.add(1, U32.from_nat(c)), 0), True{}) == 2192 : U32}:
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
      match b:
        case True{}:
          W.con.eq(q, b, Word.and(q, t, Sd.Word.resize(p, q, W.ones(p))), Sd.Word.resize(p, q, Sd.Word.resize(q, p, t)), mask.and(q, p, t))
        case False{}:
          W.con.eq(q, b, Word.and(q, t, Sd.Word.resize(p, q, W.ones(p))), Sd.Word.resize(p, q, Sd.Word.resize(q, p, t)), mask.and(q, p, t))

# all bits but the first
def tail.pad(c: Nat, m: Nat, w: Word(c), h: K.Yes(Nat.is_le(c, m))) -> {Word.shr.pad(m, Sd.Word.resize(c, m, w)) == Sd.Word.resize(c, 1n+m, w) : Word(1n+m)}:
  match c m w:
    case 0n 0n WNil{}:
      {==}
    case 0n 1n++q WNil{}:
      W.con.eq(1n+q, False{}, Word.shr.pad(q, Word.zero(q)), Word.zero(1n+q), Q.pad1.zero(q))
    case 1n++p 0n +w0:
      K.ff({Word.shr.pad(0n, Sd.Word.resize(1n+p, 0n, w0)) == Sd.Word.resize(1n+p, 1n, w0) : Word(1n)}, h)
    case 1n++p 1n++q WCon{+b, +t}:
      W.con.eq(1n+q, b, Word.shr.pad(q, Sd.Word.resize(p, q, t)), Sd.Word.resize(p, 1n+q, t), tail.pad(p, q, t, h))

def tail.low(+b: Bool, +c: Nat, +w: Word(c), h: K.Yes(Nat.is_lt(c, 32n))) -> {U32.shr(Wo.Low(1n+c, WCon{b, w})) == Wo.Low(c, w) : U32}:
  %tail.pad(c, 31n, w, K.lt.le(c, 32n, h)) : {U32{Word.shr.pad(31n, Sd.Word.resize(c, 31n, w))} == U32{_} : U32}
  {==}

def word_tail(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +c: Nat, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Rl.Hw(c), U32.shr(lx), st):
  +t5 = Fg.Shr.lo(1n, U32.and(hx, 0), U32.and(lx, 4294967295))
  +t4 = Fg.Shr.hi(1n, U32.and(hx, 0), U32.and(lx, 4294967295))
  -t3 = Fg.Shr.hi(1n, 0, lx)
  -t2 = Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{c}}, Pc.Pl.t(p), ps)
  -t1 = Fg.Shr.lo(1n, 0, lx)
  Op.both(p, t2, Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, U32.or(t4, Rl.Hw(c)), U32.or(t5, 0), Rl.Hw(c), U32.shr(lx), (%Equal.sym(U32, U32.and(hx, 0), 0, H.u32.and.zero(hx)) : K.P2({U32.or(Fg.Shr.hi(1n, _, U32.and(lx, 4294967295)), Rl.Hw(c)) == Rl.Hw(c) : U32}, {U32.or(Fg.Shr.lo(1n, _, U32.and(lx, 4294967295)), 0) == U32.shr(lx) : U32}); %Equal.sym(U32, U32.and(lx, 4294967295), lx, H.u32.and.ones(lx)) : K.P2({U32.or(Fg.Shr.hi(1n, 0, _), Rl.Hw(c)) == Rl.Hw(c) : U32}, {U32.or(Fg.Shr.lo(1n, 0, _), 0) == U32.shr(lx) : U32}); +e = {Fg.shr.lo(1n, lx) : K.P2({t3 == 0 : U32}, {t1 == U32.shrn(lx, 1n) : U32})}; %Equal.sym(U32, t3, 0, K.p2.fst({t3 == 0 : U32}, {t1 == U32.shrn(lx, 1n) : U32}, e)) : K.P2({U32.or(_, Rl.Hw(c)) == Rl.Hw(c) : U32}, {U32.or(t1, 0) == U32.shr(lx) : U32}); %Equal.sym(U32, t1, U32.shr(lx), K.p2.snd({t3 == 0 : U32}, {t1 == U32.shrn(lx, 1n) : U32}, e)) : K.P2({U32.or(0, Rl.Hw(c)) == Rl.Hw(c) : U32}, {U32.or(_, 0) == U32.shr(lx) : U32}); (H.u32.zero.or(Rl.Hw(c)), H.u32.or.zero(U32.shr(lx)))),
    Pc.frag(p, t2, ps, [Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.as.and(), Fg.Fr.as{C.As.i64{0, 1}}, Fg.as.op(), Fg.Fr.as{C.As.i64{Rl.Hw(c), 0}}, Fg.as.bin()], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.w{U32.or(t4, Rl.Hw(c)), U32.or(t5, 0)}, st}, h, l, r, {==}, {==}))
