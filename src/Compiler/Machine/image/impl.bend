# compiler: layer B3, the proofs of image/spec.bend
# =================================================
#
# One def per law (the image at the start (port img_ok, image_*,
# first_cell_past_table and read_var_bound from 4ebef88), its frame, table and
# Refs). A body that is ?TODO is open.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../../Wasm/impl.bend as Wa
import ../../need_big.bend as N
import ../../img_small.bend as PG
import ../../Cir/impl.bend as Cr
import ../../Cir/instrs_round_trip.bend as PI
import ../../Cir/module_round_trip.bend as MO
import ../impl.bend as Mc
import ../shared.bend as K
import ../logic/spec.bend as Lg
import ../header/spec.bend as Hs
import ../heap/spec.bend as Hp
import ./spec.bend as I
import ../logic/impl.bend as LgP
import ../header/impl.bend as HsP
import ../canon/impl.bend as CP
import ../am/impl.bend as AP
import ../heap/view.bend as HpV
import ../heap/count.bend as HpC

# Kit: Bool, Nat, U32, V.same
# ---------------------------

def img.bool.and3_1(+a: Bool, +b: Bool, -c: Bool, +h: {Bool.and(Bool.and(a, b), c) == True{} : Bool}) -> {a == True{} : Bool}:
  K.bool.and_l(a, b, K.bool.and_l(Bool.and(a, b), c, h))

def img.bool.and3_2(+a: Bool, +b: Bool, -c: Bool, +h: {Bool.and(Bool.and(a, b), c) == True{} : Bool}) -> {b == True{} : Bool}:
  K.bool.and_r(a, b, K.bool.and_l(Bool.and(a, b), c, h))

def img.bool.and3_3(+a: Bool, +b: Bool, -c: Bool, +h: {Bool.and(Bool.and(a, b), c) == True{} : Bool}) -> {c == True{} : Bool}:
  K.bool.and_r(Bool.and(a, b), c, h)

def img.bool.and3_i(+a: Bool, +b: Bool, -c: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool},
  +hc: {c == True{} : Bool}) -> {Bool.and(Bool.and(a, b), c) == True{} : Bool}:
  K.bool.and_i(Bool.and(a, b), c, K.bool.and_i(a, b, ha, hb), hc)

def img.bool.and4_1(+a: Bool, +b: Bool, +c: Bool, -d: Bool,
  +h: {Bool.and(Bool.and(Bool.and(a, b), c), d) == True{} : Bool}) -> {a == True{} : Bool}:
  img.bool.and3_1(a, b, c, K.bool.and_l(Bool.and(Bool.and(a, b), c), d, h))

def img.bool.and4_2(+a: Bool, +b: Bool, +c: Bool, -d: Bool,
  +h: {Bool.and(Bool.and(Bool.and(a, b), c), d) == True{} : Bool}) -> {b == True{} : Bool}:
  img.bool.and3_2(a, b, c, K.bool.and_l(Bool.and(Bool.and(a, b), c), d, h))

def img.bool.and4_3(+a: Bool, +b: Bool, +c: Bool, -d: Bool,
  +h: {Bool.and(Bool.and(Bool.and(a, b), c), d) == True{} : Bool}) -> {c == True{} : Bool}:
  img.bool.and3_3(a, b, c, K.bool.and_l(Bool.and(Bool.and(a, b), c), d, h))

def img.bool.and4_4(+a: Bool, +b: Bool, +c: Bool, -d: Bool,
  +h: {Bool.and(Bool.and(Bool.and(a, b), c), d) == True{} : Bool}) -> {d == True{} : Bool}:
  K.bool.and_r(Bool.and(Bool.and(a, b), c), d, h)

def img.bool.and4_i(+a: Bool, +b: Bool, +c: Bool, -d: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool},
  +hc: {c == True{} : Bool}, +hd: {d == True{} : Bool}) -> {Bool.and(Bool.and(Bool.and(a, b), c), d) == True{} : Bool}:
  K.bool.and_i(Bool.and(Bool.and(a, b), c), d, img.bool.and3_i(a, b, c, ha, hb, hc), hd)

def img.bool.beq_refl(a: Bool) -> {Hp.V.beq(a, a) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def img.nat.le_succ_inv(a: Nat, b: Nat, h: N.Le(1n+a, 1n+b)) -> N.Le(a, b):
  h

def img.nat.le_add_l(+a: Nat, +b: Nat, +c: Nat, h: N.Le(a, b)) -> N.Le(Nat.add(a, c), Nat.add(b, c)):
  match a b:
    case 0n 0n:
      N.le_refl(c)
    case 0n 1n+bp:
      N.le_trans(c, Nat.add(bp, c), 1n+Nat.add(bp, c), img.nat.le_add_l(0n, bp, c, Unit{}), N.le_succ(Nat.add(bp, c), Nat.add(bp, c), N.le_refl(Nat.add(bp, c))))
    case 1n+ap 0n:
      Empty.absurd(N.Le(1n+Nat.add(ap, c), c), h)
    case 1n+ap 1n+bp:
      img.nat.le_add_l(ap, bp, c, h)

def img.nat.add_sub(a: Nat, b: Nat, h: N.Le(b, a)) -> {Nat.add(b, Nat.sub(a, b)) == a : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      Empty.absurd({1n+Nat.add(bp, Nat.sub(0n, 1n+bp)) == 0n : Nat}, h)
    case 1n+ap 0n:
      {==}
    case 1n+ap 1n+bp:
      %img.nat.add_sub(ap, bp, h) : {1n+Nat.add(bp, Nat.sub(ap, bp)) == 1n+_ : Nat}
      {==}

def img.nat.sub_zero(a: Nat, b: Nat, h: N.Le(a, b)) -> {Nat.sub(a, b) == 0n : Nat}:
  match a b:
    case 0n _:
      {==}
    case 1n+ap 0n:
      Empty.absurd({Nat.sub(1n+ap, 0n) == 0n : Nat}, h)
    case 1n+ap 1n+bp:
      img.nat.sub_zero(ap, bp, h)

def img.nat.le_bool(a: Nat, b: Nat, h: N.Le(a, b)) -> {Nat.is_le(a, b) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n+ap 0n:
      Empty.absurd({False{} == True{} : Bool}, h)
    case 1n+ap 1n+bp:
      img.nat.le_bool(ap, bp, h)

def img.nat.le_of_t(a: Nat, b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> N.Le(a, b):
  match a b:
    case 0n _:
      Unit{}
    case 1n+ap 0n:
      K.bool.ff(N.Le(1n+ap, 0n), h)
    case 1n+ap 1n+bp:
      img.nat.le_of_t(ap, bp, h)

def img.nat.le_of_f(a: Nat, b: Nat, +h: {Nat.is_le(a, b) == False{} : Bool}) -> N.Le(1n+b, a):
  match a b:
    case 0n _:
      K.bool.tf(N.Le(1n+b, 0n), h)
    case 1n+ap 0n:
      Unit{}
    case 1n+ap 1n+bp:
      img.nat.le_of_f(ap, bp, h)

def img.cmp.fin_tt(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(True{}, True{}, c)) == Cmp.is_eq(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def img.cmp.fin_ft(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(False{}, True{}, c)) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def img.word.eq_refl(+n: Nat, +w: Word(n)) -> {Cmp.is_eq(Word.cmp(n, w, w)) == True{} : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          Equal.trans(Bool, Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, t, t))),
            Cmp.is_eq(Word.cmp(p, t, t)), True{}, K.cmp.fin_ff(Word.cmp(p, t, t)), img.word.eq_refl(p, t))
        case WCon{True{}, +t}:
          Equal.trans(Bool, Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, t, t))),
            Cmp.is_eq(Word.cmp(p, t, t)), True{}, img.cmp.fin_tt(Word.cmp(p, t, t)), img.word.eq_refl(p, t))

def img.u32.eq_refl(+a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  match a:
    case U32{+w}:
      img.word.eq_refl(32n, w)

def img.u32.eq_of(+a: U32, +b: U32, e: {a == b : U32}) -> {U32.is_eq(a, b) == True{} : Bool}:
  %e : {U32.is_eq(a, _) == True{} : Bool}
  img.u32.eq_refl(a)

def img.word.eq_ok(+n: Nat, +a: Word(n), +b: Word(n), h: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{False{}, +at} WCon{False{}, +bt}:
          +ht = Equal.trans(Bool, Cmp.is_eq(Word.cmp(p, at, bt)), Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, at, bt))),
            True{}, Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, at, bt))), Cmp.is_eq(Word.cmp(p, at, bt)),
              K.cmp.fin_ff(Word.cmp(p, at, bt))), h)
          Equal.cong(Word(p), Word(1n+p), t => WCon{False{}, t}, at, bt, img.word.eq_ok(p, at, bt, ht))
        case WCon{True{}, +at} WCon{True{}, +bt}:
          +ht = Equal.trans(Bool, Cmp.is_eq(Word.cmp(p, at, bt)), Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, at, bt))),
            True{}, Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, at, bt))), Cmp.is_eq(Word.cmp(p, at, bt)),
              img.cmp.fin_tt(Word.cmp(p, at, bt))), h)
          Equal.cong(Word(p), Word(1n+p), t => WCon{True{}, t}, at, bt, img.word.eq_ok(p, at, bt, ht))
        case WCon{False{}, at} WCon{True{}, bt}:
          K.bool.ff({WCon{False{}, at} == WCon{True{}, bt} : Word(1n+p)},
            Equal.trans(Bool, False{}, Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp(p, at, bt))), True{},
              Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp(p, at, bt))), False{}, img.cmp.fin_ft(Word.cmp(p, at, bt))), h))
        case WCon{True{}, at} WCon{False{}, bt}:
          K.bool.ff({WCon{True{}, at} == WCon{False{}, bt} : Word(1n+p)},
            Equal.trans(Bool, False{}, Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(p, at, bt))), True{},
              Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(p, at, bt))), False{}, K.cmp.fin_tf(Word.cmp(p, at, bt))), h))

def img.u32.eq_ok(+a: U32, +b: U32, h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{+aw} U32{+bw}:
      Equal.cong(Word(32n), U32, w => U32{w}, aw, bw, img.word.eq_ok(32n, aw, bw, h))

def img.u32.lt_le.go(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), +h: {Cmp.is_lt(c) == True{} : Bool}) -> N.Le(1n+x, y):
  match c:
    case LT{}:
      r
    case EQ{}:
      K.bool.ff(N.Le(1n+x, y), h)
    case GT{}:
      K.bool.ff(N.Le(1n+x, y), h)

def img.u32.lt_le(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) -> N.Le(1n+U32.to_nat(a), U32.to_nat(b)):
  img.u32.lt_le.go(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def img.u32.le_le.go(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), +h: {Cmp.is_le(c) == True{} : Bool}) -> N.Le(x, y):
  match c:
    case LT{}:
      N.weaken(x, y, r)
    case EQ{}:
      %r : N.Le(x, _)
      N.le_refl(x)
    case GT{}:
      K.bool.ff(N.Le(x, y), h)

def img.u32.le_le(+a: U32, +b: U32, +h: {U32.is_le(a, b) == True{} : Bool}) -> N.Le(U32.to_nat(a), U32.to_nat(b)):
  img.u32.le_le.go(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def img.u32.nlt_le.go(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), +h: {Cmp.is_lt(c) == False{} : Bool}) -> N.Le(y, x):
  match c:
    case LT{}:
      K.bool.tf(N.Le(y, x), h)
    case EQ{}:
      %Equal.sym(Nat, x, y, r) : N.Le(y, _)
      N.le_refl(y)
    case GT{}:
      N.weaken(y, x, r)

def img.u32.nlt_le(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == False{} : Bool}) -> N.Le(U32.to_nat(b), U32.to_nat(a)):
  img.u32.nlt_le.go(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def img.u32.nlt_of_le.go(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), h: N.Le(y, x)) -> {Cmp.is_lt(c) == False{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({True{} == False{} : Bool}, N.not_succ_le(x, N.le_trans(1n+x, y, x, r, h)))
    case EQ{}:
      {==}
    case GT{}:
      {==}

def img.u32.nlt_of_le(+a: U32, +b: U32, h: N.Le(U32.to_nat(b), U32.to_nat(a))) -> {U32.is_lt(a, b) == False{} : Bool}:
  img.u32.nlt_of_le.go(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def img.u32.ne_lt.go(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), h: N.Le(1n+x, y)) -> {Cmp.is_eq(c) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Empty.absurd({True{} == False{} : Bool}, N.not_succ_le(y, (%r : N.Le(1n+_, y); h)))
    case GT{}:
      {==}

def img.u32.ne_lt(+a: U32, +b: U32, h: N.Le(1n+U32.to_nat(a), U32.to_nat(b))) -> {U32.is_eq(a, b) == False{} : Bool}:
  img.u32.ne_lt.go(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def img.u32.ne_gt.go(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), h: N.Le(1n+y, x)) -> {Cmp.is_eq(c) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Empty.absurd({True{} == False{} : Bool}, N.not_succ_le(x, (%Equal.sym(Nat, x, y, r) : N.Le(1n+_, x); h)))
    case GT{}:
      {==}

def img.u32.ne_gt(+a: U32, +b: U32, h: N.Le(1n+U32.to_nat(b), U32.to_nat(a))) -> {U32.is_eq(a, b) == False{} : Bool}:
  img.u32.ne_gt.go(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def img.u32.to_nat_inj.go(c: Cmp, +a: U32, +b: U32, +ec: {U32.cmp(a, b) == c : Cmp},
  rel: N.Rel(c, U32.to_nat(a), U32.to_nat(b)), +e: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  match c:
    case LT{}:
      Empty.absurd({a == b : U32}, N.not_succ_le(U32.to_nat(a),
        (%Equal.sym(Nat, U32.to_nat(a), U32.to_nat(b), e) : N.Le(1n+U32.to_nat(a), _); rel)))
    case EQ{}:
      img.u32.eq_ok(a, b, Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), U32.cmp(a, b), EQ{}, ec))
    case GT{}:
      Empty.absurd({a == b : U32}, N.not_succ_le(U32.to_nat(b),
        (%e : N.Le(1n+U32.to_nat(b), _); rel)))

def img.u32.to_nat_inj(+a: U32, +b: U32, +e: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  img.u32.to_nat_inj.go(U32.cmp(a, b), a, b, {==}, N.U32.rel(a, b), e)

def img.u32.le_ne_lt.go(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), hle: N.Le(x, y),
  +hne: {Cmp.is_eq(c) == False{} : Bool}) -> N.Le(1n+x, y):
  match c:
    case LT{}:
      r
    case EQ{}:
      K.bool.tf(N.Le(1n+x, y), hne)
    case GT{}:
      Empty.absurd(N.Le(1n+x, y), N.not_succ_le(y, N.le_trans(1n+y, x, y, r, hle)))

def img.u32.le_ne_lt(+a: U32, +b: U32, hle: N.Le(U32.to_nat(a), U32.to_nat(b)),
  +hne: {U32.is_eq(a, b) == False{} : Bool}) -> N.Le(1n+U32.to_nat(a), U32.to_nat(b)):
  img.u32.le_ne_lt.go(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), hle, hne)

def img.word.ones(n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{True{}, img.word.ones(p)}

def img.cmp.le_fin_t(b: Bool, c: Cmp, +h: {Cmp.is_le(c) == True{} : Bool}) -> {Cmp.is_le(Word.cmp.fin(b, True{}, c)) == True{} : Bool}:
  match b c:
    case False{} LT{}:
      {==}
    case False{} EQ{}:
      {==}
    case False{} GT{}:
      {==}
    case True{} LT{}:
      {==}
    case True{} EQ{}:
      {==}
    case True{} GT{}:
      h

def img.word.le_ones(+n: Nat, +w: Word(n)) -> {Cmp.is_le(Word.cmp(n, w, img.word.ones(n))) == True{} : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{b, +t}:
          img.cmp.le_fin_t(b, Word.cmp(p, t, img.word.ones(p)), img.word.le_ones(p, t))

def img.u32.le_max(+a: U32) -> N.Le(U32.to_nat(a), U32.to_nat(4294967295)):
  match a:
    case U32{+w}:
      img.u32.le_le(U32{w}, 4294967295, img.word.le_ones(32n, w))

def img.u32.inc_nat(+a: U32, +M: U32, h: N.Le(1n+U32.to_nat(a), U32.to_nat(M))) -> {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  PI.U32.inc_nat(a, Equal.sym(Bool, U32.is_zero(U32.inc(a)), False{}, MO.nz(a, M, h)))

def img.u32.from_to(+a: U32) -> {U32.from_nat(U32.to_nat(a)) == a : U32}:
  img.u32.to_nat_inj(U32.from_nat(U32.to_nat(a)), a, MO.tofrom(U32.to_nat(a), 4294967295, img.u32.le_max(a)))

def img.word.add0_r(n: Nat, w: Word(n)) -> {Word.adc(n, w, Word.zero(n), False{}, False{}) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{False{}, t}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.adc(p, t, Word.zero(p), False{}, False{}), t, img.word.add0_r(p, t))
        case WCon{True{}, t}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.adc(p, t, Word.zero(p), False{}, False{}), t, img.word.add0_r(p, t))

def img.u32.add0_r(a: U32) -> {U32.add(a, 0) == a : U32}:
  match a:
    case U32{w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.adc(32n, w, Word.zero(32n), False{}, False{}), w, img.word.add0_r(32n, w))

def img.word.adc_inc_l(n: Nat, a: Word(n), b: Word(n)) ->
  {Word.adc(n, Word.inc(n, a), b, False{}, False{}) == Word.adc(n, a, b, False{}, True{}) : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{False{}, at} WCon{False{}, bt}:
          {==}
        case WCon{False{}, at} WCon{True{}, bt}:
          {==}
        case WCon{True{}, at} WCon{False{}, bt}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
            Word.adc(p, Word.inc(p, at), bt, False{}, False{}), Word.adc(p, at, bt, False{}, True{}), img.word.adc_inc_l(p, at, bt))
        case WCon{True{}, at} WCon{True{}, bt}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
            Word.adc(p, Word.inc(p, at), bt, False{}, False{}), Word.adc(p, at, bt, False{}, True{}), img.word.adc_inc_l(p, at, bt))

def img.word.adc_inc_r(n: Nat, a: Word(n), b: Word(n)) ->
  {Word.adc(n, a, Word.inc(n, b), False{}, False{}) == Word.adc(n, a, b, False{}, True{}) : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{False{}, at} WCon{False{}, bt}:
          {==}
        case WCon{True{}, at} WCon{False{}, bt}:
          {==}
        case WCon{False{}, at} WCon{True{}, bt}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
            Word.adc(p, at, Word.inc(p, bt), False{}, False{}), Word.adc(p, at, bt, False{}, True{}), img.word.adc_inc_r(p, at, bt))
        case WCon{True{}, at} WCon{True{}, bt}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
            Word.adc(p, at, Word.inc(p, bt), False{}, False{}), Word.adc(p, at, bt, False{}, True{}), img.word.adc_inc_r(p, at, bt))

def img.u32.add_inc_swap(+a: U32, +b: U32) -> {U32.add(U32.inc(a), b) == U32.add(a, U32.inc(b)) : U32}:
  match a b:
    case U32{aw} U32{bw}:
      Equal.cong(Word(32n), U32, z => U32{z},
        Word.adc(32n, Word.inc(32n, aw), bw, False{}, False{}), Word.adc(32n, aw, Word.inc(32n, bw), False{}, False{}),
        Equal.trans(Word(32n), Word.adc(32n, Word.inc(32n, aw), bw, False{}, False{}), Word.adc(32n, aw, bw, False{}, True{}),
          Word.adc(32n, aw, Word.inc(32n, bw), False{}, False{}),
          img.word.adc_inc_l(32n, aw, bw),
          Equal.sym(Word(32n), Word.adc(32n, aw, Word.inc(32n, bw), False{}, False{}), Word.adc(32n, aw, bw, False{}, True{}),
            img.word.adc_inc_r(32n, aw, bw))))

def img.up(n: Nat, +at: U32) -> U32:
  match n:
    case 0n:
      at
    case 1n+p:
      img.up(p, U32.inc(at))

def img.up_add(n: Nat, +at: U32) -> {img.up(n, at) == U32.add(at, U32.from_nat(n)) : U32}:
  match n:
    case 0n:
      Equal.sym(U32, U32.add(at, 0), at, img.u32.add0_r(at))
    case 1n+p:
      Equal.trans(U32, img.up(p, U32.inc(at)), U32.add(U32.inc(at), U32.from_nat(p)), U32.add(at, U32.inc(U32.from_nat(p))),
        img.up_add(p, U32.inc(at)), img.u32.add_inc_swap(at, U32.from_nat(p)))

def img.same.refl(+m: Cr.Cir.Cells, +c: U32) -> {Hp.V.same(m, m, c) == True{} : Bool}:
  img.bool.and4_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
    U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m, c), Hp.Fd(4n, m, c)),
    img.u32.eq_refl(Hp.Fd(0n, m, c)), img.u32.eq_refl(Hp.Fd(2n, m, c)), img.u32.eq_refl(Hp.Fd(3n, m, c)), img.u32.eq_refl(Hp.Fd(4n, m, c)))

def img.same.of_cell(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +e: {Cr.Cir.Cells.get(m2, c) == Cr.Cir.Cells.get(m, c) : Cr.Cir.Cell}) -> {Hp.V.same(m, m2, c) == True{} : Bool}:
  %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), e) :
    {Bool.and(Bool.and(Bool.and(U32.is_eq(Cr.Cir.Cell.get(0n, _), Hp.Fd(0n, m, c)),
      U32.is_eq(Cr.Cir.Cell.get(2n, _), Hp.Fd(2n, m, c))),
      U32.is_eq(Cr.Cir.Cell.get(3n, _), Hp.Fd(3n, m, c))),
      U32.is_eq(Cr.Cir.Cell.get(4n, _), Hp.Fd(4n, m, c))) == True{} : Bool}
  img.same.refl(m, c)

def img.same.f0(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(0n, m2, c) == Hp.Fd(0n, m, c) : U32}:
  img.u32.eq_ok(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c),
    img.bool.and4_1(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
      U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h))

def img.same.f2(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(2n, m2, c) == Hp.Fd(2n, m, c) : U32}:
  img.u32.eq_ok(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c),
    img.bool.and4_2(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
      U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h))

def img.same.f3(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32}:
  img.u32.eq_ok(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c),
    img.bool.and4_3(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
      U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h))

def img.same.f4(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(4n, m2, c) == Hp.Fd(4n, m, c) : U32}:
  img.u32.eq_ok(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c),
    img.bool.and4_4(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
      U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h))

# Proofs of img.put and img.store
# -------------------------------

def img.same.ne(+m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell, +c: U32, +hne: {U32.is_eq(o, c) == False{} : Bool}) ->
  {Hp.V.same(m, Cr.Cir.Cells.set(m, o, v), c) == True{} : Bool}:
  +e = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), c),
    Bool.pick(Cr.Cir.Cell, U32.is_eq(o, c), v, Cr.Cir.Cells.get(m, c)), Cr.Cir.Cells.get(m, c),
    Lg.cells.get_set(m, o, v, c),
    Equal.cong(Bool, Cr.Cir.Cell, b => Bool.pick(Cr.Cir.Cell, b, v, Cr.Cir.Cells.get(m, c)), U32.is_eq(o, c), False{}, hne))
  img.same.of_cell(m, Cr.Cir.Cells.set(m, o, v), c, e)

def img.agree.go.above(n: Nat, +c: U32, +m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell,
  h: N.Le(Nat.add(U32.to_nat(c), n), U32.to_nat(o))) ->
  {I.ImgOK.agree.go(n, c, m, Cr.Cir.Cells.set(m, o, v)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      +hs = {(%N.add_succ_r(U32.to_nat(c), j) : N.Le(_, U32.to_nat(o)); h) : N.Le(1n+Nat.add(U32.to_nat(c), j), U32.to_nat(o))}
      +hco = N.le_trans(1n+U32.to_nat(c), 1n+Nat.add(U32.to_nat(c), j), U32.to_nat(o), N.le_add_r(U32.to_nat(c), j), hs)
      +einc = img.u32.inc_nat(c, o, hco)
      +hr = {(%Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc) : N.Le(Nat.add(_, j), U32.to_nat(o)); hs) : N.Le(Nat.add(U32.to_nat(U32.inc(c)), j), U32.to_nat(o))}
      K.bool.and_i(Hp.V.same(m, Cr.Cir.Cells.set(m, o, v), c),
        I.ImgOK.agree.go(j, U32.inc(c), m, Cr.Cir.Cells.set(m, o, v)),
        img.same.ne(m, o, v, c, img.u32.ne_gt(o, c, hco)),
        img.agree.go.above(j, U32.inc(c), m, o, v, hr))

def img.agree.go.below(n: Nat, +c: U32, +m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell,
  hlo: N.Le(1n+U32.to_nat(o), U32.to_nat(c)), hhi: N.Le(Nat.add(U32.to_nat(c), n), 1n+U32.to_nat(4294967295))) ->
  {I.ImgOK.agree.go(n, c, m, Cr.Cir.Cells.set(m, o, v)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      +hsame = img.same.ne(m, o, v, c, img.u32.ne_lt(o, c, hlo))
      match j:
        case 0n:
          K.bool.and_i(Hp.V.same(m, Cr.Cir.Cells.set(m, o, v), c), True{}, hsame, {==})
        case 1n+j2:
          +hs = {(%N.add_succ_r(U32.to_nat(c), 1n+j2) : N.Le(_, 1n+U32.to_nat(4294967295)); hhi) : N.Le(1n+Nat.add(U32.to_nat(c), 1n+j2), 1n+U32.to_nat(4294967295))}
          +h1 = {(%N.add_succ_r(U32.to_nat(c), j2) : N.Le(_, U32.to_nat(4294967295)); img.nat.le_succ_inv(Nat.add(U32.to_nat(c), 1n+j2), U32.to_nat(4294967295), hs)) : N.Le(1n+Nat.add(U32.to_nat(c), j2), U32.to_nat(4294967295))}
          +hcm = N.le_trans(1n+U32.to_nat(c), 1n+Nat.add(U32.to_nat(c), j2), U32.to_nat(4294967295), N.le_add_r(U32.to_nat(c), j2), h1)
          +einc = img.u32.inc_nat(c, 4294967295, hcm)
          +hlo2 = {(%Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc) : N.Le(1n+U32.to_nat(o), _); N.le_succ(1n+U32.to_nat(o), U32.to_nat(c), hlo)) : N.Le(1n+U32.to_nat(o), U32.to_nat(U32.inc(c)))}
          +hhi2 = {(%Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc) : N.Le(Nat.add(_, 1n+j2), 1n+U32.to_nat(4294967295)); hs) : N.Le(Nat.add(U32.to_nat(U32.inc(c)), 1n+j2), 1n+U32.to_nat(4294967295))}
          K.bool.and_i(Hp.V.same(m, Cr.Cir.Cells.set(m, o, v), c),
            I.ImgOK.agree.go(1n+j2, U32.inc(c), m, Cr.Cir.Cells.set(m, o, v)),
            hsame, img.agree.go.below(1n+j2, U32.inc(c), m, o, v, hlo2, hhi2))

def img.same.store1.field(+m: Cr.Cir.Cells, +o: U32, +c: U32, +v: U32, +k: Nat,
  +field: {Cr.Cir.Cell.get(k, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)) == Cr.Cir.Cell.get(k, Cr.Cir.Cells.get(m, o)) : U32}) ->
  {U32.is_eq(Hp.Fd(k, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c), Hp.Fd(k, m, c)) == True{} : Bool}:
  K.bool.case(U32.is_eq(o, c),
    {U32.is_eq(Hp.Fd(k, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c), Hp.Fd(k, m, c)) == True{} : Bool},
    ht =>
      +hidx = img.u32.eq_ok(o, c, ht)
      +hread = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c),
        Bool.pick(Cr.Cir.Cell, U32.is_eq(o, c), Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v), Cr.Cir.Cells.get(m, c)),
        Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v), Lg.cells.get_set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v), c),
        Equal.cong(Bool, Cr.Cir.Cell, b => Bool.pick(Cr.Cir.Cell, b, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v), Cr.Cir.Cells.get(m, c)),
          U32.is_eq(o, c), True{}, ht))
      +hval = Equal.trans(U32,
        Hp.Fd(k, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c),
        Cr.Cir.Cell.get(k, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), Hp.Fd(k, m, c),
        Equal.cong(Cr.Cir.Cell, U32, cell => Cr.Cir.Cell.get(k, cell),
          Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c),
          Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v), hread),
        Equal.trans(U32, Cr.Cir.Cell.get(k, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), Cr.Cir.Cell.get(k, Cr.Cir.Cells.get(m, o)), Hp.Fd(k, m, c),
          field, Equal.cong(U32, U32, z => Cr.Cir.Cell.get(k, Cr.Cir.Cells.get(m, z)), o, c, hidx)))
      img.u32.eq_of(Hp.Fd(k, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c), Hp.Fd(k, m, c), hval),
    hf =>
      +hread = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c),
        Bool.pick(Cr.Cir.Cell, U32.is_eq(o, c), Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v), Cr.Cir.Cells.get(m, c)),
        Cr.Cir.Cells.get(m, c), Lg.cells.get_set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v), c),
        Equal.cong(Bool, Cr.Cir.Cell, b => Bool.pick(Cr.Cir.Cell, b, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v), Cr.Cir.Cells.get(m, c)),
          U32.is_eq(o, c), False{}, hf))
      img.u32.eq_of(Hp.Fd(k, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c), Hp.Fd(k, m, c),
        Equal.cong(Cr.Cir.Cell, U32, cell => Cr.Cir.Cell.get(k, cell),
          Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c),
          Cr.Cir.Cells.get(m, c), hread)))

def img.agree.go.f1(n: Nat, +c: U32, +m: Cr.Cir.Cells, +o: U32, +v: U32) ->
  {I.ImgOK.agree.go(n, c, m, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
      +hsame = img.bool.and4_i(
        U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
        U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)),
        img.same.store1.field(m, o, c, v, 0n, Lg.cell.get_set(1n, Cr.Cir.Cells.get(m, o), v, 0n, {==}, {==})),
        img.same.store1.field(m, o, c, v, 2n, Lg.cell.get_set(1n, Cr.Cir.Cells.get(m, o), v, 2n, {==}, {==})),
        img.same.store1.field(m, o, c, v, 3n, Lg.cell.get_set(1n, Cr.Cir.Cells.get(m, o), v, 3n, {==}, {==})),
        img.same.store1.field(m, o, c, v, 4n, Lg.cell.get_set(1n, Cr.Cir.Cells.get(m, o), v, 4n, {==}, {==})))
      K.bool.and_i(Hp.V.same(m, m2, c), I.ImgOK.agree.go(j, U32.inc(c), m, m2), hsame, img.agree.go.f1(j, U32.inc(c), m, o, v))

def img.put.hi(+im: U32, +m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell, hio: N.Le(1n+U32.to_nat(im), U32.to_nat(o))) ->
  {I.ImgOK.agree.go(Nat.sub(U32.to_nat(im), 271n), Mc.I.table(), m, Cr.Cir.Cells.set(m, o, v)) == True{} : Bool}:
  K.bool.case(Nat.is_le(272n, U32.to_nat(im)),
    {I.ImgOK.agree.go(Nat.sub(U32.to_nat(im), 271n), Mc.I.table(), m, Cr.Cir.Cells.set(m, o, v)) == True{} : Bool},
    ht =>
      +h272 = img.nat.le_of_t(272n, U32.to_nat(im), ht)
      +h271 = N.weaken(271n, U32.to_nat(im), h272)
      +esum = Equal.cong(Nat, Nat, z => 1n+z, Nat.add(271n, Nat.sub(U32.to_nat(im), 271n)), U32.to_nat(im),
        img.nat.add_sub(U32.to_nat(im), 271n, h271))
      img.agree.go.above(Nat.sub(U32.to_nat(im), 271n), Mc.I.table(), m, o, v,
        (%Equal.sym(Nat, Nat.add(272n, Nat.sub(U32.to_nat(im), 271n)), 1n+U32.to_nat(im), esum) : N.Le(_, U32.to_nat(o)); hio)),
    hf =>
      +h271 = img.nat.le_of_f(272n, U32.to_nat(im), hf)
      +ez = img.nat.sub_zero(U32.to_nat(im), 271n, img.nat.le_succ_inv(U32.to_nat(im), 271n, h271))
      %Equal.sym(Nat, Nat.sub(U32.to_nat(im), 271n), 0n, ez) :
        {I.ImgOK.agree.go(_, Mc.I.table(), m, Cr.Cir.Cells.set(m, o, v)) == True{} : Bool}
      {==})

def I.img.put(x, m, o, v, n):
  +im = Hp.Cx.im(x)
  +m2 = Cr.Cir.Cells.set(m, o, v)
  K.bool.case(U32.is_lt(im, 15), {I.ImgOK.agree(x, m, m2) == True{} : Bool},
    ht => K.bool.or_l(U32.is_lt(im, 15),
      I.ImgOK.agree.go(15n, 1, m, m2) && I.ImgOK.agree.go(Nat.sub(U32.to_nat(im), 271n), Mc.I.table(), m, m2), ht),
    hf =>
      +h15 = img.u32.nlt_le(im, 15, hf)
      +hio = img.u32.lt_le(im, o, n)
      +h16 = N.le_trans(16n, 1n+U32.to_nat(im), U32.to_nat(o), h15, hio)
      K.bool.or_r(U32.is_lt(im, 15),
        I.ImgOK.agree.go(15n, 1, m, m2) && I.ImgOK.agree.go(Nat.sub(U32.to_nat(im), 271n), Mc.I.table(), m, m2),
        K.bool.and_i(I.ImgOK.agree.go(15n, 1, m, m2), I.ImgOK.agree.go(Nat.sub(U32.to_nat(im), 271n), Mc.I.table(), m, m2),
          img.agree.go.above(15n, 1, m, o, v, h16), img.put.hi(im, m, o, v, hio))))

def img.store.cache(+im: U32, +m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell,
  hlo: N.Le(16n, U32.to_nat(o)), hhi: N.Le(1n+U32.to_nat(o), 272n)) ->
  {I.ImgOK.agree.go(Nat.sub(U32.to_nat(im), 271n), Mc.I.table(), m, Cr.Cir.Cells.set(m, o, v)) == True{} : Bool}:
  K.bool.case(Nat.is_le(272n, U32.to_nat(im)),
    {I.ImgOK.agree.go(Nat.sub(U32.to_nat(im), 271n), Mc.I.table(), m, Cr.Cir.Cells.set(m, o, v)) == True{} : Bool},
    ht =>
      +h272 = img.nat.le_of_t(272n, U32.to_nat(im), ht)
      +h271 = N.weaken(271n, U32.to_nat(im), h272)
      +esum = Equal.cong(Nat, Nat, z => 1n+z, Nat.add(271n, Nat.sub(U32.to_nat(im), 271n)), U32.to_nat(im),
        img.nat.add_sub(U32.to_nat(im), 271n, h271))
      +hmax = img.u32.le_max(im)
      img.agree.go.below(Nat.sub(U32.to_nat(im), 271n), Mc.I.table(), m, o, v, hhi,
        (%Equal.sym(Nat, Nat.add(272n, Nat.sub(U32.to_nat(im), 271n)), 1n+U32.to_nat(im), esum) : N.Le(_, 1n+U32.to_nat(4294967295)); hmax)),
    hf =>
      +h271 = img.nat.le_of_f(272n, U32.to_nat(im), hf)
      +ez = img.nat.sub_zero(U32.to_nat(im), 271n, img.nat.le_succ_inv(U32.to_nat(im), 271n, h271))
      %Equal.sym(Nat, Nat.sub(U32.to_nat(im), 271n), 0n, ez) :
        {I.ImgOK.agree.go(_, Mc.I.table(), m, Cr.Cir.Cells.set(m, o, v)) == True{} : Bool}
      {==})

def I.img.store(x, m, o, k, v, n):
  +im = Hp.Cx.im(x)
  +cell = Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v)
  +m2 = Cr.Cir.Cells.set(m, o, cell)
  K.bool.case(Nat.is_eq(k, 1n), {I.ImgOK.agree(x, m, m2) == True{} : Bool},
    hk1 =>
      +ek = K.nat.is_eq_ok(k, 1n, hk1)
      %Equal.sym(Nat, k, 1n, ek) :
        {I.ImgOK.agree(x, m, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(_, Cr.Cir.Cells.get(m, o), v))) == True{} : Bool}
      K.bool.or_r(U32.is_lt(im, 15),
        I.ImgOK.agree.go(15n, 1, m, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))) &&
          I.ImgOK.agree.go(Nat.sub(U32.to_nat(im), 271n), Mc.I.table(), m, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))),
        K.bool.and_i(
          I.ImgOK.agree.go(15n, 1, m, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))),
          I.ImgOK.agree.go(Nat.sub(U32.to_nat(im), 271n), Mc.I.table(), m, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))),
          img.agree.go.f1(15n, 1, m, o, v),
          img.agree.go.f1(Nat.sub(U32.to_nat(im), 271n), Mc.I.table(), m, o, v))),
    hkn1 =>
      +n2 = (%hkn1 : {Bool.or(Bool.or(_, U32.is_lt(im, o)), Bool.and(U32.is_le(Mc.I.cache(), o), U32.is_lt(o, Mc.I.table()))) == True{} : Bool}; n)
      K.bool.case(U32.is_lt(im, o), {I.ImgOK.agree(x, m, m2) == True{} : Bool},
        hio => I.img.put(x, m, o, cell, hio),
        hnio =>
          +hc = (%hnio : {Bool.or(_, Bool.and(U32.is_le(Mc.I.cache(), o), U32.is_lt(o, Mc.I.table()))) == True{} : Bool}; n2)
          +hlo = img.u32.le_le(Mc.I.cache(), o, K.bool.and_l(U32.is_le(Mc.I.cache(), o), U32.is_lt(o, Mc.I.table()), hc))
          +hhi = img.u32.lt_le(o, Mc.I.table(), K.bool.and_r(U32.is_le(Mc.I.cache(), o), U32.is_lt(o, Mc.I.table()), hc))
          K.bool.or_r(U32.is_lt(im, 15),
            I.ImgOK.agree.go(15n, 1, m, m2) && I.ImgOK.agree.go(Nat.sub(U32.to_nat(im), 271n), Mc.I.table(), m, m2),
            K.bool.and_i(I.ImgOK.agree.go(15n, 1, m, m2), I.ImgOK.agree.go(Nat.sub(U32.to_nat(im), 271n), Mc.I.table(), m, m2),
              img.agree.go.above(15n, 1, m, o, cell, hlo), img.store.cache(im, m, o, cell, hlo, hhi)))))

# Proof of img.table
# ------------------

def img.table.get(cs: List<&2, Cr.Cir.Cell>, n: Nat, +m: Cr.Cir.Cells, +at: U32,
  +ht: {Hp.ImgOK.table(cs, m, at) == True{} : Bool}, hn: N.Le(1n+n, List.length(&2, Cr.Cir.Cell, cs))) ->
  {Hp.Fd(2n, m, img.up(n, at)) == Cr.Cir.Cell.get(2n, Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, cs, n), Cr.Cir.Cell.zero())) : U32} &
  {Hp.Fd(3n, m, img.up(n, at)) == Cr.Cir.Cell.get(3n, Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, cs, n), Cr.Cir.Cell.zero())) : U32} &
  {Hp.Fd(4n, m, img.up(n, at)) == Cr.Cir.Cell.get(4n, Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, cs, n), Cr.Cir.Cell.zero())) : U32}:
  match cs n:
    case Nil{} _:
      Empty.absurd(
        {Hp.Fd(2n, m, img.up(n, at)) == Cr.Cir.Cell.get(2n, Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, Nil{}, n), Cr.Cir.Cell.zero())) : U32} &
        {Hp.Fd(3n, m, img.up(n, at)) == Cr.Cir.Cell.get(3n, Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, Nil{}, n), Cr.Cir.Cell.zero())) : U32} &
        {Hp.Fd(4n, m, img.up(n, at)) == Cr.Cir.Cell.get(4n, Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, Nil{}, n), Cr.Cir.Cell.zero())) : U32}, hn)
    case Con{Cr.Cir.Cell{_, _, a, b, d}, rest} 0n:
      +e2 = img.u32.eq_ok(Hp.Fd(2n, m, at), a,
        img.bool.and4_1(U32.is_eq(Hp.Fd(2n, m, at), a), U32.is_eq(Hp.Fd(3n, m, at), b), U32.is_eq(Hp.Fd(4n, m, at), d),
          Hp.ImgOK.table(rest, m, U32.inc(at)), ht))
      +e3 = img.u32.eq_ok(Hp.Fd(3n, m, at), b,
        img.bool.and4_2(U32.is_eq(Hp.Fd(2n, m, at), a), U32.is_eq(Hp.Fd(3n, m, at), b), U32.is_eq(Hp.Fd(4n, m, at), d),
          Hp.ImgOK.table(rest, m, U32.inc(at)), ht))
      +e4 = img.u32.eq_ok(Hp.Fd(4n, m, at), d,
        img.bool.and4_3(U32.is_eq(Hp.Fd(2n, m, at), a), U32.is_eq(Hp.Fd(3n, m, at), b), U32.is_eq(Hp.Fd(4n, m, at), d),
          Hp.ImgOK.table(rest, m, U32.inc(at)), ht))
      (e2, (e3, e4))
    case Con{Cr.Cir.Cell{_, _, a, b, d}, rest} 1n+p:
      img.table.get(rest, p, m, U32.inc(at),
        img.bool.and4_4(U32.is_eq(Hp.Fd(2n, m, at), a), U32.is_eq(Hp.Fd(3n, m, at), b), U32.is_eq(Hp.Fd(4n, m, at), d),
          Hp.ImgOK.table(rest, m, U32.inc(at)), ht), hn)

def img.table.fin(+m: Cr.Cir.Cells, +t: U32, +ht: {U32.is_lt(t, 19) == True{} : Bool},
  +e2: {Hp.Fd(2n, m, U32.add(Mc.I.table(), t)) == Cr.Cir.Cell.get(2n, Hs.Tbl.cell(t)) : U32},
  +e3: {Hp.Fd(3n, m, U32.add(Mc.I.table(), t)) == Cr.Cir.Cell.get(3n, Hs.Tbl.cell(t)) : U32},
  +e4: {Hp.Fd(4n, m, U32.add(Mc.I.table(), t)) == Cr.Cir.Cell.get(4n, Hs.Tbl.cell(t)) : U32}) ->
  {I.ImgOK.tbl(m, t) == True{} : Bool}:
  +c = U32.add(Mc.I.table(), t)
  +h1 = Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, m, c), Hs.Tbl.mask(t)), U32.is_eq(Cr.Cir.Cell.get(2n, Hs.Tbl.cell(t)), Cr.Cir.Cell.get(2n, Hs.Tbl.cell(t))), True{},
    Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, m, c), Hs.Tbl.mask(t)), U32.is_eq(Cr.Cir.Cell.get(2n, Hs.Tbl.cell(t)), Hs.Tbl.mask(t)),
      U32.is_eq(Cr.Cir.Cell.get(2n, Hs.Tbl.cell(t)), Cr.Cir.Cell.get(2n, Hs.Tbl.cell(t))),
      Equal.cong(U32, Bool, z => U32.is_eq(z, Hs.Tbl.mask(t)), Hp.Fd(2n, m, c), Cr.Cir.Cell.get(2n, Hs.Tbl.cell(t)), e2),
      Equal.cong(Bool, Bool, b => U32.is_eq(Cr.Cir.Cell.get(2n, Hs.Tbl.cell(t)),
        Bool.pick(U32, b, Cr.Cir.Cell.get(2n, Hs.Tbl.cell(t)),
          Bool.pick(U32, U32.is_eq(t, Mc.K.rwt()), 3, Bool.pick(U32, U32.is_le(Mc.K.app_arg(), t) && U32.is_le(t, Mc.K.arg()), 1, 0)))),
        U32.is_lt(t, 19), True{}, ht)),
    img.u32.eq_refl(Cr.Cir.Cell.get(2n, Hs.Tbl.cell(t))))
  +h2 = Equal.trans(Bool, Nat.is_eq(U32.to_nat(U32.and(Hp.Fd(3n, m, c), 3)), Hs.Tbl.bind(t, 2n)),
    Nat.is_eq(Hs.Tbl.bind(t, 2n), Hs.Tbl.bind(t, 2n)), True{},
    Equal.cong(U32, Bool, z => Nat.is_eq(U32.to_nat(U32.and(z, 3)), Hs.Tbl.bind(t, 2n)), Hp.Fd(3n, m, c), Cr.Cir.Cell.get(3n, Hs.Tbl.cell(t)), e3),
    K.nat.is_eq_refl(Hs.Tbl.bind(t, 2n)))
  +h3 = Equal.trans(Bool, Nat.is_eq(U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, c), 2n), 3)), Hs.Tbl.bind(t, 3n)),
    Nat.is_eq(Hs.Tbl.bind(t, 3n), Hs.Tbl.bind(t, 3n)), True{},
    Equal.cong(U32, Bool, z => Nat.is_eq(U32.to_nat(U32.and(U32.shrn(z, 2n), 3)), Hs.Tbl.bind(t, 3n)), Hp.Fd(3n, m, c), Cr.Cir.Cell.get(3n, Hs.Tbl.cell(t)), e3),
    K.nat.is_eq_refl(Hs.Tbl.bind(t, 3n)))
  +h4 = Equal.trans(Bool, Nat.is_eq(U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, c), 4n), 3)), Hs.Tbl.bind(t, 4n)),
    Nat.is_eq(Hs.Tbl.bind(t, 4n), Hs.Tbl.bind(t, 4n)), True{},
    Equal.cong(U32, Bool, z => Nat.is_eq(U32.to_nat(U32.and(U32.shrn(z, 4n), 3)), Hs.Tbl.bind(t, 4n)), Hp.Fd(3n, m, c), Cr.Cir.Cell.get(3n, Hs.Tbl.cell(t)), e3),
    K.nat.is_eq_refl(Hs.Tbl.bind(t, 4n)))
  +h5 = Equal.trans(Bool, Hp.V.beq(U32.is_ne(Hp.Fd(4n, m, c), 0), Hs.Tbl.former(t)),
    Hp.V.beq(Hs.Tbl.former(t), Hs.Tbl.former(t)), True{},
    Equal.cong(U32, Bool, z => Hp.V.beq(U32.is_ne(z, 0), Hs.Tbl.former(t)), Hp.Fd(4n, m, c), Cr.Cir.Cell.get(4n, Hs.Tbl.cell(t)), e4),
    img.bool.beq_refl(Hs.Tbl.former(t)))
  K.bool.and_i(
    Bool.and(Bool.and(Bool.and(U32.is_eq(Hp.Fd(2n, m, c), Hs.Tbl.mask(t)),
      Nat.is_eq(U32.to_nat(U32.and(Hp.Fd(3n, m, c), 3)), Hs.Tbl.bind(t, 2n))),
      Nat.is_eq(U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, c), 2n), 3)), Hs.Tbl.bind(t, 3n))),
      Nat.is_eq(U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, c), 4n), 3)), Hs.Tbl.bind(t, 4n))),
    Hp.V.beq(U32.is_ne(Hp.Fd(4n, m, c), 0), Hs.Tbl.former(t)),
    img.bool.and4_i(
      U32.is_eq(Hp.Fd(2n, m, c), Hs.Tbl.mask(t)),
      Nat.is_eq(U32.to_nat(U32.and(Hp.Fd(3n, m, c), 3)), Hs.Tbl.bind(t, 2n)),
      Nat.is_eq(U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, c), 2n), 3)), Hs.Tbl.bind(t, 3n)),
      Nat.is_eq(U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, c), 4n), 3)), Hs.Tbl.bind(t, 4n)),
      h1, h2, h3, h4), h5)

def img.table.of(+m: Cr.Cir.Cells, +t: U32, +ht: {U32.is_lt(t, 19) == True{} : Bool},
  gs: {Hp.Fd(2n, m, img.up(U32.to_nat(t), Mc.I.table())) == Cr.Cir.Cell.get(2n, Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, Mc.Img.table([]), U32.to_nat(t)), Cr.Cir.Cell.zero())) : U32} &
      {Hp.Fd(3n, m, img.up(U32.to_nat(t), Mc.I.table())) == Cr.Cir.Cell.get(3n, Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, Mc.Img.table([]), U32.to_nat(t)), Cr.Cir.Cell.zero())) : U32} &
      {Hp.Fd(4n, m, img.up(U32.to_nat(t), Mc.I.table())) == Cr.Cir.Cell.get(4n, Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, Mc.Img.table([]), U32.to_nat(t)), Cr.Cir.Cell.zero())) : U32}) ->
  {I.ImgOK.tbl(m, t) == True{} : Bool}:
  (+g2, (+g3, +g4)) = gs
  +ec = Equal.trans(U32, img.up(U32.to_nat(t), Mc.I.table()), U32.add(Mc.I.table(), U32.from_nat(U32.to_nat(t))), U32.add(Mc.I.table(), t),
    img.up_add(U32.to_nat(t), Mc.I.table()),
    Equal.cong(U32, U32, z => U32.add(Mc.I.table(), z), U32.from_nat(U32.to_nat(t)), t, img.u32.from_to(t)))
  +ecell = Equal.cong(Bool, Cr.Cir.Cell, b => Bool.pick(Cr.Cir.Cell, b,
      Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, Mc.Img.table([]), U32.to_nat(t)), Cr.Cir.Cell.zero()),
      Cr.Cir.Cell.zero()),
    U32.is_lt(t, 19), True{}, ht)
  +e2 = Equal.trans(U32, Hp.Fd(2n, m, U32.add(Mc.I.table(), t)), Hp.Fd(2n, m, img.up(U32.to_nat(t), Mc.I.table())),
    Cr.Cir.Cell.get(2n, Hs.Tbl.cell(t)),
    Equal.cong(U32, U32, z => Hp.Fd(2n, m, z), U32.add(Mc.I.table(), t), img.up(U32.to_nat(t), Mc.I.table()), Equal.sym(U32, img.up(U32.to_nat(t), Mc.I.table()), U32.add(Mc.I.table(), t), ec)),
    Equal.trans(U32, Hp.Fd(2n, m, img.up(U32.to_nat(t), Mc.I.table())),
      Cr.Cir.Cell.get(2n, Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, Mc.Img.table([]), U32.to_nat(t)), Cr.Cir.Cell.zero())),
      Cr.Cir.Cell.get(2n, Hs.Tbl.cell(t)), g2,
      Equal.cong(Cr.Cir.Cell, U32, cell => Cr.Cir.Cell.get(2n, cell),
        Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, Mc.Img.table([]), U32.to_nat(t)), Cr.Cir.Cell.zero()),
        Hs.Tbl.cell(t), Equal.sym(Cr.Cir.Cell, Hs.Tbl.cell(t), Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, Mc.Img.table([]), U32.to_nat(t)), Cr.Cir.Cell.zero()), ecell))))
  +e3 = Equal.trans(U32, Hp.Fd(3n, m, U32.add(Mc.I.table(), t)), Hp.Fd(3n, m, img.up(U32.to_nat(t), Mc.I.table())),
    Cr.Cir.Cell.get(3n, Hs.Tbl.cell(t)),
    Equal.cong(U32, U32, z => Hp.Fd(3n, m, z), U32.add(Mc.I.table(), t), img.up(U32.to_nat(t), Mc.I.table()), Equal.sym(U32, img.up(U32.to_nat(t), Mc.I.table()), U32.add(Mc.I.table(), t), ec)),
    Equal.trans(U32, Hp.Fd(3n, m, img.up(U32.to_nat(t), Mc.I.table())),
      Cr.Cir.Cell.get(3n, Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, Mc.Img.table([]), U32.to_nat(t)), Cr.Cir.Cell.zero())),
      Cr.Cir.Cell.get(3n, Hs.Tbl.cell(t)), g3,
      Equal.cong(Cr.Cir.Cell, U32, cell => Cr.Cir.Cell.get(3n, cell),
        Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, Mc.Img.table([]), U32.to_nat(t)), Cr.Cir.Cell.zero()),
        Hs.Tbl.cell(t), Equal.sym(Cr.Cir.Cell, Hs.Tbl.cell(t), Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, Mc.Img.table([]), U32.to_nat(t)), Cr.Cir.Cell.zero()), ecell))))
  +e4 = Equal.trans(U32, Hp.Fd(4n, m, U32.add(Mc.I.table(), t)), Hp.Fd(4n, m, img.up(U32.to_nat(t), Mc.I.table())),
    Cr.Cir.Cell.get(4n, Hs.Tbl.cell(t)),
    Equal.cong(U32, U32, z => Hp.Fd(4n, m, z), U32.add(Mc.I.table(), t), img.up(U32.to_nat(t), Mc.I.table()), Equal.sym(U32, img.up(U32.to_nat(t), Mc.I.table()), U32.add(Mc.I.table(), t), ec)),
    Equal.trans(U32, Hp.Fd(4n, m, img.up(U32.to_nat(t), Mc.I.table())),
      Cr.Cir.Cell.get(4n, Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, Mc.Img.table([]), U32.to_nat(t)), Cr.Cir.Cell.zero())),
      Cr.Cir.Cell.get(4n, Hs.Tbl.cell(t)), g4,
      Equal.cong(Cr.Cir.Cell, U32, cell => Cr.Cir.Cell.get(4n, cell),
        Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, Mc.Img.table([]), U32.to_nat(t)), Cr.Cir.Cell.zero()),
        Hs.Tbl.cell(t), Equal.sym(Cr.Cir.Cell, Hs.Tbl.cell(t), Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, Mc.Img.table([]), U32.to_nat(t)), Cr.Cir.Cell.zero()), ecell))))
  img.table.fin(m, t, ht, e2, e3, e4)

def I.img.table(x, m, t, h, ht):
  +htbl = img.bool.and4_3(U32.is_le(290, Hp.Cx.im(x)), Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m),
    Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), Hp.ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.book()), h)
  +hn = img.u32.lt_le(t, 19, ht)
  img.table.of(m, t, ht, img.table.get(Mc.Img.table([]), U32.to_nat(t), m, Mc.I.table(), htbl, hn))

# Proof of img.ref
# ----------------

def img.ref.go(dl: List<&2, Bk.Def>, +x: Hp.Cx, +m: Cr.Cir.Cells, +k: List<&2, Word(8n)>, +at: U32,
  +hb: {Hp.ImgOK.bodies(dl, U32.to_nat(Hp.Cx.im(x)), x, m, at) == True{} : Bool}) ->
  {I.ImgOK.ref.of(El.Book.get(dl, k), x, m, Mc.Img.ref(Mc.Img.defs(dl, at), k)) == True{} : Bool}:
  match dl:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +ty, +v, +dt}, +rest}:
      +g = U32.to_nat(Hp.Cx.im(x))
      K.bool.case(Sd.Name.is_eq(n, k),
        {I.ImgOK.ref.of(El.Book.get(Con{Bk.Def{n, ty, v, dt}, rest}, k), x, m,
          Mc.Img.ref(Mc.Img.defs(Con{Bk.Def{n, ty, v, dt}, rest}, at), k)) == True{} : Bool},
        heq =>
          %Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, heq) :
            {I.ImgOK.ref.of(Bool.pick(Maybe<Bk.Def>, _, Some{Bk.Def{n, ty, v, dt}}, El.Book.get(rest, k)), x, m,
              Mc.Img.ref.if(_, at, u => Mc.Img.ref(Mc.Img.defs(rest, U32.add(at, Mc.Img.size(v))), k))) == True{} : Bool}
          +hnz = img.bool.and4_1(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)), Hp.ImgOK.at(g, x, m, at, v),
            Hp.ImgOK.bodies(rest, g, x, m, U32.add(at, Mc.Img.size(v))), hb)
          +hle = img.bool.and4_2(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)), Hp.ImgOK.at(g, x, m, at, v),
            Hp.ImgOK.bodies(rest, g, x, m, U32.add(at, Mc.Img.size(v))), hb)
          +hat = img.bool.and4_3(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)), Hp.ImgOK.at(g, x, m, at, v),
            Hp.ImgOK.bodies(rest, g, x, m, U32.add(at, Mc.Img.size(v))), hb)
          +hst = img.bool.and3_1(Hp.Fl(m, at, Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, m, at, 0n), v),
            Hp.ImgOK.within(Hp.V.cells(g, m, at), x), hat)
          +hvi = img.bool.and3_2(Hp.Fl(m, at, Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, m, at, 0n), v),
            Hp.ImgOK.within(Hp.V.cells(g, m, at), x), hat)
          +hwi = img.bool.and3_3(Hp.Fl(m, at, Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, m, at, 0n), v),
            Hp.ImgOK.within(Hp.V.cells(g, m, at), x), hat)
          img.bool.and3_i(Hp.V.img(x, m, at), Hp.V.is(Hp.V.tm(g, x, m, at, 0n), v),
            Hp.ImgOK.within(Hp.V.cells(g, m, at), x),
            img.bool.and3_i(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)), Hp.Fl(m, at, Mc.F.static()), hnz, hle, hst),
            hvi, hwi),
        hne =>
          %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, hne) :
            {I.ImgOK.ref.of(Bool.pick(Maybe<Bk.Def>, _, Some{Bk.Def{n, ty, v, dt}}, El.Book.get(rest, k)), x, m,
              Mc.Img.ref.if(_, at, u => Mc.Img.ref(Mc.Img.defs(rest, U32.add(at, Mc.Img.size(v))), k))) == True{} : Bool}
          img.ref.go(rest, x, m, k, U32.add(at, Mc.Img.size(v)),
            img.bool.and4_4(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)), Hp.ImgOK.at(g, x, m, at, v),
              Hp.ImgOK.bodies(rest, g, x, m, U32.add(at, Mc.Img.size(v))), hb)))

def I.img.ref(x, m, k, h):
  img.ref.go(Hp.Cx.ds(x), x, m, k, Mc.I.book(),
    img.bool.and4_4(U32.is_le(290, Hp.Cx.im(x)), Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m),
      Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()),
      Hp.ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.book()), h))

# Proof of img.frame
# ------------------

def img.agree.go.get(n: Nat, +c: U32, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +d: U32,
  +ha: {I.ImgOK.agree.go(n, c, m, m2) == True{} : Bool},
  hlo: N.Le(U32.to_nat(c), U32.to_nat(d)), hhi: N.Le(1n+U32.to_nat(d), Nat.add(U32.to_nat(c), n))) ->
  {Hp.V.same(m, m2, d) == True{} : Bool}:
  match n:
    case 0n:
      +hbad = {(%N.add_zero(U32.to_nat(c)) : N.Le(1n+U32.to_nat(d), _); hhi) : N.Le(1n+U32.to_nat(d), U32.to_nat(c))}
      Empty.absurd({Hp.V.same(m, m2, d) == True{} : Bool},
        N.not_succ_le(U32.to_nat(d), N.le_trans(1n+U32.to_nat(d), U32.to_nat(c), U32.to_nat(d), hbad, hlo)))
    case 1n+j:
      K.bool.case(U32.is_eq(c, d), {Hp.V.same(m, m2, d) == True{} : Bool},
        heq =>
          +ecd = img.u32.eq_ok(c, d, heq)
          %ecd : {Hp.V.same(m, m2, _) == True{} : Bool}
          K.bool.and_l(Hp.V.same(m, m2, c), I.ImgOK.agree.go(j, U32.inc(c), m, m2), ha),
        hne =>
          +hlt = img.u32.le_ne_lt(c, d, hlo, hne)
          +einc = img.u32.inc_nat(c, d, hlt)
          +hlo2 = {(%Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc) : N.Le(_, U32.to_nat(d)); hlt) : N.Le(U32.to_nat(U32.inc(c)), U32.to_nat(d))}
          +hhi1 = {(%N.add_succ_r(U32.to_nat(c), j) : N.Le(1n+U32.to_nat(d), _); hhi) : N.Le(1n+U32.to_nat(d), 1n+Nat.add(U32.to_nat(c), j))}
          +hhi2 = {(%Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc) : N.Le(1n+U32.to_nat(d), Nat.add(_, j)); hhi1) : N.Le(1n+U32.to_nat(d), Nat.add(U32.to_nat(U32.inc(c)), j))}
          img.agree.go.get(j, U32.inc(c), m, m2, d,
            K.bool.and_r(Hp.V.same(m, m2, c), I.ImgOK.agree.go(j, U32.inc(c), m, m2), ha), hlo2, hhi2))

def img.frame.same.lo(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha1: {I.ImgOK.agree.go(15n, 1, m, m2) == True{} : Bool},
  h1: N.Le(1n, U32.to_nat(c)), h15: N.Le(U32.to_nat(c), 15n)) -> {Hp.V.same(m, m2, c) == True{} : Bool}:
  img.agree.go.get(15n, 1, m, m2, c, ha1, h1, h15)

def img.frame.same.hi(+im: U32, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  h290: N.Le(290n, U32.to_nat(im)),
  +ha2: {I.ImgOK.agree.go(Nat.sub(U32.to_nat(im), 271n), Mc.I.table(), m, m2) == True{} : Bool},
  h272: N.Le(272n, U32.to_nat(c)), him: N.Le(U32.to_nat(c), U32.to_nat(im))) -> {Hp.V.same(m, m2, c) == True{} : Bool}:
  +h271 = N.le_trans(271n, 290n, U32.to_nat(im), Unit{}, h290)
  +esum = Equal.cong(Nat, Nat, z => 1n+z, Nat.add(271n, Nat.sub(U32.to_nat(im), 271n)), U32.to_nat(im),
    img.nat.add_sub(U32.to_nat(im), 271n, h271))
  img.agree.go.get(Nat.sub(U32.to_nat(im), 271n), Mc.I.table(), m, m2, c, ha2, h272,
    (%Equal.sym(Nat, Nat.add(272n, Nat.sub(U32.to_nat(im), 271n)), 1n+U32.to_nat(im), esum) : N.Le(1n+U32.to_nat(c), _); him))

def img.frame.same.in(+x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  h290: N.Le(290n, U32.to_nat(Hp.Cx.im(x))),
  +ha1: {I.ImgOK.agree.go(15n, 1, m, m2) == True{} : Bool},
  +ha2: {I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m, m2) == True{} : Bool},
  +hin: {Hp.ImgOK.in(x, c) == True{} : Bool}) -> {Hp.V.same(m, m2, c) == True{} : Bool}:
  K.bool.case(U32.is_le(1, c) && U32.is_le(c, 15), {Hp.V.same(m, m2, c) == True{} : Bool},
    hlo =>
      img.frame.same.lo(m, m2, c, ha1,
        img.u32.le_le(1, c, K.bool.and_l(U32.is_le(1, c), U32.is_le(c, 15), hlo)),
        img.u32.le_le(c, 15, K.bool.and_r(U32.is_le(1, c), U32.is_le(c, 15), hlo))),
    hnlo =>
      +hhi = (%hnlo : {Bool.or(_, Bool.and(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)))) == True{} : Bool}; hin)
      +h291 = img.u32.le_le(Mc.I.book(), c, K.bool.and_l(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)), hhi))
      +him = img.u32.le_le(c, Hp.Cx.im(x), K.bool.and_r(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)), hhi))
      img.frame.same.hi(Hp.Cx.im(x), m, m2, c, h290, ha2, N.le_trans(272n, 291n, U32.to_nat(c), Unit{}, h291), him))

def img.frame.agree(cs: List<&2, U32>, +x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  h290: N.Le(290n, U32.to_nat(Hp.Cx.im(x))),
  +ha1: {I.ImgOK.agree.go(15n, 1, m, m2) == True{} : Bool},
  +ha2: {I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m, m2) == True{} : Bool},
  +hw: {Hp.ImgOK.within(cs, x) == True{} : Bool}) -> {Hp.Agree(cs, m, m2) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2),
        img.frame.same.in(x, m, m2, c, h290, ha1, ha2, K.bool.and_l(Hp.ImgOK.in(x, c), Hp.ImgOK.within(rest, x), hw)),
        img.frame.agree(rest, x, m, m2, h290, ha1, ha2, K.bool.and_r(Hp.ImgOK.in(x, c), Hp.ImgOK.within(rest, x), hw)))

def img.agree.append_l(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {Hp.Agree(List.append(&2, U32, xs, ys), m, m2) == True{} : Bool}) -> {Hp.Agree(xs, m, m2) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2),
        K.bool.and_l(Hp.V.same(m, m2, c), Hp.Agree(List.append(&2, U32, rest, ys), m, m2), h),
        img.agree.append_l(rest, ys, m, m2,
          K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(List.append(&2, U32, rest, ys), m, m2), h)))

def img.agree.append_r(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {Hp.Agree(List.append(&2, U32, xs, ys), m, m2) == True{} : Bool}) -> {Hp.Agree(ys, m, m2) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      img.agree.append_r(rest, ys, m, m2,
        K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(List.append(&2, U32, rest, ys), m, m2), h))

def img.agree.app_l(+b: U32, +xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +hz: {U32.is_zero(b) == False{} : Bool}, +h: {Hp.Agree(Hp.V.app(b, xs, ys), m, m2) == True{} : Bool}) ->
  {Hp.Agree(xs, m, m2) == True{} : Bool}:
  img.agree.append_l(xs, ys, m, m2,
    (%hz : {Hp.Agree(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), m, m2) == True{} : Bool}; h))

def img.agree.app_r(+b: U32, +xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {Hp.Agree(Hp.V.app(b, xs, ys), m, m2) == True{} : Bool}) -> {Hp.Agree(ys, m, m2) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {Hp.Agree(ys, m, m2) == True{} : Bool},
    ht => (%ht : {Hp.Agree(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), m, m2) == True{} : Bool}; h),
    hf => img.agree.append_r(xs, ys, m, m2,
      (%hf : {Hp.Agree(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), m, m2) == True{} : Bool}; h)))

def img.frame.app(+b: U32, +xs2: List<&2, U32>, +xs1: List<&2, U32>, +ys2: List<&2, U32>, +ys1: List<&2, U32>,
  +ey: {ys2 == ys1 : List<&2, U32>}, ex: @+hz: {U32.is_zero(b) == False{} : Bool} -> {xs2 == xs1 : List<&2, U32>}) ->
  {Hp.V.app(b, xs2, ys2) == Hp.V.app(b, xs1, ys1) : List<&2, U32>}:
  K.bool.case(U32.is_zero(b), {Hp.V.app(b, xs2, ys2) == Hp.V.app(b, xs1, ys1) : List<&2, U32>},
    ht =>
      %Equal.sym(Bool, U32.is_zero(b), True{}, ht) : {Bool.pick(List<&2, U32>, _, ys2, List.append(&2, U32, xs2, ys2)) == Bool.pick(List<&2, U32>, _, ys1, List.append(&2, U32, xs1, ys1)) : List<&2, U32>}
      ey,
    hf =>
      %Equal.sym(Bool, U32.is_zero(b), False{}, hf) : {Bool.pick(List<&2, U32>, _, ys2, List.append(&2, U32, xs2, ys2)) == Bool.pick(List<&2, U32>, _, ys1, List.append(&2, U32, xs1, ys1)) : List<&2, U32>}
      %ex(hf) : {List.append(&2, U32, xs2, ys2) == List.append(&2, U32, _, ys1) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, xs2, z), ys2, ys1, ey))

def img.frame.mask(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +e0: {Hp.Fd(0n, m2, c) == Hp.Fd(0n, m, c) : U32}) ->
  {Hp.V.mask(m2, c) == Hp.V.mask(m, c) : U32}:
  Equal.cong(U32, U32, w => Bool.pick(U32, U32.is_ne(U32.and(w, Mc.F.build()), 0),
      U32.and(Hs.Tbl.mask(U32.and(w, 63)), U32.not(U32.shrn(U32.and(w, 57344), 13n))), Hs.Tbl.mask(U32.and(w, 63))),
    Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0)

def img.frame.cells(g: Nat, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {Hp.Agree(Hp.V.cells(g, m, c), m, m2) == True{} : Bool}) ->
  {Hp.V.cells(g, m2, c) == Hp.V.cells(g, m, c) : List<&2, U32>}:
  match g:
    case 0n:
      {==}
    case 1n++f:
      +mk = Hp.V.mask(m, c)
      +mk2 = Hp.V.mask(m2, c)
      +t4 = Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])
      +t3 = Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), t4)
      +t2 = Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), t3)
      +hsame = K.bool.and_l(Hp.V.same(m, m2, c), Hp.Agree(t2, m, m2), ha)
      +ha2 = K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(t2, m, m2), ha)
      +ha3 = img.agree.app_r(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), t3, m, m2, ha2)
      +ha4 = img.agree.app_r(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), t4, m, m2, ha3)
      +e0 = img.same.f0(m, m2, c, hsame)
      +emk = img.frame.mask(m, m2, c, e0)
      +e2 = img.same.f2(m, m2, c, hsame)
      +e3 = img.same.f3(m, m2, c, hsame)
      +e4 = img.same.f4(m, m2, c, hsame)
      +r4 = img.frame.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, c)), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], [], {==},
        hz => Equal.trans(List<&2, U32>, Hp.V.cells(f, m2, Hp.Fd(4n, m2, c)), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), Hp.V.cells(f, m, Hp.Fd(4n, m, c)),
          Equal.cong(U32, List<&2, U32>, z => Hp.V.cells(f, m2, z), Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c), e4),
          img.frame.cells(f, m, m2, Hp.Fd(4n, m, c), img.agree.app_l(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], m, m2, hz, ha4))))
      +r3 = img.frame.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
        Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, c)), []), t4, r4,
        hz => Equal.trans(List<&2, U32>, Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Equal.cong(U32, List<&2, U32>, z => Hp.V.cells(f, m2, z), Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), e3),
          img.frame.cells(f, m, m2, Hp.Fd(3n, m, c), img.agree.app_l(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), t4, m, m2, hz, ha3))))
      +r2 = img.frame.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m2, c)), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, c)), [])), t3, r3,
        hz => Equal.trans(List<&2, U32>, Hp.V.cells(f, m2, Hp.Fd(2n, m2, c)), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Equal.cong(U32, List<&2, U32>, z => Hp.V.cells(f, m2, z), Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), e2),
          img.frame.cells(f, m, m2, Hp.Fd(2n, m, c), img.agree.app_l(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), t3, m, m2, hz, ha2))))
      %Equal.sym(U32, mk2, mk, emk) :
        {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m2, c)),
          Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)),
            Hp.V.app(U32.and(_, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, c)), [])))} == Con{c, t2} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m2, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)),
            Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, c)), []))), t2, r2)

def img.frame.agree_head(g: Nat, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  h1: N.Le(1n, g), +ha: {Hp.Agree(Hp.V.cells(g, m, c), m, m2) == True{} : Bool}) ->
  {Hp.V.same(m, m2, c) == True{} : Bool}:
  match g:
    case 0n:
      Empty.absurd({Hp.V.same(m, m2, c) == True{} : Bool}, h1)
    case 1n++f:
      +mk = Hp.V.mask(m, c)
      +tl = Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))
      K.bool.and_l(Hp.V.same(m, m2, c), Hp.Agree(tl, m, m2), ha)

def img.frame.at(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  h290: N.Le(290n, U32.to_nat(Hp.Cx.im(x))), hg: N.Le(1n, g),
  +ha1: {I.ImgOK.agree.go(15n, 1, m, m2) == True{} : Bool},
  +ha2: {I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m, m2) == True{} : Bool},
  +hat: {Hp.ImgOK.at(g, x, m, c, t) == True{} : Bool}) -> {Hp.ImgOK.at(g, x, m2, c, t) == True{} : Bool}:
  +hst = img.bool.and3_1(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, m, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(g, m, c), x), hat)
  +hvi = img.bool.and3_2(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, m, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(g, m, c), x), hat)
  +hwi = img.bool.and3_3(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, m, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(g, m, c), x), hat)
  +hag = img.frame.agree(Hp.V.cells(g, m, c), x, m, m2, h290, ha1, ha2, hwi)
  +e0 = img.same.f0(m, m2, c, img.frame.agree_head(g, m, m2, c, hg, hag))
  +hst2 = Equal.trans(Bool, Hp.Fl(m2, c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), True{},
    Equal.cong(U32, Bool, w => U32.is_ne(U32.and(w, Mc.F.static()), 0), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0), hst)
  +etm = Hp.view.frame(g, x, m, m2, c, 0n, hag)
  +hvi2 = Equal.trans(Bool, Hp.V.is(Hp.V.tm(g, x, m2, c, 0n), t), Hp.V.is(Hp.V.tm(g, x, m, c, 0n), t), True{},
    Equal.cong(Maybe<&2, Bk.Term>, Bool, r => Hp.V.is(r, t), Hp.V.tm(g, x, m2, c, 0n), Hp.V.tm(g, x, m, c, 0n), etm), hvi)
  +ecells = img.frame.cells(g, m, m2, c, hag)
  +hwi2 = Equal.trans(Bool, Hp.ImgOK.within(Hp.V.cells(g, m2, c), x), Hp.ImgOK.within(Hp.V.cells(g, m, c), x), True{},
    Equal.cong(List<&2, U32>, Bool, cs => Hp.ImgOK.within(cs, x), Hp.V.cells(g, m2, c), Hp.V.cells(g, m, c), ecells), hwi)
  img.bool.and3_i(Hp.Fl(m2, c, Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, m2, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(g, m2, c), x), hst2, hvi2, hwi2)

def img.frame.lab(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +i: U32, +k: List<&2, Word(8n)>,
  h290: N.Le(290n, U32.to_nat(Hp.Cx.im(x))), hg: N.Le(1n, g),
  h1: N.Le(1n, U32.to_nat(Mc.I.lab(i))), h15: N.Le(U32.to_nat(Mc.I.lab(i)), 15n),
  +ha1: {I.ImgOK.agree.go(15n, 1, m, m2) == True{} : Bool},
  +ha2: {I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m, m2) == True{} : Bool},
  +hl: {Hp.ImgOK.lab(g, x, m, i, k) == True{} : Bool}) -> {Hp.ImgOK.lab(g, x, m2, i, k) == True{} : Bool}:
  +hf2 = K.bool.and_l(U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(i)), i), Hp.ImgOK.at(g, x, m, Mc.I.lab(i), Bk.Term.Lab{k}), hl)
  +hat = K.bool.and_r(U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(i)), i), Hp.ImgOK.at(g, x, m, Mc.I.lab(i), Bk.Term.Lab{k}), hl)
  +e2 = img.same.f2(m, m2, Mc.I.lab(i), img.frame.same.lo(m, m2, Mc.I.lab(i), ha1, h1, h15))
  +hf2_2 = Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, m2, Mc.I.lab(i)), i), U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(i)), i), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, i), Hp.Fd(2n, m2, Mc.I.lab(i)), Hp.Fd(2n, m, Mc.I.lab(i)), e2), hf2)
  K.bool.and_i(U32.is_eq(Hp.Fd(2n, m2, Mc.I.lab(i)), i), Hp.ImgOK.at(g, x, m2, Mc.I.lab(i), Bk.Term.Lab{k}),
    hf2_2, img.frame.at(g, x, m, m2, Mc.I.lab(i), Bk.Term.Lab{k}, h290, hg, ha1, ha2, hat))

def img.frame.fixed(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  h290: N.Le(290n, U32.to_nat(Hp.Cx.im(x))), hg: N.Le(1n, g),
  +ha1: {I.ImgOK.agree.go(15n, 1, m, m2) == True{} : Bool},
  +ha2: {I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m, m2) == True{} : Bool},
  +hf: {Hp.ImgOK.fixed(g, x, m) == True{} : Bool}) -> {Hp.ImgOK.fixed(g, x, m2) == True{} : Bool}:
  +p1 = Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit())
  +p2 = p1 && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil())
  +p3 = p2 && Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con())
  +p4 = p3 && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil())
  +p5 = p4 && Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon())
  +p6 = p5 && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true())
  +p7 = p6 && Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false())
  +p8 = p7 && Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{}))
  +p9 = p8 && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{}))
  +p10 = p9 && Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{}))
  +p11 = p10 && Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([]))
  +p12 = p11 && Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{}))
  +p13 = p12 && Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{}))
  +p14 = p13 && Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{}))
  +h14 = K.bool.and_l(p14, Hp.ImgOK.at(g, x, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +h13 = K.bool.and_l(p13, Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h14)
  +h12 = K.bool.and_l(p12, Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})), h13)
  +h11 = K.bool.and_l(p11, Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})), h12)
  +h10 = K.bool.and_l(p10, Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])), h11)
  +h9 = K.bool.and_l(p9, Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), h10)
  +h8 = K.bool.and_l(p8, Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), h9)
  +h7 = K.bool.and_l(p7, Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), h8)
  +h6 = K.bool.and_l(p6, Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()), h7)
  +h5 = K.bool.and_l(p5, Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()), h6)
  +h4 = K.bool.and_l(p4, Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()), h5)
  +h3 = K.bool.and_l(p3, Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()), h4)
  +h2 = K.bool.and_l(p2, Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()), h3)
  +h1 = K.bool.and_l(p1, Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()), h2)
  +q1 = Hp.ImgOK.lab(g, x, m2, Mc.N.unit(), Pg.Program.name.unit())
  +q2 = q1 && Hp.ImgOK.lab(g, x, m2, Mc.N.nil(), Pg.Program.name.nil())
  +q3 = q2 && Hp.ImgOK.lab(g, x, m2, Mc.N.con(), Pg.Program.name.con())
  +q4 = q3 && Hp.ImgOK.lab(g, x, m2, Mc.N.wnil(), Pg.Program.name.wnil())
  +q5 = q4 && Hp.ImgOK.lab(g, x, m2, Mc.N.wcon(), Pg.Program.name.wcon())
  +q6 = q5 && Hp.ImgOK.lab(g, x, m2, Mc.N.true(), Pg.Program.name.true())
  +q7 = q6 && Hp.ImgOK.lab(g, x, m2, Mc.N.false(), Pg.Program.name.false())
  +q8 = q7 && Hp.ImgOK.lab(g, x, m2, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{}))
  +q9 = q8 && Hp.ImgOK.lab(g, x, m2, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{}))
  +q10 = q9 && Hp.ImgOK.lab(g, x, m2, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{}))
  +q11 = q10 && Hp.ImgOK.at(g, x, m2, Mc.I.nil(), Pg.Program.bytes([]))
  +q12 = q11 && Hp.ImgOK.at(g, x, m2, Mc.I.true(), Pg.Program.bit(True{}))
  +q13 = q12 && Hp.ImgOK.at(g, x, m2, Mc.I.false(), Pg.Program.bit(False{}))
  +q14 = q13 && Hp.ImgOK.at(g, x, m2, Mc.I.wnil(), Pg.Program.word(0n, WNil{}))
  +r1 = img.frame.lab(g, x, m, m2, Mc.N.unit(), Pg.Program.name.unit(), h290, hg, Unit{}, Unit{}, ha1, ha2, h1)
  +r2 = K.bool.and_i(q1, Hp.ImgOK.lab(g, x, m2, Mc.N.nil(), Pg.Program.name.nil()), r1,
    img.frame.lab(g, x, m, m2, Mc.N.nil(), Pg.Program.name.nil(), h290, hg, Unit{}, Unit{}, ha1, ha2,
      K.bool.and_r(p1, Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()), h2)))
  +r3 = K.bool.and_i(q2, Hp.ImgOK.lab(g, x, m2, Mc.N.con(), Pg.Program.name.con()), r2,
    img.frame.lab(g, x, m, m2, Mc.N.con(), Pg.Program.name.con(), h290, hg, Unit{}, Unit{}, ha1, ha2,
      K.bool.and_r(p2, Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()), h3)))
  +r4 = K.bool.and_i(q3, Hp.ImgOK.lab(g, x, m2, Mc.N.wnil(), Pg.Program.name.wnil()), r3,
    img.frame.lab(g, x, m, m2, Mc.N.wnil(), Pg.Program.name.wnil(), h290, hg, Unit{}, Unit{}, ha1, ha2,
      K.bool.and_r(p3, Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()), h4)))
  +r5 = K.bool.and_i(q4, Hp.ImgOK.lab(g, x, m2, Mc.N.wcon(), Pg.Program.name.wcon()), r4,
    img.frame.lab(g, x, m, m2, Mc.N.wcon(), Pg.Program.name.wcon(), h290, hg, Unit{}, Unit{}, ha1, ha2,
      K.bool.and_r(p4, Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()), h5)))
  +r6 = K.bool.and_i(q5, Hp.ImgOK.lab(g, x, m2, Mc.N.true(), Pg.Program.name.true()), r5,
    img.frame.lab(g, x, m, m2, Mc.N.true(), Pg.Program.name.true(), h290, hg, Unit{}, Unit{}, ha1, ha2,
      K.bool.and_r(p5, Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()), h6)))
  +r7 = K.bool.and_i(q6, Hp.ImgOK.lab(g, x, m2, Mc.N.false(), Pg.Program.name.false()), r6,
    img.frame.lab(g, x, m, m2, Mc.N.false(), Pg.Program.name.false(), h290, hg, Unit{}, Unit{}, ha1, ha2,
      K.bool.and_r(p6, Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()), h7)))
  +r8 = K.bool.and_i(q7, Hp.ImgOK.lab(g, x, m2, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), r7,
    img.frame.lab(g, x, m, m2, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{}), h290, hg, Unit{}, Unit{}, ha1, ha2,
      K.bool.and_r(p7, Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), h8)))
  +r9 = K.bool.and_i(q8, Hp.ImgOK.lab(g, x, m2, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), r8,
    img.frame.lab(g, x, m, m2, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{}), h290, hg, Unit{}, Unit{}, ha1, ha2,
      K.bool.and_r(p8, Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), h9)))
  +r10 = K.bool.and_i(q9, Hp.ImgOK.lab(g, x, m2, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), r9,
    img.frame.lab(g, x, m, m2, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{}), h290, hg, Unit{}, Unit{}, ha1, ha2,
      K.bool.and_r(p9, Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), h10)))
  +r11 = K.bool.and_i(q10, Hp.ImgOK.at(g, x, m2, Mc.I.nil(), Pg.Program.bytes([])), r10,
    img.frame.at(g, x, m, m2, Mc.I.nil(), Pg.Program.bytes([]), h290, hg, ha1, ha2,
      K.bool.and_r(p10, Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])), h11)))
  +r12 = K.bool.and_i(q11, Hp.ImgOK.at(g, x, m2, Mc.I.true(), Pg.Program.bit(True{})), r11,
    img.frame.at(g, x, m, m2, Mc.I.true(), Pg.Program.bit(True{}), h290, hg, ha1, ha2,
      K.bool.and_r(p11, Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})), h12)))
  +r13 = K.bool.and_i(q12, Hp.ImgOK.at(g, x, m2, Mc.I.false(), Pg.Program.bit(False{})), r12,
    img.frame.at(g, x, m, m2, Mc.I.false(), Pg.Program.bit(False{}), h290, hg, ha1, ha2,
      K.bool.and_r(p12, Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})), h13)))
  +r14 = K.bool.and_i(q13, Hp.ImgOK.at(g, x, m2, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), r13,
    img.frame.at(g, x, m, m2, Mc.I.wnil(), Pg.Program.word(0n, WNil{}), h290, hg, ha1, ha2,
      K.bool.and_r(p13, Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h14)))
  K.bool.and_i(q14, Hp.ImgOK.at(g, x, m2, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), r14,
    img.frame.at(g, x, m, m2, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}, h290, hg, ha1, ha2,
      K.bool.and_r(p14, Hp.ImgOK.at(g, x, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)))

def img.frame.table(cs: List<&2, Cr.Cir.Cell>, +im: U32, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +at: U32,
  h290: N.Le(290n, U32.to_nat(im)),
  +ha2: {I.ImgOK.agree.go(Nat.sub(U32.to_nat(im), 271n), Mc.I.table(), m, m2) == True{} : Bool},
  hlo: N.Le(272n, U32.to_nat(at)), hhi: N.Le(Nat.add(U32.to_nat(at), List.length(&2, Cr.Cir.Cell, cs)), 1n+U32.to_nat(im)),
  +ht: {Hp.ImgOK.table(cs, m, at) == True{} : Bool}) -> {Hp.ImgOK.table(cs, m2, at) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{Cr.Cir.Cell{_, _, a, b, d}, rest}:
      +hs = {(%N.add_succ_r(U32.to_nat(at), List.length(&2, Cr.Cir.Cell, rest)) : N.Le(_, 1n+U32.to_nat(im)); hhi) : N.Le(1n+Nat.add(U32.to_nat(at), List.length(&2, Cr.Cir.Cell, rest)), 1n+U32.to_nat(im))}
      +hat = img.nat.le_succ_inv(U32.to_nat(at), U32.to_nat(im),
        N.le_trans(1n+U32.to_nat(at), 1n+Nat.add(U32.to_nat(at), List.length(&2, Cr.Cir.Cell, rest)), 1n+U32.to_nat(im),
          N.le_add_r(U32.to_nat(at), List.length(&2, Cr.Cir.Cell, rest)), hs))
      +hsame = img.frame.same.hi(im, m, m2, at, h290, ha2, hlo, hat)
      +e2 = img.same.f2(m, m2, at, hsame)
      +e3 = img.same.f3(m, m2, at, hsame)
      +e4 = img.same.f4(m, m2, at, hsame)
      +q2 = Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, m2, at), a), U32.is_eq(Hp.Fd(2n, m, at), a), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, a), Hp.Fd(2n, m2, at), Hp.Fd(2n, m, at), e2),
        img.bool.and4_1(U32.is_eq(Hp.Fd(2n, m, at), a), U32.is_eq(Hp.Fd(3n, m, at), b), U32.is_eq(Hp.Fd(4n, m, at), d),
          Hp.ImgOK.table(rest, m, U32.inc(at)), ht))
      +q3 = Equal.trans(Bool, U32.is_eq(Hp.Fd(3n, m2, at), b), U32.is_eq(Hp.Fd(3n, m, at), b), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, b), Hp.Fd(3n, m2, at), Hp.Fd(3n, m, at), e3),
        img.bool.and4_2(U32.is_eq(Hp.Fd(2n, m, at), a), U32.is_eq(Hp.Fd(3n, m, at), b), U32.is_eq(Hp.Fd(4n, m, at), d),
          Hp.ImgOK.table(rest, m, U32.inc(at)), ht))
      +q4 = Equal.trans(Bool, U32.is_eq(Hp.Fd(4n, m2, at), d), U32.is_eq(Hp.Fd(4n, m, at), d), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, d), Hp.Fd(4n, m2, at), Hp.Fd(4n, m, at), e4),
        img.bool.and4_3(U32.is_eq(Hp.Fd(2n, m, at), a), U32.is_eq(Hp.Fd(3n, m, at), b), U32.is_eq(Hp.Fd(4n, m, at), d),
          Hp.ImgOK.table(rest, m, U32.inc(at)), ht))
      +htr = img.bool.and4_4(U32.is_eq(Hp.Fd(2n, m, at), a), U32.is_eq(Hp.Fd(3n, m, at), b), U32.is_eq(Hp.Fd(4n, m, at), d),
        Hp.ImgOK.table(rest, m, U32.inc(at)), ht)
      match rest:
        case Nil{}:
          img.bool.and4_i(U32.is_eq(Hp.Fd(2n, m2, at), a), U32.is_eq(Hp.Fd(3n, m2, at), b), U32.is_eq(Hp.Fd(4n, m2, at), d),
            True{}, q2, q3, q4, {==})
        case Con{c2, r2}:
          +h1 = {(%N.add_succ_r(U32.to_nat(at), List.length(&2, Cr.Cir.Cell, r2)) : N.Le(_, U32.to_nat(im));
            img.nat.le_succ_inv(Nat.add(U32.to_nat(at), 1n+List.length(&2, Cr.Cir.Cell, r2)), U32.to_nat(im), hs)) : N.Le(1n+Nat.add(U32.to_nat(at), List.length(&2, Cr.Cir.Cell, r2)), U32.to_nat(im))}
          +hatlt = N.le_trans(1n+U32.to_nat(at), 1n+Nat.add(U32.to_nat(at), List.length(&2, Cr.Cir.Cell, r2)), U32.to_nat(im),
            N.le_add_r(U32.to_nat(at), List.length(&2, Cr.Cir.Cell, r2)), h1)
          +einc = img.u32.inc_nat(at, im, hatlt)
          +hlo2 = {(%Equal.sym(Nat, U32.to_nat(U32.inc(at)), 1n+U32.to_nat(at), einc) : N.Le(272n, _); N.le_succ(272n, U32.to_nat(at), hlo)) : N.Le(272n, U32.to_nat(U32.inc(at)))}
          +hhi2 = {(%Equal.sym(Nat, U32.to_nat(U32.inc(at)), 1n+U32.to_nat(at), einc) : N.Le(Nat.add(_, 1n+List.length(&2, Cr.Cir.Cell, r2)), 1n+U32.to_nat(im)); hs) : N.Le(Nat.add(U32.to_nat(U32.inc(at)), 1n+List.length(&2, Cr.Cir.Cell, r2)), 1n+U32.to_nat(im))}
          img.bool.and4_i(U32.is_eq(Hp.Fd(2n, m2, at), a), U32.is_eq(Hp.Fd(3n, m2, at), b), U32.is_eq(Hp.Fd(4n, m2, at), d),
            Hp.ImgOK.table(Con{c2, r2}, m2, U32.inc(at)), q2, q3, q4,
            img.frame.table(Con{c2, r2}, im, m, m2, U32.inc(at), h290, ha2, hlo2, hhi2, htr))

def img.frame.bodies(dl: List<&2, Bk.Def>, +g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +at: U32,
  h290: N.Le(290n, U32.to_nat(Hp.Cx.im(x))), hg: N.Le(1n, g),
  +ha1: {I.ImgOK.agree.go(15n, 1, m, m2) == True{} : Bool},
  +ha2: {I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m, m2) == True{} : Bool},
  +hb: {Hp.ImgOK.bodies(dl, g, x, m, at) == True{} : Bool}) -> {Hp.ImgOK.bodies(dl, g, x, m2, at) == True{} : Bool}:
  match dl:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, _, +v, _}, rest}:
      img.bool.and4_i(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)), Hp.ImgOK.at(g, x, m2, at, v),
        Hp.ImgOK.bodies(rest, g, x, m2, U32.add(at, Mc.Img.size(v))),
        img.bool.and4_1(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)), Hp.ImgOK.at(g, x, m, at, v),
          Hp.ImgOK.bodies(rest, g, x, m, U32.add(at, Mc.Img.size(v))), hb),
        img.bool.and4_2(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)), Hp.ImgOK.at(g, x, m, at, v),
          Hp.ImgOK.bodies(rest, g, x, m, U32.add(at, Mc.Img.size(v))), hb),
        img.frame.at(g, x, m, m2, at, v, h290, hg, ha1, ha2,
          img.bool.and4_3(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)), Hp.ImgOK.at(g, x, m, at, v),
            Hp.ImgOK.bodies(rest, g, x, m, U32.add(at, Mc.Img.size(v))), hb)),
        img.frame.bodies(rest, g, x, m, m2, U32.add(at, Mc.Img.size(v)), h290, hg, ha1, ha2,
          img.bool.and4_4(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)), Hp.ImgOK.at(g, x, m, at, v),
            Hp.ImgOK.bodies(rest, g, x, m, U32.add(at, Mc.Img.size(v))), hb)))

def I.img.frame(x, m, m2, h, a):
  +im = Hp.Cx.im(x)
  +g = U32.to_nat(im)
  +h290b = img.bool.and4_1(U32.is_le(290, im), Hp.ImgOK.fixed(g, x, m),
    Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), Hp.ImgOK.bodies(Hp.Cx.ds(x), g, x, m, Mc.I.book()), h)
  +h290 = img.u32.le_le(290, im, h290b)
  +hg = N.le_trans(1n, 290n, g, Unit{}, h290)
  +hnlt = img.u32.nlt_of_le(im, 15, N.le_trans(15n, 290n, g, Unit{}, h290))
  +ha = {(%hnlt : {Bool.or(_, Bool.and(I.ImgOK.agree.go(15n, 1, m, m2), I.ImgOK.agree.go(Nat.sub(g, 271n), Mc.I.table(), m, m2))) == True{} : Bool}; a) : {Bool.and(I.ImgOK.agree.go(15n, 1, m, m2), I.ImgOK.agree.go(Nat.sub(g, 271n), Mc.I.table(), m, m2)) == True{} : Bool}}
  +ha1 = K.bool.and_l(I.ImgOK.agree.go(15n, 1, m, m2), I.ImgOK.agree.go(Nat.sub(g, 271n), Mc.I.table(), m, m2), ha)
  +ha2 = K.bool.and_r(I.ImgOK.agree.go(15n, 1, m, m2), I.ImgOK.agree.go(Nat.sub(g, 271n), Mc.I.table(), m, m2), ha)
  +hf = img.bool.and4_2(U32.is_le(290, im), Hp.ImgOK.fixed(g, x, m),
    Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), Hp.ImgOK.bodies(Hp.Cx.ds(x), g, x, m, Mc.I.book()), h)
  +ht = img.bool.and4_3(U32.is_le(290, im), Hp.ImgOK.fixed(g, x, m),
    Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), Hp.ImgOK.bodies(Hp.Cx.ds(x), g, x, m, Mc.I.book()), h)
  +hb = img.bool.and4_4(U32.is_le(290, im), Hp.ImgOK.fixed(g, x, m),
    Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), Hp.ImgOK.bodies(Hp.Cx.ds(x), g, x, m, Mc.I.book()), h)
  img.bool.and4_i(U32.is_le(290, im), Hp.ImgOK.fixed(g, x, m2),
    Hp.ImgOK.table(Mc.Img.table([]), m2, Mc.I.table()), Hp.ImgOK.bodies(Hp.Cx.ds(x), g, x, m2, Mc.I.book()),
    h290b,
    img.frame.fixed(g, x, m, m2, h290, hg, ha1, ha2, hf),
    img.frame.table(Mc.Img.table([]), im, m, m2, Mc.I.table(), h290, ha2, Unit{}, h290, ht),
    img.frame.bodies(Hp.Cx.ds(x), g, x, m, m2, Mc.I.book(), h290, hg, ha1, ha2, hb))

def I.img.start(p, ds, i, m, k, len, pg, lim, first, rd, small, s):
  ?TODO

# n registers of 0
def img.rep_len(n: Nat) -> {List.length(&2, U32, List.replicate(U32, n, 0)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+np:
      %img.rep_len(np) : {1n+List.length(&2, U32, List.replicate(U32, np, 0)) == 1n+_ : Nat}
      {==}

# each of them 0
def img.rep_get(n: Nat, q: Nat, +h: {Nat.is_lt(q, n) == True{} : Bool}) ->
  {List.get(&2, U32, List.replicate(U32, n, 0), q) == Some{0} : Maybe<&2, U32>}:
  match n q:
    case 0n 0n:
      K.bool.ff({List.get(&2, U32, List.replicate(U32, 0n, 0), 0n) == Some{0} : Maybe<&2, U32>}, h)
    case 0n 1n+qp:
      K.bool.ff({List.get(&2, U32, List.replicate(U32, 0n, 0), 1n+qp) == Some{0} : Maybe<&2, U32>}, h)
    case 1n+np 0n:
      {==}
    case 1n+np 1n+qp:
      img.rep_get(np, qp, h)

def I.st0.nregs(n, cells, first, k, p, lim, i):
  img.rep_len(n)

def I.st0.reg(n, cells, first, k, p, lim, i, q, hq):
  img.rep_get(n, q, hq)
