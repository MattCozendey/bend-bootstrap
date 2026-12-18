# compiler: layer B3, the proofs of image/spec.bend
# =================================================
#
# One def per law (the image at the start (port img_ok, image_*,
# first_cell_past_table and read_var_bound from 4ebef88), its frame, table and
# Refs).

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
import ../canon/spec.bend as C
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

def img.bool.and5_1(+a: Bool, +b: Bool, +c: Bool, +d: Bool, -e: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e) == True{} : Bool}) -> {a == True{} : Bool}:
  img.bool.and4_1(a, b, c, d, K.bool.and_l(Bool.and(Bool.and(Bool.and(a, b), c), d), e, h))

def img.bool.and5_2(+a: Bool, +b: Bool, +c: Bool, +d: Bool, -e: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e) == True{} : Bool}) -> {b == True{} : Bool}:
  img.bool.and4_2(a, b, c, d, K.bool.and_l(Bool.and(Bool.and(Bool.and(a, b), c), d), e, h))

def img.bool.and5_3(+a: Bool, +b: Bool, +c: Bool, +d: Bool, -e: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e) == True{} : Bool}) -> {c == True{} : Bool}:
  img.bool.and4_3(a, b, c, d, K.bool.and_l(Bool.and(Bool.and(Bool.and(a, b), c), d), e, h))

def img.bool.and5_4(+a: Bool, +b: Bool, +c: Bool, +d: Bool, -e: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e) == True{} : Bool}) -> {d == True{} : Bool}:
  img.bool.and4_4(a, b, c, d, K.bool.and_l(Bool.and(Bool.and(Bool.and(a, b), c), d), e, h))

def img.bool.and5_5(+a: Bool, +b: Bool, +c: Bool, +d: Bool, -e: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e) == True{} : Bool}) -> {e == True{} : Bool}:
  K.bool.and_r(Bool.and(Bool.and(Bool.and(a, b), c), d), e, h)

def img.bool.and5_i(+a: Bool, +b: Bool, +c: Bool, +d: Bool, -e: Bool,
  +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}, +hc: {c == True{} : Bool},
  +hd: {d == True{} : Bool}, +he: {e == True{} : Bool}) ->
  {Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e) == True{} : Bool}:
  K.bool.and_i(Bool.and(Bool.and(Bool.and(a, b), c), d), e, img.bool.and4_i(a, b, c, d, ha, hb, hc, hd), he)

def img.bool.beq_refl(a: Bool) -> {Hp.V.beq(a, a) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def img.nat.le_succ_inv(a: Nat, b: Nat, h: N.Le(1n+a, 1n+b)) -> N.Le(a, b):
  h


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


def img.nat.le_of_t(a: Nat, b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> N.Le(a, b):
  match a b:
    case 0n 0n:
      Unit{}
    case 0n 1n+_:
      Unit{}
    case 1n+ap 0n:
      K.bool.ff(N.Le(1n+ap, 0n), h)
    case 1n+ap 1n+bp:
      img.nat.le_of_t(ap, bp, h)

def img.nat.le_of_f(a: Nat, b: Nat, +h: {Nat.is_le(a, b) == False{} : Bool}) -> N.Le(1n+b, a):
  match a b:
    case 0n 0n:
      K.bool.tf(N.Le(1n, 0n), h)
    case 0n 1n+bp:
      K.bool.tf(N.Le(2n+bp, 0n), h)
    case 1n+ap 0n:
      N.le_zero(ap)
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

def img.u32.inc_nat(+a: U32, +M: U32, h: N.Le(1n+U32.to_nat(a), U32.to_nat(M))) -> {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  PI.U32.inc_nat(a, Equal.sym(Bool, U32.is_zero(U32.inc(a)), False{}, MO.nz(a, M, h)))

def img.u32.from_to(+a: U32) -> {U32.from_nat(U32.to_nat(a)) == a : U32}:
  img.u32.to_nat_inj(U32.from_nat(U32.to_nat(a)), a, MO.tofrom(U32.to_nat(a), a, N.le_refl(U32.to_nat(a))))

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
    case 1n+(+p):
      Equal.trans(U32, img.up(p, U32.inc(at)), U32.add(U32.inc(at), U32.from_nat(p)), U32.add(at, U32.inc(U32.from_nat(p))),
        img.up_add(p, U32.inc(at)), img.u32.add_inc_swap(at, U32.from_nat(p)))

def img.same.refl(+m: Cr.Cir.Cells, +c: U32) -> {Hp.V.same(m, m, c) == True{} : Bool}:
  img.bool.and3_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
    U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)),
    img.u32.eq_refl(Hp.Fd(0n, m, c)), img.u32.eq_refl(Hp.Fd(2n, m, c)), img.u32.eq_refl(Hp.Fd(3n, m, c)))

def img.same.of_cell(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +e: {Cr.Cir.Cells.get(m2, c) == Cr.Cir.Cells.get(m, c) : Cr.Cir.Cell}) -> {Hp.V.same(m, m2, c) == True{} : Bool}:
  %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), e) :
    {Bool.and(Bool.and(U32.is_eq(Cr.Cir.Cell.get(0n, _), Hp.Fd(0n, m, c)),
      U32.is_eq(Cr.Cir.Cell.get(2n, _), Hp.Fd(2n, m, c))),
      U32.is_eq(Cr.Cir.Cell.get(3n, _), Hp.Fd(3n, m, c))) == True{} : Bool}
  img.same.refl(m, c)

def img.same.f0(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(0n, m2, c) == Hp.Fd(0n, m, c) : U32}:
  img.u32.eq_ok(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c),
    img.bool.and3_1(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
      U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), h))

def img.same.f2(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(2n, m2, c) == Hp.Fd(2n, m, c) : U32}:
  img.u32.eq_ok(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c),
    img.bool.and3_2(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
      U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), h))

def img.same.f3(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32}:
  img.u32.eq_ok(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c),
    img.bool.and3_3(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
      U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), h))

# Proofs of img.put and img.store
# -------------------------------

def img.cell.ne(+m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell, +c: U32, +hne: {U32.is_eq(o, c) == False{} : Bool}) ->
  {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), c) == Cr.Cir.Cells.get(m, c) : Cr.Cir.Cell}:
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), c),
    Bool.pick(Cr.Cir.Cell, U32.is_eq(o, c), v, Cr.Cir.Cells.get(m, c)), Cr.Cir.Cells.get(m, c),
    Lg.cells.get_set(m, o, v, c),
    Equal.cong(Bool, Cr.Cir.Cell, b => Bool.pick(Cr.Cir.Cell, b, v, Cr.Cir.Cells.get(m, c)), U32.is_eq(o, c), False{}, hne))

def img.same.ne(+m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell, +c: U32, +hne: {U32.is_eq(o, c) == False{} : Bool}) ->
  {Hp.V.same(m, Cr.Cir.Cells.set(m, o, v), c) == True{} : Bool}:
  img.same.of_cell(m, Cr.Cir.Cells.set(m, o, v), c, img.cell.ne(m, o, v, c, hne))

def img.tbl_same.of_cell(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +e: {Cr.Cir.Cells.get(m2, c) == Cr.Cir.Cells.get(m, c) : Cr.Cir.Cell}) ->
  {U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)) &&
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)) == True{} : Bool}:
  %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), e) :
    {U32.is_eq(Cr.Cir.Cell.get(1n, _), Hp.Fd(1n, m, c)) && U32.is_eq(Cr.Cir.Cell.get(2n, _), Hp.Fd(2n, m, c)) &&
      U32.is_eq(Cr.Cir.Cell.get(3n, _), Hp.Fd(3n, m, c)) == True{} : Bool}
  img.bool.and3_i(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m, c)), U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
    U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)),
    img.u32.eq_refl(Hp.Fd(1n, m, c)), img.u32.eq_refl(Hp.Fd(2n, m, c)), img.u32.eq_refl(Hp.Fd(3n, m, c)))

def img.agree.go.above(n: Nat, +c: U32, +m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell,
  h: N.Le(Nat.add(U32.to_nat(c), n), U32.to_nat(o))) ->
  {I.ImgOK.agree.go(n, c, m, Cr.Cir.Cells.set(m, o, v)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+j):
      +hs = {(%N.add_succ_r(U32.to_nat(c), j) : N.Le(_, U32.to_nat(o)); h) : N.Le(1n+Nat.add(U32.to_nat(c), j), U32.to_nat(o))}
      +hco = N.le_trans(1n+U32.to_nat(c), 1n+Nat.add(U32.to_nat(c), j), U32.to_nat(o), N.le_add_r(U32.to_nat(c), j), hs)
      +einc = img.u32.inc_nat(c, o, hco)
      +hr = {(%Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc) : N.Le(Nat.add(_, j), U32.to_nat(o)); hs) : N.Le(Nat.add(U32.to_nat(U32.inc(c)), j), U32.to_nat(o))}
      K.bool.and_i(Hp.V.same(m, Cr.Cir.Cells.set(m, o, v), c),
        I.ImgOK.agree.go(j, U32.inc(c), m, Cr.Cir.Cells.set(m, o, v)),
        img.same.ne(m, o, v, c, img.u32.ne_gt(o, c, hco)),
        img.agree.go.above(j, U32.inc(c), m, o, v, hr))

def img.agree.tbl.above(n: Nat, +c: U32, +m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell,
  h: N.Le(Nat.add(U32.to_nat(c), n), U32.to_nat(o))) ->
  {I.ImgOK.agree.tbl(n, c, m, Cr.Cir.Cells.set(m, o, v)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+j):
      +m2 = Cr.Cir.Cells.set(m, o, v)
      +hs = {(%N.add_succ_r(U32.to_nat(c), j) : N.Le(_, U32.to_nat(o)); h) : N.Le(1n+Nat.add(U32.to_nat(c), j), U32.to_nat(o))}
      +hco = N.le_trans(1n+U32.to_nat(c), 1n+Nat.add(U32.to_nat(c), j), U32.to_nat(o), N.le_add_r(U32.to_nat(c), j), hs)
      +einc = img.u32.inc_nat(c, o, hco)
      +hr = {(%Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc) : N.Le(Nat.add(_, j), U32.to_nat(o)); hs) : N.Le(Nat.add(U32.to_nat(U32.inc(c)), j), U32.to_nat(o))}
      +ht = img.tbl_same.of_cell(m, m2, c, img.cell.ne(m, o, v, c, img.u32.ne_gt(o, c, hco)))
      K.bool.and_i(
        U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)) && U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)),
        I.ImgOK.agree.tbl(j, U32.inc(c), m, m2), ht, img.agree.tbl.above(j, U32.inc(c), m, o, v, hr))

def img.agree.tbl.below(n: Nat, +c: U32, +m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell, +M: U32,
  +hlo: N.Le(1n+U32.to_nat(o), U32.to_nat(c)), hhi: N.Le(Nat.add(U32.to_nat(c), n), 1n+U32.to_nat(M))) ->
  {I.ImgOK.agree.tbl(n, c, m, Cr.Cir.Cells.set(m, o, v)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n:
      +m2 = Cr.Cir.Cells.set(m, o, v)
      +ht = img.tbl_same.of_cell(m, m2, c, img.cell.ne(m, o, v, c, img.u32.ne_lt(o, c, hlo)))
      K.bool.and_i(
        U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)) && U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)),
        True{}, ht, {==})
    case 2n+(+j2):
      +m2 = Cr.Cir.Cells.set(m, o, v)
      +ht = img.tbl_same.of_cell(m, m2, c, img.cell.ne(m, o, v, c, img.u32.ne_lt(o, c, hlo)))
      +hs = {(%N.add_succ_r(U32.to_nat(c), 1n+j2) : N.Le(_, 1n+U32.to_nat(M)); hhi) : N.Le(1n+Nat.add(U32.to_nat(c), 1n+j2), 1n+U32.to_nat(M))}
      +h1 = {(%N.add_succ_r(U32.to_nat(c), j2) : N.Le(_, U32.to_nat(M)); img.nat.le_succ_inv(Nat.add(U32.to_nat(c), 1n+j2), U32.to_nat(M), hs)) : N.Le(1n+Nat.add(U32.to_nat(c), j2), U32.to_nat(M))}
      +hcm = N.le_trans(1n+U32.to_nat(c), 1n+Nat.add(U32.to_nat(c), j2), U32.to_nat(M), N.le_add_r(U32.to_nat(c), j2), h1)
      +einc = img.u32.inc_nat(c, M, hcm)
      +hlo2 = {(%Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc) : N.Le(1n+U32.to_nat(o), _); N.le_succ(1n+U32.to_nat(o), U32.to_nat(c), hlo)) : N.Le(1n+U32.to_nat(o), U32.to_nat(U32.inc(c)))}
      +hhi2 = {(%Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc) : N.Le(Nat.add(_, 1n+j2), 1n+U32.to_nat(M)); hs) : N.Le(Nat.add(U32.to_nat(U32.inc(c)), 1n+j2), 1n+U32.to_nat(M))}
      K.bool.and_i(
        U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)) && U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)),
        I.ImgOK.agree.tbl(1n+j2, U32.inc(c), m, m2), ht, img.agree.tbl.below(1n+j2, U32.inc(c), m, o, v, M, hlo2, hhi2))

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
    case 1n+(+j):
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
      +hsame = img.bool.and3_i(
        U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
        U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)),
        img.same.store1.field(m, o, c, v, 0n, Lg.cell.get_set(1n, Cr.Cir.Cells.get(m, o), v, 0n, {==}, {==})),
        img.same.store1.field(m, o, c, v, 2n, Lg.cell.get_set(1n, Cr.Cir.Cells.get(m, o), v, 2n, {==}, {==})),
        img.same.store1.field(m, o, c, v, 3n, Lg.cell.get_set(1n, Cr.Cir.Cells.get(m, o), v, 3n, {==}, {==})))
      K.bool.and_i(Hp.V.same(m, m2, c), I.ImgOK.agree.go(j, U32.inc(c), m, m2), hsame, img.agree.go.f1(j, U32.inc(c), m, o, v))

def img.put.hi(+im: U32, +m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell, hio: N.Le(1n+U32.to_nat(im), U32.to_nat(o))) ->
  {I.ImgOK.agree.go(Nat.sub(U32.to_nat(im), 307n), Mc.I.book(), m, Cr.Cir.Cells.set(m, o, v)) == True{} : Bool}:
  K.bool.case(Nat.is_le(308n, U32.to_nat(im)),
    {I.ImgOK.agree.go(Nat.sub(U32.to_nat(im), 307n), Mc.I.book(), m, Cr.Cir.Cells.set(m, o, v)) == True{} : Bool},
    ht =>
      +h308 = img.nat.le_of_t(308n, U32.to_nat(im), ht)
      +h307 = N.weaken(307n, U32.to_nat(im), h308)
      +esum = Equal.cong(Nat, Nat, z => 1n+z, Nat.add(307n, Nat.sub(U32.to_nat(im), 307n)), U32.to_nat(im),
        img.nat.add_sub(U32.to_nat(im), 307n, h307))
      img.agree.go.above(Nat.sub(U32.to_nat(im), 307n), Mc.I.book(), m, o, v,
        (%Equal.sym(Nat, Nat.add(308n, Nat.sub(U32.to_nat(im), 307n)), 1n+U32.to_nat(im), esum) : N.Le(_, U32.to_nat(o)); hio)),
    hf =>
      +h307 = img.nat.le_of_f(308n, U32.to_nat(im), hf)
      +ez = img.nat.sub_zero(U32.to_nat(im), 307n, img.nat.le_succ_inv(U32.to_nat(im), 307n, h307))
      %Equal.sym(Nat, Nat.sub(U32.to_nat(im), 307n), 0n, ez) :
        {I.ImgOK.agree.go(_, Mc.I.book(), m, Cr.Cir.Cells.set(m, o, v)) == True{} : Bool}
      {==})

def I.img.put(x, m, o, v, n):
  +im = Hp.Cx.im(x)
  +m2 = Cr.Cir.Cells.set(m, o, v)
  K.bool.case(U32.is_lt(im, 307), {I.ImgOK.agree(x, m, m2) == True{} : Bool},
    ht => I.ImgOK.agree.fold(x, m, m2, K.bool.or_l(U32.is_lt(im, 307),
      I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2) &&
        I.ImgOK.agree.go(Nat.sub(U32.to_nat(im), 307n), Mc.I.book(), m, m2), ht)),
    hf =>
      +h307 = img.u32.nlt_le(im, 307, hf)
      +hio = img.u32.lt_le(im, o, n)
      +h308 = N.le_trans(308n, 1n+U32.to_nat(im), U32.to_nat(o), h307, hio)
      +h283 = N.le_trans(283n, 308n, U32.to_nat(o), Unit{}, h308)
      I.ImgOK.agree.fold(x, m, m2, K.bool.or_r(U32.is_lt(im, 307),
        I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2) &&
          I.ImgOK.agree.go(Nat.sub(U32.to_nat(im), 307n), Mc.I.book(), m, m2),
        img.bool.and3_i(
          I.ImgOK.agree.go(282n, 1, m, m2),
          I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2),
          I.ImgOK.agree.go(Nat.sub(U32.to_nat(im), 307n), Mc.I.book(), m, m2),
          img.agree.go.above(282n, 1, m, o, v, h283),
          img.agree.tbl.above(25n, Mc.I.table(), m, o, v, h308),
          img.put.hi(im, m, o, v, hio)))))

def I.img.store(x, m, o, k, v, n):
  +im = Hp.Cx.im(x)
  +cell = Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v)
  +m2 = Cr.Cir.Cells.set(m, o, cell)
  K.bool.case(U32.is_lt(im, o), {I.ImgOK.agree(x, m, m2) == True{} : Bool},
    hio => I.img.put(x, m, o, cell, hio),
    hnio =>
      +hc = {(%hnio : {Bool.or(_, Bool.and(Nat.is_eq(k, 1n), Bool.or(U32.is_lt(o, Mc.I.table()), U32.is_le(Mc.I.book(), o)))) == True{} : Bool}; n) :
        {Bool.and(Nat.is_eq(k, 1n), Bool.or(U32.is_lt(o, Mc.I.table()), U32.is_le(Mc.I.book(), o))) == True{} : Bool}}
      +hk1 = K.bool.and_l(Nat.is_eq(k, 1n), U32.is_lt(o, Mc.I.table()) || U32.is_le(Mc.I.book(), o), hc)
      +hnt = K.bool.and_r(Nat.is_eq(k, 1n), U32.is_lt(o, Mc.I.table()) || U32.is_le(Mc.I.book(), o), hc)
      +ek = K.nat.is_eq_ok(k, 1n, hk1)
      %Equal.sym(Nat, k, 1n, ek) :
        {I.ImgOK.agree(x, m, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(_, Cr.Cir.Cells.get(m, o), v))) == True{} : Bool}
      +c1 = Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)
      +m1 = Cr.Cir.Cells.set(m, o, c1)
      +htbl = K.bool.case(U32.is_lt(o, Mc.I.table()), {I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m1) == True{} : Bool},
        hlt => img.agree.tbl.below(25n, Mc.I.table(), m, o, c1, 307, img.u32.lt_le(o, Mc.I.table(), hlt), Unit{}),
        hnlt =>
          +hge = {(%hnlt : {Bool.or(_, U32.is_le(Mc.I.book(), o)) == True{} : Bool}; hnt) : {U32.is_le(Mc.I.book(), o) == True{} : Bool}}
          img.agree.tbl.above(25n, Mc.I.table(), m, o, c1, img.u32.le_le(Mc.I.book(), o, hge)))
      I.ImgOK.agree.fold(x, m, m1, K.bool.or_r(U32.is_lt(im, 307),
        I.ImgOK.agree.go(282n, 1, m, m1) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m1) &&
          I.ImgOK.agree.go(Nat.sub(U32.to_nat(im), 307n), Mc.I.book(), m, m1),
        img.bool.and3_i(
          I.ImgOK.agree.go(282n, 1, m, m1),
          I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m1),
          I.ImgOK.agree.go(Nat.sub(U32.to_nat(im), 307n), Mc.I.book(), m, m1),
          img.agree.go.f1(282n, 1, m, o, v),
          htbl,
          img.agree.go.f1(Nat.sub(U32.to_nat(im), 307n), Mc.I.book(), m, o, v)))))

# Proof of img.table
# ------------------

def img.table.get(cs: List<&2, Cr.Cir.Cell>, n: Nat, +m: Cr.Cir.Cells, +at: U32,
  +ht: {Hp.ImgOK.table(cs, m, at) == True{} : Bool}, hn: N.Le(1n+n, List.length(&2, Cr.Cir.Cell, cs))) ->
  {Hp.Fd(1n, m, img.up(n, at)) == Cr.Cir.Cell.get(1n, Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, cs, n), Cr.Cir.Cell.zero())) : U32} &
  {Hp.Fd(2n, m, img.up(n, at)) == Cr.Cir.Cell.get(2n, Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, cs, n), Cr.Cir.Cell.zero())) : U32} &
  {Hp.Fd(3n, m, img.up(n, at)) == Cr.Cir.Cell.get(3n, Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, cs, n), Cr.Cir.Cell.zero())) : U32}:
  match cs n:
    case Nil{} _:
      Empty.absurd(
        {Hp.Fd(1n, m, img.up(n, at)) == Cr.Cir.Cell.get(1n, Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, Nil{}, n), Cr.Cir.Cell.zero())) : U32} &
        {Hp.Fd(2n, m, img.up(n, at)) == Cr.Cir.Cell.get(2n, Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, Nil{}, n), Cr.Cir.Cell.zero())) : U32} &
        {Hp.Fd(3n, m, img.up(n, at)) == Cr.Cir.Cell.get(3n, Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, Nil{}, n), Cr.Cir.Cell.zero())) : U32}, hn)
    case Con{Cr.Cir.Cell{_, +a, +b, +d}, +rest} 0n:
      +e1 = img.u32.eq_ok(Hp.Fd(1n, m, at), a,
        img.bool.and4_1(U32.is_eq(Hp.Fd(1n, m, at), a), U32.is_eq(Hp.Fd(2n, m, at), b), U32.is_eq(Hp.Fd(3n, m, at), d),
          Hp.ImgOK.table(rest, m, U32.inc(at)), ht))
      +e2 = img.u32.eq_ok(Hp.Fd(2n, m, at), b,
        img.bool.and4_2(U32.is_eq(Hp.Fd(1n, m, at), a), U32.is_eq(Hp.Fd(2n, m, at), b), U32.is_eq(Hp.Fd(3n, m, at), d),
          Hp.ImgOK.table(rest, m, U32.inc(at)), ht))
      +e3 = img.u32.eq_ok(Hp.Fd(3n, m, at), d,
        img.bool.and4_3(U32.is_eq(Hp.Fd(1n, m, at), a), U32.is_eq(Hp.Fd(2n, m, at), b), U32.is_eq(Hp.Fd(3n, m, at), d),
          Hp.ImgOK.table(rest, m, U32.inc(at)), ht))
      (e1, (e2, e3))
    case Con{Cr.Cir.Cell{_, +a, +b, +d}, +rest} 1n+p:
      img.table.get(rest, p, m, U32.inc(at),
        img.bool.and4_4(U32.is_eq(Hp.Fd(1n, m, at), a), U32.is_eq(Hp.Fd(2n, m, at), b), U32.is_eq(Hp.Fd(3n, m, at), d),
          Hp.ImgOK.table(rest, m, U32.inc(at)), ht), hn)

def img.table.fin(+m: Cr.Cir.Cells, +t: U32, +ht: {U32.is_lt(t, 25) == True{} : Bool},
  +e1: {Hp.Fd(1n, m, U32.add(Mc.I.table(), t)) == Cr.Cir.Cell.get(1n, Hs.Tbl.cell(t)) : U32},
  +e2: {Hp.Fd(2n, m, U32.add(Mc.I.table(), t)) == Cr.Cir.Cell.get(2n, Hs.Tbl.cell(t)) : U32},
  +e3: {Hp.Fd(3n, m, U32.add(Mc.I.table(), t)) == Cr.Cir.Cell.get(3n, Hs.Tbl.cell(t)) : U32}) ->
  {I.ImgOK.tbl(m, t) == True{} : Bool}:
  +c = U32.add(Mc.I.table(), t)
  +h1 = Equal.trans(Bool, U32.is_eq(Hp.Fd(1n, m, c), Hs.Tbl.mask(t)), U32.is_eq(Cr.Cir.Cell.get(1n, Hs.Tbl.cell(t)), Cr.Cir.Cell.get(1n, Hs.Tbl.cell(t))), True{},
    Equal.trans(Bool, U32.is_eq(Hp.Fd(1n, m, c), Hs.Tbl.mask(t)), U32.is_eq(Cr.Cir.Cell.get(1n, Hs.Tbl.cell(t)), Hs.Tbl.mask(t)),
      U32.is_eq(Cr.Cir.Cell.get(1n, Hs.Tbl.cell(t)), Cr.Cir.Cell.get(1n, Hs.Tbl.cell(t))),
      Equal.cong(U32, Bool, z => U32.is_eq(z, Hs.Tbl.mask(t)), Hp.Fd(1n, m, c), Cr.Cir.Cell.get(1n, Hs.Tbl.cell(t)), e1),
      Equal.cong(Bool, Bool, b => U32.is_eq(Cr.Cir.Cell.get(1n, Hs.Tbl.cell(t)),
        Bool.pick(U32, b, Cr.Cir.Cell.get(1n, Hs.Tbl.cell(t)),
          Bool.pick(U32, U32.is_eq(t, Mc.K.rwt()), 3, Bool.pick(U32, U32.is_le(Mc.K.app_arg(), t) && U32.is_le(t, Mc.K.arg()), 1, 0)))),
        U32.is_lt(t, 25), True{}, ht)),
    img.u32.eq_refl(Cr.Cir.Cell.get(1n, Hs.Tbl.cell(t))))
  +h2 = Equal.trans(Bool, Nat.is_eq(U32.to_nat(U32.and(Hp.Fd(2n, m, c), 3)), Hs.Tbl.bind(t, 2n)),
    Nat.is_eq(Hs.Tbl.bind(t, 2n), Hs.Tbl.bind(t, 2n)), True{},
    Equal.cong(U32, Bool, z => Nat.is_eq(U32.to_nat(U32.and(z, 3)), Hs.Tbl.bind(t, 2n)), Hp.Fd(2n, m, c), Cr.Cir.Cell.get(2n, Hs.Tbl.cell(t)), e2),
    K.nat.is_eq_refl(Hs.Tbl.bind(t, 2n)))
  +h3 = Equal.trans(Bool, Nat.is_eq(U32.to_nat(U32.and(U32.shrn(Hp.Fd(2n, m, c), 2n), 3)), Hs.Tbl.bind(t, 3n)),
    Nat.is_eq(Hs.Tbl.bind(t, 3n), Hs.Tbl.bind(t, 3n)), True{},
    Equal.cong(U32, Bool, z => Nat.is_eq(U32.to_nat(U32.and(U32.shrn(z, 2n), 3)), Hs.Tbl.bind(t, 3n)), Hp.Fd(2n, m, c), Cr.Cir.Cell.get(2n, Hs.Tbl.cell(t)), e2),
    K.nat.is_eq_refl(Hs.Tbl.bind(t, 3n)))
  +h4 = Equal.trans(Bool, Hp.V.beq(U32.is_ne(Hp.Fd(3n, m, c), 0), Hs.Tbl.former(t)),
    Hp.V.beq(Hs.Tbl.former(t), Hs.Tbl.former(t)), True{},
    Equal.cong(U32, Bool, z => Hp.V.beq(U32.is_ne(z, 0), Hs.Tbl.former(t)), Hp.Fd(3n, m, c), Cr.Cir.Cell.get(3n, Hs.Tbl.cell(t)), e3),
    img.bool.beq_refl(Hs.Tbl.former(t)))
  img.bool.and4_i(
    U32.is_eq(Hp.Fd(1n, m, c), Hs.Tbl.mask(t)),
    Nat.is_eq(U32.to_nat(U32.and(Hp.Fd(2n, m, c), 3)), Hs.Tbl.bind(t, 2n)),
    Nat.is_eq(U32.to_nat(U32.and(U32.shrn(Hp.Fd(2n, m, c), 2n), 3)), Hs.Tbl.bind(t, 3n)),
    Hp.V.beq(U32.is_ne(Hp.Fd(3n, m, c), 0), Hs.Tbl.former(t)),
    h1, h2, h3, h4)

def img.table.of(+m: Cr.Cir.Cells, +t: U32, +ht: {U32.is_lt(t, 25) == True{} : Bool},
  gs: {Hp.Fd(1n, m, img.up(U32.to_nat(t), Mc.I.table())) == Cr.Cir.Cell.get(1n, Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, Mc.Img.table([]), U32.to_nat(t)), Cr.Cir.Cell.zero())) : U32} &
      {Hp.Fd(2n, m, img.up(U32.to_nat(t), Mc.I.table())) == Cr.Cir.Cell.get(2n, Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, Mc.Img.table([]), U32.to_nat(t)), Cr.Cir.Cell.zero())) : U32} &
      {Hp.Fd(3n, m, img.up(U32.to_nat(t), Mc.I.table())) == Cr.Cir.Cell.get(3n, Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, Mc.Img.table([]), U32.to_nat(t)), Cr.Cir.Cell.zero())) : U32}) ->
  {I.ImgOK.tbl(m, t) == True{} : Bool}:
  (g1, g23) = gs
  (g2, g3) = g23
  +ec = Equal.trans(U32, img.up(U32.to_nat(t), Mc.I.table()), U32.add(Mc.I.table(), U32.from_nat(U32.to_nat(t))), U32.add(Mc.I.table(), t),
    img.up_add(U32.to_nat(t), Mc.I.table()),
    Equal.cong(U32, U32, z => U32.add(Mc.I.table(), z), U32.from_nat(U32.to_nat(t)), t, img.u32.from_to(t)))
  +ecell = Equal.cong(Bool, Cr.Cir.Cell, b => Bool.pick(Cr.Cir.Cell, b,
      Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, Mc.Img.table([]), U32.to_nat(t)), Cr.Cir.Cell.zero()),
      Cr.Cir.Cell.zero()),
    U32.is_lt(t, 25), True{}, ht)
  +e1 = Equal.trans(U32, Hp.Fd(1n, m, U32.add(Mc.I.table(), t)), Hp.Fd(1n, m, img.up(U32.to_nat(t), Mc.I.table())),
    Cr.Cir.Cell.get(1n, Hs.Tbl.cell(t)),
    Equal.cong(U32, U32, z => Hp.Fd(1n, m, z), U32.add(Mc.I.table(), t), img.up(U32.to_nat(t), Mc.I.table()), Equal.sym(U32, img.up(U32.to_nat(t), Mc.I.table()), U32.add(Mc.I.table(), t), ec)),
    Equal.trans(U32, Hp.Fd(1n, m, img.up(U32.to_nat(t), Mc.I.table())),
      Cr.Cir.Cell.get(1n, Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, Mc.Img.table([]), U32.to_nat(t)), Cr.Cir.Cell.zero())),
      Cr.Cir.Cell.get(1n, Hs.Tbl.cell(t)), g1,
      Equal.cong(Cr.Cir.Cell, U32, cell => Cr.Cir.Cell.get(1n, cell),
        Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, Mc.Img.table([]), U32.to_nat(t)), Cr.Cir.Cell.zero()),
        Hs.Tbl.cell(t), Equal.sym(Cr.Cir.Cell, Hs.Tbl.cell(t), Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, Mc.Img.table([]), U32.to_nat(t)), Cr.Cir.Cell.zero()), ecell))))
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
  img.table.fin(m, t, ht, e1, e2, e3)

def I.img.table(x, m, t, h, ht):
  +htbl = img.bool.and5_4(U32.is_le(307, Hp.Cx.im(x)), Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m),
    Hp.ImgOK.bytes(256n, 0, m), Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()),
    Hp.ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.book()), Hp.ImgOK.unf(x, m, h))
  +hn = img.u32.lt_le(t, 25, ht)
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
            {I.ImgOK.ref.of(El.Book.get.if(_, Bk.Def{n, ty, v, dt}, El.Book.get(rest, k)), x, m,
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
            {I.ImgOK.ref.of(El.Book.get.if(_, Bk.Def{n, ty, v, dt}, El.Book.get(rest, k)), x, m,
              Mc.Img.ref.if(_, at, u => Mc.Img.ref(Mc.Img.defs(rest, U32.add(at, Mc.Img.size(v))), k))) == True{} : Bool}
          img.ref.go(rest, x, m, k, U32.add(at, Mc.Img.size(v)),
            img.bool.and4_4(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)), Hp.ImgOK.at(g, x, m, at, v),
              Hp.ImgOK.bodies(rest, g, x, m, U32.add(at, Mc.Img.size(v))), hb)))

def I.img.ref(x, m, k, h):
  img.ref.go(Hp.Cx.ds(x), x, m, k, Mc.I.book(),
    img.bool.and5_5(U32.is_le(307, Hp.Cx.im(x)), Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m),
      Hp.ImgOK.bytes(256n, 0, m), Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()),
      Hp.ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.book()), Hp.ImgOK.unf(x, m, h)))

# The image's cg facts (Hp.ImgOK.cg)
# ---------------------------------

def img.cg.img0_eq(+ds: List<&2, Bk.Def>, +k: U32, +first: U32) ->
  {Hp.ImgOK.img0(I.Cx.of(ds, k, first)) == Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{}) : Cr.Cir.Cells}:
  # rewritten at the left side only, so that no check loads the image twice
  +e : {Hp.ImgOK.img0.of(ds) == Hp.ImgOK.img0(I.Cx.of(ds, k, first)) : Cr.Cir.Cells} = {==}
  %e : {_ == Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{}) : Cr.Cir.Cells}
  Hp.ImgOK.img0.eq(ds)

def img.cg.bool_and_idemp(a: Bool, b: Bool) -> {Bool.and(Bool.and(a, b), b) == Bool.and(a, b) : Bool}:
  match a b:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def img.cg.word_and_idemp(n: Nat, a: Word(n), b: Word(n)) ->
  {Word.and(n, Word.and(n, a, b), b) == Word.and(n, a, b) : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          +eb = img.cg.bool_and_idemp(ab, bb)
          +et = img.cg.word_and_idemp(p, at, bt)
          %Equal.sym(Bool, Bool.and(Bool.and(ab, bb), bb), Bool.and(ab, bb), eb) :
            {WCon{_, Word.and(p, Word.and(p, at, bt), bt)} == WCon{Bool.and(ab, bb), Word.and(p, at, bt)} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), t => WCon{Bool.and(ab, bb), t},
            Word.and(p, Word.and(p, at, bt), bt), Word.and(p, at, bt), et)

def img.cg.and_idemp(a: U32, b: U32) -> {U32.and(U32.and(a, b), b) == U32.and(a, b) : U32}:
  match a b:
    case U32{+aw} U32{+bw}:
      Equal.cong(Word(32n), U32, w => U32{w},
        Word.and(32n, Word.and(32n, aw, bw), bw), Word.and(32n, aw, bw),
        img.cg.word_and_idemp(32n, aw, bw))

# on a Ref/free cell, the snap gives the low 8 bits
def img.cg.low255(+rt: Bool, +meta: Mc.Img.Trie, +a: U32, +b: U32, +mt: Maybe<&2, Bk.Term>,
  +h: {Hp.ImgOK.snap.f3(True{}, rt, meta, a, b, mt) == True{} : Bool}) ->
  {U32.and(a, 255) == U32.and(b, 255) : U32}:
  +A = U32.is_eq(a, b)
  +B = U32.is_eq(a, U32.and(b, 255))
  +C = U32.is_eq(U32.and(a, 255), U32.and(b, 255))
  +D = Bool.not(rt) || Hp.ImgOK.mb.refmeta(meta, a, mt)
  K.bool.case(A, {U32.and(a, 255) == U32.and(b, 255) : U32},
    ha => Equal.cong(U32, U32, z => U32.and(z, 255), a, b, img.u32.eq_ok(a, b, ha)),
    hna => K.bool.case(B, {U32.and(a, 255) == U32.and(b, 255) : U32},
      hb =>
        +eb = Equal.sym(U32, a, U32.and(b, 255), img.u32.eq_ok(a, U32.and(b, 255), hb))
        %eb : {U32.and(_, 255) == U32.and(b, 255) : U32}
        img.cg.and_idemp(b, 255),
      hnb =>
        +h1 = {(%hna : {Bool.or(Bool.or(_, B), Bool.and(C, D)) == True{} : Bool}; h) :
          {Bool.or(Bool.or(False{}, B), Bool.and(C, D)) == True{} : Bool}}
        +h2 = {(%hnb : {Bool.or(Bool.or(False{}, _), Bool.and(C, D)) == True{} : Bool}; h1) :
          {Bool.or(Bool.or(False{}, False{}), Bool.and(C, D)) == True{} : Bool}}
        img.u32.eq_ok(U32.and(a, 255), U32.and(b, 255), K.bool.and_l(C, D, h2))))

def img.cg.f3_trans(st: Bool, +rt: Bool, +meta: Mc.Img.Trie, +meta2: Mc.Img.Trie, +meta3: Mc.Img.Trie,
  +a2: U32, +a: U32, +b: U32, +mt: Maybe<&2, Bk.Term>, +mt2: Maybe<&2, Bk.Term>, +mt3: Maybe<&2, Bk.Term>,
  +h1: {Hp.ImgOK.snap.f3(st, rt, meta, a, b, mt) == True{} : Bool},
  +h2: {Hp.ImgOK.snap.f3(st, False{}, meta2, a2, a, mt2) == True{} : Bool}) ->
  {Hp.ImgOK.snap.f3(st, False{}, meta3, a2, b, mt3) == True{} : Bool}:
  match st:
    case False{}:
      img.u32.eq_of(a2, b, Equal.trans(U32, a2, a, b, img.u32.eq_ok(a2, a, h2), img.u32.eq_ok(a, b, h1)))
    case True{}:
      +e = Equal.trans(U32, U32.and(a2, 255), U32.and(a, 255), U32.and(b, 255),
        img.cg.low255(False{}, meta2, a2, a, mt2, h2), img.cg.low255(rt, meta, a, b, mt, h1))
      K.bool.or_r(U32.is_eq(a2, b) || U32.is_eq(a2, U32.and(b, 255)),
        U32.is_eq(U32.and(a2, 255), U32.and(b, 255)) && (Bool.not(False{}) || Hp.ImgOK.mb.refmeta(meta3, a2, mt3)),
        K.bool.and_i(U32.is_eq(U32.and(a2, 255), U32.and(b, 255)), Bool.not(False{}) || Hp.ImgOK.mb.refmeta(meta3, a2, mt3),
          img.u32.eq_of(U32.and(a2, 255), U32.and(b, 255), e), {==}))

# a cell that snaps to m0 in m, and whose m2 snaps to m (the meta aside), snaps to m0 in m2
def img.cg.cell_trans(+rq: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +meta2: Mc.Img.Trie, +meta3: Mc.Img.Trie,
  +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +h1: {Hp.ImgOK.snap.cell(rq, x, meta, m0, m, c) == True{} : Bool},
  +h2: {Hp.ImgOK.snap.cell(False{}, x, meta2, m, m2, c) == True{} : Bool}) ->
  {Hp.ImgOK.snap.cell(False{}, x, meta3, m0, m2, c) == True{} : Bool}:
  +mt = Hp.V.img.at(Hp.Cx.img(x), c)
  +st0 = U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()) || U32.is_eq(Hp.Tg(m0, c), Mc.K.free())
  +p1 = U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c))
  +p2 = U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m0, c))
  +p3 = Hp.ImgOK.snap.f3(st0, rq && U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()), meta, Hp.Fd(3n, m, c), Hp.Fd(3n, m0, c), mt)
  +q1 = U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c))
  +q2 = U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c))
  +q3 = Hp.ImgOK.snap.f3(U32.is_eq(Hp.Tg(m, c), Mc.T.ref()) || U32.is_eq(Hp.Tg(m, c), Mc.K.free()), False{},
    meta2, Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), mt)
  +e0a = img.u32.eq_ok(Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c), img.bool.and3_1(p1, p2, p3, h1))
  +e0b = img.u32.eq_ok(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), img.bool.and3_1(q1, q2, q3, h2))
  +e2a = img.u32.eq_ok(Hp.Fd(2n, m, c), Hp.Fd(2n, m0, c), img.bool.and3_2(p1, p2, p3, h1))
  +e2b = img.u32.eq_ok(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), img.bool.and3_2(q1, q2, q3, h2))
  +etg = Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c), e0a)
  +h3 = img.bool.and3_3(q1, q2, q3, h2)
  +h3b = {(%etg : {Hp.ImgOK.snap.f3(U32.is_eq(_, Mc.T.ref()) || U32.is_eq(_, Mc.K.free()), False{},
      meta2, Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), mt) == True{} : Bool}; h3) :
    {Hp.ImgOK.snap.f3(st0, False{}, meta2, Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), mt) == True{} : Bool}}
  img.bool.and3_i(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m0, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m0, c)),
    Hp.ImgOK.snap.f3(st0, False{}, meta3, Hp.Fd(3n, m2, c), Hp.Fd(3n, m0, c), mt),
    img.u32.eq_of(Hp.Fd(0n, m2, c), Hp.Fd(0n, m0, c), Equal.trans(U32, Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c), e0b, e0a)),
    img.u32.eq_of(Hp.Fd(2n, m2, c), Hp.Fd(2n, m0, c), Equal.trans(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), Hp.Fd(2n, m0, c), e2b, e2a)),
    img.cg.f3_trans(st0, rq && U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()), meta, meta2, meta3,
      Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), Hp.Fd(3n, m0, c), mt, mt, mt, img.bool.and3_3(p1, p2, p3, h1), h3b))

def img.cg.go_trans(n: Nat, +c: U32, +rq: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +meta2: Mc.Img.Trie, +meta3: Mc.Img.Trie,
  +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h1: {Hp.ImgOK.snap.go(n, c, rq, x, meta, m0, m) == True{} : Bool},
  +h2: {Hp.ImgOK.snap.go(n, c, False{}, x, meta2, m, m2) == True{} : Bool}) ->
  {Hp.ImgOK.snap.go(n, c, False{}, x, meta3, m0, m2) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      K.bool.and_i(Hp.ImgOK.snap.cell(False{}, x, meta3, m0, m2, c), Hp.ImgOK.snap.go(j, U32.inc(c), False{}, x, meta3, m0, m2),
        img.cg.cell_trans(rq, x, meta, meta2, meta3, m0, m, m2, c,
          K.bool.and_l(Hp.ImgOK.snap.cell(rq, x, meta, m0, m, c), Hp.ImgOK.snap.go(j, U32.inc(c), rq, x, meta, m0, m), h1),
          K.bool.and_l(Hp.ImgOK.snap.cell(False{}, x, meta2, m, m2, c), Hp.ImgOK.snap.go(j, U32.inc(c), False{}, x, meta2, m, m2), h2)),
        img.cg.go_trans(j, U32.inc(c), rq, x, meta, meta2, meta3, m0, m, m2,
          K.bool.and_r(Hp.ImgOK.snap.cell(rq, x, meta, m0, m, c), Hp.ImgOK.snap.go(j, U32.inc(c), rq, x, meta, m0, m), h1),
          K.bool.and_r(Hp.ImgOK.snap.cell(False{}, x, meta2, m, m2, c), Hp.ImgOK.snap.go(j, U32.inc(c), False{}, x, meta2, m, m2), h2)))

def img.cg.f3_refl(st: Bool, +rt: Bool, +meta: Mc.Img.Trie, +d: U32, +mt: Maybe<&2, Bk.Term>) ->
  {Hp.ImgOK.snap.f3(st, rt, meta, d, d, mt) == True{} : Bool}:
  match st:
    case True{}:
      K.bool.or_l(U32.is_eq(d, d) || U32.is_eq(d, U32.and(d, 255)),
        U32.is_eq(U32.and(d, 255), U32.and(d, 255)) && (Bool.not(rt) || Hp.ImgOK.mb.refmeta(meta, d, mt)),
        K.bool.or_l(U32.is_eq(d, d), U32.is_eq(d, U32.and(d, 255)), img.u32.eq_refl(d)))
    case False{}:
      img.u32.eq_refl(d)

def img.cg.go_refl(n: Nat, +c: U32, +rq: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells) ->
  {Hp.ImgOK.snap.go(n, c, rq, x, meta, m0, m0) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      K.bool.and_i(Hp.ImgOK.snap.cell(rq, x, meta, m0, m0, c), Hp.ImgOK.snap.go(j, U32.inc(c), rq, x, meta, m0, m0),
        img.bool.and3_i(U32.is_eq(Hp.Fd(0n, m0, c), Hp.Fd(0n, m0, c)), U32.is_eq(Hp.Fd(2n, m0, c), Hp.Fd(2n, m0, c)),
          Hp.ImgOK.snap.f3(U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()) || U32.is_eq(Hp.Tg(m0, c), Mc.K.free()), rq && U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()),
            meta, Hp.Fd(3n, m0, c), Hp.Fd(3n, m0, c), Hp.V.img.at(Hp.Cx.img(x), c)),
          img.u32.eq_refl(Hp.Fd(0n, m0, c)), img.u32.eq_refl(Hp.Fd(2n, m0, c)),
          img.cg.f3_refl(U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()) || U32.is_eq(Hp.Tg(m0, c), Mc.K.free()), rq && U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()),
            meta, Hp.Fd(3n, m0, c), Hp.V.img.at(Hp.Cx.img(x), c))),
        img.cg.go_refl(j, U32.inc(c), rq, x, meta, m0))

def img.cg.cell_frame(+rq: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +hs: {Hp.V.same(m, m2, c) == True{} : Bool},
  +h: {Hp.ImgOK.snap.cell(rq, x, meta, m0, m, c) == True{} : Bool}) ->
  {Hp.ImgOK.snap.cell(rq, x, meta, m0, m2, c) == True{} : Bool}:
  +st = U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()) || U32.is_eq(Hp.Tg(m0, c), Mc.K.free())
  +rt = rq && U32.is_eq(Hp.Tg(m0, c), Mc.T.ref())
  +mt = Hp.V.img.at(Hp.Cx.img(x), c)
  +e0 = Equal.sym(U32, Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), img.same.f0(m, m2, c, hs))
  +e2 = Equal.sym(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), img.same.f2(m, m2, c, hs))
  +e3 = Equal.sym(U32, Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), img.same.f3(m, m2, c, hs))
  %e0 : {U32.is_eq(_, Hp.Fd(0n, m0, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m0, c)) &&
    Hp.ImgOK.snap.f3(st, rt, meta, Hp.Fd(3n, m2, c), Hp.Fd(3n, m0, c), mt) == True{} : Bool}
  %e2 : {U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c)) && U32.is_eq(_, Hp.Fd(2n, m0, c)) &&
    Hp.ImgOK.snap.f3(st, rt, meta, Hp.Fd(3n, m2, c), Hp.Fd(3n, m0, c), mt) == True{} : Bool}
  %e3 : {U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c)) && U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m0, c)) &&
    Hp.ImgOK.snap.f3(st, rt, meta, _, Hp.Fd(3n, m0, c), mt) == True{} : Bool}
  h

def img.cg.go_frame(n: Nat, +c: U32, +rq: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +ha: {I.ImgOK.agree.go(n, c, m, m2) == True{} : Bool},
  +h: {Hp.ImgOK.snap.go(n, c, rq, x, meta, m0, m) == True{} : Bool}) ->
  {Hp.ImgOK.snap.go(n, c, rq, x, meta, m0, m2) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      K.bool.and_i(Hp.ImgOK.snap.cell(rq, x, meta, m0, m2, c), Hp.ImgOK.snap.go(j, U32.inc(c), rq, x, meta, m0, m2),
        img.cg.cell_frame(rq, x, meta, m0, m, m2, c,
          K.bool.and_l(Hp.V.same(m, m2, c), I.ImgOK.agree.go(j, U32.inc(c), m, m2), ha),
          K.bool.and_l(Hp.ImgOK.snap.cell(rq, x, meta, m0, m, c), Hp.ImgOK.snap.go(j, U32.inc(c), rq, x, meta, m0, m), h)),
        img.cg.go_frame(j, U32.inc(c), rq, x, meta, m0, m, m2,
          K.bool.and_r(Hp.V.same(m, m2, c), I.ImgOK.agree.go(j, U32.inc(c), m, m2), ha),
          K.bool.and_r(Hp.ImgOK.snap.cell(rq, x, meta, m0, m, c), Hp.ImgOK.snap.go(j, U32.inc(c), rq, x, meta, m0, m), h)))

# the two ranges of the image (1 to 282, 308 to im) snap to m0 in m
def img.cg.Pair(+rq: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells) -> Bool:
  Hp.ImgOK.snap.go(282n, 1, rq, x, meta, m0, m) &&
    Hp.ImgOK.snap.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), rq, x, meta, m0, m)

# Pair, cgw, low and cg as equations: the lemmas below rewrite by these instead of
# converting, which expanded the 282-cell chains on both sides
def img.cg.Pair.eq(+rq: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells) ->
  {img.cg.Pair(rq, x, meta, m0, m) ==
    (Hp.ImgOK.snap.go(282n, 1, rq, x, meta, m0, m) &&
      Hp.ImgOK.snap.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), rq, x, meta, m0, m)) : Bool}:
  {==}

def img.cg.cgw.eq(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) ->
  {Hp.ImgOK.cgw(x, meta, m) == img.cg.Pair(True{}, x, meta, Hp.ImgOK.img0(x), m) : Bool}:
  Equal.trans(Bool, Hp.ImgOK.cgw(x, meta, m),
    Hp.ImgOK.snap.go(282n, 1, True{}, x, meta, Hp.ImgOK.img0(x), m) &&
      Hp.ImgOK.snap.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), True{}, x, meta, Hp.ImgOK.img0(x), m),
    img.cg.Pair(True{}, x, meta, Hp.ImgOK.img0(x), m),
    Hp.ImgOK.cgw.eq(x, meta, m),
    Equal.sym(Bool, img.cg.Pair(True{}, x, meta, Hp.ImgOK.img0(x), m),
      Hp.ImgOK.snap.go(282n, 1, True{}, x, meta, Hp.ImgOK.img0(x), m) &&
        Hp.ImgOK.snap.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), True{}, x, meta, Hp.ImgOK.img0(x), m),
      img.cg.Pair.eq(True{}, x, meta, Hp.ImgOK.img0(x), m)))

def img.cg.cg.eq(+x: Hp.Cx, +m: Cr.Cir.Cells) ->
  {Hp.ImgOK.cg(x, m) == img.cg.Pair(True{}, x, Hp.CgMeta(Hp.Cx.ds(x)), Hp.ImgOK.img0(x), m) : Bool}:
  Equal.trans(Bool, Hp.ImgOK.cg(x, m), Hp.ImgOK.cgw(x, Hp.CgMeta(Hp.Cx.ds(x)), m),
    img.cg.Pair(True{}, x, Hp.CgMeta(Hp.Cx.ds(x)), Hp.ImgOK.img0(x), m),
    Hp.ImgOK.cg.eq(x, m), img.cg.cgw.eq(x, Hp.CgMeta(Hp.Cx.ds(x)), m))

def img.cg.low.eq(+x: Hp.Cx, +m: Cr.Cir.Cells) ->
  {Hp.ImgOK.low(x, m) == img.cg.Pair(False{}, x, Mc.Img.Trie.none{}, Hp.ImgOK.img0(x), m) : Bool}:
  match x:
    case Hp.Cx{_, _, _, _, _}:
      match m:
        case Cr.Cir.Cells.none{}:
          {==}
        case Cr.Cir.Cells.one{_}:
          {==}
        case Cr.Cir.Cells.node{_, _}:
          {==}

def img.cg.pair_frame(+rq: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +ha1: {I.ImgOK.agree.go(282n, 1, m, m2) == True{} : Bool},
  +ha2: {I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2) == True{} : Bool},
  +h: {img.cg.Pair(rq, x, meta, m0, m) == True{} : Bool}) -> {img.cg.Pair(rq, x, meta, m0, m2) == True{} : Bool}:
  +n2 = Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)
  +hc = {(%img.cg.Pair.eq(rq, x, meta, m0, m) : {_ == True{} : Bool}; h) :
    {Hp.ImgOK.snap.go(282n, 1, rq, x, meta, m0, m) && Hp.ImgOK.snap.go(n2, Mc.I.book(), rq, x, meta, m0, m) == True{} : Bool}}
  %Equal.sym(Bool, img.cg.Pair(rq, x, meta, m0, m2),
    Hp.ImgOK.snap.go(282n, 1, rq, x, meta, m0, m2) && Hp.ImgOK.snap.go(n2, Mc.I.book(), rq, x, meta, m0, m2),
    img.cg.Pair.eq(rq, x, meta, m0, m2)) : {_ == True{} : Bool}
  K.bool.and_i(Hp.ImgOK.snap.go(282n, 1, rq, x, meta, m0, m2), Hp.ImgOK.snap.go(n2, Mc.I.book(), rq, x, meta, m0, m2),
    img.cg.go_frame(282n, 1, rq, x, meta, m0, m, m2, ha1,
      K.bool.and_l(Hp.ImgOK.snap.go(282n, 1, rq, x, meta, m0, m), Hp.ImgOK.snap.go(n2, Mc.I.book(), rq, x, meta, m0, m), hc)),
    img.cg.go_frame(n2, Mc.I.book(), rq, x, meta, m0, m, m2, ha2,
      K.bool.and_r(Hp.ImgOK.snap.go(282n, 1, rq, x, meta, m0, m), Hp.ImgOK.snap.go(n2, Mc.I.book(), rq, x, meta, m0, m), hc)))


def img.cg.pair_refl(+rq: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells) -> {img.cg.Pair(rq, x, meta, m0, m0) == True{} : Bool}:
  +n2 = Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)
  %Equal.sym(Bool, img.cg.Pair(rq, x, meta, m0, m0),
    Hp.ImgOK.snap.go(282n, 1, rq, x, meta, m0, m0) && Hp.ImgOK.snap.go(n2, Mc.I.book(), rq, x, meta, m0, m0),
    img.cg.Pair.eq(rq, x, meta, m0, m0)) : {_ == True{} : Bool}
  K.bool.and_i(Hp.ImgOK.snap.go(282n, 1, rq, x, meta, m0, m0), Hp.ImgOK.snap.go(n2, Mc.I.book(), rq, x, meta, m0, m0),
    img.cg.go_refl(282n, 1, rq, x, meta, m0), img.cg.go_refl(n2, Mc.I.book(), rq, x, meta, m0))


def img.cg.pair_trans(+rq: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +meta2: Mc.Img.Trie, +meta3: Mc.Img.Trie,
  +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h1: {img.cg.Pair(rq, x, meta, m0, m) == True{} : Bool},
  +h2: {img.cg.Pair(False{}, x, meta2, m, m2) == True{} : Bool}) -> {img.cg.Pair(False{}, x, meta3, m0, m2) == True{} : Bool}:
  +n2 = Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)
  +hc1 = {(%img.cg.Pair.eq(rq, x, meta, m0, m) : {_ == True{} : Bool}; h1) :
    {Hp.ImgOK.snap.go(282n, 1, rq, x, meta, m0, m) && Hp.ImgOK.snap.go(n2, Mc.I.book(), rq, x, meta, m0, m) == True{} : Bool}}
  +hc2 = {(%img.cg.Pair.eq(False{}, x, meta2, m, m2) : {_ == True{} : Bool}; h2) :
    {Hp.ImgOK.snap.go(282n, 1, False{}, x, meta2, m, m2) && Hp.ImgOK.snap.go(n2, Mc.I.book(), False{}, x, meta2, m, m2) == True{} : Bool}}
  %Equal.sym(Bool, img.cg.Pair(False{}, x, meta3, m0, m2),
    Hp.ImgOK.snap.go(282n, 1, False{}, x, meta3, m0, m2) && Hp.ImgOK.snap.go(n2, Mc.I.book(), False{}, x, meta3, m0, m2),
    img.cg.Pair.eq(False{}, x, meta3, m0, m2)) : {_ == True{} : Bool}
  K.bool.and_i(Hp.ImgOK.snap.go(282n, 1, False{}, x, meta3, m0, m2), Hp.ImgOK.snap.go(n2, Mc.I.book(), False{}, x, meta3, m0, m2),
    img.cg.go_trans(282n, 1, rq, x, meta, meta2, meta3, m0, m, m2,
      K.bool.and_l(Hp.ImgOK.snap.go(282n, 1, rq, x, meta, m0, m), Hp.ImgOK.snap.go(n2, Mc.I.book(), rq, x, meta, m0, m), hc1),
      K.bool.and_l(Hp.ImgOK.snap.go(282n, 1, False{}, x, meta2, m, m2), Hp.ImgOK.snap.go(n2, Mc.I.book(), False{}, x, meta2, m, m2), hc2)),
    img.cg.go_trans(n2, Mc.I.book(), rq, x, meta, meta2, meta3, m0, m, m2,
      K.bool.and_r(Hp.ImgOK.snap.go(282n, 1, rq, x, meta, m0, m), Hp.ImgOK.snap.go(n2, Mc.I.book(), rq, x, meta, m0, m), hc1),
      K.bool.and_r(Hp.ImgOK.snap.go(282n, 1, False{}, x, meta2, m, m2), Hp.ImgOK.snap.go(n2, Mc.I.book(), False{}, x, meta2, m, m2), hc2)))


# Hp.ImgOK.cgw / Hp.ImgOK.low are Pair at img0
def img.cg.wframe(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +ha1: {I.ImgOK.agree.go(282n, 1, m, m2) == True{} : Bool},
  +ha2: {I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2) == True{} : Bool},
  +h: {Hp.ImgOK.cgw(x, meta, m) == True{} : Bool}) -> {Hp.ImgOK.cgw(x, meta, m2) == True{} : Bool}:
  %Equal.sym(Bool, Hp.ImgOK.cgw(x, meta, m2), img.cg.Pair(True{}, x, meta, Hp.ImgOK.img0(x), m2), img.cg.cgw.eq(x, meta, m2)) :
    {_ == True{} : Bool}
  img.cg.pair_frame(True{}, x, meta, Hp.ImgOK.img0(x), m, m2, ha1, ha2,
    {(%img.cg.cgw.eq(x, meta, m) : {_ == True{} : Bool}; h) : {img.cg.Pair(True{}, x, meta, Hp.ImgOK.img0(x), m) == True{} : Bool}})


def img.cg.lframe(+x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +ha1: {I.ImgOK.agree.go(282n, 1, m, m2) == True{} : Bool},
  +ha2: {I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2) == True{} : Bool},
  +h: {Hp.ImgOK.low(x, m) == True{} : Bool}) -> {Hp.ImgOK.low(x, m2) == True{} : Bool}:
  %Equal.sym(Bool, Hp.ImgOK.low(x, m2), img.cg.Pair(False{}, x, Mc.Img.Trie.none{}, Hp.ImgOK.img0(x), m2), img.cg.low.eq(x, m2)) :
    {_ == True{} : Bool}
  img.cg.pair_frame(False{}, x, Mc.Img.Trie.none{}, Hp.ImgOK.img0(x), m, m2, ha1, ha2,
    {(%img.cg.low.eq(x, m) : {_ == True{} : Bool}; h) : {img.cg.Pair(False{}, x, Mc.Img.Trie.none{}, Hp.ImgOK.img0(x), m) == True{} : Bool}})


# cgw (any meta) and a meta-free snap of m2 to m give low of m2
def img.cg.low_of(+rq: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +meta2: Mc.Img.Trie, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h1: {img.cg.Pair(rq, x, meta, Hp.ImgOK.img0(x), m) == True{} : Bool},
  +h2: {img.cg.Pair(False{}, x, meta2, m, m2) == True{} : Bool}) -> {Hp.ImgOK.low(x, m2) == True{} : Bool}:
  %Equal.sym(Bool, Hp.ImgOK.low(x, m2), img.cg.Pair(False{}, x, Mc.Img.Trie.none{}, Hp.ImgOK.img0(x), m2), img.cg.low.eq(x, m2)) :
    {_ == True{} : Bool}
  img.cg.pair_trans(rq, x, meta, meta2, Mc.Img.Trie.none{}, Hp.ImgOK.img0(x), m, m2, h1, h2)


def img.cg.low_of_cg(+x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK.cg(x, m) == True{} : Bool}) -> {Hp.ImgOK.low(x, m) == True{} : Bool}:
  img.cg.low_of(True{}, x, Hp.CgMeta(Hp.Cx.ds(x)), Mc.Img.Trie.none{}, m, m,
    {(%img.cg.cg.eq(x, m) : {_ == True{} : Bool}; h) : {img.cg.Pair(True{}, x, Hp.CgMeta(Hp.Cx.ds(x)), Hp.ImgOK.img0(x), m) == True{} : Bool}},
    img.cg.pair_refl(False{}, x, Mc.Img.Trie.none{}, m))


def img.cg.start(+ds: List<&2, Bk.Def>, +k: U32, +first: U32) ->
  {Hp.ImgOK.cg(I.Cx.of(ds, k, first), Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{})) == True{} : Bool}:
  +x = I.Cx.of(ds, k, first)
  +m0 = Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{})
  +P = img.cg.Pair(True{}, x, Hp.CgMeta(Hp.Cx.ds(x)), Hp.ImgOK.img0(x), m0)
  %Equal.sym(Bool, Hp.ImgOK.cg(x, m0), P, img.cg.cg.eq(x, m0)) : {_ == True{} : Bool}
  %Equal.sym(Cr.Cir.Cells, Hp.ImgOK.img0(x), m0, img.cg.img0_eq(ds, k, first)) :
    {img.cg.Pair(True{}, x, Hp.CgMeta(Hp.Cx.ds(x)), _, m0) == True{} : Bool}
  img.cg.pair_refl(True{}, x, Hp.CgMeta(Hp.Cx.ds(x)), m0)

# m2 is m with a Ref/free cell's field 3 cut to its low 8 bits, or kept (a strip)
def img.cg.st(+m: Cr.Cir.Cells, +c: U32) -> Bool:
  U32.is_eq(Hp.Tg(m, c), Mc.T.ref()) || U32.is_eq(Hp.Tg(m, c), Mc.K.free())

def img.cg.SR.cell(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32) -> Bool:
  U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)) &&
    Bool.pick(Bool, img.cg.st(m, c), U32.is_eq(Hp.Fd(3n, m2, c), U32.and(Hp.Fd(3n, m, c), 255)), U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)))

def img.cg.SR.go(n: Nat, +c: U32, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+j:
      img.cg.SR.cell(m, m2, c) && img.cg.SR.go(j, U32.inc(c), m, m2)

def img.cg.SR(+x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells) -> Bool:
  img.cg.SR.go(282n, 1, m, m2) && img.cg.SR.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2)

def img.cg.SR.eq(+x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells) ->
  {img.cg.SR(x, m, m2) == (img.cg.SR.go(282n, 1, m, m2) && img.cg.SR.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2)) : Bool}:
  {==}

def img.cg.f3_up(st: Bool, +rt: Bool, +meta: Mc.Img.Trie, +rt3: Bool, +meta3: Mc.Img.Trie,
  +a2: U32, +a: U32, +b: U32, +mt: Maybe<&2, Bk.Term>, +mt3: Maybe<&2, Bk.Term>,
  +h1: {Hp.ImgOK.snap.f3(st, rt, meta, a, b, mt) == True{} : Bool},
  +h2: {Bool.pick(Bool, st, U32.is_eq(a2, U32.and(a, 255)), U32.is_eq(a2, a)) == True{} : Bool}) ->
  {Hp.ImgOK.snap.f3(st, rt3, meta3, a2, b, mt3) == True{} : Bool}:
  match st:
    case False{}:
      img.u32.eq_of(a2, b, Equal.trans(U32, a2, a, b, img.u32.eq_ok(a2, a, h2), img.u32.eq_ok(a, b, h1)))
    case True{}:
      +e = Equal.trans(U32, a2, U32.and(a, 255), U32.and(b, 255), img.u32.eq_ok(a2, U32.and(a, 255), h2),
        img.cg.low255(rt, meta, a, b, mt, h1))
      K.bool.or_l(U32.is_eq(a2, b) || U32.is_eq(a2, U32.and(b, 255)),
        U32.is_eq(U32.and(a2, 255), U32.and(b, 255)) && (Bool.not(rt3) || Hp.ImgOK.mb.refmeta(meta3, a2, mt3)),
        K.bool.or_r(U32.is_eq(a2, b), U32.is_eq(a2, U32.and(b, 255)), img.u32.eq_of(a2, U32.and(b, 255), e)))

def img.cg.f3_back(st: Bool, +meta: Mc.Img.Trie, +a2: U32, +a: U32, +mt: Maybe<&2, Bk.Term>,
  +h: {Bool.pick(Bool, st, U32.is_eq(a2, U32.and(a, 255)), U32.is_eq(a2, a)) == True{} : Bool}) ->
  {Hp.ImgOK.snap.f3(st, False{}, meta, a, a2, mt) == True{} : Bool}:
  match st:
    case False{}:
      img.u32.eq_of(a, a2, Equal.sym(U32, a2, a, img.u32.eq_ok(a2, a, h)))
    case True{}:
      +e2 = Equal.sym(U32, a2, U32.and(a, 255), img.u32.eq_ok(a2, U32.and(a, 255), h))
      +e : {U32.and(a, 255) == U32.and(a2, 255) : U32} =
        %e2 : {U32.and(a, 255) == U32.and(_, 255) : U32}
        Equal.sym(U32, U32.and(U32.and(a, 255), 255), U32.and(a, 255), img.cg.and_idemp(a, 255))
      K.bool.or_r(U32.is_eq(a, a2) || U32.is_eq(a, U32.and(a2, 255)),
        U32.is_eq(U32.and(a, 255), U32.and(a2, 255)) && (Bool.not(False{}) || Hp.ImgOK.mb.refmeta(meta, a, mt)),
        K.bool.and_i(U32.is_eq(U32.and(a, 255), U32.and(a2, 255)), Bool.not(False{}) || Hp.ImgOK.mb.refmeta(meta, a, mt),
          img.u32.eq_of(U32.and(a, 255), U32.and(a2, 255), e), {==}))

def img.cg.cell_up(+rq: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +meta3: Mc.Img.Trie,
  +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +h1: {Hp.ImgOK.snap.cell(rq, x, meta, m0, m, c) == True{} : Bool},
  +h2: {img.cg.SR.cell(m, m2, c) == True{} : Bool}) ->
  {Hp.ImgOK.snap.cell(True{}, x, meta3, m0, m2, c) == True{} : Bool}:
  +mt = Hp.V.img.at(Hp.Cx.img(x), c)
  +st0 = U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()) || U32.is_eq(Hp.Tg(m0, c), Mc.K.free())
  +p1 = U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c))
  +p2 = U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m0, c))
  +p3 = Hp.ImgOK.snap.f3(st0, rq && U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()), meta, Hp.Fd(3n, m, c), Hp.Fd(3n, m0, c), mt)
  +q1 = U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c))
  +q2 = U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c))
  +q3 = Bool.pick(Bool, img.cg.st(m, c), U32.is_eq(Hp.Fd(3n, m2, c), U32.and(Hp.Fd(3n, m, c), 255)), U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)))
  +e0a = img.u32.eq_ok(Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c), img.bool.and3_1(p1, p2, p3, h1))
  +e0b = img.u32.eq_ok(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), img.bool.and3_1(q1, q2, q3, h2))
  +e2a = img.u32.eq_ok(Hp.Fd(2n, m, c), Hp.Fd(2n, m0, c), img.bool.and3_2(p1, p2, p3, h1))
  +e2b = img.u32.eq_ok(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), img.bool.and3_2(q1, q2, q3, h2))
  +etg = Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c), e0a)
  +h3 = img.bool.and3_3(q1, q2, q3, h2)
  +h3b = {(%etg : {Bool.pick(Bool, U32.is_eq(_, Mc.T.ref()) || U32.is_eq(_, Mc.K.free()),
      U32.is_eq(Hp.Fd(3n, m2, c), U32.and(Hp.Fd(3n, m, c), 255)), U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c))) == True{} : Bool}; h3) :
    {Bool.pick(Bool, st0, U32.is_eq(Hp.Fd(3n, m2, c), U32.and(Hp.Fd(3n, m, c), 255)), U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c))) == True{} : Bool}}
  img.bool.and3_i(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m0, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m0, c)),
    Hp.ImgOK.snap.f3(st0, True{} && U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()), meta3, Hp.Fd(3n, m2, c), Hp.Fd(3n, m0, c), mt),
    img.u32.eq_of(Hp.Fd(0n, m2, c), Hp.Fd(0n, m0, c), Equal.trans(U32, Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c), e0b, e0a)),
    img.u32.eq_of(Hp.Fd(2n, m2, c), Hp.Fd(2n, m0, c), Equal.trans(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), Hp.Fd(2n, m0, c), e2b, e2a)),
    img.cg.f3_up(st0, rq && U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()), meta, True{} && U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()), meta3,
      Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), Hp.Fd(3n, m0, c), mt, mt, img.bool.and3_3(p1, p2, p3, h1), h3b))

def img.cg.cell_back(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +h: {img.cg.SR.cell(m, m2, c) == True{} : Bool}) ->
  {Hp.ImgOK.snap.cell(False{}, x, meta, m2, m, c) == True{} : Bool}:
  +mt = Hp.V.img.at(Hp.Cx.img(x), c)
  +q1 = U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c))
  +q2 = U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c))
  +q3 = Bool.pick(Bool, img.cg.st(m, c), U32.is_eq(Hp.Fd(3n, m2, c), U32.and(Hp.Fd(3n, m, c), 255)), U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)))
  +e0 = img.u32.eq_ok(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), img.bool.and3_1(q1, q2, q3, h))
  +e2 = img.u32.eq_ok(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), img.bool.and3_2(q1, q2, q3, h))
  +etg = Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m, c), Hp.Fd(0n, m2, c), Equal.sym(U32, Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0))
  +f = img.cg.f3_back(img.cg.st(m, c), meta, Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), mt, img.bool.and3_3(q1, q2, q3, h))
  +f2 = {(%etg : {Hp.ImgOK.snap.f3(U32.is_eq(_, Mc.T.ref()) || U32.is_eq(_, Mc.K.free()), False{}, meta,
      Hp.Fd(3n, m, c), Hp.Fd(3n, m2, c), mt) == True{} : Bool}; f) :
    {Hp.ImgOK.snap.f3(img.cg.st(m2, c), False{}, meta, Hp.Fd(3n, m, c), Hp.Fd(3n, m2, c), mt) == True{} : Bool}}
  img.bool.and3_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m2, c)), U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m2, c)),
    Hp.ImgOK.snap.f3(img.cg.st(m2, c), False{} && U32.is_eq(Hp.Tg(m2, c), Mc.T.ref()), meta, Hp.Fd(3n, m, c), Hp.Fd(3n, m2, c), mt),
    img.u32.eq_of(Hp.Fd(0n, m, c), Hp.Fd(0n, m2, c), Equal.sym(U32, Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0)),
    img.u32.eq_of(Hp.Fd(2n, m, c), Hp.Fd(2n, m2, c), Equal.sym(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), e2)),
    f2)

def img.cg.go_up(n: Nat, +c: U32, +rq: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +meta3: Mc.Img.Trie,
  +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h1: {Hp.ImgOK.snap.go(n, c, rq, x, meta, m0, m) == True{} : Bool},
  +h2: {img.cg.SR.go(n, c, m, m2) == True{} : Bool}) ->
  {Hp.ImgOK.snap.go(n, c, True{}, x, meta3, m0, m2) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      K.bool.and_i(Hp.ImgOK.snap.cell(True{}, x, meta3, m0, m2, c), Hp.ImgOK.snap.go(j, U32.inc(c), True{}, x, meta3, m0, m2),
        img.cg.cell_up(rq, x, meta, meta3, m0, m, m2, c,
          K.bool.and_l(Hp.ImgOK.snap.cell(rq, x, meta, m0, m, c), Hp.ImgOK.snap.go(j, U32.inc(c), rq, x, meta, m0, m), h1),
          K.bool.and_l(img.cg.SR.cell(m, m2, c), img.cg.SR.go(j, U32.inc(c), m, m2), h2)),
        img.cg.go_up(j, U32.inc(c), rq, x, meta, meta3, m0, m, m2,
          K.bool.and_r(Hp.ImgOK.snap.cell(rq, x, meta, m0, m, c), Hp.ImgOK.snap.go(j, U32.inc(c), rq, x, meta, m0, m), h1),
          K.bool.and_r(img.cg.SR.cell(m, m2, c), img.cg.SR.go(j, U32.inc(c), m, m2), h2)))

def img.cg.go_back(n: Nat, +c: U32, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {img.cg.SR.go(n, c, m, m2) == True{} : Bool}) ->
  {Hp.ImgOK.snap.go(n, c, False{}, x, meta, m2, m) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      K.bool.and_i(Hp.ImgOK.snap.cell(False{}, x, meta, m2, m, c), Hp.ImgOK.snap.go(j, U32.inc(c), False{}, x, meta, m2, m),
        img.cg.cell_back(x, meta, m, m2, c, K.bool.and_l(img.cg.SR.cell(m, m2, c), img.cg.SR.go(j, U32.inc(c), m, m2), h)),
        img.cg.go_back(j, U32.inc(c), x, meta, m, m2, K.bool.and_r(img.cg.SR.cell(m, m2, c), img.cg.SR.go(j, U32.inc(c), m, m2), h)))

def img.cg.pair_up(+rq: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +meta3: Mc.Img.Trie,
  +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h1: {img.cg.Pair(rq, x, meta, m0, m) == True{} : Bool},
  +h2: {img.cg.SR(x, m, m2) == True{} : Bool}) -> {img.cg.Pair(True{}, x, meta3, m0, m2) == True{} : Bool}:
  +n2 = Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)
  +hc1 = {(%img.cg.Pair.eq(rq, x, meta, m0, m) : {_ == True{} : Bool}; h1) :
    {Hp.ImgOK.snap.go(282n, 1, rq, x, meta, m0, m) && Hp.ImgOK.snap.go(n2, Mc.I.book(), rq, x, meta, m0, m) == True{} : Bool}}
  +hc2 = {(%img.cg.SR.eq(x, m, m2) : {_ == True{} : Bool}; h2) :
    {img.cg.SR.go(282n, 1, m, m2) && img.cg.SR.go(n2, Mc.I.book(), m, m2) == True{} : Bool}}
  %Equal.sym(Bool, img.cg.Pair(True{}, x, meta3, m0, m2),
    Hp.ImgOK.snap.go(282n, 1, True{}, x, meta3, m0, m2) && Hp.ImgOK.snap.go(n2, Mc.I.book(), True{}, x, meta3, m0, m2),
    img.cg.Pair.eq(True{}, x, meta3, m0, m2)) : {_ == True{} : Bool}
  K.bool.and_i(Hp.ImgOK.snap.go(282n, 1, True{}, x, meta3, m0, m2), Hp.ImgOK.snap.go(n2, Mc.I.book(), True{}, x, meta3, m0, m2),
    img.cg.go_up(282n, 1, rq, x, meta, meta3, m0, m, m2,
      K.bool.and_l(Hp.ImgOK.snap.go(282n, 1, rq, x, meta, m0, m), Hp.ImgOK.snap.go(n2, Mc.I.book(), rq, x, meta, m0, m), hc1),
      K.bool.and_l(img.cg.SR.go(282n, 1, m, m2), img.cg.SR.go(n2, Mc.I.book(), m, m2), hc2)),
    img.cg.go_up(n2, Mc.I.book(), rq, x, meta, meta3, m0, m, m2,
      K.bool.and_r(Hp.ImgOK.snap.go(282n, 1, rq, x, meta, m0, m), Hp.ImgOK.snap.go(n2, Mc.I.book(), rq, x, meta, m0, m), hc1),
      K.bool.and_r(img.cg.SR.go(282n, 1, m, m2), img.cg.SR.go(n2, Mc.I.book(), m, m2), hc2)))


def img.cg.pair_back(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {img.cg.SR(x, m, m2) == True{} : Bool}) -> {img.cg.Pair(False{}, x, meta, m2, m) == True{} : Bool}:
  +n2 = Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)
  +hc = {(%img.cg.SR.eq(x, m, m2) : {_ == True{} : Bool}; h) :
    {img.cg.SR.go(282n, 1, m, m2) && img.cg.SR.go(n2, Mc.I.book(), m, m2) == True{} : Bool}}
  %Equal.sym(Bool, img.cg.Pair(False{}, x, meta, m2, m),
    Hp.ImgOK.snap.go(282n, 1, False{}, x, meta, m2, m) && Hp.ImgOK.snap.go(n2, Mc.I.book(), False{}, x, meta, m2, m),
    img.cg.Pair.eq(False{}, x, meta, m2, m)) : {_ == True{} : Bool}
  K.bool.and_i(Hp.ImgOK.snap.go(282n, 1, False{}, x, meta, m2, m), Hp.ImgOK.snap.go(n2, Mc.I.book(), False{}, x, meta, m2, m),
    img.cg.go_back(282n, 1, x, meta, m, m2, K.bool.and_l(img.cg.SR.go(282n, 1, m, m2), img.cg.SR.go(n2, Mc.I.book(), m, m2), hc)),
    img.cg.go_back(n2, Mc.I.book(), x, meta, m, m2, K.bool.and_r(img.cg.SR.go(282n, 1, m, m2), img.cg.SR.go(n2, Mc.I.book(), m, m2), hc)))


# low of m and a strip m2 of m give cg of m2; cg of a strip m2 of m gives low of m
def img.cg.cg_of_strip(+x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {Hp.ImgOK.low(x, m) == True{} : Bool}, +hs: {img.cg.SR(x, m, m2) == True{} : Bool}) -> {Hp.ImgOK.cg(x, m2) == True{} : Bool}:
  %Equal.sym(Bool, Hp.ImgOK.cg(x, m2), img.cg.Pair(True{}, x, Hp.CgMeta(Hp.Cx.ds(x)), Hp.ImgOK.img0(x), m2), img.cg.cg.eq(x, m2)) :
    {_ == True{} : Bool}
  img.cg.pair_up(False{}, x, Mc.Img.Trie.none{}, Hp.CgMeta(Hp.Cx.ds(x)), Hp.ImgOK.img0(x), m, m2,
    {(%img.cg.low.eq(x, m) : {_ == True{} : Bool}; h) : {img.cg.Pair(False{}, x, Mc.Img.Trie.none{}, Hp.ImgOK.img0(x), m) == True{} : Bool}}, hs)


def img.cg.low_of_strip(+x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {Hp.ImgOK.cg(x, m2) == True{} : Bool}, +hs: {img.cg.SR(x, m, m2) == True{} : Bool}) -> {Hp.ImgOK.low(x, m) == True{} : Bool}:
  img.cg.low_of(True{}, x, Hp.CgMeta(Hp.Cx.ds(x)), Mc.Img.Trie.none{}, m2, m,
    {(%img.cg.cg.eq(x, m2) : {_ == True{} : Bool}; h) : {img.cg.Pair(True{}, x, Hp.CgMeta(Hp.Cx.ds(x)), Hp.ImgOK.img0(x), m2) == True{} : Bool}},
    img.cg.pair_back(x, Mc.Img.Trie.none{}, m, m2, hs))

# a low snap, with the meta at its Ref cells, is a full one
def img.cg.f3_meta(st: Bool, +rt: Bool, +meta: Mc.Img.Trie, +meta0: Mc.Img.Trie, +a: U32, +b: U32, +mt: Maybe<&2, Bk.Term>,
  +h: {Hp.ImgOK.snap.f3(st, False{}, meta0, a, b, mt) == True{} : Bool},
  +hr: {Bool.not(rt) || Hp.ImgOK.mb.refmeta(meta, a, mt) == True{} : Bool}) ->
  {Hp.ImgOK.snap.f3(st, rt, meta, a, b, mt) == True{} : Bool}:
  match st:
    case False{}:
      h
    case True{}:
      +A = U32.is_eq(a, b)
      +B = U32.is_eq(a, U32.and(b, 255))
      +C = U32.is_eq(U32.and(a, 255), U32.and(b, 255))
      +D = Bool.not(rt) || Hp.ImgOK.mb.refmeta(meta, a, mt)
      +D0 = Bool.not(False{}) || Hp.ImgOK.mb.refmeta(meta0, a, mt)
      K.bool.case(A, {Bool.or(Bool.or(A, B), Bool.and(C, D)) == True{} : Bool},
        ha => K.bool.or_l(A || B, C && D, K.bool.or_l(A, B, ha)),
        hna => K.bool.case(B, {Bool.or(Bool.or(A, B), Bool.and(C, D)) == True{} : Bool},
          hb => K.bool.or_l(A || B, C && D, K.bool.or_r(A, B, hb)),
          hnb =>
            +h1 = {(%hna : {Bool.or(Bool.or(_, B), Bool.and(C, D0)) == True{} : Bool}; h) :
              {Bool.or(Bool.or(False{}, B), Bool.and(C, D0)) == True{} : Bool}}
            +h2 = {(%hnb : {Bool.or(Bool.or(False{}, _), Bool.and(C, D0)) == True{} : Bool}; h1) :
              {Bool.or(Bool.or(False{}, False{}), Bool.and(C, D0)) == True{} : Bool}}
            K.bool.or_r(A || B, C && D, K.bool.and_i(C, D, K.bool.and_l(C, D0, h2), hr))))

def img.cg.cell_meta(+x: Hp.Cx, +meta: Mc.Img.Trie, +meta0: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +c: U32,
  +h: {Hp.ImgOK.snap.cell(False{}, x, meta0, m0, m, c) == True{} : Bool},
  +hr: {Bool.not(U32.is_eq(Hp.Tg(m0, c), Mc.T.ref())) || Hp.ImgOK.mb.refmeta(meta, Hp.Fd(3n, m, c), Hp.V.img.at(Hp.Cx.img(x), c)) == True{} : Bool}) ->
  {Hp.ImgOK.snap.cell(True{}, x, meta, m0, m, c) == True{} : Bool}:
  +mt = Hp.V.img.at(Hp.Cx.img(x), c)
  +st0 = U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()) || U32.is_eq(Hp.Tg(m0, c), Mc.K.free())
  +p1 = U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c))
  +p2 = U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m0, c))
  +p3 = Hp.ImgOK.snap.f3(st0, False{} && U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()), meta0, Hp.Fd(3n, m, c), Hp.Fd(3n, m0, c), mt)
  img.bool.and3_i(p1, p2, Hp.ImgOK.snap.f3(st0, True{} && U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()), meta, Hp.Fd(3n, m, c), Hp.Fd(3n, m0, c), mt),
    img.bool.and3_1(p1, p2, p3, h), img.bool.and3_2(p1, p2, p3, h),
    img.cg.f3_meta(st0, True{} && U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()), meta, meta0, Hp.Fd(3n, m, c), Hp.Fd(3n, m0, c), mt,
      img.bool.and3_3(p1, p2, p3, h), hr))

# the book range's count reaches im: 308 + (im - 307) = 1 + im
def img.cg.book_hi(+x: Hp.Cx, h307: N.Le(307n, U32.to_nat(Hp.Cx.im(x)))) ->
  N.Le(Nat.add(U32.to_nat(Mc.I.book()), Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)), 1n+U32.to_nat(Hp.Cx.im(x))):
  +esum = Equal.cong(Nat, Nat, z => 1n+z, Nat.add(307n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)), U32.to_nat(Hp.Cx.im(x)),
    img.nat.add_sub(U32.to_nat(Hp.Cx.im(x)), 307n, h307))
  (%Equal.sym(Nat, Nat.add(308n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)), 1n+U32.to_nat(Hp.Cx.im(x)), esum) :
    N.Le(_, 1n+U32.to_nat(Hp.Cx.im(x))); N.le_refl(1n+U32.to_nat(Hp.Cx.im(x))))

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
    case 1n+(+j):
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

def img.agree.go.drop(k: Nat, +n: Nat, +c: U32, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +ha: {I.ImgOK.agree.go(Nat.add(k, n), c, m, m2) == True{} : Bool}) ->
  {I.ImgOK.agree.go(n, img.up(k, c), m, m2) == True{} : Bool}:
  match k:
    case 0n:
      ha
    case 1n+kp:
      img.agree.go.drop(kp, n, U32.inc(c), m, m2,
        K.bool.and_r(Hp.V.same(m, m2, c), I.ImgOK.agree.go(Nat.add(kp, n), U32.inc(c), m, m2), ha))

def img.frame.same.lo(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha1: {I.ImgOK.agree.go(282n, 1, m, m2) == True{} : Bool},
  h1: N.Le(1n, U32.to_nat(c)), h282: N.Le(U32.to_nat(c), 282n)) -> {Hp.V.same(m, m2, c) == True{} : Bool}:
  img.agree.go.get(282n, 1, m, m2, c, ha1, h1, h282)

def img.frame.same.hi(+im: U32, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  h307: N.Le(307n, U32.to_nat(im)),
  +ha2: {I.ImgOK.agree.go(Nat.sub(U32.to_nat(im), 307n), Mc.I.book(), m, m2) == True{} : Bool},
  h308: N.Le(308n, U32.to_nat(c)), him: N.Le(U32.to_nat(c), U32.to_nat(im))) -> {Hp.V.same(m, m2, c) == True{} : Bool}:
  +esum = Equal.cong(Nat, Nat, z => 1n+z, Nat.add(307n, Nat.sub(U32.to_nat(im), 307n)), U32.to_nat(im),
    img.nat.add_sub(U32.to_nat(im), 307n, h307))
  img.agree.go.get(Nat.sub(U32.to_nat(im), 307n), Mc.I.book(), m, m2, c, ha2, h308,
    (%Equal.sym(Nat, Nat.add(308n, Nat.sub(U32.to_nat(im), 307n)), 1n+U32.to_nat(im), esum) : N.Le(1n+U32.to_nat(c), _); him))

def img.frame.same.in(+x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  h307: N.Le(307n, U32.to_nat(Hp.Cx.im(x))),
  +ha1: {I.ImgOK.agree.go(282n, 1, m, m2) == True{} : Bool},
  +ha2: {I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2) == True{} : Bool},
  +hin: {Hp.ImgOK.in(x, c) == True{} : Bool}) -> {Hp.V.same(m, m2, c) == True{} : Bool}:
  K.bool.case(U32.is_le(1, c) && U32.is_le(c, 282), {Hp.V.same(m, m2, c) == True{} : Bool},
    hlo =>
      img.frame.same.lo(m, m2, c, ha1,
        img.u32.le_le(1, c, K.bool.and_l(U32.is_le(1, c), U32.is_le(c, 282), hlo)),
        img.u32.le_le(c, 282, K.bool.and_r(U32.is_le(1, c), U32.is_le(c, 282), hlo))),
    hnlo =>
      +hhi = {(%hnlo : {Bool.or(_, Bool.and(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)))) == True{} : Bool}; hin) : {Bool.and(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x))) == True{} : Bool}}
      +h308 = img.u32.le_le(Mc.I.book(), c, K.bool.and_l(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)), hhi))
      +him = img.u32.le_le(c, Hp.Cx.im(x), K.bool.and_r(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)), hhi))
      img.frame.same.hi(Hp.Cx.im(x), m, m2, c, h307, ha2, h308, him))

def img.frame.agree(cs: List<&2, U32>, +x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h307: N.Le(307n, U32.to_nat(Hp.Cx.im(x))),
  +ha1: {I.ImgOK.agree.go(282n, 1, m, m2) == True{} : Bool},
  +ha2: {I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2) == True{} : Bool},
  +hw: {Hp.ImgOK.within(cs, x) == True{} : Bool}) -> {Hp.Agree(cs, m, m2) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2),
        img.frame.same.in(x, m, m2, c, h307, ha1, ha2, K.bool.and_l(Hp.ImgOK.in(x, c), Hp.ImgOK.within(rest, x), hw)),
        img.frame.agree(rest, x, m, m2, h307, ha1, ha2, K.bool.and_r(Hp.ImgOK.in(x, c), Hp.ImgOK.within(rest, x), hw)))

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
      U32.and(Hs.Tbl.mask(U32.and(w, 63)), U32.not(U32.shrn(U32.and(w, 24576), 13n))), Hs.Tbl.mask(U32.and(w, 63))),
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
      +t3 = Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])
      +t2 = Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), t3)
      +hsame = K.bool.and_l(Hp.V.same(m, m2, c), Hp.Agree(t2, m, m2), ha)
      +ha2 = K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(t2, m, m2), ha)
      +ha3 = img.agree.app_r(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), t3, m, m2, ha2)
      +e0 = img.same.f0(m, m2, c, hsame)
      +emk = img.frame.mask(m, m2, c, e0)
      +e2 = img.same.f2(m, m2, c, hsame)
      +e3 = img.same.f3(m, m2, c, hsame)
      +r3 = img.frame.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [], [], {==},
        hz => Equal.trans(List<&2, U32>, Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Equal.cong(U32, List<&2, U32>, z => Hp.V.cells(f, m2, z), Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), e3),
          img.frame.cells(f, m, m2, Hp.Fd(3n, m, c), img.agree.app_l(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [], m, m2, hz, ha3))))
      +r2 = img.frame.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m2, c)), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)), []), t3, r3,
        hz => Equal.trans(List<&2, U32>, Hp.V.cells(f, m2, Hp.Fd(2n, m2, c)), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Equal.cong(U32, List<&2, U32>, z => Hp.V.cells(f, m2, z), Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), e2),
          img.frame.cells(f, m, m2, Hp.Fd(2n, m, c), img.agree.app_l(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), t3, m, m2, hz, ha2))))
      %Equal.sym(U32, mk2, mk, emk) :
        {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m2, c)),
          Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)), []))} == Con{c, t2} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m2, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)), [])), t2, r2)

def img.frame.agree_head(g: Nat, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  h1: N.Le(1n, g), +ha: {Hp.Agree(Hp.V.cells(g, m, c), m, m2) == True{} : Bool}) ->
  {Hp.V.same(m, m2, c) == True{} : Bool}:
  match g:
    case 0n:
      Empty.absurd({Hp.V.same(m, m2, c) == True{} : Bool}, h1)
    case 1n++f:
      +mk = Hp.V.mask(m, c)
      +tl = Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))
      K.bool.and_l(Hp.V.same(m, m2, c), Hp.Agree(tl, m, m2), ha)

def img.frame.at(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  h307: N.Le(307n, U32.to_nat(Hp.Cx.im(x))), hg: N.Le(1n, g),
  +ha1: {I.ImgOK.agree.go(282n, 1, m, m2) == True{} : Bool},
  +ha2: {I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2) == True{} : Bool},
  +hat: {Hp.ImgOK.at(g, x, m, c, t) == True{} : Bool}) -> {Hp.ImgOK.at(g, x, m2, c, t) == True{} : Bool}:
  +hst = img.bool.and3_1(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, m, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(g, m, c), x), hat)
  +hvi = img.bool.and3_2(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, m, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(g, m, c), x), hat)
  +hwi = img.bool.and3_3(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, m, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(g, m, c), x), hat)
  +hag = img.frame.agree(Hp.V.cells(g, m, c), x, m, m2, h307, ha1, ha2, hwi)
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
  h307: N.Le(307n, U32.to_nat(Hp.Cx.im(x))), hg: N.Le(1n, g),
  h1: N.Le(1n, U32.to_nat(Mc.I.lab(i))), h282: N.Le(U32.to_nat(Mc.I.lab(i)), 282n),
  +ha1: {I.ImgOK.agree.go(282n, 1, m, m2) == True{} : Bool},
  +ha2: {I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2) == True{} : Bool},
  +hl: {Hp.ImgOK.lab(g, x, m, i, k) == True{} : Bool}) -> {Hp.ImgOK.lab(g, x, m2, i, k) == True{} : Bool}:
  +hf2 = K.bool.and_l(U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(i)), i), Hp.ImgOK.at(g, x, m, Mc.I.lab(i), Bk.Term.Lab{k}), hl)
  +hat = K.bool.and_r(U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(i)), i), Hp.ImgOK.at(g, x, m, Mc.I.lab(i), Bk.Term.Lab{k}), hl)
  +e2 = img.same.f2(m, m2, Mc.I.lab(i), img.frame.same.lo(m, m2, Mc.I.lab(i), ha1, h1, h282))
  +hf2_2 = Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, m2, Mc.I.lab(i)), i), U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(i)), i), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, i), Hp.Fd(2n, m2, Mc.I.lab(i)), Hp.Fd(2n, m, Mc.I.lab(i)), e2), hf2)
  K.bool.and_i(U32.is_eq(Hp.Fd(2n, m2, Mc.I.lab(i)), i), Hp.ImgOK.at(g, x, m2, Mc.I.lab(i), Bk.Term.Lab{k}),
    hf2_2, img.frame.at(g, x, m, m2, Mc.I.lab(i), Bk.Term.Lab{k}, h307, hg, ha1, ha2, hat))

def img.frame.fixed(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h307: N.Le(307n, U32.to_nat(Hp.Cx.im(x))), +hg: N.Le(1n, g),
  +ha1: {I.ImgOK.agree.go(282n, 1, m, m2) == True{} : Bool},
  +ha2: {I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2) == True{} : Bool},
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
  +p11 = p10 && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main())
  +p12 = p11 && Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32())
  +p13 = p12 && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero())
  +p14 = p13 && Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ())
  +p15 = p14 && Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt())
  +p16 = p15 && Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq())
  +p17 = p16 && Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt())
  +p18 = p17 && Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([]))
  +p19 = p18 && Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{}))
  +p20 = p19 && Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{}))
  +p21 = p20 && Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{}))
  +p22 = p21 && Hp.ImgOK.at(g, x, m, Mc.I.zero(), Hp.V.nat(0n))
  +p23 = p22 && Hp.ImgOK.at(g, x, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []))
  +p24 = p23 && Hp.ImgOK.at(g, x, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []))
  +p25 = p24 && Hp.ImgOK.at(g, x, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []))
  +h25 = K.bool.and_l(p25, Hp.ImgOK.at(g, x, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +h24 = K.bool.and_l(p24, Hp.ImgOK.at(g, x, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h25)
  +h23 = K.bool.and_l(p23, Hp.ImgOK.at(g, x, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h24)
  +h22 = K.bool.and_l(p22, Hp.ImgOK.at(g, x, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h23)
  +h21 = K.bool.and_l(p21, Hp.ImgOK.at(g, x, m, Mc.I.zero(), Hp.V.nat(0n)), h22)
  +h20 = K.bool.and_l(p20, Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h21)
  +h19 = K.bool.and_l(p19, Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})), h20)
  +h18 = K.bool.and_l(p18, Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})), h19)
  +h17 = K.bool.and_l(p17, Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])), h18)
  +h16 = K.bool.and_l(p16, Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt()), h17)
  +h15 = K.bool.and_l(p15, Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq()), h16)
  +h14 = K.bool.and_l(p14, Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt()), h15)
  +h13 = K.bool.and_l(p13, Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()), h14)
  +h12 = K.bool.and_l(p12, Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()), h13)
  +h11 = K.bool.and_l(p11, Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()), h12)
  +h10 = K.bool.and_l(p10, Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()), h11)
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
  +q11 = q10 && Hp.ImgOK.lab(g, x, m2, Mc.N.main(), Pg.Program.name.main())
  +q12 = q11 && Hp.ImgOK.lab(g, x, m2, Mc.N.u32(), Mc.Img.name.u32())
  +q13 = q12 && Hp.ImgOK.lab(g, x, m2, Mc.N.zero(), Mc.Img.name.zero())
  +q14 = q13 && Hp.ImgOK.lab(g, x, m2, Mc.N.succ(), Mc.Img.name.succ())
  +q15 = q14 && Hp.ImgOK.lab(g, x, m2, Mc.N.lt(), Mc.Img.name.lt())
  +q16 = q15 && Hp.ImgOK.lab(g, x, m2, Mc.N.eq(), Mc.Img.name.eq())
  +q17 = q16 && Hp.ImgOK.lab(g, x, m2, Mc.N.gt(), Mc.Img.name.gt())
  +q18 = q17 && Hp.ImgOK.at(g, x, m2, Mc.I.nil(), Pg.Program.bytes([]))
  +q19 = q18 && Hp.ImgOK.at(g, x, m2, Mc.I.true(), Pg.Program.bit(True{}))
  +q20 = q19 && Hp.ImgOK.at(g, x, m2, Mc.I.false(), Pg.Program.bit(False{}))
  +q21 = q20 && Hp.ImgOK.at(g, x, m2, Mc.I.wnil(), Pg.Program.word(0n, WNil{}))
  +q22 = q21 && Hp.ImgOK.at(g, x, m2, Mc.I.zero(), Hp.V.nat(0n))
  +q23 = q22 && Hp.ImgOK.at(g, x, m2, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []))
  +q24 = q23 && Hp.ImgOK.at(g, x, m2, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []))
  +q25 = q24 && Hp.ImgOK.at(g, x, m2, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []))
  +r1 = img.frame.lab(g, x, m, m2, Mc.N.unit(), Pg.Program.name.unit(), h307, hg, Unit{}, Unit{}, ha1, ha2, h1)
  +r2 = K.bool.and_i(q1, Hp.ImgOK.lab(g, x, m2, Mc.N.nil(), Pg.Program.name.nil()), r1,
    img.frame.lab(g, x, m, m2, Mc.N.nil(), Pg.Program.name.nil(), h307, hg, Unit{}, Unit{}, ha1, ha2,
      K.bool.and_r(p1, Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()), h2)))
  +r3 = K.bool.and_i(q2, Hp.ImgOK.lab(g, x, m2, Mc.N.con(), Pg.Program.name.con()), r2,
    img.frame.lab(g, x, m, m2, Mc.N.con(), Pg.Program.name.con(), h307, hg, Unit{}, Unit{}, ha1, ha2,
      K.bool.and_r(p2, Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()), h3)))
  +r4 = K.bool.and_i(q3, Hp.ImgOK.lab(g, x, m2, Mc.N.wnil(), Pg.Program.name.wnil()), r3,
    img.frame.lab(g, x, m, m2, Mc.N.wnil(), Pg.Program.name.wnil(), h307, hg, Unit{}, Unit{}, ha1, ha2,
      K.bool.and_r(p3, Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()), h4)))
  +r5 = K.bool.and_i(q4, Hp.ImgOK.lab(g, x, m2, Mc.N.wcon(), Pg.Program.name.wcon()), r4,
    img.frame.lab(g, x, m, m2, Mc.N.wcon(), Pg.Program.name.wcon(), h307, hg, Unit{}, Unit{}, ha1, ha2,
      K.bool.and_r(p4, Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()), h5)))
  +r6 = K.bool.and_i(q5, Hp.ImgOK.lab(g, x, m2, Mc.N.true(), Pg.Program.name.true()), r5,
    img.frame.lab(g, x, m, m2, Mc.N.true(), Pg.Program.name.true(), h307, hg, Unit{}, Unit{}, ha1, ha2,
      K.bool.and_r(p5, Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()), h6)))
  +r7 = K.bool.and_i(q6, Hp.ImgOK.lab(g, x, m2, Mc.N.false(), Pg.Program.name.false()), r6,
    img.frame.lab(g, x, m, m2, Mc.N.false(), Pg.Program.name.false(), h307, hg, Unit{}, Unit{}, ha1, ha2,
      K.bool.and_r(p6, Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()), h7)))
  +r8 = K.bool.and_i(q7, Hp.ImgOK.lab(g, x, m2, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), r7,
    img.frame.lab(g, x, m, m2, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{}), h307, hg, Unit{}, Unit{}, ha1, ha2,
      K.bool.and_r(p7, Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), h8)))
  +r9 = K.bool.and_i(q8, Hp.ImgOK.lab(g, x, m2, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), r8,
    img.frame.lab(g, x, m, m2, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{}), h307, hg, Unit{}, Unit{}, ha1, ha2,
      K.bool.and_r(p8, Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), h9)))
  +r10 = K.bool.and_i(q9, Hp.ImgOK.lab(g, x, m2, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), r9,
    img.frame.lab(g, x, m, m2, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{}), h307, hg, Unit{}, Unit{}, ha1, ha2,
      K.bool.and_r(p9, Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), h10)))
  +r11 = K.bool.and_i(q10, Hp.ImgOK.lab(g, x, m2, Mc.N.main(), Pg.Program.name.main()), r10,
    img.frame.lab(g, x, m, m2, Mc.N.main(), Pg.Program.name.main(), h307, hg, Unit{}, Unit{}, ha1, ha2,
      K.bool.and_r(p10, Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()), h11)))
  +r12 = K.bool.and_i(q11, Hp.ImgOK.lab(g, x, m2, Mc.N.u32(), Mc.Img.name.u32()), r11,
    img.frame.lab(g, x, m, m2, Mc.N.u32(), Mc.Img.name.u32(), h307, hg, Unit{}, Unit{}, ha1, ha2,
      K.bool.and_r(p11, Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()), h12)))
  +r13 = K.bool.and_i(q12, Hp.ImgOK.lab(g, x, m2, Mc.N.zero(), Mc.Img.name.zero()), r12,
    img.frame.lab(g, x, m, m2, Mc.N.zero(), Mc.Img.name.zero(), h307, hg, Unit{}, Unit{}, ha1, ha2,
      K.bool.and_r(p12, Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()), h13)))
  +r14 = K.bool.and_i(q13, Hp.ImgOK.lab(g, x, m2, Mc.N.succ(), Mc.Img.name.succ()), r13,
    img.frame.lab(g, x, m, m2, Mc.N.succ(), Mc.Img.name.succ(), h307, hg, Unit{}, Unit{}, ha1, ha2,
      K.bool.and_r(p13, Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()), h14)))
  +r15 = K.bool.and_i(q14, Hp.ImgOK.lab(g, x, m2, Mc.N.lt(), Mc.Img.name.lt()), r14,
    img.frame.lab(g, x, m, m2, Mc.N.lt(), Mc.Img.name.lt(), h307, hg, Unit{}, Unit{}, ha1, ha2,
      K.bool.and_r(p14, Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt()), h15)))
  +r16 = K.bool.and_i(q15, Hp.ImgOK.lab(g, x, m2, Mc.N.eq(), Mc.Img.name.eq()), r15,
    img.frame.lab(g, x, m, m2, Mc.N.eq(), Mc.Img.name.eq(), h307, hg, Unit{}, Unit{}, ha1, ha2,
      K.bool.and_r(p15, Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq()), h16)))
  +r17 = K.bool.and_i(q16, Hp.ImgOK.lab(g, x, m2, Mc.N.gt(), Mc.Img.name.gt()), r16,
    img.frame.lab(g, x, m, m2, Mc.N.gt(), Mc.Img.name.gt(), h307, hg, Unit{}, Unit{}, ha1, ha2,
      K.bool.and_r(p16, Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt()), h17)))
  +r18 = K.bool.and_i(q17, Hp.ImgOK.at(g, x, m2, Mc.I.nil(), Pg.Program.bytes([])), r17,
    img.frame.at(g, x, m, m2, Mc.I.nil(), Pg.Program.bytes([]), h307, hg, ha1, ha2,
      K.bool.and_r(p17, Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])), h18)))
  +r19 = K.bool.and_i(q18, Hp.ImgOK.at(g, x, m2, Mc.I.true(), Pg.Program.bit(True{})), r18,
    img.frame.at(g, x, m, m2, Mc.I.true(), Pg.Program.bit(True{}), h307, hg, ha1, ha2,
      K.bool.and_r(p18, Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})), h19)))
  +r20 = K.bool.and_i(q19, Hp.ImgOK.at(g, x, m2, Mc.I.false(), Pg.Program.bit(False{})), r19,
    img.frame.at(g, x, m, m2, Mc.I.false(), Pg.Program.bit(False{}), h307, hg, ha1, ha2,
      K.bool.and_r(p19, Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})), h20)))
  +r21 = K.bool.and_i(q20, Hp.ImgOK.at(g, x, m2, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), r20,
    img.frame.at(g, x, m, m2, Mc.I.wnil(), Pg.Program.word(0n, WNil{}), h307, hg, ha1, ha2,
      K.bool.and_r(p20, Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h21)))
  +r22 = K.bool.and_i(q21, Hp.ImgOK.at(g, x, m2, Mc.I.zero(), Hp.V.nat(0n)), r21,
    img.frame.at(g, x, m, m2, Mc.I.zero(), Hp.V.nat(0n), h307, hg, ha1, ha2,
      K.bool.and_r(p21, Hp.ImgOK.at(g, x, m, Mc.I.zero(), Hp.V.nat(0n)), h22)))
  +r23 = K.bool.and_i(q22, Hp.ImgOK.at(g, x, m2, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), r22,
    img.frame.at(g, x, m, m2, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []), h307, hg, ha1, ha2,
      K.bool.and_r(p22, Hp.ImgOK.at(g, x, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h23)))
  +r24 = K.bool.and_i(q23, Hp.ImgOK.at(g, x, m2, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), r23,
    img.frame.at(g, x, m, m2, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []), h307, hg, ha1, ha2,
      K.bool.and_r(p23, Hp.ImgOK.at(g, x, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h24)))
  +r25 = K.bool.and_i(q24, Hp.ImgOK.at(g, x, m2, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), r24,
    img.frame.at(g, x, m, m2, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []), h307, hg, ha1, ha2,
      K.bool.and_r(p24, Hp.ImgOK.at(g, x, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h25)))
  K.bool.and_i(q25, Hp.ImgOK.at(g, x, m2, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), r25,
    img.frame.at(g, x, m, m2, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}, h307, hg, ha1, ha2,
      K.bool.and_r(p25, Hp.ImgOK.at(g, x, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)))

def img.frame.W2(n: Nat, a: Word(n), b: Word(n)) -> {Word.adc(n, a, b, False{}, True{}) == Word.inc(n, Word.adc(n, a, b, False{}, False{})) : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b:
        case WCon{False{}, +x} WCon{False{}, +y}:
          {==}
        case WCon{False{}, +x} WCon{True{}, +y}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.adc(p, x, y, False{}, True{}), Word.inc(p, Word.adc(p, x, y, False{}, False{})), img.frame.W2(p, x, y))
        case WCon{True{}, +x} WCon{False{}, +y}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.adc(p, x, y, False{}, True{}), Word.inc(p, Word.adc(p, x, y, False{}, False{})), img.frame.W2(p, x, y))
        case WCon{True{}, +x} WCon{True{}, +y}:
          {==}

def img.frame.W1(n: Nat, a: Word(n), b: Word(n), c: Bool) -> {Word.adc(n, a, Word.inc(n, b), False{}, c) == Word.inc(n, Word.adc(n, a, b, False{}, c)) : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b c:
        case WCon{False{}, +x} WCon{False{}, +y} False{}:
          {==}
        case WCon{False{}, +x} WCon{False{}, +y} True{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.adc(p, x, y, False{}, True{}), Word.inc(p, Word.adc(p, x, y, False{}, False{})), img.frame.W2(p, x, y))
        case WCon{True{}, +x} WCon{False{}, +y} False{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.adc(p, x, y, False{}, True{}), Word.inc(p, Word.adc(p, x, y, False{}, False{})), img.frame.W2(p, x, y))
        case WCon{True{}, +x} WCon{False{}, +y} True{}:
          {==}
        case WCon{False{}, +x} WCon{True{}, +y} False{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.adc(p, x, Word.inc(p, y), False{}, False{}), Word.inc(p, Word.adc(p, x, y, False{}, False{})), img.frame.W1(p, x, y, False{}))
        case WCon{False{}, +x} WCon{True{}, +y} True{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.adc(p, x, Word.inc(p, y), False{}, False{}), Word.adc(p, x, y, False{}, True{}),
            Equal.trans(Word(p), Word.adc(p, x, Word.inc(p, y), False{}, False{}), Word.inc(p, Word.adc(p, x, y, False{}, False{})), Word.adc(p, x, y, False{}, True{}),
              img.frame.W1(p, x, y, False{}), Equal.sym(Word(p), Word.adc(p, x, y, False{}, True{}), Word.inc(p, Word.adc(p, x, y, False{}, False{})), img.frame.W2(p, x, y))))
        case WCon{True{}, +x} WCon{True{}, +y} False{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.adc(p, x, Word.inc(p, y), False{}, False{}), Word.adc(p, x, y, False{}, True{}),
            Equal.trans(Word(p), Word.adc(p, x, Word.inc(p, y), False{}, False{}), Word.inc(p, Word.adc(p, x, y, False{}, False{})), Word.adc(p, x, y, False{}, True{}),
              img.frame.W1(p, x, y, False{}), Equal.sym(Word(p), Word.adc(p, x, y, False{}, True{}), Word.inc(p, Word.adc(p, x, y, False{}, False{})), img.frame.W2(p, x, y))))
        case WCon{True{}, +x} WCon{True{}, +y} True{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.adc(p, x, Word.inc(p, y), False{}, True{}), Word.inc(p, Word.adc(p, x, y, False{}, True{})), img.frame.W1(p, x, y, True{}))

def img.frame.add_inc(+a: U32, +b: U32) -> {U32.add(a, U32.inc(b)) == U32.inc(U32.add(a, b)) : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.adc(32n, x, Word.inc(32n, y), False{}, False{}), Word.inc(32n, Word.adc(32n, x, y, False{}, False{})),
        img.frame.W1(32n, x, y, False{}))

def img.frame.bytes.go(n: Nat, +i: U32, +c: U32, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +ec: {U32.add(Mc.I.cache(), i) == c : U32},
  +ha: {I.ImgOK.agree.go(n, c, m, m2) == True{} : Bool},
  +hb: {Hp.ImgOK.bytes.go(n, i, m) == True{} : Bool}) -> {Hp.ImgOK.bytes.go(n, i, m2) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      +ca = U32.add(Mc.I.cache(), i)
      +hsame = K.bool.and_l(Hp.V.same(m, m2, c), I.ImgOK.agree.go(j, U32.inc(c), m, m2), ha)
      +har = K.bool.and_r(Hp.V.same(m, m2, c), I.ImgOK.agree.go(j, U32.inc(c), m, m2), ha)
      +hsame_ca = {(%Equal.sym(U32, ca, c, ec) : {Hp.V.same(m, m2, _) == True{} : Bool}; hsame) : {Hp.V.same(m, m2, ca) == True{} : Bool}}
      +e0 = img.same.f0(m, m2, ca, hsame_ca)
      +e2 = img.same.f2(m, m2, ca, hsame_ca)
      +e3 = img.same.f3(m, m2, ca, hsame_ca)
      +q0 = Equal.trans(Bool, U32.is_eq(Hp.Fd(0n, m2, ca), Mc.M.h.word_static()), U32.is_eq(Hp.Fd(0n, m, ca), Mc.M.h.word_static()), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.M.h.word_static()), Hp.Fd(0n, m2, ca), Hp.Fd(0n, m, ca), e0),
        img.bool.and4_1(U32.is_eq(Hp.Fd(0n, m, ca), Mc.M.h.word_static()), U32.is_eq(Hp.Fd(2n, m, ca), 8),
          U32.is_eq(Hp.Fd(3n, m, ca), i), Hp.ImgOK.bytes.go(j, U32.inc(i), m), hb))
      +q2 = Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, m2, ca), 8), U32.is_eq(Hp.Fd(2n, m, ca), 8), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, 8), Hp.Fd(2n, m2, ca), Hp.Fd(2n, m, ca), e2),
        img.bool.and4_2(U32.is_eq(Hp.Fd(0n, m, ca), Mc.M.h.word_static()), U32.is_eq(Hp.Fd(2n, m, ca), 8),
          U32.is_eq(Hp.Fd(3n, m, ca), i), Hp.ImgOK.bytes.go(j, U32.inc(i), m), hb))
      +q3 = Equal.trans(Bool, U32.is_eq(Hp.Fd(3n, m2, ca), i), U32.is_eq(Hp.Fd(3n, m, ca), i), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, i), Hp.Fd(3n, m2, ca), Hp.Fd(3n, m, ca), e3),
        img.bool.and4_3(U32.is_eq(Hp.Fd(0n, m, ca), Mc.M.h.word_static()), U32.is_eq(Hp.Fd(2n, m, ca), 8),
          U32.is_eq(Hp.Fd(3n, m, ca), i), Hp.ImgOK.bytes.go(j, U32.inc(i), m), hb))
      +hbr = img.bool.and4_4(U32.is_eq(Hp.Fd(0n, m, ca), Mc.M.h.word_static()), U32.is_eq(Hp.Fd(2n, m, ca), 8),
        U32.is_eq(Hp.Fd(3n, m, ca), i), Hp.ImgOK.bytes.go(j, U32.inc(i), m), hb)
      +ec2 = Equal.trans(U32, U32.add(Mc.I.cache(), U32.inc(i)), U32.inc(ca), U32.inc(c),
        img.frame.add_inc(Mc.I.cache(), i), Equal.cong(U32, U32, z => U32.inc(z), ca, c, ec))
      img.bool.and4_i(U32.is_eq(Hp.Fd(0n, m2, ca), Mc.M.h.word_static()), U32.is_eq(Hp.Fd(2n, m2, ca), 8),
        U32.is_eq(Hp.Fd(3n, m2, ca), i), Hp.ImgOK.bytes.go(j, U32.inc(i), m2),
        q0, q2, q3, img.frame.bytes.go(j, U32.inc(i), U32.inc(c), m, m2, ec2, har, hbr))

def img.frame.bytes(n: Nat, +i: U32, +c: U32, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +ec: {U32.add(Mc.I.cache(), i) == c : U32},
  +ha: {I.ImgOK.agree.go(n, c, m, m2) == True{} : Bool},
  +hb: {Hp.ImgOK.bytes(n, i, m) == True{} : Bool}) -> {Hp.ImgOK.bytes(n, i, m2) == True{} : Bool}:
  %Equal.sym(Bool, Hp.ImgOK.bytes(n, i, m2), Hp.ImgOK.bytes.go(n, i, m2), Hp.ImgOK.bytes.eq(n, i, m2)) : {_ == True{} : Bool}
  img.frame.bytes.go(n, i, c, m, m2, ec, ha, (%Hp.ImgOK.bytes.eq(n, i, m) : {_ == True{} : Bool}; hb))

def img.frame.table(cs: List<&2, Cr.Cir.Cell>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +at: U32,
  +ha: {I.ImgOK.agree.tbl(List.length(&2, Cr.Cir.Cell, cs), at, m, m2) == True{} : Bool},
  +ht: {Hp.ImgOK.table(cs, m, at) == True{} : Bool}) -> {Hp.ImgOK.table(cs, m2, at) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{Cr.Cir.Cell{_, +a, +b, +d}, +rest}:
      +h1 = img.u32.eq_ok(Hp.Fd(1n, m2, at), Hp.Fd(1n, m, at),
        img.bool.and4_1(U32.is_eq(Hp.Fd(1n, m2, at), Hp.Fd(1n, m, at)), U32.is_eq(Hp.Fd(2n, m2, at), Hp.Fd(2n, m, at)),
          U32.is_eq(Hp.Fd(3n, m2, at), Hp.Fd(3n, m, at)), I.ImgOK.agree.tbl(List.length(&2, Cr.Cir.Cell, rest), U32.inc(at), m, m2), ha))
      +h2 = img.u32.eq_ok(Hp.Fd(2n, m2, at), Hp.Fd(2n, m, at),
        img.bool.and4_2(U32.is_eq(Hp.Fd(1n, m2, at), Hp.Fd(1n, m, at)), U32.is_eq(Hp.Fd(2n, m2, at), Hp.Fd(2n, m, at)),
          U32.is_eq(Hp.Fd(3n, m2, at), Hp.Fd(3n, m, at)), I.ImgOK.agree.tbl(List.length(&2, Cr.Cir.Cell, rest), U32.inc(at), m, m2), ha))
      +h3 = img.u32.eq_ok(Hp.Fd(3n, m2, at), Hp.Fd(3n, m, at),
        img.bool.and4_3(U32.is_eq(Hp.Fd(1n, m2, at), Hp.Fd(1n, m, at)), U32.is_eq(Hp.Fd(2n, m2, at), Hp.Fd(2n, m, at)),
          U32.is_eq(Hp.Fd(3n, m2, at), Hp.Fd(3n, m, at)), I.ImgOK.agree.tbl(List.length(&2, Cr.Cir.Cell, rest), U32.inc(at), m, m2), ha))
      +har = img.bool.and4_4(U32.is_eq(Hp.Fd(1n, m2, at), Hp.Fd(1n, m, at)), U32.is_eq(Hp.Fd(2n, m2, at), Hp.Fd(2n, m, at)),
        U32.is_eq(Hp.Fd(3n, m2, at), Hp.Fd(3n, m, at)), I.ImgOK.agree.tbl(List.length(&2, Cr.Cir.Cell, rest), U32.inc(at), m, m2), ha)
      +q1 = Equal.trans(Bool, U32.is_eq(Hp.Fd(1n, m2, at), a), U32.is_eq(Hp.Fd(1n, m, at), a), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, a), Hp.Fd(1n, m2, at), Hp.Fd(1n, m, at), h1),
        img.bool.and4_1(U32.is_eq(Hp.Fd(1n, m, at), a), U32.is_eq(Hp.Fd(2n, m, at), b), U32.is_eq(Hp.Fd(3n, m, at), d),
          Hp.ImgOK.table(rest, m, U32.inc(at)), ht))
      +q2 = Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, m2, at), b), U32.is_eq(Hp.Fd(2n, m, at), b), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, b), Hp.Fd(2n, m2, at), Hp.Fd(2n, m, at), h2),
        img.bool.and4_2(U32.is_eq(Hp.Fd(1n, m, at), a), U32.is_eq(Hp.Fd(2n, m, at), b), U32.is_eq(Hp.Fd(3n, m, at), d),
          Hp.ImgOK.table(rest, m, U32.inc(at)), ht))
      +q3 = Equal.trans(Bool, U32.is_eq(Hp.Fd(3n, m2, at), d), U32.is_eq(Hp.Fd(3n, m, at), d), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, d), Hp.Fd(3n, m2, at), Hp.Fd(3n, m, at), h3),
        img.bool.and4_3(U32.is_eq(Hp.Fd(1n, m, at), a), U32.is_eq(Hp.Fd(2n, m, at), b), U32.is_eq(Hp.Fd(3n, m, at), d),
          Hp.ImgOK.table(rest, m, U32.inc(at)), ht))
      +htr = img.bool.and4_4(U32.is_eq(Hp.Fd(1n, m, at), a), U32.is_eq(Hp.Fd(2n, m, at), b), U32.is_eq(Hp.Fd(3n, m, at), d),
        Hp.ImgOK.table(rest, m, U32.inc(at)), ht)
      img.bool.and4_i(U32.is_eq(Hp.Fd(1n, m2, at), a), U32.is_eq(Hp.Fd(2n, m2, at), b), U32.is_eq(Hp.Fd(3n, m2, at), d),
        Hp.ImgOK.table(rest, m2, U32.inc(at)), q1, q2, q3, img.frame.table(rest, m, m2, U32.inc(at), har, htr))

# the empty bodies' fact as the image fact it reduces to (img.frame.bodies rewrites by it)
def img.bodies_nil.eq(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +at: U32) ->
  {Hp.ImgOK.bodies([], g, x, m, at) == Hp.ImgOK.cgw(x, Hp.CgMeta(Hp.Cx.ds(x)), m) : Bool}:
  Hp.ImgOK.cg.eq(x, m)

def img.frame.bodies(dl: List<&2, Bk.Def>, +g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +at: U32,
  +h307: N.Le(307n, U32.to_nat(Hp.Cx.im(x))), +hg: N.Le(1n, g),
  +ha1: {I.ImgOK.agree.go(282n, 1, m, m2) == True{} : Bool},
  +ha2: {I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2) == True{} : Bool},
  +hb: {Hp.ImgOK.bodies(dl, g, x, m, at) == True{} : Bool}) -> {Hp.ImgOK.bodies(dl, g, x, m2, at) == True{} : Bool}:
  match dl:
    case Nil{}:
      %Equal.sym(Bool, Hp.ImgOK.bodies([], g, x, m2, at), Hp.ImgOK.cgw(x, Hp.CgMeta(Hp.Cx.ds(x)), m2), img.bodies_nil.eq(g, x, m2, at)) :
        {_ == True{} : Bool}
      img.cg.wframe(x, Hp.CgMeta(Hp.Cx.ds(x)), m, m2, ha1, ha2,
        {(%img.bodies_nil.eq(g, x, m, at) : {_ == True{} : Bool}; hb) : {Hp.ImgOK.cgw(x, Hp.CgMeta(Hp.Cx.ds(x)), m) == True{} : Bool}})
    case Con{Bk.Def{_, _, +v, _}, +rest}:
      img.bool.and4_i(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)), Hp.ImgOK.at(g, x, m2, at, v),
        Hp.ImgOK.bodies(rest, g, x, m2, U32.add(at, Mc.Img.size(v))),
        img.bool.and4_1(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)), Hp.ImgOK.at(g, x, m, at, v),
          Hp.ImgOK.bodies(rest, g, x, m, U32.add(at, Mc.Img.size(v))), hb),
        img.bool.and4_2(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)), Hp.ImgOK.at(g, x, m, at, v),
          Hp.ImgOK.bodies(rest, g, x, m, U32.add(at, Mc.Img.size(v))), hb),
        img.frame.at(g, x, m, m2, at, v, h307, hg, ha1, ha2,
          img.bool.and4_3(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)), Hp.ImgOK.at(g, x, m, at, v),
            Hp.ImgOK.bodies(rest, g, x, m, U32.add(at, Mc.Img.size(v))), hb)),
        img.frame.bodies(rest, g, x, m, m2, U32.add(at, Mc.Img.size(v)), h307, hg, ha1, ha2,
          img.bool.and4_4(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)), Hp.ImgOK.at(g, x, m, at, v),
            Hp.ImgOK.bodies(rest, g, x, m, U32.add(at, Mc.Img.size(v))), hb)))

def I.img.frame(x, m, m2, h, a):
  +im = Hp.Cx.im(x)
  +g = U32.to_nat(im)
  +h307b = img.bool.and5_1(U32.is_le(307, im), Hp.ImgOK.fixed(g, x, m), Hp.ImgOK.bytes(256n, 0, m),
    Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), Hp.ImgOK.bodies(Hp.Cx.ds(x), g, x, m, Mc.I.book()), Hp.ImgOK.unf(x, m, h))
  +h307 = img.u32.le_le(307, im, h307b)
  +hg = N.le_trans(1n, 307n, g, Unit{}, h307)
  +hnlt = img.u32.nlt_of_le(im, 307, h307)
  +ha = {(%hnlt : {Bool.or(_, I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2) &&
      I.ImgOK.agree.go(Nat.sub(g, 307n), Mc.I.book(), m, m2)) == True{} : Bool}; I.ImgOK.agree.unf(x, m, m2, a)) :
    {I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2) &&
      I.ImgOK.agree.go(Nat.sub(g, 307n), Mc.I.book(), m, m2) == True{} : Bool}}
  +ha1 = img.bool.and3_1(I.ImgOK.agree.go(282n, 1, m, m2), I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2),
    I.ImgOK.agree.go(Nat.sub(g, 307n), Mc.I.book(), m, m2), ha)
  +hat = img.bool.and3_2(I.ImgOK.agree.go(282n, 1, m, m2), I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2),
    I.ImgOK.agree.go(Nat.sub(g, 307n), Mc.I.book(), m, m2), ha)
  +ha2 = img.bool.and3_3(I.ImgOK.agree.go(282n, 1, m, m2), I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2),
    I.ImgOK.agree.go(Nat.sub(g, 307n), Mc.I.book(), m, m2), ha)
  +hf = img.bool.and5_2(U32.is_le(307, im), Hp.ImgOK.fixed(g, x, m), Hp.ImgOK.bytes(256n, 0, m),
    Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), Hp.ImgOK.bodies(Hp.Cx.ds(x), g, x, m, Mc.I.book()), Hp.ImgOK.unf(x, m, h))
  +hby = img.bool.and5_3(U32.is_le(307, im), Hp.ImgOK.fixed(g, x, m), Hp.ImgOK.bytes(256n, 0, m),
    Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), Hp.ImgOK.bodies(Hp.Cx.ds(x), g, x, m, Mc.I.book()), Hp.ImgOK.unf(x, m, h))
  +ht = img.bool.and5_4(U32.is_le(307, im), Hp.ImgOK.fixed(g, x, m), Hp.ImgOK.bytes(256n, 0, m),
    Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), Hp.ImgOK.bodies(Hp.Cx.ds(x), g, x, m, Mc.I.book()), Hp.ImgOK.unf(x, m, h))
  +hb = img.bool.and5_5(U32.is_le(307, im), Hp.ImgOK.fixed(g, x, m), Hp.ImgOK.bytes(256n, 0, m),
    Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), Hp.ImgOK.bodies(Hp.Cx.ds(x), g, x, m, Mc.I.book()), Hp.ImgOK.unf(x, m, h))
  Hp.ImgOK.fold(x, m2, img.bool.and5_i(U32.is_le(307, im), Hp.ImgOK.fixed(g, x, m2), Hp.ImgOK.bytes(256n, 0, m2),
    Hp.ImgOK.table(Mc.Img.table([]), m2, Mc.I.table()), Hp.ImgOK.bodies(Hp.Cx.ds(x), g, x, m2, Mc.I.book()),
    h307b,
    img.frame.fixed(g, x, m, m2, h307, hg, ha1, ha2, hf),
    img.frame.bytes(256n, 0, Mc.I.cache(), m, m2, {==}, img.agree.go.drop(26n, 256n, 1, m, m2, ha1), hby),
    img.frame.table(Mc.Img.table([]), m, m2, Mc.I.table(), hat, ht),
    img.frame.bodies(Hp.Cx.ds(x), g, x, m, m2, Mc.I.book(), h307, hg, ha1, ha2, hb)))

# Proof of img.start
# ------------------

# Stage 1: pairs, U32 arithmetic, headers and fv bounds

def st.P2(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, A, _ => B>

def st.le.rel(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), h: N.Le(x, y)) -> {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_trans(1n+y, x, y, r, h)))

def st.le.to(+a: U32, +b: U32, h: N.Le(U32.to_nat(a), U32.to_nat(b))) -> {U32.is_le(a, b) == True{} : Bool}:
  st.le.rel(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def st.lt.rel(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), h: N.Le(1n+x, y)) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_rw_r(1n+x, y, x, Equal.sym(Nat, x, y, r), h)))
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_trans(1n+y, x, y, r, N.weaken(x, y, h))))

def st.lt.to(+a: U32, +b: U32, h: N.Le(1n+U32.to_nat(a), U32.to_nat(b))) -> {U32.is_lt(a, b) == True{} : Bool}:
  st.lt.rel(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def st.gt.le.rel(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), +h: {Cmp.is_gt(c) == True{} : Bool}) -> N.Le(1n+y, x):
  match c:
    case LT{}:
      K.bool.ff(N.Le(1n+y, x), h)
    case EQ{}:
      K.bool.ff(N.Le(1n+y, x), h)
    case GT{}:
      r

def st.gt.le(+a: U32, +b: U32, +h: {U32.is_gt(a, b) == True{} : Bool}) -> N.Le(1n+U32.to_nat(b), U32.to_nat(a)):
  st.gt.le.rel(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def st.ngt.le.rel(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), +h: {Cmp.is_gt(c) == False{} : Bool}) -> N.Le(x, y):
  match c:
    case LT{}:
      N.weaken(x, y, r)
    case EQ{}:
      %r : N.Le(x, _)
      N.le_refl(x)
    case GT{}:
      K.bool.tf(N.Le(x, y), h)

def st.ngt.le(+a: U32, +b: U32, +h: {U32.is_gt(a, b) == False{} : Bool}) -> N.Le(U32.to_nat(a), U32.to_nat(b)):
  st.ngt.le.rel(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def st.nz.rel(c: Cmp, +x: Nat, r: N.Rel(c, x, 0n), h: N.Le(1n, x)) -> {Cmp.is_eq(c) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Empty.absurd({True{} == False{} : Bool}, (%r : N.Le(1n, _); h))
    case GT{}:
      {==}

def st.nz.to(+a: U32, h: N.Le(1n, U32.to_nat(a))) -> {U32.is_zero(a) == False{} : Bool}:
  st.nz.rel(U32.cmp(a, 0), U32.to_nat(a), N.U32.rel(a, 0), h)

def st.nat.le0_eq(a: Nat, h: N.Le(a, 0n)) -> {a == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Empty.absurd({1n+p == 0n : Nat}, h)

def st.nat.pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def st.succ.inj(-a: Nat, -b: Nat, e: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, z => st.nat.pred(z), 1n+a, 1n+b, e)

def st.word.dec_inc(+n: Nat, +t: Word(n)) -> {Word.inc(n, Word.adc(n, t, Word.zero(n), True{}, False{})) == t : Word(n)}:
  match n:
    case 0n:
      match t:
        case WNil{}:
          {==}
    case 1n+p:
      match t:
        case WCon{False{}, +r}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.inc(p, Word.adc(p, r, Word.zero(p), True{}, False{})), r, st.word.dec_inc(p, r))
        case WCon{True{}, +r}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.adc(p, r, Word.zero(p), True{}, True{}), r, PI.Word.sub0(p, r))

def st.u32.dec_inc(+x: U32) -> {U32.inc(U32.sub(x, 1)) == x : U32}:
  match x:
    case U32{+w}:
      match w:
        case WCon{False{}, +r}:
          Equal.cong(Word(31n), U32, z => U32{WCon{False{}, z}}, Word.inc(31n, Word.adc(31n, r, Word.zero(31n), True{}, False{})), r, st.word.dec_inc(31n, r))
        case WCon{True{}, +r}:
          Equal.cong(Word(31n), U32, z => U32{WCon{True{}, z}}, Word.adc(31n, r, Word.zero(31n), True{}, True{}), r, PI.Word.sub0(31n, r))

def st.u32.dec2_inc2(+x: U32) -> {U32.inc(U32.inc(U32.sub(x, 2))) == x : U32}:
  match x:
    case U32{+w}:
      match w:
        case WCon{False{}, WCon{False{}, +r}}:
          Equal.cong(Word(30n), U32, z => U32{WCon{False{}, WCon{False{}, z}}},
            Word.inc(30n, Word.adc(30n, r, Word.zero(30n), True{}, False{})), r, st.word.dec_inc(30n, r))
        case WCon{True{}, WCon{False{}, +r}}:
          Equal.cong(Word(30n), U32, z => U32{WCon{True{}, WCon{False{}, z}}},
            Word.inc(30n, Word.adc(30n, r, Word.zero(30n), True{}, False{})), r, st.word.dec_inc(30n, r))
        case WCon{False{}, WCon{True{}, +r}}:
          Equal.cong(Word(30n), U32, z => U32{WCon{False{}, WCon{True{}, z}}},
            Word.adc(30n, r, Word.zero(30n), True{}, True{}), r, PI.Word.sub0(30n, r))
        case WCon{True{}, WCon{True{}, +r}}:
          Equal.cong(Word(30n), U32, z => U32{WCon{True{}, WCon{True{}, z}}},
            Word.adc(30n, r, Word.zero(30n), True{}, True{}), r, PI.Word.sub0(30n, r))

def st.u32.sub0(+x: U32) -> {U32.sub(x, 0) == x : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.adc(32n, w, Word.zero(32n), True{}, True{}), w, PI.Word.sub0(32n, w))

def st.dec.nat(+x: U32, h: N.Le(1n, U32.to_nat(x))) -> {1n+U32.to_nat(U32.sub(x, 1)) == U32.to_nat(x) : Nat}:
  +d = U32.sub(x, 1)
  +ez = Equal.trans(Bool, False{}, U32.is_zero(x), U32.is_zero(U32.inc(d)), Equal.sym(Bool, U32.is_zero(x), False{}, st.nz.to(x, h)),
    Equal.cong(U32, Bool, z => U32.is_zero(z), x, U32.inc(d), Equal.sym(U32, U32.inc(d), x, st.u32.dec_inc(x))))
  Equal.trans(Nat, 1n+U32.to_nat(d), U32.to_nat(U32.inc(d)), U32.to_nat(x),
    Equal.sym(Nat, U32.to_nat(U32.inc(d)), 1n+U32.to_nat(d), PI.U32.inc_nat(d, ez)),
    Equal.cong(U32, Nat, z => U32.to_nat(z), U32.inc(d), x, st.u32.dec_inc(x)))

def st.dec2.nat(+x: U32, +h: N.Le(2n, U32.to_nat(x))) -> {2n+U32.to_nat(U32.sub(x, 2)) == U32.to_nat(x) : Nat}:
  +d = U32.sub(x, 2)
  +h1 = N.weaken(1n, U32.to_nat(x), h)
  +e1 = Equal.trans(U32, U32.inc(d), U32.sub(U32.inc(U32.inc(d)), 1), U32.sub(x, 1),
    PI.U32.inc_dec(U32.inc(d)), Equal.cong(U32, U32, z => U32.sub(z, 1), U32.inc(U32.inc(d)), x, st.u32.dec2_inc2(x)))
  +ex1 = st.dec.nat(x, h1)
  +hx1 = {(%Equal.sym(Nat, 1n+U32.to_nat(U32.sub(x, 1)), U32.to_nat(x), ex1) : N.Le(2n, _); h) : N.Le(1n, U32.to_nat(U32.sub(x, 1)))}
  +ez = Equal.trans(Bool, False{}, U32.is_zero(U32.sub(x, 1)), U32.is_zero(U32.inc(d)),
    Equal.sym(Bool, U32.is_zero(U32.sub(x, 1)), False{}, st.nz.to(U32.sub(x, 1), hx1)),
    Equal.cong(U32, Bool, z => U32.is_zero(z), U32.sub(x, 1), U32.inc(d), Equal.sym(U32, U32.inc(d), U32.sub(x, 1), e1)))
  +ed = Equal.trans(Nat, 1n+U32.to_nat(d), U32.to_nat(U32.inc(d)), U32.to_nat(U32.sub(x, 1)),
    Equal.sym(Nat, U32.to_nat(U32.inc(d)), 1n+U32.to_nat(d), PI.U32.inc_nat(d, ez)),
    Equal.cong(U32, Nat, z => U32.to_nat(z), U32.inc(d), U32.sub(x, 1), e1))
  Equal.trans(Nat, 2n+U32.to_nat(d), 1n+U32.to_nat(U32.sub(x, 1)), U32.to_nat(x),
    Equal.cong(Nat, Nat, z => 1n+z, 1n+U32.to_nat(d), U32.to_nat(U32.sub(x, 1)), ed), ex1)

def st.u32.max0_r(+a: U32) -> {U32.max(a, 0) == a : U32}:
  match a:
    case U32{+w}:
      +hnlt = img.u32.nlt_of_le(U32{w}, 0, N.le_zero(U32.to_nat(U32{w})))
      Equal.cong(Bool, U32, b => Bool.pick(U32, b, 0, U32{w}), U32.is_lt(U32{w}, 0), False{}, hnlt)

def st.u32.max0_l(+a: U32) -> {U32.max(0, a) == a : U32}:
  match a:
    case U32{+w}:
      K.bool.case(U32.is_lt(0, U32{w}), {Bool.pick(U32, U32.is_lt(0, U32{w}), U32{w}, 0) == U32{w} : U32},
        ht => Equal.cong(Bool, U32, b => Bool.pick(U32, b, U32{w}, 0), U32.is_lt(0, U32{w}), True{}, ht),
        hf =>
          +h0 = img.u32.nlt_le(0, U32{w}, hf)
          +ez = img.u32.to_nat_inj(0, U32{w}, Equal.sym(Nat, U32.to_nat(U32{w}), 0n, st.nat.le0_eq(U32.to_nat(U32{w}), h0)))
          Equal.trans(U32, Bool.pick(U32, U32.is_lt(0, U32{w}), U32{w}, 0), 0, U32{w},
            Equal.cong(Bool, U32, b => Bool.pick(U32, b, U32{w}, 0), U32.is_lt(0, U32{w}), False{}, hf), ez))

def st.img.down0(+f: U32) -> {Mc.Img.down(f, 0) == f : U32}:
  K.bool.case(U32.is_eq(f, 524287), {Mc.Img.down(f, 0) == f : U32},
    ht =>
      Equal.trans(U32, Mc.Img.down(f, 0), 524287, f,
        Equal.cong(Bool, U32, b => Bool.pick(U32, b, 524287, Bool.pick(U32, U32.is_gt(f, 0), U32.sub(f, 0), 0)), U32.is_eq(f, 524287), True{}, ht),
        Equal.sym(U32, f, 524287, img.u32.eq_ok(f, 524287, ht))),
    hf =>
      %Equal.sym(Bool, U32.is_eq(f, 524287), False{}, hf) :
        {Bool.pick(U32, _, 524287, Bool.pick(U32, U32.is_gt(f, 0), U32.sub(f, 0), 0)) == f : U32}
      K.bool.case(U32.is_gt(f, 0), {Bool.pick(U32, U32.is_gt(f, 0), U32.sub(f, 0), 0) == f : U32},
        hgt =>
          Equal.trans(U32, Bool.pick(U32, U32.is_gt(f, 0), U32.sub(f, 0), 0), U32.sub(f, 0), f,
            Equal.cong(Bool, U32, b => Bool.pick(U32, b, U32.sub(f, 0), 0), U32.is_gt(f, 0), True{}, hgt),
            st.u32.sub0(f)),
        hngt =>
          +ez = img.u32.to_nat_inj(0, f, Equal.sym(Nat, U32.to_nat(f), 0n, st.nat.le0_eq(U32.to_nat(f), st.ngt.le(f, 0, hngt))))
          Equal.trans(U32, Bool.pick(U32, U32.is_gt(f, 0), U32.sub(f, 0), 0), 0, f,
            Equal.cong(Bool, U32, b => Bool.pick(U32, b, U32.sub(f, 0), 0), U32.is_gt(f, 0), False{}, hngt), ez)))

# a <= b gives 1+a <= 1+b, at abstract a and b (no conversion counts them)
def st.le.succ(+a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(1n+a, 1n+b):
  h

def st.fv.var_lt(+u: U32) -> {U32.is_lt(Hp.V.fv.var(u), 524288) == True{} : Bool}:
  K.bool.case(U32.is_lt(u, 524286), {U32.is_lt(Hp.V.fv.var(u), 524288) == True{} : Bool},
    ht =>
      %Equal.sym(Bool, U32.is_lt(u, 524286), True{}, ht) : {U32.is_lt(Bool.pick(U32, _, U32.inc(u), 524287), 524288) == True{} : Bool}
      +h1 = img.u32.lt_le(u, 524286, ht)
      +ei = img.u32.inc_nat(u, 524286, h1)
      +h2 = img.u32.lt_le(524286, 524288, {==})
      st.lt.to(U32.inc(u), 524288,
        N.le_trans(1n+U32.to_nat(U32.inc(u)), 1n+U32.to_nat(524286), U32.to_nat(524288),
          (%Equal.sym(Nat, U32.to_nat(U32.inc(u)), 1n+U32.to_nat(u), ei) : N.Le(1n+_, 1n+U32.to_nat(524286));
            st.le.succ(1n+U32.to_nat(u), U32.to_nat(524286), h1)), h2)),
    hf =>
      %Equal.sym(Bool, U32.is_lt(u, 524286), False{}, hf) : {U32.is_lt(Bool.pick(U32, _, U32.inc(u), 524287), 524288) == True{} : Bool}
      {==})

def st.fv.var_nz(+u: U32) -> {U32.is_zero(Hp.V.fv.var(u)) == False{} : Bool}:
  K.bool.case(U32.is_lt(u, 524286), {U32.is_zero(Hp.V.fv.var(u)) == False{} : Bool},
    ht =>
      %Equal.sym(Bool, U32.is_lt(u, 524286), True{}, ht) : {U32.is_zero(Bool.pick(U32, _, U32.inc(u), 524287)) == False{} : Bool}
      +ei = img.u32.inc_nat(u, 524286, img.u32.lt_le(u, 524286, ht))
      st.nz.to(U32.inc(u), (%Equal.sym(Nat, U32.to_nat(U32.inc(u)), 1n+U32.to_nat(u), ei) : N.Le(1n, _); N.le_zero(U32.to_nat(u)))),
    hf =>
      %Equal.sym(Bool, U32.is_lt(u, 524286), False{}, hf) : {U32.is_zero(Bool.pick(U32, _, U32.inc(u), 524287)) == False{} : Bool}
      {==})

def st.fv.max_lt(+a: U32, +b: U32, +ha: {U32.is_lt(a, 524288) == True{} : Bool},
  +hb: {U32.is_lt(b, 524288) == True{} : Bool}) -> {U32.is_lt(U32.max(a, b), 524288) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      K.bool.case(U32.is_lt(U32{x}, U32{y}), {U32.is_lt(Bool.pick(U32, U32.is_lt(U32{x}, U32{y}), U32{y}, U32{x}), 524288) == True{} : Bool},
        ht =>
          %Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), True{}, ht) : {U32.is_lt(Bool.pick(U32, _, U32{y}, U32{x}), 524288) == True{} : Bool}
          hb,
        hf =>
          %Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), False{}, hf) : {U32.is_lt(Bool.pick(U32, _, U32{y}, U32{x}), 524288) == True{} : Bool}
          ha)

def st.fv.down1_lt(+f: U32, +hf: {U32.is_lt(f, 524288) == True{} : Bool}) -> {U32.is_lt(Mc.Img.down(f, 1), 524288) == True{} : Bool}:
  K.bool.case(U32.is_eq(f, 524287), {U32.is_lt(Mc.Img.down(f, 1), 524288) == True{} : Bool},
    ht =>
      %Equal.sym(Bool, U32.is_eq(f, 524287), True{}, ht) :
        {U32.is_lt(Bool.pick(U32, _, 524287, Bool.pick(U32, U32.is_gt(f, 1), U32.sub(f, 1), 0)), 524288) == True{} : Bool}
      {==},
    hn =>
      %Equal.sym(Bool, U32.is_eq(f, 524287), False{}, hn) :
        {U32.is_lt(Bool.pick(U32, _, 524287, Bool.pick(U32, U32.is_gt(f, 1), U32.sub(f, 1), 0)), 524288) == True{} : Bool}
      K.bool.case(U32.is_gt(f, 1), {U32.is_lt(Bool.pick(U32, U32.is_gt(f, 1), U32.sub(f, 1), 0), 524288) == True{} : Bool},
        hgt =>
          %Equal.sym(Bool, U32.is_gt(f, 1), True{}, hgt) : {U32.is_lt(Bool.pick(U32, _, U32.sub(f, 1), 0), 524288) == True{} : Bool}
          +h1 = N.weaken(1n, U32.to_nat(f), st.gt.le(f, 1, hgt))
          +ed = st.dec.nat(f, h1)
          st.lt.to(U32.sub(f, 1), 524288,
            N.le_trans(1n+U32.to_nat(U32.sub(f, 1)), U32.to_nat(f), U32.to_nat(524288),
              (%Equal.sym(Nat, 1n+U32.to_nat(U32.sub(f, 1)), U32.to_nat(f), ed) : N.Le(_, U32.to_nat(f)); N.le_refl(U32.to_nat(f))),
              N.weaken(U32.to_nat(f), U32.to_nat(524288), img.u32.lt_le(f, 524288, hf)))),
        hngt =>
          %Equal.sym(Bool, U32.is_gt(f, 1), False{}, hngt) : {U32.is_lt(Bool.pick(U32, _, U32.sub(f, 1), 0), 524288) == True{} : Bool}
          {==}))

def st.fv.down2_lt(+f: U32, +hf: {U32.is_lt(f, 524288) == True{} : Bool}) -> {U32.is_lt(Mc.Img.down(f, 2), 524288) == True{} : Bool}:
  K.bool.case(U32.is_eq(f, 524287), {U32.is_lt(Mc.Img.down(f, 2), 524288) == True{} : Bool},
    ht =>
      %Equal.sym(Bool, U32.is_eq(f, 524287), True{}, ht) :
        {U32.is_lt(Bool.pick(U32, _, 524287, Bool.pick(U32, U32.is_gt(f, 2), U32.sub(f, 2), 0)), 524288) == True{} : Bool}
      {==},
    hn =>
      %Equal.sym(Bool, U32.is_eq(f, 524287), False{}, hn) :
        {U32.is_lt(Bool.pick(U32, _, 524287, Bool.pick(U32, U32.is_gt(f, 2), U32.sub(f, 2), 0)), 524288) == True{} : Bool}
      K.bool.case(U32.is_gt(f, 2), {U32.is_lt(Bool.pick(U32, U32.is_gt(f, 2), U32.sub(f, 2), 0), 524288) == True{} : Bool},
        hgt =>
          %Equal.sym(Bool, U32.is_gt(f, 2), True{}, hgt) : {U32.is_lt(Bool.pick(U32, _, U32.sub(f, 2), 0), 524288) == True{} : Bool}
          +h2 = N.weaken(2n, U32.to_nat(f), st.gt.le(f, 2, hgt))
          +ed = st.dec2.nat(f, h2)
          st.lt.to(U32.sub(f, 2), 524288,
            N.le_trans(1n+U32.to_nat(U32.sub(f, 2)), U32.to_nat(f), U32.to_nat(524288),
              N.weaken(1n+U32.to_nat(U32.sub(f, 2)), U32.to_nat(f),
                (%Equal.sym(Nat, 2n+U32.to_nat(U32.sub(f, 2)), U32.to_nat(f), ed) : N.Le(_, U32.to_nat(f)); N.le_refl(U32.to_nat(f)))),
              N.weaken(U32.to_nat(f), U32.to_nat(524288), img.u32.lt_le(f, 524288, hf)))),
        hngt =>
          %Equal.sym(Bool, U32.is_gt(f, 2), False{}, hngt) : {U32.is_lt(Bool.pick(U32, _, U32.sub(f, 2), 0), 524288) == True{} : Bool}
          {==}))

def st.quan_lt(q: Bk.Quan) -> {U32.is_lt(Mc.Img.quan(q), 4) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def st.vquan_of(q: Bk.Quan) -> {Hp.V.quan(Mc.Img.quan(q)) == q : Bk.Quan}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def st.flags_mask(v: Bool, d: Bool) -> {U32.is_eq(U32.and(Mc.Img.flags(v, d), 4294959359), 0) == True{} : Bool}:
  match v d:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def st.flags_val(v: Bool, d: Bool) -> {Hs.Hd.has(Mc.Img.flags(v, d), 256) == v : Bool}:
  match v d:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def st.flags_data(v: Bool, d: Bool) -> {Hs.Hd.has(Mc.Img.flags(v, d), 512) == d : Bool}:
  match v d:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def st.flags_static(v: Bool, d: Bool) -> {Hs.Hd.has(Mc.Img.flags(v, d), 1024) == True{} : Bool}:
  match v d:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def st.flags_build(v: Bool, d: Bool) -> {Hs.Hd.has(Mc.Img.flags(v, d), 4096) == False{} : Bool}:
  match v d:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

# Stage 2: image size, positions (Img.size / Img.go.at) and Cir.load layout

def st.hsm(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == True{} : Bool}) -> N.Le(1n+List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), U32.to_nat(67108864)):
  MO.lt_le(List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), U32.to_nat(67108864), PG.img.small.nat(p, ds, rd, small))

def st.k_nat(+ds: List<&2, Bk.Def>, +k: U32, ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)) : U32},
  hsm: N.Le(1n+List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), U32.to_nat(67108864))) ->
  {U32.to_nat(k) == List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)) : Nat}:
  +cs = Mc.Img.cells(ds)
  +el = MO.list.nat(Cr.Cir.Cell, cs, MO.fits.list.of_le(Cr.Cir.Cell, cs, 67108864, N.weaken(List.length(&2, Cr.Cir.Cell, cs), U32.to_nat(67108864), hsm)))
  Equal.trans(Nat, U32.to_nat(k), U32.to_nat(Cr.Wasm.encode.len(Cr.Cir.Cell, cs)), List.length(&2, Cr.Cir.Cell, cs),
    Equal.cong(U32, Nat, z => U32.to_nat(z), k, Cr.Wasm.encode.len(Cr.Cir.Cell, cs), ek),
    Equal.sym(Nat, List.length(&2, Cr.Cir.Cell, cs), U32.to_nat(Cr.Wasm.encode.len(Cr.Cir.Cell, cs)), el))

def st.add.inc(+a: U32, +b: U32) -> {U32.add(a, U32.inc(b)) == U32.inc(U32.add(a, b)) : U32}:
  img.frame.add_inc(a, b)

def st.word.add0_l(n: Nat, w: Word(n)) -> {Word.adc(n, Word.zero(n), w, False{}, False{}) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{False{}, +r}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.adc(p, Word.zero(p), r, False{}, False{}), r, st.word.add0_l(p, r))
        case WCon{True{}, +r}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.adc(p, Word.zero(p), r, False{}, False{}), r, st.word.add0_l(p, r))

def st.u32.add0_l(+a: U32) -> {U32.add(0, a) == a : U32}:
  match a:
    case U32{+w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.adc(32n, Word.zero(32n), w, False{}, False{}), w,
        st.word.add0_l(32n, w))

def st.add2_l(+s: U32) -> {U32.add(2, s) == U32.inc(U32.inc(s)) : U32}:
  +e1 = Equal.trans(U32, U32.add(2, s), U32.add(1, U32.inc(s)), U32.inc(U32.add(1, s)),
    img.u32.add_inc_swap(1, s), st.add.inc(1, s))
  +e2 = Equal.trans(U32, U32.add(1, s), U32.add(0, U32.inc(s)), U32.inc(s),
    img.u32.add_inc_swap(0, s), st.u32.add0_l(U32.inc(s)))
  Equal.trans(U32, U32.add(2, s), U32.inc(U32.add(1, s)), U32.inc(U32.inc(s)), e1,
    Equal.cong(U32, U32, z => U32.inc(z), U32.add(1, s), U32.inc(s), e2))

def st.up.inc(n: Nat, +a: U32) -> {U32.inc(img.up(n, a)) == img.up(n, U32.inc(a)) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      st.up.inc(p, U32.inc(a))

def st.up.add(m: Nat, +n: Nat, +a: U32) -> {img.up(Nat.add(m, n), a) == img.up(n, img.up(m, a)) : U32}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      st.up.add(p, n, U32.inc(a))

def st.add.up(n: Nat, +a: U32, +b: U32) -> {U32.add(a, img.up(n, b)) == img.up(n, U32.add(a, b)) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %st.add.inc(a, b) : {U32.add(a, img.up(p, U32.inc(b))) == img.up(p, _) : U32}
      st.add.up(p, a, U32.inc(b))

def st.up.inj(n: Nat, +x: U32, +y: U32, e: {img.up(n, x) == img.up(n, y) : U32}) -> {x == y : U32}:
  match n:
    case 0n:
      e
    case 1n+p:
      +ih = st.up.inj(p, U32.inc(x), U32.inc(y), e)
      Equal.trans(U32, x, U32.sub(U32.inc(x), 1), y, PI.U32.inc_dec(x),
        Equal.trans(U32, U32.sub(U32.inc(x), 1), U32.sub(U32.inc(y), 1), y,
          Equal.cong(U32, U32, z => U32.sub(z, 1), U32.inc(x), U32.inc(y), ih),
          Equal.sym(U32, y, U32.sub(U32.inc(y), 1), PI.U32.inc_dec(y))))

# Exact cell count of Img.go(t) (accounting for Img.fold and T.pair/T.rwt_pf), plus n
def st.Fsz.tup(m: Maybe<&2, Cr.Cir.Cell>, +n: Nat, +more: Nat) -> Nat:
  match m:
    case Some{_}:
      1n+n
    case None{}:
      more

def st.Fsz(+t: Bk.Term, +n: Nat) -> Nat:
  match t:
    case Bk.Term.Var{_}:
      1n+n
    case Bk.Term.Ref{_}:
      1n+n
    case Bk.Term.Ann{a, b}:
      1n+st.Fsz(a, st.Fsz(b, n))
    case Bk.Term.Let{_, a, b}:
      1n+st.Fsz(a, st.Fsz(b, n))
    case Bk.Term.Typ{a}:
      1n+st.Fsz(a, n)
    case Bk.Term.Min{a, b}:
      1n+st.Fsz(a, st.Fsz(b, n))
    case Bk.Term.All{_, a, b}:
      1n+st.Fsz(a, st.Fsz(b, n))
    case Bk.Term.Lam{_, a}:
      1n+st.Fsz(a, n)
    case Bk.Term.App{_, a, b}:
      1n+st.Fsz(a, st.Fsz(b, n))
    case Bk.Term.Sig{_, a, b}:
      1n+st.Fsz(a, st.Fsz(b, n))
    case Bk.Term.Tup{+q, +a, +b}:
      st.Fsz.tup(Mc.Img.fold(Bk.Term.Tup{q, a, b}), n, 1n+st.Fsz(a, st.Fsz(b, n)))
    case Bk.Term.Prj{a}:
      1n+st.Fsz(a, n)
    case Bk.Term.Enu{_}:
      1n+n
    case Bk.Term.Lab{_}:
      1n+n
    case Bk.Term.Mat{_, a, b}:
      2n+st.Fsz(a, st.Fsz(b, n))
    case Bk.Term.Efq{}:
      1n+n
    case Bk.Term.Eql{a, b, c}:
      2n+st.Fsz(a, st.Fsz(b, st.Fsz(c, n)))
    case Bk.Term.Rfl{}:
      1n+n
    case Bk.Term.Rwt{a, b, c}:
      2n+st.Fsz(a, st.Fsz(b, st.Fsz(c, n)))

def st.Fsz.shift.tup(m: Maybe<&2, Cr.Cir.Cell>, +x: Bk.Term, +y: Bk.Term, +a: Nat, +b: Nat,
  hx: {st.Fsz(x, Nat.add(st.Fsz(y, a), b)) == Nat.add(st.Fsz(x, st.Fsz(y, a)), b) : Nat},
  hy: {st.Fsz(y, Nat.add(a, b)) == Nat.add(st.Fsz(y, a), b) : Nat}) ->
  {st.Fsz.tup(m, Nat.add(a, b), 1n+st.Fsz(x, st.Fsz(y, Nat.add(a, b)))) == Nat.add(st.Fsz.tup(m, a, 1n+st.Fsz(x, st.Fsz(y, a))), b) : Nat}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      %hx : {1n+st.Fsz(x, st.Fsz(y, Nat.add(a, b))) == 1n+_ : Nat}
      %hy : {1n+st.Fsz(x, st.Fsz(y, Nat.add(a, b))) == 1n+st.Fsz(x, _) : Nat}
      {==}

def st.Fsz.shift(+t: Bk.Term, +a: Nat, +b: Nat) -> {st.Fsz(t, Nat.add(a, b)) == Nat.add(st.Fsz(t, a), b) : Nat}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+x, +y}:
      %st.Fsz.shift(x, st.Fsz(y, a), b) : {1n+st.Fsz(x, st.Fsz(y, Nat.add(a, b))) == 1n+_ : Nat}
      %st.Fsz.shift(y, a, b) : {1n+st.Fsz(x, st.Fsz(y, Nat.add(a, b))) == 1n+st.Fsz(x, _) : Nat}
      {==}
    case Bk.Term.Let{_, +x, +y}:
      %st.Fsz.shift(x, st.Fsz(y, a), b) : {1n+st.Fsz(x, st.Fsz(y, Nat.add(a, b))) == 1n+_ : Nat}
      %st.Fsz.shift(y, a, b) : {1n+st.Fsz(x, st.Fsz(y, Nat.add(a, b))) == 1n+st.Fsz(x, _) : Nat}
      {==}
    case Bk.Term.Typ{+x}:
      %st.Fsz.shift(x, a, b) : {1n+st.Fsz(x, Nat.add(a, b)) == 1n+_ : Nat}
      {==}
    case Bk.Term.Min{+x, +y}:
      %st.Fsz.shift(x, st.Fsz(y, a), b) : {1n+st.Fsz(x, st.Fsz(y, Nat.add(a, b))) == 1n+_ : Nat}
      %st.Fsz.shift(y, a, b) : {1n+st.Fsz(x, st.Fsz(y, Nat.add(a, b))) == 1n+st.Fsz(x, _) : Nat}
      {==}
    case Bk.Term.All{_, +x, +y}:
      %st.Fsz.shift(x, st.Fsz(y, a), b) : {1n+st.Fsz(x, st.Fsz(y, Nat.add(a, b))) == 1n+_ : Nat}
      %st.Fsz.shift(y, a, b) : {1n+st.Fsz(x, st.Fsz(y, Nat.add(a, b))) == 1n+st.Fsz(x, _) : Nat}
      {==}
    case Bk.Term.Lam{_, +x}:
      %st.Fsz.shift(x, a, b) : {1n+st.Fsz(x, Nat.add(a, b)) == 1n+_ : Nat}
      {==}
    case Bk.Term.App{_, +x, +y}:
      %st.Fsz.shift(x, st.Fsz(y, a), b) : {1n+st.Fsz(x, st.Fsz(y, Nat.add(a, b))) == 1n+_ : Nat}
      %st.Fsz.shift(y, a, b) : {1n+st.Fsz(x, st.Fsz(y, Nat.add(a, b))) == 1n+st.Fsz(x, _) : Nat}
      {==}
    case Bk.Term.Sig{_, +x, +y}:
      %st.Fsz.shift(x, st.Fsz(y, a), b) : {1n+st.Fsz(x, st.Fsz(y, Nat.add(a, b))) == 1n+_ : Nat}
      %st.Fsz.shift(y, a, b) : {1n+st.Fsz(x, st.Fsz(y, Nat.add(a, b))) == 1n+st.Fsz(x, _) : Nat}
      {==}
    case Bk.Term.Tup{+q, +x, +y}:
      st.Fsz.shift.tup(Mc.Img.fold(Bk.Term.Tup{q, x, y}), x, y, a, b, st.Fsz.shift(x, st.Fsz(y, a), b), st.Fsz.shift(y, a, b))
    case Bk.Term.Prj{+x}:
      %st.Fsz.shift(x, a, b) : {1n+st.Fsz(x, Nat.add(a, b)) == 1n+_ : Nat}
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +x, +y}:
      %st.Fsz.shift(x, st.Fsz(y, a), b) : {2n+st.Fsz(x, st.Fsz(y, Nat.add(a, b))) == 2n+_ : Nat}
      %st.Fsz.shift(y, a, b) : {2n+st.Fsz(x, st.Fsz(y, Nat.add(a, b))) == 2n+st.Fsz(x, _) : Nat}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+x, +y, +z}:
      %st.Fsz.shift(x, st.Fsz(y, st.Fsz(z, a)), b) : {2n+st.Fsz(x, st.Fsz(y, st.Fsz(z, Nat.add(a, b)))) == 2n+_ : Nat}
      %st.Fsz.shift(y, st.Fsz(z, a), b) : {2n+st.Fsz(x, st.Fsz(y, st.Fsz(z, Nat.add(a, b)))) == 2n+st.Fsz(x, _) : Nat}
      %st.Fsz.shift(z, a, b) : {2n+st.Fsz(x, st.Fsz(y, st.Fsz(z, Nat.add(a, b)))) == 2n+st.Fsz(x, st.Fsz(y, _)) : Nat}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+x, +y, +z}:
      %st.Fsz.shift(x, st.Fsz(y, st.Fsz(z, a)), b) : {2n+st.Fsz(x, st.Fsz(y, st.Fsz(z, Nat.add(a, b)))) == 2n+_ : Nat}
      %st.Fsz.shift(y, st.Fsz(z, a), b) : {2n+st.Fsz(x, st.Fsz(y, st.Fsz(z, Nat.add(a, b)))) == 2n+st.Fsz(x, _) : Nat}
      %st.Fsz.shift(z, a, b) : {2n+st.Fsz(x, st.Fsz(y, st.Fsz(z, Nat.add(a, b)))) == 2n+st.Fsz(x, st.Fsz(y, _)) : Nat}
      {==}

def st.Fsz.dec_r(+t: Bk.Term, +b: Nat) -> {Nat.add(st.Fsz(t, 0n), b) == st.Fsz(t, b) : Nat}:
  Equal.sym(Nat, st.Fsz(t, b), Nat.add(st.Fsz(t, 0n), b), st.Fsz.shift(t, 0n, b))

def st.Fsz.succ(+t: Bk.Term, +n: Nat) -> {1n+st.Fsz(t, n) == st.Fsz(t, 1n+n) : Nat}:
  %st.Fsz.dec_r(t, n) : {1n+_ == st.Fsz(t, 1n+n) : Nat}
  %st.Fsz.dec_r(t, 1n+n) : {1n+Nat.add(st.Fsz(t, 0n), n) == _ : Nat}
  Equal.sym(Nat, Nat.add(st.Fsz(t, 0n), 1n+n), 1n+Nat.add(st.Fsz(t, 0n), n), N.add_succ_r(st.Fsz(t, 0n), n))

def st.Fsz.mono(+t: Bk.Term, +a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(st.Fsz(t, a), st.Fsz(t, b)):
  %st.Fsz.dec_r(t, a) : N.Le(_, st.Fsz(t, b))
  %st.Fsz.dec_r(t, b) : N.Le(Nat.add(st.Fsz(t, 0n), a), _)
  N.add_mono(st.Fsz(t, 0n), st.Fsz(t, 0n), a, b, N.le_refl(st.Fsz(t, 0n)), h)

def st.Fsz.ge(+t: Bk.Term, +m: Nat) -> N.Le(m, st.Fsz(t, m)):
  %st.Fsz.dec_r(t, m) : N.Le(m, _)
  N.le_add_l(st.Fsz(t, 0n), m)

def st.Fsz.pos.tup(m: Maybe<&2, Cr.Cir.Cell>, +a: Bk.Term, +b: Bk.Term, +n: Nat) -> N.Le(1n, st.Fsz.tup(m, n, 1n+st.Fsz(a, st.Fsz(b, n)))):
  match m:
    case Some{_}:
      N.le_zero(n)
    case None{}:
      N.le_zero(st.Fsz(a, st.Fsz(b, n)))

def st.Fsz.pos(+t: Bk.Term, +n: Nat) -> N.Le(1n, st.Fsz(t, n)):
  match t:
    case Bk.Term.Var{_}:
      N.le_zero(n)
    case Bk.Term.Ref{_}:
      N.le_zero(n)
    case Bk.Term.Ann{a, b}:
      N.le_zero(st.Fsz(a, st.Fsz(b, n)))
    case Bk.Term.Let{_, a, b}:
      N.le_zero(st.Fsz(a, st.Fsz(b, n)))
    case Bk.Term.Typ{a}:
      N.le_zero(st.Fsz(a, n))
    case Bk.Term.Min{a, b}:
      N.le_zero(st.Fsz(a, st.Fsz(b, n)))
    case Bk.Term.All{_, a, b}:
      N.le_zero(st.Fsz(a, st.Fsz(b, n)))
    case Bk.Term.Lam{_, a}:
      N.le_zero(st.Fsz(a, n))
    case Bk.Term.App{_, a, b}:
      N.le_zero(st.Fsz(a, st.Fsz(b, n)))
    case Bk.Term.Sig{_, a, b}:
      N.le_zero(st.Fsz(a, st.Fsz(b, n)))
    case Bk.Term.Tup{+q, +a, +b}:
      st.Fsz.pos.tup(Mc.Img.fold(Bk.Term.Tup{q, a, b}), a, b, n)
    case Bk.Term.Prj{a}:
      N.le_zero(st.Fsz(a, n))
    case Bk.Term.Enu{_}:
      N.le_zero(n)
    case Bk.Term.Lab{_}:
      N.le_zero(n)
    case Bk.Term.Mat{_, a, b}:
      N.le_zero(1n+st.Fsz(a, st.Fsz(b, n)))
    case Bk.Term.Efq{}:
      N.le_zero(n)
    case Bk.Term.Eql{a, b, c}:
      N.le_zero(1n+st.Fsz(a, st.Fsz(b, st.Fsz(c, n))))
    case Bk.Term.Rfl{}:
      N.le_zero(n)
    case Bk.Term.Rwt{a, b, c}:
      N.le_zero(1n+st.Fsz(a, st.Fsz(b, st.Fsz(c, n))))

def st.Fl(ds: List<&2, Bk.Def>, n: Nat) -> Nat:
  match ds:
    case Nil{}:
      n
    case Con{Bk.Def{_, _, v, _}, rest}:
      st.Fsz(v, st.Fl(rest, n))

def st.sz.leaf(+a: U32) -> {U32.add(a, 1) == U32.inc(a) : U32}:
  Equal.trans(U32, U32.add(a, U32.inc(0)), U32.inc(U32.add(a, 0)), U32.inc(a), st.add.inc(a, 0),
    Equal.cong(U32, U32, z => U32.inc(z), U32.add(a, 0), a, img.u32.add0_r(a)))

def st.sz.one(+a: U32, +sx: U32, +nx: Nat, ex: {U32.add(a, sx) == img.up(nx, a) : U32}) ->
  {U32.add(a, U32.inc(sx)) == img.up(nx, U32.inc(a)) : U32}:
  Equal.trans(U32, U32.add(a, U32.inc(sx)), U32.inc(U32.add(a, sx)), img.up(nx, U32.inc(a)), st.add.inc(a, sx),
    Equal.trans(U32, U32.inc(U32.add(a, sx)), U32.inc(img.up(nx, a)), img.up(nx, U32.inc(a)),
      Equal.cong(U32, U32, z => U32.inc(z), U32.add(a, sx), img.up(nx, a), ex), st.up.inc(nx, a)))

def st.sz.add2(+a: U32, +s: U32, +ns: Nat, es: {U32.add(a, s) == img.up(ns, a) : U32}) ->
  {U32.add(a, U32.add(2, s)) == img.up(ns, U32.inc(U32.inc(a))) : U32}:
  Equal.trans(U32, U32.add(a, U32.add(2, s)), U32.add(a, U32.inc(U32.inc(s))), img.up(ns, U32.inc(U32.inc(a))),
    Equal.cong(U32, U32, z => U32.add(a, z), U32.add(2, s), U32.inc(U32.inc(s)), st.add2_l(s)),
    st.sz.one(a, U32.inc(s), 1n+ns, st.sz.one(a, s, ns, es)))

def st.sz.sum(+a: U32, +sx: U32, +sy: U32, +nx: Nat, +ny: Nat, ex: {U32.add(a, sx) == img.up(nx, a) : U32},
  ey: {U32.add(sx, sy) == img.up(ny, sx) : U32}) -> {U32.add(a, U32.add(sx, sy)) == img.up(ny, img.up(nx, a)) : U32}:
  %Equal.sym(U32, U32.add(sx, sy), img.up(ny, sx), ey) : {U32.add(a, _) == img.up(ny, img.up(nx, a)) : U32}
  Equal.trans(U32, U32.add(a, img.up(ny, sx)), img.up(ny, U32.add(a, sx)), img.up(ny, img.up(nx, a)), st.add.up(ny, a, sx),
    Equal.cong(U32, U32, z => img.up(ny, z), U32.add(a, sx), img.up(nx, a), ex))

def st.sz.two.sum(+a: U32, +sx: U32, +sy: U32, +x: Bk.Term, +y: Bk.Term,
  ex: {U32.add(a, sx) == img.up(st.Fsz(x, 0n), a) : U32},
  ey: {U32.add(sx, sy) == img.up(st.Fsz(y, 0n), sx) : U32}) ->
  {U32.add(a, U32.add(sx, sy)) == img.up(st.Fsz(x, st.Fsz(y, 0n)), a) : U32}:
  +e1 = st.sz.sum(a, sx, sy, st.Fsz(x, 0n), st.Fsz(y, 0n), ex, ey)
  +e2 = Equal.trans(U32, img.up(st.Fsz(y, 0n), img.up(st.Fsz(x, 0n), a)),
    img.up(Nat.add(st.Fsz(x, 0n), st.Fsz(y, 0n)), a), img.up(st.Fsz(x, st.Fsz(y, 0n)), a),
    Equal.sym(U32, img.up(Nat.add(st.Fsz(x, 0n), st.Fsz(y, 0n)), a), img.up(st.Fsz(y, 0n), img.up(st.Fsz(x, 0n), a)),
      st.up.add(st.Fsz(x, 0n), st.Fsz(y, 0n), a)),
    Equal.cong(Nat, U32, z => img.up(z, a), Nat.add(st.Fsz(x, 0n), st.Fsz(y, 0n)), st.Fsz(x, st.Fsz(y, 0n)), st.Fsz.dec_r(x, st.Fsz(y, 0n))))
  Equal.trans(U32, U32.add(a, U32.add(sx, sy)), img.up(st.Fsz(y, 0n), img.up(st.Fsz(x, 0n), a)), img.up(st.Fsz(x, st.Fsz(y, 0n)), a), e1, e2)

def st.sz.two(+a: U32, +sx: U32, +sy: U32, +x: Bk.Term, +y: Bk.Term,
  ex: {U32.add(a, sx) == img.up(st.Fsz(x, 0n), a) : U32},
  ey: {U32.add(sx, sy) == img.up(st.Fsz(y, 0n), sx) : U32}) ->
  {U32.add(a, U32.inc(U32.add(sx, sy))) == img.up(st.Fsz(x, st.Fsz(y, 0n)), U32.inc(a)) : U32}:
  st.sz.one(a, U32.add(sx, sy), st.Fsz(x, st.Fsz(y, 0n)), st.sz.two.sum(a, sx, sy, x, y, ex, ey))

def st.sz.two2(+a: U32, +sx: U32, +sy: U32, +x: Bk.Term, +y: Bk.Term,
  ex: {U32.add(a, sx) == img.up(st.Fsz(x, 0n), a) : U32},
  ey: {U32.add(sx, sy) == img.up(st.Fsz(y, 0n), sx) : U32}) ->
  {U32.add(a, U32.add(2, U32.add(sx, sy))) == img.up(st.Fsz(x, st.Fsz(y, 0n)), U32.inc(U32.inc(a))) : U32}:
  st.sz.add2(a, U32.add(sx, sy), st.Fsz(x, st.Fsz(y, 0n)), st.sz.two.sum(a, sx, sy, x, y, ex, ey))

def st.sz.three2(+a: U32, +sx: U32, +sy: U32, +sz: U32, +x: Bk.Term, +y: Bk.Term, +z: Bk.Term,
  ex: {U32.add(a, sx) == img.up(st.Fsz(x, 0n), a) : U32},
  ey: {U32.add(sx, sy) == img.up(st.Fsz(y, 0n), sx) : U32},
  ez: {U32.add(sy, sz) == img.up(st.Fsz(z, 0n), sy) : U32}) ->
  {U32.add(a, U32.add(2, U32.add(sx, U32.add(sy, sz)))) == img.up(st.Fsz(x, st.Fsz(y, st.Fsz(z, 0n))), U32.inc(U32.inc(a))) : U32}:
  +eyz = st.sz.two.sum(sx, sy, sz, y, z, ey, ez)
  +eall = Equal.trans(U32, U32.add(a, U32.add(sx, U32.add(sy, sz))), img.up(st.Fsz(y, st.Fsz(z, 0n)), img.up(st.Fsz(x, 0n), a)),
    img.up(st.Fsz(x, st.Fsz(y, st.Fsz(z, 0n))), a),
    st.sz.sum(a, sx, U32.add(sy, sz), st.Fsz(x, 0n), st.Fsz(y, st.Fsz(z, 0n)), ex, eyz),
    Equal.trans(U32, img.up(st.Fsz(y, st.Fsz(z, 0n)), img.up(st.Fsz(x, 0n), a)),
      img.up(Nat.add(st.Fsz(x, 0n), st.Fsz(y, st.Fsz(z, 0n))), a), img.up(st.Fsz(x, st.Fsz(y, st.Fsz(z, 0n))), a),
      Equal.sym(U32, img.up(Nat.add(st.Fsz(x, 0n), st.Fsz(y, st.Fsz(z, 0n))), a), img.up(st.Fsz(y, st.Fsz(z, 0n)), img.up(st.Fsz(x, 0n), a)),
        st.up.add(st.Fsz(x, 0n), st.Fsz(y, st.Fsz(z, 0n)), a)),
      Equal.cong(Nat, U32, w => img.up(w, a), Nat.add(st.Fsz(x, 0n), st.Fsz(y, st.Fsz(z, 0n))), st.Fsz(x, st.Fsz(y, st.Fsz(z, 0n))),
        st.Fsz.dec_r(x, st.Fsz(y, st.Fsz(z, 0n))))))
  st.sz.add2(a, U32.add(sx, U32.add(sy, sz)), st.Fsz(x, st.Fsz(y, st.Fsz(z, 0n))), eall)

def st.size.up.tup(m: Maybe<&2, Cr.Cir.Cell>, +x: Bk.Term, +y: Bk.Term, +a: U32,
  ex: {U32.add(a, Mc.Img.size(x)) == img.up(st.Fsz(x, 0n), a) : U32},
  ey: {U32.add(Mc.Img.size(x), Mc.Img.size(y)) == img.up(st.Fsz(y, 0n), Mc.Img.size(x)) : U32}) ->
  {U32.add(a, Mc.Img.size.tup(m, u => U32.inc(U32.add(Mc.Img.size(x), Mc.Img.size(y))))) == img.up(st.Fsz.tup(m, 0n, 1n+st.Fsz(x, st.Fsz(y, 0n))), a) : U32}:
  match m:
    case Some{_}:
      st.sz.leaf(a)
    case None{}:
      st.sz.two(a, Mc.Img.size(x), Mc.Img.size(y), x, y, ex, ey)

def st.size.up(+t: Bk.Term, +a: U32) -> {U32.add(a, Mc.Img.size(t)) == img.up(st.Fsz(t, 0n), a) : U32}:
  match t:
    case Bk.Term.Var{_}:
      st.sz.leaf(a)
    case Bk.Term.Ref{_}:
      st.sz.leaf(a)
    case Bk.Term.Ann{+x, +y}:
      st.sz.two(a, Mc.Img.size(x), Mc.Img.size(y), x, y, st.size.up(x, a), st.size.up(y, Mc.Img.size(x)))
    case Bk.Term.Let{_, +x, +y}:
      st.sz.two(a, Mc.Img.size(x), Mc.Img.size(y), x, y, st.size.up(x, a), st.size.up(y, Mc.Img.size(x)))
    case Bk.Term.Typ{+x}:
      st.sz.one(a, Mc.Img.size(x), st.Fsz(x, 0n), st.size.up(x, a))
    case Bk.Term.Min{+x, +y}:
      st.sz.two(a, Mc.Img.size(x), Mc.Img.size(y), x, y, st.size.up(x, a), st.size.up(y, Mc.Img.size(x)))
    case Bk.Term.All{_, +x, +y}:
      st.sz.two(a, Mc.Img.size(x), Mc.Img.size(y), x, y, st.size.up(x, a), st.size.up(y, Mc.Img.size(x)))
    case Bk.Term.Lam{_, +x}:
      st.sz.one(a, Mc.Img.size(x), st.Fsz(x, 0n), st.size.up(x, a))
    case Bk.Term.App{_, +x, +y}:
      st.sz.two(a, Mc.Img.size(x), Mc.Img.size(y), x, y, st.size.up(x, a), st.size.up(y, Mc.Img.size(x)))
    case Bk.Term.Sig{_, +x, +y}:
      st.sz.two(a, Mc.Img.size(x), Mc.Img.size(y), x, y, st.size.up(x, a), st.size.up(y, Mc.Img.size(x)))
    case Bk.Term.Tup{+q, +x, +y}:
      st.size.up.tup(Mc.Img.fold(Bk.Term.Tup{q, x, y}), x, y, a, st.size.up(x, a), st.size.up(y, Mc.Img.size(x)))
    case Bk.Term.Prj{+x}:
      st.sz.one(a, Mc.Img.size(x), st.Fsz(x, 0n), st.size.up(x, a))
    case Bk.Term.Enu{_}:
      st.sz.leaf(a)
    case Bk.Term.Lab{_}:
      st.sz.leaf(a)
    case Bk.Term.Mat{_, +x, +y}:
      st.sz.two2(a, Mc.Img.size(x), Mc.Img.size(y), x, y, st.size.up(x, a), st.size.up(y, Mc.Img.size(x)))
    case Bk.Term.Efq{}:
      st.sz.leaf(a)
    case Bk.Term.Eql{+x, +y, +z}:
      st.sz.three2(a, Mc.Img.size(x), Mc.Img.size(y), Mc.Img.size(z), x, y, z, st.size.up(x, a), st.size.up(y, Mc.Img.size(x)), st.size.up(z, Mc.Img.size(y)))
    case Bk.Term.Rfl{}:
      st.sz.leaf(a)
    case Bk.Term.Rwt{+x, +y, +z}:
      st.sz.three2(a, Mc.Img.size(x), Mc.Img.size(y), Mc.Img.size(z), x, y, z, st.size.up(x, a), st.size.up(y, Mc.Img.size(x)), st.size.up(z, Mc.Img.size(y)))

def st.at.node(+r: U32, +u: U32, +n: Nat, +k: Nat, e: {img.up(n, r) == img.up(k, u) : U32}) ->
  {img.up(n, U32.inc(U32.sub(r, 1))) == img.up(k, u) : U32}:
  Equal.trans(U32, img.up(n, U32.inc(U32.sub(r, 1))), img.up(n, r), img.up(k, u),
    Equal.cong(U32, U32, z => img.up(n, z), U32.inc(U32.sub(r, 1)), r, st.u32.dec_inc(r)), e)

def st.go.at.up.tup(m: Maybe<&2, Cr.Cir.Cell>, +x: Bk.Term, +y: Bk.Term, +upto: U32, +acc: List<&2, Cr.Cir.Cell>, +k: Nat,
  -more: List<&2, Cr.Cir.Cell> -> Mc.Img.Out,
  hm: {img.up(1n+st.Fsz(x, st.Fsz(y, k)), Mc.Img.Out.at(more(acc))) == img.up(k, upto) : U32}) ->
  {img.up(st.Fsz.tup(m, k, 1n+st.Fsz(x, st.Fsz(y, k))), Mc.Img.Out.at(Mc.Img.go.tup(m, upto, acc, more))) == img.up(k, upto) : U32}:
  match m:
    case Some{_}:
      st.at.node(upto, upto, k, k, {==})
    case None{}:
      hm

def st.go.at.up(+t: Bk.Term, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +prims: Mc.Img.Trie, +upto: U32, +acc: List<&2, Cr.Cir.Cell>, +k: Nat) ->
  {img.up(st.Fsz(t, k), Mc.Img.Out.at(Mc.Img.go(t, ids, refs, prims, upto, acc))) == img.up(k, upto) : U32}:
  match t:
    case Bk.Term.Var{_}:
      st.at.node(upto, upto, k, k, {==})
    case Bk.Term.Ref{_}:
      st.at.node(upto, upto, k, k, {==})
    case Bk.Term.Ann{+x, +y}:
      +oy = Mc.Img.go(y, ids, refs, prims, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      st.at.node(Mc.Img.Out.at(ox), upto, st.Fsz(x, st.Fsz(y, k)), k,
        Equal.trans(U32, img.up(st.Fsz(x, st.Fsz(y, k)), Mc.Img.Out.at(ox)), img.up(st.Fsz(y, k), Mc.Img.Out.at(oy)), img.up(k, upto),
          st.go.at.up(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy), st.Fsz(y, k)), st.go.at.up(y, ids, refs, prims, upto, acc, k)))
    case Bk.Term.Let{_, +x, +y}:
      +oy = Mc.Img.go(y, ids, refs, prims, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      st.at.node(Mc.Img.Out.at(ox), upto, st.Fsz(x, st.Fsz(y, k)), k,
        Equal.trans(U32, img.up(st.Fsz(x, st.Fsz(y, k)), Mc.Img.Out.at(ox)), img.up(st.Fsz(y, k), Mc.Img.Out.at(oy)), img.up(k, upto),
          st.go.at.up(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy), st.Fsz(y, k)), st.go.at.up(y, ids, refs, prims, upto, acc, k)))
    case Bk.Term.Typ{+x}:
      st.at.node(Mc.Img.Out.at(Mc.Img.go(x, ids, refs, prims, upto, acc)), upto, st.Fsz(x, k), k, st.go.at.up(x, ids, refs, prims, upto, acc, k))
    case Bk.Term.Min{+x, +y}:
      +oy = Mc.Img.go(y, ids, refs, prims, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      st.at.node(Mc.Img.Out.at(ox), upto, st.Fsz(x, st.Fsz(y, k)), k,
        Equal.trans(U32, img.up(st.Fsz(x, st.Fsz(y, k)), Mc.Img.Out.at(ox)), img.up(st.Fsz(y, k), Mc.Img.Out.at(oy)), img.up(k, upto),
          st.go.at.up(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy), st.Fsz(y, k)), st.go.at.up(y, ids, refs, prims, upto, acc, k)))
    case Bk.Term.All{_, +x, +y}:
      +oy = Mc.Img.go(y, ids, refs, prims, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      st.at.node(Mc.Img.Out.at(ox), upto, st.Fsz(x, st.Fsz(y, k)), k,
        Equal.trans(U32, img.up(st.Fsz(x, st.Fsz(y, k)), Mc.Img.Out.at(ox)), img.up(st.Fsz(y, k), Mc.Img.Out.at(oy)), img.up(k, upto),
          st.go.at.up(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy), st.Fsz(y, k)), st.go.at.up(y, ids, refs, prims, upto, acc, k)))
    case Bk.Term.Lam{_, +x}:
      st.at.node(Mc.Img.Out.at(Mc.Img.go(x, ids, refs, prims, upto, acc)), upto, st.Fsz(x, k), k, st.go.at.up(x, ids, refs, prims, upto, acc, k))
    case Bk.Term.App{_, +x, +y}:
      +oy = Mc.Img.go(y, ids, refs, prims, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      st.at.node(Mc.Img.Out.at(ox), upto, st.Fsz(x, st.Fsz(y, k)), k,
        Equal.trans(U32, img.up(st.Fsz(x, st.Fsz(y, k)), Mc.Img.Out.at(ox)), img.up(st.Fsz(y, k), Mc.Img.Out.at(oy)), img.up(k, upto),
          st.go.at.up(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy), st.Fsz(y, k)), st.go.at.up(y, ids, refs, prims, upto, acc, k)))
    case Bk.Term.Sig{_, +x, +y}:
      +oy = Mc.Img.go(y, ids, refs, prims, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      st.at.node(Mc.Img.Out.at(ox), upto, st.Fsz(x, st.Fsz(y, k)), k,
        Equal.trans(U32, img.up(st.Fsz(x, st.Fsz(y, k)), Mc.Img.Out.at(ox)), img.up(st.Fsz(y, k), Mc.Img.Out.at(oy)), img.up(k, upto),
          st.go.at.up(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy), st.Fsz(y, k)), st.go.at.up(y, ids, refs, prims, upto, acc, k)))
    case Bk.Term.Tup{+q, +x, +y}:
      +oy = Mc.Img.go(y, ids, refs, prims, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      +hm = st.at.node(Mc.Img.Out.at(ox), upto, st.Fsz(x, st.Fsz(y, k)), k,
        Equal.trans(U32, img.up(st.Fsz(x, st.Fsz(y, k)), Mc.Img.Out.at(ox)), img.up(st.Fsz(y, k), Mc.Img.Out.at(oy)), img.up(k, upto),
          st.go.at.up(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy), st.Fsz(y, k)), st.go.at.up(y, ids, refs, prims, upto, acc, k)))
      st.go.at.up.tup(Mc.Img.fold(Bk.Term.Tup{q, x, y}), x, y, upto, acc, k,
        a =>
          +oy2 = Mc.Img.go(y, ids, refs, prims, upto, a)
          +ox2 = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy2), Mc.Img.Out.cells(oy2))
          +dead = Bool.not(El.Quan.live(q))
          +v = (dead || Mc.Img.Out.value(ox2)) && Mc.Img.Out.value(oy2)
          +d = (dead || Mc.Img.Out.data(ox2)) && Mc.Img.Out.data(oy2)
          Mc.Img.node(U32.sub(Mc.Img.Out.at(ox2), 1), Mc.T.tup(), Mc.Img.quan(q), Mc.Img.flags(v, d), U32.max(Mc.Img.Out.fv(ox2), Mc.Img.Out.fv(oy2)),
            Mc.Img.Out.at(ox2), Mc.Img.Out.at(oy2), v, d, Mc.Img.Out.cells(ox2)),
        hm)
    case Bk.Term.Prj{+x}:
      st.at.node(Mc.Img.Out.at(Mc.Img.go(x, ids, refs, prims, upto, acc)), upto, st.Fsz(x, k), k, st.go.at.up(x, ids, refs, prims, upto, acc, k))
    case Bk.Term.Enu{_}:
      st.at.node(upto, upto, k, k, {==})
    case Bk.Term.Lab{_}:
      st.at.node(upto, upto, k, k, {==})
    case Bk.Term.Mat{_, +x, +y}:
      +oy = Mc.Img.go(y, ids, refs, prims, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      +pat = U32.sub(Mc.Img.Out.at(ox), 1)
      st.at.node(pat, upto, 1n+st.Fsz(x, st.Fsz(y, k)), k,
        st.at.node(Mc.Img.Out.at(ox), upto, st.Fsz(x, st.Fsz(y, k)), k,
          Equal.trans(U32, img.up(st.Fsz(x, st.Fsz(y, k)), Mc.Img.Out.at(ox)), img.up(st.Fsz(y, k), Mc.Img.Out.at(oy)), img.up(k, upto),
            st.go.at.up(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy), st.Fsz(y, k)), st.go.at.up(y, ids, refs, prims, upto, acc, k))))
    case Bk.Term.Efq{}:
      st.at.node(upto, upto, k, k, {==})
    case Bk.Term.Eql{+x, +y, +z}:
      +oz = Mc.Img.go(z, ids, refs, prims, upto, acc)
      +oy = Mc.Img.go(y, ids, refs, prims, Mc.Img.Out.at(oz), Mc.Img.Out.cells(oz))
      +pfv = U32.max(Mc.Img.Out.fv(oy), Mc.Img.Out.fv(oz))
      +pat = U32.sub(Mc.Img.Out.at(oy), 1)
      +pcells = Mc.Img.cell(Mc.Img.header(Mc.T.pair(), 0, 1024, pfv), Mc.Img.Out.at(oy), Mc.Img.Out.at(oz), Mc.Img.Out.cells(oy))
      +ox = Mc.Img.go(x, ids, refs, prims, pat, pcells)
      +yz = st.Fsz(y, st.Fsz(z, k))
      %Equal.sym(Nat, 1n+st.Fsz(x, yz), st.Fsz(x, 1n+yz), st.Fsz.succ(x, yz)) : {img.up(1n+_, U32.sub(Mc.Img.Out.at(ox), 1)) == img.up(k, upto) : U32}
      st.at.node(Mc.Img.Out.at(ox), upto, st.Fsz(x, 1n+yz), k,
        Equal.trans(U32, img.up(st.Fsz(x, 1n+yz), Mc.Img.Out.at(ox)), img.up(1n+yz, pat), img.up(k, upto),
          st.go.at.up(x, ids, refs, prims, pat, pcells, 1n+yz),
          st.at.node(Mc.Img.Out.at(oy), upto, yz, k,
            Equal.trans(U32, img.up(yz, Mc.Img.Out.at(oy)), img.up(st.Fsz(z, k), Mc.Img.Out.at(oz)), img.up(k, upto),
              st.go.at.up(y, ids, refs, prims, Mc.Img.Out.at(oz), Mc.Img.Out.cells(oz), st.Fsz(z, k)), st.go.at.up(z, ids, refs, prims, upto, acc, k)))))
    case Bk.Term.Rfl{}:
      st.at.node(upto, upto, k, k, {==})
    case Bk.Term.Rwt{+x, +y, +z}:
      +oz = Mc.Img.go(z, ids, refs, prims, upto, acc)
      +oy = Mc.Img.go(y, ids, refs, prims, Mc.Img.Out.at(oz), Mc.Img.Out.cells(oz))
      +pfv = U32.max(Mc.Img.down(Mc.Img.Out.fv(oy), 2), Mc.Img.Out.fv(oz))
      +pat = U32.sub(Mc.Img.Out.at(oy), 1)
      +pcells = Mc.Img.cell(Mc.Img.header(Mc.T.rwt_pf(), 0, 1024, pfv), Mc.Img.Out.at(oy), Mc.Img.Out.at(oz), Mc.Img.Out.cells(oy))
      +ox = Mc.Img.go(x, ids, refs, prims, pat, pcells)
      +yz = st.Fsz(y, st.Fsz(z, k))
      %Equal.sym(Nat, 1n+st.Fsz(x, yz), st.Fsz(x, 1n+yz), st.Fsz.succ(x, yz)) : {img.up(1n+_, U32.sub(Mc.Img.Out.at(ox), 1)) == img.up(k, upto) : U32}
      st.at.node(Mc.Img.Out.at(ox), upto, st.Fsz(x, 1n+yz), k,
        Equal.trans(U32, img.up(st.Fsz(x, 1n+yz), Mc.Img.Out.at(ox)), img.up(1n+yz, pat), img.up(k, upto),
          st.go.at.up(x, ids, refs, prims, pat, pcells, 1n+yz),
          st.at.node(Mc.Img.Out.at(oy), upto, yz, k,
            Equal.trans(U32, img.up(yz, Mc.Img.Out.at(oy)), img.up(st.Fsz(z, k), Mc.Img.Out.at(oz)), img.up(k, upto),
              st.go.at.up(y, ids, refs, prims, Mc.Img.Out.at(oz), Mc.Img.Out.cells(oz), st.Fsz(z, k)), st.go.at.up(z, ids, refs, prims, upto, acc, k)))))

def st.body.at(+v: Bk.Term, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +prims: Mc.Img.Trie, +at: U32, +acc: List<&2, Cr.Cir.Cell>) ->
  {Mc.Img.Out.at(Mc.Img.go(v, ids, refs, prims, U32.add(at, Mc.Img.size(v)), acc)) == at : U32}:
  +r = Mc.Img.Out.at(Mc.Img.go(v, ids, refs, prims, U32.add(at, Mc.Img.size(v)), acc))
  st.up.inj(st.Fsz(v, 0n), r, at,
    Equal.trans(U32, img.up(st.Fsz(v, 0n), r), U32.add(at, Mc.Img.size(v)), img.up(st.Fsz(v, 0n), at),
      st.go.at.up(v, ids, refs, prims, U32.add(at, Mc.Img.size(v)), acc, 0n), st.size.up(v, at)))

# Direct recursive specification of Img.bodies, proven equal to tail-recursive Img.bodies.go
def st.bodies.rec(ds: List<&2, Bk.Def>, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +prims: Mc.Img.Trie, +at: U32,
  acc: List<&2, Cr.Cir.Cell>) -> List<&2, Cr.Cir.Cell>:
  match ds:
    case Nil{}:
      acc
    case Con{Bk.Def{_, _, +v, _}, rest}:
      +upto = U32.add(at, Mc.Img.size(v))
      Mc.Img.Out.cells(Mc.Img.go(v, ids, refs, prims, upto, st.bodies.rec(rest, ids, refs, prims, upto, acc)))

def st.bodies.eq.go(
  ds: List<&2, Bk.Def>, +rds: List<&2, Bk.Def>, +res: List<&2, Mc.Img.Def>,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +prims: Mc.Img.Trie, +at: U32, +acc: List<&2, Cr.Cir.Cell>
) -> {Mc.Img.bodies.go(List.reverse.go(&2, Bk.Def, ds, rds), List.reverse.go(&2, Mc.Img.Def, Mc.Img.defs(ds, at), res), ids, refs, prims, acc) ==
      Mc.Img.bodies.go(rds, res, ids, refs, prims, st.bodies.rec(ds, ids, refs, prims, at, acc)) : List<&2, Cr.Cir.Cell>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +dt}, +rest}:
      +upto = U32.add(at, Mc.Img.size(v))
      st.bodies.eq.go(rest, Con{Bk.Def{k, T, v, dt}, rds}, Con{Mc.Img.Def{k, at, upto}, res}, ids, refs, prims, upto, acc)

def st.bodies.eq(+ds: List<&2, Bk.Def>, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +prims: Mc.Img.Trie, +at: U32) ->
  {Mc.Img.bodies(ds, Mc.Img.defs(ds, at), ids, refs, prims) == st.bodies.rec(ds, ids, refs, prims, at, Nil{}) : List<&2, Cr.Cir.Cell>}:
  st.bodies.eq.go(ds, Nil{}, Nil{}, ids, refs, prims, at, Nil{})

def st.go.len.tup(m: Maybe<&2, Cr.Cir.Cell>, +x: Bk.Term, +y: Bk.Term, +upto: U32, +acc: List<&2, Cr.Cir.Cell>,
  -more: List<&2, Cr.Cir.Cell> -> Mc.Img.Out,
  hm: {List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(more(acc))) == 1n+st.Fsz(x, st.Fsz(y, List.length(&2, Cr.Cir.Cell, acc))) : Nat}) ->
  {List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(Mc.Img.go.tup(m, upto, acc, more))) == st.Fsz.tup(m, List.length(&2, Cr.Cir.Cell, acc), 1n+st.Fsz(x, st.Fsz(y, List.length(&2, Cr.Cir.Cell, acc)))) : Nat}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      hm

def st.go.len(+t: Bk.Term, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +prims: Mc.Img.Trie, +upto: U32, +acc: List<&2, Cr.Cir.Cell>) ->
  {List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(Mc.Img.go(t, ids, refs, prims, upto, acc))) == st.Fsz(t, List.length(&2, Cr.Cir.Cell, acc)) : Nat}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+x, +y}:
      +oy = Mc.Img.go(y, ids, refs, prims, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)), st.Fsz(x, st.Fsz(y, List.length(&2, Cr.Cir.Cell, acc))),
        Equal.trans(Nat, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)), st.Fsz(x, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy))),
          st.Fsz(x, st.Fsz(y, List.length(&2, Cr.Cir.Cell, acc))),
          st.go.len(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy)),
          Equal.cong(Nat, Nat, z => st.Fsz(x, z), List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy)), st.Fsz(y, List.length(&2, Cr.Cir.Cell, acc)),
            st.go.len(y, ids, refs, prims, upto, acc))))
    case Bk.Term.Let{_, +x, +y}:
      +oy = Mc.Img.go(y, ids, refs, prims, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)), st.Fsz(x, st.Fsz(y, List.length(&2, Cr.Cir.Cell, acc))),
        Equal.trans(Nat, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)), st.Fsz(x, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy))),
          st.Fsz(x, st.Fsz(y, List.length(&2, Cr.Cir.Cell, acc))),
          st.go.len(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy)),
          Equal.cong(Nat, Nat, z => st.Fsz(x, z), List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy)), st.Fsz(y, List.length(&2, Cr.Cir.Cell, acc)),
            st.go.len(y, ids, refs, prims, upto, acc))))
    case Bk.Term.Typ{+x}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(Mc.Img.go(x, ids, refs, prims, upto, acc))),
        st.Fsz(x, List.length(&2, Cr.Cir.Cell, acc)), st.go.len(x, ids, refs, prims, upto, acc))
    case Bk.Term.Min{+x, +y}:
      +oy = Mc.Img.go(y, ids, refs, prims, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)), st.Fsz(x, st.Fsz(y, List.length(&2, Cr.Cir.Cell, acc))),
        Equal.trans(Nat, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)), st.Fsz(x, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy))),
          st.Fsz(x, st.Fsz(y, List.length(&2, Cr.Cir.Cell, acc))),
          st.go.len(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy)),
          Equal.cong(Nat, Nat, z => st.Fsz(x, z), List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy)), st.Fsz(y, List.length(&2, Cr.Cir.Cell, acc)),
            st.go.len(y, ids, refs, prims, upto, acc))))
    case Bk.Term.All{_, +x, +y}:
      +oy = Mc.Img.go(y, ids, refs, prims, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)), st.Fsz(x, st.Fsz(y, List.length(&2, Cr.Cir.Cell, acc))),
        Equal.trans(Nat, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)), st.Fsz(x, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy))),
          st.Fsz(x, st.Fsz(y, List.length(&2, Cr.Cir.Cell, acc))),
          st.go.len(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy)),
          Equal.cong(Nat, Nat, z => st.Fsz(x, z), List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy)), st.Fsz(y, List.length(&2, Cr.Cir.Cell, acc)),
            st.go.len(y, ids, refs, prims, upto, acc))))
    case Bk.Term.Lam{_, +x}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(Mc.Img.go(x, ids, refs, prims, upto, acc))),
        st.Fsz(x, List.length(&2, Cr.Cir.Cell, acc)), st.go.len(x, ids, refs, prims, upto, acc))
    case Bk.Term.App{_, +x, +y}:
      +oy = Mc.Img.go(y, ids, refs, prims, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)), st.Fsz(x, st.Fsz(y, List.length(&2, Cr.Cir.Cell, acc))),
        Equal.trans(Nat, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)), st.Fsz(x, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy))),
          st.Fsz(x, st.Fsz(y, List.length(&2, Cr.Cir.Cell, acc))),
          st.go.len(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy)),
          Equal.cong(Nat, Nat, z => st.Fsz(x, z), List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy)), st.Fsz(y, List.length(&2, Cr.Cir.Cell, acc)),
            st.go.len(y, ids, refs, prims, upto, acc))))
    case Bk.Term.Sig{_, +x, +y}:
      +oy = Mc.Img.go(y, ids, refs, prims, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)), st.Fsz(x, st.Fsz(y, List.length(&2, Cr.Cir.Cell, acc))),
        Equal.trans(Nat, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)), st.Fsz(x, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy))),
          st.Fsz(x, st.Fsz(y, List.length(&2, Cr.Cir.Cell, acc))),
          st.go.len(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy)),
          Equal.cong(Nat, Nat, z => st.Fsz(x, z), List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy)), st.Fsz(y, List.length(&2, Cr.Cir.Cell, acc)),
            st.go.len(y, ids, refs, prims, upto, acc))))
    case Bk.Term.Tup{+q, +x, +y}:
      +oy = Mc.Img.go(y, ids, refs, prims, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      +hm = Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)), st.Fsz(x, st.Fsz(y, List.length(&2, Cr.Cir.Cell, acc))),
        Equal.trans(Nat, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)), st.Fsz(x, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy))),
          st.Fsz(x, st.Fsz(y, List.length(&2, Cr.Cir.Cell, acc))),
          st.go.len(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy)),
          Equal.cong(Nat, Nat, z => st.Fsz(x, z), List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy)), st.Fsz(y, List.length(&2, Cr.Cir.Cell, acc)),
            st.go.len(y, ids, refs, prims, upto, acc))))
      st.go.len.tup(Mc.Img.fold(Bk.Term.Tup{q, x, y}), x, y, upto, acc,
        a =>
          +oy2 = Mc.Img.go(y, ids, refs, prims, upto, a)
          +ox2 = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy2), Mc.Img.Out.cells(oy2))
          +dead = Bool.not(El.Quan.live(q))
          +v = (dead || Mc.Img.Out.value(ox2)) && Mc.Img.Out.value(oy2)
          +d = (dead || Mc.Img.Out.data(ox2)) && Mc.Img.Out.data(oy2)
          Mc.Img.node(U32.sub(Mc.Img.Out.at(ox2), 1), Mc.T.tup(), Mc.Img.quan(q), Mc.Img.flags(v, d), U32.max(Mc.Img.Out.fv(ox2), Mc.Img.Out.fv(oy2)),
            Mc.Img.Out.at(ox2), Mc.Img.Out.at(oy2), v, d, Mc.Img.Out.cells(ox2)),
        hm)
    case Bk.Term.Prj{+x}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(Mc.Img.go(x, ids, refs, prims, upto, acc))),
        st.Fsz(x, List.length(&2, Cr.Cir.Cell, acc)), st.go.len(x, ids, refs, prims, upto, acc))
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +x, +y}:
      +oy = Mc.Img.go(y, ids, refs, prims, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      Equal.cong(Nat, Nat, z => 2n+z, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)), st.Fsz(x, st.Fsz(y, List.length(&2, Cr.Cir.Cell, acc))),
        Equal.trans(Nat, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)), st.Fsz(x, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy))),
          st.Fsz(x, st.Fsz(y, List.length(&2, Cr.Cir.Cell, acc))),
          st.go.len(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy)),
          Equal.cong(Nat, Nat, z => st.Fsz(x, z), List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy)), st.Fsz(y, List.length(&2, Cr.Cir.Cell, acc)),
            st.go.len(y, ids, refs, prims, upto, acc))))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+x, +y, +z}:
      +oz = Mc.Img.go(z, ids, refs, prims, upto, acc)
      +oy = Mc.Img.go(y, ids, refs, prims, Mc.Img.Out.at(oz), Mc.Img.Out.cells(oz))
      +pfv = U32.max(Mc.Img.Out.fv(oy), Mc.Img.Out.fv(oz))
      +pat = U32.sub(Mc.Img.Out.at(oy), 1)
      +pcells = Mc.Img.cell(Mc.Img.header(Mc.T.pair(), 0, 1024, pfv), Mc.Img.Out.at(oy), Mc.Img.Out.at(oz), Mc.Img.Out.cells(oy))
      +ox = Mc.Img.go(x, ids, refs, prims, pat, pcells)
      +eyz = Equal.trans(Nat, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy)), st.Fsz(y, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oz))),
        st.Fsz(y, st.Fsz(z, List.length(&2, Cr.Cir.Cell, acc))),
        st.go.len(y, ids, refs, prims, Mc.Img.Out.at(oz), Mc.Img.Out.cells(oz)),
        Equal.cong(Nat, Nat, w => st.Fsz(y, w), List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oz)), st.Fsz(z, List.length(&2, Cr.Cir.Cell, acc)),
          st.go.len(z, ids, refs, prims, upto, acc)))
      +ex = Equal.trans(Nat, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)), st.Fsz(x, 1n+List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy))),
        1n+st.Fsz(x, st.Fsz(y, st.Fsz(z, List.length(&2, Cr.Cir.Cell, acc)))),
        st.go.len(x, ids, refs, prims, pat, pcells),
        Equal.trans(Nat, st.Fsz(x, 1n+List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy))),
          st.Fsz(x, 1n+st.Fsz(y, st.Fsz(z, List.length(&2, Cr.Cir.Cell, acc)))),
          1n+st.Fsz(x, st.Fsz(y, st.Fsz(z, List.length(&2, Cr.Cir.Cell, acc)))),
          Equal.cong(Nat, Nat, w => st.Fsz(x, 1n+w), List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy)),
            st.Fsz(y, st.Fsz(z, List.length(&2, Cr.Cir.Cell, acc))), eyz),
          Equal.sym(Nat, 1n+st.Fsz(x, st.Fsz(y, st.Fsz(z, List.length(&2, Cr.Cir.Cell, acc)))),
            st.Fsz(x, 1n+st.Fsz(y, st.Fsz(z, List.length(&2, Cr.Cir.Cell, acc)))),
            st.Fsz.succ(x, st.Fsz(y, st.Fsz(z, List.length(&2, Cr.Cir.Cell, acc)))))))
      Equal.cong(Nat, Nat, w => 1n+w, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)),
        1n+st.Fsz(x, st.Fsz(y, st.Fsz(z, List.length(&2, Cr.Cir.Cell, acc)))), ex)
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+x, +y, +z}:
      +oz = Mc.Img.go(z, ids, refs, prims, upto, acc)
      +oy = Mc.Img.go(y, ids, refs, prims, Mc.Img.Out.at(oz), Mc.Img.Out.cells(oz))
      +pfv = U32.max(Mc.Img.down(Mc.Img.Out.fv(oy), 2), Mc.Img.Out.fv(oz))
      +pat = U32.sub(Mc.Img.Out.at(oy), 1)
      +pcells = Mc.Img.cell(Mc.Img.header(Mc.T.rwt_pf(), 0, 1024, pfv), Mc.Img.Out.at(oy), Mc.Img.Out.at(oz), Mc.Img.Out.cells(oy))
      +ox = Mc.Img.go(x, ids, refs, prims, pat, pcells)
      +eyz = Equal.trans(Nat, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy)), st.Fsz(y, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oz))),
        st.Fsz(y, st.Fsz(z, List.length(&2, Cr.Cir.Cell, acc))),
        st.go.len(y, ids, refs, prims, Mc.Img.Out.at(oz), Mc.Img.Out.cells(oz)),
        Equal.cong(Nat, Nat, w => st.Fsz(y, w), List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oz)), st.Fsz(z, List.length(&2, Cr.Cir.Cell, acc)),
          st.go.len(z, ids, refs, prims, upto, acc)))
      +ex = Equal.trans(Nat, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)), st.Fsz(x, 1n+List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy))),
        1n+st.Fsz(x, st.Fsz(y, st.Fsz(z, List.length(&2, Cr.Cir.Cell, acc)))),
        st.go.len(x, ids, refs, prims, pat, pcells),
        Equal.trans(Nat, st.Fsz(x, 1n+List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy))),
          st.Fsz(x, 1n+st.Fsz(y, st.Fsz(z, List.length(&2, Cr.Cir.Cell, acc)))),
          1n+st.Fsz(x, st.Fsz(y, st.Fsz(z, List.length(&2, Cr.Cir.Cell, acc)))),
          Equal.cong(Nat, Nat, w => st.Fsz(x, 1n+w), List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy)),
            st.Fsz(y, st.Fsz(z, List.length(&2, Cr.Cir.Cell, acc))), eyz),
          Equal.sym(Nat, 1n+st.Fsz(x, st.Fsz(y, st.Fsz(z, List.length(&2, Cr.Cir.Cell, acc)))),
            st.Fsz(x, 1n+st.Fsz(y, st.Fsz(z, List.length(&2, Cr.Cir.Cell, acc)))),
            st.Fsz.succ(x, st.Fsz(y, st.Fsz(z, List.length(&2, Cr.Cir.Cell, acc)))))))
      Equal.cong(Nat, Nat, w => 1n+w, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(ox)),
        1n+st.Fsz(x, st.Fsz(y, st.Fsz(z, List.length(&2, Cr.Cir.Cell, acc)))), ex)

def st.bodies.len(ds: List<&2, Bk.Def>, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +prims: Mc.Img.Trie, +at: U32, +acc: List<&2, Cr.Cir.Cell>) ->
  {List.length(&2, Cr.Cir.Cell, st.bodies.rec(ds, ids, refs, prims, at, acc)) == st.Fl(ds, List.length(&2, Cr.Cir.Cell, acc)) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, _, +v, _}, +rest}:
      +upto = U32.add(at, Mc.Img.size(v))
      +r = st.bodies.rec(rest, ids, refs, prims, upto, acc)
      Equal.trans(Nat, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(Mc.Img.go(v, ids, refs, prims, upto, r))),
        st.Fsz(v, List.length(&2, Cr.Cir.Cell, r)), st.Fsz(v, st.Fl(rest, List.length(&2, Cr.Cir.Cell, acc))),
        st.go.len(v, ids, refs, prims, upto, r),
        Equal.cong(Nat, Nat, z => st.Fsz(v, z), List.length(&2, Cr.Cir.Cell, r), st.Fl(rest, List.length(&2, Cr.Cir.Cell, acc)),
          st.bodies.len(rest, ids, refs, prims, upto, acc)))

def st.prefix.len(+main: U32, +acc: List<&2, Cr.Cir.Cell>) ->
  {List.length(&2, Cr.Cir.Cell, Mc.Img.prefix(main, acc)) == Nat.add(307n, List.length(&2, Cr.Cir.Cell, acc)) : Nat}:
  {==}

def st.cells.len(+ds: List<&2, Bk.Def>) ->
  {List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)) == Nat.add(307n, st.Fl(ds, 0n)) : Nat}:
  +ids = Hp.CgMeta.ids(ds)
  +refs = Hp.CgMeta.refs(ds)
  +prims = Hp.CgMeta.prims(ds)
  +main = Mc.Img.trie.find(refs, Pg.Program.name.main())
  +bd = Mc.Img.bodies(ds, Hp.CgMeta.es(ds), ids, refs, prims)
  +rec = st.bodies.rec(ds, ids, refs, prims, Mc.I.book(), Nil{})
  +ebd : {bd == Mc.Img.bodies(ds, Mc.Img.defs(ds, Mc.I.book()), ids, refs, prims) : List<&2, Cr.Cir.Cell>} = {==}
  +el0 : {List.length(&2, Cr.Cir.Cell, Nil{}) == 0n : Nat} = {==}
  %Equal.sym(List<&2, Cr.Cir.Cell>, Mc.Img.cells(ds), Mc.Img.prefix(main, bd), Hp.CgMeta.cells.eq(ds)) :
    {List.length(&2, Cr.Cir.Cell, _) == Nat.add(307n, st.Fl(ds, 0n)) : Nat}
  %el0 : {List.length(&2, Cr.Cir.Cell, Mc.Img.prefix(main, bd)) == Nat.add(307n, st.Fl(ds, _)) : Nat}
  Equal.trans(Nat, List.length(&2, Cr.Cir.Cell, Mc.Img.prefix(main, bd)),
    Nat.add(307n, List.length(&2, Cr.Cir.Cell, bd)), Nat.add(307n, st.Fl(ds, List.length(&2, Cr.Cir.Cell, Nil{}))),
    st.prefix.len(main, bd),
    Equal.cong(Nat, Nat, z => Nat.add(307n, z), List.length(&2, Cr.Cir.Cell, bd), st.Fl(ds, List.length(&2, Cr.Cir.Cell, Nil{})),
      Equal.trans(Nat, List.length(&2, Cr.Cir.Cell, bd), List.length(&2, Cr.Cir.Cell, rec),
        st.Fl(ds, List.length(&2, Cr.Cir.Cell, Nil{})),
        Equal.cong(List<&2, Cr.Cir.Cell>, Nat, cs => List.length(&2, Cr.Cir.Cell, cs), bd, rec,
          Equal.trans(List<&2, Cr.Cir.Cell>, bd, Mc.Img.bodies(ds, Mc.Img.defs(ds, Mc.I.book()), ids, refs, prims), rec,
            ebd, st.bodies.eq(ds, ids, refs, prims, Mc.I.book()))),
        st.bodies.len(ds, ids, refs, prims, Mc.I.book(), Nil{}))))

def st.drop0(xs: List<&2, Bk.Term>) -> {List.drop(&2, Bk.Term, xs, 0n) == xs : List<&2, Bk.Term>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def st.drop.tl(xs: List<&2, Bk.Term>, j: Nat) ->
  {List.drop(&2, Bk.Term, xs, 1n+j) == List.tail(&2, Bk.Term, List.drop(&2, Bk.Term, xs, j)) : List<&2, Bk.Term>}:
  match xs j:
    case Nil{} _:
      {==}
    case Con{_, +t} 0n:
      st.drop0(t)
    case Con{_, +t} 1n+p:
      st.drop.tl(t, p)

def st.get.hd(xs: List<&2, Bk.Term>, j: Nat) ->
  {List.get(&2, Bk.Term, xs, j) == List.head(&2, Bk.Term, List.drop(&2, Bk.Term, xs, j)) : Maybe<&2, Bk.Term>}:
  match xs j:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{_, +t} 1n+p:
      st.get.hd(t, p)

def st.TmAt(ts: List<&2, Bk.Term>, +img: List<&2, Bk.Term>, +at: U32) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{t, _}:
      {Hp.V.img.at(img, at) == Some{t} : Maybe<&2, Bk.Term>}

def st.Pl(+im: U32, +at: U32) -> Data:
  st.P2(N.Le(1n, U32.to_nat(at)), N.Le(U32.to_nat(at), U32.to_nat(im)))

def st.Lay(cs: List<&2, Cr.Cir.Cell>, +ts: List<&2, Bk.Term>, +m: Cr.Cir.Cells, +img: List<&2, Bk.Term>, +im: U32, +at: U32) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{c, cr}:
      st.P2({Cr.Cir.Cells.get(m, at) == c : Cr.Cir.Cell},
        st.P2(st.TmAt(ts, img, at),
          st.P2(st.Pl(im, at),
            st.Lay(cr, List.tail(&2, Bk.Term, ts), m, img, im, U32.inc(at)))))

def st.tm.at(ts: List<&2, Bk.Term>, +img: List<&2, Bk.Term>, +at: U32, +j: Nat,
  hd: {List.drop(&2, Bk.Term, img, j) == ts : List<&2, Bk.Term>},
  +hj: {U32.to_nat(at) == 1n+j : Nat}) -> st.TmAt(ts, img, at):
  match ts:
    case Nil{}:
      Unit{}
    case Con{+t, +tr}:
      +h1 = {(%Equal.sym(Nat, U32.to_nat(at), 1n+j, hj) : N.Le(1n, _); N.le_zero(j)) : N.Le(1n, U32.to_nat(at))}
      +ej = st.succ.inj(U32.to_nat(U32.sub(at, 1)), j,
        Equal.trans(Nat, 1n+U32.to_nat(U32.sub(at, 1)), U32.to_nat(at), 1n+j, st.dec.nat(at, h1), hj))
      %Equal.sym(Nat, U32.to_nat(U32.sub(at, 1)), j, ej) : {List.get(&2, Bk.Term, img, _) == Some{t} : Maybe<&2, Bk.Term>}
      Equal.trans(Maybe<&2, Bk.Term>, List.get(&2, Bk.Term, img, j), List.head(&2, Bk.Term, List.drop(&2, Bk.Term, img, j)), Some{t},
        st.get.hd(img, j), Equal.cong(List<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => List.head(&2, Bk.Term, z),
          List.drop(&2, Bk.Term, img, j), Con{t, tr}, hd))

def st.load.frame(cs: List<&2, Cr.Cir.Cell>, +at: U32, +m: Cr.Cir.Cells, +q: U32, +M: U32,
  +hlo: N.Le(1n+U32.to_nat(q), U32.to_nat(at)),
  hhi: N.Le(Nat.add(U32.to_nat(at), List.length(&2, Cr.Cir.Cell, cs)), U32.to_nat(M))) ->
  {Cr.Cir.Cells.get(Cr.Cir.load(cs, at, m), q) == Cr.Cir.Cells.get(m, q) : Cr.Cir.Cell}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +cr}:
      +a = U32.to_nat(at)
      +l = List.length(&2, Cr.Cir.Cell, cr)
      +h1 = N.le_rw_l(Nat.add(a, 1n+l), 1n+Nat.add(a, l), U32.to_nat(M), N.add_succ_r(a, l), hhi)
      +ham = N.le_trans(1n+a, 1n+Nat.add(a, l), U32.to_nat(M), N.le_add_r(a, l), h1)
      +ei = img.u32.inc_nat(at, M, ham)
      +hlo2 = {(%Equal.sym(Nat, U32.to_nat(U32.inc(at)), 1n+a, ei) : N.Le(1n+U32.to_nat(q), _); N.le_succ(1n+U32.to_nat(q), a, hlo)) : N.Le(1n+U32.to_nat(q), U32.to_nat(U32.inc(at)))}
      +hhi2 = N.le_rw_l(1n+Nat.add(a, l), Nat.add(U32.to_nat(U32.inc(at)), l), U32.to_nat(M),
        Equal.cong(Nat, Nat, z => Nat.add(z, l), 1n+a, U32.to_nat(U32.inc(at)), Equal.sym(Nat, U32.to_nat(U32.inc(at)), 1n+a, ei)), h1)
      +e1 = st.load.frame(cr, U32.inc(at), Cr.Cir.Cells.set(m, at, c), q, M, hlo2, hhi2)
      +e2 = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, at, c), q),
        Bool.pick(Cr.Cir.Cell, U32.is_eq(at, q), c, Cr.Cir.Cells.get(m, q)), Cr.Cir.Cells.get(m, q),
        Lg.cells.get_set(m, at, c, q),
        Equal.cong(Bool, Cr.Cir.Cell, b => Bool.pick(Cr.Cir.Cell, b, c, Cr.Cir.Cells.get(m, q)),
          U32.is_eq(at, q), False{}, img.u32.ne_gt(at, q, hlo)))
      Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.load(cr, U32.inc(at), Cr.Cir.Cells.set(m, at, c)), q),
        Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, at, c), q), Cr.Cir.Cells.get(m, q), e1, e2)

def st.load.lay(cs: List<&2, Cr.Cir.Cell>, +ts: List<&2, Bk.Term>, +at: U32, +m: Cr.Cir.Cells, +img: List<&2, Bk.Term>,
  +im: U32, +M: U32, +j: Nat,
  +hd: {List.drop(&2, Bk.Term, img, j) == ts : List<&2, Bk.Term>},
  +hj: {U32.to_nat(at) == 1n+j : Nat},
  +hb: N.Le(Nat.add(U32.to_nat(at), List.length(&2, Cr.Cir.Cell, cs)), 1n+U32.to_nat(im)),
  +hM: N.Le(1n+U32.to_nat(im), U32.to_nat(M))) ->
  st.Lay(cs, ts, Cr.Cir.load(cs, at, m), img, im, at):
  match cs:
    case Nil{}:
      Unit{}
    case Con{+c, +cr}:
      +a = U32.to_nat(at)
      +l = List.length(&2, Cr.Cir.Cell, cr)
      +mc = Cr.Cir.Cells.set(m, at, c)
      +hb1 = N.le_rw_l(Nat.add(a, 1n+l), 1n+Nat.add(a, l), 1n+U32.to_nat(im), N.add_succ_r(a, l), hb)
      +hai = N.le_trans(a, Nat.add(a, l), U32.to_nat(im), N.le_add_r(a, l), hb1)
      +haM = N.le_trans(1n+a, 1n+U32.to_nat(im), U32.to_nat(M), hai, hM)
      +ei = img.u32.inc_nat(at, M, haM)
      +ia = U32.to_nat(U32.inc(at))
      +hb2 = N.le_rw_l(1n+Nat.add(a, l), Nat.add(ia, l), 1n+U32.to_nat(im),
        Equal.cong(Nat, Nat, z => Nat.add(z, l), 1n+a, ia, Equal.sym(Nat, ia, 1n+a, ei)), hb1)
      +ec = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.load(cr, U32.inc(at), mc), at), Cr.Cir.Cells.get(mc, at), c,
        st.load.frame(cr, U32.inc(at), mc, at, M, (%Equal.sym(Nat, ia, 1n+a, ei) : N.Le(1n+a, _); N.le_refl(1n+a)),
          N.le_trans(Nat.add(ia, l), 1n+U32.to_nat(im), U32.to_nat(M), hb2, hM)),
        Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(mc, at), Bool.pick(Cr.Cir.Cell, U32.is_eq(at, at), c, Cr.Cir.Cells.get(m, at)), c,
          Lg.cells.get_set(m, at, c, at),
          Equal.cong(Bool, Cr.Cir.Cell, b => Bool.pick(Cr.Cir.Cell, b, c, Cr.Cir.Cells.get(m, at)),
            U32.is_eq(at, at), True{}, img.u32.eq_refl(at))))
      +pl = {Tuple{(%Equal.sym(Nat, a, 1n+j, hj) : N.Le(1n, _); N.le_zero(j)), hai} : st.Pl(im, at)}
      +hd2 = Equal.trans(List<&2, Bk.Term>, List.drop(&2, Bk.Term, img, 1n+j), List.tail(&2, Bk.Term, List.drop(&2, Bk.Term, img, j)),
        List.tail(&2, Bk.Term, ts), st.drop.tl(img, j),
        Equal.cong(List<&2, Bk.Term>, List<&2, Bk.Term>, z => List.tail(&2, Bk.Term, z), List.drop(&2, Bk.Term, img, j), ts, hd))
      +hj2 = Equal.trans(Nat, ia, 1n+a, 2n+j, ei, Equal.cong(Nat, Nat, z => 1n+z, a, 1n+j, hj))
      Tuple{ec, Tuple{st.tm.at(ts, img, at, j, hd, hj), Tuple{pl,
        st.load.lay(cr, List.tail(&2, Bk.Term, ts), U32.inc(at), mc, img, im, M, 1n+j, hd2, hj2, hb2, hM)}}}

def st.Drop(-A: Data, n: Nat, xs: List<&2, A>) -> List<&2, A>:
  match n:
    case 0n:
      xs
    case 1n+p:
      st.Drop(A, p, List.tail(&2, A, xs))

def st.lay.tl(+cs: List<&2, Cr.Cir.Cell>, +ts: List<&2, Bk.Term>, +m: Cr.Cir.Cells, +img: List<&2, Bk.Term>, +im: U32,
  +at: U32, h: st.Lay(cs, ts, m, img, im, at)) ->
  st.Lay(List.tail(&2, Cr.Cir.Cell, cs), List.tail(&2, Bk.Term, ts), m, img, im, U32.inc(at)):
  match cs:
    case Nil{}:
      Unit{}
    case Con{_, _}:
      (_, r1) = h
      (_, r2) = r1
      (_, r3) = r2
      r3

def st.lay.drop(n: Nat, +cs: List<&2, Cr.Cir.Cell>, +ts: List<&2, Bk.Term>, +m: Cr.Cir.Cells, +img: List<&2, Bk.Term>, +im: U32,
  +at: U32, h: st.Lay(cs, ts, m, img, im, at)) ->
  st.Lay(st.Drop(Cr.Cir.Cell, n, cs), st.Drop(Bk.Term, n, ts), m, img, im, img.up(n, at)):
  match n:
    case 0n:
      h
    case 1n+p:
      st.lay.drop(p, List.tail(&2, Cr.Cir.Cell, cs), List.tail(&2, Bk.Term, ts), m, img, im, U32.inc(at),
        st.lay.tl(cs, ts, m, img, im, at, h))

def st.add1.le(+l: Nat) -> N.Le(Nat.add(U32.to_nat(1), l), 1n+l):
  N.le_refl(1n+l)

def st.lay.img(+ds: List<&2, Bk.Def>, +k: U32, +M: U32,
  +hk: {U32.to_nat(k) == List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)) : Nat},
  +hM: N.Le(1n+U32.to_nat(k), U32.to_nat(M))) ->
  st.Lay(Mc.Img.cells(ds), I.Cx.terms(ds), Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{}), I.Cx.terms(ds), k, 1):
  +l = List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds))
  st.load.lay(Mc.Img.cells(ds), I.Cx.terms(ds), 1, Cr.Cir.Cells.none{}, I.Cx.terms(ds), k, M, 0n, st.drop0(I.Cx.terms(ds)), {==},
    N.le_rw_r(Nat.add(U32.to_nat(1), l), 1n+l, 1n+U32.to_nat(k),
      Equal.cong(Nat, Nat, z => 1n+z, l, U32.to_nat(k), Equal.sym(Nat, U32.to_nat(k), l, hk)),
      st.add1.le(l)),
    hM)

# Stage 3: table, byte cache, and fixed cells

def st.lay.tbl(xs: List<&2, Cr.Cir.Cell>, +ys: List<&2, Cr.Cir.Cell>, +ts: List<&2, Bk.Term>, +m: Cr.Cir.Cells,
  +img: List<&2, Bk.Term>, +im: U32, +at: U32,
  h: st.Lay(List.append(&2, Cr.Cir.Cell, xs, ys), ts, m, img, im, at)) ->
  {Hp.ImgOK.table(xs, m, at) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Cr.Cir.Cell{+f0, +a, +b, +d}, +rest}:
      (+ec, r1) = h
      (_, r2) = r1
      (_, r3) = r2
      +e1 = Equal.trans(Bool, U32.is_eq(Hp.Fd(1n, m, at), a), U32.is_eq(a, a), True{},
        Equal.cong(Cr.Cir.Cell, Bool, cell => U32.is_eq(Cr.Cir.Cell.get(1n, cell), a),
          Cr.Cir.Cells.get(m, at), Cr.Cir.Cell{f0, a, b, d}, ec), img.u32.eq_refl(a))
      +e2 = Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, m, at), b), U32.is_eq(b, b), True{},
        Equal.cong(Cr.Cir.Cell, Bool, cell => U32.is_eq(Cr.Cir.Cell.get(2n, cell), b),
          Cr.Cir.Cells.get(m, at), Cr.Cir.Cell{f0, a, b, d}, ec), img.u32.eq_refl(b))
      +e3 = Equal.trans(Bool, U32.is_eq(Hp.Fd(3n, m, at), d), U32.is_eq(d, d), True{},
        Equal.cong(Cr.Cir.Cell, Bool, cell => U32.is_eq(Cr.Cir.Cell.get(3n, cell), d),
          Cr.Cir.Cells.get(m, at), Cr.Cir.Cell{f0, a, b, d}, ec), img.u32.eq_refl(d))
      img.bool.and4_i(U32.is_eq(Hp.Fd(1n, m, at), a), U32.is_eq(Hp.Fd(2n, m, at), b), U32.is_eq(Hp.Fd(3n, m, at), d),
        Hp.ImgOK.table(rest, m, U32.inc(at)), e1, e2, e3,
        st.lay.tbl(rest, ys, List.tail(&2, Bk.Term, ts), m, img, im, U32.inc(at), r3))

def st.prefix.table(+main: U32, +acc: List<&2, Cr.Cir.Cell>) ->
  {st.Drop(Cr.Cir.Cell, 282n, Mc.Img.prefix(main, acc)) ==
    List.append(&2, Cr.Cir.Cell, Mc.Img.table([]), st.Drop(Cr.Cir.Cell, 307n, Mc.Img.prefix(main, acc))) : List<&2, Cr.Cir.Cell>}:
  {==}

def st.cells.table(+ds: List<&2, Bk.Def>) ->
  {st.Drop(Cr.Cir.Cell, 282n, Mc.Img.cells(ds)) == List.append(&2, Cr.Cir.Cell, Mc.Img.table([]), st.Drop(Cr.Cir.Cell, 307n, Mc.Img.cells(ds))) :
    List<&2, Cr.Cir.Cell>}:
  +pre = Mc.Img.prefix(Mc.Img.trie.find(Hp.CgMeta.refs(ds), Pg.Program.name.main()),
    Mc.Img.bodies(ds, Hp.CgMeta.es(ds), Hp.CgMeta.ids(ds), Hp.CgMeta.refs(ds), Hp.CgMeta.prims(ds)))
  %Equal.sym(List<&2, Cr.Cir.Cell>, Mc.Img.cells(ds), pre, Hp.CgMeta.cells.eq(ds)) :
    {st.Drop(Cr.Cir.Cell, 282n, _) == List.append(&2, Cr.Cir.Cell, Mc.Img.table([]), st.Drop(Cr.Cir.Cell, 307n, _)) : List<&2, Cr.Cir.Cell>}
  st.prefix.table(Mc.Img.trie.find(Hp.CgMeta.refs(ds), Pg.Program.name.main()),
    Mc.Img.bodies(ds, Hp.CgMeta.es(ds), Hp.CgMeta.ids(ds), Hp.CgMeta.refs(ds), Hp.CgMeta.prims(ds)))

# a layout moved to equal cells and an equal start, at abstract arguments (on the
# image's cells a conversion would rebuild them)
def st.lay.re(+cs: List<&2, Cr.Cir.Cell>, +cs2: List<&2, Cr.Cir.Cell>, +ts: List<&2, Bk.Term>, +m: Cr.Cir.Cells,
  +img: List<&2, Bk.Term>, +im: U32, +at: U32, +at2: U32,
  +ec: {cs == cs2 : List<&2, Cr.Cir.Cell>}, +ea: {at == at2 : U32}, h: st.Lay(cs, ts, m, img, im, at)) ->
  st.Lay(cs2, ts, m, img, im, at2):
  %ec : st.Lay(_, ts, m, img, im, at2)
  %ea : st.Lay(cs, ts, m, img, im, _)
  h

def st.table(+ds: List<&2, Bk.Def>, +m: Cr.Cir.Cells, +im: U32,
  h: st.Lay(Mc.Img.cells(ds), I.Cx.terms(ds), m, I.Cx.terms(ds), im, 1)) ->
  {Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()) == True{} : Bool}:
  +ts = st.Drop(Bk.Term, 282n, I.Cx.terms(ds))
  +ys = st.Drop(Cr.Cir.Cell, 307n, Mc.Img.cells(ds))
  +r = st.lay.drop(282n, Mc.Img.cells(ds), I.Cx.terms(ds), m, I.Cx.terms(ds), im, 1, h)
  +r2 = st.lay.re(st.Drop(Cr.Cir.Cell, 282n, Mc.Img.cells(ds)), List.append(&2, Cr.Cir.Cell, Mc.Img.table([]), ys), ts, m,
    I.Cx.terms(ds), im, img.up(282n, 1), Mc.I.table(), st.cells.table(ds), {==}, r)
  st.lay.tbl(Mc.Img.table([]), ys, ts, m, I.Cx.terms(ds), im, Mc.I.table(), r2)

def st.lay.bytes.go(n: Nat, +i: U32, +at: U32, +ys: List<&2, Cr.Cir.Cell>, +ts: List<&2, Bk.Term>, +m: Cr.Cir.Cells,
  +img: List<&2, Bk.Term>, +im: U32, +eat: {at == U32.add(Mc.I.cache(), i) : U32},
  h: st.Lay(Mc.Img.bytes(n, i, ys), ts, m, img, im, at)) ->
  {Hp.ImgOK.bytes.go(n, i, m) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      (+ec, r1) = h
      (_, r2) = r1
      (_, r3) = r2
      +c = U32.add(Mc.I.cache(), i)
      +ecc = {(%eat : {Cr.Cir.Cells.get(m, _) == Cr.Cir.Cell{1875, 0, 8, i} : Cr.Cir.Cell}; ec) :
        {Cr.Cir.Cells.get(m, c) == Cr.Cir.Cell{1875, 0, 8, i} : Cr.Cir.Cell}}
      +e0 = Equal.cong(Cr.Cir.Cell, Bool, cell => U32.is_eq(Cr.Cir.Cell.get(0n, cell), Mc.M.h.word_static()),
        Cr.Cir.Cells.get(m, c), Cr.Cir.Cell{1875, 0, 8, i}, ecc)
      +e2 = Equal.cong(Cr.Cir.Cell, Bool, cell => U32.is_eq(Cr.Cir.Cell.get(2n, cell), 8),
        Cr.Cir.Cells.get(m, c), Cr.Cir.Cell{1875, 0, 8, i}, ecc)
      +e3 = Equal.trans(Bool, U32.is_eq(Hp.Fd(3n, m, c), i), U32.is_eq(i, i), True{},
        Equal.cong(Cr.Cir.Cell, Bool, cell => U32.is_eq(Cr.Cir.Cell.get(3n, cell), i),
          Cr.Cir.Cells.get(m, c), Cr.Cir.Cell{1875, 0, 8, i}, ecc), img.u32.eq_refl(i))
      +eat2 = Equal.trans(U32, U32.inc(at), U32.inc(c), U32.add(Mc.I.cache(), U32.inc(i)),
        Equal.cong(U32, U32, z => U32.inc(z), at, c, eat),
        Equal.sym(U32, U32.add(Mc.I.cache(), U32.inc(i)), U32.inc(c), st.add.inc(Mc.I.cache(), i)))
      img.bool.and4_i(U32.is_eq(Hp.Fd(0n, m, c), Mc.M.h.word_static()), U32.is_eq(Hp.Fd(2n, m, c), 8),
        U32.is_eq(Hp.Fd(3n, m, c), i), Hp.ImgOK.bytes.go(j, U32.inc(i), m), e0, e2, e3,
        st.lay.bytes.go(j, U32.inc(i), U32.inc(at), ys, List.tail(&2, Bk.Term, ts), m, img, im, eat2, r3))

def st.lay.bytes(n: Nat, +i: U32, +at: U32, +ys: List<&2, Cr.Cir.Cell>, +ts: List<&2, Bk.Term>, +m: Cr.Cir.Cells,
  +img: List<&2, Bk.Term>, +im: U32, +eat: {at == U32.add(Mc.I.cache(), i) : U32},
  h: st.Lay(Mc.Img.bytes(n, i, ys), ts, m, img, im, at)) ->
  {Hp.ImgOK.bytes(n, i, m) == True{} : Bool}:
  %Equal.sym(Bool, Hp.ImgOK.bytes(n, i, m), Hp.ImgOK.bytes.go(n, i, m), Hp.ImgOK.bytes.eq(n, i, m)) : {_ == True{} : Bool}
  st.lay.bytes.go(n, i, at, ys, ts, m, img, im, eat, h)

# the prefix's byte cache, at an abstract main id and bodies
def st.prefix.bytes(+main: U32, +acc: List<&2, Cr.Cir.Cell>) ->
  {st.Drop(Cr.Cir.Cell, 26n, Mc.Img.prefix(main, acc)) == Mc.Img.bytes(256n, 0, st.Drop(Cr.Cir.Cell, 282n, Mc.Img.prefix(main, acc))) :
    List<&2, Cr.Cir.Cell>}:
  {==}

def st.cells.bytes(+ds: List<&2, Bk.Def>) ->
  {st.Drop(Cr.Cir.Cell, 26n, Mc.Img.cells(ds)) == Mc.Img.bytes(256n, 0, st.Drop(Cr.Cir.Cell, 282n, Mc.Img.cells(ds))) :
    List<&2, Cr.Cir.Cell>}:
  +pre = Mc.Img.prefix(Mc.Img.trie.find(Hp.CgMeta.refs(ds), Pg.Program.name.main()),
    Mc.Img.bodies(ds, Hp.CgMeta.es(ds), Hp.CgMeta.ids(ds), Hp.CgMeta.refs(ds), Hp.CgMeta.prims(ds)))
  %Equal.sym(List<&2, Cr.Cir.Cell>, Mc.Img.cells(ds), pre, Hp.CgMeta.cells.eq(ds)) :
    {st.Drop(Cr.Cir.Cell, 26n, _) == Mc.Img.bytes(256n, 0, st.Drop(Cr.Cir.Cell, 282n, _)) : List<&2, Cr.Cir.Cell>}
  st.prefix.bytes(Mc.Img.trie.find(Hp.CgMeta.refs(ds), Pg.Program.name.main()),
    Mc.Img.bodies(ds, Hp.CgMeta.es(ds), Hp.CgMeta.ids(ds), Hp.CgMeta.refs(ds), Hp.CgMeta.prims(ds)))

def st.bytes(+ds: List<&2, Bk.Def>, +m: Cr.Cir.Cells, +im: U32,
  h: st.Lay(Mc.Img.cells(ds), I.Cx.terms(ds), m, I.Cx.terms(ds), im, 1)) ->
  {Hp.ImgOK.bytes(256n, 0, m) == True{} : Bool}:
  +ts = st.Drop(Bk.Term, 26n, I.Cx.terms(ds))
  +ys = st.Drop(Cr.Cir.Cell, 282n, Mc.Img.cells(ds))
  +r = st.lay.drop(26n, Mc.Img.cells(ds), I.Cx.terms(ds), m, I.Cx.terms(ds), im, 1, h)
  +r2 = st.lay.re(st.Drop(Cr.Cir.Cell, 26n, Mc.Img.cells(ds)), Mc.Img.bytes(256n, 0, ys), ts, m,
    I.Cx.terms(ds), im, img.up(26n, 1), Mc.I.cache(), st.cells.bytes(ds), {==}, r)
  st.lay.bytes(256n, 0, Mc.I.cache(), ys, ts, m, I.Cx.terms(ds), im, {==}, r2)

# Node verification kit (shared by fixed cells and body terms)

def st.fd0(+m: Cr.Cir.Cells, +c: U32, +f0: U32, +f1: U32, +f2: U32, +f3: U32,
  ec: {Cr.Cir.Cells.get(m, c) == Cr.Cir.Cell{f0, f1, f2, f3} : Cr.Cir.Cell}) -> {Hp.Fd(0n, m, c) == f0 : U32}:
  Equal.cong(Cr.Cir.Cell, U32, cell => Cr.Cir.Cell.get(0n, cell), Cr.Cir.Cells.get(m, c), Cr.Cir.Cell{f0, f1, f2, f3}, ec)

def st.fd2(+m: Cr.Cir.Cells, +c: U32, +f0: U32, +f1: U32, +f2: U32, +f3: U32,
  ec: {Cr.Cir.Cells.get(m, c) == Cr.Cir.Cell{f0, f1, f2, f3} : Cr.Cir.Cell}) -> {Hp.Fd(2n, m, c) == f2 : U32}:
  Equal.cong(Cr.Cir.Cell, U32, cell => Cr.Cir.Cell.get(2n, cell), Cr.Cir.Cells.get(m, c), Cr.Cir.Cell{f0, f1, f2, f3}, ec)

def st.fd3(+m: Cr.Cir.Cells, +c: U32, +f0: U32, +f1: U32, +f2: U32, +f3: U32,
  ec: {Cr.Cir.Cells.get(m, c) == Cr.Cir.Cell{f0, f1, f2, f3} : Cr.Cir.Cell}) -> {Hp.Fd(3n, m, c) == f3 : U32}:
  Equal.cong(Cr.Cir.Cell, U32, cell => Cr.Cir.Cell.get(3n, cell), Cr.Cir.Cells.get(m, c), Cr.Cir.Cell{f0, f1, f2, f3}, ec)

def st.tg_of(+m: Cr.Cir.Cells, +c: U32, +tg: U32, +q: U32, +fl: U32, +fv: U32,
  e0: {Hp.Fd(0n, m, c) == Mc.Img.header(tg, q, fl, fv) : U32},
  hfits: {Hs.Hd.fits(tg, q, fl, fv) == True{} : Bool}) -> {Hp.Tg(m, c) == tg : U32}:
  Equal.trans(U32, Hp.Tg(m, c), Hs.Hd.tag(Mc.Img.header(tg, q, fl, fv)), tg,
    Equal.cong(U32, U32, w => Hs.Hd.tag(w), Hp.Fd(0n, m, c), Mc.Img.header(tg, q, fl, fv), e0),
    Hs.hd.tag_of(tg, q, fl, fv, hfits))

def st.qn_of(+m: Cr.Cir.Cells, +c: U32, +tg: U32, +q: U32, +fl: U32, +fv: U32,
  e0: {Hp.Fd(0n, m, c) == Mc.Img.header(tg, q, fl, fv) : U32},
  hfits: {Hs.Hd.fits(tg, q, fl, fv) == True{} : Bool}) -> {Hp.Qn(m, c) == q : U32}:
  Equal.trans(U32, Hp.Qn(m, c), Hs.Hd.q(Mc.Img.header(tg, q, fl, fv)), q,
    Equal.cong(U32, U32, w => Hs.Hd.q(w), Hp.Fd(0n, m, c), Mc.Img.header(tg, q, fl, fv), e0),
    Hs.hd.q_of(tg, q, fl, fv, hfits))

def st.fv_of(+m: Cr.Cir.Cells, +c: U32, +tg: U32, +q: U32, +fl: U32, +fv: U32,
  e0: {Hp.Fd(0n, m, c) == Mc.Img.header(tg, q, fl, fv) : U32},
  hfits: {Hs.Hd.fits(tg, q, fl, fv) == True{} : Bool}) -> {Hp.Fv(m, c) == fv : U32}:
  Equal.trans(U32, Hp.Fv(m, c), Hs.Hd.fv(Mc.Img.header(tg, q, fl, fv)), fv,
    Equal.cong(U32, U32, w => Hs.Hd.fv(w), Hp.Fd(0n, m, c), Mc.Img.header(tg, q, fl, fv), e0),
    Hs.hd.fv_of(tg, q, fl, fv, hfits))

def st.fl_of(+m: Cr.Cir.Cells, +c: U32, +tg: U32, +q: U32, +fl: U32, +fv: U32, +bit: U32,
  e0: {Hp.Fd(0n, m, c) == Mc.Img.header(tg, q, fl, fv) : U32},
  hfits: {Hs.Hd.fits(tg, q, fl, fv) == True{} : Bool},
  hb: {Hs.Hd.flag_bit(bit) == True{} : Bool}) -> {Hp.Fl(m, c, bit) == Hs.Hd.has(fl, bit) : Bool}:
  Equal.trans(Bool, Hp.Fl(m, c, bit), Hs.Hd.has(Mc.Img.header(tg, q, fl, fv), bit), Hs.Hd.has(fl, bit),
    Equal.cong(U32, Bool, w => Hs.Hd.has(w, bit), Hp.Fd(0n, m, c), Mc.Img.header(tg, q, fl, fv), e0),
    Hs.hd.has_of(tg, q, fl, fv, bit, hfits, hb))

def st.mask_of(+m: Cr.Cir.Cells, +c: U32, +tg: U32,
  +etg: {Hp.Tg(m, c) == tg : U32}, +hnb: {Hp.Fl(m, c, 4096) == False{} : Bool}) -> {Hp.V.mask(m, c) == Hs.Tbl.mask(tg) : U32}:
  %Equal.sym(Bool, Hp.Fl(m, c, 4096), False{}, hnb) :
    {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))),
      Hs.Tbl.mask(Hp.Tg(m, c))) == Hs.Tbl.mask(tg) : U32}
  Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, c), tg, etg)

def st.within.append(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx,
  +hx: {Hp.ImgOK.within(xs, x) == True{} : Bool}, +hy: {Hp.ImgOK.within(ys, x) == True{} : Bool}) ->
  {Hp.ImgOK.within(List.append(&2, U32, xs, ys), x) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+c, +rest}:
      K.bool.and_i(Hp.ImgOK.in(x, c), Hp.ImgOK.within(List.append(&2, U32, rest, ys), x),
        K.bool.and_l(Hp.ImgOK.in(x, c), Hp.ImgOK.within(rest, x), hx),
        st.within.append(rest, ys, x, K.bool.and_r(Hp.ImgOK.in(x, c), Hp.ImgOK.within(rest, x), hx), hy))

def st.within.step(f: Nat, +m: Cr.Cir.Cells, +c: U32, +x: Hp.Cx, +mk: U32,
  +emk: {Hp.V.mask(m, c) == mk : U32}, +hin: {Hp.ImgOK.in(x, c) == True{} : Bool},
  +hr: {Hp.ImgOK.within(
    Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
      Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), x) == True{} : Bool}) ->
  {Hp.ImgOK.within(Hp.V.cells(1n+f, m, c), x) == True{} : Bool}:
  %Equal.sym(U32, Hp.V.mask(m, c), mk, emk) :
    {Hp.ImgOK.in(x, c) && Hp.ImgOK.within(
      Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), x) == True{} : Bool}
  K.bool.and_i(Hp.ImgOK.in(x, c),
    Hp.ImgOK.within(
      Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), x),
    hin, hr)

def st.within.m0(f: Nat, +m: Cr.Cir.Cells, +c: U32, +x: Hp.Cx,
  +emk: {Hp.V.mask(m, c) == 0 : U32}, +hin: {Hp.ImgOK.in(x, c) == True{} : Bool}) ->
  {Hp.ImgOK.within(Hp.V.cells(f, m, c), x) == True{} : Bool}:
  match f:
    case 0n:
      {==}
    case 1n+f2:
      st.within.step(f2, m, c, x, 0, emk, hin, {==})

def st.within.m1(f: Nat, +m: Cr.Cir.Cells, +c: U32, +c2: U32, +x: Hp.Cx,
  +emk: {Hp.V.mask(m, c) == 1 : U32}, +e2: {Hp.Fd(2n, m, c) == c2 : U32}, +hin: {Hp.ImgOK.in(x, c) == True{} : Bool},
  w2: @+n: Nat -> {Hp.ImgOK.within(Hp.V.cells(n, m, c2), x) == True{} : Bool}) ->
  {Hp.ImgOK.within(Hp.V.cells(f, m, c), x) == True{} : Bool}:
  match f:
    case 0n:
      {==}
    case 1n+(+f2):
      +h2 = {(%Equal.sym(U32, Hp.Fd(2n, m, c), c2, e2) : {Hp.ImgOK.within(Hp.V.cells(f2, m, _), x) == True{} : Bool}; w2(f2)) :
        {Hp.ImgOK.within(Hp.V.cells(f2, m, Hp.Fd(2n, m, c)), x) == True{} : Bool}}
      st.within.step(f2, m, c, x, 1, emk, hin, st.within.append(Hp.V.cells(f2, m, Hp.Fd(2n, m, c)), [], x, h2, {==}))

def st.within.m2(f: Nat, +m: Cr.Cir.Cells, +c: U32, +c3: U32, +x: Hp.Cx,
  +emk: {Hp.V.mask(m, c) == 2 : U32}, +e3: {Hp.Fd(3n, m, c) == c3 : U32}, +hin: {Hp.ImgOK.in(x, c) == True{} : Bool},
  w3: @+n: Nat -> {Hp.ImgOK.within(Hp.V.cells(n, m, c3), x) == True{} : Bool}) ->
  {Hp.ImgOK.within(Hp.V.cells(f, m, c), x) == True{} : Bool}:
  match f:
    case 0n:
      {==}
    case 1n+(+f2):
      +h3 = {(%Equal.sym(U32, Hp.Fd(3n, m, c), c3, e3) : {Hp.ImgOK.within(Hp.V.cells(f2, m, _), x) == True{} : Bool}; w3(f2)) :
        {Hp.ImgOK.within(Hp.V.cells(f2, m, Hp.Fd(3n, m, c)), x) == True{} : Bool}}
      st.within.step(f2, m, c, x, 2, emk, hin, st.within.append(Hp.V.cells(f2, m, Hp.Fd(3n, m, c)), [], x, h3, {==}))

def st.within.m3(f: Nat, +m: Cr.Cir.Cells, +c: U32, +c2: U32, +c3: U32, +x: Hp.Cx,
  +emk: {Hp.V.mask(m, c) == 3 : U32}, +e2: {Hp.Fd(2n, m, c) == c2 : U32}, +e3: {Hp.Fd(3n, m, c) == c3 : U32},
  +hin: {Hp.ImgOK.in(x, c) == True{} : Bool},
  w2: @+n: Nat -> {Hp.ImgOK.within(Hp.V.cells(n, m, c2), x) == True{} : Bool},
  w3: @+n: Nat -> {Hp.ImgOK.within(Hp.V.cells(n, m, c3), x) == True{} : Bool}) ->
  {Hp.ImgOK.within(Hp.V.cells(f, m, c), x) == True{} : Bool}:
  match f:
    case 0n:
      {==}
    case 1n+(+f2):
      +h2 = {(%Equal.sym(U32, Hp.Fd(2n, m, c), c2, e2) : {Hp.ImgOK.within(Hp.V.cells(f2, m, _), x) == True{} : Bool}; w2(f2)) :
        {Hp.ImgOK.within(Hp.V.cells(f2, m, Hp.Fd(2n, m, c)), x) == True{} : Bool}}
      +h3 = {(%Equal.sym(U32, Hp.Fd(3n, m, c), c3, e3) : {Hp.ImgOK.within(Hp.V.cells(f2, m, _), x) == True{} : Bool}; w3(f2)) :
        {Hp.ImgOK.within(Hp.V.cells(f2, m, Hp.Fd(3n, m, c)), x) == True{} : Bool}}
      +h3a = st.within.append(Hp.V.cells(f2, m, Hp.Fd(3n, m, c)), [], x, h3, {==})
      st.within.step(f2, m, c, x, 3, emk, hin,
        st.within.append(Hp.V.cells(f2, m, Hp.Fd(2n, m, c)), List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(3n, m, c)), []), x, h2, h3a))

def st.stok.nz(+m: Cr.Cir.Cells, +c: U32, +tg: U32, +etg: {Hp.Tg(m, c) == tg : U32},
  +htg: {U32.is_zero(tg) == False{} : Bool}, +hall: {Hp.V.all.static(Hp.Ptrs(m, c), m) == True{} : Bool}) ->
  {Hp.V.st.ok(m, c) == True{} : Bool}:
  +hnz = Equal.trans(Bool, U32.is_zero(Hp.Tg(m, c)), U32.is_zero(tg), False{},
    Equal.cong(U32, Bool, z => U32.is_zero(z), Hp.Tg(m, c), tg, etg), htg)
  K.bool.or_r(Bool.not(Hp.Fl(m, c, Mc.F.static())),
    Hp.V.all.static(Hp.Ptrs(m, c), m) && (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c)))),
    K.bool.and_i(Hp.V.all.static(Hp.Ptrs(m, c), m),
      Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))),
      hall, K.bool.or_l(Bool.not(U32.is_zero(Hp.Tg(m, c))), Bool.not(U32.is_zero(Hp.Fv(m, c))), K.bool.not_f(U32.is_zero(Hp.Tg(m, c)), hnz))))

def st.ptrs.m0(+m: Cr.Cir.Cells, +c: U32, +emk: {Hp.V.mask(m, c) == 0 : U32}) -> {Hp.V.all.static(Hp.Ptrs(m, c), m) == True{} : Bool}:
  %Equal.sym(U32, Hp.V.mask(m, c), 0, emk) :
    {Hp.V.all.static(Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, c), [])), m) == True{} : Bool}
  {==}

def st.ptrs.m1(+m: Cr.Cir.Cells, +c: U32, +c2: U32, +emk: {Hp.V.mask(m, c) == 1 : U32},
  +e2: {Hp.Fd(2n, m, c) == c2 : U32}, +hs2: {Hp.Fl(m, c2, 1024) == True{} : Bool}) ->
  {Hp.V.all.static(Hp.Ptrs(m, c), m) == True{} : Bool}:
  %Equal.sym(U32, Hp.V.mask(m, c), 1, emk) :
    {Hp.V.all.static(Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, c), [])), m) == True{} : Bool}
  %Equal.sym(U32, Hp.Fd(2n, m, c), c2, e2) : {Hp.Fl(m, _, 1024) && True{} == True{} : Bool}
  K.bool.and_i(Hp.Fl(m, c2, 1024), True{}, hs2, {==})

def st.ptrs.m2(+m: Cr.Cir.Cells, +c: U32, +c3: U32, +emk: {Hp.V.mask(m, c) == 2 : U32},
  +e3: {Hp.Fd(3n, m, c) == c3 : U32}, +hs3: {Hp.Fl(m, c3, 1024) == True{} : Bool}) ->
  {Hp.V.all.static(Hp.Ptrs(m, c), m) == True{} : Bool}:
  %Equal.sym(U32, Hp.V.mask(m, c), 2, emk) :
    {Hp.V.all.static(Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, c), [])), m) == True{} : Bool}
  %Equal.sym(U32, Hp.Fd(3n, m, c), c3, e3) : {Hp.Fl(m, _, 1024) && True{} == True{} : Bool}
  K.bool.and_i(Hp.Fl(m, c3, 1024), True{}, hs3, {==})

def st.ptrs.m3(+m: Cr.Cir.Cells, +c: U32, +c2: U32, +c3: U32, +emk: {Hp.V.mask(m, c) == 3 : U32},
  +e2: {Hp.Fd(2n, m, c) == c2 : U32}, +e3: {Hp.Fd(3n, m, c) == c3 : U32},
  +hs2: {Hp.Fl(m, c2, 1024) == True{} : Bool}, +hs3: {Hp.Fl(m, c3, 1024) == True{} : Bool}) ->
  {Hp.V.all.static(Hp.Ptrs(m, c), m) == True{} : Bool}:
  %Equal.sym(U32, Hp.V.mask(m, c), 3, emk) :
    {Hp.V.all.static(Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, c), [])), m) == True{} : Bool}
  %Equal.sym(U32, Hp.Fd(2n, m, c), c2, e2) : {Hp.Fl(m, _, 1024) && (Hp.Fl(m, Hp.Fd(3n, m, c), 1024) && True{}) == True{} : Bool}
  %Equal.sym(U32, Hp.Fd(3n, m, c), c3, e3) : {Hp.Fl(m, c2, 1024) && (Hp.Fl(m, _, 1024) && True{}) == True{} : Bool}
  K.bool.and_i(Hp.Fl(m, c2, 1024), Hp.Fl(m, c3, 1024) && True{}, hs2, K.bool.and_i(Hp.Fl(m, c3, 1024), True{}, hs3, {==}))

def st.fvok.nz(+m: Cr.Cir.Cells, +c: U32, +tg: U32, +fv: U32,
  +etg: {Hp.Tg(m, c) == tg : U32}, +htg: {U32.is_zero(tg) == False{} : Bool},
  +efv: {Hp.Fv(m, c) == fv : U32}, +ekids: {Hp.V.fv.kids(m, c) == fv : U32}) ->
  {Hp.V.fv.ok(m, c) == True{} : Bool}:
  +hnz = Equal.trans(Bool, U32.is_zero(Hp.Tg(m, c)), U32.is_zero(tg), False{},
    Equal.cong(U32, Bool, z => U32.is_zero(z), Hp.Tg(m, c), tg, etg), htg)
  %Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), False{}, hnz) :
    {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || U32.is_eq(Hp.Fv(m, c), Hp.V.fv.var(Hp.Fd(2n, m, c))),
      U32.is_eq(Hp.Fv(m, c), Hp.V.fv.kids(m, c))) == True{} : Bool}
  img.u32.eq_of(Hp.Fv(m, c), Hp.V.fv.kids(m, c),
    Equal.trans(U32, Hp.Fv(m, c), fv, Hp.V.fv.kids(m, c), efv, Equal.sym(U32, Hp.V.fv.kids(m, c), fv, ekids)))

def st.fvkids.m0(+m: Cr.Cir.Cells, +c: U32, +tg: U32, +etg: {Hp.Tg(m, c) == tg : U32},
  +emk: {Hs.Tbl.mask(tg) == 0 : U32}) -> {Hp.V.fv.kids(m, c) == 0 : U32}:
  +e1 = Equal.trans(U32, Hs.Tbl.mask(Hp.Tg(m, c)), Hs.Tbl.mask(tg), 0,
    Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, c), tg, etg), emk)
  %Equal.sym(U32, Hs.Tbl.mask(Hp.Tg(m, c)), 0, e1) :
    {U32.max(
      Bool.pick(U32, U32.is_zero(U32.and(_, 1)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
      Bool.pick(U32, U32.is_zero(U32.and(_, 2)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == 0 : U32}
  {==}

def st.fvkids.m1(+m: Cr.Cir.Cells, +c: U32, +tg: U32, +c2: U32, +fv2: U32, +b2: U32,
  +etg: {Hp.Tg(m, c) == tg : U32}, +emk: {Hs.Tbl.mask(tg) == 1 : U32},
  +eb2: {U32.from_nat(Hs.Tbl.bind(tg, 2n)) == b2 : U32},
  +e2: {Hp.Fd(2n, m, c) == c2 : U32}, +ef2: {Hp.Fv(m, c2) == fv2 : U32}) ->
  {Hp.V.fv.kids(m, c) == Mc.Img.down(fv2, b2) : U32}:
  +e1 = Equal.trans(U32, Hs.Tbl.mask(Hp.Tg(m, c)), Hs.Tbl.mask(tg), 1,
    Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, c), tg, etg), emk)
  +eb = Equal.trans(U32, U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 2n)), U32.from_nat(Hs.Tbl.bind(tg, 2n)), b2,
    Equal.cong(U32, U32, z => U32.from_nat(Hs.Tbl.bind(z, 2n)), Hp.Tg(m, c), tg, etg), eb2)
  +ef = Equal.trans(U32, Hp.Fv(m, Hp.Fd(2n, m, c)), Hp.Fv(m, c2), fv2,
    Equal.cong(U32, U32, z => Hp.Fv(m, z), Hp.Fd(2n, m, c), c2, e2), ef2)
  %Equal.sym(U32, Hs.Tbl.mask(Hp.Tg(m, c)), 1, e1) :
    {U32.max(
      Bool.pick(U32, U32.is_zero(U32.and(_, 1)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
      Bool.pick(U32, U32.is_zero(U32.and(_, 2)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == Mc.Img.down(fv2, b2) : U32}
  %Equal.sym(U32, U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 2n)), b2, eb) :
    {U32.max(Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), _), 0) == Mc.Img.down(fv2, b2) : U32}
  %Equal.sym(U32, Hp.Fv(m, Hp.Fd(2n, m, c)), fv2, ef) :
    {U32.max(Mc.Img.down(_, b2), 0) == Mc.Img.down(fv2, b2) : U32}
  st.u32.max0_r(Mc.Img.down(fv2, b2))

def st.fvkids.m2(+m: Cr.Cir.Cells, +c: U32, +tg: U32, +c3: U32, +fv3: U32,
  +etg: {Hp.Tg(m, c) == tg : U32}, +emk: {Hs.Tbl.mask(tg) == 2 : U32},
  +eb3: {U32.from_nat(Hs.Tbl.bind(tg, 3n)) == 0 : U32},
  +e3: {Hp.Fd(3n, m, c) == c3 : U32}, +ef3: {Hp.Fv(m, c3) == fv3 : U32}) ->
  {Hp.V.fv.kids(m, c) == fv3 : U32}:
  +e1 = Equal.trans(U32, Hs.Tbl.mask(Hp.Tg(m, c)), Hs.Tbl.mask(tg), 2,
    Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, c), tg, etg), emk)
  +eb = Equal.trans(U32, U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 3n)), U32.from_nat(Hs.Tbl.bind(tg, 3n)), 0,
    Equal.cong(U32, U32, z => U32.from_nat(Hs.Tbl.bind(z, 3n)), Hp.Tg(m, c), tg, etg), eb3)
  +ef = Equal.trans(U32, Hp.Fv(m, Hp.Fd(3n, m, c)), Hp.Fv(m, c3), fv3,
    Equal.cong(U32, U32, z => Hp.Fv(m, z), Hp.Fd(3n, m, c), c3, e3), ef3)
  %Equal.sym(U32, Hs.Tbl.mask(Hp.Tg(m, c)), 2, e1) :
    {U32.max(
      Bool.pick(U32, U32.is_zero(U32.and(_, 1)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
      Bool.pick(U32, U32.is_zero(U32.and(_, 2)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == fv3 : U32}
  %Equal.sym(U32, U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 3n)), 0, eb) :
    {U32.max(0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), _)) == fv3 : U32}
  %Equal.sym(U32, Hp.Fv(m, Hp.Fd(3n, m, c)), fv3, ef) :
    {U32.max(0, Mc.Img.down(_, 0)) == fv3 : U32}
  %Equal.sym(U32, Mc.Img.down(fv3, 0), fv3, st.img.down0(fv3)) :
    {U32.max(0, _) == fv3 : U32}
  st.u32.max0_l(fv3)

def st.fvkids.m3(+m: Cr.Cir.Cells, +c: U32, +tg: U32, +c2: U32, +c3: U32, +fv2: U32, +fv3: U32, +b2: U32, +b3: U32,
  +etg: {Hp.Tg(m, c) == tg : U32}, +emk: {Hs.Tbl.mask(tg) == 3 : U32},
  +eb2: {U32.from_nat(Hs.Tbl.bind(tg, 2n)) == b2 : U32}, +eb3: {U32.from_nat(Hs.Tbl.bind(tg, 3n)) == b3 : U32},
  +e2: {Hp.Fd(2n, m, c) == c2 : U32}, +e3: {Hp.Fd(3n, m, c) == c3 : U32},
  +ef2: {Hp.Fv(m, c2) == fv2 : U32}, +ef3: {Hp.Fv(m, c3) == fv3 : U32}) ->
  {Hp.V.fv.kids(m, c) == U32.max(Mc.Img.down(fv2, b2), Mc.Img.down(fv3, b3)) : U32}:
  +e1 = Equal.trans(U32, Hs.Tbl.mask(Hp.Tg(m, c)), Hs.Tbl.mask(tg), 3,
    Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, c), tg, etg), emk)
  +eb2x = Equal.trans(U32, U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 2n)), U32.from_nat(Hs.Tbl.bind(tg, 2n)), b2,
    Equal.cong(U32, U32, z => U32.from_nat(Hs.Tbl.bind(z, 2n)), Hp.Tg(m, c), tg, etg), eb2)
  +eb3x = Equal.trans(U32, U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 3n)), U32.from_nat(Hs.Tbl.bind(tg, 3n)), b3,
    Equal.cong(U32, U32, z => U32.from_nat(Hs.Tbl.bind(z, 3n)), Hp.Tg(m, c), tg, etg), eb3)
  +ef2x = Equal.trans(U32, Hp.Fv(m, Hp.Fd(2n, m, c)), Hp.Fv(m, c2), fv2,
    Equal.cong(U32, U32, z => Hp.Fv(m, z), Hp.Fd(2n, m, c), c2, e2), ef2)
  +ef3x = Equal.trans(U32, Hp.Fv(m, Hp.Fd(3n, m, c)), Hp.Fv(m, c3), fv3,
    Equal.cong(U32, U32, z => Hp.Fv(m, z), Hp.Fd(3n, m, c), c3, e3), ef3)
  %Equal.sym(U32, Hs.Tbl.mask(Hp.Tg(m, c)), 3, e1) :
    {U32.max(
      Bool.pick(U32, U32.is_zero(U32.and(_, 1)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
      Bool.pick(U32, U32.is_zero(U32.and(_, 2)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == U32.max(Mc.Img.down(fv2, b2), Mc.Img.down(fv3, b3)) : U32}
  %Equal.sym(U32, U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 2n)), b2, eb2x) :
    {U32.max(Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), _), Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == U32.max(Mc.Img.down(fv2, b2), Mc.Img.down(fv3, b3)) : U32}
  %Equal.sym(U32, U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 3n)), b3, eb3x) :
    {U32.max(Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), b2), Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), _)) == U32.max(Mc.Img.down(fv2, b2), Mc.Img.down(fv3, b3)) : U32}
  %Equal.sym(U32, Hp.Fv(m, Hp.Fd(2n, m, c)), fv2, ef2x) :
    {U32.max(Mc.Img.down(_, b2), Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), b3)) == U32.max(Mc.Img.down(fv2, b2), Mc.Img.down(fv3, b3)) : U32}
  %Equal.sym(U32, Hp.Fv(m, Hp.Fd(3n, m, c)), fv3, ef3x) :
    {U32.max(Mc.Img.down(fv2, b2), Mc.Img.down(_, b3)) == U32.max(Mc.Img.down(fv2, b2), Mc.Img.down(fv3, b3)) : U32}
  {==}

def st.ncon(+m: Cr.Cir.Cells, +c: U32, +tg: U32, +etg: {Hp.Tg(m, c) == tg : U32},
  +hne: {U32.is_eq(tg, Mc.T.con()) == False{} : Bool}) ->
  {Bool.or(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())), Hp.Fl(m, c, 256)) == True{} : Bool}:
  +e1 = Equal.trans(Bool, U32.is_eq(Hp.Tg(m, c), Mc.T.con()), U32.is_eq(tg, Mc.T.con()), False{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.T.con()), Hp.Tg(m, c), tg, etg), hne)
  K.bool.or_l(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())), Hp.Fl(m, c, 256), K.bool.not_f(U32.is_eq(Hp.Tg(m, c), Mc.T.con()), e1))

def st.vchk.mk(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hnb: {Hp.Fl(m, c, 4096) == False{} : Bool},
  +hdt: {Hp.Fl(m, c, 512) == El.Term.is_data(t) : Bool},
  +hvl: {Bool.or(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(Hp.Cx.ds(x), t, False{})) == True{} : Bool},
  +hcv: {Bool.or(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())), Hp.Fl(m, c, 256)) == True{} : Bool},
  +hqk: {Hp.V.q.ok(Hp.Qn(m, c), t) == True{} : Bool},
  +hlf: {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) == True{} : Bool},
  +hfv: {Hp.V.fv.ok(m, c) == True{} : Bool},
  +hst: {Hp.V.st.ok(m, c) == True{} : Bool}) -> {Hp.V.chk(x, m, c, d, t) == True{} : Bool}:
  +p1 = K.bool.not_f(Hp.Fl(m, c, 4096), hnb)
  +p2 = Equal.trans(Bool, Hp.V.beq(Hp.Fl(m, c, 512), El.Term.is_data(t)), Hp.V.beq(El.Term.is_data(t), El.Term.is_data(t)), True{},
    Equal.cong(Bool, Bool, b => Hp.V.beq(b, El.Term.is_data(t)), Hp.Fl(m, c, 512), El.Term.is_data(t), hdt),
    img.bool.beq_refl(El.Term.is_data(t)))
  +a4 = img.bool.and4_i(Bool.not(Hp.Fl(m, c, 4096)), Hp.V.beq(Hp.Fl(m, c, 512), El.Term.is_data(t)),
    Bool.or(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(Hp.Cx.ds(x), t, False{})),
    Bool.or(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())), Hp.Fl(m, c, 256)), p1, p2, hvl, hcv)
  img.bool.and5_i(
    Bool.and(Bool.and(Bool.and(Bool.not(Hp.Fl(m, c, 4096)), Hp.V.beq(Hp.Fl(m, c, 512), El.Term.is_data(t))),
      Bool.or(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(Hp.Cx.ds(x), t, False{}))),
      Bool.or(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())), Hp.Fl(m, c, 256))),
    Hp.V.q.ok(Hp.Qn(m, c), t),
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t), Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c),
    a4, hqk, hlf, hfv, hst)

def st.vtm.mk1(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hnz: {U32.is_zero(c) == False{} : Bool},
  +eb: {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
    e => None{}, e => None{}, tg => d1 => d2 => k => None{}) == Some{t} : Maybe<&2, Bk.Term>},
  +hchk: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.V.tm(1n, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  %Equal.sym(Bool, U32.is_zero(c), False{}, hnz) :
    {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
      e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Maybe<&2, Bk.Term>,
    Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
      e => None{}, e => None{}, tg => d1 => d2 => k => None{}),
    Some{t}, eb) :
    {Hp.V.keep(False{}, _, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  Equal.cong(Bool, Maybe<&2, Bk.Term>, b => Bool.pick(Maybe<&2, Bk.Term>, b, Some{t}, None{}),
    Hp.V.chk(x, m, c, d, t), True{}, hchk)

def st.vtm.mk2(+f2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hnz: {U32.is_zero(c) == False{} : Bool},
  +eb: {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
    e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), e),
    tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1),
      Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k)) == Some{t} : Maybe<&2, Bk.Term>},
  +hchk: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.V.tm(2n+f2, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  %Equal.sym(Bool, U32.is_zero(c), False{}, hnz) :
    {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
      e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), e),
      tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1),
        Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k)), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Maybe<&2, Bk.Term>,
    Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
      e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), e),
      tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1),
        Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k)),
    Some{t}, eb) :
    {Hp.V.keep(False{}, _, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  Equal.cong(Bool, Maybe<&2, Bk.Term>, b => Bool.pick(Maybe<&2, Bk.Term>, b, Some{t}, None{}),
    Hp.V.chk(x, m, c, d, t), True{}, hchk)

def st.vis.of(+r: Maybe<&2, Bk.Term>, +t: Bk.Term, +e: {r == Some{t} : Maybe<&2, Bk.Term>}) -> {Hp.V.is(r, t) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Bk.Term>, r, Some{t}, e) : {Hp.V.is(_, t) == True{} : Bool}
  C.term.is_eq_refl(t)

# Fixed cells: 17 labels, 6 constant pairs, WNil, Zero, ref_main

def st.fixed.lab.tm(+g: Nat, +ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells, +i: U32, +nm: List<&2, Word(8n)>,
  +ec: {Cr.Cir.Cells.get(m, Mc.I.lab(i)) == Cr.Cir.Cell{1549, 0, i, 0} : Cr.Cir.Cell},
  +ev: {Hp.V.name(Mc.Img.known(Mc.Img.names.defs(ds)), i) == Some{nm} : Maybe<&2, List<&2, Word(8n)>>},
  +ei: {Mc.Img.id(Mc.Img.known(Mc.Img.names.defs(ds)), nm, 0) == i : U32},
  +hnz: {U32.is_zero(Mc.I.lab(i)) == False{} : Bool}) ->
  {Hp.V.tm(1n+g, I.Cx.of(ds, k, first), m, Mc.I.lab(i), 0n) == Some{Bk.Term.Lab{nm}} : Maybe<&2, Bk.Term>}:
  +x = I.Cx.of(ds, k, first)
  +c = Mc.I.lab(i)
  +e0 = st.fd0(m, c, 1549, 0, i, 0, ec)
  +e2 = st.fd2(m, c, 1549, 0, i, 0, ec)
  +etg = st.tg_of(m, c, 13, 0, 1536, 0, e0, {==})
  +efv = st.fv_of(m, c, 13, 0, 1536, 0, e0, {==})
  +hnb = st.fl_of(m, c, 13, 0, 1536, 0, 4096, e0, {==}, {==})
  +hdt = st.fl_of(m, c, 13, 0, 1536, 0, 512, e0, {==}, {==})
  +hvl = Equal.trans(Bool, Bool.or(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(ds, Bk.Term.Lab{nm}, False{})),
    Bool.or(Bool.not(False{}), True{}), True{},
    Equal.cong(Bool, Bool, b => Bool.or(Bool.not(b), True{}), Hp.Fl(m, c, 256), False{}, st.fl_of(m, c, 13, 0, 1536, 0, 256, e0, {==}, {==})), {==})
  +hcv = st.ncon(m, c, 13, etg, {==})
  +emk = st.mask_of(m, c, 13, etg, hnb)
  +hlf = Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, m, c), Mc.Img.id(Mc.Img.known(Mc.Img.names.defs(ds)), nm, 0)),
    U32.is_eq(i, i), True{},
    Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, m, c), Mc.Img.id(Mc.Img.known(Mc.Img.names.defs(ds)), nm, 0)),
      U32.is_eq(i, Mc.Img.id(Mc.Img.known(Mc.Img.names.defs(ds)), nm, 0)), U32.is_eq(i, i),
      Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.Img.id(Mc.Img.known(Mc.Img.names.defs(ds)), nm, 0)), Hp.Fd(2n, m, c), i, e2),
      Equal.cong(U32, Bool, z => U32.is_eq(i, z), Mc.Img.id(Mc.Img.known(Mc.Img.names.defs(ds)), nm, 0), i, ei)),
    img.u32.eq_refl(i))
  +hfv = st.fvok.nz(m, c, 13, 0, etg, {==}, efv, st.fvkids.m0(m, c, 13, etg, {==}))
  +hst = st.stok.nz(m, c, 13, etg, {==}, st.ptrs.m0(m, c, emk))
  +eb = Equal.trans(Maybe<&2, Bk.Term>,
    Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
      e => None{}, e => None{}, tg => d1 => d2 => k0 => None{}),
    Hp.V.lab(Hp.V.name(Mc.Img.known(Mc.Img.names.defs(ds)), Hp.Fd(2n, m, c))), Some{Bk.Term.Lab{nm}},
    Equal.cong(U32, Maybe<&2, Bk.Term>, tg => Hp.V.build(U32.to_nat(tg), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
      e => None{}, e => None{}, tg0 => d1 => d2 => k0 => None{}),
      Hp.Tg(m, c), 13, etg),
    Equal.trans(Maybe<&2, Bk.Term>, Hp.V.lab(Hp.V.name(Mc.Img.known(Mc.Img.names.defs(ds)), Hp.Fd(2n, m, c))),
      Hp.V.lab(Hp.V.name(Mc.Img.known(Mc.Img.names.defs(ds)), i)), Some{Bk.Term.Lab{nm}},
      Equal.cong(U32, Maybe<&2, Bk.Term>, z => Hp.V.lab(Hp.V.name(Mc.Img.known(Mc.Img.names.defs(ds)), z)), Hp.Fd(2n, m, c), i, e2),
      Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Maybe<&2, Bk.Term>, r => Hp.V.lab(r),
        Hp.V.name(Mc.Img.known(Mc.Img.names.defs(ds)), i), Some{nm}, ev)))
  +e1 = st.vtm.mk1(x, m, c, 0n, Bk.Term.Lab{nm}, hnz, eb,
    st.vchk.mk(x, m, c, 0n, Bk.Term.Lab{nm}, hnb, hdt, hvl, hcv, {==}, hlf, hfv, hst))
  Hp.view.more(1n, g, x, m, c, 0n, Bk.Term.Lab{nm}, e1)

def st.fixed.lab(+g: Nat, +ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells, +i: U32, +nm: List<&2, Word(8n)>,
  +ec: {Cr.Cir.Cells.get(m, Mc.I.lab(i)) == Cr.Cir.Cell{1549, 0, i, 0} : Cr.Cir.Cell},
  +ev: {Hp.V.name(Mc.Img.known(Mc.Img.names.defs(ds)), i) == Some{nm} : Maybe<&2, List<&2, Word(8n)>>},
  +ei: {Mc.Img.id(Mc.Img.known(Mc.Img.names.defs(ds)), nm, 0) == i : U32},
  +ein: {Hp.ImgOK.in(I.Cx.of(ds, k, first), Mc.I.lab(i)) == True{} : Bool},
  +hnz: {U32.is_zero(Mc.I.lab(i)) == False{} : Bool}) ->
  {Hp.ImgOK.lab(1n+g, I.Cx.of(ds, k, first), m, i, nm) == True{} : Bool}:
  +x = I.Cx.of(ds, k, first)
  +c = Mc.I.lab(i)
  +e0 = st.fd0(m, c, 1549, 0, i, 0, ec)
  +e2 = st.fd2(m, c, 1549, 0, i, 0, ec)
  +etg = st.tg_of(m, c, 13, 0, 1536, 0, e0, {==})
  +hnb = st.fl_of(m, c, 13, 0, 1536, 0, 4096, e0, {==}, {==})
  +emk = st.mask_of(m, c, 13, etg, hnb)
  K.bool.and_i(U32.is_eq(Hp.Fd(2n, m, c), i), Hp.ImgOK.at(1n+g, x, m, c, Bk.Term.Lab{nm}),
    img.u32.eq_of(Hp.Fd(2n, m, c), i, e2),
    img.bool.and3_i(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(1n+g, x, m, c, 0n), Bk.Term.Lab{nm}),
      Hp.ImgOK.within(Hp.V.cells(1n+g, m, c), x),
      st.fl_of(m, c, 13, 0, 1536, 0, 1024, e0, {==}, {==}),
      st.vis.of(Hp.V.tm(1n+g, x, m, c, 0n), Bk.Term.Lab{nm}, st.fixed.lab.tm(g, ds, k, first, m, i, nm, ec, ev, ei, hnz)),
      st.within.m0(1n+g, m, c, x, emk, ein)))

def st.fixed.pair(+g: Nat, +ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells,
  +c: U32, +ia: U32, +ib: U32, +nma: List<&2, Word(8n)>, +nmb: List<&2, Word(8n)>,
  +ec: {Cr.Cir.Cells.get(m, c) == Cr.Cir.Cell{1866, 0, Mc.I.lab(ia), Mc.I.lab(ib)} : Cr.Cir.Cell},
  +eca: {Cr.Cir.Cells.get(m, Mc.I.lab(ia)) == Cr.Cir.Cell{1549, 0, ia, 0} : Cr.Cir.Cell},
  +ecb: {Cr.Cir.Cells.get(m, Mc.I.lab(ib)) == Cr.Cir.Cell{1549, 0, ib, 0} : Cr.Cir.Cell},
  +eva: {Hp.V.name(Mc.Img.known(Mc.Img.names.defs(ds)), ia) == Some{nma} : Maybe<&2, List<&2, Word(8n)>>},
  +evb: {Hp.V.name(Mc.Img.known(Mc.Img.names.defs(ds)), ib) == Some{nmb} : Maybe<&2, List<&2, Word(8n)>>},
  +eia: {Mc.Img.id(Mc.Img.known(Mc.Img.names.defs(ds)), nma, 0) == ia : U32},
  +eib: {Mc.Img.id(Mc.Img.known(Mc.Img.names.defs(ds)), nmb, 0) == ib : U32},
  +einc: {Hp.ImgOK.in(I.Cx.of(ds, k, first), c) == True{} : Bool},
  +eina: {Hp.ImgOK.in(I.Cx.of(ds, k, first), Mc.I.lab(ia)) == True{} : Bool},
  +einb: {Hp.ImgOK.in(I.Cx.of(ds, k, first), Mc.I.lab(ib)) == True{} : Bool},
  +hnzc: {U32.is_zero(c) == False{} : Bool},
  +hnza: {U32.is_zero(Mc.I.lab(ia)) == False{} : Bool},
  +hnzb: {U32.is_zero(Mc.I.lab(ib)) == False{} : Bool}) ->
  {Hp.ImgOK.at(2n+g, I.Cx.of(ds, k, first), m, c, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{nma}, Bk.Term.Lab{nmb}}) == True{} : Bool}:
  +x = I.Cx.of(ds, k, first)
  +ca = Mc.I.lab(ia)
  +cb = Mc.I.lab(ib)
  +t = {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{nma}, Bk.Term.Lab{nmb}} : Bk.Term}
  +e0 = st.fd0(m, c, 1866, 0, ca, cb, ec)
  +e2 = st.fd2(m, c, 1866, 0, ca, cb, ec)
  +e3 = st.fd3(m, c, 1866, 0, ca, cb, ec)
  +e0a = st.fd0(m, ca, 1549, 0, ia, 0, eca)
  +e0b = st.fd0(m, cb, 1549, 0, ib, 0, ecb)
  +etg = st.tg_of(m, c, 10, 1, 1792, 0, e0, {==})
  +eqn = st.qn_of(m, c, 10, 1, 1792, 0, e0, {==})
  +efv = st.fv_of(m, c, 10, 1, 1792, 0, e0, {==})
  +hnb = st.fl_of(m, c, 10, 1, 1792, 0, 4096, e0, {==}, {==})
  +hdt = st.fl_of(m, c, 10, 1, 1792, 0, 512, e0, {==}, {==})
  +hcv = st.ncon(m, c, 10, etg, {==})
  +emk = st.mask_of(m, c, 10, etg, hnb)
  +hsta = st.fl_of(m, ca, 13, 0, 1536, 0, 1024, e0a, {==}, {==})
  +hstb = st.fl_of(m, cb, 13, 0, 1536, 0, 1024, e0b, {==}, {==})
  +efva = st.fv_of(m, ca, 13, 0, 1536, 0, e0a, {==})
  +efvb = st.fv_of(m, cb, 13, 0, 1536, 0, e0b, {==})
  +emka = st.mask_of(m, ca, 13, st.tg_of(m, ca, 13, 0, 1536, 0, e0a, {==}), st.fl_of(m, ca, 13, 0, 1536, 0, 4096, e0a, {==}, {==}))
  +emkb = st.mask_of(m, cb, 13, st.tg_of(m, cb, 13, 0, 1536, 0, e0b, {==}), st.fl_of(m, cb, 13, 0, 1536, 0, 4096, e0b, {==}, {==}))
  +etma = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n+g, x, m, Hp.Fd(2n, m, c), 0n), Hp.V.tm(1n+g, x, m, ca, 0n), Some{Bk.Term.Lab{nma}},
    Equal.cong(U32, Maybe<&2, Bk.Term>, z => Hp.V.tm(1n+g, x, m, z, 0n), Hp.Fd(2n, m, c), ca, e2),
    st.fixed.lab.tm(g, ds, k, first, m, ia, nma, eca, eva, eia, hnza))
  +etmb = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n+g, x, m, Hp.Fd(3n, m, c), 0n), Hp.V.tm(1n+g, x, m, cb, 0n), Some{Bk.Term.Lab{nmb}},
    Equal.cong(U32, Maybe<&2, Bk.Term>, z => Hp.V.tm(1n+g, x, m, z, 0n), Hp.Fd(3n, m, c), cb, e3),
    st.fixed.lab.tm(g, ds, k, first, m, ib, nmb, ecb, evb, eib, hnzb))
  +eqv = Equal.cong(U32, Bk.Quan, z => Hp.V.quan(z), Hp.Qn(m, c), 1, eqn)
  +eb = Equal.trans(Maybe<&2, Bk.Term>,
    Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
      e => Hp.V.tm(1n+g, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+g, x, m, Hp.Fd(3n, m, c), e),
      tg => d1 => d2 => k0 => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(g, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1),
        Hp.V.tm(g, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k0)),
    Hp.V.mk2(a => b => Bk.Term.Tup{Hp.V.quan(Hp.Qn(m, c)), a, b}, Hp.V.tm(1n+g, x, m, Hp.Fd(2n, m, c), 0n), Hp.V.tm(1n+g, x, m, Hp.Fd(3n, m, c), 0n)),
    Some{t},
    Equal.cong(U32, Maybe<&2, Bk.Term>, tg => Hp.V.build(U32.to_nat(tg), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
      e => Hp.V.tm(1n+g, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+g, x, m, Hp.Fd(3n, m, c), e),
      tg0 => d1 => d2 => k0 => Hp.V.aux(m, Hp.Fd(3n, m, c), tg0, Hp.V.tm(g, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1),
        Hp.V.tm(g, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k0)),
      Hp.Tg(m, c), 10, etg),
    Equal.trans(Maybe<&2, Bk.Term>,
      Hp.V.mk2(a => b => Bk.Term.Tup{Hp.V.quan(Hp.Qn(m, c)), a, b}, Hp.V.tm(1n+g, x, m, Hp.Fd(2n, m, c), 0n), Hp.V.tm(1n+g, x, m, Hp.Fd(3n, m, c), 0n)),
      Hp.V.mk2(a => b => Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, Some{Bk.Term.Lab{nma}}, Some{Bk.Term.Lab{nmb}}),
      Some{t},
      Equal.trans(Maybe<&2, Bk.Term>,
        Hp.V.mk2(a => b => Bk.Term.Tup{Hp.V.quan(Hp.Qn(m, c)), a, b}, Hp.V.tm(1n+g, x, m, Hp.Fd(2n, m, c), 0n), Hp.V.tm(1n+g, x, m, Hp.Fd(3n, m, c), 0n)),
        Hp.V.mk2(a => b => Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, Hp.V.tm(1n+g, x, m, Hp.Fd(2n, m, c), 0n), Hp.V.tm(1n+g, x, m, Hp.Fd(3n, m, c), 0n)),
        Hp.V.mk2(a => b => Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, Some{Bk.Term.Lab{nma}}, Some{Bk.Term.Lab{nmb}}),
        Equal.cong(Bk.Quan, Maybe<&2, Bk.Term>, q => Hp.V.mk2(a => b => Bk.Term.Tup{q, a, b}, Hp.V.tm(1n+g, x, m, Hp.Fd(2n, m, c), 0n), Hp.V.tm(1n+g, x, m, Hp.Fd(3n, m, c), 0n)),
          Hp.V.quan(Hp.Qn(m, c)), Bk.Quan.Q1{}, eqv),
        Equal.trans(Maybe<&2, Bk.Term>,
          Hp.V.mk2(a => b => Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, Hp.V.tm(1n+g, x, m, Hp.Fd(2n, m, c), 0n), Hp.V.tm(1n+g, x, m, Hp.Fd(3n, m, c), 0n)),
          Hp.V.mk2(a => b => Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, Some{Bk.Term.Lab{nma}}, Hp.V.tm(1n+g, x, m, Hp.Fd(3n, m, c), 0n)),
          Hp.V.mk2(a => b => Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, Some{Bk.Term.Lab{nma}}, Some{Bk.Term.Lab{nmb}}),
          Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, r => Hp.V.mk2(a => b => Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, r, Hp.V.tm(1n+g, x, m, Hp.Fd(3n, m, c), 0n)),
            Hp.V.tm(1n+g, x, m, Hp.Fd(2n, m, c), 0n), Some{Bk.Term.Lab{nma}}, etma),
          Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, r => Hp.V.mk2(a => b => Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, Some{Bk.Term.Lab{nma}}, r),
            Hp.V.tm(1n+g, x, m, Hp.Fd(3n, m, c), 0n), Some{Bk.Term.Lab{nmb}}, etmb))),
      {==}))
  +hvl = K.bool.or_r(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(ds, t, False{}), {==})
  +hqk = img.u32.eq_of(Hp.Qn(m, c), 1, eqn)
  +hfv = st.fvok.nz(m, c, 10, 0, etg, {==}, efv, st.fvkids.m3(m, c, 10, ca, cb, 0, 0, 0, 0, etg, {==}, {==}, {==}, e2, e3, efva, efvb))
  +hst = st.stok.nz(m, c, 10, etg, {==}, st.ptrs.m3(m, c, ca, cb, emk, e2, e3, hsta, hstb))
  +etm = st.vtm.mk2(g, x, m, c, 0n, t, hnzc, eb, st.vchk.mk(x, m, c, 0n, t, hnb, hdt, hvl, hcv, hqk, {==}, hfv, hst))
  img.bool.and3_i(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(2n+g, x, m, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(2n+g, m, c), x),
    st.fl_of(m, c, 10, 1, 1792, 0, 1024, e0, {==}, {==}),
    st.vis.of(Hp.V.tm(2n+g, x, m, c, 0n), t, etm),
    st.within.m3(2n+g, m, c, ca, cb, x, emk, e2, e3, einc,
      n => st.within.m0(n, m, ca, x, emka, eina),
      n => st.within.m0(n, m, cb, x, emkb, einb)))

def st.fixed.wnil(+g: Nat, +ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells,
  +ec: {Cr.Cir.Cells.get(m, Mc.I.wnil()) == Cr.Cir.Cell{1875, 0, 0, 0} : Cr.Cir.Cell}) ->
  {Hp.ImgOK.at(1n+g, I.Cx.of(ds, k, first), m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})) == True{} : Bool}:
  +x = I.Cx.of(ds, k, first)
  +c = Mc.I.wnil()
  +t = Pg.Program.word(0n, WNil{})
  +e0 = st.fd0(m, c, 1875, 0, 0, 0, ec)
  +e2 = st.fd2(m, c, 1875, 0, 0, 0, ec)
  +e3 = st.fd3(m, c, 1875, 0, 0, 0, ec)
  +etg = st.tg_of(m, c, 19, 1, 1792, 0, e0, {==})
  +eqn = st.qn_of(m, c, 19, 1, 1792, 0, e0, {==})
  +efv = st.fv_of(m, c, 19, 1, 1792, 0, e0, {==})
  +hnb = st.fl_of(m, c, 19, 1, 1792, 0, 4096, e0, {==}, {==})
  +hdt = st.fl_of(m, c, 19, 1, 1792, 0, 512, e0, {==}, {==})
  +hvl = K.bool.or_r(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(ds, t, False{}), {==})
  +hcv = st.ncon(m, c, 19, etg, {==})
  +hqk = img.u32.eq_of(Hp.Qn(m, c), 1, eqn)
  +emk = st.mask_of(m, c, 19, etg, hnb)
  +hfv = st.fvok.nz(m, c, 19, 0, etg, {==}, efv, st.fvkids.m0(m, c, 19, etg, {==}))
  +hst = st.stok.nz(m, c, 19, etg, {==}, st.ptrs.m0(m, c, emk))
  +eb = Equal.trans(Maybe<&2, Bk.Term>,
    Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
      e => None{}, e => None{}, tg0 => d1 => d2 => k0 => None{}),
    Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)),
      Some{Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c)), Hp.Fd(3n, m, c))}, None{}),
    Some{t},
    Equal.cong(U32, Maybe<&2, Bk.Term>, tg => Hp.V.build(U32.to_nat(tg), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
      e => None{}, e => None{}, tg0 => d1 => d2 => k0 => None{}),
      Hp.Tg(m, c), 19, etg),
    Equal.trans(Maybe<&2, Bk.Term>,
      Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)),
        Some{Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c)), Hp.Fd(3n, m, c))}, None{}),
      Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(0, Hp.Fd(3n, m, c)),
        Some{Hp.V.word(U32.to_nat(0), Hp.Fd(3n, m, c))}, None{}),
      Some{t},
      Equal.cong(U32, Maybe<&2, Bk.Term>, z => Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(z, Hp.Fd(3n, m, c)),
        Some{Hp.V.word(U32.to_nat(z), Hp.Fd(3n, m, c))}, None{}), Hp.Fd(2n, m, c), 0, e2),
      Equal.cong(U32, Maybe<&2, Bk.Term>, z => Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(0, z),
        Some{Hp.V.word(U32.to_nat(0), z)}, None{}), Hp.Fd(3n, m, c), 0, e3)))
  +etm = Hp.view.more(1n, g, x, m, c, 0n, t,
    st.vtm.mk1(x, m, c, 0n, t, {==}, eb, st.vchk.mk(x, m, c, 0n, t, hnb, hdt, hvl, hcv, hqk, {==}, hfv, hst)))
  img.bool.and3_i(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(1n+g, x, m, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(1n+g, m, c), x),
    st.fl_of(m, c, 19, 1, 1792, 0, 1024, e0, {==}, {==}),
    st.vis.of(Hp.V.tm(1n+g, x, m, c, 0n), t, etm),
    st.within.m0(1n+g, m, c, x, emk, {==}))

def st.fixed.zero(+g: Nat, +ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells,
  +ec: {Cr.Cir.Cells.get(m, Mc.I.zero()) == Cr.Cir.Cell{1877, 0, 0, 0} : Cr.Cir.Cell}) ->
  {Hp.ImgOK.at(1n+g, I.Cx.of(ds, k, first), m, Mc.I.zero(), Hp.V.nat(0n)) == True{} : Bool}:
  +x = I.Cx.of(ds, k, first)
  +c = Mc.I.zero()
  +t = Hp.V.nat(0n)
  +e0 = st.fd0(m, c, 1877, 0, 0, 0, ec)
  +e2 = st.fd2(m, c, 1877, 0, 0, 0, ec)
  +etg = st.tg_of(m, c, 21, 1, 1792, 0, e0, {==})
  +eqn = st.qn_of(m, c, 21, 1, 1792, 0, e0, {==})
  +efv = st.fv_of(m, c, 21, 1, 1792, 0, e0, {==})
  +hnb = st.fl_of(m, c, 21, 1, 1792, 0, 4096, e0, {==}, {==})
  +hdt = st.fl_of(m, c, 21, 1, 1792, 0, 512, e0, {==}, {==})
  +hvl = K.bool.or_r(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(ds, t, False{}), {==})
  +hcv = st.ncon(m, c, 21, etg, {==})
  +hqk = img.u32.eq_of(Hp.Qn(m, c), 1, eqn)
  +emk = st.mask_of(m, c, 21, etg, hnb)
  +hfv = st.fvok.nz(m, c, 21, 0, etg, {==}, efv, st.fvkids.m0(m, c, 21, etg, {==}))
  +hst = st.stok.nz(m, c, 21, etg, {==}, st.ptrs.m0(m, c, emk))
  +eb = Equal.trans(Maybe<&2, Bk.Term>,
    Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
      e => None{}, e => None{}, tg0 => d1 => d2 => k0 => None{}),
    Some{Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c)))},
    Some{t},
    Equal.cong(U32, Maybe<&2, Bk.Term>, tg => Hp.V.build(U32.to_nat(tg), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
      e => None{}, e => None{}, tg0 => d1 => d2 => k0 => None{}),
      Hp.Tg(m, c), 21, etg),
    Equal.cong(U32, Maybe<&2, Bk.Term>, z => Some{Hp.V.nat(U32.to_nat(z))}, Hp.Fd(2n, m, c), 0, e2))
  +etm = Hp.view.more(1n, g, x, m, c, 0n, t,
    st.vtm.mk1(x, m, c, 0n, t, {==}, eb, st.vchk.mk(x, m, c, 0n, t, hnb, hdt, hvl, hcv, hqk, {==}, hfv, hst)))
  img.bool.and3_i(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(1n+g, x, m, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(1n+g, m, c), x),
    st.fl_of(m, c, 21, 1, 1792, 0, 1024, e0, {==}, {==}),
    st.vis.of(Hp.V.tm(1n+g, x, m, c, 0n), t, etm),
    st.within.m0(1n+g, m, c, x, emk, {==}))

def st.fixed.main(+g: Nat, +ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells, +rm: U32,
  +h307: N.Le(307n, U32.to_nat(k)),
  +erm: {rm == Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), Pg.Program.name.main()) : U32},
  +ec: {Cr.Cir.Cells.get(m, Mc.I.ref_main()) == Cr.Cir.Cell{1025, 0, rm, 0} : Cr.Cir.Cell}) ->
  {Hp.ImgOK.at(1n+g, I.Cx.of(ds, k, first), m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}) == True{} : Bool}:
  +x = I.Cx.of(ds, k, first)
  +c = Mc.I.ref_main()
  +rm0 = Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), Pg.Program.name.main())
  +t = {Bk.Term.Ref{Pg.Program.name.main()} : Bk.Term}
  +e0 = st.fd0(m, c, 1025, 0, rm, 0, ec)
  +e2 = st.fd2(m, c, 1025, 0, rm, 0, ec)
  +e3 = st.fd3(m, c, 1025, 0, rm, 0, ec)
  +etg = st.tg_of(m, c, 1, 0, 1024, 0, e0, {==})
  +efv = st.fv_of(m, c, 1, 0, 1024, 0, e0, {==})
  +hnb = st.fl_of(m, c, 1, 0, 1024, 0, 4096, e0, {==}, {==})
  +hdt = st.fl_of(m, c, 1, 0, 1024, 0, 512, e0, {==}, {==})
  +hvl = K.bool.or_l(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(ds, t, False{}),
    K.bool.not_f(Hp.Fl(m, c, 256), st.fl_of(m, c, 1, 0, 1024, 0, 256, e0, {==}, {==})))
  +hcv = st.ncon(m, c, 1, etg, {==})
  +emk = st.mask_of(m, c, 1, etg, hnb)
  +hprim = Equal.cong(U32, Bool, z => Hp.V.ref.prim(x, z, Pg.Program.name.main()), Hp.Fd(3n, m, c), 0, e3)
  +hlf = K.bool.and_i(U32.is_eq(Hp.Fd(2n, m, c), rm0), Hp.V.ref.prim(x, Hp.Fd(3n, m, c), Pg.Program.name.main()),
    img.u32.eq_of(Hp.Fd(2n, m, c), rm0, Equal.trans(U32, Hp.Fd(2n, m, c), rm, rm0, e2, erm)), hprim)
  +hfv = st.fvok.nz(m, c, 1, 0, etg, {==}, efv, st.fvkids.m0(m, c, 1, etg, {==}))
  +hst = st.stok.nz(m, c, 1, etg, {==}, st.ptrs.m0(m, c, emk))
  +hle = st.le.to(26, k, N.le_trans(26n, 307n, U32.to_nat(k), Unit{}, h307))
  +eb = Equal.trans(Maybe<&2, Bk.Term>,
    Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
      e => None{}, e => None{}, tg0 => d1 => d2 => k0 => None{}),
    Hp.V.ref(U32.is_le(26, k), Some{t}), Some{t},
    Equal.cong(U32, Maybe<&2, Bk.Term>, tg => Hp.V.build(U32.to_nat(tg), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
      e => None{}, e => None{}, tg0 => d1 => d2 => k0 => None{}),
      Hp.Tg(m, c), 1, etg),
    Equal.cong(Bool, Maybe<&2, Bk.Term>, b => Hp.V.ref(b, Some{t}), U32.is_le(26, k), True{}, hle))
  +etm = Hp.view.more(1n, g, x, m, c, 0n, t,
    st.vtm.mk1(x, m, c, 0n, t, {==}, eb, st.vchk.mk(x, m, c, 0n, t, hnb, hdt, hvl, hcv, {==}, hlf, hfv, hst)))
  img.bool.and3_i(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(1n+g, x, m, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(1n+g, m, c), x),
    st.fl_of(m, c, 1, 0, 1024, 0, 1024, e0, {==}, {==}),
    st.vis.of(Hp.V.tm(1n+g, x, m, c, 0n), t, etm),
    st.within.m0(1n+g, m, c, x, emk, {==}))

def st.fixed.go(+g2: Nat, +ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells,
  +h307: N.Le(307n, U32.to_nat(k)),
  +erm: {Mc.Img.trie.find(Mc.Img.refs(Mc.Img.defs(ds, Mc.I.book()), Mc.Img.Trie.none{}), Pg.Program.name.main()) ==
    Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), Pg.Program.name.main()) : U32},
  lay: st.Lay(Mc.Img.cells(ds), I.Cx.terms(ds), m, I.Cx.terms(ds), k, 1)) ->
  {Hp.ImgOK.fixed(2n+g2, I.Cx.of(ds, k, first), m) == True{} : Bool}:
  (+c1, (_, (_, r1))) = lay
  (+c2, (_, (_, r2))) = r1
  (+c3, (_, (_, r3))) = r2
  (+c4, (_, (_, r4))) = r3
  (+c5, (_, (_, r5))) = r4
  (+c6, (_, (_, r6))) = r5
  (+c7, (_, (_, r7))) = r6
  (+c8, (_, (_, r8))) = r7
  (+c9, (_, (_, r9))) = r8
  (+c10, (_, (_, r10))) = r9
  (+c11, (_, (_, r11))) = r10
  (+c12, (_, (_, r12))) = r11
  (+c13, (_, (_, r13))) = r12
  (+c14, (_, (_, r14))) = r13
  (+c15, (_, (_, r15))) = r14
  (+c16, (_, (_, r16))) = r15
  (+c17, (_, (_, r17))) = r16
  (+c18, (_, (_, r18))) = r17
  (+c19, (_, (_, r19))) = r18
  (+c20, (_, (_, r20))) = r19
  (+c21, (_, (_, r21))) = r20
  (+c22, (_, (_, r22))) = r21
  (+c23, (_, (_, r23))) = r22
  (+c24, (_, (_, r24))) = r23
  (+c25, (_, (_, r25))) = r24
  (+c26, _) = r25
  +x = I.Cx.of(ds, k, first)
  +g = {2n+g2 : Nat}
  +f1 = st.fixed.lab(1n+g2, ds, k, first, m, Mc.N.unit(), Pg.Program.name.unit(), c1, {==}, {==}, {==}, {==})
  +f2 = st.fixed.lab(1n+g2, ds, k, first, m, Mc.N.nil(), Pg.Program.name.nil(), c2, {==}, {==}, {==}, {==})
  +f3 = st.fixed.lab(1n+g2, ds, k, first, m, Mc.N.con(), Pg.Program.name.con(), c3, {==}, {==}, {==}, {==})
  +f4 = st.fixed.lab(1n+g2, ds, k, first, m, Mc.N.wnil(), Pg.Program.name.wnil(), c4, {==}, {==}, {==}, {==})
  +f5 = st.fixed.lab(1n+g2, ds, k, first, m, Mc.N.wcon(), Pg.Program.name.wcon(), c5, {==}, {==}, {==}, {==})
  +f6 = st.fixed.lab(1n+g2, ds, k, first, m, Mc.N.true(), Pg.Program.name.true(), c6, {==}, {==}, {==}, {==})
  +f7 = st.fixed.lab(1n+g2, ds, k, first, m, Mc.N.false(), Pg.Program.name.false(), c7, {==}, {==}, {==}, {==})
  +f8 = st.fixed.lab(1n+g2, ds, k, first, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{}), c8, {==}, {==}, {==}, {==})
  +f9 = st.fixed.lab(1n+g2, ds, k, first, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{}), c9, {==}, {==}, {==}, {==})
  +f10 = st.fixed.lab(1n+g2, ds, k, first, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{}), c10, {==}, {==}, {==}, {==})
  +f11 = st.fixed.lab(1n+g2, ds, k, first, m, Mc.N.main(), Pg.Program.name.main(), c11, {==}, {==}, {==}, {==})
  +f12 = st.fixed.lab(1n+g2, ds, k, first, m, Mc.N.u32(), Mc.Img.name.u32(), c12, {==}, {==}, {==}, {==})
  +f13 = st.fixed.lab(1n+g2, ds, k, first, m, Mc.N.zero(), Mc.Img.name.zero(), c13, {==}, {==}, {==}, {==})
  +f14 = st.fixed.lab(1n+g2, ds, k, first, m, Mc.N.succ(), Mc.Img.name.succ(), c14, {==}, {==}, {==}, {==})
  +f15 = st.fixed.lab(1n+g2, ds, k, first, m, Mc.N.lt(), Mc.Img.name.lt(), c15, {==}, {==}, {==}, {==})
  +f16 = st.fixed.lab(1n+g2, ds, k, first, m, Mc.N.eq(), Mc.Img.name.eq(), c16, {==}, {==}, {==}, {==})
  +f17 = st.fixed.lab(1n+g2, ds, k, first, m, Mc.N.gt(), Mc.Img.name.gt(), c17, {==}, {==}, {==}, {==})
  +f18 = st.fixed.pair(g2, ds, k, first, m, Mc.I.nil(), Mc.N.nil(), Mc.N.unit(), Pg.Program.name.nil(), Pg.Program.name.unit(),
    c18, c2, c1, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
  +f19 = st.fixed.pair(g2, ds, k, first, m, Mc.I.true(), Mc.N.true(), Mc.N.unit(), Pg.Program.name.true(), Pg.Program.name.unit(),
    c19, c6, c1, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
  +f20 = st.fixed.pair(g2, ds, k, first, m, Mc.I.false(), Mc.N.false(), Mc.N.unit(), Pg.Program.name.false(), Pg.Program.name.unit(),
    c20, c7, c1, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
  +f21 = st.fixed.wnil(1n+g2, ds, k, first, m, c21)
  +f22 = st.fixed.zero(1n+g2, ds, k, first, m, c22)
  +f23 = st.fixed.pair(g2, ds, k, first, m, Mc.I.lt(), Mc.N.lt(), Mc.N.unit(), Mc.Img.name.lt(), Pg.Program.name.unit(),
    c23, c15, c1, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
  +f24 = st.fixed.pair(g2, ds, k, first, m, Mc.I.eq(), Mc.N.eq(), Mc.N.unit(), Mc.Img.name.eq(), Pg.Program.name.unit(),
    c24, c16, c1, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
  +f25 = st.fixed.pair(g2, ds, k, first, m, Mc.I.gt(), Mc.N.gt(), Mc.N.unit(), Mc.Img.name.gt(), Pg.Program.name.unit(),
    c25, c17, c1, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
  +f26 = st.fixed.main(1n+g2, ds, k, first, m, Mc.Img.trie.find(Mc.Img.refs(Mc.Img.defs(ds, Mc.I.book()), Mc.Img.Trie.none{}), Pg.Program.name.main()), h307, erm, c26)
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
  +p11 = p10 && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main())
  +p12 = p11 && Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32())
  +p13 = p12 && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero())
  +p14 = p13 && Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ())
  +p15 = p14 && Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt())
  +p16 = p15 && Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq())
  +p17 = p16 && Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt())
  +p18 = p17 && Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([]))
  +p19 = p18 && Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{}))
  +p20 = p19 && Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{}))
  +p21 = p20 && Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{}))
  +p22 = p21 && Hp.ImgOK.at(g, x, m, Mc.I.zero(), Hp.V.nat(0n))
  +p23 = p22 && Hp.ImgOK.at(g, x, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []))
  +p24 = p23 && Hp.ImgOK.at(g, x, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []))
  +p25 = p24 && Hp.ImgOK.at(g, x, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []))
  +q2 = K.bool.and_i(p1, Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()), f1, f2)
  +q3 = K.bool.and_i(p2, Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()), q2, f3)
  +q4 = K.bool.and_i(p3, Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()), q3, f4)
  +q5 = K.bool.and_i(p4, Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()), q4, f5)
  +q6 = K.bool.and_i(p5, Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()), q5, f6)
  +q7 = K.bool.and_i(p6, Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()), q6, f7)
  +q8 = K.bool.and_i(p7, Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), q7, f8)
  +q9 = K.bool.and_i(p8, Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), q8, f9)
  +q10 = K.bool.and_i(p9, Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), q9, f10)
  +q11 = K.bool.and_i(p10, Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()), q10, f11)
  +q12 = K.bool.and_i(p11, Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()), q11, f12)
  +q13 = K.bool.and_i(p12, Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()), q12, f13)
  +q14 = K.bool.and_i(p13, Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()), q13, f14)
  +q15 = K.bool.and_i(p14, Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt()), q14, f15)
  +q16 = K.bool.and_i(p15, Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq()), q15, f16)
  +q17 = K.bool.and_i(p16, Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt()), q16, f17)
  +q18 = K.bool.and_i(p17, Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])), q17, f18)
  +q19 = K.bool.and_i(p18, Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})), q18, f19)
  +q20 = K.bool.and_i(p19, Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})), q19, f20)
  +q21 = K.bool.and_i(p20, Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), q20, f21)
  +q22 = K.bool.and_i(p21, Hp.ImgOK.at(g, x, m, Mc.I.zero(), Hp.V.nat(0n)), q21, f22)
  +q23 = K.bool.and_i(p22, Hp.ImgOK.at(g, x, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), q22, f23)
  +q24 = K.bool.and_i(p23, Hp.ImgOK.at(g, x, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), q23, f24)
  +q25 = K.bool.and_i(p24, Hp.ImgOK.at(g, x, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), q24, f25)
  K.bool.and_i(p25, Hp.ImgOK.at(g, x, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), q25, f26)

def st.fixed(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells,
  +h307: N.Le(307n, U32.to_nat(k)),
  +erm: {Mc.Img.trie.find(Mc.Img.refs(Mc.Img.defs(ds, Mc.I.book()), Mc.Img.Trie.none{}), Pg.Program.name.main()) ==
    Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), Pg.Program.name.main()) : U32},
  lay: st.Lay(Mc.Img.cells(ds), I.Cx.terms(ds), m, I.Cx.terms(ds), k, 1)) ->
  {Hp.ImgOK.fixed(U32.to_nat(k), I.Cx.of(ds, k, first), m) == True{} : Bool}:
  +e2 = img.nat.add_sub(U32.to_nat(k), 2n, N.le_trans(2n, 307n, U32.to_nat(k), Unit{}, h307))
  %e2 : {Hp.ImgOK.fixed(_, I.Cx.of(ds, k, first), m) == True{} : Bool}
  st.fixed.go(Nat.sub(U32.to_nat(k), 2n), ds, k, first, m, h307, erm, lay)

# Stage 4: tries (refs, ids, prims), name lookup (nm.find), name membership and length bound

def st.tr.name.eq.refl(k: List<&2, Word(8n)>) -> {Sd.Name.is_eq(k, k) == True{} : Bool}:
  match k:
    case Nil{}:
      {==}
    case Con{+x, +xs}:
      K.bool.and_i(Sd.Byte.is_eq(x, x), Sd.Name.is_eq(xs, xs), CP.canon.word.cmp.refl(8n, x), st.tr.name.eq.refl(xs))

def st.tr.name.is_eq.true(n: List<&2, Word(8n)>, k: List<&2, Word(8n)>, e: {n == k : List<&2, Word(8n)>}) ->
  {Sd.Name.is_eq(n, k) == True{} : Bool}:
  Equal.trans(Bool, Sd.Name.is_eq(n, k), Sd.Name.is_eq(k, k), True{},
    Equal.cong(List<&2, Word(8n)>, Bool, z => Sd.Name.is_eq(z, k), n, k, e),
    st.tr.name.eq.refl(k))

def st.tr.name.ne.of(n: List<&2, Word(8n)>, k: List<&2, Word(8n)>, +hb: {Sd.Name.is_eq(n, k) == False{} : Bool},
  e: {n == k : List<&2, Word(8n)>}) -> Empty:
  N.false_ne_true(Equal.trans(Bool, False{}, Sd.Name.is_eq(n, k), True{},
    Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, hb), st.tr.name.is_eq.true(n, k, e)))

def st.tr.name.split(+n: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, b: Bool, +hb: {Sd.Name.is_eq(n, k) == b : Bool}, -G: Type,
  same: {n == k : List<&2, Word(8n)>} -> {Sd.Name.is_eq(n, k) == True{} : Bool} -> G,
  diff: ({n == k : List<&2, Word(8n)>} -> Empty) -> {Sd.Name.is_eq(n, k) == False{} : Bool} -> G) -> G:
  match b:
    case True{}:
      same(CP.canon.name.is_eq.ok(n, k, hb), hb)
    case False{}:
      diff(z => st.tr.name.ne.of(n, k, hb, z), hb)

def st.tr.bucket.get.go.f(es: List<&2, Mc.Img.Entry>, +k: List<&2, Word(8n)>, +v1: U32, +v2: U32) ->
  {Mc.Img.bucket.get.go(es, k, False{}, v1) == Mc.Img.bucket.get.go(es, k, False{}, v2) : Maybe<&2, U32>}:
  match es:
    case Nil{}:
      {==}
    case Con{Mc.Img.Entry{_, _}, _}:
      {==}

def st.tr.bucket.get.go.t(es: List<&2, Mc.Img.Entry>, +k: List<&2, Word(8n)>, +v: U32) ->
  {Mc.Img.bucket.get.go(es, k, True{}, v) == Some{v} : Maybe<&2, U32>}:
  match es:
    case Nil{}:
      {==}
    case Con{Mc.Img.Entry{_, _}, _}:
      {==}

def st.tr.bucket.get.same(es: List<&2, Mc.Img.Entry>, +k: List<&2, Word(8n)>, +v: U32) ->
  {Mc.Img.bucket.get(Con{Mc.Img.Entry{k, v}, es}, k) == Some{v} : Maybe<&2, U32>}:
  %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, st.tr.name.eq.refl(k)) :
    {Mc.Img.bucket.get.go(es, k, _, v) == Some{v} : Maybe<&2, U32>}
  st.tr.bucket.get.go.t(es, k, v)

def st.tr.bucket.get.other(es: List<&2, Mc.Img.Entry>, +k1: List<&2, Word(8n)>, +k2: List<&2, Word(8n)>, +v: U32,
  +hb: {Sd.Name.is_eq(k1, k2) == False{} : Bool}) ->
  {Mc.Img.bucket.get(Con{Mc.Img.Entry{k1, v}, es}, k2) == Mc.Img.bucket.get(es, k2) : Maybe<&2, U32>}:
  %Equal.sym(Bool, Sd.Name.is_eq(k1, k2), False{}, hb) :
    {Mc.Img.bucket.get.go(es, k2, _, v) == Mc.Img.bucket.get(es, k2) : Maybe<&2, U32>}
  st.tr.bucket.get.go.f(es, k2, v, 0)

def st.tr.at.set4.same(b0: Bool, b1: Bool, +p: Nat, +h: U32,
  +c0: Mc.Img.Trie, +c1: Mc.Img.Trie, +c2: Mc.Img.Trie, +c3: Mc.Img.Trie, +c: Mc.Img.Trie,
  +eb0: {U32.is_ne(U32.and(h, 1), 0) == b0 : Bool}, +eb1: {U32.is_ne(U32.and(h, 2), 0) == b1 : Bool}) ->
  {Mc.Img.trie.at(1n+p, h, Mc.Img.trie.set4(b0, b1, c0, c1, c2, c3, c)) == Mc.Img.trie.at(p, U32.shrn(h, 2n), c) : List<&2, Mc.Img.Entry>}:
  match b0 b1:
    case False{} False{}:
      %Equal.sym(Bool, U32.is_ne(U32.and(h, 1), 0), False{}, eb0) :
        {Mc.Img.trie.at(p, U32.shrn(h, 2n), Mc.Img.trie.pick2(U32.is_ne(U32.and(h, 2), 0), Mc.Img.trie.pick2(_, c, c1), Mc.Img.trie.pick2(_, c2, c3))) == Mc.Img.trie.at(p, U32.shrn(h, 2n), c) : List<&2, Mc.Img.Entry>}
      %Equal.sym(Bool, U32.is_ne(U32.and(h, 2), 0), False{}, eb1) :
        {Mc.Img.trie.at(p, U32.shrn(h, 2n), Mc.Img.trie.pick2(_, c, c2)) == Mc.Img.trie.at(p, U32.shrn(h, 2n), c) : List<&2, Mc.Img.Entry>}
      {==}
    case True{} False{}:
      %Equal.sym(Bool, U32.is_ne(U32.and(h, 1), 0), True{}, eb0) :
        {Mc.Img.trie.at(p, U32.shrn(h, 2n), Mc.Img.trie.pick2(U32.is_ne(U32.and(h, 2), 0), Mc.Img.trie.pick2(_, c0, c), Mc.Img.trie.pick2(_, c2, c3))) == Mc.Img.trie.at(p, U32.shrn(h, 2n), c) : List<&2, Mc.Img.Entry>}
      %Equal.sym(Bool, U32.is_ne(U32.and(h, 2), 0), False{}, eb1) :
        {Mc.Img.trie.at(p, U32.shrn(h, 2n), Mc.Img.trie.pick2(_, c, c3)) == Mc.Img.trie.at(p, U32.shrn(h, 2n), c) : List<&2, Mc.Img.Entry>}
      {==}
    case False{} True{}:
      %Equal.sym(Bool, U32.is_ne(U32.and(h, 1), 0), False{}, eb0) :
        {Mc.Img.trie.at(p, U32.shrn(h, 2n), Mc.Img.trie.pick2(U32.is_ne(U32.and(h, 2), 0), Mc.Img.trie.pick2(_, c0, c1), Mc.Img.trie.pick2(_, c, c3))) == Mc.Img.trie.at(p, U32.shrn(h, 2n), c) : List<&2, Mc.Img.Entry>}
      %Equal.sym(Bool, U32.is_ne(U32.and(h, 2), 0), True{}, eb1) :
        {Mc.Img.trie.at(p, U32.shrn(h, 2n), Mc.Img.trie.pick2(_, c0, c)) == Mc.Img.trie.at(p, U32.shrn(h, 2n), c) : List<&2, Mc.Img.Entry>}
      {==}
    case True{} True{}:
      %Equal.sym(Bool, U32.is_ne(U32.and(h, 1), 0), True{}, eb0) :
        {Mc.Img.trie.at(p, U32.shrn(h, 2n), Mc.Img.trie.pick2(U32.is_ne(U32.and(h, 2), 0), Mc.Img.trie.pick2(_, c0, c1), Mc.Img.trie.pick2(_, c2, c))) == Mc.Img.trie.at(p, U32.shrn(h, 2n), c) : List<&2, Mc.Img.Entry>}
      %Equal.sym(Bool, U32.is_ne(U32.and(h, 2), 0), True{}, eb1) :
        {Mc.Img.trie.at(p, U32.shrn(h, 2n), Mc.Img.trie.pick2(_, c1, c)) == Mc.Img.trie.at(p, U32.shrn(h, 2n), c) : List<&2, Mc.Img.Entry>}
      {==}

def st.tr.at.put_at.same(d: Nat, +h: U32, t: Mc.Img.Trie, +k: List<&2, Word(8n)>, +v: U32) ->
  {Mc.Img.bucket.get(Mc.Img.trie.at(d, h, Mc.Img.trie.put_at(d, h, t, k, v)), k) == Some{v} : Maybe<&2, U32>}:
  match d t:
    case 0n Mc.Img.Trie.none{}:
      st.tr.bucket.get.same(Nil{}, k, v)
    case 0n Mc.Img.Trie.leaf{+es}:
      st.tr.bucket.get.same(es, k, v)
    case 0n Mc.Img.Trie.node{_, _, _, _}:
      st.tr.bucket.get.same(Nil{}, k, v)
    case 1n+(+p) Mc.Img.Trie.none{}:
      +b0 = U32.is_ne(U32.and(h, 1), 0)
      +b1 = U32.is_ne(U32.and(h, 2), 0)
      +c = Mc.Img.trie.put_at(p, U32.shrn(h, 2n), Mc.Img.Trie.none{}, k, v)
      Equal.trans(Maybe<&2, U32>,
        Mc.Img.bucket.get(Mc.Img.trie.at(1n+p, h, Mc.Img.trie.set4(b0, b1, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, c)), k),
        Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h, 2n), c), k),
        Some{v},
        Equal.cong(List<&2, Mc.Img.Entry>, Maybe<&2, U32>, es => Mc.Img.bucket.get(es, k),
          Mc.Img.trie.at(1n+p, h, Mc.Img.trie.set4(b0, b1, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, c)),
          Mc.Img.trie.at(p, U32.shrn(h, 2n), c),
          st.tr.at.set4.same(b0, b1, p, h, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, c, {==}, {==})),
        st.tr.at.put_at.same(p, U32.shrn(h, 2n), Mc.Img.Trie.none{}, k, v))
    case 1n+_ Mc.Img.Trie.leaf{+es}:
      st.tr.bucket.get.same(es, k, v)
    case 1n+(+p) Mc.Img.Trie.node{+c0, +c1, +c2, +c3}:
      +b0 = U32.is_ne(U32.and(h, 1), 0)
      +b1 = U32.is_ne(U32.and(h, 2), 0)
      +sub = Mc.Img.trie.pick(b0, b1, c0, c1, c2, c3)
      +c = Mc.Img.trie.put_at(p, U32.shrn(h, 2n), sub, k, v)
      Equal.trans(Maybe<&2, U32>,
        Mc.Img.bucket.get(Mc.Img.trie.at(1n+p, h, Mc.Img.trie.set4(b0, b1, c0, c1, c2, c3, c)), k),
        Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h, 2n), c), k),
        Some{v},
        Equal.cong(List<&2, Mc.Img.Entry>, Maybe<&2, U32>, es => Mc.Img.bucket.get(es, k),
          Mc.Img.trie.at(1n+p, h, Mc.Img.trie.set4(b0, b1, c0, c1, c2, c3, c)),
          Mc.Img.trie.at(p, U32.shrn(h, 2n), c),
          st.tr.at.set4.same(b0, b1, p, h, c0, c1, c2, c3, c, {==}, {==})),
        st.tr.at.put_at.same(p, U32.shrn(h, 2n), sub, k, v))

def st.tr.pick2.set4.other(b10: Bool, b11: Bool, b20: Bool, b21: Bool, +p: Nat, +h2: U32,
  +c0: Mc.Img.Trie, +c1: Mc.Img.Trie, +c2: Mc.Img.Trie, +c3: Mc.Img.Trie, +c: Mc.Img.Trie,
  +eb20: {U32.is_ne(U32.and(h2, 1), 0) == b20 : Bool}, +eb21: {U32.is_ne(U32.and(h2, 2), 0) == b21 : Bool},
  +k2: List<&2, Word(8n)>,
  hsame: {b10 == b20 : Bool} -> {b11 == b21 : Bool} ->
    {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c), k2) ==
     Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick(b20, b21, c0, c1, c2, c3)), k2) : Maybe<&2, U32>}) ->
  {Mc.Img.bucket.get(Mc.Img.trie.at(1n+p, h2, Mc.Img.trie.set4(b10, b11, c0, c1, c2, c3, c)), k2) ==
   Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick(b20, b21, c0, c1, c2, c3)), k2) : Maybe<&2, U32>}:
  match b10 b11 b20 b21:
    case False{} False{} False{} False{}:
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 1), 0), False{}, eb20) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(U32.is_ne(U32.and(h2, 2), 0), Mc.Img.trie.pick2(_, c, c1), Mc.Img.trie.pick2(_, c2, c3))), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c0), k2) : Maybe<&2, U32>}
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 2), 0), False{}, eb21) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(_, c, c2)), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c0), k2) : Maybe<&2, U32>}
      hsame({==}, {==})
    case False{} False{} True{} False{}:
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 1), 0), True{}, eb20) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(U32.is_ne(U32.and(h2, 2), 0), Mc.Img.trie.pick2(_, c, c1), Mc.Img.trie.pick2(_, c2, c3))), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c1), k2) : Maybe<&2, U32>}
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 2), 0), False{}, eb21) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(_, c1, c3)), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c1), k2) : Maybe<&2, U32>}
      {==}
    case False{} False{} False{} True{}:
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 1), 0), False{}, eb20) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(U32.is_ne(U32.and(h2, 2), 0), Mc.Img.trie.pick2(_, c, c1), Mc.Img.trie.pick2(_, c2, c3))), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c2), k2) : Maybe<&2, U32>}
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 2), 0), True{}, eb21) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(_, c, c2)), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c2), k2) : Maybe<&2, U32>}
      {==}
    case False{} False{} True{} True{}:
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 1), 0), True{}, eb20) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(U32.is_ne(U32.and(h2, 2), 0), Mc.Img.trie.pick2(_, c, c1), Mc.Img.trie.pick2(_, c2, c3))), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c3), k2) : Maybe<&2, U32>}
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 2), 0), True{}, eb21) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(_, c1, c3)), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c3), k2) : Maybe<&2, U32>}
      {==}
    case True{} False{} False{} False{}:
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 1), 0), False{}, eb20) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(U32.is_ne(U32.and(h2, 2), 0), Mc.Img.trie.pick2(_, c0, c), Mc.Img.trie.pick2(_, c2, c3))), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c0), k2) : Maybe<&2, U32>}
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 2), 0), False{}, eb21) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(_, c0, c2)), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c0), k2) : Maybe<&2, U32>}
      {==}
    case True{} False{} True{} False{}:
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 1), 0), True{}, eb20) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(U32.is_ne(U32.and(h2, 2), 0), Mc.Img.trie.pick2(_, c0, c), Mc.Img.trie.pick2(_, c2, c3))), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c1), k2) : Maybe<&2, U32>}
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 2), 0), False{}, eb21) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(_, c, c3)), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c1), k2) : Maybe<&2, U32>}
      hsame({==}, {==})
    case True{} False{} False{} True{}:
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 1), 0), False{}, eb20) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(U32.is_ne(U32.and(h2, 2), 0), Mc.Img.trie.pick2(_, c0, c), Mc.Img.trie.pick2(_, c2, c3))), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c2), k2) : Maybe<&2, U32>}
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 2), 0), True{}, eb21) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(_, c0, c2)), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c2), k2) : Maybe<&2, U32>}
      {==}
    case True{} False{} True{} True{}:
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 1), 0), True{}, eb20) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(U32.is_ne(U32.and(h2, 2), 0), Mc.Img.trie.pick2(_, c0, c), Mc.Img.trie.pick2(_, c2, c3))), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c3), k2) : Maybe<&2, U32>}
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 2), 0), True{}, eb21) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(_, c, c3)), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c3), k2) : Maybe<&2, U32>}
      {==}
    case False{} True{} False{} False{}:
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 1), 0), False{}, eb20) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(U32.is_ne(U32.and(h2, 2), 0), Mc.Img.trie.pick2(_, c0, c1), Mc.Img.trie.pick2(_, c, c3))), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c0), k2) : Maybe<&2, U32>}
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 2), 0), False{}, eb21) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(_, c0, c)), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c0), k2) : Maybe<&2, U32>}
      {==}
    case False{} True{} True{} False{}:
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 1), 0), True{}, eb20) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(U32.is_ne(U32.and(h2, 2), 0), Mc.Img.trie.pick2(_, c0, c1), Mc.Img.trie.pick2(_, c, c3))), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c1), k2) : Maybe<&2, U32>}
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 2), 0), False{}, eb21) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(_, c1, c3)), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c1), k2) : Maybe<&2, U32>}
      {==}
    case False{} True{} False{} True{}:
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 1), 0), False{}, eb20) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(U32.is_ne(U32.and(h2, 2), 0), Mc.Img.trie.pick2(_, c0, c1), Mc.Img.trie.pick2(_, c, c3))), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c2), k2) : Maybe<&2, U32>}
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 2), 0), True{}, eb21) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(_, c0, c)), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c2), k2) : Maybe<&2, U32>}
      hsame({==}, {==})
    case False{} True{} True{} True{}:
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 1), 0), True{}, eb20) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(U32.is_ne(U32.and(h2, 2), 0), Mc.Img.trie.pick2(_, c0, c1), Mc.Img.trie.pick2(_, c, c3))), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c3), k2) : Maybe<&2, U32>}
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 2), 0), True{}, eb21) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(_, c1, c3)), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c3), k2) : Maybe<&2, U32>}
      {==}
    case True{} True{} False{} False{}:
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 1), 0), False{}, eb20) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(U32.is_ne(U32.and(h2, 2), 0), Mc.Img.trie.pick2(_, c0, c1), Mc.Img.trie.pick2(_, c2, c))), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c0), k2) : Maybe<&2, U32>}
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 2), 0), False{}, eb21) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(_, c0, c2)), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c0), k2) : Maybe<&2, U32>}
      {==}
    case True{} True{} True{} False{}:
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 1), 0), True{}, eb20) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(U32.is_ne(U32.and(h2, 2), 0), Mc.Img.trie.pick2(_, c0, c1), Mc.Img.trie.pick2(_, c2, c))), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c1), k2) : Maybe<&2, U32>}
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 2), 0), False{}, eb21) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(_, c1, c)), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c1), k2) : Maybe<&2, U32>}
      {==}
    case True{} True{} False{} True{}:
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 1), 0), False{}, eb20) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(U32.is_ne(U32.and(h2, 2), 0), Mc.Img.trie.pick2(_, c0, c1), Mc.Img.trie.pick2(_, c2, c))), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c2), k2) : Maybe<&2, U32>}
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 2), 0), True{}, eb21) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(_, c0, c2)), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c2), k2) : Maybe<&2, U32>}
      {==}
    case True{} True{} True{} True{}:
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 1), 0), True{}, eb20) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(U32.is_ne(U32.and(h2, 2), 0), Mc.Img.trie.pick2(_, c0, c1), Mc.Img.trie.pick2(_, c2, c))), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c3), k2) : Maybe<&2, U32>}
      %Equal.sym(Bool, U32.is_ne(U32.and(h2, 2), 0), True{}, eb21) :
        {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick2(_, c1, c)), k2) ==
         Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c3), k2) : Maybe<&2, U32>}
      hsame({==}, {==})

def st.tr.pick.none(b0: Bool, b1: Bool) ->
  {Mc.Img.trie.pick(b0, b1, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}) == Mc.Img.Trie.none{} : Mc.Img.Trie}:
  match b0 b1:
    case False{} False{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} True{}:
      {==}

def st.tr.at.none(p: Nat, +h: U32) -> {Mc.Img.trie.at(p, h, Mc.Img.Trie.none{}) == Nil{} : List<&2, Mc.Img.Entry>}:
  match p:
    case 0n:
      {==}
    case 1n+_:
      {==}

def st.tr.at.put_at.other(d: Nat, +h1: U32, +h2: U32, t: Mc.Img.Trie, +k1: List<&2, Word(8n)>, +k2: List<&2, Word(8n)>, +v: U32,
  +hb: {Sd.Name.is_eq(k1, k2) == False{} : Bool}) ->
  {Mc.Img.bucket.get(Mc.Img.trie.at(d, h2, Mc.Img.trie.put_at(d, h1, t, k1, v)), k2) ==
   Mc.Img.bucket.get(Mc.Img.trie.at(d, h2, t), k2) : Maybe<&2, U32>}:
  match d t:
    case 0n Mc.Img.Trie.none{}:
      st.tr.bucket.get.other(Nil{}, k1, k2, v, hb)
    case 0n Mc.Img.Trie.leaf{+es}:
      st.tr.bucket.get.other(es, k1, k2, v, hb)
    case 0n Mc.Img.Trie.node{_, _, _, _}:
      st.tr.bucket.get.other(Nil{}, k1, k2, v, hb)
    case 1n+(+p) Mc.Img.Trie.none{}:
      +b10 = U32.is_ne(U32.and(h1, 1), 0)
      +b11 = U32.is_ne(U32.and(h1, 2), 0)
      +b20 = U32.is_ne(U32.and(h2, 1), 0)
      +b21 = U32.is_ne(U32.and(h2, 2), 0)
      +c = Mc.Img.trie.put_at(p, U32.shrn(h1, 2n), Mc.Img.Trie.none{}, k1, v)
      +ep = st.tr.pick.none(b20, b21)
      Equal.trans(Maybe<&2, U32>,
        Mc.Img.bucket.get(Mc.Img.trie.at(1n+p, h2, Mc.Img.trie.set4(b10, b11, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, c)), k2),
        Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick(b20, b21, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{})), k2),
        None{},
        st.tr.pick2.set4.other(b10, b11, b20, b21, p, h2, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, c, {==}, {==}, k2,
          _ => _ =>
            Equal.trans(Maybe<&2, U32>,
              Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), c), k2),
              Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.Trie.none{}), k2),
              Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick(b20, b21, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{})), k2),
              st.tr.at.put_at.other(p, U32.shrn(h1, 2n), U32.shrn(h2, 2n), Mc.Img.Trie.none{}, k1, k2, v, hb),
              Equal.cong(Mc.Img.Trie, Maybe<&2, U32>, z => Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), z), k2),
                Mc.Img.Trie.none{}, Mc.Img.trie.pick(b20, b21, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}),
                Equal.sym(Mc.Img.Trie, Mc.Img.trie.pick(b20, b21, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}), Mc.Img.Trie.none{}, ep)))),
        Equal.trans(Maybe<&2, U32>,
          Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick(b20, b21, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{})), k2),
          Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.Trie.none{}), k2),
          None{},
          Equal.cong(Mc.Img.Trie, Maybe<&2, U32>, z => Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), z), k2),
            Mc.Img.trie.pick(b20, b21, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}), Mc.Img.Trie.none{}, ep),
          Equal.cong(List<&2, Mc.Img.Entry>, Maybe<&2, U32>, es => Mc.Img.bucket.get(es, k2),
            Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.Trie.none{}), Nil{}, st.tr.at.none(p, U32.shrn(h2, 2n)))))
    case 1n+_ Mc.Img.Trie.leaf{+es}:
      st.tr.bucket.get.other(es, k1, k2, v, hb)
    case 1n+(+p) Mc.Img.Trie.node{+c0, +c1, +c2, +c3}:
      +b10 = U32.is_ne(U32.and(h1, 1), 0)
      +b11 = U32.is_ne(U32.and(h1, 2), 0)
      +b20 = U32.is_ne(U32.and(h2, 1), 0)
      +b21 = U32.is_ne(U32.and(h2, 2), 0)
      +sub1 = Mc.Img.trie.pick(b10, b11, c0, c1, c2, c3)
      +c = Mc.Img.trie.put_at(p, U32.shrn(h1, 2n), sub1, k1, v)
      st.tr.pick2.set4.other(b10, b11, b20, b21, p, h2, c0, c1, c2, c3, c, {==}, {==}, k2,
        e0 => e1 =>
          %Equal.sym(Bool, b10, b20, e0) : {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.put_at(p, U32.shrn(h1, 2n), Mc.Img.trie.pick(_, b11, c0, c1, c2, c3), k1, v)), k2) ==
                 Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick(b20, b21, c0, c1, c2, c3)), k2) : Maybe<&2, U32>}
          %Equal.sym(Bool, b11, b21, e1) : {Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.put_at(p, U32.shrn(h1, 2n), Mc.Img.trie.pick(b20, _, c0, c1, c2, c3), k1, v)), k2) ==
                 Mc.Img.bucket.get(Mc.Img.trie.at(p, U32.shrn(h2, 2n), Mc.Img.trie.pick(b20, b21, c0, c1, c2, c3)), k2) : Maybe<&2, U32>}
          st.tr.at.put_at.other(p, U32.shrn(h1, 2n), U32.shrn(h2, 2n), Mc.Img.trie.pick(b20, b21, c0, c1, c2, c3), k1, k2, v, hb))

def st.tr.get.put_at.same(+k: List<&2, Word(8n)>, +t: Mc.Img.Trie, +v: U32) ->
  {Mc.Img.trie.get(k, Mc.Img.trie.put_at(5n, Mc.Img.hash(k, 5381), t, k, v)) == Some{v} : Maybe<&2, U32>}:
  st.tr.at.put_at.same(5n, Mc.Img.hash(k, 5381), t, k, v)

def st.tr.get.put_at.other(+k1: List<&2, Word(8n)>, +k2: List<&2, Word(8n)>, +t: Mc.Img.Trie, +v: U32,
  +hb: {Sd.Name.is_eq(k1, k2) == False{} : Bool}) ->
  {Mc.Img.trie.get(k2, Mc.Img.trie.put_at(5n, Mc.Img.hash(k1, 5381), t, k1, v)) == Mc.Img.trie.get(k2, t) : Maybe<&2, U32>}:
  st.tr.at.put_at.other(5n, Mc.Img.hash(k1, 5381), Mc.Img.hash(k2, 5381), t, k1, k2, v, hb)


def st.tr.maybe.of(r: Maybe<&2, U32>, d: U32) -> U32:
  match r:
    case None{}:
      d
    case Some{v}:
      v

def st.tr.find.of.maybe(r: Maybe<&2, U32>) -> {Mc.Img.trie.find.of(r) == st.tr.maybe.of(r, 0) : U32}:
  match r:
    case None{}:
      {==}
    case Some{v}:
      {==}

def st.tr.maybe.split(r: Maybe<&2, U32>, -G: Type,
  none: {r == None{} : Maybe<&2, U32>} -> G,
  some: @v: U32 -> {r == Some{v} : Maybe<&2, U32>} -> G) -> G:
  match r:
    case None{}:
      none({==})
    case Some{v}:
      some(v, {==})

def st.tr.add.read.same.none(+n: List<&2, Word(8n)>, +at: U32, +t: Mc.Img.Trie, +k: List<&2, Word(8n)>, +d: U32,
  +eq: {n == k : List<&2, Word(8n)>}, hb: {Sd.Name.is_eq(n, k) == True{} : Bool},
  +hr: {Mc.Img.trie.get(n, t) == None{} : Maybe<&2, U32>}) ->
  {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, Mc.Img.hash(n, 5381), n, at)), d) ==
   st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(Sd.Name.is_eq(n, k), at, u => d)) : U32}:
  %Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, hb) :
    {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, Mc.Img.hash(n, 5381), n, at)), d) == st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(_, at, u => d)) : U32}
  %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(n, t), None{}, hr) :
    {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(_, t, Mc.Img.hash(n, 5381), n, at)), d) == st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(True{}, at, u => d)) : U32}
  %Equal.sym(List<&2, Word(8n)>, n, k, eq) :
    {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(None{}, t, Mc.Img.hash(_, 5381), _, at)), d) == st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(True{}, at, u => d)) : U32}
  +h2 = Equal.trans(Maybe<&2, U32>, Mc.Img.trie.get(k, t), Mc.Img.trie.get(n, t), None{},
    Equal.cong(List<&2, Word(8n)>, Maybe<&2, U32>, z => Mc.Img.trie.get(z, t), k, n, Equal.sym(List<&2, Word(8n)>, n, k, eq)),
    hr)
  Equal.trans(U32,
    st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.put_at(5n, Mc.Img.hash(k, 5381), t, k, at)), d),
    at,
    st.tr.maybe.of(Mc.Img.trie.get(k, t), at),
    Equal.cong(Maybe<&2, U32>, U32, z => st.tr.maybe.of(z, d), Mc.Img.trie.get(k, Mc.Img.trie.put_at(5n, Mc.Img.hash(k, 5381), t, k, at)), Some{at}, st.tr.get.put_at.same(k, t, at)),
    Equal.sym(U32, st.tr.maybe.of(Mc.Img.trie.get(k, t), at), at,
      Equal.cong(Maybe<&2, U32>, U32, z => st.tr.maybe.of(z, at), Mc.Img.trie.get(k, t), None{}, h2)))

def st.tr.add.read.same.some(+n: List<&2, Word(8n)>, +at: U32, +t: Mc.Img.Trie, +k: List<&2, Word(8n)>, +d: U32,
  eq: {n == k : List<&2, Word(8n)>}, hb: {Sd.Name.is_eq(n, k) == True{} : Bool}, +v: U32,
  +hs: {Mc.Img.trie.get(n, t) == Some{v} : Maybe<&2, U32>}) ->
  {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, Mc.Img.hash(n, 5381), n, at)), d) ==
   st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(Sd.Name.is_eq(n, k), at, u => d)) : U32}:
  %Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, hb) :
    {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, Mc.Img.hash(n, 5381), n, at)), d) == st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(_, at, u => d)) : U32}
  %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(n, t), Some{v}, hs) :
    {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(_, t, Mc.Img.hash(n, 5381), n, at)), d) == st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(True{}, at, u => d)) : U32}
  +h2 = Equal.trans(Maybe<&2, U32>, Mc.Img.trie.get(k, t), Mc.Img.trie.get(n, t), Some{v},
    Equal.cong(List<&2, Word(8n)>, Maybe<&2, U32>, z => Mc.Img.trie.get(z, t), k, n, Equal.sym(List<&2, Word(8n)>, n, k, eq)),
    hs)
  Equal.trans(U32,
    st.tr.maybe.of(Mc.Img.trie.get(k, t), d),
    v,
    st.tr.maybe.of(Mc.Img.trie.get(k, t), at),
    Equal.cong(Maybe<&2, U32>, U32, z => st.tr.maybe.of(z, d), Mc.Img.trie.get(k, t), Some{v}, h2),
    Equal.sym(U32, st.tr.maybe.of(Mc.Img.trie.get(k, t), at), v,
      Equal.cong(Maybe<&2, U32>, U32, z => st.tr.maybe.of(z, at), Mc.Img.trie.get(k, t), Some{v}, h2)))

def st.tr.add.read.diff.none(+n: List<&2, Word(8n)>, +at: U32, +t: Mc.Img.Trie, +k: List<&2, Word(8n)>, +d: U32,
  +hb: {Sd.Name.is_eq(n, k) == False{} : Bool},
  hr: {Mc.Img.trie.get(n, t) == None{} : Maybe<&2, U32>}) ->
  {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, Mc.Img.hash(n, 5381), n, at)), d) ==
   st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(Sd.Name.is_eq(n, k), at, u => d)) : U32}:
  %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, hb) :
    {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, Mc.Img.hash(n, 5381), n, at)), d) == st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(_, at, u => d)) : U32}
  %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(n, t), None{}, hr) :
    {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(_, t, Mc.Img.hash(n, 5381), n, at)), d) == st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(False{}, at, u => d)) : U32}
  Equal.cong(Maybe<&2, U32>, U32, z => st.tr.maybe.of(z, d),
    Mc.Img.trie.get(k, Mc.Img.trie.put_at(5n, Mc.Img.hash(n, 5381), t, n, at)), Mc.Img.trie.get(k, t),
    st.tr.get.put_at.other(n, k, t, at, hb))

def st.tr.add.read.diff.some(+n: List<&2, Word(8n)>, +at: U32, +t: Mc.Img.Trie, +k: List<&2, Word(8n)>, +d: U32,
  hb: {Sd.Name.is_eq(n, k) == False{} : Bool}, v: U32,
  hs: {Mc.Img.trie.get(n, t) == Some{v} : Maybe<&2, U32>}) ->
  {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, Mc.Img.hash(n, 5381), n, at)), d) ==
   st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(Sd.Name.is_eq(n, k), at, u => d)) : U32}:
  %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, hb) :
    {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, Mc.Img.hash(n, 5381), n, at)), d) == st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(_, at, u => d)) : U32}
  %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(n, t), Some{v}, hs) :
    {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(_, t, Mc.Img.hash(n, 5381), n, at)), d) == st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(False{}, at, u => d)) : U32}
  {==}

def st.tr.refs.find(es: List<&2, Mc.Img.Def>, +t: Mc.Img.Trie, +k: List<&2, Word(8n)>) ->
  {Mc.Img.trie.find(Mc.Img.refs(es, t), k) == st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref(es, k)) : U32}:
  match es:
    case Nil{}:
      st.tr.find.of.maybe(Mc.Img.trie.get(k, t))
    case Con{Mc.Img.Def{+n, +at, +u}, +rest}:
      Equal.trans(U32,
        Mc.Img.trie.find(Mc.Img.refs(Con{Mc.Img.Def{n, at, u}, rest}, t), k),
        st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add(t, n, at)), Mc.Img.ref(rest, k)),
        st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(Sd.Name.is_eq(n, k), at, u => Mc.Img.ref(rest, k))),
        st.tr.refs.find(rest, Mc.Img.trie.add(t, n, at), k),
        st.tr.name.split(n, k, Sd.Name.is_eq(n, k), {==},
          {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, Mc.Img.hash(n, 5381), n, at)), Mc.Img.ref(rest, k)) ==
           st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(Sd.Name.is_eq(n, k), at, u => Mc.Img.ref(rest, k))) : U32},
          +eq => +hb =>
            st.tr.maybe.split(Mc.Img.trie.get(n, t),
              {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, Mc.Img.hash(n, 5381), n, at)), Mc.Img.ref(rest, k)) ==
               st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(Sd.Name.is_eq(n, k), at, u => Mc.Img.ref(rest, k))) : U32},
              hr => st.tr.add.read.same.none(n, at, t, k, Mc.Img.ref(rest, k), eq, hb, hr),
              v => hs => st.tr.add.read.same.some(n, at, t, k, Mc.Img.ref(rest, k), eq, hb, v, hs)),
          _ => +hb =>
            st.tr.maybe.split(Mc.Img.trie.get(n, t),
              {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, Mc.Img.hash(n, 5381), n, at)), Mc.Img.ref(rest, k)) ==
               st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(Sd.Name.is_eq(n, k), at, u => Mc.Img.ref(rest, k))) : U32},
              hr => st.tr.add.read.diff.none(n, at, t, k, Mc.Img.ref(rest, k), hb, hr),
              v => hs => st.tr.add.read.diff.some(n, at, t, k, Mc.Img.ref(rest, k), hb, v, hs))))

def st.tr.find.refs(+es: List<&2, Mc.Img.Def>, +k: List<&2, Word(8n)>) ->
  {Mc.Img.trie.find(Mc.Img.refs(es, Mc.Img.Trie.none{}), k) == Mc.Img.ref(es, k) : U32}:
  st.tr.refs.find(es, Mc.Img.Trie.none{}, k)

# Every value in Mc.Img.prims(ds, refs) fits in the low 8 bits (U32.and(v, 255) == v)

def st.tr.all_byte(+t: Mc.Img.Trie, +k: List<&2, Word(8n)>) -> Data:
  {U32.and(Mc.Img.trie.find(t, k), 255) == Mc.Img.trie.find(t, k) : U32}

# st.tr.all_byte as its equation, at an abstract trie (on Img.prims a
# conversion would hash the prim names)
def st.tr.all_byte.unf(+t: Mc.Img.Trie, +k: List<&2, Word(8n)>, h: st.tr.all_byte(t, k)) ->
  {U32.and(Mc.Img.trie.find(t, k), 255) == Mc.Img.trie.find(t, k) : U32}:
  h

def st.tr.all_byte.add(+t: Mc.Img.Trie, +n: List<&2, Word(8n)>, +v: U32, +k: List<&2, Word(8n)>,
  +ht: st.tr.all_byte(t, k), +hv: {U32.and(v, 255) == v : U32}) -> st.tr.all_byte(Mc.Img.trie.add(t, n, v), k):
  st.tr.name.split(n, k, Sd.Name.is_eq(n, k), {==},
    {U32.and(Mc.Img.trie.find(Mc.Img.trie.add(t, n, v), k), 255) == Mc.Img.trie.find(Mc.Img.trie.add(t, n, v), k) : U32},
    +eq => _ =>
      st.tr.maybe.split(Mc.Img.trie.get(n, t),
        {U32.and(Mc.Img.trie.find(Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, Mc.Img.hash(n, 5381), n, v), k), 255) ==
         Mc.Img.trie.find(Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, Mc.Img.hash(n, 5381), n, v), k) : U32},
        hr =>
          %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(n, t), None{}, hr) :
            {U32.and(Mc.Img.trie.find(Mc.Img.trie.add.if(_, t, Mc.Img.hash(n, 5381), n, v), k), 255) ==
             Mc.Img.trie.find(Mc.Img.trie.add.if(_, t, Mc.Img.hash(n, 5381), n, v), k) : U32}
          %Equal.sym(List<&2, Word(8n)>, n, k, eq) :
            {U32.and(Mc.Img.trie.find(Mc.Img.trie.put_at(5n, Mc.Img.hash(_, 5381), t, _, v), k), 255) ==
             Mc.Img.trie.find(Mc.Img.trie.put_at(5n, Mc.Img.hash(_, 5381), t, _, v), k) : U32}
          +eg = st.tr.get.put_at.same(k, t, v)
          %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(k, Mc.Img.trie.put_at(5n, Mc.Img.hash(k, 5381), t, k, v)), Some{v}, eg) :
            {U32.and(Mc.Img.trie.find.of(_), 255) == Mc.Img.trie.find.of(_) : U32}
          hv,
        v0 => hs =>
          %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(n, t), Some{v0}, hs) :
            {U32.and(Mc.Img.trie.find(Mc.Img.trie.add.if(_, t, Mc.Img.hash(n, 5381), n, v), k), 255) ==
             Mc.Img.trie.find(Mc.Img.trie.add.if(_, t, Mc.Img.hash(n, 5381), n, v), k) : U32}
          ht),
    _ => +hb =>
      st.tr.maybe.split(Mc.Img.trie.get(n, t),
        {U32.and(Mc.Img.trie.find(Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, Mc.Img.hash(n, 5381), n, v), k), 255) ==
         Mc.Img.trie.find(Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, Mc.Img.hash(n, 5381), n, v), k) : U32},
        hr =>
          %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(n, t), None{}, hr) :
            {U32.and(Mc.Img.trie.find(Mc.Img.trie.add.if(_, t, Mc.Img.hash(n, 5381), n, v), k), 255) ==
             Mc.Img.trie.find(Mc.Img.trie.add.if(_, t, Mc.Img.hash(n, 5381), n, v), k) : U32}
          +eg = st.tr.get.put_at.other(n, k, t, v, hb)
          %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(k, Mc.Img.trie.put_at(5n, Mc.Img.hash(n, 5381), t, n, v)), Mc.Img.trie.get(k, t), eg) :
            {U32.and(Mc.Img.trie.find.of(_), 255) == Mc.Img.trie.find.of(_) : U32}
          ht,
        v0 => hs =>
          %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(n, t), Some{v0}, hs) :
            {U32.and(Mc.Img.trie.find(Mc.Img.trie.add.if(_, t, Mc.Img.hash(n, 5381), n, v), k), 255) ==
             Mc.Img.trie.find(Mc.Img.trie.add.if(_, t, Mc.Img.hash(n, 5381), n, v), k) : U32}
          ht))

def st.tr.all_byte.add_if(ok: Bool, +t: Mc.Img.Trie, +n: List<&2, Word(8n)>, +v: U32, +q: List<&2, Word(8n)>,
  +ht: st.tr.all_byte(t, q), +hv: {U32.and(v, 255) == v : U32}) -> st.tr.all_byte(Mc.Img.prim.add_if(ok, t, n, v), q):
  match ok:
    case True{}:
      st.tr.all_byte.add(t, n, v, q, ht, hv)
    case False{}:
      ht

def st.tr.all_byte.on_from(m: Maybe<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +refs: Mc.Img.Trie, +t: Mc.Img.Trie,
  +k: List<&2, Word(8n)>, +s_wlow: List<&2, Word(8n)>, -more: Unit -> Mc.Img.Trie, +q: List<&2, Word(8n)>,
  +ht: st.tr.all_byte(t, q), +hm: st.tr.all_byte(more(Unit{}), q)) ->
  st.tr.all_byte(Mc.Img.prims.shared.on_from(m, ds, refs, t, k, s_wlow, more), q):
  match m:
    case Some{+rp}:
      +kwlow = List.append(&2, Word(8n), List.reverse(&2, Word(8n), rp), s_wlow)
      +ok = Mc.Img.bool_if(Mc.Img.has_body(ds, refs, kwlow, _ => Mc.Pt.word_low(kwlow)),
        _ => Mc.Img.has_body(ds, refs, k, _ => Mc.Pt.byte_from_u32(kwlow)))
      st.tr.all_byte.add_if(ok, t, k, Mc.P.byte_from_u32(), q, ht, {==})
    case None{}:
      hm

def st.tr.all_byte.on_to(m: Maybe<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +refs: Mc.Img.Trie, +t: Mc.Img.Trie,
  +k: List<&2, Word(8n)>, +ok_wzero: Bool, +k_wzero: List<&2, Word(8n)>, +s_wpad: List<&2, Word(8n)>, -more: Unit -> Mc.Img.Trie, +q: List<&2, Word(8n)>,
  +ht: st.tr.all_byte(t, q), +hm: st.tr.all_byte(more(Unit{}), q)) ->
  st.tr.all_byte(Mc.Img.prims.shared.on_to(m, ds, refs, t, k, ok_wzero, k_wzero, s_wpad, more), q):
  match m:
    case Some{+rp}:
      +kwpad = List.append(&2, Word(8n), List.reverse(&2, Word(8n), rp), s_wpad)
      +ok = Mc.Img.bool_if(ok_wzero, _ => Mc.Img.bool_if(Mc.Img.has_body(ds, refs, kwpad, _ => Mc.Pt.word_pad(kwpad, k_wzero)),
        _ => Mc.Img.has_body(ds, refs, k, _ => Mc.Pt.byte_to_u32(kwpad))))
      st.tr.all_byte.add_if(ok, t, k, Mc.P.byte_to_u32(), q, ht, {==})
    case None{}:
      hm

def st.tr.all_byte.on_beq(m: Maybe<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +refs: Mc.Img.Trie, +t: Mc.Img.Trie,
  +k: List<&2, Word(8n)>, +ok_beq_deps: Bool, +k_ceq: List<&2, Word(8n)>, +k_wcmp: List<&2, Word(8n)>, -more: Unit -> Mc.Img.Trie, +q: List<&2, Word(8n)>,
  +ht: st.tr.all_byte(t, q), +hm: st.tr.all_byte(more(Unit{}), q)) ->
  st.tr.all_byte(Mc.Img.prims.shared.on_beq(m, ds, refs, t, k, ok_beq_deps, k_ceq, k_wcmp, more), q):
  match m:
    case Some{_}:
      +ok = Mc.Img.bool_if(ok_beq_deps, _ => Mc.Img.has_body(ds, refs, k, _ => Mc.Pt.byte_is_eq(k_ceq, k_wcmp)))
      st.tr.all_byte.add_if(ok, t, k, Mc.P.byte_is_eq(), q, ht, {==})
    case None{}:
      hm

def st.tr.all_byte.on_neq(m: Maybe<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +refs: Mc.Img.Trie, +t: Mc.Img.Trie,
  +k: List<&2, Word(8n)>, +ok_neq_deps: Bool, +k_band: List<&2, Word(8n)>, +k_ceq: List<&2, Word(8n)>,
  +k_wcmp: List<&2, Word(8n)>, +s_beq: List<&2, Word(8n)>, +q: List<&2, Word(8n)>, +ht: st.tr.all_byte(t, q)) ->
  st.tr.all_byte(Mc.Img.prims.shared.on_neq(m, ds, refs, t, k, ok_neq_deps, k_band, k_ceq, k_wcmp, s_beq), q):
  match m:
    case Some{+rp}:
      +kbeq = List.append(&2, Word(8n), List.reverse(&2, Word(8n), rp), s_beq)
      +ok = Mc.Img.bool_if(ok_neq_deps, _ => Mc.Img.bool_if(Mc.Img.has_body(ds, refs, kbeq, _ => Mc.Pt.byte_is_eq(k_ceq, k_wcmp)),
        _ => Mc.Img.has_body(ds, refs, k, _ => Mc.Pt.name_is_eq(k_band, kbeq, k))))
      st.tr.all_byte.add_if(ok, t, k, Mc.P.name_is_eq(), q, ht, {==})
    case None{}:
      ht

def st.tr.all_byte.shared(
  cur: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +refs: Mc.Img.Trie, +t: Mc.Img.Trie,
  +ok_wzero: Bool, +ok_beq_deps: Bool, +ok_neq_deps: Bool,
  +k_wzero: List<&2, Word(8n)>, +k_band: List<&2, Word(8n)>, +k_ceq: List<&2, Word(8n)>, +k_wcmp: List<&2, Word(8n)>,
  +s_wlow: List<&2, Word(8n)>, +s_wpad: List<&2, Word(8n)>, +s_beq: List<&2, Word(8n)>,
  +r_from: List<&2, Word(8n)>, +r_to: List<&2, Word(8n)>, +r_beq: List<&2, Word(8n)>, +r_neq: List<&2, Word(8n)>,
  +q: List<&2, Word(8n)>, +ht: st.tr.all_byte(t, q)
) -> st.tr.all_byte(Mc.Img.prims.shared(cur, ds, refs, t, ok_wzero, ok_beq_deps, ok_neq_deps,
  k_wzero, k_band, k_ceq, k_wcmp, s_wlow, s_wpad, s_beq, r_from, r_to, r_beq, r_neq), q):
  match cur:
    case Nil{}:
      ht
    case Con{Bk.Def{+k, _, _, _}, +rest}:
      +rk = List.reverse(&2, Word(8n), k)
      +hneq = st.tr.all_byte.on_neq(Mc.Img.strip_prefix(rk, r_neq), ds, refs, t, k, ok_neq_deps, k_band, k_ceq, k_wcmp, s_beq, q, ht)
      +hbeq = st.tr.all_byte.on_beq(Mc.Img.strip_prefix(rk, r_beq), ds, refs, t, k, ok_beq_deps, k_ceq, k_wcmp,
        _ => Mc.Img.prims.shared.on_neq(Mc.Img.strip_prefix(rk, r_neq), ds, refs, t, k, ok_neq_deps, k_band, k_ceq, k_wcmp, s_beq), q, ht, hneq)
      +hto = st.tr.all_byte.on_to(Mc.Img.strip_prefix(rk, r_to), ds, refs, t, k, ok_wzero, k_wzero, s_wpad,
        _ => Mc.Img.prims.shared.on_beq(Mc.Img.strip_prefix(rk, r_beq), ds, refs, t, k, ok_beq_deps, k_ceq, k_wcmp,
        _ => Mc.Img.prims.shared.on_neq(Mc.Img.strip_prefix(rk, r_neq), ds, refs, t, k, ok_neq_deps, k_band, k_ceq, k_wcmp, s_beq)), q, ht, hbeq)
      +ht1 = st.tr.all_byte.on_from(Mc.Img.strip_prefix(rk, r_from), ds, refs, t, k, s_wlow,
        _ => Mc.Img.prims.shared.on_to(Mc.Img.strip_prefix(rk, r_to), ds, refs, t, k, ok_wzero, k_wzero, s_wpad,
        _ => Mc.Img.prims.shared.on_beq(Mc.Img.strip_prefix(rk, r_beq), ds, refs, t, k, ok_beq_deps, k_ceq, k_wcmp,
        _ => Mc.Img.prims.shared.on_neq(Mc.Img.strip_prefix(rk, r_neq), ds, refs, t, k, ok_neq_deps, k_band, k_ceq, k_wcmp, s_beq))), q, ht, hto)
      +t1 = Mc.Img.prims.shared.on_from(Mc.Img.strip_prefix(rk, r_from), ds, refs, t, k, s_wlow, _ =>
        Mc.Img.prims.shared.on_to(Mc.Img.strip_prefix(rk, r_to), ds, refs, t, k, ok_wzero, k_wzero, s_wpad, _ =>
        Mc.Img.prims.shared.on_beq(Mc.Img.strip_prefix(rk, r_beq), ds, refs, t, k, ok_beq_deps, k_ceq, k_wcmp, _ =>
        Mc.Img.prims.shared.on_neq(Mc.Img.strip_prefix(rk, r_neq), ds, refs, t, k, ok_neq_deps, k_band, k_ceq, k_wcmp, s_beq))))
      st.tr.all_byte.shared(rest, ds, refs, t1, ok_wzero, ok_beq_deps, ok_neq_deps,
        k_wzero, k_band, k_ceq, k_wcmp, s_wlow, s_wpad, s_beq, r_from, r_to, r_beq, r_neq, q, ht1)

def st.prims.byte(+ds: List<&2, Bk.Def>, +refs: Mc.Img.Trie, +q: List<&2, Word(8n)>) -> st.tr.all_byte(Mc.Img.prims(ds, refs), q):
  +u = Mc.Img.pre.u32()
  +n = Mc.Img.pre.nat()
  +bl = Mc.Img.pre.bool()
  +wd = Mc.Img.pre.word()
  +cp = Mc.Img.pre.cmp()
  +k_bnot = Mc.Img.pref(bl, [110, 111, 116])
  +k_band = Mc.Img.pref(bl, [97, 110, 100])
  +k_bor = Mc.Img.pref(bl, [111, 114])
  +k_bxor = Mc.Img.pref(bl, [120, 111, 114])
  +k_bcmp = Mc.Img.pref(bl, [99, 109, 112])
  +k_bfa = Mc.Img.pref(bl, [102, 117, 108, 108, 95, 95, 97, 100, 100])
  +k_bpick = Mc.Img.pref(bl, [112, 105, 99, 107])
  +ok_bnot = Mc.Img.has_body(ds, refs, k_bnot, _ => Mc.Pt.m_bool(Mc.Pt.c0(Pg.Program.name.true()), Mc.Pt.c0(Pg.Program.name.false())))
  +ok_band = Mc.Img.has_body(ds, refs, k_band, _ => Mc.Pt.m_bool(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.false())), Mc.Pt.lam(Mc.Pt.v(0n))))
  +ok_bor = Mc.Img.has_body(ds, refs, k_bor, _ => Mc.Pt.m_bool(Mc.Pt.lam(Mc.Pt.v(0n)), Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.true()))))
  +ok_bxor = Mc.Img.bool_if(ok_bnot, _ => Mc.Img.has_body(ds, refs, k_bxor, _ => Mc.Pt.m_bool(Mc.Pt.lam(Mc.Pt.v(0n)), Mc.Pt.lam(Mc.Pt.app(Mc.Pt.r(k_bnot), Mc.Pt.v(0n))))))
  +ok_bcmp = Mc.Img.has_body(ds, refs, k_bcmp, _ => Mc.Pt.m_bool(
    Mc.Pt.m_bool(Mc.Pt.c0(Mc.Img.name.eq()), Mc.Pt.c0(Mc.Img.name.lt())),
    Mc.Pt.m_bool(Mc.Pt.c0(Mc.Img.name.gt()), Mc.Pt.c0(Mc.Img.name.eq()))))
  +ok_bfa = Mc.Img.bool_if(ok_bxor && ok_band && ok_bor, _ => Mc.Img.has_body(ds, refs, k_bfa, _ =>
    +ktup = Mc.Img.str([84, 117, 112, 108, 101])
    Mc.Pt.m_bool(
      Mc.Pt.lam2(Mc.Pt.lam2(Mc.Pt.c2(ktup, Mc.Pt.app_2(Mc.Pt.r(k_bxor), Mc.Pt.v(1n), Mc.Pt.v(0n)), Mc.Pt.app_2(Mc.Pt.r(k_band), Mc.Pt.v(1n), Mc.Pt.v(0n))))),
      Mc.Pt.lam2(Mc.Pt.lam2(Mc.Pt.c2(ktup, Mc.Pt.app(Mc.Pt.r(k_bnot), Mc.Pt.app_2(Mc.Pt.r(k_bxor), Mc.Pt.v(1n), Mc.Pt.v(0n))), Mc.Pt.app_2(Mc.Pt.r(k_bor), Mc.Pt.v(1n), Mc.Pt.v(0n))))))))
  +ok_bpick = Mc.Img.has_body(ds, refs, k_bpick, _ => Mc.Pt.lam0(Mc.Pt.m_bool(Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.v(0n))), Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.v(1n))))))
  +k_ceq = Mc.Img.pref(cp, [101, 113])
  +k_clt = Mc.Img.pref(cp, [108, 116])
  +k_cle = Mc.Img.pref(cp, [108, 101])
  +k_cgt = Mc.Img.pref(cp, [103, 116])
  +k_cge = Mc.Img.pref(cp, [103, 101])
  +ok_ceq = Mc.Img.has_body(ds, refs, k_ceq, _ => Mc.Pt.cmp_is(Mc.Img.name.eq(), Pg.Program.name.true(), Pg.Program.name.false()))
  +ok_clt = Mc.Img.has_body(ds, refs, k_clt, _ => Mc.Pt.cmp_is(Mc.Img.name.lt(), Pg.Program.name.true(), Pg.Program.name.false()))
  +ok_cle = Mc.Img.has_body(ds, refs, k_cle, _ => Mc.Pt.cmp_is(Mc.Img.name.gt(), Pg.Program.name.false(), Pg.Program.name.true()))
  +ok_cgt = Mc.Img.has_body(ds, refs, k_cgt, _ => Mc.Pt.cmp_is(Mc.Img.name.gt(), Pg.Program.name.true(), Pg.Program.name.false()))
  +ok_cge = Mc.Img.has_body(ds, refs, k_cge, _ => Mc.Pt.cmp_is(Mc.Img.name.lt(), Pg.Program.name.false(), Pg.Program.name.true()))
  +k_ndbl = Mc.Img.pref(n, [100, 111, 117, 98, 108, 101])
  +k_nadd = Mc.Img.pref(n, [97, 100, 100])
  +k_nsub = Mc.Img.pref(n, [115, 117, 98])
  +k_ncmp = Mc.Img.pref(n, [99, 109, 112])
  +k_neq = Mc.Img.pref(n, [105, 115, 95, 95, 101, 113])
  +k_nlt = Mc.Img.pref(n, [105, 115, 95, 95, 108, 116])
  +k_nge = Mc.Img.pref(n, [105, 115, 95, 95, 103, 101])
  +k_nmax = Mc.Img.pref(n, [109, 97, 120])
  +ok_ndbl = Mc.Img.has_body(ds, refs, k_ndbl, _ =>
    Mc.Pt.m_nat(Mc.Pt.c0(Mc.Img.name.zero()), Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app(Mc.Pt.r(k_ndbl), Mc.Pt.v(0n))))))
  +ok_nadd = Mc.Img.has_body(ds, refs, k_nadd, _ =>
    Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.v(0n)), Mc.Pt.lam(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app_2(Mc.Pt.r(k_nadd), Mc.Pt.v(1n), Mc.Pt.v(0n))))))
  +ok_nsub = Mc.Img.has_body(ds, refs, k_nsub, _ =>
    Mc.Pt.m_nat2(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero())), Mc.Pt.m_nat(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.v(0n)), Mc.Pt.app_2(Mc.Pt.r(k_nsub), Mc.Pt.v(1n), Mc.Pt.v(0n)))))
  +ok_ncmp = Mc.Img.has_body(ds, refs, k_ncmp, _ => Mc.Pt.m_nat(
    Mc.Pt.m_nat(Mc.Pt.c0(Mc.Img.name.eq()), Mc.Pt.c0(Mc.Img.name.lt())),
    Mc.Pt.m_nat(Mc.Pt.c0(Mc.Img.name.gt()), Mc.Pt.app_2(Mc.Pt.r(k_ncmp), Mc.Pt.v(1n), Mc.Pt.v(0n)))))
  +ok_neq = Mc.Img.bool_if(ok_ncmp && ok_ceq, _ => Mc.Img.has_body(ds, refs, k_neq, _ => Mc.Pt.rel(k_ncmp, k_ceq)))
  +ok_nlt = Mc.Img.bool_if(ok_ncmp && ok_clt, _ => Mc.Img.has_body(ds, refs, k_nlt, _ => Mc.Pt.rel(k_ncmp, k_clt)))
  +ok_nge = Mc.Img.bool_if(ok_ncmp && ok_cge, _ => Mc.Img.has_body(ds, refs, k_nge, _ => Mc.Pt.rel(k_ncmp, k_cge)))
  +ok_nmax = Mc.Img.has_body(ds, refs, k_nmax, _ =>
    Mc.Pt.m_nat2(Mc.Pt.lam2(Mc.Pt.v(0n)), Mc.Pt.m_nat2(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.v(0n)), Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app2(Mc.Pt.app2(Mc.Pt.r(k_nmax), Mc.Pt.v(1n)), Mc.Pt.v(0n))))))
  +k_wzero = Mc.Img.pref(wd, [122, 101, 114, 111])
  +k_wnot = Mc.Img.pref(wd, [110, 111, 116])
  +k_wand = Mc.Img.pref(wd, [97, 110, 100])
  +k_wor = Mc.Img.pref(wd, [111, 114])
  +k_wshlp = Mc.Img.pref(wd, [115, 104, 108, 46, 112, 117, 116])
  +k_wshl = Mc.Img.pref(wd, [115, 104, 108])
  +k_wshrp = Mc.Img.pref(wd, [115, 104, 114, 46, 112, 97, 100])
  +k_wshr = Mc.Img.pref(wd, [115, 104, 114])
  +k_wcmpf = Mc.Img.pref(wd, [99, 109, 112, 46, 102, 105, 110])
  +k_wcmp = Mc.Img.pref(wd, [99, 109, 112])
  +k_winc = Mc.Img.pref(wd, [105, 110, 99])
  +k_wadcg = Mc.Img.pref(wd, [97, 100, 99, 46, 103, 114, 111, 117, 112])
  +k_wadd = Mc.Img.pref(wd, [97, 100, 100])
  +k_wsub = Mc.Img.pref(wd, [115, 117, 98])
  +k_wtnat = Mc.Img.pref(wd, [116, 111, 95, 95, 110, 97, 116])
  +k_word = Mc.Img.str([87, 111, 114, 100])
  +k_wadc = Mc.Img.pref(wd, [97, 100, 99])
  +k_wadcc = Mc.Img.pref(wd, [97, 100, 99, 46, 99, 111, 110])
  +ok_wzero = Mc.Img.has_body(ds, refs, k_wzero, _ =>
    Mc.Pt.m_nat(Mc.Pt.c0(Pg.Program.name.wnil()), Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.false()), Mc.Pt.app(Mc.Pt.r(k_wzero), Mc.Pt.v(0n)))))
  +ok_wnot = Mc.Img.bool_if(ok_bnot, _ => Mc.Img.has_body(ds, refs, k_wnot, _ =>
    Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())),
      Mc.Pt.m_wcon(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.app(Mc.Pt.r(k_bnot), Mc.Pt.v(1n)), Mc.Pt.app_2(Mc.Pt.r(k_wnot), Mc.Pt.v(2n), Mc.Pt.v(0n)))))))
  +ok_wand = Mc.Img.bool_if(ok_band, _ => Mc.Img.has_body(ds, refs, k_wand, _ => Mc.Pt.word_bin(k_wand, k_band)))
  +ok_wor = Mc.Img.bool_if(ok_bor, _ => Mc.Img.has_body(ds, refs, k_wor, _ => Mc.Pt.word_bin(k_wor, k_bor)))
  +ok_wshlp = Mc.Img.has_body(ds, refs, k_wshlp, _ =>
    Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil()))),
      Mc.Pt.lam(Mc.Pt.m_wcon(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.v(2n), Mc.Pt.app_3(Mc.Pt.r(k_wshlp), Mc.Pt.v(3n), Mc.Pt.v(1n), Mc.Pt.v(0n)))))))
  +ok_wshl = Mc.Img.bool_if(ok_wshlp, _ => Mc.Img.has_body(ds, refs, k_wshl, _ =>
    Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())),
      Mc.Pt.m_wcon(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.false()), Mc.Pt.app_3(Mc.Pt.r(k_wshlp), Mc.Pt.v(2n), Mc.Pt.v(1n), Mc.Pt.v(0n)))))))
  +ok_wshrp = Mc.Img.has_body(ds, refs, k_wshrp, _ =>
    Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.false()), Mc.Pt.v(0n))),
      Mc.Pt.m_wcon(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.v(1n), Mc.Pt.app_2(Mc.Pt.r(k_wshrp), Mc.Pt.v(2n), Mc.Pt.v(0n))))))
  +ok_wshr = Mc.Img.bool_if(ok_wshrp, _ => Mc.Img.has_body(ds, refs, k_wshr, _ =>
    Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())),
      Mc.Pt.m_wcon(Mc.Pt.app_2(Mc.Pt.r(k_wshrp), Mc.Pt.v(2n), Mc.Pt.v(0n))))))
  +ok_wcmpf = Mc.Img.bool_if(ok_bcmp, _ => Mc.Img.has_body(ds, refs, k_wcmpf, _ =>
    Mc.Pt.lam(Mc.Pt.lam(Bk.Term.Prj{Bk.Term.Mat{Mc.Img.name.lt(), Mc.Pt.mu(Mc.Pt.c0(Mc.Img.name.lt())),
      Bk.Term.Mat{Mc.Img.name.eq(), Mc.Pt.mu(Mc.Pt.app_2(Mc.Pt.r(k_bcmp), Mc.Pt.v(1n), Mc.Pt.v(0n))),
        Bk.Term.Mat{Mc.Img.name.gt(), Mc.Pt.mu(Mc.Pt.c0(Mc.Img.name.gt())), Bk.Term.Efq{}}}}}))))
  +ok_wcmp = Mc.Img.bool_if(ok_wcmpf, _ => Mc.Img.has_body(ds, refs, k_wcmp, _ =>
    Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.eq()))),
      Mc.Pt.m_wcon(Mc.Pt.m_wcon(Mc.Pt.app_3(Mc.Pt.r(k_wcmpf), Mc.Pt.v(3n), Mc.Pt.v(1n), Mc.Pt.app_3(Mc.Pt.r(k_wcmp), Mc.Pt.v(4n), Mc.Pt.v(2n), Mc.Pt.v(0n))))))))
  +ok_winc = Mc.Img.has_body(ds, refs, k_winc, _ =>
    Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())),
      Mc.Pt.m1(Pg.Program.name.wcon(), Bk.Term.Prj{Mc.Pt.m_bool(
        Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.true()), Mc.Pt.v(0n))))},
        Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.false()), Mc.Pt.app_2(Mc.Pt.r(k_winc), Mc.Pt.v(1n), Mc.Pt.v(0n)))))})})))
  +ok_wadcg = Mc.Img.bool_if(ok_bfa, _ => Mc.Img.has_body(ds, refs, k_wadcg, _ =>
    Mc.Pt.word_adc_group(k_wadcg, k_wadc, k_wadcc, k_bfa, k_bnot, k_word, Mc.Img.str([84, 117, 112, 108, 101]))))
  +ok_wadd = Mc.Img.bool_if(ok_wadcg, _ => Mc.Img.has_body(ds, refs, k_wadd, _ =>
    Mc.Pt.word_addsub(Pg.Program.name.false(), Pg.Program.name.false(), k_wadcg, k_wadc, k_word)))
  +ok_wsub = Mc.Img.bool_if(ok_wadcg, _ => Mc.Img.has_body(ds, refs, k_wsub, _ =>
    Mc.Pt.word_addsub(Pg.Program.name.true(), Pg.Program.name.true(), k_wadcg, k_wadc, k_word)))
  +ok_wtnat = Mc.Img.bool_if(ok_ndbl, _ => Mc.Img.has_body(ds, refs, k_wtnat, _ =>
    Mc.Pt.m_nat2(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero())),
      Mc.Pt.m1(Pg.Program.name.wcon(), Bk.Term.Prj{Mc.Pt.m_bool(
        Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.app(Mc.Pt.r(k_ndbl), Mc.Pt.app_2(Mc.Pt.r(k_wtnat), Mc.Pt.v(1n), Mc.Pt.v(0n)))))},
        Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app(Mc.Pt.r(k_ndbl), Mc.Pt.app_2(Mc.Pt.r(k_wtnat), Mc.Pt.v(1n), Mc.Pt.v(0n))))))})}))))
  +k_ulit0 = Mc.Img.pref(u, [108, 105, 116, 48])
  +k_uinc = Mc.Img.pref(u, [105, 110, 99])
  +k_ushl = Mc.Img.pref(u, [115, 104, 108])
  +k_ushr = Mc.Img.pref(u, [115, 104, 114])
  +k_unot = Mc.Img.pref(u, [110, 111, 116])
  +k_uzero = Mc.Img.pref(u, [105, 115, 95, 95, 122, 101, 114, 111])
  +k_ufnat = Mc.Img.pref(u, [102, 114, 111, 109, 95, 95, 110, 97, 116])
  +k_utnat = Mc.Img.pref(u, [116, 111, 95, 95, 110, 97, 116])
  +k_uadd = Mc.Img.pref(u, [97, 100, 100])
  +k_usub = Mc.Img.pref(u, [115, 117, 98])
  +k_uand = Mc.Img.pref(u, [97, 110, 100])
  +k_uor = Mc.Img.pref(u, [111, 114])
  +k_umax = Mc.Img.pref(u, [109, 97, 120])
  +k_ushln = Mc.Img.pref(u, [115, 104, 108, 110])
  +k_ushrn = Mc.Img.pref(u, [115, 104, 114, 110])
  +k_ucmp = Mc.Img.pref(u, [99, 109, 112])
  +k_ueq = Mc.Img.pref(u, [105, 115, 95, 95, 101, 113])
  +k_une = Mc.Img.pref(u, [105, 115, 95, 95, 110, 101])
  +k_ult = Mc.Img.pref(u, [105, 115, 95, 95, 108, 116])
  +k_ule = Mc.Img.pref(u, [105, 115, 95, 95, 108, 101])
  +k_ugt = Mc.Img.pref(u, [105, 115, 95, 95, 103, 116])
  +k_uge = Mc.Img.pref(u, [105, 115, 95, 95, 103, 101])
  +ok_ulit0 = Mc.Img.has_body(ds, refs, k_ulit0, _ => Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.wzero(32n)))
  +ok_uinc = Mc.Img.bool_if(ok_winc, _ => Mc.Img.has_body(ds, refs, k_uinc, _ => Mc.Pt.u32_un(k_winc)))
  +ok_ushl = Mc.Img.bool_if(ok_wshl, _ => Mc.Img.has_body(ds, refs, k_ushl, _ => Mc.Pt.u32_un(k_wshl)))
  +ok_ushr = Mc.Img.bool_if(ok_wshr, _ => Mc.Img.has_body(ds, refs, k_ushr, _ => Mc.Pt.u32_un(k_wshr)))
  +ok_unot = Mc.Img.bool_if(ok_wnot, _ => Mc.Img.has_body(ds, refs, k_unot, _ => Mc.Pt.u32_un(k_wnot)))
  +ok_ufnat = Mc.Img.bool_if(ok_uinc && ok_ulit0, _ => Mc.Img.has_body(ds, refs, k_ufnat, _ =>
    Mc.Pt.m_nat(Mc.Pt.r(k_ulit0), Mc.Pt.app(Mc.Pt.r(k_uinc), Mc.Pt.app(Mc.Pt.r(k_ufnat), Mc.Pt.v(0n))))))
  +ok_utnat = Mc.Img.bool_if(ok_wtnat, _ => Mc.Img.has_body(ds, refs, k_utnat, _ =>
    Mc.Pt.m_u32(Mc.Pt.app_2(Mc.Pt.r(k_wtnat), Mc.Pt.nat(32n), Mc.Pt.v(0n)))))
  +ok_uadd = Mc.Img.bool_if(ok_wadd, _ => Mc.Img.has_body(ds, refs, k_uadd, _ => Mc.Pt.u32_bin(k_wadd)))
  +ok_usub = Mc.Img.bool_if(ok_wsub, _ => Mc.Img.has_body(ds, refs, k_usub, _ => Mc.Pt.u32_bin(k_wsub)))
  +ok_uand = Mc.Img.bool_if(ok_wand, _ => Mc.Img.has_body(ds, refs, k_uand, _ => Mc.Pt.u32_bin(k_wand)))
  +ok_uor = Mc.Img.bool_if(ok_wor, _ => Mc.Img.has_body(ds, refs, k_uor, _ => Mc.Pt.u32_bin(k_wor)))
  +ok_ushln = Mc.Img.bool_if(ok_ushl, _ => Mc.Img.has_body(ds, refs, k_ushln, _ => Mc.Pt.u32_shn(k_ushl, k_ushln)))
  +ok_ushrn = Mc.Img.bool_if(ok_ushr, _ => Mc.Img.has_body(ds, refs, k_ushrn, _ => Mc.Pt.u32_shn(k_ushr, k_ushrn)))
  +ok_ucmp = Mc.Img.bool_if(ok_wcmp, _ => Mc.Img.has_body(ds, refs, k_ucmp, _ =>
    Mc.Pt.m_u32(Mc.Pt.m_u32(Mc.Pt.app_3(Mc.Pt.r(k_wcmp), Mc.Pt.nat(32n), Mc.Pt.v(1n), Mc.Pt.v(0n))))))
  +ok_ueq = Mc.Img.bool_if(ok_ucmp && ok_ceq, _ => Mc.Img.has_body(ds, refs, k_ueq, _ => Mc.Pt.rel(k_ucmp, k_ceq)))
  +ok_une = Mc.Img.bool_if(ok_ucmp && ok_ceq && ok_bnot, _ => Mc.Img.has_body(ds, refs, k_une, _ =>
    Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.app(Mc.Pt.r(k_bnot), Mc.Pt.app(Mc.Pt.r(k_ceq), Mc.Pt.app_2(Mc.Pt.r(k_ucmp), Mc.Pt.v(1n), Mc.Pt.v(0n))))))))
  +ok_ult = Mc.Img.bool_if(ok_ucmp && ok_clt, _ => Mc.Img.has_body(ds, refs, k_ult, _ => Mc.Pt.rel(k_ucmp, k_clt)))
  +ok_ule = Mc.Img.bool_if(ok_ucmp && ok_cle, _ => Mc.Img.has_body(ds, refs, k_ule, _ => Mc.Pt.rel(k_ucmp, k_cle)))
  +ok_ugt = Mc.Img.bool_if(ok_ucmp && ok_cgt, _ => Mc.Img.has_body(ds, refs, k_ugt, _ => Mc.Pt.rel(k_ucmp, k_cgt)))
  +ok_uge = Mc.Img.bool_if(ok_ucmp && ok_cge, _ => Mc.Img.has_body(ds, refs, k_uge, _ => Mc.Pt.rel(k_ucmp, k_cge)))
  +ok_uzero = Mc.Img.bool_if(ok_ueq && ok_ulit0, _ => Mc.Img.has_body(ds, refs, k_uzero, _ =>
    Mc.Pt.lam(Mc.Pt.app_2(Mc.Pt.r(k_ueq), Mc.Pt.v(0n), Mc.Pt.r(k_ulit0)))))
  +ok_umax = Mc.Img.bool_if(ok_ult && ok_bpick, _ => Mc.Img.has_body(ds, refs, k_umax, _ =>
    Mc.Pt.m_u32_2(Mc.Pt.m_u32_2(Mc.Pt.app_3(Mc.Pt.app0(Mc.Pt.r(k_bpick), Mc.Pt.r(Mc.Img.name.u32())),
      Mc.Pt.app_2(Mc.Pt.r(k_ult), Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(1n)), Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(0n))),
      Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(0n)), Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(1n)))))))
  +t1 = Mc.Img.prim.add_if(ok_uinc, Mc.Img.Trie.none{}, k_uinc, Mc.P.u32_inc())
  +t2 = Mc.Img.prim.add_if(ok_ushl, t1, k_ushl, Mc.P.u32_shl())
  +t3 = Mc.Img.prim.add_if(ok_ushr, t2, k_ushr, Mc.P.u32_shr())
  +t4 = Mc.Img.prim.add_if(ok_unot, t3, k_unot, Mc.P.u32_not())
  +t5 = Mc.Img.prim.add_if(ok_uzero, t4, k_uzero, Mc.P.u32_is_zero())
  +t6 = Mc.Img.prim.add_if(ok_ufnat, t5, k_ufnat, Mc.P.u32_from_nat())
  +t7 = Mc.Img.prim.add_if(ok_utnat, t6, k_utnat, Mc.P.u32_to_nat())
  +t8 = Mc.Img.prim.add_if(ok_uadd, t7, k_uadd, Mc.P.u32_add())
  +t9 = Mc.Img.prim.add_if(ok_usub, t8, k_usub, Mc.P.u32_sub())
  +t10 = Mc.Img.prim.add_if(ok_uand, t9, k_uand, Mc.P.u32_and())
  +t11 = Mc.Img.prim.add_if(ok_uor, t10, k_uor, Mc.P.u32_or())
  +t12 = Mc.Img.prim.add_if(ok_umax, t11, k_umax, Mc.P.u32_max())
  +t13 = Mc.Img.prim.add_if(ok_ushln, t12, k_ushln, Mc.P.u32_shln())
  +t14 = Mc.Img.prim.add_if(ok_ushrn, t13, k_ushrn, Mc.P.u32_shrn())
  +t15 = Mc.Img.prim.add_if(ok_ucmp, t14, k_ucmp, Mc.P.u32_cmp())
  +t16 = Mc.Img.prim.add_if(ok_ueq, t15, k_ueq, Mc.P.u32_is_eq())
  +t17 = Mc.Img.prim.add_if(ok_une, t16, k_une, Mc.P.u32_is_ne())
  +t18 = Mc.Img.prim.add_if(ok_ult, t17, k_ult, Mc.P.u32_is_lt())
  +t19 = Mc.Img.prim.add_if(ok_ule, t18, k_ule, Mc.P.u32_is_le())
  +t20 = Mc.Img.prim.add_if(ok_ugt, t19, k_ugt, Mc.P.u32_is_gt())
  +t21 = Mc.Img.prim.add_if(ok_uge, t20, k_uge, Mc.P.u32_is_ge())
  +t22 = Mc.Img.prim.add_if(ok_nadd, t21, k_nadd, Mc.P.nat_add())
  +t23 = Mc.Img.prim.add_if(ok_nsub, t22, k_nsub, Mc.P.nat_sub())
  +t24 = Mc.Img.prim.add_if(ok_neq, t23, k_neq, Mc.P.nat_is_eq())
  +t25 = Mc.Img.prim.add_if(ok_nlt, t24, k_nlt, Mc.P.nat_is_lt())
  +t26 = Mc.Img.prim.add_if(ok_nge, t25, k_nge, Mc.P.nat_is_ge())
  +t27 = Mc.Img.prim.add_if(ok_nmax, t26, k_nmax, Mc.P.nat_max())
  +t28 = Mc.Img.prim.add_if(ok_ndbl, t27, k_ndbl, Mc.P.nat_double())
  +t29 = Mc.Img.prim.add_if(ok_wtnat, t28, k_wtnat, Mc.P.word_to_nat())
  +t30 = Mc.Img.prim.add_if(ok_bnot, t29, k_bnot, Mc.P.bool_not())
  +t31 = Mc.Img.prim.add_if(ok_band, t30, k_band, Mc.P.bool_and())
  +t32 = Mc.Img.prim.add_if(ok_bor, t31, k_bor, Mc.P.bool_or())
  +h1 = st.tr.all_byte.add_if(ok_uinc, Mc.Img.Trie.none{}, k_uinc, Mc.P.u32_inc(), q, {==}, {==})
  +h2 = st.tr.all_byte.add_if(ok_ushl, t1, k_ushl, Mc.P.u32_shl(), q, h1, {==})
  +h3 = st.tr.all_byte.add_if(ok_ushr, t2, k_ushr, Mc.P.u32_shr(), q, h2, {==})
  +h4 = st.tr.all_byte.add_if(ok_unot, t3, k_unot, Mc.P.u32_not(), q, h3, {==})
  +h5 = st.tr.all_byte.add_if(ok_uzero, t4, k_uzero, Mc.P.u32_is_zero(), q, h4, {==})
  +h6 = st.tr.all_byte.add_if(ok_ufnat, t5, k_ufnat, Mc.P.u32_from_nat(), q, h5, {==})
  +h7 = st.tr.all_byte.add_if(ok_utnat, t6, k_utnat, Mc.P.u32_to_nat(), q, h6, {==})
  +h8 = st.tr.all_byte.add_if(ok_uadd, t7, k_uadd, Mc.P.u32_add(), q, h7, {==})
  +h9 = st.tr.all_byte.add_if(ok_usub, t8, k_usub, Mc.P.u32_sub(), q, h8, {==})
  +h10 = st.tr.all_byte.add_if(ok_uand, t9, k_uand, Mc.P.u32_and(), q, h9, {==})
  +h11 = st.tr.all_byte.add_if(ok_uor, t10, k_uor, Mc.P.u32_or(), q, h10, {==})
  +h12 = st.tr.all_byte.add_if(ok_umax, t11, k_umax, Mc.P.u32_max(), q, h11, {==})
  +h13 = st.tr.all_byte.add_if(ok_ushln, t12, k_ushln, Mc.P.u32_shln(), q, h12, {==})
  +h14 = st.tr.all_byte.add_if(ok_ushrn, t13, k_ushrn, Mc.P.u32_shrn(), q, h13, {==})
  +h15 = st.tr.all_byte.add_if(ok_ucmp, t14, k_ucmp, Mc.P.u32_cmp(), q, h14, {==})
  +h16 = st.tr.all_byte.add_if(ok_ueq, t15, k_ueq, Mc.P.u32_is_eq(), q, h15, {==})
  +h17 = st.tr.all_byte.add_if(ok_une, t16, k_une, Mc.P.u32_is_ne(), q, h16, {==})
  +h18 = st.tr.all_byte.add_if(ok_ult, t17, k_ult, Mc.P.u32_is_lt(), q, h17, {==})
  +h19 = st.tr.all_byte.add_if(ok_ule, t18, k_ule, Mc.P.u32_is_le(), q, h18, {==})
  +h20 = st.tr.all_byte.add_if(ok_ugt, t19, k_ugt, Mc.P.u32_is_gt(), q, h19, {==})
  +h21 = st.tr.all_byte.add_if(ok_uge, t20, k_uge, Mc.P.u32_is_ge(), q, h20, {==})
  +h22 = st.tr.all_byte.add_if(ok_nadd, t21, k_nadd, Mc.P.nat_add(), q, h21, {==})
  +h23 = st.tr.all_byte.add_if(ok_nsub, t22, k_nsub, Mc.P.nat_sub(), q, h22, {==})
  +h24 = st.tr.all_byte.add_if(ok_neq, t23, k_neq, Mc.P.nat_is_eq(), q, h23, {==})
  +h25 = st.tr.all_byte.add_if(ok_nlt, t24, k_nlt, Mc.P.nat_is_lt(), q, h24, {==})
  +h26 = st.tr.all_byte.add_if(ok_nge, t25, k_nge, Mc.P.nat_is_ge(), q, h25, {==})
  +h27 = st.tr.all_byte.add_if(ok_nmax, t26, k_nmax, Mc.P.nat_max(), q, h26, {==})
  +h28 = st.tr.all_byte.add_if(ok_ndbl, t27, k_ndbl, Mc.P.nat_double(), q, h27, {==})
  +h29 = st.tr.all_byte.add_if(ok_wtnat, t28, k_wtnat, Mc.P.word_to_nat(), q, h28, {==})
  +h30 = st.tr.all_byte.add_if(ok_bnot, t29, k_bnot, Mc.P.bool_not(), q, h29, {==})
  +h31 = st.tr.all_byte.add_if(ok_band, t30, k_band, Mc.P.bool_and(), q, h30, {==})
  +h32 = st.tr.all_byte.add_if(ok_bor, t31, k_bor, Mc.P.bool_or(), q, h31, {==})
  +s_wlow = Mc.Img.str([95, 51, 97, 95, 87, 111, 114, 100, 46, 108, 111, 119])
  +s_wpad = Mc.Img.str([95, 51, 97, 95, 87, 111, 114, 100, 46, 112, 97, 100])
  +s_beq = Mc.Img.str([95, 51, 97, 95, 66, 121, 116, 101, 46, 105, 115, 95, 95, 101, 113])
  +r_from = List.reverse(&2, Word(8n), Mc.Img.str([95, 51, 97, 95, 66, 121, 116, 101, 46, 102, 114, 111, 109, 95, 95, 117, 51, 50]))
  +r_to = List.reverse(&2, Word(8n), Mc.Img.str([95, 51, 97, 95, 66, 121, 116, 101, 46, 116, 111, 95, 95, 117, 51, 50]))
  +r_beq = List.reverse(&2, Word(8n), s_beq)
  +r_neq = List.reverse(&2, Word(8n), Mc.Img.str([95, 51, 97, 95, 78, 97, 109, 101, 46, 105, 115, 95, 95, 101, 113]))
  +ok_beq_deps = ok_wcmp && ok_ceq
  +ok_neq_deps = ok_band && ok_beq_deps
  st.tr.all_byte.shared(ds, ds, refs, t32, ok_wzero, ok_beq_deps, ok_neq_deps,
    k_wzero, k_band, k_ceq, k_wcmp, s_wlow, s_wpad, s_beq, r_from, r_to, r_beq, r_neq, q, h32)

def st.tr.num.nat(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> Nat:
  match ks:
    case Nil{}:
      0n
    case Con{+n, +rest}:
      Bool.pick(Nat, Sd.Name.is_eq(n, k), 0n, 1n+st.tr.num.nat(rest, k))

def st.tr.first(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> Maybe<&2, List<&2, Word(8n)>>:
  match ks:
    case Nil{}:
      None{}
    case Con{+n, +rest}:
      Bool.pick(Maybe<&2, List<&2, Word(8n)>>, Sd.Name.is_eq(n, k), Some{n}, st.tr.first(rest, k))

def st.tr.pick.true(-A: Type, b: Bool, t: A, f: A, h: {b == True{} : Bool}) -> {Bool.pick(A, b, t, f) == t : A}:
  %Equal.sym(Bool, b, True{}, h) : {Bool.pick(A, _, t, f) == t : A}
  {==}

def st.tr.pick.false(-A: Type, b: Bool, t: A, f: A, h: {b == False{} : Bool}) -> {Bool.pick(A, b, t, f) == f : A}:
  %Equal.sym(Bool, b, False{}, h) : {Bool.pick(A, _, t, f) == f : A}
  {==}

def st.tr.get.num(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) ->
  {List.get(&2, List<&2, Word(8n)>, ks, st.tr.num.nat(ks, k)) == st.tr.first(ks, k) : Maybe<&2, List<&2, Word(8n)>>}:
  match ks:
    case Nil{}:
      {==}
    case Con{+n, +rest}:
      st.tr.name.split(n, k, Sd.Name.is_eq(n, k), {==},
        {List.get(&2, List<&2, Word(8n)>, Con{n, rest}, st.tr.num.nat(Con{n, rest}, k)) == st.tr.first(Con{n, rest}, k) : Maybe<&2, List<&2, Word(8n)>>},
        +eq => +hb =>
          +en = st.tr.pick.true(Nat, Sd.Name.is_eq(n, k), 0n, 1n+st.tr.num.nat(rest, k), hb)
          +ef = st.tr.pick.true(Maybe<&2, List<&2, Word(8n)>>, Sd.Name.is_eq(n, k), Some{n}, st.tr.first(rest, k), hb)
          %Equal.sym(Nat, st.tr.num.nat(Con{n, rest}, k), 0n, en) : {List.get(&2, List<&2, Word(8n)>, Con{n, rest}, _) == st.tr.first(Con{n, rest}, k) : Maybe<&2, List<&2, Word(8n)>>}
          %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, st.tr.first(Con{n, rest}, k), Some{n}, ef) : {List.get(&2, List<&2, Word(8n)>, Con{n, rest}, 0n) == _ : Maybe<&2, List<&2, Word(8n)>>}
          {==},
        ne => +hb =>
          +en = st.tr.pick.false(Nat, Sd.Name.is_eq(n, k), 0n, 1n+st.tr.num.nat(rest, k), hb)
          +ef = st.tr.pick.false(Maybe<&2, List<&2, Word(8n)>>, Sd.Name.is_eq(n, k), Some{n}, st.tr.first(rest, k), hb)
          %Equal.sym(Nat, st.tr.num.nat(Con{n, rest}, k), 1n+st.tr.num.nat(rest, k), en) : {List.get(&2, List<&2, Word(8n)>, Con{n, rest}, _) == st.tr.first(Con{n, rest}, k) : Maybe<&2, List<&2, Word(8n)>>}
          %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, st.tr.first(Con{n, rest}, k), st.tr.first(rest, k), ef) : {List.get(&2, List<&2, Word(8n)>, Con{n, rest}, 1n+st.tr.num.nat(rest, k)) == _ : Maybe<&2, List<&2, Word(8n)>>}
          st.tr.get.num(rest, k))

def st.tr.ref.if.true(b: Bool, +at: U32, more: Unit -> U32, h: {b == True{} : Bool}) ->
  {Mc.Img.ref.if(b, at, more) == at : U32}:
  %Equal.sym(Bool, b, True{}, h) : {Mc.Img.ref.if(_, at, more) == at : U32}
  {==}

def st.tr.ref.if.false(b: Bool, +at: U32, more: Unit -> U32, h: {b == False{} : Bool}) ->
  {Mc.Img.ref.if(b, at, more) == more(Unit{}) : U32}:
  %Equal.sym(Bool, b, False{}, h) : {Mc.Img.ref.if(_, at, more) == more(Unit{}) : U32}
  {==}

def st.tr.is.none(m: Maybe<&2, List<&2, Word(8n)>>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{_}:
      Empty

def st.tr.none.ne.some(-k: List<&2, Word(8n)>, e: {None{} == Some{k} : Maybe<&2, List<&2, Word(8n)>>}) -> Empty:
  %e : st.tr.is.none(_)
  Unit{}

def st.tr.ids.num(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +i: U32) -> U32:
  match ks:
    case Nil{}:
      0
    case Con{+n, +rest}:
      Mc.Img.ref.if(Sd.Name.is_eq(n, k), i, u => st.tr.ids.num(rest, k, U32.inc(i)))

def st.tr.ids.find(ks: List<&2, List<&2, Word(8n)>>, +i: U32, +t: Mc.Img.Trie, +k: List<&2, Word(8n)>) ->
  {Mc.Img.trie.find(Mc.Img.ids(ks, i, t), k) == st.tr.maybe.of(Mc.Img.trie.get(k, t), st.tr.ids.num(ks, k, i)) : U32}:
  match ks:
    case Nil{}:
      st.tr.find.of.maybe(Mc.Img.trie.get(k, t))
    case Con{+n, +rest}:
      Equal.trans(U32,
        Mc.Img.trie.find(Mc.Img.ids(Con{n, rest}, i, t), k),
        st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add(t, n, i)), st.tr.ids.num(rest, k, U32.inc(i))),
        st.tr.maybe.of(Mc.Img.trie.get(k, t), st.tr.ids.num(Con{n, rest}, k, i)),
        st.tr.ids.find(rest, U32.inc(i), Mc.Img.trie.add(t, n, i), k),
        st.tr.name.split(n, k, Sd.Name.is_eq(n, k), {==},
          {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, Mc.Img.hash(n, 5381), n, i)), st.tr.ids.num(rest, k, U32.inc(i))) ==
           st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(Sd.Name.is_eq(n, k), i, u => st.tr.ids.num(rest, k, U32.inc(i)))) : U32},
          +eq => +hb =>
            st.tr.maybe.split(Mc.Img.trie.get(n, t),
              {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, Mc.Img.hash(n, 5381), n, i)), st.tr.ids.num(rest, k, U32.inc(i))) ==
               st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(Sd.Name.is_eq(n, k), i, u => st.tr.ids.num(rest, k, U32.inc(i)))) : U32},
              hr => st.tr.add.read.same.none(n, i, t, k, st.tr.ids.num(rest, k, U32.inc(i)), eq, hb, hr),
              v => hs => st.tr.add.read.same.some(n, i, t, k, st.tr.ids.num(rest, k, U32.inc(i)), eq, hb, v, hs)),
          _ => +hb =>
            st.tr.maybe.split(Mc.Img.trie.get(n, t),
              {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, Mc.Img.hash(n, 5381), n, i)), st.tr.ids.num(rest, k, U32.inc(i))) ==
               st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(Sd.Name.is_eq(n, k), i, u => st.tr.ids.num(rest, k, U32.inc(i)))) : U32},
              hr => st.tr.add.read.diff.none(n, i, t, k, st.tr.ids.num(rest, k, U32.inc(i)), hb, hr),
              v => hs => st.tr.add.read.diff.some(n, i, t, k, st.tr.ids.num(rest, k, U32.inc(i)), hb, v, hs))))

def st.tr.find.ids(+ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) ->
  {Mc.Img.trie.find(Mc.Img.ids(ks, 0, Mc.Img.Trie.none{}), k) == st.tr.ids.num(ks, k, 0) : U32}:
  st.tr.ids.find(ks, 0, Mc.Img.Trie.none{}, k)

def st.tr.ids.num.occ(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +i: U32,
  +h: {st.tr.first(ks, k) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {st.tr.ids.num(ks, k, i) == Mc.Img.id(ks, k, i) : U32}:
  match ks:
    case Nil{}:
      Empty.absurd({st.tr.ids.num(Nil{}, k, i) == Mc.Img.id(Nil{}, k, i) : U32}, st.tr.none.ne.some(k, h))
    case Con{+n, +rest}:
      st.tr.name.split(n, k, Sd.Name.is_eq(n, k), {==},
        {st.tr.ids.num(Con{n, rest}, k, i) == Mc.Img.id(Con{n, rest}, k, i) : U32},
        +eq => +hb =>
          Equal.trans(U32,
            st.tr.ids.num(Con{n, rest}, k, i), i, Mc.Img.id(Con{n, rest}, k, i),
            st.tr.ref.if.true(Sd.Name.is_eq(n, k), i, u => st.tr.ids.num(rest, k, U32.inc(i)), hb),
            Equal.sym(U32, Mc.Img.id(Con{n, rest}, k, i), i,
              st.tr.ref.if.true(Sd.Name.is_eq(n, k), i, u => Mc.Img.id(rest, k, U32.inc(i)), hb))),
        ne => +hb =>
          +ef = st.tr.pick.false(Maybe<&2, List<&2, Word(8n)>>, Sd.Name.is_eq(n, k), Some{n}, st.tr.first(rest, k), hb)
          +h2 = Equal.trans(Maybe<&2, List<&2, Word(8n)>>, st.tr.first(rest, k), st.tr.first(Con{n, rest}, k), Some{k},
            Equal.sym(Maybe<&2, List<&2, Word(8n)>>, st.tr.first(Con{n, rest}, k), st.tr.first(rest, k), ef), h)
          Equal.trans(U32,
            st.tr.ids.num(Con{n, rest}, k, i),
            st.tr.ids.num(rest, k, U32.inc(i)),
            Mc.Img.id(Con{n, rest}, k, i),
            st.tr.ref.if.false(Sd.Name.is_eq(n, k), i, u => st.tr.ids.num(rest, k, U32.inc(i)), hb),
            Equal.trans(U32,
              st.tr.ids.num(rest, k, U32.inc(i)),
              Mc.Img.id(rest, k, U32.inc(i)),
              Mc.Img.id(Con{n, rest}, k, i),
              st.tr.ids.num.occ(rest, k, U32.inc(i), h2),
              Equal.sym(U32, Mc.Img.id(Con{n, rest}, k, i), Mc.Img.id(rest, k, U32.inc(i)),
                st.tr.ref.if.false(Sd.Name.is_eq(n, k), i, u => Mc.Img.id(rest, k, U32.inc(i)), hb)))))

def st.tr.id.from(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +j: Nat) ->
  {Mc.Img.id(ks, k, U32.from_nat(j)) == U32.from_nat(Nat.add(j, st.tr.num.nat(ks, k))) : U32}:
  match ks:
    case Nil{}:
      Equal.sym(U32, U32.from_nat(Nat.add(j, 0n)), U32.from_nat(j),
        Equal.cong(Nat, U32, z => U32.from_nat(z), Nat.add(j, 0n), j, N.add_zero(j)))
    case Con{+n, +rest}:
      st.tr.name.split(n, k, Sd.Name.is_eq(n, k), {==},
        {Mc.Img.id(Con{n, rest}, k, U32.from_nat(j)) == U32.from_nat(Nat.add(j, st.tr.num.nat(Con{n, rest}, k))) : U32},
        +eq => +hb =>
          +en = st.tr.pick.true(Nat, Sd.Name.is_eq(n, k), 0n, 1n+st.tr.num.nat(rest, k), hb)
          +e1 = st.tr.ref.if.true(Sd.Name.is_eq(n, k), U32.from_nat(j), u => Mc.Img.id(rest, k, U32.inc(U32.from_nat(j))), hb)
          %Equal.sym(U32, Mc.Img.ref.if(Sd.Name.is_eq(n, k), U32.from_nat(j), u => Mc.Img.id(rest, k, U32.inc(U32.from_nat(j)))), U32.from_nat(j), e1) : {_ == U32.from_nat(Nat.add(j, st.tr.num.nat(Con{n, rest}, k))) : U32}
          %Equal.sym(Nat, st.tr.num.nat(Con{n, rest}, k), 0n, en) : {U32.from_nat(j) == U32.from_nat(Nat.add(j, _)) : U32}
          %Equal.sym(Nat, Nat.add(j, 0n), j, N.add_zero(j)) : {U32.from_nat(j) == U32.from_nat(_) : U32}
          {==},
        ne => +hb =>
          +en = st.tr.pick.false(Nat, Sd.Name.is_eq(n, k), 0n, 1n+st.tr.num.nat(rest, k), hb)
          +e1 = st.tr.ref.if.false(Sd.Name.is_eq(n, k), U32.from_nat(j), u => Mc.Img.id(rest, k, U32.inc(U32.from_nat(j))), hb)
          +ih = st.tr.id.from(rest, k, 1n+j)
          +es = Equal.cong(Nat, U32, z => U32.from_nat(z),
            Nat.add(1n, Nat.add(j, st.tr.num.nat(rest, k))), Nat.add(j, Nat.add(1n, st.tr.num.nat(rest, k))),
            N.add_swap(1n, j, st.tr.num.nat(rest, k)))
          +ec = Equal.cong(Nat, U32, z => U32.from_nat(Nat.add(j, z)), st.tr.num.nat(Con{n, rest}, k), 1n+st.tr.num.nat(rest, k), en)
          Equal.trans(U32,
            Mc.Img.id(Con{n, rest}, k, U32.from_nat(j)),
            Mc.Img.id(rest, k, U32.from_nat(1n+j)),
            U32.from_nat(Nat.add(j, st.tr.num.nat(Con{n, rest}, k))),
            e1,
            Equal.trans(U32,
              Mc.Img.id(rest, k, U32.from_nat(1n+j)),
              U32.from_nat(Nat.add(1n, Nat.add(j, st.tr.num.nat(rest, k)))),
              U32.from_nat(Nat.add(j, st.tr.num.nat(Con{n, rest}, k))),
              ih,
              Equal.trans(U32,
                U32.from_nat(Nat.add(1n, Nat.add(j, st.tr.num.nat(rest, k)))),
                U32.from_nat(Nat.add(j, Nat.add(1n, st.tr.num.nat(rest, k)))),
                U32.from_nat(Nat.add(j, st.tr.num.nat(Con{n, rest}, k))),
                es,
                Equal.sym(U32,
                  U32.from_nat(Nat.add(j, st.tr.num.nat(Con{n, rest}, k))),
                  U32.from_nat(Nat.add(j, Nat.add(1n, st.tr.num.nat(rest, k)))),
                  ec)))))

def st.tr.num.nat.le(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) ->
  N.Le(st.tr.num.nat(ks, k), List.length(&2, List<&2, Word(8n)>, ks)):
  match ks:
    case Nil{}:
      N.le_zero(0n)
    case Con{+n, +rest}:
      st.tr.name.split(n, k, Sd.Name.is_eq(n, k), {==},
        N.Le(st.tr.num.nat(Con{n, rest}, k), List.length(&2, List<&2, Word(8n)>, Con{n, rest})),
        +eq => +hb =>
          +en = st.tr.pick.true(Nat, Sd.Name.is_eq(n, k), 0n, 1n+st.tr.num.nat(rest, k), hb)
          N.le_rw_l(0n, st.tr.num.nat(Con{n, rest}, k), List.length(&2, List<&2, Word(8n)>, Con{n, rest}),
            Equal.sym(Nat, st.tr.num.nat(Con{n, rest}, k), 0n, en),
            N.le_zero(List.length(&2, List<&2, Word(8n)>, Con{n, rest}))),
        ne => +hb =>
          +en = st.tr.pick.false(Nat, Sd.Name.is_eq(n, k), 0n, 1n+st.tr.num.nat(rest, k), hb)
          N.le_rw_l(1n+st.tr.num.nat(rest, k), st.tr.num.nat(Con{n, rest}, k), List.length(&2, List<&2, Word(8n)>, Con{n, rest}),
            Equal.sym(Nat, st.tr.num.nat(Con{n, rest}, k), 1n+st.tr.num.nat(rest, k), en),
            N.add_mono(1n, 1n, st.tr.num.nat(rest, k), List.length(&2, List<&2, Word(8n)>, rest),
              N.le_refl(1n), st.tr.num.nat.le(rest, k))))

def st.nm.find(+ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +M: U32,
  hlen: N.Le(List.length(&2, List<&2, Word(8n)>, ks), U32.to_nat(M)),
  +h: {st.tr.first(ks, k) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}) ->
  st.P2({Hp.V.name(ks, Mc.Img.trie.find(Mc.Img.ids(ks, 0, Mc.Img.Trie.none{}), k)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>},
    {Mc.Img.trie.find(Mc.Img.ids(ks, 0, Mc.Img.Trie.none{}), k) == Mc.Img.id(ks, k, 0) : U32}):
  +ef = st.tr.find.ids(ks, k)
  +ei = st.tr.ids.num.occ(ks, k, 0, h)
  +e1 = Equal.cong(U32, Nat, z => U32.to_nat(z),
    Mc.Img.trie.find(Mc.Img.ids(ks, 0, Mc.Img.Trie.none{}), k), st.tr.ids.num(ks, k, 0), ef)
  +e2 = Equal.cong(U32, Nat, z => U32.to_nat(z), st.tr.ids.num(ks, k, 0), Mc.Img.id(ks, k, 0), ei)
  +e3 = Equal.cong(U32, Nat, z => U32.to_nat(z), Mc.Img.id(ks, k, 0), U32.from_nat(st.tr.num.nat(ks, k)),
    st.tr.id.from(ks, k, 0n))
  +e4 = MO.tofrom(st.tr.num.nat(ks, k), M,
    N.le_trans(st.tr.num.nat(ks, k), List.length(&2, List<&2, Word(8n)>, ks), U32.to_nat(M),
      st.tr.num.nat.le(ks, k), hlen))
  +en = Equal.trans(Nat,
    U32.to_nat(Mc.Img.trie.find(Mc.Img.ids(ks, 0, Mc.Img.Trie.none{}), k)),
    U32.to_nat(Mc.Img.id(ks, k, 0)),
    st.tr.num.nat(ks, k),
    Equal.trans(Nat,
      U32.to_nat(Mc.Img.trie.find(Mc.Img.ids(ks, 0, Mc.Img.Trie.none{}), k)),
      U32.to_nat(st.tr.ids.num(ks, k, 0)),
      U32.to_nat(Mc.Img.id(ks, k, 0)),
      e1, e2),
    Equal.trans(Nat, U32.to_nat(Mc.Img.id(ks, k, 0)), U32.to_nat(U32.from_nat(st.tr.num.nat(ks, k))),
      st.tr.num.nat(ks, k), e3, e4))
  +eg = Equal.cong(Nat, Maybe<&2, List<&2, Word(8n)>>, z => List.get(&2, List<&2, Word(8n)>, ks, z),
    U32.to_nat(Mc.Img.trie.find(Mc.Img.ids(ks, 0, Mc.Img.Trie.none{}), k)), st.tr.num.nat(ks, k), en)
  Tuple{Equal.trans(Maybe<&2, List<&2, Word(8n)>>,
      List.get(&2, List<&2, Word(8n)>, ks, U32.to_nat(Mc.Img.trie.find(Mc.Img.ids(ks, 0, Mc.Img.Trie.none{}), k))),
      List.get(&2, List<&2, Word(8n)>, ks, st.tr.num.nat(ks, k)),
      Some{k},
      eg,
      Equal.trans(Maybe<&2, List<&2, Word(8n)>>,
        List.get(&2, List<&2, Word(8n)>, ks, st.tr.num.nat(ks, k)), st.tr.first(ks, k), Some{k}, st.tr.get.num(ks, k), h)),
    Equal.trans(U32,
      Mc.Img.trie.find(Mc.Img.ids(ks, 0, Mc.Img.Trie.none{}), k),
      st.tr.ids.num(ks, k, 0),
      Mc.Img.id(ks, k, 0),
      ef, ei)}

# Name membership via subset of st.tr.first

def st.in.sub(xs: List<&2, List<&2, Word(8n)>>, ks: List<&2, List<&2, Word(8n)>>) -> Type:
  @+k: List<&2, Word(8n)> -> {st.tr.first(xs, k) == Some{k} : Maybe<&2, List<&2, Word(8n)>>} ->
    {st.tr.first(ks, k) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}


def st.in.hd(+n: List<&2, Word(8n)>, +xs: List<&2, List<&2, Word(8n)>>) ->
  {st.tr.first(Con{n, xs}, n) == Some{n} : Maybe<&2, List<&2, Word(8n)>>}:
  st.tr.pick.true(Maybe<&2, List<&2, Word(8n)>>, Sd.Name.is_eq(n, n), Some{n}, st.tr.first(xs, n), st.tr.name.eq.refl(n))

def st.in.tl(+n: List<&2, Word(8n)>, +xs: List<&2, List<&2, Word(8n)>>) -> st.in.sub(xs, Con{n, xs}):
  +k => h =>
    st.tr.name.split(n, k, Sd.Name.is_eq(n, k), {==},
      {st.tr.first(Con{n, xs}, k) == Some{k} : Maybe<&2, List<&2, Word(8n)>>},
      +eq => +hb =>
        Equal.trans(Maybe<&2, List<&2, Word(8n)>>, st.tr.first(Con{n, xs}, k), Some{n}, Some{k},
          st.tr.pick.true(Maybe<&2, List<&2, Word(8n)>>, Sd.Name.is_eq(n, k), Some{n}, st.tr.first(xs, k), hb),
          Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Word(8n)>>, z => Some{z}, n, k, eq)),
      ne => +hb =>
        Equal.trans(Maybe<&2, List<&2, Word(8n)>>, st.tr.first(Con{n, xs}, k), st.tr.first(xs, k), Some{k},
          st.tr.pick.false(Maybe<&2, List<&2, Word(8n)>>, Sd.Name.is_eq(n, k), Some{n}, st.tr.first(xs, k), hb),
          h))


# Length of Mc.Img.known(Mc.Img.names.defs(ds)) <= List.length(Mc.Img.cells(ds)) < 2^26

def st.nlen.two(+a: Bk.Term, +b: Bk.Term, +acc: List<&2, List<&2, Word(8n)>>,
  hb: N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(b, acc)), st.Fsz(b, List.length(&2, List<&2, Word(8n)>, acc))),
  ha: N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(a, Mc.Img.names(b, acc))), st.Fsz(a, List.length(&2, List<&2, Word(8n)>, Mc.Img.names(b, acc))))) ->
  N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(a, Mc.Img.names(b, acc))), st.Fsz(a, st.Fsz(b, List.length(&2, List<&2, Word(8n)>, acc)))):
  N.le_trans(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(a, Mc.Img.names(b, acc))),
    st.Fsz(a, List.length(&2, List<&2, Word(8n)>, Mc.Img.names(b, acc))),
    st.Fsz(a, st.Fsz(b, List.length(&2, List<&2, Word(8n)>, acc))),
    ha, st.Fsz.mono(a, List.length(&2, List<&2, Word(8n)>, Mc.Img.names(b, acc)), st.Fsz(b, List.length(&2, List<&2, Word(8n)>, acc)), hb))

def st.nlen.tup(m: Maybe<&2, Cr.Cir.Cell>, +a: Bk.Term, +b: Bk.Term, +acc: List<&2, List<&2, Word(8n)>>,
  -more: List<&2, List<&2, Word(8n)>> -> List<&2, List<&2, Word(8n)>>,
  hm: N.Le(List.length(&2, List<&2, Word(8n)>, more(acc)), 1n+st.Fsz(a, st.Fsz(b, List.length(&2, List<&2, Word(8n)>, acc))))) ->
  N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.names.tup(m, acc, more)), st.Fsz.tup(m, List.length(&2, List<&2, Word(8n)>, acc), 1n+st.Fsz(a, st.Fsz(b, List.length(&2, List<&2, Word(8n)>, acc))))):
  match m:
    case Some{_}:
      PG.le_up(List.length(&2, List<&2, Word(8n)>, acc))
    case None{}:
      hm

def st.nlen.tm(+t: Bk.Term, +acc: List<&2, List<&2, Word(8n)>>) ->
  N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(t, acc)), st.Fsz(t, List.length(&2, List<&2, Word(8n)>, acc))):
  match t:
    case Bk.Term.Var{_}:
      PG.le_up(List.length(&2, List<&2, Word(8n)>, acc))
    case Bk.Term.Ref{_}:
      PG.le_up(List.length(&2, List<&2, Word(8n)>, acc))
    case Bk.Term.Ann{+x, +T}:
      N.le_succ(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(x, Mc.Img.names(T, acc))), st.Fsz(x, st.Fsz(T, List.length(&2, List<&2, Word(8n)>, acc))),
        st.nlen.two(x, T, acc, st.nlen.tm(T, acc), st.nlen.tm(x, Mc.Img.names(T, acc))))
    case Bk.Term.Let{_, +v, +f}:
      N.le_succ(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(v, Mc.Img.names(f, acc))), st.Fsz(v, st.Fsz(f, List.length(&2, List<&2, Word(8n)>, acc))),
        st.nlen.two(v, f, acc, st.nlen.tm(f, acc), st.nlen.tm(v, Mc.Img.names(f, acc))))
    case Bk.Term.Typ{+q}:
      N.le_succ(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(q, acc)), st.Fsz(q, List.length(&2, List<&2, Word(8n)>, acc)), st.nlen.tm(q, acc))
    case Bk.Term.Min{+a, +b}:
      N.le_succ(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(a, Mc.Img.names(b, acc))), st.Fsz(a, st.Fsz(b, List.length(&2, List<&2, Word(8n)>, acc))),
        st.nlen.two(a, b, acc, st.nlen.tm(b, acc), st.nlen.tm(a, Mc.Img.names(b, acc))))
    case Bk.Term.All{_, +A, +B}:
      N.le_succ(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(A, Mc.Img.names(B, acc))), st.Fsz(A, st.Fsz(B, List.length(&2, List<&2, Word(8n)>, acc))),
        st.nlen.two(A, B, acc, st.nlen.tm(B, acc), st.nlen.tm(A, Mc.Img.names(B, acc))))
    case Bk.Term.Lam{_, +f}:
      N.le_succ(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(f, acc)), st.Fsz(f, List.length(&2, List<&2, Word(8n)>, acc)), st.nlen.tm(f, acc))
    case Bk.Term.App{_, +f, +x}:
      N.le_succ(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(f, Mc.Img.names(x, acc))), st.Fsz(f, st.Fsz(x, List.length(&2, List<&2, Word(8n)>, acc))),
        st.nlen.two(f, x, acc, st.nlen.tm(x, acc), st.nlen.tm(f, Mc.Img.names(x, acc))))
    case Bk.Term.Sig{_, +A, +B}:
      N.le_succ(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(A, Mc.Img.names(B, acc))), st.Fsz(A, st.Fsz(B, List.length(&2, List<&2, Word(8n)>, acc))),
        st.nlen.two(A, B, acc, st.nlen.tm(B, acc), st.nlen.tm(A, Mc.Img.names(B, acc))))
    case Bk.Term.Tup{+q, +a, +b}:
      st.nlen.tup(Mc.Img.fold(Bk.Term.Tup{q, a, b}), a, b, acc, ac => Mc.Img.names(a, Mc.Img.names(b, ac)),
        N.le_succ(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(a, Mc.Img.names(b, acc))), st.Fsz(a, st.Fsz(b, List.length(&2, List<&2, Word(8n)>, acc))),
          st.nlen.two(a, b, acc, st.nlen.tm(b, acc), st.nlen.tm(a, Mc.Img.names(b, acc)))))
    case Bk.Term.Prj{+h}:
      N.le_succ(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(h, acc)), st.Fsz(h, List.length(&2, List<&2, Word(8n)>, acc)), st.nlen.tm(h, acc))
    case Bk.Term.Enu{_}:
      PG.le_up(List.length(&2, List<&2, Word(8n)>, acc))
    case Bk.Term.Lab{_}:
      N.le_refl(1n+List.length(&2, List<&2, Word(8n)>, acc))
    case Bk.Term.Mat{_, +h, +m}:
      N.le_succ(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(h, Mc.Img.names(m, acc))), st.Fsz(h, st.Fsz(m, List.length(&2, List<&2, Word(8n)>, acc))),
        st.nlen.two(h, m, acc, st.nlen.tm(m, acc), st.nlen.tm(h, Mc.Img.names(m, acc))))
    case Bk.Term.Efq{}:
      PG.le_up(List.length(&2, List<&2, Word(8n)>, acc))
    case Bk.Term.Eql{+a, +b, +T}:
      +n = List.length(&2, List<&2, Word(8n)>, acc)
      +hbt = st.nlen.two(b, T, acc, st.nlen.tm(T, acc), st.nlen.tm(b, Mc.Img.names(T, acc)))
      +habt = N.le_trans(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(a, Mc.Img.names(b, Mc.Img.names(T, acc)))),
        st.Fsz(a, List.length(&2, List<&2, Word(8n)>, Mc.Img.names(b, Mc.Img.names(T, acc)))),
        st.Fsz(a, st.Fsz(b, st.Fsz(T, n))),
        st.nlen.tm(a, Mc.Img.names(b, Mc.Img.names(T, acc))),
        st.Fsz.mono(a, List.length(&2, List<&2, Word(8n)>, Mc.Img.names(b, Mc.Img.names(T, acc))), st.Fsz(b, st.Fsz(T, n)), hbt))
      N.le_succ(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(a, Mc.Img.names(b, Mc.Img.names(T, acc)))), 1n+st.Fsz(a, st.Fsz(b, st.Fsz(T, n))),
        N.le_succ(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(a, Mc.Img.names(b, Mc.Img.names(T, acc)))), st.Fsz(a, st.Fsz(b, st.Fsz(T, n))), habt))
    case Bk.Term.Rfl{}:
      PG.le_up(List.length(&2, List<&2, Word(8n)>, acc))
    case Bk.Term.Rwt{+e, +P, +f}:
      +n = List.length(&2, List<&2, Word(8n)>, acc)
      +hpf = st.nlen.two(P, f, acc, st.nlen.tm(f, acc), st.nlen.tm(P, Mc.Img.names(f, acc)))
      +hepf = N.le_trans(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(e, Mc.Img.names(P, Mc.Img.names(f, acc)))),
        st.Fsz(e, List.length(&2, List<&2, Word(8n)>, Mc.Img.names(P, Mc.Img.names(f, acc)))),
        st.Fsz(e, st.Fsz(P, st.Fsz(f, n))),
        st.nlen.tm(e, Mc.Img.names(P, Mc.Img.names(f, acc))),
        st.Fsz.mono(e, List.length(&2, List<&2, Word(8n)>, Mc.Img.names(P, Mc.Img.names(f, acc))), st.Fsz(P, st.Fsz(f, n)), hpf))
      N.le_succ(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(e, Mc.Img.names(P, Mc.Img.names(f, acc)))), 1n+st.Fsz(e, st.Fsz(P, st.Fsz(f, n))),
        N.le_succ(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(e, Mc.Img.names(P, Mc.Img.names(f, acc)))), st.Fsz(e, st.Fsz(P, st.Fsz(f, n))), hepf))

def st.nlen.defs(ds: List<&2, Bk.Def>) ->
  N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.names.defs(ds)), st.Fl(ds, 0n)):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{_, _, +v, _}, +rest}:
      +h1 = st.nlen.tm(v, Mc.Img.names.defs(rest))
      +h2 = st.Fsz.mono(v, List.length(&2, List<&2, Word(8n)>, Mc.Img.names.defs(rest)), st.Fl(rest, 0n), st.nlen.defs(rest))
      N.le_trans(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(v, Mc.Img.names.defs(rest))),
        st.Fsz(v, List.length(&2, List<&2, Word(8n)>, Mc.Img.names.defs(rest))), st.Fsz(v, st.Fl(rest, 0n)), h1, h2)

# the known names come first: 17 of them (at an abstract tail, so that a use
# never evaluates the book's names)
def st.known.len(+ks: List<&2, List<&2, Word(8n)>>) ->
  {List.length(&2, List<&2, Word(8n)>, Mc.Img.known(ks)) == Nat.add(17n, List.length(&2, List<&2, Word(8n)>, ks)) : Nat}:
  {==}

def st.nlen.known(+ds: List<&2, Bk.Def>,
  hsm: N.Le(1n+List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), U32.to_nat(67108864))) ->
  N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(Mc.Img.names.defs(ds))), U32.to_nat(67108864)):
  +h1 = N.add_mono(17n, 307n, List.length(&2, List<&2, Word(8n)>, Mc.Img.names.defs(ds)), st.Fl(ds, 0n), Unit{}, st.nlen.defs(ds))
  +h2 = N.le_rw_r(Nat.add(17n, List.length(&2, List<&2, Word(8n)>, Mc.Img.names.defs(ds))),
    Nat.add(307n, st.Fl(ds, 0n)), List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)),
    Equal.sym(Nat, List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), Nat.add(307n, st.Fl(ds, 0n)), st.cells.len(ds)), h1)
  +h3 : N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(Mc.Img.names.defs(ds))), List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds))) =
    (%Equal.sym(Nat, List.length(&2, List<&2, Word(8n)>, Mc.Img.known(Mc.Img.names.defs(ds))),
        Nat.add(17n, List.length(&2, List<&2, Word(8n)>, Mc.Img.names.defs(ds))), st.known.len(Mc.Img.names.defs(ds))) :
       N.Le(_, List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)));
     h2)
  N.le_trans(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(Mc.Img.names.defs(ds))),
    List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), U32.to_nat(67108864), h3,
    N.weaken(List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), U32.to_nat(67108864), hsm))

# Stage 5: Var index bound from Book.read(p) == Some{ds} and Img.small(p, 0) == True{}

def st.vb.t(t: Bk.Term, a: Nat) -> Nat:
  match t:
    case Bk.Term.Var{i}:
      Nat.add(i, a)
    case Bk.Term.Ref{_}:
      a
    case Bk.Term.Ann{x, T}:
      st.vb.t(x, st.vb.t(T, a))
    case Bk.Term.Let{_, v, f}:
      st.vb.t(v, st.vb.t(f, a))
    case Bk.Term.Typ{q}:
      st.vb.t(q, a)
    case Bk.Term.Min{x, y}:
      st.vb.t(x, st.vb.t(y, a))
    case Bk.Term.All{_, A, B}:
      st.vb.t(A, st.vb.t(B, a))
    case Bk.Term.Lam{_, f}:
      st.vb.t(f, a)
    case Bk.Term.App{_, f, x}:
      st.vb.t(f, st.vb.t(x, a))
    case Bk.Term.Sig{_, A, B}:
      st.vb.t(A, st.vb.t(B, a))
    case Bk.Term.Tup{_, x, y}:
      st.vb.t(x, st.vb.t(y, a))
    case Bk.Term.Prj{h}:
      st.vb.t(h, a)
    case Bk.Term.Enu{_}:
      a
    case Bk.Term.Lab{_}:
      a
    case Bk.Term.Mat{_, h, m}:
      st.vb.t(h, st.vb.t(m, a))
    case Bk.Term.Efq{}:
      a
    case Bk.Term.Eql{x, y, T}:
      st.vb.t(x, st.vb.t(y, st.vb.t(T, a)))
    case Bk.Term.Rfl{}:
      a
    case Bk.Term.Rwt{e, P, f}:
      st.vb.t(e, st.vb.t(P, st.vb.t(f, a)))

def st.vb.def(d: Bk.Def, a: Nat) -> Nat:
  match d:
    case Bk.Def{_, T, v, _}:
      st.vb.t(T, st.vb.t(v, a))

def st.vb.d(ds: List<&2, Bk.Def>, a: Nat) -> Nat:
  match ds:
    case Nil{}:
      a
    case Con{d, rest}:
      st.vb.d(rest, st.vb.def(d, a))

def st.vb.i(it: Bk.Item, a: Nat) -> Nat:
  match it:
    case Bk.Item.quan{_}:
      a
    case Bk.Item.nat{i}:
      Nat.add(i, a)
    case Bk.Item.name{_}:
      a
    case Bk.Item.names{_}:
      a
    case Bk.Item.bool{_}:
      a
    case Bk.Item.term{t}:
      st.vb.t(t, a)
    case Bk.Item.def{d}:
      st.vb.def(d, a)
    case Bk.Item.defs{ds}:
      st.vb.d(ds, a)

def st.vb.s(st: List<&2, Bk.Item>, a: Nat) -> Nat:
  match st:
    case Nil{}:
      a
    case Con{it, rest}:
      st.vb.s(rest, st.vb.i(it, a))

def st.vb.m(st: Maybe<List<&2, Bk.Item>>) -> Nat:
  match st:
    case None{}:
      0n
    case Some{s}:
      st.vb.s(s, 0n)

def st.vb.add_sr(a: Nat, +b: Nat) -> {1n+Nat.add(a, b) == Nat.add(a, 1n+b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+ap:
      Equal.cong(Nat, Nat, z => 1n+z, 1n+Nat.add(ap, b), Nat.add(ap, 1n+b), st.vb.add_sr(ap, b))

def st.vb.t.succ(t: Bk.Term, +a: Nat) -> {1n+st.vb.t(t, a) == st.vb.t(t, 1n+a) : Nat}:
  match t:
    case Bk.Term.Var{+i}:
      st.vb.add_sr(i, a)
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      %st.vb.t.succ(T, a) : {1n+st.vb.t(x, st.vb.t(T, a)) == st.vb.t(x, _) : Nat}
      st.vb.t.succ(x, st.vb.t(T, a))
    case Bk.Term.Let{_, +v, +f}:
      %st.vb.t.succ(f, a) : {1n+st.vb.t(v, st.vb.t(f, a)) == st.vb.t(v, _) : Nat}
      st.vb.t.succ(v, st.vb.t(f, a))
    case Bk.Term.Typ{+q}:
      st.vb.t.succ(q, a)
    case Bk.Term.Min{+x, +y}:
      %st.vb.t.succ(y, a) : {1n+st.vb.t(x, st.vb.t(y, a)) == st.vb.t(x, _) : Nat}
      st.vb.t.succ(x, st.vb.t(y, a))
    case Bk.Term.All{_, +A, +B}:
      %st.vb.t.succ(B, a) : {1n+st.vb.t(A, st.vb.t(B, a)) == st.vb.t(A, _) : Nat}
      st.vb.t.succ(A, st.vb.t(B, a))
    case Bk.Term.Lam{_, +f}:
      st.vb.t.succ(f, a)
    case Bk.Term.App{_, +f, +x}:
      %st.vb.t.succ(x, a) : {1n+st.vb.t(f, st.vb.t(x, a)) == st.vb.t(f, _) : Nat}
      st.vb.t.succ(f, st.vb.t(x, a))
    case Bk.Term.Sig{_, +A, +B}:
      %st.vb.t.succ(B, a) : {1n+st.vb.t(A, st.vb.t(B, a)) == st.vb.t(A, _) : Nat}
      st.vb.t.succ(A, st.vb.t(B, a))
    case Bk.Term.Tup{_, +x, +y}:
      %st.vb.t.succ(y, a) : {1n+st.vb.t(x, st.vb.t(y, a)) == st.vb.t(x, _) : Nat}
      st.vb.t.succ(x, st.vb.t(y, a))
    case Bk.Term.Prj{+h}:
      st.vb.t.succ(h, a)
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +h, +m}:
      %st.vb.t.succ(m, a) : {1n+st.vb.t(h, st.vb.t(m, a)) == st.vb.t(h, _) : Nat}
      st.vb.t.succ(h, st.vb.t(m, a))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+x, +y, +T}:
      %st.vb.t.succ(T, a) : {1n+st.vb.t(x, st.vb.t(y, st.vb.t(T, a))) == st.vb.t(x, st.vb.t(y, _)) : Nat}
      %st.vb.t.succ(y, st.vb.t(T, a)) : {1n+st.vb.t(x, st.vb.t(y, st.vb.t(T, a))) == st.vb.t(x, _) : Nat}
      st.vb.t.succ(x, st.vb.t(y, st.vb.t(T, a)))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      %st.vb.t.succ(f, a) : {1n+st.vb.t(e, st.vb.t(P, st.vb.t(f, a))) == st.vb.t(e, st.vb.t(P, _)) : Nat}
      %st.vb.t.succ(P, st.vb.t(f, a)) : {1n+st.vb.t(e, st.vb.t(P, st.vb.t(f, a))) == st.vb.t(e, _) : Nat}
      st.vb.t.succ(e, st.vb.t(P, st.vb.t(f, a)))

def st.vb.def.succ(d: Bk.Def, +a: Nat) -> {1n+st.vb.def(d, a) == st.vb.def(d, 1n+a) : Nat}:
  match d:
    case Bk.Def{_, +T, +v, _}:
      %st.vb.t.succ(v, a) : {1n+st.vb.t(T, st.vb.t(v, a)) == st.vb.t(T, _) : Nat}
      st.vb.t.succ(T, st.vb.t(v, a))

def st.vb.d.succ(ds: List<&2, Bk.Def>, +a: Nat) -> {1n+st.vb.d(ds, a) == st.vb.d(ds, 1n+a) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      %st.vb.def.succ(d, a) : {1n+st.vb.d(rest, st.vb.def(d, a)) == st.vb.d(rest, _) : Nat}
      st.vb.d.succ(rest, st.vb.def(d, a))

def st.vb.i.succ(it: Bk.Item, +a: Nat) -> {1n+st.vb.i(it, a) == st.vb.i(it, 1n+a) : Nat}:
  match it:
    case Bk.Item.quan{_}:
      {==}
    case Bk.Item.nat{+i}:
      st.vb.add_sr(i, a)
    case Bk.Item.name{_}:
      {==}
    case Bk.Item.names{_}:
      {==}
    case Bk.Item.bool{_}:
      {==}
    case Bk.Item.term{+t}:
      st.vb.t.succ(t, a)
    case Bk.Item.def{+d}:
      st.vb.def.succ(d, a)
    case Bk.Item.defs{+ds}:
      st.vb.d.succ(ds, a)

def st.vb.s.succ(st: List<&2, Bk.Item>, +a: Nat) -> {st.vb.s(st, 1n+a) == 1n+st.vb.s(st, a) : Nat}:
  match st:
    case Nil{}:
      {==}
    case Con{+it, +rest}:
      %st.vb.i.succ(it, a) : {st.vb.s(rest, _) == 1n+st.vb.s(rest, st.vb.i(it, a)) : Nat}
      st.vb.s.succ(rest, st.vb.i(it, a))

def st.vb.t.ge(t: Bk.Term, +a: Nat) -> N.Le(a, st.vb.t(t, a)):
  match t:
    case Bk.Term.Var{+i}:
      N.add_mono(0n, i, a, a, N.le_zero(i), N.le_refl(a))
    case Bk.Term.Ref{_}:
      N.le_refl(a)
    case Bk.Term.Ann{+x, +T}:
      N.le_trans(a, st.vb.t(T, a), st.vb.t(x, st.vb.t(T, a)), st.vb.t.ge(T, a), st.vb.t.ge(x, st.vb.t(T, a)))
    case Bk.Term.Let{_, +v, +f}:
      N.le_trans(a, st.vb.t(f, a), st.vb.t(v, st.vb.t(f, a)), st.vb.t.ge(f, a), st.vb.t.ge(v, st.vb.t(f, a)))
    case Bk.Term.Typ{+q}:
      st.vb.t.ge(q, a)
    case Bk.Term.Min{+x, +y}:
      N.le_trans(a, st.vb.t(y, a), st.vb.t(x, st.vb.t(y, a)), st.vb.t.ge(y, a), st.vb.t.ge(x, st.vb.t(y, a)))
    case Bk.Term.All{_, +A, +B}:
      N.le_trans(a, st.vb.t(B, a), st.vb.t(A, st.vb.t(B, a)), st.vb.t.ge(B, a), st.vb.t.ge(A, st.vb.t(B, a)))
    case Bk.Term.Lam{_, +f}:
      st.vb.t.ge(f, a)
    case Bk.Term.App{_, +f, +x}:
      N.le_trans(a, st.vb.t(x, a), st.vb.t(f, st.vb.t(x, a)), st.vb.t.ge(x, a), st.vb.t.ge(f, st.vb.t(x, a)))
    case Bk.Term.Sig{_, +A, +B}:
      N.le_trans(a, st.vb.t(B, a), st.vb.t(A, st.vb.t(B, a)), st.vb.t.ge(B, a), st.vb.t.ge(A, st.vb.t(B, a)))
    case Bk.Term.Tup{_, +x, +y}:
      N.le_trans(a, st.vb.t(y, a), st.vb.t(x, st.vb.t(y, a)), st.vb.t.ge(y, a), st.vb.t.ge(x, st.vb.t(y, a)))
    case Bk.Term.Prj{+h}:
      st.vb.t.ge(h, a)
    case Bk.Term.Enu{_}:
      N.le_refl(a)
    case Bk.Term.Lab{_}:
      N.le_refl(a)
    case Bk.Term.Mat{_, +h, +m}:
      N.le_trans(a, st.vb.t(m, a), st.vb.t(h, st.vb.t(m, a)), st.vb.t.ge(m, a), st.vb.t.ge(h, st.vb.t(m, a)))
    case Bk.Term.Efq{}:
      N.le_refl(a)
    case Bk.Term.Eql{+x, +y, +T}:
      N.le_trans(a, st.vb.t(y, st.vb.t(T, a)), st.vb.t(x, st.vb.t(y, st.vb.t(T, a))),
        N.le_trans(a, st.vb.t(T, a), st.vb.t(y, st.vb.t(T, a)), st.vb.t.ge(T, a), st.vb.t.ge(y, st.vb.t(T, a))),
        st.vb.t.ge(x, st.vb.t(y, st.vb.t(T, a))))
    case Bk.Term.Rfl{}:
      N.le_refl(a)
    case Bk.Term.Rwt{+e, +P, +f}:
      N.le_trans(a, st.vb.t(P, st.vb.t(f, a)), st.vb.t(e, st.vb.t(P, st.vb.t(f, a))),
        N.le_trans(a, st.vb.t(f, a), st.vb.t(P, st.vb.t(f, a)), st.vb.t.ge(f, a), st.vb.t.ge(P, st.vb.t(f, a))),
        st.vb.t.ge(e, st.vb.t(P, st.vb.t(f, a))))

def st.vb.t.mono(t: Bk.Term, +a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(st.vb.t(t, a), st.vb.t(t, b)):
  match t:
    case Bk.Term.Var{+i}:
      N.add_mono(i, i, a, b, N.le_refl(i), h)
    case Bk.Term.Ref{_}:
      h
    case Bk.Term.Ann{+x, +T}:
      st.vb.t.mono(x, st.vb.t(T, a), st.vb.t(T, b), st.vb.t.mono(T, a, b, h))
    case Bk.Term.Let{_, +v, +f}:
      st.vb.t.mono(v, st.vb.t(f, a), st.vb.t(f, b), st.vb.t.mono(f, a, b, h))
    case Bk.Term.Typ{+q}:
      st.vb.t.mono(q, a, b, h)
    case Bk.Term.Min{+x, +y}:
      st.vb.t.mono(x, st.vb.t(y, a), st.vb.t(y, b), st.vb.t.mono(y, a, b, h))
    case Bk.Term.All{_, +A, +B}:
      st.vb.t.mono(A, st.vb.t(B, a), st.vb.t(B, b), st.vb.t.mono(B, a, b, h))
    case Bk.Term.Lam{_, +f}:
      st.vb.t.mono(f, a, b, h)
    case Bk.Term.App{_, +f, +x}:
      st.vb.t.mono(f, st.vb.t(x, a), st.vb.t(x, b), st.vb.t.mono(x, a, b, h))
    case Bk.Term.Sig{_, +A, +B}:
      st.vb.t.mono(A, st.vb.t(B, a), st.vb.t(B, b), st.vb.t.mono(B, a, b, h))
    case Bk.Term.Tup{_, +x, +y}:
      st.vb.t.mono(x, st.vb.t(y, a), st.vb.t(y, b), st.vb.t.mono(y, a, b, h))
    case Bk.Term.Prj{+h0}:
      st.vb.t.mono(h0, a, b, h)
    case Bk.Term.Enu{_}:
      h
    case Bk.Term.Lab{_}:
      h
    case Bk.Term.Mat{_, +h0, +m}:
      st.vb.t.mono(h0, st.vb.t(m, a), st.vb.t(m, b), st.vb.t.mono(m, a, b, h))
    case Bk.Term.Efq{}:
      h
    case Bk.Term.Eql{+x, +y, +T}:
      st.vb.t.mono(x, st.vb.t(y, st.vb.t(T, a)), st.vb.t(y, st.vb.t(T, b)),
        st.vb.t.mono(y, st.vb.t(T, a), st.vb.t(T, b), st.vb.t.mono(T, a, b, h)))
    case Bk.Term.Rfl{}:
      h
    case Bk.Term.Rwt{+e, +P, +f}:
      st.vb.t.mono(e, st.vb.t(P, st.vb.t(f, a)), st.vb.t(P, st.vb.t(f, b)),
        st.vb.t.mono(P, st.vb.t(f, a), st.vb.t(f, b), st.vb.t.mono(f, a, b, h)))

def st.vb.d.ge(ds: List<&2, Bk.Def>, +a: Nat) -> N.Le(a, st.vb.d(ds, a)):
  match ds:
    case Nil{}:
      N.le_refl(a)
    case Con{Bk.Def{_, +T, +v, _}, +rest}:
      N.le_trans(a, st.vb.t(T, st.vb.t(v, a)), st.vb.d(rest, st.vb.t(T, st.vb.t(v, a))),
        N.le_trans(a, st.vb.t(v, a), st.vb.t(T, st.vb.t(v, a)), st.vb.t.ge(v, a), st.vb.t.ge(T, st.vb.t(v, a))),
        st.vb.d.ge(rest, st.vb.t(T, st.vb.t(v, a))))

def st.vb.d.mono(ds: List<&2, Bk.Def>, +a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(st.vb.d(ds, a), st.vb.d(ds, b)):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{_, +T, +v, _}, +rest}:
      st.vb.d.mono(rest, st.vb.t(T, st.vb.t(v, a)), st.vb.t(T, st.vb.t(v, b)),
        st.vb.t.mono(T, st.vb.t(v, a), st.vb.t(v, b), st.vb.t.mono(v, a, b, h)))

# Each Book.read.* token increases st.vb.m by at most 1

def st.vb.succ.le(s0: List<&2, Bk.Item>) -> N.Le(st.vb.m(Bk.Book.read.succ(s0)), 1n+st.vb.s(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{+n}, +rest}:
      %st.vb.s.succ(rest, Nat.add(n, 0n)) : N.Le(st.vb.s(rest, 1n+Nat.add(n, 0n)), _)
      N.le_refl(st.vb.s(rest, 1n+Nat.add(n, 0n)))
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{_}, _}:
      Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def st.vb.byte.le(s0: List<&2, Bk.Item>, b: Word(8n)) -> N.Le(st.vb.m(Bk.Book.read.byte(s0, b)), 1n+st.vb.s(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, +rest}:
      PG.le_up(st.vb.s(rest, 0n))
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{_}, _}:
      Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def st.vb.names.le(s0: List<&2, Bk.Item>) -> N.Le(st.vb.m(Bk.Book.read.names(s0)), 1n+st.vb.s(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, +s1}:
      match s1:
        case Nil{}:
          Unit{}
        case Con{Bk.Item.quan{_}, _}:
          Unit{}
        case Con{Bk.Item.nat{_}, _}:
          Unit{}
        case Con{Bk.Item.name{_}, _}:
          Unit{}
        case Con{Bk.Item.names{_}, +rest}:
          PG.le_up(st.vb.s(rest, 0n))
        case Con{Bk.Item.bool{_}, _}:
          Unit{}
        case Con{Bk.Item.term{_}, _}:
          Unit{}
        case Con{Bk.Item.def{_}, _}:
          Unit{}
        case Con{Bk.Item.defs{_}, _}:
          Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{_}, _}:
      Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def st.vb.defs.le(s0: List<&2, Bk.Item>) -> N.Le(st.vb.m(Bk.Book.read.defs(s0)), 1n+st.vb.s(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{_}, _}:
      Unit{}
    case Con{Bk.Item.def{+d}, +s1}:
      match s1:
        case Nil{}:
          Unit{}
        case Con{Bk.Item.quan{_}, _}:
          Unit{}
        case Con{Bk.Item.nat{_}, _}:
          Unit{}
        case Con{Bk.Item.name{_}, _}:
          Unit{}
        case Con{Bk.Item.names{_}, _}:
          Unit{}
        case Con{Bk.Item.bool{_}, _}:
          Unit{}
        case Con{Bk.Item.term{_}, _}:
          Unit{}
        case Con{Bk.Item.def{_}, _}:
          Unit{}
        case Con{Bk.Item.defs{+ds}, +rest}:
          PG.le_up(st.vb.s(rest, st.vb.d(ds, st.vb.def(d, 0n))))
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def st.vb.def.le(s0: List<&2, Bk.Item>) -> N.Le(st.vb.m(Bk.Book.read.def(s0)), 1n+st.vb.s(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, +s1}:
      match s1:
        case Nil{}:
          Unit{}
        case Con{Bk.Item.quan{_}, _}:
          Unit{}
        case Con{Bk.Item.nat{_}, _}:
          Unit{}
        case Con{Bk.Item.name{_}, _}:
          Unit{}
        case Con{Bk.Item.names{_}, _}:
          Unit{}
        case Con{Bk.Item.bool{_}, _}:
          Unit{}
        case Con{Bk.Item.term{+v}, +s2}:
          match s2:
            case Nil{}:
              Unit{}
            case Con{Bk.Item.quan{_}, _}:
              Unit{}
            case Con{Bk.Item.nat{_}, _}:
              Unit{}
            case Con{Bk.Item.name{_}, _}:
              Unit{}
            case Con{Bk.Item.names{_}, _}:
              Unit{}
            case Con{Bk.Item.bool{_}, _}:
              Unit{}
            case Con{Bk.Item.term{+T}, +s3}:
              match s3:
                case Nil{}:
                  Unit{}
                case Con{Bk.Item.quan{_}, _}:
                  Unit{}
                case Con{Bk.Item.nat{_}, _}:
                  Unit{}
                case Con{Bk.Item.name{_}, +rest}:
                  PG.le_up(st.vb.s(rest, st.vb.t(T, st.vb.t(v, 0n))))
                case Con{Bk.Item.names{_}, _}:
                  Unit{}
                case Con{Bk.Item.bool{_}, _}:
                  Unit{}
                case Con{Bk.Item.term{_}, _}:
                  Unit{}
                case Con{Bk.Item.def{_}, _}:
                  Unit{}
                case Con{Bk.Item.defs{_}, _}:
                  Unit{}
            case Con{Bk.Item.def{_}, _}:
              Unit{}
            case Con{Bk.Item.defs{_}, _}:
              Unit{}
        case Con{Bk.Item.def{_}, _}:
          Unit{}
        case Con{Bk.Item.defs{_}, _}:
          Unit{}
    case Con{Bk.Item.term{_}, _}:
      Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def st.vb.var.le(s0: List<&2, Bk.Item>) -> N.Le(st.vb.m(Bk.Book.read.var(s0)), 1n+st.vb.s(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{+i}, +rest}:
      PG.le_up(st.vb.s(rest, Nat.add(i, 0n)))
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{_}, _}:
      Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def st.vb.ref.le(s0: List<&2, Bk.Item>) -> N.Le(st.vb.m(Bk.Book.read.ref(s0)), 1n+st.vb.s(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, +rest}:
      PG.le_up(st.vb.s(rest, 0n))
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{_}, _}:
      Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def st.vb.ann.le(s0: List<&2, Bk.Item>) -> N.Le(st.vb.m(Bk.Book.read.ann(s0)), 1n+st.vb.s(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{+T}, +s1}:
      match s1:
        case Nil{}:
          Unit{}
        case Con{Bk.Item.quan{_}, _}:
          Unit{}
        case Con{Bk.Item.nat{_}, _}:
          Unit{}
        case Con{Bk.Item.name{_}, _}:
          Unit{}
        case Con{Bk.Item.names{_}, _}:
          Unit{}
        case Con{Bk.Item.bool{_}, _}:
          Unit{}
        case Con{Bk.Item.term{+x}, +rest}:
          PG.le_up(st.vb.s(rest, st.vb.t(x, st.vb.t(T, 0n))))
        case Con{Bk.Item.def{_}, _}:
          Unit{}
        case Con{Bk.Item.defs{_}, _}:
          Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def st.vb.let.le(s0: List<&2, Bk.Item>) -> N.Le(st.vb.m(Bk.Book.read.let(s0)), 1n+st.vb.s(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{+f}, +s1}:
      match s1:
        case Nil{}:
          Unit{}
        case Con{Bk.Item.quan{_}, _}:
          Unit{}
        case Con{Bk.Item.nat{_}, _}:
          Unit{}
        case Con{Bk.Item.name{_}, _}:
          Unit{}
        case Con{Bk.Item.names{_}, _}:
          Unit{}
        case Con{Bk.Item.bool{_}, _}:
          Unit{}
        case Con{Bk.Item.term{+v}, +s2}:
          match s2:
            case Nil{}:
              Unit{}
            case Con{Bk.Item.quan{_}, +rest}:
              PG.le_up(st.vb.s(rest, st.vb.t(v, st.vb.t(f, 0n))))
            case Con{Bk.Item.nat{_}, _}:
              Unit{}
            case Con{Bk.Item.name{_}, _}:
              Unit{}
            case Con{Bk.Item.names{_}, _}:
              Unit{}
            case Con{Bk.Item.bool{_}, _}:
              Unit{}
            case Con{Bk.Item.term{_}, _}:
              Unit{}
            case Con{Bk.Item.def{_}, _}:
              Unit{}
            case Con{Bk.Item.defs{_}, _}:
              Unit{}
        case Con{Bk.Item.def{_}, _}:
          Unit{}
        case Con{Bk.Item.defs{_}, _}:
          Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def st.vb.typ.le(s0: List<&2, Bk.Item>) -> N.Le(st.vb.m(Bk.Book.read.typ(s0)), 1n+st.vb.s(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{+q}, +rest}:
      PG.le_up(st.vb.s(rest, st.vb.t(q, 0n)))
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def st.vb.min.le(s0: List<&2, Bk.Item>) -> N.Le(st.vb.m(Bk.Book.read.min(s0)), 1n+st.vb.s(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{+b}, +s1}:
      match s1:
        case Nil{}:
          Unit{}
        case Con{Bk.Item.quan{_}, _}:
          Unit{}
        case Con{Bk.Item.nat{_}, _}:
          Unit{}
        case Con{Bk.Item.name{_}, _}:
          Unit{}
        case Con{Bk.Item.names{_}, _}:
          Unit{}
        case Con{Bk.Item.bool{_}, _}:
          Unit{}
        case Con{Bk.Item.term{+a}, +rest}:
          PG.le_up(st.vb.s(rest, st.vb.t(a, st.vb.t(b, 0n))))
        case Con{Bk.Item.def{_}, _}:
          Unit{}
        case Con{Bk.Item.defs{_}, _}:
          Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def st.vb.all.le(s0: List<&2, Bk.Item>) -> N.Le(st.vb.m(Bk.Book.read.all(s0)), 1n+st.vb.s(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{+B}, +s1}:
      match s1:
        case Nil{}:
          Unit{}
        case Con{Bk.Item.quan{_}, _}:
          Unit{}
        case Con{Bk.Item.nat{_}, _}:
          Unit{}
        case Con{Bk.Item.name{_}, _}:
          Unit{}
        case Con{Bk.Item.names{_}, _}:
          Unit{}
        case Con{Bk.Item.bool{_}, _}:
          Unit{}
        case Con{Bk.Item.term{+A}, +s2}:
          match s2:
            case Nil{}:
              Unit{}
            case Con{Bk.Item.quan{_}, +rest}:
              PG.le_up(st.vb.s(rest, st.vb.t(A, st.vb.t(B, 0n))))
            case Con{Bk.Item.nat{_}, _}:
              Unit{}
            case Con{Bk.Item.name{_}, _}:
              Unit{}
            case Con{Bk.Item.names{_}, _}:
              Unit{}
            case Con{Bk.Item.bool{_}, _}:
              Unit{}
            case Con{Bk.Item.term{_}, _}:
              Unit{}
            case Con{Bk.Item.def{_}, _}:
              Unit{}
            case Con{Bk.Item.defs{_}, _}:
              Unit{}
        case Con{Bk.Item.def{_}, _}:
          Unit{}
        case Con{Bk.Item.defs{_}, _}:
          Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def st.vb.lam.le(s0: List<&2, Bk.Item>) -> N.Le(st.vb.m(Bk.Book.read.lam(s0)), 1n+st.vb.s(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{+f}, +s1}:
      match s1:
        case Nil{}:
          Unit{}
        case Con{Bk.Item.quan{_}, +rest}:
          PG.le_up(st.vb.s(rest, st.vb.t(f, 0n)))
        case Con{Bk.Item.nat{_}, _}:
          Unit{}
        case Con{Bk.Item.name{_}, _}:
          Unit{}
        case Con{Bk.Item.names{_}, _}:
          Unit{}
        case Con{Bk.Item.bool{_}, _}:
          Unit{}
        case Con{Bk.Item.term{_}, _}:
          Unit{}
        case Con{Bk.Item.def{_}, _}:
          Unit{}
        case Con{Bk.Item.defs{_}, _}:
          Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def st.vb.app.le(s0: List<&2, Bk.Item>) -> N.Le(st.vb.m(Bk.Book.read.app(s0)), 1n+st.vb.s(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{+x}, +s1}:
      match s1:
        case Nil{}:
          Unit{}
        case Con{Bk.Item.quan{_}, _}:
          Unit{}
        case Con{Bk.Item.nat{_}, _}:
          Unit{}
        case Con{Bk.Item.name{_}, _}:
          Unit{}
        case Con{Bk.Item.names{_}, _}:
          Unit{}
        case Con{Bk.Item.bool{_}, _}:
          Unit{}
        case Con{Bk.Item.term{+f}, +s2}:
          match s2:
            case Nil{}:
              Unit{}
            case Con{Bk.Item.quan{_}, +rest}:
              PG.le_up(st.vb.s(rest, st.vb.t(f, st.vb.t(x, 0n))))
            case Con{Bk.Item.nat{_}, _}:
              Unit{}
            case Con{Bk.Item.name{_}, _}:
              Unit{}
            case Con{Bk.Item.names{_}, _}:
              Unit{}
            case Con{Bk.Item.bool{_}, _}:
              Unit{}
            case Con{Bk.Item.term{_}, _}:
              Unit{}
            case Con{Bk.Item.def{_}, _}:
              Unit{}
            case Con{Bk.Item.defs{_}, _}:
              Unit{}
        case Con{Bk.Item.def{_}, _}:
          Unit{}
        case Con{Bk.Item.defs{_}, _}:
          Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def st.vb.sig.le(s0: List<&2, Bk.Item>) -> N.Le(st.vb.m(Bk.Book.read.sig(s0)), 1n+st.vb.s(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{+B}, +s1}:
      match s1:
        case Nil{}:
          Unit{}
        case Con{Bk.Item.quan{_}, _}:
          Unit{}
        case Con{Bk.Item.nat{_}, _}:
          Unit{}
        case Con{Bk.Item.name{_}, _}:
          Unit{}
        case Con{Bk.Item.names{_}, _}:
          Unit{}
        case Con{Bk.Item.bool{_}, _}:
          Unit{}
        case Con{Bk.Item.term{+A}, +s2}:
          match s2:
            case Nil{}:
              Unit{}
            case Con{Bk.Item.quan{_}, +rest}:
              PG.le_up(st.vb.s(rest, st.vb.t(A, st.vb.t(B, 0n))))
            case Con{Bk.Item.nat{_}, _}:
              Unit{}
            case Con{Bk.Item.name{_}, _}:
              Unit{}
            case Con{Bk.Item.names{_}, _}:
              Unit{}
            case Con{Bk.Item.bool{_}, _}:
              Unit{}
            case Con{Bk.Item.term{_}, _}:
              Unit{}
            case Con{Bk.Item.def{_}, _}:
              Unit{}
            case Con{Bk.Item.defs{_}, _}:
              Unit{}
        case Con{Bk.Item.def{_}, _}:
          Unit{}
        case Con{Bk.Item.defs{_}, _}:
          Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def st.vb.tup.le(s0: List<&2, Bk.Item>) -> N.Le(st.vb.m(Bk.Book.read.tup(s0)), 1n+st.vb.s(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{+b}, +s1}:
      match s1:
        case Nil{}:
          Unit{}
        case Con{Bk.Item.quan{_}, _}:
          Unit{}
        case Con{Bk.Item.nat{_}, _}:
          Unit{}
        case Con{Bk.Item.name{_}, _}:
          Unit{}
        case Con{Bk.Item.names{_}, _}:
          Unit{}
        case Con{Bk.Item.bool{_}, _}:
          Unit{}
        case Con{Bk.Item.term{+a}, +s2}:
          match s2:
            case Nil{}:
              Unit{}
            case Con{Bk.Item.quan{_}, +rest}:
              PG.le_up(st.vb.s(rest, st.vb.t(a, st.vb.t(b, 0n))))
            case Con{Bk.Item.nat{_}, _}:
              Unit{}
            case Con{Bk.Item.name{_}, _}:
              Unit{}
            case Con{Bk.Item.names{_}, _}:
              Unit{}
            case Con{Bk.Item.bool{_}, _}:
              Unit{}
            case Con{Bk.Item.term{_}, _}:
              Unit{}
            case Con{Bk.Item.def{_}, _}:
              Unit{}
            case Con{Bk.Item.defs{_}, _}:
              Unit{}
        case Con{Bk.Item.def{_}, _}:
          Unit{}
        case Con{Bk.Item.defs{_}, _}:
          Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def st.vb.prj.le(s0: List<&2, Bk.Item>) -> N.Le(st.vb.m(Bk.Book.read.prj(s0)), 1n+st.vb.s(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{+h}, +rest}:
      PG.le_up(st.vb.s(rest, st.vb.t(h, 0n)))
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def st.vb.enu.le(s0: List<&2, Bk.Item>) -> N.Le(st.vb.m(Bk.Book.read.enu(s0)), 1n+st.vb.s(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, +rest}:
      PG.le_up(st.vb.s(rest, 0n))
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{_}, _}:
      Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def st.vb.lab.le(s0: List<&2, Bk.Item>) -> N.Le(st.vb.m(Bk.Book.read.lab(s0)), 1n+st.vb.s(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, +rest}:
      PG.le_up(st.vb.s(rest, 0n))
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{_}, _}:
      Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def st.vb.mat.le(s0: List<&2, Bk.Item>) -> N.Le(st.vb.m(Bk.Book.read.mat(s0)), 1n+st.vb.s(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{+m}, +s1}:
      match s1:
        case Nil{}:
          Unit{}
        case Con{Bk.Item.quan{_}, _}:
          Unit{}
        case Con{Bk.Item.nat{_}, _}:
          Unit{}
        case Con{Bk.Item.name{_}, _}:
          Unit{}
        case Con{Bk.Item.names{_}, _}:
          Unit{}
        case Con{Bk.Item.bool{_}, _}:
          Unit{}
        case Con{Bk.Item.term{+h}, +s2}:
          match s2:
            case Nil{}:
              Unit{}
            case Con{Bk.Item.quan{_}, _}:
              Unit{}
            case Con{Bk.Item.nat{_}, _}:
              Unit{}
            case Con{Bk.Item.name{_}, +rest}:
              PG.le_up(st.vb.s(rest, st.vb.t(h, st.vb.t(m, 0n))))
            case Con{Bk.Item.names{_}, _}:
              Unit{}
            case Con{Bk.Item.bool{_}, _}:
              Unit{}
            case Con{Bk.Item.term{_}, _}:
              Unit{}
            case Con{Bk.Item.def{_}, _}:
              Unit{}
            case Con{Bk.Item.defs{_}, _}:
              Unit{}
        case Con{Bk.Item.def{_}, _}:
          Unit{}
        case Con{Bk.Item.defs{_}, _}:
          Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def st.vb.eql.le(s0: List<&2, Bk.Item>) -> N.Le(st.vb.m(Bk.Book.read.eql(s0)), 1n+st.vb.s(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{+T}, +s1}:
      match s1:
        case Nil{}:
          Unit{}
        case Con{Bk.Item.quan{_}, _}:
          Unit{}
        case Con{Bk.Item.nat{_}, _}:
          Unit{}
        case Con{Bk.Item.name{_}, _}:
          Unit{}
        case Con{Bk.Item.names{_}, _}:
          Unit{}
        case Con{Bk.Item.bool{_}, _}:
          Unit{}
        case Con{Bk.Item.term{+b}, +s2}:
          match s2:
            case Nil{}:
              Unit{}
            case Con{Bk.Item.quan{_}, _}:
              Unit{}
            case Con{Bk.Item.nat{_}, _}:
              Unit{}
            case Con{Bk.Item.name{_}, _}:
              Unit{}
            case Con{Bk.Item.names{_}, _}:
              Unit{}
            case Con{Bk.Item.bool{_}, _}:
              Unit{}
            case Con{Bk.Item.term{+a}, +rest}:
              PG.le_up(st.vb.s(rest, st.vb.t(a, st.vb.t(b, st.vb.t(T, 0n)))))
            case Con{Bk.Item.def{_}, _}:
              Unit{}
            case Con{Bk.Item.defs{_}, _}:
              Unit{}
        case Con{Bk.Item.def{_}, _}:
          Unit{}
        case Con{Bk.Item.defs{_}, _}:
          Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def st.vb.rwt.le(s0: List<&2, Bk.Item>) -> N.Le(st.vb.m(Bk.Book.read.rwt(s0)), 1n+st.vb.s(s0, 0n)):
  match s0:
    case Nil{}:
      Unit{}
    case Con{Bk.Item.quan{_}, _}:
      Unit{}
    case Con{Bk.Item.nat{_}, _}:
      Unit{}
    case Con{Bk.Item.name{_}, _}:
      Unit{}
    case Con{Bk.Item.names{_}, _}:
      Unit{}
    case Con{Bk.Item.bool{_}, _}:
      Unit{}
    case Con{Bk.Item.term{+f}, +s1}:
      match s1:
        case Nil{}:
          Unit{}
        case Con{Bk.Item.quan{_}, _}:
          Unit{}
        case Con{Bk.Item.nat{_}, _}:
          Unit{}
        case Con{Bk.Item.name{_}, _}:
          Unit{}
        case Con{Bk.Item.names{_}, _}:
          Unit{}
        case Con{Bk.Item.bool{_}, _}:
          Unit{}
        case Con{Bk.Item.term{+P}, +s2}:
          match s2:
            case Nil{}:
              Unit{}
            case Con{Bk.Item.quan{_}, _}:
              Unit{}
            case Con{Bk.Item.nat{_}, _}:
              Unit{}
            case Con{Bk.Item.name{_}, _}:
              Unit{}
            case Con{Bk.Item.names{_}, _}:
              Unit{}
            case Con{Bk.Item.bool{_}, _}:
              Unit{}
            case Con{Bk.Item.term{+e}, +rest}:
              PG.le_up(st.vb.s(rest, st.vb.t(e, st.vb.t(P, st.vb.t(f, 0n)))))
            case Con{Bk.Item.def{_}, _}:
              Unit{}
            case Con{Bk.Item.defs{_}, _}:
              Unit{}
        case Con{Bk.Item.def{_}, _}:
          Unit{}
        case Con{Bk.Item.defs{_}, _}:
          Unit{}
    case Con{Bk.Item.def{_}, _}:
      Unit{}
    case Con{Bk.Item.defs{_}, _}:
      Unit{}

def st.vb.token32.le(n: Nat, +st: List<&2, Bk.Item>) -> N.Le(st.vb.m(Bk.Book.read.token32(n, st)), 1n+st.vb.s(st, 0n)):
  match n:
    case 0n:
      st.vb.rwt.le(st)
    case 1n+_:
      Unit{}

def st.vb.token24.le(n: Nat, +st: List<&2, Bk.Item>) -> N.Le(st.vb.m(Bk.Book.read.token24(n, st)), 1n+st.vb.s(st, 0n)):
  match n:
    case 0n:
      st.vb.tup.le(st)
    case 1n:
      st.vb.prj.le(st)
    case 2n:
      st.vb.enu.le(st)
    case 3n:
      st.vb.lab.le(st)
    case 4n:
      st.vb.mat.le(st)
    case 5n:
      PG.le_up(st.vb.s(st, 0n))
    case 6n:
      st.vb.eql.le(st)
    case 7n:
      PG.le_up(st.vb.s(st, 0n))
    case 8n+p:
      st.vb.token32.le(p, st)

def st.vb.token16.le(n: Nat, +st: List<&2, Bk.Item>) -> N.Le(st.vb.m(Bk.Book.read.token16(n, st)), 1n+st.vb.s(st, 0n)):
  match n:
    case 0n:
      st.vb.ann.le(st)
    case 1n:
      st.vb.let.le(st)
    case 2n:
      st.vb.typ.le(st)
    case 3n:
      st.vb.min.le(st)
    case 4n:
      st.vb.all.le(st)
    case 5n:
      st.vb.lam.le(st)
    case 6n:
      st.vb.app.le(st)
    case 7n:
      st.vb.sig.le(st)
    case 8n+p:
      st.vb.token24.le(p, st)

def st.vb.token8.le(n: Nat, +st: List<&2, Bk.Item>) -> N.Le(st.vb.m(Bk.Book.read.token8(n, st)), 1n+st.vb.s(st, 0n)):
  match n:
    case 0n:
      st.vb.names.le(st)
    case 1n:
      PG.le_up(st.vb.s(st, 0n))
    case 2n:
      PG.le_up(st.vb.s(st, 0n))
    case 3n:
      PG.le_up(st.vb.s(st, 0n))
    case 4n:
      st.vb.defs.le(st)
    case 5n:
      st.vb.def.le(st)
    case 6n:
      st.vb.var.le(st)
    case 7n:
      st.vb.ref.le(st)
    case 8n+p:
      st.vb.token16.le(p, st)

def st.vb.token.le(n: Nat, +st: List<&2, Bk.Item>, b: Word(8n)) -> N.Le(st.vb.m(Bk.Book.read.token(n, st, b)), 1n+st.vb.s(st, 0n)):
  match n:
    case 0n:
      PG.le_up(st.vb.s(st, 0n))
    case 1n:
      PG.le_up(st.vb.s(st, 0n))
    case 2n:
      PG.le_up(st.vb.s(st, 0n))
    case 3n:
      PG.le_up(st.vb.s(st, 0n))
    case 4n:
      st.vb.succ.le(st)
    case 5n:
      PG.le_up(st.vb.s(st, 0n))
    case 6n:
      st.vb.byte.le(st, b)
    case 7n:
      PG.le_up(st.vb.s(st, 0n))
    case 8n+p:
      st.vb.token8.le(p, st)

def st.vb.vd(m: Maybe<List<&2, Bk.Def>>) -> Nat:
  match m:
    case None{}:
      0n
    case Some{ds}:
      st.vb.d(ds, 0n)

def st.vb.done.le(st: Maybe<List<&2, Bk.Item>>, +ds: List<&2, Bk.Def>,
  e: {Bk.Book.read.done(st) == Some{ds} : Maybe<List<&2, Bk.Def>>}) ->
  N.Le(st.vb.d(ds, 0n), Nat.add(st.vb.m(st), 0n)):
  match st:
    case None{}:
      Empty.absurd(N.Le(st.vb.d(ds, 0n), Nat.add(st.vb.m(st), 0n)), PG.none_ne_some(ds, e))
    case Some{s}:
      match s:
        case Nil{}:
          Empty.absurd(N.Le(st.vb.d(ds, 0n), Nat.add(st.vb.m(st), 0n)), PG.none_ne_some(ds, e))
        case Con{Bk.Item.quan{_}, _}:
          Empty.absurd(N.Le(st.vb.d(ds, 0n), Nat.add(st.vb.m(st), 0n)), PG.none_ne_some(ds, e))
        case Con{Bk.Item.nat{_}, _}:
          Empty.absurd(N.Le(st.vb.d(ds, 0n), Nat.add(st.vb.m(st), 0n)), PG.none_ne_some(ds, e))
        case Con{Bk.Item.name{_}, _}:
          Empty.absurd(N.Le(st.vb.d(ds, 0n), Nat.add(st.vb.m(st), 0n)), PG.none_ne_some(ds, e))
        case Con{Bk.Item.names{_}, _}:
          Empty.absurd(N.Le(st.vb.d(ds, 0n), Nat.add(st.vb.m(st), 0n)), PG.none_ne_some(ds, e))
        case Con{Bk.Item.bool{_}, _}:
          Empty.absurd(N.Le(st.vb.d(ds, 0n), Nat.add(st.vb.m(st), 0n)), PG.none_ne_some(ds, e))
        case Con{Bk.Item.term{_}, _}:
          Empty.absurd(N.Le(st.vb.d(ds, 0n), Nat.add(st.vb.m(st), 0n)), PG.none_ne_some(ds, e))
        case Con{Bk.Item.def{_}, _}:
          Empty.absurd(N.Le(st.vb.d(ds, 0n), Nat.add(st.vb.m(st), 0n)), PG.none_ne_some(ds, e))
        case Con{Bk.Item.defs{+ds0}, t}:
          match t:
            case Nil{}:
              %e : N.Le(st.vb.vd(_), Nat.add(st.vb.d(ds0, 0n), 0n))
              N.le_add_r(st.vb.d(ds0, 0n), 0n)
            case Con{_, _}:
              Empty.absurd(N.Le(st.vb.d(ds, 0n), Nat.add(st.vb.m(st), 0n)), PG.none_ne_some(ds, e))

def st.vb.go.le(xs: List<&2, Word(8n)>, st: Maybe<List<&2, Bk.Item>>, +ds: List<&2, Bk.Def>,
  e: {Bk.Book.read.go(xs, st) == Some{ds} : Maybe<List<&2, Bk.Def>>}) ->
  N.Le(st.vb.d(ds, 0n), Nat.add(st.vb.m(st), List.length(&2, Word(8n), xs))):
  match xs:
    case Nil{}:
      st.vb.done.le(st, ds, e)
    case Con{_, Nil{}}:
      Empty.absurd(N.Le(st.vb.d(ds, 0n), Nat.add(st.vb.m(st), 1n)), PG.none_ne_some(ds, e))
    case Con{+tag, Con{+b, +rest}}:
      match st:
        case None{}:
          +l = List.length(&2, Word(8n), rest)
          +w = st.vb.d(ds, 0n)
          N.le_succ(w, 1n+l, N.le_succ(w, l, st.vb.go.le(rest, None{}, ds, e)))
        case Some{+s}:
          +w1 = st.vb.m(Bk.Book.read.token(Word.to_nat(8n, tag), s, b))
          +w0 = st.vb.s(s, 0n)
          +l = List.length(&2, Word(8n), rest)
          +ih = st.vb.go.le(rest, Bk.Book.read.token(Word.to_nat(8n, tag), s, b), ds, e)
          +hs = st.vb.token.le(Word.to_nat(8n, tag), s, b)
          +h1 = N.le_trans(st.vb.d(ds, 0n), Nat.add(w1, l), 1n+Nat.add(w0, l), ih,
            N.add_mono(w1, 1n+w0, l, l, hs, N.le_refl(l)))
          +h2 = N.le_succ(st.vb.d(ds, 0n), 1n+Nat.add(w0, l), h1)
          N.le_rw_r(st.vb.d(ds, 0n), 2n+Nat.add(w0, l), Nat.add(w0, 2n+l), PG.add_two(w0, l), h2)

def st.vb.read(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == True{} : Bool}) ->
  N.Le(st.vb.d(ds, 0n), U32.to_nat(67108863)):
  +l = List.length(&2, Word(8n), p)
  +h0 = PG.small.le(p, 0, 67108863, {==}, PG.le_zero_u32(67108863), small)
  +h1 = N.le_rw_l(Nat.add(U32.to_nat(0), l), l, U32.to_nat(67108863), N.zero_add(l), h0)
  N.le_trans(st.vb.d(ds, 0n), l, U32.to_nat(67108863),
    st.vb.go.le(p, Some{Nil{}}, ds, rd), h1)

def st.vb.l2(+a: Bk.Term, +b: Bk.Term, +B: Nat, h: N.Le(st.vb.t(a, st.vb.t(b, 0n)), B)) -> N.Le(st.vb.t(a, 0n), B):
  N.le_trans(st.vb.t(a, 0n), st.vb.t(a, st.vb.t(b, 0n)), B, st.vb.t.mono(a, 0n, st.vb.t(b, 0n), N.le_zero(st.vb.t(b, 0n))), h)

def st.vb.r2(+a: Bk.Term, +b: Bk.Term, +B: Nat, h: N.Le(st.vb.t(a, st.vb.t(b, 0n)), B)) -> N.Le(st.vb.t(b, 0n), B):
  N.le_trans(st.vb.t(b, 0n), st.vb.t(a, st.vb.t(b, 0n)), B, st.vb.t.ge(a, st.vb.t(b, 0n)), h)

def st.vb.l3(+a: Bk.Term, +b: Bk.Term, +c: Bk.Term, +B: Nat, h: N.Le(st.vb.t(a, st.vb.t(b, st.vb.t(c, 0n))), B)) -> N.Le(st.vb.t(a, 0n), B):
  N.le_trans(st.vb.t(a, 0n), st.vb.t(a, st.vb.t(b, st.vb.t(c, 0n))), B,
    st.vb.t.mono(a, 0n, st.vb.t(b, st.vb.t(c, 0n)), N.le_zero(st.vb.t(b, st.vb.t(c, 0n)))), h)

def st.vb.m3(+a: Bk.Term, +b: Bk.Term, +c: Bk.Term, +B: Nat, h: N.Le(st.vb.t(a, st.vb.t(b, st.vb.t(c, 0n))), B)) -> N.Le(st.vb.t(b, 0n), B):
  st.vb.l2(b, c, B, N.le_trans(st.vb.t(b, st.vb.t(c, 0n)), st.vb.t(a, st.vb.t(b, st.vb.t(c, 0n))), B,
    st.vb.t.ge(a, st.vb.t(b, st.vb.t(c, 0n))), h))

def st.vb.r3(+a: Bk.Term, +b: Bk.Term, +c: Bk.Term, +B: Nat, h: N.Le(st.vb.t(a, st.vb.t(b, st.vb.t(c, 0n))), B)) -> N.Le(st.vb.t(c, 0n), B):
  st.vb.r2(b, c, B, N.le_trans(st.vb.t(b, st.vb.t(c, 0n)), st.vb.t(a, st.vb.t(b, st.vb.t(c, 0n))), B,
    st.vb.t.ge(a, st.vb.t(b, st.vb.t(c, 0n))), h))

def st.vb.def.v(+k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: List<&2, Bk.Def>, +B: Nat,
  h: N.Le(st.vb.d(Con{Bk.Def{k, T, v, o}, rest}, 0n), B)) -> N.Le(st.vb.t(v, 0n), B):
  +htv = N.le_trans(st.vb.t(T, st.vb.t(v, 0n)), st.vb.d(rest, st.vb.t(T, st.vb.t(v, 0n))), B,
    st.vb.d.ge(rest, st.vb.t(T, st.vb.t(v, 0n))), h)
  N.le_trans(st.vb.t(v, 0n), st.vb.t(T, st.vb.t(v, 0n)), B, st.vb.t.ge(T, st.vb.t(v, 0n)), htv)

def st.vb.def.r(+k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: List<&2, Bk.Def>, +B: Nat,
  h: N.Le(st.vb.d(Con{Bk.Def{k, T, v, o}, rest}, 0n), B)) -> N.Le(st.vb.d(rest, 0n), B):
  N.le_trans(st.vb.d(rest, 0n), st.vb.d(rest, st.vb.t(T, st.vb.t(v, 0n))), B,
    st.vb.d.mono(rest, 0n, st.vb.t(T, st.vb.t(v, 0n)), N.le_zero(st.vb.t(T, st.vb.t(v, 0n)))), h)

def st.vb.var(+i: Nat, +M: U32, h: N.Le(st.vb.t(Bk.Term.Var{i}, 0n), U32.to_nat(M))) ->
  {U32.to_nat(U32.from_nat(i)) == i : Nat}:
  MO.tofrom(i, M, N.le_rw_l(Nat.add(i, 0n), i, U32.to_nat(M), N.add_zero(i), h))

def st.p2.fst(-A: Data, -B: Data, p: st.P2(A, B)) -> A:
  (a, _) = p
  a

def st.p2.snd(-A: Data, -B: Data, p: st.P2(A, B)) -> B:
  (_, b) = p
  b

def st.nm.ev(+ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +M: U32,
  hlen: N.Le(List.length(&2, List<&2, Word(8n)>, ks), U32.to_nat(M)),
  +h: {st.tr.first(ks, k) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Hp.V.name(ks, Mc.Img.trie.find(Mc.Img.ids(ks, 0, Mc.Img.Trie.none{}), k)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}:
  st.p2.fst(
    {Hp.V.name(ks, Mc.Img.trie.find(Mc.Img.ids(ks, 0, Mc.Img.Trie.none{}), k)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>},
    {Mc.Img.trie.find(Mc.Img.ids(ks, 0, Mc.Img.Trie.none{}), k) == Mc.Img.id(ks, k, 0) : U32},
    st.nm.find(ks, k, M, hlen, h))

def st.nm.ei(+ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +M: U32,
  hlen: N.Le(List.length(&2, List<&2, Word(8n)>, ks), U32.to_nat(M)),
  +h: {st.tr.first(ks, k) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Mc.Img.trie.find(Mc.Img.ids(ks, 0, Mc.Img.Trie.none{}), k) == Mc.Img.id(ks, k, 0) : U32}:
  st.p2.snd(
    {Hp.V.name(ks, Mc.Img.trie.find(Mc.Img.ids(ks, 0, Mc.Img.Trie.none{}), k)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>},
    {Mc.Img.trie.find(Mc.Img.ids(ks, 0, Mc.Img.Trie.none{}), k) == Mc.Img.id(ks, k, 0) : U32},
    st.nm.find(ks, k, M, hlen, h))

# Stage 6: Img.fold soundness, body terms (st.go.ok), bodies (st.bodies) and I.img.start

def st.ids(+ds: List<&2, Bk.Def>) -> Mc.Img.Trie:
  Mc.Img.ids(Mc.Img.known(Mc.Img.names.defs(ds)), 0, Mc.Img.Trie.none{})

def st.refs(+ds: List<&2, Bk.Def>) -> Mc.Img.Trie:
  Mc.Img.refs(Mc.Img.defs(ds, Mc.I.book()), Mc.Img.Trie.none{})

def st.prims(+ds: List<&2, Bk.Def>) -> Mc.Img.Trie:
  Mc.Img.prims(ds, st.refs(ds))

def st.nat.eq_refl(n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      st.nat.eq_refl(p)

def st.fits.mk(+tg: U32, +q: U32, +fl: U32, +fv: U32,
  ht: {U32.is_lt(tg, 64) == True{} : Bool}, hq: {U32.is_lt(q, 4) == True{} : Bool},
  hfl: {U32.is_eq(U32.and(fl, 4294959359), 0) == True{} : Bool},
  hfv: {U32.is_lt(fv, 524288) == True{} : Bool}) -> {Hs.Hd.fits(tg, q, fl, fv) == True{} : Bool}:
  img.bool.and4_i(U32.is_lt(tg, 64), U32.is_lt(q, 4), U32.is_eq(U32.and(fl, 4294959359), 0), U32.is_lt(fv, 524288),
    ht, hq, hfl, hfv)

def st.in.book(+x: Hp.Cx, +c: U32, h308: N.Le(308n, U32.to_nat(c)),
  hle: {U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool}) -> {Hp.ImgOK.in(x, c) == True{} : Bool}:
  K.bool.or_r(U32.is_le(1, c) && U32.is_le(c, 282), U32.is_le(Mc.I.book(), c) && U32.is_le(c, Hp.Cx.im(x)),
    K.bool.and_i(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)), st.le.to(Mc.I.book(), c, h308), hle))

def st.nz.of308(+c: U32, h308: N.Le(308n, U32.to_nat(c))) -> {U32.is_zero(c) == False{} : Bool}:
  st.nz.to(c, N.le_trans(1n, 308n, U32.to_nat(c), Unit{}, h308))

def st.inc.ge308(+c: U32, +k: U32, +M: U32, h308: N.Le(308n, U32.to_nat(c)),
  hck: {U32.is_le(c, k) == True{} : Bool}, hkm: N.Le(1n+U32.to_nat(k), U32.to_nat(M))) ->
  N.Le(308n, U32.to_nat(U32.inc(c))):
  +hcm = N.le_trans(1n+U32.to_nat(c), 1n+U32.to_nat(k), U32.to_nat(M), img.u32.le_le(c, k, hck), hkm)
  +ei = img.u32.inc_nat(c, M, hcm)
  N.le_rw_r(308n, 1n+U32.to_nat(c), U32.to_nat(U32.inc(c)),
    Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), ei),
    N.le_succ(308n, U32.to_nat(c), h308))

def st.vtm.raise(+g: Nat, +g2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  hle: N.Le(g, g2), e: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.tm(g2, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  %img.nat.add_sub(g2, g, hle) : {Hp.V.tm(_, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  Hp.view.more(g, Nat.sub(g2, g), x, m, c, d, t, e)

def st.lay.rew(+cs: List<&2, Cr.Cir.Cell>, +ts: List<&2, Bk.Term>, +m: Cr.Cir.Cells, +img: List<&2, Bk.Term>,
  +k: U32, +a: U32, +b: U32, e: {a == b : U32}, h: st.Lay(cs, ts, m, img, k, a)) ->
  st.Lay(cs, ts, m, img, k, b):
  %e : st.Lay(cs, ts, m, img, k, _)
  h

def st.lay.uncons(-c0: Cr.Cir.Cell, -cs: List<&2, Cr.Cir.Cell>, -t0: Bk.Term, -ts: List<&2, Bk.Term>,
  -m: Cr.Cir.Cells, -img: List<&2, Bk.Term>, -k: U32, -at: U32, -R: Type,
  lay: st.Lay(Con{c0, cs}, Con{t0, ts}, m, img, k, at),
  f: @+ec: {Cr.Cir.Cells.get(m, at) == c0 : Cr.Cir.Cell} ->
    N.Le(U32.to_nat(at), U32.to_nat(k)) ->
    st.Lay(cs, ts, m, img, k, U32.inc(at)) -> R) -> R:
  (+ec, r1) = lay
  (_, r2) = r1
  (pl, lay1) = r2
  (_, hle_n) = pl
  f(ec, hle_n, lay1)

def st.ge308.rew(+a: U32, +b: U32, e: {a == b : U32}, h: N.Le(308n, U32.to_nat(a))) ->
  N.Le(308n, U32.to_nat(b)):
  %e : N.Le(308n, U32.to_nat(_))
  h

def st.vquan.eq(+m: Cr.Cir.Cells, +c: U32, +q: Bk.Quan, +eqn: {Hp.Qn(m, c) == Mc.Img.quan(q) : U32}) ->
  {Hp.V.quan(Hp.Qn(m, c)) == q : Bk.Quan}:
  Equal.trans(Bk.Quan, Hp.V.quan(Hp.Qn(m, c)), Hp.V.quan(Mc.Img.quan(q)), q,
    Equal.cong(U32, Bk.Quan, z => Hp.V.quan(z), Hp.Qn(m, c), Mc.Img.quan(q), eqn), st.vquan_of(q))

def st.vtm.mk_ge1(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  hg: N.Le(1n, g), +hnz: {U32.is_zero(c) == False{} : Bool},
  +eb: {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
    e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), e),
    tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(Nat.sub(g, 1n), x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1),
      Hp.V.tm(Nat.sub(g, 1n), x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k)) == Some{t} : Maybe<&2, Bk.Term>},
  +hchk: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.V.tm(1n+g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  +f2 = Nat.sub(g, 1n)
  +eg = img.nat.add_sub(g, 1n, hg)
  %eg : {Hp.V.tm(1n+_, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  +eb2 = {(%Equal.sym(Nat, 1n+f2, g, eg) :
    {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
      e => Hp.V.tm(_, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(_, x, m, Hp.Fd(3n, m, c), e),
      tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1),
        Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k)) == Some{t} : Maybe<&2, Bk.Term>}; eb) :
    {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
      e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), e),
      tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1),
        Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k)) == Some{t} : Maybe<&2, Bk.Term>}}
  st.vtm.mk2(f2, x, m, c, d, t, hnz, eb2, hchk)

def st.build.tg1(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +tg: U32, +q: Bk.Quan, +t: Bk.Term,
  +etg: {Hp.Tg(m, c) == tg : U32}, +eqv: {Hp.V.quan(Hp.Qn(m, c)) == q : Bk.Quan},
  +eb: {Hp.V.build(U32.to_nat(tg), x, m, c, d, q, e => None{}, e => None{}, tg0 => d1 => d2 => k => None{}) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
    e => None{}, e => None{}, tg0 => d1 => d2 => k => None{}) == Some{t} : Maybe<&2, Bk.Term>}:
  %Equal.sym(U32, Hp.Tg(m, c), tg, etg) :
    {Hp.V.build(U32.to_nat(_), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
      e => None{}, e => None{}, tg0 => d1 => d2 => k => None{}) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Bk.Quan, Hp.V.quan(Hp.Qn(m, c)), q, eqv) :
    {Hp.V.build(U32.to_nat(tg), x, m, c, d, _,
      e => None{}, e => None{}, tg0 => d1 => d2 => k => None{}) == Some{t} : Maybe<&2, Bk.Term>}
  eb

def st.build.tg2(+f: Nat, +f2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +tg: U32, +q: Bk.Quan, +t: Bk.Term,
  +etg: {Hp.Tg(m, c) == tg : U32}, +eqv: {Hp.V.quan(Hp.Qn(m, c)) == q : Bk.Quan},
  +eb: {Hp.V.build(U32.to_nat(tg), x, m, c, d, q,
    e => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e),
    tg0 => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg0, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1),
      Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k)) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
    e => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e),
    tg0 => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg0, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1),
      Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k)) == Some{t} : Maybe<&2, Bk.Term>}:
  %Equal.sym(U32, Hp.Tg(m, c), tg, etg) :
    {Hp.V.build(U32.to_nat(_), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
      e => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e),
      tg0 => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg0, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1),
        Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k)) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Bk.Quan, Hp.V.quan(Hp.Qn(m, c)), q, eqv) :
    {Hp.V.build(U32.to_nat(tg), x, m, c, d, _,
      e => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e),
      tg0 => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg0, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1),
        Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k)) == Some{t} : Maybe<&2, Bk.Term>}
  eb

def st.build.mk1(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +c2: U32, +d2: Nat, +a: Bk.Term,
  k: Bk.Term -> Bk.Term, +e2: {Hp.Fd(2n, m, c) == c2 : U32},
  +ea: {Hp.V.tm(f, x, m, c2, d2) == Some{a} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.mk1(k, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d2)) == Some{k(a)} : Maybe<&2, Bk.Term>}:
  +e = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d2), Hp.V.tm(f, x, m, c2, d2), Some{a},
    Equal.cong(U32, Maybe<&2, Bk.Term>, z => Hp.V.tm(f, x, m, z, d2), Hp.Fd(2n, m, c), c2, e2), ea)
  %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d2), Some{a}, e) :
    {Hp.V.mk1(k, _) == Some{k(a)} : Maybe<&2, Bk.Term>}
  {==}

def st.build.mk2(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +c2: U32, +c3: U32, +d2: Nat, +d3: Nat,
  +a: Bk.Term, +b: Bk.Term, k: Bk.Term -> Bk.Term -> Bk.Term,
  +e2: {Hp.Fd(2n, m, c) == c2 : U32}, +e3: {Hp.Fd(3n, m, c) == c3 : U32},
  +ea: {Hp.V.tm(f, x, m, c2, d2) == Some{a} : Maybe<&2, Bk.Term>},
  +eb: {Hp.V.tm(f, x, m, c3, d3) == Some{b} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.mk2(k, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d2), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d3)) == Some{k(a, b)} : Maybe<&2, Bk.Term>}:
  +ex = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d2), Hp.V.tm(f, x, m, c2, d2), Some{a},
    Equal.cong(U32, Maybe<&2, Bk.Term>, z => Hp.V.tm(f, x, m, z, d2), Hp.Fd(2n, m, c), c2, e2), ea)
  +ey = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d3), Hp.V.tm(f, x, m, c3, d3), Some{b},
    Equal.cong(U32, Maybe<&2, Bk.Term>, z => Hp.V.tm(f, x, m, z, d3), Hp.Fd(3n, m, c), c3, e3), eb)
  %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d2), Some{a}, ex) :
    {Hp.V.mk2(k, _, Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d3)) == Some{k(a, b)} : Maybe<&2, Bk.Term>}
  %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d3), Some{b}, ey) :
    {Hp.V.mk2(k, Some{a}, _) == Some{k(a, b)} : Maybe<&2, Bk.Term>}
  {==}

def st.fvkids.m1.b0(+m: Cr.Cir.Cells, +c: U32, +tg: U32, +c2: U32, +fv2: U32,
  +etg: {Hp.Tg(m, c) == tg : U32}, +emk: {Hs.Tbl.mask(tg) == 1 : U32},
  +eb2: {U32.from_nat(Hs.Tbl.bind(tg, 2n)) == 0 : U32},
  +e2: {Hp.Fd(2n, m, c) == c2 : U32}, +ef2: {Hp.Fv(m, c2) == fv2 : U32}) ->
  {Hp.V.fv.kids(m, c) == fv2 : U32}:
  Equal.trans(U32, Hp.V.fv.kids(m, c), Mc.Img.down(fv2, 0), fv2,
    st.fvkids.m1(m, c, tg, c2, fv2, 0, etg, emk, eb2, e2, ef2), st.img.down0(fv2))

def st.fvkids.m3.b0(+m: Cr.Cir.Cells, +c: U32, +tg: U32, +c2: U32, +c3: U32, +fv2: U32, +fv3: U32,
  +etg: {Hp.Tg(m, c) == tg : U32}, +emk: {Hs.Tbl.mask(tg) == 3 : U32},
  +eb2: {U32.from_nat(Hs.Tbl.bind(tg, 2n)) == 0 : U32}, +eb3: {U32.from_nat(Hs.Tbl.bind(tg, 3n)) == 0 : U32},
  +e2: {Hp.Fd(2n, m, c) == c2 : U32}, +e3: {Hp.Fd(3n, m, c) == c3 : U32},
  +ef2: {Hp.Fv(m, c2) == fv2 : U32}, +ef3: {Hp.Fv(m, c3) == fv3 : U32}) ->
  {Hp.V.fv.kids(m, c) == U32.max(fv2, fv3) : U32}:
  Equal.trans(U32, Hp.V.fv.kids(m, c), U32.max(Mc.Img.down(fv2, 0), Mc.Img.down(fv3, 0)), U32.max(fv2, fv3),
    st.fvkids.m3(m, c, tg, c2, c3, fv2, fv3, 0, 0, etg, emk, eb2, eb3, e2, e3, ef2, ef3),
    Equal.trans(U32, U32.max(Mc.Img.down(fv2, 0), Mc.Img.down(fv3, 0)), U32.max(fv2, Mc.Img.down(fv3, 0)), U32.max(fv2, fv3),
      Equal.cong(U32, U32, z => U32.max(z, Mc.Img.down(fv3, 0)), Mc.Img.down(fv2, 0), fv2, st.img.down0(fv2)),
      Equal.cong(U32, U32, z => U32.max(fv2, z), Mc.Img.down(fv3, 0), fv3, st.img.down0(fv3))))

def st.fvkids.m3.b3(+m: Cr.Cir.Cells, +c: U32, +tg: U32, +c2: U32, +c3: U32, +fv2: U32, +fv3: U32, +b3: U32,
  +etg: {Hp.Tg(m, c) == tg : U32}, +emk: {Hs.Tbl.mask(tg) == 3 : U32},
  +eb2: {U32.from_nat(Hs.Tbl.bind(tg, 2n)) == 0 : U32}, +eb3: {U32.from_nat(Hs.Tbl.bind(tg, 3n)) == b3 : U32},
  +e2: {Hp.Fd(2n, m, c) == c2 : U32}, +e3: {Hp.Fd(3n, m, c) == c3 : U32},
  +ef2: {Hp.Fv(m, c2) == fv2 : U32}, +ef3: {Hp.Fv(m, c3) == fv3 : U32}) ->
  {Hp.V.fv.kids(m, c) == U32.max(fv2, Mc.Img.down(fv3, b3)) : U32}:
  Equal.trans(U32, Hp.V.fv.kids(m, c), U32.max(Mc.Img.down(fv2, 0), Mc.Img.down(fv3, b3)), U32.max(fv2, Mc.Img.down(fv3, b3)),
    st.fvkids.m3(m, c, tg, c2, c3, fv2, fv3, 0, b3, etg, emk, eb2, eb3, e2, e3, ef2, ef3),
    Equal.cong(U32, U32, z => U32.max(z, Mc.Img.down(fv3, b3)), Mc.Img.down(fv2, 0), fv2, st.img.down0(fv2)))

def st.fvkids.m3.b2(+m: Cr.Cir.Cells, +c: U32, +tg: U32, +c2: U32, +c3: U32, +fv2: U32, +fv3: U32, +b2: U32,
  +etg: {Hp.Tg(m, c) == tg : U32}, +emk: {Hs.Tbl.mask(tg) == 3 : U32},
  +eb2: {U32.from_nat(Hs.Tbl.bind(tg, 2n)) == b2 : U32}, +eb3: {U32.from_nat(Hs.Tbl.bind(tg, 3n)) == 0 : U32},
  +e2: {Hp.Fd(2n, m, c) == c2 : U32}, +e3: {Hp.Fd(3n, m, c) == c3 : U32},
  +ef2: {Hp.Fv(m, c2) == fv2 : U32}, +ef3: {Hp.Fv(m, c3) == fv3 : U32}) ->
  {Hp.V.fv.kids(m, c) == U32.max(Mc.Img.down(fv2, b2), fv3) : U32}:
  Equal.trans(U32, Hp.V.fv.kids(m, c), U32.max(Mc.Img.down(fv2, b2), Mc.Img.down(fv3, 0)), U32.max(Mc.Img.down(fv2, b2), fv3),
    st.fvkids.m3(m, c, tg, c2, c3, fv2, fv3, b2, 0, etg, emk, eb2, eb3, e2, e3, ef2, ef3),
    Equal.cong(U32, U32, z => U32.max(Mc.Img.down(fv2, b2), z), Mc.Img.down(fv3, 0), fv3, st.img.down0(fv3)))

def st.tup.val.go(dead: Bool, vx: Bool, vy: Bool, +ex: Bool, +ey: Bool,
  hx: {Bool.or(Bool.not(vx), ex) == True{} : Bool},
  hy: {Bool.or(Bool.not(vy), ey) == True{} : Bool}) ->
  {Bool.or(Bool.not(Bool.and(Bool.or(dead, vx), vy)), Bool.and(Bool.or(dead, ex), ey)) == True{} : Bool}:
  match dead vx vy:
    case False{} False{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} True{} True{}:
      K.bool.and_i(ex, ey, hx, hy)
    case True{} False{} False{}:
      {==}
    case True{} False{} True{}:
      hy
    case True{} True{} False{}:
      {==}
    case True{} True{} True{}:
      hy

def st.tup.data(+q: Bk.Quan, dx: Bool, dy: Bool, +ex: Bool, +ey: Bool,
  hx: {dx == ex : Bool}, hy: {dy == ey : Bool}) ->
  {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), dx), dy) == Bool.and(Bool.or(Bool.not(El.Quan.live(q)), ex), ey) : Bool}:
  %Equal.sym(Bool, dx, ex, hx) : {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), _), dy) == Bool.and(Bool.or(Bool.not(El.Quan.live(q)), ex), ey) : Bool}
  %Equal.sym(Bool, dy, ey, hy) : {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), ex), _) == Bool.and(Bool.or(Bool.not(El.Quan.live(q)), ex), ey) : Bool}
  {==}

# Soundness of Img.fold (Word(0..32), U32, Nat(0..64))

def st.mb.is_none(-A: Data, m: Maybe<&2, A>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{_}:
      Empty

def st.mb.none_ne_some(-A: Data, -x: A, e: {None{} == Some{x} : Maybe<&2, A>}) -> Empty:
  %e : st.mb.is_none(A, _)
  Unit{}

def st.mb.some_inj(-A: Data, +x: A, +y: A, e: {Some{x} == Some{y} : Maybe<&2, A>}) -> {x == y : A}:
  Equal.cong(Maybe<&2, A>, A, m => Maybe.default(&2, A, m, x), Some{x}, Some{y}, e)

def st.is_unit.ok(t: Bk.Term, h: {Mc.Img.is_unit(t) == True{} : Bool}) -> {t == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}:
  match t:
    case Bk.Term.Var{_}:
      K.bool.ff({t == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Ref{_}:
      K.bool.ff({t == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Ann{_, _}:
      K.bool.ff({t == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff({t == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Typ{_}:
      K.bool.ff({t == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Min{_, _}:
      K.bool.ff({t == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.All{_, _, _}:
      K.bool.ff({t == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Lam{_, _}:
      K.bool.ff({t == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.App{_, _, _}:
      K.bool.ff({t == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff({t == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Tup{_, _, _}:
      K.bool.ff({t == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Prj{_}:
      K.bool.ff({t == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Enu{_}:
      K.bool.ff({t == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Lab{+k}:
      Equal.cong(List<&2, Word(8n)>, Bk.Term, z => Bk.Term.Lab{z}, k, Pg.Program.name.unit(),
        CP.canon.name.is_eq.ok(k, Pg.Program.name.unit(), h))
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff({t == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Efq{}:
      K.bool.ff({t == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff({t == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Rfl{}:
      K.bool.ff({t == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff({t == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)

def st.as_bit.of.ok(it: Bool, if0: Bool, +k: List<&2, Word(8n)>, +u: Bk.Term, +bv: U32,
  +eit: {Sd.Name.is_eq(k, Pg.Program.name.true()) == it : Bool},
  +eif: {Sd.Name.is_eq(k, Pg.Program.name.false()) == if0 : Bool},
  +eu: {u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term},
  e: {Mc.Img.as_bit.of(it, if0) == Some{bv} : Maybe<&2, U32>}) ->
  Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, u} : Bk.Term})>:
  match it if0:
    case True{} _:
      +ek = CP.canon.name.is_eq.ok(k, Pg.Program.name.true(), eit)
      %Equal.sym(List<&2, Word(8n)>, k, Pg.Program.name.true(), ek) :
        Sigma<&2, &2, Bool, bb => st.P2({bv == Bool.pick(U32, bb, 1, 0) : U32}, {Pg.Program.bit(bb) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, u} : Bk.Term})>
      %Equal.sym(Bk.Term, u, Bk.Term.Lab{Pg.Program.name.unit()}, eu) :
        Sigma<&2, &2, Bool, bb => st.P2({bv == Bool.pick(U32, bb, 1, 0) : U32}, {Pg.Program.bit(bb) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.true()}, _} : Bk.Term})>
      Tuple{True{}, Tuple{Equal.sym(U32, 1, bv, st.mb.some_inj(U32, 1, bv, e)), {==}}}
    case False{} True{}:
      +ek = CP.canon.name.is_eq.ok(k, Pg.Program.name.false(), eif)
      %Equal.sym(List<&2, Word(8n)>, k, Pg.Program.name.false(), ek) :
        Sigma<&2, &2, Bool, bb => st.P2({bv == Bool.pick(U32, bb, 1, 0) : U32}, {Pg.Program.bit(bb) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, u} : Bk.Term})>
      %Equal.sym(Bk.Term, u, Bk.Term.Lab{Pg.Program.name.unit()}, eu) :
        Sigma<&2, &2, Bool, bb => st.P2({bv == Bool.pick(U32, bb, 1, 0) : U32}, {Pg.Program.bit(bb) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.false()}, _} : Bk.Term})>
      Tuple{False{}, Tuple{Equal.sym(U32, 0, bv, st.mb.some_inj(U32, 0, bv, e)), {==}}}
    case False{} False{}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, u} : Bk.Term})>,
        st.mb.none_ne_some(U32, bv, e))

def st.as_bit.ok.a(a: Bk.Term, +u: Bk.Term, +bv: U32,
  +e: {Mc.Img.as_bit(Bk.Term.Tup{Bk.Quan.Q1{}, a, u}) == Some{bv} : Maybe<&2, U32>}) ->
  Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == Bk.Term.Tup{Bk.Quan.Q1{}, a, u} : Bk.Term})>:
  match a:
    case Bk.Term.Lab{+k}:
      K.bool.case(Mc.Img.is_unit(u),
        Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, u} : Bk.Term})>,
        +hu =>
          +eu = st.is_unit.ok(u, hu)
          +e1 = {(%hu : {Mc.Img.maybe_if(U32, _, _ => Mc.Img.as_bit.of(Sd.Name.is_eq(k, Pg.Program.name.true()), Sd.Name.is_eq(k, Pg.Program.name.false())), _ => None{}) == Some{bv} : Maybe<&2, U32>}; e) :
            {Mc.Img.as_bit.of(Sd.Name.is_eq(k, Pg.Program.name.true()), Sd.Name.is_eq(k, Pg.Program.name.false())) == Some{bv} : Maybe<&2, U32>}}
          st.as_bit.of.ok(Sd.Name.is_eq(k, Pg.Program.name.true()), Sd.Name.is_eq(k, Pg.Program.name.false()), k, u, bv, {==}, {==}, eu, e1),
        +hnu =>
          +e1 = {(%hnu : {Mc.Img.maybe_if(U32, _, _ => Mc.Img.as_bit.of(Sd.Name.is_eq(k, Pg.Program.name.true()), Sd.Name.is_eq(k, Pg.Program.name.false())), _ => None{}) == Some{bv} : Maybe<&2, U32>}; e) :
            {None{} == Some{bv} : Maybe<&2, U32>}}
          Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, u} : Bk.Term})>,
            st.mb.none_ne_some(U32, bv, e1)))
    case Bk.Term.Var{_}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == Bk.Term.Tup{Bk.Quan.Q1{}, a, u} : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Ref{_}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == Bk.Term.Tup{Bk.Quan.Q1{}, a, u} : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Ann{_, _}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == Bk.Term.Tup{Bk.Quan.Q1{}, a, u} : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Let{_, _, _}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == Bk.Term.Tup{Bk.Quan.Q1{}, a, u} : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Typ{_}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == Bk.Term.Tup{Bk.Quan.Q1{}, a, u} : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Min{_, _}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == Bk.Term.Tup{Bk.Quan.Q1{}, a, u} : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.All{_, _, _}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == Bk.Term.Tup{Bk.Quan.Q1{}, a, u} : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Lam{_, _}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == Bk.Term.Tup{Bk.Quan.Q1{}, a, u} : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.App{_, _, _}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == Bk.Term.Tup{Bk.Quan.Q1{}, a, u} : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Sig{_, _, _}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == Bk.Term.Tup{Bk.Quan.Q1{}, a, u} : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Tup{_, _, _}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == Bk.Term.Tup{Bk.Quan.Q1{}, a, u} : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Prj{_}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == Bk.Term.Tup{Bk.Quan.Q1{}, a, u} : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Enu{_}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == Bk.Term.Tup{Bk.Quan.Q1{}, a, u} : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Mat{_, _, _}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == Bk.Term.Tup{Bk.Quan.Q1{}, a, u} : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Efq{}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == Bk.Term.Tup{Bk.Quan.Q1{}, a, u} : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Eql{_, _, _}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == Bk.Term.Tup{Bk.Quan.Q1{}, a, u} : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Rfl{}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == Bk.Term.Tup{Bk.Quan.Q1{}, a, u} : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Rwt{_, _, _}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == Bk.Term.Tup{Bk.Quan.Q1{}, a, u} : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))

def st.as_bit.ok.q(q: Bk.Quan, +a: Bk.Term, +u: Bk.Term, +bv: U32,
  e: {Mc.Img.as_bit(Bk.Term.Tup{q, a, u}) == Some{bv} : Maybe<&2, U32>}) ->
  Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == Bk.Term.Tup{q, a, u} : Bk.Term})>:
  match q:
    case Bk.Quan.Q0{}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == Bk.Term.Tup{Bk.Quan.Q0{}, a, u} : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Quan.Q1{}:
      st.as_bit.ok.a(a, u, bv, e)
    case Bk.Quan.Q2{}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == Bk.Term.Tup{Bk.Quan.Q2{}, a, u} : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))

def st.as_bit.ok(t: Bk.Term, +bv: U32, e: {Mc.Img.as_bit(t) == Some{bv} : Maybe<&2, U32>}) ->
  Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == t : Bk.Term})>:
  match t:
    case Bk.Term.Tup{+q, +a, +u}:
      st.as_bit.ok.q(q, a, u, bv, e)
    case Bk.Term.Var{_}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == t : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Ref{_}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == t : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Ann{_, _}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == t : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Let{_, _, _}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == t : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Typ{_}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == t : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Min{_, _}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == t : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.All{_, _, _}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == t : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Lam{_, _}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == t : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.App{_, _, _}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == t : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Sig{_, _, _}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == t : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Prj{_}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == t : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Enu{_}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == t : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Lab{_}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == t : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Mat{_, _, _}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == t : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Efq{}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == t : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Eql{_, _, _}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == t : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Rfl{}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == t : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))
    case Bk.Term.Rwt{_, _, _}:
      Empty.absurd(Sigma<&2, &2, Bool, b => st.P2({bv == Bool.pick(U32, b, 1, 0) : U32}, {Pg.Program.bit(b) == t : Bk.Term})>, st.mb.none_ne_some(U32, bv, e))

def st.shrn.step(k: Nat, +v: U32) -> {U32.shrn(v, 1n+k) == U32.shrn(U32.shr(v), k) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+kp:
      Equal.cong(U32, U32, z => U32.shr(z), U32.shrn(v, 1n+kp), U32.shrn(U32.shr(v), kp), st.shrn.step(kp, v))

def st.all1.lsb(m: Nat, hm: N.Le(m, 31n)) -> {U32.and(U32.shrn(4294967295, m), 1) == 1 : U32}:
  match m:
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
    case 32n+_:
      Empty.absurd({U32.and(U32.shrn(4294967295, m), 1) == 1 : U32}, hm)

def st.vword.mask(k: Nat, +m: Nat, +v: U32, +hkm: N.Le(Nat.add(k, m), 32n)) ->
  {Hp.V.word(k, U32.and(v, U32.shrn(4294967295, m))) == Hp.V.word(k, v) : Bk.Term}:
  match k:
    case 0n:
      {==}
    case 1n+(+kp):
      +hm31 = N.le_trans(m, Nat.add(kp, m), 31n, N.le_add_l(kp, m), hkm)
      +eb0 = Equal.trans(U32, U32.and(U32.and(v, U32.shrn(4294967295, m)), 1),
        U32.and(v, U32.and(U32.shrn(4294967295, m), 1)), U32.and(v, 1),
        Hs.mask.and_and(v, U32.shrn(4294967295, m), 1),
        Equal.cong(U32, U32, z => U32.and(v, z), U32.and(U32.shrn(4294967295, m), 1), 1, st.all1.lsb(m, hm31)))
      +eshr = Hs.mask.shr_and(v, U32.shrn(4294967295, m), 1n)
      +hkm2 = N.le_rw_l(1n+Nat.add(kp, m), Nat.add(kp, 1n+m), 32n, Equal.sym(Nat, Nat.add(kp, 1n+m), 1n+Nat.add(kp, m), N.add_succ_r(kp, m)), hkm)
      +er = Equal.trans(Bk.Term, Hp.V.word(kp, U32.shrn(U32.and(v, U32.shrn(4294967295, m)), 1n)),
        Hp.V.word(kp, U32.and(U32.shrn(v, 1n), U32.shrn(4294967295, 1n+m))), Hp.V.word(kp, U32.shrn(v, 1n)),
        Equal.cong(U32, Bk.Term, z => Hp.V.word(kp, z), U32.shrn(U32.and(v, U32.shrn(4294967295, m)), 1n),
          U32.and(U32.shrn(v, 1n), U32.shrn(4294967295, 1n+m)), eshr),
        st.vword.mask(kp, 1n+m, U32.shrn(v, 1n), hkm2))
      %Equal.sym(U32, U32.and(U32.and(v, U32.shrn(4294967295, m)), 1), U32.and(v, 1), eb0) :
        {Pg.Program.ctor(Pg.Program.name.wcon(), [Pg.Program.bit(U32.is_ne(_, 0)), Hp.V.word(kp, U32.shrn(U32.and(v, U32.shrn(4294967295, m)), 1n))]) ==
         Pg.Program.ctor(Pg.Program.name.wcon(), [Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(kp, U32.shrn(v, 1n))]) : Bk.Term}
      Equal.cong(Bk.Term, Bk.Term, r => Pg.Program.ctor(Pg.Program.name.wcon(), [Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), r]),
        Hp.V.word(kp, U32.shrn(U32.and(v, U32.shrn(4294967295, m)), 1n)), Hp.V.word(kp, U32.shrn(v, 1n)), er)

def st.word.bit_shr(+bv: U32, +v0: U32, +ebv0: {U32.shrn(bv, 1n) == 0 : U32}) ->
  {U32.shrn(U32.or(bv, U32.shln(v0, 1n)), 1n) == U32.and(v0, U32.shrn(4294967295, 1n)) : U32}:
  Equal.trans(U32, U32.shrn(U32.or(bv, U32.shln(v0, 1n)), 1n),
    U32.or(U32.shrn(bv, 1n), U32.shrn(U32.shln(v0, 1n), 1n)), U32.and(v0, U32.shrn(4294967295, 1n)),
    Hs.mask.shr_or(bv, U32.shln(v0, 1n), 1n),
    Equal.trans(U32, U32.or(U32.shrn(bv, 1n), U32.shrn(U32.shln(v0, 1n), 1n)),
      U32.or(0, U32.and(v0, U32.shrn(4294967295, 1n))), U32.and(v0, U32.shrn(4294967295, 1n)),
      Equal.trans(U32, U32.or(U32.shrn(bv, 1n), U32.shrn(U32.shln(v0, 1n), 1n)),
        U32.or(0, U32.shrn(U32.shln(v0, 1n), 1n)), U32.or(0, U32.and(v0, U32.shrn(4294967295, 1n))),
        Equal.cong(U32, U32, z => U32.or(z, U32.shrn(U32.shln(v0, 1n), 1n)), U32.shrn(bv, 1n), 0, ebv0),
        Equal.cong(U32, U32, z => U32.or(0, z), U32.shrn(U32.shln(v0, 1n), 1n), U32.and(v0, U32.shrn(4294967295, 1n)),
          Hs.mask.shr_shl(v0, 1n))),
      Hs.mask.zero_or(U32.and(v0, U32.shrn(4294967295, 1n)))))

def st.word.bit_and(+bv: U32, +v0: U32) -> {U32.and(U32.or(bv, U32.shln(v0, 1n)), 1) == U32.and(bv, 1) : U32}:
  +e1 = Hs.mask.and_or(bv, U32.shln(v0, 1n), 1)
  +e2 = Equal.trans(U32, U32.and(U32.shln(v0, 1n), 1), U32.shln(U32.and(v0, 0), 1n), 0,
    Hs.mask.and_shl(v0, 1n, 1),
    Equal.cong(U32, U32, z => U32.shln(z, 1n), U32.and(v0, 0), 0, Hs.mask.and_zero(v0)))
  Equal.trans(U32, U32.and(U32.or(bv, U32.shln(v0, 1n)), 1), U32.or(U32.and(bv, 1), 0), U32.and(bv, 1),
    Equal.trans(U32, U32.and(U32.or(bv, U32.shln(v0, 1n)), 1), U32.or(U32.and(bv, 1), U32.and(U32.shln(v0, 1n), 1)), U32.or(U32.and(bv, 1), 0),
      e1, Equal.cong(U32, U32, z => U32.or(U32.and(bv, 1), z), U32.and(U32.shln(v0, 1n), 1), 0, e2)),
    Hs.mask.or_zero(U32.and(bv, 1)))

def st.wval.w(z: Mc.Img.WVal) -> U32:
  match z:
    case Mc.Img.WVal{a, _}:
      a

def st.wval.v(z: Mc.Img.WVal) -> U32:
  match z:
    case Mc.Img.WVal{_, a}:
      a

def st.bit.shr1(bit: Bool, +bv: U32, ebv: {bv == Bool.pick(U32, bit, 1, 0) : U32}) -> {U32.shrn(bv, 1n) == 0 : U32}:
  match bit:
    case True{}:
      Equal.cong(U32, U32, z => U32.shrn(z, 1n), bv, 1, ebv)
    case False{}:
      Equal.cong(U32, U32, z => U32.shrn(z, 1n), bv, 0, ebv)

def st.bit.and1_ne0(bit: Bool, +bv: U32, ebv: {bv == Bool.pick(U32, bit, 1, 0) : U32}) -> {U32.is_ne(U32.and(bv, 1), 0) == bit : Bool}:
  match bit:
    case True{}:
      Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, 1), 0), bv, 1, ebv)
    case False{}:
      Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, 1), 0), bv, 0, ebv)

def st.sig.elim(-A: Data, -B: @-x: A -> Data, -G: Type, p: Sigma<&2, &2, A, B>, f: @+a: A -> B(a) -> G) -> G:
  (+a, b) = p
  f(a, b)

def st.WOk(+lim: Nat, +t: Bk.Term, +w: U32, +v: U32) -> Data:
  st.P2(N.Le(U32.to_nat(w), lim),
    st.P2({U32.shrn(v, U32.to_nat(w)) == 0 : U32}, {Hp.V.word(U32.to_nat(w), v) == t : Bk.Term}))

def st.as_word.step.join(mr: Maybe<&2, Mc.Img.WVal>, +p: Nat, +b: Bk.Term, +r: Bk.Term, +u: Bk.Term, +w: U32, +v: U32,
  +bv: U32, +bit: Bool, +hp31: N.Le(p, 31n),
  +eu: {u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term},
  +ebv: {bv == Bool.pick(U32, bit, 1, 0) : U32},
  +ebtm: {Pg.Program.bit(bit) == b : Bk.Term},
  e1: {Mc.Img.as_word.join2(bv, mr) == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>},
  emr: {Mc.Img.as_word(p, r) == mr : Maybe<&2, Mc.Img.WVal>},
  ih: @+w0: U32 -> @+v0: U32 -> {Mc.Img.as_word(p, r) == Some{Mc.Img.WVal{w0, v0}} : Maybe<&2, Mc.Img.WVal>} -> st.WOk(p, r, w0, v0)) ->
  st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Tup{Bk.Quan.Q1{}, r, u}}}, w, v):
  match mr:
    case None{}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Tup{Bk.Quan.Q1{}, r, u}}}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e1))
    case Some{Mc.Img.WVal{+w0, +v0}}:
      +t = {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Tup{Bk.Quan.Q1{}, r, u}}} : Bk.Term}
      +res0 = ih(w0, v0, emr)
      +hw0 = st.p2.fst(N.Le(U32.to_nat(w0), p), st.P2({U32.shrn(v0, U32.to_nat(w0)) == 0 : U32}, {Hp.V.word(U32.to_nat(w0), v0) == r : Bk.Term}), res0)
      +res0b = st.p2.snd(N.Le(U32.to_nat(w0), p), st.P2({U32.shrn(v0, U32.to_nat(w0)) == 0 : U32}, {Hp.V.word(U32.to_nat(w0), v0) == r : Bk.Term}), res0)
      +hz0 = st.p2.fst({U32.shrn(v0, U32.to_nat(w0)) == 0 : U32}, {Hp.V.word(U32.to_nat(w0), v0) == r : Bk.Term}, res0b)
      +er0 = st.p2.snd({U32.shrn(v0, U32.to_nat(w0)) == 0 : U32}, {Hp.V.word(U32.to_nat(w0), v0) == r : Bk.Term}, res0b)
      +ewv = st.mb.some_inj(Mc.Img.WVal, Mc.Img.WVal{U32.inc(w0), U32.or(bv, U32.shln(v0, 1n))}, Mc.Img.WVal{w, v}, e1)
      +ew = Equal.cong(Mc.Img.WVal, U32, z => st.wval.w(z), Mc.Img.WVal{U32.inc(w0), U32.or(bv, U32.shln(v0, 1n))}, Mc.Img.WVal{w, v}, ewv)
      +ev = Equal.cong(Mc.Img.WVal, U32, z => st.wval.v(z), Mc.Img.WVal{U32.inc(w0), U32.or(bv, U32.shln(v0, 1n))}, Mc.Img.WVal{w, v}, ewv)
      %ew : st.WOk(1n+p, t, _, v)
      %ev : st.WOk(1n+p, t, U32.inc(w0), _)
      +hw031 = N.le_trans(U32.to_nat(w0), p, 31n, hw0, hp31)
      +einc = img.u32.inc_nat(w0, 32, hw031)
      +hw = N.le_rw_l(1n+U32.to_nat(w0), U32.to_nat(U32.inc(w0)), 1n+p, Equal.sym(Nat, U32.to_nat(U32.inc(w0)), 1n+U32.to_nat(w0), einc), hw0)
      +ebv0 = st.bit.shr1(bit, bv, ebv)
      +eshr = st.word.bit_shr(bv, v0, ebv0)
      +v1 = U32.or(bv, U32.shln(v0, 1n))
      +hz = Equal.trans(U32, U32.shrn(v1, U32.to_nat(U32.inc(w0))), U32.shrn(v1, 1n+U32.to_nat(w0)), 0,
        Equal.cong(Nat, U32, z => U32.shrn(v1, z), U32.to_nat(U32.inc(w0)), 1n+U32.to_nat(w0), einc),
        Equal.trans(U32, U32.shrn(v1, 1n+U32.to_nat(w0)), U32.shrn(U32.and(v0, U32.shrn(4294967295, 1n)), U32.to_nat(w0)), 0,
          Equal.trans(U32, U32.shrn(v1, 1n+U32.to_nat(w0)), U32.shrn(U32.shrn(v1, 1n), U32.to_nat(w0)),
            U32.shrn(U32.and(v0, U32.shrn(4294967295, 1n)), U32.to_nat(w0)),
            st.shrn.step(U32.to_nat(w0), v1),
            Equal.cong(U32, U32, z => U32.shrn(z, U32.to_nat(w0)), U32.shrn(v1, 1n), U32.and(v0, U32.shrn(4294967295, 1n)), eshr)),
          Equal.trans(U32, U32.shrn(U32.and(v0, U32.shrn(4294967295, 1n)), U32.to_nat(w0)),
            U32.and(U32.shrn(v0, U32.to_nat(w0)), U32.shrn(U32.shrn(4294967295, 1n), U32.to_nat(w0))), 0,
            Hs.mask.shr_and(v0, U32.shrn(4294967295, 1n), U32.to_nat(w0)),
            Equal.trans(U32, U32.and(U32.shrn(v0, U32.to_nat(w0)), U32.shrn(U32.shrn(4294967295, 1n), U32.to_nat(w0))),
              U32.and(0, U32.shrn(U32.shrn(4294967295, 1n), U32.to_nat(w0))), 0,
              Equal.cong(U32, U32, z => U32.and(z, U32.shrn(U32.shrn(4294967295, 1n), U32.to_nat(w0))), U32.shrn(v0, U32.to_nat(w0)), 0, hz0),
              Hs.mask.zero_and(U32.shrn(U32.shrn(4294967295, 1n), U32.to_nat(w0)))))))
      +ebit = Equal.trans(Bool, U32.is_ne(U32.and(v1, 1), 0), U32.is_ne(U32.and(bv, 1), 0), bit,
        Equal.cong(U32, Bool, z => U32.is_ne(z, 0), U32.and(v1, 1), U32.and(bv, 1), st.word.bit_and(bv, v0)),
        st.bit.and1_ne0(bit, bv, ebv))
      +hw01 = N.add_mono(U32.to_nat(w0), 31n, 1n, 1n, hw031, Unit{})
      +erw = Equal.trans(Bk.Term, Hp.V.word(U32.to_nat(w0), U32.shrn(v1, 1n)),
        Hp.V.word(U32.to_nat(w0), U32.and(v0, U32.shrn(4294967295, 1n))), r,
        Equal.cong(U32, Bk.Term, z => Hp.V.word(U32.to_nat(w0), z), U32.shrn(v1, 1n), U32.and(v0, U32.shrn(4294967295, 1n)), eshr),
        Equal.trans(Bk.Term, Hp.V.word(U32.to_nat(w0), U32.and(v0, U32.shrn(4294967295, 1n))), Hp.V.word(U32.to_nat(w0), v0), r,
          st.vword.mask(U32.to_nat(w0), 1n, v0, hw01), er0))
      +et = Equal.trans(Bk.Term, Hp.V.word(U32.to_nat(U32.inc(w0)), v1),
        Hp.V.word(1n+U32.to_nat(w0), v1), t,
        Equal.cong(Nat, Bk.Term, z => Hp.V.word(z, v1), U32.to_nat(U32.inc(w0)), 1n+U32.to_nat(w0), einc),
        {
          %Equal.sym(Bool, U32.is_ne(U32.and(v1, 1), 0), bit, ebit) :
            {Pg.Program.ctor(Pg.Program.name.wcon(), [Pg.Program.bit(_), Hp.V.word(U32.to_nat(w0), U32.shrn(v1, 1n))]) == t : Bk.Term}
          %Equal.sym(Bk.Term, Pg.Program.bit(bit), b, ebtm) :
            {Pg.Program.ctor(Pg.Program.name.wcon(), [_, Hp.V.word(U32.to_nat(w0), U32.shrn(v1, 1n))]) == t : Bk.Term}
          %Equal.sym(Bk.Term, Hp.V.word(U32.to_nat(w0), U32.shrn(v1, 1n)), r, erw) :
            {Pg.Program.ctor(Pg.Program.name.wcon(), [b, _]) == t : Bk.Term}
          %Equal.sym(Bk.Term, u, Bk.Term.Lab{Pg.Program.name.unit()}, eu) :
            {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Tup{Bk.Quan.Q1{}, r, Bk.Term.Lab{Pg.Program.name.unit()}}}} ==
             Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Tup{Bk.Quan.Q1{}, r, _}}} : Bk.Term}
          {==}
        : {Hp.V.word(1n+U32.to_nat(w0), v1) == t : Bk.Term}})
      Tuple{hw, Tuple{hz, et}}

def st.as_word.step(+p: Nat, +b: Bk.Term, +r: Bk.Term, +u: Bk.Term, +w: U32, +v: U32,
  +hp31: N.Le(p, 31n), +hu: {Mc.Img.is_unit(u) == True{} : Bool},
  +e: {Mc.Img.as_word.join(Mc.Img.as_bit(b), _ => Mc.Img.as_word(p, r)) == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>},
  ih: @+w0: U32 -> @+v0: U32 -> {Mc.Img.as_word(p, r) == Some{Mc.Img.WVal{w0, v0}} : Maybe<&2, Mc.Img.WVal>} -> st.WOk(p, r, w0, v0)) ->
  st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Tup{Bk.Quan.Q1{}, r, u}}}, w, v):
  +t = {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Tup{Bk.Quan.Q1{}, r, u}}} : Bk.Term}
  +eu = st.is_unit.ok(u, hu)
  st.tr.maybe.split(Mc.Img.as_bit(b), st.WOk(1n+p, t, w, v),
    hb0 =>
      +ebad = {(%hb0 : {Mc.Img.as_word.join(_, _ => Mc.Img.as_word(p, r)) == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>}; e) :
        {None{} == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>}}
      Empty.absurd(st.WOk(1n+p, t, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, ebad)),
    +bv => +hbv =>
      +e1 = {(%hbv : {Mc.Img.as_word.join(_, _ => Mc.Img.as_word(p, r)) == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>}; e) :
        {Mc.Img.as_word.join2(bv, Mc.Img.as_word(p, r)) == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>}}
      st.sig.elim(Bool, bit => st.P2({bv == Bool.pick(U32, bit, 1, 0) : U32}, {Pg.Program.bit(bit) == b : Bk.Term}),
        st.WOk(1n+p, t, w, v), st.as_bit.ok(b, bv, hbv),
        +bit => +bp =>
          +ebv = st.p2.fst({bv == Bool.pick(U32, bit, 1, 0) : U32}, {Pg.Program.bit(bit) == b : Bk.Term}, bp)
          +ebtm = st.p2.snd({bv == Bool.pick(U32, bit, 1, 0) : U32}, {Pg.Program.bit(bit) == b : Bk.Term}, bp)
          st.as_word.step.join(Mc.Img.as_word(p, r), p, b, r, u, w, v, bv, bit, hp31, eu, ebv, ebtm, e1, {==}, ih)))

def st.as_word.pair.ok.q2(q2: Bk.Quan, +b: Bk.Term, +r: Bk.Term, +u: Bk.Term, +p: Nat, +hp31: N.Le(p, 31n), +w: U32, +v: U32,
  +e2: {Mc.Img.as_word.pair(Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Tup{q2, r, u}}, r0 => Mc.Img.as_word(p, r0)) == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>},
  ih: @+r0: Bk.Term -> @+w0: U32 -> @+v0: U32 -> {Mc.Img.as_word(p, r0) == Some{Mc.Img.WVal{w0, v0}} : Maybe<&2, Mc.Img.WVal>} -> st.WOk(p, r0, w0, v0)) ->
  st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Tup{q2, r, u}}}, w, v):
  match q2:
    case Bk.Quan.Q1{}:
      K.bool.case(Mc.Img.is_unit(u),
        st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Tup{Bk.Quan.Q1{}, r, u}}}, w, v),
        +hu =>
          +e3 = {(%hu :
            {Mc.Img.maybe_if(Mc.Img.WVal, _, _ => Mc.Img.as_word.join(Mc.Img.as_bit(b), _ => Mc.Img.as_word(p, r)), _ => None{}) == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>}; e2) :
            {Mc.Img.as_word.join(Mc.Img.as_bit(b), _ => Mc.Img.as_word(p, r)) == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>}}
          st.as_word.step(p, b, r, u, w, v, hp31, hu, e3, ih(r)),
        +hnu =>
          +e3 = {(%hnu :
            {Mc.Img.maybe_if(Mc.Img.WVal, _, _ => Mc.Img.as_word.join(Mc.Img.as_bit(b), _ => Mc.Img.as_word(p, r)), _ => None{}) == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>}; e2) :
            {None{} == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>}}
          Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Tup{Bk.Quan.Q1{}, r, u}}}, w, v),
            st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e3)))
    case Bk.Quan.Q0{}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Tup{Bk.Quan.Q0{}, r, u}}}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Quan.Q2{}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Tup{Bk.Quan.Q2{}, r, u}}}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))

def st.as_word.pair.ok.b(t2: Bk.Term, +b: Bk.Term, +p: Nat, +hp31: N.Le(p, 31n), +w: U32, +v: U32,
  e2: {Mc.Img.as_word.pair(Bk.Term.Tup{Bk.Quan.Q1{}, b, t2}, r => Mc.Img.as_word(p, r)) == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>},
  ih: @+r: Bk.Term -> @+w0: U32 -> @+v0: U32 -> {Mc.Img.as_word(p, r) == Some{Mc.Img.WVal{w0, v0}} : Maybe<&2, Mc.Img.WVal>} -> st.WOk(p, r, w0, v0)) ->
  st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, t2}}, w, v):
  match t2:
    case Bk.Term.Tup{+q2, +r, +u}:
      st.as_word.pair.ok.q2(q2, b, r, u, p, hp31, w, v, e2, ih)
    case Bk.Term.Var{_}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, t2}}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Ref{_}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, t2}}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Ann{_, _}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, t2}}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Let{_, _, _}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, t2}}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Typ{_}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, t2}}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Min{_, _}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, t2}}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.All{_, _, _}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, t2}}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Lam{_, _}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, t2}}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.App{_, _, _}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, t2}}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Sig{_, _, _}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, t2}}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Prj{_}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, t2}}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Enu{_}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, t2}}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Lab{_}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, t2}}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Mat{_, _, _}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, t2}}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Efq{}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, t2}}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Eql{_, _, _}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, t2}}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Rfl{}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, t2}}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Rwt{_, _, _}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q1{}, b, t2}}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))

def st.as_word.pair.ok.q1(q1: Bk.Quan, +b: Bk.Term, +t2: Bk.Term, +p: Nat, +hp31: N.Le(p, 31n), +w: U32, +v: U32,
  e2: {Mc.Img.as_word.pair(Bk.Term.Tup{q1, b, t2}, r => Mc.Img.as_word(p, r)) == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>},
  ih: @+r: Bk.Term -> @+w0: U32 -> @+v0: U32 -> {Mc.Img.as_word(p, r) == Some{Mc.Img.WVal{w0, v0}} : Maybe<&2, Mc.Img.WVal>} -> st.WOk(p, r, w0, v0)) ->
  st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{q1, b, t2}}, w, v):
  match q1:
    case Bk.Quan.Q1{}:
      st.as_word.pair.ok.b(t2, b, p, hp31, w, v, e2, ih)
    case Bk.Quan.Q0{}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q0{}, b, t2}}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Quan.Q2{}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{Bk.Quan.Q2{}, b, t2}}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))

def st.as_word.pair.ok(rest: Bk.Term, +p: Nat, +hp31: N.Le(p, 31n), +w: U32, +v: U32,
  e2: {Mc.Img.as_word.pair(rest, r => Mc.Img.as_word(p, r)) == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>},
  ih: @+r: Bk.Term -> @+w0: U32 -> @+v0: U32 -> {Mc.Img.as_word(p, r) == Some{Mc.Img.WVal{w0, v0}} : Maybe<&2, Mc.Img.WVal>} -> st.WOk(p, r, w0, v0)) ->
  st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, rest}, w, v):
  match rest:
    case Bk.Term.Tup{+q1, +b, +t2}:
      st.as_word.pair.ok.q1(q1, b, t2, p, hp31, w, v, e2, ih)
    case Bk.Term.Var{_}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, rest}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Ref{_}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, rest}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Ann{_, _}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, rest}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Let{_, _, _}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, rest}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Typ{_}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, rest}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Min{_, _}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, rest}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.All{_, _, _}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, rest}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Lam{_, _}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, rest}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.App{_, _, _}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, rest}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Sig{_, _, _}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, rest}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Prj{_}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, rest}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Enu{_}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, rest}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Lab{_}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, rest}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Mat{_, _, _}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, rest}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Efq{}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, rest}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Eql{_, _, _}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, rest}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Rfl{}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, rest}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))
    case Bk.Term.Rwt{_, _, _}:
      Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, rest}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2))

def st.as_word.none_t(lim: Nat, +t: Bk.Term, +w: U32, +v: U32,
  e0: {Mc.Img.as_word(0n, t) == None{} : Maybe<&2, Mc.Img.WVal>},
  e1: @+p: Nat -> {Mc.Img.as_word(1n+p, t) == None{} : Maybe<&2, Mc.Img.WVal>},
  e: {Mc.Img.as_word(lim, t) == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>}) -> Empty:
  match lim:
    case 0n:
      st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, Equal.trans(Maybe<&2, Mc.Img.WVal>, None{}, Mc.Img.as_word(0n, t), Some{Mc.Img.WVal{w, v}},
        Equal.sym(Maybe<&2, Mc.Img.WVal>, Mc.Img.as_word(0n, t), None{}, e0), e))
    case 1n+p:
      st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, Equal.trans(Maybe<&2, Mc.Img.WVal>, None{}, Mc.Img.as_word(1n+p, t), Some{Mc.Img.WVal{w, v}},
        Equal.sym(Maybe<&2, Mc.Img.WVal>, Mc.Img.as_word(1n+p, t), None{}, e1(p)), e))

def st.as_word.ok.a(a: Bk.Term, +rest: Bk.Term, +lim: Nat, +w: U32, +v: U32,
  e: {Mc.Img.as_word(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}) == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>},
  f: @+k: List<&2, Word(8n)> -> {Mc.Img.as_word(lim, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest}) == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>} ->
    st.WOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest}, w, v)) ->
  st.WOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v):
  match a:
    case Bk.Term.Lab{+k}:
      f(k, e)
    case Bk.Term.Var{_}:
      Empty.absurd(st.WOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v), st.as_word.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v, {==}, +p => {==}, e))
    case Bk.Term.Ref{_}:
      Empty.absurd(st.WOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v), st.as_word.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v, {==}, +p => {==}, e))
    case Bk.Term.Ann{_, _}:
      Empty.absurd(st.WOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v), st.as_word.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v, {==}, +p => {==}, e))
    case Bk.Term.Let{_, _, _}:
      Empty.absurd(st.WOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v), st.as_word.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v, {==}, +p => {==}, e))
    case Bk.Term.Typ{_}:
      Empty.absurd(st.WOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v), st.as_word.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v, {==}, +p => {==}, e))
    case Bk.Term.Min{_, _}:
      Empty.absurd(st.WOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v), st.as_word.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v, {==}, +p => {==}, e))
    case Bk.Term.All{_, _, _}:
      Empty.absurd(st.WOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v), st.as_word.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v, {==}, +p => {==}, e))
    case Bk.Term.Lam{_, _}:
      Empty.absurd(st.WOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v), st.as_word.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v, {==}, +p => {==}, e))
    case Bk.Term.App{_, _, _}:
      Empty.absurd(st.WOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v), st.as_word.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v, {==}, +p => {==}, e))
    case Bk.Term.Sig{_, _, _}:
      Empty.absurd(st.WOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v), st.as_word.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v, {==}, +p => {==}, e))
    case Bk.Term.Tup{_, _, _}:
      Empty.absurd(st.WOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v), st.as_word.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v, {==}, +p => {==}, e))
    case Bk.Term.Prj{_}:
      Empty.absurd(st.WOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v), st.as_word.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v, {==}, +p => {==}, e))
    case Bk.Term.Enu{_}:
      Empty.absurd(st.WOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v), st.as_word.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v, {==}, +p => {==}, e))
    case Bk.Term.Mat{_, _, _}:
      Empty.absurd(st.WOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v), st.as_word.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v, {==}, +p => {==}, e))
    case Bk.Term.Efq{}:
      Empty.absurd(st.WOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v), st.as_word.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v, {==}, +p => {==}, e))
    case Bk.Term.Eql{_, _, _}:
      Empty.absurd(st.WOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v), st.as_word.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v, {==}, +p => {==}, e))
    case Bk.Term.Rfl{}:
      Empty.absurd(st.WOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v), st.as_word.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v, {==}, +p => {==}, e))
    case Bk.Term.Rwt{_, _, _}:
      Empty.absurd(st.WOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v), st.as_word.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, w, v, {==}, +p => {==}, e))

def st.as_word.ok.q(q: Bk.Quan, +a: Bk.Term, +rest: Bk.Term, +lim: Nat, +w: U32, +v: U32,
  e: {Mc.Img.as_word(lim, Bk.Term.Tup{q, a, rest}) == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>},
  f: @+k: List<&2, Word(8n)> -> {Mc.Img.as_word(lim, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest}) == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>} ->
    st.WOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest}, w, v)) ->
  st.WOk(lim, Bk.Term.Tup{q, a, rest}, w, v):
  match q:
    case Bk.Quan.Q1{}:
      st.as_word.ok.a(a, rest, lim, w, v, e, f)
    case Bk.Quan.Q0{}:
      Empty.absurd(st.WOk(lim, Bk.Term.Tup{Bk.Quan.Q0{}, a, rest}, w, v), st.as_word.none_t(lim, Bk.Term.Tup{Bk.Quan.Q0{}, a, rest}, w, v, {==}, +p => {==}, e))
    case Bk.Quan.Q2{}:
      Empty.absurd(st.WOk(lim, Bk.Term.Tup{Bk.Quan.Q2{}, a, rest}, w, v), st.as_word.none_t(lim, Bk.Term.Tup{Bk.Quan.Q2{}, a, rest}, w, v, {==}, +p => {==}, e))

def st.as_word.ok.t(t: Bk.Term, +lim: Nat, +w: U32, +v: U32,
  e: {Mc.Img.as_word(lim, t) == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>},
  f: @+k: List<&2, Word(8n)> -> @+rest: Bk.Term -> {Mc.Img.as_word(lim, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest}) == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>} ->
    st.WOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest}, w, v)) ->
  st.WOk(lim, t, w, v):
  match t:
    case Bk.Term.Tup{+q, +a, +rest}:
      st.as_word.ok.q(q, a, rest, lim, w, v, e, +k => e0 => f(k, rest, e0))
    case Bk.Term.Var{_}:
      Empty.absurd(st.WOk(lim, t, w, v), st.as_word.none_t(lim, t, w, v, {==}, +p => {==}, e))
    case Bk.Term.Ref{_}:
      Empty.absurd(st.WOk(lim, t, w, v), st.as_word.none_t(lim, t, w, v, {==}, +p => {==}, e))
    case Bk.Term.Ann{_, _}:
      Empty.absurd(st.WOk(lim, t, w, v), st.as_word.none_t(lim, t, w, v, {==}, +p => {==}, e))
    case Bk.Term.Let{_, _, _}:
      Empty.absurd(st.WOk(lim, t, w, v), st.as_word.none_t(lim, t, w, v, {==}, +p => {==}, e))
    case Bk.Term.Typ{_}:
      Empty.absurd(st.WOk(lim, t, w, v), st.as_word.none_t(lim, t, w, v, {==}, +p => {==}, e))
    case Bk.Term.Min{_, _}:
      Empty.absurd(st.WOk(lim, t, w, v), st.as_word.none_t(lim, t, w, v, {==}, +p => {==}, e))
    case Bk.Term.All{_, _, _}:
      Empty.absurd(st.WOk(lim, t, w, v), st.as_word.none_t(lim, t, w, v, {==}, +p => {==}, e))
    case Bk.Term.Lam{_, _}:
      Empty.absurd(st.WOk(lim, t, w, v), st.as_word.none_t(lim, t, w, v, {==}, +p => {==}, e))
    case Bk.Term.App{_, _, _}:
      Empty.absurd(st.WOk(lim, t, w, v), st.as_word.none_t(lim, t, w, v, {==}, +p => {==}, e))
    case Bk.Term.Sig{_, _, _}:
      Empty.absurd(st.WOk(lim, t, w, v), st.as_word.none_t(lim, t, w, v, {==}, +p => {==}, e))
    case Bk.Term.Prj{_}:
      Empty.absurd(st.WOk(lim, t, w, v), st.as_word.none_t(lim, t, w, v, {==}, +p => {==}, e))
    case Bk.Term.Enu{_}:
      Empty.absurd(st.WOk(lim, t, w, v), st.as_word.none_t(lim, t, w, v, {==}, +p => {==}, e))
    case Bk.Term.Lab{_}:
      Empty.absurd(st.WOk(lim, t, w, v), st.as_word.none_t(lim, t, w, v, {==}, +p => {==}, e))
    case Bk.Term.Mat{_, _, _}:
      Empty.absurd(st.WOk(lim, t, w, v), st.as_word.none_t(lim, t, w, v, {==}, +p => {==}, e))
    case Bk.Term.Efq{}:
      Empty.absurd(st.WOk(lim, t, w, v), st.as_word.none_t(lim, t, w, v, {==}, +p => {==}, e))
    case Bk.Term.Eql{_, _, _}:
      Empty.absurd(st.WOk(lim, t, w, v), st.as_word.none_t(lim, t, w, v, {==}, +p => {==}, e))
    case Bk.Term.Rfl{}:
      Empty.absurd(st.WOk(lim, t, w, v), st.as_word.none_t(lim, t, w, v, {==}, +p => {==}, e))
    case Bk.Term.Rwt{_, _, _}:
      Empty.absurd(st.WOk(lim, t, w, v), st.as_word.none_t(lim, t, w, v, {==}, +p => {==}, e))

def st.as_word.ok(lim: Nat, +hlim: N.Le(lim, 32n), +t: Bk.Term, +w: U32, +v: U32,
  e: {Mc.Img.as_word(lim, t) == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>}) -> st.WOk(lim, t, w, v):
  match lim:
    case 0n:
      st.as_word.ok.t(t, 0n, w, v, e, +k => +rest => +e0 =>
        K.bool.case(Sd.Name.is_eq(k, Pg.Program.name.wnil()) && Mc.Img.is_unit(rest),
          st.WOk(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest}, w, v),
          +ht =>
            +ek = CP.canon.name.is_eq.ok(k, Pg.Program.name.wnil(), K.bool.and_l(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Mc.Img.is_unit(rest), ht))
            +er = st.is_unit.ok(rest, K.bool.and_r(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Mc.Img.is_unit(rest), ht))
            +e1 = {(%ht :
              {Mc.Img.maybe_if(Mc.Img.WVal, _, _ => Some{Mc.Img.WVal{0, 0}}, u => None{}) == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>}; e0) :
              {Some{Mc.Img.WVal{0, 0}} == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>}}
            +ewv = st.mb.some_inj(Mc.Img.WVal, Mc.Img.WVal{0, 0}, Mc.Img.WVal{w, v}, e1)
            +ew = Equal.cong(Mc.Img.WVal, U32, z => st.wval.w(z), Mc.Img.WVal{0, 0}, Mc.Img.WVal{w, v}, ewv)
            +ev = Equal.cong(Mc.Img.WVal, U32, z => st.wval.v(z), Mc.Img.WVal{0, 0}, Mc.Img.WVal{w, v}, ewv)
            %ew : st.WOk(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest}, _, v)
            %ev : st.WOk(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest}, 0, _)
            %Equal.sym(List<&2, Word(8n)>, k, Pg.Program.name.wnil(), ek) : st.WOk(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, rest}, 0, 0)
            %Equal.sym(Bk.Term, rest, Bk.Term.Lab{Pg.Program.name.unit()}, er) : st.WOk(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wnil()}, _}, 0, 0)
            Tuple{Unit{}, Tuple{{==}, {==}}},
          +hf =>
            +e1 = {(%hf :
              {Mc.Img.maybe_if(Mc.Img.WVal, _, _ => Some{Mc.Img.WVal{0, 0}}, u => None{}) == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>}; e0) :
              {None{} == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>}}
            Empty.absurd(st.WOk(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest}, w, v), st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e1))))
    case 1n+(+p):
      st.as_word.ok.t(t, 1n+p, w, v, e, +k => +rest => +e0 =>
        K.bool.case(Sd.Name.is_eq(k, Pg.Program.name.wnil()) && Mc.Img.is_unit(rest),
          st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest}, w, v),
          +ht =>
            +ek = CP.canon.name.is_eq.ok(k, Pg.Program.name.wnil(), K.bool.and_l(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Mc.Img.is_unit(rest), ht))
            +er = st.is_unit.ok(rest, K.bool.and_r(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Mc.Img.is_unit(rest), ht))
            +e1 = {(%ht :
              {Mc.Img.maybe_if(Mc.Img.WVal, _, _ => Some{Mc.Img.WVal{0, 0}}, u => Mc.Img.as_word.wcon(k, rest, r => Mc.Img.as_word(p, r))) == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>}; e0) :
              {Some{Mc.Img.WVal{0, 0}} == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>}}
            +ewv = st.mb.some_inj(Mc.Img.WVal, Mc.Img.WVal{0, 0}, Mc.Img.WVal{w, v}, e1)
            +ew = Equal.cong(Mc.Img.WVal, U32, z => st.wval.w(z), Mc.Img.WVal{0, 0}, Mc.Img.WVal{w, v}, ewv)
            +ev = Equal.cong(Mc.Img.WVal, U32, z => st.wval.v(z), Mc.Img.WVal{0, 0}, Mc.Img.WVal{w, v}, ewv)
            %ew : st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest}, _, v)
            %ev : st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest}, 0, _)
            %Equal.sym(List<&2, Word(8n)>, k, Pg.Program.name.wnil(), ek) : st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, rest}, 0, 0)
            %Equal.sym(Bk.Term, rest, Bk.Term.Lab{Pg.Program.name.unit()}, er) : st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wnil()}, _}, 0, 0)
            Tuple{N.le_zero(1n+p), Tuple{{==}, {==}}},
          +hf =>
            +e1 = {(%hf :
              {Mc.Img.maybe_if(Mc.Img.WVal, _, _ => Some{Mc.Img.WVal{0, 0}}, u => Mc.Img.as_word.wcon(k, rest, r => Mc.Img.as_word(p, r))) == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>}; e0) :
              {Mc.Img.as_word.wcon(k, rest, r => Mc.Img.as_word(p, r)) == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>}}
            K.bool.case(Sd.Name.is_eq(k, Pg.Program.name.wcon()),
              st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest}, w, v),
              +hwc =>
                +ek = CP.canon.name.is_eq.ok(k, Pg.Program.name.wcon(), hwc)
                +e2 = {(%hwc :
                  {Mc.Img.maybe_if(Mc.Img.WVal, _, _ => Mc.Img.as_word.pair(rest, r => Mc.Img.as_word(p, r)), _ => None{}) == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>}; e1) :
                  {Mc.Img.as_word.pair(rest, r => Mc.Img.as_word(p, r)) == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>}}
                %Equal.sym(List<&2, Word(8n)>, k, Pg.Program.name.wcon(), ek) : st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, rest}, w, v)
                st.as_word.pair.ok(rest, p, hlim, w, v, e2,
                  +r => +w0 => +v0 => er => st.as_word.ok(p, N.le_succ(p, 31n, hlim), r, w0, v0, er)),
              +hnwc =>
                +e2 = {(%hnwc :
                  {Mc.Img.maybe_if(Mc.Img.WVal, _, _ => Mc.Img.as_word.pair(rest, r => Mc.Img.as_word(p, r)), _ => None{}) == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>}; e1) :
                  {None{} == Some{Mc.Img.WVal{w, v}} : Maybe<&2, Mc.Img.WVal>}}
                Empty.absurd(st.WOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest}, w, v),
                  st.mb.none_ne_some(Mc.Img.WVal, Mc.Img.WVal{w, v}, e2)))))

def st.NOk(+lim: Nat, +t: Bk.Term, +n: U32) -> Data:
  st.P2(N.Le(U32.to_nat(n), lim), {Hp.V.nat(U32.to_nat(n)) == t : Bk.Term})

def st.as_nat.inc.ok(mr: Maybe<&2, U32>, +p: Nat, +hp63: N.Le(p, 63n), +r: Bk.Term, +u: Bk.Term, +n: U32,
  +eu: {u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term},
  e3: {Mc.Img.as_nat.inc(mr) == Some{n} : Maybe<&2, U32>},
  emr: {Mc.Img.as_nat(p, r) == mr : Maybe<&2, U32>},
  ih: @+n0: U32 -> {Mc.Img.as_nat(p, r) == Some{n0} : Maybe<&2, U32>} -> st.NOk(p, r, n0)) ->
  st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, r, u}}, n):
  match mr:
    case None{}:
      Empty.absurd(st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, r, u}}, n),
        st.mb.none_ne_some(U32, n, e3))
    case Some{+n0}:
      +res0 = ih(n0, emr)
      +hn0 = st.p2.fst(N.Le(U32.to_nat(n0), p), {Hp.V.nat(U32.to_nat(n0)) == r : Bk.Term}, res0)
      +er0 = st.p2.snd(N.Le(U32.to_nat(n0), p), {Hp.V.nat(U32.to_nat(n0)) == r : Bk.Term}, res0)
      +en = st.mb.some_inj(U32, U32.inc(n0), n, e3)
      %en : st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, r, u}}, _)
      +einc = img.u32.inc_nat(n0, 64, N.le_trans(U32.to_nat(n0), p, 63n, hn0, hp63))
      +hn = N.le_rw_l(1n+U32.to_nat(n0), U32.to_nat(U32.inc(n0)), 1n+p,
        Equal.sym(Nat, U32.to_nat(U32.inc(n0)), 1n+U32.to_nat(n0), einc), hn0)
      +et = Equal.trans(Bk.Term, Hp.V.nat(U32.to_nat(U32.inc(n0))), Hp.V.nat(1n+U32.to_nat(n0)),
        Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, r, u}},
        Equal.cong(Nat, Bk.Term, z => Hp.V.nat(z), U32.to_nat(U32.inc(n0)), 1n+U32.to_nat(n0), einc),
        {
          %Equal.sym(Bk.Term, Hp.V.nat(U32.to_nat(n0)), r, er0) :
            {Pg.Program.ctor(Mc.Img.name.succ(), [_]) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, r, u}} : Bk.Term}
          %Equal.sym(Bk.Term, u, Bk.Term.Lab{Pg.Program.name.unit()}, eu) :
            {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, r, Bk.Term.Lab{Pg.Program.name.unit()}}} ==
             Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, r, _}} : Bk.Term}
          {==}
        : {Hp.V.nat(1n+U32.to_nat(n0)) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, r, u}} : Bk.Term}})
      Tuple{hn, et}

def st.as_nat.pair.ok.q(q: Bk.Quan, +r: Bk.Term, +u: Bk.Term, +p: Nat, +hp63: N.Le(p, 63n), +n: U32,
  +e2: {Mc.Img.as_nat.pair(Bk.Term.Tup{q, r, u}, r0 => Mc.Img.as_nat(p, r0)) == Some{n} : Maybe<&2, U32>},
  ih: @+r0: Bk.Term -> @+n0: U32 -> {Mc.Img.as_nat(p, r0) == Some{n0} : Maybe<&2, U32>} -> st.NOk(p, r0, n0)) ->
  st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{q, r, u}}, n):
  match q:
    case Bk.Quan.Q1{}:
      K.bool.case(Mc.Img.is_unit(u),
        st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, r, u}}, n),
        +hu =>
          +eu = st.is_unit.ok(u, hu)
          +e3 = {(%hu :
            {Mc.Img.maybe_if(U32, _, _ => Mc.Img.as_nat.inc(Mc.Img.as_nat(p, r)), _ => None{}) == Some{n} : Maybe<&2, U32>}; e2) :
            {Mc.Img.as_nat.inc(Mc.Img.as_nat(p, r)) == Some{n} : Maybe<&2, U32>}}
          st.as_nat.inc.ok(Mc.Img.as_nat(p, r), p, hp63, r, u, n, eu, e3, {==}, ih(r)),
        +hnu =>
          +e3 = {(%hnu :
            {Mc.Img.maybe_if(U32, _, _ => Mc.Img.as_nat.inc(Mc.Img.as_nat(p, r)), _ => None{}) == Some{n} : Maybe<&2, U32>}; e2) :
            {None{} == Some{n} : Maybe<&2, U32>}}
          Empty.absurd(st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, r, u}}, n),
            st.mb.none_ne_some(U32, n, e3)))
    case Bk.Quan.Q0{}:
      Empty.absurd(st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q0{}, r, u}}, n), st.mb.none_ne_some(U32, n, e2))
    case Bk.Quan.Q2{}:
      Empty.absurd(st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q2{}, r, u}}, n), st.mb.none_ne_some(U32, n, e2))

def st.as_nat.pair.ok(rest: Bk.Term, +p: Nat, +hp63: N.Le(p, 63n), +n: U32,
  e2: {Mc.Img.as_nat.pair(rest, r => Mc.Img.as_nat(p, r)) == Some{n} : Maybe<&2, U32>},
  ih: @+r: Bk.Term -> @+n0: U32 -> {Mc.Img.as_nat(p, r) == Some{n0} : Maybe<&2, U32>} -> st.NOk(p, r, n0)) ->
  st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, rest}, n):
  match rest:
    case Bk.Term.Tup{+q, +r, +u}:
      st.as_nat.pair.ok.q(q, r, u, p, hp63, n, e2, ih)
    case Bk.Term.Var{_}:
      Empty.absurd(st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, rest}, n), st.mb.none_ne_some(U32, n, e2))
    case Bk.Term.Ref{_}:
      Empty.absurd(st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, rest}, n), st.mb.none_ne_some(U32, n, e2))
    case Bk.Term.Ann{_, _}:
      Empty.absurd(st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, rest}, n), st.mb.none_ne_some(U32, n, e2))
    case Bk.Term.Let{_, _, _}:
      Empty.absurd(st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, rest}, n), st.mb.none_ne_some(U32, n, e2))
    case Bk.Term.Typ{_}:
      Empty.absurd(st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, rest}, n), st.mb.none_ne_some(U32, n, e2))
    case Bk.Term.Min{_, _}:
      Empty.absurd(st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, rest}, n), st.mb.none_ne_some(U32, n, e2))
    case Bk.Term.All{_, _, _}:
      Empty.absurd(st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, rest}, n), st.mb.none_ne_some(U32, n, e2))
    case Bk.Term.Lam{_, _}:
      Empty.absurd(st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, rest}, n), st.mb.none_ne_some(U32, n, e2))
    case Bk.Term.App{_, _, _}:
      Empty.absurd(st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, rest}, n), st.mb.none_ne_some(U32, n, e2))
    case Bk.Term.Sig{_, _, _}:
      Empty.absurd(st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, rest}, n), st.mb.none_ne_some(U32, n, e2))
    case Bk.Term.Prj{_}:
      Empty.absurd(st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, rest}, n), st.mb.none_ne_some(U32, n, e2))
    case Bk.Term.Enu{_}:
      Empty.absurd(st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, rest}, n), st.mb.none_ne_some(U32, n, e2))
    case Bk.Term.Lab{_}:
      Empty.absurd(st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, rest}, n), st.mb.none_ne_some(U32, n, e2))
    case Bk.Term.Mat{_, _, _}:
      Empty.absurd(st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, rest}, n), st.mb.none_ne_some(U32, n, e2))
    case Bk.Term.Efq{}:
      Empty.absurd(st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, rest}, n), st.mb.none_ne_some(U32, n, e2))
    case Bk.Term.Eql{_, _, _}:
      Empty.absurd(st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, rest}, n), st.mb.none_ne_some(U32, n, e2))
    case Bk.Term.Rfl{}:
      Empty.absurd(st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, rest}, n), st.mb.none_ne_some(U32, n, e2))
    case Bk.Term.Rwt{_, _, _}:
      Empty.absurd(st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, rest}, n), st.mb.none_ne_some(U32, n, e2))

def st.as_nat.none_t(lim: Nat, +t: Bk.Term, +n: U32,
  e0: {Mc.Img.as_nat(0n, t) == None{} : Maybe<&2, U32>},
  e1: @+p: Nat -> {Mc.Img.as_nat(1n+p, t) == None{} : Maybe<&2, U32>},
  e: {Mc.Img.as_nat(lim, t) == Some{n} : Maybe<&2, U32>}) -> Empty:
  match lim:
    case 0n:
      st.mb.none_ne_some(U32, n, Equal.trans(Maybe<&2, U32>, None{}, Mc.Img.as_nat(0n, t), Some{n},
        Equal.sym(Maybe<&2, U32>, Mc.Img.as_nat(0n, t), None{}, e0), e))
    case 1n+p:
      st.mb.none_ne_some(U32, n, Equal.trans(Maybe<&2, U32>, None{}, Mc.Img.as_nat(1n+p, t), Some{n},
        Equal.sym(Maybe<&2, U32>, Mc.Img.as_nat(1n+p, t), None{}, e1(p)), e))

def st.as_nat.ok.a(a: Bk.Term, +rest: Bk.Term, +lim: Nat, +n: U32,
  e: {Mc.Img.as_nat(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}) == Some{n} : Maybe<&2, U32>},
  f: @+k: List<&2, Word(8n)> -> {Mc.Img.as_nat(lim, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest}) == Some{n} : Maybe<&2, U32>} ->
    st.NOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest}, n)) ->
  st.NOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n):
  match a:
    case Bk.Term.Lab{+k}:
      f(k, e)
    case Bk.Term.Var{_}:
      Empty.absurd(st.NOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n), st.as_nat.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n, {==}, +p => {==}, e))
    case Bk.Term.Ref{_}:
      Empty.absurd(st.NOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n), st.as_nat.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n, {==}, +p => {==}, e))
    case Bk.Term.Ann{_, _}:
      Empty.absurd(st.NOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n), st.as_nat.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n, {==}, +p => {==}, e))
    case Bk.Term.Let{_, _, _}:
      Empty.absurd(st.NOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n), st.as_nat.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n, {==}, +p => {==}, e))
    case Bk.Term.Typ{_}:
      Empty.absurd(st.NOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n), st.as_nat.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n, {==}, +p => {==}, e))
    case Bk.Term.Min{_, _}:
      Empty.absurd(st.NOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n), st.as_nat.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n, {==}, +p => {==}, e))
    case Bk.Term.All{_, _, _}:
      Empty.absurd(st.NOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n), st.as_nat.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n, {==}, +p => {==}, e))
    case Bk.Term.Lam{_, _}:
      Empty.absurd(st.NOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n), st.as_nat.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n, {==}, +p => {==}, e))
    case Bk.Term.App{_, _, _}:
      Empty.absurd(st.NOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n), st.as_nat.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n, {==}, +p => {==}, e))
    case Bk.Term.Sig{_, _, _}:
      Empty.absurd(st.NOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n), st.as_nat.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n, {==}, +p => {==}, e))
    case Bk.Term.Tup{_, _, _}:
      Empty.absurd(st.NOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n), st.as_nat.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n, {==}, +p => {==}, e))
    case Bk.Term.Prj{_}:
      Empty.absurd(st.NOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n), st.as_nat.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n, {==}, +p => {==}, e))
    case Bk.Term.Enu{_}:
      Empty.absurd(st.NOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n), st.as_nat.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n, {==}, +p => {==}, e))
    case Bk.Term.Mat{_, _, _}:
      Empty.absurd(st.NOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n), st.as_nat.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n, {==}, +p => {==}, e))
    case Bk.Term.Efq{}:
      Empty.absurd(st.NOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n), st.as_nat.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n, {==}, +p => {==}, e))
    case Bk.Term.Eql{_, _, _}:
      Empty.absurd(st.NOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n), st.as_nat.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n, {==}, +p => {==}, e))
    case Bk.Term.Rfl{}:
      Empty.absurd(st.NOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n), st.as_nat.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n, {==}, +p => {==}, e))
    case Bk.Term.Rwt{_, _, _}:
      Empty.absurd(st.NOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n), st.as_nat.none_t(lim, Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, n, {==}, +p => {==}, e))

def st.as_nat.ok.q(q: Bk.Quan, +a: Bk.Term, +rest: Bk.Term, +lim: Nat, +n: U32,
  e: {Mc.Img.as_nat(lim, Bk.Term.Tup{q, a, rest}) == Some{n} : Maybe<&2, U32>},
  f: @+k: List<&2, Word(8n)> -> {Mc.Img.as_nat(lim, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest}) == Some{n} : Maybe<&2, U32>} ->
    st.NOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest}, n)) ->
  st.NOk(lim, Bk.Term.Tup{q, a, rest}, n):
  match q:
    case Bk.Quan.Q1{}:
      st.as_nat.ok.a(a, rest, lim, n, e, f)
    case Bk.Quan.Q0{}:
      Empty.absurd(st.NOk(lim, Bk.Term.Tup{Bk.Quan.Q0{}, a, rest}, n), st.as_nat.none_t(lim, Bk.Term.Tup{Bk.Quan.Q0{}, a, rest}, n, {==}, +p => {==}, e))
    case Bk.Quan.Q2{}:
      Empty.absurd(st.NOk(lim, Bk.Term.Tup{Bk.Quan.Q2{}, a, rest}, n), st.as_nat.none_t(lim, Bk.Term.Tup{Bk.Quan.Q2{}, a, rest}, n, {==}, +p => {==}, e))

def st.as_nat.ok.t(t: Bk.Term, +lim: Nat, +n: U32,
  e: {Mc.Img.as_nat(lim, t) == Some{n} : Maybe<&2, U32>},
  f: @+k: List<&2, Word(8n)> -> @+rest: Bk.Term -> {Mc.Img.as_nat(lim, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest}) == Some{n} : Maybe<&2, U32>} ->
    st.NOk(lim, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest}, n)) ->
  st.NOk(lim, t, n):
  match t:
    case Bk.Term.Tup{+q, +a, +rest}:
      st.as_nat.ok.q(q, a, rest, lim, n, e, +k => e0 => f(k, rest, e0))
    case Bk.Term.Var{_}:
      Empty.absurd(st.NOk(lim, t, n), st.as_nat.none_t(lim, t, n, {==}, +p => {==}, e))
    case Bk.Term.Ref{_}:
      Empty.absurd(st.NOk(lim, t, n), st.as_nat.none_t(lim, t, n, {==}, +p => {==}, e))
    case Bk.Term.Ann{_, _}:
      Empty.absurd(st.NOk(lim, t, n), st.as_nat.none_t(lim, t, n, {==}, +p => {==}, e))
    case Bk.Term.Let{_, _, _}:
      Empty.absurd(st.NOk(lim, t, n), st.as_nat.none_t(lim, t, n, {==}, +p => {==}, e))
    case Bk.Term.Typ{_}:
      Empty.absurd(st.NOk(lim, t, n), st.as_nat.none_t(lim, t, n, {==}, +p => {==}, e))
    case Bk.Term.Min{_, _}:
      Empty.absurd(st.NOk(lim, t, n), st.as_nat.none_t(lim, t, n, {==}, +p => {==}, e))
    case Bk.Term.All{_, _, _}:
      Empty.absurd(st.NOk(lim, t, n), st.as_nat.none_t(lim, t, n, {==}, +p => {==}, e))
    case Bk.Term.Lam{_, _}:
      Empty.absurd(st.NOk(lim, t, n), st.as_nat.none_t(lim, t, n, {==}, +p => {==}, e))
    case Bk.Term.App{_, _, _}:
      Empty.absurd(st.NOk(lim, t, n), st.as_nat.none_t(lim, t, n, {==}, +p => {==}, e))
    case Bk.Term.Sig{_, _, _}:
      Empty.absurd(st.NOk(lim, t, n), st.as_nat.none_t(lim, t, n, {==}, +p => {==}, e))
    case Bk.Term.Prj{_}:
      Empty.absurd(st.NOk(lim, t, n), st.as_nat.none_t(lim, t, n, {==}, +p => {==}, e))
    case Bk.Term.Enu{_}:
      Empty.absurd(st.NOk(lim, t, n), st.as_nat.none_t(lim, t, n, {==}, +p => {==}, e))
    case Bk.Term.Lab{_}:
      Empty.absurd(st.NOk(lim, t, n), st.as_nat.none_t(lim, t, n, {==}, +p => {==}, e))
    case Bk.Term.Mat{_, _, _}:
      Empty.absurd(st.NOk(lim, t, n), st.as_nat.none_t(lim, t, n, {==}, +p => {==}, e))
    case Bk.Term.Efq{}:
      Empty.absurd(st.NOk(lim, t, n), st.as_nat.none_t(lim, t, n, {==}, +p => {==}, e))
    case Bk.Term.Eql{_, _, _}:
      Empty.absurd(st.NOk(lim, t, n), st.as_nat.none_t(lim, t, n, {==}, +p => {==}, e))
    case Bk.Term.Rfl{}:
      Empty.absurd(st.NOk(lim, t, n), st.as_nat.none_t(lim, t, n, {==}, +p => {==}, e))
    case Bk.Term.Rwt{_, _, _}:
      Empty.absurd(st.NOk(lim, t, n), st.as_nat.none_t(lim, t, n, {==}, +p => {==}, e))

def st.as_nat.ok(lim: Nat, +hlim: N.Le(lim, 64n), +t: Bk.Term, +n: U32,
  e: {Mc.Img.as_nat(lim, t) == Some{n} : Maybe<&2, U32>}) -> st.NOk(lim, t, n):
  match lim:
    case 0n:
      st.as_nat.ok.t(t, 0n, n, e, +k => +rest => +e0 =>
        K.bool.case(Sd.Name.is_eq(k, Mc.Img.name.zero()) && Mc.Img.is_unit(rest),
          st.NOk(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest}, n),
          +ht =>
            +ek = CP.canon.name.is_eq.ok(k, Mc.Img.name.zero(), K.bool.and_l(Sd.Name.is_eq(k, Mc.Img.name.zero()), Mc.Img.is_unit(rest), ht))
            +er = st.is_unit.ok(rest, K.bool.and_r(Sd.Name.is_eq(k, Mc.Img.name.zero()), Mc.Img.is_unit(rest), ht))
            +e1 = {(%ht :
              {Mc.Img.maybe_if(U32, _, _ => Some{0}, u => None{}) == Some{n} : Maybe<&2, U32>}; e0) :
              {Some{0} == Some{n} : Maybe<&2, U32>}}
            +en = st.mb.some_inj(U32, 0, n, e1)
            %en : st.NOk(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest}, _)
            %Equal.sym(List<&2, Word(8n)>, k, Mc.Img.name.zero(), ek) : st.NOk(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, rest}, 0)
            %Equal.sym(Bk.Term, rest, Bk.Term.Lab{Pg.Program.name.unit()}, er) : st.NOk(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.zero()}, _}, 0)
            Tuple{Unit{}, {==}},
          +hf =>
            +e1 = {(%hf :
              {Mc.Img.maybe_if(U32, _, _ => Some{0}, u => None{}) == Some{n} : Maybe<&2, U32>}; e0) :
              {None{} == Some{n} : Maybe<&2, U32>}}
            Empty.absurd(st.NOk(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest}, n), st.mb.none_ne_some(U32, n, e1))))
    case 1n+(+p):
      st.as_nat.ok.t(t, 1n+p, n, e, +k => +rest => +e0 =>
        K.bool.case(Sd.Name.is_eq(k, Mc.Img.name.zero()) && Mc.Img.is_unit(rest),
          st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest}, n),
          +ht =>
            +ek = CP.canon.name.is_eq.ok(k, Mc.Img.name.zero(), K.bool.and_l(Sd.Name.is_eq(k, Mc.Img.name.zero()), Mc.Img.is_unit(rest), ht))
            +er = st.is_unit.ok(rest, K.bool.and_r(Sd.Name.is_eq(k, Mc.Img.name.zero()), Mc.Img.is_unit(rest), ht))
            +e1 = {(%ht :
              {Mc.Img.maybe_if(U32, _, _ => Some{0}, u => Mc.Img.as_nat.succ(k, rest, r => Mc.Img.as_nat(p, r))) == Some{n} : Maybe<&2, U32>}; e0) :
              {Some{0} == Some{n} : Maybe<&2, U32>}}
            +en = st.mb.some_inj(U32, 0, n, e1)
            %en : st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest}, _)
            %Equal.sym(List<&2, Word(8n)>, k, Mc.Img.name.zero(), ek) : st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, rest}, 0)
            %Equal.sym(Bk.Term, rest, Bk.Term.Lab{Pg.Program.name.unit()}, er) : st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.zero()}, _}, 0)
            Tuple{N.le_zero(1n+p), {==}},
          +hf =>
            +e1 = {(%hf :
              {Mc.Img.maybe_if(U32, _, _ => Some{0}, u => Mc.Img.as_nat.succ(k, rest, r => Mc.Img.as_nat(p, r))) == Some{n} : Maybe<&2, U32>}; e0) :
              {Mc.Img.as_nat.succ(k, rest, r => Mc.Img.as_nat(p, r)) == Some{n} : Maybe<&2, U32>}}
            K.bool.case(Sd.Name.is_eq(k, Mc.Img.name.succ()),
              st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest}, n),
              +hs =>
                +ek = CP.canon.name.is_eq.ok(k, Mc.Img.name.succ(), hs)
                +e2 = {(%hs :
                  {Mc.Img.maybe_if(U32, _, _ => Mc.Img.as_nat.pair(rest, r => Mc.Img.as_nat(p, r)), _ => None{}) == Some{n} : Maybe<&2, U32>}; e1) :
                  {Mc.Img.as_nat.pair(rest, r => Mc.Img.as_nat(p, r)) == Some{n} : Maybe<&2, U32>}}
                %Equal.sym(List<&2, Word(8n)>, k, Mc.Img.name.succ(), ek) : st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, rest}, n)
                st.as_nat.pair.ok(rest, p, hlim, n, e2,
                  +r => +n0 => er => st.as_nat.ok(p, N.le_succ(p, 63n, hlim), r, n0, er)),
              +hns =>
                +e2 = {(%hns :
                  {Mc.Img.maybe_if(U32, _, _ => Mc.Img.as_nat.pair(rest, r => Mc.Img.as_nat(p, r)), _ => None{}) == Some{n} : Maybe<&2, U32>}; e1) :
                  {None{} == Some{n} : Maybe<&2, U32>}}
                Empty.absurd(st.NOk(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest}, n),
                  st.mb.none_ne_some(U32, n, e2)))))

type st.FoldRes<-t: Bk.Term, -cell: Cr.Cir.Cell> is Type:
  st.FoldRes.word{+w: U32, +v: U32,
    ecell: {cell == Cr.Cir.Cell{1875, 0, w, v} : Cr.Cir.Cell},
    hok: {Hp.V.word.ok(w, v) == True{} : Bool},
    et: {Hp.V.word(U32.to_nat(w), v) == t : Bk.Term}}
  st.FoldRes.u32{+v: U32,
    ecell: {cell == Cr.Cir.Cell{1876, 0, v, 0} : Cr.Cir.Cell},
    et: {Hp.V.u32(v) == t : Bk.Term}}
  st.FoldRes.nat{+n: U32,
    ecell: {cell == Cr.Cir.Cell{1877, 0, n, 0} : Cr.Cir.Cell},
    et: {Hp.V.nat(U32.to_nat(n)) == t : Bk.Term}}

def st.fold.u32.mw(mw: Maybe<&2, Mc.Img.WVal>, +wt: Bk.Term, +u: Bk.Term, +cell: Cr.Cir.Cell,
  +eu: {u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term},
  +e1: {Mc.Img.fold.u32(mw) == Some{cell} : Maybe<&2, Cr.Cir.Cell>},
  emw: {Mc.Img.as_word(32n, wt) == mw : Maybe<&2, Mc.Img.WVal>}) ->
  st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, Bk.Term.Tup{Bk.Quan.Q1{}, wt, u}}, cell>:
  match mw:
    case None{}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, Bk.Term.Tup{Bk.Quan.Q1{}, wt, u}}, cell>,
        st.mb.none_ne_some(Cr.Cir.Cell, cell, e1))
    case Some{Mc.Img.WVal{+w, +v}}:
      +wres = st.as_word.ok(32n, Unit{}, wt, w, v, emw)
      +wresb = st.p2.snd(N.Le(U32.to_nat(w), 32n), st.P2({U32.shrn(v, U32.to_nat(w)) == 0 : U32}, {Hp.V.word(U32.to_nat(w), v) == wt : Bk.Term}), wres)
      +ewt = st.p2.snd({U32.shrn(v, U32.to_nat(w)) == 0 : U32}, {Hp.V.word(U32.to_nat(w), v) == wt : Bk.Term}, wresb)
      K.bool.case(U32.is_eq(w, 32),
        st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, Bk.Term.Tup{Bk.Quan.Q1{}, wt, u}}, cell>,
        +hw32 =>
          +ew32 = img.u32.eq_ok(w, 32, hw32)
          +e2 = {(%hw32 :
            {Bool.pick(Maybe<&2, Cr.Cir.Cell>, _, Some{Cr.Cir.Cell{1876, 0, v, 0}}, None{}) == Some{cell} : Maybe<&2, Cr.Cir.Cell>}; e1) :
            {Some{Cr.Cir.Cell{1876, 0, v, 0}} == Some{cell} : Maybe<&2, Cr.Cir.Cell>}}
          +ec = Equal.sym(Cr.Cir.Cell, Cr.Cir.Cell{1876, 0, v, 0}, cell, st.mb.some_inj(Cr.Cir.Cell, Cr.Cir.Cell{1876, 0, v, 0}, cell, e2))
          +ewt32 = Equal.trans(Bk.Term, Hp.V.word(32n, v), Hp.V.word(U32.to_nat(w), v), wt,
            Equal.cong(U32, Bk.Term, z => Hp.V.word(U32.to_nat(z), v), 32, w, Equal.sym(U32, w, 32, ew32)), ewt)
          +et : {Hp.V.u32(v) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, Bk.Term.Tup{Bk.Quan.Q1{}, wt, u}} : Bk.Term} = {
            %Equal.sym(Bk.Term, Hp.V.word(32n, v), wt, ewt32) :
              {Pg.Program.ctor(Mc.Img.name.u32(), [_]) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, Bk.Term.Tup{Bk.Quan.Q1{}, wt, u}} : Bk.Term}
            %Equal.sym(Bk.Term, u, Bk.Term.Lab{Pg.Program.name.unit()}, eu) :
              {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, Bk.Term.Tup{Bk.Quan.Q1{}, wt, Bk.Term.Lab{Pg.Program.name.unit()}}} ==
               Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, Bk.Term.Tup{Bk.Quan.Q1{}, wt, _}} : Bk.Term}
            {==}
          : {Hp.V.u32(v) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, Bk.Term.Tup{Bk.Quan.Q1{}, wt, u}} : Bk.Term}}
          st.FoldRes.u32{v, ec, et},
        +hnw32 =>
          +e2 = {(%hnw32 :
            {Bool.pick(Maybe<&2, Cr.Cir.Cell>, _, Some{Cr.Cir.Cell{1876, 0, v, 0}}, None{}) == Some{cell} : Maybe<&2, Cr.Cir.Cell>}; e1) :
            {None{} == Some{cell} : Maybe<&2, Cr.Cir.Cell>}}
          Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, Bk.Term.Tup{Bk.Quan.Q1{}, wt, u}}, cell>,
            st.mb.none_ne_some(Cr.Cir.Cell, cell, e2)))

def st.fold.u32.ok.q(q: Bk.Quan, +wt: Bk.Term, +u: Bk.Term, +cell: Cr.Cir.Cell,
  +e: {Mc.Img.fold.u32.of(Bk.Term.Tup{q, wt, u}) == Some{cell} : Maybe<&2, Cr.Cir.Cell>}) ->
  st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, Bk.Term.Tup{q, wt, u}}, cell>:
  match q:
    case Bk.Quan.Q1{}:
      K.bool.case(Mc.Img.is_unit(u),
        st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, Bk.Term.Tup{Bk.Quan.Q1{}, wt, u}}, cell>,
        +hu =>
          +eu = st.is_unit.ok(u, hu)
          +e1 = {(%hu :
            {Mc.Img.maybe_if(Cr.Cir.Cell, _, _ => Mc.Img.fold.u32(Mc.Img.as_word(32n, wt)), _ => None{}) == Some{cell} : Maybe<&2, Cr.Cir.Cell>}; e) :
            {Mc.Img.fold.u32(Mc.Img.as_word(32n, wt)) == Some{cell} : Maybe<&2, Cr.Cir.Cell>}}
          st.fold.u32.mw(Mc.Img.as_word(32n, wt), wt, u, cell, eu, e1, {==}),
        +hnu =>
          +e1 = {(%hnu :
            {Mc.Img.maybe_if(Cr.Cir.Cell, _, _ => Mc.Img.fold.u32(Mc.Img.as_word(32n, wt)), _ => None{}) == Some{cell} : Maybe<&2, Cr.Cir.Cell>}; e) :
            {None{} == Some{cell} : Maybe<&2, Cr.Cir.Cell>}}
          Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, Bk.Term.Tup{Bk.Quan.Q1{}, wt, u}}, cell>,
            st.mb.none_ne_some(Cr.Cir.Cell, cell, e1)))
    case Bk.Quan.Q0{}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, Bk.Term.Tup{Bk.Quan.Q0{}, wt, u}}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Quan.Q2{}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, Bk.Term.Tup{Bk.Quan.Q2{}, wt, u}}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))

def st.fold.u32.ok(+rest: Bk.Term, +cell: Cr.Cir.Cell, e: {Mc.Img.fold.u32.of(rest) == Some{cell} : Maybe<&2, Cr.Cir.Cell>}) ->
  st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, rest}, cell>:
  match rest:
    case Bk.Term.Tup{+q, +wt, +u}:
      st.fold.u32.ok.q(q, wt, u, cell, e)
    case Bk.Term.Var{_}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Ref{_}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Ann{_, _}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Let{_, _, _}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Typ{_}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Min{_, _}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.All{_, _, _}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Lam{_, _}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.App{_, _, _}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Sig{_, _, _}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Prj{_}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Enu{_}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Lab{_}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Mat{_, _, _}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Efq{}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Eql{_, _, _}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Rfl{}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Rwt{_, _, _}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.u32()}, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))

def st.fold.word.mw(mw: Maybe<&2, Mc.Img.WVal>, +t: Bk.Term, +cell: Cr.Cir.Cell,
  e: {Mc.Img.fold.word(mw) == Some{cell} : Maybe<&2, Cr.Cir.Cell>},
  emw: {Mc.Img.as_word(32n, t) == mw : Maybe<&2, Mc.Img.WVal>}) ->
  st.FoldRes<t, cell>:
  match mw:
    case None{}:
      Empty.absurd(st.FoldRes<t, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Some{Mc.Img.WVal{+w, +v}}:
      +wres = st.as_word.ok(32n, Unit{}, t, w, v, emw)
      +hw = st.p2.fst(N.Le(U32.to_nat(w), 32n), st.P2({U32.shrn(v, U32.to_nat(w)) == 0 : U32}, {Hp.V.word(U32.to_nat(w), v) == t : Bk.Term}), wres)
      +wresb = st.p2.snd(N.Le(U32.to_nat(w), 32n), st.P2({U32.shrn(v, U32.to_nat(w)) == 0 : U32}, {Hp.V.word(U32.to_nat(w), v) == t : Bk.Term}), wres)
      +hz = st.p2.fst({U32.shrn(v, U32.to_nat(w)) == 0 : U32}, {Hp.V.word(U32.to_nat(w), v) == t : Bk.Term}, wresb)
      +et = st.p2.snd({U32.shrn(v, U32.to_nat(w)) == 0 : U32}, {Hp.V.word(U32.to_nat(w), v) == t : Bk.Term}, wresb)
      +ec = Equal.sym(Cr.Cir.Cell, Cr.Cir.Cell{1875, 0, w, v}, cell, st.mb.some_inj(Cr.Cir.Cell, Cr.Cir.Cell{1875, 0, w, v}, cell, e))
      +hok = K.bool.and_i(U32.is_le(w, 32), U32.is_zero(U32.shrn(v, U32.to_nat(w))), st.le.to(w, 32, hw),
        Equal.cong(U32, Bool, z => U32.is_zero(z), U32.shrn(v, U32.to_nat(w)), 0, hz))
      st.FoldRes.word{w, v, ec, hok, et}

def st.fold.word.ok(+t: Bk.Term, +cell: Cr.Cir.Cell, e: {Mc.Img.fold.word(Mc.Img.as_word(32n, t)) == Some{cell} : Maybe<&2, Cr.Cir.Cell>}) ->
  st.FoldRes<t, cell>:
  st.fold.word.mw(Mc.Img.as_word(32n, t), t, cell, e, {==})

def st.fold.nat.mn(mn: Maybe<&2, U32>, +t: Bk.Term, +cell: Cr.Cir.Cell,
  e: {Mc.Img.fold.nat(mn) == Some{cell} : Maybe<&2, Cr.Cir.Cell>},
  emn: {Mc.Img.as_nat(64n, t) == mn : Maybe<&2, U32>}) ->
  st.FoldRes<t, cell>:
  match mn:
    case None{}:
      Empty.absurd(st.FoldRes<t, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Some{+n}:
      +nres = st.as_nat.ok(64n, Unit{}, t, n, emn)
      +et = st.p2.snd(N.Le(U32.to_nat(n), 64n), {Hp.V.nat(U32.to_nat(n)) == t : Bk.Term}, nres)
      +ec = Equal.sym(Cr.Cir.Cell, Cr.Cir.Cell{1877, 0, n, 0}, cell, st.mb.some_inj(Cr.Cir.Cell, Cr.Cir.Cell{1877, 0, n, 0}, cell, e))
      st.FoldRes.nat{n, ec, et}

def st.fold.nat.ok(+t: Bk.Term, +cell: Cr.Cir.Cell, e: {Mc.Img.fold.nat(Mc.Img.as_nat(64n, t)) == Some{cell} : Maybe<&2, Cr.Cir.Cell>}) ->
  st.FoldRes<t, cell>:
  st.fold.nat.mn(Mc.Img.as_nat(64n, t), t, cell, e, {==})

def st.fold.if.elim(ok: Bool, then: Unit -> Maybe<&2, Cr.Cir.Cell>, other: Unit -> Maybe<&2, Cr.Cir.Cell>, +cell: Cr.Cir.Cell,
  -G: Type,
  e: {Mc.Img.maybe_if(Cr.Cir.Cell, ok, then, other) == Some{cell} : Maybe<&2, Cr.Cir.Cell>},
  ht: {ok == True{} : Bool} -> {then(Unit{}) == Some{cell} : Maybe<&2, Cr.Cir.Cell>} -> G,
  hf: {ok == False{} : Bool} -> {other(Unit{}) == Some{cell} : Maybe<&2, Cr.Cir.Cell>} -> G) -> G:
  match ok:
    case True{}:
      ht({==}, e)
    case False{}:
      hf({==}, e)

def st.fold.ok.k(nm: List<&2, Word(8n)>, +rest: Bk.Term, +cell: Cr.Cir.Cell,
  e: {Mc.Img.fold(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{nm}, rest}) == Some{cell} : Maybe<&2, Cr.Cir.Cell>}) ->
  st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{nm}, rest}, cell>:
  match nm:
    case Nil{}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nil{}}, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Con{+b, +bs}:
      +k = {Con{b, bs} : List<&2, Word(8n)>}
      +t0 = {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, rest} : Bk.Term}
      st.fold.if.elim(U32.is_eq(Sd.Byte.to_u32(b), 85),
        _ => Mc.Img.maybe_if(Cr.Cir.Cell, Sd.Name.is_eq(k, Mc.Img.name.u32()), _ => Mc.Img.fold.u32.of(rest), _ => None{}),
        _ => Mc.Img.maybe_if(Cr.Cir.Cell, U32.is_eq(Sd.Byte.to_u32(b), 87),
          _ => Mc.Img.maybe_if(Cr.Cir.Cell, Sd.Name.is_eq(k, Pg.Program.name.wnil()) || Sd.Name.is_eq(k, Pg.Program.name.wcon()),
            _ => Mc.Img.fold.word(Mc.Img.as_word(32n, t0)), _ => None{}),
        _ => Mc.Img.maybe_if(Cr.Cir.Cell, U32.is_eq(Sd.Byte.to_u32(b), 90),
          _ => Mc.Img.maybe_if(Cr.Cir.Cell, Sd.Name.is_eq(k, Mc.Img.name.zero()), _ => Mc.Img.fold.nat(Mc.Img.as_nat(64n, t0)), _ => None{}),
        _ => Mc.Img.maybe_if(Cr.Cir.Cell, U32.is_eq(Sd.Byte.to_u32(b), 83),
          _ => Mc.Img.maybe_if(Cr.Cir.Cell, Sd.Name.is_eq(k, Mc.Img.name.succ()), _ => Mc.Img.fold.nat(Mc.Img.as_nat(64n, t0)), _ => None{}),
        _ => None{}))),
        cell, st.FoldRes<t0, cell>, e,
        _ => e1 =>
          st.fold.if.elim(Sd.Name.is_eq(k, Mc.Img.name.u32()), _ => Mc.Img.fold.u32.of(rest), _ => None{}, cell, st.FoldRes<t0, cell>, e1,
            hk => eu =>
              +ek = CP.canon.name.is_eq.ok(k, Mc.Img.name.u32(), hk)
              %Equal.sym(List<&2, Word(8n)>, k, Mc.Img.name.u32(), ek) : st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, rest}, cell>
              st.fold.u32.ok(rest, cell, eu),
            _ => en => Empty.absurd(st.FoldRes<t0, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, en))),
        _ => e1 =>
          st.fold.if.elim(U32.is_eq(Sd.Byte.to_u32(b), 87),
            _ => Mc.Img.maybe_if(Cr.Cir.Cell, Sd.Name.is_eq(k, Pg.Program.name.wnil()) || Sd.Name.is_eq(k, Pg.Program.name.wcon()),
              _ => Mc.Img.fold.word(Mc.Img.as_word(32n, t0)), _ => None{}),
            _ => Mc.Img.maybe_if(Cr.Cir.Cell, U32.is_eq(Sd.Byte.to_u32(b), 90),
              _ => Mc.Img.maybe_if(Cr.Cir.Cell, Sd.Name.is_eq(k, Mc.Img.name.zero()), _ => Mc.Img.fold.nat(Mc.Img.as_nat(64n, t0)), _ => None{}),
            _ => Mc.Img.maybe_if(Cr.Cir.Cell, U32.is_eq(Sd.Byte.to_u32(b), 83),
              _ => Mc.Img.maybe_if(Cr.Cir.Cell, Sd.Name.is_eq(k, Mc.Img.name.succ()), _ => Mc.Img.fold.nat(Mc.Img.as_nat(64n, t0)), _ => None{}),
            _ => None{})),
            cell, st.FoldRes<t0, cell>, e1,
            _ => e2 =>
              st.fold.if.elim(Sd.Name.is_eq(k, Pg.Program.name.wnil()) || Sd.Name.is_eq(k, Pg.Program.name.wcon()),
                _ => Mc.Img.fold.word(Mc.Img.as_word(32n, t0)), _ => None{}, cell, st.FoldRes<t0, cell>, e2,
                _ => ew => st.fold.word.ok(t0, cell, ew),
                _ => en => Empty.absurd(st.FoldRes<t0, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, en))),
            _ => e2 =>
              st.fold.if.elim(U32.is_eq(Sd.Byte.to_u32(b), 90),
                _ => Mc.Img.maybe_if(Cr.Cir.Cell, Sd.Name.is_eq(k, Mc.Img.name.zero()), _ => Mc.Img.fold.nat(Mc.Img.as_nat(64n, t0)), _ => None{}),
                _ => Mc.Img.maybe_if(Cr.Cir.Cell, U32.is_eq(Sd.Byte.to_u32(b), 83),
                  _ => Mc.Img.maybe_if(Cr.Cir.Cell, Sd.Name.is_eq(k, Mc.Img.name.succ()), _ => Mc.Img.fold.nat(Mc.Img.as_nat(64n, t0)), _ => None{}),
                _ => None{}),
                cell, st.FoldRes<t0, cell>, e2,
                _ => e3 =>
                  st.fold.if.elim(Sd.Name.is_eq(k, Mc.Img.name.zero()), _ => Mc.Img.fold.nat(Mc.Img.as_nat(64n, t0)), _ => None{}, cell, st.FoldRes<t0, cell>, e3,
                    _ => en => st.fold.nat.ok(t0, cell, en),
                    _ => en => Empty.absurd(st.FoldRes<t0, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, en))),
                _ => e3 =>
                  st.fold.if.elim(U32.is_eq(Sd.Byte.to_u32(b), 83),
                    _ => Mc.Img.maybe_if(Cr.Cir.Cell, Sd.Name.is_eq(k, Mc.Img.name.succ()), _ => Mc.Img.fold.nat(Mc.Img.as_nat(64n, t0)), _ => None{}),
                    _ => None{}, cell, st.FoldRes<t0, cell>, e3,
                    _ => e4 =>
                      st.fold.if.elim(Sd.Name.is_eq(k, Mc.Img.name.succ()), _ => Mc.Img.fold.nat(Mc.Img.as_nat(64n, t0)), _ => None{}, cell, st.FoldRes<t0, cell>, e4,
                        _ => en => st.fold.nat.ok(t0, cell, en),
                        _ => en => Empty.absurd(st.FoldRes<t0, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, en))),
                    _ => en => Empty.absurd(st.FoldRes<t0, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, en))))))

def st.fold.ok.a(a: Bk.Term, +rest: Bk.Term, +cell: Cr.Cir.Cell,
  e: {Mc.Img.fold(Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}) == Some{cell} : Maybe<&2, Cr.Cir.Cell>}) ->
  st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, cell>:
  match a:
    case Bk.Term.Lab{nm}:
      st.fold.ok.k(nm, rest, cell, e)
    case Bk.Term.Var{_}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Ref{_}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Ann{_, _}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Let{_, _, _}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Typ{_}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Min{_, _}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.All{_, _, _}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Lam{_, _}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.App{_, _, _}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Sig{_, _, _}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Tup{_, _, _}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Prj{_}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Enu{_}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Mat{_, _, _}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Efq{}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Eql{_, _, _}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Rfl{}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Rwt{_, _, _}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q1{}, a, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))

def st.fold.ok.q(q: Bk.Quan, +a: Bk.Term, +rest: Bk.Term, +cell: Cr.Cir.Cell,
  e: {Mc.Img.fold(Bk.Term.Tup{q, a, rest}) == Some{cell} : Maybe<&2, Cr.Cir.Cell>}) ->
  st.FoldRes<Bk.Term.Tup{q, a, rest}, cell>:
  match q:
    case Bk.Quan.Q1{}:
      st.fold.ok.a(a, rest, cell, e)
    case Bk.Quan.Q0{}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q0{}, a, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Quan.Q2{}:
      Empty.absurd(st.FoldRes<Bk.Term.Tup{Bk.Quan.Q2{}, a, rest}, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))

def st.fold.ok(+t: Bk.Term, +cell: Cr.Cir.Cell, e: {Mc.Img.fold(t) == Some{cell} : Maybe<&2, Cr.Cir.Cell>}) -> st.FoldRes<t, cell>:
  match t:
    case Bk.Term.Tup{+q, +a, +rest}:
      st.fold.ok.q(q, a, rest, cell, e)
    case Bk.Term.Var{_}:
      Empty.absurd(st.FoldRes<t, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Ref{_}:
      Empty.absurd(st.FoldRes<t, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Ann{_, _}:
      Empty.absurd(st.FoldRes<t, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Let{_, _, _}:
      Empty.absurd(st.FoldRes<t, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Typ{_}:
      Empty.absurd(st.FoldRes<t, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Min{_, _}:
      Empty.absurd(st.FoldRes<t, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.All{_, _, _}:
      Empty.absurd(st.FoldRes<t, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Lam{_, _}:
      Empty.absurd(st.FoldRes<t, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.App{_, _, _}:
      Empty.absurd(st.FoldRes<t, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Sig{_, _, _}:
      Empty.absurd(st.FoldRes<t, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Prj{_}:
      Empty.absurd(st.FoldRes<t, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Enu{_}:
      Empty.absurd(st.FoldRes<t, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Lab{_}:
      Empty.absurd(st.FoldRes<t, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Mat{_, _, _}:
      Empty.absurd(st.FoldRes<t, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Efq{}:
      Empty.absurd(st.FoldRes<t, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Eql{_, _, _}:
      Empty.absurd(st.FoldRes<t, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Rfl{}:
      Empty.absurd(st.FoldRes<t, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))
    case Bk.Term.Rwt{_, _, _}:
      Empty.absurd(st.FoldRes<t, cell>, st.mb.none_ne_some(Cr.Cir.Cell, cell, e))

def st.vbit.data(b: Bool) -> {El.Term.is_data(Pg.Program.bit(b)) == True{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def st.vbit.vals(+ds: List<&2, Bk.Def>, b: Bool) -> {El.Eval.vals(ds, Pg.Program.bit(b), False{}) == True{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def st.vword.data(n: Nat, +v: U32) -> {El.Term.is_data(Hp.V.word(n, v)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +b = U32.is_ne(U32.and(v, 1), 0)
      K.bool.and_i(El.Term.is_data(Pg.Program.bit(b)), El.Term.is_data(Hp.V.word(p, U32.shrn(v, 1n))) && True{},
        st.vbit.data(b), K.bool.and_i(El.Term.is_data(Hp.V.word(p, U32.shrn(v, 1n))), True{}, st.vword.data(p, U32.shrn(v, 1n)), {==}))

def st.vword.vals(+ds: List<&2, Bk.Def>, n: Nat, +v: U32) -> {El.Eval.vals(ds, Hp.V.word(n, v), False{}) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +b = U32.is_ne(U32.and(v, 1), 0)
      K.bool.and_i(El.Eval.vals(ds, Pg.Program.bit(b), False{}), El.Eval.vals(ds, Hp.V.word(p, U32.shrn(v, 1n)), False{}) && True{},
        st.vbit.vals(ds, b), K.bool.and_i(El.Eval.vals(ds, Hp.V.word(p, U32.shrn(v, 1n)), False{}), True{}, st.vword.vals(ds, p, U32.shrn(v, 1n)), {==}))

def st.vword.qok(n: Nat, +v: U32) -> {Hp.V.q.ok(1, Hp.V.word(n, v)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

def st.vword.leaf(+x: Hp.Cx, +z: Bool, +n2: U32, +n3: U32, +d: Nat, n: Nat, +v: U32) ->
  {Hp.V.leaf.ok(x, z, n2, n3, d, Hp.V.word(n, v)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

def st.vu32.data(+v: U32) -> {El.Term.is_data(Hp.V.u32(v)) == True{} : Bool}:
  K.bool.and_i(El.Term.is_data(Hp.V.word(32n, v)), True{}, st.vword.data(32n, v), {==})

def st.vu32.vals(+ds: List<&2, Bk.Def>, +v: U32) -> {El.Eval.vals(ds, Hp.V.u32(v), False{}) == True{} : Bool}:
  K.bool.and_i(El.Eval.vals(ds, Hp.V.word(32n, v), False{}), True{}, st.vword.vals(ds, 32n, v), {==})

def st.vnat.data(n: Nat) -> {El.Term.is_data(Hp.V.nat(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      K.bool.and_i(El.Term.is_data(Hp.V.nat(p)), True{}, st.vnat.data(p), {==})

def st.vnat.vals(+ds: List<&2, Bk.Def>, n: Nat) -> {El.Eval.vals(ds, Hp.V.nat(n), False{}) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      K.bool.and_i(El.Eval.vals(ds, Hp.V.nat(p), False{}), True{}, st.vnat.vals(ds, p), {==})

def st.vnat.qok(n: Nat) -> {Hp.V.q.ok(1, Hp.V.nat(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

def st.vnat.leaf(+x: Hp.Cx, +z: Bool, +n2: U32, +n3: U32, +d: Nat, n: Nat) ->
  {Hp.V.leaf.ok(x, z, n2, n3, d, Hp.V.nat(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

type st.NodeRes<-ds: List<&2, Bk.Def>, -k: U32, -first: U32, -m: Cr.Cir.Cells,
  -t: Bk.Term, -at: U32, -fv: U32, -val: Bool, -dat: Bool,
  -upto: U32, -acc: List<&2, Cr.Cir.Cell>, -tail: List<&2, Bk.Term>> is Type:
  st.NodeRes{
    at_le: {U32.is_le(at, k) == True{} : Bool},
    st_ok: {Hp.Fl(m, at, 1024) == True{} : Bool},
    fv_eq: {Hp.Fv(m, at) == fv : U32},
    fv_lt: {U32.is_lt(fv, 524288) == True{} : Bool},
    val_ok: {Bool.or(Bool.not(val), El.Eval.vals(ds, t, False{})) == True{} : Bool},
    dat_eq: {dat == El.Term.is_data(t) : Bool},
    tm_ok: @+d: Nat -> {Hp.V.tm(st.Fsz(t, 0n), I.Cx.of(ds, k, first), m, at, d) == Some{t} : Maybe<&2, Bk.Term>},
    w_ok: @+f: Nat -> {Hp.ImgOK.within(Hp.V.cells(f, m, at), I.Cx.of(ds, k, first)) == True{} : Bool},
    lay: st.Lay(acc, tail, m, I.Cx.terms(ds), k, upto),
    ge308: N.Le(308n, U32.to_nat(upto))
  }

def st.nres.bind(-ds: List<&2, Bk.Def>, -k: U32, -first: U32, -m: Cr.Cir.Cells,
  -t: Bk.Term, -at: U32, -fv: U32, -val: Bool, -dat: Bool,
  -upto: U32, -acc: List<&2, Cr.Cir.Cell>, -tail: List<&2, Bk.Term>, -R: Type,
  res: st.NodeRes<ds, k, first, m, t, at, fv, val, dat, upto, acc, tail>,
  f: @+lay: st.Lay(acc, tail, m, I.Cx.terms(ds), k, upto) -> @+ge308: N.Le(308n, U32.to_nat(upto)) ->
    st.NodeRes<ds, k, first, m, t, at, fv, val, dat, upto, acc, tail> -> R) -> R:
  match res:
    case st.NodeRes{+at_le, +st_ok, +fv_eq, +fv_lt, +val_ok, +dat_eq, tm_ok, w_ok, +lay, +ge308}:
      f(lay, ge308, st.NodeRes{at_le, st_ok, fv_eq, fv_lt, val_ok, dat_eq, tm_ok, w_ok, lay, ge308})

def st.go.fold.go(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells,
  +t: Bk.Term, +cell: Cr.Cir.Cell, +upto: U32, +acc: List<&2, Cr.Cir.Cell>, +tail: List<&2, Bk.Term>,
  +hsz: {st.Fsz(t, 0n) == 1n : Nat},
  +ec0: {Cr.Cir.Cells.get(m, U32.sub(upto, 1)) == cell : Cr.Cir.Cell},
  +hle: {U32.is_le(U32.sub(upto, 1), k) == True{} : Bool},
  +hin: {Hp.ImgOK.in(I.Cx.of(ds, k, first), U32.sub(upto, 1)) == True{} : Bool},
  +hnz: {U32.is_zero(U32.sub(upto, 1)) == False{} : Bool},
  +lay_out: st.Lay(acc, tail, m, I.Cx.terms(ds), k, upto),
  +h308_out: N.Le(308n, U32.to_nat(upto)),
  fr: st.FoldRes<t, cell>) ->
  st.NodeRes<ds, k, first, m, t, U32.sub(upto, 1), 0, True{}, True{}, upto, acc, tail>:
  match fr:
    case st.FoldRes.word{+w, +v, +ecell, +hok, +et}:
      +x = I.Cx.of(ds, k, first)
      +c = U32.sub(upto, 1)
      +ec = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m, c), cell, Cr.Cir.Cell{1875, 0, w, v}, ec0, ecell)
      +e0 = st.fd0(m, c, 1875, 0, w, v, ec)
      +e2 = st.fd2(m, c, 1875, 0, w, v, ec)
      +e3 = st.fd3(m, c, 1875, 0, w, v, ec)
      +etg = st.tg_of(m, c, 19, 1, 1792, 0, e0, {==})
      +eqn = st.qn_of(m, c, 19, 1, 1792, 0, e0, {==})
      +efv = st.fv_of(m, c, 19, 1, 1792, 0, e0, {==})
      +hst_fl = st.fl_of(m, c, 19, 1, 1792, 0, 1024, e0, {==}, {==})
      +hnb = st.fl_of(m, c, 19, 1, 1792, 0, 4096, e0, {==}, {==})
      +hdt0 = Equal.sym(Bool, El.Term.is_data(t), True{},
        Equal.trans(Bool, El.Term.is_data(t), El.Term.is_data(Hp.V.word(U32.to_nat(w), v)), True{},
          Equal.cong(Bk.Term, Bool, z => El.Term.is_data(z), t, Hp.V.word(U32.to_nat(w), v), Equal.sym(Bk.Term, Hp.V.word(U32.to_nat(w), v), t, et)),
          st.vword.data(U32.to_nat(w), v)))
      +hdt = Equal.trans(Bool, Hp.Fl(m, c, 512), True{}, El.Term.is_data(t), st.fl_of(m, c, 19, 1, 1792, 0, 512, e0, {==}, {==}), hdt0)
      +hval0 = Equal.trans(Bool, El.Eval.vals(ds, t, False{}), El.Eval.vals(ds, Hp.V.word(U32.to_nat(w), v), False{}), True{},
        Equal.cong(Bk.Term, Bool, z => El.Eval.vals(ds, z, False{}), t, Hp.V.word(U32.to_nat(w), v), Equal.sym(Bk.Term, Hp.V.word(U32.to_nat(w), v), t, et)),
        st.vword.vals(ds, U32.to_nat(w), v))
      +hvl = K.bool.or_r(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(ds, t, False{}), hval0)
      +hcv = st.ncon(m, c, 19, etg, {==})
      +hqk = Equal.trans(Bool, Hp.V.q.ok(Hp.Qn(m, c), t), Hp.V.q.ok(1, Hp.V.word(U32.to_nat(w), v)), True{},
        Equal.trans(Bool, Hp.V.q.ok(Hp.Qn(m, c), t), Hp.V.q.ok(1, t), Hp.V.q.ok(1, Hp.V.word(U32.to_nat(w), v)),
          Equal.cong(U32, Bool, q => Hp.V.q.ok(q, t), Hp.Qn(m, c), 1, eqn),
          Equal.cong(Bk.Term, Bool, z => Hp.V.q.ok(1, z), t, Hp.V.word(U32.to_nat(w), v), Equal.sym(Bk.Term, Hp.V.word(U32.to_nat(w), v), t, et))),
        st.vword.qok(U32.to_nat(w), v))
      +emk = st.mask_of(m, c, 19, etg, hnb)
      +hfv = st.fvok.nz(m, c, 19, 0, etg, {==}, efv, st.fvkids.m0(m, c, 19, etg, {==}))
      +hst = st.stok.nz(m, c, 19, etg, {==}, st.ptrs.m0(m, c, emk))
      st.NodeRes{hle, hst_fl, efv, {==}, hval0, hdt0,
        +d =>
          %Equal.sym(Nat, st.Fsz(t, 0n), 1n, hsz) : {Hp.V.tm(_, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
          +hlf = Equal.trans(Bool, Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t),
            Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, Hp.V.word(U32.to_nat(w), v)), True{},
            Equal.cong(Bk.Term, Bool, z => Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, z),
              t, Hp.V.word(U32.to_nat(w), v), Equal.sym(Bk.Term, Hp.V.word(U32.to_nat(w), v), t, et)),
            st.vword.leaf(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, U32.to_nat(w), v))
          +eb0 = {
            %Equal.sym(U32, Hp.Fd(2n, m, c), w, e2) :
              {Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(_, Hp.Fd(3n, m, c)), Some{Hp.V.word(U32.to_nat(_), Hp.Fd(3n, m, c))}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
            %Equal.sym(U32, Hp.Fd(3n, m, c), v, e3) :
              {Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(w, _), Some{Hp.V.word(U32.to_nat(w), _)}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
            %Equal.sym(Bool, Hp.V.word.ok(w, v), True{}, hok) :
              {Bool.pick(Maybe<&2, Bk.Term>, _, Some{Hp.V.word(U32.to_nat(w), v)}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
            Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, Hp.V.word(U32.to_nat(w), v), t, et)
          : {Hp.V.build(19n, x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), e => None{}, e => None{}, tg0 => d1 => d2 => k0 => None{}) == Some{t} : Maybe<&2, Bk.Term>}}
          st.vtm.mk1(x, m, c, d, t, hnz, st.build.tg1(x, m, c, d, 19, Hp.V.quan(Hp.Qn(m, c)), t, etg, {==}, eb0),
            st.vchk.mk(x, m, c, d, t, hnb, hdt, hvl, hcv, hqk, hlf, hfv, hst)),
        +f => st.within.m0(f, m, c, x, emk, hin),
        lay_out, h308_out}
    case st.FoldRes.u32{+v, +ecell, +et}:
      +x = I.Cx.of(ds, k, first)
      +c = U32.sub(upto, 1)
      +ec = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m, c), cell, Cr.Cir.Cell{1876, 0, v, 0}, ec0, ecell)
      +e0 = st.fd0(m, c, 1876, 0, v, 0, ec)
      +e2 = st.fd2(m, c, 1876, 0, v, 0, ec)
      +etg = st.tg_of(m, c, 20, 1, 1792, 0, e0, {==})
      +eqn = st.qn_of(m, c, 20, 1, 1792, 0, e0, {==})
      +efv = st.fv_of(m, c, 20, 1, 1792, 0, e0, {==})
      +hst_fl = st.fl_of(m, c, 20, 1, 1792, 0, 1024, e0, {==}, {==})
      +hnb = st.fl_of(m, c, 20, 1, 1792, 0, 4096, e0, {==}, {==})
      +hdt0 = Equal.sym(Bool, El.Term.is_data(t), True{},
        Equal.trans(Bool, El.Term.is_data(t), El.Term.is_data(Hp.V.u32(v)), True{},
          Equal.cong(Bk.Term, Bool, z => El.Term.is_data(z), t, Hp.V.u32(v), Equal.sym(Bk.Term, Hp.V.u32(v), t, et)),
          st.vu32.data(v)))
      +hdt = Equal.trans(Bool, Hp.Fl(m, c, 512), True{}, El.Term.is_data(t), st.fl_of(m, c, 20, 1, 1792, 0, 512, e0, {==}, {==}), hdt0)
      +hval0 = Equal.trans(Bool, El.Eval.vals(ds, t, False{}), El.Eval.vals(ds, Hp.V.u32(v), False{}), True{},
        Equal.cong(Bk.Term, Bool, z => El.Eval.vals(ds, z, False{}), t, Hp.V.u32(v), Equal.sym(Bk.Term, Hp.V.u32(v), t, et)),
        st.vu32.vals(ds, v))
      +hvl = K.bool.or_r(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(ds, t, False{}), hval0)
      +hcv = st.ncon(m, c, 20, etg, {==})
      +hqk = Equal.trans(Bool, Hp.V.q.ok(Hp.Qn(m, c), t), Hp.V.q.ok(1, Hp.V.u32(v)), True{},
        Equal.trans(Bool, Hp.V.q.ok(Hp.Qn(m, c), t), Hp.V.q.ok(1, t), Hp.V.q.ok(1, Hp.V.u32(v)),
          Equal.cong(U32, Bool, q => Hp.V.q.ok(q, t), Hp.Qn(m, c), 1, eqn),
          Equal.cong(Bk.Term, Bool, z => Hp.V.q.ok(1, z), t, Hp.V.u32(v), Equal.sym(Bk.Term, Hp.V.u32(v), t, et))),
        {==})
      +emk = st.mask_of(m, c, 20, etg, hnb)
      +hfv = st.fvok.nz(m, c, 20, 0, etg, {==}, efv, st.fvkids.m0(m, c, 20, etg, {==}))
      +hst = st.stok.nz(m, c, 20, etg, {==}, st.ptrs.m0(m, c, emk))
      st.NodeRes{hle, hst_fl, efv, {==}, hval0, hdt0,
        +d =>
          %Equal.sym(Nat, st.Fsz(t, 0n), 1n, hsz) : {Hp.V.tm(_, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
          +hlf = Equal.cong(Bk.Term, Bool, z => Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, z),
            t, Hp.V.u32(v), Equal.sym(Bk.Term, Hp.V.u32(v), t, et))
          +eb0 = Equal.trans(Maybe<&2, Bk.Term>, Some{Hp.V.u32(Hp.Fd(2n, m, c))}, Some{Hp.V.u32(v)}, Some{t},
            Equal.cong(U32, Maybe<&2, Bk.Term>, z => Some{Hp.V.u32(z)}, Hp.Fd(2n, m, c), v, e2),
            Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, Hp.V.u32(v), t, et))
          st.vtm.mk1(x, m, c, d, t, hnz, st.build.tg1(x, m, c, d, 20, Hp.V.quan(Hp.Qn(m, c)), t, etg, {==}, eb0),
            st.vchk.mk(x, m, c, d, t, hnb, hdt, hvl, hcv, hqk, hlf, hfv, hst)),
        +f => st.within.m0(f, m, c, x, emk, hin),
        lay_out, h308_out}
    case st.FoldRes.nat{+n, +ecell, +et}:
      +x = I.Cx.of(ds, k, first)
      +c = U32.sub(upto, 1)
      +ec = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m, c), cell, Cr.Cir.Cell{1877, 0, n, 0}, ec0, ecell)
      +e0 = st.fd0(m, c, 1877, 0, n, 0, ec)
      +e2 = st.fd2(m, c, 1877, 0, n, 0, ec)
      +etg = st.tg_of(m, c, 21, 1, 1792, 0, e0, {==})
      +eqn = st.qn_of(m, c, 21, 1, 1792, 0, e0, {==})
      +efv = st.fv_of(m, c, 21, 1, 1792, 0, e0, {==})
      +hst_fl = st.fl_of(m, c, 21, 1, 1792, 0, 1024, e0, {==}, {==})
      +hnb = st.fl_of(m, c, 21, 1, 1792, 0, 4096, e0, {==}, {==})
      +hdt0 = Equal.sym(Bool, El.Term.is_data(t), True{},
        Equal.trans(Bool, El.Term.is_data(t), El.Term.is_data(Hp.V.nat(U32.to_nat(n))), True{},
          Equal.cong(Bk.Term, Bool, z => El.Term.is_data(z), t, Hp.V.nat(U32.to_nat(n)), Equal.sym(Bk.Term, Hp.V.nat(U32.to_nat(n)), t, et)),
          st.vnat.data(U32.to_nat(n))))
      +hdt = Equal.trans(Bool, Hp.Fl(m, c, 512), True{}, El.Term.is_data(t), st.fl_of(m, c, 21, 1, 1792, 0, 512, e0, {==}, {==}), hdt0)
      +hval0 = Equal.trans(Bool, El.Eval.vals(ds, t, False{}), El.Eval.vals(ds, Hp.V.nat(U32.to_nat(n)), False{}), True{},
        Equal.cong(Bk.Term, Bool, z => El.Eval.vals(ds, z, False{}), t, Hp.V.nat(U32.to_nat(n)), Equal.sym(Bk.Term, Hp.V.nat(U32.to_nat(n)), t, et)),
        st.vnat.vals(ds, U32.to_nat(n)))
      +hvl = K.bool.or_r(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(ds, t, False{}), hval0)
      +hcv = st.ncon(m, c, 21, etg, {==})
      +hqk = Equal.trans(Bool, Hp.V.q.ok(Hp.Qn(m, c), t), Hp.V.q.ok(1, Hp.V.nat(U32.to_nat(n))), True{},
        Equal.trans(Bool, Hp.V.q.ok(Hp.Qn(m, c), t), Hp.V.q.ok(1, t), Hp.V.q.ok(1, Hp.V.nat(U32.to_nat(n))),
          Equal.cong(U32, Bool, q => Hp.V.q.ok(q, t), Hp.Qn(m, c), 1, eqn),
          Equal.cong(Bk.Term, Bool, z => Hp.V.q.ok(1, z), t, Hp.V.nat(U32.to_nat(n)), Equal.sym(Bk.Term, Hp.V.nat(U32.to_nat(n)), t, et))),
        st.vnat.qok(U32.to_nat(n)))
      +emk = st.mask_of(m, c, 21, etg, hnb)
      +hfv = st.fvok.nz(m, c, 21, 0, etg, {==}, efv, st.fvkids.m0(m, c, 21, etg, {==}))
      +hst = st.stok.nz(m, c, 21, etg, {==}, st.ptrs.m0(m, c, emk))
      st.NodeRes{hle, hst_fl, efv, {==}, hval0, hdt0,
        +d =>
          %Equal.sym(Nat, st.Fsz(t, 0n), 1n, hsz) : {Hp.V.tm(_, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
          +hlf = Equal.trans(Bool, Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t),
            Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, Hp.V.nat(U32.to_nat(n))), True{},
            Equal.cong(Bk.Term, Bool, z => Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, z),
              t, Hp.V.nat(U32.to_nat(n)), Equal.sym(Bk.Term, Hp.V.nat(U32.to_nat(n)), t, et)),
            st.vnat.leaf(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, U32.to_nat(n)))
          +eb0 = Equal.trans(Maybe<&2, Bk.Term>, Some{Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c)))}, Some{Hp.V.nat(U32.to_nat(n))}, Some{t},
            Equal.cong(U32, Maybe<&2, Bk.Term>, z => Some{Hp.V.nat(U32.to_nat(z))}, Hp.Fd(2n, m, c), n, e2),
            Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, Hp.V.nat(U32.to_nat(n)), t, et))
          st.vtm.mk1(x, m, c, d, t, hnz, st.build.tg1(x, m, c, d, 21, Hp.V.quan(Hp.Qn(m, c)), t, etg, {==}, eb0),
            st.vchk.mk(x, m, c, d, t, hnb, hdt, hvl, hcv, hqk, hlf, hfv, hst)),
        +f => st.within.m0(f, m, c, x, emk, hin),
        lay_out, h308_out}

# Folded compact literal cell (T.word / T.u32 / T.nat)
def st.go.fold(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells, +M: U32,
  +hkm: N.Le(1n+U32.to_nat(k), U32.to_nat(M)),
  +t: Bk.Term, +cell: Cr.Cir.Cell, +upto: U32, +acc: List<&2, Cr.Cir.Cell>, +tail: List<&2, Bk.Term>,
  +hsz: {st.Fsz(t, 0n) == 1n : Nat},
  fr: st.FoldRes<t, cell>,
  lay: st.Lay(Con{cell, acc}, Con{t, tail}, m, I.Cx.terms(ds), k, U32.sub(upto, 1)),
  +h308: N.Le(308n, U32.to_nat(U32.sub(upto, 1)))) ->
  st.NodeRes<ds, k, first, m, t, U32.sub(upto, 1), 0, True{}, True{}, upto, acc, tail>:
  (+ec0, r1) = lay
  (_, r2) = r1
  (pl, lay1) = r2
  (_, hle_n) = pl
  +x = I.Cx.of(ds, k, first)
  +c = U32.sub(upto, 1)
  +hle = st.le.to(c, k, hle_n)
  +einc = st.u32.dec_inc(upto)
  +lay_out = st.lay.rew(acc, tail, m, I.Cx.terms(ds), k, U32.inc(c), upto, einc, lay1)
  +h308_out = st.ge308.rew(U32.inc(c), upto, einc, st.inc.ge308(c, k, M, h308, hle, hkm))
  +hin = st.in.book(x, c, h308, hle)
  +hnz = st.nz.of308(c, h308)
  st.go.fold.go(ds, k, first, m, t, cell, upto, acc, tail, hsz, ec0, hle, hin, hnz, lay_out, h308_out, fr)

# Leaf with tag != 0, mask = 0, q = 0, fv = 0 (Ref, Enu, Lab, Efq, Rfl)
def st.go.mk0(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells, +M: U32,
  +hkm: N.Le(1n+U32.to_nat(k), U32.to_nat(M)),
  +t: Bk.Term, +tg: U32, +fl: U32, +f2: U32, +f3: U32, +val: Bool, +dat: Bool,
  +upto: U32, +acc: List<&2, Cr.Cir.Cell>, +tail: List<&2, Bk.Term>,
  +hsz: {st.Fsz(t, 0n) == 1n : Nat},
  +htg: {U32.is_lt(tg, 64) == True{} : Bool}, +htgnz: {U32.is_zero(tg) == False{} : Bool},
  +hncon: {U32.is_eq(tg, Mc.T.con()) == False{} : Bool},
  +emk0: {Hs.Tbl.mask(tg) == 0 : U32},
  +hflm: {U32.is_eq(U32.and(fl, 4294959359), 0) == True{} : Bool},
  +hflst: {Hs.Hd.has(fl, 1024) == True{} : Bool}, +hflnb: {Hs.Hd.has(fl, 4096) == False{} : Bool},
  +hfldt: {Hs.Hd.has(fl, 512) == dat : Bool}, +hflvl: {Hs.Hd.has(fl, 256) == False{} : Bool},
  +hval: {Bool.or(Bool.not(val), El.Eval.vals(ds, t, False{})) == True{} : Bool},
  +hdat: {dat == El.Term.is_data(t) : Bool},
  hqk: @+q: U32 -> {Hp.V.q.ok(q, t) == True{} : Bool},
  hlf: @+c: U32 -> @+d: Nat -> {Hp.Fd(2n, m, c) == f2 : U32} -> {Hp.Fd(3n, m, c) == f3 : U32} -> {Hp.Fv(m, c) == 0 : U32} ->
    {Hp.V.leaf.ok(I.Cx.of(ds, k, first), U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) == True{} : Bool},
  eb_fn: @+c: U32 -> @+d: Nat -> {Hp.Fd(2n, m, c) == f2 : U32} -> {U32.is_le(c, k) == True{} : Bool} ->
    {Hp.V.img.at(I.Cx.terms(ds), c) == Some{t} : Maybe<&2, Bk.Term>} ->
    {Hp.V.build(U32.to_nat(tg), I.Cx.of(ds, k, first), m, c, d, Hp.V.quan(Hp.Qn(m, c)),
      e => None{}, e => None{}, tg0 => d1 => d2 => k0 => None{}) == Some{t} : Maybe<&2, Bk.Term>},
  lay: st.Lay(Mc.Img.cell(Mc.Img.header(tg, 0, fl, 0), f2, f3, acc), Con{t, tail}, m, I.Cx.terms(ds), k, U32.sub(upto, 1)),
  +h308: N.Le(308n, U32.to_nat(U32.sub(upto, 1)))) ->
  st.NodeRes<ds, k, first, m, t, U32.sub(upto, 1), 0, val, dat, upto, acc, tail>:
  (+ec, r1) = lay
  (+etm, r2) = r1
  (pl, lay1) = r2
  (_, hle_n) = pl
  +x = I.Cx.of(ds, k, first)
  +c = U32.sub(upto, 1)
  +hle = st.le.to(c, k, hle_n)
  +einc = st.u32.dec_inc(upto)
  +lay_out = st.lay.rew(acc, tail, m, I.Cx.terms(ds), k, U32.inc(c), upto, einc, lay1)
  +h308_out = st.ge308.rew(U32.inc(c), upto, einc, st.inc.ge308(c, k, M, h308, hle, hkm))
  +e0 = st.fd0(m, c, Mc.Img.header(tg, 0, fl, 0), 0, f2, f3, ec)
  +e2 = st.fd2(m, c, Mc.Img.header(tg, 0, fl, 0), 0, f2, f3, ec)
  +e3 = st.fd3(m, c, Mc.Img.header(tg, 0, fl, 0), 0, f2, f3, ec)
  +hfits = st.fits.mk(tg, 0, fl, 0, htg, {==}, hflm, {==})
  +etg = st.tg_of(m, c, tg, 0, fl, 0, e0, hfits)
  +efv = st.fv_of(m, c, tg, 0, fl, 0, e0, hfits)
  +hst_fl = Equal.trans(Bool, Hp.Fl(m, c, 1024), Hs.Hd.has(fl, 1024), True{}, st.fl_of(m, c, tg, 0, fl, 0, 1024, e0, hfits, {==}), hflst)
  +hnb = Equal.trans(Bool, Hp.Fl(m, c, 4096), Hs.Hd.has(fl, 4096), False{}, st.fl_of(m, c, tg, 0, fl, 0, 4096, e0, hfits, {==}), hflnb)
  +hdt = Equal.trans(Bool, Hp.Fl(m, c, 512), Hs.Hd.has(fl, 512), El.Term.is_data(t),
    st.fl_of(m, c, tg, 0, fl, 0, 512, e0, hfits, {==}), Equal.trans(Bool, Hs.Hd.has(fl, 512), dat, El.Term.is_data(t), hfldt, hdat))
  +hvf = Equal.trans(Bool, Hp.Fl(m, c, 256), Hs.Hd.has(fl, 256), False{}, st.fl_of(m, c, tg, 0, fl, 0, 256, e0, hfits, {==}), hflvl)
  +hvl = K.bool.or_l(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(ds, t, False{}), K.bool.not_f(Hp.Fl(m, c, 256), hvf))
  +hcv = st.ncon(m, c, tg, etg, hncon)
  +emk = Equal.trans(U32, Hp.V.mask(m, c), Hs.Tbl.mask(tg), 0, st.mask_of(m, c, tg, etg, hnb), emk0)
  +hfv = st.fvok.nz(m, c, tg, 0, etg, htgnz, efv, st.fvkids.m0(m, c, tg, etg, emk0))
  +hst = st.stok.nz(m, c, tg, etg, htgnz, st.ptrs.m0(m, c, emk))
  +hin = st.in.book(x, c, h308, hle)
  +hnz = st.nz.of308(c, h308)
  st.NodeRes{hle, hst_fl, efv, {==}, hval, hdat,
    +d =>
      %Equal.sym(Nat, st.Fsz(t, 0n), 1n, hsz) : {Hp.V.tm(_, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
      st.vtm.mk1(x, m, c, d, t, hnz,
        st.build.tg1(x, m, c, d, tg, Hp.V.quan(Hp.Qn(m, c)), t, etg, {==}, eb_fn(c, d, e2, hle, etm)),
        st.vchk.mk(x, m, c, d, t, hnb, hdt, hvl, hcv, hqk(Hp.Qn(m, c)), hlf(c, d, e2, e3, efv), hfv, hst)),
    +f => st.within.m0(f, m, c, x, emk, hin),
    lay_out, h308_out}

# 1-child node (Typ, Lam, Prj): mask = 1, fl = 1024, val = True, dat = False
def st.go.mk1(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells,
  +t: Bk.Term, +a: Bk.Term, +tg: U32, +q: U32, +qv: Bk.Quan, +fv: U32,
  +c2: U32, +fv2: U32, +v2: Bool, +d2: Bool,
  +upto: U32, +acc: List<&2, Cr.Cir.Cell>, +tail: List<&2, Bk.Term>,
  +hsz: {st.Fsz(t, 0n) == 1n+st.Fsz(a, 0n) : Nat},
  +htg: {U32.is_lt(tg, 64) == True{} : Bool}, +htgnz: {U32.is_zero(tg) == False{} : Bool},
  +hncon: {U32.is_eq(tg, Mc.T.con()) == False{} : Bool},
  +hqlt: {U32.is_lt(q, 4) == True{} : Bool}, +emk1: {Hs.Tbl.mask(tg) == 1 : U32},
  hfvlt_fn: {U32.is_lt(fv2, 524288) == True{} : Bool} -> {U32.is_lt(fv, 524288) == True{} : Bool},
  ekids: @+c: U32 -> {Hp.Tg(m, c) == tg : U32} -> {Hp.Fd(2n, m, c) == c2 : U32} -> {Hp.Fv(m, c2) == fv2 : U32} ->
    {Hp.V.fv.kids(m, c) == fv : U32},
  eqv_fn: @+c: U32 -> {Hp.Qn(m, c) == q : U32} -> {Hp.V.quan(Hp.Qn(m, c)) == qv : Bk.Quan},
  hqk_fn: @+c: U32 -> {Hp.Qn(m, c) == q : U32} -> {Hp.V.q.ok(Hp.Qn(m, c), t) == True{} : Bool},
  +hval: {El.Eval.vals(ds, t, False{}) == True{} : Bool},
  +hdat: {El.Term.is_data(t) == False{} : Bool},
  hlf: @+c: U32 -> @+d: Nat -> {Hp.V.leaf.ok(I.Cx.of(ds, k, first), U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) == True{} : Bool},
  eb_fn: @+c: U32 -> @+d: Nat -> {Hp.Fd(2n, m, c) == c2 : U32} ->
    (@+e: Nat -> {Hp.V.tm(st.Fsz(a, 0n), I.Cx.of(ds, k, first), m, c2, e) == Some{a} : Maybe<&2, Bk.Term>}) ->
    {Hp.V.build(U32.to_nat(tg), I.Cx.of(ds, k, first), m, c, d, qv,
      e => Hp.V.tm(st.Fsz(a, 0n), I.Cx.of(ds, k, first), m, Hp.Fd(2n, m, c), e),
      e => Hp.V.tm(st.Fsz(a, 0n), I.Cx.of(ds, k, first), m, Hp.Fd(3n, m, c), e),
      tg0 => d1 => d2 => k0 => Hp.V.aux(m, Hp.Fd(3n, m, c), tg0, Hp.V.tm(Nat.sub(st.Fsz(a, 0n), 1n), I.Cx.of(ds, k, first), m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1),
        Hp.V.tm(Nat.sub(st.Fsz(a, 0n), 1n), I.Cx.of(ds, k, first), m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k0)) == Some{t} : Maybe<&2, Bk.Term>},
  +ec: {Cr.Cir.Cells.get(m, U32.sub(c2, 1)) == Cr.Cir.Cell{Mc.Img.header(tg, q, 1024, fv), 0, c2, 0} : Cr.Cir.Cell},
  +hle: {U32.is_le(U32.sub(c2, 1), k) == True{} : Bool},
  +h308: N.Le(308n, U32.to_nat(U32.sub(c2, 1))),
  res2: st.NodeRes<ds, k, first, m, a, c2, fv2, v2, d2, upto, acc, tail>) ->
  st.NodeRes<ds, k, first, m, t, U32.sub(c2, 1), fv, True{}, False{}, upto, acc, tail>:
  match res2:
    case st.NodeRes{_, +st2, +efv2, +fl2, _, _, tm2, w2, lay_out, +h308_out}:
      +x = I.Cx.of(ds, k, first)
      +c = U32.sub(c2, 1)
      +hfvlt = hfvlt_fn(fl2)
      +e0 = st.fd0(m, c, Mc.Img.header(tg, q, 1024, fv), 0, c2, 0, ec)
      +e2 = st.fd2(m, c, Mc.Img.header(tg, q, 1024, fv), 0, c2, 0, ec)
      +hfits = st.fits.mk(tg, q, 1024, fv, htg, hqlt, {==}, hfvlt)
      +etg = st.tg_of(m, c, tg, q, 1024, fv, e0, hfits)
      +eqn = st.qn_of(m, c, tg, q, 1024, fv, e0, hfits)
      +efv = st.fv_of(m, c, tg, q, 1024, fv, e0, hfits)
      +hst_fl = st.fl_of(m, c, tg, q, 1024, fv, 1024, e0, hfits, {==})
      +hnb = st.fl_of(m, c, tg, q, 1024, fv, 4096, e0, hfits, {==})
      +hdt = Equal.trans(Bool, Hp.Fl(m, c, 512), False{}, El.Term.is_data(t),
        st.fl_of(m, c, tg, q, 1024, fv, 512, e0, hfits, {==}), Equal.sym(Bool, El.Term.is_data(t), False{}, hdat))
      +hvl = K.bool.or_r(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(ds, t, False{}), hval)
      +hcv = st.ncon(m, c, tg, etg, hncon)
      +emk = Equal.trans(U32, Hp.V.mask(m, c), Hs.Tbl.mask(tg), 1, st.mask_of(m, c, tg, etg, hnb), emk1)
      +hfv = st.fvok.nz(m, c, tg, fv, etg, htgnz, efv, ekids(c, etg, e2, efv2))
      +hst = st.stok.nz(m, c, tg, etg, htgnz, st.ptrs.m1(m, c, c2, emk, e2, st2))
      +hin = st.in.book(x, c, h308, hle)
      +hnz = st.nz.of308(c, h308)
      st.NodeRes{hle, hst_fl, efv, hfvlt, hval, Equal.sym(Bool, El.Term.is_data(t), False{}, hdat),
        +d =>
          %Equal.sym(Nat, st.Fsz(t, 0n), 1n+st.Fsz(a, 0n), hsz) : {Hp.V.tm(_, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
          st.vtm.mk_ge1(st.Fsz(a, 0n), x, m, c, d, t, st.Fsz.pos(a, 0n), hnz,
            st.build.tg2(st.Fsz(a, 0n), Nat.sub(st.Fsz(a, 0n), 1n), x, m, c, d, tg, qv, t, etg, eqv_fn(c, eqn), eb_fn(c, d, e2, tm2)),
            st.vchk.mk(x, m, c, d, t, hnb, hdt, hvl, hcv, hqk_fn(c, eqn), hlf(c, d), hfv, hst)),
        +f => st.within.m1(f, m, c, c2, x, emk, e2, hin, w2),
        lay_out, h308_out}

# 2-child mask-3 node (Ann, Let, Min, All, App, Sig, Tup)
def st.go.mk2(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells,
  +t: Bk.Term, +a: Bk.Term, +b: Bk.Term, +tg: U32, +q: U32, +qv: Bk.Quan, +fl: U32, +fv: U32, +val: Bool, +dat: Bool,
  +c2: U32, +fv2: U32, +v2: Bool, +d2: Bool,
  +c3: U32, +fv3: U32, +v3: Bool, +d3: Bool,
  +upto: U32, +acc: List<&2, Cr.Cir.Cell>, +tail: List<&2, Bk.Term>, +acc2: List<&2, Cr.Cir.Cell>, +tail2: List<&2, Bk.Term>,
  +hsz: {st.Fsz(t, 0n) == 1n+st.Fsz(a, st.Fsz(b, 0n)) : Nat},
  +htg: {U32.is_lt(tg, 64) == True{} : Bool}, +htgnz: {U32.is_zero(tg) == False{} : Bool},
  +hncon: {U32.is_eq(tg, Mc.T.con()) == False{} : Bool},
  +hqlt: {U32.is_lt(q, 4) == True{} : Bool}, +emk3: {Hs.Tbl.mask(tg) == 3 : U32},
  +hflm: {U32.is_eq(U32.and(fl, 4294959359), 0) == True{} : Bool},
  +hflst: {Hs.Hd.has(fl, 1024) == True{} : Bool}, +hflnb: {Hs.Hd.has(fl, 4096) == False{} : Bool},
  +hfldt: {Hs.Hd.has(fl, 512) == dat : Bool},
  hflvl_fn: {Bool.or(Bool.not(val), El.Eval.vals(ds, t, False{})) == True{} : Bool} ->
    {Bool.or(Bool.not(Hs.Hd.has(fl, 256)), El.Eval.vals(ds, t, False{})) == True{} : Bool},
  hval_fn: {Bool.or(Bool.not(v2), El.Eval.vals(ds, a, False{})) == True{} : Bool} ->
    {Bool.or(Bool.not(v3), El.Eval.vals(ds, b, False{})) == True{} : Bool} ->
    {Bool.or(Bool.not(val), El.Eval.vals(ds, t, False{})) == True{} : Bool},
  hdat_fn: {d2 == El.Term.is_data(a) : Bool} ->
    {d3 == El.Term.is_data(b) : Bool} ->
    {dat == El.Term.is_data(t) : Bool},
  hfvlt_fn: {U32.is_lt(fv2, 524288) == True{} : Bool} ->
    {U32.is_lt(fv3, 524288) == True{} : Bool} ->
    {U32.is_lt(fv, 524288) == True{} : Bool},
  ekids: @+c: U32 -> {Hp.Tg(m, c) == tg : U32} -> {Hp.Fd(2n, m, c) == c2 : U32} -> {Hp.Fd(3n, m, c) == c3 : U32} ->
    {Hp.Fv(m, c2) == fv2 : U32} -> {Hp.Fv(m, c3) == fv3 : U32} -> {Hp.V.fv.kids(m, c) == fv : U32},
  eqv_fn: @+c: U32 -> {Hp.Qn(m, c) == q : U32} -> {Hp.V.quan(Hp.Qn(m, c)) == qv : Bk.Quan},
  hqk_fn: @+c: U32 -> {Hp.Qn(m, c) == q : U32} -> {Hp.V.q.ok(Hp.Qn(m, c), t) == True{} : Bool},
  hlf: @+c: U32 -> @+d: Nat -> {Hp.V.leaf.ok(I.Cx.of(ds, k, first), U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) == True{} : Bool},
  eb_fn: @+c: U32 -> @+d: Nat -> {Hp.Fd(2n, m, c) == c2 : U32} -> {Hp.Fd(3n, m, c) == c3 : U32} ->
    (@+e: Nat -> {Hp.V.tm(st.Fsz(a, st.Fsz(b, 0n)), I.Cx.of(ds, k, first), m, c2, e) == Some{a} : Maybe<&2, Bk.Term>}) ->
    (@+e: Nat -> {Hp.V.tm(st.Fsz(a, st.Fsz(b, 0n)), I.Cx.of(ds, k, first), m, c3, e) == Some{b} : Maybe<&2, Bk.Term>}) ->
    {Hp.V.build(U32.to_nat(tg), I.Cx.of(ds, k, first), m, c, d, qv,
      e => Hp.V.tm(st.Fsz(a, st.Fsz(b, 0n)), I.Cx.of(ds, k, first), m, Hp.Fd(2n, m, c), e),
      e => Hp.V.tm(st.Fsz(a, st.Fsz(b, 0n)), I.Cx.of(ds, k, first), m, Hp.Fd(3n, m, c), e),
      tg0 => d1 => d2 => k0 => Hp.V.aux(m, Hp.Fd(3n, m, c), tg0, Hp.V.tm(Nat.sub(st.Fsz(a, st.Fsz(b, 0n)), 1n), I.Cx.of(ds, k, first), m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1),
        Hp.V.tm(Nat.sub(st.Fsz(a, st.Fsz(b, 0n)), 1n), I.Cx.of(ds, k, first), m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k0)) == Some{t} : Maybe<&2, Bk.Term>},
  +ec: {Cr.Cir.Cells.get(m, U32.sub(c2, 1)) == Cr.Cir.Cell{Mc.Img.header(tg, q, fl, fv), 0, c2, c3} : Cr.Cir.Cell},
  +hle: {U32.is_le(U32.sub(c2, 1), k) == True{} : Bool},
  +h308: N.Le(308n, U32.to_nat(U32.sub(c2, 1))),
  res2: st.NodeRes<ds, k, first, m, a, c2, fv2, v2, d2, c3, acc2, tail2>,
  res3: st.NodeRes<ds, k, first, m, b, c3, fv3, v3, d3, upto, acc, tail>) ->
  st.NodeRes<ds, k, first, m, t, U32.sub(c2, 1), fv, val, dat, upto, acc, tail>:
  match res2 res3:
    case st.NodeRes{_, +st2, +efv2, +fl2, +vl2, +dt2, tm2, w2, _, _} st.NodeRes{_, +st3, +efv3, +fl3, +vl3, +dt3, tm3, w3, lay_out, +h308_out}:
      +x = I.Cx.of(ds, k, first)
      +c = U32.sub(c2, 1)
      +g = st.Fsz(a, st.Fsz(b, 0n))
      +hfvlt = hfvlt_fn(fl2, fl3)
      +hval = hval_fn(vl2, vl3)
      +hdat = hdat_fn(dt2, dt3)
      +hflvl = hflvl_fn(hval)
      +e0 = st.fd0(m, c, Mc.Img.header(tg, q, fl, fv), 0, c2, c3, ec)
      +e2 = st.fd2(m, c, Mc.Img.header(tg, q, fl, fv), 0, c2, c3, ec)
      +e3 = st.fd3(m, c, Mc.Img.header(tg, q, fl, fv), 0, c2, c3, ec)
      +hfits = st.fits.mk(tg, q, fl, fv, htg, hqlt, hflm, hfvlt)
      +etg = st.tg_of(m, c, tg, q, fl, fv, e0, hfits)
      +eqn = st.qn_of(m, c, tg, q, fl, fv, e0, hfits)
      +efv = st.fv_of(m, c, tg, q, fl, fv, e0, hfits)
      +hst_fl = Equal.trans(Bool, Hp.Fl(m, c, 1024), Hs.Hd.has(fl, 1024), True{}, st.fl_of(m, c, tg, q, fl, fv, 1024, e0, hfits, {==}), hflst)
      +hnb = Equal.trans(Bool, Hp.Fl(m, c, 4096), Hs.Hd.has(fl, 4096), False{}, st.fl_of(m, c, tg, q, fl, fv, 4096, e0, hfits, {==}), hflnb)
      +hdt = Equal.trans(Bool, Hp.Fl(m, c, 512), Hs.Hd.has(fl, 512), El.Term.is_data(t),
        st.fl_of(m, c, tg, q, fl, fv, 512, e0, hfits, {==}), Equal.trans(Bool, Hs.Hd.has(fl, 512), dat, El.Term.is_data(t), hfldt, hdat))
      +ev256 = st.fl_of(m, c, tg, q, fl, fv, 256, e0, hfits, {==})
      +hvl = Equal.trans(Bool, Bool.or(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(ds, t, False{})),
        Bool.or(Bool.not(Hs.Hd.has(fl, 256)), El.Eval.vals(ds, t, False{})), True{},
        Equal.cong(Bool, Bool, bb => Bool.or(Bool.not(bb), El.Eval.vals(ds, t, False{})), Hp.Fl(m, c, 256), Hs.Hd.has(fl, 256), ev256), hflvl)
      +hcv = st.ncon(m, c, tg, etg, hncon)
      +emk = Equal.trans(U32, Hp.V.mask(m, c), Hs.Tbl.mask(tg), 3, st.mask_of(m, c, tg, etg, hnb), emk3)
      +hfv = st.fvok.nz(m, c, tg, fv, etg, htgnz, efv, ekids(c, etg, e2, e3, efv2, efv3))
      +hst = st.stok.nz(m, c, tg, etg, htgnz, st.ptrs.m3(m, c, c2, c3, emk, e2, e3, st2, st3))
      +hin = st.in.book(x, c, h308, hle)
      +hnz = st.nz.of308(c, h308)
      st.NodeRes{hle, hst_fl, efv, hfvlt, hval, hdat,
        +d =>
          %Equal.sym(Nat, st.Fsz(t, 0n), 1n+g, hsz) : {Hp.V.tm(_, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
          st.vtm.mk_ge1(g, x, m, c, d, t, st.Fsz.pos(a, st.Fsz(b, 0n)), hnz,
            st.build.tg2(g, Nat.sub(g, 1n), x, m, c, d, tg, qv, t, etg, eqv_fn(c, eqn),
              eb_fn(c, d, e2, e3,
                +e => st.vtm.raise(st.Fsz(a, 0n), g, x, m, c2, e, a, st.Fsz.mono(a, 0n, st.Fsz(b, 0n), N.le_zero(st.Fsz(b, 0n))), tm2(e)),
                +e => st.vtm.raise(st.Fsz(b, 0n), g, x, m, c3, e, b, st.Fsz.ge(a, st.Fsz(b, 0n)), tm3(e)))),
            st.vchk.mk(x, m, c, d, t, hnb, hdt, hvl, hcv, hqk_fn(c, eqn), hlf(c, d), hfv, hst)),
        +f => st.within.m3(f, m, c, c2, c3, x, emk, e2, e3, hin, w2, w3),
        lay_out, h308_out}

# Auxiliary pair cell (T.pair = 23 for Mat/Eql, T.rwt_pf = 24 for Rwt)
type st.AuxRes<-x: Hp.Cx, -m: Cr.Cir.Cells, -p: U32, -atg: U32, -pfv: U32, -c1: U32, -c2: U32> is Type:
  st.AuxRes{
    st_ok: {Hp.Fl(m, p, 1024) == True{} : Bool},
    fv_eq: {Hp.Fv(m, p) == pfv : U32},
    e2: {Hp.Fd(2n, m, p) == c1 : U32},
    e3: {Hp.Fd(3n, m, p) == c2 : U32},
    chk_ok: {Hp.V.aux.chk(m, p, atg) == True{} : Bool},
    w_ok: @+f: Nat -> {Hp.ImgOK.within(Hp.V.cells(f, m, p), x) == True{} : Bool}
  }

def st.aux.ok(+x: Hp.Cx, +m: Cr.Cir.Cells, +p: U32, +atg: U32, +pfv: U32, +c1: U32, +c2: U32, +fv1: U32, +fv2: U32,
  +hatg: {U32.is_lt(atg, 64) == True{} : Bool}, +hatgnz: {U32.is_zero(atg) == False{} : Bool},
  +emk3: {Hs.Tbl.mask(atg) == 3 : U32},
  +hfvlt: {U32.is_lt(pfv, 524288) == True{} : Bool},
  ekids: {Hp.Tg(m, p) == atg : U32} -> {Hp.Fd(2n, m, p) == c1 : U32} -> {Hp.Fd(3n, m, p) == c2 : U32} ->
    {Hp.Fv(m, c1) == fv1 : U32} -> {Hp.Fv(m, c2) == fv2 : U32} -> {Hp.V.fv.kids(m, p) == pfv : U32},
  +ec: {Cr.Cir.Cells.get(m, p) == Cr.Cir.Cell{Mc.Img.header(atg, 0, 1024, pfv), 0, c1, c2} : Cr.Cir.Cell},
  +hle: {U32.is_le(p, Hp.Cx.im(x)) == True{} : Bool}, +h308: N.Le(308n, U32.to_nat(p)),
  +st1: {Hp.Fl(m, c1, 1024) == True{} : Bool}, +st2: {Hp.Fl(m, c2, 1024) == True{} : Bool},
  +efv1: {Hp.Fv(m, c1) == fv1 : U32}, +efv2: {Hp.Fv(m, c2) == fv2 : U32},
  w1: @+f: Nat -> {Hp.ImgOK.within(Hp.V.cells(f, m, c1), x) == True{} : Bool},
  w2: @+f: Nat -> {Hp.ImgOK.within(Hp.V.cells(f, m, c2), x) == True{} : Bool}) ->
  st.AuxRes<x, m, p, atg, pfv, c1, c2>:
  +e0 = st.fd0(m, p, Mc.Img.header(atg, 0, 1024, pfv), 0, c1, c2, ec)
  +e2 = st.fd2(m, p, Mc.Img.header(atg, 0, 1024, pfv), 0, c1, c2, ec)
  +e3 = st.fd3(m, p, Mc.Img.header(atg, 0, 1024, pfv), 0, c1, c2, ec)
  +hfits = st.fits.mk(atg, 0, 1024, pfv, hatg, {==}, {==}, hfvlt)
  +etg = st.tg_of(m, p, atg, 0, 1024, pfv, e0, hfits)
  +efv = st.fv_of(m, p, atg, 0, 1024, pfv, e0, hfits)
  +hst_fl = st.fl_of(m, p, atg, 0, 1024, pfv, 1024, e0, hfits, {==})
  +hnb = st.fl_of(m, p, atg, 0, 1024, pfv, 4096, e0, hfits, {==})
  +emk = Equal.trans(U32, Hp.V.mask(m, p), Hs.Tbl.mask(atg), 3, st.mask_of(m, p, atg, etg, hnb), emk3)
  +hfv = st.fvok.nz(m, p, atg, pfv, etg, hatgnz, efv, ekids(etg, e2, e3, efv1, efv2))
  +hst = st.stok.nz(m, p, atg, etg, hatgnz, st.ptrs.m3(m, p, c1, c2, emk, e2, e3, st1, st2))
  +hin = st.in.book(x, p, h308, hle)
  +hnz = st.nz.of308(p, h308)
  +hchk = img.bool.and5_i(Bool.not(U32.is_zero(p)), U32.is_eq(Hp.Tg(m, p), atg), Bool.not(Hp.Fl(m, p, 4096)),
    Hp.V.fv.ok(m, p), Hp.V.st.ok(m, p),
    K.bool.not_f(U32.is_zero(p), hnz), img.u32.eq_of(Hp.Tg(m, p), atg, etg), K.bool.not_f(Hp.Fl(m, p, 4096), hnb), hfv, hst)
  st.AuxRes{hst_fl, efv, e2, e3, hchk, +f => st.within.m3(f, m, p, c1, c2, x, emk, e2, e3, hin, w1, w2)}

def st.aux.bind(-x: Hp.Cx, -m: Cr.Cir.Cells, -p: U32, -atg: U32, -pfv: U32, -c1: U32, -c2: U32, -R: Type,
  aux: st.AuxRes<x, m, p, atg, pfv, c1, c2>,
  f: @+st_p: {Hp.Fl(m, p, 1024) == True{} : Bool} -> @+fv_p: {Hp.Fv(m, p) == pfv : U32} ->
    @+ep2: {Hp.Fd(2n, m, p) == c1 : U32} -> @+ep3: {Hp.Fd(3n, m, p) == c2 : U32} ->
    @+hchk_p: {Hp.V.aux.chk(m, p, atg) == True{} : Bool} ->
    (@+f0: Nat -> {Hp.ImgOK.within(Hp.V.cells(f0, m, p), x) == True{} : Bool}) -> R) -> R:
  match aux:
    case st.AuxRes{+st_p, +fv_p, +ep2, +ep3, +hchk_p, w_p}:
      f(st_p, fv_p, ep2, ep3, hchk_p, w_p)

# Mat node (tag 14, mask 2, id in field 2, T.pair aux cell pat in field 3)
def st.go.mat(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells,
  +nm: List<&2, Word(8n)>, +id: U32, +h: Bk.Term, +mm: Bk.Term,
  +ch: U32, +fvh: U32, +vh: Bool, +dh: Bool,
  +cm: U32, +fvm: U32, +vm: Bool, +dm: Bool,
  +upto: U32, +acc: List<&2, Cr.Cir.Cell>, +tail: List<&2, Bk.Term>,
  +accm: List<&2, Cr.Cir.Cell>, +tailm: List<&2, Bk.Term>,
  +ev: {Hp.V.name(Mc.Img.known(Mc.Img.names.defs(ds)), id) == Some{nm} : Maybe<&2, List<&2, Word(8n)>>},
  +ei: {id == Mc.Img.id(Mc.Img.known(Mc.Img.names.defs(ds)), nm, 0) : U32},
  +ec: {Cr.Cir.Cells.get(m, U32.sub(U32.sub(ch, 1), 1)) == Cr.Cir.Cell{Mc.Img.header(14, 0, 1024, U32.max(fvh, fvm)), 0, id, U32.sub(ch, 1)} : Cr.Cir.Cell},
  +hle: {U32.is_le(U32.sub(U32.sub(ch, 1), 1), k) == True{} : Bool},
  +h308: N.Le(308n, U32.to_nat(U32.sub(U32.sub(ch, 1), 1))),
  +ecp: {Cr.Cir.Cells.get(m, U32.sub(ch, 1)) == Cr.Cir.Cell{Mc.Img.header(Mc.T.pair(), 0, 1024, U32.max(fvh, fvm)), 0, ch, cm} : Cr.Cir.Cell},
  +hlep: {U32.is_le(U32.sub(ch, 1), k) == True{} : Bool},
  +h308p: N.Le(308n, U32.to_nat(U32.sub(ch, 1))),
  res_h: st.NodeRes<ds, k, first, m, h, ch, fvh, vh, dh, cm, accm, tailm>,
  res_m: st.NodeRes<ds, k, first, m, mm, cm, fvm, vm, dm, upto, acc, tail>) ->
  st.NodeRes<ds, k, first, m, Bk.Term.Mat{nm, h, mm}, U32.sub(U32.sub(ch, 1), 1), U32.max(fvh, fvm), True{}, False{}, upto, acc, tail>:
  match res_h res_m:
    case st.NodeRes{_, +st_h, +fv_h, +fl_h, _, _, tm_h, w_h, _, _} st.NodeRes{_, +st_m, +fv_m, +fl_m, _, _, tm_m, w_m, lay_out, +h308_out}:
      +x = I.Cx.of(ds, k, first)
      +ks = Mc.Img.known(Mc.Img.names.defs(ds))
      +pat = U32.sub(ch, 1)
      +c = U32.sub(pat, 1)
      +fv = U32.max(fvh, fvm)
      +g = st.Fsz(h, st.Fsz(mm, 0n))
      +hfvlt = st.fv.max_lt(fvh, fvm, fl_h, fl_m)
      st.aux.bind(x, m, pat, Mc.T.pair(), fv, ch, cm,
        st.NodeRes<ds, k, first, m, Bk.Term.Mat{nm, h, mm}, U32.sub(U32.sub(ch, 1), 1), U32.max(fvh, fvm), True{}, False{}, upto, acc, tail>,
        st.aux.ok(x, m, pat, Mc.T.pair(), fv, ch, cm, fvh, fvm, {==}, {==}, {==}, hfvlt,
          etgp => ep2 => ep3 => ef1 => ef2 => st.fvkids.m3.b0(m, pat, Mc.T.pair(), ch, cm, fvh, fvm, etgp, {==}, {==}, {==}, ep2, ep3, ef1, ef2),
          ecp, hlep, h308p, st_h, st_m, fv_h, fv_m, w_h, w_m),
        +st_p => +fv_p => +ep2 => +ep3 => +hchk_p => w_p =>
          +e0 = st.fd0(m, c, Mc.Img.header(14, 0, 1024, fv), 0, id, pat, ec)
          +e2 = st.fd2(m, c, Mc.Img.header(14, 0, 1024, fv), 0, id, pat, ec)
          +e3 = st.fd3(m, c, Mc.Img.header(14, 0, 1024, fv), 0, id, pat, ec)
          +hfits = st.fits.mk(14, 0, 1024, fv, {==}, {==}, {==}, hfvlt)
          +etg = st.tg_of(m, c, 14, 0, 1024, fv, e0, hfits)
          +efv = st.fv_of(m, c, 14, 0, 1024, fv, e0, hfits)
          +hst_fl = st.fl_of(m, c, 14, 0, 1024, fv, 1024, e0, hfits, {==})
          +hnb = st.fl_of(m, c, 14, 0, 1024, fv, 4096, e0, hfits, {==})
          +hdt = st.fl_of(m, c, 14, 0, 1024, fv, 512, e0, hfits, {==})
          +hvl = K.bool.or_r(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(ds, Bk.Term.Mat{nm, h, mm}, False{}), {==})
          +hcv = st.ncon(m, c, 14, etg, {==})
          +emk = st.mask_of(m, c, 14, etg, hnb)
          +hfv = st.fvok.nz(m, c, 14, fv, etg, {==}, efv, st.fvkids.m2(m, c, 14, pat, fv, etg, {==}, {==}, e3, fv_p))
          +hst = st.stok.nz(m, c, 14, etg, {==}, st.ptrs.m2(m, c, pat, emk, e3, st_p))
          +hlf = img.u32.eq_of(Hp.Fd(2n, m, c), Mc.Img.id(ks, nm, 0),
            Equal.trans(U32, Hp.Fd(2n, m, c), id, Mc.Img.id(ks, nm, 0), e2, ei))
          +en = Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Hp.V.name(ks, Hp.Fd(2n, m, c)), Hp.V.name(ks, id), Some{nm},
            Equal.cong(U32, Maybe<&2, List<&2, Word(8n)>>, z => Hp.V.name(ks, z), Hp.Fd(2n, m, c), id, e2), ev)
          +hin = st.in.book(x, c, h308, hle)
          +hnz = st.nz.of308(c, h308)
          st.NodeRes{hle, hst_fl, efv, hfvlt, {==}, {==},
            +d =>
              +eh = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(2n, m, pat), d), Hp.V.tm(g, x, m, ch, d), Some{h},
                Equal.cong(U32, Maybe<&2, Bk.Term>, z => Hp.V.tm(g, x, m, z, d), Hp.Fd(2n, m, pat), ch, ep2),
                st.vtm.raise(st.Fsz(h, 0n), g, x, m, ch, d, h, st.Fsz.mono(h, 0n, st.Fsz(mm, 0n), N.le_zero(st.Fsz(mm, 0n))), tm_h(d)))
              +em = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(3n, m, pat), d), Hp.V.tm(g, x, m, cm, d), Some{mm},
                Equal.cong(U32, Maybe<&2, Bk.Term>, z => Hp.V.tm(g, x, m, z, d), Hp.Fd(3n, m, pat), cm, ep3),
                st.vtm.raise(st.Fsz(mm, 0n), g, x, m, cm, d, mm, st.Fsz.ge(h, st.Fsz(mm, 0n)), tm_m(d)))
              +eb0 = {
                %Equal.sym(U32, Hp.Fd(3n, m, c), pat, e3) :
                  {Hp.V.aux(m, _, Mc.T.pair(), Hp.V.tm(g, x, m, Hp.Fd(2n, m, _), d), Hp.V.tm(g, x, m, Hp.Fd(3n, m, _), d),
                    a => b => Hp.V.mat(Hp.V.name(ks, Hp.Fd(2n, m, c)), Some{a}, Some{b})) == Some{Bk.Term.Mat{nm, h, mm}} : Maybe<&2, Bk.Term>}
                %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(2n, m, pat), d), Some{h}, eh) :
                  {Hp.V.aux(m, pat, Mc.T.pair(), _, Hp.V.tm(g, x, m, Hp.Fd(3n, m, pat), d),
                    a => b => Hp.V.mat(Hp.V.name(ks, Hp.Fd(2n, m, c)), Some{a}, Some{b})) == Some{Bk.Term.Mat{nm, h, mm}} : Maybe<&2, Bk.Term>}
                %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(3n, m, pat), d), Some{mm}, em) :
                  {Hp.V.aux(m, pat, Mc.T.pair(), Some{h}, _,
                    a => b => Hp.V.mat(Hp.V.name(ks, Hp.Fd(2n, m, c)), Some{a}, Some{b})) == Some{Bk.Term.Mat{nm, h, mm}} : Maybe<&2, Bk.Term>}
                %Equal.sym(Bool, Hp.V.aux.chk(m, pat, Mc.T.pair()), True{}, hchk_p) :
                  {Bool.pick(Maybe<&2, Bk.Term>, _, Hp.V.mat(Hp.V.name(ks, Hp.Fd(2n, m, c)), Some{h}, Some{mm}), None{}) == Some{Bk.Term.Mat{nm, h, mm}} : Maybe<&2, Bk.Term>}
                %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Hp.V.name(ks, Hp.Fd(2n, m, c)), Some{nm}, en) :
                  {Hp.V.mat(_, Some{h}, Some{mm}) == Some{Bk.Term.Mat{nm, h, mm}} : Maybe<&2, Bk.Term>}
                {==}
              : {Hp.V.build(14n, x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                  e => Hp.V.tm(1n+g, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+g, x, m, Hp.Fd(3n, m, c), e),
                  tg0 => d1 => d2 => k0 => Hp.V.aux(m, Hp.Fd(3n, m, c), tg0, Hp.V.tm(g, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1),
                    Hp.V.tm(g, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k0)) == Some{Bk.Term.Mat{nm, h, mm}} : Maybe<&2, Bk.Term>}}
              st.vtm.mk2(g, x, m, c, d, Bk.Term.Mat{nm, h, mm}, hnz,
                st.build.tg2(1n+g, g, x, m, c, d, 14, Hp.V.quan(Hp.Qn(m, c)), Bk.Term.Mat{nm, h, mm}, etg, {==}, eb0),
                st.vchk.mk(x, m, c, d, Bk.Term.Mat{nm, h, mm}, hnb, hdt, hvl, hcv, {==}, hlf, hfv, hst)),
            +f => st.within.m2(f, m, c, pat, x, emk, e3, hin, w_p),
            lay_out, h308_out})

# 3-child node with auxiliary cell in field 3 (Eql tag 16 + T.pair, Rwt tag 18 + T.rwt_pf)
def st.go.eql_rwt(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells,
  +t: Bk.Term, +a: Bk.Term, +b: Bk.Term, +g0: Bk.Term,
  +tg: U32, +atg: U32, +pfv: U32, +val: Bool,
  +c2: U32, +fv2: U32, +v2: Bool, +d2: Bool,
  +pat: U32,
  +c3: U32, +fv3: U32, +v3: Bool, +d3: Bool,
  +c4: U32, +fv4: U32, +v4: Bool, +d4: Bool,
  +upto: U32, +acc: List<&2, Cr.Cir.Cell>, +tail: List<&2, Bk.Term>,
  +accp: List<&2, Cr.Cir.Cell>, +tailp: List<&2, Bk.Term>,
  +acc3: List<&2, Cr.Cir.Cell>, +tail3: List<&2, Bk.Term>,
  +hsz: {st.Fsz(t, 0n) == 2n+st.Fsz(a, st.Fsz(b, st.Fsz(g0, 0n))) : Nat},
  +htg: {U32.is_lt(tg, 64) == True{} : Bool}, +htgnz: {U32.is_zero(tg) == False{} : Bool},
  +hncon: {U32.is_eq(tg, Mc.T.con()) == False{} : Bool},
  +emk3: {Hs.Tbl.mask(tg) == 3 : U32},
  +eb2: {U32.from_nat(Hs.Tbl.bind(tg, 2n)) == 0 : U32}, +eb3: {U32.from_nat(Hs.Tbl.bind(tg, 3n)) == 0 : U32},
  +hatg: {U32.is_lt(atg, 64) == True{} : Bool}, +hatgnz: {U32.is_zero(atg) == False{} : Bool},
  +aemk3: {Hs.Tbl.mask(atg) == 3 : U32},
  +hval: {Bool.or(Bool.not(val), El.Eval.vals(ds, t, False{})) == True{} : Bool},
  +hdat: {El.Term.is_data(t) == False{} : Bool},
  hpfvlt_fn: {U32.is_lt(fv3, 524288) == True{} : Bool} -> {U32.is_lt(fv4, 524288) == True{} : Bool} -> {U32.is_lt(pfv, 524288) == True{} : Bool},
  pekids: {Hp.Tg(m, pat) == atg : U32} -> {Hp.Fd(2n, m, pat) == c3 : U32} -> {Hp.Fd(3n, m, pat) == c4 : U32} ->
    {Hp.Fv(m, c3) == fv3 : U32} -> {Hp.Fv(m, c4) == fv4 : U32} -> {Hp.V.fv.kids(m, pat) == pfv : U32},
  hqk: @+q: U32 -> {Hp.V.q.ok(q, t) == True{} : Bool},
  hlf: @+c: U32 -> @+d: Nat -> {Hp.V.leaf.ok(I.Cx.of(ds, k, first), U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) == True{} : Bool},
  eb_fn: @+c: U32 -> @+d: Nat ->
    {Hp.Fd(2n, m, c) == c2 : U32} -> {Hp.Fd(3n, m, c) == pat : U32} ->
    {Hp.Fd(2n, m, pat) == c3 : U32} -> {Hp.Fd(3n, m, pat) == c4 : U32} ->
    {Hp.V.aux.chk(m, pat, atg) == True{} : Bool} ->
    (@+e: Nat -> {Hp.V.tm(1n+st.Fsz(a, st.Fsz(b, st.Fsz(g0, 0n))), I.Cx.of(ds, k, first), m, c2, e) == Some{a} : Maybe<&2, Bk.Term>}) ->
    (@+e: Nat -> {Hp.V.tm(st.Fsz(a, st.Fsz(b, st.Fsz(g0, 0n))), I.Cx.of(ds, k, first), m, c3, e) == Some{b} : Maybe<&2, Bk.Term>}) ->
    (@+e: Nat -> {Hp.V.tm(st.Fsz(a, st.Fsz(b, st.Fsz(g0, 0n))), I.Cx.of(ds, k, first), m, c4, e) == Some{g0} : Maybe<&2, Bk.Term>}) ->
    {Hp.V.build(U32.to_nat(tg), I.Cx.of(ds, k, first), m, c, d, Hp.V.quan(Hp.Qn(m, c)),
      e => Hp.V.tm(1n+st.Fsz(a, st.Fsz(b, st.Fsz(g0, 0n))), I.Cx.of(ds, k, first), m, Hp.Fd(2n, m, c), e),
      e => Hp.V.tm(1n+st.Fsz(a, st.Fsz(b, st.Fsz(g0, 0n))), I.Cx.of(ds, k, first), m, Hp.Fd(3n, m, c), e),
      tg0 => d1 => d2 => k0 => Hp.V.aux(m, Hp.Fd(3n, m, c), tg0,
        Hp.V.tm(st.Fsz(a, st.Fsz(b, st.Fsz(g0, 0n))), I.Cx.of(ds, k, first), m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1),
        Hp.V.tm(st.Fsz(a, st.Fsz(b, st.Fsz(g0, 0n))), I.Cx.of(ds, k, first), m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k0)) == Some{t} : Maybe<&2, Bk.Term>},
  +ec: {Cr.Cir.Cells.get(m, U32.sub(c2, 1)) == Cr.Cir.Cell{Mc.Img.header(tg, 0, 1024, U32.max(fv2, pfv)), 0, c2, pat} : Cr.Cir.Cell},
  +hle: {U32.is_le(U32.sub(c2, 1), k) == True{} : Bool},
  +h308: N.Le(308n, U32.to_nat(U32.sub(c2, 1))),
  +ecp: {Cr.Cir.Cells.get(m, pat) == Cr.Cir.Cell{Mc.Img.header(atg, 0, 1024, pfv), 0, c3, c4} : Cr.Cir.Cell},
  +hlep: {U32.is_le(pat, k) == True{} : Bool},
  +h308p: N.Le(308n, U32.to_nat(pat)),
  res2: st.NodeRes<ds, k, first, m, a, c2, fv2, v2, d2, pat, accp, tailp>,
  res3: st.NodeRes<ds, k, first, m, b, c3, fv3, v3, d3, c4, acc3, tail3>,
  res4: st.NodeRes<ds, k, first, m, g0, c4, fv4, v4, d4, upto, acc, tail>) ->
  st.NodeRes<ds, k, first, m, t, U32.sub(c2, 1), U32.max(fv2, pfv), val, False{}, upto, acc, tail>:
  match res2 res3 res4:
    case st.NodeRes{_, +st2, +efv2, +fl2, _, _, tm2, w2, _, _} st.NodeRes{_, +st3, +efv3, +fl3, _, _, tm3, w3, _, _} st.NodeRes{_, +st4, +efv4, +fl4, _, _, tm4, w4, lay_out, +h308_out}:
      +x = I.Cx.of(ds, k, first)
      +c = U32.sub(c2, 1)
      +fv = U32.max(fv2, pfv)
      +g = st.Fsz(a, st.Fsz(b, st.Fsz(g0, 0n)))
      +hpfvlt = hpfvlt_fn(fl3, fl4)
      +hfvlt = st.fv.max_lt(fv2, pfv, fl2, hpfvlt)
      st.aux.bind(x, m, pat, atg, pfv, c3, c4,
        st.NodeRes<ds, k, first, m, t, U32.sub(c2, 1), U32.max(fv2, pfv), val, False{}, upto, acc, tail>,
        st.aux.ok(x, m, pat, atg, pfv, c3, c4, fv3, fv4, hatg, hatgnz, aemk3, hpfvlt, pekids,
          ecp, hlep, h308p, st3, st4, efv3, efv4, w3, w4),
        +st_p => +fv_p => +ep2 => +ep3 => +hchk_p => w_p =>
          +e0 = st.fd0(m, c, Mc.Img.header(tg, 0, 1024, fv), 0, c2, pat, ec)
          +e2 = st.fd2(m, c, Mc.Img.header(tg, 0, 1024, fv), 0, c2, pat, ec)
          +e3 = st.fd3(m, c, Mc.Img.header(tg, 0, 1024, fv), 0, c2, pat, ec)
          +hfits = st.fits.mk(tg, 0, 1024, fv, htg, {==}, {==}, hfvlt)
          +etg = st.tg_of(m, c, tg, 0, 1024, fv, e0, hfits)
          +efv = st.fv_of(m, c, tg, 0, 1024, fv, e0, hfits)
          +hst_fl = st.fl_of(m, c, tg, 0, 1024, fv, 1024, e0, hfits, {==})
          +hnb = st.fl_of(m, c, tg, 0, 1024, fv, 4096, e0, hfits, {==})
          +hdt = Equal.trans(Bool, Hp.Fl(m, c, 512), False{}, El.Term.is_data(t),
            st.fl_of(m, c, tg, 0, 1024, fv, 512, e0, hfits, {==}), Equal.sym(Bool, El.Term.is_data(t), False{}, hdat))
          +hvl = K.bool.or_l(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(ds, t, False{}),
            K.bool.not_f(Hp.Fl(m, c, 256), st.fl_of(m, c, tg, 0, 1024, fv, 256, e0, hfits, {==})))
          +hcv = st.ncon(m, c, tg, etg, hncon)
          +emk = Equal.trans(U32, Hp.V.mask(m, c), Hs.Tbl.mask(tg), 3, st.mask_of(m, c, tg, etg, hnb), emk3)
          +hfv = st.fvok.nz(m, c, tg, fv, etg, htgnz, efv,
            st.fvkids.m3.b0(m, c, tg, c2, pat, fv2, pfv, etg, emk3, eb2, eb3, e2, e3, efv2, fv_p))
          +hst = st.stok.nz(m, c, tg, etg, htgnz, st.ptrs.m3(m, c, c2, pat, emk, e2, e3, st2, st_p))
          +hin = st.in.book(x, c, h308, hle)
          +hnz = st.nz.of308(c, h308)
          +hbg = st.Fsz.ge(a, st.Fsz(b, st.Fsz(g0, 0n)))
          st.NodeRes{hle, hst_fl, efv, hfvlt, hval, Equal.sym(Bool, El.Term.is_data(t), False{}, hdat),
            +d =>
              %Equal.sym(Nat, st.Fsz(t, 0n), 2n+g, hsz) : {Hp.V.tm(_, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
              st.vtm.mk2(g, x, m, c, d, t, hnz,
                st.build.tg2(1n+g, g, x, m, c, d, tg, Hp.V.quan(Hp.Qn(m, c)), t, etg, {==},
                  eb_fn(c, d, e2, e3, ep2, ep3, hchk_p,
                    +e => st.vtm.raise(st.Fsz(a, 0n), 1n+g, x, m, c2, e, a,
                      N.le_succ(st.Fsz(a, 0n), g, st.Fsz.mono(a, 0n, st.Fsz(b, st.Fsz(g0, 0n)), N.le_zero(st.Fsz(b, st.Fsz(g0, 0n))))), tm2(e)),
                    +e => st.vtm.raise(st.Fsz(b, 0n), g, x, m, c3, e, b,
                      N.le_trans(st.Fsz(b, 0n), st.Fsz(b, st.Fsz(g0, 0n)), g, st.Fsz.mono(b, 0n, st.Fsz(g0, 0n), N.le_zero(st.Fsz(g0, 0n))), hbg), tm3(e)),
                    +e => st.vtm.raise(st.Fsz(g0, 0n), g, x, m, c4, e, g0,
                      N.le_trans(st.Fsz(g0, 0n), st.Fsz(b, st.Fsz(g0, 0n)), g, st.Fsz.ge(b, st.Fsz(g0, 0n)), hbg), tm4(e)))),
                st.vchk.mk(x, m, c, d, t, hnb, hdt, hvl, hcv, hqk(Hp.Qn(m, c)), hlf(c, d), hfv, hst)),
            +f => st.within.m3(f, m, c, c2, pat, x, emk, e2, e3, hin, w2, w_p),
            lay_out, h308_out})

def st.build.eql_rwt(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +c2: U32, +pat: U32, +c3: U32, +c4: U32,
  +atg: U32, +d2: Nat, +d3: Nat, +d4: Nat, +a: Bk.Term, +b: Bk.Term, +g0: Bk.Term,
  k: Bk.Term -> Bk.Term -> Bk.Term -> Bk.Term,
  +e2: {Hp.Fd(2n, m, c) == c2 : U32}, +e3: {Hp.Fd(3n, m, c) == pat : U32},
  +ep2: {Hp.Fd(2n, m, pat) == c3 : U32}, +ep3: {Hp.Fd(3n, m, pat) == c4 : U32},
  +hchk_p: {Hp.V.aux.chk(m, pat, atg) == True{} : Bool},
  +ea: {Hp.V.tm(1n+f, x, m, c2, d2) == Some{a} : Maybe<&2, Bk.Term>},
  +eb: {Hp.V.tm(f, x, m, c3, d3) == Some{b} : Maybe<&2, Bk.Term>},
  +eg: {Hp.V.tm(f, x, m, c4, d4) == Some{g0} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.bind(Hp.V.tm(1n+f, x, m, Hp.Fd(2n, m, c), d2), u =>
    Hp.V.aux(m, Hp.Fd(3n, m, c), atg, Hp.V.tm(f, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d3),
      Hp.V.tm(f, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d4), v => w => Some{k(u, v, w)})) == Some{k(a, b, g0)} : Maybe<&2, Bk.Term>}:
  +ex = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f, x, m, Hp.Fd(2n, m, c), d2), Hp.V.tm(1n+f, x, m, c2, d2), Some{a},
    Equal.cong(U32, Maybe<&2, Bk.Term>, z => Hp.V.tm(1n+f, x, m, z, d2), Hp.Fd(2n, m, c), c2, e2), ea)
  +ey = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(2n, m, pat), d3), Hp.V.tm(f, x, m, c3, d3), Some{b},
    Equal.cong(U32, Maybe<&2, Bk.Term>, z => Hp.V.tm(f, x, m, z, d3), Hp.Fd(2n, m, pat), c3, ep2), eb)
  +ez = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(3n, m, pat), d4), Hp.V.tm(f, x, m, c4, d4), Some{g0},
    Equal.cong(U32, Maybe<&2, Bk.Term>, z => Hp.V.tm(f, x, m, z, d4), Hp.Fd(3n, m, pat), c4, ep3), eg)
  %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f, x, m, Hp.Fd(2n, m, c), d2), Some{a}, ex) :
    {Hp.V.bind(_, u => Hp.V.aux(m, Hp.Fd(3n, m, c), atg, Hp.V.tm(f, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d3),
      Hp.V.tm(f, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d4), v => w => Some{k(u, v, w)})) == Some{k(a, b, g0)} : Maybe<&2, Bk.Term>}
  %Equal.sym(U32, Hp.Fd(3n, m, c), pat, e3) :
    {Hp.V.aux(m, _, atg, Hp.V.tm(f, x, m, Hp.Fd(2n, m, _), d3),
      Hp.V.tm(f, x, m, Hp.Fd(3n, m, _), d4), v => w => Some{k(a, v, w)}) == Some{k(a, b, g0)} : Maybe<&2, Bk.Term>}
  %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(2n, m, pat), d3), Some{b}, ey) :
    {Hp.V.aux(m, pat, atg, _, Hp.V.tm(f, x, m, Hp.Fd(3n, m, pat), d4), v => w => Some{k(a, v, w)}) == Some{k(a, b, g0)} : Maybe<&2, Bk.Term>}
  %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(3n, m, pat), d4), Some{g0}, ez) :
    {Hp.V.aux(m, pat, atg, Some{b}, _, v => w => Some{k(a, v, w)}) == Some{k(a, b, g0)} : Maybe<&2, Bk.Term>}
  %Equal.sym(Bool, Hp.V.aux.chk(m, pat, atg), True{}, hchk_p) :
    {Bool.pick(Maybe<&2, Bk.Term>, _, Some{k(a, b, g0)}, None{}) == Some{k(a, b, g0)} : Maybe<&2, Bk.Term>}
  {==}

# Data-level name membership (duplicable across recursive subterms)
def st.AllIn(xs: List<&2, List<&2, Word(8n)>>, +ys: List<&2, List<&2, Word(8n)>>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, xr}:
      st.P2({st.tr.first(ys, x) == Some{x} : Maybe<&2, List<&2, Word(8n)>>}, st.AllIn(xr, ys))

def st.allin.hd(+x: List<&2, Word(8n)>, +xs: List<&2, List<&2, Word(8n)>>, +ys: List<&2, List<&2, Word(8n)>>,
  h: st.AllIn(Con{x, xs}, ys)) -> {st.tr.first(ys, x) == Some{x} : Maybe<&2, List<&2, Word(8n)>>}:
  (hx, _) = h
  hx

def st.allin.tl(+x: List<&2, Word(8n)>, +xs: List<&2, List<&2, Word(8n)>>, +ys: List<&2, List<&2, Word(8n)>>,
  h: st.AllIn(Con{x, xs}, ys)) -> st.AllIn(xs, ys):
  (_, hr) = h
  hr

def st.allin.names.tup(m: Maybe<&2, Cr.Cir.Cell>, +acc: List<&2, List<&2, Word(8n)>>, +ys: List<&2, List<&2, Word(8n)>>,
  -more: List<&2, List<&2, Word(8n)>> -> List<&2, List<&2, Word(8n)>>,
  h: st.AllIn(Mc.Img.names.tup(m, acc, more), ys),
  hm: st.AllIn(more(acc), ys) -> st.AllIn(acc, ys)) -> st.AllIn(acc, ys):
  match m:
    case Some{_}:
      h
    case None{}:
      hm(h)

def st.allin.names(+t: Bk.Term, +acc: List<&2, List<&2, Word(8n)>>, +ys: List<&2, List<&2, Word(8n)>>,
  h: st.AllIn(Mc.Img.names(t, acc), ys)) -> st.AllIn(acc, ys):
  match t:
    case Bk.Term.Var{_}:
      h
    case Bk.Term.Ref{_}:
      h
    case Bk.Term.Ann{+a, +b}:
      st.allin.names(b, acc, ys, st.allin.names(a, Mc.Img.names(b, acc), ys, h))
    case Bk.Term.Let{_, +v, +f}:
      st.allin.names(f, acc, ys, st.allin.names(v, Mc.Img.names(f, acc), ys, h))
    case Bk.Term.Typ{+a}:
      st.allin.names(a, acc, ys, h)
    case Bk.Term.Min{+a, +b}:
      st.allin.names(b, acc, ys, st.allin.names(a, Mc.Img.names(b, acc), ys, h))
    case Bk.Term.All{_, +a, +b}:
      st.allin.names(b, acc, ys, st.allin.names(a, Mc.Img.names(b, acc), ys, h))
    case Bk.Term.Lam{_, +f}:
      st.allin.names(f, acc, ys, h)
    case Bk.Term.App{_, +f, +a}:
      st.allin.names(a, acc, ys, st.allin.names(f, Mc.Img.names(a, acc), ys, h))
    case Bk.Term.Sig{_, +a, +b}:
      st.allin.names(b, acc, ys, st.allin.names(a, Mc.Img.names(b, acc), ys, h))
    case Bk.Term.Tup{+q, +a, +b}:
      st.allin.names.tup(Mc.Img.fold(Bk.Term.Tup{q, a, b}), acc, ys, ac => Mc.Img.names(a, Mc.Img.names(b, ac)), h,
        h0 => st.allin.names(b, acc, ys, st.allin.names(a, Mc.Img.names(b, acc), ys, h0)))
    case Bk.Term.Prj{+h0}:
      st.allin.names(h0, acc, ys, h)
    case Bk.Term.Enu{_}:
      h
    case Bk.Term.Lab{+nm}:
      st.allin.tl(nm, acc, ys, h)
    case Bk.Term.Mat{+nm, +h0, +mm}:
      st.allin.names(mm, acc, ys, st.allin.names(h0, Mc.Img.names(mm, acc), ys,
        st.allin.tl(nm, Mc.Img.names(h0, Mc.Img.names(mm, acc)), ys, h)))
    case Bk.Term.Efq{}:
      h
    case Bk.Term.Eql{+a, +b, +z}:
      st.allin.names(z, acc, ys, st.allin.names(b, Mc.Img.names(z, acc), ys, st.allin.names(a, Mc.Img.names(b, Mc.Img.names(z, acc)), ys, h)))
    case Bk.Term.Rfl{}:
      h
    case Bk.Term.Rwt{+e, +P, +f}:
      st.allin.names(f, acc, ys, st.allin.names(P, Mc.Img.names(f, acc), ys, st.allin.names(e, Mc.Img.names(P, Mc.Img.names(f, acc)), ys, h)))

def st.allin.cons(+n: List<&2, Word(8n)>, xs: List<&2, List<&2, Word(8n)>>, +ys: List<&2, List<&2, Word(8n)>>,
  h: st.AllIn(xs, ys)) -> st.AllIn(xs, Con{n, ys}):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +xr}:
      (hx, hr) = h
      Tuple{st.in.tl(n, ys)(x, hx), st.allin.cons(n, xr, ys, hr)}

def st.allin.refl(xs: List<&2, List<&2, Word(8n)>>) -> st.AllIn(xs, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +xr}:
      Tuple{st.in.hd(x, xr), st.allin.cons(x, xr, xr, st.allin.refl(xr))}

def st.allin.known(+xs: List<&2, List<&2, Word(8n)>>) -> st.AllIn(xs, Mc.Img.known(xs)):
  +l1 = {Con{Mc.Img.name.gt(), xs} : List<&2, List<&2, Word(8n)>>}
  +l2 = {Con{Mc.Img.name.eq(), l1} : List<&2, List<&2, Word(8n)>>}
  +l3 = {Con{Mc.Img.name.lt(), l2} : List<&2, List<&2, Word(8n)>>}
  +l4 = {Con{Mc.Img.name.succ(), l3} : List<&2, List<&2, Word(8n)>>}
  +l5 = {Con{Mc.Img.name.zero(), l4} : List<&2, List<&2, Word(8n)>>}
  +l6 = {Con{Mc.Img.name.u32(), l5} : List<&2, List<&2, Word(8n)>>}
  +l7 = {Con{Pg.Program.name.main(), l6} : List<&2, List<&2, Word(8n)>>}
  +l8 = {Con{El.Quan.name(Bk.Quan.Q2{}), l7} : List<&2, List<&2, Word(8n)>>}
  +l9 = {Con{El.Quan.name(Bk.Quan.Q1{}), l8} : List<&2, List<&2, Word(8n)>>}
  +l10 = {Con{El.Quan.name(Bk.Quan.Q0{}), l9} : List<&2, List<&2, Word(8n)>>}
  +l11 = {Con{Pg.Program.name.false(), l10} : List<&2, List<&2, Word(8n)>>}
  +l12 = {Con{Pg.Program.name.true(), l11} : List<&2, List<&2, Word(8n)>>}
  +l13 = {Con{Pg.Program.name.wcon(), l12} : List<&2, List<&2, Word(8n)>>}
  +l14 = {Con{Pg.Program.name.wnil(), l13} : List<&2, List<&2, Word(8n)>>}
  +l15 = {Con{Pg.Program.name.con(), l14} : List<&2, List<&2, Word(8n)>>}
  +l16 = {Con{Pg.Program.name.nil(), l15} : List<&2, List<&2, Word(8n)>>}
  +h0 = st.allin.refl(xs)
  +h1 = st.allin.cons(Mc.Img.name.gt(), xs, xs, h0)
  +h2 = st.allin.cons(Mc.Img.name.eq(), xs, l1, h1)
  +h3 = st.allin.cons(Mc.Img.name.lt(), xs, l2, h2)
  +h4 = st.allin.cons(Mc.Img.name.succ(), xs, l3, h3)
  +h5 = st.allin.cons(Mc.Img.name.zero(), xs, l4, h4)
  +h6 = st.allin.cons(Mc.Img.name.u32(), xs, l5, h5)
  +h7 = st.allin.cons(Pg.Program.name.main(), xs, l6, h6)
  +h8 = st.allin.cons(El.Quan.name(Bk.Quan.Q2{}), xs, l7, h7)
  +h9 = st.allin.cons(El.Quan.name(Bk.Quan.Q1{}), xs, l8, h8)
  +h10 = st.allin.cons(El.Quan.name(Bk.Quan.Q0{}), xs, l9, h9)
  +h11 = st.allin.cons(Pg.Program.name.false(), xs, l10, h10)
  +h12 = st.allin.cons(Pg.Program.name.true(), xs, l11, h11)
  +h13 = st.allin.cons(Pg.Program.name.wcon(), xs, l12, h12)
  +h14 = st.allin.cons(Pg.Program.name.wnil(), xs, l13, h13)
  +h15 = st.allin.cons(Pg.Program.name.con(), xs, l14, h14)
  +h16 = st.allin.cons(Pg.Program.name.nil(), xs, l15, h15)
  st.allin.cons(Pg.Program.name.unit(), xs, l16, h16)

def st.go.tup(mf: Maybe<&2, Cr.Cir.Cell>, +ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells, +M: U32,
  +hkm: N.Le(1n+U32.to_nat(k), U32.to_nat(M)),
  +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  +upto: U32, +acc: List<&2, Cr.Cir.Cell>, +tail: List<&2, Bk.Term>,
  -more_go: List<&2, Cr.Cir.Cell> -> Mc.Img.Out,
  -more_pre: List<&2, Bk.Term> -> List<&2, Bk.Term>,
  none_fn: {Mc.Img.fold(Bk.Term.Tup{q, a, b}) == None{} : Maybe<&2, Cr.Cir.Cell>} ->
    st.Lay(Mc.Img.Out.cells(more_go(acc)), more_pre(tail), m, I.Cx.terms(ds), k, Mc.Img.Out.at(more_go(acc))) ->
    N.Le(308n, U32.to_nat(Mc.Img.Out.at(more_go(acc)))) ->
    st.NodeRes<ds, k, first, m, Bk.Term.Tup{q, a, b},
      Mc.Img.Out.at(more_go(acc)), Mc.Img.Out.fv(more_go(acc)), Mc.Img.Out.value(more_go(acc)), Mc.Img.Out.data(more_go(acc)),
      upto, acc, tail>,
  +ef: {Mc.Img.fold(Bk.Term.Tup{q, a, b}) == mf : Maybe<&2, Cr.Cir.Cell>},
  lay: st.Lay(Mc.Img.Out.cells(Mc.Img.go.tup(mf, upto, acc, more_go)), I.Cx.pre.tup(mf, Bk.Term.Tup{q, a, b}, tail, more_pre),
    m, I.Cx.terms(ds), k, Mc.Img.Out.at(Mc.Img.go.tup(mf, upto, acc, more_go))),
  +h308: N.Le(308n, U32.to_nat(Mc.Img.Out.at(Mc.Img.go.tup(mf, upto, acc, more_go))))) ->
  st.NodeRes<ds, k, first, m, Bk.Term.Tup{q, a, b},
    Mc.Img.Out.at(Mc.Img.go.tup(mf, upto, acc, more_go)),
    Mc.Img.Out.fv(Mc.Img.go.tup(mf, upto, acc, more_go)),
    Mc.Img.Out.value(Mc.Img.go.tup(mf, upto, acc, more_go)),
    Mc.Img.Out.data(Mc.Img.go.tup(mf, upto, acc, more_go)),
    upto, acc, tail>:
  match mf:
    case Some{+cell}:
      +hsz = Equal.cong(Maybe<&2, Cr.Cir.Cell>, Nat, r => st.Fsz.tup(r, 0n, 1n+st.Fsz(a, st.Fsz(b, 0n))),
        Mc.Img.fold(Bk.Term.Tup{q, a, b}), Some{cell}, ef)
      st.go.fold(ds, k, first, m, M, hkm, Bk.Term.Tup{q, a, b}, cell, upto, acc, tail,
        hsz, st.fold.ok(Bk.Term.Tup{q, a, b}, cell, ef), lay, h308)
    case None{}:
      none_fn(ef, lay, h308)

def st.ref.prim.of(+n3: U32, +p: U32, +e3: {n3 == p : U32}, +ep: {U32.and(p, 255) == p : U32}) ->
  {U32.is_zero(U32.and(U32.shrn(n3, 8n), 8191)) && (U32.is_zero(U32.and(n3, 255)) || U32.is_eq(U32.and(n3, 255), p)) == True{} : Bool}:
  +e3b = Equal.trans(U32, U32.and(n3, 255), U32.and(p, 255), p,
    Equal.cong(U32, U32, z => U32.and(z, 255), n3, p, e3), ep)
  +ephi = Equal.trans(U32, U32.shrn(p, 8n), U32.shrn(U32.and(p, 255), 8n), 0,
    Equal.cong(U32, U32, z => U32.shrn(z, 8n), p, U32.and(p, 255), Equal.sym(U32, U32.and(p, 255), p, ep)),
    Equal.trans(U32, U32.shrn(U32.and(p, 255), 8n), U32.and(U32.shrn(p, 8n), 0), 0,
      Hs.mask.shr_and(p, 255, 8n), Hs.mask.and_zero(U32.shrn(p, 8n))))
  +e3hi = Equal.trans(U32, U32.and(U32.shrn(n3, 8n), 8191), U32.and(U32.shrn(p, 8n), 8191), 0,
    Equal.cong(U32, U32, z => U32.and(U32.shrn(z, 8n), 8191), n3, p, e3),
    Equal.cong(U32, U32, z => U32.and(z, 8191), U32.shrn(p, 8n), 0, ephi))
  K.bool.and_i(U32.is_zero(U32.and(U32.shrn(n3, 8n), 8191)),
    U32.is_zero(U32.and(n3, 255)) || U32.is_eq(U32.and(n3, 255), p),
    Equal.cong(U32, Bool, z => U32.is_zero(z), U32.and(U32.shrn(n3, 8n), 8191), 0, e3hi),
    K.bool.or_r(U32.is_zero(U32.and(n3, 255)), U32.is_eq(U32.and(n3, 255), p),
      img.u32.eq_of(U32.and(n3, 255), p, e3b)))

# Hp.V.ref.prim at the start's context, with Img.prims written out
def st.ref.prim.unf(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +n3: U32, +nm: List<&2, Word(8n)>) ->
  {Hp.V.ref.prim(I.Cx.of(ds, k, first), n3, nm) == (U32.is_zero(U32.and(n3, 255)) || U32.is_eq(U32.and(n3, 255),
    Mc.Img.trie.find(Mc.Img.prims(ds, Mc.Img.refs(Mc.Img.defs(ds, Mc.I.book()), Mc.Img.Trie.none{})), nm))) : Bool}:
  %Hp.V.prims.eq(ds) :
    {Hp.V.ref.prim(I.Cx.of(ds, k, first), n3, nm) == (U32.is_zero(U32.and(n3, 255)) || U32.is_eq(U32.and(n3, 255), Mc.Img.trie.find(_, nm))) : Bool}
  {==}

def st.ref.prim.ok(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +prims: Mc.Img.Trie,
  +e_prims: {prims == Mc.Img.prims(ds, Mc.Img.refs(Mc.Img.defs(ds, Mc.I.book()), Mc.Img.Trie.none{})) : Mc.Img.Trie},
  +n3: U32, +nm: List<&2, Word(8n)>, +e3: {n3 == Mc.Img.trie.find(prims, nm) : U32}) ->
  {Hp.V.ref.prim(I.Cx.of(ds, k, first), n3, nm) == True{} : Bool}:
  %Equal.sym(Bool, Hp.V.ref.prim(I.Cx.of(ds, k, first), n3, nm),
    U32.is_zero(U32.and(n3, 255)) || U32.is_eq(U32.and(n3, 255),
      Mc.Img.trie.find(Mc.Img.prims(ds, Mc.Img.refs(Mc.Img.defs(ds, Mc.I.book()), Mc.Img.Trie.none{})), nm)),
    st.ref.prim.unf(ds, k, first, n3, nm)) : {_ == True{} : Bool}
  %e_prims : {U32.is_zero(U32.and(n3, 255)) || U32.is_eq(U32.and(n3, 255), Mc.Img.trie.find(_, nm)) == True{} : Bool}
  +ep = {(%Equal.sym(Mc.Img.Trie, prims, Mc.Img.prims(ds, Mc.Img.refs(Mc.Img.defs(ds, Mc.I.book()), Mc.Img.Trie.none{})), e_prims) :
    {U32.and(Mc.Img.trie.find(_, nm), 255) == Mc.Img.trie.find(_, nm) : U32};
    st.tr.all_byte.unf(Mc.Img.prims(ds, Mc.Img.refs(Mc.Img.defs(ds, Mc.I.book()), Mc.Img.Trie.none{})), nm,
      st.prims.byte(ds, Mc.Img.refs(Mc.Img.defs(ds, Mc.I.book()), Mc.Img.Trie.none{}), nm))) :
    {U32.and(Mc.Img.trie.find(prims, nm), 255) == Mc.Img.trie.find(prims, nm) : U32}}
  K.bool.and_r(U32.is_zero(U32.and(U32.shrn(n3, 8n), 8191)),
    U32.is_zero(U32.and(n3, 255)) || U32.is_eq(U32.and(n3, 255), Mc.Img.trie.find(prims, nm)),
    st.ref.prim.of(n3, Mc.Img.trie.find(prims, nm), e3, ep))

def st.tr.id.ev(+ds: List<&2, Bk.Def>, +ids: Mc.Img.Trie, +e_ids: {ids == st.ids(ds) : Mc.Img.Trie},
  +nm: List<&2, Word(8n)>, +M: U32, +hkn: N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(Mc.Img.names.defs(ds))), U32.to_nat(M)),
  +h1st: {st.tr.first(Mc.Img.known(Mc.Img.names.defs(ds)), nm) == Some{nm} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Hp.V.name(Mc.Img.known(Mc.Img.names.defs(ds)), Mc.Img.trie.find(ids, nm)) == Some{nm} : Maybe<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Mc.Img.Trie, ids, st.ids(ds), e_ids) :
    {Hp.V.name(Mc.Img.known(Mc.Img.names.defs(ds)), Mc.Img.trie.find(_, nm)) == Some{nm} : Maybe<&2, List<&2, Word(8n)>>}
  st.nm.ev(Mc.Img.known(Mc.Img.names.defs(ds)), nm, M, hkn, h1st)

def st.tr.id.ei(+ds: List<&2, Bk.Def>, +ids: Mc.Img.Trie, +e_ids: {ids == st.ids(ds) : Mc.Img.Trie},
  +nm: List<&2, Word(8n)>, +M: U32, +hkn: N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(Mc.Img.names.defs(ds))), U32.to_nat(M)),
  +h1st: {st.tr.first(Mc.Img.known(Mc.Img.names.defs(ds)), nm) == Some{nm} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Mc.Img.trie.find(ids, nm) == Mc.Img.id(Mc.Img.known(Mc.Img.names.defs(ds)), nm, 0) : U32}:
  %Equal.sym(Mc.Img.Trie, ids, st.ids(ds), e_ids) :
    {Mc.Img.trie.find(_, nm) == Mc.Img.id(Mc.Img.known(Mc.Img.names.defs(ds)), nm, 0) : U32}
  st.nm.ei(Mc.Img.known(Mc.Img.names.defs(ds)), nm, M, hkn, h1st)

def st.tr.ref.find(+ds: List<&2, Bk.Def>, +refs: Mc.Img.Trie, +e_refs: {refs == st.refs(ds) : Mc.Img.Trie},
  +nm: List<&2, Word(8n)>) ->
  {Mc.Img.trie.find(refs, nm) == Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), nm) : U32}:
  %Equal.sym(Mc.Img.Trie, refs, st.refs(ds), e_refs) :
    {Mc.Img.trie.find(_, nm) == Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), nm) : U32}
  st.tr.find.refs(Mc.Img.defs(ds, Mc.I.book()), nm)

# Main term induction for Mc.Img.go (with ids/refs/prims abstracted so Bend2 never unfolds tries)
def st.go.ok(t: Bk.Term, +ds: List<&2, Bk.Def>, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +prims: Mc.Img.Trie,
  +e_ids: {ids == st.ids(ds) : Mc.Img.Trie},
  +e_refs: {refs == st.refs(ds) : Mc.Img.Trie},
  +e_prims: {prims == Mc.Img.prims(ds, Mc.Img.refs(Mc.Img.defs(ds, Mc.I.book()), Mc.Img.Trie.none{})) : Mc.Img.Trie},
  +k: U32, +first: U32, +m: Cr.Cir.Cells, +M: U32, +M1: U32,
  +hkm: N.Le(1n+U32.to_nat(k), U32.to_nat(M)),
  +hkn: N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(Mc.Img.names.defs(ds))), U32.to_nat(M)),
  +upto: U32, +acc: List<&2, Cr.Cir.Cell>, +tail: List<&2, Bk.Term>, +nacc: List<&2, List<&2, Word(8n)>>,
  +hsub: st.AllIn(Mc.Img.names(t, nacc), Mc.Img.known(Mc.Img.names.defs(ds))),
  +hvb: N.Le(st.vb.t(t, 0n), U32.to_nat(M1)),
  lay: st.Lay(Mc.Img.Out.cells(Mc.Img.go(t, ids, refs, prims, upto, acc)), I.Cx.pre(t, tail), m, I.Cx.terms(ds), k,
    Mc.Img.Out.at(Mc.Img.go(t, ids, refs, prims, upto, acc))),
  +h308: N.Le(308n, U32.to_nat(Mc.Img.Out.at(Mc.Img.go(t, ids, refs, prims, upto, acc))))) ->
  st.NodeRes<ds, k, first, m, t,
    Mc.Img.Out.at(Mc.Img.go(t, ids, refs, prims, upto, acc)),
    Mc.Img.Out.fv(Mc.Img.go(t, ids, refs, prims, upto, acc)),
    Mc.Img.Out.value(Mc.Img.go(t, ids, refs, prims, upto, acc)),
    Mc.Img.Out.data(Mc.Img.go(t, ids, refs, prims, upto, acc)),
    upto, acc, tail>:
  match t:
    case Bk.Term.Var{+i}:
      (+ec, r1) = lay
      (_, r2) = r1
      (pl, lay1) = r2
      (_, hle_n) = pl
      +x = I.Cx.of(ds, k, first)
      +u = U32.from_nat(i)
      +fv = Hp.V.fv.var(u)
      +c = U32.sub(upto, 1)
      +hle = st.le.to(c, k, hle_n)
      +einc = st.u32.dec_inc(upto)
      +lay_out = st.lay.rew(acc, tail, m, I.Cx.terms(ds), k, U32.inc(c), upto, einc, lay1)
      +h308_out = st.ge308.rew(U32.inc(c), upto, einc, st.inc.ge308(c, k, M, h308, hle, hkm))
      +e0 = st.fd0(m, c, Mc.Img.header(0, 0, 1024, fv), 0, u, 0, ec)
      +e2 = st.fd2(m, c, Mc.Img.header(0, 0, 1024, fv), 0, u, 0, ec)
      +hfvlt = st.fv.var_lt(u)
      +hfits = st.fits.mk(0, 0, 1024, fv, {==}, {==}, {==}, hfvlt)
      +etg = st.tg_of(m, c, 0, 0, 1024, fv, e0, hfits)
      +efv = st.fv_of(m, c, 0, 0, 1024, fv, e0, hfits)
      +hst_fl = st.fl_of(m, c, 0, 0, 1024, fv, 1024, e0, hfits, {==})
      +hnb = st.fl_of(m, c, 0, 0, 1024, fv, 4096, e0, hfits, {==})
      +hdt = st.fl_of(m, c, 0, 0, 1024, fv, 512, e0, hfits, {==})
      +hvl = K.bool.or_l(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(ds, Bk.Term.Var{i}, False{}),
        K.bool.not_f(Hp.Fl(m, c, 256), st.fl_of(m, c, 0, 0, 1024, fv, 256, e0, hfits, {==})))
      +hcv = st.ncon(m, c, 0, etg, {==})
      +emk = st.mask_of(m, c, 0, etg, hnb)
      +hnz_fv = Equal.trans(Bool, U32.is_zero(Hp.Fv(m, c)), U32.is_zero(fv), False{},
        Equal.cong(U32, Bool, z => U32.is_zero(z), Hp.Fv(m, c), fv, efv), st.fv.var_nz(u))
      +etn = Equal.trans(Nat, U32.to_nat(Hp.Fd(2n, m, c)), U32.to_nat(u), i,
        Equal.cong(U32, Nat, z => U32.to_nat(z), Hp.Fd(2n, m, c), u, e2), st.vb.var(i, M1, hvb))
      +hfv = {
        %Equal.sym(U32, Hp.Tg(m, c), 0, etg) :
          {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m, c)) || U32.is_eq(Hp.Fv(m, c), Hp.V.fv.var(Hp.Fd(2n, m, c))), U32.is_eq(Hp.Fv(m, c), Hp.V.fv.kids(m, c))) == True{} : Bool}
        %Equal.sym(U32, Hp.Fd(2n, m, c), u, e2) :
          {U32.is_zero(Hp.Fv(m, c)) || U32.is_eq(Hp.Fv(m, c), Hp.V.fv.var(_)) == True{} : Bool}
        K.bool.or_r(U32.is_zero(Hp.Fv(m, c)), U32.is_eq(Hp.Fv(m, c), fv), img.u32.eq_of(Hp.Fv(m, c), fv, efv))
      : {Hp.V.fv.ok(m, c) == True{} : Bool}}
      +hst = K.bool.or_r(Bool.not(Hp.Fl(m, c, Mc.F.static())),
        Hp.V.all.static(Hp.Ptrs(m, c), m) && (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c)))),
        K.bool.and_i(Hp.V.all.static(Hp.Ptrs(m, c), m),
          Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))),
          st.ptrs.m0(m, c, emk),
          K.bool.or_r(Bool.not(U32.is_zero(Hp.Tg(m, c))), Bool.not(U32.is_zero(Hp.Fv(m, c))),
            K.bool.not_f(U32.is_zero(Hp.Fv(m, c)), hnz_fv))))
      +hin = st.in.book(x, c, h308, hle)
      +hnz = st.nz.of308(c, h308)
      st.NodeRes{hle, hst_fl, efv, hfvlt, {==}, {==},
        +d =>
          +eb0 = {
            %Equal.sym(Bool, U32.is_zero(Hp.Fv(m, c)), False{}, hnz_fv) :
              {Some{Bk.Term.Var{Bool.pick(Nat, _, d, U32.to_nat(Hp.Fd(2n, m, c)))}} == Some{Bk.Term.Var{i}} : Maybe<&2, Bk.Term>}
            %Equal.sym(Nat, U32.to_nat(Hp.Fd(2n, m, c)), i, etn) :
              {Some{Bk.Term.Var{_}} == Some{Bk.Term.Var{i}} : Maybe<&2, Bk.Term>}
            {==}
          : {Hp.V.build(0n, x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
              e => None{}, e => None{}, tg0 => d1 => d2 => k0 => None{}) == Some{Bk.Term.Var{i}} : Maybe<&2, Bk.Term>}}
          +hlf = {
            %Equal.sym(Bool, U32.is_zero(Hp.Fv(m, c)), False{}, hnz_fv) :
              {Bool.pick(Bool, _, Nat.is_eq(i, d), Nat.is_eq(i, U32.to_nat(Hp.Fd(2n, m, c)))) == True{} : Bool}
            %Equal.sym(Nat, U32.to_nat(Hp.Fd(2n, m, c)), i, etn) :
              {Nat.is_eq(i, _) == True{} : Bool}
            st.nat.eq_refl(i)
          : {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, Bk.Term.Var{i}) == True{} : Bool}}
          st.vtm.mk1(x, m, c, d, Bk.Term.Var{i}, hnz,
            st.build.tg1(x, m, c, d, 0, Hp.V.quan(Hp.Qn(m, c)), Bk.Term.Var{i}, etg, {==}, eb0),
            st.vchk.mk(x, m, c, d, Bk.Term.Var{i}, hnb, hdt, hvl, hcv, {==}, hlf, hfv, hst)),
        +f => st.within.m0(f, m, c, x, emk, hin),
        lay_out, h308_out}
    case Bk.Term.Ref{+nm}:
      +er = st.tr.ref.find(ds, refs, e_refs, nm)
      +p = Mc.Img.trie.find(prims, nm)
      st.go.mk0(ds, k, first, m, M, hkm, Bk.Term.Ref{nm}, 1, 1024, Mc.Img.trie.find(refs, nm), p, False{}, False{},
        upto, acc, tail, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, +q => {==},
        +c => +d => e2 => +e3 => _ =>
          K.bool.and_i(U32.is_eq(Hp.Fd(2n, m, c), Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), nm)),
            Hp.V.ref.prim(I.Cx.of(ds, k, first), Hp.Fd(3n, m, c), nm),
            img.u32.eq_of(Hp.Fd(2n, m, c), Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), nm),
              Equal.trans(U32, Hp.Fd(2n, m, c), Mc.Img.trie.find(refs, nm), Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), nm), e2, er)),
            st.ref.prim.ok(ds, k, first, prims, e_prims, Hp.Fd(3n, m, c), nm, e3)),
        +c => +d => _ => hle => etm =>
          %Equal.sym(Bool, U32.is_le(c, k), True{}, hle) : {Hp.V.ref(_, Hp.V.img.at(I.Cx.terms(ds), c)) == Some{Bk.Term.Ref{nm}} : Maybe<&2, Bk.Term>}
          %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.img.at(I.Cx.terms(ds), c), Some{Bk.Term.Ref{nm}}, etm) : {Hp.V.ref(True{}, _) == Some{Bk.Term.Ref{nm}} : Maybe<&2, Bk.Term>}
          {==},
        lay, h308)
    case Bk.Term.Ann{+a, +b}:
      (+ec, r1) = lay
      (_, r2) = r1
      (pl, lay1) = r2
      (_, hle_n) = pl
      +ob = Mc.Img.go(b, ids, refs, prims, upto, acc)
      +oa = Mc.Img.go(a, ids, refs, prims, Mc.Img.Out.at(ob), Mc.Img.Out.cells(ob))
      +ca = Mc.Img.Out.at(oa)
      +cb = Mc.Img.Out.at(ob)
      +hle = st.le.to(U32.sub(ca, 1), k, hle_n)
      +einc = st.u32.dec_inc(ca)
      +laya = st.lay.rew(Mc.Img.Out.cells(oa), I.Cx.pre(a, I.Cx.pre(b, tail)), m, I.Cx.terms(ds), k, U32.inc(U32.sub(ca, 1)), ca, einc, lay1)
      +h308a = st.ge308.rew(U32.inc(U32.sub(ca, 1)), ca, einc, st.inc.ge308(U32.sub(ca, 1), k, M, h308, hle, hkm))
      +hva = st.vb.l2(a, b, U32.to_nat(M1), hvb)
      +hvb2 = st.vb.r2(a, b, U32.to_nat(M1), hvb)
      +hsub_b = st.allin.names(a, Mc.Img.names(b, nacc), Mc.Img.known(Mc.Img.names.defs(ds)), hsub)
      st.nres.bind(ds, k, first, m, a, ca, Mc.Img.Out.fv(oa), Mc.Img.Out.value(oa), Mc.Img.Out.data(oa), cb, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail),
        st.NodeRes<ds, k, first, m, Bk.Term.Ann{a, b}, U32.sub(ca, 1), U32.max(Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob)), False{}, False{}, upto, acc, tail>,
        st.go.ok(a, ds, ids, refs, prims, e_ids, e_refs, e_prims, k, first, m, M, M1, hkm, hkn, cb, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail), Mc.Img.names(b, nacc), hsub, hva, laya, h308a),
        +lay_b => +h308_b => res_a =>
          st.go.mk2(ds, k, first, m, Bk.Term.Ann{a, b}, a, b, 2, 0, Bk.Quan.Q0{}, 1024, U32.max(Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob)), False{}, False{},
            ca, Mc.Img.Out.fv(oa), Mc.Img.Out.value(oa), Mc.Img.Out.data(oa),
            cb, Mc.Img.Out.fv(ob), Mc.Img.Out.value(ob), Mc.Img.Out.data(ob),
            upto, acc, tail, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail),
            {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==},
            _ => {==}, _ => _ => {==}, _ => _ => {==},
            fl_a => fl_b => st.fv.max_lt(Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob), fl_a, fl_b),
            +c => etg => e2 => e3 => ef2 => ef3 => st.fvkids.m3.b0(m, c, 2, ca, cb, Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob), etg, {==}, {==}, {==}, e2, e3, ef2, ef3),
            +c => eqn => st.vquan.eq(m, c, Bk.Quan.Q0{}, eqn),
            +c => _ => {==}, +c => +d => {==},
            +c => +d => e2 => e3 => fa => fb => st.build.mk2(st.Fsz(a, st.Fsz(b, 0n)), I.Cx.of(ds, k, first), m, c, ca, cb, d, d, a, b, u => v => Bk.Term.Ann{u, v}, e2, e3, fa(d), fb(d)),
            ec, hle, h308, res_a, st.go.ok(b, ds, ids, refs, prims, e_ids, e_refs, e_prims, k, first, m, M, M1, hkm, hkn, upto, acc, tail, nacc, hsub_b, hvb2, lay_b, h308_b)))
    case Bk.Term.Let{+q, +v, +f}:
      (+ec, r1) = lay
      (_, r2) = r1
      (pl, lay1) = r2
      (_, hle_n) = pl
      +of = Mc.Img.go(f, ids, refs, prims, upto, acc)
      +ov = Mc.Img.go(v, ids, refs, prims, Mc.Img.Out.at(of), Mc.Img.Out.cells(of))
      +cv = Mc.Img.Out.at(ov)
      +cf = Mc.Img.Out.at(of)
      +hle = st.le.to(U32.sub(cv, 1), k, hle_n)
      +einc = st.u32.dec_inc(cv)
      +layv = st.lay.rew(Mc.Img.Out.cells(ov), I.Cx.pre(v, I.Cx.pre(f, tail)), m, I.Cx.terms(ds), k, U32.inc(U32.sub(cv, 1)), cv, einc, lay1)
      +h308v = st.ge308.rew(U32.inc(U32.sub(cv, 1)), cv, einc, st.inc.ge308(U32.sub(cv, 1), k, M, h308, hle, hkm))
      +hvv = st.vb.l2(v, f, U32.to_nat(M1), hvb)
      +hvf = st.vb.r2(v, f, U32.to_nat(M1), hvb)
      +hsub_f = st.allin.names(v, Mc.Img.names(f, nacc), Mc.Img.known(Mc.Img.names.defs(ds)), hsub)
      st.nres.bind(ds, k, first, m, v, cv, Mc.Img.Out.fv(ov), Mc.Img.Out.value(ov), Mc.Img.Out.data(ov), cf, Mc.Img.Out.cells(of), I.Cx.pre(f, tail),
        st.NodeRes<ds, k, first, m, Bk.Term.Let{q, v, f}, U32.sub(cv, 1), U32.max(Mc.Img.Out.fv(ov), Mc.Img.down(Mc.Img.Out.fv(of), 1)), False{}, False{}, upto, acc, tail>,
        st.go.ok(v, ds, ids, refs, prims, e_ids, e_refs, e_prims, k, first, m, M, M1, hkm, hkn, cf, Mc.Img.Out.cells(of), I.Cx.pre(f, tail), Mc.Img.names(f, nacc), hsub, hvv, layv, h308v),
        +lay_f => +h308_f => res_v =>
          st.go.mk2(ds, k, first, m, Bk.Term.Let{q, v, f}, v, f, 3, Mc.Img.quan(q), q, 1024, U32.max(Mc.Img.Out.fv(ov), Mc.Img.down(Mc.Img.Out.fv(of), 1)), False{}, False{},
            cv, Mc.Img.Out.fv(ov), Mc.Img.Out.value(ov), Mc.Img.Out.data(ov),
            cf, Mc.Img.Out.fv(of), Mc.Img.Out.value(of), Mc.Img.Out.data(of),
            upto, acc, tail, Mc.Img.Out.cells(of), I.Cx.pre(f, tail),
            {==}, {==}, {==}, {==}, st.quan_lt(q), {==}, {==}, {==}, {==}, {==},
            _ => {==}, _ => _ => {==}, _ => _ => {==},
            fl_v => fl_f => st.fv.max_lt(Mc.Img.Out.fv(ov), Mc.Img.down(Mc.Img.Out.fv(of), 1), fl_v, st.fv.down1_lt(Mc.Img.Out.fv(of), fl_f)),
            +c => etg => e2 => e3 => ef2 => ef3 => st.fvkids.m3.b3(m, c, 3, cv, cf, Mc.Img.Out.fv(ov), Mc.Img.Out.fv(of), 1, etg, {==}, {==}, {==}, e2, e3, ef2, ef3),
            +c => eqn => st.vquan.eq(m, c, q, eqn),
            +c => eqn => img.u32.eq_of(Hp.Qn(m, c), Mc.Img.quan(q), eqn),
            +c => +d => {==},
            +c => +d => e2 => e3 => fa => fb => st.build.mk2(st.Fsz(v, st.Fsz(f, 0n)), I.Cx.of(ds, k, first), m, c, cv, cf, d, 1n+d, v, f, u => w => Bk.Term.Let{q, u, w}, e2, e3, fa(d), fb(1n+d)),
            ec, hle, h308, res_v, st.go.ok(f, ds, ids, refs, prims, e_ids, e_refs, e_prims, k, first, m, M, M1, hkm, hkn, upto, acc, tail, nacc, hsub_f, hvf, lay_f, h308_f)))
    case Bk.Term.Typ{+a}:
      (+ec, r1) = lay
      (_, r2) = r1
      (pl, lay1) = r2
      (_, hle_n) = pl
      +oa = Mc.Img.go(a, ids, refs, prims, upto, acc)
      +ca = Mc.Img.Out.at(oa)
      +hle = st.le.to(U32.sub(ca, 1), k, hle_n)
      +einc = st.u32.dec_inc(ca)
      +laya = st.lay.rew(Mc.Img.Out.cells(oa), I.Cx.pre(a, tail), m, I.Cx.terms(ds), k, U32.inc(U32.sub(ca, 1)), ca, einc, lay1)
      +h308a = st.ge308.rew(U32.inc(U32.sub(ca, 1)), ca, einc, st.inc.ge308(U32.sub(ca, 1), k, M, h308, hle, hkm))
      st.go.mk1(ds, k, first, m, Bk.Term.Typ{a}, a, 4, 0, Bk.Quan.Q0{}, Mc.Img.Out.fv(oa),
        ca, Mc.Img.Out.fv(oa), Mc.Img.Out.value(oa), Mc.Img.Out.data(oa), upto, acc, tail,
        {==}, {==}, {==}, {==}, {==}, {==}, fl_a => fl_a,
        +c => etg => e2 => ef2 => st.fvkids.m1.b0(m, c, 4, ca, Mc.Img.Out.fv(oa), etg, {==}, {==}, e2, ef2),
        +c => eqn => st.vquan.eq(m, c, Bk.Quan.Q0{}, eqn),
        +c => _ => {==}, {==}, {==}, +c => +d => {==},
        +c => +d => e2 => fa => st.build.mk1(st.Fsz(a, 0n), I.Cx.of(ds, k, first), m, c, ca, d, a, u => Bk.Term.Typ{u}, e2, fa(d)),
        ec, hle, h308, st.go.ok(a, ds, ids, refs, prims, e_ids, e_refs, e_prims, k, first, m, M, M1, hkm, hkn, upto, acc, tail, nacc, hsub, hvb, laya, h308a))
    case Bk.Term.Min{+a, +b}:
      (+ec, r1) = lay
      (_, r2) = r1
      (pl, lay1) = r2
      (_, hle_n) = pl
      +ob = Mc.Img.go(b, ids, refs, prims, upto, acc)
      +oa = Mc.Img.go(a, ids, refs, prims, Mc.Img.Out.at(ob), Mc.Img.Out.cells(ob))
      +ca = Mc.Img.Out.at(oa)
      +cb = Mc.Img.Out.at(ob)
      +hle = st.le.to(U32.sub(ca, 1), k, hle_n)
      +einc = st.u32.dec_inc(ca)
      +laya = st.lay.rew(Mc.Img.Out.cells(oa), I.Cx.pre(a, I.Cx.pre(b, tail)), m, I.Cx.terms(ds), k, U32.inc(U32.sub(ca, 1)), ca, einc, lay1)
      +h308a = st.ge308.rew(U32.inc(U32.sub(ca, 1)), ca, einc, st.inc.ge308(U32.sub(ca, 1), k, M, h308, hle, hkm))
      +hva = st.vb.l2(a, b, U32.to_nat(M1), hvb)
      +hvb2 = st.vb.r2(a, b, U32.to_nat(M1), hvb)
      +hsub_b = st.allin.names(a, Mc.Img.names(b, nacc), Mc.Img.known(Mc.Img.names.defs(ds)), hsub)
      st.nres.bind(ds, k, first, m, a, ca, Mc.Img.Out.fv(oa), Mc.Img.Out.value(oa), Mc.Img.Out.data(oa), cb, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail),
        st.NodeRes<ds, k, first, m, Bk.Term.Min{a, b}, U32.sub(ca, 1), U32.max(Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob)), False{}, False{}, upto, acc, tail>,
        st.go.ok(a, ds, ids, refs, prims, e_ids, e_refs, e_prims, k, first, m, M, M1, hkm, hkn, cb, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail), Mc.Img.names(b, nacc), hsub, hva, laya, h308a),
        +lay_b => +h308_b => res_a =>
          st.go.mk2(ds, k, first, m, Bk.Term.Min{a, b}, a, b, 5, 0, Bk.Quan.Q0{}, 1024, U32.max(Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob)), False{}, False{},
            ca, Mc.Img.Out.fv(oa), Mc.Img.Out.value(oa), Mc.Img.Out.data(oa),
            cb, Mc.Img.Out.fv(ob), Mc.Img.Out.value(ob), Mc.Img.Out.data(ob),
            upto, acc, tail, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail),
            {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==},
            _ => {==}, _ => _ => {==}, _ => _ => {==},
            fl_a => fl_b => st.fv.max_lt(Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob), fl_a, fl_b),
            +c => etg => e2 => e3 => ef2 => ef3 => st.fvkids.m3.b0(m, c, 5, ca, cb, Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob), etg, {==}, {==}, {==}, e2, e3, ef2, ef3),
            +c => eqn => st.vquan.eq(m, c, Bk.Quan.Q0{}, eqn),
            +c => _ => {==}, +c => +d => {==},
            +c => +d => e2 => e3 => fa => fb => st.build.mk2(st.Fsz(a, st.Fsz(b, 0n)), I.Cx.of(ds, k, first), m, c, ca, cb, d, d, a, b, u => v => Bk.Term.Min{u, v}, e2, e3, fa(d), fb(d)),
            ec, hle, h308, res_a, st.go.ok(b, ds, ids, refs, prims, e_ids, e_refs, e_prims, k, first, m, M, M1, hkm, hkn, upto, acc, tail, nacc, hsub_b, hvb2, lay_b, h308_b)))
    case Bk.Term.All{+q, +a, +b}:
      (+ec, r1) = lay
      (_, r2) = r1
      (pl, lay1) = r2
      (_, hle_n) = pl
      +ob = Mc.Img.go(b, ids, refs, prims, upto, acc)
      +oa = Mc.Img.go(a, ids, refs, prims, Mc.Img.Out.at(ob), Mc.Img.Out.cells(ob))
      +ca = Mc.Img.Out.at(oa)
      +cb = Mc.Img.Out.at(ob)
      +hle = st.le.to(U32.sub(ca, 1), k, hle_n)
      +einc = st.u32.dec_inc(ca)
      +laya = st.lay.rew(Mc.Img.Out.cells(oa), I.Cx.pre(a, I.Cx.pre(b, tail)), m, I.Cx.terms(ds), k, U32.inc(U32.sub(ca, 1)), ca, einc, lay1)
      +h308a = st.ge308.rew(U32.inc(U32.sub(ca, 1)), ca, einc, st.inc.ge308(U32.sub(ca, 1), k, M, h308, hle, hkm))
      +hva = st.vb.l2(a, b, U32.to_nat(M1), hvb)
      +hvb2 = st.vb.r2(a, b, U32.to_nat(M1), hvb)
      +hsub_b = st.allin.names(a, Mc.Img.names(b, nacc), Mc.Img.known(Mc.Img.names.defs(ds)), hsub)
      st.nres.bind(ds, k, first, m, a, ca, Mc.Img.Out.fv(oa), Mc.Img.Out.value(oa), Mc.Img.Out.data(oa), cb, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail),
        st.NodeRes<ds, k, first, m, Bk.Term.All{q, a, b}, U32.sub(ca, 1), U32.max(Mc.Img.Out.fv(oa), Mc.Img.down(Mc.Img.Out.fv(ob), 1)), True{}, False{}, upto, acc, tail>,
        st.go.ok(a, ds, ids, refs, prims, e_ids, e_refs, e_prims, k, first, m, M, M1, hkm, hkn, cb, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail), Mc.Img.names(b, nacc), hsub, hva, laya, h308a),
        +lay_b => +h308_b => res_a =>
          st.go.mk2(ds, k, first, m, Bk.Term.All{q, a, b}, a, b, 6, Mc.Img.quan(q), q, 1024, U32.max(Mc.Img.Out.fv(oa), Mc.Img.down(Mc.Img.Out.fv(ob), 1)), True{}, False{},
            ca, Mc.Img.Out.fv(oa), Mc.Img.Out.value(oa), Mc.Img.Out.data(oa),
            cb, Mc.Img.Out.fv(ob), Mc.Img.Out.value(ob), Mc.Img.Out.data(ob),
            upto, acc, tail, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail),
            {==}, {==}, {==}, {==}, st.quan_lt(q), {==}, {==}, {==}, {==}, {==},
            _ => {==}, _ => _ => {==}, _ => _ => {==},
            fl_a => fl_b => st.fv.max_lt(Mc.Img.Out.fv(oa), Mc.Img.down(Mc.Img.Out.fv(ob), 1), fl_a, st.fv.down1_lt(Mc.Img.Out.fv(ob), fl_b)),
            +c => etg => e2 => e3 => ef2 => ef3 => st.fvkids.m3.b3(m, c, 6, ca, cb, Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob), 1, etg, {==}, {==}, {==}, e2, e3, ef2, ef3),
            +c => eqn => st.vquan.eq(m, c, q, eqn),
            +c => eqn => img.u32.eq_of(Hp.Qn(m, c), Mc.Img.quan(q), eqn),
            +c => +d => {==},
            +c => +d => e2 => e3 => fa => fb => st.build.mk2(st.Fsz(a, st.Fsz(b, 0n)), I.Cx.of(ds, k, first), m, c, ca, cb, d, 1n+d, a, b, u => w => Bk.Term.All{q, u, w}, e2, e3, fa(d), fb(1n+d)),
            ec, hle, h308, res_a, st.go.ok(b, ds, ids, refs, prims, e_ids, e_refs, e_prims, k, first, m, M, M1, hkm, hkn, upto, acc, tail, nacc, hsub_b, hvb2, lay_b, h308_b)))
    case Bk.Term.Lam{+q, +f}:
      (+ec, r1) = lay
      (_, r2) = r1
      (pl, lay1) = r2
      (_, hle_n) = pl
      +of = Mc.Img.go(f, ids, refs, prims, upto, acc)
      +cf = Mc.Img.Out.at(of)
      +hle = st.le.to(U32.sub(cf, 1), k, hle_n)
      +einc = st.u32.dec_inc(cf)
      +layf = st.lay.rew(Mc.Img.Out.cells(of), I.Cx.pre(f, tail), m, I.Cx.terms(ds), k, U32.inc(U32.sub(cf, 1)), cf, einc, lay1)
      +h308f = st.ge308.rew(U32.inc(U32.sub(cf, 1)), cf, einc, st.inc.ge308(U32.sub(cf, 1), k, M, h308, hle, hkm))
      st.go.mk1(ds, k, first, m, Bk.Term.Lam{q, f}, f, 7, Mc.Img.quan(q), q, Mc.Img.down(Mc.Img.Out.fv(of), 1),
        cf, Mc.Img.Out.fv(of), Mc.Img.Out.value(of), Mc.Img.Out.data(of), upto, acc, tail,
        {==}, {==}, {==}, {==}, st.quan_lt(q), {==}, fl_f => st.fv.down1_lt(Mc.Img.Out.fv(of), fl_f),
        +c => etg => e2 => ef2 => st.fvkids.m1(m, c, 7, cf, Mc.Img.Out.fv(of), 1, etg, {==}, {==}, e2, ef2),
        +c => eqn => st.vquan.eq(m, c, q, eqn),
        +c => eqn => img.u32.eq_of(Hp.Qn(m, c), Mc.Img.quan(q), eqn),
        {==}, {==}, +c => +d => {==},
        +c => +d => e2 => fa => st.build.mk1(st.Fsz(f, 0n), I.Cx.of(ds, k, first), m, c, cf, 1n+d, f, u => Bk.Term.Lam{q, u}, e2, fa(1n+d)),
        ec, hle, h308, st.go.ok(f, ds, ids, refs, prims, e_ids, e_refs, e_prims, k, first, m, M, M1, hkm, hkn, upto, acc, tail, nacc, hsub, hvb, layf, h308f))
    case Bk.Term.App{+q, +f, +a}:
      (+ec, r1) = lay
      (_, r2) = r1
      (pl, lay1) = r2
      (_, hle_n) = pl
      +oa = Mc.Img.go(a, ids, refs, prims, upto, acc)
      +of = Mc.Img.go(f, ids, refs, prims, Mc.Img.Out.at(oa), Mc.Img.Out.cells(oa))
      +cf = Mc.Img.Out.at(of)
      +ca = Mc.Img.Out.at(oa)
      +hle = st.le.to(U32.sub(cf, 1), k, hle_n)
      +einc = st.u32.dec_inc(cf)
      +layf = st.lay.rew(Mc.Img.Out.cells(of), I.Cx.pre(f, I.Cx.pre(a, tail)), m, I.Cx.terms(ds), k, U32.inc(U32.sub(cf, 1)), cf, einc, lay1)
      +h308f = st.ge308.rew(U32.inc(U32.sub(cf, 1)), cf, einc, st.inc.ge308(U32.sub(cf, 1), k, M, h308, hle, hkm))
      +hvf = st.vb.l2(f, a, U32.to_nat(M1), hvb)
      +hva = st.vb.r2(f, a, U32.to_nat(M1), hvb)
      +hsub_a = st.allin.names(f, Mc.Img.names(a, nacc), Mc.Img.known(Mc.Img.names.defs(ds)), hsub)
      st.nres.bind(ds, k, first, m, f, cf, Mc.Img.Out.fv(of), Mc.Img.Out.value(of), Mc.Img.Out.data(of), ca, Mc.Img.Out.cells(oa), I.Cx.pre(a, tail),
        st.NodeRes<ds, k, first, m, Bk.Term.App{q, f, a}, U32.sub(cf, 1), U32.max(Mc.Img.Out.fv(of), Mc.Img.Out.fv(oa)), False{}, False{}, upto, acc, tail>,
        st.go.ok(f, ds, ids, refs, prims, e_ids, e_refs, e_prims, k, first, m, M, M1, hkm, hkn, ca, Mc.Img.Out.cells(oa), I.Cx.pre(a, tail), Mc.Img.names(a, nacc), hsub, hvf, layf, h308f),
        +lay_a => +h308_a => res_f =>
          st.go.mk2(ds, k, first, m, Bk.Term.App{q, f, a}, f, a, 8, Mc.Img.quan(q), q, 1024, U32.max(Mc.Img.Out.fv(of), Mc.Img.Out.fv(oa)), False{}, False{},
            cf, Mc.Img.Out.fv(of), Mc.Img.Out.value(of), Mc.Img.Out.data(of),
            ca, Mc.Img.Out.fv(oa), Mc.Img.Out.value(oa), Mc.Img.Out.data(oa),
            upto, acc, tail, Mc.Img.Out.cells(oa), I.Cx.pre(a, tail),
            {==}, {==}, {==}, {==}, st.quan_lt(q), {==}, {==}, {==}, {==}, {==},
            _ => {==}, _ => _ => {==}, _ => _ => {==},
            fl_f => fl_a => st.fv.max_lt(Mc.Img.Out.fv(of), Mc.Img.Out.fv(oa), fl_f, fl_a),
            +c => etg => e2 => e3 => ef2 => ef3 => st.fvkids.m3.b0(m, c, 8, cf, ca, Mc.Img.Out.fv(of), Mc.Img.Out.fv(oa), etg, {==}, {==}, {==}, e2, e3, ef2, ef3),
            +c => eqn => st.vquan.eq(m, c, q, eqn),
            +c => eqn => img.u32.eq_of(Hp.Qn(m, c), Mc.Img.quan(q), eqn),
            +c => +d => {==},
            +c => +d => e2 => e3 => fa => fb => st.build.mk2(st.Fsz(f, st.Fsz(a, 0n)), I.Cx.of(ds, k, first), m, c, cf, ca, d, d, f, a, u => w => Bk.Term.App{q, u, w}, e2, e3, fa(d), fb(d)),
            ec, hle, h308, res_f, st.go.ok(a, ds, ids, refs, prims, e_ids, e_refs, e_prims, k, first, m, M, M1, hkm, hkn, upto, acc, tail, nacc, hsub_a, hva, lay_a, h308_a)))
    case Bk.Term.Sig{+q, +a, +b}:
      (+ec, r1) = lay
      (_, r2) = r1
      (pl, lay1) = r2
      (_, hle_n) = pl
      +ob = Mc.Img.go(b, ids, refs, prims, upto, acc)
      +oa = Mc.Img.go(a, ids, refs, prims, Mc.Img.Out.at(ob), Mc.Img.Out.cells(ob))
      +ca = Mc.Img.Out.at(oa)
      +cb = Mc.Img.Out.at(ob)
      +hle = st.le.to(U32.sub(ca, 1), k, hle_n)
      +einc = st.u32.dec_inc(ca)
      +laya = st.lay.rew(Mc.Img.Out.cells(oa), I.Cx.pre(a, I.Cx.pre(b, tail)), m, I.Cx.terms(ds), k, U32.inc(U32.sub(ca, 1)), ca, einc, lay1)
      +h308a = st.ge308.rew(U32.inc(U32.sub(ca, 1)), ca, einc, st.inc.ge308(U32.sub(ca, 1), k, M, h308, hle, hkm))
      +hva = st.vb.l2(a, b, U32.to_nat(M1), hvb)
      +hvb2 = st.vb.r2(a, b, U32.to_nat(M1), hvb)
      +hsub_b = st.allin.names(a, Mc.Img.names(b, nacc), Mc.Img.known(Mc.Img.names.defs(ds)), hsub)
      st.nres.bind(ds, k, first, m, a, ca, Mc.Img.Out.fv(oa), Mc.Img.Out.value(oa), Mc.Img.Out.data(oa), cb, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail),
        st.NodeRes<ds, k, first, m, Bk.Term.Sig{q, a, b}, U32.sub(ca, 1), U32.max(Mc.Img.Out.fv(oa), Mc.Img.down(Mc.Img.Out.fv(ob), 1)), True{}, False{}, upto, acc, tail>,
        st.go.ok(a, ds, ids, refs, prims, e_ids, e_refs, e_prims, k, first, m, M, M1, hkm, hkn, cb, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail), Mc.Img.names(b, nacc), hsub, hva, laya, h308a),
        +lay_b => +h308_b => res_a =>
          st.go.mk2(ds, k, first, m, Bk.Term.Sig{q, a, b}, a, b, 9, Mc.Img.quan(q), q, 1024, U32.max(Mc.Img.Out.fv(oa), Mc.Img.down(Mc.Img.Out.fv(ob), 1)), True{}, False{},
            ca, Mc.Img.Out.fv(oa), Mc.Img.Out.value(oa), Mc.Img.Out.data(oa),
            cb, Mc.Img.Out.fv(ob), Mc.Img.Out.value(ob), Mc.Img.Out.data(ob),
            upto, acc, tail, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail),
            {==}, {==}, {==}, {==}, st.quan_lt(q), {==}, {==}, {==}, {==}, {==},
            _ => {==}, _ => _ => {==}, _ => _ => {==},
            fl_a => fl_b => st.fv.max_lt(Mc.Img.Out.fv(oa), Mc.Img.down(Mc.Img.Out.fv(ob), 1), fl_a, st.fv.down1_lt(Mc.Img.Out.fv(ob), fl_b)),
            +c => etg => e2 => e3 => ef2 => ef3 => st.fvkids.m3.b3(m, c, 9, ca, cb, Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob), 1, etg, {==}, {==}, {==}, e2, e3, ef2, ef3),
            +c => eqn => st.vquan.eq(m, c, q, eqn),
            +c => eqn => img.u32.eq_of(Hp.Qn(m, c), Mc.Img.quan(q), eqn),
            +c => +d => {==},
            +c => +d => e2 => e3 => fa => fb => st.build.mk2(st.Fsz(a, st.Fsz(b, 0n)), I.Cx.of(ds, k, first), m, c, ca, cb, d, 1n+d, a, b, u => w => Bk.Term.Sig{q, u, w}, e2, e3, fa(d), fb(1n+d)),
            ec, hle, h308, res_a, st.go.ok(b, ds, ids, refs, prims, e_ids, e_refs, e_prims, k, first, m, M, M1, hkm, hkn, upto, acc, tail, nacc, hsub_b, hvb2, lay_b, h308_b)))
    case Bk.Term.Tup{+q, +a, +b}:
      st.go.tup(Mc.Img.fold(Bk.Term.Tup{q, a, b}), ds, k, first, m, M, hkm, q, a, b, upto, acc, tail,
        ac =>
          +ob = Mc.Img.go(b, ids, refs, prims, upto, ac)
          +oa = Mc.Img.go(a, ids, refs, prims, Mc.Img.Out.at(ob), Mc.Img.Out.cells(ob))
          +dead = Bool.not(El.Quan.live(q))
          +v = (dead || Mc.Img.Out.value(oa)) && Mc.Img.Out.value(ob)
          +d = (dead || Mc.Img.Out.data(oa)) && Mc.Img.Out.data(ob)
          Mc.Img.node(U32.sub(Mc.Img.Out.at(oa), 1), Mc.T.tup(), Mc.Img.quan(q), Mc.Img.flags(v, d), U32.max(Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob)),
            Mc.Img.Out.at(oa), Mc.Img.Out.at(ob), v, d, Mc.Img.Out.cells(oa)),
        ac => Con{Bk.Term.Tup{q, a, b}, I.Cx.pre(a, I.Cx.pre(b, ac))},
        +ef => lay0 => +h308_0 =>
          +ob = Mc.Img.go(b, ids, refs, prims, upto, acc)
          +oa = Mc.Img.go(a, ids, refs, prims, Mc.Img.Out.at(ob), Mc.Img.Out.cells(ob))
          +ca = Mc.Img.Out.at(oa)
          +cb = Mc.Img.Out.at(ob)
          +v = (Bool.not(El.Quan.live(q)) || Mc.Img.Out.value(oa)) && Mc.Img.Out.value(ob)
          +d = (Bool.not(El.Quan.live(q)) || Mc.Img.Out.data(oa)) && Mc.Img.Out.data(ob)
          st.lay.uncons(Cr.Cir.Cell{Mc.Img.header(10, Mc.Img.quan(q), Mc.Img.flags(v, d), U32.max(Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob))), 0, ca, cb},
            Mc.Img.Out.cells(oa), Bk.Term.Tup{q, a, b}, I.Cx.pre(a, I.Cx.pre(b, tail)), m, I.Cx.terms(ds), k, U32.sub(ca, 1),
            st.NodeRes<ds, k, first, m, Bk.Term.Tup{q, a, b}, U32.sub(ca, 1), U32.max(Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob)), v, d, upto, acc, tail>,
            lay0,
            +ec => hle_n => lay1 =>
              +hle = st.le.to(U32.sub(ca, 1), k, hle_n)
              +einc = st.u32.dec_inc(ca)
              +laya = st.lay.rew(Mc.Img.Out.cells(oa), I.Cx.pre(a, I.Cx.pre(b, tail)), m, I.Cx.terms(ds), k, U32.inc(U32.sub(ca, 1)), ca, einc, lay1)
              +h308a = st.ge308.rew(U32.inc(U32.sub(ca, 1)), ca, einc, st.inc.ge308(U32.sub(ca, 1), k, M, h308_0, hle, hkm))
              +hva = st.vb.l2(a, b, U32.to_nat(M1), hvb)
              +hvb2 = st.vb.r2(a, b, U32.to_nat(M1), hvb)
              +hsub_ab = {(%ef :
                st.AllIn(Mc.Img.names.tup(_, nacc, ac => Mc.Img.names(a, Mc.Img.names(b, ac))), Mc.Img.known(Mc.Img.names.defs(ds))); hsub) :
                st.AllIn(Mc.Img.names(a, Mc.Img.names(b, nacc)), Mc.Img.known(Mc.Img.names.defs(ds)))}
              +hsub_b = st.allin.names(a, Mc.Img.names(b, nacc), Mc.Img.known(Mc.Img.names.defs(ds)), hsub_ab)
              +hsz = Equal.cong(Maybe<&2, Cr.Cir.Cell>, Nat, r => st.Fsz.tup(r, 0n, 1n+st.Fsz(a, st.Fsz(b, 0n))),
                Mc.Img.fold(Bk.Term.Tup{q, a, b}), None{}, ef)
              st.nres.bind(ds, k, first, m, a, ca, Mc.Img.Out.fv(oa), Mc.Img.Out.value(oa), Mc.Img.Out.data(oa), cb, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail),
                st.NodeRes<ds, k, first, m, Bk.Term.Tup{q, a, b}, U32.sub(ca, 1), U32.max(Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob)), v, d, upto, acc, tail>,
                st.go.ok(a, ds, ids, refs, prims, e_ids, e_refs, e_prims, k, first, m, M, M1, hkm, hkn, cb, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail), Mc.Img.names(b, nacc), hsub_ab, hva, laya, h308a),
                +lay_b => +h308_b => res_a =>
                  st.go.mk2(ds, k, first, m, Bk.Term.Tup{q, a, b}, a, b, 10, Mc.Img.quan(q), q, Mc.Img.flags(v, d), U32.max(Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob)), v, d,
                    ca, Mc.Img.Out.fv(oa), Mc.Img.Out.value(oa), Mc.Img.Out.data(oa),
                    cb, Mc.Img.Out.fv(ob), Mc.Img.Out.value(ob), Mc.Img.Out.data(ob),
                    upto, acc, tail, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail),
                    hsz, {==}, {==}, {==}, st.quan_lt(q), {==}, st.flags_mask(v, d), st.flags_static(v, d), st.flags_build(v, d),
                    st.flags_data(v, d),
                    hval_t => Equal.trans(Bool,
                      Bool.or(Bool.not(Hs.Hd.has(Mc.Img.flags(v, d), 256)), El.Eval.vals(ds, Bk.Term.Tup{q, a, b}, False{})),
                      Bool.or(Bool.not(v), El.Eval.vals(ds, Bk.Term.Tup{q, a, b}, False{})), True{},
                      Equal.cong(Bool, Bool, bb => Bool.or(Bool.not(bb), El.Eval.vals(ds, Bk.Term.Tup{q, a, b}, False{})),
                        Hs.Hd.has(Mc.Img.flags(v, d), 256), v, st.flags_val(v, d)), hval_t),
                    vl_a => vl_b => st.tup.val.go(Bool.not(El.Quan.live(q)), Mc.Img.Out.value(oa), Mc.Img.Out.value(ob),
                      El.Eval.vals(ds, a, False{}), El.Eval.vals(ds, b, False{}), vl_a, vl_b),
                    dt_a => dt_b => st.tup.data(q, Mc.Img.Out.data(oa), Mc.Img.Out.data(ob), El.Term.is_data(a), El.Term.is_data(b), dt_a, dt_b),
                    fl_a => fl_b => st.fv.max_lt(Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob), fl_a, fl_b),
                    +c => etg => e2 => e3 => ef2 => ef3 => st.fvkids.m3.b0(m, c, 10, ca, cb, Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob), etg, {==}, {==}, {==}, e2, e3, ef2, ef3),
                    +c => eqn => st.vquan.eq(m, c, q, eqn),
                    +c => eqn => img.u32.eq_of(Hp.Qn(m, c), Mc.Img.quan(q), eqn),
                    +c => +dp => {==},
                    +c => +dp => e2 => e3 => fa => fb => st.build.mk2(st.Fsz(a, st.Fsz(b, 0n)), I.Cx.of(ds, k, first), m, c, ca, cb, dp, dp, a, b, u => w => Bk.Term.Tup{q, u, w}, e2, e3, fa(dp), fb(dp)),
                    ec, hle, h308_0, res_a, st.go.ok(b, ds, ids, refs, prims, e_ids, e_refs, e_prims, k, first, m, M, M1, hkm, hkn, upto, acc, tail, nacc, hsub_b, hvb2, lay_b, h308_b)))),
        {==}, lay, h308)
    case Bk.Term.Prj{+h}:
      (+ec, r1) = lay
      (_, r2) = r1
      (pl, lay1) = r2
      (_, hle_n) = pl
      +oh = Mc.Img.go(h, ids, refs, prims, upto, acc)
      +ch = Mc.Img.Out.at(oh)
      +hle = st.le.to(U32.sub(ch, 1), k, hle_n)
      +einc = st.u32.dec_inc(ch)
      +layh = st.lay.rew(Mc.Img.Out.cells(oh), I.Cx.pre(h, tail), m, I.Cx.terms(ds), k, U32.inc(U32.sub(ch, 1)), ch, einc, lay1)
      +h308h = st.ge308.rew(U32.inc(U32.sub(ch, 1)), ch, einc, st.inc.ge308(U32.sub(ch, 1), k, M, h308, hle, hkm))
      st.go.mk1(ds, k, first, m, Bk.Term.Prj{h}, h, 11, 0, Bk.Quan.Q0{}, Mc.Img.Out.fv(oh),
        ch, Mc.Img.Out.fv(oh), Mc.Img.Out.value(oh), Mc.Img.Out.data(oh), upto, acc, tail,
        {==}, {==}, {==}, {==}, {==}, {==}, fl_h => fl_h,
        +c => etg => e2 => ef2 => st.fvkids.m1.b0(m, c, 11, ch, Mc.Img.Out.fv(oh), etg, {==}, {==}, e2, ef2),
        +c => eqn => st.vquan.eq(m, c, Bk.Quan.Q0{}, eqn),
        +c => _ => {==}, {==}, {==}, +c => +d => {==},
        +c => +d => e2 => fa => st.build.mk1(st.Fsz(h, 0n), I.Cx.of(ds, k, first), m, c, ch, d, h, u => Bk.Term.Prj{u}, e2, fa(d)),
        ec, hle, h308, st.go.ok(h, ds, ids, refs, prims, e_ids, e_refs, e_prims, k, first, m, M, M1, hkm, hkn, upto, acc, tail, nacc, hsub, hvb, layh, h308h))
    case Bk.Term.Enu{+ks}:
      st.go.mk0(ds, k, first, m, M, hkm, Bk.Term.Enu{ks}, 12, 1024, 0, 0, True{}, False{},
        upto, acc, tail, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, +q => {==},
        +c => +d => _ => _ => _ => {==},
        +c => +d => _ => hle => etm =>
          %Equal.sym(Bool, U32.is_le(c, k), True{}, hle) : {Hp.V.enu(_, Hp.V.img.at(I.Cx.terms(ds), c)) == Some{Bk.Term.Enu{ks}} : Maybe<&2, Bk.Term>}
          %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.img.at(I.Cx.terms(ds), c), Some{Bk.Term.Enu{ks}}, etm) : {Hp.V.enu(True{}, _) == Some{Bk.Term.Enu{ks}} : Maybe<&2, Bk.Term>}
          {==},
        lay, h308)
    case Bk.Term.Lab{+nm}:
      +ks = Mc.Img.known(Mc.Img.names.defs(ds))
      +h1st = st.allin.hd(nm, nacc, ks, hsub)
      +ev = st.tr.id.ev(ds, ids, e_ids, nm, M, hkn, h1st)
      +ei = st.tr.id.ei(ds, ids, e_ids, nm, M, hkn, h1st)
      st.go.mk0(ds, k, first, m, M, hkm, Bk.Term.Lab{nm}, 13, 1536, Mc.Img.trie.find(ids, nm), 0, True{}, True{},
        upto, acc, tail, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, +q => {==},
        +c => +d => e2 => _ => _ => img.u32.eq_of(Hp.Fd(2n, m, c), Mc.Img.id(ks, nm, 0),
          Equal.trans(U32, Hp.Fd(2n, m, c), Mc.Img.trie.find(ids, nm), Mc.Img.id(ks, nm, 0), e2, ei)),
        +c => +d => e2 => _ => _ =>
          +en = Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Hp.V.name(ks, Hp.Fd(2n, m, c)),
            Hp.V.name(ks, Mc.Img.trie.find(ids, nm)), Some{nm},
            Equal.cong(U32, Maybe<&2, List<&2, Word(8n)>>, z => Hp.V.name(ks, z), Hp.Fd(2n, m, c), Mc.Img.trie.find(ids, nm), e2), ev)
          Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Maybe<&2, Bk.Term>, r => Hp.V.lab(r),
            Hp.V.name(ks, Hp.Fd(2n, m, c)), Some{nm}, en),
        lay, h308)
    case Bk.Term.Mat{+nm, +h, +mm}:
      (+ec, r1) = lay
      (_, r2) = r1
      (pl, lay1) = r2
      (_, hle_n) = pl
      (+ecp0, rp1) = lay1
      (_, rp2) = rp1
      (plp, lay2) = rp2
      (_, hlep_n0) = plp
      +om = Mc.Img.go(mm, ids, refs, prims, upto, acc)
      +oh = Mc.Img.go(h, ids, refs, prims, Mc.Img.Out.at(om), Mc.Img.Out.cells(om))
      +ch = Mc.Img.Out.at(oh)
      +cm = Mc.Img.Out.at(om)
      +fv = U32.max(Mc.Img.Out.fv(oh), Mc.Img.Out.fv(om))
      +pat = U32.sub(ch, 1)
      +pcells = Mc.Img.cell(Mc.Img.header(Mc.T.pair(), 0, 1024, fv), ch, cm, Mc.Img.Out.cells(oh))
      +ks = Mc.Img.known(Mc.Img.names.defs(ds))
      +h1st = st.allin.hd(nm, Mc.Img.names(h, Mc.Img.names(mm, nacc)), ks, hsub)
      +ev = st.tr.id.ev(ds, ids, e_ids, nm, M, hkn, h1st)
      +ei = st.tr.id.ei(ds, ids, e_ids, nm, M, hkn, h1st)
      +hsub_h = st.allin.tl(nm, Mc.Img.names(h, Mc.Img.names(mm, nacc)), ks, hsub)
      +hsub_m = st.allin.names(h, Mc.Img.names(mm, nacc), ks, hsub_h)
      +c = U32.sub(pat, 1)
      +hle = st.le.to(c, k, hle_n)
      +einc = st.u32.dec_inc(pat)
      +h308p = st.ge308.rew(U32.inc(c), pat, einc, st.inc.ge308(c, k, M, h308, hle, hkm))
      +ecp = {(%einc : {Cr.Cir.Cells.get(m, _) == Cr.Cir.Cell{Mc.Img.header(Mc.T.pair(), 0, 1024, fv), 0, ch, cm} : Cr.Cir.Cell}; ecp0) :
        {Cr.Cir.Cells.get(m, pat) == Cr.Cir.Cell{Mc.Img.header(Mc.T.pair(), 0, 1024, fv), 0, ch, cm} : Cr.Cir.Cell}}
      +hlep_n = {(%einc : N.Le(U32.to_nat(_), U32.to_nat(k)); hlep_n0) : N.Le(U32.to_nat(pat), U32.to_nat(k))}
      +hlep = st.le.to(pat, k, hlep_n)
      +eincp = st.u32.dec_inc(ch)
      +einc2 = Equal.trans(U32, U32.inc(U32.inc(c)), U32.inc(pat), ch, Equal.cong(U32, U32, z => U32.inc(z), U32.inc(c), pat, einc), eincp)
      +layh = st.lay.rew(Mc.Img.Out.cells(oh), I.Cx.pre(h, I.Cx.pre(mm, tail)), m, I.Cx.terms(ds), k, U32.inc(U32.inc(c)), ch, einc2, lay2)
      +h308h = st.ge308.rew(U32.inc(pat), ch, eincp, st.inc.ge308(pat, k, M, h308p, hlep, hkm))
      +hvh = st.vb.l2(h, mm, U32.to_nat(M1), hvb)
      +hvm = st.vb.r2(h, mm, U32.to_nat(M1), hvb)
      st.nres.bind(ds, k, first, m, h, ch, Mc.Img.Out.fv(oh), Mc.Img.Out.value(oh), Mc.Img.Out.data(oh), cm, Mc.Img.Out.cells(om), I.Cx.pre(mm, tail),
        st.NodeRes<ds, k, first, m, Bk.Term.Mat{nm, h, mm}, c, fv, True{}, False{}, upto, acc, tail>,
        st.go.ok(h, ds, ids, refs, prims, e_ids, e_refs, e_prims, k, first, m, M, M1, hkm, hkn, cm, Mc.Img.Out.cells(om), I.Cx.pre(mm, tail), Mc.Img.names(mm, nacc), hsub_h, hvh, layh, h308h),
        +lay_m => +h308_m => res_h =>
          st.go.mat(ds, k, first, m, nm, Mc.Img.trie.find(ids, nm), h, mm, ch, Mc.Img.Out.fv(oh), Mc.Img.Out.value(oh), Mc.Img.Out.data(oh),
            cm, Mc.Img.Out.fv(om), Mc.Img.Out.value(om), Mc.Img.Out.data(om),
            upto, acc, tail, Mc.Img.Out.cells(om), I.Cx.pre(mm, tail),
            ev, ei, ec, hle, h308, ecp, hlep, h308p, res_h, st.go.ok(mm, ds, ids, refs, prims, e_ids, e_refs, e_prims, k, first, m, M, M1, hkm, hkn, upto, acc, tail, nacc, hsub_m, hvm, lay_m, h308_m)))
    case Bk.Term.Efq{}:
      st.go.mk0(ds, k, first, m, M, hkm, Bk.Term.Efq{}, 15, 1024, 0, 0, True{}, False{},
        upto, acc, tail, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, +q => {==},
        +c => +d => _ => _ => _ => {==}, +c => +d => _ => _ => _ => {==}, lay, h308)
    case Bk.Term.Eql{+a, +b, +z}:
      (+ec, r1) = lay
      (_, r2) = r1
      (pl, lay1) = r2
      (_, hle_n) = pl
      +oz = Mc.Img.go(z, ids, refs, prims, upto, acc)
      +oy = Mc.Img.go(b, ids, refs, prims, Mc.Img.Out.at(oz), Mc.Img.Out.cells(oz))
      +pfv = U32.max(Mc.Img.Out.fv(oy), Mc.Img.Out.fv(oz))
      +cb = Mc.Img.Out.at(oy)
      +cz = Mc.Img.Out.at(oz)
      +pat = U32.sub(cb, 1)
      +pcells = Mc.Img.cell(Mc.Img.header(Mc.T.pair(), 0, 1024, pfv), cb, cz, Mc.Img.Out.cells(oy))
      +ox = Mc.Img.go(a, ids, refs, prims, pat, pcells)
      +ca = Mc.Img.Out.at(ox)
      +hle = st.le.to(U32.sub(ca, 1), k, hle_n)
      +einc = st.u32.dec_inc(ca)
      +tailp = {Con{Bk.Term.Efq{}, I.Cx.pre(b, I.Cx.pre(z, tail))} : List<&2, Bk.Term>}
      +laya = st.lay.rew(Mc.Img.Out.cells(ox), I.Cx.pre(a, tailp), m, I.Cx.terms(ds), k, U32.inc(U32.sub(ca, 1)), ca, einc, lay1)
      +h308a = st.ge308.rew(U32.inc(U32.sub(ca, 1)), ca, einc, st.inc.ge308(U32.sub(ca, 1), k, M, h308, hle, hkm))
      +hva = st.vb.l3(a, b, z, U32.to_nat(M1), hvb)
      +hvb2 = st.vb.m3(a, b, z, U32.to_nat(M1), hvb)
      +hvz = st.vb.r3(a, b, z, U32.to_nat(M1), hvb)
      +hsub_b = st.allin.names(a, Mc.Img.names(b, Mc.Img.names(z, nacc)), Mc.Img.known(Mc.Img.names.defs(ds)), hsub)
      +hsub_z = st.allin.names(b, Mc.Img.names(z, nacc), Mc.Img.known(Mc.Img.names.defs(ds)), hsub_b)
      st.nres.bind(ds, k, first, m, a, ca, Mc.Img.Out.fv(ox), Mc.Img.Out.value(ox), Mc.Img.Out.data(ox), pat, pcells, tailp,
        st.NodeRes<ds, k, first, m, Bk.Term.Eql{a, b, z}, U32.sub(ca, 1), U32.max(Mc.Img.Out.fv(ox), pfv), True{}, False{}, upto, acc, tail>,
        st.go.ok(a, ds, ids, refs, prims, e_ids, e_refs, e_prims, k, first, m, M, M1, hkm, hkn, pat, pcells, tailp, Mc.Img.names(b, Mc.Img.names(z, nacc)), hsub, hva, laya, h308a),
        +lay_p => +h308_p => res_a =>
          st.lay.uncons(Cr.Cir.Cell{Mc.Img.header(Mc.T.pair(), 0, 1024, pfv), 0, cb, cz}, Mc.Img.Out.cells(oy),
            Bk.Term.Efq{}, I.Cx.pre(b, I.Cx.pre(z, tail)), m, I.Cx.terms(ds), k, pat,
            st.NodeRes<ds, k, first, m, Bk.Term.Eql{a, b, z}, U32.sub(ca, 1), U32.max(Mc.Img.Out.fv(ox), pfv), True{}, False{}, upto, acc, tail>,
            lay_p,
            +ecp => hlep_n => lay_b0 =>
              +hlep = st.le.to(pat, k, hlep_n)
              +eincp = st.u32.dec_inc(cb)
              +lay_b = st.lay.rew(Mc.Img.Out.cells(oy), I.Cx.pre(b, I.Cx.pre(z, tail)), m, I.Cx.terms(ds), k, U32.inc(pat), cb, eincp, lay_b0)
              +h308_b = st.ge308.rew(U32.inc(pat), cb, eincp, st.inc.ge308(pat, k, M, h308_p, hlep, hkm))
              st.nres.bind(ds, k, first, m, b, cb, Mc.Img.Out.fv(oy), Mc.Img.Out.value(oy), Mc.Img.Out.data(oy), cz, Mc.Img.Out.cells(oz), I.Cx.pre(z, tail),
                st.NodeRes<ds, k, first, m, Bk.Term.Eql{a, b, z}, U32.sub(ca, 1), U32.max(Mc.Img.Out.fv(ox), pfv), True{}, False{}, upto, acc, tail>,
                st.go.ok(b, ds, ids, refs, prims, e_ids, e_refs, e_prims, k, first, m, M, M1, hkm, hkn, cz, Mc.Img.Out.cells(oz), I.Cx.pre(z, tail), Mc.Img.names(z, nacc), hsub_b, hvb2, lay_b, h308_b),
                +lay_z => +h308_z => res_b =>
                  st.go.eql_rwt(ds, k, first, m, Bk.Term.Eql{a, b, z}, a, b, z, 16, Mc.T.pair(), pfv, True{},
                    ca, Mc.Img.Out.fv(ox), Mc.Img.Out.value(ox), Mc.Img.Out.data(ox),
                    pat,
                    cb, Mc.Img.Out.fv(oy), Mc.Img.Out.value(oy), Mc.Img.Out.data(oy),
                    cz, Mc.Img.Out.fv(oz), Mc.Img.Out.value(oz), Mc.Img.Out.data(oz),
                    upto, acc, tail, pcells, tailp, Mc.Img.Out.cells(oz), I.Cx.pre(z, tail),
                    {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==},
                    fl_b => fl_z => st.fv.max_lt(Mc.Img.Out.fv(oy), Mc.Img.Out.fv(oz), fl_b, fl_z),
                    etgp => ep2 => ep3 => ef1 => ef2 =>
                      st.fvkids.m3.b0(m, pat, Mc.T.pair(), cb, cz, Mc.Img.Out.fv(oy), Mc.Img.Out.fv(oz), etgp, {==}, {==}, {==}, ep2, ep3, ef1, ef2),
                    +q => {==}, +c => +d => {==},
                    +c => +d => e2 => e3 => ep2 => ep3 => hchk_p => fa => fb => fz =>
                      st.build.eql_rwt(st.Fsz(a, st.Fsz(b, st.Fsz(z, 0n))), I.Cx.of(ds, k, first), m, c, ca, pat, cb, cz,
                        Mc.T.pair(), d, d, d, a, b, z, u => v => w => Bk.Term.Eql{u, v, w}, e2, e3, ep2, ep3, hchk_p, fa(d), fb(d), fz(d)),
                    ec, hle, h308, ecp, hlep, h308_p, res_a, res_b, st.go.ok(z, ds, ids, refs, prims, e_ids, e_refs, e_prims, k, first, m, M, M1, hkm, hkn, upto, acc, tail, nacc, hsub_z, hvz, lay_z, h308_z)))))
    case Bk.Term.Rfl{}:
      st.go.mk0(ds, k, first, m, M, hkm, Bk.Term.Rfl{}, 17, 1536, 0, 0, True{}, True{},
        upto, acc, tail, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, +q => {==},
        +c => +d => _ => _ => _ => {==}, +c => +d => _ => _ => _ => {==}, lay, h308)
    case Bk.Term.Rwt{+e, +P, +f}:
      (+ec, r1) = lay
      (_, r2) = r1
      (pl, lay1) = r2
      (_, hle_n) = pl
      +of = Mc.Img.go(f, ids, refs, prims, upto, acc)
      +op = Mc.Img.go(P, ids, refs, prims, Mc.Img.Out.at(of), Mc.Img.Out.cells(of))
      +pfv = U32.max(Mc.Img.down(Mc.Img.Out.fv(op), 2), Mc.Img.Out.fv(of))
      +cp = Mc.Img.Out.at(op)
      +cf = Mc.Img.Out.at(of)
      +pat = U32.sub(cp, 1)
      +pcells = Mc.Img.cell(Mc.Img.header(Mc.T.rwt_pf(), 0, 1024, pfv), cp, cf, Mc.Img.Out.cells(op))
      +oe = Mc.Img.go(e, ids, refs, prims, pat, pcells)
      +ce = Mc.Img.Out.at(oe)
      +hle = st.le.to(U32.sub(ce, 1), k, hle_n)
      +einc = st.u32.dec_inc(ce)
      +tailp = {Con{Bk.Term.Efq{}, I.Cx.pre(P, I.Cx.pre(f, tail))} : List<&2, Bk.Term>}
      +laye = st.lay.rew(Mc.Img.Out.cells(oe), I.Cx.pre(e, tailp), m, I.Cx.terms(ds), k, U32.inc(U32.sub(ce, 1)), ce, einc, lay1)
      +h308e = st.ge308.rew(U32.inc(U32.sub(ce, 1)), ce, einc, st.inc.ge308(U32.sub(ce, 1), k, M, h308, hle, hkm))
      +hve = st.vb.l3(e, P, f, U32.to_nat(M1), hvb)
      +hvp = st.vb.m3(e, P, f, U32.to_nat(M1), hvb)
      +hvf = st.vb.r3(e, P, f, U32.to_nat(M1), hvb)
      +hsub_p = st.allin.names(e, Mc.Img.names(P, Mc.Img.names(f, nacc)), Mc.Img.known(Mc.Img.names.defs(ds)), hsub)
      +hsub_f = st.allin.names(P, Mc.Img.names(f, nacc), Mc.Img.known(Mc.Img.names.defs(ds)), hsub_p)
      st.nres.bind(ds, k, first, m, e, ce, Mc.Img.Out.fv(oe), Mc.Img.Out.value(oe), Mc.Img.Out.data(oe), pat, pcells, tailp,
        st.NodeRes<ds, k, first, m, Bk.Term.Rwt{e, P, f}, U32.sub(ce, 1), U32.max(Mc.Img.Out.fv(oe), pfv), False{}, False{}, upto, acc, tail>,
        st.go.ok(e, ds, ids, refs, prims, e_ids, e_refs, e_prims, k, first, m, M, M1, hkm, hkn, pat, pcells, tailp, Mc.Img.names(P, Mc.Img.names(f, nacc)), hsub, hve, laye, h308e),
        +lay_p => +h308_p => res_e =>
          st.lay.uncons(Cr.Cir.Cell{Mc.Img.header(Mc.T.rwt_pf(), 0, 1024, pfv), 0, cp, cf}, Mc.Img.Out.cells(op),
            Bk.Term.Efq{}, I.Cx.pre(P, I.Cx.pre(f, tail)), m, I.Cx.terms(ds), k, pat,
            st.NodeRes<ds, k, first, m, Bk.Term.Rwt{e, P, f}, U32.sub(ce, 1), U32.max(Mc.Img.Out.fv(oe), pfv), False{}, False{}, upto, acc, tail>,
            lay_p,
            +ecp => hlep_n => lay_P0 =>
              +hlep = st.le.to(pat, k, hlep_n)
              +eincp = st.u32.dec_inc(cp)
              +lay_P = st.lay.rew(Mc.Img.Out.cells(op), I.Cx.pre(P, I.Cx.pre(f, tail)), m, I.Cx.terms(ds), k, U32.inc(pat), cp, eincp, lay_P0)
              +h308_P = st.ge308.rew(U32.inc(pat), cp, eincp, st.inc.ge308(pat, k, M, h308_p, hlep, hkm))
              st.nres.bind(ds, k, first, m, P, cp, Mc.Img.Out.fv(op), Mc.Img.Out.value(op), Mc.Img.Out.data(op), cf, Mc.Img.Out.cells(of), I.Cx.pre(f, tail),
                st.NodeRes<ds, k, first, m, Bk.Term.Rwt{e, P, f}, U32.sub(ce, 1), U32.max(Mc.Img.Out.fv(oe), pfv), False{}, False{}, upto, acc, tail>,
                st.go.ok(P, ds, ids, refs, prims, e_ids, e_refs, e_prims, k, first, m, M, M1, hkm, hkn, cf, Mc.Img.Out.cells(of), I.Cx.pre(f, tail), Mc.Img.names(f, nacc), hsub_p, hvp, lay_P, h308_P),
                +lay_f => +h308_f => res_p =>
                  st.go.eql_rwt(ds, k, first, m, Bk.Term.Rwt{e, P, f}, e, P, f, 18, Mc.T.rwt_pf(), pfv, False{},
                    ce, Mc.Img.Out.fv(oe), Mc.Img.Out.value(oe), Mc.Img.Out.data(oe),
                    pat,
                    cp, Mc.Img.Out.fv(op), Mc.Img.Out.value(op), Mc.Img.Out.data(op),
                    cf, Mc.Img.Out.fv(of), Mc.Img.Out.value(of), Mc.Img.Out.data(of),
                    upto, acc, tail, pcells, tailp, Mc.Img.Out.cells(of), I.Cx.pre(f, tail),
                    {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==},
                    fl_p => fl_f => st.fv.max_lt(Mc.Img.down(Mc.Img.Out.fv(op), 2), Mc.Img.Out.fv(of), st.fv.down2_lt(Mc.Img.Out.fv(op), fl_p), fl_f),
                    etgp => ep2 => ep3 => ef1 => ef2 =>
                      st.fvkids.m3.b2(m, pat, Mc.T.rwt_pf(), cp, cf, Mc.Img.Out.fv(op), Mc.Img.Out.fv(of), 2, etgp, {==}, {==}, {==}, ep2, ep3, ef1, ef2),
                    +q => {==}, +c => +d => {==},
                    +c => +d => e2 => e3 => ep2 => ep3 => hchk_p => fe => fp => ff =>
                      st.build.eql_rwt(st.Fsz(e, st.Fsz(P, st.Fsz(f, 0n))), I.Cx.of(ds, k, first), m, c, ce, pat, cp, cf,
                        Mc.T.rwt_pf(), d, 2n+d, d, e, P, f, u => v => w => Bk.Term.Rwt{u, v, w}, e2, e3, ep2, ep3, hchk_p, fe(d), fp(2n+d), ff(d)),
                    ec, hle, h308, ecp, hlep, h308_p, res_e, res_p, st.go.ok(f, ds, ids, refs, prims, e_ids, e_refs, e_prims, k, first, m, M, M1, hkm, hkn, upto, acc, tail, nacc, hsub_f, hvf, lay_f, h308_f)))))

def st.bodies.step(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells,
  +v: Bk.Term, +rest: List<&2, Bk.Def>, +at: U32, +upto: U32, +acc: List<&2, Cr.Cir.Cell>,
  +at_ov: U32, +fv_ov: U32, +val_ov: Bool, +dat_ov: Bool,
  +ea: {at == at_ov : U32}, +h308: N.Le(308n, U32.to_nat(at)), +hsz_v: N.Le(st.Fsz(v, 0n), U32.to_nat(k)),
  res: st.NodeRes<ds, k, first, m, v, at_ov, fv_ov, val_ov, dat_ov, upto, acc, I.Cx.bodies(rest)>,
  cont: @+lay_r: st.Lay(acc, I.Cx.bodies(rest), m, I.Cx.terms(ds), k, upto) -> @+h308_r: N.Le(308n, U32.to_nat(upto)) ->
    {Hp.ImgOK.bodies(rest, U32.to_nat(k), I.Cx.of(ds, k, first), m, upto) == True{} : Bool}) ->
  {Bool.not(U32.is_zero(at)) && U32.is_le(at, k) && Hp.ImgOK.at(U32.to_nat(k), I.Cx.of(ds, k, first), m, at, v) &&
    Hp.ImgOK.bodies(rest, U32.to_nat(k), I.Cx.of(ds, k, first), m, upto) == True{} : Bool}:
  match res:
    case st.NodeRes{+at_v, +st_v, _, _, _, _, tm_v, w_v, +lay_r, +h308_r}:
      +x = I.Cx.of(ds, k, first)
      +eas = Equal.sym(U32, at, at_ov, ea)
      +hle_at = {(%eas : {U32.is_le(_, k) == True{} : Bool}; at_v) : {U32.is_le(at, k) == True{} : Bool}}
      +hst_at = {(%eas : {Hp.Fl(m, _, 1024) == True{} : Bool}; st_v) : {Hp.Fl(m, at, 1024) == True{} : Bool}}
      +htm_at = {(%eas : {Hp.V.tm(U32.to_nat(k), x, m, _, 0n) == Some{v} : Maybe<&2, Bk.Term>};
        st.vtm.raise(st.Fsz(v, 0n), U32.to_nat(k), x, m, at_ov, 0n, v, hsz_v, tm_v(0n))) :
        {Hp.V.tm(U32.to_nat(k), x, m, at, 0n) == Some{v} : Maybe<&2, Bk.Term>}}
      +hw_at = {(%eas : {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(k), m, _), x) == True{} : Bool}; w_v(U32.to_nat(k))) :
        {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(k), m, at), x) == True{} : Bool}}
      +hat = img.bool.and3_i(Hp.Fl(m, at, 1024), Hp.V.is(Hp.V.tm(U32.to_nat(k), x, m, at, 0n), v),
        Hp.ImgOK.within(Hp.V.cells(U32.to_nat(k), m, at), x),
        hst_at, st.vis.of(Hp.V.tm(U32.to_nat(k), x, m, at, 0n), v, htm_at), hw_at)
      img.bool.and4_i(Bool.not(U32.is_zero(at)), U32.is_le(at, k), Hp.ImgOK.at(U32.to_nat(k), x, m, at, v),
        Hp.ImgOK.bodies(rest, U32.to_nat(k), x, m, upto),
        K.bool.not_f(U32.is_zero(at), st.nz.of308(at, h308)), hle_at, hat, cont(lay_r, h308_r))

def st.bodies(dl: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +prims: Mc.Img.Trie,
  +e_ids: {ids == st.ids(ds) : Mc.Img.Trie},
  +e_refs: {refs == st.refs(ds) : Mc.Img.Trie},
  +e_prims: {prims == Mc.Img.prims(ds, Mc.Img.refs(Mc.Img.defs(ds, Mc.I.book()), Mc.Img.Trie.none{})) : Mc.Img.Trie},
  +k: U32, +first: U32, +m: Cr.Cir.Cells, +M: U32, +M1: U32,
  +hkm: N.Le(1n+U32.to_nat(k), U32.to_nat(M)),
  +hkn: N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(Mc.Img.names.defs(ds))), U32.to_nat(M)),
  +at: U32,
  lay: st.Lay(st.bodies.rec(dl, ids, refs, prims, at, Nil{}), I.Cx.bodies(dl), m, I.Cx.terms(ds), k, at),
  +h308: N.Le(308n, U32.to_nat(at)),
  +hrem: N.Le(st.Fl(dl, 0n), U32.to_nat(k)),
  +hsub: st.AllIn(Mc.Img.names.defs(dl), Mc.Img.known(Mc.Img.names.defs(ds))),
  +hvb: N.Le(st.vb.d(dl, 0n), U32.to_nat(M1)),
  +hcg: {Hp.ImgOK.cg(I.Cx.of(ds, k, first), m) == True{} : Bool}) ->
  {Hp.ImgOK.bodies(dl, U32.to_nat(k), I.Cx.of(ds, k, first), m, at) == True{} : Bool}:
  match dl:
    case Nil{}:
      hcg
    case Con{Bk.Def{+nm, +T, +v, +o}, +rest}:
      +upto = U32.add(at, Mc.Img.size(v))
      +acc = st.bodies.rec(rest, ids, refs, prims, upto, Nil{})
      +ov = Mc.Img.go(v, ids, refs, prims, upto, acc)
      +ea = Equal.sym(U32, Mc.Img.Out.at(ov), at, st.body.at(v, ids, refs, prims, at, acc))
      +layv = st.lay.rew(Mc.Img.Out.cells(ov), I.Cx.pre(v, I.Cx.bodies(rest)), m, I.Cx.terms(ds), k, at, Mc.Img.Out.at(ov), ea, lay)
      +h308v = st.ge308.rew(at, Mc.Img.Out.at(ov), ea, h308)
      +hvv = st.vb.def.v(nm, T, v, o, rest, U32.to_nat(M1), hvb)
      +hvr = st.vb.def.r(nm, T, v, o, rest, U32.to_nat(M1), hvb)
      +hsz_v = N.le_trans(st.Fsz(v, 0n), st.Fsz(v, st.Fl(rest, 0n)), U32.to_nat(k),
        st.Fsz.mono(v, 0n, st.Fl(rest, 0n), N.le_zero(st.Fl(rest, 0n))), hrem)
      +hrem_r = N.le_trans(st.Fl(rest, 0n), st.Fsz(v, st.Fl(rest, 0n)), U32.to_nat(k), st.Fsz.ge(v, st.Fl(rest, 0n)), hrem)
      +hsub_r = st.allin.names(v, Mc.Img.names.defs(rest), Mc.Img.known(Mc.Img.names.defs(ds)), hsub)
      st.bodies.step(ds, k, first, m, v, rest, at, upto, acc,
        Mc.Img.Out.at(ov), Mc.Img.Out.fv(ov), Mc.Img.Out.value(ov), Mc.Img.Out.data(ov),
        ea, h308, hsz_v,
        st.go.ok(v, ds, ids, refs, prims, e_ids, e_refs, e_prims, k, first, m, M, M1, hkm, hkn, upto, acc, I.Cx.bodies(rest), Mc.Img.names.defs(rest), hsub, hvv, layv, h308v),
        +lay_r => +h308_r => st.bodies(rest, ds, ids, refs, prims, e_ids, e_refs, e_prims, k, first, m, M, M1, hkm, hkn, upto, lay_r, h308_r, hrem_r, hsub_r, hvr, hcg))

def st.start.k(+cs: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  s: {I.Start(cs, i, m, k, len, pg, lim, first) == True{} : Bool}) ->
  {k == Cr.Wasm.encode.len(Cr.Cir.Cell, cs) : U32}:
  +p1 = U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, cs))
  +p2 = p1 && U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m)
  +p3 = p2 && U32.is_eq(lim, Wa.Wasm.min(m, 65536))
  +p4 = p3 && I.Mb.is(Wa.Wasm.length32(i), len)
  +p5 = p4 && I.Mb.is(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), pg)
  +h5 = K.bool.and_l(p5, U32.is_eq(first, Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len))), s)
  +h4 = K.bool.and_l(p4, I.Mb.is(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), pg), h5)
  +h3 = K.bool.and_l(p3, I.Mb.is(Wa.Wasm.length32(i), len), h4)
  +h2 = K.bool.and_l(p2, U32.is_eq(lim, Wa.Wasm.min(m, 65536)), h3)
  +h1 = K.bool.and_l(p1, U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m), h2)
  img.u32.eq_ok(k, Cr.Wasm.encode.len(Cr.Cir.Cell, cs), h1)

# the bodies' fact of img.start (I.img.start), alone so that the kernel checks it apart
def st.start.bod(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +k: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +hkm: N.Le(1n+U32.to_nat(k), U32.to_nat(67108864)),
  +hrem: N.Le(st.Fl(ds, 0n), U32.to_nat(k)),
  lay0: st.Lay(Mc.Img.cells(ds), I.Cx.terms(ds), Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{}), I.Cx.terms(ds), k, 1)) ->
  {Hp.ImgOK.bodies(ds, U32.to_nat(k), I.Cx.of(ds, k, first), Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{}), Mc.I.book()) == True{} : Bool}:
  +mem = Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{})
  +hsm = st.hsm(p, ds, rd, small)
  +lay_b0 = st.lay.drop(307n, Mc.Img.cells(ds), I.Cx.terms(ds), mem, I.Cx.terms(ds), k, 1, lay0)
  # the image's cells as CgMeta writes them (each step a kernel-cheap rewrite), so that
  # no conversion compares Mc.Img.bodies at two spellings of its ids/refs/prims
  +ids = Hp.CgMeta.ids(ds)
  +refs = Hp.CgMeta.refs(ds)
  +prims = Hp.CgMeta.prims(ds)
  +terms = I.Cx.terms(ds)
  +lay1 = {(%Hp.CgMeta.cells.eq(ds) : st.Lay(st.Drop(Cr.Cir.Cell, 307n, _), st.Drop(Bk.Term, 307n, terms), mem, terms, k, img.up(307n, 1)); lay_b0) :
    st.Lay(st.Drop(Cr.Cir.Cell, 307n, Mc.Img.prefix(Mc.Img.trie.find(refs, Pg.Program.name.main()), Mc.Img.bodies(ds, Hp.CgMeta.es(ds), ids, refs, prims))),
      st.Drop(Bk.Term, 307n, terms), mem, terms, k, img.up(307n, 1))}
  +lay2 : st.Lay(Mc.Img.bodies(ds, Hp.CgMeta.es(ds), ids, refs, prims), I.Cx.bodies(ds), mem, terms, k, Mc.I.book()) = lay1
  +lay3 = {(%Hp.CgMeta.es.eq(ds) : st.Lay(Mc.Img.bodies(ds, _, ids, refs, prims), I.Cx.bodies(ds), mem, terms, k, Mc.I.book()); lay2) :
    st.Lay(Mc.Img.bodies(ds, Mc.Img.defs(ds, Mc.I.book()), ids, refs, prims), I.Cx.bodies(ds), mem, terms, k, Mc.I.book())}
  +lay_b = {(%st.bodies.eq(ds, ids, refs, prims, Mc.I.book()) : st.Lay(_, I.Cx.bodies(ds), mem, terms, k, Mc.I.book()); lay3) :
    st.Lay(st.bodies.rec(ds, ids, refs, prims, Mc.I.book(), Nil{}), I.Cx.bodies(ds), mem, terms, k, Mc.I.book())}
  +refs0 = Mc.Img.refs(Mc.Img.defs(ds, Mc.I.book()), Mc.Img.Trie.none{})
  +erefs : {refs == refs0 : Mc.Img.Trie} =
    Equal.trans(Mc.Img.Trie, refs, Mc.Img.refs(Hp.CgMeta.es(ds), Mc.Img.Trie.none{}), refs0, Hp.CgMeta.refs.eq(ds),
      Equal.cong(List<&2, Mc.Img.Def>, Mc.Img.Trie, z => Mc.Img.refs(z, Mc.Img.Trie.none{}), Hp.CgMeta.es(ds),
        Mc.Img.defs(ds, Mc.I.book()), Hp.CgMeta.es.eq(ds)))
  +eprims : {prims == Mc.Img.prims(ds, refs0) : Mc.Img.Trie} =
    Equal.trans(Mc.Img.Trie, prims, Mc.Img.prims(ds, refs), Mc.Img.prims(ds, refs0), Hp.CgMeta.prims.eq(ds),
      Equal.cong(Mc.Img.Trie, Mc.Img.Trie, z => Mc.Img.prims(ds, z), refs, refs0, erefs))
  st.bodies(ds, ds, ids, refs, prims, Hp.CgMeta.ids.eq(ds), erefs, eprims, k, first, mem, 67108864, 67108863, hkm,
    st.nlen.known(ds, hsm), Mc.I.book(), lay_b, Unit{}, hrem, st.allin.known(Mc.Img.names.defs(ds)), st.vb.read(p, ds, rd, small),
    img.cg.start(ds, k, first))

# img.start's ImgOK from its five facts (I.img.start), alone for the kernel
def st.start.fin(+ds: List<&2, Bk.Def>, +k: U32, +first: U32,
  +h307b: {U32.is_le(307, k) == True{} : Bool},
  +hfix: {Hp.ImgOK.fixed(U32.to_nat(k), I.Cx.of(ds, k, first), Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{})) == True{} : Bool},
  +hbyt: {Hp.ImgOK.bytes(256n, 0, Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{})) == True{} : Bool},
  +htbl: {Hp.ImgOK.table(Mc.Img.table([]), Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{}), Mc.I.table()) == True{} : Bool},
  +hbod: {Hp.ImgOK.bodies(ds, U32.to_nat(k), I.Cx.of(ds, k, first), Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{}), Mc.I.book()) == True{} : Bool}) ->
  {Hp.ImgOK(I.Cx.of(ds, k, first), Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{})) == True{} : Bool}:
  +mem = Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{})
  +x = I.Cx.of(ds, k, first)
  +eim : {k == Hp.Cx.im(x) : U32} = {==}
  +eds : {ds == Hp.Cx.ds(x) : List<&2, Bk.Def>} = {==}
  Hp.ImgOK.fold(x, mem,
    (%eim : {U32.is_le(307, _) && Hp.ImgOK.fixed(U32.to_nat(_), x, mem) && Hp.ImgOK.bytes(256n, 0, mem) &&
        Hp.ImgOK.table(Mc.Img.table([]), mem, Mc.I.table()) && Hp.ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(_), x, mem, Mc.I.book()) == True{} : Bool};
     %eds : {U32.is_le(307, k) && Hp.ImgOK.fixed(U32.to_nat(k), x, mem) && Hp.ImgOK.bytes(256n, 0, mem) &&
        Hp.ImgOK.table(Mc.Img.table([]), mem, Mc.I.table()) && Hp.ImgOK.bodies(_, U32.to_nat(k), x, mem, Mc.I.book()) == True{} : Bool};
     img.bool.and5_i(U32.is_le(307, k), Hp.ImgOK.fixed(U32.to_nat(k), x, mem),
       Hp.ImgOK.bytes(256n, 0, mem),
       Hp.ImgOK.table(Mc.Img.table([]), mem, Mc.I.table()), Hp.ImgOK.bodies(ds, U32.to_nat(k), x, mem, Mc.I.book()),
       h307b, hfix, hbyt, htbl, hbod)))

def I.img.start(p, ds, i, m, k, len, pg, lim, first, rd, small, s):
  +mem = Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{})
  +x = I.Cx.of(ds, k, first)
  +ek = st.start.k(Mc.Img.cells(ds), i, m, k, len, pg, lim, first, s)
  +hsm = st.hsm(p, ds, rd, small)
  +ekn = st.k_nat(ds, k, ek, hsm)
  +hkm = N.le_rw_l(1n+List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), 1n+U32.to_nat(k), U32.to_nat(67108864),
    Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), U32.to_nat(k),
      Equal.sym(Nat, U32.to_nat(k), List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), ekn)), hsm)
  +ecl = Equal.trans(Nat, Nat.add(307n, st.Fl(ds, 0n)), List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), U32.to_nat(k),
    Equal.sym(Nat, List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), Nat.add(307n, st.Fl(ds, 0n)), st.cells.len(ds)),
    Equal.sym(Nat, U32.to_nat(k), List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), ekn))
  +h307 = N.le_rw_r(307n, Nat.add(307n, st.Fl(ds, 0n)), U32.to_nat(k), ecl, N.le_add_r(307n, st.Fl(ds, 0n)))
  +hrem = N.le_rw_r(st.Fl(ds, 0n), Nat.add(307n, st.Fl(ds, 0n)), U32.to_nat(k), ecl,
    N.add_mono(0n, 307n, st.Fl(ds, 0n), st.Fl(ds, 0n), Unit{}, N.le_refl(st.Fl(ds, 0n))))
  +h307b = st.le.to(307, k, h307)
  +lay0 = st.lay.img(ds, k, 67108864, ekn, hkm)
  +hfix = st.fixed(ds, k, first, mem, h307, st.tr.find.refs(Mc.Img.defs(ds, Mc.I.book()), Pg.Program.name.main()), lay0)
  +hbyt = st.bytes(ds, mem, k, lay0)
  +htbl = st.table(ds, mem, k, lay0)
  +hbod = st.start.bod(p, ds, k, first, rd, small, hkm, hrem, lay0)
  st.start.fin(ds, k, first, h307b, hfix, hbyt, htbl, hbod)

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

# an intact image is cg
def img.cg.of_bodies(dl: List<&2, Bk.Def>, +g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +at: U32,
  +h: {Hp.ImgOK.bodies(dl, g, x, m, at) == True{} : Bool}) -> {Hp.ImgOK.cg(x, m) == True{} : Bool}:
  match dl:
    case Nil{}:
      h
    case Con{Bk.Def{_, _, +v, _}, +rest}:
      img.cg.of_bodies(rest, g, x, m, U32.add(at, Mc.Img.size(v)),
        img.bool.and4_4(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)), Hp.ImgOK.at(g, x, m, at, v),
          Hp.ImgOK.bodies(rest, g, x, m, U32.add(at, Mc.Img.size(v))), h))

def img.cg.of_imgok(+x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK(x, m) == True{} : Bool}) -> {Hp.ImgOK.cg(x, m) == True{} : Bool}:
  +g = U32.to_nat(Hp.Cx.im(x))
  img.cg.of_bodies(Hp.Cx.ds(x), g, x, m, Mc.I.book(),
    img.bool.and5_5(U32.is_le(307, Hp.Cx.im(x)), Hp.ImgOK.fixed(g, x, m), Hp.ImgOK.bytes(256n, 0, m),
      Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), Hp.ImgOK.bodies(Hp.Cx.ds(x), g, x, m, Mc.I.book()), Hp.ImgOK.unf(x, m, h)))
