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
      N.le_trans(c, Nat.add(bp, c), 1n+Nat.add(bp, c), img.nat.le_add_l(0n, bp, c, N.le_zero(bp)), N.le_succ(Nat.add(bp, c), Nat.add(bp, c), N.le_refl(Nat.add(bp, c))))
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
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+ap 0n:
      Empty.absurd({False{} == True{} : Bool}, h)
    case 1n+ap 1n+bp:
      img.nat.le_bool(ap, bp, h)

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
    case 1n+(+j):
      +hs = {(%N.add_succ_r(U32.to_nat(c), j) : N.Le(_, U32.to_nat(o)); h) : N.Le(1n+Nat.add(U32.to_nat(c), j), U32.to_nat(o))}
      +hco = N.le_trans(1n+U32.to_nat(c), 1n+Nat.add(U32.to_nat(c), j), U32.to_nat(o), N.le_add_r(U32.to_nat(c), j), hs)
      +einc = img.u32.inc_nat(c, o, hco)
      +hr = {(%Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc) : N.Le(Nat.add(_, j), U32.to_nat(o)); hs) : N.Le(Nat.add(U32.to_nat(U32.inc(c)), j), U32.to_nat(o))}
      K.bool.and_i(Hp.V.same(m, Cr.Cir.Cells.set(m, o, v), c),
        I.ImgOK.agree.go(j, U32.inc(c), m, Cr.Cir.Cells.set(m, o, v)),
        img.same.ne(m, o, v, c, img.u32.ne_gt(o, c, hco)),
        img.agree.go.above(j, U32.inc(c), m, o, v, hr))

def img.agree.go.below(n: Nat, +c: U32, +m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell, +M: U32,
  +hlo: N.Le(1n+U32.to_nat(o), U32.to_nat(c)), hhi: N.Le(Nat.add(U32.to_nat(c), n), 1n+U32.to_nat(M))) ->
  {I.ImgOK.agree.go(n, c, m, Cr.Cir.Cells.set(m, o, v)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      match j:
        case 0n:
          +hsame = img.same.ne(m, o, v, c, img.u32.ne_lt(o, c, hlo))
          K.bool.and_i(Hp.V.same(m, Cr.Cir.Cells.set(m, o, v), c), True{}, hsame, {==})
        case 1n+(+j2):
          +hsame = img.same.ne(m, o, v, c, img.u32.ne_lt(o, c, hlo))
          +hs = {(%N.add_succ_r(U32.to_nat(c), 1n+j2) : N.Le(_, 1n+U32.to_nat(M)); hhi) : N.Le(1n+Nat.add(U32.to_nat(c), 1n+j2), 1n+U32.to_nat(M))}
          +h1 = {(%N.add_succ_r(U32.to_nat(c), j2) : N.Le(_, U32.to_nat(M)); img.nat.le_succ_inv(Nat.add(U32.to_nat(c), 1n+j2), U32.to_nat(M), hs)) : N.Le(1n+Nat.add(U32.to_nat(c), j2), U32.to_nat(M))}
          +hcm = N.le_trans(1n+U32.to_nat(c), 1n+Nat.add(U32.to_nat(c), j2), U32.to_nat(M), N.le_add_r(U32.to_nat(c), j2), h1)
          +einc = img.u32.inc_nat(c, M, hcm)
          +hlo2 = {(%Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc) : N.Le(1n+U32.to_nat(o), _); N.le_succ(1n+U32.to_nat(o), U32.to_nat(c), hlo)) : N.Le(1n+U32.to_nat(o), U32.to_nat(U32.inc(c)))}
          +hhi2 = {(%Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc) : N.Le(Nat.add(_, 1n+j2), 1n+U32.to_nat(M)); hs) : N.Le(Nat.add(U32.to_nat(U32.inc(c)), 1n+j2), 1n+U32.to_nat(M))}
          K.bool.and_i(Hp.V.same(m, Cr.Cir.Cells.set(m, o, v), c),
            I.ImgOK.agree.go(1n+j2, U32.inc(c), m, Cr.Cir.Cells.set(m, o, v)),
            hsame, img.agree.go.below(1n+j2, U32.inc(c), m, o, v, M, hlo2, hhi2))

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
      img.agree.go.below(Nat.sub(U32.to_nat(im), 271n), Mc.I.table(), m, o, v, im, hhi,
        (%Equal.sym(Nat, Nat.add(272n, Nat.sub(U32.to_nat(im), 271n)), 1n+U32.to_nat(im), esum) : N.Le(_, 1n+U32.to_nat(im)); N.le_refl(1n+U32.to_nat(im)))),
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
      +n2 = {(%hkn1 : {Bool.or(Bool.or(_, U32.is_lt(im, o)), Bool.and(U32.is_le(Mc.I.cache(), o), U32.is_lt(o, Mc.I.table()))) == True{} : Bool}; n) : {Bool.or(U32.is_lt(im, o), Bool.and(U32.is_le(Mc.I.cache(), o), U32.is_lt(o, Mc.I.table()))) == True{} : Bool}}
      K.bool.case(U32.is_lt(im, o), {I.ImgOK.agree(x, m, m2) == True{} : Bool},
        hio => I.img.put(x, m, o, cell, hio),
        hnio =>
          +hc = {(%hnio : {Bool.or(_, Bool.and(U32.is_le(Mc.I.cache(), o), U32.is_lt(o, Mc.I.table()))) == True{} : Bool}; n2) : {Bool.and(U32.is_le(Mc.I.cache(), o), U32.is_lt(o, Mc.I.table())) == True{} : Bool}}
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
    case Con{Cr.Cir.Cell{_, _, +a, +b, +d}, +rest} 0n:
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
    case Con{Cr.Cir.Cell{_, _, +a, +b, +d}, +rest} 1n+p:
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
  (g2, g34) = gs
  (g3, g4) = g34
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
      +hhi = {(%hnlo : {Bool.or(_, Bool.and(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)))) == True{} : Bool}; hin) : {Bool.and(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x))) == True{} : Bool}}
      +h291 = img.u32.le_le(Mc.I.book(), c, K.bool.and_l(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)), hhi))
      +him = img.u32.le_le(c, Hp.Cx.im(x), K.bool.and_r(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)), hhi))
      img.frame.same.hi(Hp.Cx.im(x), m, m2, c, h290, ha2, N.le_trans(272n, 291n, U32.to_nat(c), Unit{}, h291), him))

def img.frame.agree(cs: List<&2, U32>, +x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h290: N.Le(290n, U32.to_nat(Hp.Cx.im(x))),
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
  +h290: N.Le(290n, U32.to_nat(Hp.Cx.im(x))), +hg: N.Le(1n, g),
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
  +h290: N.Le(290n, U32.to_nat(im)),
  +ha2: {I.ImgOK.agree.go(Nat.sub(U32.to_nat(im), 271n), Mc.I.table(), m, m2) == True{} : Bool},
  +hlo: N.Le(272n, U32.to_nat(at)), hhi: N.Le(Nat.add(U32.to_nat(at), List.length(&2, Cr.Cir.Cell, cs)), 1n+U32.to_nat(im)),
  +ht: {Hp.ImgOK.table(cs, m, at) == True{} : Bool}) -> {Hp.ImgOK.table(cs, m2, at) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{Cr.Cir.Cell{_, _, +a, +b, +d}, rest}:
      match rest:
        case Nil{}:
          +hs = {(%N.add_succ_r(U32.to_nat(at), 0n) : N.Le(_, 1n+U32.to_nat(im)); hhi) : N.Le(1n+Nat.add(U32.to_nat(at), 0n), 1n+U32.to_nat(im))}
          +hat = img.nat.le_succ_inv(U32.to_nat(at), U32.to_nat(im),
            N.le_trans(1n+U32.to_nat(at), 1n+Nat.add(U32.to_nat(at), 0n), 1n+U32.to_nat(im),
              N.le_add_r(U32.to_nat(at), 0n), hs))
          +hsame = img.frame.same.hi(im, m, m2, at, h290, ha2, hlo, hat)
          +e2 = img.same.f2(m, m2, at, hsame)
          +e3 = img.same.f3(m, m2, at, hsame)
          +e4 = img.same.f4(m, m2, at, hsame)
          +q2 = Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, m2, at), a), U32.is_eq(Hp.Fd(2n, m, at), a), True{},
            Equal.cong(U32, Bool, z => U32.is_eq(z, a), Hp.Fd(2n, m2, at), Hp.Fd(2n, m, at), e2),
            img.bool.and4_1(U32.is_eq(Hp.Fd(2n, m, at), a), U32.is_eq(Hp.Fd(3n, m, at), b), U32.is_eq(Hp.Fd(4n, m, at), d),
              Hp.ImgOK.table(Nil{}, m, U32.inc(at)), ht))
          +q3 = Equal.trans(Bool, U32.is_eq(Hp.Fd(3n, m2, at), b), U32.is_eq(Hp.Fd(3n, m, at), b), True{},
            Equal.cong(U32, Bool, z => U32.is_eq(z, b), Hp.Fd(3n, m2, at), Hp.Fd(3n, m, at), e3),
            img.bool.and4_2(U32.is_eq(Hp.Fd(2n, m, at), a), U32.is_eq(Hp.Fd(3n, m, at), b), U32.is_eq(Hp.Fd(4n, m, at), d),
              Hp.ImgOK.table(Nil{}, m, U32.inc(at)), ht))
          +q4 = Equal.trans(Bool, U32.is_eq(Hp.Fd(4n, m2, at), d), U32.is_eq(Hp.Fd(4n, m, at), d), True{},
            Equal.cong(U32, Bool, z => U32.is_eq(z, d), Hp.Fd(4n, m2, at), Hp.Fd(4n, m, at), e4),
            img.bool.and4_3(U32.is_eq(Hp.Fd(2n, m, at), a), U32.is_eq(Hp.Fd(3n, m, at), b), U32.is_eq(Hp.Fd(4n, m, at), d),
              Hp.ImgOK.table(Nil{}, m, U32.inc(at)), ht))
          img.bool.and4_i(U32.is_eq(Hp.Fd(2n, m2, at), a), U32.is_eq(Hp.Fd(3n, m2, at), b), U32.is_eq(Hp.Fd(4n, m2, at), d),
            True{}, q2, q3, q4, {==})
        case Con{+c2, +r2}:
          +hs = {(%N.add_succ_r(U32.to_nat(at), 1n+List.length(&2, Cr.Cir.Cell, r2)) : N.Le(_, 1n+U32.to_nat(im)); hhi) : N.Le(1n+Nat.add(U32.to_nat(at), 1n+List.length(&2, Cr.Cir.Cell, r2)), 1n+U32.to_nat(im))}
          +hat = img.nat.le_succ_inv(U32.to_nat(at), U32.to_nat(im),
            N.le_trans(1n+U32.to_nat(at), 1n+Nat.add(U32.to_nat(at), 1n+List.length(&2, Cr.Cir.Cell, r2)), 1n+U32.to_nat(im),
              N.le_add_r(U32.to_nat(at), 1n+List.length(&2, Cr.Cir.Cell, r2)), hs))
          +hsame = img.frame.same.hi(im, m, m2, at, h290, ha2, hlo, hat)
          +e2 = img.same.f2(m, m2, at, hsame)
          +e3 = img.same.f3(m, m2, at, hsame)
          +e4 = img.same.f4(m, m2, at, hsame)
          +q2 = Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, m2, at), a), U32.is_eq(Hp.Fd(2n, m, at), a), True{},
            Equal.cong(U32, Bool, z => U32.is_eq(z, a), Hp.Fd(2n, m2, at), Hp.Fd(2n, m, at), e2),
            img.bool.and4_1(U32.is_eq(Hp.Fd(2n, m, at), a), U32.is_eq(Hp.Fd(3n, m, at), b), U32.is_eq(Hp.Fd(4n, m, at), d),
              Hp.ImgOK.table(Con{c2, r2}, m, U32.inc(at)), ht))
          +q3 = Equal.trans(Bool, U32.is_eq(Hp.Fd(3n, m2, at), b), U32.is_eq(Hp.Fd(3n, m, at), b), True{},
            Equal.cong(U32, Bool, z => U32.is_eq(z, b), Hp.Fd(3n, m2, at), Hp.Fd(3n, m, at), e3),
            img.bool.and4_2(U32.is_eq(Hp.Fd(2n, m, at), a), U32.is_eq(Hp.Fd(3n, m, at), b), U32.is_eq(Hp.Fd(4n, m, at), d),
              Hp.ImgOK.table(Con{c2, r2}, m, U32.inc(at)), ht))
          +q4 = Equal.trans(Bool, U32.is_eq(Hp.Fd(4n, m2, at), d), U32.is_eq(Hp.Fd(4n, m, at), d), True{},
            Equal.cong(U32, Bool, z => U32.is_eq(z, d), Hp.Fd(4n, m2, at), Hp.Fd(4n, m, at), e4),
            img.bool.and4_3(U32.is_eq(Hp.Fd(2n, m, at), a), U32.is_eq(Hp.Fd(3n, m, at), b), U32.is_eq(Hp.Fd(4n, m, at), d),
              Hp.ImgOK.table(Con{c2, r2}, m, U32.inc(at)), ht))
          +htr = img.bool.and4_4(U32.is_eq(Hp.Fd(2n, m, at), a), U32.is_eq(Hp.Fd(3n, m, at), b), U32.is_eq(Hp.Fd(4n, m, at), d),
            Hp.ImgOK.table(Con{c2, r2}, m, U32.inc(at)), ht)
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
  +h290: N.Le(290n, U32.to_nat(Hp.Cx.im(x))), +hg: N.Le(1n, g),
  +ha1: {I.ImgOK.agree.go(15n, 1, m, m2) == True{} : Bool},
  +ha2: {I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m, m2) == True{} : Bool},
  +hb: {Hp.ImgOK.bodies(dl, g, x, m, at) == True{} : Bool}) -> {Hp.ImgOK.bodies(dl, g, x, m2, at) == True{} : Bool}:
  match dl:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, _, +v, _}, +rest}:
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

def st.fv.var_lt(+u: U32) -> {U32.is_lt(Hp.V.fv.var(u), 524288) == True{} : Bool}:
  K.bool.case(U32.is_lt(u, 524286), {U32.is_lt(Hp.V.fv.var(u), 524288) == True{} : Bool},
    ht =>
      %Equal.sym(Bool, U32.is_lt(u, 524286), True{}, ht) : {U32.is_lt(Bool.pick(U32, _, U32.inc(u), 524287), 524288) == True{} : Bool}
      +h1 = img.u32.lt_le(u, 524286, ht)
      +ei = img.u32.inc_nat(u, 524286, h1)
      +h2 = img.u32.lt_le(524286, 524288, {==})
      st.lt.to(U32.inc(u), 524288,
        N.le_trans(1n+U32.to_nat(U32.inc(u)), 1n+U32.to_nat(524286), U32.to_nat(524288),
          (%Equal.sym(Nat, U32.to_nat(U32.inc(u)), 1n+U32.to_nat(u), ei) : N.Le(1n+_, 1n+U32.to_nat(524286)); h1), h2)),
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

def st.enc_len(xs: List<&2, Cr.Cir.Cell>) -> {U32.from_nat(List.length(&2, Cr.Cir.Cell, xs)) == Cr.Wasm.encode.len(Cr.Cir.Cell, xs) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, r}:
      Equal.cong(U32, U32, y => U32.inc(y), U32.from_nat(List.length(&2, Cr.Cir.Cell, r)), Cr.Wasm.encode.len(Cr.Cir.Cell, r), st.enc_len(r))

def st.hsm(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == True{} : Bool}) -> N.Le(1n+List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), U32.to_nat(67108864)):
  MO.lt_le(List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), U32.to_nat(67108864), PG.img.small.nat(p, ds, rd, small))

def st.k_nat(+ds: List<&2, Bk.Def>, +k: U32, ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)) : U32},
  hsm: N.Le(1n+List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), U32.to_nat(67108864))) ->
  {U32.to_nat(k) == List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)) : Nat}:
  +n = List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds))
  Equal.trans(Nat, U32.to_nat(k), U32.to_nat(U32.from_nat(n)), n,
    Equal.cong(U32, Nat, z => U32.to_nat(z), k, U32.from_nat(n),
      Equal.trans(U32, k, Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)), U32.from_nat(n), ek,
        Equal.sym(U32, U32.from_nat(n), Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)), st.enc_len(Mc.Img.cells(ds))))),
    MO.tofrom(n, 67108864, N.weaken(n, U32.to_nat(67108864), hsm)))

def st.W2(n: Nat, a: Word(n), b: Word(n)) -> {Word.adc(n, a, b, False{}, True{}) == Word.inc(n, Word.adc(n, a, b, False{}, False{})) : Word(n)}:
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
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.adc(p, x, y, False{}, True{}), Word.inc(p, Word.adc(p, x, y, False{}, False{})), st.W2(p, x, y))
        case WCon{True{}, +x} WCon{False{}, +y}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.adc(p, x, y, False{}, True{}), Word.inc(p, Word.adc(p, x, y, False{}, False{})), st.W2(p, x, y))
        case WCon{True{}, +x} WCon{True{}, +y}:
          {==}

def st.W1(n: Nat, a: Word(n), b: Word(n), c: Bool) -> {Word.adc(n, a, Word.inc(n, b), False{}, c) == Word.inc(n, Word.adc(n, a, b, False{}, c)) : Word(n)}:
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
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.adc(p, x, y, False{}, True{}), Word.inc(p, Word.adc(p, x, y, False{}, False{})), st.W2(p, x, y))
        case WCon{True{}, +x} WCon{False{}, +y} False{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.adc(p, x, y, False{}, True{}), Word.inc(p, Word.adc(p, x, y, False{}, False{})), st.W2(p, x, y))
        case WCon{True{}, +x} WCon{False{}, +y} True{}:
          {==}
        case WCon{False{}, +x} WCon{True{}, +y} False{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.adc(p, x, Word.inc(p, y), False{}, False{}), Word.inc(p, Word.adc(p, x, y, False{}, False{})), st.W1(p, x, y, False{}))
        case WCon{False{}, +x} WCon{True{}, +y} True{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.adc(p, x, Word.inc(p, y), False{}, False{}), Word.adc(p, x, y, False{}, True{}),
            Equal.trans(Word(p), Word.adc(p, x, Word.inc(p, y), False{}, False{}), Word.inc(p, Word.adc(p, x, y, False{}, False{})), Word.adc(p, x, y, False{}, True{}),
              st.W1(p, x, y, False{}), Equal.sym(Word(p), Word.adc(p, x, y, False{}, True{}), Word.inc(p, Word.adc(p, x, y, False{}, False{})), st.W2(p, x, y))))
        case WCon{True{}, +x} WCon{True{}, +y} False{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.adc(p, x, Word.inc(p, y), False{}, False{}), Word.adc(p, x, y, False{}, True{}),
            Equal.trans(Word(p), Word.adc(p, x, Word.inc(p, y), False{}, False{}), Word.inc(p, Word.adc(p, x, y, False{}, False{})), Word.adc(p, x, y, False{}, True{}),
              st.W1(p, x, y, False{}), Equal.sym(Word(p), Word.adc(p, x, y, False{}, True{}), Word.inc(p, Word.adc(p, x, y, False{}, False{})), st.W2(p, x, y))))
        case WCon{True{}, +x} WCon{True{}, +y} True{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.adc(p, x, Word.inc(p, y), False{}, True{}), Word.inc(p, Word.adc(p, x, y, False{}, True{})), st.W1(p, x, y, True{}))

def st.add.inc(+a: U32, +b: U32) -> {U32.add(a, U32.inc(b)) == U32.inc(U32.add(a, b)) : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.adc(32n, x, Word.inc(32n, y), False{}, False{}), Word.inc(32n, Word.adc(32n, x, y, False{}, False{})),
        st.W1(32n, x, y, False{}))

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

def st.sz.leaf(+a: U32) -> {U32.add(a, 1) == U32.inc(a) : U32}:
  Equal.trans(U32, U32.add(a, U32.inc(0)), U32.inc(U32.add(a, 0)), U32.inc(a), st.add.inc(a, 0),
    Equal.cong(U32, U32, z => U32.inc(z), U32.add(a, 0), a, img.u32.add0_r(a)))

def st.sz.one(+a: U32, +sx: U32, +nx: Nat, ex: {U32.add(a, sx) == img.up(nx, a) : U32}) ->
  {U32.add(a, U32.inc(sx)) == img.up(nx, U32.inc(a)) : U32}:
  Equal.trans(U32, U32.add(a, U32.inc(sx)), U32.inc(U32.add(a, sx)), img.up(nx, U32.inc(a)), st.add.inc(a, sx),
    Equal.trans(U32, U32.inc(U32.add(a, sx)), U32.inc(img.up(nx, a)), img.up(nx, U32.inc(a)),
      Equal.cong(U32, U32, z => U32.inc(z), U32.add(a, sx), img.up(nx, a), ex), st.up.inc(nx, a)))

def st.sz.sum(+a: U32, +sx: U32, +sy: U32, +nx: Nat, +ny: Nat, ex: {U32.add(a, sx) == img.up(nx, a) : U32},
  ey: {U32.add(sx, sy) == img.up(ny, sx) : U32}) -> {U32.add(a, U32.add(sx, sy)) == img.up(ny, img.up(nx, a)) : U32}:
  %Equal.sym(U32, U32.add(sx, sy), img.up(ny, sx), ey) : {U32.add(a, _) == img.up(ny, img.up(nx, a)) : U32}
  Equal.trans(U32, U32.add(a, img.up(ny, sx)), img.up(ny, U32.add(a, sx)), img.up(ny, img.up(nx, a)), st.add.up(ny, a, sx),
    Equal.cong(U32, U32, z => img.up(ny, z), U32.add(a, sx), img.up(nx, a), ex))

def st.sz.two(+a: U32, +sx: U32, +sy: U32, +x: Bk.Term, +y: Bk.Term,
  ex: {U32.add(a, sx) == img.up(PG.Nsz(x, 0n), a) : U32},
  ey: {U32.add(sx, sy) == img.up(PG.Nsz(y, 0n), sx) : U32}) ->
  {U32.add(a, U32.inc(U32.add(sx, sy))) == img.up(PG.Nsz(x, PG.Nsz(y, 0n)), U32.inc(a)) : U32}:
  +e1 = st.sz.sum(a, sx, sy, PG.Nsz(x, 0n), PG.Nsz(y, 0n), ex, ey)
  +e2 = Equal.trans(U32, img.up(PG.Nsz(y, 0n), img.up(PG.Nsz(x, 0n), a)),
    img.up(Nat.add(PG.Nsz(x, 0n), PG.Nsz(y, 0n)), a), img.up(PG.Nsz(x, PG.Nsz(y, 0n)), a),
    Equal.sym(U32, img.up(Nat.add(PG.Nsz(x, 0n), PG.Nsz(y, 0n)), a), img.up(PG.Nsz(y, 0n), img.up(PG.Nsz(x, 0n), a)),
      st.up.add(PG.Nsz(x, 0n), PG.Nsz(y, 0n), a)),
    Equal.cong(Nat, U32, z => img.up(z, a), Nat.add(PG.Nsz(x, 0n), PG.Nsz(y, 0n)), PG.Nsz(x, PG.Nsz(y, 0n)), PG.dec_r(x, PG.Nsz(y, 0n))))
  st.sz.one(a, U32.add(sx, sy), PG.Nsz(x, PG.Nsz(y, 0n)),
    Equal.trans(U32, U32.add(a, U32.add(sx, sy)), img.up(PG.Nsz(y, 0n), img.up(PG.Nsz(x, 0n), a)), img.up(PG.Nsz(x, PG.Nsz(y, 0n)), a), e1, e2))

def st.sz.three(+a: U32, +sx: U32, +sy: U32, +sz: U32, +x: Bk.Term, +y: Bk.Term, +z: Bk.Term,
  ex: {U32.add(a, sx) == img.up(PG.Nsz(x, 0n), a) : U32},
  ey: {U32.add(sx, sy) == img.up(PG.Nsz(y, 0n), sx) : U32},
  ez: {U32.add(sy, sz) == img.up(PG.Nsz(z, 0n), sy) : U32}) ->
  {U32.add(a, U32.inc(U32.add(sx, U32.add(sy, sz)))) == img.up(PG.Nsz(x, PG.Nsz(y, PG.Nsz(z, 0n))), U32.inc(a)) : U32}:
  +eyz = Equal.trans(U32, U32.add(sx, U32.add(sy, sz)), img.up(PG.Nsz(z, 0n), img.up(PG.Nsz(y, 0n), sx)), img.up(PG.Nsz(y, PG.Nsz(z, 0n)), sx),
    st.sz.sum(sx, sy, sz, PG.Nsz(y, 0n), PG.Nsz(z, 0n), ey, ez),
    Equal.trans(U32, img.up(PG.Nsz(z, 0n), img.up(PG.Nsz(y, 0n), sx)),
      img.up(Nat.add(PG.Nsz(y, 0n), PG.Nsz(z, 0n)), sx), img.up(PG.Nsz(y, PG.Nsz(z, 0n)), sx),
      Equal.sym(U32, img.up(Nat.add(PG.Nsz(y, 0n), PG.Nsz(z, 0n)), sx), img.up(PG.Nsz(z, 0n), img.up(PG.Nsz(y, 0n), sx)),
        st.up.add(PG.Nsz(y, 0n), PG.Nsz(z, 0n), sx)),
      Equal.cong(Nat, U32, w => img.up(w, sx), Nat.add(PG.Nsz(y, 0n), PG.Nsz(z, 0n)), PG.Nsz(y, PG.Nsz(z, 0n)), PG.dec_r(y, PG.Nsz(z, 0n)))))
  +eall = Equal.trans(U32, U32.add(a, U32.add(sx, U32.add(sy, sz))), img.up(PG.Nsz(y, PG.Nsz(z, 0n)), img.up(PG.Nsz(x, 0n), a)),
    img.up(PG.Nsz(x, PG.Nsz(y, PG.Nsz(z, 0n))), a),
    st.sz.sum(a, sx, U32.add(sy, sz), PG.Nsz(x, 0n), PG.Nsz(y, PG.Nsz(z, 0n)), ex, eyz),
    Equal.trans(U32, img.up(PG.Nsz(y, PG.Nsz(z, 0n)), img.up(PG.Nsz(x, 0n), a)),
      img.up(Nat.add(PG.Nsz(x, 0n), PG.Nsz(y, PG.Nsz(z, 0n))), a), img.up(PG.Nsz(x, PG.Nsz(y, PG.Nsz(z, 0n))), a),
      Equal.sym(U32, img.up(Nat.add(PG.Nsz(x, 0n), PG.Nsz(y, PG.Nsz(z, 0n))), a), img.up(PG.Nsz(y, PG.Nsz(z, 0n)), img.up(PG.Nsz(x, 0n), a)),
        st.up.add(PG.Nsz(x, 0n), PG.Nsz(y, PG.Nsz(z, 0n)), a)),
      Equal.cong(Nat, U32, w => img.up(w, a), Nat.add(PG.Nsz(x, 0n), PG.Nsz(y, PG.Nsz(z, 0n))), PG.Nsz(x, PG.Nsz(y, PG.Nsz(z, 0n))),
        PG.dec_r(x, PG.Nsz(y, PG.Nsz(z, 0n))))))
  st.sz.one(a, U32.add(sx, U32.add(sy, sz)), PG.Nsz(x, PG.Nsz(y, PG.Nsz(z, 0n))), eall)

def st.size.up(t: Bk.Term, +a: U32) -> {U32.add(a, Mc.Img.size(t)) == img.up(PG.Nsz(t, 0n), a) : U32}:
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
      st.sz.one(a, Mc.Img.size(x), PG.Nsz(x, 0n), st.size.up(x, a))
    case Bk.Term.Min{+x, +y}:
      st.sz.two(a, Mc.Img.size(x), Mc.Img.size(y), x, y, st.size.up(x, a), st.size.up(y, Mc.Img.size(x)))
    case Bk.Term.All{_, +x, +y}:
      st.sz.two(a, Mc.Img.size(x), Mc.Img.size(y), x, y, st.size.up(x, a), st.size.up(y, Mc.Img.size(x)))
    case Bk.Term.Lam{_, +x}:
      st.sz.one(a, Mc.Img.size(x), PG.Nsz(x, 0n), st.size.up(x, a))
    case Bk.Term.App{_, +x, +y}:
      st.sz.two(a, Mc.Img.size(x), Mc.Img.size(y), x, y, st.size.up(x, a), st.size.up(y, Mc.Img.size(x)))
    case Bk.Term.Sig{_, +x, +y}:
      st.sz.two(a, Mc.Img.size(x), Mc.Img.size(y), x, y, st.size.up(x, a), st.size.up(y, Mc.Img.size(x)))
    case Bk.Term.Tup{_, +x, +y}:
      st.sz.two(a, Mc.Img.size(x), Mc.Img.size(y), x, y, st.size.up(x, a), st.size.up(y, Mc.Img.size(x)))
    case Bk.Term.Prj{+x}:
      st.sz.one(a, Mc.Img.size(x), PG.Nsz(x, 0n), st.size.up(x, a))
    case Bk.Term.Enu{_}:
      st.sz.leaf(a)
    case Bk.Term.Lab{_}:
      st.sz.leaf(a)
    case Bk.Term.Mat{_, +x, +y}:
      st.sz.two(a, Mc.Img.size(x), Mc.Img.size(y), x, y, st.size.up(x, a), st.size.up(y, Mc.Img.size(x)))
    case Bk.Term.Efq{}:
      st.sz.leaf(a)
    case Bk.Term.Eql{+x, +y, +z}:
      st.sz.three(a, Mc.Img.size(x), Mc.Img.size(y), Mc.Img.size(z), x, y, z, st.size.up(x, a), st.size.up(y, Mc.Img.size(x)), st.size.up(z, Mc.Img.size(y)))
    case Bk.Term.Rfl{}:
      st.sz.leaf(a)
    case Bk.Term.Rwt{+x, +y, +z}:
      st.sz.three(a, Mc.Img.size(x), Mc.Img.size(y), Mc.Img.size(z), x, y, z, st.size.up(x, a), st.size.up(y, Mc.Img.size(x)), st.size.up(z, Mc.Img.size(y)))

def st.at.node(+r: U32, +u: U32, +n: Nat, +k: Nat, e: {img.up(n, r) == img.up(k, u) : U32}) ->
  {img.up(n, U32.inc(U32.sub(r, 1))) == img.up(k, u) : U32}:
  Equal.trans(U32, img.up(n, U32.inc(U32.sub(r, 1))), img.up(n, r), img.up(k, u),
    Equal.cong(U32, U32, z => img.up(n, z), U32.inc(U32.sub(r, 1)), r, st.u32.dec_inc(r)), e)

def st.go.at.up(t: Bk.Term, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +upto: U32, +acc: List<&2, Cr.Cir.Cell>, +k: Nat) ->
  {img.up(PG.Nsz(t, k), Mc.Img.Out.at(Mc.Img.go(t, ids, refs, upto, acc))) == img.up(k, upto) : U32}:
  match t:
    case Bk.Term.Var{_}:
      st.at.node(upto, upto, k, k, {==})
    case Bk.Term.Ref{_}:
      st.at.node(upto, upto, k, k, {==})
    case Bk.Term.Ann{+x, +y}:
      +oy = Mc.Img.go(y, ids, refs, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      st.at.node(Mc.Img.Out.at(ox), upto, PG.Nsz(x, PG.Nsz(y, k)), k,
        Equal.trans(U32, img.up(PG.Nsz(x, PG.Nsz(y, k)), Mc.Img.Out.at(ox)), img.up(PG.Nsz(y, k), Mc.Img.Out.at(oy)), img.up(k, upto),
          st.go.at.up(x, ids, refs, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy), PG.Nsz(y, k)), st.go.at.up(y, ids, refs, upto, acc, k)))
    case Bk.Term.Let{_, +x, +y}:
      +oy = Mc.Img.go(y, ids, refs, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      st.at.node(Mc.Img.Out.at(ox), upto, PG.Nsz(x, PG.Nsz(y, k)), k,
        Equal.trans(U32, img.up(PG.Nsz(x, PG.Nsz(y, k)), Mc.Img.Out.at(ox)), img.up(PG.Nsz(y, k), Mc.Img.Out.at(oy)), img.up(k, upto),
          st.go.at.up(x, ids, refs, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy), PG.Nsz(y, k)), st.go.at.up(y, ids, refs, upto, acc, k)))
    case Bk.Term.Typ{+x}:
      st.at.node(Mc.Img.Out.at(Mc.Img.go(x, ids, refs, upto, acc)), upto, PG.Nsz(x, k), k, st.go.at.up(x, ids, refs, upto, acc, k))
    case Bk.Term.Min{+x, +y}:
      +oy = Mc.Img.go(y, ids, refs, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      st.at.node(Mc.Img.Out.at(ox), upto, PG.Nsz(x, PG.Nsz(y, k)), k,
        Equal.trans(U32, img.up(PG.Nsz(x, PG.Nsz(y, k)), Mc.Img.Out.at(ox)), img.up(PG.Nsz(y, k), Mc.Img.Out.at(oy)), img.up(k, upto),
          st.go.at.up(x, ids, refs, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy), PG.Nsz(y, k)), st.go.at.up(y, ids, refs, upto, acc, k)))
    case Bk.Term.All{_, +x, +y}:
      +oy = Mc.Img.go(y, ids, refs, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      st.at.node(Mc.Img.Out.at(ox), upto, PG.Nsz(x, PG.Nsz(y, k)), k,
        Equal.trans(U32, img.up(PG.Nsz(x, PG.Nsz(y, k)), Mc.Img.Out.at(ox)), img.up(PG.Nsz(y, k), Mc.Img.Out.at(oy)), img.up(k, upto),
          st.go.at.up(x, ids, refs, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy), PG.Nsz(y, k)), st.go.at.up(y, ids, refs, upto, acc, k)))
    case Bk.Term.Lam{_, +x}:
      st.at.node(Mc.Img.Out.at(Mc.Img.go(x, ids, refs, upto, acc)), upto, PG.Nsz(x, k), k, st.go.at.up(x, ids, refs, upto, acc, k))
    case Bk.Term.App{_, +x, +y}:
      +oy = Mc.Img.go(y, ids, refs, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      st.at.node(Mc.Img.Out.at(ox), upto, PG.Nsz(x, PG.Nsz(y, k)), k,
        Equal.trans(U32, img.up(PG.Nsz(x, PG.Nsz(y, k)), Mc.Img.Out.at(ox)), img.up(PG.Nsz(y, k), Mc.Img.Out.at(oy)), img.up(k, upto),
          st.go.at.up(x, ids, refs, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy), PG.Nsz(y, k)), st.go.at.up(y, ids, refs, upto, acc, k)))
    case Bk.Term.Sig{_, +x, +y}:
      +oy = Mc.Img.go(y, ids, refs, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      st.at.node(Mc.Img.Out.at(ox), upto, PG.Nsz(x, PG.Nsz(y, k)), k,
        Equal.trans(U32, img.up(PG.Nsz(x, PG.Nsz(y, k)), Mc.Img.Out.at(ox)), img.up(PG.Nsz(y, k), Mc.Img.Out.at(oy)), img.up(k, upto),
          st.go.at.up(x, ids, refs, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy), PG.Nsz(y, k)), st.go.at.up(y, ids, refs, upto, acc, k)))
    case Bk.Term.Tup{_, +x, +y}:
      +oy = Mc.Img.go(y, ids, refs, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      st.at.node(Mc.Img.Out.at(ox), upto, PG.Nsz(x, PG.Nsz(y, k)), k,
        Equal.trans(U32, img.up(PG.Nsz(x, PG.Nsz(y, k)), Mc.Img.Out.at(ox)), img.up(PG.Nsz(y, k), Mc.Img.Out.at(oy)), img.up(k, upto),
          st.go.at.up(x, ids, refs, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy), PG.Nsz(y, k)), st.go.at.up(y, ids, refs, upto, acc, k)))
    case Bk.Term.Prj{+x}:
      st.at.node(Mc.Img.Out.at(Mc.Img.go(x, ids, refs, upto, acc)), upto, PG.Nsz(x, k), k, st.go.at.up(x, ids, refs, upto, acc, k))
    case Bk.Term.Enu{_}:
      st.at.node(upto, upto, k, k, {==})
    case Bk.Term.Lab{_}:
      st.at.node(upto, upto, k, k, {==})
    case Bk.Term.Mat{_, +x, +y}:
      +oy = Mc.Img.go(y, ids, refs, upto, acc)
      +ox = Mc.Img.go(x, ids, refs, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      st.at.node(Mc.Img.Out.at(ox), upto, PG.Nsz(x, PG.Nsz(y, k)), k,
        Equal.trans(U32, img.up(PG.Nsz(x, PG.Nsz(y, k)), Mc.Img.Out.at(ox)), img.up(PG.Nsz(y, k), Mc.Img.Out.at(oy)), img.up(k, upto),
          st.go.at.up(x, ids, refs, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy), PG.Nsz(y, k)), st.go.at.up(y, ids, refs, upto, acc, k)))
    case Bk.Term.Efq{}:
      st.at.node(upto, upto, k, k, {==})
    case Bk.Term.Eql{+x, +y, +z}:
      +oz = Mc.Img.go(z, ids, refs, upto, acc)
      +oy = Mc.Img.go(y, ids, refs, Mc.Img.Out.at(oz), Mc.Img.Out.cells(oz))
      +ox = Mc.Img.go(x, ids, refs, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      st.at.node(Mc.Img.Out.at(ox), upto, PG.Nsz(x, PG.Nsz(y, PG.Nsz(z, k))), k,
        Equal.trans(U32, img.up(PG.Nsz(x, PG.Nsz(y, PG.Nsz(z, k))), Mc.Img.Out.at(ox)),
          img.up(PG.Nsz(y, PG.Nsz(z, k)), Mc.Img.Out.at(oy)), img.up(k, upto),
          st.go.at.up(x, ids, refs, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy), PG.Nsz(y, PG.Nsz(z, k))),
          Equal.trans(U32, img.up(PG.Nsz(y, PG.Nsz(z, k)), Mc.Img.Out.at(oy)), img.up(PG.Nsz(z, k), Mc.Img.Out.at(oz)), img.up(k, upto),
            st.go.at.up(y, ids, refs, Mc.Img.Out.at(oz), Mc.Img.Out.cells(oz), PG.Nsz(z, k)), st.go.at.up(z, ids, refs, upto, acc, k))))
    case Bk.Term.Rfl{}:
      st.at.node(upto, upto, k, k, {==})
    case Bk.Term.Rwt{+x, +y, +z}:
      +oz = Mc.Img.go(z, ids, refs, upto, acc)
      +oy = Mc.Img.go(y, ids, refs, Mc.Img.Out.at(oz), Mc.Img.Out.cells(oz))
      +ox = Mc.Img.go(x, ids, refs, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      st.at.node(Mc.Img.Out.at(ox), upto, PG.Nsz(x, PG.Nsz(y, PG.Nsz(z, k))), k,
        Equal.trans(U32, img.up(PG.Nsz(x, PG.Nsz(y, PG.Nsz(z, k))), Mc.Img.Out.at(ox)),
          img.up(PG.Nsz(y, PG.Nsz(z, k)), Mc.Img.Out.at(oy)), img.up(k, upto),
          st.go.at.up(x, ids, refs, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy), PG.Nsz(y, PG.Nsz(z, k))),
          Equal.trans(U32, img.up(PG.Nsz(y, PG.Nsz(z, k)), Mc.Img.Out.at(oy)), img.up(PG.Nsz(z, k), Mc.Img.Out.at(oz)), img.up(k, upto),
            st.go.at.up(y, ids, refs, Mc.Img.Out.at(oz), Mc.Img.Out.cells(oz), PG.Nsz(z, k)), st.go.at.up(z, ids, refs, upto, acc, k))))

def st.body.at(+v: Bk.Term, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +at: U32, +acc: List<&2, Cr.Cir.Cell>) ->
  {Mc.Img.Out.at(Mc.Img.go(v, ids, refs, U32.add(at, Mc.Img.size(v)), acc)) == at : U32}:
  +r = Mc.Img.Out.at(Mc.Img.go(v, ids, refs, U32.add(at, Mc.Img.size(v)), acc))
  st.up.inj(PG.Nsz(v, 0n), r, at,
    Equal.trans(U32, img.up(PG.Nsz(v, 0n), r), U32.add(at, Mc.Img.size(v)), img.up(PG.Nsz(v, 0n), at),
      st.go.at.up(v, ids, refs, U32.add(at, Mc.Img.size(v)), acc, 0n), st.size.up(v, at)))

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

def st.lay.img(+ds: List<&2, Bk.Def>, +k: U32, +M: U32,
  +hk: {U32.to_nat(k) == List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)) : Nat},
  +hM: N.Le(1n+U32.to_nat(k), U32.to_nat(M))) ->
  st.Lay(Mc.Img.cells(ds), I.Cx.terms(ds), Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{}), I.Cx.terms(ds), k, 1):
  +l = List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds))
  st.load.lay(Mc.Img.cells(ds), I.Cx.terms(ds), 1, Cr.Cir.Cells.none{}, I.Cx.terms(ds), k, M, 0n, st.drop0(I.Cx.terms(ds)), {==},
    N.le_rw_r(Nat.add(U32.to_nat(1), l), 1n+l, 1n+U32.to_nat(k),
      Equal.cong(Nat, Nat, z => 1n+z, l, U32.to_nat(k), Equal.sym(Nat, U32.to_nat(k), l, hk)),
      {N.le_refl(1n+l) : N.Le(Nat.add(U32.to_nat(1), l), 1n+l)}),
    hM)

# Stage 3: table and fixed cells

def st.lay.tbl(xs: List<&2, Cr.Cir.Cell>, +ys: List<&2, Cr.Cir.Cell>, +ts: List<&2, Bk.Term>, +m: Cr.Cir.Cells,
  +img: List<&2, Bk.Term>, +im: U32, +at: U32,
  h: st.Lay(List.append(&2, Cr.Cir.Cell, xs, ys), ts, m, img, im, at)) ->
  {Hp.ImgOK.table(xs, m, at) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Cr.Cir.Cell{+f0, +f1, +a, +b, +d}, +rest}:
      (+ec, r1) = h
      (_, r2) = r1
      (_, r3) = r2
      +e2 = Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, m, at), a), U32.is_eq(a, a), True{},
        Equal.cong(Cr.Cir.Cell, Bool, cell => U32.is_eq(Cr.Cir.Cell.get(2n, cell), a),
          Cr.Cir.Cells.get(m, at), Cr.Cir.Cell{f0, f1, a, b, d}, ec), img.u32.eq_refl(a))
      +e3 = Equal.trans(Bool, U32.is_eq(Hp.Fd(3n, m, at), b), U32.is_eq(b, b), True{},
        Equal.cong(Cr.Cir.Cell, Bool, cell => U32.is_eq(Cr.Cir.Cell.get(3n, cell), b),
          Cr.Cir.Cells.get(m, at), Cr.Cir.Cell{f0, f1, a, b, d}, ec), img.u32.eq_refl(b))
      +e4 = Equal.trans(Bool, U32.is_eq(Hp.Fd(4n, m, at), d), U32.is_eq(d, d), True{},
        Equal.cong(Cr.Cir.Cell, Bool, cell => U32.is_eq(Cr.Cir.Cell.get(4n, cell), d),
          Cr.Cir.Cells.get(m, at), Cr.Cir.Cell{f0, f1, a, b, d}, ec), img.u32.eq_refl(d))
      img.bool.and4_i(U32.is_eq(Hp.Fd(2n, m, at), a), U32.is_eq(Hp.Fd(3n, m, at), b), U32.is_eq(Hp.Fd(4n, m, at), d),
        Hp.ImgOK.table(rest, m, U32.inc(at)), e2, e3, e4,
        st.lay.tbl(rest, ys, List.tail(&2, Bk.Term, ts), m, img, im, U32.inc(at), r3))

def st.cells.table(+ds: List<&2, Bk.Def>) ->
  {st.Drop(Cr.Cir.Cell, 271n, Mc.Img.cells(ds)) == List.append(&2, Cr.Cir.Cell, Mc.Img.table([]), st.Drop(Cr.Cir.Cell, 290n, Mc.Img.cells(ds))) :
    List<&2, Cr.Cir.Cell>}:
  {==}

def st.table(+ds: List<&2, Bk.Def>, +m: Cr.Cir.Cells, +im: U32,
  h: st.Lay(Mc.Img.cells(ds), I.Cx.terms(ds), m, I.Cx.terms(ds), im, 1)) ->
  {Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()) == True{} : Bool}:
  +ts = st.Drop(Bk.Term, 271n, I.Cx.terms(ds))
  +ys = st.Drop(Cr.Cir.Cell, 290n, Mc.Img.cells(ds))
  +r = st.lay.drop(271n, Mc.Img.cells(ds), I.Cx.terms(ds), m, I.Cx.terms(ds), im, 1, h)
  +r2 = {(%Equal.sym(List<&2, Cr.Cir.Cell>, st.Drop(Cr.Cir.Cell, 271n, Mc.Img.cells(ds)),
      List.append(&2, Cr.Cir.Cell, Mc.Img.table([]), ys), st.cells.table(ds)) :
    st.Lay(_, ts, m, I.Cx.terms(ds), im, Mc.I.table()); r) :
    st.Lay(List.append(&2, Cr.Cir.Cell, Mc.Img.table([]), ys), ts, m, I.Cx.terms(ds), im, Mc.I.table())}
  st.lay.tbl(Mc.Img.table([]), ys, ts, m, I.Cx.terms(ds), im, Mc.I.table(), r2)

# Node verification kit (shared by fixed cells and body terms)

def st.fd0(+m: Cr.Cir.Cells, +c: U32, +f0: U32, +f1: U32, +f2: U32, +f3: U32, +f4: U32,
  ec: {Cr.Cir.Cells.get(m, c) == Cr.Cir.Cell{f0, f1, f2, f3, f4} : Cr.Cir.Cell}) -> {Hp.Fd(0n, m, c) == f0 : U32}:
  Equal.cong(Cr.Cir.Cell, U32, cell => Cr.Cir.Cell.get(0n, cell), Cr.Cir.Cells.get(m, c), Cr.Cir.Cell{f0, f1, f2, f3, f4}, ec)

def st.fd2(+m: Cr.Cir.Cells, +c: U32, +f0: U32, +f1: U32, +f2: U32, +f3: U32, +f4: U32,
  ec: {Cr.Cir.Cells.get(m, c) == Cr.Cir.Cell{f0, f1, f2, f3, f4} : Cr.Cir.Cell}) -> {Hp.Fd(2n, m, c) == f2 : U32}:
  Equal.cong(Cr.Cir.Cell, U32, cell => Cr.Cir.Cell.get(2n, cell), Cr.Cir.Cells.get(m, c), Cr.Cir.Cell{f0, f1, f2, f3, f4}, ec)

def st.fd3(+m: Cr.Cir.Cells, +c: U32, +f0: U32, +f1: U32, +f2: U32, +f3: U32, +f4: U32,
  ec: {Cr.Cir.Cells.get(m, c) == Cr.Cir.Cell{f0, f1, f2, f3, f4} : Cr.Cir.Cell}) -> {Hp.Fd(3n, m, c) == f3 : U32}:
  Equal.cong(Cr.Cir.Cell, U32, cell => Cr.Cir.Cell.get(3n, cell), Cr.Cir.Cells.get(m, c), Cr.Cir.Cell{f0, f1, f2, f3, f4}, ec)

def st.fd4(+m: Cr.Cir.Cells, +c: U32, +f0: U32, +f1: U32, +f2: U32, +f3: U32, +f4: U32,
  ec: {Cr.Cir.Cells.get(m, c) == Cr.Cir.Cell{f0, f1, f2, f3, f4} : Cr.Cir.Cell}) -> {Hp.Fd(4n, m, c) == f4 : U32}:
  Equal.cong(Cr.Cir.Cell, U32, cell => Cr.Cir.Cell.get(4n, cell), Cr.Cir.Cells.get(m, c), Cr.Cir.Cell{f0, f1, f2, f3, f4}, ec)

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
    {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 57344), 13n))),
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
      Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
        Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), x) == True{} : Bool}) ->
  {Hp.ImgOK.within(Hp.V.cells(1n+f, m, c), x) == True{} : Bool}:
  %Equal.sym(U32, Hp.V.mask(m, c), mk, emk) :
    {Hp.ImgOK.in(x, c) && Hp.ImgOK.within(
      Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(_, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), x) == True{} : Bool}
  K.bool.and_i(Hp.ImgOK.in(x, c),
    Hp.ImgOK.within(
      Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), x),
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

def st.within.m6(f: Nat, +m: Cr.Cir.Cells, +c: U32, +c3: U32, +c4: U32, +x: Hp.Cx,
  +emk: {Hp.V.mask(m, c) == 6 : U32}, +e3: {Hp.Fd(3n, m, c) == c3 : U32}, +e4: {Hp.Fd(4n, m, c) == c4 : U32},
  +hin: {Hp.ImgOK.in(x, c) == True{} : Bool},
  w3: @+n: Nat -> {Hp.ImgOK.within(Hp.V.cells(n, m, c3), x) == True{} : Bool},
  w4: @+n: Nat -> {Hp.ImgOK.within(Hp.V.cells(n, m, c4), x) == True{} : Bool}) ->
  {Hp.ImgOK.within(Hp.V.cells(f, m, c), x) == True{} : Bool}:
  match f:
    case 0n:
      {==}
    case 1n+(+f2):
      +h3 = {(%Equal.sym(U32, Hp.Fd(3n, m, c), c3, e3) : {Hp.ImgOK.within(Hp.V.cells(f2, m, _), x) == True{} : Bool}; w3(f2)) :
        {Hp.ImgOK.within(Hp.V.cells(f2, m, Hp.Fd(3n, m, c)), x) == True{} : Bool}}
      +h4 = {(%Equal.sym(U32, Hp.Fd(4n, m, c), c4, e4) : {Hp.ImgOK.within(Hp.V.cells(f2, m, _), x) == True{} : Bool}; w4(f2)) :
        {Hp.ImgOK.within(Hp.V.cells(f2, m, Hp.Fd(4n, m, c)), x) == True{} : Bool}}
      +h4a = st.within.append(Hp.V.cells(f2, m, Hp.Fd(4n, m, c)), [], x, h4, {==})
      st.within.step(f2, m, c, x, 6, emk, hin,
        st.within.append(Hp.V.cells(f2, m, Hp.Fd(3n, m, c)), List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(4n, m, c)), []), x, h3, h4a))

def st.within.m7(f: Nat, +m: Cr.Cir.Cells, +c: U32, +c2: U32, +c3: U32, +c4: U32, +x: Hp.Cx,
  +emk: {Hp.V.mask(m, c) == 7 : U32}, +e2: {Hp.Fd(2n, m, c) == c2 : U32}, +e3: {Hp.Fd(3n, m, c) == c3 : U32}, +e4: {Hp.Fd(4n, m, c) == c4 : U32},
  +hin: {Hp.ImgOK.in(x, c) == True{} : Bool},
  w2: @+n: Nat -> {Hp.ImgOK.within(Hp.V.cells(n, m, c2), x) == True{} : Bool},
  w3: @+n: Nat -> {Hp.ImgOK.within(Hp.V.cells(n, m, c3), x) == True{} : Bool},
  w4: @+n: Nat -> {Hp.ImgOK.within(Hp.V.cells(n, m, c4), x) == True{} : Bool}) ->
  {Hp.ImgOK.within(Hp.V.cells(f, m, c), x) == True{} : Bool}:
  match f:
    case 0n:
      {==}
    case 1n+(+f2):
      +h2 = {(%Equal.sym(U32, Hp.Fd(2n, m, c), c2, e2) : {Hp.ImgOK.within(Hp.V.cells(f2, m, _), x) == True{} : Bool}; w2(f2)) :
        {Hp.ImgOK.within(Hp.V.cells(f2, m, Hp.Fd(2n, m, c)), x) == True{} : Bool}}
      +h3 = {(%Equal.sym(U32, Hp.Fd(3n, m, c), c3, e3) : {Hp.ImgOK.within(Hp.V.cells(f2, m, _), x) == True{} : Bool}; w3(f2)) :
        {Hp.ImgOK.within(Hp.V.cells(f2, m, Hp.Fd(3n, m, c)), x) == True{} : Bool}}
      +h4 = {(%Equal.sym(U32, Hp.Fd(4n, m, c), c4, e4) : {Hp.ImgOK.within(Hp.V.cells(f2, m, _), x) == True{} : Bool}; w4(f2)) :
        {Hp.ImgOK.within(Hp.V.cells(f2, m, Hp.Fd(4n, m, c)), x) == True{} : Bool}}
      +h4a = st.within.append(Hp.V.cells(f2, m, Hp.Fd(4n, m, c)), [], x, h4, {==})
      +h34 = st.within.append(Hp.V.cells(f2, m, Hp.Fd(3n, m, c)), List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(4n, m, c)), []), x, h3, h4a)
      st.within.step(f2, m, c, x, 7, emk, hin,
        st.within.append(Hp.V.cells(f2, m, Hp.Fd(2n, m, c)),
          List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(3n, m, c)), List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(4n, m, c)), [])), x, h2, h34))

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
    {Hp.V.all.static(Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(_, 4), Hp.Fd(4n, m, c), []))), m) == True{} : Bool}
  {==}

def st.ptrs.m1(+m: Cr.Cir.Cells, +c: U32, +c2: U32, +emk: {Hp.V.mask(m, c) == 1 : U32},
  +e2: {Hp.Fd(2n, m, c) == c2 : U32}, +hs2: {Hp.Fl(m, c2, 1024) == True{} : Bool}) ->
  {Hp.V.all.static(Hp.Ptrs(m, c), m) == True{} : Bool}:
  %Equal.sym(U32, Hp.V.mask(m, c), 1, emk) :
    {Hp.V.all.static(Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(_, 4), Hp.Fd(4n, m, c), []))), m) == True{} : Bool}
  %Equal.sym(U32, Hp.Fd(2n, m, c), c2, e2) : {Hp.Fl(m, _, 1024) && True{} == True{} : Bool}
  K.bool.and_i(Hp.Fl(m, c2, 1024), True{}, hs2, {==})

def st.ptrs.m3(+m: Cr.Cir.Cells, +c: U32, +c2: U32, +c3: U32, +emk: {Hp.V.mask(m, c) == 3 : U32},
  +e2: {Hp.Fd(2n, m, c) == c2 : U32}, +e3: {Hp.Fd(3n, m, c) == c3 : U32},
  +hs2: {Hp.Fl(m, c2, 1024) == True{} : Bool}, +hs3: {Hp.Fl(m, c3, 1024) == True{} : Bool}) ->
  {Hp.V.all.static(Hp.Ptrs(m, c), m) == True{} : Bool}:
  %Equal.sym(U32, Hp.V.mask(m, c), 3, emk) :
    {Hp.V.all.static(Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(_, 4), Hp.Fd(4n, m, c), []))), m) == True{} : Bool}
  %Equal.sym(U32, Hp.Fd(2n, m, c), c2, e2) : {Hp.Fl(m, _, 1024) && (Hp.Fl(m, Hp.Fd(3n, m, c), 1024) && True{}) == True{} : Bool}
  %Equal.sym(U32, Hp.Fd(3n, m, c), c3, e3) : {Hp.Fl(m, c2, 1024) && (Hp.Fl(m, _, 1024) && True{}) == True{} : Bool}
  K.bool.and_i(Hp.Fl(m, c2, 1024), Hp.Fl(m, c3, 1024) && True{}, hs2, K.bool.and_i(Hp.Fl(m, c3, 1024), True{}, hs3, {==}))

def st.ptrs.m6(+m: Cr.Cir.Cells, +c: U32, +c3: U32, +c4: U32, +emk: {Hp.V.mask(m, c) == 6 : U32},
  +e3: {Hp.Fd(3n, m, c) == c3 : U32}, +e4: {Hp.Fd(4n, m, c) == c4 : U32},
  +hs3: {Hp.Fl(m, c3, 1024) == True{} : Bool}, +hs4: {Hp.Fl(m, c4, 1024) == True{} : Bool}) ->
  {Hp.V.all.static(Hp.Ptrs(m, c), m) == True{} : Bool}:
  %Equal.sym(U32, Hp.V.mask(m, c), 6, emk) :
    {Hp.V.all.static(Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(_, 4), Hp.Fd(4n, m, c), []))), m) == True{} : Bool}
  %Equal.sym(U32, Hp.Fd(3n, m, c), c3, e3) : {Hp.Fl(m, _, 1024) && (Hp.Fl(m, Hp.Fd(4n, m, c), 1024) && True{}) == True{} : Bool}
  %Equal.sym(U32, Hp.Fd(4n, m, c), c4, e4) : {Hp.Fl(m, c3, 1024) && (Hp.Fl(m, _, 1024) && True{}) == True{} : Bool}
  K.bool.and_i(Hp.Fl(m, c3, 1024), Hp.Fl(m, c4, 1024) && True{}, hs3, K.bool.and_i(Hp.Fl(m, c4, 1024), True{}, hs4, {==}))

def st.ptrs.m7(+m: Cr.Cir.Cells, +c: U32, +c2: U32, +c3: U32, +c4: U32, +emk: {Hp.V.mask(m, c) == 7 : U32},
  +e2: {Hp.Fd(2n, m, c) == c2 : U32}, +e3: {Hp.Fd(3n, m, c) == c3 : U32}, +e4: {Hp.Fd(4n, m, c) == c4 : U32},
  +hs2: {Hp.Fl(m, c2, 1024) == True{} : Bool}, +hs3: {Hp.Fl(m, c3, 1024) == True{} : Bool}, +hs4: {Hp.Fl(m, c4, 1024) == True{} : Bool}) ->
  {Hp.V.all.static(Hp.Ptrs(m, c), m) == True{} : Bool}:
  %Equal.sym(U32, Hp.V.mask(m, c), 7, emk) :
    {Hp.V.all.static(Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(_, 4), Hp.Fd(4n, m, c), []))), m) == True{} : Bool}
  %Equal.sym(U32, Hp.Fd(2n, m, c), c2, e2) : {Hp.Fl(m, _, 1024) && (Hp.Fl(m, Hp.Fd(3n, m, c), 1024) && (Hp.Fl(m, Hp.Fd(4n, m, c), 1024) && True{})) == True{} : Bool}
  %Equal.sym(U32, Hp.Fd(3n, m, c), c3, e3) : {Hp.Fl(m, c2, 1024) && (Hp.Fl(m, _, 1024) && (Hp.Fl(m, Hp.Fd(4n, m, c), 1024) && True{})) == True{} : Bool}
  %Equal.sym(U32, Hp.Fd(4n, m, c), c4, e4) : {Hp.Fl(m, c2, 1024) && (Hp.Fl(m, c3, 1024) && (Hp.Fl(m, _, 1024) && True{})) == True{} : Bool}
  K.bool.and_i(Hp.Fl(m, c2, 1024), Hp.Fl(m, c3, 1024) && (Hp.Fl(m, c4, 1024) && True{}), hs2,
    K.bool.and_i(Hp.Fl(m, c3, 1024), Hp.Fl(m, c4, 1024) && True{}, hs3,
      K.bool.and_i(Hp.Fl(m, c4, 1024), True{}, hs4, {==})))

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
      U32.max(
        Bool.pick(U32, U32.is_zero(U32.and(_, 2)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
        Bool.pick(U32, U32.is_zero(U32.and(_, 4)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(4n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 4n)))))) == 0 : U32}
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
      U32.max(
        Bool.pick(U32, U32.is_zero(U32.and(_, 2)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
        Bool.pick(U32, U32.is_zero(U32.and(_, 4)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(4n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 4n)))))) == Mc.Img.down(fv2, b2) : U32}
  %Equal.sym(U32, U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 2n)), b2, eb) :
    {U32.max(Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), _), 0) == Mc.Img.down(fv2, b2) : U32}
  %Equal.sym(U32, Hp.Fv(m, Hp.Fd(2n, m, c)), fv2, ef) :
    {U32.max(Mc.Img.down(_, b2), 0) == Mc.Img.down(fv2, b2) : U32}
  st.u32.max0_r(Mc.Img.down(fv2, b2))

def st.fvkids.m3(+m: Cr.Cir.Cells, +c: U32, +tg: U32, +c2: U32, +c3: U32, +fv2: U32, +fv3: U32, +b3: U32,
  +etg: {Hp.Tg(m, c) == tg : U32}, +emk: {Hs.Tbl.mask(tg) == 3 : U32},
  +eb2: {U32.from_nat(Hs.Tbl.bind(tg, 2n)) == 0 : U32}, +eb3: {U32.from_nat(Hs.Tbl.bind(tg, 3n)) == b3 : U32},
  +e2: {Hp.Fd(2n, m, c) == c2 : U32}, +e3: {Hp.Fd(3n, m, c) == c3 : U32},
  +ef2: {Hp.Fv(m, c2) == fv2 : U32}, +ef3: {Hp.Fv(m, c3) == fv3 : U32}) ->
  {Hp.V.fv.kids(m, c) == U32.max(fv2, Mc.Img.down(fv3, b3)) : U32}:
  +e1 = Equal.trans(U32, Hs.Tbl.mask(Hp.Tg(m, c)), Hs.Tbl.mask(tg), 3,
    Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, c), tg, etg), emk)
  +eb2x = Equal.trans(U32, U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 2n)), U32.from_nat(Hs.Tbl.bind(tg, 2n)), 0,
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
      U32.max(
        Bool.pick(U32, U32.is_zero(U32.and(_, 2)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
        Bool.pick(U32, U32.is_zero(U32.and(_, 4)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(4n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 4n)))))) == U32.max(fv2, Mc.Img.down(fv3, b3)) : U32}
  %Equal.sym(U32, U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 2n)), 0, eb2x) :
    {U32.max(Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), _), U32.max(Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 3n))), 0)) == U32.max(fv2, Mc.Img.down(fv3, b3)) : U32}
  %Equal.sym(U32, U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 3n)), b3, eb3x) :
    {U32.max(Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), 0), U32.max(Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), _), 0)) == U32.max(fv2, Mc.Img.down(fv3, b3)) : U32}
  %Equal.sym(U32, Hp.Fv(m, Hp.Fd(2n, m, c)), fv2, ef2x) :
    {U32.max(Mc.Img.down(_, 0), U32.max(Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), b3), 0)) == U32.max(fv2, Mc.Img.down(fv3, b3)) : U32}
  %Equal.sym(U32, Hp.Fv(m, Hp.Fd(3n, m, c)), fv3, ef3x) :
    {U32.max(Mc.Img.down(fv2, 0), U32.max(Mc.Img.down(_, b3), 0)) == U32.max(fv2, Mc.Img.down(fv3, b3)) : U32}
  %Equal.sym(U32, Mc.Img.down(fv2, 0), fv2, st.img.down0(fv2)) :
    {U32.max(_, U32.max(Mc.Img.down(fv3, b3), 0)) == U32.max(fv2, Mc.Img.down(fv3, b3)) : U32}
  Equal.cong(U32, U32, z => U32.max(fv2, z), U32.max(Mc.Img.down(fv3, b3), 0), Mc.Img.down(fv3, b3), st.u32.max0_r(Mc.Img.down(fv3, b3)))

def st.fvkids.m6(+m: Cr.Cir.Cells, +c: U32, +tg: U32, +c3: U32, +c4: U32, +fv3: U32, +fv4: U32,
  +etg: {Hp.Tg(m, c) == tg : U32}, +emk: {Hs.Tbl.mask(tg) == 6 : U32},
  +eb3: {U32.from_nat(Hs.Tbl.bind(tg, 3n)) == 0 : U32}, +eb4: {U32.from_nat(Hs.Tbl.bind(tg, 4n)) == 0 : U32},
  +e3: {Hp.Fd(3n, m, c) == c3 : U32}, +e4: {Hp.Fd(4n, m, c) == c4 : U32},
  +ef3: {Hp.Fv(m, c3) == fv3 : U32}, +ef4: {Hp.Fv(m, c4) == fv4 : U32}) ->
  {Hp.V.fv.kids(m, c) == U32.max(fv3, fv4) : U32}:
  +e1 = Equal.trans(U32, Hs.Tbl.mask(Hp.Tg(m, c)), Hs.Tbl.mask(tg), 6,
    Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, c), tg, etg), emk)
  +eb3x = Equal.trans(U32, U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 3n)), U32.from_nat(Hs.Tbl.bind(tg, 3n)), 0,
    Equal.cong(U32, U32, z => U32.from_nat(Hs.Tbl.bind(z, 3n)), Hp.Tg(m, c), tg, etg), eb3)
  +eb4x = Equal.trans(U32, U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 4n)), U32.from_nat(Hs.Tbl.bind(tg, 4n)), 0,
    Equal.cong(U32, U32, z => U32.from_nat(Hs.Tbl.bind(z, 4n)), Hp.Tg(m, c), tg, etg), eb4)
  +ef3x = Equal.trans(U32, Hp.Fv(m, Hp.Fd(3n, m, c)), Hp.Fv(m, c3), fv3,
    Equal.cong(U32, U32, z => Hp.Fv(m, z), Hp.Fd(3n, m, c), c3, e3), ef3)
  +ef4x = Equal.trans(U32, Hp.Fv(m, Hp.Fd(4n, m, c)), Hp.Fv(m, c4), fv4,
    Equal.cong(U32, U32, z => Hp.Fv(m, z), Hp.Fd(4n, m, c), c4, e4), ef4)
  %Equal.sym(U32, Hs.Tbl.mask(Hp.Tg(m, c)), 6, e1) :
    {U32.max(
      Bool.pick(U32, U32.is_zero(U32.and(_, 1)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
      U32.max(
        Bool.pick(U32, U32.is_zero(U32.and(_, 2)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
        Bool.pick(U32, U32.is_zero(U32.and(_, 4)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(4n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 4n)))))) == U32.max(fv3, fv4) : U32}
  %Equal.sym(U32, U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 3n)), 0, eb3x) :
    {U32.max(0, U32.max(Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), _), Mc.Img.down(Hp.Fv(m, Hp.Fd(4n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == U32.max(fv3, fv4) : U32}
  %Equal.sym(U32, U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 4n)), 0, eb4x) :
    {U32.max(0, U32.max(Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), 0), Mc.Img.down(Hp.Fv(m, Hp.Fd(4n, m, c)), _))) == U32.max(fv3, fv4) : U32}
  %Equal.sym(U32, Hp.Fv(m, Hp.Fd(3n, m, c)), fv3, ef3x) :
    {U32.max(0, U32.max(Mc.Img.down(_, 0), Mc.Img.down(Hp.Fv(m, Hp.Fd(4n, m, c)), 0))) == U32.max(fv3, fv4) : U32}
  %Equal.sym(U32, Hp.Fv(m, Hp.Fd(4n, m, c)), fv4, ef4x) :
    {U32.max(0, U32.max(Mc.Img.down(fv3, 0), Mc.Img.down(_, 0))) == U32.max(fv3, fv4) : U32}
  %Equal.sym(U32, Mc.Img.down(fv3, 0), fv3, st.img.down0(fv3)) :
    {U32.max(0, U32.max(_, Mc.Img.down(fv4, 0))) == U32.max(fv3, fv4) : U32}
  %Equal.sym(U32, Mc.Img.down(fv4, 0), fv4, st.img.down0(fv4)) :
    {U32.max(0, U32.max(fv3, _)) == U32.max(fv3, fv4) : U32}
  st.u32.max0_l(U32.max(fv3, fv4))

def st.fvkids.m7(+m: Cr.Cir.Cells, +c: U32, +tg: U32, +c2: U32, +c3: U32, +c4: U32, +fv2: U32, +fv3: U32, +fv4: U32, +b3: U32,
  +etg: {Hp.Tg(m, c) == tg : U32}, +emk: {Hs.Tbl.mask(tg) == 7 : U32},
  +eb2: {U32.from_nat(Hs.Tbl.bind(tg, 2n)) == 0 : U32}, +eb3: {U32.from_nat(Hs.Tbl.bind(tg, 3n)) == b3 : U32}, +eb4: {U32.from_nat(Hs.Tbl.bind(tg, 4n)) == 0 : U32},
  +e2: {Hp.Fd(2n, m, c) == c2 : U32}, +e3: {Hp.Fd(3n, m, c) == c3 : U32}, +e4: {Hp.Fd(4n, m, c) == c4 : U32},
  +ef2: {Hp.Fv(m, c2) == fv2 : U32}, +ef3: {Hp.Fv(m, c3) == fv3 : U32}, +ef4: {Hp.Fv(m, c4) == fv4 : U32}) ->
  {Hp.V.fv.kids(m, c) == U32.max(fv2, U32.max(Mc.Img.down(fv3, b3), fv4)) : U32}:
  +e1 = Equal.trans(U32, Hs.Tbl.mask(Hp.Tg(m, c)), Hs.Tbl.mask(tg), 7,
    Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, c), tg, etg), emk)
  +eb2x = Equal.trans(U32, U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 2n)), U32.from_nat(Hs.Tbl.bind(tg, 2n)), 0,
    Equal.cong(U32, U32, z => U32.from_nat(Hs.Tbl.bind(z, 2n)), Hp.Tg(m, c), tg, etg), eb2)
  +eb3x = Equal.trans(U32, U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 3n)), U32.from_nat(Hs.Tbl.bind(tg, 3n)), b3,
    Equal.cong(U32, U32, z => U32.from_nat(Hs.Tbl.bind(z, 3n)), Hp.Tg(m, c), tg, etg), eb3)
  +eb4x = Equal.trans(U32, U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 4n)), U32.from_nat(Hs.Tbl.bind(tg, 4n)), 0,
    Equal.cong(U32, U32, z => U32.from_nat(Hs.Tbl.bind(z, 4n)), Hp.Tg(m, c), tg, etg), eb4)
  +ef2x = Equal.trans(U32, Hp.Fv(m, Hp.Fd(2n, m, c)), Hp.Fv(m, c2), fv2,
    Equal.cong(U32, U32, z => Hp.Fv(m, z), Hp.Fd(2n, m, c), c2, e2), ef2)
  +ef3x = Equal.trans(U32, Hp.Fv(m, Hp.Fd(3n, m, c)), Hp.Fv(m, c3), fv3,
    Equal.cong(U32, U32, z => Hp.Fv(m, z), Hp.Fd(3n, m, c), c3, e3), ef3)
  +ef4x = Equal.trans(U32, Hp.Fv(m, Hp.Fd(4n, m, c)), Hp.Fv(m, c4), fv4,
    Equal.cong(U32, U32, z => Hp.Fv(m, z), Hp.Fd(4n, m, c), c4, e4), ef4)
  %Equal.sym(U32, Hs.Tbl.mask(Hp.Tg(m, c)), 7, e1) :
    {U32.max(
      Bool.pick(U32, U32.is_zero(U32.and(_, 1)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
      U32.max(
        Bool.pick(U32, U32.is_zero(U32.and(_, 2)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
        Bool.pick(U32, U32.is_zero(U32.and(_, 4)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(4n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 4n)))))) == U32.max(fv2, U32.max(Mc.Img.down(fv3, b3), fv4)) : U32}
  %Equal.sym(U32, U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 2n)), 0, eb2x) :
    {U32.max(Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), _), U32.max(Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 3n))), Mc.Img.down(Hp.Fv(m, Hp.Fd(4n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == U32.max(fv2, U32.max(Mc.Img.down(fv3, b3), fv4)) : U32}
  %Equal.sym(U32, U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 3n)), b3, eb3x) :
    {U32.max(Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), 0), U32.max(Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), _), Mc.Img.down(Hp.Fv(m, Hp.Fd(4n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == U32.max(fv2, U32.max(Mc.Img.down(fv3, b3), fv4)) : U32}
  %Equal.sym(U32, U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 4n)), 0, eb4x) :
    {U32.max(Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), 0), U32.max(Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), b3), Mc.Img.down(Hp.Fv(m, Hp.Fd(4n, m, c)), _))) == U32.max(fv2, U32.max(Mc.Img.down(fv3, b3), fv4)) : U32}
  %Equal.sym(U32, Hp.Fv(m, Hp.Fd(2n, m, c)), fv2, ef2x) :
    {U32.max(Mc.Img.down(_, 0), U32.max(Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), b3), Mc.Img.down(Hp.Fv(m, Hp.Fd(4n, m, c)), 0))) == U32.max(fv2, U32.max(Mc.Img.down(fv3, b3), fv4)) : U32}
  %Equal.sym(U32, Hp.Fv(m, Hp.Fd(3n, m, c)), fv3, ef3x) :
    {U32.max(Mc.Img.down(fv2, 0), U32.max(Mc.Img.down(_, b3), Mc.Img.down(Hp.Fv(m, Hp.Fd(4n, m, c)), 0))) == U32.max(fv2, U32.max(Mc.Img.down(fv3, b3), fv4)) : U32}
  %Equal.sym(U32, Hp.Fv(m, Hp.Fd(4n, m, c)), fv4, ef4x) :
    {U32.max(Mc.Img.down(fv2, 0), U32.max(Mc.Img.down(fv3, b3), Mc.Img.down(_, 0))) == U32.max(fv2, U32.max(Mc.Img.down(fv3, b3), fv4)) : U32}
  %Equal.sym(U32, Mc.Img.down(fv2, 0), fv2, st.img.down0(fv2)) :
    {U32.max(_, U32.max(Mc.Img.down(fv3, b3), Mc.Img.down(fv4, 0))) == U32.max(fv2, U32.max(Mc.Img.down(fv3, b3), fv4)) : U32}
  Equal.cong(U32, U32, z => U32.max(fv2, U32.max(Mc.Img.down(fv3, b3), z)), Mc.Img.down(fv4, 0), fv4, st.img.down0(fv4))

def st.vchk.mk(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hnb: {Hp.Fl(m, c, 4096) == False{} : Bool},
  +hdt: {Hp.Fl(m, c, 512) == El.Term.is_data(t) : Bool},
  +hvl: {Bool.or(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(Hp.Cx.ds(x), t, False{})) == True{} : Bool},
  +hqk: {Hp.V.q.ok(Hp.Qn(m, c), t) == True{} : Bool},
  +hlf: {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t) == True{} : Bool},
  +hfv: {Hp.V.fv.ok(m, c) == True{} : Bool},
  +hst: {Hp.V.st.ok(m, c) == True{} : Bool}) -> {Hp.V.chk(x, m, c, d, t) == True{} : Bool}:
  +p1 = K.bool.not_f(Hp.Fl(m, c, 4096), hnb)
  +p2 = Equal.trans(Bool, Hp.V.beq(Hp.Fl(m, c, 512), El.Term.is_data(t)), Hp.V.beq(El.Term.is_data(t), El.Term.is_data(t)), True{},
    Equal.cong(Bool, Bool, b => Hp.V.beq(b, El.Term.is_data(t)), Hp.Fl(m, c, 512), El.Term.is_data(t), hdt),
    img.bool.beq_refl(El.Term.is_data(t)))
  +a4 = img.bool.and4_i(Bool.not(Hp.Fl(m, c, 4096)), Hp.V.beq(Hp.Fl(m, c, 512), El.Term.is_data(t)),
    Bool.or(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(Hp.Cx.ds(x), t, False{})), Hp.V.q.ok(Hp.Qn(m, c), t), p1, p2, hvl, hqk)
  img.bool.and4_i(
    Bool.and(Bool.and(Bool.and(Bool.not(Hp.Fl(m, c, 4096)), Hp.V.beq(Hp.Fl(m, c, 512), El.Term.is_data(t))),
      Bool.or(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(Hp.Cx.ds(x), t, False{}))), Hp.V.q.ok(Hp.Qn(m, c), t)),
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t), Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c),
    a4, hlf, hfv, hst)

def st.vtm.mk(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hnz: {U32.is_zero(c) == False{} : Bool},
  +eb: {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
    e => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e)) == Some{t} : Maybe<&2, Bk.Term>},
  +hchk: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  %Equal.sym(Bool, U32.is_zero(c), False{}, hnz) :
    {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
      e => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e)), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Maybe<&2, Bk.Term>,
    Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
      e => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e)),
    Some{t}, eb) :
    {Hp.V.keep(False{}, _, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  Equal.cong(Bool, Maybe<&2, Bk.Term>, b => Bool.pick(Maybe<&2, Bk.Term>, b, Some{t}, None{}),
    Hp.V.chk(x, m, c, d, t), True{}, hchk)

def st.vis.of(+r: Maybe<&2, Bk.Term>, +t: Bk.Term, +e: {r == Some{t} : Maybe<&2, Bk.Term>}) -> {Hp.V.is(r, t) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Bk.Term>, r, Some{t}, e) : {Hp.V.is(_, t) == True{} : Bool}
  C.term.is_eq_refl(t)

# Fixed cells: 10 labels, 4 constant pairs, ref_main

def st.fixed.lab.tm(+g: Nat, +ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells, +i: U32, +nm: List<&2, Word(8n)>,
  +ec: {Cr.Cir.Cells.get(m, Mc.I.lab(i)) == Cr.Cir.Cell{1549, 0, i, 0, 0} : Cr.Cir.Cell},
  +ev: {Hp.V.name(Mc.Img.known(Mc.Img.names.defs(ds)), i) == Some{nm} : Maybe<&2, List<&2, Word(8n)>>},
  +ei: {Mc.Img.id(Mc.Img.known(Mc.Img.names.defs(ds)), nm, 0) == i : U32},
  +hnz: {U32.is_zero(Mc.I.lab(i)) == False{} : Bool}) ->
  {Hp.V.tm(1n+g, I.Cx.of(ds, k, first), m, Mc.I.lab(i), 0n) == Some{Bk.Term.Lab{nm}} : Maybe<&2, Bk.Term>}:
  +x = I.Cx.of(ds, k, first)
  +c = Mc.I.lab(i)
  +e0 = st.fd0(m, c, 1549, 0, i, 0, 0, ec)
  +e2 = st.fd2(m, c, 1549, 0, i, 0, 0, ec)
  +etg = st.tg_of(m, c, 13, 0, 1536, 0, e0, {==})
  +efv = st.fv_of(m, c, 13, 0, 1536, 0, e0, {==})
  +hnb = st.fl_of(m, c, 13, 0, 1536, 0, 4096, e0, {==}, {==})
  +hdt = st.fl_of(m, c, 13, 0, 1536, 0, 512, e0, {==}, {==})
  +hvl = Equal.trans(Bool, Bool.or(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(ds, Bk.Term.Lab{nm}, False{})),
    Bool.or(Bool.not(False{}), True{}), True{},
    Equal.cong(Bool, Bool, b => Bool.or(Bool.not(b), True{}), Hp.Fl(m, c, 256), False{}, st.fl_of(m, c, 13, 0, 1536, 0, 256, e0, {==}, {==})), {==})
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
      e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), e)),
    Hp.V.lab(Hp.V.name(Mc.Img.known(Mc.Img.names.defs(ds)), Hp.Fd(2n, m, c))), Some{Bk.Term.Lab{nm}},
    Equal.cong(U32, Maybe<&2, Bk.Term>, tg => Hp.V.build(U32.to_nat(tg), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
      e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), e)),
      Hp.Tg(m, c), 13, etg),
    Equal.trans(Maybe<&2, Bk.Term>, Hp.V.lab(Hp.V.name(Mc.Img.known(Mc.Img.names.defs(ds)), Hp.Fd(2n, m, c))),
      Hp.V.lab(Hp.V.name(Mc.Img.known(Mc.Img.names.defs(ds)), i)), Some{Bk.Term.Lab{nm}},
      Equal.cong(U32, Maybe<&2, Bk.Term>, z => Hp.V.lab(Hp.V.name(Mc.Img.known(Mc.Img.names.defs(ds)), z)), Hp.Fd(2n, m, c), i, e2),
      Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Maybe<&2, Bk.Term>, r => Hp.V.lab(r),
        Hp.V.name(Mc.Img.known(Mc.Img.names.defs(ds)), i), Some{nm}, ev)))
  st.vtm.mk(g, x, m, c, 0n, Bk.Term.Lab{nm}, hnz, eb,
    st.vchk.mk(x, m, c, 0n, Bk.Term.Lab{nm}, hnb, hdt, hvl, {==}, hlf, hfv, hst))

def st.fixed.lab(+g: Nat, +ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells, +i: U32, +nm: List<&2, Word(8n)>,
  +ec: {Cr.Cir.Cells.get(m, Mc.I.lab(i)) == Cr.Cir.Cell{1549, 0, i, 0, 0} : Cr.Cir.Cell},
  +ev: {Hp.V.name(Mc.Img.known(Mc.Img.names.defs(ds)), i) == Some{nm} : Maybe<&2, List<&2, Word(8n)>>},
  +ei: {Mc.Img.id(Mc.Img.known(Mc.Img.names.defs(ds)), nm, 0) == i : U32},
  +ein: {Hp.ImgOK.in(I.Cx.of(ds, k, first), Mc.I.lab(i)) == True{} : Bool},
  +hnz: {U32.is_zero(Mc.I.lab(i)) == False{} : Bool}) ->
  {Hp.ImgOK.lab(1n+g, I.Cx.of(ds, k, first), m, i, nm) == True{} : Bool}:
  +x = I.Cx.of(ds, k, first)
  +c = Mc.I.lab(i)
  +e0 = st.fd0(m, c, 1549, 0, i, 0, 0, ec)
  +e2 = st.fd2(m, c, 1549, 0, i, 0, 0, ec)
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
  +ec: {Cr.Cir.Cells.get(m, c) == Cr.Cir.Cell{1866, 0, Mc.I.lab(ia), Mc.I.lab(ib), 0} : Cr.Cir.Cell},
  +eca: {Cr.Cir.Cells.get(m, Mc.I.lab(ia)) == Cr.Cir.Cell{1549, 0, ia, 0, 0} : Cr.Cir.Cell},
  +ecb: {Cr.Cir.Cells.get(m, Mc.I.lab(ib)) == Cr.Cir.Cell{1549, 0, ib, 0, 0} : Cr.Cir.Cell},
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
  +e0 = st.fd0(m, c, 1866, 0, ca, cb, 0, ec)
  +e2 = st.fd2(m, c, 1866, 0, ca, cb, 0, ec)
  +e3 = st.fd3(m, c, 1866, 0, ca, cb, 0, ec)
  +e0a = st.fd0(m, ca, 1549, 0, ia, 0, 0, eca)
  +e0b = st.fd0(m, cb, 1549, 0, ib, 0, 0, ecb)
  +etg = st.tg_of(m, c, 10, 1, 1792, 0, e0, {==})
  +eqn = st.qn_of(m, c, 10, 1, 1792, 0, e0, {==})
  +efv = st.fv_of(m, c, 10, 1, 1792, 0, e0, {==})
  +hnb = st.fl_of(m, c, 10, 1, 1792, 0, 4096, e0, {==}, {==})
  +hdt = st.fl_of(m, c, 10, 1, 1792, 0, 512, e0, {==}, {==})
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
      e => Hp.V.tm(1n+g, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+g, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(1n+g, x, m, Hp.Fd(4n, m, c), e)),
    Hp.V.mk2(a => b => Bk.Term.Tup{Hp.V.quan(Hp.Qn(m, c)), a, b}, Hp.V.tm(1n+g, x, m, Hp.Fd(2n, m, c), 0n), Hp.V.tm(1n+g, x, m, Hp.Fd(3n, m, c), 0n)),
    Some{t},
    Equal.cong(U32, Maybe<&2, Bk.Term>, tg => Hp.V.build(U32.to_nat(tg), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
      e => Hp.V.tm(1n+g, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+g, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(1n+g, x, m, Hp.Fd(4n, m, c), e)),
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
  +hfv = st.fvok.nz(m, c, 10, 0, etg, {==}, efv, st.fvkids.m3(m, c, 10, ca, cb, 0, 0, 0, etg, {==}, {==}, {==}, e2, e3, efva, efvb))
  +hst = st.stok.nz(m, c, 10, etg, {==}, st.ptrs.m3(m, c, ca, cb, emk, e2, e3, hsta, hstb))
  +etm = st.vtm.mk(1n+g, x, m, c, 0n, t, hnzc, eb, st.vchk.mk(x, m, c, 0n, t, hnb, hdt, hvl, hqk, {==}, hfv, hst))
  img.bool.and3_i(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(2n+g, x, m, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(2n+g, m, c), x),
    st.fl_of(m, c, 10, 1, 1792, 0, 1024, e0, {==}, {==}),
    st.vis.of(Hp.V.tm(2n+g, x, m, c, 0n), t, etm),
    st.within.m3(2n+g, m, c, ca, cb, x, emk, e2, e3, einc,
      n => st.within.m0(n, m, ca, x, emka, eina),
      n => st.within.m0(n, m, cb, x, emkb, einb)))

def st.fixed.main(+g: Nat, +ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells,
  +h290: N.Le(290n, U32.to_nat(k)),
  +ec: {Cr.Cir.Cells.get(m, Mc.I.ref_main()) == Cr.Cir.Cell{1025, 0, Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), Pg.Program.name.main()), 10, 0} : Cr.Cir.Cell}) ->
  {Hp.ImgOK.at(1n+g, I.Cx.of(ds, k, first), m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}) == True{} : Bool}:
  +x = I.Cx.of(ds, k, first)
  +c = Mc.I.ref_main()
  +rm = Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), Pg.Program.name.main())
  +t = {Bk.Term.Ref{Pg.Program.name.main()} : Bk.Term}
  +e0 = st.fd0(m, c, 1025, 0, rm, 10, 0, ec)
  +e2 = st.fd2(m, c, 1025, 0, rm, 10, 0, ec)
  +etg = st.tg_of(m, c, 1, 0, 1024, 0, e0, {==})
  +efv = st.fv_of(m, c, 1, 0, 1024, 0, e0, {==})
  +hnb = st.fl_of(m, c, 1, 0, 1024, 0, 4096, e0, {==}, {==})
  +hdt = st.fl_of(m, c, 1, 0, 1024, 0, 512, e0, {==}, {==})
  +hvl = K.bool.or_l(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(ds, t, False{}),
    K.bool.not_f(Hp.Fl(m, c, 256), st.fl_of(m, c, 1, 0, 1024, 0, 256, e0, {==}, {==})))
  +emk = st.mask_of(m, c, 1, etg, hnb)
  +hlf = img.u32.eq_of(Hp.Fd(2n, m, c), rm, e2)
  +hfv = st.fvok.nz(m, c, 1, 0, etg, {==}, efv, st.fvkids.m0(m, c, 1, etg, {==}))
  +hst = st.stok.nz(m, c, 1, etg, {==}, st.ptrs.m0(m, c, emk))
  +hle = st.le.to(15, k, N.le_trans(15n, 290n, U32.to_nat(k), Unit{}, h290))
  +eb = Equal.trans(Maybe<&2, Bk.Term>,
    Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
      e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), e)),
    Hp.V.ref(U32.is_le(15, k), Some{t}), Some{t},
    Equal.cong(U32, Maybe<&2, Bk.Term>, tg => Hp.V.build(U32.to_nat(tg), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
      e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), e)),
      Hp.Tg(m, c), 1, etg),
    Equal.cong(Bool, Maybe<&2, Bk.Term>, b => Hp.V.ref(b, Some{t}), U32.is_le(15, k), True{}, hle))
  +etm = st.vtm.mk(g, x, m, c, 0n, t, {==}, eb, st.vchk.mk(x, m, c, 0n, t, hnb, hdt, hvl, {==}, hlf, hfv, hst))
  img.bool.and3_i(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(1n+g, x, m, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(1n+g, m, c), x),
    st.fl_of(m, c, 1, 0, 1024, 0, 1024, e0, {==}, {==}),
    st.vis.of(Hp.V.tm(1n+g, x, m, c, 0n), t, etm),
    st.within.m0(1n+g, m, c, x, emk, {==}))

def st.fixed.go(+g2: Nat, +ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells,
  +h290: N.Le(290n, U32.to_nat(k)),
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
  (+c15, _) = r14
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
  +f11 = st.fixed.pair(g2, ds, k, first, m, Mc.I.nil(), Mc.N.nil(), Mc.N.unit(), Pg.Program.name.nil(), Pg.Program.name.unit(),
    c11, c2, c1, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
  +f12 = st.fixed.pair(g2, ds, k, first, m, Mc.I.true(), Mc.N.true(), Mc.N.unit(), Pg.Program.name.true(), Pg.Program.name.unit(),
    c12, c6, c1, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
  +f13 = st.fixed.pair(g2, ds, k, first, m, Mc.I.false(), Mc.N.false(), Mc.N.unit(), Pg.Program.name.false(), Pg.Program.name.unit(),
    c13, c7, c1, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
  +f14 = st.fixed.pair(g2, ds, k, first, m, Mc.I.wnil(), Mc.N.wnil(), Mc.N.unit(), Pg.Program.name.wnil(), Pg.Program.name.unit(),
    c14, c4, c1, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
  +f15 = st.fixed.main(1n+g2, ds, k, first, m, h290, c15)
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
  +q2 = K.bool.and_i(p1, Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()), f1, f2)
  +q3 = K.bool.and_i(p2, Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()), q2, f3)
  +q4 = K.bool.and_i(p3, Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()), q3, f4)
  +q5 = K.bool.and_i(p4, Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()), q4, f5)
  +q6 = K.bool.and_i(p5, Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()), q5, f6)
  +q7 = K.bool.and_i(p6, Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()), q6, f7)
  +q8 = K.bool.and_i(p7, Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), q7, f8)
  +q9 = K.bool.and_i(p8, Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), q8, f9)
  +q10 = K.bool.and_i(p9, Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), q9, f10)
  +q11 = K.bool.and_i(p10, Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])), q10, f11)
  +q12 = K.bool.and_i(p11, Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})), q11, f12)
  +q13 = K.bool.and_i(p12, Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})), q12, f13)
  +q14 = K.bool.and_i(p13, Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), q13, f14)
  K.bool.and_i(p14, Hp.ImgOK.at(g, x, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), q14, f15)

def st.fixed(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells,
  +h290: N.Le(290n, U32.to_nat(k)),
  lay: st.Lay(Mc.Img.cells(ds), I.Cx.terms(ds), m, I.Cx.terms(ds), k, 1)) ->
  {Hp.ImgOK.fixed(U32.to_nat(k), I.Cx.of(ds, k, first), m) == True{} : Bool}:
  +e2 = img.nat.add_sub(U32.to_nat(k), 2n, N.le_trans(2n, 290n, U32.to_nat(k), Unit{}, h290))
  %e2 : {Hp.ImgOK.fixed(_, I.Cx.of(ds, k, first), m) == True{} : Bool}
  st.fixed.go(Nat.sub(U32.to_nat(k), 2n), ds, k, first, m, h290, lay)

# Stage 4: tries (refs, ids), name lookup (nm.find), name membership and length bound

def st.tr.bit.side.same(b: Bool, t: Mc.Img.Trie, c: Mc.Img.Trie) ->
  {Mc.Img.trie.bit(b, Mc.Img.trie.side(b, t, c)) == c : Mc.Img.Trie}:
  match b t:
    case False{} Mc.Img.Trie.none{}:
      {==}
    case False{} Mc.Img.Trie.node{v, z, o}:
      {==}
    case True{} Mc.Img.Trie.none{}:
      {==}
    case True{} Mc.Img.Trie.node{v, z, o}:
      {==}

def st.tr.bit.side.other(b: Bool, b2: Bool, t: Mc.Img.Trie, c: Mc.Img.Trie, ne: {b == b2 : Bool} -> Empty) ->
  {Mc.Img.trie.bit(b2, Mc.Img.trie.side(b, t, c)) == Mc.Img.trie.bit(b2, t) : Mc.Img.Trie}:
  match b b2:
    case False{} False{}:
      Empty.absurd({Mc.Img.trie.bit(False{}, Mc.Img.trie.side(False{}, t, c)) == Mc.Img.trie.bit(False{}, t) : Mc.Img.Trie}, ne({==}))
    case False{} True{}:
      match t:
        case Mc.Img.Trie.none{}:
          {==}
        case Mc.Img.Trie.node{v, z, o}:
          {==}
    case True{} False{}:
      match t:
        case Mc.Img.Trie.none{}:
          {==}
        case Mc.Img.Trie.node{v, z, o}:
          {==}
    case True{} True{}:
      Empty.absurd({Mc.Img.trie.bit(True{}, Mc.Img.trie.side(True{}, t, c)) == Mc.Img.trie.bit(True{}, t) : Mc.Img.Trie}, ne({==}))

def st.tr.side.v(b: Bool, t: Mc.Img.Trie, c: Mc.Img.Trie) ->
  {Mc.Img.trie.v(Mc.Img.trie.side(b, t, c)) == Mc.Img.trie.v(t) : Maybe<&2, U32>}:
  match b t:
    case False{} Mc.Img.Trie.none{}:
      {==}
    case False{} Mc.Img.Trie.node{v, z, o}:
      {==}
    case True{} Mc.Img.Trie.none{}:
      {==}
    case True{} Mc.Img.Trie.node{v, z, o}:
      {==}

def st.tr.bit.set(b: Bool, t: Mc.Img.Trie, v: U32) ->
  {Mc.Img.trie.bit(b, Mc.Img.trie.set(t, v)) == Mc.Img.trie.bit(b, t) : Mc.Img.Trie}:
  match b t:
    case False{} Mc.Img.Trie.none{}:
      {==}
    case False{} Mc.Img.Trie.node{v0, z, o}:
      {==}
    case True{} Mc.Img.Trie.none{}:
      {==}
    case True{} Mc.Img.Trie.node{v0, z, o}:
      {==}

def st.tr.with.v.succ(+n: Nat, +w: Word(1n+n), +t: Mc.Img.Trie, +s: Mc.Img.Trie) ->
  {Mc.Img.trie.v(Mc.Img.trie.with(1n+n, w, t, s)) == Mc.Img.trie.v(t) : Maybe<&2, U32>}:
  match w:
    case WCon{+b, +r}:
      st.tr.side.v(b, t, Mc.Img.trie.with(n, r, Mc.Img.trie.bit(b, t), s))

def st.tr.at.with.same(+n: Nat, +w: Word(n), +t: Mc.Img.Trie, +s: Mc.Img.Trie) ->
  {Mc.Img.trie.at(n, w, Mc.Img.trie.with(n, w, t, s)) == s : Mc.Img.Trie}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case Succ{+p}:
      match w:
        case WCon{+b, +r}:
          Equal.trans(Mc.Img.Trie,
            Mc.Img.trie.at(p, r, Mc.Img.trie.bit(b, Mc.Img.trie.side(b, t, Mc.Img.trie.with(p, r, Mc.Img.trie.bit(b, t), s)))),
            Mc.Img.trie.at(p, r, Mc.Img.trie.with(p, r, Mc.Img.trie.bit(b, t), s)), s,
            Equal.cong(Mc.Img.Trie, Mc.Img.Trie, z => Mc.Img.trie.at(p, r, z),
              Mc.Img.trie.bit(b, Mc.Img.trie.side(b, t, Mc.Img.trie.with(p, r, Mc.Img.trie.bit(b, t), s))),
              Mc.Img.trie.with(p, r, Mc.Img.trie.bit(b, t), s), st.tr.bit.side.same(b, t, Mc.Img.trie.with(p, r, Mc.Img.trie.bit(b, t), s))),
            st.tr.at.with.same(p, r, Mc.Img.trie.bit(b, t), s))

def st.tr.at.set.succ(+n: Nat, +w: Word(1n+n), +t: Mc.Img.Trie, +v: U32) ->
  {Mc.Img.trie.at(1n+n, w, Mc.Img.trie.set(t, v)) == Mc.Img.trie.at(1n+n, w, t) : Mc.Img.Trie}:
  match w:
    case WCon{+b, +r}:
      Equal.cong(Mc.Img.Trie, Mc.Img.Trie, z => Mc.Img.trie.at(n, r, z),
        Mc.Img.trie.bit(b, Mc.Img.trie.set(t, v)), Mc.Img.trie.bit(b, t), st.tr.bit.set(b, t, v))

def st.tr.set.v(t: Mc.Img.Trie, v: U32) ->
  {Mc.Img.trie.v(Mc.Img.trie.set(t, v)) == Some{v} : Maybe<&2, U32>}:
  match t:
    case Mc.Img.Trie.none{}:
      {==}
    case Mc.Img.Trie.node{v0, z, o}:
      {==}

def st.tr.get.put.same(k: List<&2, Word(8n)>, +t: Mc.Img.Trie, +v: U32) ->
  {Mc.Img.trie.get(k, Mc.Img.trie.put(k, t, v)) == Some{v} : Maybe<&2, U32>}:
  match k:
    case Nil{}:
      st.tr.set.v(t, v)
    case Con{+b, +rest}:
      Equal.trans(Maybe<&2, U32>,
        Mc.Img.trie.get(rest, Mc.Img.trie.at(8n, b, Mc.Img.trie.with(8n, b, t, Mc.Img.trie.put(rest, Mc.Img.trie.at(8n, b, t), v)))),
        Mc.Img.trie.get(rest, Mc.Img.trie.put(rest, Mc.Img.trie.at(8n, b, t), v)),
        Some{v},
        Equal.cong(Mc.Img.Trie, Maybe<&2, U32>, z => Mc.Img.trie.get(rest, z),
          Mc.Img.trie.at(8n, b, Mc.Img.trie.with(8n, b, t, Mc.Img.trie.put(rest, Mc.Img.trie.at(8n, b, t), v))),
          Mc.Img.trie.put(rest, Mc.Img.trie.at(8n, b, t), v),
          st.tr.at.with.same(8n, b, t, Mc.Img.trie.put(rest, Mc.Img.trie.at(8n, b, t), v))),
        st.tr.get.put.same(rest, Mc.Img.trie.at(8n, b, t), v))

def st.tr.byte.eq.is_true(x: Word(8n), y: Word(8n), e: {x == y : Word(8n)}) ->
  {Sd.Byte.is_eq(x, y) == True{} : Bool}:
  Equal.trans(Bool, Sd.Byte.is_eq(x, y), Sd.Byte.is_eq(y, y), True{},
    Equal.cong(Word(8n), Bool, z => Sd.Byte.is_eq(z, y), x, y, e),
    CP.canon.word.cmp.refl(8n, y))

def st.tr.put.at.other(+n: Nat, +b1: Word(n), +b2: Word(n), +r1: List<&2, Word(8n)>, +r2: List<&2, Word(8n)>,
  +t: Mc.Img.Trie, +v: U32, ne: {b1 == b2 : Word(n)} -> Empty) ->
  {Mc.Img.trie.get(r2, Mc.Img.trie.at(n, b2, Mc.Img.trie.with(n, b1, t, Mc.Img.trie.put(r1, Mc.Img.trie.at(n, b1, t), v)))) ==
    Mc.Img.trie.get(r2, Mc.Img.trie.at(n, b2, t)) : Maybe<&2, U32>}:
  match n:
    case 0n:
      match b1 b2:
        case WNil{} WNil{}:
          Empty.absurd({Mc.Img.trie.get(r2, Mc.Img.trie.at(0n, WNil{}, Mc.Img.trie.with(0n, WNil{}, t, Mc.Img.trie.put(r1, Mc.Img.trie.at(0n, WNil{}, t), v)))) ==
            Mc.Img.trie.get(r2, Mc.Img.trie.at(0n, WNil{}, t)) : Maybe<&2, U32>}, ne({==}))
    case Succ{+p}:
      match b1 b2:
        case WCon{False{}, +a1} WCon{False{}, +a2}:
          Equal.trans(Maybe<&2, U32>,
            Mc.Img.trie.get(r2, Mc.Img.trie.at(p, a2, Mc.Img.trie.bit(False{}, Mc.Img.trie.side(False{}, t, Mc.Img.trie.with(p, a1, Mc.Img.trie.bit(False{}, t), Mc.Img.trie.put(r1, Mc.Img.trie.at(p, a1, Mc.Img.trie.bit(False{}, t)), v)))))),
            Mc.Img.trie.get(r2, Mc.Img.trie.at(p, a2, Mc.Img.trie.with(p, a1, Mc.Img.trie.bit(False{}, t), Mc.Img.trie.put(r1, Mc.Img.trie.at(p, a1, Mc.Img.trie.bit(False{}, t)), v)))),
            Mc.Img.trie.get(r2, Mc.Img.trie.at(p, a2, Mc.Img.trie.bit(False{}, t))),
            Equal.cong(Mc.Img.Trie, Maybe<&2, U32>, z => Mc.Img.trie.get(r2, Mc.Img.trie.at(p, a2, z)),
              Mc.Img.trie.bit(False{}, Mc.Img.trie.side(False{}, t, Mc.Img.trie.with(p, a1, Mc.Img.trie.bit(False{}, t), Mc.Img.trie.put(r1, Mc.Img.trie.at(p, a1, Mc.Img.trie.bit(False{}, t)), v)))),
              Mc.Img.trie.with(p, a1, Mc.Img.trie.bit(False{}, t), Mc.Img.trie.put(r1, Mc.Img.trie.at(p, a1, Mc.Img.trie.bit(False{}, t)), v)),
              st.tr.bit.side.same(False{}, t, Mc.Img.trie.with(p, a1, Mc.Img.trie.bit(False{}, t), Mc.Img.trie.put(r1, Mc.Img.trie.at(p, a1, Mc.Img.trie.bit(False{}, t)), v)))),
            st.tr.put.at.other(p, a1, a2, r1, r2, Mc.Img.trie.bit(False{}, t), v,
              z => ne(Equal.cong(Word(p), Word(1n+p), q => WCon{False{}, q}, a1, a2, z))))
        case WCon{False{}, +a1} WCon{True{}, +a2}:
          Equal.cong(Mc.Img.Trie, Maybe<&2, U32>, z => Mc.Img.trie.get(r2, Mc.Img.trie.at(p, a2, z)),
            Mc.Img.trie.bit(True{}, Mc.Img.trie.side(False{}, t, Mc.Img.trie.with(p, a1, Mc.Img.trie.bit(False{}, t), Mc.Img.trie.put(r1, Mc.Img.trie.at(p, a1, Mc.Img.trie.bit(False{}, t)), v)))),
            Mc.Img.trie.bit(True{}, t),
            st.tr.bit.side.other(False{}, True{}, t, Mc.Img.trie.with(p, a1, Mc.Img.trie.bit(False{}, t), Mc.Img.trie.put(r1, Mc.Img.trie.at(p, a1, Mc.Img.trie.bit(False{}, t)), v)), z => N.false_ne_true(z)))
        case WCon{True{}, +a1} WCon{False{}, +a2}:
          Equal.cong(Mc.Img.Trie, Maybe<&2, U32>, z => Mc.Img.trie.get(r2, Mc.Img.trie.at(p, a2, z)),
            Mc.Img.trie.bit(False{}, Mc.Img.trie.side(True{}, t, Mc.Img.trie.with(p, a1, Mc.Img.trie.bit(True{}, t), Mc.Img.trie.put(r1, Mc.Img.trie.at(p, a1, Mc.Img.trie.bit(True{}, t)), v)))),
            Mc.Img.trie.bit(False{}, t),
            st.tr.bit.side.other(True{}, False{}, t, Mc.Img.trie.with(p, a1, Mc.Img.trie.bit(True{}, t), Mc.Img.trie.put(r1, Mc.Img.trie.at(p, a1, Mc.Img.trie.bit(True{}, t)), v)), z => N.true_ne_false(z)))
        case WCon{True{}, +a1} WCon{True{}, +a2}:
          Equal.trans(Maybe<&2, U32>,
            Mc.Img.trie.get(r2, Mc.Img.trie.at(p, a2, Mc.Img.trie.bit(True{}, Mc.Img.trie.side(True{}, t, Mc.Img.trie.with(p, a1, Mc.Img.trie.bit(True{}, t), Mc.Img.trie.put(r1, Mc.Img.trie.at(p, a1, Mc.Img.trie.bit(True{}, t)), v)))))),
            Mc.Img.trie.get(r2, Mc.Img.trie.at(p, a2, Mc.Img.trie.with(p, a1, Mc.Img.trie.bit(True{}, t), Mc.Img.trie.put(r1, Mc.Img.trie.at(p, a1, Mc.Img.trie.bit(True{}, t)), v)))),
            Mc.Img.trie.get(r2, Mc.Img.trie.at(p, a2, Mc.Img.trie.bit(True{}, t))),
            Equal.cong(Mc.Img.Trie, Maybe<&2, U32>, z => Mc.Img.trie.get(r2, Mc.Img.trie.at(p, a2, z)),
              Mc.Img.trie.bit(True{}, Mc.Img.trie.side(True{}, t, Mc.Img.trie.with(p, a1, Mc.Img.trie.bit(True{}, t), Mc.Img.trie.put(r1, Mc.Img.trie.at(p, a1, Mc.Img.trie.bit(True{}, t)), v)))),
              Mc.Img.trie.with(p, a1, Mc.Img.trie.bit(True{}, t), Mc.Img.trie.put(r1, Mc.Img.trie.at(p, a1, Mc.Img.trie.bit(True{}, t)), v)),
              st.tr.bit.side.same(True{}, t, Mc.Img.trie.with(p, a1, Mc.Img.trie.bit(True{}, t), Mc.Img.trie.put(r1, Mc.Img.trie.at(p, a1, Mc.Img.trie.bit(True{}, t)), v)))),
            st.tr.put.at.other(p, a1, a2, r1, r2, Mc.Img.trie.bit(True{}, t), v,
              z => ne(Equal.cong(Word(p), Word(1n+p), q => WCon{True{}, q}, a1, a2, z))))

def st.tr.byte.eq.split(+b1: Word(8n), +b2: Word(8n), b: Bool, hb: {Sd.Byte.is_eq(b1, b2) == b : Bool}, -G: Type,
  same: {b1 == b2 : Word(8n)} -> G, diff: ({b1 == b2 : Word(8n)} -> Empty) -> G) -> G:
  match b:
    case True{}:
      same(CP.canon.word.cmp.ok(8n, b1, b2, hb))
    case False{}:
      diff(z => N.false_ne_true(Equal.trans(Bool, False{}, Sd.Byte.is_eq(b1, b2), True{},
        Equal.sym(Bool, Sd.Byte.is_eq(b1, b2), False{}, hb), st.tr.byte.eq.is_true(b1, b2, z))))

def st.tr.get.put.other(+k1: List<&2, Word(8n)>, +k2: List<&2, Word(8n)>, +t: Mc.Img.Trie, +v: U32,
  ne: {k1 == k2 : List<&2, Word(8n)>} -> Empty) ->
  {Mc.Img.trie.get(k2, Mc.Img.trie.put(k1, t, v)) == Mc.Img.trie.get(k2, t) : Maybe<&2, U32>}:
  match k1 k2:
    case Nil{} Nil{}:
      Empty.absurd({Mc.Img.trie.get(Nil{}, Mc.Img.trie.put(Nil{}, t, v)) == Mc.Img.trie.get(Nil{}, t) : Maybe<&2, U32>}, ne({==}))
    case Nil{} Con{+b2, +r2}:
      Equal.cong(Mc.Img.Trie, Maybe<&2, U32>, z => Mc.Img.trie.get(r2, z),
        Mc.Img.trie.at(8n, b2, Mc.Img.trie.set(t, v)), Mc.Img.trie.at(8n, b2, t), st.tr.at.set.succ(7n, b2, t, v))
    case Con{+b1, +r1} Nil{}:
      st.tr.with.v.succ(7n, b1, t, Mc.Img.trie.put(r1, Mc.Img.trie.at(8n, b1, t), v))
    case Con{+b1, +r1} Con{+b2, +r2}:
      st.tr.byte.eq.split(b1, b2, Sd.Byte.is_eq(b1, b2), {==},
        {Mc.Img.trie.get(Con{b2, r2}, Mc.Img.trie.put(Con{b1, r1}, t, v)) == Mc.Img.trie.get(Con{b2, r2}, t) : Maybe<&2, U32>},
        +eq =>
          Equal.trans(Maybe<&2, U32>,
            Mc.Img.trie.get(r2, Mc.Img.trie.at(8n, b2, Mc.Img.trie.with(8n, b1, t, Mc.Img.trie.put(r1, Mc.Img.trie.at(8n, b1, t), v)))),
            Mc.Img.trie.get(r2, Mc.Img.trie.at(8n, b1, Mc.Img.trie.with(8n, b1, t, Mc.Img.trie.put(r1, Mc.Img.trie.at(8n, b1, t), v)))),
            Mc.Img.trie.get(r2, Mc.Img.trie.at(8n, b2, t)),
            Equal.cong(Word(8n), Maybe<&2, U32>, z => Mc.Img.trie.get(r2, Mc.Img.trie.at(8n, z, Mc.Img.trie.with(8n, b1, t, Mc.Img.trie.put(r1, Mc.Img.trie.at(8n, b1, t), v)))),
              b2, b1, Equal.sym(Word(8n), b1, b2, eq)),
            Equal.trans(Maybe<&2, U32>,
              Mc.Img.trie.get(r2, Mc.Img.trie.at(8n, b1, Mc.Img.trie.with(8n, b1, t, Mc.Img.trie.put(r1, Mc.Img.trie.at(8n, b1, t), v)))),
              Mc.Img.trie.get(r2, Mc.Img.trie.put(r1, Mc.Img.trie.at(8n, b1, t), v)),
              Mc.Img.trie.get(r2, Mc.Img.trie.at(8n, b2, t)),
              Equal.cong(Mc.Img.Trie, Maybe<&2, U32>, z => Mc.Img.trie.get(r2, z),
                Mc.Img.trie.at(8n, b1, Mc.Img.trie.with(8n, b1, t, Mc.Img.trie.put(r1, Mc.Img.trie.at(8n, b1, t), v))),
                Mc.Img.trie.put(r1, Mc.Img.trie.at(8n, b1, t), v),
                st.tr.at.with.same(8n, b1, t, Mc.Img.trie.put(r1, Mc.Img.trie.at(8n, b1, t), v))),
              Equal.trans(Maybe<&2, U32>,
                Mc.Img.trie.get(r2, Mc.Img.trie.put(r1, Mc.Img.trie.at(8n, b1, t), v)),
                Mc.Img.trie.get(r2, Mc.Img.trie.at(8n, b1, t)),
                Mc.Img.trie.get(r2, Mc.Img.trie.at(8n, b2, t)),
                st.tr.get.put.other(r1, r2, Mc.Img.trie.at(8n, b1, t), v,
                  z => ne(Equal.trans(List<&2, Word(8n)>, Con{b1, r1}, Con{b2, r1}, Con{b2, r2},
                    Equal.cong(Word(8n), List<&2, Word(8n)>, q => Con{q, r1}, b1, b2, eq),
                    Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, q => Con{b2, q}, r1, r2, z)))),
                Equal.cong(Word(8n), Maybe<&2, U32>, z => Mc.Img.trie.get(r2, Mc.Img.trie.at(8n, z, t)), b1, b2, eq)))),
        neq => st.tr.put.at.other(8n, b1, b2, r1, r2, t, v, neq))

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

def st.tr.add.read.same.none(n: List<&2, Word(8n)>, +at: U32, +t: Mc.Img.Trie, +k: List<&2, Word(8n)>, +d: U32,
  +eq: {n == k : List<&2, Word(8n)>}, hb: {Sd.Name.is_eq(n, k) == True{} : Bool},
  +hr: {Mc.Img.trie.get(n, t) == None{} : Maybe<&2, U32>}) ->
  {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, n, at)), d) ==
   st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(Sd.Name.is_eq(n, k), at, u => d)) : U32}:
  %Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, hb) :
    {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, n, at)), d) == st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(_, at, u => d)) : U32}
  %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(n, t), None{}, hr) :
    {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(_, t, n, at)), d) == st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(True{}, at, u => d)) : U32}
  %Equal.sym(List<&2, Word(8n)>, n, k, eq) :
    {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(None{}, t, _, at)), d) == st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(True{}, at, u => d)) : U32}
  +h2 = Equal.trans(Maybe<&2, U32>, Mc.Img.trie.get(k, t), Mc.Img.trie.get(n, t), None{},
    Equal.cong(List<&2, Word(8n)>, Maybe<&2, U32>, z => Mc.Img.trie.get(z, t), k, n, Equal.sym(List<&2, Word(8n)>, n, k, eq)),
    hr)
  Equal.trans(U32,
    st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.put(k, t, at)), d),
    at,
    st.tr.maybe.of(Mc.Img.trie.get(k, t), at),
    Equal.cong(Maybe<&2, U32>, U32, z => st.tr.maybe.of(z, d), Mc.Img.trie.get(k, Mc.Img.trie.put(k, t, at)), Some{at}, st.tr.get.put.same(k, t, at)),
    Equal.sym(U32, st.tr.maybe.of(Mc.Img.trie.get(k, t), at), at,
      Equal.cong(Maybe<&2, U32>, U32, z => st.tr.maybe.of(z, at), Mc.Img.trie.get(k, t), None{}, h2)))

def st.tr.add.read.same.some(n: List<&2, Word(8n)>, +at: U32, +t: Mc.Img.Trie, +k: List<&2, Word(8n)>, +d: U32,
  eq: {n == k : List<&2, Word(8n)>}, hb: {Sd.Name.is_eq(n, k) == True{} : Bool}, +v: U32,
  +hs: {Mc.Img.trie.get(n, t) == Some{v} : Maybe<&2, U32>}) ->
  {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, n, at)), d) ==
   st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(Sd.Name.is_eq(n, k), at, u => d)) : U32}:
  %Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, hb) :
    {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, n, at)), d) == st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(_, at, u => d)) : U32}
  %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(n, t), Some{v}, hs) :
    {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(_, t, n, at)), d) == st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(True{}, at, u => d)) : U32}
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

def st.tr.add.read.diff.none(n: List<&2, Word(8n)>, +at: U32, +t: Mc.Img.Trie, +k: List<&2, Word(8n)>, +d: U32,
  ne: {n == k : List<&2, Word(8n)>} -> Empty, hb: {Sd.Name.is_eq(n, k) == False{} : Bool},
  hr: {Mc.Img.trie.get(n, t) == None{} : Maybe<&2, U32>}) ->
  {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, n, at)), d) ==
   st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(Sd.Name.is_eq(n, k), at, u => d)) : U32}:
  %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, hb) :
    {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, n, at)), d) == st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(_, at, u => d)) : U32}
  %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(n, t), None{}, hr) :
    {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(_, t, n, at)), d) == st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(False{}, at, u => d)) : U32}
  Equal.cong(Maybe<&2, U32>, U32, z => st.tr.maybe.of(z, d),
    Mc.Img.trie.get(k, Mc.Img.trie.put(n, t, at)), Mc.Img.trie.get(k, t),
    st.tr.get.put.other(n, k, t, at, ne))

def st.tr.add.read.diff.some(n: List<&2, Word(8n)>, +at: U32, +t: Mc.Img.Trie, +k: List<&2, Word(8n)>, +d: U32,
  hb: {Sd.Name.is_eq(n, k) == False{} : Bool}, v: U32,
  hs: {Mc.Img.trie.get(n, t) == Some{v} : Maybe<&2, U32>}) ->
  {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, n, at)), d) ==
   st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(Sd.Name.is_eq(n, k), at, u => d)) : U32}:
  %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, hb) :
    {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, n, at)), d) == st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(_, at, u => d)) : U32}
  %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(n, t), Some{v}, hs) :
    {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(_, t, n, at)), d) == st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(False{}, at, u => d)) : U32}
  {==}

def st.tr.refs.find(es: List<&2, Mc.Img.Def>, +t: Mc.Img.Trie, +k: List<&2, Word(8n)>) ->
  {Mc.Img.trie.find(Mc.Img.refs(es, t), k) == st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref(es, k)) : U32}:
  match es:
    case Nil{}:
      st.tr.find.of.maybe(Mc.Img.trie.get(k, t))
    case Con{Mc.Img.Def{+n, +at}, +rest}:
      Equal.trans(U32,
        Mc.Img.trie.find(Mc.Img.refs(Con{Mc.Img.Def{n, at}, rest}, t), k),
        st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add(t, n, at)), Mc.Img.ref(rest, k)),
        st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(Sd.Name.is_eq(n, k), at, u => Mc.Img.ref(rest, k))),
        st.tr.refs.find(rest, Mc.Img.trie.add(t, n, at), k),
        st.tr.name.split(n, k, Sd.Name.is_eq(n, k), {==},
          {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, n, at)), Mc.Img.ref(rest, k)) ==
           st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(Sd.Name.is_eq(n, k), at, u => Mc.Img.ref(rest, k))) : U32},
          +eq => +hb =>
            st.tr.maybe.split(Mc.Img.trie.get(n, t),
              {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, n, at)), Mc.Img.ref(rest, k)) ==
               st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(Sd.Name.is_eq(n, k), at, u => Mc.Img.ref(rest, k))) : U32},
              hr => st.tr.add.read.same.none(n, at, t, k, Mc.Img.ref(rest, k), eq, hb, hr),
              v => hs => st.tr.add.read.same.some(n, at, t, k, Mc.Img.ref(rest, k), eq, hb, v, hs)),
          ne => +hb =>
            st.tr.maybe.split(Mc.Img.trie.get(n, t),
              {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, n, at)), Mc.Img.ref(rest, k)) ==
               st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(Sd.Name.is_eq(n, k), at, u => Mc.Img.ref(rest, k))) : U32},
              hr => st.tr.add.read.diff.none(n, at, t, k, Mc.Img.ref(rest, k), ne, hb, hr),
              v => hs => st.tr.add.read.diff.some(n, at, t, k, Mc.Img.ref(rest, k), hb, v, hs))))

def st.tr.at.none(n: Nat, +w: Word(n)) -> {Mc.Img.trie.at(n, w, Mc.Img.Trie.none{}) == Mc.Img.Trie.none{} : Mc.Img.Trie}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{+b, +r}:
          st.tr.at.none(p, r)

def st.tr.get.none(k: List<&2, Word(8n)>) -> {Mc.Img.trie.get(k, Mc.Img.Trie.none{}) == None{} : Maybe<&2, U32>}:
  match k:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Equal.trans(Maybe<&2, U32>,
        Mc.Img.trie.get(rest, Mc.Img.trie.at(8n, b, Mc.Img.Trie.none{})),
        Mc.Img.trie.get(rest, Mc.Img.Trie.none{}),
        None{},
        Equal.cong(Mc.Img.Trie, Maybe<&2, U32>, z => Mc.Img.trie.get(rest, z),
          Mc.Img.trie.at(8n, b, Mc.Img.Trie.none{}), Mc.Img.Trie.none{}, st.tr.at.none(8n, b)),
        st.tr.get.none(rest))

def st.tr.find.refs(+es: List<&2, Mc.Img.Def>, +k: List<&2, Word(8n)>) ->
  {Mc.Img.trie.find(Mc.Img.refs(es, Mc.Img.Trie.none{}), k) == Mc.Img.ref(es, k) : U32}:
  Equal.trans(U32,
    Mc.Img.trie.find(Mc.Img.refs(es, Mc.Img.Trie.none{}), k),
    st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.Trie.none{}), Mc.Img.ref(es, k)),
    Mc.Img.ref(es, k),
    st.tr.refs.find(es, Mc.Img.Trie.none{}, k),
    Equal.cong(Maybe<&2, U32>, U32, z => st.tr.maybe.of(z, Mc.Img.ref(es, k)),
      Mc.Img.trie.get(k, Mc.Img.Trie.none{}), None{}, st.tr.get.none(k)))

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
          {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, n, i)), st.tr.ids.num(rest, k, U32.inc(i))) ==
           st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(Sd.Name.is_eq(n, k), i, u => st.tr.ids.num(rest, k, U32.inc(i)))) : U32},
          +eq => +hb =>
            st.tr.maybe.split(Mc.Img.trie.get(n, t),
              {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, n, i)), st.tr.ids.num(rest, k, U32.inc(i))) ==
               st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(Sd.Name.is_eq(n, k), i, u => st.tr.ids.num(rest, k, U32.inc(i)))) : U32},
              hr => st.tr.add.read.same.none(n, i, t, k, st.tr.ids.num(rest, k, U32.inc(i)), eq, hb, hr),
              v => hs => st.tr.add.read.same.some(n, i, t, k, st.tr.ids.num(rest, k, U32.inc(i)), eq, hb, v, hs)),
          ne => +hb =>
            st.tr.maybe.split(Mc.Img.trie.get(n, t),
              {st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.trie.add.if(Mc.Img.trie.get(n, t), t, n, i)), st.tr.ids.num(rest, k, U32.inc(i))) ==
               st.tr.maybe.of(Mc.Img.trie.get(k, t), Mc.Img.ref.if(Sd.Name.is_eq(n, k), i, u => st.tr.ids.num(rest, k, U32.inc(i)))) : U32},
              hr => st.tr.add.read.diff.none(n, i, t, k, st.tr.ids.num(rest, k, U32.inc(i)), ne, hb, hr),
              v => hs => st.tr.add.read.diff.some(n, i, t, k, st.tr.ids.num(rest, k, U32.inc(i)), hb, v, hs))))

def st.tr.find.ids(+ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) ->
  {Mc.Img.trie.find(Mc.Img.ids(ks, 0, Mc.Img.Trie.none{}), k) == st.tr.ids.num(ks, k, 0) : U32}:
  Equal.trans(U32,
    Mc.Img.trie.find(Mc.Img.ids(ks, 0, Mc.Img.Trie.none{}), k),
    st.tr.maybe.of(Mc.Img.trie.get(k, Mc.Img.Trie.none{}), st.tr.ids.num(ks, k, 0)),
    st.tr.ids.num(ks, k, 0),
    st.tr.ids.find(ks, 0, Mc.Img.Trie.none{}, k),
    Equal.cong(Maybe<&2, U32>, U32, z => st.tr.maybe.of(z, st.tr.ids.num(ks, k, 0)),
      Mc.Img.trie.get(k, Mc.Img.Trie.none{}), None{}, st.tr.get.none(k)))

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

def st.in.comp(+xs: List<&2, List<&2, Word(8n)>>, +ys: List<&2, List<&2, Word(8n)>>, +zs: List<&2, List<&2, Word(8n)>>,
  f: st.in.sub(xs, ys), g: st.in.sub(ys, zs)) -> st.in.sub(xs, zs):
  +k => h => g(k, f(k, h))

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

def st.in.known(+xs: List<&2, List<&2, Word(8n)>>) -> st.in.sub(xs, Mc.Img.known(xs)):
  +k => h =>
    +h1 = st.in.tl(Pg.Program.name.main(), xs)(k, h)
    +h2 = st.in.tl(El.Quan.name(Bk.Quan.Q2{}), Con{Pg.Program.name.main(), xs})(k, h1)
    +h3 = st.in.tl(El.Quan.name(Bk.Quan.Q1{}), Con{El.Quan.name(Bk.Quan.Q2{}), Con{Pg.Program.name.main(), xs}})(k, h2)
    +h4 = st.in.tl(El.Quan.name(Bk.Quan.Q0{}), Con{El.Quan.name(Bk.Quan.Q1{}), Con{El.Quan.name(Bk.Quan.Q2{}), Con{Pg.Program.name.main(), xs}}})(k, h3)
    +h5 = st.in.tl(Pg.Program.name.false(), Con{El.Quan.name(Bk.Quan.Q0{}), Con{El.Quan.name(Bk.Quan.Q1{}), Con{El.Quan.name(Bk.Quan.Q2{}), Con{Pg.Program.name.main(), xs}}}})(k, h4)
    +h6 = st.in.tl(Pg.Program.name.true(), Con{Pg.Program.name.false(), Con{El.Quan.name(Bk.Quan.Q0{}), Con{El.Quan.name(Bk.Quan.Q1{}), Con{El.Quan.name(Bk.Quan.Q2{}), Con{Pg.Program.name.main(), xs}}}}})(k, h5)
    +h7 = st.in.tl(Pg.Program.name.wcon(), Con{Pg.Program.name.true(), Con{Pg.Program.name.false(), Con{El.Quan.name(Bk.Quan.Q0{}), Con{El.Quan.name(Bk.Quan.Q1{}), Con{El.Quan.name(Bk.Quan.Q2{}), Con{Pg.Program.name.main(), xs}}}}}})(k, h6)
    +h8 = st.in.tl(Pg.Program.name.wnil(), Con{Pg.Program.name.wcon(), Con{Pg.Program.name.true(), Con{Pg.Program.name.false(), Con{El.Quan.name(Bk.Quan.Q0{}), Con{El.Quan.name(Bk.Quan.Q1{}), Con{El.Quan.name(Bk.Quan.Q2{}), Con{Pg.Program.name.main(), xs}}}}}}})(k, h7)
    +h9 = st.in.tl(Pg.Program.name.con(), Con{Pg.Program.name.wnil(), Con{Pg.Program.name.wcon(), Con{Pg.Program.name.true(), Con{Pg.Program.name.false(), Con{El.Quan.name(Bk.Quan.Q0{}), Con{El.Quan.name(Bk.Quan.Q1{}), Con{El.Quan.name(Bk.Quan.Q2{}), Con{Pg.Program.name.main(), xs}}}}}}}})(k, h8)
    +h10 = st.in.tl(Pg.Program.name.nil(), Con{Pg.Program.name.con(), Con{Pg.Program.name.wnil(), Con{Pg.Program.name.wcon(), Con{Pg.Program.name.true(), Con{Pg.Program.name.false(), Con{El.Quan.name(Bk.Quan.Q0{}), Con{El.Quan.name(Bk.Quan.Q1{}), Con{El.Quan.name(Bk.Quan.Q2{}), Con{Pg.Program.name.main(), xs}}}}}}}}})(k, h9)
    st.in.tl(Pg.Program.name.unit(), Con{Pg.Program.name.nil(), Con{Pg.Program.name.con(), Con{Pg.Program.name.wnil(), Con{Pg.Program.name.wcon(), Con{Pg.Program.name.true(), Con{Pg.Program.name.false(), Con{El.Quan.name(Bk.Quan.Q0{}), Con{El.Quan.name(Bk.Quan.Q1{}), Con{El.Quan.name(Bk.Quan.Q2{}), Con{Pg.Program.name.main(), xs}}}}}}}}}})(k, h10)

def st.in.names(t: Bk.Term, +acc: List<&2, List<&2, Word(8n)>>) -> st.in.sub(acc, Mc.Img.names(t, acc)):
  match t:
    case Bk.Term.Var{_}:
      +k => h => h
    case Bk.Term.Ref{_}:
      +k => h => h
    case Bk.Term.Ann{+x, +T}:
      st.in.comp(acc, Mc.Img.names(T, acc), Mc.Img.names(x, Mc.Img.names(T, acc)),
        st.in.names(T, acc), st.in.names(x, Mc.Img.names(T, acc)))
    case Bk.Term.Let{_, +v, +f}:
      st.in.comp(acc, Mc.Img.names(f, acc), Mc.Img.names(v, Mc.Img.names(f, acc)),
        st.in.names(f, acc), st.in.names(v, Mc.Img.names(f, acc)))
    case Bk.Term.Typ{+q}:
      st.in.names(q, acc)
    case Bk.Term.Min{+a, +b}:
      st.in.comp(acc, Mc.Img.names(b, acc), Mc.Img.names(a, Mc.Img.names(b, acc)),
        st.in.names(b, acc), st.in.names(a, Mc.Img.names(b, acc)))
    case Bk.Term.All{_, +A, +B}:
      st.in.comp(acc, Mc.Img.names(B, acc), Mc.Img.names(A, Mc.Img.names(B, acc)),
        st.in.names(B, acc), st.in.names(A, Mc.Img.names(B, acc)))
    case Bk.Term.Lam{_, +f}:
      st.in.names(f, acc)
    case Bk.Term.App{_, +f, +x}:
      st.in.comp(acc, Mc.Img.names(x, acc), Mc.Img.names(f, Mc.Img.names(x, acc)),
        st.in.names(x, acc), st.in.names(f, Mc.Img.names(x, acc)))
    case Bk.Term.Sig{_, +A, +B}:
      st.in.comp(acc, Mc.Img.names(B, acc), Mc.Img.names(A, Mc.Img.names(B, acc)),
        st.in.names(B, acc), st.in.names(A, Mc.Img.names(B, acc)))
    case Bk.Term.Tup{_, +a, +b}:
      st.in.comp(acc, Mc.Img.names(b, acc), Mc.Img.names(a, Mc.Img.names(b, acc)),
        st.in.names(b, acc), st.in.names(a, Mc.Img.names(b, acc)))
    case Bk.Term.Prj{+h}:
      st.in.names(h, acc)
    case Bk.Term.Enu{_}:
      +k => h => h
    case Bk.Term.Lab{+k}:
      st.in.tl(k, acc)
    case Bk.Term.Mat{+k, +h, +m}:
      st.in.comp(acc, Mc.Img.names(h, Mc.Img.names(m, acc)), Con{k, Mc.Img.names(h, Mc.Img.names(m, acc))},
        st.in.comp(acc, Mc.Img.names(m, acc), Mc.Img.names(h, Mc.Img.names(m, acc)),
          st.in.names(m, acc), st.in.names(h, Mc.Img.names(m, acc))),
        st.in.tl(k, Mc.Img.names(h, Mc.Img.names(m, acc))))
    case Bk.Term.Efq{}:
      +k => h => h
    case Bk.Term.Eql{+a, +b, +T}:
      st.in.comp(acc, Mc.Img.names(b, Mc.Img.names(T, acc)), Mc.Img.names(a, Mc.Img.names(b, Mc.Img.names(T, acc))),
        st.in.comp(acc, Mc.Img.names(T, acc), Mc.Img.names(b, Mc.Img.names(T, acc)),
          st.in.names(T, acc), st.in.names(b, Mc.Img.names(T, acc))),
        st.in.names(a, Mc.Img.names(b, Mc.Img.names(T, acc))))
    case Bk.Term.Rfl{}:
      +k => h => h
    case Bk.Term.Rwt{+e, +P, +f}:
      st.in.comp(acc, Mc.Img.names(P, Mc.Img.names(f, acc)), Mc.Img.names(e, Mc.Img.names(P, Mc.Img.names(f, acc))),
        st.in.comp(acc, Mc.Img.names(f, acc), Mc.Img.names(P, Mc.Img.names(f, acc)),
          st.in.names(f, acc), st.in.names(P, Mc.Img.names(f, acc))),
        st.in.names(e, Mc.Img.names(P, Mc.Img.names(f, acc))))

# Length of Mc.Img.known(Mc.Img.names.defs(ds)) <= List.length(Mc.Img.cells(ds)) < 2^26

def st.nlen.two(+a: Bk.Term, +b: Bk.Term, +acc: List<&2, List<&2, Word(8n)>>,
  hb: N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(b, acc)), PG.Nsz(b, List.length(&2, List<&2, Word(8n)>, acc))),
  ha: N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(a, Mc.Img.names(b, acc))), PG.Nsz(a, List.length(&2, List<&2, Word(8n)>, Mc.Img.names(b, acc))))) ->
  N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(a, Mc.Img.names(b, acc))), PG.Nsz(a, PG.Nsz(b, List.length(&2, List<&2, Word(8n)>, acc)))):
  N.le_trans(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(a, Mc.Img.names(b, acc))),
    PG.Nsz(a, List.length(&2, List<&2, Word(8n)>, Mc.Img.names(b, acc))),
    PG.Nsz(a, PG.Nsz(b, List.length(&2, List<&2, Word(8n)>, acc))),
    ha, PG.Nsz_mono(a, List.length(&2, List<&2, Word(8n)>, Mc.Img.names(b, acc)), PG.Nsz(b, List.length(&2, List<&2, Word(8n)>, acc)), hb))

def st.nlen.tm(t: Bk.Term, +acc: List<&2, List<&2, Word(8n)>>) ->
  N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(t, acc)), PG.Nsz(t, List.length(&2, List<&2, Word(8n)>, acc))):
  match t:
    case Bk.Term.Var{_}:
      PG.le_up(List.length(&2, List<&2, Word(8n)>, acc))
    case Bk.Term.Ref{_}:
      PG.le_up(List.length(&2, List<&2, Word(8n)>, acc))
    case Bk.Term.Ann{+x, +T}:
      N.le_succ(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(x, Mc.Img.names(T, acc))), PG.Nsz(x, PG.Nsz(T, List.length(&2, List<&2, Word(8n)>, acc))),
        st.nlen.two(x, T, acc, st.nlen.tm(T, acc), st.nlen.tm(x, Mc.Img.names(T, acc))))
    case Bk.Term.Let{_, +v, +f}:
      N.le_succ(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(v, Mc.Img.names(f, acc))), PG.Nsz(v, PG.Nsz(f, List.length(&2, List<&2, Word(8n)>, acc))),
        st.nlen.two(v, f, acc, st.nlen.tm(f, acc), st.nlen.tm(v, Mc.Img.names(f, acc))))
    case Bk.Term.Typ{+q}:
      N.le_succ(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(q, acc)), PG.Nsz(q, List.length(&2, List<&2, Word(8n)>, acc)), st.nlen.tm(q, acc))
    case Bk.Term.Min{+a, +b}:
      N.le_succ(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(a, Mc.Img.names(b, acc))), PG.Nsz(a, PG.Nsz(b, List.length(&2, List<&2, Word(8n)>, acc))),
        st.nlen.two(a, b, acc, st.nlen.tm(b, acc), st.nlen.tm(a, Mc.Img.names(b, acc))))
    case Bk.Term.All{_, +A, +B}:
      N.le_succ(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(A, Mc.Img.names(B, acc))), PG.Nsz(A, PG.Nsz(B, List.length(&2, List<&2, Word(8n)>, acc))),
        st.nlen.two(A, B, acc, st.nlen.tm(B, acc), st.nlen.tm(A, Mc.Img.names(B, acc))))
    case Bk.Term.Lam{_, +f}:
      N.le_succ(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(f, acc)), PG.Nsz(f, List.length(&2, List<&2, Word(8n)>, acc)), st.nlen.tm(f, acc))
    case Bk.Term.App{_, +f, +x}:
      N.le_succ(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(f, Mc.Img.names(x, acc))), PG.Nsz(f, PG.Nsz(x, List.length(&2, List<&2, Word(8n)>, acc))),
        st.nlen.two(f, x, acc, st.nlen.tm(x, acc), st.nlen.tm(f, Mc.Img.names(x, acc))))
    case Bk.Term.Sig{_, +A, +B}:
      N.le_succ(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(A, Mc.Img.names(B, acc))), PG.Nsz(A, PG.Nsz(B, List.length(&2, List<&2, Word(8n)>, acc))),
        st.nlen.two(A, B, acc, st.nlen.tm(B, acc), st.nlen.tm(A, Mc.Img.names(B, acc))))
    case Bk.Term.Tup{_, +a, +b}:
      N.le_succ(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(a, Mc.Img.names(b, acc))), PG.Nsz(a, PG.Nsz(b, List.length(&2, List<&2, Word(8n)>, acc))),
        st.nlen.two(a, b, acc, st.nlen.tm(b, acc), st.nlen.tm(a, Mc.Img.names(b, acc))))
    case Bk.Term.Prj{+h}:
      N.le_succ(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(h, acc)), PG.Nsz(h, List.length(&2, List<&2, Word(8n)>, acc)), st.nlen.tm(h, acc))
    case Bk.Term.Enu{_}:
      PG.le_up(List.length(&2, List<&2, Word(8n)>, acc))
    case Bk.Term.Lab{_}:
      N.le_refl(1n+List.length(&2, List<&2, Word(8n)>, acc))
    case Bk.Term.Mat{_, +h, +m}:
      st.nlen.two(h, m, acc, st.nlen.tm(m, acc), st.nlen.tm(h, Mc.Img.names(m, acc)))
    case Bk.Term.Efq{}:
      PG.le_up(List.length(&2, List<&2, Word(8n)>, acc))
    case Bk.Term.Eql{+a, +b, +T}:
      +n = List.length(&2, List<&2, Word(8n)>, acc)
      +hbt = st.nlen.two(b, T, acc, st.nlen.tm(T, acc), st.nlen.tm(b, Mc.Img.names(T, acc)))
      +habt = N.le_trans(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(a, Mc.Img.names(b, Mc.Img.names(T, acc)))),
        PG.Nsz(a, List.length(&2, List<&2, Word(8n)>, Mc.Img.names(b, Mc.Img.names(T, acc)))),
        PG.Nsz(a, PG.Nsz(b, PG.Nsz(T, n))),
        st.nlen.tm(a, Mc.Img.names(b, Mc.Img.names(T, acc))),
        PG.Nsz_mono(a, List.length(&2, List<&2, Word(8n)>, Mc.Img.names(b, Mc.Img.names(T, acc))), PG.Nsz(b, PG.Nsz(T, n)), hbt))
      N.le_succ(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(a, Mc.Img.names(b, Mc.Img.names(T, acc)))), PG.Nsz(a, PG.Nsz(b, PG.Nsz(T, n))), habt)
    case Bk.Term.Rfl{}:
      PG.le_up(List.length(&2, List<&2, Word(8n)>, acc))
    case Bk.Term.Rwt{+e, +P, +f}:
      +n = List.length(&2, List<&2, Word(8n)>, acc)
      +hpf = st.nlen.two(P, f, acc, st.nlen.tm(f, acc), st.nlen.tm(P, Mc.Img.names(f, acc)))
      +hepf = N.le_trans(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(e, Mc.Img.names(P, Mc.Img.names(f, acc)))),
        PG.Nsz(e, List.length(&2, List<&2, Word(8n)>, Mc.Img.names(P, Mc.Img.names(f, acc)))),
        PG.Nsz(e, PG.Nsz(P, PG.Nsz(f, n))),
        st.nlen.tm(e, Mc.Img.names(P, Mc.Img.names(f, acc))),
        PG.Nsz_mono(e, List.length(&2, List<&2, Word(8n)>, Mc.Img.names(P, Mc.Img.names(f, acc))), PG.Nsz(P, PG.Nsz(f, n)), hpf))
      N.le_succ(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(e, Mc.Img.names(P, Mc.Img.names(f, acc)))), PG.Nsz(e, PG.Nsz(P, PG.Nsz(f, n))), hepf)

def st.nlen.defs(ds: List<&2, Bk.Def>) ->
  N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.names.defs(ds)), PG.Bl(ds, 0n)):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{_, _, +v, _}, +rest}:
      +h1 = st.nlen.tm(v, Mc.Img.names.defs(rest))
      +h2 = PG.Nsz_mono(v, List.length(&2, List<&2, Word(8n)>, Mc.Img.names.defs(rest)), PG.Bl(rest, 0n), st.nlen.defs(rest))
      N.le_trans(List.length(&2, List<&2, Word(8n)>, Mc.Img.names(v, Mc.Img.names.defs(rest))),
        PG.Nsz(v, List.length(&2, List<&2, Word(8n)>, Mc.Img.names.defs(rest))), PG.Nsz(v, PG.Bl(rest, 0n)), h1, h2)

def st.nlen.known(+ds: List<&2, Bk.Def>,
  hsm: N.Le(1n+List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), U32.to_nat(67108864))) ->
  N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(Mc.Img.names.defs(ds))), U32.to_nat(67108864)):
  +h1 = N.add_mono(11n, 290n, List.length(&2, List<&2, Word(8n)>, Mc.Img.names.defs(ds)), PG.Bl(ds, 0n), Unit{}, st.nlen.defs(ds))
  +h2 = N.le_rw_r(Nat.add(11n, List.length(&2, List<&2, Word(8n)>, Mc.Img.names.defs(ds))),
    Nat.add(290n, PG.Bl(ds, 0n)), List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)),
    Equal.sym(Nat, List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), Nat.add(290n, PG.Bl(ds, 0n)), PG.cells_len(ds)), h1)
  N.le_trans(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(Mc.Img.names.defs(ds))),
    List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), U32.to_nat(67108864), h2,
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

# Stage 6: body terms (st.go.ok), bodies (st.bodies) and I.img.start

def st.ids(+ds: List<&2, Bk.Def>) -> Mc.Img.Trie:
  Mc.Img.ids(Mc.Img.known(Mc.Img.names.defs(ds)), 0, Mc.Img.Trie.none{})

def st.refs(+ds: List<&2, Bk.Def>) -> Mc.Img.Trie:
  Mc.Img.refs(Mc.Img.defs(ds, Mc.I.book()), Mc.Img.Trie.none{})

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

def st.in.book(+x: Hp.Cx, +c: U32, h291: N.Le(291n, U32.to_nat(c)),
  hle: {U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool}) -> {Hp.ImgOK.in(x, c) == True{} : Bool}:
  K.bool.or_r(U32.is_le(1, c) && U32.is_le(c, 15), U32.is_le(Mc.I.book(), c) && U32.is_le(c, Hp.Cx.im(x)),
    K.bool.and_i(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)), st.le.to(Mc.I.book(), c, h291), hle))

def st.nz.of291(+c: U32, h291: N.Le(291n, U32.to_nat(c))) -> {U32.is_zero(c) == False{} : Bool}:
  st.nz.to(c, N.le_trans(1n, 291n, U32.to_nat(c), Unit{}, h291))

def st.inc.ge291(+c: U32, +k: U32, +M: U32, h291: N.Le(291n, U32.to_nat(c)),
  hck: {U32.is_le(c, k) == True{} : Bool}, hkm: N.Le(1n+U32.to_nat(k), U32.to_nat(M))) ->
  N.Le(291n, U32.to_nat(U32.inc(c))):
  +hcm = N.le_trans(1n+U32.to_nat(c), 1n+U32.to_nat(k), U32.to_nat(M), img.u32.le_le(c, k, hck), hkm)
  +ei = img.u32.inc_nat(c, M, hcm)
  N.le_rw_r(291n, 1n+U32.to_nat(c), U32.to_nat(U32.inc(c)),
    Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), ei),
    N.le_succ(291n, U32.to_nat(c), h291))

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

def st.ge291.rew(+a: U32, +b: U32, e: {a == b : U32}, h: N.Le(291n, U32.to_nat(a))) ->
  N.Le(291n, U32.to_nat(b)):
  %e : N.Le(291n, U32.to_nat(_))
  h

def st.vquan.eq(+m: Cr.Cir.Cells, +c: U32, +q: Bk.Quan, +eqn: {Hp.Qn(m, c) == Mc.Img.quan(q) : U32}) ->
  {Hp.V.quan(Hp.Qn(m, c)) == q : Bk.Quan}:
  Equal.trans(Bk.Quan, Hp.V.quan(Hp.Qn(m, c)), Hp.V.quan(Mc.Img.quan(q)), q,
    Equal.cong(U32, Bk.Quan, z => Hp.V.quan(z), Hp.Qn(m, c), Mc.Img.quan(q), eqn), st.vquan_of(q))

def st.build.tg(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +tg: U32, +q: Bk.Quan, +t: Bk.Term,
  +etg: {Hp.Tg(m, c) == tg : U32}, +eqv: {Hp.V.quan(Hp.Qn(m, c)) == q : Bk.Quan},
  +eb: {Hp.V.build(U32.to_nat(tg), x, m, c, d, q,
    e => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e)) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
    e => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e)) == Some{t} : Maybe<&2, Bk.Term>}:
  %Equal.sym(U32, Hp.Tg(m, c), tg, etg) :
    {Hp.V.build(U32.to_nat(_), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
      e => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e)) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Bk.Quan, Hp.V.quan(Hp.Qn(m, c)), q, eqv) :
    {Hp.V.build(U32.to_nat(tg), x, m, c, d, _,
      e => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e)) == Some{t} : Maybe<&2, Bk.Term>}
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

def st.build.mk3(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +c2: U32, +c3: U32, +c4: U32,
  +d2: Nat, +d3: Nat, +d4: Nat, +a: Bk.Term, +b: Bk.Term, +g: Bk.Term,
  k: Bk.Term -> Bk.Term -> Bk.Term -> Bk.Term,
  +e2: {Hp.Fd(2n, m, c) == c2 : U32}, +e3: {Hp.Fd(3n, m, c) == c3 : U32}, +e4: {Hp.Fd(4n, m, c) == c4 : U32},
  +ea: {Hp.V.tm(f, x, m, c2, d2) == Some{a} : Maybe<&2, Bk.Term>},
  +eb: {Hp.V.tm(f, x, m, c3, d3) == Some{b} : Maybe<&2, Bk.Term>},
  +eg: {Hp.V.tm(f, x, m, c4, d4) == Some{g} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.mk3(k, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d2), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d3), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), d4)) == Some{k(a, b, g)} : Maybe<&2, Bk.Term>}:
  +ex = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d2), Hp.V.tm(f, x, m, c2, d2), Some{a},
    Equal.cong(U32, Maybe<&2, Bk.Term>, z => Hp.V.tm(f, x, m, z, d2), Hp.Fd(2n, m, c), c2, e2), ea)
  +ey = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d3), Hp.V.tm(f, x, m, c3, d3), Some{b},
    Equal.cong(U32, Maybe<&2, Bk.Term>, z => Hp.V.tm(f, x, m, z, d3), Hp.Fd(3n, m, c), c3, e3), eb)
  +ez = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), d4), Hp.V.tm(f, x, m, c4, d4), Some{g},
    Equal.cong(U32, Maybe<&2, Bk.Term>, z => Hp.V.tm(f, x, m, z, d4), Hp.Fd(4n, m, c), c4, e4), eg)
  %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d2), Some{a}, ex) :
    {Hp.V.mk3(k, _, Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d3), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), d4)) == Some{k(a, b, g)} : Maybe<&2, Bk.Term>}
  %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d3), Some{b}, ey) :
    {Hp.V.mk3(k, Some{a}, _, Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), d4)) == Some{k(a, b, g)} : Maybe<&2, Bk.Term>}
  %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), d4), Some{g}, ez) :
    {Hp.V.mk3(k, Some{a}, Some{b}, _) == Some{k(a, b, g)} : Maybe<&2, Bk.Term>}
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
  Equal.trans(U32, Hp.V.fv.kids(m, c), U32.max(fv2, Mc.Img.down(fv3, 0)), U32.max(fv2, fv3),
    st.fvkids.m3(m, c, tg, c2, c3, fv2, fv3, 0, etg, emk, eb2, eb3, e2, e3, ef2, ef3),
    Equal.cong(U32, U32, z => U32.max(fv2, z), Mc.Img.down(fv3, 0), fv3, st.img.down0(fv3)))

def st.fvkids.m7.b0(+m: Cr.Cir.Cells, +c: U32, +tg: U32, +c2: U32, +c3: U32, +c4: U32, +fv2: U32, +fv3: U32, +fv4: U32,
  +etg: {Hp.Tg(m, c) == tg : U32}, +emk: {Hs.Tbl.mask(tg) == 7 : U32},
  +eb2: {U32.from_nat(Hs.Tbl.bind(tg, 2n)) == 0 : U32}, +eb3: {U32.from_nat(Hs.Tbl.bind(tg, 3n)) == 0 : U32},
  +eb4: {U32.from_nat(Hs.Tbl.bind(tg, 4n)) == 0 : U32},
  +e2: {Hp.Fd(2n, m, c) == c2 : U32}, +e3: {Hp.Fd(3n, m, c) == c3 : U32}, +e4: {Hp.Fd(4n, m, c) == c4 : U32},
  +ef2: {Hp.Fv(m, c2) == fv2 : U32}, +ef3: {Hp.Fv(m, c3) == fv3 : U32}, +ef4: {Hp.Fv(m, c4) == fv4 : U32}) ->
  {Hp.V.fv.kids(m, c) == U32.max(fv2, U32.max(fv3, fv4)) : U32}:
  Equal.trans(U32, Hp.V.fv.kids(m, c), U32.max(fv2, U32.max(Mc.Img.down(fv3, 0), fv4)), U32.max(fv2, U32.max(fv3, fv4)),
    st.fvkids.m7(m, c, tg, c2, c3, c4, fv2, fv3, fv4, 0, etg, emk, eb2, eb3, eb4, e2, e3, e4, ef2, ef3, ef4),
    Equal.cong(U32, U32, z => U32.max(fv2, U32.max(z, fv4)), Mc.Img.down(fv3, 0), fv3, st.img.down0(fv3)))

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
    tm_ok: @+d: Nat -> {Hp.V.tm(PG.Nsz(t, 0n), I.Cx.of(ds, k, first), m, at, d) == Some{t} : Maybe<&2, Bk.Term>},
    w_ok: @+f: Nat -> {Hp.ImgOK.within(Hp.V.cells(f, m, at), I.Cx.of(ds, k, first)) == True{} : Bool},
    lay: st.Lay(acc, tail, m, I.Cx.terms(ds), k, upto),
    ge291: N.Le(291n, U32.to_nat(upto))
  }

def st.nres.bind(-ds: List<&2, Bk.Def>, -k: U32, -first: U32, -m: Cr.Cir.Cells,
  -t: Bk.Term, -at: U32, -fv: U32, -val: Bool, -dat: Bool,
  -upto: U32, -acc: List<&2, Cr.Cir.Cell>, -tail: List<&2, Bk.Term>, -R: Type,
  res: st.NodeRes<ds, k, first, m, t, at, fv, val, dat, upto, acc, tail>,
  f: @+lay: st.Lay(acc, tail, m, I.Cx.terms(ds), k, upto) -> @+ge291: N.Le(291n, U32.to_nat(upto)) ->
    st.NodeRes<ds, k, first, m, t, at, fv, val, dat, upto, acc, tail> -> R) -> R:
  match res:
    case st.NodeRes{+at_le, +st_ok, +fv_eq, +fv_lt, +val_ok, +dat_eq, tm_ok, w_ok, +lay, +ge291}:
      f(lay, ge291, st.NodeRes{at_le, st_ok, fv_eq, fv_lt, val_ok, dat_eq, tm_ok, w_ok, lay, ge291})

# Leaf with tag != 0, mask = 0, q = 0, fv = 0 (Ref, Enu, Lab, Efq, Rfl)
def st.go.mk0(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells, +M: U32,
  +hkm: N.Le(1n+U32.to_nat(k), U32.to_nat(M)),
  +t: Bk.Term, +tg: U32, +fl: U32, +f2: U32, +val: Bool, +dat: Bool,
  +upto: U32, +acc: List<&2, Cr.Cir.Cell>, +tail: List<&2, Bk.Term>,
  +hsz: {PG.Nsz(t, 0n) == 1n : Nat},
  +htg: {U32.is_lt(tg, 64) == True{} : Bool}, +htgnz: {U32.is_zero(tg) == False{} : Bool},
  +emk0: {Hs.Tbl.mask(tg) == 0 : U32},
  +hflm: {U32.is_eq(U32.and(fl, 4294959359), 0) == True{} : Bool},
  +hflst: {Hs.Hd.has(fl, 1024) == True{} : Bool}, +hflnb: {Hs.Hd.has(fl, 4096) == False{} : Bool},
  +hfldt: {Hs.Hd.has(fl, 512) == dat : Bool}, +hflvl: {Hs.Hd.has(fl, 256) == False{} : Bool},
  +hval: {Bool.or(Bool.not(val), El.Eval.vals(ds, t, False{})) == True{} : Bool},
  +hdat: {dat == El.Term.is_data(t) : Bool},
  hqk: @+q: U32 -> {Hp.V.q.ok(q, t) == True{} : Bool},
  hlf: @+c: U32 -> @+d: Nat -> {Hp.Fd(2n, m, c) == f2 : U32} -> {Hp.Fv(m, c) == 0 : U32} ->
    {Hp.V.leaf.ok(I.Cx.of(ds, k, first), U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t) == True{} : Bool},
  eb_fn: @+c: U32 -> @+d: Nat -> {Hp.Fd(2n, m, c) == f2 : U32} -> {U32.is_le(c, k) == True{} : Bool} ->
    {Hp.V.img.at(I.Cx.terms(ds), c) == Some{t} : Maybe<&2, Bk.Term>} ->
    {Hp.V.build(U32.to_nat(tg), I.Cx.of(ds, k, first), m, c, d, Hp.V.quan(Hp.Qn(m, c)),
      e => Hp.V.tm(0n, I.Cx.of(ds, k, first), m, Hp.Fd(2n, m, c), e),
      e => Hp.V.tm(0n, I.Cx.of(ds, k, first), m, Hp.Fd(3n, m, c), e),
      e => Hp.V.tm(0n, I.Cx.of(ds, k, first), m, Hp.Fd(4n, m, c), e)) == Some{t} : Maybe<&2, Bk.Term>},
  lay: st.Lay(Mc.Img.cell(Mc.Img.header(tg, 0, fl, 0), f2, 0, 0, acc), Con{t, tail}, m, I.Cx.terms(ds), k, U32.sub(upto, 1)),
  +h291: N.Le(291n, U32.to_nat(U32.sub(upto, 1)))) ->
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
  +h291_out = st.ge291.rew(U32.inc(c), upto, einc, st.inc.ge291(c, k, M, h291, hle, hkm))
  +e0 = st.fd0(m, c, Mc.Img.header(tg, 0, fl, 0), 0, f2, 0, 0, ec)
  +e2 = st.fd2(m, c, Mc.Img.header(tg, 0, fl, 0), 0, f2, 0, 0, ec)
  +hfits = st.fits.mk(tg, 0, fl, 0, htg, {==}, hflm, {==})
  +etg = st.tg_of(m, c, tg, 0, fl, 0, e0, hfits)
  +efv = st.fv_of(m, c, tg, 0, fl, 0, e0, hfits)
  +hst_fl = Equal.trans(Bool, Hp.Fl(m, c, 1024), Hs.Hd.has(fl, 1024), True{}, st.fl_of(m, c, tg, 0, fl, 0, 1024, e0, hfits, {==}), hflst)
  +hnb = Equal.trans(Bool, Hp.Fl(m, c, 4096), Hs.Hd.has(fl, 4096), False{}, st.fl_of(m, c, tg, 0, fl, 0, 4096, e0, hfits, {==}), hflnb)
  +hdt = Equal.trans(Bool, Hp.Fl(m, c, 512), Hs.Hd.has(fl, 512), El.Term.is_data(t),
    st.fl_of(m, c, tg, 0, fl, 0, 512, e0, hfits, {==}), Equal.trans(Bool, Hs.Hd.has(fl, 512), dat, El.Term.is_data(t), hfldt, hdat))
  +hvf = Equal.trans(Bool, Hp.Fl(m, c, 256), Hs.Hd.has(fl, 256), False{}, st.fl_of(m, c, tg, 0, fl, 0, 256, e0, hfits, {==}), hflvl)
  +hvl = K.bool.or_l(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(ds, t, False{}), K.bool.not_f(Hp.Fl(m, c, 256), hvf))
  +emk = Equal.trans(U32, Hp.V.mask(m, c), Hs.Tbl.mask(tg), 0, st.mask_of(m, c, tg, etg, hnb), emk0)
  +hfv = st.fvok.nz(m, c, tg, 0, etg, htgnz, efv, st.fvkids.m0(m, c, tg, etg, emk0))
  +hst = st.stok.nz(m, c, tg, etg, htgnz, st.ptrs.m0(m, c, emk))
  +hin = st.in.book(x, c, h291, hle)
  +hnz = st.nz.of291(c, h291)
  st.NodeRes{hle, hst_fl, efv, {==}, hval, hdat,
    +d =>
      %Equal.sym(Nat, PG.Nsz(t, 0n), 1n, hsz) : {Hp.V.tm(_, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
      st.vtm.mk(0n, x, m, c, d, t, hnz,
        st.build.tg(0n, x, m, c, d, tg, Hp.V.quan(Hp.Qn(m, c)), t, etg, {==}, eb_fn(c, d, e2, hle, etm)),
        st.vchk.mk(x, m, c, d, t, hnb, hdt, hvl, hqk(Hp.Qn(m, c)), hlf(c, d, e2, efv), hfv, hst)),
    +f => st.within.m0(f, m, c, x, emk, hin),
    lay_out, h291_out}

# 1-child node (Typ, Lam, Prj): mask = 1, fl = 1024, val = True, dat = False
def st.go.mk1(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells,
  +t: Bk.Term, +a: Bk.Term, +tg: U32, +q: U32, +qv: Bk.Quan, +fv: U32,
  +c2: U32, +fv2: U32, +v2: Bool, +d2: Bool,
  +upto: U32, +acc: List<&2, Cr.Cir.Cell>, +tail: List<&2, Bk.Term>,
  +hsz: {PG.Nsz(t, 0n) == 1n+PG.Nsz(a, 0n) : Nat},
  +htg: {U32.is_lt(tg, 64) == True{} : Bool}, +htgnz: {U32.is_zero(tg) == False{} : Bool},
  +hqlt: {U32.is_lt(q, 4) == True{} : Bool}, +emk1: {Hs.Tbl.mask(tg) == 1 : U32},
  hfvlt_fn: {U32.is_lt(fv2, 524288) == True{} : Bool} -> {U32.is_lt(fv, 524288) == True{} : Bool},
  ekids: @+c: U32 -> {Hp.Tg(m, c) == tg : U32} -> {Hp.Fd(2n, m, c) == c2 : U32} -> {Hp.Fv(m, c2) == fv2 : U32} ->
    {Hp.V.fv.kids(m, c) == fv : U32},
  eqv_fn: @+c: U32 -> {Hp.Qn(m, c) == q : U32} -> {Hp.V.quan(Hp.Qn(m, c)) == qv : Bk.Quan},
  hqk_fn: @+c: U32 -> {Hp.Qn(m, c) == q : U32} -> {Hp.V.q.ok(Hp.Qn(m, c), t) == True{} : Bool},
  +hval: {El.Eval.vals(ds, t, False{}) == True{} : Bool},
  +hdat: {El.Term.is_data(t) == False{} : Bool},
  hlf: @+c: U32 -> @+d: Nat -> {Hp.V.leaf.ok(I.Cx.of(ds, k, first), U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t) == True{} : Bool},
  eb_fn: @+c: U32 -> @+d: Nat -> {Hp.Fd(2n, m, c) == c2 : U32} ->
    (@+e: Nat -> {Hp.V.tm(PG.Nsz(a, 0n), I.Cx.of(ds, k, first), m, c2, e) == Some{a} : Maybe<&2, Bk.Term>}) ->
    {Hp.V.build(U32.to_nat(tg), I.Cx.of(ds, k, first), m, c, d, qv,
      e => Hp.V.tm(PG.Nsz(a, 0n), I.Cx.of(ds, k, first), m, Hp.Fd(2n, m, c), e),
      e => Hp.V.tm(PG.Nsz(a, 0n), I.Cx.of(ds, k, first), m, Hp.Fd(3n, m, c), e),
      e => Hp.V.tm(PG.Nsz(a, 0n), I.Cx.of(ds, k, first), m, Hp.Fd(4n, m, c), e)) == Some{t} : Maybe<&2, Bk.Term>},
  +ec: {Cr.Cir.Cells.get(m, U32.sub(c2, 1)) == Cr.Cir.Cell{Mc.Img.header(tg, q, 1024, fv), 0, c2, 0, 0} : Cr.Cir.Cell},
  +hle: {U32.is_le(U32.sub(c2, 1), k) == True{} : Bool},
  +h291: N.Le(291n, U32.to_nat(U32.sub(c2, 1))),
  res2: st.NodeRes<ds, k, first, m, a, c2, fv2, v2, d2, upto, acc, tail>) ->
  st.NodeRes<ds, k, first, m, t, U32.sub(c2, 1), fv, True{}, False{}, upto, acc, tail>:
  match res2:
    case st.NodeRes{_, +st2, +efv2, +fl2, _, _, tm2, w2, lay_out, +h291_out}:
      +x = I.Cx.of(ds, k, first)
      +c = U32.sub(c2, 1)
      +hfvlt = hfvlt_fn(fl2)
      +e0 = st.fd0(m, c, Mc.Img.header(tg, q, 1024, fv), 0, c2, 0, 0, ec)
      +e2 = st.fd2(m, c, Mc.Img.header(tg, q, 1024, fv), 0, c2, 0, 0, ec)
      +hfits = st.fits.mk(tg, q, 1024, fv, htg, hqlt, {==}, hfvlt)
      +etg = st.tg_of(m, c, tg, q, 1024, fv, e0, hfits)
      +eqn = st.qn_of(m, c, tg, q, 1024, fv, e0, hfits)
      +efv = st.fv_of(m, c, tg, q, 1024, fv, e0, hfits)
      +hst_fl = st.fl_of(m, c, tg, q, 1024, fv, 1024, e0, hfits, {==})
      +hnb = st.fl_of(m, c, tg, q, 1024, fv, 4096, e0, hfits, {==})
      +hdt = Equal.trans(Bool, Hp.Fl(m, c, 512), False{}, El.Term.is_data(t),
        st.fl_of(m, c, tg, q, 1024, fv, 512, e0, hfits, {==}), Equal.sym(Bool, El.Term.is_data(t), False{}, hdat))
      +hvl = K.bool.or_r(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(ds, t, False{}), hval)
      +emk = Equal.trans(U32, Hp.V.mask(m, c), Hs.Tbl.mask(tg), 1, st.mask_of(m, c, tg, etg, hnb), emk1)
      +hfv = st.fvok.nz(m, c, tg, fv, etg, htgnz, efv, ekids(c, etg, e2, efv2))
      +hst = st.stok.nz(m, c, tg, etg, htgnz, st.ptrs.m1(m, c, c2, emk, e2, st2))
      +hin = st.in.book(x, c, h291, hle)
      +hnz = st.nz.of291(c, h291)
      st.NodeRes{hle, hst_fl, efv, hfvlt, hval, Equal.sym(Bool, El.Term.is_data(t), False{}, hdat),
        +d =>
          %Equal.sym(Nat, PG.Nsz(t, 0n), 1n+PG.Nsz(a, 0n), hsz) : {Hp.V.tm(_, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
          st.vtm.mk(PG.Nsz(a, 0n), x, m, c, d, t, hnz,
            st.build.tg(PG.Nsz(a, 0n), x, m, c, d, tg, qv, t, etg, eqv_fn(c, eqn), eb_fn(c, d, e2, tm2)),
            st.vchk.mk(x, m, c, d, t, hnb, hdt, hvl, hqk_fn(c, eqn), hlf(c, d), hfv, hst)),
        +f => st.within.m1(f, m, c, c2, x, emk, e2, hin, w2),
        lay_out, h291_out}

# 2-child mask-3 node (Ann, Let, Min, All, App, Sig, Tup)
def st.go.mk2(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells,
  +t: Bk.Term, +a: Bk.Term, +b: Bk.Term, +tg: U32, +q: U32, +qv: Bk.Quan, +fl: U32, +fv: U32, +val: Bool, +dat: Bool,
  +c2: U32, +fv2: U32, +v2: Bool, +d2: Bool,
  +c3: U32, +fv3: U32, +v3: Bool, +d3: Bool,
  +upto: U32, +acc: List<&2, Cr.Cir.Cell>, +tail: List<&2, Bk.Term>, +acc2: List<&2, Cr.Cir.Cell>, +tail2: List<&2, Bk.Term>,
  +hsz: {PG.Nsz(t, 0n) == 1n+PG.Nsz(a, PG.Nsz(b, 0n)) : Nat},
  +htg: {U32.is_lt(tg, 64) == True{} : Bool}, +htgnz: {U32.is_zero(tg) == False{} : Bool},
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
  hlf: @+c: U32 -> @+d: Nat -> {Hp.V.leaf.ok(I.Cx.of(ds, k, first), U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t) == True{} : Bool},
  eb_fn: @+c: U32 -> @+d: Nat -> {Hp.Fd(2n, m, c) == c2 : U32} -> {Hp.Fd(3n, m, c) == c3 : U32} ->
    (@+e: Nat -> {Hp.V.tm(PG.Nsz(a, PG.Nsz(b, 0n)), I.Cx.of(ds, k, first), m, c2, e) == Some{a} : Maybe<&2, Bk.Term>}) ->
    (@+e: Nat -> {Hp.V.tm(PG.Nsz(a, PG.Nsz(b, 0n)), I.Cx.of(ds, k, first), m, c3, e) == Some{b} : Maybe<&2, Bk.Term>}) ->
    {Hp.V.build(U32.to_nat(tg), I.Cx.of(ds, k, first), m, c, d, qv,
      e => Hp.V.tm(PG.Nsz(a, PG.Nsz(b, 0n)), I.Cx.of(ds, k, first), m, Hp.Fd(2n, m, c), e),
      e => Hp.V.tm(PG.Nsz(a, PG.Nsz(b, 0n)), I.Cx.of(ds, k, first), m, Hp.Fd(3n, m, c), e),
      e => Hp.V.tm(PG.Nsz(a, PG.Nsz(b, 0n)), I.Cx.of(ds, k, first), m, Hp.Fd(4n, m, c), e)) == Some{t} : Maybe<&2, Bk.Term>},
  +ec: {Cr.Cir.Cells.get(m, U32.sub(c2, 1)) == Cr.Cir.Cell{Mc.Img.header(tg, q, fl, fv), 0, c2, c3, 0} : Cr.Cir.Cell},
  +hle: {U32.is_le(U32.sub(c2, 1), k) == True{} : Bool},
  +h291: N.Le(291n, U32.to_nat(U32.sub(c2, 1))),
  res2: st.NodeRes<ds, k, first, m, a, c2, fv2, v2, d2, c3, acc2, tail2>,
  res3: st.NodeRes<ds, k, first, m, b, c3, fv3, v3, d3, upto, acc, tail>) ->
  st.NodeRes<ds, k, first, m, t, U32.sub(c2, 1), fv, val, dat, upto, acc, tail>:
  match res2 res3:
    case st.NodeRes{_, +st2, +efv2, +fl2, +vl2, +dt2, tm2, w2, _, _} st.NodeRes{_, +st3, +efv3, +fl3, +vl3, +dt3, tm3, w3, lay_out, +h291_out}:
      +x = I.Cx.of(ds, k, first)
      +c = U32.sub(c2, 1)
      +g = PG.Nsz(a, PG.Nsz(b, 0n))
      +hfvlt = hfvlt_fn(fl2, fl3)
      +hval = hval_fn(vl2, vl3)
      +hdat = hdat_fn(dt2, dt3)
      +hflvl = hflvl_fn(hval)
      +e0 = st.fd0(m, c, Mc.Img.header(tg, q, fl, fv), 0, c2, c3, 0, ec)
      +e2 = st.fd2(m, c, Mc.Img.header(tg, q, fl, fv), 0, c2, c3, 0, ec)
      +e3 = st.fd3(m, c, Mc.Img.header(tg, q, fl, fv), 0, c2, c3, 0, ec)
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
      +emk = Equal.trans(U32, Hp.V.mask(m, c), Hs.Tbl.mask(tg), 3, st.mask_of(m, c, tg, etg, hnb), emk3)
      +hfv = st.fvok.nz(m, c, tg, fv, etg, htgnz, efv, ekids(c, etg, e2, e3, efv2, efv3))
      +hst = st.stok.nz(m, c, tg, etg, htgnz, st.ptrs.m3(m, c, c2, c3, emk, e2, e3, st2, st3))
      +hin = st.in.book(x, c, h291, hle)
      +hnz = st.nz.of291(c, h291)
      st.NodeRes{hle, hst_fl, efv, hfvlt, hval, hdat,
        +d =>
          %Equal.sym(Nat, PG.Nsz(t, 0n), 1n+g, hsz) : {Hp.V.tm(_, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
          st.vtm.mk(g, x, m, c, d, t, hnz,
            st.build.tg(g, x, m, c, d, tg, qv, t, etg, eqv_fn(c, eqn),
              eb_fn(c, d, e2, e3,
                +e => st.vtm.raise(PG.Nsz(a, 0n), g, x, m, c2, e, a, PG.Nsz_mono(a, 0n, PG.Nsz(b, 0n), N.le_zero(PG.Nsz(b, 0n))), tm2(e)),
                +e => st.vtm.raise(PG.Nsz(b, 0n), g, x, m, c3, e, b, PG.Nsz_ge(a, PG.Nsz(b, 0n)), tm3(e)))),
            st.vchk.mk(x, m, c, d, t, hnb, hdt, hvl, hqk_fn(c, eqn), hlf(c, d), hfv, hst)),
        +f => st.within.m3(f, m, c, c2, c3, x, emk, e2, e3, hin, w2, w3),
        lay_out, h291_out}

# 3-child mask-7 node (Eql, Rwt)
def st.go.mk3(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells,
  +t: Bk.Term, +a: Bk.Term, +b: Bk.Term, +g0: Bk.Term, +tg: U32, +fv: U32, +val: Bool,
  +c2: U32, +fv2: U32, +v2: Bool, +d2: Bool,
  +c3: U32, +fv3: U32, +v3: Bool, +d3: Bool,
  +c4: U32, +fv4: U32, +v4: Bool, +d4: Bool,
  +upto: U32, +acc: List<&2, Cr.Cir.Cell>, +tail: List<&2, Bk.Term>,
  +acc2: List<&2, Cr.Cir.Cell>, +tail2: List<&2, Bk.Term>,
  +acc3: List<&2, Cr.Cir.Cell>, +tail3: List<&2, Bk.Term>,
  +hsz: {PG.Nsz(t, 0n) == 1n+PG.Nsz(a, PG.Nsz(b, PG.Nsz(g0, 0n))) : Nat},
  +htg: {U32.is_lt(tg, 64) == True{} : Bool}, +htgnz: {U32.is_zero(tg) == False{} : Bool},
  +emk7: {Hs.Tbl.mask(tg) == 7 : U32},
  +hval: {Bool.or(Bool.not(val), El.Eval.vals(ds, t, False{})) == True{} : Bool},
  +hdat: {El.Term.is_data(t) == False{} : Bool},
  hfvlt_fn: {U32.is_lt(fv2, 524288) == True{} : Bool} ->
    {U32.is_lt(fv3, 524288) == True{} : Bool} ->
    {U32.is_lt(fv4, 524288) == True{} : Bool} ->
    {U32.is_lt(fv, 524288) == True{} : Bool},
  ekids: @+c: U32 -> {Hp.Tg(m, c) == tg : U32} ->
    {Hp.Fd(2n, m, c) == c2 : U32} -> {Hp.Fd(3n, m, c) == c3 : U32} -> {Hp.Fd(4n, m, c) == c4 : U32} ->
    {Hp.Fv(m, c2) == fv2 : U32} -> {Hp.Fv(m, c3) == fv3 : U32} -> {Hp.Fv(m, c4) == fv4 : U32} ->
    {Hp.V.fv.kids(m, c) == fv : U32},
  hqk: @+q: U32 -> {Hp.V.q.ok(q, t) == True{} : Bool},
  hlf: @+c: U32 -> @+d: Nat -> {Hp.V.leaf.ok(I.Cx.of(ds, k, first), U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t) == True{} : Bool},
  eb_fn: @+c: U32 -> @+d: Nat ->
    {Hp.Fd(2n, m, c) == c2 : U32} -> {Hp.Fd(3n, m, c) == c3 : U32} -> {Hp.Fd(4n, m, c) == c4 : U32} ->
    (@+e: Nat -> {Hp.V.tm(PG.Nsz(a, PG.Nsz(b, PG.Nsz(g0, 0n))), I.Cx.of(ds, k, first), m, c2, e) == Some{a} : Maybe<&2, Bk.Term>}) ->
    (@+e: Nat -> {Hp.V.tm(PG.Nsz(a, PG.Nsz(b, PG.Nsz(g0, 0n))), I.Cx.of(ds, k, first), m, c3, e) == Some{b} : Maybe<&2, Bk.Term>}) ->
    (@+e: Nat -> {Hp.V.tm(PG.Nsz(a, PG.Nsz(b, PG.Nsz(g0, 0n))), I.Cx.of(ds, k, first), m, c4, e) == Some{g0} : Maybe<&2, Bk.Term>}) ->
    {Hp.V.build(U32.to_nat(tg), I.Cx.of(ds, k, first), m, c, d, Hp.V.quan(Hp.Qn(m, c)),
      e => Hp.V.tm(PG.Nsz(a, PG.Nsz(b, PG.Nsz(g0, 0n))), I.Cx.of(ds, k, first), m, Hp.Fd(2n, m, c), e),
      e => Hp.V.tm(PG.Nsz(a, PG.Nsz(b, PG.Nsz(g0, 0n))), I.Cx.of(ds, k, first), m, Hp.Fd(3n, m, c), e),
      e => Hp.V.tm(PG.Nsz(a, PG.Nsz(b, PG.Nsz(g0, 0n))), I.Cx.of(ds, k, first), m, Hp.Fd(4n, m, c), e)) == Some{t} : Maybe<&2, Bk.Term>},
  +ec: {Cr.Cir.Cells.get(m, U32.sub(c2, 1)) == Cr.Cir.Cell{Mc.Img.header(tg, 0, 1024, fv), 0, c2, c3, c4} : Cr.Cir.Cell},
  +hle: {U32.is_le(U32.sub(c2, 1), k) == True{} : Bool},
  +h291: N.Le(291n, U32.to_nat(U32.sub(c2, 1))),
  res2: st.NodeRes<ds, k, first, m, a, c2, fv2, v2, d2, c3, acc2, tail2>,
  res3: st.NodeRes<ds, k, first, m, b, c3, fv3, v3, d3, c4, acc3, tail3>,
  res4: st.NodeRes<ds, k, first, m, g0, c4, fv4, v4, d4, upto, acc, tail>) ->
  st.NodeRes<ds, k, first, m, t, U32.sub(c2, 1), fv, val, False{}, upto, acc, tail>:
  match res2 res3 res4:
    case st.NodeRes{_, +st2, +efv2, +fl2, _, _, tm2, w2, _, _} st.NodeRes{_, +st3, +efv3, +fl3, _, _, tm3, w3, _, _} st.NodeRes{_, +st4, +efv4, +fl4, _, _, tm4, w4, lay_out, +h291_out}:
      +x = I.Cx.of(ds, k, first)
      +c = U32.sub(c2, 1)
      +g = PG.Nsz(a, PG.Nsz(b, PG.Nsz(g0, 0n)))
      +hfvlt = hfvlt_fn(fl2, fl3, fl4)
      +e0 = st.fd0(m, c, Mc.Img.header(tg, 0, 1024, fv), 0, c2, c3, c4, ec)
      +e2 = st.fd2(m, c, Mc.Img.header(tg, 0, 1024, fv), 0, c2, c3, c4, ec)
      +e3 = st.fd3(m, c, Mc.Img.header(tg, 0, 1024, fv), 0, c2, c3, c4, ec)
      +e4 = st.fd4(m, c, Mc.Img.header(tg, 0, 1024, fv), 0, c2, c3, c4, ec)
      +hfits = st.fits.mk(tg, 0, 1024, fv, htg, {==}, {==}, hfvlt)
      +etg = st.tg_of(m, c, tg, 0, 1024, fv, e0, hfits)
      +efv = st.fv_of(m, c, tg, 0, 1024, fv, e0, hfits)
      +hst_fl = st.fl_of(m, c, tg, 0, 1024, fv, 1024, e0, hfits, {==})
      +hnb = st.fl_of(m, c, tg, 0, 1024, fv, 4096, e0, hfits, {==})
      +hdt = Equal.trans(Bool, Hp.Fl(m, c, 512), False{}, El.Term.is_data(t),
        st.fl_of(m, c, tg, 0, 1024, fv, 512, e0, hfits, {==}), Equal.sym(Bool, El.Term.is_data(t), False{}, hdat))
      +hvl = K.bool.or_l(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(ds, t, False{}),
        K.bool.not_f(Hp.Fl(m, c, 256), st.fl_of(m, c, tg, 0, 1024, fv, 256, e0, hfits, {==})))
      +emk = Equal.trans(U32, Hp.V.mask(m, c), Hs.Tbl.mask(tg), 7, st.mask_of(m, c, tg, etg, hnb), emk7)
      +hfv = st.fvok.nz(m, c, tg, fv, etg, htgnz, efv, ekids(c, etg, e2, e3, e4, efv2, efv3, efv4))
      +hst = st.stok.nz(m, c, tg, etg, htgnz, st.ptrs.m7(m, c, c2, c3, c4, emk, e2, e3, e4, st2, st3, st4))
      +hin = st.in.book(x, c, h291, hle)
      +hnz = st.nz.of291(c, h291)
      +hbg = PG.Nsz_ge(a, PG.Nsz(b, PG.Nsz(g0, 0n)))
      st.NodeRes{hle, hst_fl, efv, hfvlt, hval, Equal.sym(Bool, El.Term.is_data(t), False{}, hdat),
        +d =>
          %Equal.sym(Nat, PG.Nsz(t, 0n), 1n+g, hsz) : {Hp.V.tm(_, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
          st.vtm.mk(g, x, m, c, d, t, hnz,
            st.build.tg(g, x, m, c, d, tg, Hp.V.quan(Hp.Qn(m, c)), t, etg, {==},
              eb_fn(c, d, e2, e3, e4,
                +e => st.vtm.raise(PG.Nsz(a, 0n), g, x, m, c2, e, a, PG.Nsz_mono(a, 0n, PG.Nsz(b, PG.Nsz(g0, 0n)), N.le_zero(PG.Nsz(b, PG.Nsz(g0, 0n)))), tm2(e)),
                +e => st.vtm.raise(PG.Nsz(b, 0n), g, x, m, c3, e, b,
                  N.le_trans(PG.Nsz(b, 0n), PG.Nsz(b, PG.Nsz(g0, 0n)), g, PG.Nsz_mono(b, 0n, PG.Nsz(g0, 0n), N.le_zero(PG.Nsz(g0, 0n))), hbg), tm3(e)),
                +e => st.vtm.raise(PG.Nsz(g0, 0n), g, x, m, c4, e, g0,
                  N.le_trans(PG.Nsz(g0, 0n), PG.Nsz(b, PG.Nsz(g0, 0n)), g, PG.Nsz_ge(b, PG.Nsz(g0, 0n)), hbg), tm4(e)))),
            st.vchk.mk(x, m, c, d, t, hnb, hdt, hvl, hqk(Hp.Qn(m, c)), hlf(c, d), hfv, hst)),
        +f => st.within.m7(f, m, c, c2, c3, c4, x, emk, e2, e3, e4, hin, w2, w3, w4),
        lay_out, h291_out}

# Mat node (tag 14, mask 6, id in field 2, h in field 3, mm in field 4)
def st.go.mat(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells,
  +nm: List<&2, Word(8n)>, +h: Bk.Term, +mm: Bk.Term,
  +ch: U32, +fvh: U32, +vh: Bool, +dh: Bool,
  +cm: U32, +fvm: U32, +vm: Bool, +dm: Bool,
  +upto: U32, +acc: List<&2, Cr.Cir.Cell>, +tail: List<&2, Bk.Term>,
  +accm: List<&2, Cr.Cir.Cell>, +tailm: List<&2, Bk.Term>,
  +ev: {Hp.V.name(Mc.Img.known(Mc.Img.names.defs(ds)), Mc.Img.trie.find(st.ids(ds), nm)) == Some{nm} : Maybe<&2, List<&2, Word(8n)>>},
  +ei: {Mc.Img.trie.find(st.ids(ds), nm) == Mc.Img.id(Mc.Img.known(Mc.Img.names.defs(ds)), nm, 0) : U32},
  +ec: {Cr.Cir.Cells.get(m, U32.sub(ch, 1)) == Cr.Cir.Cell{Mc.Img.header(14, 0, 1024, U32.max(fvh, fvm)), 0, Mc.Img.trie.find(st.ids(ds), nm), ch, cm} : Cr.Cir.Cell},
  +hle: {U32.is_le(U32.sub(ch, 1), k) == True{} : Bool},
  +h291: N.Le(291n, U32.to_nat(U32.sub(ch, 1))),
  res_h: st.NodeRes<ds, k, first, m, h, ch, fvh, vh, dh, cm, accm, tailm>,
  res_m: st.NodeRes<ds, k, first, m, mm, cm, fvm, vm, dm, upto, acc, tail>) ->
  st.NodeRes<ds, k, first, m, Bk.Term.Mat{nm, h, mm}, U32.sub(ch, 1), U32.max(fvh, fvm), True{}, False{}, upto, acc, tail>:
  match res_h res_m:
    case st.NodeRes{_, +st_h, +fv_h, +fl_h, _, _, tm_h, w_h, _, _} st.NodeRes{_, +st_m, +fv_m, +fl_m, _, _, tm_m, w_m, lay_out, +h291_out}:
      +x = I.Cx.of(ds, k, first)
      +ks = Mc.Img.known(Mc.Img.names.defs(ds))
      +id = Mc.Img.trie.find(st.ids(ds), nm)
      +c = U32.sub(ch, 1)
      +fv = U32.max(fvh, fvm)
      +g = PG.Nsz(h, PG.Nsz(mm, 0n))
      +e0 = st.fd0(m, c, Mc.Img.header(14, 0, 1024, fv), 0, id, ch, cm, ec)
      +e2 = st.fd2(m, c, Mc.Img.header(14, 0, 1024, fv), 0, id, ch, cm, ec)
      +e3 = st.fd3(m, c, Mc.Img.header(14, 0, 1024, fv), 0, id, ch, cm, ec)
      +e4 = st.fd4(m, c, Mc.Img.header(14, 0, 1024, fv), 0, id, ch, cm, ec)
      +hfvlt = st.fv.max_lt(fvh, fvm, fl_h, fl_m)
      +hfits = st.fits.mk(14, 0, 1024, fv, {==}, {==}, {==}, hfvlt)
      +etg = st.tg_of(m, c, 14, 0, 1024, fv, e0, hfits)
      +efv = st.fv_of(m, c, 14, 0, 1024, fv, e0, hfits)
      +hst_fl = st.fl_of(m, c, 14, 0, 1024, fv, 1024, e0, hfits, {==})
      +hnb = st.fl_of(m, c, 14, 0, 1024, fv, 4096, e0, hfits, {==})
      +hdt = st.fl_of(m, c, 14, 0, 1024, fv, 512, e0, hfits, {==})
      +hvl = K.bool.or_r(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(ds, Bk.Term.Mat{nm, h, mm}, False{}), {==})
      +emk = st.mask_of(m, c, 14, etg, hnb)
      +hfv = st.fvok.nz(m, c, 14, fv, etg, {==}, efv,
        st.fvkids.m6(m, c, 14, ch, cm, fvh, fvm, etg, {==}, {==}, {==}, e3, e4, fv_h, fv_m))
      +hst = st.stok.nz(m, c, 14, etg, {==}, st.ptrs.m6(m, c, ch, cm, emk, e3, e4, st_h, st_m))
      +hlf = img.u32.eq_of(Hp.Fd(2n, m, c), Mc.Img.id(ks, nm, 0),
        Equal.trans(U32, Hp.Fd(2n, m, c), id, Mc.Img.id(ks, nm, 0), e2, ei))
      +en = Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Hp.V.name(ks, Hp.Fd(2n, m, c)), Hp.V.name(ks, id), Some{nm},
        Equal.cong(U32, Maybe<&2, List<&2, Word(8n)>>, z => Hp.V.name(ks, z), Hp.Fd(2n, m, c), id, e2), ev)
      +hin = st.in.book(x, c, h291, hle)
      +hnz = st.nz.of291(c, h291)
      st.NodeRes{hle, hst_fl, efv, hfvlt, {==}, {==},
        +d =>
          +eh = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(g, x, m, ch, d), Some{h},
            Equal.cong(U32, Maybe<&2, Bk.Term>, z => Hp.V.tm(g, x, m, z, d), Hp.Fd(3n, m, c), ch, e3),
            st.vtm.raise(PG.Nsz(h, 0n), g, x, m, ch, d, h, PG.Nsz_mono(h, 0n, PG.Nsz(mm, 0n), N.le_zero(PG.Nsz(mm, 0n))), tm_h(d)))
          +em = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), d), Hp.V.tm(g, x, m, cm, d), Some{mm},
            Equal.cong(U32, Maybe<&2, Bk.Term>, z => Hp.V.tm(g, x, m, z, d), Hp.Fd(4n, m, c), cm, e4),
            st.vtm.raise(PG.Nsz(mm, 0n), g, x, m, cm, d, mm, PG.Nsz_ge(h, PG.Nsz(mm, 0n)), tm_m(d)))
          +eb0 = {
            %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Hp.V.name(ks, Hp.Fd(2n, m, c)), Some{nm}, en) :
              {Hp.V.mat(_, Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), d)) == Some{Bk.Term.Mat{nm, h, mm}} : Maybe<&2, Bk.Term>}
            %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), d), Some{h}, eh) :
              {Hp.V.mat(Some{nm}, _, Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), d)) == Some{Bk.Term.Mat{nm, h, mm}} : Maybe<&2, Bk.Term>}
            %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), d), Some{mm}, em) :
              {Hp.V.mat(Some{nm}, Some{h}, _) == Some{Bk.Term.Mat{nm, h, mm}} : Maybe<&2, Bk.Term>}
            {==}
          : {Hp.V.mat(Hp.V.name(ks, Hp.Fd(2n, m, c)), Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), d)) == Some{Bk.Term.Mat{nm, h, mm}} : Maybe<&2, Bk.Term>}}
          st.vtm.mk(g, x, m, c, d, Bk.Term.Mat{nm, h, mm}, hnz,
            st.build.tg(g, x, m, c, d, 14, Hp.V.quan(Hp.Qn(m, c)), Bk.Term.Mat{nm, h, mm}, etg, {==}, eb0),
            st.vchk.mk(x, m, c, d, Bk.Term.Mat{nm, h, mm}, hnb, hdt, hvl, {==}, hlf, hfv, hst)),
        +f => st.within.m6(f, m, c, ch, cm, x, emk, e3, e4, hin, w_h, w_m),
        lay_out, h291_out}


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

def st.allin.names(t: Bk.Term, +acc: List<&2, List<&2, Word(8n)>>, +ys: List<&2, List<&2, Word(8n)>>,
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
    case Bk.Term.Tup{_, +a, +b}:
      st.allin.names(b, acc, ys, st.allin.names(a, Mc.Img.names(b, acc), ys, h))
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
  +h0 = st.allin.refl(xs)
  +h1 = st.allin.cons(Pg.Program.name.main(), xs, xs, h0)
  +h2 = st.allin.cons(El.Quan.name(Bk.Quan.Q2{}), xs, Con{Pg.Program.name.main(), xs}, h1)
  +h3 = st.allin.cons(El.Quan.name(Bk.Quan.Q1{}), xs, Con{El.Quan.name(Bk.Quan.Q2{}), Con{Pg.Program.name.main(), xs}}, h2)
  +h4 = st.allin.cons(El.Quan.name(Bk.Quan.Q0{}), xs, Con{El.Quan.name(Bk.Quan.Q1{}), Con{El.Quan.name(Bk.Quan.Q2{}), Con{Pg.Program.name.main(), xs}}}, h3)
  +h5 = st.allin.cons(Pg.Program.name.false(), xs, Con{El.Quan.name(Bk.Quan.Q0{}), Con{El.Quan.name(Bk.Quan.Q1{}), Con{El.Quan.name(Bk.Quan.Q2{}), Con{Pg.Program.name.main(), xs}}}}, h4)
  +h6 = st.allin.cons(Pg.Program.name.true(), xs, Con{Pg.Program.name.false(), Con{El.Quan.name(Bk.Quan.Q0{}), Con{El.Quan.name(Bk.Quan.Q1{}), Con{El.Quan.name(Bk.Quan.Q2{}), Con{Pg.Program.name.main(), xs}}}}}, h5)
  +h7 = st.allin.cons(Pg.Program.name.wcon(), xs, Con{Pg.Program.name.true(), Con{Pg.Program.name.false(), Con{El.Quan.name(Bk.Quan.Q0{}), Con{El.Quan.name(Bk.Quan.Q1{}), Con{El.Quan.name(Bk.Quan.Q2{}), Con{Pg.Program.name.main(), xs}}}}}}, h6)
  +h8 = st.allin.cons(Pg.Program.name.wnil(), xs, Con{Pg.Program.name.wcon(), Con{Pg.Program.name.true(), Con{Pg.Program.name.false(), Con{El.Quan.name(Bk.Quan.Q0{}), Con{El.Quan.name(Bk.Quan.Q1{}), Con{El.Quan.name(Bk.Quan.Q2{}), Con{Pg.Program.name.main(), xs}}}}}}}, h7)
  +h9 = st.allin.cons(Pg.Program.name.con(), xs, Con{Pg.Program.name.wnil(), Con{Pg.Program.name.wcon(), Con{Pg.Program.name.true(), Con{Pg.Program.name.false(), Con{El.Quan.name(Bk.Quan.Q0{}), Con{El.Quan.name(Bk.Quan.Q1{}), Con{El.Quan.name(Bk.Quan.Q2{}), Con{Pg.Program.name.main(), xs}}}}}}}}, h8)
  +h10 = st.allin.cons(Pg.Program.name.nil(), xs, Con{Pg.Program.name.con(), Con{Pg.Program.name.wnil(), Con{Pg.Program.name.wcon(), Con{Pg.Program.name.true(), Con{Pg.Program.name.false(), Con{El.Quan.name(Bk.Quan.Q0{}), Con{El.Quan.name(Bk.Quan.Q1{}), Con{El.Quan.name(Bk.Quan.Q2{}), Con{Pg.Program.name.main(), xs}}}}}}}}}, h9)
  st.allin.cons(Pg.Program.name.unit(), xs, Con{Pg.Program.name.nil(), Con{Pg.Program.name.con(), Con{Pg.Program.name.wnil(), Con{Pg.Program.name.wcon(), Con{Pg.Program.name.true(), Con{Pg.Program.name.false(), Con{El.Quan.name(Bk.Quan.Q0{}), Con{El.Quan.name(Bk.Quan.Q1{}), Con{El.Quan.name(Bk.Quan.Q2{}), Con{Pg.Program.name.main(), xs}}}}}}}}}}, h10)

# Main term induction for Mc.Img.go
def st.go.ok(t: Bk.Term, +ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells, +M: U32, +M1: U32,
  +hkm: N.Le(1n+U32.to_nat(k), U32.to_nat(M)),
  +hkn: N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(Mc.Img.names.defs(ds))), U32.to_nat(M)),
  +upto: U32, +acc: List<&2, Cr.Cir.Cell>, +tail: List<&2, Bk.Term>, +nacc: List<&2, List<&2, Word(8n)>>,
  +hsub: st.AllIn(Mc.Img.names(t, nacc), Mc.Img.known(Mc.Img.names.defs(ds))),
  +hvb: N.Le(st.vb.t(t, 0n), U32.to_nat(M1)),
  lay: st.Lay(Mc.Img.Out.cells(Mc.Img.go(t, st.ids(ds), st.refs(ds), upto, acc)), I.Cx.pre(t, tail), m, I.Cx.terms(ds), k,
    Mc.Img.Out.at(Mc.Img.go(t, st.ids(ds), st.refs(ds), upto, acc))),
  +h291: N.Le(291n, U32.to_nat(Mc.Img.Out.at(Mc.Img.go(t, st.ids(ds), st.refs(ds), upto, acc))))) ->
  st.NodeRes<ds, k, first, m, t,
    Mc.Img.Out.at(Mc.Img.go(t, st.ids(ds), st.refs(ds), upto, acc)),
    Mc.Img.Out.fv(Mc.Img.go(t, st.ids(ds), st.refs(ds), upto, acc)),
    Mc.Img.Out.value(Mc.Img.go(t, st.ids(ds), st.refs(ds), upto, acc)),
    Mc.Img.Out.data(Mc.Img.go(t, st.ids(ds), st.refs(ds), upto, acc)),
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
      +h291_out = st.ge291.rew(U32.inc(c), upto, einc, st.inc.ge291(c, k, M, h291, hle, hkm))
      +e0 = st.fd0(m, c, Mc.Img.header(0, 0, 1024, fv), 0, u, 0, 0, ec)
      +e2 = st.fd2(m, c, Mc.Img.header(0, 0, 1024, fv), 0, u, 0, 0, ec)
      +hfvlt = st.fv.var_lt(u)
      +hfits = st.fits.mk(0, 0, 1024, fv, {==}, {==}, {==}, hfvlt)
      +etg = st.tg_of(m, c, 0, 0, 1024, fv, e0, hfits)
      +efv = st.fv_of(m, c, 0, 0, 1024, fv, e0, hfits)
      +hst_fl = st.fl_of(m, c, 0, 0, 1024, fv, 1024, e0, hfits, {==})
      +hnb = st.fl_of(m, c, 0, 0, 1024, fv, 4096, e0, hfits, {==})
      +hdt = st.fl_of(m, c, 0, 0, 1024, fv, 512, e0, hfits, {==})
      +hvl = K.bool.or_l(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(ds, Bk.Term.Var{i}, False{}),
        K.bool.not_f(Hp.Fl(m, c, 256), st.fl_of(m, c, 0, 0, 1024, fv, 256, e0, hfits, {==})))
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
      +hin = st.in.book(x, c, h291, hle)
      +hnz = st.nz.of291(c, h291)
      st.NodeRes{hle, hst_fl, efv, hfvlt, {==}, {==},
        +d =>
          +eb0 = {
            %Equal.sym(Bool, U32.is_zero(Hp.Fv(m, c)), False{}, hnz_fv) :
              {Some{Bk.Term.Var{Bool.pick(Nat, _, d, U32.to_nat(Hp.Fd(2n, m, c)))}} == Some{Bk.Term.Var{i}} : Maybe<&2, Bk.Term>}
            %Equal.sym(Nat, U32.to_nat(Hp.Fd(2n, m, c)), i, etn) :
              {Some{Bk.Term.Var{_}} == Some{Bk.Term.Var{i}} : Maybe<&2, Bk.Term>}
            {==}
          : {Hp.V.build(0n, x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
              e => Hp.V.tm(0n, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(0n, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(0n, x, m, Hp.Fd(4n, m, c), e)) == Some{Bk.Term.Var{i}} : Maybe<&2, Bk.Term>}}
          +hlf = {
            %Equal.sym(Bool, U32.is_zero(Hp.Fv(m, c)), False{}, hnz_fv) :
              {Bool.pick(Bool, _, Nat.is_eq(i, d), Nat.is_eq(i, U32.to_nat(Hp.Fd(2n, m, c)))) == True{} : Bool}
            %Equal.sym(Nat, U32.to_nat(Hp.Fd(2n, m, c)), i, etn) :
              {Nat.is_eq(i, _) == True{} : Bool}
            st.nat.eq_refl(i)
          : {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, Bk.Term.Var{i}) == True{} : Bool}}
          st.vtm.mk(0n, x, m, c, d, Bk.Term.Var{i}, hnz,
            st.build.tg(0n, x, m, c, d, 0, Hp.V.quan(Hp.Qn(m, c)), Bk.Term.Var{i}, etg, {==}, eb0),
            st.vchk.mk(x, m, c, d, Bk.Term.Var{i}, hnb, hdt, hvl, {==}, hlf, hfv, hst)),
        +f => st.within.m0(f, m, c, x, emk, hin),
        lay_out, h291_out}
    case Bk.Term.Ref{+nm}:
      +er = st.tr.find.refs(Mc.Img.defs(ds, Mc.I.book()), nm)
      st.go.mk0(ds, k, first, m, M, hkm, Bk.Term.Ref{nm}, 1, 1024, Mc.Img.trie.find(st.refs(ds), nm), False{}, False{},
        upto, acc, tail, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, +q => {==},
        +c => +d => e2 => _ => img.u32.eq_of(Hp.Fd(2n, m, c), Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), nm),
          Equal.trans(U32, Hp.Fd(2n, m, c), Mc.Img.trie.find(st.refs(ds), nm), Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), nm), e2, er)),
        +c => +d => _ => hle => etm =>
          %Equal.sym(Bool, U32.is_le(c, k), True{}, hle) : {Hp.V.ref(_, Hp.V.img.at(I.Cx.terms(ds), c)) == Some{Bk.Term.Ref{nm}} : Maybe<&2, Bk.Term>}
          %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.img.at(I.Cx.terms(ds), c), Some{Bk.Term.Ref{nm}}, etm) : {Hp.V.ref(True{}, _) == Some{Bk.Term.Ref{nm}} : Maybe<&2, Bk.Term>}
          {==},
        lay, h291)
    case Bk.Term.Ann{+a, +b}:
      (+ec, r1) = lay
      (_, r2) = r1
      (pl, lay1) = r2
      (_, hle_n) = pl
      +ob = Mc.Img.go(b, st.ids(ds), st.refs(ds), upto, acc)
      +oa = Mc.Img.go(a, st.ids(ds), st.refs(ds), Mc.Img.Out.at(ob), Mc.Img.Out.cells(ob))
      +ca = Mc.Img.Out.at(oa)
      +cb = Mc.Img.Out.at(ob)
      +hle = st.le.to(U32.sub(ca, 1), k, hle_n)
      +einc = st.u32.dec_inc(ca)
      +laya = st.lay.rew(Mc.Img.Out.cells(oa), I.Cx.pre(a, I.Cx.pre(b, tail)), m, I.Cx.terms(ds), k, U32.inc(U32.sub(ca, 1)), ca, einc, lay1)
      +h291a = st.ge291.rew(U32.inc(U32.sub(ca, 1)), ca, einc, st.inc.ge291(U32.sub(ca, 1), k, M, h291, hle, hkm))
      +hva = st.vb.l2(a, b, U32.to_nat(M1), hvb)
      +hvb2 = st.vb.r2(a, b, U32.to_nat(M1), hvb)
      +hsub_b = st.allin.names(a, Mc.Img.names(b, nacc), Mc.Img.known(Mc.Img.names.defs(ds)), hsub)
      st.nres.bind(ds, k, first, m, a, ca, Mc.Img.Out.fv(oa), Mc.Img.Out.value(oa), Mc.Img.Out.data(oa), cb, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail),
        st.NodeRes<ds, k, first, m, Bk.Term.Ann{a, b}, U32.sub(ca, 1), U32.max(Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob)), False{}, False{}, upto, acc, tail>,
        st.go.ok(a, ds, k, first, m, M, M1, hkm, hkn, cb, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail), Mc.Img.names(b, nacc), hsub, hva, laya, h291a),
        +lay_b => +h291_b => res_a =>
          st.go.mk2(ds, k, first, m, Bk.Term.Ann{a, b}, a, b, 2, 0, Bk.Quan.Q0{}, 1024, U32.max(Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob)), False{}, False{},
            ca, Mc.Img.Out.fv(oa), Mc.Img.Out.value(oa), Mc.Img.Out.data(oa),
            cb, Mc.Img.Out.fv(ob), Mc.Img.Out.value(ob), Mc.Img.Out.data(ob),
            upto, acc, tail, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail),
            {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==},
            _ => {==}, _ => _ => {==}, _ => _ => {==},
            fl_a => fl_b => st.fv.max_lt(Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob), fl_a, fl_b),
            +c => etg => e2 => e3 => ef2 => ef3 => st.fvkids.m3.b0(m, c, 2, ca, cb, Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob), etg, {==}, {==}, {==}, e2, e3, ef2, ef3),
            +c => eqn => st.vquan.eq(m, c, Bk.Quan.Q0{}, eqn),
            +c => _ => {==}, +c => +d => {==},
            +c => +d => e2 => e3 => fa => fb => st.build.mk2(PG.Nsz(a, PG.Nsz(b, 0n)), I.Cx.of(ds, k, first), m, c, ca, cb, d, d, a, b, u => v => Bk.Term.Ann{u, v}, e2, e3, fa(d), fb(d)),
            ec, hle, h291, res_a, st.go.ok(b, ds, k, first, m, M, M1, hkm, hkn, upto, acc, tail, nacc, hsub_b, hvb2, lay_b, h291_b)))
    case Bk.Term.Let{+q, +v, +f}:
      (+ec, r1) = lay
      (_, r2) = r1
      (pl, lay1) = r2
      (_, hle_n) = pl
      +of = Mc.Img.go(f, st.ids(ds), st.refs(ds), upto, acc)
      +ov = Mc.Img.go(v, st.ids(ds), st.refs(ds), Mc.Img.Out.at(of), Mc.Img.Out.cells(of))
      +cv = Mc.Img.Out.at(ov)
      +cf = Mc.Img.Out.at(of)
      +hle = st.le.to(U32.sub(cv, 1), k, hle_n)
      +einc = st.u32.dec_inc(cv)
      +layv = st.lay.rew(Mc.Img.Out.cells(ov), I.Cx.pre(v, I.Cx.pre(f, tail)), m, I.Cx.terms(ds), k, U32.inc(U32.sub(cv, 1)), cv, einc, lay1)
      +h291v = st.ge291.rew(U32.inc(U32.sub(cv, 1)), cv, einc, st.inc.ge291(U32.sub(cv, 1), k, M, h291, hle, hkm))
      +hvv = st.vb.l2(v, f, U32.to_nat(M1), hvb)
      +hvf = st.vb.r2(v, f, U32.to_nat(M1), hvb)
      +hsub_f = st.allin.names(v, Mc.Img.names(f, nacc), Mc.Img.known(Mc.Img.names.defs(ds)), hsub)
      st.nres.bind(ds, k, first, m, v, cv, Mc.Img.Out.fv(ov), Mc.Img.Out.value(ov), Mc.Img.Out.data(ov), cf, Mc.Img.Out.cells(of), I.Cx.pre(f, tail),
        st.NodeRes<ds, k, first, m, Bk.Term.Let{q, v, f}, U32.sub(cv, 1), U32.max(Mc.Img.Out.fv(ov), Mc.Img.down(Mc.Img.Out.fv(of), 1)), False{}, False{}, upto, acc, tail>,
        st.go.ok(v, ds, k, first, m, M, M1, hkm, hkn, cf, Mc.Img.Out.cells(of), I.Cx.pre(f, tail), Mc.Img.names(f, nacc), hsub, hvv, layv, h291v),
        +lay_f => +h291_f => res_v =>
          st.go.mk2(ds, k, first, m, Bk.Term.Let{q, v, f}, v, f, 3, Mc.Img.quan(q), q, 1024, U32.max(Mc.Img.Out.fv(ov), Mc.Img.down(Mc.Img.Out.fv(of), 1)), False{}, False{},
            cv, Mc.Img.Out.fv(ov), Mc.Img.Out.value(ov), Mc.Img.Out.data(ov),
            cf, Mc.Img.Out.fv(of), Mc.Img.Out.value(of), Mc.Img.Out.data(of),
            upto, acc, tail, Mc.Img.Out.cells(of), I.Cx.pre(f, tail),
            {==}, {==}, {==}, st.quan_lt(q), {==}, {==}, {==}, {==}, {==},
            _ => {==}, _ => _ => {==}, _ => _ => {==},
            fl_v => fl_f => st.fv.max_lt(Mc.Img.Out.fv(ov), Mc.Img.down(Mc.Img.Out.fv(of), 1), fl_v, st.fv.down1_lt(Mc.Img.Out.fv(of), fl_f)),
            +c => etg => e2 => e3 => ef2 => ef3 => st.fvkids.m3(m, c, 3, cv, cf, Mc.Img.Out.fv(ov), Mc.Img.Out.fv(of), 1, etg, {==}, {==}, {==}, e2, e3, ef2, ef3),
            +c => eqn => st.vquan.eq(m, c, q, eqn),
            +c => eqn => img.u32.eq_of(Hp.Qn(m, c), Mc.Img.quan(q), eqn),
            +c => +d => {==},
            +c => +d => e2 => e3 => fa => fb => st.build.mk2(PG.Nsz(v, PG.Nsz(f, 0n)), I.Cx.of(ds, k, first), m, c, cv, cf, d, 1n+d, v, f, u => w => Bk.Term.Let{q, u, w}, e2, e3, fa(d), fb(1n+d)),
            ec, hle, h291, res_v, st.go.ok(f, ds, k, first, m, M, M1, hkm, hkn, upto, acc, tail, nacc, hsub_f, hvf, lay_f, h291_f)))
    case Bk.Term.Typ{+a}:
      (+ec, r1) = lay
      (_, r2) = r1
      (pl, lay1) = r2
      (_, hle_n) = pl
      +oa = Mc.Img.go(a, st.ids(ds), st.refs(ds), upto, acc)
      +ca = Mc.Img.Out.at(oa)
      +hle = st.le.to(U32.sub(ca, 1), k, hle_n)
      +einc = st.u32.dec_inc(ca)
      +laya = st.lay.rew(Mc.Img.Out.cells(oa), I.Cx.pre(a, tail), m, I.Cx.terms(ds), k, U32.inc(U32.sub(ca, 1)), ca, einc, lay1)
      +h291a = st.ge291.rew(U32.inc(U32.sub(ca, 1)), ca, einc, st.inc.ge291(U32.sub(ca, 1), k, M, h291, hle, hkm))
      st.go.mk1(ds, k, first, m, Bk.Term.Typ{a}, a, 4, 0, Bk.Quan.Q0{}, Mc.Img.Out.fv(oa),
        ca, Mc.Img.Out.fv(oa), Mc.Img.Out.value(oa), Mc.Img.Out.data(oa), upto, acc, tail,
        {==}, {==}, {==}, {==}, {==}, fl_a => fl_a,
        +c => etg => e2 => ef2 => st.fvkids.m1.b0(m, c, 4, ca, Mc.Img.Out.fv(oa), etg, {==}, {==}, e2, ef2),
        +c => eqn => st.vquan.eq(m, c, Bk.Quan.Q0{}, eqn),
        +c => _ => {==}, {==}, {==}, +c => +d => {==},
        +c => +d => e2 => fa => st.build.mk1(PG.Nsz(a, 0n), I.Cx.of(ds, k, first), m, c, ca, d, a, u => Bk.Term.Typ{u}, e2, fa(d)),
        ec, hle, h291, st.go.ok(a, ds, k, first, m, M, M1, hkm, hkn, upto, acc, tail, nacc, hsub, hvb, laya, h291a))
    case Bk.Term.Min{+a, +b}:
      (+ec, r1) = lay
      (_, r2) = r1
      (pl, lay1) = r2
      (_, hle_n) = pl
      +ob = Mc.Img.go(b, st.ids(ds), st.refs(ds), upto, acc)
      +oa = Mc.Img.go(a, st.ids(ds), st.refs(ds), Mc.Img.Out.at(ob), Mc.Img.Out.cells(ob))
      +ca = Mc.Img.Out.at(oa)
      +cb = Mc.Img.Out.at(ob)
      +hle = st.le.to(U32.sub(ca, 1), k, hle_n)
      +einc = st.u32.dec_inc(ca)
      +laya = st.lay.rew(Mc.Img.Out.cells(oa), I.Cx.pre(a, I.Cx.pre(b, tail)), m, I.Cx.terms(ds), k, U32.inc(U32.sub(ca, 1)), ca, einc, lay1)
      +h291a = st.ge291.rew(U32.inc(U32.sub(ca, 1)), ca, einc, st.inc.ge291(U32.sub(ca, 1), k, M, h291, hle, hkm))
      +hva = st.vb.l2(a, b, U32.to_nat(M1), hvb)
      +hvb2 = st.vb.r2(a, b, U32.to_nat(M1), hvb)
      +hsub_b = st.allin.names(a, Mc.Img.names(b, nacc), Mc.Img.known(Mc.Img.names.defs(ds)), hsub)
      st.nres.bind(ds, k, first, m, a, ca, Mc.Img.Out.fv(oa), Mc.Img.Out.value(oa), Mc.Img.Out.data(oa), cb, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail),
        st.NodeRes<ds, k, first, m, Bk.Term.Min{a, b}, U32.sub(ca, 1), U32.max(Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob)), False{}, False{}, upto, acc, tail>,
        st.go.ok(a, ds, k, first, m, M, M1, hkm, hkn, cb, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail), Mc.Img.names(b, nacc), hsub, hva, laya, h291a),
        +lay_b => +h291_b => res_a =>
          st.go.mk2(ds, k, first, m, Bk.Term.Min{a, b}, a, b, 5, 0, Bk.Quan.Q0{}, 1024, U32.max(Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob)), False{}, False{},
            ca, Mc.Img.Out.fv(oa), Mc.Img.Out.value(oa), Mc.Img.Out.data(oa),
            cb, Mc.Img.Out.fv(ob), Mc.Img.Out.value(ob), Mc.Img.Out.data(ob),
            upto, acc, tail, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail),
            {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==},
            _ => {==}, _ => _ => {==}, _ => _ => {==},
            fl_a => fl_b => st.fv.max_lt(Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob), fl_a, fl_b),
            +c => etg => e2 => e3 => ef2 => ef3 => st.fvkids.m3.b0(m, c, 5, ca, cb, Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob), etg, {==}, {==}, {==}, e2, e3, ef2, ef3),
            +c => eqn => st.vquan.eq(m, c, Bk.Quan.Q0{}, eqn),
            +c => _ => {==}, +c => +d => {==},
            +c => +d => e2 => e3 => fa => fb => st.build.mk2(PG.Nsz(a, PG.Nsz(b, 0n)), I.Cx.of(ds, k, first), m, c, ca, cb, d, d, a, b, u => v => Bk.Term.Min{u, v}, e2, e3, fa(d), fb(d)),
            ec, hle, h291, res_a, st.go.ok(b, ds, k, first, m, M, M1, hkm, hkn, upto, acc, tail, nacc, hsub_b, hvb2, lay_b, h291_b)))
    case Bk.Term.All{+q, +a, +b}:
      (+ec, r1) = lay
      (_, r2) = r1
      (pl, lay1) = r2
      (_, hle_n) = pl
      +ob = Mc.Img.go(b, st.ids(ds), st.refs(ds), upto, acc)
      +oa = Mc.Img.go(a, st.ids(ds), st.refs(ds), Mc.Img.Out.at(ob), Mc.Img.Out.cells(ob))
      +ca = Mc.Img.Out.at(oa)
      +cb = Mc.Img.Out.at(ob)
      +hle = st.le.to(U32.sub(ca, 1), k, hle_n)
      +einc = st.u32.dec_inc(ca)
      +laya = st.lay.rew(Mc.Img.Out.cells(oa), I.Cx.pre(a, I.Cx.pre(b, tail)), m, I.Cx.terms(ds), k, U32.inc(U32.sub(ca, 1)), ca, einc, lay1)
      +h291a = st.ge291.rew(U32.inc(U32.sub(ca, 1)), ca, einc, st.inc.ge291(U32.sub(ca, 1), k, M, h291, hle, hkm))
      +hva = st.vb.l2(a, b, U32.to_nat(M1), hvb)
      +hvb2 = st.vb.r2(a, b, U32.to_nat(M1), hvb)
      +hsub_b = st.allin.names(a, Mc.Img.names(b, nacc), Mc.Img.known(Mc.Img.names.defs(ds)), hsub)
      st.nres.bind(ds, k, first, m, a, ca, Mc.Img.Out.fv(oa), Mc.Img.Out.value(oa), Mc.Img.Out.data(oa), cb, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail),
        st.NodeRes<ds, k, first, m, Bk.Term.All{q, a, b}, U32.sub(ca, 1), U32.max(Mc.Img.Out.fv(oa), Mc.Img.down(Mc.Img.Out.fv(ob), 1)), True{}, False{}, upto, acc, tail>,
        st.go.ok(a, ds, k, first, m, M, M1, hkm, hkn, cb, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail), Mc.Img.names(b, nacc), hsub, hva, laya, h291a),
        +lay_b => +h291_b => res_a =>
          st.go.mk2(ds, k, first, m, Bk.Term.All{q, a, b}, a, b, 6, Mc.Img.quan(q), q, 1024, U32.max(Mc.Img.Out.fv(oa), Mc.Img.down(Mc.Img.Out.fv(ob), 1)), True{}, False{},
            ca, Mc.Img.Out.fv(oa), Mc.Img.Out.value(oa), Mc.Img.Out.data(oa),
            cb, Mc.Img.Out.fv(ob), Mc.Img.Out.value(ob), Mc.Img.Out.data(ob),
            upto, acc, tail, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail),
            {==}, {==}, {==}, st.quan_lt(q), {==}, {==}, {==}, {==}, {==},
            _ => {==}, _ => _ => {==}, _ => _ => {==},
            fl_a => fl_b => st.fv.max_lt(Mc.Img.Out.fv(oa), Mc.Img.down(Mc.Img.Out.fv(ob), 1), fl_a, st.fv.down1_lt(Mc.Img.Out.fv(ob), fl_b)),
            +c => etg => e2 => e3 => ef2 => ef3 => st.fvkids.m3(m, c, 6, ca, cb, Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob), 1, etg, {==}, {==}, {==}, e2, e3, ef2, ef3),
            +c => eqn => st.vquan.eq(m, c, q, eqn),
            +c => eqn => img.u32.eq_of(Hp.Qn(m, c), Mc.Img.quan(q), eqn),
            +c => +d => {==},
            +c => +d => e2 => e3 => fa => fb => st.build.mk2(PG.Nsz(a, PG.Nsz(b, 0n)), I.Cx.of(ds, k, first), m, c, ca, cb, d, 1n+d, a, b, u => w => Bk.Term.All{q, u, w}, e2, e3, fa(d), fb(1n+d)),
            ec, hle, h291, res_a, st.go.ok(b, ds, k, first, m, M, M1, hkm, hkn, upto, acc, tail, nacc, hsub_b, hvb2, lay_b, h291_b)))
    case Bk.Term.Lam{+q, +f}:
      (+ec, r1) = lay
      (_, r2) = r1
      (pl, lay1) = r2
      (_, hle_n) = pl
      +of = Mc.Img.go(f, st.ids(ds), st.refs(ds), upto, acc)
      +cf = Mc.Img.Out.at(of)
      +hle = st.le.to(U32.sub(cf, 1), k, hle_n)
      +einc = st.u32.dec_inc(cf)
      +layf = st.lay.rew(Mc.Img.Out.cells(of), I.Cx.pre(f, tail), m, I.Cx.terms(ds), k, U32.inc(U32.sub(cf, 1)), cf, einc, lay1)
      +h291f = st.ge291.rew(U32.inc(U32.sub(cf, 1)), cf, einc, st.inc.ge291(U32.sub(cf, 1), k, M, h291, hle, hkm))
      st.go.mk1(ds, k, first, m, Bk.Term.Lam{q, f}, f, 7, Mc.Img.quan(q), q, Mc.Img.down(Mc.Img.Out.fv(of), 1),
        cf, Mc.Img.Out.fv(of), Mc.Img.Out.value(of), Mc.Img.Out.data(of), upto, acc, tail,
        {==}, {==}, {==}, st.quan_lt(q), {==}, fl_f => st.fv.down1_lt(Mc.Img.Out.fv(of), fl_f),
        +c => etg => e2 => ef2 => st.fvkids.m1(m, c, 7, cf, Mc.Img.Out.fv(of), 1, etg, {==}, {==}, e2, ef2),
        +c => eqn => st.vquan.eq(m, c, q, eqn),
        +c => eqn => img.u32.eq_of(Hp.Qn(m, c), Mc.Img.quan(q), eqn),
        {==}, {==}, +c => +d => {==},
        +c => +d => e2 => fa => st.build.mk1(PG.Nsz(f, 0n), I.Cx.of(ds, k, first), m, c, cf, 1n+d, f, u => Bk.Term.Lam{q, u}, e2, fa(1n+d)),
        ec, hle, h291, st.go.ok(f, ds, k, first, m, M, M1, hkm, hkn, upto, acc, tail, nacc, hsub, hvb, layf, h291f))
    case Bk.Term.App{+q, +f, +a}:
      (+ec, r1) = lay
      (_, r2) = r1
      (pl, lay1) = r2
      (_, hle_n) = pl
      +oa = Mc.Img.go(a, st.ids(ds), st.refs(ds), upto, acc)
      +of = Mc.Img.go(f, st.ids(ds), st.refs(ds), Mc.Img.Out.at(oa), Mc.Img.Out.cells(oa))
      +cf = Mc.Img.Out.at(of)
      +ca = Mc.Img.Out.at(oa)
      +hle = st.le.to(U32.sub(cf, 1), k, hle_n)
      +einc = st.u32.dec_inc(cf)
      +layf = st.lay.rew(Mc.Img.Out.cells(of), I.Cx.pre(f, I.Cx.pre(a, tail)), m, I.Cx.terms(ds), k, U32.inc(U32.sub(cf, 1)), cf, einc, lay1)
      +h291f = st.ge291.rew(U32.inc(U32.sub(cf, 1)), cf, einc, st.inc.ge291(U32.sub(cf, 1), k, M, h291, hle, hkm))
      +hvf = st.vb.l2(f, a, U32.to_nat(M1), hvb)
      +hva = st.vb.r2(f, a, U32.to_nat(M1), hvb)
      +hsub_a = st.allin.names(f, Mc.Img.names(a, nacc), Mc.Img.known(Mc.Img.names.defs(ds)), hsub)
      st.nres.bind(ds, k, first, m, f, cf, Mc.Img.Out.fv(of), Mc.Img.Out.value(of), Mc.Img.Out.data(of), ca, Mc.Img.Out.cells(oa), I.Cx.pre(a, tail),
        st.NodeRes<ds, k, first, m, Bk.Term.App{q, f, a}, U32.sub(cf, 1), U32.max(Mc.Img.Out.fv(of), Mc.Img.Out.fv(oa)), False{}, False{}, upto, acc, tail>,
        st.go.ok(f, ds, k, first, m, M, M1, hkm, hkn, ca, Mc.Img.Out.cells(oa), I.Cx.pre(a, tail), Mc.Img.names(a, nacc), hsub, hvf, layf, h291f),
        +lay_a => +h291_a => res_f =>
          st.go.mk2(ds, k, first, m, Bk.Term.App{q, f, a}, f, a, 8, Mc.Img.quan(q), q, 1024, U32.max(Mc.Img.Out.fv(of), Mc.Img.Out.fv(oa)), False{}, False{},
            cf, Mc.Img.Out.fv(of), Mc.Img.Out.value(of), Mc.Img.Out.data(of),
            ca, Mc.Img.Out.fv(oa), Mc.Img.Out.value(oa), Mc.Img.Out.data(oa),
            upto, acc, tail, Mc.Img.Out.cells(oa), I.Cx.pre(a, tail),
            {==}, {==}, {==}, st.quan_lt(q), {==}, {==}, {==}, {==}, {==},
            _ => {==}, _ => _ => {==}, _ => _ => {==},
            fl_f => fl_a => st.fv.max_lt(Mc.Img.Out.fv(of), Mc.Img.Out.fv(oa), fl_f, fl_a),
            +c => etg => e2 => e3 => ef2 => ef3 => st.fvkids.m3.b0(m, c, 8, cf, ca, Mc.Img.Out.fv(of), Mc.Img.Out.fv(oa), etg, {==}, {==}, {==}, e2, e3, ef2, ef3),
            +c => eqn => st.vquan.eq(m, c, q, eqn),
            +c => eqn => img.u32.eq_of(Hp.Qn(m, c), Mc.Img.quan(q), eqn),
            +c => +d => {==},
            +c => +d => e2 => e3 => fa => fb => st.build.mk2(PG.Nsz(f, PG.Nsz(a, 0n)), I.Cx.of(ds, k, first), m, c, cf, ca, d, d, f, a, u => w => Bk.Term.App{q, u, w}, e2, e3, fa(d), fb(d)),
            ec, hle, h291, res_f, st.go.ok(a, ds, k, first, m, M, M1, hkm, hkn, upto, acc, tail, nacc, hsub_a, hva, lay_a, h291_a)))
    case Bk.Term.Sig{+q, +a, +b}:
      (+ec, r1) = lay
      (_, r2) = r1
      (pl, lay1) = r2
      (_, hle_n) = pl
      +ob = Mc.Img.go(b, st.ids(ds), st.refs(ds), upto, acc)
      +oa = Mc.Img.go(a, st.ids(ds), st.refs(ds), Mc.Img.Out.at(ob), Mc.Img.Out.cells(ob))
      +ca = Mc.Img.Out.at(oa)
      +cb = Mc.Img.Out.at(ob)
      +hle = st.le.to(U32.sub(ca, 1), k, hle_n)
      +einc = st.u32.dec_inc(ca)
      +laya = st.lay.rew(Mc.Img.Out.cells(oa), I.Cx.pre(a, I.Cx.pre(b, tail)), m, I.Cx.terms(ds), k, U32.inc(U32.sub(ca, 1)), ca, einc, lay1)
      +h291a = st.ge291.rew(U32.inc(U32.sub(ca, 1)), ca, einc, st.inc.ge291(U32.sub(ca, 1), k, M, h291, hle, hkm))
      +hva = st.vb.l2(a, b, U32.to_nat(M1), hvb)
      +hvb2 = st.vb.r2(a, b, U32.to_nat(M1), hvb)
      +hsub_b = st.allin.names(a, Mc.Img.names(b, nacc), Mc.Img.known(Mc.Img.names.defs(ds)), hsub)
      st.nres.bind(ds, k, first, m, a, ca, Mc.Img.Out.fv(oa), Mc.Img.Out.value(oa), Mc.Img.Out.data(oa), cb, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail),
        st.NodeRes<ds, k, first, m, Bk.Term.Sig{q, a, b}, U32.sub(ca, 1), U32.max(Mc.Img.Out.fv(oa), Mc.Img.down(Mc.Img.Out.fv(ob), 1)), True{}, False{}, upto, acc, tail>,
        st.go.ok(a, ds, k, first, m, M, M1, hkm, hkn, cb, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail), Mc.Img.names(b, nacc), hsub, hva, laya, h291a),
        +lay_b => +h291_b => res_a =>
          st.go.mk2(ds, k, first, m, Bk.Term.Sig{q, a, b}, a, b, 9, Mc.Img.quan(q), q, 1024, U32.max(Mc.Img.Out.fv(oa), Mc.Img.down(Mc.Img.Out.fv(ob), 1)), True{}, False{},
            ca, Mc.Img.Out.fv(oa), Mc.Img.Out.value(oa), Mc.Img.Out.data(oa),
            cb, Mc.Img.Out.fv(ob), Mc.Img.Out.value(ob), Mc.Img.Out.data(ob),
            upto, acc, tail, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail),
            {==}, {==}, {==}, st.quan_lt(q), {==}, {==}, {==}, {==}, {==},
            _ => {==}, _ => _ => {==}, _ => _ => {==},
            fl_a => fl_b => st.fv.max_lt(Mc.Img.Out.fv(oa), Mc.Img.down(Mc.Img.Out.fv(ob), 1), fl_a, st.fv.down1_lt(Mc.Img.Out.fv(ob), fl_b)),
            +c => etg => e2 => e3 => ef2 => ef3 => st.fvkids.m3(m, c, 9, ca, cb, Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob), 1, etg, {==}, {==}, {==}, e2, e3, ef2, ef3),
            +c => eqn => st.vquan.eq(m, c, q, eqn),
            +c => eqn => img.u32.eq_of(Hp.Qn(m, c), Mc.Img.quan(q), eqn),
            +c => +d => {==},
            +c => +d => e2 => e3 => fa => fb => st.build.mk2(PG.Nsz(a, PG.Nsz(b, 0n)), I.Cx.of(ds, k, first), m, c, ca, cb, d, 1n+d, a, b, u => w => Bk.Term.Sig{q, u, w}, e2, e3, fa(d), fb(1n+d)),
            ec, hle, h291, res_a, st.go.ok(b, ds, k, first, m, M, M1, hkm, hkn, upto, acc, tail, nacc, hsub_b, hvb2, lay_b, h291_b)))
    case Bk.Term.Tup{+q, +a, +b}:
      (+ec, r1) = lay
      (_, r2) = r1
      (pl, lay1) = r2
      (_, hle_n) = pl
      +ob = Mc.Img.go(b, st.ids(ds), st.refs(ds), upto, acc)
      +oa = Mc.Img.go(a, st.ids(ds), st.refs(ds), Mc.Img.Out.at(ob), Mc.Img.Out.cells(ob))
      +ca = Mc.Img.Out.at(oa)
      +cb = Mc.Img.Out.at(ob)
      +v = (Bool.not(El.Quan.live(q)) || Mc.Img.Out.value(oa)) && Mc.Img.Out.value(ob)
      +d = (Bool.not(El.Quan.live(q)) || Mc.Img.Out.data(oa)) && Mc.Img.Out.data(ob)
      +hle = st.le.to(U32.sub(ca, 1), k, hle_n)
      +einc = st.u32.dec_inc(ca)
      +laya = st.lay.rew(Mc.Img.Out.cells(oa), I.Cx.pre(a, I.Cx.pre(b, tail)), m, I.Cx.terms(ds), k, U32.inc(U32.sub(ca, 1)), ca, einc, lay1)
      +h291a = st.ge291.rew(U32.inc(U32.sub(ca, 1)), ca, einc, st.inc.ge291(U32.sub(ca, 1), k, M, h291, hle, hkm))
      +hva = st.vb.l2(a, b, U32.to_nat(M1), hvb)
      +hvb2 = st.vb.r2(a, b, U32.to_nat(M1), hvb)
      +hsub_b = st.allin.names(a, Mc.Img.names(b, nacc), Mc.Img.known(Mc.Img.names.defs(ds)), hsub)
      st.nres.bind(ds, k, first, m, a, ca, Mc.Img.Out.fv(oa), Mc.Img.Out.value(oa), Mc.Img.Out.data(oa), cb, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail),
        st.NodeRes<ds, k, first, m, Bk.Term.Tup{q, a, b}, U32.sub(ca, 1), U32.max(Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob)), v, d, upto, acc, tail>,
        st.go.ok(a, ds, k, first, m, M, M1, hkm, hkn, cb, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail), Mc.Img.names(b, nacc), hsub, hva, laya, h291a),
        +lay_b => +h291_b => res_a =>
          st.go.mk2(ds, k, first, m, Bk.Term.Tup{q, a, b}, a, b, 10, Mc.Img.quan(q), q, Mc.Img.flags(v, d), U32.max(Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob)), v, d,
            ca, Mc.Img.Out.fv(oa), Mc.Img.Out.value(oa), Mc.Img.Out.data(oa),
            cb, Mc.Img.Out.fv(ob), Mc.Img.Out.value(ob), Mc.Img.Out.data(ob),
            upto, acc, tail, Mc.Img.Out.cells(ob), I.Cx.pre(b, tail),
            {==}, {==}, {==}, st.quan_lt(q), {==}, st.flags_mask(v, d), st.flags_static(v, d), st.flags_build(v, d),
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
            +c => +dp => e2 => e3 => fa => fb => st.build.mk2(PG.Nsz(a, PG.Nsz(b, 0n)), I.Cx.of(ds, k, first), m, c, ca, cb, dp, dp, a, b, u => w => Bk.Term.Tup{q, u, w}, e2, e3, fa(dp), fb(dp)),
            ec, hle, h291, res_a, st.go.ok(b, ds, k, first, m, M, M1, hkm, hkn, upto, acc, tail, nacc, hsub_b, hvb2, lay_b, h291_b)))
    case Bk.Term.Prj{+h}:
      (+ec, r1) = lay
      (_, r2) = r1
      (pl, lay1) = r2
      (_, hle_n) = pl
      +oh = Mc.Img.go(h, st.ids(ds), st.refs(ds), upto, acc)
      +ch = Mc.Img.Out.at(oh)
      +hle = st.le.to(U32.sub(ch, 1), k, hle_n)
      +einc = st.u32.dec_inc(ch)
      +layh = st.lay.rew(Mc.Img.Out.cells(oh), I.Cx.pre(h, tail), m, I.Cx.terms(ds), k, U32.inc(U32.sub(ch, 1)), ch, einc, lay1)
      +h291h = st.ge291.rew(U32.inc(U32.sub(ch, 1)), ch, einc, st.inc.ge291(U32.sub(ch, 1), k, M, h291, hle, hkm))
      st.go.mk1(ds, k, first, m, Bk.Term.Prj{h}, h, 11, 0, Bk.Quan.Q0{}, Mc.Img.Out.fv(oh),
        ch, Mc.Img.Out.fv(oh), Mc.Img.Out.value(oh), Mc.Img.Out.data(oh), upto, acc, tail,
        {==}, {==}, {==}, {==}, {==}, fl_h => fl_h,
        +c => etg => e2 => ef2 => st.fvkids.m1.b0(m, c, 11, ch, Mc.Img.Out.fv(oh), etg, {==}, {==}, e2, ef2),
        +c => eqn => st.vquan.eq(m, c, Bk.Quan.Q0{}, eqn),
        +c => _ => {==}, {==}, {==}, +c => +d => {==},
        +c => +d => e2 => fa => st.build.mk1(PG.Nsz(h, 0n), I.Cx.of(ds, k, first), m, c, ch, d, h, u => Bk.Term.Prj{u}, e2, fa(d)),
        ec, hle, h291, st.go.ok(h, ds, k, first, m, M, M1, hkm, hkn, upto, acc, tail, nacc, hsub, hvb, layh, h291h))
    case Bk.Term.Enu{+ks}:
      st.go.mk0(ds, k, first, m, M, hkm, Bk.Term.Enu{ks}, 12, 1024, 0, True{}, False{},
        upto, acc, tail, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, +q => {==},
        +c => +d => _ => _ => {==},
        +c => +d => _ => hle => etm =>
          %Equal.sym(Bool, U32.is_le(c, k), True{}, hle) : {Hp.V.enu(_, Hp.V.img.at(I.Cx.terms(ds), c)) == Some{Bk.Term.Enu{ks}} : Maybe<&2, Bk.Term>}
          %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.img.at(I.Cx.terms(ds), c), Some{Bk.Term.Enu{ks}}, etm) : {Hp.V.enu(True{}, _) == Some{Bk.Term.Enu{ks}} : Maybe<&2, Bk.Term>}
          {==},
        lay, h291)
    case Bk.Term.Lab{+nm}:
      +ks = Mc.Img.known(Mc.Img.names.defs(ds))
      +h1st = st.allin.hd(nm, nacc, ks, hsub)
      +ev = st.nm.ev(ks, nm, M, hkn, h1st)
      +ei = st.nm.ei(ks, nm, M, hkn, h1st)
      st.go.mk0(ds, k, first, m, M, hkm, Bk.Term.Lab{nm}, 13, 1536, Mc.Img.trie.find(st.ids(ds), nm), True{}, True{},
        upto, acc, tail, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, +q => {==},
        +c => +d => e2 => _ => img.u32.eq_of(Hp.Fd(2n, m, c), Mc.Img.id(ks, nm, 0),
          Equal.trans(U32, Hp.Fd(2n, m, c), Mc.Img.trie.find(st.ids(ds), nm), Mc.Img.id(ks, nm, 0), e2, ei)),
        +c => +d => e2 => _ => _ =>
          +en = Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Hp.V.name(ks, Hp.Fd(2n, m, c)),
            Hp.V.name(ks, Mc.Img.trie.find(st.ids(ds), nm)), Some{nm},
            Equal.cong(U32, Maybe<&2, List<&2, Word(8n)>>, z => Hp.V.name(ks, z), Hp.Fd(2n, m, c), Mc.Img.trie.find(st.ids(ds), nm), e2), ev)
          Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Maybe<&2, Bk.Term>, r => Hp.V.lab(r),
            Hp.V.name(ks, Hp.Fd(2n, m, c)), Some{nm}, en),
        lay, h291)
    case Bk.Term.Mat{+nm, +h, +mm}:
      (+ec, r1) = lay
      (_, r2) = r1
      (pl, lay1) = r2
      (_, hle_n) = pl
      +om = Mc.Img.go(mm, st.ids(ds), st.refs(ds), upto, acc)
      +oh = Mc.Img.go(h, st.ids(ds), st.refs(ds), Mc.Img.Out.at(om), Mc.Img.Out.cells(om))
      +ch = Mc.Img.Out.at(oh)
      +cm = Mc.Img.Out.at(om)
      +ks = Mc.Img.known(Mc.Img.names.defs(ds))
      +h1st = st.allin.hd(nm, Mc.Img.names(h, Mc.Img.names(mm, nacc)), ks, hsub)
      +ev = st.nm.ev(ks, nm, M, hkn, h1st)
      +ei = st.nm.ei(ks, nm, M, hkn, h1st)
      +hsub_h = st.allin.tl(nm, Mc.Img.names(h, Mc.Img.names(mm, nacc)), ks, hsub)
      +hsub_m = st.allin.names(h, Mc.Img.names(mm, nacc), ks, hsub_h)
      +c = U32.sub(ch, 1)
      +hle = st.le.to(c, k, hle_n)
      +einc = st.u32.dec_inc(ch)
      +layh = st.lay.rew(Mc.Img.Out.cells(oh), I.Cx.pre(h, I.Cx.pre(mm, tail)), m, I.Cx.terms(ds), k, U32.inc(c), ch, einc, lay1)
      +h291h = st.ge291.rew(U32.inc(c), ch, einc, st.inc.ge291(c, k, M, h291, hle, hkm))
      +hvh = st.vb.l2(h, mm, U32.to_nat(M1), hvb)
      +hvm = st.vb.r2(h, mm, U32.to_nat(M1), hvb)
      st.nres.bind(ds, k, first, m, h, ch, Mc.Img.Out.fv(oh), Mc.Img.Out.value(oh), Mc.Img.Out.data(oh), cm, Mc.Img.Out.cells(om), I.Cx.pre(mm, tail),
        st.NodeRes<ds, k, first, m, Bk.Term.Mat{nm, h, mm}, U32.sub(ch, 1), U32.max(Mc.Img.Out.fv(oh), Mc.Img.Out.fv(om)), True{}, False{}, upto, acc, tail>,
        st.go.ok(h, ds, k, first, m, M, M1, hkm, hkn, cm, Mc.Img.Out.cells(om), I.Cx.pre(mm, tail), Mc.Img.names(mm, nacc), hsub_h, hvh, layh, h291h),
        +lay_m => +h291_m => res_h =>
          st.go.mat(ds, k, first, m, nm, h, mm, ch, Mc.Img.Out.fv(oh), Mc.Img.Out.value(oh), Mc.Img.Out.data(oh),
            cm, Mc.Img.Out.fv(om), Mc.Img.Out.value(om), Mc.Img.Out.data(om),
            upto, acc, tail, Mc.Img.Out.cells(om), I.Cx.pre(mm, tail),
            ev, ei, ec, hle, h291, res_h, st.go.ok(mm, ds, k, first, m, M, M1, hkm, hkn, upto, acc, tail, nacc, hsub_m, hvm, lay_m, h291_m)))
    case Bk.Term.Efq{}:
      st.go.mk0(ds, k, first, m, M, hkm, Bk.Term.Efq{}, 15, 1024, 0, True{}, False{},
        upto, acc, tail, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, +q => {==},
        +c => +d => _ => _ => {==}, +c => +d => _ => _ => _ => {==}, lay, h291)
    case Bk.Term.Eql{+a, +b, +z}:
      (+ec, r1) = lay
      (_, r2) = r1
      (pl, lay1) = r2
      (_, hle_n) = pl
      +oz = Mc.Img.go(z, st.ids(ds), st.refs(ds), upto, acc)
      +oy = Mc.Img.go(b, st.ids(ds), st.refs(ds), Mc.Img.Out.at(oz), Mc.Img.Out.cells(oz))
      +ox = Mc.Img.go(a, st.ids(ds), st.refs(ds), Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      +ca = Mc.Img.Out.at(ox)
      +cb = Mc.Img.Out.at(oy)
      +cz = Mc.Img.Out.at(oz)
      +hle = st.le.to(U32.sub(ca, 1), k, hle_n)
      +einc = st.u32.dec_inc(ca)
      +laya = st.lay.rew(Mc.Img.Out.cells(ox), I.Cx.pre(a, I.Cx.pre(b, I.Cx.pre(z, tail))), m, I.Cx.terms(ds), k, U32.inc(U32.sub(ca, 1)), ca, einc, lay1)
      +h291a = st.ge291.rew(U32.inc(U32.sub(ca, 1)), ca, einc, st.inc.ge291(U32.sub(ca, 1), k, M, h291, hle, hkm))
      +hva = st.vb.l3(a, b, z, U32.to_nat(M1), hvb)
      +hvb2 = st.vb.m3(a, b, z, U32.to_nat(M1), hvb)
      +hvz = st.vb.r3(a, b, z, U32.to_nat(M1), hvb)
      +hsub_b = st.allin.names(a, Mc.Img.names(b, Mc.Img.names(z, nacc)), Mc.Img.known(Mc.Img.names.defs(ds)), hsub)
      +hsub_z = st.allin.names(b, Mc.Img.names(z, nacc), Mc.Img.known(Mc.Img.names.defs(ds)), hsub_b)
      st.nres.bind(ds, k, first, m, a, ca, Mc.Img.Out.fv(ox), Mc.Img.Out.value(ox), Mc.Img.Out.data(ox), cb, Mc.Img.Out.cells(oy), I.Cx.pre(b, I.Cx.pre(z, tail)),
        st.NodeRes<ds, k, first, m, Bk.Term.Eql{a, b, z}, U32.sub(ca, 1), U32.max(Mc.Img.Out.fv(ox), U32.max(Mc.Img.Out.fv(oy), Mc.Img.Out.fv(oz))), True{}, False{}, upto, acc, tail>,
        st.go.ok(a, ds, k, first, m, M, M1, hkm, hkn, cb, Mc.Img.Out.cells(oy), I.Cx.pre(b, I.Cx.pre(z, tail)), Mc.Img.names(b, Mc.Img.names(z, nacc)), hsub, hva, laya, h291a),
        +lay_b => +h291_b => res_a =>
          st.nres.bind(ds, k, first, m, b, cb, Mc.Img.Out.fv(oy), Mc.Img.Out.value(oy), Mc.Img.Out.data(oy), cz, Mc.Img.Out.cells(oz), I.Cx.pre(z, tail),
            st.NodeRes<ds, k, first, m, Bk.Term.Eql{a, b, z}, U32.sub(ca, 1), U32.max(Mc.Img.Out.fv(ox), U32.max(Mc.Img.Out.fv(oy), Mc.Img.Out.fv(oz))), True{}, False{}, upto, acc, tail>,
            st.go.ok(b, ds, k, first, m, M, M1, hkm, hkn, cz, Mc.Img.Out.cells(oz), I.Cx.pre(z, tail), Mc.Img.names(z, nacc), hsub_b, hvb2, lay_b, h291_b),
            +lay_z => +h291_z => res_b =>
              st.go.mk3(ds, k, first, m, Bk.Term.Eql{a, b, z}, a, b, z, 16, U32.max(Mc.Img.Out.fv(ox), U32.max(Mc.Img.Out.fv(oy), Mc.Img.Out.fv(oz))), True{},
                ca, Mc.Img.Out.fv(ox), Mc.Img.Out.value(ox), Mc.Img.Out.data(ox),
                cb, Mc.Img.Out.fv(oy), Mc.Img.Out.value(oy), Mc.Img.Out.data(oy),
                cz, Mc.Img.Out.fv(oz), Mc.Img.Out.value(oz), Mc.Img.Out.data(oz),
                upto, acc, tail, Mc.Img.Out.cells(oy), I.Cx.pre(b, I.Cx.pre(z, tail)), Mc.Img.Out.cells(oz), I.Cx.pre(z, tail),
                {==}, {==}, {==}, {==}, {==}, {==},
                fl_a => fl_b => fl_z => st.fv.max_lt(Mc.Img.Out.fv(ox), U32.max(Mc.Img.Out.fv(oy), Mc.Img.Out.fv(oz)), fl_a, st.fv.max_lt(Mc.Img.Out.fv(oy), Mc.Img.Out.fv(oz), fl_b, fl_z)),
                +c => etg => e2 => e3 => e4 => ef2 => ef3 => ef4 =>
                  st.fvkids.m7.b0(m, c, 16, ca, cb, cz, Mc.Img.Out.fv(ox), Mc.Img.Out.fv(oy), Mc.Img.Out.fv(oz), etg, {==}, {==}, {==}, {==}, e2, e3, e4, ef2, ef3, ef4),
                +q => {==}, +c => +d => {==},
                +c => +d => e2 => e3 => e4 => fa => fb => fz =>
                  st.build.mk3(PG.Nsz(a, PG.Nsz(b, PG.Nsz(z, 0n))), I.Cx.of(ds, k, first), m, c, ca, cb, cz, d, d, d, a, b, z, u => v => w => Bk.Term.Eql{u, v, w}, e2, e3, e4, fa(d), fb(d), fz(d)),
                ec, hle, h291, res_a, res_b, st.go.ok(z, ds, k, first, m, M, M1, hkm, hkn, upto, acc, tail, nacc, hsub_z, hvz, lay_z, h291_z))))
    case Bk.Term.Rfl{}:
      st.go.mk0(ds, k, first, m, M, hkm, Bk.Term.Rfl{}, 17, 1536, 0, True{}, True{},
        upto, acc, tail, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, +q => {==},
        +c => +d => _ => _ => {==}, +c => +d => _ => _ => _ => {==}, lay, h291)
    case Bk.Term.Rwt{+e, +P, +f}:
      (+ec, r1) = lay
      (_, r2) = r1
      (pl, lay1) = r2
      (_, hle_n) = pl
      +of = Mc.Img.go(f, st.ids(ds), st.refs(ds), upto, acc)
      +op = Mc.Img.go(P, st.ids(ds), st.refs(ds), Mc.Img.Out.at(of), Mc.Img.Out.cells(of))
      +oe = Mc.Img.go(e, st.ids(ds), st.refs(ds), Mc.Img.Out.at(op), Mc.Img.Out.cells(op))
      +ce = Mc.Img.Out.at(oe)
      +cp = Mc.Img.Out.at(op)
      +cf = Mc.Img.Out.at(of)
      +hle = st.le.to(U32.sub(ce, 1), k, hle_n)
      +einc = st.u32.dec_inc(ce)
      +laye = st.lay.rew(Mc.Img.Out.cells(oe), I.Cx.pre(e, I.Cx.pre(P, I.Cx.pre(f, tail))), m, I.Cx.terms(ds), k, U32.inc(U32.sub(ce, 1)), ce, einc, lay1)
      +h291e = st.ge291.rew(U32.inc(U32.sub(ce, 1)), ce, einc, st.inc.ge291(U32.sub(ce, 1), k, M, h291, hle, hkm))
      +hve = st.vb.l3(e, P, f, U32.to_nat(M1), hvb)
      +hvp = st.vb.m3(e, P, f, U32.to_nat(M1), hvb)
      +hvf = st.vb.r3(e, P, f, U32.to_nat(M1), hvb)
      +hsub_p = st.allin.names(e, Mc.Img.names(P, Mc.Img.names(f, nacc)), Mc.Img.known(Mc.Img.names.defs(ds)), hsub)
      +hsub_f = st.allin.names(P, Mc.Img.names(f, nacc), Mc.Img.known(Mc.Img.names.defs(ds)), hsub_p)
      st.nres.bind(ds, k, first, m, e, ce, Mc.Img.Out.fv(oe), Mc.Img.Out.value(oe), Mc.Img.Out.data(oe), cp, Mc.Img.Out.cells(op), I.Cx.pre(P, I.Cx.pre(f, tail)),
        st.NodeRes<ds, k, first, m, Bk.Term.Rwt{e, P, f}, U32.sub(ce, 1), U32.max(Mc.Img.Out.fv(oe), U32.max(Mc.Img.down(Mc.Img.Out.fv(op), 2), Mc.Img.Out.fv(of))), False{}, False{}, upto, acc, tail>,
        st.go.ok(e, ds, k, first, m, M, M1, hkm, hkn, cp, Mc.Img.Out.cells(op), I.Cx.pre(P, I.Cx.pre(f, tail)), Mc.Img.names(P, Mc.Img.names(f, nacc)), hsub, hve, laye, h291e),
        +lay_p => +h291_p => res_e =>
          st.nres.bind(ds, k, first, m, P, cp, Mc.Img.Out.fv(op), Mc.Img.Out.value(op), Mc.Img.Out.data(op), cf, Mc.Img.Out.cells(of), I.Cx.pre(f, tail),
            st.NodeRes<ds, k, first, m, Bk.Term.Rwt{e, P, f}, U32.sub(ce, 1), U32.max(Mc.Img.Out.fv(oe), U32.max(Mc.Img.down(Mc.Img.Out.fv(op), 2), Mc.Img.Out.fv(of))), False{}, False{}, upto, acc, tail>,
            st.go.ok(P, ds, k, first, m, M, M1, hkm, hkn, cf, Mc.Img.Out.cells(of), I.Cx.pre(f, tail), Mc.Img.names(f, nacc), hsub_p, hvp, lay_p, h291_p),
            +lay_f => +h291_f => res_p =>
              st.go.mk3(ds, k, first, m, Bk.Term.Rwt{e, P, f}, e, P, f, 18, U32.max(Mc.Img.Out.fv(oe), U32.max(Mc.Img.down(Mc.Img.Out.fv(op), 2), Mc.Img.Out.fv(of))), False{},
                ce, Mc.Img.Out.fv(oe), Mc.Img.Out.value(oe), Mc.Img.Out.data(oe),
                cp, Mc.Img.Out.fv(op), Mc.Img.Out.value(op), Mc.Img.Out.data(op),
                cf, Mc.Img.Out.fv(of), Mc.Img.Out.value(of), Mc.Img.Out.data(of),
                upto, acc, tail, Mc.Img.Out.cells(op), I.Cx.pre(P, I.Cx.pre(f, tail)), Mc.Img.Out.cells(of), I.Cx.pre(f, tail),
                {==}, {==}, {==}, {==}, {==}, {==},
                fl_e => fl_p => fl_f => st.fv.max_lt(Mc.Img.Out.fv(oe), U32.max(Mc.Img.down(Mc.Img.Out.fv(op), 2), Mc.Img.Out.fv(of)), fl_e,
                  st.fv.max_lt(Mc.Img.down(Mc.Img.Out.fv(op), 2), Mc.Img.Out.fv(of), st.fv.down2_lt(Mc.Img.Out.fv(op), fl_p), fl_f)),
                +c => etg => e2 => e3 => e4 => ef2 => ef3 => ef4 =>
                  st.fvkids.m7(m, c, 18, ce, cp, cf, Mc.Img.Out.fv(oe), Mc.Img.Out.fv(op), Mc.Img.Out.fv(of), 2, etg, {==}, {==}, {==}, {==}, e2, e3, e4, ef2, ef3, ef4),
                +q => {==}, +c => +d => {==},
                +c => +d => e2 => e3 => e4 => fe => fp => ff =>
                  st.build.mk3(PG.Nsz(e, PG.Nsz(P, PG.Nsz(f, 0n))), I.Cx.of(ds, k, first), m, c, ce, cp, cf, d, 2n+d, d, e, P, f, u => v => w => Bk.Term.Rwt{u, v, w}, e2, e3, e4, fe(d), fp(2n+d), ff(d)),
                ec, hle, h291, res_e, res_p, st.go.ok(f, ds, k, first, m, M, M1, hkm, hkn, upto, acc, tail, nacc, hsub_f, hvf, lay_f, h291_f))))

def st.bodies.step(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells,
  +v: Bk.Term, +rest: List<&2, Bk.Def>, +at: U32, +upto: U32, +acc: List<&2, Cr.Cir.Cell>,
  +at_ov: U32, +fv_ov: U32, +val_ov: Bool, +dat_ov: Bool,
  +ea: {at == at_ov : U32}, +h291: N.Le(291n, U32.to_nat(at)), +hsz_v: N.Le(PG.Nsz(v, 0n), U32.to_nat(k)),
  res: st.NodeRes<ds, k, first, m, v, at_ov, fv_ov, val_ov, dat_ov, upto, acc, I.Cx.bodies(rest)>,
  cont: @+lay_r: st.Lay(acc, I.Cx.bodies(rest), m, I.Cx.terms(ds), k, upto) -> @+h291_r: N.Le(291n, U32.to_nat(upto)) ->
    {Hp.ImgOK.bodies(rest, U32.to_nat(k), I.Cx.of(ds, k, first), m, upto) == True{} : Bool}) ->
  {Bool.not(U32.is_zero(at)) && U32.is_le(at, k) && Hp.ImgOK.at(U32.to_nat(k), I.Cx.of(ds, k, first), m, at, v) &&
    Hp.ImgOK.bodies(rest, U32.to_nat(k), I.Cx.of(ds, k, first), m, upto) == True{} : Bool}:
  match res:
    case st.NodeRes{+at_v, +st_v, _, _, _, _, tm_v, w_v, +lay_r, +h291_r}:
      +x = I.Cx.of(ds, k, first)
      +eas = Equal.sym(U32, at, at_ov, ea)
      +hle_at = {(%eas : {U32.is_le(_, k) == True{} : Bool}; at_v) : {U32.is_le(at, k) == True{} : Bool}}
      +hst_at = {(%eas : {Hp.Fl(m, _, 1024) == True{} : Bool}; st_v) : {Hp.Fl(m, at, 1024) == True{} : Bool}}
      +htm_at = {(%eas : {Hp.V.tm(U32.to_nat(k), x, m, _, 0n) == Some{v} : Maybe<&2, Bk.Term>};
        st.vtm.raise(PG.Nsz(v, 0n), U32.to_nat(k), x, m, at_ov, 0n, v, hsz_v, tm_v(0n))) :
        {Hp.V.tm(U32.to_nat(k), x, m, at, 0n) == Some{v} : Maybe<&2, Bk.Term>}}
      +hw_at = {(%eas : {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(k), m, _), x) == True{} : Bool}; w_v(U32.to_nat(k))) :
        {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(k), m, at), x) == True{} : Bool}}
      +hat = img.bool.and3_i(Hp.Fl(m, at, 1024), Hp.V.is(Hp.V.tm(U32.to_nat(k), x, m, at, 0n), v),
        Hp.ImgOK.within(Hp.V.cells(U32.to_nat(k), m, at), x),
        hst_at, st.vis.of(Hp.V.tm(U32.to_nat(k), x, m, at, 0n), v, htm_at), hw_at)
      img.bool.and4_i(Bool.not(U32.is_zero(at)), U32.is_le(at, k), Hp.ImgOK.at(U32.to_nat(k), x, m, at, v),
        Hp.ImgOK.bodies(rest, U32.to_nat(k), x, m, upto),
        K.bool.not_f(U32.is_zero(at), st.nz.of291(at, h291)), hle_at, hat, cont(lay_r, h291_r))

def st.bodies(dl: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells, +M: U32, +M1: U32,
  +hkm: N.Le(1n+U32.to_nat(k), U32.to_nat(M)),
  +hkn: N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(Mc.Img.names.defs(ds))), U32.to_nat(M)),
  +at: U32,
  lay: st.Lay(Mc.Img.bodies(dl, st.ids(ds), st.refs(ds), at), I.Cx.bodies(dl), m, I.Cx.terms(ds), k, at),
  +h291: N.Le(291n, U32.to_nat(at)),
  +hrem: N.Le(PG.Bl(dl, 0n), U32.to_nat(k)),
  +hsub: st.AllIn(Mc.Img.names.defs(dl), Mc.Img.known(Mc.Img.names.defs(ds))),
  +hvb: N.Le(st.vb.d(dl, 0n), U32.to_nat(M1))) ->
  {Hp.ImgOK.bodies(dl, U32.to_nat(k), I.Cx.of(ds, k, first), m, at) == True{} : Bool}:
  match dl:
    case Nil{}:
      {==}
    case Con{Bk.Def{+nm, +T, +v, +o}, +rest}:
      +upto = U32.add(at, Mc.Img.size(v))
      +acc = Mc.Img.bodies(rest, st.ids(ds), st.refs(ds), upto)
      +ov = Mc.Img.go(v, st.ids(ds), st.refs(ds), upto, acc)
      +ea = Equal.sym(U32, Mc.Img.Out.at(ov), at, st.body.at(v, st.ids(ds), st.refs(ds), at, acc))
      +layv = st.lay.rew(Mc.Img.Out.cells(ov), I.Cx.pre(v, I.Cx.bodies(rest)), m, I.Cx.terms(ds), k, at, Mc.Img.Out.at(ov), ea, lay)
      +h291v = st.ge291.rew(at, Mc.Img.Out.at(ov), ea, h291)
      +hvv = st.vb.def.v(nm, T, v, o, rest, U32.to_nat(M1), hvb)
      +hvr = st.vb.def.r(nm, T, v, o, rest, U32.to_nat(M1), hvb)
      +hsz_v = N.le_trans(PG.Nsz(v, 0n), PG.Nsz(v, PG.Bl(rest, 0n)), U32.to_nat(k),
        PG.Nsz_mono(v, 0n, PG.Bl(rest, 0n), N.le_zero(PG.Bl(rest, 0n))), hrem)
      +hrem_r = N.le_trans(PG.Bl(rest, 0n), PG.Nsz(v, PG.Bl(rest, 0n)), U32.to_nat(k), PG.Nsz_ge(v, PG.Bl(rest, 0n)), hrem)
      +hsub_r = st.allin.names(v, Mc.Img.names.defs(rest), Mc.Img.known(Mc.Img.names.defs(ds)), hsub)
      st.bodies.step(ds, k, first, m, v, rest, at, upto, acc,
        Mc.Img.Out.at(ov), Mc.Img.Out.fv(ov), Mc.Img.Out.value(ov), Mc.Img.Out.data(ov),
        ea, h291, hsz_v,
        st.go.ok(v, ds, k, first, m, M, M1, hkm, hkn, upto, acc, I.Cx.bodies(rest), Mc.Img.names.defs(rest), hsub, hvv, layv, h291v),
        +lay_r => +h291_r => st.bodies(rest, ds, k, first, m, M, M1, hkm, hkn, upto, lay_r, h291_r, hrem_r, hsub_r, hvr))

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

def I.img.start(p, ds, i, m, k, len, pg, lim, first, rd, small, s):
  +mem = Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{})
  +x = I.Cx.of(ds, k, first)
  +ek = st.start.k(Mc.Img.cells(ds), i, m, k, len, pg, lim, first, s)
  +hsm = st.hsm(p, ds, rd, small)
  +ekn = st.k_nat(ds, k, ek, hsm)
  +hkm = N.le_rw_l(1n+List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), 1n+U32.to_nat(k), U32.to_nat(67108864),
    Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), U32.to_nat(k),
      Equal.sym(Nat, U32.to_nat(k), List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), ekn)), hsm)
  +ecl = Equal.trans(Nat, Nat.add(290n, PG.Bl(ds, 0n)), List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), U32.to_nat(k),
    Equal.sym(Nat, List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), Nat.add(290n, PG.Bl(ds, 0n)), PG.cells_len(ds)),
    Equal.sym(Nat, U32.to_nat(k), List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), ekn))
  +h290 = N.le_rw_r(290n, Nat.add(290n, PG.Bl(ds, 0n)), U32.to_nat(k), ecl, N.le_add_r(290n, PG.Bl(ds, 0n)))
  +hrem = N.le_rw_r(PG.Bl(ds, 0n), Nat.add(290n, PG.Bl(ds, 0n)), U32.to_nat(k), ecl,
    N.add_mono(0n, 290n, PG.Bl(ds, 0n), PG.Bl(ds, 0n), Unit{}, N.le_refl(PG.Bl(ds, 0n))))
  +h290b = st.le.to(290, k, h290)
  +hfix = st.fixed(ds, k, first, mem, h290, st.lay.img(ds, k, 67108864, ekn, hkm))
  +htbl = st.table(ds, mem, k, st.lay.img(ds, k, 67108864, ekn, hkm))
  +lay_b = st.lay.drop(290n, Mc.Img.cells(ds), I.Cx.terms(ds), mem, I.Cx.terms(ds), k, 1, st.lay.img(ds, k, 67108864, ekn, hkm))
  +hbod = st.bodies(ds, ds, k, first, mem, 67108864, 67108863, hkm, st.nlen.known(ds, hsm), Mc.I.book(), lay_b,
    Unit{}, hrem, st.allin.known(Mc.Img.names.defs(ds)), st.vb.read(p, ds, rd, small))
  img.bool.and4_i(U32.is_le(290, k), Hp.ImgOK.fixed(U32.to_nat(k), x, mem),
    Hp.ImgOK.table(Mc.Img.table([]), mem, Mc.I.table()), Hp.ImgOK.bodies(ds, U32.to_nat(k), x, mem, Mc.I.book()),
    h290b, hfix, htbl, hbod)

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
