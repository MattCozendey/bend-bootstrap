# compiler: layer B4, the proof of nth.spec
# =========================================
#
# One def per law (M.nth: one tot.while, the measure t1).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../../Wasm/impl.bend as Wa
import ../../need_big.bend as N
import ../../Cir/impl.bend as Cr
import ../impl.bend as Mc
import ../shared.bend as K
import ../logic/spec.bend as Lg
import ../canon/spec.bend as C
import ../am/spec.bend as A
import ../heap/spec.bend as Hp
import ../image/spec.bend as I
import ./spec.bend as R
import ../logic/impl.bend as LgP

# Helpers: Nat and Bool
# ---------------------

def nth.lt_succ(k: Nat) -> {Nat.is_lt(k, 1n+k) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      nth.lt_succ(p)

def nth.lt_of_le_succ(a: Nat, b: Nat, h: N.Le(1n+a, b)) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({False{} == True{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      Empty.absurd({False{} == True{} : Bool}, h)
    case 1n+p 1n+q:
      nth.lt_of_le_succ(p, q, h)

def nth.le_succ_of_lt(a: Nat, b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> N.Le(1n+a, b):
  match a b:
    case 0n 0n:
      K.bool.ff(N.Le(1n, 0n), h)
    case 0n 1n+q:
      N.le_zero(q)
    case 1n+p 0n:
      K.bool.ff(N.Le(2n+p, 0n), h)
    case 1n+p 1n+q:
      nth.le_succ_of_lt(p, q, h)

def nth.fromT(b: Bool, h: N.T(b)) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, h)

def nth.some_eq(-A: Data, +a: A, +b: A, +e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  Equal.cong(Maybe<&2, A>, A, m => Maybe.default(&2, A, m, a), Some{a}, Some{b}, e)

def nth.le_double_inv(a: Nat, b: Nat, h: N.Le(Nat.double(a), Nat.double(b))) -> N.Le(a, b):
  match a b:
    case 0n _:
      N.le_zero(b)
    case 1n+p 0n:
      Empty.absurd(N.Le(1n+p, 0n), h)
    case 1n+p 1n+q:
      nth.le_double_inv(p, q, h)

def nth.le_odd_even_inv(a: Nat, b: Nat, h: N.Le(1n+Nat.double(a), Nat.double(b))) -> N.Le(1n+a, b):
  match a b:
    case 0n 0n:
      h
    case 0n 1n+q:
      N.le_zero(q)
    case 1n+p 0n:
      Empty.absurd(N.Le(2n+p, 0n), h)
    case 1n+p 1n+q:
      nth.le_odd_even_inv(p, q, h)

# Helpers: Word and U32 arithmetic
# --------------------------------

def nth.word_inc_nat(+n: Nat, w: Word(n), u: Word(n), h: N.Le(1n+Word.to_nat(n, w), Word.to_nat(n, u))) ->
  {Word.to_nat(n, Word.inc(n, w)) == 1n+Word.to_nat(n, w) : Nat}:
  match n:
    case 0n:
      match w u:
        case WNil{} WNil{}:
          Empty.absurd({0n == 1n : Nat}, h)
    case 1n+p:
      match w u:
        case WCon{False{}, +wt} _:
          {==}
        case WCon{True{}, +wt} WCon{False{}, +ut}:
          +ht = nth.le_double_inv(1n+Word.to_nat(p, wt), Word.to_nat(p, ut), h)
          %Equal.sym(Nat, Word.to_nat(p, Word.inc(p, wt)), 1n+Word.to_nat(p, wt), nth.word_inc_nat(p, wt, ut, ht)) :
            {Nat.double(_) == 2n+Nat.double(Word.to_nat(p, wt)) : Nat}
          {==}
        case WCon{True{}, +wt} WCon{True{}, +ut}:
          +ht = nth.le_odd_even_inv(Word.to_nat(p, wt), Word.to_nat(p, ut), h)
          %Equal.sym(Nat, Word.to_nat(p, Word.inc(p, wt)), 1n+Word.to_nat(p, wt), nth.word_inc_nat(p, wt, ut, ht)) :
            {Nat.double(_) == 2n+Nat.double(Word.to_nat(p, wt)) : Nat}
          {==}

def nth.u32_inc_nat(a: U32, b: U32, h: N.Le(1n+U32.to_nat(a), U32.to_nat(b))) ->
  {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  match a b:
    case U32{w} U32{u}:
      nth.word_inc_nat(32n, w, u, h)

def nth.from_nat_to_nat(+n: Nat, +b: U32, +h: N.Le(n, U32.to_nat(b))) -> {U32.to_nat(U32.from_nat(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +ep = nth.from_nat_to_nat(p, b, N.weaken(p, U32.to_nat(b), h))
      +hp = N.le_rw_l(1n+p, 1n+U32.to_nat(U32.from_nat(p)), U32.to_nat(b),
        Equal.cong(Nat, Nat, z => 1n+z, p, U32.to_nat(U32.from_nat(p)), Equal.sym(Nat, U32.to_nat(U32.from_nat(p)), p, ep)), h)
      Equal.trans(Nat, U32.to_nat(U32.inc(U32.from_nat(p))), 1n+U32.to_nat(U32.from_nat(p)), 1n+p,
        nth.u32_inc_nat(U32.from_nat(p), b, hp), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(U32.from_nat(p)), p, ep))

def nth.from_nat_ne_zero(+p: Nat, +b: U32, h: N.Le(1n+p, U32.to_nat(b))) -> {U32.is_ne(U32.from_nat(1n+p), 0) == True{} : Bool}:
  K.bool.case(U32.is_zero(U32.from_nat(1n+p)), {U32.is_ne(U32.from_nat(1n+p), 0) == True{} : Bool},
    ht => (
      +ez = K.u32.is_zero_t(U32.from_nat(1n+p), ht)
      +e1 = Equal.trans(Nat, 1n+p, U32.to_nat(U32.from_nat(1n+p)), 0n,
        Equal.sym(Nat, U32.to_nat(U32.from_nat(1n+p)), 1n+p, nth.from_nat_to_nat(1n+p, b, h)),
        Equal.cong(U32, Nat, z => U32.to_nat(z), U32.from_nat(1n+p), 0, ez))
      Empty.absurd({U32.is_ne(U32.from_nat(1n+p), 0) == True{} : Bool}, N.false_ne_true(
        Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+p, 0n, e1)))),
    hf => (
      %Equal.sym(Bool, U32.is_zero(U32.from_nat(1n+p)), False{}, hf) : {Bool.not(_) == True{} : Bool}
      {==}))

def nth.adc_zero_t(+n: Nat, a: Word(n)) -> {Word.adc(n, a, N.ones(n, 0n), True{}, True{}) == a : Word(n)}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{False{}, +at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
            Word.adc(p, at, N.ones(p, 0n), True{}, True{}), at, nth.adc_zero_t(p, at))
        case WCon{True{}, +at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
            Word.adc(p, at, N.ones(p, 0n), True{}, True{}), at, nth.adc_zero_t(p, at))

def nth.adc_inc_f(+n: Nat, a: Word(n)) -> {Word.adc(n, Word.inc(n, a), N.ones(n, 0n), True{}, False{}) == a : Word(n)}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{False{}, +at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
            Word.adc(p, at, N.ones(p, 0n), True{}, True{}), at, nth.adc_zero_t(p, at))
        case WCon{True{}, +at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
            Word.adc(p, Word.inc(p, at), N.ones(p, 0n), True{}, False{}), at, nth.adc_inc_f(p, at))

def nth.word_sub_inc_one(+p: Nat, a: Word(1n+p)) ->
  {Word.sub(1n+p, Word.inc(1n+p, a), N.bit(1n+p, 0n)) == a : Word(1n+p)}:
  match a:
    case WCon{False{}, +at}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
        Word.adc(p, at, N.ones(p, 0n), True{}, True{}), at, nth.adc_zero_t(p, at))
    case WCon{True{}, +at}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
        Word.adc(p, Word.inc(p, at), N.ones(p, 0n), True{}, False{}), at, nth.adc_inc_f(p, at))

def nth.u32_sub_inc_one(a: U32) -> {U32.sub(U32.inc(a), 1) == a : U32}:
  match a:
    case U32{w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.sub(32n, Word.inc(32n, w), N.bit(32n, 0n)), w,
        nth.word_sub_inc_one(31n, w))

# Helpers: Pigeonhole for distinct U32s below bound
# -------------------------------------------------

def nth.u32_lt_nat_of(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), e: N.T(Cmp.is_lt(c))) -> N.Le(1n+x, y):
  match c:
    case LT{}:
      h
    case EQ{}:
      Empty.absurd(N.Le(1n+x, y), e)
    case GT{}:
      Empty.absurd(N.Le(1n+x, y), e)

def nth.u32_lt_nat(+a: U32, +b: U32, +e: {U32.is_lt(a, b) == True{} : Bool}) -> N.Le(1n+U32.to_nat(a), U32.to_nat(b)):
  nth.u32_lt_nat_of(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toT(U32.is_lt(a, b), e))

def nth.cmp_eq_of_nat_eq(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), e: {x == y : Nat}) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_rw_r(1n+x, y, x, Equal.sym(Nat, x, y, e), h)))
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_rw_r(1n+y, x, y, e, h)))

def nth.u32_eq_of_nat_eq(+a: U32, +b: U32, +e: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {U32.is_eq(a, b) == True{} : Bool}:
  nth.cmp_eq_of_nat_eq(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), e)

def nth.to_nats(cs: List<&2, U32>) -> List<&2, Nat>:
  match cs:
    case Nil{}:
      []
    case Con{c, rest}:
      Con{U32.to_nat(c), nth.to_nats(rest)}

def nth.to_nats_len(cs: List<&2, U32>) -> {List.length(&2, Nat, nth.to_nats(cs)) == List.length(&2, U32, cs) : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Nat, nth.to_nats(rest)), List.length(&2, U32, rest),
        nth.to_nats_len(rest))

def nth.mem_of_has(cs: List<&2, U32>, +x: U32, +h: {K.Has(nth.to_nats(cs), U32.to_nat(x)) == True{} : Bool}) ->
  {K.Mem(cs, x) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Con{+c, +rest}:
      K.bool.case(Nat.is_eq(U32.to_nat(c), U32.to_nat(x)), {K.Mem(Con{c, rest}, x) == True{} : Bool},
        ht => K.bool.or_l(U32.is_eq(c, x), K.Mem(rest, x), nth.u32_eq_of_nat_eq(c, x, K.nat.is_eq_ok(U32.to_nat(c), U32.to_nat(x), ht))),
        hf => (
          +hr = Equal.trans(Bool, K.Has(nth.to_nats(rest), U32.to_nat(x)), Bool.or(False{}, K.Has(nth.to_nats(rest), U32.to_nat(x))), True{},
            {==}, Equal.trans(Bool, Bool.or(False{}, K.Has(nth.to_nats(rest), U32.to_nat(x))),
              Bool.or(Nat.is_eq(U32.to_nat(c), U32.to_nat(x)), K.Has(nth.to_nats(rest), U32.to_nat(x))), True{},
              Equal.cong(Bool, Bool, z => Bool.or(z, K.Has(nth.to_nats(rest), U32.to_nat(x))), False{}, Nat.is_eq(U32.to_nat(c), U32.to_nat(x)),
                Equal.sym(Bool, Nat.is_eq(U32.to_nat(c), U32.to_nat(x)), False{}, hf)), h))
          K.bool.or_r(U32.is_eq(c, x), K.Mem(rest, x), nth.mem_of_has(rest, x, hr))))

def nth.nat_nodup(xs: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+x, +rest}:
      Bool.not(K.Has(rest, x)) && nth.nat_nodup(rest)

def nth.to_nats_nodup(cs: List<&2, U32>, +h: {Hp.V.nodup(cs) == True{} : Bool}) ->
  {nth.nat_nodup(nth.to_nats(cs)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +h1 = K.bool.not_t(K.Mem(rest, c), K.bool.and_l(Bool.not(K.Mem(rest, c)), Hp.V.nodup(rest), h))
      +h2 = K.bool.and_r(Bool.not(K.Mem(rest, c)), Hp.V.nodup(rest), h)
      +hnh = K.bool.case(K.Has(nth.to_nats(rest), U32.to_nat(c)), {K.Has(nth.to_nats(rest), U32.to_nat(c)) == False{} : Bool},
        ht => K.bool.tf2({K.Has(nth.to_nats(rest), U32.to_nat(c)) == False{} : Bool}, K.Mem(rest, c), nth.mem_of_has(rest, c, ht), h1),
        hf => hf)
      K.bool.and_i(Bool.not(K.Has(nth.to_nats(rest), U32.to_nat(c))), nth.nat_nodup(nth.to_nats(rest)),
        K.bool.not_f(K.Has(nth.to_nats(rest), U32.to_nat(c)), hnh), nth.to_nats_nodup(rest, h2))

def nth.all_lt(xs: List<&2, Nat>, +b: Nat) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Nat.is_lt(x, b) && nth.all_lt(rest, b)

def nth.lt_zero(x: Nat, +h: {Nat.is_lt(x, 0n) == True{} : Bool}) -> Empty:
  match x:
    case 0n:
      K.bool.ff(Empty, h)
    case 1n+_:
      K.bool.ff(Empty, h)

def nth.lt_succ_ne(x: Nat, b: Nat, +hl: {Nat.is_lt(x, 1n+b) == True{} : Bool}, +hn: {Nat.is_eq(x, b) == False{} : Bool}) ->
  {Nat.is_lt(x, b) == True{} : Bool}:
  match x b:
    case 0n 0n:
      K.bool.tf({False{} == True{} : Bool}, hn)
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      Empty.absurd({False{} == True{} : Bool}, nth.lt_zero(p, hl))
    case 1n+p 1n+q:
      nth.lt_succ_ne(p, q, hl, hn)

def nth.all_lt_drop(xs: List<&2, Nat>, +b: Nat, +hl: {nth.all_lt(xs, 1n+b) == True{} : Bool},
  +hn: {K.Has(xs, b) == False{} : Bool}) -> {nth.all_lt(xs, b) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +h1 = K.bool.and_l(Nat.is_lt(x, 1n+b), nth.all_lt(rest, 1n+b), hl)
      +h2 = K.bool.and_r(Nat.is_lt(x, 1n+b), nth.all_lt(rest, 1n+b), hl)
      +he = K.bool.case(Nat.is_eq(x, b), {Nat.is_eq(x, b) == False{} : Bool},
        ht => K.bool.tf2({Nat.is_eq(x, b) == False{} : Bool}, Bool.or(Nat.is_eq(x, b), K.Has(rest, b)), K.bool.or_l(Nat.is_eq(x, b), K.Has(rest, b), ht), hn),
        hf => hf)
      +hr = K.bool.case(K.Has(rest, b), {K.Has(rest, b) == False{} : Bool},
        ht => K.bool.tf2({K.Has(rest, b) == False{} : Bool}, Bool.or(Nat.is_eq(x, b), K.Has(rest, b)), K.bool.or_r(Nat.is_eq(x, b), K.Has(rest, b), ht), hn),
        hf => hf)
      K.bool.and_i(Nat.is_lt(x, b), nth.all_lt(rest, b), nth.lt_succ_ne(x, b, h1, he), nth.all_lt_drop(rest, b, h2, hr))

def nth.rm(xs: List<&2, Nat>, +b: Nat) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      []
    case Con{+x, +rest}:
      Bool.pick(List<&2, Nat>, Nat.is_eq(x, b), rest, Con{x, nth.rm(rest, b)})

def nth.rm_has_sub(xs: List<&2, Nat>, +b: Nat, +y: Nat, +h: {K.Has(nth.rm(xs, b), y) == True{} : Bool}) ->
  {K.Has(xs, y) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      K.bool.case(Nat.is_eq(x, b), {K.Has(Con{x, rest}, y) == True{} : Bool},
        ht => (
          +hr = Equal.trans(Bool, K.Has(rest, y), K.Has(Bool.pick(List<&2, Nat>, Nat.is_eq(x, b), rest, Con{x, nth.rm(rest, b)}), y), True{},
            Equal.cong(Bool, Bool, z => K.Has(Bool.pick(List<&2, Nat>, z, rest, Con{x, nth.rm(rest, b)}), y), True{}, Nat.is_eq(x, b),
              Equal.sym(Bool, Nat.is_eq(x, b), True{}, ht)), h)
          K.bool.or_r(Nat.is_eq(x, y), K.Has(rest, y), hr)),
        hf => (
          +hr = Equal.trans(Bool, K.Has(Con{x, nth.rm(rest, b)}, y), K.Has(Bool.pick(List<&2, Nat>, Nat.is_eq(x, b), rest, Con{x, nth.rm(rest, b)}), y), True{},
            Equal.cong(Bool, Bool, z => K.Has(Bool.pick(List<&2, Nat>, z, rest, Con{x, nth.rm(rest, b)}), y), False{}, Nat.is_eq(x, b),
              Equal.sym(Bool, Nat.is_eq(x, b), False{}, hf)), h)
          K.bool.case(Nat.is_eq(x, y), {K.Has(Con{x, rest}, y) == True{} : Bool},
            ht2 => K.bool.or_l(Nat.is_eq(x, y), K.Has(rest, y), ht2),
            hf2 => (
              +hr2 = Equal.trans(Bool, K.Has(nth.rm(rest, b), y), Bool.or(Nat.is_eq(x, y), K.Has(nth.rm(rest, b), y)), True{},
                Equal.cong(Bool, Bool, z => Bool.or(z, K.Has(nth.rm(rest, b), y)), False{}, Nat.is_eq(x, y),
                  Equal.sym(Bool, Nat.is_eq(x, y), False{}, hf2)), hr)
              K.bool.or_r(Nat.is_eq(x, y), K.Has(rest, y), nth.rm_has_sub(rest, b, y, hr2))))))

def nth.rm_no_b(xs: List<&2, Nat>, +b: Nat, +hn: {nth.nat_nodup(xs) == True{} : Bool}) ->
  {K.Has(nth.rm(xs, b), b) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +h1 = K.bool.not_t(K.Has(rest, x), K.bool.and_l(Bool.not(K.Has(rest, x)), nth.nat_nodup(rest), hn))
      +h2 = K.bool.and_r(Bool.not(K.Has(rest, x)), nth.nat_nodup(rest), hn)
      K.bool.case(Nat.is_eq(x, b), {K.Has(nth.rm(Con{x, rest}, b), b) == False{} : Bool},
        ht => (
          %Equal.sym(Bool, Nat.is_eq(x, b), True{}, ht) : {K.Has(Bool.pick(List<&2, Nat>, _, rest, Con{x, nth.rm(rest, b)}), b) == False{} : Bool}
          +ex = K.nat.is_eq_ok(x, b, ht)
          %ex : {K.Has(rest, _) == False{} : Bool}
          h1),
        hf => (
          %Equal.sym(Bool, Nat.is_eq(x, b), False{}, hf) : {K.Has(Bool.pick(List<&2, Nat>, _, rest, Con{x, nth.rm(rest, b)}), b) == False{} : Bool}
          K.bool.or_f(Nat.is_eq(x, b), K.Has(nth.rm(rest, b), b), hf, nth.rm_no_b(rest, b, h2))))

def nth.rm_nodup(xs: List<&2, Nat>, +b: Nat, +hn: {nth.nat_nodup(xs) == True{} : Bool}) ->
  {nth.nat_nodup(nth.rm(xs, b)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +h1 = K.bool.not_t(K.Has(rest, x), K.bool.and_l(Bool.not(K.Has(rest, x)), nth.nat_nodup(rest), hn))
      +h2 = K.bool.and_r(Bool.not(K.Has(rest, x)), nth.nat_nodup(rest), hn)
      K.bool.case(Nat.is_eq(x, b), {nth.nat_nodup(nth.rm(Con{x, rest}, b)) == True{} : Bool},
        ht => (
          %Equal.sym(Bool, Nat.is_eq(x, b), True{}, ht) : {nth.nat_nodup(Bool.pick(List<&2, Nat>, _, rest, Con{x, nth.rm(rest, b)})) == True{} : Bool}
          h2),
        hf => (
          %Equal.sym(Bool, Nat.is_eq(x, b), False{}, hf) : {nth.nat_nodup(Bool.pick(List<&2, Nat>, _, rest, Con{x, nth.rm(rest, b)})) == True{} : Bool}
          +hnx = K.bool.case(K.Has(nth.rm(rest, b), x), {K.Has(nth.rm(rest, b), x) == False{} : Bool},
            ht2 => K.bool.tf2({K.Has(nth.rm(rest, b), x) == False{} : Bool}, K.Has(rest, x), nth.rm_has_sub(rest, b, x, ht2), h1),
            hf2 => hf2)
          K.bool.and_i(Bool.not(K.Has(nth.rm(rest, b), x)), nth.nat_nodup(nth.rm(rest, b)),
            K.bool.not_f(K.Has(nth.rm(rest, b), x), hnx), nth.rm_nodup(rest, b, h2))))

def nth.rm_all_lt(xs: List<&2, Nat>, +b: Nat, +k: Nat, +hl: {nth.all_lt(xs, k) == True{} : Bool}) ->
  {nth.all_lt(nth.rm(xs, b), k) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +h1 = K.bool.and_l(Nat.is_lt(x, k), nth.all_lt(rest, k), hl)
      +h2 = K.bool.and_r(Nat.is_lt(x, k), nth.all_lt(rest, k), hl)
      K.bool.case(Nat.is_eq(x, b), {nth.all_lt(nth.rm(Con{x, rest}, b), k) == True{} : Bool},
        ht => (
          %Equal.sym(Bool, Nat.is_eq(x, b), True{}, ht) : {nth.all_lt(Bool.pick(List<&2, Nat>, _, rest, Con{x, nth.rm(rest, b)}), k) == True{} : Bool}
          h2),
        hf => (
          %Equal.sym(Bool, Nat.is_eq(x, b), False{}, hf) : {nth.all_lt(Bool.pick(List<&2, Nat>, _, rest, Con{x, nth.rm(rest, b)}), k) == True{} : Bool}
          K.bool.and_i(Nat.is_lt(x, k), nth.all_lt(nth.rm(rest, b), k), h1, nth.rm_all_lt(rest, b, k, h2))))

def nth.rm_len(xs: List<&2, Nat>, +b: Nat, +hh: {K.Has(xs, b) == True{} : Bool}) ->
  {1n+List.length(&2, Nat, nth.rm(xs, b)) == List.length(&2, Nat, xs) : Nat}:
  match xs:
    case Nil{}:
      K.bool.ff({1n == 0n : Nat}, hh)
    case Con{+x, +rest}:
      K.bool.case(Nat.is_eq(x, b), {1n+List.length(&2, Nat, nth.rm(Con{x, rest}, b)) == 1n+List.length(&2, Nat, rest) : Nat},
        ht => (
          %Equal.sym(Bool, Nat.is_eq(x, b), True{}, ht) : {1n+List.length(&2, Nat, Bool.pick(List<&2, Nat>, _, rest, Con{x, nth.rm(rest, b)})) == 1n+List.length(&2, Nat, rest) : Nat}
          {==}),
        hf => (
          %Equal.sym(Bool, Nat.is_eq(x, b), False{}, hf) : {1n+List.length(&2, Nat, Bool.pick(List<&2, Nat>, _, rest, Con{x, nth.rm(rest, b)})) == 1n+List.length(&2, Nat, rest) : Nat}
          +hr = Equal.trans(Bool, K.Has(rest, b), Bool.or(Nat.is_eq(x, b), K.Has(rest, b)), True{},
            Equal.cong(Bool, Bool, z => Bool.or(z, K.Has(rest, b)), False{}, Nat.is_eq(x, b),
              Equal.sym(Bool, Nat.is_eq(x, b), False{}, hf)), hh)
          Equal.cong(Nat, Nat, z => 1n+z, 1n+List.length(&2, Nat, nth.rm(rest, b)), List.length(&2, Nat, rest),
            nth.rm_len(rest, b, hr))))

def nth.pigeon(b: Nat, +xs: List<&2, Nat>, +hn: {nth.nat_nodup(xs) == True{} : Bool}, +hl: {nth.all_lt(xs, b) == True{} : Bool}) ->
  N.Le(List.length(&2, Nat, xs), b):
  match b:
    case 0n:
      match xs:
        case Nil{}:
          Unit{}
        case Con{+x, +rest}:
          Empty.absurd(N.Le(1n+List.length(&2, Nat, rest), 0n), nth.lt_zero(x, K.bool.and_l(Nat.is_lt(x, 0n), nth.all_lt(rest, 0n), hl)))
    case 1n++k:
      K.bool.case(K.Has(xs, k), N.Le(List.length(&2, Nat, xs), 1n+k),
        ht => (
          +ys = nth.rm(xs, k)
          +hnd = nth.rm_nodup(xs, k, hn)
          +hlt = nth.all_lt_drop(ys, k, nth.rm_all_lt(xs, k, 1n+k, hl), nth.rm_no_b(xs, k, hn))
          +ih = nth.pigeon(k, ys, hnd, hlt)
          N.le_rw_l(1n+List.length(&2, Nat, ys), List.length(&2, Nat, xs), 1n+k, nth.rm_len(xs, k, ht), ih)),
        hf => (
          +hlt = nth.all_lt_drop(xs, k, hl, hf)
          N.le_succ(List.length(&2, Nat, xs), k, nth.pigeon(k, xs, hn, hlt))))

# Helpers: Chain nodes and state setters
# --------------------------------------

def nth.chs_nodes_len(as: List<&2, A.Ag>, +m: Cr.Cir.Cells, +c: U32) ->
  {List.length(&2, U32, Hp.Chs.nodes.go(as, m, c)) == List.length(&2, A.Ag, as) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c))),
        List.length(&2, A.Ag, rest), nth.chs_nodes_len(rest, m, Hp.Fd(1n, m, c)))

def nth.append_nil(-A: Data, xs: List<&2, A>) -> {List.append(&2, A, xs, []) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{x, z}, List.append(&2, A, rest, []), rest, nth.append_nil(A, rest))

def nth.chs_all_lt(as: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +hg: {Hp.Chs.go(as, x, st, c) == True{} : Bool}) ->
  {nth.all_lt(nth.to_nats(Hp.Chs.nodes.go(as, Lg.St.cells(st), c)), U32.to_nat(Lg.St.next(st))) == True{} : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{+ag, +rest}:
      +m = Lg.St.cells(st)
      +h7 = K.bool.and_l(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
        Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)) &&
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), hg)
      +hr = K.bool.and_r(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
        Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)) &&
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), hg)
      +h6 = K.bool.and_l(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
        Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)),
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), h7)
      +h5 = K.bool.and_l(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
        Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))), Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), h6)
      +h4 = K.bool.and_l(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
        Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()),
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))), h5)
      +h3 = K.bool.and_l(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
        Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), h4)
      +h2 = K.bool.and_l(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        Bool.not(Hp.Fl(m, c, Mc.F.static())), h3)
      +h1 = K.bool.and_l(Hp.V.own(x, st, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), h2)
      +hlt = K.bool.and_r(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), h1)
      +hle = nth.u32_lt_nat(c, Lg.St.next(st), hlt)
      +hnl = nth.lt_of_le_succ(U32.to_nat(c), U32.to_nat(Lg.St.next(st)), hle)
      K.bool.and_i(Nat.is_lt(U32.to_nat(c), U32.to_nat(Lg.St.next(st))),
        nth.all_lt(nth.to_nats(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c))), U32.to_nat(Lg.St.next(st))),
        hnl, nth.chs_all_lt(rest, x, st, Hp.Fd(1n, m, c), hr))

def nth.list_set_same(-A: Data, xs: List<&2, A>, r: Nat, +v: A, +h: {List.get(&2, A, xs, r) == Some{v} : Maybe<&2, A>}) ->
  {List.set(&2, A, xs, r, v) == xs : List<&2, A>}:
  match xs r:
    case Nil{} _:
      Empty.absurd({Nil{} == Nil{} : List<&2, A>}, (%h : K.maybe.T(A, _); Unit{}))
    case Con{+x, +t} 0n:
      +ex = nth.some_eq(A, x, v, h)
      Equal.cong(A, List<&2, A>, z => Con{z, t}, v, x, Equal.sym(A, x, v, ex))
    case Con{+x, +t} 1n+p:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{x, z}, List.set(&2, A, t, p, v), t, nth.list_set_same(A, t, p, v, h))

def nth.st_set_same(st: Cr.Cir.State, +r: Nat, +v: U32, +h: {Lg.Reg(st, r) == Some{v} : Maybe<&2, U32>}) ->
  {Lg.St.set(st, r, v) == st : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{+regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      Equal.cong(List<&2, U32>, Cr.Cir.State, z => Cr.Cir.State{z, cells, free, next, first, image, pages, limit, input, out, outn},
        List.set(&2, U32, regs, r, v), regs, nth.list_set_same(U32, regs, r, v, h))

def nth.list_set_set(-A: Data, xs: List<&2, A>, r: Nat, +a: A, +b: A) ->
  {List.set(&2, A, List.set(&2, A, xs, r, a), r, b) == List.set(&2, A, xs, r, b) : List<&2, A>}:
  match xs r:
    case Nil{} _:
      {==}
    case Con{_, t} 0n:
      {==}
    case Con{x, t} 1n+p:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{x, z}, List.set(&2, A, List.set(&2, A, t, p, a), p, b),
        List.set(&2, A, t, p, b), nth.list_set_set(A, t, p, a, b))

def nth.list_set_comm(-A: Data, xs: List<&2, A>, r1: Nat, r2: Nat, +a: A, +b: A,
  +hn: {Nat.is_eq(r1, r2) == False{} : Bool}) ->
  {List.set(&2, A, List.set(&2, A, xs, r1, a), r2, b) == List.set(&2, A, List.set(&2, A, xs, r2, b), r1, a) : List<&2, A>}:
  match xs r1 r2:
    case Nil{} _ _:
      {==}
    case Con{_, t} 0n 0n:
      K.bool.tf({Con{b, t} == Con{a, t} : List<&2, A>}, hn)
    case Con{_, _} 0n 1n+q:
      {==}
    case Con{_, _} 1n+p 0n:
      {==}
    case Con{x, t} 1n+p 1n+q:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{x, z},
        List.set(&2, A, List.set(&2, A, t, p, a), q, b), List.set(&2, A, List.set(&2, A, t, q, b), p, a),
        nth.list_set_comm(A, t, p, q, a, b, hn))

def nth.nat_eq_sym(+a: Nat, +b: Nat, +h: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_eq(b, a) == False{} : Bool}:
  K.bool.case(Nat.is_eq(b, a), {Nat.is_eq(b, a) == False{} : Bool},
    ht => (
      +e = K.nat.is_eq_ok(b, a, ht)
      K.bool.tf({Nat.is_eq(b, a) == False{} : Bool}, Equal.trans(Bool, True{}, Nat.is_eq(a, a), False{},
        Equal.sym(Bool, Nat.is_eq(a, a), True{}, K.nat.is_eq_refl(a)),
        Equal.trans(Bool, Nat.is_eq(a, a), Nat.is_eq(a, b), False{},
          Equal.cong(Nat, Bool, z => Nat.is_eq(a, z), a, b, Equal.sym(Nat, b, a, e)), h)))),
    hf => hf)

def nth.st_nth_set(st: Cr.Cir.State, +rt1: Nat, +rt2: Nat, +hd: {Nat.is_eq(rt1, rt2) == False{} : Bool}, +a: U32, +b: U32, +c: U32) ->
  {R.Nth.st(Lg.St.set(Lg.St.set(st, rt2, a), rt1, b), rt1, rt2, c) == R.Nth.st(st, rt1, rt2, c) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{+regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      +e1 = nth.list_set_comm(U32, List.set(&2, U32, regs, rt2, a), rt1, rt2, b, c, hd)
      +e2 = Equal.cong(List<&2, U32>, List<&2, U32>, z => List.set(&2, U32, z, rt1, b),
        List.set(&2, U32, List.set(&2, U32, regs, rt2, a), rt2, c), List.set(&2, U32, regs, rt2, c),
        nth.list_set_set(U32, regs, rt2, a, c))
      +e3 = Equal.cong(List<&2, U32>, List<&2, U32>, z => List.set(&2, U32, z, rt1, 0),
        List.set(&2, U32, List.set(&2, U32, List.set(&2, U32, regs, rt2, a), rt1, b), rt2, c),
        List.set(&2, U32, List.set(&2, U32, regs, rt2, c), rt1, b),
        Equal.trans(List<&2, U32>,
          List.set(&2, U32, List.set(&2, U32, List.set(&2, U32, regs, rt2, a), rt1, b), rt2, c),
          List.set(&2, U32, List.set(&2, U32, List.set(&2, U32, regs, rt2, a), rt2, c), rt1, b),
          List.set(&2, U32, List.set(&2, U32, regs, rt2, c), rt1, b), e1, e2))
      +e4 = nth.list_set_set(U32, List.set(&2, U32, regs, rt2, c), rt1, b, 0)
      Equal.cong(List<&2, U32>, Cr.Cir.State, z => Cr.Cir.State{z, cells, free, next, first, image, pages, limit, input, out, outn},
        List.set(&2, U32, List.set(&2, U32, List.set(&2, U32, List.set(&2, U32, regs, rt2, a), rt1, b), rt2, c), rt1, 0),
        List.set(&2, U32, List.set(&2, U32, regs, rt2, c), rt1, 0),
        Equal.trans(List<&2, U32>,
          List.set(&2, U32, List.set(&2, U32, List.set(&2, U32, List.set(&2, U32, regs, rt2, a), rt1, b), rt2, c), rt1, 0),
          List.set(&2, U32, List.set(&2, U32, List.set(&2, U32, regs, rt2, c), rt1, b), rt1, 0),
          List.set(&2, U32, List.set(&2, U32, regs, rt2, c), rt1, 0), e3, e4))

def nth.chs_go_set(as: List<&2, A.Ag>, +x: Hp.Cx, st: Cr.Cir.State, +c: U32, +r: Nat, +v: U32) ->
  {Hp.Chs.go(as, x, Lg.St.set(st, r, v), c) == Hp.Chs.go(as, x, st, c) : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{+ag, +rest}:
      match st:
        case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
          +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
          +ih = nth.chs_go_set(rest, x, s, Hp.Fd(1n, cells, c), r, v)
          Equal.cong(Bool, Bool, z => Hp.V.own(x, s, c) && Cr.Cir.is_cell(c, image, first, next) &&
            Bool.not(Hp.Fl(cells, c, Mc.F.static())) && U32.is_eq(Hp.Tg(cells, c), Mc.K.arg()) &&
            U32.is_eq(Hp.Qn(cells, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(cells, c, Mc.F.known()), Hp.V.ag.k(ag)) &&
            Hp.V.held.at(x, s, Hp.Fd(2n, cells, c), 0n, Hp.V.ag.t(ag)) && z,
            Hp.Chs.go(rest, x, Lg.St.set(s, r, v), Hp.Fd(1n, cells, c)), Hp.Chs.go(rest, x, s, Hp.Fd(1n, cells, c)), ih)

def nth.eval_field_g(+in_func: Bool, +k: Nat, +r: Nat, st: Cr.Cir.State, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(in_func, Mc.M.f(k, Mc.M.g(r)), st) == Some{Hp.Fd(k, Lg.St.cells(st), c)} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      %Equal.sym(Maybe<&2, U32>, List.get(&2, U32, regs, r), Some{c}, hr) :
        {Cr.Cir.eval.field(k, _, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}) == Some{Hp.Fd(k, cells, c)} : Maybe<&2, U32>}
      %Equal.sym(Bool, Cr.Cir.is_cell(c, image, first, next), True{}, hc) :
        {Cr.Cir.eval.field.if(_, k, cells, c) == Some{Hp.Fd(k, cells, c)} : Maybe<&2, U32>}
      {==}

def nth.eval_sub_1(+in_func: Bool, +r: Nat, +st: Cr.Cir.State, +v: U32, +hr: {Lg.Reg(st, r) == Some{v} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(in_func, Mc.M.sub(Mc.M.g(r), Mc.M.c(1)), st) == Some{U32.sub(v, 1)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Lg.Reg(st, r), Some{v}, hr) :
    {Cr.Cir.eval.op(Cr.Cir.Op.sub{}, _, Some{1}) == Some{U32.sub(v, 1)} : Maybe<&2, U32>}
  {==}

def nth.wp_set.go(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +r: Nat, +e: Cr.Cir.Expr, st: Cr.Cir.State, +b: Nat,
  -K0: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H0: U32 -> Cr.Cir.State -> Type,
  +v: U32, +he: {Cr.Cir.eval.in(in_func, e, st) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}, q: K0(H0, Lg.St.set(st, r, v))) ->
  Lg.WP.go(funcs, in_func, Cr.Cir.Stmt.set{r, e}, b, K0, H0, st):
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, e, s), Some{v}, he) :
        Lg.WP.ok(Cr.Cir.exec.set(r, _, s), Lg.Lim(s), b, K0, H0)
      %Equal.sym(Bool, Nat.is_lt(r, List.length(&2, U32, regs)), True{}, hr) :
        Lg.WP.ok(Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, regs, r, v), s), Lg.Lim(s), b, K0, H0)
      q

# Recursion for M.nth_in using tot.while.done.go / tot.while.step.go
# ------------------------------------------------------------------

def nth.body(+rt1: Nat, +rt2: Nat) -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(rt2, Mc.M.f(1n, Mc.M.g(rt2))),
    Mc.M.set(rt1, Mc.M.sub(Mc.M.g(rt1), Mc.M.c(1)))])

def nth.go(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +n: Nat, +x: Hp.Cx, +st0: Cr.Cir.State,
  +rt1: Nat, +rt2: Nat, +hd: {Nat.is_eq(rt1, rt2) == False{} : Bool}, +target: U32, +st: Cr.Cir.State,
  +ce: U32, +as: List<&2, A.Ag>,
  +hgo: {Hp.Chs.go(as, x, st, ce) == True{} : Bool},
  +ht2: {Lg.Reg(st, rt2) == Some{ce} : Maybe<&2, U32>},
  +ht1: {Lg.Reg(st, rt1) == Some{U32.from_nat(n)} : Maybe<&2, U32>},
  +hlt: {Nat.is_lt(n, List.length(&2, A.Ag, as)) == True{} : Bool},
  +hb: N.Le(n, U32.to_nat(Lg.St.next(st0))),
  +heq: {R.Nth.st(st, rt1, rt2, R.Nth(n, Lg.St.cells(st), ce)) == R.Nth.st(st0, rt1, rt2, target) : Cr.Cir.State}) ->
  Lg.Tot.go(funcs, in_func, Mc.M.nth_in(rt1, rt2), st, 0n, st2 => {st2 == R.Nth.st(st0, rt1, rt2, target) : Cr.Cir.State}, Lg.No):
  match n as:
    case 0n _:
      +ec = Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Cr.Cir.eval.op(Cr.Cir.Op.ne{}, z, Some{0}),
        Lg.Reg(st, rt1), Some{0}, ht1)
      +es1 = nth.st_set_same(st, rt2, ce, ht2)
      +es2 = Equal.trans(Cr.Cir.State, R.Nth.st(st, rt1, rt2, ce), Lg.St.set(st, rt1, 0), st,
        Equal.cong(Cr.Cir.State, Cr.Cir.State, z => Lg.St.set(z, rt1, 0), Lg.St.set(st, rt2, ce), st, es1),
        nth.st_set_same(st, rt1, 0, ht1))
      Lg.tot.while.done.go(funcs, in_func, Mc.M.ne(Mc.M.g(rt1), Mc.M.c(0)), nth.body(rt1, rt2), st, 0n,
        st2 => {st2 == R.Nth.st(st0, rt1, rt2, target) : Cr.Cir.State}, Lg.No, 0, ec, {==},
        Equal.trans(Cr.Cir.State, st, R.Nth.st(st, rt1, rt2, ce), R.Nth.st(st0, rt1, rt2, target),
          Equal.sym(Cr.Cir.State, R.Nth.st(st, rt1, rt2, ce), st, es2), heq))
    case 1n+k Nil{}:
      K.bool.ff(Lg.Tot.go(funcs, in_func, Mc.M.nth_in(rt1, rt2), st, 0n, st2 => {st2 == R.Nth.st(st0, rt1, rt2, target) : Cr.Cir.State}, Lg.No), hlt)
    case 1n+k Con{+ag, +rest}:
      +m = Lg.St.cells(st)
      +ce1 = Hp.Fd(1n, m, ce)
      +h7 = K.bool.and_l(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
        Bool.not(Hp.Fl(m, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(m, ce), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m, ce, Mc.F.known()), Hp.V.ag.k(ag)) &&
        Hp.V.held.at(x, st, Hp.Fd(2n, m, ce), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st, ce1), hgo)
      +hgo_r = K.bool.and_r(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
        Bool.not(Hp.Fl(m, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(m, ce), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m, ce, Mc.F.known()), Hp.V.ag.k(ag)) &&
        Hp.V.held.at(x, st, Hp.Fd(2n, m, ce), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st, ce1), hgo)
      +h6 = K.bool.and_l(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
        Bool.not(Hp.Fl(m, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(m, ce), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m, ce, Mc.F.known()), Hp.V.ag.k(ag)),
        Hp.V.held.at(x, st, Hp.Fd(2n, m, ce), 0n, Hp.V.ag.t(ag)), h7)
      +h5 = K.bool.and_l(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
        Bool.not(Hp.Fl(m, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(m, ce), Mc.Img.quan(Hp.V.ag.q(ag))), Hp.V.beq(Hp.Fl(m, ce, Mc.F.known()), Hp.V.ag.k(ag)), h6)
      +h4 = K.bool.and_l(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
        Bool.not(Hp.Fl(m, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()),
        U32.is_eq(Hp.Qn(m, ce), Mc.Img.quan(Hp.V.ag.q(ag))), h5)
      +h3 = K.bool.and_l(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
        Bool.not(Hp.Fl(m, ce, Mc.F.static())), U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()), h4)
      +h2 = K.bool.and_l(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        Bool.not(Hp.Fl(m, ce, Mc.F.static())), h3)
      +hcell = K.bool.and_r(Hp.V.own(x, st, ce), Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), h2)
      +hnt2 = Lg.reg.lt(st, rt2, ce, ht2)
      +hnt1 = Lg.reg.lt(st, rt1, U32.from_nat(1n+k), ht1)
      +hd2 = nth.nat_eq_sym(rt1, rt2, hd)
      +s1 = Lg.St.set(st, rt2, ce1)
      +hnt1_1 = Equal.trans(Bool, Nat.is_lt(rt1, Lg.St.nregs(s1)), Nat.is_lt(rt1, Lg.St.nregs(st)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(rt1, z), Lg.St.nregs(s1), Lg.St.nregs(st), Lg.nregs.set(st, rt2, ce1)), hnt1)
      +ht1_1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, rt1), Lg.Reg(st, rt1), Some{U32.from_nat(1n+k)},
        Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, rt1), Bool.pick(Maybe<&2, U32>, Nat.is_eq(rt2, rt1), Some{ce1}, Lg.Reg(st, rt1)), Lg.Reg(st, rt1),
          Lg.reg.set(st, rt2, ce1, rt1, hnt2),
          Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{ce1}, Lg.Reg(st, rt1)), Nat.is_eq(rt2, rt1), False{}, hd2)), ht1)
      +esub = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, Mc.M.sub(Mc.M.g(rt1), Mc.M.c(1)), s1),
        Some{U32.sub(U32.from_nat(1n+k), 1)}, Some{U32.from_nat(k)},
        nth.eval_sub_1(in_func, rt1, s1, U32.from_nat(1n+k), ht1_1),
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.sub(U32.inc(U32.from_nat(k)), 1), U32.from_nat(k),
          nth.u32_sub_inc_one(U32.from_nat(k))))
      +s2 = Lg.St.set(s1, rt1, U32.from_nat(k))
      +ht2_1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, rt2), Bool.pick(Maybe<&2, U32>, Nat.is_eq(rt2, rt2), Some{ce1}, Lg.Reg(st, rt2)), Some{ce1},
        Lg.reg.set(st, rt2, ce1, rt2, hnt2),
        Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{ce1}, Lg.Reg(st, rt2)), Nat.is_eq(rt2, rt2), True{}, K.nat.is_eq_refl(rt2)))
      +ht2_2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, rt2), Lg.Reg(s1, rt2), Some{ce1},
        Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, rt2), Bool.pick(Maybe<&2, U32>, Nat.is_eq(rt1, rt2), Some{U32.from_nat(k)}, Lg.Reg(s1, rt2)), Lg.Reg(s1, rt2),
          Lg.reg.set(s1, rt1, U32.from_nat(k), rt2, hnt1_1),
          Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{U32.from_nat(k)}, Lg.Reg(s1, rt2)), Nat.is_eq(rt1, rt2), False{}, hd)), ht2_1)
      +ht1_2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, rt1), Bool.pick(Maybe<&2, U32>, Nat.is_eq(rt1, rt1), Some{U32.from_nat(k)}, Lg.Reg(s1, rt1)), Some{U32.from_nat(k)},
        Lg.reg.set(s1, rt1, U32.from_nat(k), rt1, hnt1_1),
        Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{U32.from_nat(k)}, Lg.Reg(s1, rt1)), Nat.is_eq(rt1, rt1), True{}, K.nat.is_eq_refl(rt1)))
      +hgo1 = Equal.trans(Bool, Hp.Chs.go(rest, x, s1, ce1), Hp.Chs.go(rest, x, st, ce1), True{},
        nth.chs_go_set(rest, x, st, ce1, rt2, ce1), hgo_r)
      +hgo2 = Equal.trans(Bool, Hp.Chs.go(rest, x, s2, ce1), Hp.Chs.go(rest, x, s1, ce1), True{},
        nth.chs_go_set(rest, x, s1, ce1, rt1, U32.from_nat(k)), hgo1)
      +ecells = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s2), Lg.St.cells(s1), m,
        Lg.cells.set(s1, rt1, U32.from_nat(k)), Lg.cells.set(st, rt2, ce1))
      +heq2 = Equal.trans(Cr.Cir.State, R.Nth.st(s2, rt1, rt2, R.Nth(k, Lg.St.cells(s2), ce1)), R.Nth.st(st, rt1, rt2, R.Nth(k, m, ce1)), R.Nth.st(st0, rt1, rt2, target),
        Equal.trans(Cr.Cir.State, R.Nth.st(s2, rt1, rt2, R.Nth(k, Lg.St.cells(s2), ce1)), R.Nth.st(s2, rt1, rt2, R.Nth(k, m, ce1)), R.Nth.st(st, rt1, rt2, R.Nth(k, m, ce1)),
          Equal.cong(Cr.Cir.Cells, Cr.Cir.State, z => R.Nth.st(s2, rt1, rt2, R.Nth(k, z, ce1)), Lg.St.cells(s2), m, ecells),
          nth.st_nth_set(st, rt1, rt2, hd, ce1, U32.from_nat(k), R.Nth(k, m, ce1))),
        heq)
      +ene = nth.from_nat_ne_zero(k, Lg.St.next(st0), hb)
      +ec = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, Mc.M.ne(Mc.M.g(rt1), Mc.M.c(0)), st),
        Some{Bool.to_u32(U32.is_ne(U32.from_nat(1n+k), 0))}, Some{1},
        Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Cr.Cir.eval.op(Cr.Cir.Op.ne{}, z, Some{0}),
          Lg.Reg(st, rt1), Some{U32.from_nat(1n+k)}, ht1),
        Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_ne(U32.from_nat(1n+k), 0), True{}, ene))
      Lg.tot.while.step.go(funcs, in_func, Mc.M.ne(Mc.M.g(rt1), Mc.M.c(0)), nth.body(rt1, rt2), st, 0n,
        st2 => {st2 == R.Nth.st(st0, rt1, rt2, target) : Cr.Cir.State}, Lg.No, 1, ec, {==},
        Lg.tot.of_wp.go(funcs, in_func, nth.body(rt1, rt2), st, 0n,
          h => t => Lg.Tot.go(funcs, in_func, Mc.M.nth_in(rt1, rt2), t, 0n, st2 => {st2 == R.Nth.st(st0, rt1, rt2, target) : Cr.Cir.State}, Lg.No), Lg.No,
          nth.wp_set.go(funcs, in_func, rt2, Mc.M.f(1n, Mc.M.g(rt2)), st, 0n,
            h => t => Lg.WP.go(funcs, in_func, Cr.Cir.Stmt.seq{Mc.M.set(rt1, Mc.M.sub(Mc.M.g(rt1), Mc.M.c(1))), Cr.Cir.Stmt.nop{}}, 0n,
              k2 => x2 => Lg.Tot.go(funcs, in_func, Mc.M.nth_in(rt1, rt2), x2, 0n, st2 => {st2 == R.Nth.st(st0, rt1, rt2, target) : Cr.Cir.State}, Lg.No),
              j => y => h(j, y), t),
            j => y => Lg.No(j, y), ce1, nth.eval_field_g(in_func, 1n, rt2, st, ce, ht2, hcell), hnt2,
            nth.wp_set.go(funcs, in_func, rt1, Mc.M.sub(Mc.M.g(rt1), Mc.M.c(1)), s1, 0n,
              k2 => x2 => Lg.Tot.go(funcs, in_func, Mc.M.nth_in(rt1, rt2), x2, 0n, st2 => {st2 == R.Nth.st(st0, rt1, rt2, target) : Cr.Cir.State}, Lg.No),
              j => y => Lg.No(j, y), U32.from_nat(k), esub, hnt1_1,
              nth.go(funcs, in_func, k, x, st0, rt1, rt2, hd, target, s2, ce1, rest, hgo2, ht2_2, ht1_2, hlt, N.weaken(k, U32.to_nat(Lg.St.next(st0)), hb), heq2)))))

def R.nth.spec(funcs, in_func, x, st, rt1, rt2, ce, as, j, hd, hc, he, hj, hl):
  +m = Lg.St.cells(st)
  +hgo = K.bool.and_l(Hp.Chs.go(as, x, st, ce), True{},
    K.bool.and_l(Hp.Chs.all([Hp.Ch{ce, as}], x, st), Hp.V.nodup(Hp.Chs.nodes([Hp.Ch{ce, as}], m)), hc))
  +hnd0 = K.bool.and_r(Hp.Chs.all([Hp.Ch{ce, as}], x, st), Hp.V.nodup(Hp.Chs.nodes([Hp.Ch{ce, as}], m)), hc)
  +ns = Hp.Chs.nodes.go(as, m, ce)
  +hnd = Equal.trans(Bool, Hp.V.nodup(ns), Hp.V.nodup(List.append(&2, U32, ns, [])), True{},
    Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z), ns, List.append(&2, U32, ns, []),
      Equal.sym(List<&2, U32>, List.append(&2, U32, ns, []), ns, nth.append_nil(U32, ns))), hnd0)
  +hpg = nth.pigeon(U32.to_nat(Lg.St.next(st)), nth.to_nats(ns), nth.to_nats_nodup(ns, hnd), nth.chs_all_lt(as, x, st, ce, hgo))
  +hlen = Equal.trans(Nat, List.length(&2, Nat, nth.to_nats(ns)), List.length(&2, U32, ns), List.length(&2, A.Ag, as),
    nth.to_nats_len(ns), nth.chs_nodes_len(as, m, ce))
  +has_le = N.le_rw_l(List.length(&2, Nat, nth.to_nats(ns)), List.length(&2, A.Ag, as), U32.to_nat(Lg.St.next(st)), hlen, hpg)
  +hj_le = N.weaken(j, U32.to_nat(Lg.St.next(st)),
    N.le_trans(1n+j, List.length(&2, A.Ag, as), U32.to_nat(Lg.St.next(st)), nth.le_succ_of_lt(j, List.length(&2, A.Ag, as), hl), has_le))
  +target = R.Nth(j, m, ce)
  nth.go(funcs, in_func, j, x, st, rt1, rt2, hd, target, st, ce, as, hgo, he, hj, hl, hj_le, {==})
