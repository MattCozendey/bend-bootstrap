# compiler: semantic simulation of Codegen inline primitives (Cg.emit_prim1 / Cg.emit_prim2)
# ==========================================================================================
#
# Proves Lg.Tot.go(R.Funcs(extra), True{}, ...) inside compiled Codegen helper
# functions (in_func = True, arbitrary local register file) for ALL 36 inline
# primitives:
#   - 11 unary primitives (Cg.emit_prim1.go / Cg.emit_prim1, IDs 1..11)
#   - 25 binary primitives (Cg.emit_prim2.hi / Cg.emit_prim2.go / Cg.emit_prim2, IDs 12..36,
#     including the 5-state P.name_is_eq loop)
# plugging directly into Machine/prims/spec.bend (Pr.eval.*) and matching
# Codegen/sem_prims.bend's FHeap / DecOk / AllocPost / DecPost conventions.

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../../Wasm/i32/impl.bend as Wa
import ../need_big.bend as N
import ../Cir/impl.bend as Cr
import ../Cir/simulation_numbers.bend as Z
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ../Machine/logic/spec.bend as Lg
import ../Machine/header/spec.bend as Hs
import ../Machine/canon/spec.bend as C
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/prims/spec.bend as Pr
import ../Machine/routines/spec.bend as R
import ../Machine/logic/impl.bend as LgP
import ../Machine/header/impl.bend as HsP
import ../Machine/canon/impl.bend as CP
import ../Machine/am/impl.bend as AP
import ../Machine/heap/view.bend as HpV
import ../Machine/heap/count.bend as HpC
import ../Machine/image/impl.bend as IP
import ../Machine/prims/impl.bend as PrP
import ../Machine/routines/prims.bend as RP
import ./impl.bend as Cg

# =============================================================================
# Section 0: Core Bool, Nat, U32, and View Helpers (spec-only, zero heavy imports)
# =============================================================================


def ip.or_l(+a: Bool, -b: Bool, +ha: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: K.bool.ff({Bool.or(False{}, b) == True{} : Bool}, ha)

def ip.or_r(+a: Bool, -b: Bool, +hb: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: hb

def ip.nat_pred(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p: p

def ip.nat_succ_inj(+a: Nat, +b: Nat, +e: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, ip.nat_pred, 1n+a, 1n+b, e)

def ip.fin_tt(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(True{}, True{}, c)) == Cmp.is_eq(c) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def ip.fin_ff(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(False{}, False{}, c)) == Cmp.is_eq(c) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def ip.fin_ft(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(False{}, True{}, c)) == False{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def ip.fin_tf(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(True{}, False{}, c)) == False{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def ip.word_cmp_refl(n: Nat, a: Word(n)) -> {Word.cmp(n, a, a) == EQ{} : Cmp}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, ip.word_cmp_refl(p, t)) : {Word.cmp.fin(False{}, False{}, _) == EQ{} : Cmp}
      {==}
    case 1n+p WCon{True{}, t}:
      %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, ip.word_cmp_refl(p, t)) : {Word.cmp.fin(True{}, True{}, _) == EQ{} : Cmp}
      {==}

def ip.word_cmp_ok(+n: Nat, +a: Word(n), +b: Word(n), +e: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}: {==}
    case 1n+p:
      match a b:
        case WCon{False{}, +at} WCon{False{}, +bt}:
          +ht = Equal.trans(Bool, Cmp.is_eq(Word.cmp(p, at, bt)), Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, at, bt))), True{},
            Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, at, bt))), Cmp.is_eq(Word.cmp(p, at, bt)), ip.fin_ff(Word.cmp(p, at, bt))), e)
          Equal.cong(Word(p), Word(1n+p), t => WCon{False{}, t}, at, bt, ip.word_cmp_ok(p, at, bt, ht))
        case WCon{False{}, +at} WCon{True{}, +bt}:
          K.bool.ff({WCon{False{}, at} == WCon{True{}, bt} : Word(1n+p)},
            Equal.trans(Bool, False{}, Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp(p, at, bt))), True{},
              Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp(p, at, bt))), False{}, ip.fin_ft(Word.cmp(p, at, bt))), e))
        case WCon{True{}, +at} WCon{False{}, +bt}:
          K.bool.ff({WCon{True{}, at} == WCon{False{}, bt} : Word(1n+p)},
            Equal.trans(Bool, False{}, Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(p, at, bt))), True{},
              Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(p, at, bt))), False{}, ip.fin_tf(Word.cmp(p, at, bt))), e))
        case WCon{True{}, +at} WCon{True{}, +bt}:
          +ht = Equal.trans(Bool, Cmp.is_eq(Word.cmp(p, at, bt)), Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, at, bt))), True{},
            Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, at, bt))), Cmp.is_eq(Word.cmp(p, at, bt)), ip.fin_tt(Word.cmp(p, at, bt))), e)
          Equal.cong(Word(p), Word(1n+p), t => WCon{True{}, t}, at, bt, ip.word_cmp_ok(p, at, bt, ht))


def ip.u32_cmp_eq(a: U32, b: U32, +e: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{+wa} U32{+wb}:
      Equal.cong(Word(32n), U32, w => U32{w}, wa, wb, ip.word_cmp_ok(32n, wa, wb, e))

def ip.u32_to_nat_inj.go(c: Cmp, +a: U32, +b: U32, +ec: {U32.cmp(a, b) == c : Cmp},
  rel: N.Rel(c, U32.to_nat(a), U32.to_nat(b)), +e: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  match c:
    case LT{}:
      Empty.absurd({a == b : U32}, N.not_succ_le(U32.to_nat(a),
        (%Equal.sym(Nat, U32.to_nat(a), U32.to_nat(b), e) : N.Le(1n+U32.to_nat(a), _); rel)))
    case EQ{}:
      ip.u32_cmp_eq(a, b, Equal.cong(Cmp, Bool, Cmp.is_eq, U32.cmp(a, b), EQ{}, ec))
    case GT{}:
      Empty.absurd({a == b : U32}, N.not_succ_le(U32.to_nat(b), (%e : N.Le(1n+U32.to_nat(b), _); rel)))

def ip.u32_to_nat_inj(+a: U32, +b: U32, +e: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  ip.u32_to_nat_inj.go(U32.cmp(a, b), a, b, {==}, N.U32.rel(a, b), e)

def ip.word_ones(n: Nat) -> Word(n):
  match n:
    case 0n: WNil{}
    case 1n+p: WCon{True{}, ip.word_ones(p)}

def ip.word_and_ones_r(n: Nat, w: Word(n)) -> {Word.and(n, w, ip.word_ones(n)) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, t, ip.word_ones(p)), t, ip.word_and_ones_r(p, t))
    case 1n+p WCon{True{}, t}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.and(p, t, ip.word_ones(p)), t, ip.word_and_ones_r(p, t))

def ip.u32_and_all(a: U32) -> {U32.and(a, 4294967295) == a : U32}:
  match a:
    case U32{w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, w, ip.word_ones(32n)), w, ip.word_and_ones_r(32n, w))

# =============================================================================
# Section 1: Pure U32 / Word / Nat / View / Cir.Op Bridges
# =============================================================================

def ip.u32_word(u: U32) -> Word(32n):
  match u:
    case U32{w}:
      w


def ip.word_and_zero_r(n: Nat, w: Word(n)) -> {Word.and(n, w, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, t, Word.zero(p)), Word.zero(p), ip.word_and_zero_r(p, t))
    case 1n+p WCon{True{}, t}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, t, Word.zero(p)), Word.zero(p), ip.word_and_zero_r(p, t))

def ip.u32_and_zero(a: U32) -> {U32.and(a, 0) == 0 : U32}:
  match a:
    case U32{w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, w, Word.zero(32n)), Word.zero(32n), ip.word_and_zero_r(32n, w))

def ip.word_or_zero_l(n: Nat, w: Word(n)) -> {Word.or(n, Word.zero(n), w) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{b, t}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{b, z}, Word.or(p, Word.zero(p), t), t, ip.word_or_zero_l(p, t))

def ip.word_or_zero_r(n: Nat, w: Word(n)) -> {Word.or(n, w, Word.zero(n)) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.or(p, t, Word.zero(p)), t, ip.word_or_zero_r(p, t))
    case 1n+p WCon{True{}, t}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.or(p, t, Word.zero(p)), t, ip.word_or_zero_r(p, t))

def ip.u32_or_zero_l(a: U32) -> {U32.or(0, a) == a : U32}:
  match a:
    case U32{w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.or(32n, Word.zero(32n), w), w, ip.word_or_zero_l(32n, w))

def ip.u32_or_zero_r(a: U32) -> {U32.or(a, 0) == a : U32}:
  match a:
    case U32{w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.or(32n, w, Word.zero(32n)), w, ip.word_or_zero_r(32n, w))

# M.pick(c, a, b) evaluation for Bool.to_u32(c)
def ip.pick_eval(c: Bool, +a: U32, +b: U32) ->
  {U32.or(U32.and(a, U32.sub(0, Bool.to_u32(c))), U32.and(b, U32.sub(Bool.to_u32(c), 1))) == Bool.pick(U32, c, a, b) : U32}:
  match c:
    case True{}:
      %Equal.sym(U32, U32.and(a, 4294967295), a, ip.u32_and_all(a)) : {U32.or(_, U32.and(b, 0)) == a : U32}
      %Equal.sym(U32, U32.and(b, 0), 0, ip.u32_and_zero(b)) : {U32.or(a, _) == a : U32}
      ip.u32_or_zero_r(a)
    case False{}:
      %Equal.sym(U32, U32.and(a, 0), 0, ip.u32_and_zero(a)) : {U32.or(_, U32.and(b, 4294967295)) == b : U32}
      %Equal.sym(U32, U32.and(b, 4294967295), b, ip.u32_and_all(b)) : {U32.or(0, _) == b : U32}
      ip.u32_or_zero_l(b)

# U32.sub(4294967295, a) == U32.not(a)
def ip.word_not_sub(n: Nat, w: Word(n)) -> {Word.adc(n, ip.word_ones(n), w, True{}, True{}) == Word.not(n, w) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.adc(p, ip.word_ones(p), t, True{}, True{}), Word.not(p, t), ip.word_not_sub(p, t))
    case 1n+p WCon{True{}, t}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.adc(p, ip.word_ones(p), t, True{}, True{}), Word.not(p, t), ip.word_not_sub(p, t))

def ip.u32_not_sub(a: U32) -> {U32.sub(4294967295, a) == U32.not(a) : U32}:
  match a:
    case U32{w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.adc(32n, ip.word_ones(32n), w, True{}, True{}), Word.not(32n, w), ip.word_not_sub(32n, w))

# U32.add(a, 1) == U32.inc(a)
def ip.u32_add1_inc(+a: U32) -> {U32.add(a, 1) == U32.inc(a) : U32}:
  Equal.trans(U32, U32.add(a, 1), U32.inc(U32.add(a, 0)), U32.inc(a),
    Z.add.inc(a, 0),
    Equal.cong(U32, U32, z => U32.inc(z), U32.add(a, 0), a,
      Equal.trans(U32, U32.add(a, 0), U32.add(0, a), a, U32.add_comm(a, 0), Z.zero.add(a))))

# U32.max(a, b) == Bool.pick(U32, U32.is_gt(a, b), a, b)
def ip.u32_max_pick.go(c: Cmp, +a: U32, +b: U32, +ec: {U32.cmp(a, b) == c : Cmp}) ->
  {Bool.pick(U32, Cmp.is_gt(c), a, b) == Bool.pick(U32, Cmp.is_lt(c), b, a) : U32}:
  match c ec:
    case LT{} _:
      {==}
    case GT{} _:
      {==}
    case EQ{} ec:
      Equal.sym(U32, a, b, ip.u32_cmp_eq(a, b, Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), U32.cmp(a, b), EQ{}, ec)))

def ip.u32_max_pick(a: U32, b: U32) ->
  {Bool.pick(U32, U32.is_gt(a, b), a, b) == U32.max(a, b) : U32}:
  match a b:
    case U32{+x} U32{+y}:
      ip.u32_max_pick.go(U32.cmp(U32{x}, U32{y}), U32{x}, U32{y}, {==})

# Nat.cmp <-> U32.cmp and corollaries
def ip.nat_cmp_lt(a: Nat, b: Nat, h: N.Le(1n+a, b)) -> {Nat.cmp(a, b) == LT{} : Cmp}:
  match a b h:
    case 0n 0n h:
      Empty.absurd({EQ{} == LT{} : Cmp}, h)
    case 0n 1n+_ _:
      {==}
    case 1n+p 0n h:
      Empty.absurd({GT{} == LT{} : Cmp}, h)
    case 1n+p 1n+q h:
      ip.nat_cmp_lt(p, q, h)

def ip.nat_cmp_gt(a: Nat, b: Nat, h: N.Le(1n+b, a)) -> {Nat.cmp(a, b) == GT{} : Cmp}:
  match a b h:
    case 0n 0n h:
      Empty.absurd({EQ{} == GT{} : Cmp}, h)
    case 0n 1n+q h:
      Empty.absurd({LT{} == GT{} : Cmp}, h)
    case 1n+_ 0n _:
      {==}
    case 1n+p 1n+q h:
      ip.nat_cmp_gt(p, q, h)

def ip.nat_cmp_refl(a: Nat) -> {Nat.cmp(a, a) == EQ{} : Cmp}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      ip.nat_cmp_refl(p)

def ip.u32_cmp_nat.go(c: Cmp, +a: Nat, +b: Nat, rel: N.Rel(c, a, b)) -> {c == Nat.cmp(a, b) : Cmp}:
  match c rel:
    case LT{} rel:
      Equal.sym(Cmp, Nat.cmp(a, b), LT{}, ip.nat_cmp_lt(a, b, rel))
    case EQ{} rel:
      %rel : {EQ{} == Nat.cmp(a, _) : Cmp}
      Equal.sym(Cmp, Nat.cmp(a, a), EQ{}, ip.nat_cmp_refl(a))
    case GT{} rel:
      Equal.sym(Cmp, Nat.cmp(a, b), GT{}, ip.nat_cmp_gt(a, b, rel))

def ip.u32_cmp_nat(+a: U32, +b: U32) -> {U32.cmp(a, b) == Nat.cmp(U32.to_nat(a), U32.to_nat(b)) : Cmp}:
  ip.u32_cmp_nat.go(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b))

def ip.u32_eq_nat(+a: U32, +b: U32) -> {U32.is_eq(a, b) == Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  Equal.cong(Cmp, Bool, Cmp.is_eq, U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), ip.u32_cmp_nat(a, b))

def ip.u32_lt_nat(+a: U32, +b: U32) -> {U32.is_lt(a, b) == Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  Equal.cong(Cmp, Bool, Cmp.is_lt, U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), ip.u32_cmp_nat(a, b))

def ip.u32_le_nat(+a: U32, +b: U32) -> {U32.is_le(a, b) == Nat.is_le(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  Equal.cong(Cmp, Bool, Cmp.is_le, U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), ip.u32_cmp_nat(a, b))

def ip.u32_ge_nat(+a: U32, +b: U32) -> {U32.is_ge(a, b) == Nat.is_ge(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  Equal.cong(Cmp, Bool, Cmp.is_ge, U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), ip.u32_cmp_nat(a, b))

def ip.nat_max_eq(a: Nat, b: Nat) -> {Bool.pick(Nat, Nat.is_lt(a, b), b, a) == Nat.max(a, b) : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n++p 1n++q:
      %ip.nat_max_eq(p, q) :
        {Bool.pick(Nat, Nat.is_lt(p, q), 1n+q, 1n+p) == 1n+_ : Nat}
      K.bool.case(Nat.is_lt(p, q), {Bool.pick(Nat, Nat.is_lt(p, q), 1n+q, 1n+p) == 1n+Bool.pick(Nat, Nat.is_lt(p, q), q, p) : Nat},
        +ht => (%Equal.sym(Bool, Nat.is_lt(p, q), True{}, ht) : {Bool.pick(Nat, _, 1n+q, 1n+p) == 1n+Bool.pick(Nat, _, q, p) : Nat}; {==}),
        +hf => (%Equal.sym(Bool, Nat.is_lt(p, q), False{}, hf) : {Bool.pick(Nat, _, 1n+q, 1n+p) == 1n+Bool.pick(Nat, _, q, p) : Nat}; {==}))

def ip.u32_max_nat(a: U32, b: U32) -> {U32.to_nat(U32.max(a, b)) == Nat.max(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  match a b:
    case U32{+wa} U32{+wb}:
      +ua : U32 = U32{wa}
      +ub : U32 = U32{wb}
      K.bool.case(U32.is_lt(ua, ub), {U32.to_nat(Bool.pick(U32, U32.is_lt(ua, ub), ub, ua)) == Nat.max(U32.to_nat(ua), U32.to_nat(ub)) : Nat},
        +ht =>
          +hnt : {Nat.is_lt(U32.to_nat(ua), U32.to_nat(ub)) == True{} : Bool} =
            Equal.trans(Bool, Nat.is_lt(U32.to_nat(ua), U32.to_nat(ub)), U32.is_lt(ua, ub), True{},
              Equal.sym(Bool, U32.is_lt(ua, ub), Nat.is_lt(U32.to_nat(ua), U32.to_nat(ub)), ip.u32_lt_nat(ua, ub)), ht)
          %Equal.sym(Bool, U32.is_lt(ua, ub), True{}, ht) : {U32.to_nat(Bool.pick(U32, _, ub, ua)) == Nat.max(U32.to_nat(ua), U32.to_nat(ub)) : Nat}
          Equal.trans(Nat, U32.to_nat(ub), Bool.pick(Nat, Nat.is_lt(U32.to_nat(ua), U32.to_nat(ub)), U32.to_nat(ub), U32.to_nat(ua)),
            Nat.max(U32.to_nat(ua), U32.to_nat(ub)),
            (%Equal.sym(Bool, Nat.is_lt(U32.to_nat(ua), U32.to_nat(ub)), True{}, hnt) : {U32.to_nat(ub) == Bool.pick(Nat, _, U32.to_nat(ub), U32.to_nat(ua)) : Nat}; {==}),
            ip.nat_max_eq(U32.to_nat(ua), U32.to_nat(ub))),
        +hf =>
          +hnf : {Nat.is_lt(U32.to_nat(ua), U32.to_nat(ub)) == False{} : Bool} =
            Equal.trans(Bool, Nat.is_lt(U32.to_nat(ua), U32.to_nat(ub)), U32.is_lt(ua, ub), False{},
              Equal.sym(Bool, U32.is_lt(ua, ub), Nat.is_lt(U32.to_nat(ua), U32.to_nat(ub)), ip.u32_lt_nat(ua, ub)), hf)
          %Equal.sym(Bool, U32.is_lt(ua, ub), False{}, hf) : {U32.to_nat(Bool.pick(U32, _, ub, ua)) == Nat.max(U32.to_nat(ua), U32.to_nat(ub)) : Nat}
          Equal.trans(Nat, U32.to_nat(ua), Bool.pick(Nat, Nat.is_lt(U32.to_nat(ua), U32.to_nat(ub)), U32.to_nat(ub), U32.to_nat(ua)),
            Nat.max(U32.to_nat(ua), U32.to_nat(ub)),
            (%Equal.sym(Bool, Nat.is_lt(U32.to_nat(ua), U32.to_nat(ub)), False{}, hnf) : {U32.to_nat(ua) == Bool.pick(Nat, _, U32.to_nat(ub), U32.to_nat(ua)) : Nat}; {==}),
            ip.nat_max_eq(U32.to_nat(ua), U32.to_nat(ub))))

# Word extraction & Hp.V.word <-> Pr.T.word / Pr.T.u32 / Pr.T.byte bridges
def ip.word_take(n: Nat, +u: U32) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{U32.is_ne(U32.and(u, 1), 0), ip.word_take(p, U32.shrn(u, 1n))}

def ip.v_word_is_take(n: Nat, +u: U32) -> {Hp.V.word(n, u) == Pr.T.word(n, ip.word_take(n, u)) : Bk.Term}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Bk.Term, Bk.Term,
        z => Pg.Program.ctor(Pg.Program.name.wcon(), [Pg.Program.bit(U32.is_ne(U32.and(u, 1), 0)), z]),
        Hp.V.word(p, U32.shrn(u, 1n)), Pr.T.word(p, ip.word_take(p, U32.shrn(u, 1n))),
        ip.v_word_is_take(p, U32.shrn(u, 1n)))

def ip.w_take(n: Nat, m: Nat, w: Word(m)) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      match m w:
        case 0n WNil{}:
          WCon{False{}, ip.w_take(p, 0n, WNil{})}
        case 1n+q WCon{b, t}:
          WCon{b, ip.w_take(p, q, t)}

def ip.w_take_pad(n: Nat, m: Nat, w: Word(m)) -> {ip.w_take(n, 1n+m, Word.shr.pad(m, w)) == ip.w_take(n, m, w) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      match m w:
        case 0n WNil{}:
          {==}
        case 1n++q WCon{+b, +t}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{b, z},
            ip.w_take(p, 1n+q, Word.shr.pad(q, t)), ip.w_take(p, q, t), ip.w_take_pad(p, q, t))

def ip.w_take_self(n: Nat, w: Word(n)) -> {ip.w_take(n, n, w) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{b, z}, ip.w_take(p, p, t), t, ip.w_take_self(p, t))

def ip.word_and1_bit(b: Bool, +t: Word(31n)) ->
  {U32.is_ne(U32.and(U32{WCon{b, t}}, 1), 0) == b : Bool}:
  match b:
    case False{}:
      %Equal.sym(Word(31n), Word.and(31n, t, Word.zero(31n)), Word.zero(31n), ip.word_and_zero_r(31n, t)) :
        {Bool.not(Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(31n, _, Word.zero(31n))))) == False{} : Bool}
      {==}
    case True{}:
      %Equal.sym(Word(31n), Word.and(31n, t, Word.zero(31n)), Word.zero(31n), ip.word_and_zero_r(31n, t)) :
        {Bool.not(Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(31n, _, Word.zero(31n))))) == True{} : Bool}
      {==}

def ip.word_take_eq_w(n: Nat, u: U32) -> {ip.word_take(n, u) == ip.w_take(n, 32n, ip.u32_word(u)) : Word(n)}:
  match n u:
    case 0n _:
      {==}
    case 1n++p U32{WCon{+b, +t}}:
      +eb = ip.word_and1_bit(b, t)
      %Equal.sym(Bool, U32.is_ne(U32.and(U32{WCon{b, t}}, 1), 0), b, eb) :
        {WCon{_, ip.word_take(p, U32{Word.shr.pad(31n, t)})} == WCon{b, ip.w_take(p, 31n, t)} : Word(1n+p)}
      Equal.cong(Word(p), Word(1n+p), z => WCon{b, z},
        ip.word_take(p, U32{Word.shr.pad(31n, t)}), ip.w_take(p, 31n, t),
        Equal.trans(Word(p), ip.word_take(p, U32{Word.shr.pad(31n, t)}), ip.w_take(p, 32n, Word.shr.pad(31n, t)), ip.w_take(p, 31n, t),
          ip.word_take_eq_w(p, U32{Word.shr.pad(31n, t)}), ip.w_take_pad(p, 31n, t)))

def ip.v_u32_eq(u: U32) -> {Hp.V.u32(u) == Pr.T.u32(u) : Bk.Term}:
  match u:
    case U32{+w}:
      +ew = Equal.trans(Word(32n), ip.word_take(32n, U32{w}), ip.w_take(32n, 32n, w), w,
        ip.word_take_eq_w(32n, U32{w}), ip.w_take_self(32n, w))
      Equal.cong(Bk.Term, Bk.Term, z => Pg.Program.ctor(Mc.Img.name.u32(), [z]),
        Hp.V.word(32n, U32{w}), Pg.Program.word(32n, w),
        Equal.trans(Bk.Term, Hp.V.word(32n, U32{w}), Pg.Program.word(32n, ip.word_take(32n, U32{w})), Pg.Program.word(32n, w),
          ip.v_word_is_take(32n, U32{w}), Equal.cong(Word(32n), Bk.Term, z => Pg.Program.word(32n, z), ip.word_take(32n, U32{w}), w, ew)))

def ip.v_nat_eq(n: Nat) -> {Hp.V.nat(n) == Pr.T.nat(n) : Bk.Term}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Bk.Term, Bk.Term, z => Pg.Program.ctor(Mc.Img.name.succ(), [z]),
        Hp.V.nat(p), Pr.T.nat(p), ip.v_nat_eq(p))

# Word.to_nat(n, ip.word_take(n, u)) == U32.to_nat(u) when U32.shrn(u, n) == 0
def ip.word_take_to_nat.step(+p: Nat, u: U32,
  +ih: {Word.to_nat(p, ip.word_take(p, U32.shr(u))) == U32.to_nat(U32.shr(u)) : Nat}) ->
  {Word.to_nat(1n+p, ip.word_take(1n+p, u)) == U32.to_nat(u) : Nat}:
  match u ih:
    case U32{WCon{False{}, +t}} ih:
      +eb = ip.word_and1_bit(False{}, t)
      %Equal.sym(Bool, U32.is_ne(U32.and(U32{WCon{False{}, t}}, 1), 0), False{}, eb) :
        {Word.to_nat(1n+p, WCon{_, ip.word_take(p, U32{Word.shr.pad(31n, t)})}) == Nat.double(Word.to_nat(31n, t)) : Nat}
      Equal.cong(Nat, Nat, Nat.double,
        Word.to_nat(p, ip.word_take(p, U32{Word.shr.pad(31n, t)})), Word.to_nat(31n, t),
        Equal.trans(Nat, Word.to_nat(p, ip.word_take(p, U32{Word.shr.pad(31n, t)})), Word.to_nat(32n, Word.shr.pad(31n, t)), Word.to_nat(31n, t),
          ih, Z.pad.val(31n, t)))
    case U32{WCon{True{}, +t}} ih:
      +eb = ip.word_and1_bit(True{}, t)
      %Equal.sym(Bool, U32.is_ne(U32.and(U32{WCon{True{}, t}}, 1), 0), True{}, eb) :
        {Word.to_nat(1n+p, WCon{_, ip.word_take(p, U32{Word.shr.pad(31n, t)})}) == 1n+Nat.double(Word.to_nat(31n, t)) : Nat}
      Equal.cong(Nat, Nat, z => 1n+Nat.double(z),
        Word.to_nat(p, ip.word_take(p, U32{Word.shr.pad(31n, t)})), Word.to_nat(31n, t),
        Equal.trans(Nat, Word.to_nat(p, ip.word_take(p, U32{Word.shr.pad(31n, t)})), Word.to_nat(32n, Word.shr.pad(31n, t)), Word.to_nat(31n, t),
          ih, Z.pad.val(31n, t)))

def ip.word_take_to_nat(n: Nat, +u: U32, +hz: {U32.is_zero(U32.shrn(u, n)) == True{} : Bool}) ->
  {Word.to_nat(n, ip.word_take(n, u)) == U32.to_nat(u) : Nat}:
  match n hz:
    case 0n hz:
      %Equal.sym(U32, u, 0, ip.u32_cmp_eq(u, 0, hz)) : {0n == U32.to_nat(_) : Nat}
      {==}
    case 1n++p hz:
      +hz2 : {U32.is_zero(U32.shrn(U32.shr(u), p)) == True{} : Bool} =
        (%Z.shrn.succ(u, p) : {U32.is_zero(_) == True{} : Bool}; hz)
      ip.word_take_to_nat.step(p, u, ip.word_take_to_nat(p, U32.shr(u), hz2))

# Word.pad / Word.low / Byte conversions
def ip.word_zero_to_nat(n: Nat) -> {Word.to_nat(n, Word.zero(n)) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, Nat.double, Word.to_nat(p, Word.zero(p)), 0n, ip.word_zero_to_nat(p))

def ip.word_pad_to_nat(n: Nat, +m: Nat, w: Word(n)) -> {Word.to_nat(Nat.add(n, m), Sd.Word.pad(n, m, w)) == Word.to_nat(n, w) : Nat}:
  match n w:
    case 0n WNil{}:
      ip.word_zero_to_nat(m)
    case 1n++p WCon{False{}, +t}:
      Equal.cong(Nat, Nat, Nat.double, Word.to_nat(Nat.add(p, m), Sd.Word.pad(p, m, t)), Word.to_nat(p, t), ip.word_pad_to_nat(p, m, t))
    case 1n++p WCon{True{}, +t}:
      Equal.cong(Nat, Nat, z => 1n+Nat.double(z), Word.to_nat(Nat.add(p, m), Sd.Word.pad(p, m, t)), Word.to_nat(p, t), ip.word_pad_to_nat(p, m, t))

def ip.byte_to_u32_nat(+b: Word(8n)) -> {U32.to_nat(Sd.Byte.to_u32(b)) == Word.to_nat(8n, b) : Nat}:
  ip.word_pad_to_nat(8n, 24n, b)

def ip.byte_to_u32_take(+u: U32, +hz: {U32.is_zero(U32.shrn(u, 8n)) == True{} : Bool}) ->
  {Sd.Byte.to_u32(ip.word_take(8n, u)) == u : U32}:
  ip.u32_to_nat_inj(Sd.Byte.to_u32(ip.word_take(8n, u)), u,
    Equal.trans(Nat, U32.to_nat(Sd.Byte.to_u32(ip.word_take(8n, u))), Word.to_nat(8n, ip.word_take(8n, u)), U32.to_nat(u),
      ip.byte_to_u32_nat(ip.word_take(8n, u)), ip.word_take_to_nat(8n, u, hz)))

def ip.word_and_low(n: Nat, +m: Nat, w: Word(Nat.add(n, m))) ->
  {Word.and(Nat.add(n, m), w, Sd.Word.pad(n, m, ip.word_ones(n))) == Sd.Word.pad(n, m, Sd.Word.low(n, m, w)) : Word(Nat.add(n, m))}:
  match n w:
    case 0n w:
      ip.word_and_zero_r(m, w)
    case 1n++p WCon{False{}, +t}:
      Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), z => WCon{False{}, z},
        Word.and(Nat.add(p, m), t, Sd.Word.pad(p, m, ip.word_ones(p))), Sd.Word.pad(p, m, Sd.Word.low(p, m, t)),
        ip.word_and_low(p, m, t))
    case 1n++p WCon{True{}, +t}:
      Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), z => WCon{True{}, z},
        Word.and(Nat.add(p, m), t, Sd.Word.pad(p, m, ip.word_ones(p))), Sd.Word.pad(p, m, Sd.Word.low(p, m, t)),
        ip.word_and_low(p, m, t))

def ip.u32_and_255(a: U32) -> {U32.and(a, 255) == Sd.Byte.to_u32(Sd.Byte.from_u32(a)) : U32}:
  match a:
    case U32{+w}:
      Equal.cong(Word(32n), U32, z => U32{z},
        Word.and(32n, w, Sd.Word.pad(8n, 24n, ip.word_ones(8n))), Sd.Word.pad(8n, 24n, Sd.Word.low(8n, 24n, w)),
        ip.word_and_low(8n, 24n, w))

def ip.u32_and_31(a: U32) -> {U32.and(a, 31) == U32{Sd.Word.pad(5n, 27n, Sd.Word.low(5n, 27n, ip.u32_word(a)))} : U32}:
  match a:
    case U32{+w}:
      Equal.cong(Word(32n), U32, z => U32{z},
        Word.and(32n, w, Sd.Word.pad(5n, 27n, ip.word_ones(5n))), Sd.Word.pad(5n, 27n, Sd.Word.low(5n, 27n, w)),
        ip.word_and_low(5n, 27n, w))

# Byte equality <-> U32 equality for 8-bit values
def ip.word_cmp_pad(n: Nat, +m: Nat, a: Word(n), b: Word(n)) ->
  {Word.cmp(Nat.add(n, m), Sd.Word.pad(n, m, a), Sd.Word.pad(n, m, b)) == Word.cmp(n, a, b) : Cmp}:
  match n a b:
    case 0n WNil{} WNil{}:
      ip.word_cmp_refl(m, Word.zero(m))
    case 1n++p WCon{+ab, +at} WCon{+bb, +bt}:
      Equal.cong(Cmp, Cmp, z => Word.cmp.fin(ab, bb, z),
        Word.cmp(Nat.add(p, m), Sd.Word.pad(p, m, at), Sd.Word.pad(p, m, bt)), Word.cmp(p, at, bt),
        ip.word_cmp_pad(p, m, at, bt))

def ip.byte_eq_u32(+a: Word(8n), +b: Word(8n)) ->
  {U32.is_eq(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)) == Sd.Byte.is_eq(a, b) : Bool}:
  Equal.cong(Cmp, Bool, Cmp.is_eq,
    Word.cmp(32n, Sd.Word.pad(8n, 24n, a), Sd.Word.pad(8n, 24n, b)), Word.cmp(8n, a, b),
    ip.word_cmp_pad(8n, 24n, a, b))

def ip.u32_eq_byte(+ua: U32, +ub: U32,
  +ha: {U32.is_zero(U32.shrn(ua, 8n)) == True{} : Bool},
  +hb: {U32.is_zero(U32.shrn(ub, 8n)) == True{} : Bool}) ->
  {U32.is_eq(ua, ub) == Sd.Byte.is_eq(ip.word_take(8n, ua), ip.word_take(8n, ub)) : Bool}:
  %ip.byte_to_u32_take(ua, ha) : {U32.is_eq(_, ub) == Sd.Byte.is_eq(ip.word_take(8n, ua), ip.word_take(8n, ub)) : Bool}
  %ip.byte_to_u32_take(ub, hb) : {U32.is_eq(Sd.Byte.to_u32(ip.word_take(8n, ua)), _) == Sd.Byte.is_eq(ip.word_take(8n, ua), ip.word_take(8n, ub)) : Bool}
  ip.byte_eq_u32(ip.word_take(8n, ua), ip.word_take(8n, ub))

# Nat.double bridge for nat_double (u < 2147483648)
def ip.word_msb(n: Nat, w: Word(1n+n)) -> Bool:
  match n w:
    case 0n WCon{b, WNil{}}:
      b
    case 1n+p WCon{_, t}:
      ip.word_msb(p, t)

def ip.topbit(n: Nat) -> Word(1n+n):
  match n:
    case 0n:
      WCon{True{}, WNil{}}
    case 1n+p:
      WCon{False{}, ip.topbit(p)}

def ip.cmp_fin_lt_f(b: Bool, c: Cmp, +h: {Cmp.is_lt(Word.cmp.fin(b, False{}, c)) == True{} : Bool}) ->
  {Cmp.is_lt(c) == True{} : Bool}:
  match b c h:
    case _ LT{} _:
      {==}
    case _ GT{} h:
      h
    case False{} EQ{} h:
      h
    case True{} EQ{} h:
      h

def ip.lt_topbit_msb(n: Nat, w: Word(1n+n), +h: {Cmp.is_lt(Word.cmp(1n+n, w, ip.topbit(n))) == True{} : Bool}) ->
  {ip.word_msb(n, w) == False{} : Bool}:
  match n w h:
    case 0n WCon{False{}, WNil{}} _:
      {==}
    case 0n WCon{True{}, WNil{}} h:
      K.bool.ff({True{} == False{} : Bool}, h)
    case 1n++p WCon{b, +t} h:
      ip.lt_topbit_msb(p, t, ip.cmp_fin_lt_f(b, Word.cmp(1n+p, t, ip.topbit(p)), h))

def ip.word_shl_put_nat(n: Nat, c: Bool, w: Word(1n+n), +hm: {ip.word_msb(n, w) == False{} : Bool}) ->
  {Word.to_nat(1n+n, Word.shl.put(1n+n, c, w)) == Nat.add(Z.H.bn(c), Nat.double(Word.to_nat(1n+n, w))) : Nat}:
  match n c w hm:
    case 0n False{} WCon{False{}, WNil{}} _:
      {==}
    case 0n True{} WCon{False{}, WNil{}} _:
      {==}
    case 0n False{} WCon{True{}, WNil{}} hm:
      K.bool.tf({0n == 2n : Nat}, hm)
    case 0n True{} WCon{True{}, WNil{}} hm:
      K.bool.tf({1n == 3n : Nat}, hm)
    case 1n++p False{} WCon{False{}, +t} hm:
      Equal.cong(Nat, Nat, Nat.double,
        Word.to_nat(1n+p, Word.shl.put(1n+p, False{}, t)), Nat.double(Word.to_nat(1n+p, t)),
        ip.word_shl_put_nat(p, False{}, t, hm))
    case 1n++p False{} WCon{True{}, +t} hm:
      Equal.cong(Nat, Nat, Nat.double,
        Word.to_nat(1n+p, Word.shl.put(1n+p, True{}, t)), 1n+Nat.double(Word.to_nat(1n+p, t)),
        ip.word_shl_put_nat(p, True{}, t, hm))
    case 1n++p True{} WCon{False{}, +t} hm:
      Equal.cong(Nat, Nat, z => 1n+Nat.double(z),
        Word.to_nat(1n+p, Word.shl.put(1n+p, False{}, t)), Nat.double(Word.to_nat(1n+p, t)),
        ip.word_shl_put_nat(p, False{}, t, hm))
    case 1n++p True{} WCon{True{}, +t} hm:
      Equal.cong(Nat, Nat, z => 1n+Nat.double(z),
        Word.to_nat(1n+p, Word.shl.put(1n+p, True{}, t)), 1n+Nat.double(Word.to_nat(1n+p, t)),
        ip.word_shl_put_nat(p, True{}, t, hm))

def ip.word_shl_is_put(n: Nat, w: Word(n)) -> {Word.shl(n, w) == Word.shl.put(n, False{}, w) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+_ WCon{_, _}:
      {==}

def ip.u32_shl_double(a: U32, +hlt: {U32.is_lt(a, 2147483648) == True{} : Bool}) ->
  {U32.to_nat(U32.shl(a)) == Nat.double(U32.to_nat(a)) : Nat}:
  match a hlt:
    case U32{+w} hlt:
      %Equal.sym(Word(32n), Word.shl(32n, w), Word.shl.put(32n, False{}, w), ip.word_shl_is_put(32n, w)) :
        {Word.to_nat(32n, _) == Nat.double(Word.to_nat(32n, w)) : Nat}
      ip.word_shl_put_nat(31n, False{}, w, ip.lt_topbit_msb(31n, w, hlt))

# U32.add no-overflow bridge for nat_add
def ip.nat_le_add_l(a: Nat, b: Nat, c: Nat, h: N.Le(a, b)) -> N.Le(Nat.add(a, c), Nat.add(b, c)):
  Z.le.add_r(a, b, c, h)

def ip.nat_le_add_r(a: Nat, b: Nat, c: Nat, h: N.Le(b, c)) -> N.Le(Nat.add(a, b), Nat.add(a, c)):
  match a:
    case 0n:
      h
    case 1n+p:
      ip.nat_le_add_r(p, b, c, h)

def ip.word_add_no_ovf.go(o: Bool, +n: Nat, +a: Word(n), +b: Word(n),
  +e: {Nat.add(Word.to_nat(n, Word.add(n, a, b)), N.D(n, Z.H.bn(o))) == Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)) : Nat},
  +hge: N.Le(Word.to_nat(n, a), Word.to_nat(n, Word.add(n, a, b)))) ->
  {Word.to_nat(n, Word.add(n, a, b)) == Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)) : Nat}:
  match o e:
    case False{} e:
      Equal.trans(Nat, Word.to_nat(n, Word.add(n, a, b)), Nat.add(Word.to_nat(n, Word.add(n, a, b)), N.D(n, 0n)), Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)),
        Z.H.noc.z(n, Word.to_nat(n, Word.add(n, a, b))), e)
    case True{} e:
      +h1 : N.Le(1n+Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)), Nat.add(Word.to_nat(n, a), N.D(n, 1n))) =
        N.le_rw_l(Nat.add(Word.to_nat(n, a), 1n+Word.to_nat(n, b)), 1n+Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)), Nat.add(Word.to_nat(n, a), N.D(n, 1n)),
          N.add_succ_r(Word.to_nat(n, a), Word.to_nat(n, b)),
          ip.nat_le_add_r(Word.to_nat(n, a), 1n+Word.to_nat(n, b), N.D(n, 1n), Z.word.lt(n, b)))
      +h2 : N.Le(Nat.add(Word.to_nat(n, a), N.D(n, 1n)), Nat.add(Word.to_nat(n, Word.add(n, a, b)), N.D(n, 1n))) =
        ip.nat_le_add_l(Word.to_nat(n, a), Word.to_nat(n, Word.add(n, a, b)), N.D(n, 1n), hge)
      +h3 : N.Le(1n+Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)), Nat.add(Word.to_nat(n, a), Word.to_nat(n, b))) =
        N.le_rw_r(1n+Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)), Nat.add(Word.to_nat(n, Word.add(n, a, b)), N.D(n, 1n)), Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)),
          e, N.le_trans(1n+Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)), Nat.add(Word.to_nat(n, a), N.D(n, 1n)), Nat.add(Word.to_nat(n, Word.add(n, a, b)), N.D(n, 1n)), h1, h2))
      Empty.absurd({Word.to_nat(n, Word.add(n, a, b)) == Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)) : Nat},
        N.not_succ_le(Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)), h3))

def ip.word_add_no_ovf(+n: Nat, +wa: Word(n), +wb: Word(n),
  +hge: N.Le(Word.to_nat(n, wa), Word.to_nat(n, Word.add(n, wa, wb)))) ->
  {Word.to_nat(n, Word.add(n, wa, wb)) == Nat.add(Word.to_nat(n, wa), Word.to_nat(n, wb)) : Nat}:
  ip.word_add_no_ovf.go(Z.H.cout(n, wa, wb, False{}), n, wa, wb, Z.H.adc(n, wa, wb, False{}), hge)

def ip.u32_ge_le.go(c: Cmp, +a: Nat, +b: Nat, rel: N.Rel(c, a, b), +h: {Cmp.is_ge(c) == True{} : Bool}) -> N.Le(b, a):
  match c rel h:
    case LT{} _ h:
      K.bool.ff(N.Le(b, a), h)
    case EQ{} rel _:
      %rel : N.Le(_, a)
      N.le_refl(a)
    case GT{} rel _:
      N.le_trans(b, 1n+b, a, N.le_succ(b, b, N.le_refl(b)), rel)

def ip.u32_ge_le(+a: U32, +b: U32, +h: {U32.is_ge(a, b) == True{} : Bool}) -> N.Le(U32.to_nat(b), U32.to_nat(a)):
  ip.u32_ge_le.go(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def ip.u32_not_le_gt.go(c: Cmp, +a: Nat, +b: Nat, rel: N.Rel(c, a, b), +h: {Cmp.is_le(c) == False{} : Bool}) -> N.Le(1n+b, a):
  match c rel h:
    case LT{} _ h:
      K.bool.tf(N.Le(1n+b, a), h)
    case EQ{} _ h:
      K.bool.tf(N.Le(1n+b, a), h)
    case GT{} rel _:
      rel

def ip.u32_not_le_gt(+a: U32, +b: U32, +h: {U32.is_le(a, b) == False{} : Bool}) -> N.Le(1n+U32.to_nat(b), U32.to_nat(a)):
  ip.u32_not_le_gt.go(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def ip.u32_not_ge_lt.go(c: Cmp, +h: {Cmp.is_ge(c) == False{} : Bool}) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c h:
    case LT{} _:
      {==}
    case EQ{} h:
      K.bool.tf({False{} == True{} : Bool}, h)
    case GT{} h:
      K.bool.tf({False{} == True{} : Bool}, h)

def ip.u32_not_ge_lt(+a: U32, +b: U32, +h: {U32.is_ge(a, b) == False{} : Bool}) -> {U32.is_lt(a, b) == True{} : Bool}:
  ip.u32_not_ge_lt.go(U32.cmp(a, b), h)

def ip.u32_add_no_ovf(a: U32, b: U32, +hge: {U32.is_ge(U32.add(a, b), a) == True{} : Bool}) ->
  {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  match a b hge:
    case U32{+wa} U32{+wb} hge:
      ip.word_add_no_ovf(32n, wa, wb, ip.u32_ge_le(U32.add(U32{wa}, U32{wb}), U32{wa}, hge))

# U32.sub bridge for nat_sub (a > b)
def ip.word_adc_sub_eq.con(+p: Nat, +at: Word(p), +bt: Word(p), sk: Bool & Bool,
  ih: @k:Bool -> {Word.adc(p, at, bt, True{}, k) == Word.adc(p, at, Word.not(p, bt), False{}, k) : Word(p)}) ->
  {Word.adc.con(p, at, bt, True{}, sk) == Word.adc.con(p, at, Word.not(p, bt), False{}, sk) : Word(1n+p)}:
  match sk:
    case (s, +k):
      Equal.cong(Word(p), Word(1n+p), z => WCon{s, z},
        Word.adc(p, at, bt, True{}, k), Word.adc(p, at, Word.not(p, bt), False{}, k), ih(k))

def ip.word_adc_sub_eq(n: Nat, a: Word(n), b: Word(n), +c: Bool) ->
  {Word.adc(n, a, b, True{}, c) == Word.adc(n, a, Word.not(n, b), False{}, c) : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{ab, +at} WCon{bb, +bt}:
      ip.word_adc_sub_eq.con(p, at, bt, Bool.full_add(ab, Bool.not(bb), c), k => ip.word_adc_sub_eq(p, at, bt, k))

def ip.word_not_nat(n: Nat, w: Word(n)) ->
  {1n+Nat.add(Word.to_nat(n, Word.not(n, w)), Word.to_nat(n, w)) == N.D(n, 1n) : Nat}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      +ih = ip.word_not_nat(p, t)
      %Equal.sym(Nat, Nat.add(Nat.double(Word.to_nat(p, Word.not(p, t))), Nat.double(Word.to_nat(p, t))),
        Nat.double(Nat.add(Word.to_nat(p, Word.not(p, t)), Word.to_nat(p, t))),
        Z.H.dd(Word.to_nat(p, Word.not(p, t)), Word.to_nat(p, t))) :
        {2n+_ == Nat.double(N.D(p, 1n)) : Nat}
      Equal.cong(Nat, Nat, Nat.double, 1n+Nat.add(Word.to_nat(p, Word.not(p, t)), Word.to_nat(p, t)), N.D(p, 1n), ih)
    case 1n++p WCon{True{}, +t}:
      +ih = ip.word_not_nat(p, t)
      +e1 : {Nat.add(Nat.double(Word.to_nat(p, Word.not(p, t))), 1n+Nat.double(Word.to_nat(p, t))) ==
        1n+Nat.double(Nat.add(Word.to_nat(p, Word.not(p, t)), Word.to_nat(p, t))) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.double(Word.to_nat(p, Word.not(p, t))), 1n+Nat.double(Word.to_nat(p, t))),
          1n+Nat.add(Nat.double(Word.to_nat(p, Word.not(p, t))), Nat.double(Word.to_nat(p, t))),
          1n+Nat.double(Nat.add(Word.to_nat(p, Word.not(p, t)), Word.to_nat(p, t))),
          N.add_succ_r(Nat.double(Word.to_nat(p, Word.not(p, t))), Nat.double(Word.to_nat(p, t))),
          Equal.cong(Nat, Nat, z => 1n+z,
            Nat.add(Nat.double(Word.to_nat(p, Word.not(p, t))), Nat.double(Word.to_nat(p, t))),
            Nat.double(Nat.add(Word.to_nat(p, Word.not(p, t)), Word.to_nat(p, t))),
            Z.H.dd(Word.to_nat(p, Word.not(p, t)), Word.to_nat(p, t))))
      %Equal.sym(Nat, Nat.add(Nat.double(Word.to_nat(p, Word.not(p, t))), 1n+Nat.double(Word.to_nat(p, t))),
        1n+Nat.double(Nat.add(Word.to_nat(p, Word.not(p, t)), Word.to_nat(p, t))), e1) :
        {1n+_ == Nat.double(N.D(p, 1n)) : Nat}
      Equal.cong(Nat, Nat, Nat.double, 1n+Nat.add(Word.to_nat(p, Word.not(p, t)), Word.to_nat(p, t)), N.D(p, 1n), ih)

def ip.nat_add_cancel_r(+a: Nat, +b: Nat, c: Nat, +e: {Nat.add(a, c) == Nat.add(b, c) : Nat}) -> {a == b : Nat}:
  match c e:
    case 0n e:
      Equal.trans(Nat, a, Nat.add(a, 0n), b, Equal.sym(Nat, Nat.add(a, 0n), a, N.add_zero(a)),
        Equal.trans(Nat, Nat.add(a, 0n), Nat.add(b, 0n), b, e, N.add_zero(b)))
    case 1n++p e:
      +e1 : {1n+Nat.add(a, p) == 1n+Nat.add(b, p) : Nat} =
        Equal.trans(Nat, 1n+Nat.add(a, p), Nat.add(a, 1n+p), 1n+Nat.add(b, p),
          Equal.sym(Nat, Nat.add(a, 1n+p), 1n+Nat.add(a, p), N.add_succ_r(a, p)),
          Equal.trans(Nat, Nat.add(a, 1n+p), Nat.add(b, 1n+p), 1n+Nat.add(b, p), e, N.add_succ_r(b, p)))
      ip.nat_add_cancel_r(a, b, p, ip.nat_succ_inj(Nat.add(a, p), Nat.add(b, p), e1))

def ip.nat_sub_zero(a: Nat) -> {a == Nat.sub(a, 0n) : Nat}:
  match a:
    case 0n: {==}
    case 1n+_: {==}

def ip.nat_sub_of_add(+d: Nat, b: Nat, a: Nat, +e: {Nat.add(d, b) == a : Nat}) -> {d == Nat.sub(a, b) : Nat}:
  match b a e:
    case 0n +a e:
      Equal.trans(Nat, d, Nat.add(d, 0n), Nat.sub(a, 0n),
        Equal.sym(Nat, Nat.add(d, 0n), d, N.add_zero(d)),
        Equal.trans(Nat, Nat.add(d, 0n), a, Nat.sub(a, 0n), e, ip.nat_sub_zero(a)))
    case 1n++bp 0n e:
      +e1 = Equal.trans(Nat, 1n+Nat.add(d, bp), Nat.add(d, 1n+bp), 0n,
        Equal.sym(Nat, Nat.add(d, 1n+bp), 1n+Nat.add(d, bp), N.add_succ_r(d, bp)), e)
      Empty.absurd({d == 0n : Nat}, N.le_rw_r(1n, 1n+Nat.add(d, bp), 0n, e1, N.le_zero(Nat.add(d, bp))))
    case 1n++bp 1n++ap e:
      +e1 = ip.nat_succ_inj(Nat.add(d, bp), ap,
        Equal.trans(Nat, 1n+Nat.add(d, bp), Nat.add(d, 1n+bp), 1n+ap,
          Equal.sym(Nat, Nat.add(d, 1n+bp), 1n+Nat.add(d, bp), N.add_succ_r(d, bp)), e))
      ip.nat_sub_of_add(d, bp, ap, e1)

def ip.word_sub_nat.go(o: Bool, +n: Nat, +d: Word(n), +a: Word(n), +b: Word(n),
  +e: {Nat.add(Nat.add(Word.to_nat(n, d), Word.to_nat(n, b)), N.D(n, Z.H.bn(o))) == Nat.add(Word.to_nat(n, a), N.D(n, 1n)) : Nat},
  +hlt: N.Le(1n+Word.to_nat(n, b), Word.to_nat(n, a))) ->
  {Word.to_nat(n, d) == Nat.sub(Word.to_nat(n, a), Word.to_nat(n, b)) : Nat}:
  match o e:
    case True{} e:
      ip.nat_sub_of_add(Word.to_nat(n, d), Word.to_nat(n, b), Word.to_nat(n, a),
        ip.nat_add_cancel_r(Nat.add(Word.to_nat(n, d), Word.to_nat(n, b)), Word.to_nat(n, a), N.D(n, 1n), e))
    case False{} e:
      +e0 = Equal.trans(Nat, Nat.add(Word.to_nat(n, d), Word.to_nat(n, b)), Nat.add(Nat.add(Word.to_nat(n, d), Word.to_nat(n, b)), N.D(n, 0n)),
        Nat.add(Word.to_nat(n, a), N.D(n, 1n)), Z.H.noc.z(n, Nat.add(Word.to_nat(n, d), Word.to_nat(n, b))), e)
      +h1 : N.Le(1n+Nat.add(Word.to_nat(n, d), Word.to_nat(n, b)), Nat.add(N.D(n, 1n), Word.to_nat(n, b))) =
        ip.nat_le_add_l(1n+Word.to_nat(n, d), N.D(n, 1n), Word.to_nat(n, b), Z.word.lt(n, d))
      +h2 : N.Le(Nat.add(N.D(n, 1n), Word.to_nat(n, b)), Nat.add(N.D(n, 1n), Word.to_nat(n, a))) =
        ip.nat_le_add_r(N.D(n, 1n), Word.to_nat(n, b), Word.to_nat(n, a), N.le_trans(Word.to_nat(n, b), 1n+Word.to_nat(n, b), Word.to_nat(n, a), N.le_succ(Word.to_nat(n, b), Word.to_nat(n, b), N.le_refl(Word.to_nat(n, b))), hlt))
      +h3 : N.Le(1n+Nat.add(Word.to_nat(n, a), N.D(n, 1n)), Nat.add(Word.to_nat(n, a), N.D(n, 1n))) =
        N.le_rw_l(1n+Nat.add(Word.to_nat(n, d), Word.to_nat(n, b)), 1n+Nat.add(Word.to_nat(n, a), N.D(n, 1n)), Nat.add(Word.to_nat(n, a), N.D(n, 1n)),
          Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Word.to_nat(n, d), Word.to_nat(n, b)), Nat.add(Word.to_nat(n, a), N.D(n, 1n)), e0),
          N.le_rw_r(1n+Nat.add(Word.to_nat(n, d), Word.to_nat(n, b)), Nat.add(N.D(n, 1n), Word.to_nat(n, a)), Nat.add(Word.to_nat(n, a), N.D(n, 1n)),
            Z.add.comm(N.D(n, 1n), Word.to_nat(n, a)),
            N.le_trans(1n+Nat.add(Word.to_nat(n, d), Word.to_nat(n, b)), Nat.add(N.D(n, 1n), Word.to_nat(n, b)), Nat.add(N.D(n, 1n), Word.to_nat(n, a)), h1, h2)))
      Empty.absurd({Word.to_nat(n, d) == Nat.sub(Word.to_nat(n, a), Word.to_nat(n, b)) : Nat},
        N.not_succ_le(Nat.add(Word.to_nat(n, a), N.D(n, 1n)), h3))

def ip.word_sub_nat(+n: Nat, +wa: Word(n), +wb: Word(n), +hlt: N.Le(1n+Word.to_nat(n, wb), Word.to_nat(n, wa))) ->
  {Word.to_nat(n, Word.sub(n, wa, wb)) == Nat.sub(Word.to_nat(n, wa), Word.to_nat(n, wb)) : Nat}:
  +esub = ip.word_adc_sub_eq(n, wa, wb, True{})
  +d = Word.sub(n, wa, wb)
  +o = Z.H.cout(n, wa, Word.not(n, wb), True{})
  +hadc : {Nat.add(Word.to_nat(n, d), N.D(n, Z.H.bn(o))) == 1n+Nat.add(Word.to_nat(n, wa), Word.to_nat(n, Word.not(n, wb))) : Nat} =
    %Equal.sym(Word(n), Word.adc(n, wa, wb, True{}, True{}), Word.adc(n, wa, Word.not(n, wb), False{}, True{}), esub) :
      {Nat.add(Word.to_nat(n, _), N.D(n, Z.H.bn(o))) == 1n+Nat.add(Word.to_nat(n, wa), Word.to_nat(n, Word.not(n, wb))) : Nat}
    Z.H.adc(n, wa, Word.not(n, wb), True{})
  +e1 : {Nat.add(Nat.add(Word.to_nat(n, d), Word.to_nat(n, wb)), N.D(n, Z.H.bn(o))) ==
    Nat.add(Nat.add(Word.to_nat(n, d), N.D(n, Z.H.bn(o))), Word.to_nat(n, wb)) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(Word.to_nat(n, d), Word.to_nat(n, wb)), N.D(n, Z.H.bn(o))),
      Nat.add(Word.to_nat(n, d), Nat.add(Word.to_nat(n, wb), N.D(n, Z.H.bn(o)))),
      Nat.add(Nat.add(Word.to_nat(n, d), N.D(n, Z.H.bn(o))), Word.to_nat(n, wb)),
      Z.add.assoc(Word.to_nat(n, d), Word.to_nat(n, wb), N.D(n, Z.H.bn(o))),
      Equal.trans(Nat, Nat.add(Word.to_nat(n, d), Nat.add(Word.to_nat(n, wb), N.D(n, Z.H.bn(o)))),
        Nat.add(Word.to_nat(n, d), Nat.add(N.D(n, Z.H.bn(o)), Word.to_nat(n, wb))),
        Nat.add(Nat.add(Word.to_nat(n, d), N.D(n, Z.H.bn(o))), Word.to_nat(n, wb)),
        Equal.cong(Nat, Nat, z => Nat.add(Word.to_nat(n, d), z),
          Nat.add(Word.to_nat(n, wb), N.D(n, Z.H.bn(o))), Nat.add(N.D(n, Z.H.bn(o)), Word.to_nat(n, wb)),
          Z.add.comm(Word.to_nat(n, wb), N.D(n, Z.H.bn(o)))),
        Equal.sym(Nat, Nat.add(Nat.add(Word.to_nat(n, d), N.D(n, Z.H.bn(o))), Word.to_nat(n, wb)),
          Nat.add(Word.to_nat(n, d), Nat.add(N.D(n, Z.H.bn(o)), Word.to_nat(n, wb))),
          Z.add.assoc(Word.to_nat(n, d), N.D(n, Z.H.bn(o)), Word.to_nat(n, wb)))))
  +e2 : {Nat.add(1n+Nat.add(Word.to_nat(n, wa), Word.to_nat(n, Word.not(n, wb))), Word.to_nat(n, wb)) ==
    Nat.add(Word.to_nat(n, wa), N.D(n, 1n)) : Nat} =
    Equal.trans(Nat, 1n+Nat.add(Nat.add(Word.to_nat(n, wa), Word.to_nat(n, Word.not(n, wb))), Word.to_nat(n, wb)),
      1n+Nat.add(Word.to_nat(n, wa), Nat.add(Word.to_nat(n, Word.not(n, wb)), Word.to_nat(n, wb))),
      Nat.add(Word.to_nat(n, wa), N.D(n, 1n)),
      Equal.cong(Nat, Nat, z => 1n+z,
        Nat.add(Nat.add(Word.to_nat(n, wa), Word.to_nat(n, Word.not(n, wb))), Word.to_nat(n, wb)),
        Nat.add(Word.to_nat(n, wa), Nat.add(Word.to_nat(n, Word.not(n, wb)), Word.to_nat(n, wb))),
        Z.add.assoc(Word.to_nat(n, wa), Word.to_nat(n, Word.not(n, wb)), Word.to_nat(n, wb))),
      Equal.trans(Nat, 1n+Nat.add(Word.to_nat(n, wa), Nat.add(Word.to_nat(n, Word.not(n, wb)), Word.to_nat(n, wb))),
        Nat.add(Word.to_nat(n, wa), 1n+Nat.add(Word.to_nat(n, Word.not(n, wb)), Word.to_nat(n, wb))),
        Nat.add(Word.to_nat(n, wa), N.D(n, 1n)),
        Equal.sym(Nat, Nat.add(Word.to_nat(n, wa), 1n+Nat.add(Word.to_nat(n, Word.not(n, wb)), Word.to_nat(n, wb))),
          1n+Nat.add(Word.to_nat(n, wa), Nat.add(Word.to_nat(n, Word.not(n, wb)), Word.to_nat(n, wb))),
          N.add_succ_r(Word.to_nat(n, wa), Nat.add(Word.to_nat(n, Word.not(n, wb)), Word.to_nat(n, wb)))),
        Equal.cong(Nat, Nat, z => Nat.add(Word.to_nat(n, wa), z),
          1n+Nat.add(Word.to_nat(n, Word.not(n, wb)), Word.to_nat(n, wb)), N.D(n, 1n), ip.word_not_nat(n, wb))))
  +e_all = Equal.trans(Nat, Nat.add(Nat.add(Word.to_nat(n, d), Word.to_nat(n, wb)), N.D(n, Z.H.bn(o))),
    Nat.add(Nat.add(Word.to_nat(n, d), N.D(n, Z.H.bn(o))), Word.to_nat(n, wb)),
    Nat.add(Word.to_nat(n, wa), N.D(n, 1n)),
    e1,
    Equal.trans(Nat, Nat.add(Nat.add(Word.to_nat(n, d), N.D(n, Z.H.bn(o))), Word.to_nat(n, wb)),
      Nat.add(1n+Nat.add(Word.to_nat(n, wa), Word.to_nat(n, Word.not(n, wb))), Word.to_nat(n, wb)),
      Nat.add(Word.to_nat(n, wa), N.D(n, 1n)),
      Equal.cong(Nat, Nat, z => Nat.add(z, Word.to_nat(n, wb)),
        Nat.add(Word.to_nat(n, d), N.D(n, Z.H.bn(o))), 1n+Nat.add(Word.to_nat(n, wa), Word.to_nat(n, Word.not(n, wb))), hadc),
      e2))
  ip.word_sub_nat.go(o, n, d, wa, wb, e_all, hlt)

def ip.u32_sub_nat(a: U32, b: U32, +hle: {U32.is_le(a, b) == False{} : Bool}) ->
  {U32.to_nat(U32.sub(a, b)) == Nat.sub(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  match a b hle:
    case U32{+wa} U32{+wb} hle:
      ip.word_sub_nat(32n, wa, wb, ip.u32_not_le_gt(U32{wa}, U32{wb}, hle))

def ip.nat_sub_eq_zero(a: Nat, b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.sub(a, b) == 0n : Nat}:
  match a b h:
    case 0n _ _:
      {==}
    case 1n+p 0n h:
      K.bool.ff({1n+p == 0n : Nat}, h)
    case 1n+p 1n+q h:
      ip.nat_sub_eq_zero(p, q, h)

# Shift bridges for u32_shln / u32_shrn
def ip.nat_add_self_double(x: Nat) -> {Nat.add(x, x) == Nat.double(x) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n++p:
      Equal.trans(Nat, 1n+Nat.add(p, 1n+p), 2n+Nat.add(p, p), 2n+Nat.double(p),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 1n+p), 1n+Nat.add(p, p), N.add_succ_r(p, p)),
        Equal.cong(Nat, Nat, z => 2n+z, Nat.add(p, p), Nat.double(p), ip.nat_add_self_double(p)))

def ip.word_shl_eq_adc(n: Nat, c: Bool, w: Word(n)) ->
  {Word.shl.put(n, c, w) == Word.adc(n, w, w, False{}, c) : Word(n)}:
  match n c w:
    case 0n _ WNil{}:
      {==}
    case 1n++p False{} WCon{False{}, +t}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
        Word.shl.put(p, False{}, t), Word.adc(p, t, t, False{}, False{}), ip.word_shl_eq_adc(p, False{}, t))
    case 1n++p True{} WCon{False{}, +t}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
        Word.shl.put(p, False{}, t), Word.adc(p, t, t, False{}, False{}), ip.word_shl_eq_adc(p, False{}, t))
    case 1n++p False{} WCon{True{}, +t}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
        Word.shl.put(p, True{}, t), Word.adc(p, t, t, False{}, True{}), ip.word_shl_eq_adc(p, True{}, t))
    case 1n++p True{} WCon{True{}, +t}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
        Word.shl.put(p, True{}, t), Word.adc(p, t, t, False{}, True{}), ip.word_shl_eq_adc(p, True{}, t))

def ip.u32_shl_eq_add(a: U32) -> {U32.shl(a) == U32.add(a, a) : U32}:
  match a:
    case U32{+w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.shl(32n, w), Word.adc(32n, w, w, False{}, False{}),
        Equal.trans(Word(32n), Word.shl(32n, w), Word.shl.put(32n, False{}, w), Word.adc(32n, w, w, False{}, False{}),
          ip.word_shl_is_put(32n, w), ip.word_shl_eq_adc(32n, False{}, w)))

def ip.u32_shln_from(+a: U32, k: Nat) -> {U32.shln(a, k) == U32.from_nat(N.D(k, U32.to_nat(a))) : U32}:
  match k:
    case 0n:
      Equal.sym(U32, U32.from_nat(U32.to_nat(a)), a, Z.from.to(a))
    case 1n++p:
      +ih = ip.u32_shln_from(a, p)
      +x = N.D(p, U32.to_nat(a))
      Equal.trans(U32, U32.shl(U32.shln(a, p)), U32.add(U32.from_nat(x), U32.from_nat(x)), U32.from_nat(Nat.double(x)),
        Equal.trans(U32, U32.shl(U32.shln(a, p)), U32.add(U32.shln(a, p), U32.shln(a, p)), U32.add(U32.from_nat(x), U32.from_nat(x)),
          ip.u32_shl_eq_add(U32.shln(a, p)),
          (%Equal.sym(U32, U32.shln(a, p), U32.from_nat(x), ih) : {U32.add(_, _) == U32.add(U32.from_nat(x), U32.from_nat(x)) : U32}; {==})),
        Equal.trans(U32, U32.add(U32.from_nat(x), U32.from_nat(x)), U32.from_nat(Nat.add(x, x)), U32.from_nat(Nat.double(x)),
          Z.add.from(x, x), Equal.cong(Nat, U32, U32.from_nat, Nat.add(x, x), Nat.double(x), ip.nat_add_self_double(x))))

def ip.word0_eq(w: Word(0n)) -> {w == WNil{} : Word(0n)}:
  match w:
    case WNil{}:
      {==}

def ip.w_fromn_D_zero(n: Nat, +x: Nat) -> {Z.W.fromn(n, N.D(n, x)) == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      ip.word0_eq(Z.W.fromn(0n, x))
    case 1n++p:
      Equal.trans(Word(1n+p), Z.W.fromn(1n+p, Nat.double(N.D(p, x))), WCon{False{}, Z.W.fromn(p, N.D(p, x))}, Word.zero(1n+p),
        Z.fromn.double(p, N.D(p, x)),
        Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Z.W.fromn(p, N.D(p, x)), Word.zero(p), ip.w_fromn_D_zero(p, x)))

def ip.u32_shln_32(+a: U32) -> {U32.shln(a, 32n) == 0 : U32}:
  Equal.trans(U32, U32.shln(a, 32n), U32.from_nat(N.D(32n, U32.to_nat(a))), 0,
    ip.u32_shln_from(a, 32n),
    Equal.trans(U32, U32.from_nat(N.D(32n, U32.to_nat(a))), U32{Z.W.fromn(32n, N.D(32n, U32.to_nat(a)))}, 0,
      Z.from.w(N.D(32n, U32.to_nat(a))),
      Equal.cong(Word(32n), U32, z => U32{z}, Z.W.fromn(32n, N.D(32n, U32.to_nat(a))), Word.zero(32n),
        ip.w_fromn_D_zero(32n, U32.to_nat(a)))))

def ip.u32_shln_ge32.go(+a: U32, r: Nat) -> {U32.shln(a, Nat.add(r, 32n)) == 0 : U32}:
  match r:
    case 0n:
      ip.u32_shln_32(a)
    case 1n++rp:
      Equal.cong(U32, U32, U32.shl, U32.shln(a, Nat.add(rp, 32n)), 0, ip.u32_shln_ge32.go(a, rp))

def ip.u32_shln_ge32(+a: U32, +k: Nat, h: N.Le(32n, k)) -> {U32.shln(a, k) == 0 : U32}:
  %Z.sub.add(k, 32n, h) : {U32.shln(a, _) == 0 : U32}
  ip.u32_shln_ge32.go(a, Nat.sub(k, 32n))

def ip.nat_lt1_zero(n: Nat, h: N.Le(1n+n, 1n)) -> {n == 0n : Nat}:
  match n h:
    case 0n _:
      {==}
    case 1n+p h:
      Empty.absurd({1n+p == 0n : Nat}, h)

def ip.u32_shrn_zero_n(+n: Nat, +a: U32, h: N.Le(1n+U32.to_nat(a), N.D(n, 1n))) -> {U32.shrn(a, n) == 0 : U32}:
  +h1 : N.Le(1n+N.D(n, U32.to_nat(U32.shrn(a, n))), N.D(n, 1n)) =
    N.le_trans(1n+N.D(n, U32.to_nat(U32.shrn(a, n))), 1n+U32.to_nat(a), N.D(n, 1n), Z.shrn.le(n, a), h)
  +ez = ip.nat_lt1_zero(U32.to_nat(U32.shrn(a, n)), Z.dlt(n, U32.to_nat(U32.shrn(a, n)), 1n, h1))
  ip.u32_to_nat_inj(U32.shrn(a, n), 0, ez)

def ip.u32_shrn_32(+a: U32) -> {U32.shrn(a, 32n) == 0 : U32}:
  ip.u32_shrn_zero_n(32n, a, Z.u32.lt(a))

def ip.u32_shrn_ge32.go(+a: U32, r: Nat) -> {U32.shrn(a, Nat.add(r, 32n)) == 0 : U32}:
  match r:
    case 0n:
      ip.u32_shrn_32(a)
    case 1n++rp:
      Equal.cong(U32, U32, U32.shr, U32.shrn(a, Nat.add(rp, 32n)), 0, ip.u32_shrn_ge32.go(a, rp))

def ip.u32_shrn_ge32(+a: U32, +k: Nat, h: N.Le(32n, k)) -> {U32.shrn(a, k) == 0 : U32}:
  %Z.sub.add(k, 32n, h) : {U32.shrn(a, _) == 0 : U32}
  ip.u32_shrn_ge32.go(a, Nat.sub(k, 32n))

def ip.w_take_low(n: Nat, +m: Nat, w: Word(Nat.add(n, m))) ->
  {ip.w_take(n, Nat.add(n, m), w) == Sd.Word.low(n, m, w) : Word(n)}:
  match n w:
    case 0n _:
      {==}
    case 1n++p WCon{+b, +t}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{b, z},
        ip.w_take(p, Nat.add(p, m), t), Sd.Word.low(p, m, t), ip.w_take_low(p, m, t))

def ip.u32_lt32_and31(+b: U32, +hlt: {U32.is_lt(b, 32) == True{} : Bool}) -> {U32.and(b, 31) == b : U32}:
  +h1 : N.Le(1n+N.D(5n, U32.to_nat(U32.shrn(b, 5n))), N.D(5n, 1n)) =
    N.le_trans(1n+N.D(5n, U32.to_nat(U32.shrn(b, 5n))), 1n+U32.to_nat(b), 32n,
      Z.shrn.le(5n, b), Z.lt.of(b, 32, hlt))
  +ez = ip.nat_lt1_zero(U32.to_nat(U32.shrn(b, 5n)), Z.dlt(5n, U32.to_nat(U32.shrn(b, 5n)), 1n, h1))
  +hz5 = Z.z.to(U32.shrn(b, 5n), ez)
  +etk = Equal.trans(Word(5n), ip.word_take(5n, b), ip.w_take(5n, 32n, ip.u32_word(b)), Sd.Word.low(5n, 27n, ip.u32_word(b)),
    ip.word_take_eq_w(5n, b), ip.w_take_low(5n, 27n, ip.u32_word(b)))
  +en = Equal.trans(Nat, U32.to_nat(U32.and(b, 31)), Word.to_nat(5n, Sd.Word.low(5n, 27n, ip.u32_word(b))), U32.to_nat(b),
    Equal.trans(Nat, U32.to_nat(U32.and(b, 31)),
      Word.to_nat(32n, Sd.Word.pad(5n, 27n, Sd.Word.low(5n, 27n, ip.u32_word(b)))),
      Word.to_nat(5n, Sd.Word.low(5n, 27n, ip.u32_word(b))),
      Equal.cong(U32, Nat, U32.to_nat, U32.and(b, 31), U32{Sd.Word.pad(5n, 27n, Sd.Word.low(5n, 27n, ip.u32_word(b)))}, ip.u32_and_31(b)),
      ip.word_pad_to_nat(5n, 27n, Sd.Word.low(5n, 27n, ip.u32_word(b)))),
    Equal.trans(Nat, Word.to_nat(5n, Sd.Word.low(5n, 27n, ip.u32_word(b))), Word.to_nat(5n, ip.word_take(5n, b)), U32.to_nat(b),
      Equal.cong(Word(5n), Nat, z => Word.to_nat(5n, z), Sd.Word.low(5n, 27n, ip.u32_word(b)), ip.word_take(5n, b),
        Equal.sym(Word(5n), ip.word_take(5n, b), Sd.Word.low(5n, 27n, ip.u32_word(b)), etk)),
      ip.word_take_to_nat(5n, b, hz5)))
  ip.u32_to_nat_inj(U32.and(b, 31), b, en)

def ip.u32_shln_op(+a: U32, +b: U32) ->
  {Bool.pick(U32, U32.is_ge(b, 32), 0, U32.shln(a, U32.to_nat(U32.and(b, 31)))) == U32.shln(a, U32.to_nat(b)) : U32}:
  K.bool.case(U32.is_ge(b, 32),
    {Bool.pick(U32, U32.is_ge(b, 32), 0, U32.shln(a, U32.to_nat(U32.and(b, 31)))) == U32.shln(a, U32.to_nat(b)) : U32},
    +hge =>
      %Equal.sym(Bool, U32.is_ge(b, 32), True{}, hge) :
        {Bool.pick(U32, _, 0, U32.shln(a, U32.to_nat(U32.and(b, 31)))) == U32.shln(a, U32.to_nat(b)) : U32}
      Equal.sym(U32, U32.shln(a, U32.to_nat(b)), 0, ip.u32_shln_ge32(a, U32.to_nat(b), ip.u32_ge_le(b, 32, hge))),
    +hng =>
      %Equal.sym(Bool, U32.is_ge(b, 32), False{}, hng) :
        {Bool.pick(U32, _, 0, U32.shln(a, U32.to_nat(U32.and(b, 31)))) == U32.shln(a, U32.to_nat(b)) : U32}
      Equal.cong(U32, U32, z => U32.shln(a, U32.to_nat(z)), U32.and(b, 31), b, ip.u32_lt32_and31(b, ip.u32_not_ge_lt(b, 32, hng))))

def ip.u32_shrn_op(+a: U32, +b: U32) ->
  {Bool.pick(U32, U32.is_ge(b, 32), 0, U32.shrn(a, U32.to_nat(U32.and(b, 31)))) == U32.shrn(a, U32.to_nat(b)) : U32}:
  K.bool.case(U32.is_ge(b, 32),
    {Bool.pick(U32, U32.is_ge(b, 32), 0, U32.shrn(a, U32.to_nat(U32.and(b, 31)))) == U32.shrn(a, U32.to_nat(b)) : U32},
    +hge =>
      %Equal.sym(Bool, U32.is_ge(b, 32), True{}, hge) :
        {Bool.pick(U32, _, 0, U32.shrn(a, U32.to_nat(U32.and(b, 31)))) == U32.shrn(a, U32.to_nat(b)) : U32}
      Equal.sym(U32, U32.shrn(a, U32.to_nat(b)), 0, ip.u32_shrn_ge32(a, U32.to_nat(b), ip.u32_ge_le(b, 32, hge))),
    +hng =>
      %Equal.sym(Bool, U32.is_ge(b, 32), False{}, hng) :
        {Bool.pick(U32, _, 0, U32.shrn(a, U32.to_nat(U32.and(b, 31)))) == U32.shrn(a, U32.to_nat(b)) : U32}
      Equal.cong(U32, U32, z => U32.shrn(a, U32.to_nat(z)), U32.and(b, 31), b, ip.u32_lt32_and31(b, ip.u32_not_ge_lt(b, 32, hng))))

# =============================================================================
# Section 2a: Helper-Frame Definitions (matching sem_prims.bend definitionally)
# =============================================================================

def HSt(+crg: List<&2, U32>, st: Cr.Cir.State) -> Cr.Cir.State:
  match st:
    case Cr.Cir.State{_, cells, free, next, first, image, pages, limit, input, out, outn}:
      Cr.Cir.State{crg, cells, free, next, first, image, pages, limit, input, out, outn}

def FHeap(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>) -> Bool:
  Hp.H(x, HSt(crg, st), L, rs, fs, chs)

def DecPost(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +L: List<&2, U32>, +L2: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +ws: List<&2, Nat>) -> Bool:
  FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, ws) && R.Shrunk(L2, L) &&
    U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2))

def AllocPost(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +L: List<&2, U32>, +L2: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +ws: List<&2, Nat>, +cap: Nat) -> Bool:
  FHeap(x, crg, st2, L2, rs, fs, chs) && R.Same(st, st2, ws) &&
    Nat.is_le(List.length(&2, U32, L2), cap) &&
    R.Hw(st, st2, Hp.Cx.fi(x), cap) &&
    Nat.is_le(R.Stat(st2), R.Stat(st)) &&
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2))


def ip.pair_elim(-A: Type, -B: Type, -G: Type, p: A & B, k: A -> B -> G) -> G:
  match p:
    case (a, b): k(a, b)

def ip.some_inj(-A: Data, +a: A, +b: A, +e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  Equal.cong(Maybe<&2, A>, A, m => Maybe.default(&2, A, m, a), Some{a}, Some{b}, e)


def ip.nat_le_refl(a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+p: ip.nat_le_refl(p)


def ip.nat_eq_refl(a: Nat) -> {Nat.is_eq(a, a) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+p: ip.nat_eq_refl(p)


# =============================================================================
# Section 2b: Helper-Frame Expression Eval & Tot.go Rules (in_func = True)
# =============================================================================


def ip.eval_op(+o: Cr.Cir.Op, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +st: Cr.Cir.State, +va: U32, +vb: U32,
  +ha: {Cr.Cir.eval.in(True{}, a, st) == Some{va} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval.in(True{}, b, st) == Some{vb} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(True{}, Cr.Cir.Expr.op{o, a, b}, st) == Some{Cr.Cir.op.eval(o, va, vb)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, a, st), Some{va}, ha) :
    {Cr.Cir.eval.op(o, _, Cr.Cir.eval.in(True{}, b, st)) == Some{Cr.Cir.op.eval(o, va, vb)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, b, st), Some{vb}, hb) :
    {Cr.Cir.eval.op(o, Some{va}, _) == Some{Cr.Cir.op.eval(o, va, vb)} : Maybe<&2, U32>}
  {==}


def ip.eval_field(+k: Nat, +c: Cr.Cir.Expr, st: Cr.Cir.State, +i: U32,
  +hc: {Cr.Cir.eval.in(True{}, c, st) == Some{i} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Cr.Cir.Expr.field{k, c}, st) == Some{Hp.Fd(k, Lg.St.cells(st), i)} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, c, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}), Some{i}, hc) :
        {Cr.Cir.eval.field(k, _, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}) == Some{Hp.Fd(k, cells, i)} : Maybe<&2, U32>}
      %Equal.sym(Bool, Cr.Cir.is_cell(i, image, first, next), True{}, hi) :
        {Cr.Cir.eval.field.if(_, k, cells, i) == Some{Hp.Fd(k, cells, i)} : Maybe<&2, U32>}
      {==}

def ip.eval_tag(+c: Cr.Cir.Expr, +st: Cr.Cir.State, +i: U32,
  +hc: {Cr.Cir.eval.in(True{}, c, st) == Some{i} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.tag(c), st) == Some{Hp.Tg(Lg.St.cells(st), i)} : Maybe<&2, U32>}:
  ip.eval_op(Cr.Cir.Op.and{}, Mc.M.f(0n, c), Mc.M.c(63), st, Hp.Fd(0n, Lg.St.cells(st), i), 63,
    ip.eval_field(0n, c, st, i, hc, hi), {==})

def ip.eval_pick(+c: Cr.Cir.Expr, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +st: Cr.Cir.State, +cb: Bool, +va: U32, +vb: U32,
  +hc: {Cr.Cir.eval.in(True{}, c, st) == Some{Bool.to_u32(cb)} : Maybe<&2, U32>},
  +ha: {Cr.Cir.eval.in(True{}, a, st) == Some{va} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval.in(True{}, b, st) == Some{vb} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.pick(c, a, b), st) == Some{Bool.pick(U32, cb, va, vb)} : Maybe<&2, U32>}:
  +e1 = ip.eval_op(Cr.Cir.Op.or{}, Mc.M.and(a, Mc.M.sub(Mc.M.c(0), c)), Mc.M.and(b, Mc.M.sub(c, Mc.M.c(1))), st,
    U32.and(va, U32.sub(0, Bool.to_u32(cb))), U32.and(vb, U32.sub(Bool.to_u32(cb), 1)),
    ip.eval_op(Cr.Cir.Op.and{}, a, Mc.M.sub(Mc.M.c(0), c), st, va, U32.sub(0, Bool.to_u32(cb)), ha,
      ip.eval_op(Cr.Cir.Op.sub{}, Mc.M.c(0), c, st, 0, Bool.to_u32(cb), {==}, hc)),
    ip.eval_op(Cr.Cir.Op.and{}, b, Mc.M.sub(c, Mc.M.c(1)), st, vb, U32.sub(Bool.to_u32(cb), 1), hb,
      ip.eval_op(Cr.Cir.Op.sub{}, c, Mc.M.c(1), st, Bool.to_u32(cb), 1, hc, {==})))
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.pick(c, a, b), st),
    Some{U32.or(U32.and(va, U32.sub(0, Bool.to_u32(cb))), U32.and(vb, U32.sub(Bool.to_u32(cb), 1)))},
    Some{Bool.pick(U32, cb, va, vb)},
    e1, Equal.cong(U32, Maybe<&2, U32>, z => Some{z},
      U32.or(U32.and(va, U32.sub(0, Bool.to_u32(cb))), U32.and(vb, U32.sub(Bool.to_u32(cb), 1))),
      Bool.pick(U32, cb, va, vb), ip.pick_eval(cb, va, vb)))


# Exact signature of R.dec.spec(extra, x) so sem_inline_prims checks independently of routines/dec.bend
def DecOk(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx) -> Type:
  @+st:Cr.Cir.State -> @+L:List<&2, U32> -> @+rs:List<&2, Hp.Rt> -> @+fs:List<&2, A.AF> -> @+chs:List<&2, Hp.Ch> ->
  @+r:Nat -> @+c:U32 -> @+d:Nat -> @+t:Bk.Term ->
  {Hp.H(x, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool} ->
  {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>} ->
  Lg.Tot.go(R.Funcs(extra), False{}, Mc.M.dec(r), st, 0n,
    st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No)


