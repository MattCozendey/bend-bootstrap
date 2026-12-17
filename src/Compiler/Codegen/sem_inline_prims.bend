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
import ../../Wasm/impl.bend as Wa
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

def ip.and_l(+a: Bool, -b: Bool, +h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  K.bool.and_l(a, b, h)

def ip.and_r(+a: Bool, -b: Bool, +h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  K.bool.and_r(a, b, h)

def ip.and_i(+a: Bool, -b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) ->
  {Bool.and(a, b) == True{} : Bool}:
  K.bool.and_i(a, b, ha, hb)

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

def ip.u32_eq_refl(a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  match a:
    case U32{w}:
      %Equal.sym(Cmp, Word.cmp(32n, w, w), EQ{}, ip.word_cmp_refl(32n, w)) : {Cmp.is_eq(_) == True{} : Bool}
      {==}

def ip.u32_eq_of(+a: U32, +b: U32, +e: {a == b : U32}) -> {U32.is_eq(a, b) == True{} : Bool}:
  %e : {U32.is_eq(a, _) == True{} : Bool}
  ip.u32_eq_refl(a)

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

def ip.u32_eta(u: U32) -> {U32{ip.u32_word(u)} == u : U32}:
  match u:
    case U32{_}:
      {==}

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

def ip.fst(-A: Type, -B: Type, p: A & B) -> A:
  match p:
    case (a, _): a

def ip.snd(-A: Type, -B: Type, p: A & B) -> B:
  match p:
    case (_, b): b

def ip.elim(-A: Type, -B: A -> Type, -G: Type, p: &a:A -> B(a), k: @a:A -> B(a) -> G) -> G:
  match p:
    case (a, b): k(a, b)

def ip.pair_elim(-A: Type, -B: Type, -G: Type, p: A & B, k: A -> B -> G) -> G:
  match p:
    case (a, b): k(a, b)

def ip.some_inj(-A: Data, +a: A, +b: A, +e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  Equal.cong(Maybe<&2, A>, A, m => Maybe.default(&2, A, m, a), Some{a}, Some{b}, e)

def ip.none_ne_some(-A: Data, -G: Type, +a: A, +e: {None{} == Some{a} : Maybe<&2, A>}) -> G:
  Empty.absurd(G, (%e : K.maybe.T(A, _); Unit{}))

def ip.nat_le_refl(a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+p: ip.nat_le_refl(p)

def ip.nat_le_0(a: Nat) -> {Nat.is_le(0n, a) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+_: {==}

def ip.nat_le_succ(a: Nat) -> {Nat.is_le(a, 1n+a) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+p: ip.nat_le_succ(p)

def ip.nat_le_trans(a: Nat, b: Nat, c: Nat, +h1: {Nat.is_le(a, b) == True{} : Bool},
  +h2: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_le(a, c) == True{} : Bool}:
  match a b c:
    case 0n _ 0n: {==}
    case 0n _ 1n+_: {==}
    case 1n+p 0n _: K.bool.ff({Nat.is_le(1n+p, c) == True{} : Bool}, h1)
    case 1n+p 1n+q 0n: K.bool.ff({False{} == True{} : Bool}, h2)
    case 1n+p 1n+q 1n+r: ip.nat_le_trans(p, q, r, h1, h2)

def ip.nat_add_mono(a: Nat, b: Nat, +c: Nat, +d: Nat,
  +h1: {Nat.is_le(a, b) == True{} : Bool}, +h2: {Nat.is_le(c, d) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, c), Nat.add(b, d)) == True{} : Bool}:
  match a b:
    case 0n 0n: h2
    case 0n 1n++q:
      ip.nat_le_trans(c, d, 1n+Nat.add(q, d), h2,
        ip.nat_le_trans(d, Nat.add(q, d), 1n+Nat.add(q, d),
          ip.nat_add_mono(0n, q, d, d, ip.nat_le_0(q), ip.nat_le_refl(d)), ip.nat_le_succ(Nat.add(q, d))))
    case 1n+p 0n: K.bool.ff({Nat.is_le(1n+Nat.add(p, c), d) == True{} : Bool}, h1)
    case 1n+p 1n+q: ip.nat_add_mono(p, q, c, d, h1, h2)

def ip.nat_le_max_l(a: Nat, b: Nat) -> {Nat.is_le(a, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n bp: ip.nat_le_0(bp)
    case 1n+ap 0n: ip.nat_le_refl(ap)
    case 1n+ap 1n+bp: ip.nat_le_max_l(ap, bp)

def ip.nat_le_max_r(a: Nat, b: Nat) -> {Nat.is_le(b, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n bp: ip.nat_le_refl(bp)
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: ip.nat_le_max_r(ap, bp)

def ip.nat_max_le(a: Nat, b: Nat, c: Nat,
  +ha: {Nat.is_le(a, c) == True{} : Bool}, +hb: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(Nat.max(a, b), c) == True{} : Bool}:
  match a b c ha hb:
    case 0n _ _ _ hb: hb
    case 1n+_ 0n _ ha _: ha
    case 1n+ap 1n+bp 0n ha _: ha
    case 1n+ap 1n+bp 1n+cp ha hb: ip.nat_max_le(ap, bp, cp, ha, hb)

def ip.nat_eq_refl(a: Nat) -> {Nat.is_eq(a, a) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+p: ip.nat_eq_refl(p)

def ip.nat_eq_ok(a: Nat, b: Nat, +h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+q: K.bool.ff({0n == 1n+q : Nat}, h)
    case 1n+p 0n: K.bool.ff({1n+p == 0n : Nat}, h)
    case 1n+p 1n+q: Equal.cong(Nat, Nat, z => 1n+z, p, q, ip.nat_eq_ok(p, q, h))

def ip.nat_eq_sym(+a: Nat, +b: Nat) -> {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+p 1n+q: ip.nat_eq_sym(p, q)

def ip.nat_fromT(b: Bool, h: N.T(b)) -> {b == True{} : Bool}:
  match b h:
    case True{} _: {==}
    case False{} h: Empty.absurd({False{} == True{} : Bool}, h)

def ip.name_eq_refl(xs: List<&2, Word(8n)>) -> {Sd.Name.is_eq(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case Con{+b, +rest}:
      ip.and_i(Sd.Byte.is_eq(b, b), Sd.Name.is_eq(rest, rest),
        (%Equal.sym(Cmp, Word.cmp(8n, b, b), EQ{}, ip.word_cmp_refl(8n, b)) : {Cmp.is_eq(_) == True{} : Bool}; {==}),
        ip.name_eq_refl(rest))

def ip.name_eq_ok(xs: List<&2, Word(8n)>, ys: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(xs, ys) == True{} : Bool}) ->
  {xs == ys : List<&2, Word(8n)>}:
  match xs ys:
    case Nil{} Nil{}: {==}
    case Nil{} Con{y, yt}: K.bool.ff({Nil{} == Con{y, yt} : List<&2, Word(8n)>}, e)
    case Con{x, xt} Nil{}: K.bool.ff({Con{x, xt} == Nil{} : List<&2, Word(8n)>}, e)
    case Con{+x, +xt} Con{+y, +yt}:
      +ex = ip.word_cmp_ok(8n, x, y, ip.and_l(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xt, yt), e))
      +et = ip.name_eq_ok(xt, yt, ip.and_r(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xt, yt), e))
      %ex : {Con{x, xt} == Con{_, yt} : List<&2, Word(8n)>}
      %et : {Con{x, xt} == Con{x, _} : List<&2, Word(8n)>}
      {==}

def ip.list_set_set_get(xs: List<&2, U32>, r: Nat, +v: U32,
  +h: {Nat.is_lt(r, List.length(&2, U32, xs)) == True{} : Bool}) ->
  {List.set(&2, U32, List.set(&2, U32, xs, r, v), r, Maybe.default(&2, U32, List.get(&2, U32, xs, r), 0)) == xs : List<&2, U32>}:
  match xs r:
    case Nil{} 0n: K.bool.ff({Nil{} == Nil{} : List<&2, U32>}, h)
    case Nil{} 1n+_: K.bool.ff({Nil{} == Nil{} : List<&2, U32>}, h)
    case Con{_, _} 0n: {==}
    case Con{+x, +rest} 1n+p:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{x, z},
        List.set(&2, U32, List.set(&2, U32, rest, p, v), p, Maybe.default(&2, U32, List.get(&2, U32, rest, p), 0)),
        rest, ip.list_set_set_get(rest, p, v, h))

def ip.list_app_nil(-A: Data, xs: List<&2, A>) -> {List.append(&2, A, xs, Nil{}) == xs : List<&2, A>}:
  match xs:
    case Nil{}: {==}
    case Con{+x, +rest}:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{x, z}, List.append(&2, A, rest, Nil{}), rest, ip.list_app_nil(A, rest))

def ip.same_cell_refl(+m: Cr.Cir.Cells, +c: U32) -> {Hp.V.same(m, m, c) == True{} : Bool}:
  ip.and_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
    U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)),
    ip.and_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
      ip.u32_eq_refl(Hp.Fd(0n, m, c)), ip.u32_eq_refl(Hp.Fd(2n, m, c))),
    ip.u32_eq_refl(Hp.Fd(3n, m, c)))

def ip.same_cell_trans(+m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells, +c: U32,
  +h12: {Hp.V.same(m1, m2, c) == True{} : Bool}, +h23: {Hp.V.same(m2, m3, c) == True{} : Bool}) ->
  {Hp.V.same(m1, m3, c) == True{} : Bool}:
  +a12 = ip.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), h12)
  +f3_12 = ip.u32_cmp_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c),
    ip.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
      U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), h12))
  +f0_12 = ip.u32_cmp_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c),
    ip.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)), a12))
  +f2_12 = ip.u32_cmp_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c),
    ip.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)), a12))
  +a23 = ip.and_l(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)),
    U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)), h23)
  +f3_23 = ip.u32_cmp_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c),
    ip.and_r(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)),
      U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)), h23))
  +f0_23 = ip.u32_cmp_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c),
    ip.and_l(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)), a23))
  +f2_23 = ip.u32_cmp_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c),
    ip.and_r(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)), a23))
  ip.and_i(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)),
    U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c)),
    ip.and_i(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)),
      ip.u32_eq_of(Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c), Equal.trans(U32, Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c), f0_23, f0_12)),
      ip.u32_eq_of(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c), Equal.trans(U32, Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c), f2_23, f2_12))),
    ip.u32_eq_of(Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c), Equal.trans(U32, Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c), f3_23, f3_12)))

def ip.img_agree_go_refl(n: Nat, +c: U32, +m: Cr.Cir.Cells) -> {I.ImgOK.agree.go(n, c, m, m) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+j: ip.and_i(Hp.V.same(m, m, c), I.ImgOK.agree.go(j, U32.inc(c), m, m), ip.same_cell_refl(m, c), ip.img_agree_go_refl(j, U32.inc(c), m))

def ip.img_agree_tbl_refl(n: Nat, +c: U32, +m: Cr.Cir.Cells) -> {I.ImgOK.agree.tbl(n, c, m, m) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+j:
      ip.and_i(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m, c)) && U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)) && U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)),
        I.ImgOK.agree.tbl(j, U32.inc(c), m, m),
        ip.and_i(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m, c)) && U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)), U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)),
          ip.and_i(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m, c)), U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)), ip.u32_eq_refl(Hp.Fd(1n, m, c)), ip.u32_eq_refl(Hp.Fd(2n, m, c))),
          ip.u32_eq_refl(Hp.Fd(3n, m, c))),
        ip.img_agree_tbl_refl(j, U32.inc(c), m))

def ip.img_agree_refl(+x: Hp.Cx, +m: Cr.Cir.Cells) -> {I.ImgOK.agree(x, m, m) == True{} : Bool}:
  ip.or_r(U32.is_lt(Hp.Cx.im(x), 307),
    I.ImgOK.agree.go(282n, 1, m, m) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m) &&
      I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m),
    ip.and_i(I.ImgOK.agree.go(282n, 1, m, m) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m),
      I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m),
      ip.and_i(I.ImgOK.agree.go(282n, 1, m, m), I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m),
        ip.img_agree_go_refl(282n, 1, m), ip.img_agree_tbl_refl(25n, Mc.I.table(), m)),
      ip.img_agree_go_refl(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m)))

def ip.img_agree_go_trans(n: Nat, +c: U32, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells,
  +h1: {I.ImgOK.agree.go(n, c, m1, m2) == True{} : Bool}, +h2: {I.ImgOK.agree.go(n, c, m2, m3) == True{} : Bool}) ->
  {I.ImgOK.agree.go(n, c, m1, m3) == True{} : Bool}:
  match n h1 h2:
    case 0n _ _: {==}
    case 1n+j h1 h2:
      ip.and_i(Hp.V.same(m1, m3, c), I.ImgOK.agree.go(j, U32.inc(c), m1, m3),
        ip.same_cell_trans(m1, m2, m3, c, ip.and_l(Hp.V.same(m1, m2, c), I.ImgOK.agree.go(j, U32.inc(c), m1, m2), h1),
          ip.and_l(Hp.V.same(m2, m3, c), I.ImgOK.agree.go(j, U32.inc(c), m2, m3), h2)),
        ip.img_agree_go_trans(j, U32.inc(c), m1, m2, m3,
          ip.and_r(Hp.V.same(m1, m2, c), I.ImgOK.agree.go(j, U32.inc(c), m1, m2), h1),
          ip.and_r(Hp.V.same(m2, m3, c), I.ImgOK.agree.go(j, U32.inc(c), m2, m3), h2)))

def ip.img_agree_tbl_trans(n: Nat, +c: U32, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells,
  +h1: {I.ImgOK.agree.tbl(n, c, m1, m2) == True{} : Bool}, +h2: {I.ImgOK.agree.tbl(n, c, m2, m3) == True{} : Bool}) ->
  {I.ImgOK.agree.tbl(n, c, m1, m3) == True{} : Bool}:
  match n h1 h2:
    case 0n _ _: {==}
    case 1n+j h1 h2:
      +a1 = ip.and_l(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)) && U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)),
        I.ImgOK.agree.tbl(j, U32.inc(c), m1, m2), h1)
      +b1 = ip.and_l(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)), U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), a1)
      +e1_12 = ip.u32_cmp_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c), ip.and_l(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)), b1))
      +e2_12 = ip.u32_cmp_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c), ip.and_r(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)), b1))
      +e3_12 = ip.u32_cmp_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c), ip.and_r(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)), U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), a1))
      +a2 = ip.and_l(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)) && U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)),
        I.ImgOK.agree.tbl(j, U32.inc(c), m2, m3), h2)
      +b2 = ip.and_l(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)), U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)), a2)
      +e1_23 = ip.u32_cmp_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c), ip.and_l(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)), b2))
      +e2_23 = ip.u32_cmp_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c), ip.and_r(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)), b2))
      +e3_23 = ip.u32_cmp_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c), ip.and_r(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)), U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)), a2))
      ip.and_i(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)) && U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c)),
        I.ImgOK.agree.tbl(j, U32.inc(c), m1, m3),
        ip.and_i(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)), U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c)),
          ip.and_i(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m1, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)),
            ip.u32_eq_of(Hp.Fd(1n, m3, c), Hp.Fd(1n, m1, c), Equal.trans(U32, Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c), e1_23, e1_12)),
            ip.u32_eq_of(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c), Equal.trans(U32, Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c), e2_23, e2_12))),
          ip.u32_eq_of(Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c), Equal.trans(U32, Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c), e3_23, e3_12))),
        ip.img_agree_tbl_trans(j, U32.inc(c), m1, m2, m3,
          ip.and_r(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)) && U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)),
            I.ImgOK.agree.tbl(j, U32.inc(c), m1, m2), h1),
          ip.and_r(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)) && U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)),
            I.ImgOK.agree.tbl(j, U32.inc(c), m2, m3), h2)))

def ip.img_agree_trans(+x: Hp.Cx, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells,
  +h1: {I.ImgOK.agree(x, m1, m2) == True{} : Bool}, +h2: {I.ImgOK.agree(x, m2, m3) == True{} : Bool}) ->
  {I.ImgOK.agree(x, m1, m3) == True{} : Bool}:
  K.bool.case(U32.is_lt(Hp.Cx.im(x), 307), {I.ImgOK.agree(x, m1, m3) == True{} : Bool},
    +hlt => ip.or_l(U32.is_lt(Hp.Cx.im(x), 307),
      I.ImgOK.agree.go(282n, 1, m1, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m3) &&
        I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m3), hlt),
    +hge =>
      +a1 : {I.ImgOK.agree.go(282n, 1, m1, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2) &&
        I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m2) == True{} : Bool} =
        (%hge : {Bool.or(_, I.ImgOK.agree.go(282n, 1, m1, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2) &&
          I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m2)) == True{} : Bool}; h1)
      +a2 : {I.ImgOK.agree.go(282n, 1, m2, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3) &&
        I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m2, m3) == True{} : Bool} =
        (%hge : {Bool.or(_, I.ImgOK.agree.go(282n, 1, m2, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3) &&
          I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m2, m3)) == True{} : Bool}; h2)
      +g11 = ip.and_l(I.ImgOK.agree.go(282n, 1, m1, m2), I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2),
        ip.and_l(I.ImgOK.agree.go(282n, 1, m1, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2),
          I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m2), a1))
      +t11 = ip.and_r(I.ImgOK.agree.go(282n, 1, m1, m2), I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2),
        ip.and_l(I.ImgOK.agree.go(282n, 1, m1, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2),
          I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m2), a1))
      +b11 = ip.and_r(I.ImgOK.agree.go(282n, 1, m1, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2),
        I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m2), a1)
      +g22 = ip.and_l(I.ImgOK.agree.go(282n, 1, m2, m3), I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3),
        ip.and_l(I.ImgOK.agree.go(282n, 1, m2, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3),
          I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m2, m3), a2))
      +t22 = ip.and_r(I.ImgOK.agree.go(282n, 1, m2, m3), I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3),
        ip.and_l(I.ImgOK.agree.go(282n, 1, m2, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3),
          I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m2, m3), a2))
      +b22 = ip.and_r(I.ImgOK.agree.go(282n, 1, m2, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3),
        I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m2, m3), a2)
      ip.or_r(U32.is_lt(Hp.Cx.im(x), 307),
        I.ImgOK.agree.go(282n, 1, m1, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m3) &&
          I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m3),
        ip.and_i(I.ImgOK.agree.go(282n, 1, m1, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m3),
          I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m3),
          ip.and_i(I.ImgOK.agree.go(282n, 1, m1, m3), I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m3),
            ip.img_agree_go_trans(282n, 1, m1, m2, m3, g11, g22),
            ip.img_agree_tbl_trans(25n, Mc.I.table(), m1, m2, m3, t11, t22)),
          ip.img_agree_go_trans(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m2, m3, b11, b22))))

# Regs.kept & R.Same helpers
def ip.has_sub(xs: List<&2, Nat>, +ys: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{x, rest}: K.Has(ys, x) && ip.has_sub(rest, ys)

def ip.has_of_sub(xs: List<&2, Nat>, +ys: List<&2, Nat>, +r: Nat,
  +hs: {ip.has_sub(xs, ys) == True{} : Bool}, +hx: {K.Has(xs, r) == True{} : Bool}) ->
  {K.Has(ys, r) == True{} : Bool}:
  match xs:
    case Nil{}: K.bool.ff({K.Has(ys, r) == True{} : Bool}, hx)
    case Con{+x, +rest}:
      +hyx = ip.and_l(K.Has(ys, x), ip.has_sub(rest, ys), hs)
      +hsr = ip.and_r(K.Has(ys, x), ip.has_sub(rest, ys), hs)
      K.bool.case(Nat.is_eq(x, r), {K.Has(ys, r) == True{} : Bool},
        +heq => (%ip.nat_eq_ok(x, r, heq) : {K.Has(ys, _) == True{} : Bool}; hyx),
        +hne => ip.has_of_sub(rest, ys, r, hsr, (%hne : {Bool.or(_, K.Has(rest, r)) == True{} : Bool}; hx)))

def ip.has_sub_cons_r(xs: List<&2, Nat>, +y: Nat, +ys: List<&2, Nat>,
  +h: {ip.has_sub(xs, ys) == True{} : Bool}) -> {ip.has_sub(xs, Con{y, ys}) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case Con{+x, +rest}:
      ip.and_i(K.Has(Con{y, ys}, x), ip.has_sub(rest, Con{y, ys}),
        ip.or_r(Nat.is_eq(y, x), K.Has(ys, x), ip.and_l(K.Has(ys, x), ip.has_sub(rest, ys), h)),
        ip.has_sub_cons_r(rest, y, ys, ip.and_r(K.Has(ys, x), ip.has_sub(rest, ys), h)))

def ip.has_sub_refl(xs: List<&2, Nat>) -> {ip.has_sub(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case Con{+x, +rest}:
      ip.and_i(K.Has(Con{x, rest}, x), ip.has_sub(rest, Con{x, rest}),
        ip.or_l(Nat.is_eq(x, x), K.Has(rest, x), ip.nat_eq_refl(x)),
        ip.has_sub_cons_r(rest, x, rest, ip.has_sub_refl(rest)))

def ip.regs_kept_refl(rs: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat) ->
  {Lg.Regs.kept(rs, rs, ws, i) == True{} : Bool}:
  match rs:
    case Nil{}: {==}
    case Con{+x, +rest}:
      ip.and_i(K.Has(ws, i) || U32.is_eq(x, x), Lg.Regs.kept(rest, rest, ws, 1n+i),
        ip.or_r(K.Has(ws, i), U32.is_eq(x, x), ip.u32_eq_refl(x)),
        ip.regs_kept_refl(rest, ws, 1n+i))

def ip.regs_kept_get(rs: List<&2, U32>, rs2: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat, r: Nat,
  +hk: {Lg.Regs.kept(rs, rs2, ws, i) == True{} : Bool},
  +hw: {K.Has(ws, Nat.add(i, r)) == False{} : Bool}) ->
  {List.get(&2, U32, rs2, r) == List.get(&2, U32, rs, r) : Maybe<&2, U32>}:
  match rs rs2 r:
    case Nil{} Nil{} _: {==}
    case Nil{} Con{_, _} _: K.bool.ff({List.get(&2, U32, rs2, r) == None{} : Maybe<&2, U32>}, hk)
    case Con{_, _} Nil{} _: K.bool.ff({None{} == List.get(&2, U32, rs, r) : Maybe<&2, U32>}, hk)
    case Con{+x, +xr} Con{+y, +yr} 0n:
      +hxy = ip.and_l(K.Has(ws, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws, 1n+i), hk)
      +hw0 : {K.Has(ws, i) == False{} : Bool} = (%N.add_zero(i) : {K.Has(ws, _) == False{} : Bool}; hw)
      +eq = {(%hw0 : {Bool.or(_, U32.is_eq(x, y)) == True{} : Bool}; hxy) : {U32.is_eq(x, y) == True{} : Bool}}
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, y, x, Equal.sym(U32, x, y, ip.u32_cmp_eq(x, y, eq)))
    case Con{+x, +xr} Con{+y, +yr} 1n++rp:
      +hrest = ip.and_r(K.Has(ws, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws, 1n+i), hk)
      +hw1 : {K.Has(ws, Nat.add(1n+i, rp)) == False{} : Bool} =
        (%N.add_succ_r(i, rp) : {K.Has(ws, _) == False{} : Bool}; hw)
      ip.regs_kept_get(xr, yr, ws, 1n+i, rp, hrest, hw1)

def ip.regs_kept_len(rs: List<&2, U32>, rs2: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat,
  +hk: {Lg.Regs.kept(rs, rs2, ws, i) == True{} : Bool}) ->
  {List.length(&2, U32, rs2) == List.length(&2, U32, rs) : Nat}:
  match rs rs2:
    case Nil{} Nil{}: {==}
    case Nil{} Con{_, _}: K.bool.ff({List.length(&2, U32, rs2) == 0n : Nat}, hk)
    case Con{_, _} Nil{}: K.bool.ff({0n == List.length(&2, U32, rs) : Nat}, hk)
    case Con{+x, +xr} Con{+y, +yr}:
      +hrest = ip.and_r(K.Has(ws, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws, 1n+i), hk)
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, yr), List.length(&2, U32, xr), ip.regs_kept_len(xr, yr, ws, 1n+i, hrest))

def ip.regs_kept_set(rs: List<&2, U32>, r: Nat, +v: U32, +ws: List<&2, Nat>, +i: Nat,
  +hw: {K.Has(ws, Nat.add(i, r)) == True{} : Bool}) ->
  {Lg.Regs.kept(rs, List.set(&2, U32, rs, r, v), ws, i) == True{} : Bool}:
  match rs r:
    case Nil{} _: {==}
    case Con{+x, +rest} 0n:
      +hw0 : {K.Has(ws, i) == True{} : Bool} = (%N.add_zero(i) : {K.Has(ws, _) == True{} : Bool}; hw)
      ip.and_i(K.Has(ws, i) || U32.is_eq(x, v), Lg.Regs.kept(rest, rest, ws, 1n+i),
        ip.or_l(K.Has(ws, i), U32.is_eq(x, v), hw0), ip.regs_kept_refl(rest, ws, 1n+i))
    case Con{+x, +rest} 1n++rp:
      +hw1 : {K.Has(ws, Nat.add(1n+i, rp)) == True{} : Bool} =
        (%N.add_succ_r(i, rp) : {K.Has(ws, _) == True{} : Bool}; hw)
      ip.and_i(K.Has(ws, i) || U32.is_eq(x, x), Lg.Regs.kept(rest, List.set(&2, U32, rest, rp, v), ws, 1n+i),
        ip.or_r(K.Has(ws, i), U32.is_eq(x, x), ip.u32_eq_refl(x)),
        ip.regs_kept_set(rest, rp, v, ws, 1n+i, hw1))

def ip.regs_kept_trans(r1: List<&2, U32>, r2: List<&2, U32>, r3: List<&2, U32>,
  +w1: List<&2, Nat>, +w2: List<&2, Nat>, +w3: List<&2, Nat>, +i: Nat,
  +hs1: {ip.has_sub(w1, w3) == True{} : Bool}, +hs2: {ip.has_sub(w2, w3) == True{} : Bool},
  +hk1: {Lg.Regs.kept(r1, r2, w1, i) == True{} : Bool}, +hk2: {Lg.Regs.kept(r2, r3, w2, i) == True{} : Bool}) ->
  {Lg.Regs.kept(r1, r3, w3, i) == True{} : Bool}:
  match r1 r2 r3:
    case Nil{} Nil{} Nil{}: {==}
    case Con{+x, +xr} Con{+y, +yr} Con{+z, +zr}:
      +h1a = ip.and_l(K.Has(w1, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, w1, 1n+i), hk1)
      +h1r = ip.and_r(K.Has(w1, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, w1, 1n+i), hk1)
      +h2a = ip.and_l(K.Has(w2, i) || U32.is_eq(y, z), Lg.Regs.kept(yr, zr, w2, 1n+i), hk2)
      +h2r = ip.and_r(K.Has(w2, i) || U32.is_eq(y, z), Lg.Regs.kept(yr, zr, w2, 1n+i), hk2)
      +hhd = K.bool.case(K.Has(w1, i), {K.Has(w3, i) || U32.is_eq(x, z) == True{} : Bool},
        +hw1 => ip.or_l(K.Has(w3, i), U32.is_eq(x, z), ip.has_of_sub(w1, w3, i, hs1, hw1)),
        +hn1 =>
          +exy = ip.u32_cmp_eq(x, y, (%hn1 : {Bool.or(_, U32.is_eq(x, y)) == True{} : Bool}; h1a))
          K.bool.case(K.Has(w2, i), {K.Has(w3, i) || U32.is_eq(x, z) == True{} : Bool},
            +hw2 => ip.or_l(K.Has(w3, i), U32.is_eq(x, z), ip.has_of_sub(w2, w3, i, hs2, hw2)),
            +hn2 =>
              +eyz = ip.u32_cmp_eq(y, z, (%hn2 : {Bool.or(_, U32.is_eq(y, z)) == True{} : Bool}; h2a))
              ip.or_r(K.Has(w3, i), U32.is_eq(x, z), ip.u32_eq_of(x, z, Equal.trans(U32, x, y, z, exy, eyz)))))
      ip.and_i(K.Has(w3, i) || U32.is_eq(x, z), Lg.Regs.kept(xr, zr, w3, 1n+i), hhd,
        ip.regs_kept_trans(xr, yr, zr, w1, w2, w3, 1n+i, hs1, hs2, h1r, h2r))
    case Nil{} Con{_, _} _: K.bool.ff({Lg.Regs.kept(Nil{}, r3, w3, i) == True{} : Bool}, hk1)
    case Con{_, _} Nil{} _: K.bool.ff({Lg.Regs.kept(r1, r3, w3, i) == True{} : Bool}, hk1)
    case Nil{} Nil{} Con{_, _}: K.bool.ff({Lg.Regs.kept(Nil{}, r3, w3, i) == True{} : Bool}, hk2)
    case Con{_, _} Con{_, _} Nil{}: K.bool.ff({Lg.Regs.kept(r1, Nil{}, w3, i) == True{} : Bool}, hk2)

def ip.same_mk(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>,
  +hk: {Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) == True{} : Bool},
  +el: {Lg.St.limit(st2) == Lg.St.limit(st) : U32},
  +ei: {Lg.St.input(st2) == Lg.St.input(st) : List<&2, Word(8n)>},
  +ef: {Lg.St.first(st2) == Lg.St.first(st) : U32},
  +em: {Lg.St.image(st2) == Lg.St.image(st) : U32},
  +en: {Lg.St.outn(st2) == Lg.St.outn(st) : U32},
  +eo: {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>}) -> {R.Same(st, st2, ws) == True{} : Bool}:
  +a1 = ip.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n), U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)),
    hk, ip.u32_eq_of(Lg.St.limit(st2), Lg.St.limit(st), el))
  +a2 = ip.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)),
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)), a1,
    (%ei : {Sd.Name.is_eq(Lg.St.input(st2), _) == True{} : Bool}; ip.name_eq_refl(Lg.St.input(st2))))
  +a3 = ip.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)),
    U32.is_eq(Lg.St.first(st2), Lg.St.first(st)), a2, ip.u32_eq_of(Lg.St.first(st2), Lg.St.first(st), ef))
  +a4 = ip.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)),
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)), a3, ip.u32_eq_of(Lg.St.image(st2), Lg.St.image(st), em))
  +a5 = ip.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)),
    U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)), a4, ip.u32_eq_of(Lg.St.outn(st2), Lg.St.outn(st), en))
  ip.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)) && U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)),
    Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st)), a5,
    (%eo : {Sd.Name.is_eq(Lg.St.out(st2), _) == True{} : Bool}; ip.name_eq_refl(Lg.St.out(st2))))

def ip.same_elim(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>, -G: Type,
  +hs: {R.Same(st, st2, ws) == True{} : Bool},
  k: @+hk:{Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) == True{} : Bool} ->
     @+el:{Lg.St.limit(st2) == Lg.St.limit(st) : U32} ->
     @+ei:{Lg.St.input(st2) == Lg.St.input(st) : List<&2, Word(8n)>} ->
     @+ef:{Lg.St.first(st2) == Lg.St.first(st) : U32} ->
     @+em:{Lg.St.image(st2) == Lg.St.image(st) : U32} ->
     @+en:{Lg.St.outn(st2) == Lg.St.outn(st) : U32} ->
     @+eo:{Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} -> G) -> G:
  +a5 = ip.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)) && U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)),
    Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st)), hs)
  +eo = ip.name_eq_ok(Lg.St.out(st2), Lg.St.out(st),
    ip.and_r(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
      Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) &&
      U32.is_eq(Lg.St.image(st2), Lg.St.image(st)) && U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)),
      Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st)), hs))
  +a4 = ip.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)), U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)), a5)
  +en = ip.u32_cmp_eq(Lg.St.outn(st2), Lg.St.outn(st),
    ip.and_r(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
      Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) &&
      U32.is_eq(Lg.St.image(st2), Lg.St.image(st)), U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)), a5))
  +a3 = ip.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)),
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)), a4)
  +em = ip.u32_cmp_eq(Lg.St.image(st2), Lg.St.image(st),
    ip.and_r(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
      Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)),
      U32.is_eq(Lg.St.image(st2), Lg.St.image(st)), a4))
  +a2 = ip.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)), U32.is_eq(Lg.St.first(st2), Lg.St.first(st)), a3)
  +ef = ip.u32_cmp_eq(Lg.St.first(st2), Lg.St.first(st),
    ip.and_r(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
      Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)), U32.is_eq(Lg.St.first(st2), Lg.St.first(st)), a3))
  +a1 = ip.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)),
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)), a2)
  +ei = ip.name_eq_ok(Lg.St.input(st2), Lg.St.input(st),
    ip.and_r(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)),
      Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)), a2))
  +hk = ip.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n), U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)), a1)
  +el = ip.u32_cmp_eq(Lg.St.limit(st2), Lg.St.limit(st),
    ip.and_r(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n), U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)), a1))
  k(hk, el, ei, ef, em, en, eo)

def ip.same_refl(+st: Cr.Cir.State, +ws: List<&2, Nat>) -> {R.Same(st, st, ws) == True{} : Bool}:
  ip.same_mk(st, st, ws, ip.regs_kept_refl(Lg.St.regs(st), ws, 0n), {==}, {==}, {==}, {==}, {==}, {==})

def ip.same_set(st: Cr.Cir.State, +r: Nat, +v: U32, +ws: List<&2, Nat>,
  +hw: {K.Has(ws, r) == True{} : Bool}) -> {R.Same(st, Lg.St.set(st, r, v), ws) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cl, fr, nx, fi, im, pg, lm, in0, ou, on}
      ip.same_mk(s0, Lg.St.set(s0, r, v), ws, ip.regs_kept_set(regs, r, v, ws, 0n, hw), {==}, {==}, {==}, {==}, {==}, {==})

def ip.reg_eq_get(st: Cr.Cir.State, +r: Nat) -> {Lg.Reg(st, r) == List.get(&2, U32, Lg.St.regs(st), r) : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}: {==}

def ip.same_reg(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>, +r: Nat,
  +hs: {R.Same(st, st2, ws) == True{} : Bool}, +hw: {K.Has(ws, r) == False{} : Bool}) ->
  {Lg.Reg(st2, r) == Lg.Reg(st, r) : Maybe<&2, U32>}:
  ip.same_elim(st, st2, ws, {Lg.Reg(st2, r) == Lg.Reg(st, r) : Maybe<&2, U32>}, hs,
    +hk => +_ => +_ => +_ => +_ => +_ => +_ =>
      Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, r), List.get(&2, U32, Lg.St.regs(st2), r), Lg.Reg(st, r),
        ip.reg_eq_get(st2, r),
        Equal.trans(Maybe<&2, U32>, List.get(&2, U32, Lg.St.regs(st2), r), List.get(&2, U32, Lg.St.regs(st), r), Lg.Reg(st, r),
          ip.regs_kept_get(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n, r, hk, hw),
          Equal.sym(Maybe<&2, U32>, Lg.Reg(st, r), List.get(&2, U32, Lg.St.regs(st), r), ip.reg_eq_get(st, r)))))

def ip.same_nregs(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>,
  +hs: {R.Same(st, st2, ws) == True{} : Bool}) -> {Lg.St.nregs(st2) == Lg.St.nregs(st) : Nat}:
  ip.same_elim(st, st2, ws, {Lg.St.nregs(st2) == Lg.St.nregs(st) : Nat}, hs,
    +hk => +_ => +_ => +_ => +_ => +_ => +_ => ip.regs_kept_len(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n, hk))

def ip.same_trans(+st1: Cr.Cir.State, +st2: Cr.Cir.State, +st3: Cr.Cir.State,
  +w1: List<&2, Nat>, +w2: List<&2, Nat>, +w3: List<&2, Nat>,
  +hs1: {ip.has_sub(w1, w3) == True{} : Bool}, +hs2: {ip.has_sub(w2, w3) == True{} : Bool},
  +h1: {R.Same(st1, st2, w1) == True{} : Bool}, +h2: {R.Same(st2, st3, w2) == True{} : Bool}) ->
  {R.Same(st1, st3, w3) == True{} : Bool}:
  ip.same_elim(st1, st2, w1, {R.Same(st1, st3, w3) == True{} : Bool}, h1,
    +hk1 => +el1 => +ei1 => +ef1 => +em1 => +en1 => +eo1 =>
      ip.same_elim(st2, st3, w2, {R.Same(st1, st3, w3) == True{} : Bool}, h2,
        +hk2 => +el2 => +ei2 => +ef2 => +em2 => +en2 => +eo2 =>
          ip.same_mk(st1, st3, w3,
            ip.regs_kept_trans(Lg.St.regs(st1), Lg.St.regs(st2), Lg.St.regs(st3), w1, w2, w3, 0n, hs1, hs2, hk1, hk2),
            Equal.trans(U32, Lg.St.limit(st3), Lg.St.limit(st2), Lg.St.limit(st1), el2, el1),
            Equal.trans(List<&2, Word(8n)>, Lg.St.input(st3), Lg.St.input(st2), Lg.St.input(st1), ei2, ei1),
            Equal.trans(U32, Lg.St.first(st3), Lg.St.first(st2), Lg.St.first(st1), ef2, ef1),
            Equal.trans(U32, Lg.St.image(st3), Lg.St.image(st2), Lg.St.image(st1), em2, em1),
            Equal.trans(U32, Lg.St.outn(st3), Lg.St.outn(st2), Lg.St.outn(st1), en2, en1),
            Equal.trans(List<&2, Word(8n)>, Lg.St.out(st3), Lg.St.out(st2), Lg.St.out(st1), eo2, eo1))))

def ip.same_sub(+st1: Cr.Cir.State, +st2: Cr.Cir.State, +w1: List<&2, Nat>, +w2: List<&2, Nat>,
  +hs: {ip.has_sub(w1, w2) == True{} : Bool}, +h: {R.Same(st1, st2, w1) == True{} : Bool}) ->
  {R.Same(st1, st2, w2) == True{} : Bool}:
  ip.same_trans(st1, st2, st2, w1, [], w2, hs, {==}, h, ip.same_refl(st2, []))

# HSt projections
def ip.hst_regs(+crg: List<&2, U32>, st: Cr.Cir.State) -> {Lg.St.regs(HSt(crg, st)) == crg : List<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}: {==}

def ip.hst_set(+crg: List<&2, U32>, st: Cr.Cir.State, +r: Nat, +v: U32) ->
  {HSt(crg, Lg.St.set(st, r, v)) == HSt(crg, st) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}: {==}

def ip.hst_lim(+crg: List<&2, U32>, st: Cr.Cir.State) -> {Lg.Lim(HSt(crg, st)) == Lg.Lim(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}: {==}

def ip.hst_cells(+crg: List<&2, U32>, st: Cr.Cir.State) -> {Lg.St.cells(HSt(crg, st)) == Lg.St.cells(st) : Cr.Cir.Cells}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}: {==}

def ip.hst_next(+crg: List<&2, U32>, st: Cr.Cir.State) -> {Lg.St.next(HSt(crg, st)) == Lg.St.next(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}: {==}

def ip.hst_free(+crg: List<&2, U32>, st: Cr.Cir.State) -> {Lg.St.free(HSt(crg, st)) == Lg.St.free(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}: {==}

def ip.hst_first(+crg: List<&2, U32>, st: Cr.Cir.State) -> {Lg.St.first(HSt(crg, st)) == Lg.St.first(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}: {==}

def ip.hst_image(+crg: List<&2, U32>, st: Cr.Cir.State) -> {Lg.St.image(HSt(crg, st)) == Lg.St.image(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}: {==}

def ip.hst_stat(+crg: List<&2, U32>, st: Cr.Cir.State) -> {R.Stat(HSt(crg, st)) == R.Stat(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}: {==}

def ip.stat_set(st: Cr.Cir.State, +r: Nat, +v: U32) -> {R.Stat(Lg.St.set(st, r, v)) == R.Stat(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}: {==}

def ip.alloc_cell_hst(+crg: List<&2, U32>, st: Cr.Cir.State) ->
  {R.Alloc.cell(HSt(crg, st)) == R.Alloc.cell(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}: {==}

def ip.node_ok_set(+x: Hp.Cx, st2: Cr.Cir.State, +r: Nat, +v: U32, +n: U32, +ps: List<&2, Hp.Rt>, +t: Bk.Term) ->
  {R.Node.ok(x, Lg.St.set(st2, r, v), n, ps, t) == R.Node.ok(x, st2, n, ps, t) : Bool}:
  match st2:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}: {==}

# Unpacking Hp.H and Hp.Fix
def ip.h_room(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hh: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Room(x, st, L) == True{} : Bool}:
  +a5 = ip.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), hh)
  +a4 = ip.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), a5)
  +a3 = ip.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st), Hp.Frs(fs, x, st), a4)
  +a2 = ip.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L), Hp.Rts(rs, x, st), a3)
  +a1 = ip.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs), Hp.Clo(x, st, L), a2)
  ip.and_l(Hp.Room(x, st, L), Hp.Cnt(Lg.St.cells(st), L, rs), a1)

def ip.h_clo(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hh: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Clo(x, st, L) == True{} : Bool}:
  +a5 = ip.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), hh)
  +a4 = ip.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), a5)
  +a3 = ip.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st), Hp.Frs(fs, x, st), a4)
  +a2 = ip.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L), Hp.Rts(rs, x, st), a3)
  ip.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs), Hp.Clo(x, st, L), a2)

def ip.h_rts(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hh: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Rts(rs, x, st) == True{} : Bool}:
  +a5 = ip.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), hh)
  +a4 = ip.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), a5)
  +a3 = ip.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st), Hp.Frs(fs, x, st), a4)
  ip.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L), Hp.Rts(rs, x, st), a3)

def ip.room_part(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hr: {Hp.Room(x, st, L) == True{} : Bool}) -> {Hp.Part(x, st, L) == True{} : Bool}:
  ip.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hr)

def ip.room_fix(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hr: {Hp.Room(x, st, L) == True{} : Bool}) -> {Hp.Fix(x, st) == True{} : Bool}:
  ip.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hr)

def ip.fix_elim(+x: Hp.Cx, +st: Cr.Cir.State, -G: Type, +hf: {Hp.Fix(x, st) == True{} : Bool},
  k: @+himg:{Hp.ImgOK(x, Lg.St.cells(st)) == True{} : Bool} ->
     @+eim:{Hp.Cx.im(x) == Lg.St.image(st) : U32} ->
     @+efi:{Hp.Cx.fi(x) == Lg.St.first(st) : U32} ->
     @+himfi:{U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool} ->
     @+hfinx:{U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool} ->
     @+hnxle:{U32.is_le(Lg.St.next(st), 268435456) == True{} : Bool} ->
     @+hnr:{Lg.St.nregs(st) == Mc.Mach.regs() : Nat} -> G) -> G:
  +f8 = ip.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)),
    U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), hf)
  +f7 = ip.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)), Hp.V.no_out(Lg.St.out(st)), f8)
  +f6 = ip.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), U32.is_zero(Lg.St.outn(st)), f7)
  +hnr = ip.nat_eq_ok(Lg.St.nregs(st), Mc.Mach.regs(),
    ip.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
      U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456),
      Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), f6))
  +f5 = ip.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456),
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), f6)
  +hnxle = ip.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_le(Lg.St.next(st), 268435456), f5)
  +f4 = ip.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_le(Lg.St.next(st), 268435456), f5)
  +hfinx = ip.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), f4)
  +f3 = ip.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), f4)
  +himfi = ip.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)),
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), f3)
  +f2 = ip.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)),
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), f3)
  +efi = ip.u32_cmp_eq(Hp.Cx.fi(x), Lg.St.first(st),
    ip.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), f2))
  +f1 = ip.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), f2)
  +eim = ip.u32_cmp_eq(Hp.Cx.im(x), Lg.St.image(st), ip.and_r(Hp.ImgOK(x, Lg.St.cells(st)), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), f1))
  +himg = ip.and_l(Hp.ImgOK(x, Lg.St.cells(st)), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), f1)
  k(himg, eim, efi, himfi, hfinx, hnxle, hnr)

def ip.alloc_post_mk(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +L: List<&2, U32>, +L2: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +ws: List<&2, Nat>, +cap: Nat,
  +hh: {FHeap(x, crg, st2, L2, rs, fs, chs) == True{} : Bool},
  +hsm: {R.Same(st, st2, ws) == True{} : Bool},
  +hlen: {Nat.is_le(List.length(&2, U32, L2), cap) == True{} : Bool},
  +hhw: {R.Hw(st, st2, Hp.Cx.fi(x), cap) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool},
  +him: {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}) ->
  {AllocPost(x, crg, st, st2, L, L2, rs, fs, chs, ws, cap) == True{} : Bool}:
  ip.and_i(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Same(st, st2, ws) &&
    Nat.is_le(List.length(&2, U32, L2), cap) && R.Hw(st, st2, Hp.Cx.fi(x), cap) && Nat.is_le(R.Stat(st2), R.Stat(st)),
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)),
  ip.and_i(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Same(st, st2, ws) &&
    Nat.is_le(List.length(&2, U32, L2), cap) && R.Hw(st, st2, Hp.Cx.fi(x), cap), Nat.is_le(R.Stat(st2), R.Stat(st)),
  ip.and_i(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Same(st, st2, ws) && Nat.is_le(List.length(&2, U32, L2), cap),
    R.Hw(st, st2, Hp.Cx.fi(x), cap),
  ip.and_i(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Same(st, st2, ws), Nat.is_le(List.length(&2, U32, L2), cap),
  ip.and_i(FHeap(x, crg, st2, L2, rs, fs, chs), R.Same(st, st2, ws), hh, hsm), hlen), hhw), hst), him)

def ip.alloc_post_elim(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +L: List<&2, U32>, +L2: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +ws: List<&2, Nat>, +cap: Nat, -G: Type,
  +hp: {AllocPost(x, crg, st, st2, L, L2, rs, fs, chs, ws, cap) == True{} : Bool},
  k: @+hh:{FHeap(x, crg, st2, L2, rs, fs, chs) == True{} : Bool} ->
     @+hsm:{R.Same(st, st2, ws) == True{} : Bool} ->
     @+hlen:{Nat.is_le(List.length(&2, U32, L2), cap) == True{} : Bool} ->
     @+hhw:{R.Hw(st, st2, Hp.Cx.fi(x), cap) == True{} : Bool} ->
     @+hst:{Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool} ->
     @+him:{I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} -> G) -> G:
  +h5 = ip.and_l(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Same(st, st2, ws) &&
    Nat.is_le(List.length(&2, U32, L2), cap) && R.Hw(st, st2, Hp.Cx.fi(x), cap) && Nat.is_le(R.Stat(st2), R.Stat(st)),
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)), hp)
  +him = ip.and_r(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Same(st, st2, ws) &&
    Nat.is_le(List.length(&2, U32, L2), cap) && R.Hw(st, st2, Hp.Cx.fi(x), cap) && Nat.is_le(R.Stat(st2), R.Stat(st)),
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)), hp)
  +h4 = ip.and_l(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Same(st, st2, ws) &&
    Nat.is_le(List.length(&2, U32, L2), cap) && R.Hw(st, st2, Hp.Cx.fi(x), cap), Nat.is_le(R.Stat(st2), R.Stat(st)), h5)
  +hst = ip.and_r(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Same(st, st2, ws) &&
    Nat.is_le(List.length(&2, U32, L2), cap) && R.Hw(st, st2, Hp.Cx.fi(x), cap), Nat.is_le(R.Stat(st2), R.Stat(st)), h5)
  +h3 = ip.and_l(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Same(st, st2, ws) && Nat.is_le(List.length(&2, U32, L2), cap),
    R.Hw(st, st2, Hp.Cx.fi(x), cap), h4)
  +hhw = ip.and_r(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Same(st, st2, ws) && Nat.is_le(List.length(&2, U32, L2), cap),
    R.Hw(st, st2, Hp.Cx.fi(x), cap), h4)
  +h2 = ip.and_l(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Same(st, st2, ws), Nat.is_le(List.length(&2, U32, L2), cap), h3)
  +hlen = ip.and_r(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Same(st, st2, ws), Nat.is_le(List.length(&2, U32, L2), cap), h3)
  +hh = ip.and_l(FHeap(x, crg, st2, L2, rs, fs, chs), R.Same(st, st2, ws), h2)
  +hsm = ip.and_r(FHeap(x, crg, st2, L2, rs, fs, chs), R.Same(st, st2, ws), h2)
  k(hh, hsm, hlen, hhw, hst, him)

def ip.hw_of_eq(+st: Cr.Cir.State, +st2: Cr.Cir.State, +fi: U32, +cap: Nat,
  +enx: {Lg.St.next(st2) == Lg.St.next(st) : U32}) -> {R.Hw(st, st2, fi, cap) == True{} : Bool}:
  %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st), enx) :
    {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(fi), cap))) == True{} : Bool}
  ip.nat_le_max_l(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(fi), cap))

def ip.hw_trans(+st: Cr.Cir.State, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +fi: U32,
  +c1: Nat, +c2: Nat, +c3: Nat,
  +h1: {R.Hw(st, st1, fi, c1) == True{} : Bool},
  +h2: {R.Hw(st1, st2, fi, c2) == True{} : Bool},
  +hl1: {Nat.is_le(c1, c3) == True{} : Bool},
  +hl2: {Nat.is_le(c2, c3) == True{} : Bool}) -> {R.Hw(st, st2, fi, c3) == True{} : Bool}:
  +M = Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(fi), c3))
  +hm1 = ip.nat_le_trans(U32.to_nat(Lg.St.next(st1)),
    Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(fi), c1)), M, h1,
    ip.nat_max_le(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(fi), c1), M,
      ip.nat_le_max_l(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(fi), c3)),
      ip.nat_le_trans(Nat.add(U32.to_nat(fi), c1), Nat.add(U32.to_nat(fi), c3), M,
        ip.nat_add_mono(U32.to_nat(fi), U32.to_nat(fi), c1, c3, ip.nat_le_refl(U32.to_nat(fi)), hl1),
        ip.nat_le_max_r(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(fi), c3)))))
  +hm2 = ip.nat_le_trans(Nat.add(U32.to_nat(fi), c2), Nat.add(U32.to_nat(fi), c3), M,
    ip.nat_add_mono(U32.to_nat(fi), U32.to_nat(fi), c2, c3, ip.nat_le_refl(U32.to_nat(fi)), hl2),
    ip.nat_le_max_r(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(fi), c3)))
  ip.nat_le_trans(U32.to_nat(Lg.St.next(st2)),
    Nat.max(U32.to_nat(Lg.St.next(st1)), Nat.add(U32.to_nat(fi), c2)), M, h2,
    ip.nat_max_le(U32.to_nat(Lg.St.next(st1)), Nat.add(U32.to_nat(fi), c2), M, hm1, hm2))

def ip.alloc_post_trans(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +st1: Cr.Cir.State, +st2: Cr.Cir.State,
  +L: List<&2, U32>, +L1: List<&2, U32>, +L2: List<&2, U32>,
  +rs1: List<&2, Hp.Rt>, +rs2: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +w1: List<&2, Nat>, +w2: List<&2, Nat>, +w3: List<&2, Nat>, +c1: Nat, +c2: Nat, +c3: Nat,
  +hs1: {ip.has_sub(w1, w3) == True{} : Bool}, +hs2: {ip.has_sub(w2, w3) == True{} : Bool},
  +hl1: {Nat.is_le(c1, c3) == True{} : Bool}, +hl2: {Nat.is_le(c2, c3) == True{} : Bool},
  +hp1: {AllocPost(x, crg, st, st1, L, L1, rs1, fs, chs, w1, c1) == True{} : Bool},
  +hp2: {AllocPost(x, crg, st1, st2, L1, L2, rs2, fs, chs, w2, c2) == True{} : Bool}) ->
  {AllocPost(x, crg, st, st2, L, L2, rs2, fs, chs, w3, c3) == True{} : Bool}:
  ip.alloc_post_elim(x, crg, st, st1, L, L1, rs1, fs, chs, w1, c1,
    {AllocPost(x, crg, st, st2, L, L2, rs2, fs, chs, w3, c3) == True{} : Bool}, hp1,
    +_ => +hsm1 => +_ => +hhw1 => +hst1 => +him1 =>
      ip.alloc_post_elim(x, crg, st1, st2, L1, L2, rs2, fs, chs, w2, c2,
        {AllocPost(x, crg, st, st2, L, L2, rs2, fs, chs, w3, c3) == True{} : Bool}, hp2,
        +hh2 => +hsm2 => +hlen2 => +hhw2 => +hst2 => +him2 =>
          ip.alloc_post_mk(x, crg, st, st2, L, L2, rs2, fs, chs, w3, c3, hh2,
            ip.same_trans(st, st1, st2, w1, w2, w3, hs1, hs2, hsm1, hsm2),
            ip.nat_le_trans(List.length(&2, U32, L2), c2, c3, hlen2, hl2),
            ip.hw_trans(st, st1, st2, Hp.Cx.fi(x), c1, c2, c3, hhw1, hhw2, hl1, hl2),
            ip.nat_le_trans(R.Stat(st2), R.Stat(st1), R.Stat(st), hst2, hst1),
            ip.img_agree_trans(x, Lg.St.cells(st), Lg.St.cells(st1), Lg.St.cells(st2), him1, him2))))

def ip.dec_post_elim(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +L: List<&2, U32>, +L2: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +ws: List<&2, Nat>, -G: Type,
  +hp: {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, ws) == True{} : Bool},
  k: @+hh:{FHeap(x, crg, st2, L2, rs, fs, chs) == True{} : Bool} ->
     @+hag:{Hp.Agree(L2, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} ->
     @+hsm:{R.Same(st, st2, ws) == True{} : Bool} ->
     @+hsh:{R.Shrunk(L2, L) == True{} : Bool} ->
     @+hnx:{Lg.St.next(st2) == Lg.St.next(st) : U32} ->
     @+hst:{Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool} ->
     @+him:{I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} -> G) -> G:
  +h5 = ip.and_l(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, ws) && R.Shrunk(L2, L) &&
    U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)),
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)), hp)
  +him = ip.and_r(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, ws) && R.Shrunk(L2, L) &&
    U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)),
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)), hp)
  +h4 = ip.and_l(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, ws) && R.Shrunk(L2, L) &&
    U32.is_eq(Lg.St.next(st2), Lg.St.next(st)), Nat.is_le(R.Stat(st2), R.Stat(st)), h5)
  +hst = ip.and_r(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, ws) && R.Shrunk(L2, L) &&
    U32.is_eq(Lg.St.next(st2), Lg.St.next(st)), Nat.is_le(R.Stat(st2), R.Stat(st)), h5)
  +h3 = ip.and_l(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, ws) && R.Shrunk(L2, L),
    U32.is_eq(Lg.St.next(st2), Lg.St.next(st)), h4)
  +hnx = ip.u32_cmp_eq(Lg.St.next(st2), Lg.St.next(st),
    ip.and_r(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, ws) && R.Shrunk(L2, L),
      U32.is_eq(Lg.St.next(st2), Lg.St.next(st)), h4))
  +h2 = ip.and_l(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, ws), R.Shrunk(L2, L), h3)
  +hsh = ip.and_r(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, ws), R.Shrunk(L2, L), h3)
  +hh = ip.and_l(FHeap(x, crg, st2, L2, rs, fs, chs), R.Kept(st, st2, L2, ws), h2)
  +hk = ip.and_r(FHeap(x, crg, st2, L2, rs, fs, chs), R.Kept(st, st2, L2, ws), h2)
  +hag = ip.and_l(Hp.Agree(L2, Lg.St.cells(st), Lg.St.cells(st2)), R.Same(st, st2, ws), hk)
  +hsm = ip.and_r(Hp.Agree(L2, Lg.St.cells(st), Lg.St.cells(st2)), R.Same(st, st2, ws), hk)
  k(hh, hag, hsm, hsh, hnx, hst, him)

def ip.alloc_post_of_dec(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +L: List<&2, U32>, +L2: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +ws: List<&2, Nat>, +cap: Nat,
  +hcap: {Nat.is_le(List.length(&2, U32, L), cap) == True{} : Bool},
  +hd: {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, ws) == True{} : Bool}) ->
  {AllocPost(x, crg, st, st2, L, L2, rs, fs, chs, ws, cap) == True{} : Bool}:
  ip.dec_post_elim(x, crg, st, st2, L, L2, rs, fs, chs, ws,
    {AllocPost(x, crg, st, st2, L, L2, rs, fs, chs, ws, cap) == True{} : Bool}, hd,
    +hh => +_ => +hsm => +hsh => +enx => +hst => +him =>
      ip.alloc_post_mk(x, crg, st, st2, L, L2, rs, fs, chs, ws, cap, hh, hsm,
        ip.nat_le_trans(List.length(&2, U32, L2), List.length(&2, U32, L), cap,
          ip.and_r(R.Live.sub(L2, L), Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L)), hsh), hcap),
        ip.hw_of_eq(st, st2, Hp.Cx.fi(x), cap, enx), hst, him))

# =============================================================================
# Section 2b: Helper-Frame Expression Eval & Tot.go Rules (in_func = True)
# =============================================================================

def ip.eval_get(st: Cr.Cir.State, +r: Nat, +v: U32, +h: {Lg.Reg(st, r) == Some{v} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.g(r), st) == Some{v} : Maybe<&2, U32>}:
  h

def ip.eval_op(+o: Cr.Cir.Op, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +st: Cr.Cir.State, +va: U32, +vb: U32,
  +ha: {Cr.Cir.eval.in(True{}, a, st) == Some{va} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval.in(True{}, b, st) == Some{vb} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(True{}, Cr.Cir.Expr.op{o, a, b}, st) == Some{Cr.Cir.op.eval(o, va, vb)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, a, st), Some{va}, ha) :
    {Cr.Cir.eval.op(o, _, Cr.Cir.eval.in(True{}, b, st)) == Some{Cr.Cir.op.eval(o, va, vb)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, b, st), Some{vb}, hb) :
    {Cr.Cir.eval.op(o, Some{va}, _) == Some{Cr.Cir.op.eval(o, va, vb)} : Maybe<&2, U32>}
  {==}

def ip.eval_eqz(+a: Cr.Cir.Expr, +st: Cr.Cir.State, +va: U32,
  +ha: {Cr.Cir.eval.in(True{}, a, st) == Some{va} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(True{}, Cr.Cir.Expr.eqz{a}, st) == Some{Bool.to_u32(U32.is_zero(va))} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, a, st), Some{va}, ha) :
    {Cr.Cir.eval.eqz(_) == Some{Bool.to_u32(U32.is_zero(va))} : Maybe<&2, U32>}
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

def ip.eval_max(+a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +st: Cr.Cir.State, +va: U32, +vb: U32,
  +ha: {Cr.Cir.eval.in(True{}, a, st) == Some{va} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval.in(True{}, b, st) == Some{vb} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.max(a, b), st) == Some{U32.max(va, vb)} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.max(a, b), st),
    Some{Bool.pick(U32, U32.is_gt(va, vb), va, vb)}, Some{U32.max(va, vb)},
    ip.eval_pick(Mc.M.gt(a, b), a, b, st, U32.is_gt(va, vb), va, vb,
      ip.eval_op(Cr.Cir.Op.gt_u{}, a, b, st, va, vb, ha, hb), ha, hb),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Bool.pick(U32, U32.is_gt(va, vb), va, vb), U32.max(va, vb), ip.u32_max_pick(va, vb)))

def ip.tot_nop(+funcs: List<&2, Cr.Cir.Func>, +st: Cr.Cir.State, +b: Nat) ->
  Lg.Tot.go(funcs, True{}, Mc.M.nop(), st, b, st2 => {st2 == st : Cr.Cir.State}, Lg.No):
  (0n, {==})

def ip.tot_set(+funcs: List<&2, Cr.Cir.Func>, +r: Nat, +e: Cr.Cir.Expr, +st: Cr.Cir.State, +b: Nat, +v: U32,
  +he: {Cr.Cir.eval.in(True{}, e, st) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.set{r, e}, st, b, st2 => {st2 == Lg.St.set(st, r, v) : Cr.Cir.State}, Lg.No):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
      (0n,
        %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, e, s0), Some{v}, he) :
          Lg.Ok(Cr.Cir.exec.set(r, _, s0), Lg.Lim(s0), b, st2 => {st2 == Lg.St.set(s0, r, v) : Cr.Cir.State}, Lg.No)
        %Equal.sym(Bool, Nat.is_lt(r, List.length(&2, U32, regs)), True{}, hr) :
          Lg.Ok(Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, regs, r, v), s0), Lg.Lim(s0), b, st2 => {st2 == Lg.St.set(s0, r, v) : Cr.Cir.State}, Lg.No)
        {==})

def ip.tot_set_k(+funcs: List<&2, Cr.Cir.Func>, +r: Nat, +e: Cr.Cir.Expr, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  +v: U32, +he: {Cr.Cir.eval.in(True{}, e, st) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}, q: Q(Lg.St.set(st, r, v))) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.set{r, e}, st, b, Q, Lg.No):
  Lg.tot.wk.go(funcs, True{}, Cr.Cir.Stmt.set{r, e}, st, b, b, st2 => {st2 == Lg.St.set(st, r, v) : Cr.Cir.State}, Q, Lg.No, Lg.No,
    ip.nat_le_refl(b), +st2 => +es => (%Equal.sym(Cr.Cir.State, st2, Lg.St.set(st, r, v), es) : Q(_); q), _ => _ => x => x,
    ip.tot_set(funcs, r, e, st, b, v, he, hr))

def ip.tot_if_b(+funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, +cb: Bool,
  +he: {Cr.Cir.eval.in(True{}, c, st) == Some{Bool.to_u32(cb)} : Maybe<&2, U32>},
  ht: {cb == True{} : Bool} -> Lg.Tot.go(funcs, True{}, y, st, b, Q, Lg.No),
  hf: {cb == False{} : Bool} -> Lg.Tot.go(funcs, True{}, n, st, b, Q, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.if(c, y, n), st, b, Q, Lg.No):
  Lg.tot.if.go(funcs, True{}, c, y, n, st, b, Q, Lg.No, Bool.to_u32(cb), he,
    K.bool.case(cb, Lg.Tot.go(funcs, True{}, Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(cb)), n, y), st, b, Q, Lg.No),
      +h1 => (%Equal.sym(Bool, cb, True{}, h1) : Lg.Tot.go(funcs, True{}, Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(_)), n, y), st, b, Q, Lg.No); ht(h1)),
      +h0 => (%Equal.sym(Bool, cb, False{}, h0) : Lg.Tot.go(funcs, True{}, Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(_)), n, y), st, b, Q, Lg.No); hf(h0))))

def ip.tot_when_b(+funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +body: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, +cb: Bool,
  +he: {Cr.Cir.eval.in(True{}, c, st) == Some{Bool.to_u32(cb)} : Maybe<&2, U32>},
  ht: {cb == True{} : Bool} -> Lg.Tot.go(funcs, True{}, body, st, b, Q, Lg.No),
  hf: {cb == False{} : Bool} -> Q(st)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.when(c, body), st, b, Q, Lg.No):
  ip.tot_if_b(funcs, c, body, Mc.M.nop(), st, b, Q, cb, he, ht, h0 => (0n, hf(h0)))

# Lift R.make.spec to helper frame (in_func = True)
def ip.exec_make_eq(f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +r: Nat,
  +f0: Cr.Cir.Expr, +f1: Cr.Cir.Expr, +f2: Cr.Cir.Expr, +f3: Cr.Cir.Expr, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, st) ==
    Cr.Cir.exec.make(r, Cr.Cir.eval.in(in_func, f0, st), Cr.Cir.eval.in(in_func, f1, st),
      Cr.Cir.eval.in(in_func, f2, st), Cr.Cir.eval.in(in_func, f3, st), st) : Cr.Cir.Out}:
  match f:
    case 0n: {==}
    case 1n+_: {==}

def ip.take_transfer.bump(mp: Maybe<&2, U32>, +r: Nat, +c: Cr.Cir.Cell, +nx: U32, +st: Cr.Cir.State, +crg: List<&2, U32>, +b: Nat,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hrn: {Nat.is_lt(Mc.R.n(), List.length(&2, U32, crg)) == True{} : Bool},
  +hfr: {Lg.St.free(st) == 0 : U32},
  +hnx: {Lg.St.next(st) == nx : U32},
  +emp: {Cr.Cir.room(U32.add(Cr.Cir.at(nx), 15), Lg.St.pages(st), Lg.St.limit(st)) == mp : Maybe<&2, U32>},
  ok: Lg.Ok(Cr.Cir.exec.bump.of(Mc.R.n(), c, nx, HSt(crg, st), mp), Lg.Lim(HSt(crg, st)), b,
    st2 => {st2 == R.Make.st(HSt(crg, st), Mc.R.n(), c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)) ->
  Lg.Ok(Cr.Cir.exec.bump.of(r, c, nx, st, mp), Lg.Lim(st), b,
    st2 => {st2 == R.Make.st(st, r, c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No):
  match mp st:
    case None{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}: ok
    case Some{+p2} Cr.Cir.State{+regs, +cells, +free, +next, +fi, +im, +pg, +lim, +inp, +ou, +on}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}
      +sv : Cr.Cir.State = Cr.Cir.State{crg, cells, free, next, fi, im, pg, lim, inp, ou, on}
      ok1 : Lg.Ok(Cr.Cir.exec.set.of(Some{List.set(&2, U32, crg, Mc.R.n(), nx)},
          Cr.Cir.State{crg, Cr.Cir.Cells.set(cells, nx, c), 0, U32.inc(nx), fi, im, p2, lim, inp, ou, on}),
          Lg.Lim(sv), b,
          st2 => {st2 == R.Make.st(sv, Mc.R.n(), c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No) =
        (%hrn : Lg.Ok(Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, crg, Mc.R.n(), nx),
            Cr.Cir.State{crg, Cr.Cir.Cells.set(cells, nx, c), 0, U32.inc(nx), fi, im, p2, lim, inp, ou, on}),
            Lg.Lim(sv), b,
            st2 => {st2 == R.Make.st(sv, Mc.R.n(), c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No); ok)
      +hle = ip.snd({Cr.Cir.State{List.set(&2, U32, crg, Mc.R.n(), nx), Cr.Cir.Cells.set(cells, nx, c), 0, U32.inc(nx), fi, im, p2, lim, inp, ou, on} == R.Make.st(sv, Mc.R.n(), c) : Cr.Cir.State},
        {U32.is_le(U32.inc(nx), 268435456) == True{} : Bool}, ok1)
      %Equal.sym(Bool, Nat.is_lt(r, List.length(&2, U32, regs)), True{}, hr) :
        Lg.Ok(Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, regs, r, nx),
          Cr.Cir.State{regs, Cr.Cir.Cells.set(cells, nx, c), 0, U32.inc(nx), fi, im, p2, lim, inp, ou, on}),
          Lg.Lim(s0), b,
          st2 => {st2 == R.Make.st(s0, r, c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)
      +er : {Cr.Cir.State{List.set(&2, U32, regs, r, nx), Cr.Cir.Cells.set(cells, nx, c), 0, U32.inc(nx), fi, im, p2, lim, inp, ou, on} ==
          R.Make.st(s0, r, c) : Cr.Cir.State} =
        %Equal.sym(U32, free, 0, hfr) :
          {Cr.Cir.State{List.set(&2, U32, regs, r, nx), Cr.Cir.Cells.set(cells, nx, c), 0, U32.inc(nx), fi, im, p2, lim, inp, ou, on} ==
            R.Make.st.of(U32.is_zero(_), s0, r, c) : Cr.Cir.State}
        %Equal.sym(U32, next, nx, hnx) :
          {Cr.Cir.State{List.set(&2, U32, regs, r, nx), Cr.Cir.Cells.set(cells, nx, c), 0, U32.inc(nx), fi, im, p2, lim, inp, ou, on} ==
            Cr.Cir.State{List.set(&2, U32, regs, r, _), Cr.Cir.Cells.set(cells, _, c), 0, U32.inc(_), fi, im,
              R.Alloc.or(Cr.Cir.room(U32.add(Cr.Cir.at(_), 15), pg, lim), pg), lim, inp, ou, on} : Cr.Cir.State}
        %Equal.sym(Maybe<&2, U32>, Cr.Cir.room(U32.add(Cr.Cir.at(nx), 15), pg, lim), Some{p2}, emp) :
          {Cr.Cir.State{List.set(&2, U32, regs, r, nx), Cr.Cir.Cells.set(cells, nx, c), 0, U32.inc(nx), fi, im, p2, lim, inp, ou, on} ==
            Cr.Cir.State{List.set(&2, U32, regs, r, nx), Cr.Cir.Cells.set(cells, nx, c), 0, U32.inc(nx), fi, im,
              R.Alloc.or(_, pg), lim, inp, ou, on} : Cr.Cir.State}
        {==}
      (er, hle)

def ip.take_transfer.lt(lt: Bool, +r: Nat, +c: Cr.Cir.Cell, +next: U32, +pg: U32, +lim: U32,
  +s0: Cr.Cir.State, +crg: List<&2, U32>, +b: Nat,
  +hr: {Nat.is_lt(r, Lg.St.nregs(s0)) == True{} : Bool},
  +hrn: {Nat.is_lt(Mc.R.n(), List.length(&2, U32, crg)) == True{} : Bool},
  +hfr: {Lg.St.free(s0) == 0 : U32},
  +hnx: {Lg.St.next(s0) == next : U32},
  +hpg: {Lg.St.pages(s0) == pg : U32},
  +hlm: {Lg.St.limit(s0) == lim : U32},
  ok1: Lg.Ok(Cr.Cir.exec.bump.if(lt, Mc.R.n(), c, next, pg, lim, HSt(crg, s0)), Lg.Lim(HSt(crg, s0)), b,
    st2 => {st2 == R.Make.st(HSt(crg, s0), Mc.R.n(), c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)) ->
  Lg.Ok(Cr.Cir.exec.bump.if(lt, r, c, next, pg, lim, s0), Lg.Lim(s0), b,
    st2 => {st2 == R.Make.st(s0, r, c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No):
  match lt:
    case True{}:
      ip.take_transfer.bump(Cr.Cir.room(U32.add(Cr.Cir.at(next), 15), pg, lim), r, c, next, s0, crg, b,
        hr, hrn, hfr, hnx,
        (%Equal.sym(U32, Lg.St.pages(s0), pg, hpg) : {Cr.Cir.room(U32.add(Cr.Cir.at(next), 15), _, Lg.St.limit(s0)) == Cr.Cir.room(U32.add(Cr.Cir.at(next), 15), pg, lim) : Maybe<&2, U32>};
          %Equal.sym(U32, Lg.St.limit(s0), lim, hlm) : {Cr.Cir.room(U32.add(Cr.Cir.at(next), 15), pg, _) == Cr.Cir.room(U32.add(Cr.Cir.at(next), 15), pg, lim) : Maybe<&2, U32>}; {==}),
        ok1)
    case False{}:
      %ip.hst_lim(crg, s0) : {Nat.is_lt(_, b) == True{} : Bool}
      ok1

def ip.take_transfer.b1(b1: Bool, +r: Nat, +c: Cr.Cir.Cell, +free: U32, +next: U32, +pg: U32, +lim: U32,
  +s0: Cr.Cir.State, +crg: List<&2, U32>, +b: Nat,
  +hr: {Nat.is_lt(r, Lg.St.nregs(s0)) == True{} : Bool},
  +hrn: {Nat.is_lt(Mc.R.n(), List.length(&2, U32, crg)) == True{} : Bool},
  +hfr: {Lg.St.free(s0) == 0 : U32},
  +hnx: {Lg.St.next(s0) == next : U32},
  +hpg: {Lg.St.pages(s0) == pg : U32},
  +hlm: {Lg.St.limit(s0) == lim : U32},
  ok: Lg.Ok(Cr.Cir.exec.bump(b1, Mc.R.n(), c, HSt(crg, s0)), Lg.Lim(HSt(crg, s0)), b,
    st2 => {st2 == R.Make.st(HSt(crg, s0), Mc.R.n(), c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)) ->
  Lg.Ok(Cr.Cir.exec.bump(b1, r, c, s0), Lg.Lim(s0), b,
    st2 => {st2 == R.Make.st(s0, r, c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No):
  match b1:
    case False{}:
      Empty.absurd(Lg.Ok(Cr.Cir.exec.bump(False{}, r, c, s0), Lg.Lim(s0), b,
        st2 => {st2 == R.Make.st(s0, r, c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No), ok)
    case True{}:
      match s0 hfr hnx hpg hlm hr ok:
        case Cr.Cir.State{+regs, +cells, +fr0, +nx0, +fi, +im, +pg0, +lm0, +inp, +ou, +on} hfr hnx hpg hlm hr ok:
          +st0 : Cr.Cir.State = Cr.Cir.State{regs, cells, fr0, nx0, fi, im, pg0, lm0, inp, ou, on}
          ip.take_transfer.lt(U32.is_lt(nx0, 268435456), r, c, nx0, pg0, lm0, st0, crg, b, hr, hrn, hfr, {==}, {==}, {==}, ok)

def ip.take_transfer.pop(ic: Bool, +r: Nat, +c: Cr.Cir.Cell,
  +regs: List<&2, U32>, +cells: Cr.Cir.Cells, +free: U32, +next: U32, +fi: U32, +im: U32,
  +pg: U32, +lim: U32, +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +crg: List<&2, U32>, +b: Nat,
  +hr: {Nat.is_lt(r, List.length(&2, U32, regs)) == True{} : Bool},
  +hrn: {Nat.is_lt(Mc.R.n(), List.length(&2, U32, crg)) == True{} : Bool},
  +ez: {U32.is_zero(free) == False{} : Bool},
  ok: Lg.Ok(Cr.Cir.exec.pop.if(ic, Mc.R.n(), Some{c}, free,
    Cr.Cir.State{crg, cells, free, next, fi, im, pg, lim, inp, ou, on}),
    Lg.Lim(Cr.Cir.State{crg, cells, free, next, fi, im, pg, lim, inp, ou, on}), b,
    st2 => {st2 == R.Make.st(Cr.Cir.State{crg, cells, free, next, fi, im, pg, lim, inp, ou, on}, Mc.R.n(), c) : Cr.Cir.State} &
      {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)) ->
  Lg.Ok(Cr.Cir.exec.pop.if(ic, r, Some{c}, free,
    Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}),
    Lg.Lim(Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}), b,
    st2 => {st2 == R.Make.st(Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}, r, c) : Cr.Cir.State} &
      {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No):
  match ic:
    case False{}:
      Empty.absurd(Lg.Ok(Cr.Cir.exec.pop.if(False{}, r, Some{c}, free,
        Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}),
        Lg.Lim(Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}), b,
        st2 => {st2 == R.Make.st(Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}, r, c) : Cr.Cir.State} &
          {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No), ok)
    case True{}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}
      +sv : Cr.Cir.State = Cr.Cir.State{crg, cells, free, next, fi, im, pg, lim, inp, ou, on}
      +nf = Cr.Cir.Cell.get(1n, Cr.Cir.Cells.get(cells, free))
      ok2 : {Cr.Cir.State{List.set(&2, U32, crg, Mc.R.n(), free), Cr.Cir.Cells.set(cells, free, c), nf, next, fi, im, pg, lim, inp, ou, on} ==
          R.Make.st(sv, Mc.R.n(), c) : Cr.Cir.State} & {U32.is_le(next, 268435456) == True{} : Bool} =
        (%hrn : Lg.Ok(Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, crg, Mc.R.n(), free),
          Cr.Cir.State{crg, Cr.Cir.Cells.set(cells, free, c), nf, next, fi, im, pg, lim, inp, ou, on}),
          Lg.Lim(sv), b,
          st2 => {st2 == R.Make.st(sv, Mc.R.n(), c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No); ok)
      +hle = ip.snd({Cr.Cir.State{List.set(&2, U32, crg, Mc.R.n(), free), Cr.Cir.Cells.set(cells, free, c), nf, next, fi, im, pg, lim, inp, ou, on} == R.Make.st(sv, Mc.R.n(), c) : Cr.Cir.State},
        {U32.is_le(next, 268435456) == True{} : Bool}, ok2)
      %Equal.sym(Bool, Nat.is_lt(r, List.length(&2, U32, regs)), True{}, hr) :
        Lg.Ok(Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, regs, r, free),
          Cr.Cir.State{regs, Cr.Cir.Cells.set(cells, free, c), nf, next, fi, im, pg, lim, inp, ou, on}),
          Lg.Lim(s0), b,
          st2 => {st2 == R.Make.st(s0, r, c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)
      +er : {Cr.Cir.State{List.set(&2, U32, regs, r, free), Cr.Cir.Cells.set(cells, free, c), nf, next, fi, im, pg, lim, inp, ou, on} ==
          R.Make.st(s0, r, c) : Cr.Cir.State} =
        %Equal.sym(Bool, U32.is_zero(free), False{}, ez) :
          {Cr.Cir.State{List.set(&2, U32, regs, r, free), Cr.Cir.Cells.set(cells, free, c), nf, next, fi, im, pg, lim, inp, ou, on} ==
            R.Make.st.of(_, s0, r, c) : Cr.Cir.State}
        {==}
      (er, hle)

def ip.take_transfer.z(z: Bool, +r: Nat, +c: Cr.Cir.Cell, +st: Cr.Cir.State, +crg: List<&2, U32>, +b: Nat,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hrn: {Nat.is_lt(Mc.R.n(), List.length(&2, U32, crg)) == True{} : Bool},
  +ez: {U32.is_zero(Lg.St.free(st)) == z : Bool},
  ok: Lg.Ok(Cr.Cir.exec.take(z, Mc.R.n(), c, Some{c}, HSt(crg, st)), Lg.Lim(HSt(crg, st)), b,
    st2 => {st2 == R.Make.st(HSt(crg, st), Mc.R.n(), c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)) ->
  Lg.Ok(Cr.Cir.exec.take(z, r, c, Some{c}, st), Lg.Lim(st), b,
    st2 => {st2 == R.Make.st(st, r, c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No):
  match z st:
    case True{} Cr.Cir.State{+regs, +cells, +free, +next, +fi, +im, +pg, +lim, +inp, +ou, +on}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}
      +b1 = Bool.and(U32.is_zero(on), Bool.not(U32.is_zero(next)))
      ip.take_transfer.b1(b1, r, c, free, next, pg, lim, s0, crg, b, hr, hrn, ip.u32_cmp_eq(free, 0, ez), {==}, {==}, {==}, ok)
    case False{} Cr.Cir.State{+regs, +cells, +free, +next, +fi, +im, +pg, +lim, +inp, +ou, +on}:
      +ic = Cr.Cir.is_cell(free, im, fi, next)
      ip.take_transfer.pop(ic, r, c, regs, cells, free, next, fi, im, pg, lim, inp, ou, on, crg, b, hr, hrn, ez, ok)

def ip.tot_make(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +crg: List<&2, U32>, st: Cr.Cir.State, +L: List<&2, U32>,
  +r: Nat, +h: Cr.Cir.Expr, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +hv: U32, +av: U32, +bv: U32,
  +hs: {Hp.Room(x, HSt(crg, st), L) == True{} : Bool},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hh: {Cr.Cir.eval.in(True{}, h, st) == Some{hv} : Maybe<&2, U32>},
  +ha: {Cr.Cir.eval.in(True{}, a, st) == Some{av} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval.in(True{}, b, st) == Some{bv} : Maybe<&2, U32>}) ->
  Lg.Tot.go(funcs, True{}, Mc.M.make(r, h, a, b), st, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
    st2 => {st2 == R.Make.st(st, r, Cr.Cir.Cell{hv, 1, av, bv}) : Cr.Cir.State} &
      {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No):
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +fi, +im, +pg, +lim, +inp, +ou, +on}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}
      +sv : Cr.Cir.State = Cr.Cir.State{crg, cells, free, next, fi, im, pg, lim, inp, ou, on}
      ip.fix_elim(x, sv,
        Lg.Tot.go(funcs, True{}, Mc.M.make(r, h, a, b), s0, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
          st2 => {st2 == R.Make.st(s0, r, Cr.Cir.Cell{hv, 1, av, bv}) : Cr.Cir.State} &
            {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No),
        ip.room_fix(x, sv, L, hs),
        +_ => +_ => +_ => +_ => +_ => +_ => +hlen =>
          +hrn : {Nat.is_lt(Mc.R.n(), List.length(&2, U32, crg)) == True{} : Bool} =
            (%Equal.sym(Nat, List.length(&2, U32, crg), Mc.Mach.regs(), hlen) : {Nat.is_lt(Mc.R.n(), _) == True{} : Bool}; {==})
          t = R.make.spec(funcs, x, sv, L, Mc.R.n(), Mc.M.c(hv), Mc.M.c(av), Mc.M.c(bv), hv, av, bv, hs, {==}, {==})
          +c : Cr.Cir.Cell = Cr.Cir.Cell{hv, 1, av, bv}
          ip.elim(Nat,
            f => Lg.Ok(Cr.Cir.exec.go(f, funcs, False{}, Mc.M.make(Mc.R.n(), Mc.M.c(hv), Mc.M.c(av), Mc.M.c(bv)), sv), Lg.Lim(sv),
              I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
              st2 => {st2 == R.Make.st(sv, Mc.R.n(), c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No),
            Lg.Tot.go(funcs, True{}, Mc.M.make(r, h, a, b), s0, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
              st2 => {st2 == R.Make.st(s0, r, c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No),
            t, f => ok =>
              ok_t : Lg.Ok(Cr.Cir.exec.take(U32.is_zero(free), Mc.R.n(), c, Some{c}, sv), Lg.Lim(sv),
                  I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
                  st2 => {st2 == R.Make.st(sv, Mc.R.n(), c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No) =
                (%ip.exec_make_eq(f, funcs, False{}, Mc.R.n(), Mc.M.c(hv), Mc.M.c(1), Mc.M.c(av), Mc.M.c(bv), sv) :
                  Lg.Ok(_, Lg.Lim(sv), I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
                    st2 => {st2 == R.Make.st(sv, Mc.R.n(), c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No); ok)
              (0n,
                %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, h, s0), Some{hv}, hh) :
                  Lg.Ok(Cr.Cir.exec.make(r, _, Cr.Cir.eval.in(True{}, Mc.M.c(1), s0), Cr.Cir.eval.in(True{}, a, s0), Cr.Cir.eval.in(True{}, b, s0), s0),
                    Lg.Lim(s0), I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
                    st2 => {st2 == R.Make.st(s0, r, c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)
                %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, a, s0), Some{av}, ha) :
                  Lg.Ok(Cr.Cir.exec.make(r, Some{hv}, Some{1}, _, Cr.Cir.eval.in(True{}, b, s0), s0),
                    Lg.Lim(s0), I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
                    st2 => {st2 == R.Make.st(s0, r, c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)
                %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, b, s0), Some{bv}, hb) :
                  Lg.Ok(Cr.Cir.exec.make(r, Some{hv}, Some{1}, Some{av}, _, s0),
                    Lg.Lim(s0), I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
                    st2 => {st2 == R.Make.st(s0, r, c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)
                ip.take_transfer.z(U32.is_zero(free), r, c, s0, crg, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
                  hr, hrn, {==}, ok_t))))

# Lift R.h.node, Hp.h.static_root, and AllocPost for Make.st
def ip.hst_make_eq(z: Bool, +crg: List<&2, U32>, st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell,
  +hlen: {List.length(&2, U32, crg) == Mc.Mach.regs() : Nat}) ->
  {HSt(crg, R.Make.st.of(z, st, r, v)) ==
    Lg.St.set(R.Make.st.of(z, HSt(crg, st), Mc.R.n(), v), Mc.R.n(), Lg.St.reg(HSt(crg, st), Mc.R.n())) : Cr.Cir.State}:
  match z st:
    case True{} Cr.Cir.State{_, cells, free, +next, fi, im, pg, lim, inp, ou, on}:
      +hl : {Nat.is_lt(Mc.R.n(), List.length(&2, U32, crg)) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, U32, crg), Mc.Mach.regs(), hlen) : {Nat.is_lt(Mc.R.n(), _) == True{} : Bool}; {==})
      +er = ip.list_set_set_get(crg, Mc.R.n(), next, hl)
      Equal.sym(Cr.Cir.State,
        Cr.Cir.State{List.set(&2, U32, List.set(&2, U32, crg, Mc.R.n(), next), Mc.R.n(), Maybe.default(&2, U32, List.get(&2, U32, crg, Mc.R.n()), 0)),
          Cr.Cir.Cells.set(cells, next, v), 0, U32.inc(next), fi, im, R.Alloc.pages(Cr.Cir.State{crg, cells, free, next, fi, im, pg, lim, inp, ou, on}), lim, inp, ou, on},
        Cr.Cir.State{crg, Cr.Cir.Cells.set(cells, next, v), 0, U32.inc(next), fi, im,
          R.Alloc.pages(Cr.Cir.State{crg, cells, free, next, fi, im, pg, lim, inp, ou, on}), lim, inp, ou, on},
        Equal.cong(List<&2, U32>, Cr.Cir.State,
          rs => Cr.Cir.State{rs, Cr.Cir.Cells.set(cells, next, v), 0, U32.inc(next), fi, im,
            R.Alloc.pages(Cr.Cir.State{crg, cells, free, next, fi, im, pg, lim, inp, ou, on}), lim, inp, ou, on},
          List.set(&2, U32, List.set(&2, U32, crg, Mc.R.n(), next), Mc.R.n(), Maybe.default(&2, U32, List.get(&2, U32, crg, Mc.R.n()), 0)),
          crg, er))
    case False{} Cr.Cir.State{_, +cells, +free, next, fi, im, pg, lim, inp, ou, on}:
      +hl : {Nat.is_lt(Mc.R.n(), List.length(&2, U32, crg)) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, U32, crg), Mc.Mach.regs(), hlen) : {Nat.is_lt(Mc.R.n(), _) == True{} : Bool}; {==})
      +er = ip.list_set_set_get(crg, Mc.R.n(), free, hl)
      +nf = Cr.Cir.Cell.get(1n, Cr.Cir.Cells.get(cells, free))
      Equal.sym(Cr.Cir.State,
        Cr.Cir.State{List.set(&2, U32, List.set(&2, U32, crg, Mc.R.n(), free), Mc.R.n(), Maybe.default(&2, U32, List.get(&2, U32, crg, Mc.R.n()), 0)),
          Cr.Cir.Cells.set(cells, free, v), nf, next, fi, im, pg, lim, inp, ou, on},
        Cr.Cir.State{crg, Cr.Cir.Cells.set(cells, free, v), nf, next, fi, im, pg, lim, inp, ou, on},
        Equal.cong(List<&2, U32>, Cr.Cir.State,
          rs => Cr.Cir.State{rs, Cr.Cir.Cells.set(cells, free, v), nf, next, fi, im, pg, lim, inp, ou, on},
          List.set(&2, U32, List.set(&2, U32, crg, Mc.R.n(), free), Mc.R.n(), Maybe.default(&2, U32, List.get(&2, U32, crg, Mc.R.n()), 0)),
          crg, er))

def ip.hst_make(+crg: List<&2, U32>, +st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell,
  +hlen: {List.length(&2, U32, crg) == Mc.Mach.regs() : Nat}) ->
  {HSt(crg, R.Make.st(st, r, v)) ==
    Lg.St.set(R.Make.st(HSt(crg, st), Mc.R.n(), v), Mc.R.n(), Lg.St.reg(HSt(crg, st), Mc.R.n())) : Cr.Cir.State}:
  %Equal.sym(U32, Lg.St.free(HSt(crg, st)), Lg.St.free(st), ip.hst_free(crg, st)) :
    {HSt(crg, R.Make.st(st, r, v)) ==
      Lg.St.set(R.Make.st.of(U32.is_zero(_), HSt(crg, st), Mc.R.n(), v), Mc.R.n(), Lg.St.reg(HSt(crg, st), Mc.R.n())) : Cr.Cir.State}
  ip.hst_make_eq(U32.is_zero(Lg.St.free(st)), crg, st, r, v, hlen)

def ip.make_same(z: Bool, st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell, +ws: List<&2, Nat>,
  +hw: {K.Has(ws, r) == True{} : Bool}) -> {R.Same(st, R.Make.st.of(z, st, r, v), ws) == True{} : Bool}:
  match z st:
    case True{} Cr.Cir.State{+regs, +cl, +fr, +next, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cl, fr, next, fi, im, pg, lm, in0, ou, on}
      ip.same_mk(s0, R.Make.st.of(True{}, s0, r, v), ws, ip.regs_kept_set(regs, r, next, ws, 0n, hw), {==}, {==}, {==}, {==}, {==}, {==})
    case False{} Cr.Cir.State{+regs, +cl, +free, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cl, free, nx, fi, im, pg, lm, in0, ou, on}
      ip.same_mk(s0, R.Make.st.of(False{}, s0, r, v), ws, ip.regs_kept_set(regs, r, free, ws, 0n, hw), {==}, {==}, {==}, {==}, {==}, {==})

def ip.make_reg(z: Bool, st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}) ->
  {Lg.Reg(R.Make.st.of(z, st, r, v), r) == Some{Bool.pick(U32, z, Lg.St.next(st), Lg.St.free(st))} : Maybe<&2, U32>}:
  match z st:
    case True{} Cr.Cir.State{+regs, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cl, fr, nx, fi, im, pg, lm, in0, ou, on}
      %ip.nat_eq_refl(r) : {Lg.Reg(Lg.St.set(Cr.Cir.State{regs, Cr.Cir.Cells.set(cl, nx, v), 0, U32.inc(nx), fi, im, R.Alloc.pages(s0), lm, in0, ou, on}, r, nx), r) == Bool.pick(Maybe<&2, U32>, _, Some{nx}, Lg.Reg(Cr.Cir.State{regs, Cr.Cir.Cells.set(cl, nx, v), 0, U32.inc(nx), fi, im, R.Alloc.pages(s0), lm, in0, ou, on}, r)) : Maybe<&2, U32>}
      Lg.reg.set(Cr.Cir.State{regs, Cr.Cir.Cells.set(cl, nx, v), 0, U32.inc(nx), fi, im, R.Alloc.pages(s0), lm, in0, ou, on}, r, nx, r, hr)
    case False{} Cr.Cir.State{+regs, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      +nf = Cr.Cir.Cell.get(1n, Cr.Cir.Cells.get(cl, fr))
      %ip.nat_eq_refl(r) : {Lg.Reg(Lg.St.set(Cr.Cir.State{regs, Cr.Cir.Cells.set(cl, fr, v), nf, nx, fi, im, pg, lm, in0, ou, on}, r, fr), r) == Bool.pick(Maybe<&2, U32>, _, Some{fr}, Lg.Reg(Cr.Cir.State{regs, Cr.Cir.Cells.set(cl, fr, v), nf, nx, fi, im, pg, lm, in0, ou, on}, r)) : Maybe<&2, U32>}
      Lg.reg.set(Cr.Cir.State{regs, Cr.Cir.Cells.set(cl, fr, v), nf, nx, fi, im, pg, lm, in0, ou, on}, r, fr, r, hr)

def ip.make_cells(z: Bool, st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) ->
  {Lg.St.cells(R.Make.st.of(z, st, r, v)) == Cr.Cir.Cells.set(Lg.St.cells(st), Bool.pick(U32, z, Lg.St.next(st), Lg.St.free(st)), v) : Cr.Cir.Cells}:
  match z st:
    case True{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}: {==}
    case False{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}: {==}

def ip.h_node(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +r: Nat, +v: Cr.Cir.Cell, +ps: List<&2, Hp.Rt>, +t: Bk.Term,
  +hs: {FHeap(x, crg, st, L, List.append(&2, Hp.Rt, ps, rs), fs, chs) == True{} : Bool},
  +hn: {U32.is_le(Lg.St.next(R.Make.st(st, r, v)), 268435456) == True{} : Bool},
  +hc: {U32.is_eq(Cr.Cir.Cell.get(1n, v), 1) &&
    Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), v), R.Alloc.cell(st)) &&
    R.Node.ok(x, HSt(crg, R.Make.st(st, r, v)), R.Alloc.cell(st), ps, t) == True{} : Bool}) ->
  {FHeap(x, crg, R.Make.st(st, r, v), Con{R.Alloc.cell(st), L}, Con{Hp.Rt{R.Alloc.cell(st), 0n, t}, rs}, fs, chs) == True{} : Bool}:
  +sv = HSt(crg, st)
  ip.fix_elim(x, sv,
    {FHeap(x, crg, R.Make.st(st, r, v), Con{R.Alloc.cell(st), L}, Con{Hp.Rt{R.Alloc.cell(st), 0n, t}, rs}, fs, chs) == True{} : Bool},
    ip.room_fix(x, sv, L, ip.h_room(x, sv, L, List.append(&2, Hp.Rt, ps, rs), fs, chs, hs)),
    +_ => +_ => +_ => +_ => +_ => +_ => +hlen0 =>
      +hlen : {List.length(&2, U32, crg) == Mc.Mach.regs() : Nat} =
        (%ip.hst_regs(crg, st) : {List.length(&2, U32, _) == Mc.Mach.regs() : Nat}; hlen0)
      +em = ip.hst_make(crg, st, r, v, hlen)
      +eac = ip.alloc_cell_hst(crg, st)
      +sv2 = R.Make.st(sv, Mc.R.n(), v)
      +e1 = ip.hst_next(crg, R.Make.st(st, r, v))
      +e2 = Equal.trans(U32, Lg.St.next(HSt(crg, R.Make.st(st, r, v))),
          Lg.St.next(Lg.St.set(sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n()))), Lg.St.next(sv2),
          Equal.cong(Cr.Cir.State, U32, Lg.St.next, HSt(crg, R.Make.st(st, r, v)),
            Lg.St.set(sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n())), em),
          Lg.next.set(sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n())))
      +enx : {U32.is_le(Lg.St.next(sv2), 268435456) == True{} : Bool} =
        (%Equal.trans(U32, Lg.St.next(R.Make.st(st, r, v)), Lg.St.next(HSt(crg, R.Make.st(st, r, v))), Lg.St.next(sv2),
          Equal.sym(U32, Lg.St.next(HSt(crg, R.Make.st(st, r, v))), Lg.St.next(R.Make.st(st, r, v)), e1), e2) :
          {U32.is_le(_, 268435456) == True{} : Bool}; hn)
      +hc1 = ip.and_l(U32.is_eq(Cr.Cir.Cell.get(1n, v), 1) && Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), v), R.Alloc.cell(st)),
        R.Node.ok(x, HSt(crg, R.Make.st(st, r, v)), R.Alloc.cell(st), ps, t), hc)
      +hno0 = ip.and_r(U32.is_eq(Cr.Cir.Cell.get(1n, v), 1) && Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), v), R.Alloc.cell(st)),
        R.Node.ok(x, HSt(crg, R.Make.st(st, r, v)), R.Alloc.cell(st), ps, t), hc)
      +hno1 : {R.Node.ok(x, Lg.St.set(sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n())), R.Alloc.cell(st), ps, t) == True{} : Bool} =
        (%em : {R.Node.ok(x, _, R.Alloc.cell(st), ps, t) == True{} : Bool}; hno0)
      +hno2 : {R.Node.ok(x, sv2, R.Alloc.cell(st), ps, t) == True{} : Bool} =
        (%ip.node_ok_set(x, sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n()), R.Alloc.cell(st), ps, t) : {_ == True{} : Bool}; hno1)
      +hc_sv : {U32.is_eq(Cr.Cir.Cell.get(1n, v), 1) &&
          Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(sv), R.Alloc.cell(sv), v), R.Alloc.cell(sv)) &&
          R.Node.ok(x, sv2, R.Alloc.cell(sv), ps, t) == True{} : Bool} =
        %Equal.sym(U32, R.Alloc.cell(sv), R.Alloc.cell(st), eac) :
          {U32.is_eq(Cr.Cir.Cell.get(1n, v), 1) &&
            Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(sv), _, v), _) &&
            R.Node.ok(x, sv2, _, ps, t) == True{} : Bool}
        %Equal.sym(Cr.Cir.Cells, Lg.St.cells(sv), Lg.St.cells(st), ip.hst_cells(crg, st)) :
          {U32.is_eq(Cr.Cir.Cell.get(1n, v), 1) &&
            Hp.V.counted(Cr.Cir.Cells.set(_, R.Alloc.cell(st), v), R.Alloc.cell(st)) &&
            R.Node.ok(x, sv2, R.Alloc.cell(st), ps, t) == True{} : Bool}
        ip.and_i(U32.is_eq(Cr.Cir.Cell.get(1n, v), 1) && Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), v), R.Alloc.cell(st)),
          R.Node.ok(x, sv2, R.Alloc.cell(st), ps, t), hc1, hno2)
      +h2 = R.h.node(x, sv, L, rs, fs, chs, Mc.R.n(), v, ps, t, hs, {==}, enx, hc_sv)
      +h3 = Hp.h.set(x, sv2, Con{R.Alloc.cell(sv), L}, Con{Hp.Rt{R.Alloc.cell(sv), 0n, t}, rs}, fs, chs, Mc.R.n(), Lg.St.reg(sv, Mc.R.n()), h2, {==})
      +h4 : {Hp.H(x, HSt(crg, R.Make.st(st, r, v)), Con{R.Alloc.cell(sv), L}, Con{Hp.Rt{R.Alloc.cell(sv), 0n, t}, rs}, fs, chs) == True{} : Bool} =
        (%Equal.sym(Cr.Cir.State, HSt(crg, R.Make.st(st, r, v)), Lg.St.set(sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n())), em) :
          {Hp.H(x, _, Con{R.Alloc.cell(sv), L}, Con{Hp.Rt{R.Alloc.cell(sv), 0n, t}, rs}, fs, chs) == True{} : Bool}; h3)
      (%eac : {Hp.H(x, HSt(crg, R.Make.st(st, r, v)), Con{_, L}, Con{Hp.Rt{_, 0n, t}, rs}, fs, chs) == True{} : Bool}; h4))

def ip.h_static_root(+x: Hp.Cx, +crg: List<&2, U32>, st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {FHeap(x, crg, st, L, rs, fs, chs) == True{} : Bool},
  +hc: {Hp.V.img(x, Lg.St.cells(st), c) && Hp.V.held.at(x, HSt(crg, st), c, d, t) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, HSt(crg, st), L) == True{} : Bool}) ->
  {FHeap(x, crg, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool}:
  match st:
    case Cr.Cir.State{_, +cells, +free, +next, +fi, +im, +pg, +lim, +inp, +ou, +on}:
      +sv : Cr.Cir.State = Cr.Cir.State{crg, cells, free, next, fi, im, pg, lim, inp, ou, on}
      Hp.h.static_root(x, sv, L, rs, fs, chs, c, d, t, h, hc)

# Fresh cell > Cx.im(x), Hw, and Stat for R.Make.st (self-contained, spec-only)
def ip.free_list_zero(n: Nat, +m: Cr.Cir.Cells) -> {Hp.Free.list(n, m, 0) == Some{[]} : Maybe<&2, List<&2, U32>>}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def ip.free_list_head.cons(r: Maybe<&2, List<&2, U32>>, +c: U32, +F: List<&2, U32>,
  +e: {Hp.V.cons(c, r) == Some{F} : Maybe<&2, List<&2, U32>>}) ->
  &rest:List<&2, U32> -> {F == Con{c, rest} : List<&2, U32>}:
  match r e:
    case None{} e:
      ip.none_ne_some(List<&2, U32>, &rest:List<&2, U32> -> {F == Con{c, rest} : List<&2, U32>}, F, e)
    case Some{+rest} e:
      (rest, Equal.sym(List<&2, U32>, Con{c, rest}, F, ip.some_inj(List<&2, U32>, Con{c, rest}, F, e)))

def ip.free_list_head(n: Nat, +m: Cr.Cir.Cells, +c: U32, +F: List<&2, U32>,
  +hz: {U32.is_zero(c) == False{} : Bool},
  +ef: {Hp.Free.list(n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}) ->
  &rest:List<&2, U32> -> {F == Con{c, rest} : List<&2, U32>}:
  match n ef:
    case 0n ef:
      +e1 : {None{} == Some{F} : Maybe<&2, List<&2, U32>>} =
        (%hz : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{F} : Maybe<&2, List<&2, U32>>}; ef)
      ip.none_ne_some(List<&2, U32>, &rest:List<&2, U32> -> {F == Con{c, rest} : List<&2, U32>}, F, e1)
    case 1n+k ef:
      +e1 : {Hp.V.free.step(False{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>} =
        (%hz : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; ef)
      K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.K.free()), &rest:List<&2, U32> -> {F == Con{c, rest} : List<&2, U32>},
        +hfr =>
          +e2 : {Hp.V.cons(c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>} =
            (%hfr : {Hp.V.free.step(False{}, _, c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; e1)
          ip.free_list_head.cons(Hp.Free.list(k, m, Hp.Fd(1n, m, c)), c, F, e2),
        +hnf =>
          +e2 : {None{} == Some{F} : Maybe<&2, List<&2, U32>>} =
            (%hnf : {Hp.V.free.step(False{}, _, c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; e1)
          ip.none_ne_some(List<&2, U32>, &rest:List<&2, U32> -> {F == Con{c, rest} : List<&2, U32>}, F, e2))

def ip.all_own_app(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State,
  +h: {Hp.V.all.own(List.append(&2, U32, xs, ys), x, st) == True{} : Bool}) ->
  {Hp.V.all.own(ys, x, st) == True{} : Bool}:
  match xs h:
    case Nil{} h: h
    case Con{c, rest} h: ip.all_own_app(rest, ys, x, st, ip.and_r(Hp.V.own(x, st, c), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st), h))

def ip.part_elim(r: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, -G: Type,
  +h: {Hp.Part.of(r, x, st, L) == True{} : Bool},
  k: @+F:List<&2, U32> -> @+ef:{r == Some{F} : Maybe<&2, List<&2, U32>>} ->
     @+hao:{Hp.V.all.own(List.append(&2, U32, L, F), x, st) == True{} : Bool} ->
     @+hlen:{List.length(&2, U32, List.append(&2, U32, L, F)) == Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))) : Nat} -> G) -> G:
  match r h:
    case None{} h: K.bool.ff(G, h)
    case Some{+F} h:
      +all = List.append(&2, U32, L, F)
      +h1 = ip.and_l(Hp.V.nodup(all) && Hp.V.all.own(all, x, st),
        Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), h)
      +hao = ip.and_r(Hp.V.nodup(all), Hp.V.all.own(all, x, st), h1)
      +hlen = ip.nat_eq_ok(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
        ip.and_r(Hp.V.nodup(all) && Hp.V.all.own(all, x, st),
          Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), h))
      k(F, {==}, hao, hlen)

def ip.fresh_ge_fi(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hr: {Hp.Room(x, st, L) == True{} : Bool}) -> {U32.is_le(Hp.Cx.fi(x), R.Alloc.cell(st)) == True{} : Bool}:
  ip.fix_elim(x, st, {U32.is_le(Hp.Cx.fi(x), R.Alloc.cell(st)) == True{} : Bool}, ip.room_fix(x, st, L, hr),
    +_ => +_ => +_ => +_ => +hfinx => +_ => +_ =>
      K.bool.case(U32.is_zero(Lg.St.free(st)), {U32.is_le(Hp.Cx.fi(x), R.Alloc.cell(st)) == True{} : Bool},
        +hz =>
          %Equal.sym(Bool, U32.is_zero(Lg.St.free(st)), True{}, hz) :
            {U32.is_le(Hp.Cx.fi(x), Bool.pick(U32, _, Lg.St.next(st), Lg.St.free(st))) == True{} : Bool}
          hfinx,
        +hnz =>
          %Equal.sym(Bool, U32.is_zero(Lg.St.free(st)), False{}, hnz) :
            {U32.is_le(Hp.Cx.fi(x), Bool.pick(U32, _, Lg.St.next(st), Lg.St.free(st))) == True{} : Bool}
          ip.part_elim(Hp.V.free(st), x, st, L, {U32.is_le(Hp.Cx.fi(x), Lg.St.free(st)) == True{} : Bool}, ip.room_part(x, st, L, hr),
            +F => +ef => +hao => +_ =>
              ip.elim(List<&2, U32>, rest => {F == Con{Lg.St.free(st), rest} : List<&2, U32>},
                {U32.is_le(Hp.Cx.fi(x), Lg.St.free(st)) == True{} : Bool},
                ip.free_list_head(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.free(st), F, hnz, ef),
                +rest => +eF =>
                  +hownF : {Hp.V.all.own(Con{Lg.St.free(st), rest}, x, st) == True{} : Bool} =
                    (%eF : {Hp.V.all.own(_, x, st) == True{} : Bool}; ip.all_own_app(L, F, x, st, hao))
                  ip.and_l(U32.is_le(Hp.Cx.fi(x), Lg.St.free(st)), U32.is_lt(Lg.St.free(st), Lg.St.next(st)),
                    ip.and_l(Hp.V.own(x, st, Lg.St.free(st)), Hp.V.all.own(rest, x, st), hownF))))))

def ip.fresh_gt_im(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hr: {Hp.Room(x, st, L) == True{} : Bool}) -> {U32.is_lt(Hp.Cx.im(x), R.Alloc.cell(st)) == True{} : Bool}:
  ip.fix_elim(x, st, {U32.is_lt(Hp.Cx.im(x), R.Alloc.cell(st)) == True{} : Bool}, ip.room_fix(x, st, L, hr),
    +_ => +_ => +_ => +himfi => +_ => +_ => +_ =>
      Z.lt.to(Hp.Cx.im(x), R.Alloc.cell(st),
        N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(R.Alloc.cell(st)),
          Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), himfi), Z.le.of(Hp.Cx.fi(x), R.Alloc.cell(st), ip.fresh_ge_fi(x, st, L, hr)))))

def ip.cmp_fin_le(a: Bool, b: Bool, c: Cmp, +h: {Cmp.is_le(Word.cmp.fin(a, b, c)) == True{} : Bool}) ->
  {Cmp.is_le(c) == True{} : Bool}:
  match a b c h:
    case _ _ LT{} _: {==}
    case _ _ EQ{} _: {==}
    case _ _ GT{} h: h

def ip.word_le_msb(n: Nat, w: Word(1n+n), b: Word(1n+n),
  +hb: {ip.word_msb(n, b) == False{} : Bool},
  +hle: {Cmp.is_le(Word.cmp(1n+n, w, b)) == True{} : Bool}) ->
  {ip.word_msb(n, w) == False{} : Bool}:
  match n w b hb hle:
    case 0n WCon{False{}, WNil{}} WCon{False{}, WNil{}} _ _: {==}
    case 0n WCon{True{}, WNil{}} WCon{False{}, WNil{}} _ hle: K.bool.ff({True{} == False{} : Bool}, hle)
    case 0n WCon{a0, WNil{}} WCon{True{}, WNil{}} hb _: K.bool.tf({a0 == False{} : Bool}, hb)
    case 1n++p WCon{a0, +at} WCon{b0, +bt} hb hle:
      ip.word_le_msb(p, at, bt, hb, ip.cmp_fin_le(a0, b0, Word.cmp(1n+p, at, bt), hle))

def ip.word_inc_nat(n: Nat, w: Word(1n+n), +hm: {ip.word_msb(n, w) == False{} : Bool}) ->
  {Word.to_nat(1n+n, Word.inc(1n+n, w)) == 1n+Word.to_nat(1n+n, w) : Nat}:
  match n w hm:
    case 0n WCon{False{}, WNil{}} _: {==}
    case 0n WCon{True{}, WNil{}} hm: K.bool.tf({0n == 2n : Nat}, hm)
    case 1n++p WCon{False{}, +t} _: {==}
    case 1n++p WCon{True{}, +t} hm:
      Equal.cong(Nat, Nat, Nat.double, Word.to_nat(1n+p, Word.inc(1n+p, t)), 1n+Word.to_nat(1n+p, t), ip.word_inc_nat(p, t, hm))

def ip.u32_inc_nat_of_le268(a: U32, +hle: {U32.is_le(a, 268435456) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  match a hle:
    case U32{+w} hle:
      ip.word_inc_nat(31n, w, ip.word_le_msb(31n, w, ip.u32_word(268435456), {==}, hle))

def ip.hw_make.z(z: Bool, +x: Hp.Cx, st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +ez: {U32.is_zero(Lg.St.free(st)) == z : Bool},
  +hr: {Hp.Room(x, st, L) == True{} : Bool}) ->
  {R.Hw(st, R.Make.st.of(z, st, r, v), Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool}:
  match z st ez hr:
    case False{} Cr.Cir.State{_, _, _, +next, _, _, _, _, _, _, _} _ _:
      ip.nat_le_max_l(U32.to_nat(next), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))
    case True{} Cr.Cir.State{+regs, +cells, +free, +next, +fi, +im, +pg, +lim, +inp, +ou, +on} ez hr:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}
      ip.fix_elim(x, s0, {R.Hw(s0, R.Make.st.of(True{}, s0, r, v), Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool},
        ip.room_fix(x, s0, L, hr),
        +_ => +_ => +_ => +_ => +hfinx => +hnxle => +_ =>
          ip.part_elim(Hp.V.free(s0), x, s0, L, {R.Hw(s0, R.Make.st.of(True{}, s0, r, v), Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool},
            ip.room_part(x, s0, L, hr),
            +F => +ef => +_ => +hlen =>
              +ef0 : {Hp.V.free(s0) == Some{[]} : Maybe<&2, List<&2, U32>>} =
                %Equal.sym(U32, free, 0, ip.u32_cmp_eq(free, 0, ez)) : {Hp.Free.list(U32.to_nat(next), cells, _) == Some{[]} : Maybe<&2, List<&2, U32>>}
                ip.free_list_zero(U32.to_nat(next), cells)
              +eFn : {F == Nil{} : List<&2, U32>} =
                ip.some_inj(List<&2, U32>, F, Nil{}, Equal.trans(Maybe<&2, List<&2, U32>>, Some{F}, Hp.V.free(s0), Some{[]},
                  Equal.sym(Maybe<&2, List<&2, U32>>, Hp.V.free(s0), Some{F}, ef), ef0))
              +eL : {List.length(&2, U32, L) == Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))) : Nat} =
                Equal.trans(Nat, List.length(&2, U32, L), List.length(&2, U32, List.append(&2, U32, L, F)),
                  Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))),
                  Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), L, List.append(&2, U32, L, F),
                    Equal.sym(List<&2, U32>, List.append(&2, U32, L, F), L,
                      (%Equal.sym(List<&2, U32>, F, Nil{}, eFn) : {List.append(&2, U32, L, _) == L : List<&2, U32>}; ip.list_app_nil(U32, L)))),
                  hlen)
              +enx : {Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)) == U32.to_nat(next) : Nat} =
                Equal.trans(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
                  Nat.add(Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))), U32.to_nat(Hp.Cx.fi(x))), U32.to_nat(next),
                  Equal.trans(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
                    Nat.add(U32.to_nat(Hp.Cx.fi(x)), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))),
                    Nat.add(Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))), U32.to_nat(Hp.Cx.fi(x))),
                    Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(Hp.Cx.fi(x)), z), List.length(&2, U32, L), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))), eL),
                    Z.add.comm(U32.to_nat(Hp.Cx.fi(x)), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))))),
                  Z.sub.add(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)), Z.le.of(Hp.Cx.fi(x), next, hfinx)))
              +einc : {U32.to_nat(U32.inc(next)) == Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)) : Nat} =
                Equal.trans(Nat, U32.to_nat(U32.inc(next)), 1n+U32.to_nat(next), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
                  ip.u32_inc_nat_of_le268(next, hnxle),
                  Equal.trans(Nat, 1n+U32.to_nat(next), 1n+Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
                    Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
                    Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(next), Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
                      Equal.sym(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)), U32.to_nat(next), enx)),
                    Equal.sym(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
                      1n+Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
                      N.add_succ_r(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)))))
              %Equal.sym(Nat, U32.to_nat(U32.inc(next)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)), einc) :
                {Nat.is_le(_, Nat.max(U32.to_nat(next), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))) == True{} : Bool}
              ip.nat_le_max_r(U32.to_nat(next), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))))

def ip.hw_make(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hr: {Hp.Room(x, st, L) == True{} : Bool}) ->
  {R.Hw(st, R.Make.st(st, r, v), Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool}:
  ip.hw_make.z(U32.is_zero(Lg.St.free(st)), x, st, L, r, v, {==}, hr)

# R.Stat(R.Make.st(st, r, v)) <= R.Stat(st) for non-STATIC v
def ip.stat_go_set_ns(n: Nat, +m: Cr.Cir.Cells, +c: U32, +o: U32, +v: Cr.Cir.Cell,
  +hns: {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0) == False{} : Bool}) ->
  {Nat.is_le(R.Stat.go(n, Cr.Cir.Cells.set(m, o, v), c), R.Stat.go(n, m, c)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n++k:
      +eg = Lg.cells.get_set(m, o, v, c)
      +hbit : {Nat.is_le(Bool.pick(Nat, Hp.Fl(Cr.Cir.Cells.set(m, o, v), c, Mc.F.static()), 1n, 0n),
          Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)) == True{} : Bool} =
        %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), c), Bool.pick(Cr.Cir.Cell, U32.is_eq(o, c), v, Cr.Cir.Cells.get(m, c)), eg) :
          {Nat.is_le(Bool.pick(Nat, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.static()), 0), 1n, 0n),
            Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)) == True{} : Bool}
        K.bool.case(U32.is_eq(o, c),
          {Nat.is_le(Bool.pick(Nat, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, Bool.pick(Cr.Cir.Cell, U32.is_eq(o, c), v, Cr.Cir.Cells.get(m, c))), Mc.F.static()), 0), 1n, 0n),
            Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)) == True{} : Bool},
          +heq =>
            %Equal.sym(Bool, U32.is_eq(o, c), True{}, heq) :
              {Nat.is_le(Bool.pick(Nat, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, Bool.pick(Cr.Cir.Cell, _, v, Cr.Cir.Cells.get(m, c))), Mc.F.static()), 0), 1n, 0n),
                Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)) == True{} : Bool}
            %Equal.sym(Bool, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0), False{}, hns) :
              {Nat.is_le(Bool.pick(Nat, _, 1n, 0n), Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)) == True{} : Bool}
            ip.nat_le_0(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)),
          +hne =>
            %Equal.sym(Bool, U32.is_eq(o, c), False{}, hne) :
              {Nat.is_le(Bool.pick(Nat, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, Bool.pick(Cr.Cir.Cell, _, v, Cr.Cir.Cells.get(m, c))), Mc.F.static()), 0), 1n, 0n),
                Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)) == True{} : Bool}
            ip.nat_le_refl(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)))
      ip.nat_add_mono(Bool.pick(Nat, Hp.Fl(Cr.Cir.Cells.set(m, o, v), c, Mc.F.static()), 1n, 0n),
        Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n),
        R.Stat.go(k, Cr.Cir.Cells.set(m, o, v), U32.inc(c)), R.Stat.go(k, m, U32.inc(c)),
        hbit, ip.stat_go_set_ns(k, m, U32.inc(c), o, v, hns))

def ip.stat_go_snoc_ns(n: Nat, +m: Cr.Cir.Cells, +c: U32, +o: U32, +v: Cr.Cir.Cell,
  +eo: {Z.incn(n, c) == o : U32},
  +hns: {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0) == False{} : Bool}) ->
  {Nat.is_le(R.Stat.go(1n+n, Cr.Cir.Cells.set(m, o, v), c), R.Stat.go(n, m, c)) == True{} : Bool}:
  match n eo:
    case 0n eo:
      +eg = Lg.cells.get_set(m, o, v, c)
      +eq1 : {U32.is_eq(o, c) == True{} : Bool} = ip.u32_eq_of(o, c, Equal.sym(U32, c, o, eo))
      %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), c), Bool.pick(Cr.Cir.Cell, U32.is_eq(o, c), v, Cr.Cir.Cells.get(m, c)), eg) :
        {Nat.is_le(Nat.add(Bool.pick(Nat, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.static()), 0), 1n, 0n), 0n), 0n) == True{} : Bool}
      %Equal.sym(Bool, U32.is_eq(o, c), True{}, eq1) :
        {Nat.is_le(Nat.add(Bool.pick(Nat, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, Bool.pick(Cr.Cir.Cell, _, v, Cr.Cir.Cells.get(m, c))), Mc.F.static()), 0), 1n, 0n), 0n), 0n) == True{} : Bool}
      %Equal.sym(Bool, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0), False{}, hns) :
        {Nat.is_le(Nat.add(Bool.pick(Nat, _, 1n, 0n), 0n), 0n) == True{} : Bool}
      {==}
    case 1n++k eo:
      +eo2 : {Z.incn(k, U32.inc(c)) == o : U32} =
        Equal.trans(U32, Z.incn(k, U32.inc(c)), U32.inc(Z.incn(k, c)), o,
          Equal.trans(U32, Z.incn(k, U32.inc(c)), U32.add(U32.from_nat(k), U32.inc(c)), U32.inc(Z.incn(k, c)),
            Z.incn.add(k, U32.inc(c)),
            Equal.trans(U32, U32.add(U32.from_nat(k), U32.inc(c)), U32.inc(U32.add(U32.from_nat(k), c)), U32.inc(Z.incn(k, c)),
              Z.add.inc(U32.from_nat(k), c), Equal.cong(U32, U32, U32.inc, U32.add(U32.from_nat(k), c), Z.incn(k, c), Equal.sym(U32, Z.incn(k, c), U32.add(U32.from_nat(k), c), Z.incn.add(k, c))))),
          eo)
      +hbit = ip.stat_go_set_ns(1n, m, c, o, v, hns)
      +hb1 : {Nat.is_le(Bool.pick(Nat, Hp.Fl(Cr.Cir.Cells.set(m, o, v), c, Mc.F.static()), 1n, 0n),
          Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)) == True{} : Bool} =
        %N.add_zero(Bool.pick(Nat, Hp.Fl(Cr.Cir.Cells.set(m, o, v), c, Mc.F.static()), 1n, 0n)) :
          {Nat.is_le(_, Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)) == True{} : Bool}
        %N.add_zero(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)) :
          {Nat.is_le(Nat.add(Bool.pick(Nat, Hp.Fl(Cr.Cir.Cells.set(m, o, v), c, Mc.F.static()), 1n, 0n), 0n), _) == True{} : Bool}
        hbit
      ip.nat_add_mono(Bool.pick(Nat, Hp.Fl(Cr.Cir.Cells.set(m, o, v), c, Mc.F.static()), 1n, 0n),
        Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n),
        R.Stat.go(1n+k, Cr.Cir.Cells.set(m, o, v), U32.inc(c)), R.Stat.go(k, m, U32.inc(c)),
        hb1, ip.stat_go_snoc_ns(k, m, U32.inc(c), o, v, eo2, hns))

def ip.nat_sub_succ_l(a: Nat, b: Nat, h: N.Le(b, a)) -> {Nat.sub(1n+a, b) == 1n+Nat.sub(a, b) : Nat}:
  match a b h:
    case 0n 0n _: {==}
    case 0n 1n+bp h: Empty.absurd({Nat.sub(1n, 1n+bp) == 1n+0n : Nat}, h)
    case 1n+_ 0n _: {==}
    case 1n+ap 1n+bp h: ip.nat_sub_succ_l(ap, bp, h)

def ip.stat_make_le.z(z: Bool, +x: Hp.Cx, st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hr: {Hp.Room(x, st, L) == True{} : Bool},
  +hns: {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0) == False{} : Bool}) ->
  {Nat.is_le(R.Stat(R.Make.st.of(z, st, r, v)), R.Stat(st)) == True{} : Bool}:
  match z st hr:
    case False{} Cr.Cir.State{_, +cells, +free, +next, +fi, _, _, _, _, _, _} _:
      ip.stat_go_set_ns(Nat.sub(U32.to_nat(next), U32.to_nat(fi)), cells, fi, free, v, hns)
    case True{} Cr.Cir.State{+regs, +cells, +free, +next, +fi, +im, +pg, +lim, +inp, +ou, +on} hr:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}
      ip.fix_elim(x, s0, {Nat.is_le(R.Stat(R.Make.st.of(True{}, s0, r, v)), R.Stat(s0)) == True{} : Bool},
        ip.room_fix(x, s0, L, hr),
        +_ => +_ => +efi => +_ => +hfinx => +hnxle => +_ =>
          +hfi : N.Le(U32.to_nat(fi), U32.to_nat(next)) =
            (%efi : N.Le(U32.to_nat(_), U32.to_nat(next)); Z.le.of(Hp.Cx.fi(x), next, hfinx))
          +einc = ip.u32_inc_nat_of_le268(next, hnxle)
          +esub : {Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(fi)) == 1n+Nat.sub(U32.to_nat(next), U32.to_nat(fi)) : Nat} =
            Equal.trans(Nat, Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(fi)), Nat.sub(1n+U32.to_nat(next), U32.to_nat(fi)),
              1n+Nat.sub(U32.to_nat(next), U32.to_nat(fi)),
              Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(fi)), U32.to_nat(U32.inc(next)), 1n+U32.to_nat(next), einc),
              ip.nat_sub_succ_l(U32.to_nat(next), U32.to_nat(fi), hfi))
          +eo = Z.incn.sub(next, fi, hfi)
          %Equal.sym(Nat, Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(fi)), 1n+Nat.sub(U32.to_nat(next), U32.to_nat(fi)), esub) :
            {Nat.is_le(R.Stat.go(_, Cr.Cir.Cells.set(cells, next, v), fi), R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(fi)), cells, fi)) == True{} : Bool}
          ip.stat_go_snoc_ns(Nat.sub(U32.to_nat(next), U32.to_nat(fi)), cells, fi, next, v, eo, hns))

def ip.alloc_post_make(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +r: Nat, +v: Cr.Cir.Cell, +ps: List<&2, Hp.Rt>, +t: Bk.Term,
  +hs: {FHeap(x, crg, st, L, List.append(&2, Hp.Rt, ps, rs), fs, chs) == True{} : Bool},
  +hn: {U32.is_le(Lg.St.next(R.Make.st(st, r, v)), 268435456) == True{} : Bool},
  +hns: {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0) == False{} : Bool},
  +hc: {U32.is_eq(Cr.Cir.Cell.get(1n, v), 1) &&
    Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), v), R.Alloc.cell(st)) &&
    R.Node.ok(x, HSt(crg, R.Make.st(st, r, v)), R.Alloc.cell(st), ps, t) == True{} : Bool}) ->
  {AllocPost(x, crg, st, R.Make.st(st, r, v), L, Con{R.Alloc.cell(st), L},
    Con{Hp.Rt{R.Alloc.cell(st), 0n, t}, rs}, fs, chs, [r], 1n+List.length(&2, U32, L)) == True{} : Bool}:
  +st2 = R.Make.st(st, r, v)
  +sv = HSt(crg, st)
  +hroom = ip.h_room(x, sv, L, List.append(&2, Hp.Rt, ps, rs), fs, chs, hs)
  +hh2 = ip.h_node(x, crg, st, L, rs, fs, chs, r, v, ps, t, hs, hn, hc)
  +hsm2 = ip.make_same(U32.is_zero(Lg.St.free(st)), st, r, v, [r], ip.or_l(Nat.is_eq(r, r), False{}, ip.nat_eq_refl(r)))
  ip.fix_elim(x, sv,
    {AllocPost(x, crg, st, st2, L, Con{R.Alloc.cell(st), L}, Con{Hp.Rt{R.Alloc.cell(st), 0n, t}, rs}, fs, chs, [r], 1n+List.length(&2, U32, L)) == True{} : Bool},
    ip.room_fix(x, sv, L, hroom),
    +_ => +_ => +_ => +_ => +_ => +_ => +hlen0 =>
      +hlen : {List.length(&2, U32, crg) == Mc.Mach.regs() : Nat} =
        (%ip.hst_regs(crg, st) : {List.length(&2, U32, _) == Mc.Mach.regs() : Nat}; hlen0)
      +em = ip.hst_make(crg, st, r, v, hlen)
      +sv2 = R.Make.st(sv, Mc.R.n(), v)
      +hhw_sv = ip.hw_make(x, sv, L, Mc.R.n(), v, hroom)
      +enx_sv2 = Equal.trans(U32, Lg.St.next(st2), Lg.St.next(HSt(crg, st2)), Lg.St.next(sv2),
        Equal.sym(U32, Lg.St.next(HSt(crg, st2)), Lg.St.next(st2), ip.hst_next(crg, st2)),
        Equal.trans(U32, Lg.St.next(HSt(crg, st2)), Lg.St.next(Lg.St.set(sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n()))), Lg.St.next(sv2),
          Equal.cong(Cr.Cir.State, U32, Lg.St.next, HSt(crg, st2), Lg.St.set(sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n())), em),
          Lg.next.set(sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n()))))
      +hhw2 : {R.Hw(st, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool} =
        %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(sv2), enx_sv2) :
          {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))) == True{} : Bool}
        %ip.hst_next(crg, st) :
          {Nat.is_le(U32.to_nat(Lg.St.next(sv2)), Nat.max(U32.to_nat(_), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))) == True{} : Bool}
        hhw_sv
      +hstat_sv = ip.stat_make_le.z(U32.is_zero(Lg.St.free(sv)), x, sv, L, Mc.R.n(), v, hroom, hns)
      +estat_sv2 = Equal.trans(Nat, R.Stat(st2), R.Stat(HSt(crg, st2)), R.Stat(sv2),
        Equal.sym(Nat, R.Stat(HSt(crg, st2)), R.Stat(st2), ip.hst_stat(crg, st2)),
        Equal.trans(Nat, R.Stat(HSt(crg, st2)), R.Stat(Lg.St.set(sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n()))), R.Stat(sv2),
          Equal.cong(Cr.Cir.State, Nat, R.Stat, HSt(crg, st2), Lg.St.set(sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n())), em),
          ip.stat_set(sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n()))))
      +hstat2 : {Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool} =
        %Equal.sym(Nat, R.Stat(st2), R.Stat(sv2), estat_sv2) : {Nat.is_le(_, R.Stat(st)) == True{} : Bool}
        %ip.hst_stat(crg, st) : {Nat.is_le(R.Stat(sv2), _) == True{} : Bool}
        hstat_sv
      +hgt : {U32.is_lt(Hp.Cx.im(x), R.Alloc.cell(st)) == True{} : Bool} =
        (%ip.alloc_cell_hst(crg, st) : {U32.is_lt(Hp.Cx.im(x), _) == True{} : Bool}; ip.fresh_gt_im(x, sv, L, hroom))
      +ecells = ip.make_cells(U32.is_zero(Lg.St.free(st)), st, r, v)
      +himg2 : {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} =
        %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), v), ecells) :
          {I.ImgOK.agree(x, Lg.St.cells(st), _) == True{} : Bool}
        I.img.put(x, Lg.St.cells(st), R.Alloc.cell(st), v, hgt)
      ip.alloc_post_mk(x, crg, st, st2, L, Con{R.Alloc.cell(st), L}, Con{Hp.Rt{R.Alloc.cell(st), 0n, t}, rs},
        fs, chs, [r], 1n+List.length(&2, U32, L), hh2, hsm2, ip.nat_le_refl(1n+List.length(&2, U32, L)), hhw2, hstat2, himg2))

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

def ip.fn_body(fn: Cr.Cir.Func) -> Cr.Cir.Stmt:
  match fn:
    case Cr.Cir.Func{_, _, b, _, _}: b

# Lift DecOk to helper frame (in_func = True)
def ip.dec_done_transfer(o: Cr.Cir.Out, +x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +sv1: Cr.Cir.State,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +ecrg: {List.set(&2, U32, Lg.St.regs(sv1), Mc.R.n(), Maybe.default(&2, U32, List.get(&2, U32, crg, Mc.R.n()), 0)) == crg : List<&2, U32>},
  +ecl: {Lg.St.cells(sv1) == Lg.St.cells(st) : Cr.Cir.Cells},
  +enx: {Lg.St.next(sv1) == Lg.St.next(st) : U32},
  +estat: {R.Stat(sv1) == R.Stat(st) : Nat},
  +elim: {Lg.St.limit(sv1) == Lg.St.limit(st) : U32},
  +einp: {Lg.St.input(sv1) == Lg.St.input(st) : List<&2, Word(8n)>},
  +efi: {Lg.St.first(sv1) == Lg.St.first(st) : U32},
  +eim: {Lg.St.image(sv1) == Lg.St.image(st) : U32},
  +eon: {Lg.St.outn(sv1) == Lg.St.outn(st) : U32},
  +eou: {Lg.St.out(sv1) == Lg.St.out(st) : List<&2, Word(8n)>},
  +elmn: {Lg.Lim(sv1) == Lg.Lim(st) : Nat},
  ok: Lg.Ok(Cr.Cir.exec.call.done(o, [], [], Lg.St.regs(sv1), [], False{}), Lg.Lim(sv1), 0n,
    st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(sv1, st2, L2, []) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(sv1)) && Nat.is_le(R.Stat(st2), R.Stat(sv1)) &&
      I.ImgOK.agree(x, Lg.St.cells(sv1), Lg.St.cells(st2)) == True{} : Bool}, Lg.No)) ->
  Lg.Ok(Cr.Cir.exec.call.done(o, [], [], Lg.St.regs(st), [], False{}), Lg.Lim(st), 0n,
    st2 => &L2:List<&2, U32> -> {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, []) == True{} : Bool}, Lg.No):
  match o ok:
    case Cr.Cir.Out.next{Cr.Cir.State{_, +cl2, +fr2, +nx2, +fi2, +im2, +pg2, +lm2, +in2, +ou2, +on2}} ok:
      +st2 : Cr.Cir.State = Cr.Cir.State{Lg.St.regs(st), cl2, fr2, nx2, fi2, im2, pg2, lm2, in2, ou2, on2}
      +sv2 : Cr.Cir.State = Cr.Cir.State{Lg.St.regs(sv1), cl2, fr2, nx2, fi2, im2, pg2, lm2, in2, ou2, on2}
      ip.elim(List<&2, U32>,
        L2 => {Hp.H(x, sv2, L2, rs, fs, chs) && R.Kept(sv1, sv2, L2, []) && R.Shrunk(L2, L) &&
          U32.is_eq(nx2, Lg.St.next(sv1)) && Nat.is_le(R.Stat(sv2), R.Stat(sv1)) &&
          I.ImgOK.agree(x, Lg.St.cells(sv1), cl2) == True{} : Bool},
        &L2:List<&2, U32> -> {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, []) == True{} : Bool},
        ok, +L2 => +hp =>
          +h5 = ip.and_l(Hp.H(x, sv2, L2, rs, fs, chs) && R.Kept(sv1, sv2, L2, []) && R.Shrunk(L2, L) &&
            U32.is_eq(nx2, Lg.St.next(sv1)) && Nat.is_le(R.Stat(sv2), R.Stat(sv1)), I.ImgOK.agree(x, Lg.St.cells(sv1), cl2), hp)
          +himg = ip.and_r(Hp.H(x, sv2, L2, rs, fs, chs) && R.Kept(sv1, sv2, L2, []) && R.Shrunk(L2, L) &&
            U32.is_eq(nx2, Lg.St.next(sv1)) && Nat.is_le(R.Stat(sv2), R.Stat(sv1)), I.ImgOK.agree(x, Lg.St.cells(sv1), cl2), hp)
          +h4 = ip.and_l(Hp.H(x, sv2, L2, rs, fs, chs) && R.Kept(sv1, sv2, L2, []) && R.Shrunk(L2, L) && U32.is_eq(nx2, Lg.St.next(sv1)), Nat.is_le(R.Stat(sv2), R.Stat(sv1)), h5)
          +hstat = ip.and_r(Hp.H(x, sv2, L2, rs, fs, chs) && R.Kept(sv1, sv2, L2, []) && R.Shrunk(L2, L) && U32.is_eq(nx2, Lg.St.next(sv1)), Nat.is_le(R.Stat(sv2), R.Stat(sv1)), h5)
          +h3 = ip.and_l(Hp.H(x, sv2, L2, rs, fs, chs) && R.Kept(sv1, sv2, L2, []) && R.Shrunk(L2, L), U32.is_eq(nx2, Lg.St.next(sv1)), h4)
          +hnx = ip.and_r(Hp.H(x, sv2, L2, rs, fs, chs) && R.Kept(sv1, sv2, L2, []) && R.Shrunk(L2, L), U32.is_eq(nx2, Lg.St.next(sv1)), h4)
          +h2 = ip.and_l(Hp.H(x, sv2, L2, rs, fs, chs) && R.Kept(sv1, sv2, L2, []), R.Shrunk(L2, L), h3)
          +hsh = ip.and_r(Hp.H(x, sv2, L2, rs, fs, chs) && R.Kept(sv1, sv2, L2, []), R.Shrunk(L2, L), h3)
          +hhv = ip.and_l(Hp.H(x, sv2, L2, rs, fs, chs), R.Kept(sv1, sv2, L2, []), h2)
          +hkp = ip.and_r(Hp.H(x, sv2, L2, rs, fs, chs), R.Kept(sv1, sv2, L2, []), h2)
          +hag = ip.and_l(Hp.Agree(L2, Lg.St.cells(sv1), cl2), R.Same(sv1, sv2, []), hkp)
          +hsm = ip.and_r(Hp.Agree(L2, Lg.St.cells(sv1), cl2), R.Same(sv1, sv2, []), hkp)
          +hh2 = Hp.h.set(x, sv2, L2, rs, fs, chs, Mc.R.n(), Maybe.default(&2, U32, List.get(&2, U32, crg, Mc.R.n()), 0), hhv, {==})
          +hh_st2 : {FHeap(x, crg, st2, L2, rs, fs, chs) == True{} : Bool} =
            (%Equal.cong(List<&2, U32>, Cr.Cir.State, rs0 => Cr.Cir.State{rs0, cl2, fr2, nx2, fi2, im2, pg2, lm2, in2, ou2, on2},
              List.set(&2, U32, Lg.St.regs(sv1), Mc.R.n(), Maybe.default(&2, U32, List.get(&2, U32, crg, Mc.R.n()), 0)), crg, ecrg) :
              {Hp.H(x, _, L2, rs, fs, chs) == True{} : Bool}; hh2)
          +hag_st2 : {Hp.Agree(L2, Lg.St.cells(st), cl2) == True{} : Bool} = (%ecl : {Hp.Agree(L2, _, cl2) == True{} : Bool}; hag)
          +himg_st2 : {I.ImgOK.agree(x, Lg.St.cells(st), cl2) == True{} : Bool} = (%ecl : {I.ImgOK.agree(x, _, cl2) == True{} : Bool}; himg)
          +hnx_st2 : {U32.is_eq(nx2, Lg.St.next(st)) == True{} : Bool} = (%enx : {U32.is_eq(nx2, _) == True{} : Bool}; hnx)
          +hstat_st2 : {Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool} = (%estat : {Nat.is_le(R.Stat(st2), _) == True{} : Bool}; hstat)
          ip.same_elim(sv1, sv2, [], &L2:List<&2, U32> -> {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, []) == True{} : Bool}, hsm,
            +_ => +el2 => +ei2 => +ef2 => +em2 => +en2 => +eo2 =>
              +hsm_st2 = ip.same_mk(st, st2, [], ip.regs_kept_refl(Lg.St.regs(st), [], 0n),
                Equal.trans(U32, lm2, Lg.St.limit(sv1), Lg.St.limit(st), el2, elim),
                Equal.trans(List<&2, Word(8n)>, in2, Lg.St.input(sv1), Lg.St.input(st), ei2, einp),
                Equal.trans(U32, fi2, Lg.St.first(sv1), Lg.St.first(st), ef2, efi),
                Equal.trans(U32, im2, Lg.St.image(sv1), Lg.St.image(st), em2, eim),
                Equal.trans(U32, on2, Lg.St.outn(sv1), Lg.St.outn(st), en2, eon),
                Equal.trans(List<&2, Word(8n)>, ou2, Lg.St.out(sv1), Lg.St.out(st), eo2, eou))
              (L2,
                ip.and_i(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
                  U32.is_eq(nx2, Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)), I.ImgOK.agree(x, Lg.St.cells(st), cl2),
                ip.and_i(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
                  U32.is_eq(nx2, Lg.St.next(st)), Nat.is_le(R.Stat(st2), R.Stat(st)),
                ip.and_i(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L), U32.is_eq(nx2, Lg.St.next(st)),
                ip.and_i(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []), R.Shrunk(L2, L),
                ip.and_i(FHeap(x, crg, st2, L2, rs, fs, chs), R.Kept(st, st2, L2, []), hh_st2,
                  ip.and_i(Hp.Agree(L2, Lg.St.cells(st), cl2), R.Same(st, st2, []), hag_st2, hsm_st2)),
                  hsh), hnx_st2), hstat_st2), himg_st2))))
    case Cr.Cir.Out.out_of_memory{} ok: Empty.absurd(Empty, ok)
    case Cr.Cir.Out.not_done{} ok: Empty.absurd(Empty, ok)
    case Cr.Cir.Out.halt{_, _} ok: Empty.absurd(Empty, ok)
    case Cr.Cir.Out.br{_, _} ok: Empty.absurd(Empty, ok)
    case Cr.Cir.Out.trap{} ok: Empty.absurd(Empty, ok)

def ip.dec_fuel_go(+f: Nat, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +sv1: Cr.Cir.State,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +r: Nat, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hreg1: {Lg.Reg(sv1, Mc.R.n()) == Some{c} : Maybe<&2, U32>},
  +ecrg: {List.set(&2, U32, Lg.St.regs(sv1), Mc.R.n(), Maybe.default(&2, U32, List.get(&2, U32, crg, Mc.R.n()), 0)) == crg : List<&2, U32>},
  +eh: {HSt(Lg.St.regs(sv1), st) == sv1 : Cr.Cir.State},
  ok: Lg.Ok(Cr.Cir.exec.go(f, R.Funcs(extra), False{}, Mc.M.dec(Mc.R.n()), sv1), Lg.Lim(sv1), 0n,
    st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(sv1, st2, L2, []) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(sv1)) && Nat.is_le(R.Stat(st2), R.Stat(sv1)) &&
      I.ImgOK.agree(x, Lg.St.cells(sv1), Lg.St.cells(st2)) == True{} : Bool}, Lg.No)) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.dec(r), st, 0n,
    st2 => &L2:List<&2, U32> -> {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, []) == True{} : Bool}, Lg.No):
  match f:
    case 0n:
      Empty.absurd(Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.dec(r), st, 0n,
        st2 => &L2:List<&2, U32> -> {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, []) == True{} : Bool}, Lg.No), ok)
    case 1n++fp:
      match st:
        case Cr.Cir.State{+regs, +cells, +free, +next, +fi, +im, +pg, +lim, +inp, +ou, +on}:
          +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}
          +sv1c : Cr.Cir.State = Cr.Cir.State{Lg.St.regs(sv1), cells, free, next, fi, im, pg, lim, inp, ou, on}
          ok_c : Lg.Ok(Cr.Cir.exec.go(1n+fp, R.Funcs(extra), False{}, Mc.M.dec(Mc.R.n()), sv1c), Lg.Lim(sv1c), 0n,
              st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(sv1c, st2, L2, []) && R.Shrunk(L2, L) &&
                U32.is_eq(Lg.St.next(st2), Lg.St.next(sv1c)) && Nat.is_le(R.Stat(st2), R.Stat(sv1c)) &&
                I.ImgOK.agree(x, Lg.St.cells(sv1c), Lg.St.cells(st2)) == True{} : Bool}, Lg.No) =
            (%Equal.sym(Cr.Cir.State, sv1c, sv1, eh) :
              Lg.Ok(Cr.Cir.exec.go(1n+fp, R.Funcs(extra), False{}, Mc.M.dec(Mc.R.n()), _), Lg.Lim(_), 0n,
                st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(_, st2, L2, []) && R.Shrunk(L2, L) &&
                  U32.is_eq(Lg.St.next(st2), Lg.St.next(_)) && Nat.is_le(R.Stat(st2), R.Stat(_)) &&
                  I.ImgOK.agree(x, Lg.St.cells(_), Lg.St.cells(st2)) == True{} : Bool}, Lg.No); ok)
          +hreg1c : {Lg.Reg(sv1c, Mc.R.n()) == Some{c} : Maybe<&2, U32>} =
            (%Equal.sym(Cr.Cir.State, sv1c, sv1, eh) : {Lg.Reg(_, Mc.R.n()) == Some{c} : Maybe<&2, U32>}; hreg1)
          +cst : Cr.Cir.State = Cr.Cir.State{List.append(&2, U32, [c], List.replicate(U32, 1n, 0)), cells, free, next, fi, im, pg, lim, inp, ou, on}
          +body = ip.fn_body(Mc.Fn.dec())
          +o = Cr.Cir.exec.go(fp, R.Funcs(extra), True{}, body, cst)
          ok_o : Lg.Ok(Cr.Cir.exec.call.done(o, [], [], Lg.St.regs(sv1c), [], False{}), Lg.Lim(sv1c), 0n,
              st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(sv1c, st2, L2, []) && R.Shrunk(L2, L) &&
                U32.is_eq(Lg.St.next(st2), Lg.St.next(sv1c)) && Nat.is_le(R.Stat(st2), R.Stat(sv1c)) &&
                I.ImgOK.agree(x, Lg.St.cells(sv1c), Lg.St.cells(st2)) == True{} : Bool}, Lg.No) =
            (%hreg1c : Lg.Ok(Cr.Cir.exec.call.of(Some{Mc.Fn.dec()}, Cr.Cir.eval.many.cons(_, Some{[]}), [], False{}, sv1c,
                b => cs => Cr.Cir.exec.go(fp, R.Funcs(extra), True{}, b, cs)), Lg.Lim(sv1c), 0n,
              st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(sv1c, st2, L2, []) && R.Shrunk(L2, L) &&
                U32.is_eq(Lg.St.next(st2), Lg.St.next(sv1c)) && Nat.is_le(R.Stat(st2), R.Stat(sv1c)) &&
                I.ImgOK.agree(x, Lg.St.cells(sv1c), Lg.St.cells(st2)) == True{} : Bool}, Lg.No); ok_c)
          (1n+fp,
            %Equal.sym(Maybe<&2, U32>, Lg.Reg(s0, r), Some{c}, hr) :
              Lg.Ok(Cr.Cir.exec.call.of(Some{Mc.Fn.dec()}, Cr.Cir.eval.many.cons(_, Some{[]}), [], False{}, s0,
                b => cs => Cr.Cir.exec.go(fp, R.Funcs(extra), True{}, b, cs)), Lg.Lim(s0), 0n,
                st2 => &L2:List<&2, U32> -> {DecPost(x, crg, s0, st2, L, L2, rs, fs, chs, []) == True{} : Bool}, Lg.No)
            ip.dec_done_transfer(o, x, crg, s0, sv1c, L, rs, fs, chs, ecrg, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, ok_o))

def ip.tot_dec(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, hdec: DecOk(extra, x), +crg: List<&2, U32>, st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +r: Nat, +c: U32, +d: Nat, +t: Bk.Term,
  +hs: {FHeap(x, crg, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool},
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.dec(r), st, 0n,
    st2 => &L2:List<&2, U32> -> {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, []) == True{} : Bool}, Lg.No):
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +fi, +im, +pg, +lim, +inp, +ou, +on}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}
      +sv : Cr.Cir.State = Cr.Cir.State{crg, cells, free, next, fi, im, pg, lim, inp, ou, on}
      ip.fix_elim(x, sv,
        Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.dec(r), s0, 0n,
          st2 => &L2:List<&2, U32> -> {DecPost(x, crg, s0, st2, L, L2, rs, fs, chs, []) == True{} : Bool}, Lg.No),
        ip.room_fix(x, sv, L, ip.h_room(x, sv, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs, hs)),
        +_ => +_ => +_ => +_ => +_ => +_ => +hlen =>
          +hrn : {Nat.is_lt(Mc.R.n(), Lg.St.nregs(sv)) == True{} : Bool} =
            (%Equal.sym(Nat, List.length(&2, U32, crg), Mc.Mach.regs(), hlen) : {Nat.is_lt(Mc.R.n(), _) == True{} : Bool}; {==})
          +sv1 = Lg.St.set(sv, Mc.R.n(), c)
          +hs1 = Hp.h.set(x, sv, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs, Mc.R.n(), c, hs, {==})
          +hreg1 : {Lg.Reg(sv1, Mc.R.n()) == Some{c} : Maybe<&2, U32>} = Lg.reg.set(sv, Mc.R.n(), c, Mc.R.n(), hrn)
          +hlr : {Nat.is_lt(Mc.R.n(), List.length(&2, U32, crg)) == True{} : Bool} =
            (%Equal.sym(Nat, List.length(&2, U32, crg), Mc.Mach.regs(), hlen) : {Nat.is_lt(Mc.R.n(), _) == True{} : Bool}; {==})
          +ecrg = ip.list_set_set_get(crg, Mc.R.n(), c, hlr)
          td = hdec(sv1, L, rs, fs, chs, Mc.R.n(), c, d, t, hs1, hreg1)
          ip.elim(Nat,
            fd => Lg.Ok(Cr.Cir.exec.go(fd, R.Funcs(extra), False{}, Mc.M.dec(Mc.R.n()), sv1), Lg.Lim(sv1), 0n,
              st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(sv1, st2, L2, []) && R.Shrunk(L2, L) &&
                U32.is_eq(Lg.St.next(st2), Lg.St.next(sv1)) && Nat.is_le(R.Stat(st2), R.Stat(sv1)) &&
                I.ImgOK.agree(x, Lg.St.cells(sv1), Lg.St.cells(st2)) == True{} : Bool}, Lg.No),
            Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.dec(r), s0, 0n,
              st2 => &L2:List<&2, U32> -> {DecPost(x, crg, s0, st2, L, L2, rs, fs, chs, []) == True{} : Bool}, Lg.No),
            td, fd => okd => ip.dec_fuel_go(fd, extra, x, crg, s0, sv1, L, rs, fs, chs, r, c, hr, hreg1, ecrg, {==}, okd)))

