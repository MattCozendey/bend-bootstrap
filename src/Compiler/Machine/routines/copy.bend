# compiler: layer B4, the proof of copy.spec
# ==========================================
#
# One def per law (M.copy: one tot.while whose invariant is the root's partial
# view (a field still to copy reads as the canonical substitution of its
# source part; share: view.deeper with canon.subst_below, or view.closed with
# canon.subst_closed for a STATIC source; local: canon.lift; past the locals:
# a poison); the measure is the source nodes still to copy).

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
import ../header/spec.bend as Hs
import ../canon/spec.bend as C
import ../am/spec.bend as A
import ../heap/spec.bend as Hp
import ../image/spec.bend as I
import ./spec.bend as R
import ../logic/impl.bend as LgP
import ../header/impl.bend as HsP
import ../canon/impl.bend as CP
import ../am/impl.bend as AP
import ../heap/view.bend as HpV
# import ../heap/count.bend as HpC
# import ../image/impl.bend as IP
# import ./prims.bend as RP
# import ./nth.bend as RN

# TEMP_STUBS_START
def I.img.table(x, m, t, h, ht): ?TODO
def I.img.frame(x, m, m2, h, a): ?TODO
def I.img.store(x, m, o, k, v, n): ?TODO
def I.img.put(x, m, o, v, n): ?TODO
def R.alloc.spec(x, st, L, r, hs, hr): ?TODO
def R.alloc.regs(st, r, q, hr): ?TODO
def R.alloc.cell(x, st, L, r, hs, hr): ?TODO
def R.release.spec(st, r, c, hr, hc): ?TODO
def R.nth.spec(x, st, ce, as, j, hc, he, hj, hl): ?TODO
# TEMP_STUBS_END

# =============================================================================
# Section 1: Basic Bool, Nat, Word/U32, List, Header/Bit helpers
# =============================================================================

def cp.tr(-A: Data, -P: A -> Type, -a: A, -b: A, +e: {a == b : A}, h: P(a)) -> P(b):
  %e : P(_)
  h

def cp.fromT(b: Bool, h: N.T(b)) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, h)

def cp.or_elim(a: Bool, b: Bool, -G: Type, +h: {Bool.or(a, b) == True{} : Bool},
  fa: @+ha: {a == True{} : Bool} -> G, fb: @+hb: {b == True{} : Bool} -> G) -> G:
  match a:
    case True{}:
      fa({==})
    case False{}:
      fb(h)

def cp.or_fl(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      h

def cp.or_fr(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      K.bool.tf({b == False{} : Bool}, h)

def cp.not_f_inv(a: Bool, +h: {Bool.not(a) == False{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.bool.tf({False{} == True{} : Bool}, h)

def cp.not_t_inv(a: Bool, +h: {Bool.not(a) == True{} : Bool}) -> {a == False{} : Bool}:
  K.bool.not_t(a, h)

def cp.beq_ok(a: Bool, b: Bool, +h: {Hp.V.beq(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.bool.ff({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.bool.ff({False{} == True{} : Bool}, h)

def cp.beq_refl(a: Bool) -> {Hp.V.beq(a, a) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def cp.some_eq(-A: Data, +a: A, +b: A, +e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  Equal.cong(Maybe<&2, A>, A, m => Maybe.default(&2, A, m, a), Some{a}, Some{b}, e)

def cp.none_ne_some(-A: Data, -G: Type, +a: A, +e: {None{} == Some{a} : Maybe<&2, A>}) -> G:
  Empty.absurd(G, (%e : K.maybe.T(A, _); Unit{}))

def cp.and_r_true(b: Bool) -> {Bool.and(b, True{}) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def cp.and_r_false(b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def cp.or_r_false(b: Bool) -> {Bool.or(b, False{}) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def cp.or_r_true(b: Bool) -> {Bool.or(b, True{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# Nat helpers
# -----------

def cp.nat_add_comm(+a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, N.add_zero(b))
    case 1n+p:
      %Equal.sym(Nat, Nat.add(p, b), Nat.add(b, p), cp.nat_add_comm(p, b)) : {1n+_ == Nat.add(b, 1n+p) : Nat}
      Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), N.add_succ_r(b, p))

def cp.nat_add_assoc(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), cp.nat_add_assoc(p, b, c))

def cp.nat_le_refl(+a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  cp.fromT(Nat.is_le(a, a), N.le_refl(a))

def cp.nat_le_trans(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_le(a, b) == True{} : Bool},
  +h2: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_le(a, c) == True{} : Bool}:
  cp.fromT(Nat.is_le(a, c), N.le_trans(a, b, c, N.toLe(a, b, h1), N.toLe(b, c, h2)))

def cp.nat_lt_of_le_succ(a: Nat, b: Nat, h: N.Le(1n+a, b)) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({False{} == True{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      Empty.absurd({False{} == True{} : Bool}, h)
    case 1n+p 1n+q:
      cp.nat_lt_of_le_succ(p, q, h)

def cp.nat_le_succ_of_lt(a: Nat, b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> N.Le(1n+a, b):
  match a b:
    case 0n 0n:
      K.bool.ff(N.Le(1n, 0n), h)
    case 0n 1n+q:
      N.le_zero(q)
    case 1n+p 0n:
      K.bool.ff(N.Le(2n+p, 0n), h)
    case 1n+p 1n+q:
      cp.nat_le_succ_of_lt(p, q, h)

def cp.nat_le_of_lt(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  cp.fromT(Nat.is_le(a, b), N.weaken(a, b, cp.nat_le_succ_of_lt(a, b, h)))

def cp.nat_le_of_not_lt(a: Nat, b: Nat, +h: {Nat.is_lt(a, b) == False{} : Bool}) -> {Nat.is_le(b, a) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      K.bool.tf({Nat.is_le(1n+q, 0n) == True{} : Bool}, h)
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      cp.nat_le_of_not_lt(p, q, h)

def cp.nat_lt_of_not_le(a: Nat, b: Nat, +h: {Nat.is_le(a, b) == False{} : Bool}) -> {Nat.is_lt(b, a) == True{} : Bool}:
  match a b:
    case 0n 0n:
      K.bool.tf({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 0n 1n+q:
      K.bool.tf({Nat.is_lt(1n+q, 0n) == True{} : Bool}, h)
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      cp.nat_lt_of_not_le(p, q, h)

def cp.nat_sub_add(+a: Nat, +b: Nat, h: N.Le(a, b)) -> {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      Empty.absurd({1n+Nat.add(p, 0n) == 0n : Nat}, h)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, Nat.sub(q, p)), q, cp.nat_sub_add(p, q, h))

def cp.nat_add_sub_cancel(+a: Nat, +b: Nat) -> {Nat.sub(Nat.add(a, b), a) == b : Nat}:
  match a:
    case 0n:
      match b:
        case 0n:
          {==}
        case 1n+_:
          {==}
    case 1n+p:
      cp.nat_add_sub_cancel(p, b)

def cp.nat_sub_zero(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def cp.nat_sub_succ_l(+a: Nat, +b: Nat, h: N.Le(a, b)) -> {Nat.sub(1n+b, a) == 1n+Nat.sub(b, a) : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      Empty.absurd({Nat.sub(0n, p) == 1n+0n : Nat}, h)
    case 1n+p 1n+q:
      cp.nat_sub_succ_l(p, q, h)

def cp.nat_le_add_both(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h1: N.Le(a, b), h2: N.Le(c, d)) ->
  N.Le(Nat.add(a, c), Nat.add(b, d)):
  N.add_mono(a, b, c, d, h1, h2)

def cp.nat_max_le_l(+a: Nat, +b: Nat) -> {Nat.is_le(a, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      cp.nat_le_refl(p)
    case 1n+p 1n+q:
      cp.nat_max_le_l(p, q)

def cp.nat_max_le_r(+a: Nat, +b: Nat) -> {Nat.is_le(b, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      cp.nat_le_refl(q)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      cp.nat_max_le_r(p, q)

def cp.nat_max_lub(+a: Nat, +b: Nat, +c: Nat, +ha: {Nat.is_le(a, c) == True{} : Bool},
  +hb: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_le(Nat.max(a, b), c) == True{} : Bool}:
  match a b:
    case 0n 0n:
      ha
    case 0n 1n+q:
      hb
    case 1n+p 0n:
      ha
    case 1n+p 1n+q:
      match c:
        case 0n:
          K.bool.ff({Nat.is_le(1n+Nat.max(p, q), 0n) == True{} : Bool}, ha)
        case 1n+r:
          cp.nat_max_lub(p, q, r, ha, hb)

# Word and U32 helpers
# --------------------

def cp.word_ones(n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{True{}, cp.word_ones(p)}

def cp.word_and_zero(+n: Nat, +w: Word(n)) -> {Word.and(n, w, K.word.zero(n)) == K.word.zero(n) : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{b, t}:
          %Equal.sym(Bool, Bool.and(b, False{}), False{}, cp.and_r_false(b)) :
            {WCon{_, Word.and(p, t, K.word.zero(p))} == WCon{False{}, K.word.zero(p)} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
            Word.and(p, t, K.word.zero(p)), K.word.zero(p), cp.word_and_zero(p, t))

def cp.word_and_ones(+n: Nat, +w: Word(n)) -> {Word.and(n, w, cp.word_ones(n)) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{b, t}:
          %Equal.sym(Bool, Bool.and(b, True{}), b, cp.and_r_true(b)) :
            {WCon{_, Word.and(p, t, cp.word_ones(p))} == WCon{b, t} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), z => WCon{b, z},
            Word.and(p, t, cp.word_ones(p)), t, cp.word_and_ones(p, t))

def cp.word_or_zero(+n: Nat, +w: Word(n)) -> {Word.or(n, w, K.word.zero(n)) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{b, t}:
          %Equal.sym(Bool, Bool.or(b, False{}), b, cp.or_r_false(b)) :
            {WCon{_, Word.or(p, t, K.word.zero(p))} == WCon{b, t} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), z => WCon{b, z},
            Word.or(p, t, K.word.zero(p)), t, cp.word_or_zero(p, t))

def cp.u32_and_ones(+x: U32) -> {U32.and(x, 4294967295) == x : U32}:
  match x:
    case U32{w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, w, cp.word_ones(32n)), w, cp.word_and_ones(32n, w))

def cp.pick_val(+c: Bool, +a: U32, +b: U32) ->
  {U32.or(U32.and(a, U32.sub(0, Bool.to_u32(c))), U32.and(b, U32.sub(Bool.to_u32(c), 1))) == Bool.pick(U32, c, a, b) : U32}:
  match c:
    case True{}:
      %Equal.sym(U32, U32.and(a, 4294967295), a, cp.u32_and_ones(a)) :
        {U32.or(_, U32.and(b, 0)) == a : U32}
      %Equal.sym(U32, U32.and(b, 0), 0, Hs.mask.and_zero(b)) :
        {U32.or(a, _) == a : U32}
      Hs.mask.or_zero(a)
    case False{}:
      %Equal.sym(U32, U32.and(a, 0), 0, Hs.mask.and_zero(a)) :
        {U32.or(_, U32.and(b, 4294967295)) == b : U32}
      %Equal.sym(U32, U32.and(b, 4294967295), b, cp.u32_and_ones(b)) :
        {U32.or(0, _) == b : U32}
      Hs.mask.zero_or(b)

def cp.u32_and_255_b(+b: Bool) ->
  {Bool.or(Bool.and(b, True{}), False{}) == Bool.and(b, True{}) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def cp.u32_and_255_hi(+b: Bool) ->
  {Bool.or(Bool.and(b, False{}), Bool.and(b, True{})) == Bool.and(b, True{}) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def cp.u32_and_255_tail(+r: Word(24n)) ->
  {Word.and(24n, r, K.word.zero(24n)) == Word.or(24n, Word.and(24n, r, K.word.zero(24n)), K.word.zero(24n)) : Word(24n)}:
  +ez = cp.word_and_zero(24n, r)
  %Equal.sym(Word(24n), Word.and(24n, r, K.word.zero(24n)), K.word.zero(24n), ez) :
    {_ == Word.or(24n, _, K.word.zero(24n)) : Word(24n)}
  {==}

def cp.u32_and_255_shrn(+b6: Bool, +b7: Bool, +r30: Word(30n)) ->
  {U32.and(U32{WCon{b6, WCon{b7, r30}}}, 3) == U32{WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), K.word.zero(30n)}}} : U32}:
  Equal.cong(Word(30n), U32, z => U32{WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), z}}},
    Word.and(30n, r30, K.word.zero(30n)), K.word.zero(30n), cp.word_and_zero(30n, r30))

def cp.u32_and_255_w(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool,
  +rest: Word(24n)) ->
  {U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, rest}}}}}}}}}, 255) ==
    U32.or(U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, rest}}}}}}}}}, 63),
      U32.shln(U32.and(U32.shrn(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, rest}}}}}}}}}, 6n), 3), 6n)) : U32}:
  +h = {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, rest}}}}}}}}} : U32}
  +r30 = Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, rest))))))
  +es = cp.u32_and_255_shrn(b6, b7, r30)
  %Equal.sym(U32, U32.and(U32.shrn(h, 6n), 3), U32{WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), K.word.zero(30n)}}}, es) :
    {U32.and(h, 255) == U32.or(U32.and(h, 63), U32.shln(_, 6n)) : U32}
  %cp.u32_and_255_b(b0) :
    {U32{WCon{_, WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, rest, K.word.zero(24n))}}}}}}}}} ==
     U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), Word.or(24n, Word.and(24n, rest, K.word.zero(24n)), K.word.zero(24n))}}}}}}}}} : U32}
  %cp.u32_and_255_b(b1) :
    {U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{_, WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, rest, K.word.zero(24n))}}}}}}}}} ==
     U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), Word.or(24n, Word.and(24n, rest, K.word.zero(24n)), K.word.zero(24n))}}}}}}}}} : U32}
  %cp.u32_and_255_b(b2) :
    {U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{_, WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, rest, K.word.zero(24n))}}}}}}}}} ==
     U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), Word.or(24n, Word.and(24n, rest, K.word.zero(24n)), K.word.zero(24n))}}}}}}}}} : U32}
  %cp.u32_and_255_b(b3) :
    {U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{_, WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, rest, K.word.zero(24n))}}}}}}}}} ==
     U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), Word.or(24n, Word.and(24n, rest, K.word.zero(24n)), K.word.zero(24n))}}}}}}}}} : U32}
  %cp.u32_and_255_b(b4) :
    {U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{_, WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, rest, K.word.zero(24n))}}}}}}}}} ==
     U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), Word.or(24n, Word.and(24n, rest, K.word.zero(24n)), K.word.zero(24n))}}}}}}}}} : U32}
  %cp.u32_and_255_b(b5) :
    {U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{_, WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, rest, K.word.zero(24n))}}}}}}}}} ==
     U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), Word.or(24n, Word.and(24n, rest, K.word.zero(24n)), K.word.zero(24n))}}}}}}}}} : U32}
  %cp.u32_and_255_hi(b6) :
    {U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{_, WCon{Bool.and(b7, True{}), Word.and(24n, rest, K.word.zero(24n))}}}}}}}}} ==
     U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), Word.or(24n, Word.and(24n, rest, K.word.zero(24n)), K.word.zero(24n))}}}}}}}}} : U32}
  %cp.u32_and_255_hi(b7) :
    {U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{_, Word.and(24n, rest, K.word.zero(24n))}}}}}}}}} ==
     U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), Word.or(24n, Word.and(24n, rest, K.word.zero(24n)), K.word.zero(24n))}}}}}}}}} : U32}
  Equal.cong(Word(24n), U32,
    z => U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), z}}}}}}}}},
    Word.and(24n, rest, K.word.zero(24n)), Word.or(24n, Word.and(24n, rest, K.word.zero(24n)), K.word.zero(24n)),
    cp.u32_and_255_tail(rest))

def cp.u32_and_255(+h: U32) ->
  {U32.and(h, 255) == U32.or(U32.and(h, 63), U32.shln(U32.and(U32.shrn(h, 6n), 3), 6n)) : U32}:
  match h:
    case U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, rest}}}}}}}}}:
      cp.u32_and_255_w(b0, b1, b2, b3, b4, b5, b6, b7, rest)

def cp.u32_and_512_b(b9: Bool) ->
  {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{Bool.and(b9, True{}), K.word.zero(22n)}}}}}}}}}}} ==
    Bool.pick(U32, U32.is_ne(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{Bool.and(b9, True{}), K.word.zero(22n)}}}}}}}}}}}, 0), 512, 0) : U32}:
  match b9:
    case True{}:
      {==}
    case False{}:
      {==}

def cp.u32_and_512_pick(+x: U32) ->
  {U32.and(x, 512) == Bool.pick(U32, U32.is_ne(U32.and(x, 512), 0), 512, 0) : U32}:
  match x:
    case U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{+b9, rest}}}}}}}}}}}:
      +f0 = cp.and_r_false(b0)
      +f1 = cp.and_r_false(b1)
      +f2 = cp.and_r_false(b2)
      +f3 = cp.and_r_false(b3)
      +f4 = cp.and_r_false(b4)
      +f5 = cp.and_r_false(b5)
      +f6 = cp.and_r_false(b6)
      +f7 = cp.and_r_false(b7)
      +f8 = cp.and_r_false(b8)
      +ez = cp.word_and_zero(22n, rest)
      +u = {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, rest}}}}}}}}}}} : U32}
      +w9 = {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{Bool.and(b9, True{}), K.word.zero(22n)}}}}}}}}}}} : U32}
      +ew = {Equal.cong(Word(22n), U32, z => U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{Bool.and(b9, True{}), z}}}}}}}}}}},
        Word.and(22n, rest, K.word.zero(22n)), K.word.zero(22n), ez) :
        {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{Bool.and(b9, True{}), Word.and(22n, rest, K.word.zero(22n))}}}}}}}}}}} == w9 : U32}}
      +eall = {(%Equal.sym(Bool, Bool.and(b0, False{}), False{}, f0) : {U32{WCon{_, WCon{Bool.and(b1, False{}), WCon{Bool.and(b2, False{}), WCon{Bool.and(b3, False{}), WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, True{}), Word.and(22n, rest, K.word.zero(22n))}}}}}}}}}}} == w9 : U32};
        %Equal.sym(Bool, Bool.and(b1, False{}), False{}, f1) : {U32{WCon{False{}, WCon{_, WCon{Bool.and(b2, False{}), WCon{Bool.and(b3, False{}), WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, True{}), Word.and(22n, rest, K.word.zero(22n))}}}}}}}}}}} == w9 : U32};
        %Equal.sym(Bool, Bool.and(b2, False{}), False{}, f2) : {U32{WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b3, False{}), WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, True{}), Word.and(22n, rest, K.word.zero(22n))}}}}}}}}}}} == w9 : U32};
        %Equal.sym(Bool, Bool.and(b3, False{}), False{}, f3) : {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, True{}), Word.and(22n, rest, K.word.zero(22n))}}}}}}}}}}} == w9 : U32};
        %Equal.sym(Bool, Bool.and(b4, False{}), False{}, f4) : {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, True{}), Word.and(22n, rest, K.word.zero(22n))}}}}}}}}}}} == w9 : U32};
        %Equal.sym(Bool, Bool.and(b5, False{}), False{}, f5) : {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, True{}), Word.and(22n, rest, K.word.zero(22n))}}}}}}}}}}} == w9 : U32};
        %Equal.sym(Bool, Bool.and(b6, False{}), False{}, f6) : {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, True{}), Word.and(22n, rest, K.word.zero(22n))}}}}}}}}}}} == w9 : U32};
        %Equal.sym(Bool, Bool.and(b7, False{}), False{}, f7) : {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, True{}), Word.and(22n, rest, K.word.zero(22n))}}}}}}}}}}} == w9 : U32};
        %Equal.sym(Bool, Bool.and(b8, False{}), False{}, f8) : {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b9, True{}), Word.and(22n, rest, K.word.zero(22n))}}}}}}}}}}} == w9 : U32};
        ew) : {U32.and(u, 512) == w9 : U32}}
      %Equal.sym(U32, U32.and(u, 512), w9, eall) :
        {_ == Bool.pick(U32, U32.is_ne(_, 0), 512, 0) : U32}
      cp.u32_and_512_b(b9)

def cp.word_shr_pad1(+n: Nat, +w: Word(n)) -> {Word.to_nat(1n+n, Word.shr.pad(n, w)) == Word.to_nat(n, w) : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{False{}, t}:
          Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(1n+p, Word.shr.pad(p, t)), Word.to_nat(p, t), cp.word_shr_pad1(p, t))
        case WCon{True{}, t}:
          Equal.cong(Nat, Nat, z => 1n+Nat.double(z), Word.to_nat(1n+p, Word.shr.pad(p, t)), Word.to_nat(p, t), cp.word_shr_pad1(p, t))

def cp.word_to_nat_lt(+n: Nat, +w: Word(n)) -> N.Le(1n+Word.to_nat(n, w), N.D(n, 1n)):
  match n:
    case 0n:
      match w:
        case WNil{}:
          Unit{}
    case 1n+p:
      match w:
        case WCon{False{}, t}:
          +ih = cp.word_to_nat_lt(p, t)
          N.weaken(1n+Nat.double(Word.to_nat(p, t)), Nat.double(N.D(p, 1n)),
            N.double_mono(1n+Word.to_nat(p, t), N.D(p, 1n), ih))
        case WCon{True{}, t}:
          +ih = cp.word_to_nat_lt(p, t)
          N.double_mono(1n+Word.to_nat(p, t), N.D(p, 1n), ih)

def cp.u32_shrn_13_lt_w(+w: Word(19n)) -> N.Le(1n+Word.to_nat(32n,
  Word.shr.pad(31n, Word.shr.pad(30n, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n,
  Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, Word.shr.pad(23n, Word.shr.pad(22n,
  Word.shr.pad(21n, Word.shr.pad(20n, Word.shr.pad(19n, w)))))))))))))), N.D(19n, 1n)):
  +w1 = Word.shr.pad(19n, w)
  +w2 = Word.shr.pad(20n, w1)
  +w3 = Word.shr.pad(21n, w2)
  +w4 = Word.shr.pad(22n, w3)
  +w5 = Word.shr.pad(23n, w4)
  +w6 = Word.shr.pad(24n, w5)
  +w7 = Word.shr.pad(25n, w6)
  +w8 = Word.shr.pad(26n, w7)
  +w9 = Word.shr.pad(27n, w8)
  +w10 = Word.shr.pad(28n, w9)
  +w11 = Word.shr.pad(29n, w10)
  +w12 = Word.shr.pad(30n, w11)
  +w13 = Word.shr.pad(31n, w12)
  +e = Equal.trans(Nat, Word.to_nat(32n, w13), Word.to_nat(31n, w12), Word.to_nat(19n, w), cp.word_shr_pad1(31n, w12),
       Equal.trans(Nat, Word.to_nat(31n, w12), Word.to_nat(30n, w11), Word.to_nat(19n, w), cp.word_shr_pad1(30n, w11),
       Equal.trans(Nat, Word.to_nat(30n, w11), Word.to_nat(29n, w10), Word.to_nat(19n, w), cp.word_shr_pad1(29n, w10),
       Equal.trans(Nat, Word.to_nat(29n, w10), Word.to_nat(28n, w9), Word.to_nat(19n, w), cp.word_shr_pad1(28n, w9),
       Equal.trans(Nat, Word.to_nat(28n, w9), Word.to_nat(27n, w8), Word.to_nat(19n, w), cp.word_shr_pad1(27n, w8),
       Equal.trans(Nat, Word.to_nat(27n, w8), Word.to_nat(26n, w7), Word.to_nat(19n, w), cp.word_shr_pad1(26n, w7),
       Equal.trans(Nat, Word.to_nat(26n, w7), Word.to_nat(25n, w6), Word.to_nat(19n, w), cp.word_shr_pad1(25n, w6),
       Equal.trans(Nat, Word.to_nat(25n, w6), Word.to_nat(24n, w5), Word.to_nat(19n, w), cp.word_shr_pad1(24n, w5),
       Equal.trans(Nat, Word.to_nat(24n, w5), Word.to_nat(23n, w4), Word.to_nat(19n, w), cp.word_shr_pad1(23n, w4),
       Equal.trans(Nat, Word.to_nat(23n, w4), Word.to_nat(22n, w3), Word.to_nat(19n, w), cp.word_shr_pad1(22n, w3),
       Equal.trans(Nat, Word.to_nat(22n, w3), Word.to_nat(21n, w2), Word.to_nat(19n, w), cp.word_shr_pad1(21n, w2),
       Equal.trans(Nat, Word.to_nat(21n, w2), Word.to_nat(20n, w1), Word.to_nat(19n, w), cp.word_shr_pad1(20n, w1),
       cp.word_shr_pad1(19n, w)))))))))))))
  N.le_rw_l(1n+Word.to_nat(19n, w), 1n+Word.to_nat(32n, w13), N.D(19n, 1n),
    Equal.cong(Nat, Nat, z => 1n+z, Word.to_nat(19n, w), Word.to_nat(32n, w13), Equal.sym(Nat, Word.to_nat(32n, w13), Word.to_nat(19n, w), e)),
    cp.word_to_nat_lt(19n, w))

def cp.rel_lt(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), e: N.T(Cmp.is_lt(c))) -> N.Le(1n+x, y):
  match c:
    case LT{}:
      h
    case EQ{}:
      Empty.absurd(N.Le(1n+x, y), e)
    case GT{}:
      Empty.absurd(N.Le(1n+x, y), e)

def cp.rel_gt(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), e: N.T(Cmp.is_gt(c))) -> N.Le(1n+y, x):
  match c:
    case LT{}:
      Empty.absurd(N.Le(1n+y, x), e)
    case EQ{}:
      Empty.absurd(N.Le(1n+y, x), e)
    case GT{}:
      h

def cp.rel_ge(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), e: N.T(Cmp.is_ge(c))) -> N.Le(y, x):
  match c:
    case LT{}:
      Empty.absurd(N.Le(y, x), e)
    case EQ{}:
      N.le_rw_l(x, y, x, h, N.le_refl(x))
    case GT{}:
      N.weaken(y, x, h)

def cp.rel_of_lt(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), hl: N.Le(1n+x, y)) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_rw_r(1n+x, y, x, Equal.sym(Nat, x, y, h), hl)))
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_trans(1n+x, y, x, hl, N.weaken(y, x, h))))

def cp.rel_of_le(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), hl: N.Le(x, y)) -> {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_trans(1n+y, x, y, h, hl)))

def cp.rel_of_eq(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), he: {x == y : Nat}) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_rw_r(1n+x, y, x, Equal.sym(Nat, x, y, he), h)))
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_rw_r(1n+y, x, y, he, h)))

def cp.u32_lt_to_nat(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) -> N.Le(1n+U32.to_nat(a), U32.to_nat(b)):
  cp.rel_lt(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toT(U32.is_lt(a, b), h))

def cp.u32_le_to_nat(+a: U32, +b: U32, +h: {U32.is_le(a, b) == True{} : Bool}) -> N.Le(U32.to_nat(a), U32.to_nat(b)):
  N.rel_le(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toT(U32.is_le(a, b), h))

def cp.u32_eq_to_nat(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {U32.to_nat(a) == U32.to_nat(b) : Nat}:
  N.rel_eq(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toT(U32.is_eq(a, b), h))

def cp.u32_lt_of_nat(+a: U32, +b: U32, h: N.Le(1n+U32.to_nat(a), U32.to_nat(b))) -> {U32.is_lt(a, b) == True{} : Bool}:
  cp.rel_of_lt(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def cp.u32_le_of_nat(+a: U32, +b: U32, h: N.Le(U32.to_nat(a), U32.to_nat(b))) -> {U32.is_le(a, b) == True{} : Bool}:
  cp.rel_of_le(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def cp.u32_eq_of_nat(+a: U32, +b: U32, h: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {U32.is_eq(a, b) == True{} : Bool}:
  cp.rel_of_eq(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def cp.u32_eq_refl(+a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  cp.u32_eq_of_nat(a, a, {==})

def cp.u32_le_refl(+a: U32) -> {U32.is_le(a, a) == True{} : Bool}:
  cp.u32_le_of_nat(a, a, N.le_refl(U32.to_nat(a)))

def cp.cmp_eq_bit(ab: Bool, bb: Bool, c: Cmp, +h: {Cmp.is_eq(Word.cmp.fin(ab, bb, c)) == True{} : Bool}) ->
  {ab == bb : Bool}:
  match ab bb c:
    case _ _ LT{}:
      K.bool.ff({ab == bb : Bool}, h)
    case _ _ GT{}:
      K.bool.ff({ab == bb : Bool}, h)
    case False{} False{} EQ{}:
      {==}
    case True{} True{} EQ{}:
      {==}
    case False{} True{} EQ{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case True{} False{} EQ{}:
      K.bool.ff({True{} == False{} : Bool}, h)

def cp.cmp_eq_tail(ab: Bool, bb: Bool, c: Cmp, +h: {Cmp.is_eq(Word.cmp.fin(ab, bb, c)) == True{} : Bool}) ->
  {Cmp.is_eq(c) == True{} : Bool}:
  match ab bb c:
    case _ _ LT{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case _ _ GT{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case _ _ EQ{}:
      {==}

def cp.word_is_eq_ok(+n: Nat, +a: Word(n), +b: Word(n), +h: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) ->
  {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          +eb = cp.cmp_eq_bit(ab, bb, Word.cmp(p, at, bt), h)
          +et = cp.word_is_eq_ok(p, at, bt, cp.cmp_eq_tail(ab, bb, Word.cmp(p, at, bt), h))
          %Equal.sym(Bool, ab, bb, eb) : {WCon{_, at} == WCon{bb, bt} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), z => WCon{bb, z}, at, bt, et)

def cp.u32_is_eq_ok(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{aw} U32{bw}:
      Equal.cong(Word(32n), U32, z => U32{z}, aw, bw, cp.word_is_eq_ok(32n, aw, bw, h))

def cp.u32_to_nat_inj(+a: U32, +b: U32, +h: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  cp.u32_is_eq_ok(a, b, cp.u32_eq_of_nat(a, b, h))

def cp.lit_524288() -> {524288 == U32{N.bit(32n, 19n)} : U32}:
  {==}

def cp.val_524288() -> {U32.to_nat(524288) == N.D(19n, 1n) : Nat}:
  %Equal.sym(U32, 524288, U32{N.bit(32n, 19n)}, cp.lit_524288()) : {U32.to_nat(_) == N.D(19n, 1n) : Nat}
  N.bit_val(32n, 19n, Unit{})

def cp.u32_shrn_13_lt(+h: U32) -> {U32.is_lt(U32.shrn(h, 13n), 524288) == True{} : Bool}:
  match h:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, +w}}}}}}}}}}}}}}:
      +hl = cp.u32_shrn_13_lt_w(w)
      +h2 = N.le_rw_r(1n+U32.to_nat(U32.shrn(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, w}}}}}}}}}}}}}}, 13n)),
        N.D(19n, 1n), U32.to_nat(524288), Equal.sym(Nat, U32.to_nat(524288), N.D(19n, 1n), cp.val_524288()), hl)
      cp.u32_lt_of_nat(U32.shrn(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, w}}}}}}}}}}}}}}, 13n), 524288, h2)

def cp.bool_and_comm(a: Bool, b: Bool) -> {Bool.and(a, b) == Bool.and(b, a) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def cp.word_and_comm(+n: Nat, +a: Word(n), +b: Word(n)) -> {Word.and(n, a, b) == Word.and(n, b, a) : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{ab, at} WCon{bb, bt}:
          %Equal.sym(Bool, Bool.and(ab, bb), Bool.and(bb, ab), cp.bool_and_comm(ab, bb)) :
            {WCon{_, Word.and(p, at, bt)} == WCon{Bool.and(bb, ab), Word.and(p, bt, at)} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), z => WCon{Bool.and(bb, ab), z},
            Word.and(p, at, bt), Word.and(p, bt, at), cp.word_and_comm(p, at, bt))

def cp.u32_and_comm(+a: U32, +b: U32) -> {U32.and(a, b) == U32.and(b, a) : U32}:
  match a b:
    case U32{aw} U32{bw}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, aw, bw), Word.and(32n, bw, aw), cp.word_and_comm(32n, aw, bw))

def cp.and_low_mask(+a: U32, +k: Nat, +m: U32, +h: {U32.is_lt(a, U32.shln(1, k)) == True{} : Bool},
  +hm: {U32.and(U32.sub(U32.shln(1, k), 1), m) == U32.sub(U32.shln(1, k), 1) : U32}) ->
  {U32.and(a, m) == a : U32}:
  +low = U32.sub(U32.shln(1, k), 1)
  +e1 = Hs.mask.and_low(a, k, h)
  Equal.trans(U32, U32.and(a, m), U32.and(U32.and(a, low), m), a,
    Equal.cong(U32, U32, z => U32.and(z, m), a, U32.and(a, low), Equal.sym(U32, U32.and(a, low), a, e1)),
    Equal.trans(U32, U32.and(U32.and(a, low), m), U32.and(a, U32.and(low, m)), a, Hs.mask.and_and(a, low, m),
      Equal.trans(U32, U32.and(a, U32.and(low, m)), U32.and(a, low), a,
        Equal.cong(U32, U32, z => U32.and(a, z), U32.and(low, m), low, hm), e1)))

def cp.and_low_disj(+a: U32, +k: Nat, +m: U32, +h: {U32.is_lt(a, U32.shln(1, k)) == True{} : Bool},
  +hm: {U32.and(U32.sub(U32.shln(1, k), 1), m) == 0 : U32}) ->
  {U32.and(a, m) == 0 : U32}:
  +low = U32.sub(U32.shln(1, k), 1)
  +e1 = Hs.mask.and_low(a, k, h)
  Equal.trans(U32, U32.and(a, m), U32.and(U32.and(a, low), m), 0,
    Equal.cong(U32, U32, z => U32.and(z, m), a, U32.and(a, low), Equal.sym(U32, U32.and(a, low), a, e1)),
    Equal.trans(U32, U32.and(U32.and(a, low), m), U32.and(a, U32.and(low, m)), 0, Hs.mask.and_and(a, low, m),
      Equal.trans(U32, U32.and(a, U32.and(low, m)), U32.and(a, 0), 0,
        Equal.cong(U32, U32, z => U32.and(a, z), U32.and(low, m), 0, hm), Hs.mask.and_zero(a))))

# for concrete bit in {1, 2, 4}, subtracting (bit << 13) from a BUILD header clears bit from td
def cp.sub_todo_bit(+tg: U32, +qn: U32, +td: U32, +bit: U32,
  +htg: {U32.is_lt(tg, 64) == True{} : Bool},
  +hqn: {U32.is_lt(qn, 4) == True{} : Bool},
  +hset: {U32.and(td, bit) == bit : U32},
  +hb1: {U32.and(63, U32.shln(bit, 13n)) == 0 : U32},
  +hb2: {U32.and(3, U32.shrn(U32.shln(bit, 13n), 6n)) == 0 : U32},
  +hb3: {U32.and(Mc.F.build(), U32.shln(bit, 13n)) == 0 : U32},
  +hb4: {U32.shrn(U32.shln(bit, 13n), 13n) == bit : U32},
  +hn1: {U32.and(63, U32.not(U32.shln(bit, 13n))) == 63 : U32},
  +hn2: {U32.and(3, U32.shrn(U32.not(U32.shln(bit, 13n)), 6n)) == 3 : U32},
  +hn3: {U32.and(Mc.F.build(), U32.not(U32.shln(bit, 13n))) == Mc.F.build() : U32},
  +hn4: {U32.shrn(U32.not(U32.shln(bit, 13n)), 13n) == U32.and(U32.not(bit), 524287) : U32},
  +htd: {U32.is_lt(td, 524288) == True{} : Bool}) ->
  {U32.sub(Mc.Img.header(tg, qn, Mc.F.build(), td), U32.shln(bit, 13n)) ==
    Mc.Img.header(tg, qn, Mc.F.build(), U32.and(td, U32.not(bit))) : U32}:
  +b = U32.shln(bit, 13n)
  +nb = U32.not(b)
  +h = Mc.Img.header(tg, qn, Mc.F.build(), td)
  # show h & b == b
  +etg = cp.and_low_disj(tg, 6n, b, htg, hb1)
  +eqn = Equal.trans(U32, U32.and(U32.shln(qn, 6n), b), U32.shln(U32.and(qn, U32.shrn(b, 6n)), 6n), 0,
    Hs.mask.and_shl(qn, 6n, b),
    Equal.cong(U32, U32, z => U32.shln(z, 6n), U32.and(qn, U32.shrn(b, 6n)), 0, cp.and_low_disj(qn, 2n, U32.shrn(b, 6n), hqn, hb2)))
  +etd = Equal.trans(U32, U32.and(U32.shln(td, 13n), b), U32.shln(U32.and(td, U32.shrn(b, 13n)), 13n), b,
    Hs.mask.and_shl(td, 13n, b),
    Equal.cong(U32, U32, z => U32.shln(z, 13n), U32.and(td, U32.shrn(b, 13n)), bit,
      Equal.trans(U32, U32.and(td, U32.shrn(b, 13n)), U32.and(td, bit), bit,
        Equal.cong(U32, U32, z => U32.and(td, z), U32.shrn(b, 13n), bit, hb4), hset)))
  +ehb = Equal.trans(U32, U32.and(h, b),
    U32.or(U32.and(U32.or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build()), b), U32.and(U32.shln(td, 13n), b)), b,
    Hs.mask.and_or(U32.or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build()), U32.shln(td, 13n), b),
    (%Equal.sym(U32, U32.and(U32.or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build()), b), 0,
      Equal.trans(U32, U32.and(U32.or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build()), b),
        U32.or(U32.and(U32.or(tg, U32.shln(qn, 6n)), b), U32.and(Mc.F.build(), b)), 0,
        Hs.mask.and_or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build(), b),
        (%Equal.sym(U32, U32.and(U32.or(tg, U32.shln(qn, 6n)), b), 0,
          Equal.trans(U32, U32.and(U32.or(tg, U32.shln(qn, 6n)), b), U32.or(U32.and(tg, b), U32.and(U32.shln(qn, 6n), b)), 0,
            Hs.mask.and_or(tg, U32.shln(qn, 6n), b),
            (%Equal.sym(U32, U32.and(tg, b), 0, etg) : {U32.or(_, U32.and(U32.shln(qn, 6n), b)) == 0 : U32};
             %Equal.sym(U32, U32.and(U32.shln(qn, 6n), b), 0, eqn) : {U32.or(0, _) == 0 : U32}; {==}))) :
          {U32.or(_, U32.and(Mc.F.build(), b)) == 0 : U32};
         %Equal.sym(U32, U32.and(Mc.F.build(), b), 0, hb3) : {U32.or(0, _) == 0 : U32}; {==}))) :
      {U32.or(_, U32.and(U32.shln(td, 13n), b)) == b : U32};
     %Equal.sym(U32, U32.and(U32.shln(td, 13n), b), b, etd) : {U32.or(0, _) == b : U32};
     Hs.mask.zero_or(b)))
  # now h - b == h & ~b
  +esub = Hs.mask.sub_bit(h, b, ehb)
  # show h & ~b == Img.header(tg, qn, F.build, td & ~bit)
  +ntg = cp.and_low_mask(tg, 6n, nb, htg, hn1)
  +nqn = Equal.trans(U32, U32.and(U32.shln(qn, 6n), nb), U32.shln(U32.and(qn, U32.shrn(nb, 6n)), 6n), U32.shln(qn, 6n),
    Hs.mask.and_shl(qn, 6n, nb),
    Equal.cong(U32, U32, z => U32.shln(z, 6n), U32.and(qn, U32.shrn(nb, 6n)), qn, cp.and_low_mask(qn, 2n, U32.shrn(nb, 6n), hqn, hn2)))
  +ntd = Equal.trans(U32, U32.and(U32.shln(td, 13n), nb), U32.shln(U32.and(td, U32.shrn(nb, 13n)), 13n), U32.shln(U32.and(td, U32.not(bit)), 13n),
    Hs.mask.and_shl(td, 13n, nb),
    Equal.cong(U32, U32, z => U32.shln(z, 13n), U32.and(td, U32.shrn(nb, 13n)), U32.and(td, U32.not(bit)),
      Equal.trans(U32, U32.and(td, U32.shrn(nb, 13n)), U32.and(td, U32.and(U32.not(bit), 524287)), U32.and(td, U32.not(bit)),
        Equal.cong(U32, U32, z => U32.and(td, z), U32.shrn(nb, 13n), U32.and(U32.not(bit), 524287), hn4),
        Equal.trans(U32, U32.and(td, U32.and(U32.not(bit), 524287)), U32.and(U32.and(td, U32.not(bit)), 524287), U32.and(td, U32.not(bit)),
          Equal.sym(U32, U32.and(U32.and(td, U32.not(bit)), 524287), U32.and(td, U32.and(U32.not(bit), 524287)), Hs.mask.and_and(td, U32.not(bit), 524287)),
          Equal.trans(U32, U32.and(U32.and(td, U32.not(bit)), 524287), U32.and(U32.and(td, 524287), U32.not(bit)), U32.and(td, U32.not(bit)),
            Equal.trans(U32, U32.and(U32.and(td, U32.not(bit)), 524287), U32.and(td, U32.and(U32.not(bit), 524287)), U32.and(U32.and(td, 524287), U32.not(bit)),
              Hs.mask.and_and(td, U32.not(bit), 524287),
              Equal.trans(U32, U32.and(td, U32.and(U32.not(bit), 524287)), U32.and(td, U32.and(524287, U32.not(bit))), U32.and(U32.and(td, 524287), U32.not(bit)),
                Equal.cong(U32, U32, z => U32.and(td, z), U32.and(U32.not(bit), 524287), U32.and(524287, U32.not(bit)), cp.u32_and_comm(U32.not(bit), 524287)),
                Equal.sym(U32, U32.and(U32.and(td, 524287), U32.not(bit)), U32.and(td, U32.and(524287, U32.not(bit))), Hs.mask.and_and(td, 524287, U32.not(bit))))),
            Equal.cong(U32, U32, z => U32.and(z, U32.not(bit)), U32.and(td, 524287), td, Hs.mask.and_low(td, 19n, htd)))))))
  Equal.trans(U32, U32.sub(h, b), U32.and(h, nb), Mc.Img.header(tg, qn, Mc.F.build(), U32.and(td, U32.not(bit))), esub,
    Equal.trans(U32, U32.and(h, nb),
      U32.or(U32.and(U32.or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build()), nb), U32.and(U32.shln(td, 13n), nb)),
      Mc.Img.header(tg, qn, Mc.F.build(), U32.and(td, U32.not(bit))),
      Hs.mask.and_or(U32.or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build()), U32.shln(td, 13n), nb),
      (%Equal.sym(U32, U32.and(U32.or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build()), nb), U32.or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build()),
        Equal.trans(U32, U32.and(U32.or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build()), nb),
          U32.or(U32.and(U32.or(tg, U32.shln(qn, 6n)), nb), U32.and(Mc.F.build(), nb)),
          U32.or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build()),
          Hs.mask.and_or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build(), nb),
          (%Equal.sym(U32, U32.and(U32.or(tg, U32.shln(qn, 6n)), nb), U32.or(tg, U32.shln(qn, 6n)),
            Equal.trans(U32, U32.and(U32.or(tg, U32.shln(qn, 6n)), nb), U32.or(U32.and(tg, nb), U32.and(U32.shln(qn, 6n), nb)), U32.or(tg, U32.shln(qn, 6n)),
              Hs.mask.and_or(tg, U32.shln(qn, 6n), nb),
              (%Equal.sym(U32, U32.and(tg, nb), tg, ntg) : {U32.or(_, U32.and(U32.shln(qn, 6n), nb)) == U32.or(tg, U32.shln(qn, 6n)) : U32};
               %Equal.sym(U32, U32.and(U32.shln(qn, 6n), nb), U32.shln(qn, 6n), nqn) : {U32.or(tg, _) == U32.or(tg, U32.shln(qn, 6n)) : U32}; {==}))) :
            {U32.or(_, U32.and(Mc.F.build(), nb)) == U32.or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build()) : U32};
           %Equal.sym(U32, U32.and(Mc.F.build(), nb), Mc.F.build(), hn3) : {U32.or(U32.or(tg, U32.shln(qn, 6n)), _) == U32.or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build()) : U32}; {==}))) :
        {U32.or(_, U32.and(U32.shln(td, 13n), nb)) == Mc.Img.header(tg, qn, Mc.F.build(), U32.and(td, U32.not(bit))) : U32};
       %Equal.sym(U32, U32.and(U32.shln(td, 13n), nb), U32.shln(U32.and(td, U32.not(bit)), 13n), ntd) :
        {U32.or(U32.or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build()), _) == Mc.Img.header(tg, qn, Mc.F.build(), U32.and(td, U32.not(bit))) : U32}; {==})))

# =============================================================================
# Section 2: Small U32 arithmetic, M.fv.part / M.data.of, Canon/Subst/View
# =============================================================================

def cp.adc_zero_f(+n: Nat, a: Word(n)) -> {Word.adc(n, a, K.word.zero(n), False{}, False{}) == a : Word(n)}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{False{}, +at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
            Word.adc(p, at, K.word.zero(p), False{}, False{}), at, cp.adc_zero_f(p, at))
        case WCon{True{}, +at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
            Word.adc(p, at, K.word.zero(p), False{}, False{}), at, cp.adc_zero_f(p, at))

def cp.adc_zero_t(+n: Nat, a: Word(n)) -> {Word.adc(n, a, K.word.zero(n), False{}, True{}) == Word.inc(n, a) : Word(n)}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{False{}, +at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
            Word.adc(p, at, K.word.zero(p), False{}, False{}), at, cp.adc_zero_f(p, at))
        case WCon{True{}, +at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
            Word.adc(p, at, K.word.zero(p), False{}, True{}), Word.inc(p, at), cp.adc_zero_t(p, at))

def cp.u32_add_0(a: U32) -> {U32.add(a, 0) == a : U32}:
  match a:
    case U32{w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.adc(32n, w, K.word.zero(32n), False{}, False{}), w,
        cp.adc_zero_f(32n, w))

def cp.u32_add_1(a: U32) -> {U32.add(a, 1) == U32.inc(a) : U32}:
  match a:
    case U32{WCon{False{}, +at}}:
      Equal.cong(Word(31n), U32, z => U32{WCon{True{}, z}},
        Word.adc(31n, at, K.word.zero(31n), False{}, False{}), at, cp.adc_zero_f(31n, at))
    case U32{WCon{True{}, +at}}:
      Equal.cong(Word(31n), U32, z => U32{WCon{False{}, z}},
        Word.adc(31n, at, K.word.zero(31n), False{}, True{}), Word.inc(31n, at), cp.adc_zero_t(31n, at))

def cp.u32_add_2(a: U32) -> {U32.add(a, 2) == U32.inc(U32.inc(a)) : U32}:
  match a:
    case U32{WCon{False{}, WCon{False{}, +at}}}:
      Equal.cong(Word(30n), U32, z => U32{WCon{False{}, WCon{True{}, z}}},
        Word.adc(30n, at, K.word.zero(30n), False{}, False{}), at, cp.adc_zero_f(30n, at))
    case U32{WCon{False{}, WCon{True{}, +at}}}:
      Equal.cong(Word(30n), U32, z => U32{WCon{False{}, WCon{False{}, z}}},
        Word.adc(30n, at, K.word.zero(30n), False{}, True{}), Word.inc(30n, at), cp.adc_zero_t(30n, at))
    case U32{WCon{True{}, WCon{False{}, +at}}}:
      Equal.cong(Word(30n), U32, z => U32{WCon{True{}, WCon{True{}, z}}},
        Word.adc(30n, at, K.word.zero(30n), False{}, False{}), at, cp.adc_zero_f(30n, at))
    case U32{WCon{True{}, WCon{True{}, +at}}}:
      Equal.cong(Word(30n), U32, z => U32{WCon{True{}, WCon{False{}, z}}},
        Word.adc(30n, at, K.word.zero(30n), False{}, True{}), Word.inc(30n, at), cp.adc_zero_t(30n, at))

def cp.from_nat_to_nat(+n: Nat, +b: U32, +h: N.Le(n, U32.to_nat(b))) -> {U32.to_nat(U32.from_nat(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +ep = cp.from_nat_to_nat(p, b, N.weaken(p, U32.to_nat(b), h))
      +hl = N.le_rw_l(1n+p, 1n+U32.to_nat(U32.from_nat(p)), U32.to_nat(b),
        Equal.cong(Nat, Nat, z => 1n+z, p, U32.to_nat(U32.from_nat(p)), Equal.sym(Nat, U32.to_nat(U32.from_nat(p)), p, ep)), h)
      +hlt = cp.u32_lt_of_nat(U32.from_nat(p), b, hl)
      Equal.trans(Nat, U32.to_nat(U32.inc(U32.from_nat(p))), 1n+U32.to_nat(U32.from_nat(p)), 1n+p,
        HpV.view.u32.inc_exact(U32.from_nat(p), b, hlt),
        Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(U32.from_nat(p)), p, ep))

def cp.u32_to_nat_from_nat(+a: U32) -> {U32.from_nat(U32.to_nat(a)) == a : U32}:
  cp.u32_to_nat_inj(U32.from_nat(U32.to_nat(a)), a, cp.from_nat_to_nat(U32.to_nat(a), a, N.le_refl(U32.to_nat(a))))

def cp.u32_sub_nat(+a: U32, +b: U32, h: N.Le(U32.to_nat(b), U32.to_nat(a))) ->
  {U32.to_nat(U32.sub(a, b)) == Nat.sub(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  +e = HpV.view.u32.sub_exact(a, b, h)
  +e2 = Equal.trans(Nat, Nat.add(U32.to_nat(b), U32.to_nat(U32.sub(a, b))), Nat.add(U32.to_nat(U32.sub(a, b)), U32.to_nat(b)),
    U32.to_nat(a), cp.nat_add_comm(U32.to_nat(b), U32.to_nat(U32.sub(a, b))), e)
  Equal.trans(Nat, U32.to_nat(U32.sub(a, b)), Nat.sub(Nat.add(U32.to_nat(b), U32.to_nat(U32.sub(a, b))), U32.to_nat(b)),
    Nat.sub(U32.to_nat(a), U32.to_nat(b)),
    Equal.sym(Nat, Nat.sub(Nat.add(U32.to_nat(b), U32.to_nat(U32.sub(a, b))), U32.to_nat(b)), U32.to_nat(U32.sub(a, b)),
      cp.nat_add_sub_cancel(U32.to_nat(b), U32.to_nat(U32.sub(a, b)))),
    Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(b)), Nat.add(U32.to_nat(b), U32.to_nat(U32.sub(a, b))), U32.to_nat(a), e2))

def cp.nat_le_antisym(a: Nat, b: Nat, h1: N.Le(a, b), h2: N.Le(b, a)) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      Empty.absurd({0n == 1n+q : Nat}, h2)
    case 1n+p 0n:
      Empty.absurd({1n+p == 0n : Nat}, h1)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, p, q, cp.nat_le_antisym(p, q, h1, h2))

def cp.u32_max_of_le(+a: U32, +b: U32, +h: {U32.is_le(a, b) == True{} : Bool}) -> {U32.max(a, b) == b : U32}:
  match a b:
    case U32{+x} U32{+y}:
      K.bool.case(U32.is_lt(U32{x}, U32{y}),
        {Bool.pick(U32, U32.is_lt(U32{x}, U32{y}), U32{y}, U32{x}) == U32{y} : U32},
        ht => (%Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), True{}, ht) : {Bool.pick(U32, _, U32{y}, U32{x}) == U32{y} : U32}; {==}),
        hf => (
          %Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), False{}, hf) : {Bool.pick(U32, _, U32{y}, U32{x}) == U32{y} : U32}
          cp.u32_to_nat_inj(U32{x}, U32{y},
            cp.nat_le_antisym(U32.to_nat(U32{x}), U32.to_nat(U32{y}),
              cp.u32_le_to_nat(U32{x}, U32{y}, h), HpV.view.u32.not_lt_le(U32{x}, U32{y}, hf)))))

def cp.u32_max_of_gt(+a: U32, +b: U32, +h: {U32.is_gt(a, b) == True{} : Bool}) -> {U32.max(a, b) == a : U32}:
  match a b:
    case U32{+x} U32{+y}:
      K.bool.case(U32.is_lt(U32{x}, U32{y}),
        {Bool.pick(U32, U32.is_lt(U32{x}, U32{y}), U32{y}, U32{x}) == U32{x} : U32},
        ht => (
          +h1 = cp.u32_lt_to_nat(U32{x}, U32{y}, ht)
          +h2 = HpV.view.u32.gt_to_nat(U32{x}, U32{y}, h)
          Empty.absurd({Bool.pick(U32, U32.is_lt(U32{x}, U32{y}), U32{y}, U32{x}) == U32{x} : U32},
            N.not_succ_le(U32.to_nat(U32{x}), N.le_trans(1n+U32.to_nat(U32{x}), U32.to_nat(U32{y}), U32.to_nat(U32{x}),
              h1, N.weaken(U32.to_nat(U32{y}), U32.to_nat(U32{x}), h2))))),
        hf => (%Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), False{}, hf) : {Bool.pick(U32, _, U32{y}, U32{x}) == U32{x} : U32}; {==}))

def cp.u32_max_zero_l(+a: U32) -> {U32.max(0, a) == a : U32}:
  cp.u32_max_of_le(0, a, cp.u32_le_of_nat(0, a, N.le_zero(U32.to_nat(a))))

def cp.rel_of_gt(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), hg: N.Le(1n+y, x)) -> {Cmp.is_gt(c) == True{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_trans(1n+y, x, y, hg, N.weaken(x, y, h))))
    case EQ{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_rw_r(1n+y, x, y, h, hg)))
    case GT{}:
      {==}

def cp.u32_gt_of_nat(+a: U32, +b: U32, h: N.Le(1n+U32.to_nat(b), U32.to_nat(a))) -> {U32.is_gt(a, b) == True{} : Bool}:
  cp.rel_of_gt(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def cp.nat_le_zero_eq(x: Nat, h: N.Le(x, 0n)) -> {x == 0n : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      Empty.absurd({1n+p == 0n : Nat}, h)

def cp.u32_max_zero_r(+a: U32) -> {U32.max(a, 0) == a : U32}:
  K.bool.case(U32.is_gt(a, 0), {U32.max(a, 0) == a : U32},
    ht => cp.u32_max_of_gt(a, 0, ht),
    hf => (
      +ez = cp.u32_to_nat_inj(a, 0, cp.nat_le_zero_eq(U32.to_nat(a), HpV.view.u32.not_gt_le(a, 0, hf)))
      %Equal.sym(U32, a, 0, ez) : {U32.max(_, 0) == _ : U32}
      {==}))

def cp.u32_max_assoc(+a: U32, +b: U32, +c: U32) -> {U32.max(U32.max(a, b), c) == U32.max(a, U32.max(b, c)) : U32}:
  K.bool.case(U32.is_gt(a, b), {U32.max(U32.max(a, b), c) == U32.max(a, U32.max(b, c)) : U32},
    hab => (
      %Equal.sym(U32, U32.max(a, b), a, cp.u32_max_of_gt(a, b, hab)) : {U32.max(_, c) == U32.max(a, U32.max(b, c)) : U32}
      K.bool.case(U32.is_gt(b, c), {U32.max(a, c) == U32.max(a, U32.max(b, c)) : U32},
        hbc => (
          %Equal.sym(U32, U32.max(b, c), b, cp.u32_max_of_gt(b, c, hbc)) : {U32.max(a, c) == U32.max(a, _) : U32}
          %Equal.sym(U32, U32.max(a, b), a, cp.u32_max_of_gt(a, b, hab)) : {U32.max(a, c) == _ : U32}
          +hac = cp.u32_gt_of_nat(a, c, N.le_trans(1n+U32.to_nat(c), U32.to_nat(b), U32.to_nat(a),
            HpV.view.u32.gt_to_nat(b, c, hbc), N.weaken(U32.to_nat(b), U32.to_nat(a), HpV.view.u32.gt_to_nat(a, b, hab))))
          cp.u32_max_of_gt(a, c, hac)),
        hbc => (
          %Equal.sym(U32, U32.max(b, c), c, cp.u32_max_of_le(b, c, cp.u32_le_of_nat(b, c, HpV.view.u32.not_gt_le(b, c, hbc)))) :
            {U32.max(a, c) == U32.max(a, _) : U32}
          {==}))),
    hab => (
      +hle = cp.u32_le_of_nat(a, b, HpV.view.u32.not_gt_le(a, b, hab))
      %Equal.sym(U32, U32.max(a, b), b, cp.u32_max_of_le(a, b, hle)) : {U32.max(_, c) == U32.max(a, U32.max(b, c)) : U32}
      +hbm = HpV.view.u32.max_le_l(b, c)
      +ham = cp.u32_le_of_nat(a, U32.max(b, c), N.le_trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(U32.max(b, c)),
        HpV.view.u32.not_gt_le(a, b, hab), cp.u32_le_to_nat(b, U32.max(b, c), hbm)))
      Equal.sym(U32, U32.max(a, U32.max(b, c)), U32.max(b, c), cp.u32_max_of_le(a, U32.max(b, c), ham))))

def cp.u32_max_le_bound(+a: U32, +b: U32, +c: U32, +ha: {U32.is_le(a, c) == True{} : Bool},
  +hb: {U32.is_le(b, c) == True{} : Bool}) -> {U32.is_le(U32.max(a, b), c) == True{} : Bool}:
  K.bool.case(U32.is_gt(a, b), {U32.is_le(U32.max(a, b), c) == True{} : Bool},
    ht => (%Equal.sym(U32, U32.max(a, b), a, cp.u32_max_of_gt(a, b, ht)) : {U32.is_le(_, c) == True{} : Bool}; ha),
    hf => (%Equal.sym(U32, U32.max(a, b), b, cp.u32_max_of_le(a, b, cp.u32_le_of_nat(a, b, HpV.view.u32.not_gt_le(a, b, hf)))) : {U32.is_le(_, c) == True{} : Bool}; hb))

def cp.down_le(+fv: U32, +k: U32, +hfv: {U32.is_le(fv, 524287) == True{} : Bool}) ->
  {U32.is_le(Mc.Img.down(fv, k), 524287) == True{} : Bool}:
  K.bool.case(U32.is_eq(fv, 524287), {U32.is_le(Mc.Img.down(fv, k), 524287) == True{} : Bool},
    he => (%Equal.sym(Bool, U32.is_eq(fv, 524287), True{}, he) : {U32.is_le(Bool.pick(U32, _, 524287, Bool.pick(U32, U32.is_gt(fv, k), U32.sub(fv, k), 0)), 524287) == True{} : Bool}; {==}),
    hne => (
      %Equal.sym(Bool, U32.is_eq(fv, 524287), False{}, hne) : {U32.is_le(Bool.pick(U32, _, 524287, Bool.pick(U32, U32.is_gt(fv, k), U32.sub(fv, k), 0)), 524287) == True{} : Bool}
      K.bool.case(U32.is_gt(fv, k), {U32.is_le(Bool.pick(U32, U32.is_gt(fv, k), U32.sub(fv, k), 0), 524287) == True{} : Bool},
        hgt => (
          %Equal.sym(Bool, U32.is_gt(fv, k), True{}, hgt) : {U32.is_le(Bool.pick(U32, _, U32.sub(fv, k), 0), 524287) == True{} : Bool}
          +hle = N.weaken(U32.to_nat(k), U32.to_nat(fv), HpV.view.u32.gt_to_nat(fv, k, hgt))
          +es = HpV.view.u32.sub_exact(fv, k, hle)
          +hsle = N.le_rw_r(U32.to_nat(U32.sub(fv, k)), Nat.add(U32.to_nat(U32.sub(fv, k)), U32.to_nat(k)), U32.to_nat(fv), es,
            N.le_add_r(U32.to_nat(U32.sub(fv, k)), U32.to_nat(k)))
          cp.u32_le_of_nat(U32.sub(fv, k), 524287, N.le_trans(U32.to_nat(U32.sub(fv, k)), U32.to_nat(fv), U32.to_nat(524287), hsle, cp.u32_le_to_nat(fv, 524287, hfv)))),
        hng => (
          %Equal.sym(Bool, U32.is_gt(fv, k), False{}, hng) : {U32.is_le(Bool.pick(U32, _, U32.sub(fv, k), 0), 524287) == True{} : Bool}
          {==}))))

def cp.or_pick_512(b: Bool) -> {U32.or(Bool.pick(U32, b, 512, 0), 512) == 512 : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def cp.and_512_pick(b: Bool) -> {Bool.pick(U32, b, 512, 0) == U32.and(512, Bool.pick(U32, b, 512, 0)) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def cp.and_pick_512(b: Bool, a: Bool) ->
  {U32.and(Bool.pick(U32, b, 512, 0), Bool.pick(U32, a, 512, 0)) == Bool.pick(U32, Bool.and(a, b), 512, 0) : U32}:
  match b a:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# M.data.of computes Bool.pick(U32, (qn == 0 || Fl(a, 512)) && Fl(b, 512), 512, 0)
def cp.data_of_val(+ha: U32, +hb: U32, +qn: U32) ->
  {U32.and(U32.and(hb, U32.or(ha, U32.sub(0, Bool.to_u32(U32.is_eq(qn, 0))))), 512) ==
    Bool.pick(U32, (U32.is_eq(qn, 0) || U32.is_ne(U32.and(ha, 512), 0)) && U32.is_ne(U32.and(hb, 512), 0), 512, 0) : U32}:
  +ea = cp.u32_and_512_pick(ha)
  +eb = cp.u32_and_512_pick(hb)
  K.bool.case(U32.is_eq(qn, 0),
    {U32.and(U32.and(hb, U32.or(ha, U32.sub(0, Bool.to_u32(U32.is_eq(qn, 0))))), 512) ==
      Bool.pick(U32, (U32.is_eq(qn, 0) || U32.is_ne(U32.and(ha, 512), 0)) && U32.is_ne(U32.and(hb, 512), 0), 512, 0) : U32},
    hq => (
      %Equal.sym(Bool, U32.is_eq(qn, 0), True{}, hq) :
        {U32.and(U32.and(hb, U32.or(ha, U32.sub(0, Bool.to_u32(_)))), 512) ==
         Bool.pick(U32, (_ || U32.is_ne(U32.and(ha, 512), 0)) && U32.is_ne(U32.and(hb, 512), 0), 512, 0) : U32}
      +e1 = Equal.trans(U32, U32.and(U32.and(hb, U32.or(ha, 4294967295)), 512),
        U32.and(hb, U32.and(U32.or(ha, 4294967295), 512)), U32.and(hb, 512),
        Hs.mask.and_and(hb, U32.or(ha, 4294967295), 512),
        Equal.cong(U32, U32, z => U32.and(hb, z), U32.and(U32.or(ha, 4294967295), 512), 512,
          Equal.trans(U32, U32.and(U32.or(ha, 4294967295), 512), U32.or(U32.and(ha, 512), 512), 512,
            Hs.mask.and_or(ha, 4294967295, 512),
            (%Equal.sym(U32, U32.and(ha, 512), Bool.pick(U32, U32.is_ne(U32.and(ha, 512), 0), 512, 0), ea) : {U32.or(_, 512) == 512 : U32};
             cp.or_pick_512(U32.is_ne(U32.and(ha, 512), 0))))))
      Equal.trans(U32, U32.and(U32.and(hb, U32.or(ha, 4294967295)), 512), U32.and(hb, 512),
        Bool.pick(U32, U32.is_ne(U32.and(hb, 512), 0), 512, 0), e1, eb)),
    hq => (
      %Equal.sym(Bool, U32.is_eq(qn, 0), False{}, hq) :
        {U32.and(U32.and(hb, U32.or(ha, U32.sub(0, Bool.to_u32(_)))), 512) ==
         Bool.pick(U32, (_ || U32.is_ne(U32.and(ha, 512), 0)) && U32.is_ne(U32.and(hb, 512), 0), 512, 0) : U32}
      %Equal.sym(U32, U32.or(ha, 0), ha, Hs.mask.or_zero(ha)) :
        {U32.and(U32.and(hb, _), 512) == Bool.pick(U32, U32.is_ne(U32.and(ha, 512), 0) && U32.is_ne(U32.and(hb, 512), 0), 512, 0) : U32}
      +e1 = Equal.trans(U32, U32.and(U32.and(hb, ha), 512), U32.and(hb, U32.and(ha, 512)),
        U32.and(U32.and(hb, 512), U32.and(ha, 512)),
        Hs.mask.and_and(hb, ha, 512),
        Equal.trans(U32, U32.and(hb, U32.and(ha, 512)), U32.and(hb, U32.and(512, U32.and(ha, 512))),
          U32.and(U32.and(hb, 512), U32.and(ha, 512)),
          Equal.cong(U32, U32, z => U32.and(hb, z), U32.and(ha, 512), U32.and(512, U32.and(ha, 512)),
            (%Equal.sym(U32, U32.and(ha, 512), Bool.pick(U32, U32.is_ne(U32.and(ha, 512), 0), 512, 0), ea) : {_ == U32.and(512, _) : U32};
             cp.and_512_pick(U32.is_ne(U32.and(ha, 512), 0)))),
          Equal.sym(U32, U32.and(U32.and(hb, 512), U32.and(ha, 512)), U32.and(hb, U32.and(512, U32.and(ha, 512))),
            Hs.mask.and_and(hb, 512, U32.and(ha, 512)))))
      %Equal.sym(U32, U32.and(U32.and(hb, ha), 512), U32.and(U32.and(hb, 512), U32.and(ha, 512)), e1) :
        {_ == Bool.pick(U32, U32.is_ne(U32.and(ha, 512), 0) && U32.is_ne(U32.and(hb, 512), 0), 512, 0) : U32}
      %Equal.sym(U32, U32.and(hb, 512), Bool.pick(U32, U32.is_ne(U32.and(hb, 512), 0), 512, 0), eb) :
        {U32.and(_, U32.and(ha, 512)) == Bool.pick(U32, U32.is_ne(U32.and(ha, 512), 0) && U32.is_ne(U32.and(hb, 512), 0), 512, 0) : U32}
      %Equal.sym(U32, U32.and(ha, 512), Bool.pick(U32, U32.is_ne(U32.and(ha, 512), 0), 512, 0), ea) :
        {U32.and(Bool.pick(U32, U32.is_ne(U32.and(hb, 512), 0), 512, 0), _) == Bool.pick(U32, U32.is_ne(U32.and(ha, 512), 0) && U32.is_ne(U32.and(hb, 512), 0), 512, 0) : U32}
      cp.and_pick_512(U32.is_ne(U32.and(hb, 512), 0), U32.is_ne(U32.and(ha, 512), 0))))

# Pure Canon / Subst lemmas for Var
# ---------------------------------

def cp.nat_lt_0_f(k: Nat) -> {Nat.is_lt(k, 0n) == False{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+_:
      {==}

def cp.canon_subst_var_lt(+i: Nat, +es: List<&2, Bk.Term>, +d: Nat, +h: {Nat.is_lt(i, d) == True{} : Bool}) ->
  {C.Canon.term(El.Term.subst(Bk.Term.Var{i}, es, d), d) == Bk.Term.Var{i} : Bk.Term}:
  match d:
    case 0n:
      K.bool.ff({C.Canon.term(El.Term.subst(Bk.Term.Var{i}, es, 0n), 0n) == Bk.Term.Var{i} : Bk.Term},
        Equal.trans(Bool, False{}, Nat.is_lt(i, 0n), True{}, Equal.sym(Bool, Nat.is_lt(i, 0n), False{}, cp.nat_lt_0_f(i)), h))
    case 1n+p:
      %Equal.sym(Bool, Nat.is_lt(i, 1n+p), True{}, h) :
        {C.Canon.term(El.Term.lift.at(_, i, El.Term.shift(El.Env.sub(es, Nat.sub(i, 1n+p)), 1n+p, 0n)), 1n+p) == Bk.Term.Var{i} : Bk.Term}
      %Equal.sym(Bool, Nat.is_lt(i, 1n+p), True{}, h) :
        {Bk.Term.Var{C.Canon.var(_, i, 1n+p)} == Bk.Term.Var{i} : Bk.Term}
      {==}

def cp.canon_subst_var_local(+i: Nat, +es: List<&2, Bk.Term>, +d: Nat, +hle: {Nat.is_le(d, i) == True{} : Bool},
  +hc: {C.Canon.is(El.Env.sub(es, Nat.sub(i, d))) == True{} : Bool}) ->
  {C.Canon.term(El.Term.subst(Bk.Term.Var{i}, es, d), d) == El.Term.shift(El.Env.sub(es, Nat.sub(i, d)), d, 0n) : Bk.Term}:
  +e = cp.nat_sub_add(d, i, N.toLe(d, i, hle))
  %e : {C.Canon.term(El.Term.lift(es, d, _), d) == El.Term.shift(El.Env.sub(es, Nat.sub(i, d)), d, 0n) : Bk.Term}
  C.canon.lift(es, d, Nat.sub(i, d), hc)

def cp.env_sub_past(es: List<&2, Bk.Term>, j: Nat, +h: {Nat.is_le(List.length(&2, Bk.Term, es), j) == True{} : Bool}) ->
  {El.Env.sub(es, j) == Bk.Term.Var{Nat.sub(j, List.length(&2, Bk.Term, es))} : Bk.Term}:
  match es j:
    case Nil{} _:
      Equal.cong(Nat, Bk.Term, z => Bk.Term.Var{z}, j, Nat.sub(j, 0n), Equal.sym(Nat, Nat.sub(j, 0n), j, cp.nat_sub_zero(j)))
    case Con{hd, _} 0n:
      K.bool.ff({hd == Bk.Term.Var{0n} : Bk.Term}, h)
    case Con{_, rest} 1n+k:
      cp.env_sub_past(rest, k, h)

def cp.nat_lt_false_of_le(a: Nat, b: Nat, +h: {Nat.is_le(b, a) == True{} : Bool}) -> {Nat.is_lt(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      K.bool.ff({True{} == False{} : Bool}, h)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      cp.nat_lt_false_of_le(p, q, h)

def cp.canon_var_zero(k: Nat) -> {C.Canon.term(Bk.Term.Var{k}, 0n) == Bk.Term.Var{0n} : Bk.Term}:
  match k:
    case 0n:
      {==}
    case 1n+_:
      {==}

def cp.canon_subst_var_poison(+i: Nat, +es: List<&2, Bk.Term>, +d: Nat, +hle: {Nat.is_le(d, i) == True{} : Bool},
  +hp: {Nat.is_le(List.length(&2, Bk.Term, es), Nat.sub(i, d)) == True{} : Bool}) ->
  {C.Canon.term(El.Term.subst(Bk.Term.Var{i}, es, d), d) == Bk.Term.Var{d} : Bk.Term}:
  match d:
    case 0n:
      +esub = cp.env_sub_past(es, Nat.sub(i, 0n), hp)
      %cp.nat_sub_zero(i) :
        {C.Canon.term(El.Env.sub(es, _), 0n) == Bk.Term.Var{0n} : Bk.Term}
      %Equal.sym(Bk.Term, El.Env.sub(es, Nat.sub(i, 0n)), Bk.Term.Var{Nat.sub(Nat.sub(i, 0n), List.length(&2, Bk.Term, es))}, esub) :
        {C.Canon.term(_, 0n) == Bk.Term.Var{0n} : Bk.Term}
      cp.canon_var_zero(Nat.sub(Nat.sub(i, 0n), List.length(&2, Bk.Term, es)))
    case 1n+p:
      +esub = cp.env_sub_past(es, Nat.sub(i, 1n+p), hp)
      +hnlt = cp.nat_lt_false_of_le(i, 1n+p, hle)
      %Equal.sym(Bool, Nat.is_lt(i, 1n+p), False{}, hnlt) :
        {C.Canon.term(El.Term.lift.at(_, i, El.Term.shift(El.Env.sub(es, Nat.sub(i, 1n+p)), 1n+p, 0n)), 1n+p) == Bk.Term.Var{1n+p} : Bk.Term}
      %Equal.sym(Bk.Term, El.Env.sub(es, Nat.sub(i, 1n+p)), Bk.Term.Var{Nat.sub(Nat.sub(i, 1n+p), List.length(&2, Bk.Term, es))}, esub) :
        {C.Canon.term(El.Term.shift(_, 1n+p, 0n), 1n+p) == Bk.Term.Var{1n+p} : Bk.Term}
      +k = Nat.sub(Nat.sub(i, 1n+p), List.length(&2, Bk.Term, es))
      +e0 = cp.nat_lt_0_f(k)
      %Equal.sym(Bool, Nat.is_lt(k, 0n), False{}, e0) :
        {C.Canon.term(Bk.Term.Var{El.Term.shift.at(_, k, 1n+p)}, 1n+p) == Bk.Term.Var{1n+p} : Bk.Term}
      +hnlt2 = cp.nat_lt_false_of_le(Nat.add(k, 1n+p), 1n+p, cp.fromT(Nat.is_le(1n+p, Nat.add(k, 1n+p)), N.le_add_l(k, 1n+p)))
      %Equal.sym(Bool, Nat.is_lt(Nat.add(k, 1n+p), 1n+p), False{}, hnlt2) :
        {Bk.Term.Var{C.Canon.var(_, Nat.add(k, 1n+p), 1n+p)} == Bk.Term.Var{1n+p} : Bk.Term}
      {==}

# Section 2B: View canon-down, sharing, V.cells and fuel shrinking
# ----------------------------------------------------------------

def cp.vkeep_inv(z: Bool, r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, -G: Type,
  +e: {Hp.V.keep(z, r, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  k: @+hz: {z == False{} : Bool} -> @+hr: {r == Some{t} : Maybe<&2, Bk.Term>} -> @+hc: {Hp.V.chk(x, m, c, d, t) == True{} : Bool} -> G) -> G:
  match z r:
    case False{} Some{+u}:
      K.bool.case(Hp.V.chk(x, m, c, d, u), G,
        ht => (
          +eu = cp.some_eq(Bk.Term, u, t, (%ht : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; e))
          k({==}, Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, w => Some{w}, u, t, eu),
            (%eu : {Hp.V.chk(x, m, c, d, _) == True{} : Bool}; ht))),
        hf => cp.none_ne_some(Bk.Term, G, t, (%hf : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; e)))
    case True{} _:
      cp.none_ne_some(Bk.Term, G, t, e)
    case False{} None{}:
      cp.none_ne_some(Bk.Term, G, t, e)

def cp.vkeep_intro(+z: Bool, +r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hz: {z == False{} : Bool}, +hr: {r == Some{t} : Maybe<&2, Bk.Term>}, +hc: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Hp.V.keep(z, r, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  %Equal.sym(Bool, z, False{}, hz) : {Hp.V.keep(_, r, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Maybe<&2, Bk.Term>, r, Some{t}, hr) : {Hp.V.keep(False{}, _, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Bool, Hp.V.chk(x, m, c, d, t), True{}, hc) : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
  {==}

def cp.mk1_canon(k: Bk.Term -> Bk.Term, r: Maybe<&2, Bk.Term>, +s: Maybe<&2, Bk.Term>, +t: Bk.Term, +d: Nat, +d1: Nat,
  hc: @a: Bk.Term -> {C.Canon.term(k(a), d) == k(C.Canon.term(a, d1)) : Bk.Term},
  ih: @a: Bk.Term -> {r == Some{a} : Maybe<&2, Bk.Term>} -> {s == Some{C.Canon.term(a, d1)} : Maybe<&2, Bk.Term>},
  +e: {Hp.V.mk1(k, r) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.mk1(k, s) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}:
  match r:
    case Some{+a}:
      +et = cp.some_eq(Bk.Term, k(a), t, e)
      %et : {Hp.V.mk1(k, s) == Some{C.Canon.term(_, d)} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bk.Term, C.Canon.term(k(a), d), k(C.Canon.term(a, d1)), hc(a)) : {Hp.V.mk1(k, s) == Some{_} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, s, Some{C.Canon.term(a, d1)}, ih(a, {==})) : {Hp.V.mk1(k, _) == Some{k(C.Canon.term(a, d1))} : Maybe<&2, Bk.Term>}
      {==}
    case None{}:
      cp.none_ne_some(Bk.Term, {Hp.V.mk1(k, s) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)

def cp.mk2_canon(k: Bk.Term -> Bk.Term -> Bk.Term, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>,
  +s1: Maybe<&2, Bk.Term>, +s2: Maybe<&2, Bk.Term>, +t: Bk.Term, +d: Nat, +d1: Nat, +d2: Nat,
  hc: @a: Bk.Term -> @b: Bk.Term -> {C.Canon.term(k(a, b), d) == k(C.Canon.term(a, d1), C.Canon.term(b, d2)) : Bk.Term},
  ih1: @a: Bk.Term -> {r1 == Some{a} : Maybe<&2, Bk.Term>} -> {s1 == Some{C.Canon.term(a, d1)} : Maybe<&2, Bk.Term>},
  ih2: @b: Bk.Term -> {r2 == Some{b} : Maybe<&2, Bk.Term>} -> {s2 == Some{C.Canon.term(b, d2)} : Maybe<&2, Bk.Term>},
  +e: {Hp.V.mk2(k, r1, r2) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.mk2(k, s1, s2) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}:
  match r1 r2:
    case Some{+a} Some{+b}:
      +et = cp.some_eq(Bk.Term, k(a, b), t, e)
      %et : {Hp.V.mk2(k, s1, s2) == Some{C.Canon.term(_, d)} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bk.Term, C.Canon.term(k(a, b), d), k(C.Canon.term(a, d1), C.Canon.term(b, d2)), hc(a, b)) :
        {Hp.V.mk2(k, s1, s2) == Some{_} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, s1, Some{C.Canon.term(a, d1)}, ih1(a, {==})) :
        {Hp.V.mk2(k, _, s2) == Some{k(C.Canon.term(a, d1), C.Canon.term(b, d2))} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, s2, Some{C.Canon.term(b, d2)}, ih2(b, {==})) :
        {Hp.V.mk2(k, Some{C.Canon.term(a, d1)}, _) == Some{k(C.Canon.term(a, d1), C.Canon.term(b, d2))} : Maybe<&2, Bk.Term>}
      {==}
    case None{} _:
      cp.none_ne_some(Bk.Term, {Hp.V.mk2(k, s1, s2) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Some{_} None{}:
      cp.none_ne_some(Bk.Term, {Hp.V.mk2(k, s1, s2) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)

def cp.mk3_canon(k: Bk.Term -> Bk.Term -> Bk.Term -> Bk.Term, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>, r3: Maybe<&2, Bk.Term>,
  +s1: Maybe<&2, Bk.Term>, +s2: Maybe<&2, Bk.Term>, +s3: Maybe<&2, Bk.Term>, +t: Bk.Term, +d: Nat, +d1: Nat, +d2: Nat, +d3: Nat,
  hc: @a: Bk.Term -> @b: Bk.Term -> @u: Bk.Term -> {C.Canon.term(k(a, b, u), d) == k(C.Canon.term(a, d1), C.Canon.term(b, d2), C.Canon.term(u, d3)) : Bk.Term},
  ih1: @a: Bk.Term -> {r1 == Some{a} : Maybe<&2, Bk.Term>} -> {s1 == Some{C.Canon.term(a, d1)} : Maybe<&2, Bk.Term>},
  ih2: @b: Bk.Term -> {r2 == Some{b} : Maybe<&2, Bk.Term>} -> {s2 == Some{C.Canon.term(b, d2)} : Maybe<&2, Bk.Term>},
  ih3: @u: Bk.Term -> {r3 == Some{u} : Maybe<&2, Bk.Term>} -> {s3 == Some{C.Canon.term(u, d3)} : Maybe<&2, Bk.Term>},
  +e: {Hp.V.mk3(k, r1, r2, r3) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.mk3(k, s1, s2, s3) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}:
  match r1 r2 r3:
    case Some{+a} Some{+b} Some{+u}:
      +et = cp.some_eq(Bk.Term, k(a, b, u), t, e)
      %et : {Hp.V.mk3(k, s1, s2, s3) == Some{C.Canon.term(_, d)} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bk.Term, C.Canon.term(k(a, b, u), d), k(C.Canon.term(a, d1), C.Canon.term(b, d2), C.Canon.term(u, d3)), hc(a, b, u)) :
        {Hp.V.mk3(k, s1, s2, s3) == Some{_} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, s1, Some{C.Canon.term(a, d1)}, ih1(a, {==})) :
        {Hp.V.mk3(k, _, s2, s3) == Some{k(C.Canon.term(a, d1), C.Canon.term(b, d2), C.Canon.term(u, d3))} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, s2, Some{C.Canon.term(b, d2)}, ih2(b, {==})) :
        {Hp.V.mk3(k, Some{C.Canon.term(a, d1)}, _, s3) == Some{k(C.Canon.term(a, d1), C.Canon.term(b, d2), C.Canon.term(u, d3))} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, s3, Some{C.Canon.term(u, d3)}, ih3(u, {==})) :
        {Hp.V.mk3(k, Some{C.Canon.term(a, d1)}, Some{C.Canon.term(b, d2)}, _) == Some{k(C.Canon.term(a, d1), C.Canon.term(b, d2), C.Canon.term(u, d3))} : Maybe<&2, Bk.Term>}
      {==}
    case None{} _ _:
      cp.none_ne_some(Bk.Term, {Hp.V.mk3(k, s1, s2, s3) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Some{_} None{} _:
      cp.none_ne_some(Bk.Term, {Hp.V.mk3(k, s1, s2, s3) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Some{_} Some{_} None{}:
      cp.none_ne_some(Bk.Term, {Hp.V.mk3(k, s1, s2, s3) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)

def cp.mat_canon(nm: Maybe<&2, List<&2, Word(8n)>>, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>,
  +s1: Maybe<&2, Bk.Term>, +s2: Maybe<&2, Bk.Term>, +t: Bk.Term, +d: Nat,
  ih1: @a: Bk.Term -> {r1 == Some{a} : Maybe<&2, Bk.Term>} -> {s1 == Some{C.Canon.term(a, d)} : Maybe<&2, Bk.Term>},
  ih2: @b: Bk.Term -> {r2 == Some{b} : Maybe<&2, Bk.Term>} -> {s2 == Some{C.Canon.term(b, d)} : Maybe<&2, Bk.Term>},
  +e: {Hp.V.mat(nm, r1, r2) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.mat(nm, s1, s2) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}:
  match nm r1 r2:
    case Some{+k} Some{+a} Some{+b}:
      +et = cp.some_eq(Bk.Term, Bk.Term.Mat{k, a, b}, t, e)
      %et : {Hp.V.mat(Some{k}, s1, s2) == Some{C.Canon.term(_, d)} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, s1, Some{C.Canon.term(a, d)}, ih1(a, {==})) :
        {Hp.V.mat(Some{k}, _, s2) == Some{Bk.Term.Mat{k, C.Canon.term(a, d), C.Canon.term(b, d)}} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, s2, Some{C.Canon.term(b, d)}, ih2(b, {==})) :
        {Hp.V.mat(Some{k}, Some{C.Canon.term(a, d)}, _) == Some{Bk.Term.Mat{k, C.Canon.term(a, d), C.Canon.term(b, d)}} : Maybe<&2, Bk.Term>}
      {==}
    case None{} _ _:
      cp.none_ne_some(Bk.Term, {Hp.V.mat(None{}, s1, s2) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Some{_} None{} _:
      cp.none_ne_some(Bk.Term, {Hp.V.mat(nm, s1, s2) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Some{_} Some{_} None{}:
      cp.none_ne_some(Bk.Term, {Hp.V.mat(nm, s1, s2) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)

def cp.ref_canon(inside: Bool, r: Maybe<&2, Bk.Term>, +t: Bk.Term, +d: Nat,
  +e: {Hp.V.ref(inside, r) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.ref(inside, r) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}:
  match inside r:
    case True{} Some{Bk.Term.Ref{+k}}:
      +et = cp.some_eq(Bk.Term, Bk.Term.Ref{k}, t, e)
      %et : {Some{Bk.Term.Ref{k}} == Some{C.Canon.term(_, d)} : Maybe<&2, Bk.Term>}
      {==}
    case True{} Some{Bk.Term.Var{_}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Ann{_, _}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Let{_, _, _}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Typ{_}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Min{_, _}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.All{_, _, _}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Lam{_, _}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.App{_, _, _}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Sig{_, _, _}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Tup{_, _, _}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Prj{_}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Enu{_}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Lab{_}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Mat{_, _, _}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Efq{}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Eql{_, _, _}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Rfl{}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Rwt{_, _, _}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} None{}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case False{} _:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)

def cp.enu_canon(inside: Bool, r: Maybe<&2, Bk.Term>, +t: Bk.Term, +d: Nat,
  +e: {Hp.V.enu(inside, r) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.enu(inside, r) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}:
  match inside r:
    case True{} Some{Bk.Term.Enu{+ks}}:
      +et = cp.some_eq(Bk.Term, Bk.Term.Enu{ks}, t, e)
      %et : {Some{Bk.Term.Enu{ks}} == Some{C.Canon.term(_, d)} : Maybe<&2, Bk.Term>}
      {==}
    case True{} Some{Bk.Term.Var{_}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Ref{_}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Ann{_, _}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Let{_, _, _}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Typ{_}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Min{_, _}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.All{_, _, _}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Lam{_, _}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.App{_, _, _}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Sig{_, _, _}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Tup{_, _, _}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Prj{_}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Lab{_}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Mat{_, _, _}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Efq{}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Eql{_, _, _}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Rfl{}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} Some{Bk.Term.Rwt{_, _, _}}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case True{} None{}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case False{} _:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)

def cp.lab_canon(nm: Maybe<&2, List<&2, Word(8n)>>, +t: Bk.Term, +d: Nat,
  +e: {Hp.V.lab(nm) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.lab(nm) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}:
  match nm:
    case Some{+k}:
      +et = cp.some_eq(Bk.Term, Bk.Term.Lab{k}, t, e)
      %et : {Some{Bk.Term.Lab{k}} == Some{C.Canon.term(_, d)} : Maybe<&2, Bk.Term>}
      {==}
    case None{}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)

def cp.nat_add_1(+d: Nat) -> {Nat.add(d, 1n) == 1n+d : Nat}:
  Equal.trans(Nat, Nat.add(d, 1n), 1n+Nat.add(d, 0n), 1n+d, N.add_succ_r(d, 0n),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(d, 0n), d, N.add_zero(d)))

def cp.nat_add_2(+d: Nat) -> {Nat.add(d, 2n) == 2n+d : Nat}:
  Equal.trans(Nat, Nat.add(d, 2n), 1n+Nat.add(d, 1n), 2n+d, N.add_succ_r(d, 1n),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(d, 1n), 1n+d, cp.nat_add_1(d)))

def cp.canon_down_build(tag: Nat, +f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +k: Nat, +t: Bk.Term,
  +et: {U32.to_nat(Hp.Tg(m, c)) == tag : Nat},
  +hb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool},
  +hr: {Hp.V.rc(1n+f, m, c, d) == True{} : Bool},
  ih2: @+e: Nat -> @+u: Bk.Term -> {Hp.V.rc(f, m, Hp.Fd(2n, m, c), e) == True{} : Bool} ->
    {Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(e, k)) == Some{u} : Maybe<&2, Bk.Term>} ->
    {Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e) == Some{C.Canon.term(u, e)} : Maybe<&2, Bk.Term>},
  ih3: @+e: Nat -> @+u: Bk.Term -> {Hp.V.rc(f, m, Hp.Fd(3n, m, c), e) == True{} : Bool} ->
    {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(e, k)) == Some{u} : Maybe<&2, Bk.Term>} ->
    {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e) == Some{C.Canon.term(u, e)} : Maybe<&2, Bk.Term>},
  ih4: @+e: Nat -> @+u: Bk.Term -> {Hp.V.rc(f, m, Hp.Fd(4n, m, c), e) == True{} : Bool} ->
    {Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), Nat.add(e, k)) == Some{u} : Maybe<&2, Bk.Term>} ->
    {Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e) == Some{C.Canon.term(u, e)} : Maybe<&2, Bk.Term>},
  +eb: {Hp.V.build(tag, x, m, c, Nat.add(d, k), Hp.V.quan(Hp.Qn(m, c)),
    e => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e),
    e => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e)) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.build(tag, x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
    e => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e),
    e => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e)) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}:
  match tag:
    case 0n:
      +eg = cp.u32_to_nat_inj(Hp.Tg(m, c), 0, et)
      +rv = HpV.view.rc.var(f, m, c, d, eg, hr)
      +et0 = cp.some_eq(Bk.Term, Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), Nat.add(d, k), U32.to_nat(Hp.Fd(2n, m, c)))}, t, eb)
      %et0 : {Some{Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), d, U32.to_nat(Hp.Fd(2n, m, c)))}} == Some{C.Canon.term(_, d)} : Maybe<&2, Bk.Term>}
      K.bool.case(U32.is_zero(Hp.Fv(m, c)),
        {Some{Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), d, U32.to_nat(Hp.Fd(2n, m, c)))}} ==
         Some{C.Canon.term(Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), Nat.add(d, k), U32.to_nat(Hp.Fd(2n, m, c)))}, d)} : Maybe<&2, Bk.Term>},
        hz => (
          %Equal.sym(Bool, U32.is_zero(Hp.Fv(m, c)), True{}, hz) :
            {Some{Bk.Term.Var{Bool.pick(Nat, _, d, U32.to_nat(Hp.Fd(2n, m, c)))}} ==
             Some{C.Canon.term(Bk.Term.Var{Bool.pick(Nat, _, Nat.add(d, k), U32.to_nat(Hp.Fd(2n, m, c)))}, d)} : Maybe<&2, Bk.Term>}
          +hnlt = cp.nat_lt_false_of_le(Nat.add(d, k), d, cp.fromT(Nat.is_le(d, Nat.add(d, k)), N.le_add_r(d, k)))
          %Equal.sym(Bool, Nat.is_lt(Nat.add(d, k), d), False{}, hnlt) :
            {Some{Bk.Term.Var{d}} == Some{Bk.Term.Var{C.Canon.var(_, Nat.add(d, k), d)}} : Maybe<&2, Bk.Term>}
          {==}),
        hnz => (
          %Equal.sym(Bool, U32.is_zero(Hp.Fv(m, c)), False{}, hnz) :
            {Some{Bk.Term.Var{Bool.pick(Nat, _, d, U32.to_nat(Hp.Fd(2n, m, c)))}} ==
             Some{C.Canon.term(Bk.Term.Var{Bool.pick(Nat, _, Nat.add(d, k), U32.to_nat(Hp.Fd(2n, m, c)))}, d)} : Maybe<&2, Bk.Term>}
          +hlt = {(%hnz : {Bool.or(_, Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d)) == True{} : Bool}; rv) :
            {Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d) == True{} : Bool}}
          %Equal.sym(Bool, Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d), True{}, hlt) :
            {Some{Bk.Term.Var{U32.to_nat(Hp.Fd(2n, m, c))}} == Some{Bk.Term.Var{C.Canon.var(_, U32.to_nat(Hp.Fd(2n, m, c)), d)}} : Maybe<&2, Bk.Term>}
          {==}))
    case 1n:
      cp.ref_canon(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c), t, d, eb)
    case 2n:
      +eg = cp.u32_to_nat_inj(Hp.Tg(m, c), 2, et)
      +r2 = HpV.view.rc.c2(f, m, c, d, d, 2, hb, eg, {==}, {==}, N.add_zero(d), hr)
      +r3 = HpV.view.rc.c3(f, m, c, d, d, 2, hb, eg, {==}, {==}, N.add_zero(d), hr)
      cp.mk2_canon(a => b => Bk.Term.Ann{a, b},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, k)), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, k)),
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d),
        t, d, d, d, a => b => {==}, a => er => ih2(d, a, r2, er), b => er => ih3(d, b, r3, er), eb)
    case 3n:
      +eg = cp.u32_to_nat_inj(Hp.Tg(m, c), 3, et)
      +r2 = HpV.view.rc.c2(f, m, c, d, d, 3, hb, eg, {==}, {==}, N.add_zero(d), hr)
      +r3 = HpV.view.rc.c3(f, m, c, d, 1n+d, 3, hb, eg, {==}, {==}, cp.nat_add_1(d), hr)
      cp.mk2_canon(a => b => Bk.Term.Let{Hp.V.quan(Hp.Qn(m, c)), a, b},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, k)), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 1n+Nat.add(d, k)),
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 1n+d),
        t, d, d, 1n+d, a => b => {==}, a => er => ih2(d, a, r2, er), b => er => ih3(1n+d, b, r3, er), eb)
    case 4n:
      +eg = cp.u32_to_nat_inj(Hp.Tg(m, c), 4, et)
      +r2 = HpV.view.rc.c2(f, m, c, d, d, 4, hb, eg, {==}, {==}, N.add_zero(d), hr)
      cp.mk1_canon(a => Bk.Term.Typ{a},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, k)), Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d),
        t, d, d, a => {==}, a => er => ih2(d, a, r2, er), eb)
    case 5n:
      +eg = cp.u32_to_nat_inj(Hp.Tg(m, c), 5, et)
      +r2 = HpV.view.rc.c2(f, m, c, d, d, 5, hb, eg, {==}, {==}, N.add_zero(d), hr)
      +r3 = HpV.view.rc.c3(f, m, c, d, d, 5, hb, eg, {==}, {==}, N.add_zero(d), hr)
      cp.mk2_canon(a => b => Bk.Term.Min{a, b},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, k)), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, k)),
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d),
        t, d, d, d, a => b => {==}, a => er => ih2(d, a, r2, er), b => er => ih3(d, b, r3, er), eb)
    case 6n:
      +eg = cp.u32_to_nat_inj(Hp.Tg(m, c), 6, et)
      +r2 = HpV.view.rc.c2(f, m, c, d, d, 6, hb, eg, {==}, {==}, N.add_zero(d), hr)
      +r3 = HpV.view.rc.c3(f, m, c, d, 1n+d, 6, hb, eg, {==}, {==}, cp.nat_add_1(d), hr)
      cp.mk2_canon(a => b => Bk.Term.All{Hp.V.quan(Hp.Qn(m, c)), a, b},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, k)), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 1n+Nat.add(d, k)),
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 1n+d),
        t, d, d, 1n+d, a => b => {==}, a => er => ih2(d, a, r2, er), b => er => ih3(1n+d, b, r3, er), eb)
    case 7n:
      +eg = cp.u32_to_nat_inj(Hp.Tg(m, c), 7, et)
      +r2 = HpV.view.rc.c2(f, m, c, d, 1n+d, 7, hb, eg, {==}, {==}, cp.nat_add_1(d), hr)
      cp.mk1_canon(a => Bk.Term.Lam{Hp.V.quan(Hp.Qn(m, c)), a},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), 1n+Nat.add(d, k)), Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), 1n+d),
        t, d, 1n+d, a => {==}, a => er => ih2(1n+d, a, r2, er), eb)
    case 8n:
      +eg = cp.u32_to_nat_inj(Hp.Tg(m, c), 8, et)
      +r2 = HpV.view.rc.c2(f, m, c, d, d, 8, hb, eg, {==}, {==}, N.add_zero(d), hr)
      +r3 = HpV.view.rc.c3(f, m, c, d, d, 8, hb, eg, {==}, {==}, N.add_zero(d), hr)
      cp.mk2_canon(a => b => Bk.Term.App{Hp.V.quan(Hp.Qn(m, c)), a, b},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, k)), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, k)),
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d),
        t, d, d, d, a => b => {==}, a => er => ih2(d, a, r2, er), b => er => ih3(d, b, r3, er), eb)
    case 9n:
      +eg = cp.u32_to_nat_inj(Hp.Tg(m, c), 9, et)
      +r2 = HpV.view.rc.c2(f, m, c, d, d, 9, hb, eg, {==}, {==}, N.add_zero(d), hr)
      +r3 = HpV.view.rc.c3(f, m, c, d, 1n+d, 9, hb, eg, {==}, {==}, cp.nat_add_1(d), hr)
      cp.mk2_canon(a => b => Bk.Term.Sig{Hp.V.quan(Hp.Qn(m, c)), a, b},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, k)), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 1n+Nat.add(d, k)),
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 1n+d),
        t, d, d, 1n+d, a => b => {==}, a => er => ih2(d, a, r2, er), b => er => ih3(1n+d, b, r3, er), eb)
    case 10n:
      +eg = cp.u32_to_nat_inj(Hp.Tg(m, c), 10, et)
      +r2 = HpV.view.rc.c2(f, m, c, d, d, 10, hb, eg, {==}, {==}, N.add_zero(d), hr)
      +r3 = HpV.view.rc.c3(f, m, c, d, d, 10, hb, eg, {==}, {==}, N.add_zero(d), hr)
      cp.mk2_canon(a => b => Bk.Term.Tup{Hp.V.quan(Hp.Qn(m, c)), a, b},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, k)), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, k)),
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d),
        t, d, d, d, a => b => {==}, a => er => ih2(d, a, r2, er), b => er => ih3(d, b, r3, er), eb)
    case 11n:
      +eg = cp.u32_to_nat_inj(Hp.Tg(m, c), 11, et)
      +r2 = HpV.view.rc.c2(f, m, c, d, d, 11, hb, eg, {==}, {==}, N.add_zero(d), hr)
      cp.mk1_canon(a => Bk.Term.Prj{a},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, k)), Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d),
        t, d, d, a => {==}, a => er => ih2(d, a, r2, er), eb)
    case 12n:
      cp.enu_canon(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c), t, d, eb)
    case 13n:
      cp.lab_canon(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), t, d, eb)
    case 14n:
      +eg = cp.u32_to_nat_inj(Hp.Tg(m, c), 14, et)
      +r3 = HpV.view.rc.c3(f, m, c, d, d, 14, hb, eg, {==}, {==}, N.add_zero(d), hr)
      +r4 = HpV.view.rc.c4(f, m, c, d, d, 14, hb, eg, {==}, {==}, N.add_zero(d), hr)
      cp.mat_canon(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)),
        Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, k)), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, k)),
        Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), d),
        t, d, a => er => ih3(d, a, r3, er), b => er => ih4(d, b, r4, er), eb)
    case 15n:
      +et0 = cp.some_eq(Bk.Term, Bk.Term.Efq{}, t, eb)
      %et0 : {Some{Bk.Term.Efq{}} == Some{C.Canon.term(_, d)} : Maybe<&2, Bk.Term>}
      {==}
    case 16n:
      +eg = cp.u32_to_nat_inj(Hp.Tg(m, c), 16, et)
      +r2 = HpV.view.rc.c2(f, m, c, d, d, 16, hb, eg, {==}, {==}, N.add_zero(d), hr)
      +r3 = HpV.view.rc.c3(f, m, c, d, d, 16, hb, eg, {==}, {==}, N.add_zero(d), hr)
      +r4 = HpV.view.rc.c4(f, m, c, d, d, 16, hb, eg, {==}, {==}, N.add_zero(d), hr)
      cp.mk3_canon(a => b => u => Bk.Term.Eql{a, b, u},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, k)), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, k)), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, k)),
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), d),
        t, d, d, d, d, a => b => u => {==}, a => er => ih2(d, a, r2, er), b => er => ih3(d, b, r3, er), u => er => ih4(d, u, r4, er), eb)
    case 17n:
      +et0 = cp.some_eq(Bk.Term, Bk.Term.Rfl{}, t, eb)
      %et0 : {Some{Bk.Term.Rfl{}} == Some{C.Canon.term(_, d)} : Maybe<&2, Bk.Term>}
      {==}
    case 18n:
      +eg = cp.u32_to_nat_inj(Hp.Tg(m, c), 18, et)
      +r2 = HpV.view.rc.c2(f, m, c, d, d, 18, hb, eg, {==}, {==}, N.add_zero(d), hr)
      +r3 = HpV.view.rc.c3(f, m, c, d, 2n+d, 18, hb, eg, {==}, {==}, cp.nat_add_2(d), hr)
      +r4 = HpV.view.rc.c4(f, m, c, d, d, 18, hb, eg, {==}, {==}, N.add_zero(d), hr)
      cp.mk3_canon(a => b => u => Bk.Term.Rwt{a, b, u},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, k)), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 2n+Nat.add(d, k)), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, k)),
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 2n+d), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), d),
        t, d, d, 2n+d, d, a => b => u => {==}, a => er => ih2(d, a, r2, er), b => er => ih3(2n+d, b, r3, er), u => er => ih4(d, u, r4, er), eb)
    case 19n+_:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, eb)

def cp.canon_down_q(t: Bk.Term, +q: U32, +d: Nat, +h: {Hp.V.q.ok(q, t) == True{} : Bool}) ->
  {Hp.V.q.ok(q, C.Canon.term(t, d)) == True{} : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      h
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      h
    case Bk.Term.Lam{_, _}:
      h
    case Bk.Term.App{_, _, _}:
      h
    case Bk.Term.Sig{_, _, _}:
      h
    case Bk.Term.Tup{_, _, _}:
      h
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def cp.canon_down_leaf(t: Bk.Term, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +k: Nat, +f: Nat,
  +etg: {Hp.Tg(m, c) == Hp.V.tag(t) : U32},
  +hr: {Hp.V.rc(1n+f, m, c, d) == True{} : Bool},
  +hl: {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Nat.add(d, k), t) == True{} : Bool}) ->
  {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, C.Canon.term(t, d)) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+i}:
      +rv = HpV.view.rc.var(f, m, c, d, etg, hr)
      K.bool.case(U32.is_zero(Hp.Fv(m, c)),
        {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, C.Canon.term(Bk.Term.Var{i}, d)) == True{} : Bool},
        hz => (
          +eid = K.nat.is_eq_ok(i, Nat.add(d, k), (%hz : {Bool.pick(Bool, _, Nat.is_eq(i, Nat.add(d, k)), Nat.is_eq(i, U32.to_nat(Hp.Fd(2n, m, c)))) == True{} : Bool}; hl))
          %Equal.sym(Bool, U32.is_zero(Hp.Fv(m, c)), True{}, hz) :
            {Bool.pick(Bool, _, Nat.is_eq(C.Canon.var(Nat.is_lt(i, d), i, d), d), Nat.is_eq(C.Canon.var(Nat.is_lt(i, d), i, d), U32.to_nat(Hp.Fd(2n, m, c)))) == True{} : Bool}
          %Equal.sym(Nat, i, Nat.add(d, k), eid) : {Nat.is_eq(C.Canon.var(Nat.is_lt(_, d), _, d), d) == True{} : Bool}
          +hnlt = cp.nat_lt_false_of_le(Nat.add(d, k), d, cp.fromT(Nat.is_le(d, Nat.add(d, k)), N.le_add_r(d, k)))
          %Equal.sym(Bool, Nat.is_lt(Nat.add(d, k), d), False{}, hnlt) : {Nat.is_eq(C.Canon.var(_, Nat.add(d, k), d), d) == True{} : Bool}
          K.nat.is_eq_refl(d)),
        hnz => (
          +eif = K.nat.is_eq_ok(i, U32.to_nat(Hp.Fd(2n, m, c)), (%hnz : {Bool.pick(Bool, _, Nat.is_eq(i, Nat.add(d, k)), Nat.is_eq(i, U32.to_nat(Hp.Fd(2n, m, c)))) == True{} : Bool}; hl))
          %Equal.sym(Bool, U32.is_zero(Hp.Fv(m, c)), False{}, hnz) :
            {Bool.pick(Bool, _, Nat.is_eq(C.Canon.var(Nat.is_lt(i, d), i, d), d), Nat.is_eq(C.Canon.var(Nat.is_lt(i, d), i, d), U32.to_nat(Hp.Fd(2n, m, c)))) == True{} : Bool}
          %Equal.sym(Nat, i, U32.to_nat(Hp.Fd(2n, m, c)), eif) : {Nat.is_eq(C.Canon.var(Nat.is_lt(_, d), _, d), U32.to_nat(Hp.Fd(2n, m, c))) == True{} : Bool}
          +hlt = {(%hnz : {Bool.or(_, Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d)) == True{} : Bool}; rv) :
            {Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d) == True{} : Bool}}
          %Equal.sym(Bool, Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d), True{}, hlt) : {Nat.is_eq(C.Canon.var(_, U32.to_nat(Hp.Fd(2n, m, c)), d), U32.to_nat(Hp.Fd(2n, m, c))) == True{} : Bool}
          K.nat.is_eq_refl(U32.to_nat(Hp.Fd(2n, m, c)))))
    case Bk.Term.Ref{_}:
      hl
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      hl
    case Bk.Term.Mat{_, _, _}:
      hl
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def cp.canon_down_chk(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +k: Nat, +t: Bk.Term,
  +etg: {Hp.Tg(m, c) == Hp.V.tag(t) : U32},
  +hr: {Hp.V.rc(1n+f, m, c, d) == True{} : Bool},
  +hchk: {Hp.V.chk(x, m, c, Nat.add(d, k), t) == True{} : Bool}) ->
  {Hp.V.chk(x, m, c, d, C.Canon.term(t, d)) == True{} : Bool}:
  +b1 = Bool.not(Hp.Fl(m, c, Mc.F.build()))
  +b2 = Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t))
  +b3 = Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
  +b4 = Hp.V.q.ok(Hp.Qn(m, c), t)
  +b5 = Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Nat.add(d, k), t)
  +b6 = Hp.V.fv.ok(m, c)
  +b7 = Hp.V.st.ok(m, c)
  +l6 = K.bool.and_l(b1 && b2 && b3 && b4 && b5 && b6, b7, hchk)
  +c7 = K.bool.and_r(b1 && b2 && b3 && b4 && b5 && b6, b7, hchk)
  +l5 = K.bool.and_l(b1 && b2 && b3 && b4 && b5, b6, l6)
  +c6 = K.bool.and_r(b1 && b2 && b3 && b4 && b5, b6, l6)
  +l4 = K.bool.and_l(b1 && b2 && b3 && b4, b5, l5)
  +c5 = K.bool.and_r(b1 && b2 && b3 && b4, b5, l5)
  +l3 = K.bool.and_l(b1 && b2 && b3, b4, l4)
  +c4 = K.bool.and_r(b1 && b2 && b3, b4, l4)
  +l2 = K.bool.and_l(b1 && b2, b3, l3)
  +c3 = K.bool.and_r(b1 && b2, b3, l3)
  +c1 = K.bool.and_l(b1, b2, l2)
  +c2 = K.bool.and_r(b1, b2, l2)
  +t2 = C.Canon.term(t, d)
  +p2 = Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t2))
  +p3 = Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t2, False{})
  +p4 = Hp.V.q.ok(Hp.Qn(m, c), t2)
  +p5 = Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t2)
  +c2p = {(%Equal.sym(Bool, El.Term.is_data(t2), El.Term.is_data(t), C.canon.data(t, d)) :
    {Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), _) == True{} : Bool}; c2) : {p2 == True{} : Bool}}
  +c3p = {(%Equal.sym(Bool, El.Eval.vals(Hp.Cx.ds(x), t2, False{}), El.Eval.vals(Hp.Cx.ds(x), t, False{}), C.canon.vals(Hp.Cx.ds(x), t, d, False{})) :
    {Bool.not(Hp.Fl(m, c, Mc.F.value())) || _ == True{} : Bool}; c3) : {p3 == True{} : Bool}}
  +c4p = cp.canon_down_q(t, Hp.Qn(m, c), d, c4)
  +c5p = cp.canon_down_leaf(t, x, m, c, d, k, f, etg, hr, c5)
  K.bool.and_i(b1 && p2 && p3 && p4 && p5 && b6, b7,
    K.bool.and_i(b1 && p2 && p3 && p4 && p5, b6,
      K.bool.and_i(b1 && p2 && p3 && p4, p5,
        K.bool.and_i(b1 && p2 && p3, p4,
          K.bool.and_i(b1 && p2, p3,
            K.bool.and_i(b1, p2, c1, c2p), c3p), c4p), c5p), c6), c7)

def cp.chk_not_build(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hchk: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}:
  +b1 = Bool.not(Hp.Fl(m, c, Mc.F.build()))
  +b2 = Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t))
  +b3 = Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
  +b4 = Hp.V.q.ok(Hp.Qn(m, c), t)
  +b5 = Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t)
  +b6 = Hp.V.fv.ok(m, c)
  +b7 = Hp.V.st.ok(m, c)
  +l6 = K.bool.and_l(b1 && b2 && b3 && b4 && b5 && b6, b7, hchk)
  +l5 = K.bool.and_l(b1 && b2 && b3 && b4 && b5, b6, l6)
  +l4 = K.bool.and_l(b1 && b2 && b3 && b4, b5, l5)
  +l3 = K.bool.and_l(b1 && b2 && b3, b4, l4)
  +l2 = K.bool.and_l(b1 && b2, b3, l3)
  K.bool.not_t(Hp.Fl(m, c, Mc.F.build()), K.bool.and_l(b1, b2, l2))

def cp.view_canon_down(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +k: Nat, +t: Bk.Term,
  +hr: {Hp.V.rc(g, m, c, d) == True{} : Bool},
  +e: {Hp.V.tm(g, x, m, c, Nat.add(d, k)) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.tm(g, x, m, c, d) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}:
  match g:
    case 0n:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case 1n++f:
      +etg = Hp.view.tag(1n+f, x, m, c, Nat.add(d, k), t, e)
      cp.vkeep_inv(U32.is_zero(c),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, Nat.add(d, k), Hp.V.quan(Hp.Qn(m, c)),
          e2 => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e2), e2 => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e2),
          e2 => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e2)), x, m, c, Nat.add(d, k), t,
        {Hp.V.tm(1n+f, x, m, c, d) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, e,
        hz => eb => hchk => (
          +hb = cp.chk_not_build(x, m, c, Nat.add(d, k), t, hchk)
          +eb2 = cp.canon_down_build(U32.to_nat(Hp.Tg(m, c)), f, x, m, c, d, k, t, {==}, hb, hr,
            e2 => u => r => ev => cp.view_canon_down(f, x, m, Hp.Fd(2n, m, c), e2, k, u, r, ev),
            e2 => u => r => ev => cp.view_canon_down(f, x, m, Hp.Fd(3n, m, c), e2, k, u, r, ev),
            e2 => u => r => ev => cp.view_canon_down(f, x, m, Hp.Fd(4n, m, c), e2, k, u, r, ev), eb)
          +hchk2 = cp.canon_down_chk(f, x, m, c, d, k, t, etg, hr, hchk)
          cp.vkeep_intro(U32.is_zero(c),
            Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
              e2 => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e2), e2 => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e2),
              e2 => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e2)), x, m, c, d, C.Canon.term(t, d), hz, eb2, hchk2)))

def cp.ag_terms_len(es: List<&2, A.Ag>) -> {List.length(&2, Bk.Term, A.Ag.terms(es)) == List.length(&2, A.Ag, es) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{A.Ag{_, _, _}, rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Bk.Term, A.Ag.terms(rest)), List.length(&2, A.Ag, rest), cp.ag_terms_len(rest))

# Sharing lemma: if V.rc(g, m, s, cj) and V.tm(g, x, m, s, d0 + cj) == Some{u} and (|es| <= d0 || STATIC(s)),
# then V.tm(g, x, m, s, cj) == Some{Canon(subst(u, Ag.terms(es), cj), cj)}
def cp.share_view(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +s: U32, +d0: Nat, +cj: Nat, +u: Bk.Term, +es: List<&2, A.Ag>,
  +hrc: {Hp.V.rc(g, m, s, cj) == True{} : Bool},
  +htm: {Hp.V.tm(g, x, m, s, Nat.add(d0, cj)) == Some{u} : Maybe<&2, Bk.Term>},
  +hcond: {Nat.is_le(List.length(&2, A.Ag, es), d0) || Hp.Fl(m, s, Mc.F.static()) == True{} : Bool}) ->
  {Hp.V.tm(g, x, m, s, cj) == Some{C.Canon.term(El.Term.subst(u, A.Ag.terms(es), cj), cj)} : Maybe<&2, Bk.Term>}:
  cp.or_elim(Nat.is_le(List.length(&2, A.Ag, es), d0), Hp.Fl(m, s, Mc.F.static()),
    {Hp.V.tm(g, x, m, s, cj) == Some{C.Canon.term(El.Term.subst(u, A.Ag.terms(es), cj), cj)} : Maybe<&2, Bk.Term>}, hcond,
    hlen => (
      +htm2 = {(%cp.nat_add_comm(d0, cj) : {Hp.V.tm(g, x, m, s, _) == Some{u} : Maybe<&2, Bk.Term>}; htm) :
        {Hp.V.tm(g, x, m, s, Nat.add(cj, d0)) == Some{u} : Maybe<&2, Bk.Term>}}
      +e0 = cp.view_canon_down(g, x, m, s, cj, d0, u, hrc, htm2)
      +u0 = C.Canon.term(u, cj)
      +ed = Hp.view.deeper(g, x, m, s, cj, d0, u0, hrc, e0)
      +eu = cp.some_eq(Bk.Term, u, El.Term.shift(u0, d0, cj),
        Equal.trans(Maybe<&2, Bk.Term>, Some{u}, Hp.V.tm(g, x, m, s, Nat.add(cj, d0)), Some{El.Term.shift(u0, d0, cj)},
          Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, s, Nat.add(cj, d0)), Some{u}, htm2), ed))
      +hcan = Hp.view.canon(g, x, m, s, cj, u0, hrc, e0)
      +hlen2 = {(%Equal.sym(Nat, List.length(&2, Bk.Term, A.Ag.terms(es)), List.length(&2, A.Ag, es), cp.ag_terms_len(es)) :
        {Nat.is_le(_, d0) == True{} : Bool}; hlen) : {Nat.is_le(List.length(&2, Bk.Term, A.Ag.terms(es)), d0) == True{} : Bool}}
      +esub = C.canon.subst_below(u0, A.Ag.terms(es), d0, cj, hcan, hlen2)
      +esub2 = Equal.trans(Bk.Term, C.Canon.term(El.Term.subst(u, A.Ag.terms(es), cj), cj),
        C.Canon.term(El.Term.subst(El.Term.shift(u0, d0, cj), A.Ag.terms(es), cj), cj), u0,
        Equal.cong(Bk.Term, Bk.Term, z => C.Canon.term(El.Term.subst(z, A.Ag.terms(es), cj), cj), u, El.Term.shift(u0, d0, cj), eu), esub)
      Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, s, cj), Some{u0}, Some{C.Canon.term(El.Term.subst(u, A.Ag.terms(es), cj), cj)},
        e0, Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, u0, C.Canon.term(El.Term.subst(u, A.Ag.terms(es), cj), cj),
          Equal.sym(Bk.Term, C.Canon.term(El.Term.subst(u, A.Ag.terms(es), cj), cj), u0, esub2)))),
    hst => (
      +hcl = Hp.view.closed(g, x, m, s, Nat.add(d0, cj), cj, u, hst, hrc, htm)
      +esub = C.canon.subst_closed(u, A.Ag.terms(es), cj, hcl)
      +est = Hp.view.static(g, x, m, s, Nat.add(d0, cj), cj, u, hst, htm)
      Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, s, cj), Some{u}, Some{C.Canon.term(El.Term.subst(u, A.Ag.terms(es), cj), cj)},
        est, Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, u, C.Canon.term(El.Term.subst(u, A.Ag.terms(es), cj), cj),
          Equal.sym(Bk.Term, C.Canon.term(El.Term.subst(u, A.Ag.terms(es), cj), cj), u, esub)))))

# V.cells equality, framing, and fuel shrinking (via acyclicity)
# --------------------------------------------------------------

def cp.vmask_not_build(+m: Cr.Cir.Cells, +c: U32, +hb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}) ->
  {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}:
  %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hb) :
    {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 57344), 13n))), Hs.Tbl.mask(Hp.Tg(m, c))) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}
  {==}

def cp.vapp_cong(+b: U32, +xs1: List<&2, U32>, +xs2: List<&2, U32>, +r1: List<&2, U32>, +r2: List<&2, U32>,
  hx: {U32.is_zero(b) == False{} : Bool} -> {xs1 == xs2 : List<&2, U32>},
  +hr: {r1 == r2 : List<&2, U32>}) ->
  {Hp.V.app(b, xs1, r1) == Hp.V.app(b, xs2, r2) : List<&2, U32>}:
  K.bool.case(U32.is_zero(b), {Hp.V.app(b, xs1, r1) == Hp.V.app(b, xs2, r2) : List<&2, U32>},
    ht => (
      %Equal.sym(Bool, U32.is_zero(b), True{}, ht) : {Bool.pick(List<&2, U32>, _, r1, List.append(&2, U32, xs1, r1)) == Bool.pick(List<&2, U32>, _, r2, List.append(&2, U32, xs2, r2)) : List<&2, U32>}
      hr),
    hf => (
      %Equal.sym(Bool, U32.is_zero(b), False{}, hf) : {Bool.pick(List<&2, U32>, _, r1, List.append(&2, U32, xs1, r1)) == Bool.pick(List<&2, U32>, _, r2, List.append(&2, U32, xs2, r2)) : List<&2, U32>}
      %Equal.sym(List<&2, U32>, xs1, xs2, hx(hf)) : {List.append(&2, U32, _, r1) == List.append(&2, U32, xs2, r2) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, xs2, z), r1, r2, hr)))

def cp.vkid_some(+t: Bk.Term, +k: Nat, +r: Maybe<&2, Bk.Term>, -G: Type,
  +e: {r == Hp.V.kid(t, k) : Maybe<&2, Bk.Term>},
  +hmk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), Hp.V.bit(k))) == False{} : Bool},
  f: @+u: Bk.Term -> @+eu: {r == Some{u} : Maybe<&2, Bk.Term>} -> G) -> G:
  match t k:
    case Bk.Term.Ann{a, _} 2n:
      f(a, e)
    case Bk.Term.Ann{_, b} 3n:
      f(b, e)
    case Bk.Term.Let{_, a, _} 2n:
      f(a, e)
    case Bk.Term.Let{_, _, b} 3n:
      f(b, e)
    case Bk.Term.Typ{a} 2n:
      f(a, e)
    case Bk.Term.Min{a, _} 2n:
      f(a, e)
    case Bk.Term.Min{_, b} 3n:
      f(b, e)
    case Bk.Term.All{_, a, _} 2n:
      f(a, e)
    case Bk.Term.All{_, _, b} 3n:
      f(b, e)
    case Bk.Term.Lam{_, a} 2n:
      f(a, e)
    case Bk.Term.App{_, a, _} 2n:
      f(a, e)
    case Bk.Term.App{_, _, b} 3n:
      f(b, e)
    case Bk.Term.Sig{_, a, _} 2n:
      f(a, e)
    case Bk.Term.Sig{_, _, b} 3n:
      f(b, e)
    case Bk.Term.Tup{_, a, _} 2n:
      f(a, e)
    case Bk.Term.Tup{_, _, b} 3n:
      f(b, e)
    case Bk.Term.Prj{a} 2n:
      f(a, e)
    case Bk.Term.Mat{_, a, _} 3n:
      f(a, e)
    case Bk.Term.Mat{_, _, b} 4n:
      f(b, e)
    case Bk.Term.Eql{a, _, _} 2n:
      f(a, e)
    case Bk.Term.Eql{_, b, _} 3n:
      f(b, e)
    case Bk.Term.Eql{_, _, c} 4n:
      f(c, e)
    case Bk.Term.Rwt{a, _, _} 2n:
      f(a, e)
    case Bk.Term.Rwt{_, b, _} 3n:
      f(b, e)
    case Bk.Term.Rwt{_, _, c} 4n:
      f(c, e)
    case Bk.Term.Var{_} _:
      K.bool.tf(G, {(%Hs.mask.zero_and(Hp.V.bit(k)) : {U32.is_zero(_) == False{} : Bool}; hmk) : {True{} == False{} : Bool}})
    case Bk.Term.Ref{_} _:
      K.bool.tf(G, {(%Hs.mask.zero_and(Hp.V.bit(k)) : {U32.is_zero(_) == False{} : Bool}; hmk) : {True{} == False{} : Bool}})
    case Bk.Term.Enu{_} _:
      K.bool.tf(G, {(%Hs.mask.zero_and(Hp.V.bit(k)) : {U32.is_zero(_) == False{} : Bool}; hmk) : {True{} == False{} : Bool}})
    case Bk.Term.Lab{_} _:
      K.bool.tf(G, {(%Hs.mask.zero_and(Hp.V.bit(k)) : {U32.is_zero(_) == False{} : Bool}; hmk) : {True{} == False{} : Bool}})
    case Bk.Term.Efq{} _:
      K.bool.tf(G, {(%Hs.mask.zero_and(Hp.V.bit(k)) : {U32.is_zero(_) == False{} : Bool}; hmk) : {True{} == False{} : Bool}})
    case Bk.Term.Rfl{} _:
      K.bool.tf(G, {(%Hs.mask.zero_and(Hp.V.bit(k)) : {U32.is_zero(_) == False{} : Bool}; hmk) : {True{} == False{} : Bool}})
    case Bk.Term.Ann{_, _} 0n:
      K.bool.tf(G, hmk)
    case Bk.Term.Ann{_, _} 1n:
      K.bool.tf(G, hmk)
    case Bk.Term.Ann{_, _} 4n:
      K.bool.tf(G, hmk)
    case Bk.Term.Ann{_, _} 5n+_:
      K.bool.tf(G, hmk)
    case Bk.Term.Let{_, _, _} 0n:
      K.bool.tf(G, hmk)
    case Bk.Term.Let{_, _, _} 1n:
      K.bool.tf(G, hmk)
    case Bk.Term.Let{_, _, _} 4n:
      K.bool.tf(G, hmk)
    case Bk.Term.Let{_, _, _} 5n+_:
      K.bool.tf(G, hmk)
    case Bk.Term.Typ{_} 0n:
      K.bool.tf(G, hmk)
    case Bk.Term.Typ{_} 1n:
      K.bool.tf(G, hmk)
    case Bk.Term.Typ{_} 3n:
      K.bool.tf(G, hmk)
    case Bk.Term.Typ{_} 4n:
      K.bool.tf(G, hmk)
    case Bk.Term.Typ{_} 5n+_:
      K.bool.tf(G, hmk)
    case Bk.Term.Min{_, _} 0n:
      K.bool.tf(G, hmk)
    case Bk.Term.Min{_, _} 1n:
      K.bool.tf(G, hmk)
    case Bk.Term.Min{_, _} 4n:
      K.bool.tf(G, hmk)
    case Bk.Term.Min{_, _} 5n+_:
      K.bool.tf(G, hmk)
    case Bk.Term.All{_, _, _} 0n:
      K.bool.tf(G, hmk)
    case Bk.Term.All{_, _, _} 1n:
      K.bool.tf(G, hmk)
    case Bk.Term.All{_, _, _} 4n:
      K.bool.tf(G, hmk)
    case Bk.Term.All{_, _, _} 5n+_:
      K.bool.tf(G, hmk)
    case Bk.Term.Lam{_, _} 0n:
      K.bool.tf(G, hmk)
    case Bk.Term.Lam{_, _} 1n:
      K.bool.tf(G, hmk)
    case Bk.Term.Lam{_, _} 3n:
      K.bool.tf(G, hmk)
    case Bk.Term.Lam{_, _} 4n:
      K.bool.tf(G, hmk)
    case Bk.Term.Lam{_, _} 5n+_:
      K.bool.tf(G, hmk)
    case Bk.Term.App{_, _, _} 0n:
      K.bool.tf(G, hmk)
    case Bk.Term.App{_, _, _} 1n:
      K.bool.tf(G, hmk)
    case Bk.Term.App{_, _, _} 4n:
      K.bool.tf(G, hmk)
    case Bk.Term.App{_, _, _} 5n+_:
      K.bool.tf(G, hmk)
    case Bk.Term.Sig{_, _, _} 0n:
      K.bool.tf(G, hmk)
    case Bk.Term.Sig{_, _, _} 1n:
      K.bool.tf(G, hmk)
    case Bk.Term.Sig{_, _, _} 4n:
      K.bool.tf(G, hmk)
    case Bk.Term.Sig{_, _, _} 5n+_:
      K.bool.tf(G, hmk)
    case Bk.Term.Tup{_, _, _} 0n:
      K.bool.tf(G, hmk)
    case Bk.Term.Tup{_, _, _} 1n:
      K.bool.tf(G, hmk)
    case Bk.Term.Tup{_, _, _} 4n:
      K.bool.tf(G, hmk)
    case Bk.Term.Tup{_, _, _} 5n+_:
      K.bool.tf(G, hmk)
    case Bk.Term.Prj{_} 0n:
      K.bool.tf(G, hmk)
    case Bk.Term.Prj{_} 1n:
      K.bool.tf(G, hmk)
    case Bk.Term.Prj{_} 3n:
      K.bool.tf(G, hmk)
    case Bk.Term.Prj{_} 4n:
      K.bool.tf(G, hmk)
    case Bk.Term.Prj{_} 5n+_:
      K.bool.tf(G, hmk)
    case Bk.Term.Mat{_, _, _} 0n:
      K.bool.tf(G, hmk)
    case Bk.Term.Mat{_, _, _} 1n:
      K.bool.tf(G, hmk)
    case Bk.Term.Mat{_, _, _} 2n:
      K.bool.tf(G, hmk)
    case Bk.Term.Mat{_, _, _} 5n+_:
      K.bool.tf(G, hmk)
    case Bk.Term.Eql{_, _, _} 0n:
      K.bool.tf(G, hmk)
    case Bk.Term.Eql{_, _, _} 1n:
      K.bool.tf(G, hmk)
    case Bk.Term.Eql{_, _, _} 5n+_:
      K.bool.tf(G, hmk)
    case Bk.Term.Rwt{_, _, _} 0n:
      K.bool.tf(G, hmk)
    case Bk.Term.Rwt{_, _, _} 1n:
      K.bool.tf(G, hmk)
    case Bk.Term.Rwt{_, _, _} 5n+_:
      K.bool.tf(G, hmk)

def cp.kid_tm(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +k: Nat, +t: Bk.Term, -G: Type,
  +e: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), Hp.V.bit(k))) == False{} : Bool},
  fn: @+u: Bk.Term -> @+eu: {Hp.V.tm(f, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))) == Some{u} : Maybe<&2, Bk.Term>} -> G) -> G:
  +etg = Hp.view.tag(1n+f, x, m, c, d, t, e)
  +ek = Hp.view.kid(f, x, m, c, d, k, t, e, hk)
  +hk2 = {(%etg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), Hp.V.bit(k))) == False{} : Bool}; hk) :
    {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), Hp.V.bit(k))) == False{} : Bool}}
  cp.vkid_some(t, k, Hp.V.tm(f, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))), G, ek, hk2, fn)

def cp.cells_eq_of_tm(+g1: Nat, +g2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t1: Bk.Term, +t2: Bk.Term,
  +e1: {Hp.V.tm(g1, x, m, c, d) == Some{t1} : Maybe<&2, Bk.Term>},
  +e2: {Hp.V.tm(g2, x, m, c, d) == Some{t2} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.cells(g1, m, c) == Hp.V.cells(g2, m, c) : List<&2, U32>}:
  match g1 g2:
    case 0n _:
      cp.none_ne_some(Bk.Term, {Hp.V.cells(0n, m, c) == Hp.V.cells(g2, m, c) : List<&2, U32>}, t1, e1)
    case 1n+_ 0n:
      cp.none_ne_some(Bk.Term, {Hp.V.cells(g1, m, c) == Hp.V.cells(0n, m, c) : List<&2, U32>}, t2, e2)
    case 1n++f1 1n++f2:
      +hb = cp.chk_not_build(x, m, c, d, t1, Hp.view.chk(1n+f1, x, m, c, d, t1, e1))
      +emk = cp.vmask_not_build(m, c, hb)
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(f1, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f1, m, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(Hp.V.mask(m, c), 4), Hp.V.cells(f1, m, Hp.Fd(4n, m, c)), []))),
        Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(f2, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f2, m, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(Hp.V.mask(m, c), 4), Hp.V.cells(f2, m, Hp.Fd(4n, m, c)), []))),
        cp.vapp_cong(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(f1, m, Hp.Fd(2n, m, c)), Hp.V.cells(f2, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f1, m, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(Hp.V.mask(m, c), 4), Hp.V.cells(f1, m, Hp.Fd(4n, m, c)), [])),
          Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f2, m, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(Hp.V.mask(m, c), 4), Hp.V.cells(f2, m, Hp.Fd(4n, m, c)), [])),
          hz => (
            +hk = {(%emk : {U32.is_zero(U32.and(_, 1)) == False{} : Bool}; hz) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool}}
            cp.kid_tm(f1, x, m, c, d, 2n, t1, {Hp.V.cells(f1, m, Hp.Fd(2n, m, c)) == Hp.V.cells(f2, m, Hp.Fd(2n, m, c)) : List<&2, U32>}, e1, hk,
              u1 => eu1 => cp.kid_tm(f2, x, m, c, d, 2n, t2, {Hp.V.cells(f1, m, Hp.Fd(2n, m, c)) == Hp.V.cells(f2, m, Hp.Fd(2n, m, c)) : List<&2, U32>}, e2, hk,
                u2 => eu2 => cp.cells_eq_of_tm(f1, f2, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), u1, u2, eu1, eu2)))),
          cp.vapp_cong(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f1, m, Hp.Fd(3n, m, c)), Hp.V.cells(f2, m, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(Hp.V.mask(m, c), 4), Hp.V.cells(f1, m, Hp.Fd(4n, m, c)), []),
            Hp.V.app(U32.and(Hp.V.mask(m, c), 4), Hp.V.cells(f2, m, Hp.Fd(4n, m, c)), []),
            hz => (
              +hk = {(%emk : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; hz) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == False{} : Bool}}
              cp.kid_tm(f1, x, m, c, d, 3n, t1, {Hp.V.cells(f1, m, Hp.Fd(3n, m, c)) == Hp.V.cells(f2, m, Hp.Fd(3n, m, c)) : List<&2, U32>}, e1, hk,
                u1 => eu1 => cp.kid_tm(f2, x, m, c, d, 3n, t2, {Hp.V.cells(f1, m, Hp.Fd(3n, m, c)) == Hp.V.cells(f2, m, Hp.Fd(3n, m, c)) : List<&2, U32>}, e2, hk,
                  u2 => eu2 => cp.cells_eq_of_tm(f1, f2, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), u1, u2, eu1, eu2)))),
            cp.vapp_cong(U32.and(Hp.V.mask(m, c), 4), Hp.V.cells(f1, m, Hp.Fd(4n, m, c)), Hp.V.cells(f2, m, Hp.Fd(4n, m, c)), [], [],
              hz => (
                +hk = {(%emk : {U32.is_zero(U32.and(_, 4)) == False{} : Bool}; hz) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4)) == False{} : Bool}}
                cp.kid_tm(f1, x, m, c, d, 4n, t1, {Hp.V.cells(f1, m, Hp.Fd(4n, m, c)) == Hp.V.cells(f2, m, Hp.Fd(4n, m, c)) : List<&2, U32>}, e1, hk,
                  u1 => eu1 => cp.kid_tm(f2, x, m, c, d, 4n, t2, {Hp.V.cells(f1, m, Hp.Fd(4n, m, c)) == Hp.V.cells(f2, m, Hp.Fd(4n, m, c)) : List<&2, U32>}, e2, hk,
                    u2 => eu2 => cp.cells_eq_of_tm(f1, f2, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), u1, u2, eu1, eu2)))),
              {==}))))

def cp.same_fds(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, -G: Type, +h: {Hp.V.same(m, m2, c) == True{} : Bool},
  k: @+e0: {Hp.Fd(0n, m2, c) == Hp.Fd(0n, m, c) : U32} -> @+e2: {Hp.Fd(2n, m2, c) == Hp.Fd(2n, m, c) : U32} ->
    @+e3: {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32} -> @+e4: {Hp.Fd(4n, m2, c) == Hp.Fd(4n, m, c) : U32} -> G) -> G:
  +b0 = U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c))
  +b2 = U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c))
  +b3 = U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c))
  +b4 = U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c))
  +l3 = K.bool.and_l(b0 && b2 && b3, b4, h)
  +c4 = K.bool.and_r(b0 && b2 && b3, b4, h)
  +l2 = K.bool.and_l(b0 && b2, b3, l3)
  +c3 = K.bool.and_r(b0 && b2, b3, l3)
  +c0 = K.bool.and_l(b0, b2, l2)
  +c2 = K.bool.and_r(b0, b2, l2)
  k(cp.u32_is_eq_ok(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), c0),
    cp.u32_is_eq_ok(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), c2),
    cp.u32_is_eq_ok(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), c3),
    cp.u32_is_eq_ok(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c), c4))

def cp.agree_app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {Hp.Agree(List.append(&2, U32, xs, ys), m, m2) == True{} : Bool}) -> {Hp.Agree(xs, m, m2) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2),
        K.bool.and_l(Hp.V.same(m, m2, c), Hp.Agree(List.append(&2, U32, rest, ys), m, m2), h),
        cp.agree_app_l(rest, ys, m, m2, K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(List.append(&2, U32, rest, ys), m, m2), h)))

def cp.agree_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {Hp.Agree(List.append(&2, U32, xs, ys), m, m2) == True{} : Bool}) -> {Hp.Agree(ys, m, m2) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      cp.agree_app_r(rest, ys, m, m2, K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(List.append(&2, U32, rest, ys), m, m2), h))

def cp.agree_vapp_l(+b: U32, +xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +hb: {U32.is_zero(b) == False{} : Bool}, +h: {Hp.Agree(Hp.V.app(b, xs, ys), m, m2) == True{} : Bool}) ->
  {Hp.Agree(xs, m, m2) == True{} : Bool}:
  +h2 = {(%hb : {Hp.Agree(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), m, m2) == True{} : Bool}; h) :
    {Hp.Agree(List.append(&2, U32, xs, ys), m, m2) == True{} : Bool}}
  cp.agree_app_l(xs, ys, m, m2, h2)

def cp.agree_vapp_r(+b: U32, +xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {Hp.Agree(Hp.V.app(b, xs, ys), m, m2) == True{} : Bool}) -> {Hp.Agree(ys, m, m2) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {Hp.Agree(ys, m, m2) == True{} : Bool},
    ht => (%ht : {Hp.Agree(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), m, m2) == True{} : Bool}; h),
    hf => cp.agree_app_r(xs, ys, m, m2, (%hf : {Hp.Agree(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), m, m2) == True{} : Bool}; h)))

def cp.vmask_of_f0(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +e0: {Hp.Fd(0n, m2, c) == Hp.Fd(0n, m, c) : U32}) ->
  {Hp.V.mask(m2, c) == Hp.V.mask(m, c) : U32}:
  %Equal.sym(U32, Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0) :
    {Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
      U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 57344), 13n))), Hs.Tbl.mask(U32.and(_, 63))) ==
     Hp.V.mask(m, c) : U32}
  {==}

def cp.cells_frame(+g: Nat, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {Hp.Agree(Hp.V.cells(g, m, c), m, m2) == True{} : Bool}) ->
  {Hp.V.cells(g, m2, c) == Hp.V.cells(g, m, c) : List<&2, U32>}:
  match g:
    case 0n:
      {==}
    case 1n++f:
      +mk = Hp.V.mask(m, c)
      +s4 = Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])
      +s3 = Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), s4)
      +s2 = Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), s3)
      +hs = K.bool.and_l(Hp.V.same(m, m2, c), Hp.Agree(s2, m, m2), ha)
      +hr = K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(s2, m, m2), ha)
      +hr3 = cp.agree_vapp_r(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), s3, m, m2, hr)
      +hr4 = cp.agree_vapp_r(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), s4, m, m2, hr3)
      cp.same_fds(m, m2, c, {Hp.V.cells(1n+f, m2, c) == Hp.V.cells(1n+f, m, c) : List<&2, U32>}, hs,
        e0 => e2 => e3 => e4 => (
          +emk = cp.vmask_of_f0(m, m2, c, e0)
          %Equal.sym(U32, Hp.V.mask(m2, c), mk, emk) :
            {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m2, c)),
              Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)),
                Hp.V.app(U32.and(_, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, c)), [])))} == Con{c, s2} : List<&2, U32>}
          %Equal.sym(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), e2) :
            {Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, _),
              Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)),
                Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, c)), [])))} == Con{c, s2} : List<&2, U32>}
          %Equal.sym(U32, Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), e3) :
            {Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, _),
                Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, c)), [])))} == Con{c, s2} : List<&2, U32>}
          %Equal.sym(U32, Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c), e4) :
            {Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)),
                Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, _), [])))} == Con{c, s2} : List<&2, U32>}
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
            Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)),
                Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), []))), s2,
            cp.vapp_cong(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)),
                Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), [])), s3,
              hz => cp.cells_frame(f, m, m2, Hp.Fd(2n, m, c), cp.agree_vapp_l(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), s3, m, m2, hz, hr)),
              cp.vapp_cong(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
                Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), []), s4,
                hz => cp.cells_frame(f, m, m2, Hp.Fd(3n, m, c), cp.agree_vapp_l(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), s4, m, m2, hz, hr3)),
                cp.vapp_cong(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], [],
                  hz => cp.cells_frame(f, m, m2, Hp.Fd(4n, m, c), cp.agree_vapp_l(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], m, m2, hz, hr4)),
                  {==}))))))

# Acyclicity and fuel shrinking for V.tm / V.rc
# ---------------------------------------------

def cp.step(+m: Cr.Cir.Cells, +u: U32, +v: U32) -> Bool:
  Bool.not(Hp.Fl(m, u, Mc.F.build())) && K.Mem(Hp.Ptrs(m, u), v)

def cp.path(+m: Cr.Cir.Cells, ps: List<&2, U32>, +u: U32, +v: U32) -> Bool:
  match ps:
    case Nil{}:
      cp.step(m, u, v)
    case Con{+w, rest}:
      cp.step(m, u, w) && cp.path(m, rest, w, v)

def cp.or_case(-A: Type, -B: Type, -G: Type, o: Or(A, B), fa: A -> G, fb: B -> G) -> G:
  match o:
    case Inl{a}:
      fa(a)
    case Inr{b}:
      fb(b)

def cp.pair_case(-A: Data, -B: Data, -G: Type, p: A & B, f: @+a: A -> @+b: B -> G) -> G:
  match p:
    case (+a, +b):
      f(a, b)

def cp.sig_case(-A: Data, -P: A -> Type, -G: Type, s: &x:A -> P(x), f: @+x: A -> P(x) -> G) -> G:
  match s:
    case (+x, p):
      f(x, p)

def cp.vopt_mem(+b: U32, +x: U32, +rest: List<&2, U32>, +v: U32,
  +h: {K.Mem(Hp.V.opt(b, x, rest), v) == True{} : Bool}) ->
  Or({U32.is_zero(b) == False{} : Bool} & {x == v : U32}, {K.Mem(rest, v) == True{} : Bool}):
  K.bool.case(U32.is_zero(b),
    Or({U32.is_zero(b) == False{} : Bool} & {x == v : U32}, {K.Mem(rest, v) == True{} : Bool}),
    hz => Inr{(%hz : {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{x, rest}), v) == True{} : Bool}; h)},
    hnz => (
      +h2 = {(%hnz : {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{x, rest}), v) == True{} : Bool}; h) :
        {U32.is_eq(x, v) || K.Mem(rest, v) == True{} : Bool}}
      cp.or_elim(U32.is_eq(x, v), K.Mem(rest, v),
        Or({U32.is_zero(b) == False{} : Bool} & {x == v : U32}, {K.Mem(rest, v) == True{} : Bool}), h2,
        he => Inl{(hnz, cp.u32_is_eq_ok(x, v, he))}, hr => Inr{hr})))

def cp.vopt_mem_hd(+b: U32, +x: U32, +rest: List<&2, U32>, +hb: {U32.is_zero(b) == False{} : Bool}) ->
  {K.Mem(Hp.V.opt(b, x, rest), x) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_zero(b), False{}, hb) : {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{x, rest}), x) == True{} : Bool}
  K.bool.or_l(U32.is_eq(x, x), K.Mem(rest, x), cp.u32_eq_refl(x))

def cp.vopt_mem_tl(+b: U32, +x: U32, +rest: List<&2, U32>, +v: U32, +hr: {K.Mem(rest, v) == True{} : Bool}) ->
  {K.Mem(Hp.V.opt(b, x, rest), v) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {K.Mem(Hp.V.opt(b, x, rest), v) == True{} : Bool},
    hz => (%Equal.sym(Bool, U32.is_zero(b), True{}, hz) : {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{x, rest}), v) == True{} : Bool}; hr),
    hnz => (%Equal.sym(Bool, U32.is_zero(b), False{}, hnz) : {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{x, rest}), v) == True{} : Bool};
      K.bool.or_r(U32.is_eq(x, v), K.Mem(rest, v), hr)))

def cp.step_drops_tm(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +u: U32, +v: U32, +d: Nat, +t: Bk.Term,
  +e: {Hp.V.tm(g, x, m, u, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hs: {cp.step(m, u, v) == True{} : Bool}) ->
  &f:Nat -> &d2:Nat -> &t2:Bk.Term -> {g == 1n+f : Nat} & {Hp.V.tm(f, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>}:
  match g:
    case 0n:
      cp.none_ne_some(Bk.Term,
        &f:Nat -> &d2:Nat -> &t2:Bk.Term -> {0n == 1n+f : Nat} & {Hp.V.tm(f, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>}, t, e)
    case 1n++f:
      +hb = K.bool.not_t(Hp.Fl(m, u, Mc.F.build()), K.bool.and_l(Bool.not(Hp.Fl(m, u, Mc.F.build())), K.Mem(Hp.Ptrs(m, u), v), hs))
      +hm = K.bool.and_r(Bool.not(Hp.Fl(m, u, Mc.F.build())), K.Mem(Hp.Ptrs(m, u), v), hs)
      +emk = cp.vmask_not_build(m, u, hb)
      +mk = Hp.V.mask(m, u)
      cp.or_case(
        {U32.is_zero(U32.and(mk, 1)) == False{} : Bool} & {Hp.Fd(2n, m, u) == v : U32},
        {K.Mem(Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, u), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, u), [])), v) == True{} : Bool},
        &f2:Nat -> &d2:Nat -> &t2:Bk.Term -> {1n+f == 1n+f2 : Nat} & {Hp.V.tm(f2, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>},
        cp.vopt_mem(U32.and(mk, 1), Hp.Fd(2n, m, u),
          Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, u), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, u), [])), v, hm),
        p2 => cp.pair_case({U32.is_zero(U32.and(mk, 1)) == False{} : Bool}, {Hp.Fd(2n, m, u) == v : U32},
          &f2:Nat -> &d2:Nat -> &t2:Bk.Term -> {1n+f == 1n+f2 : Nat} & {Hp.V.tm(f2, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>}, p2,
          hz => ev => (
            +hk = {(%emk : {U32.is_zero(U32.and(_, 1)) == False{} : Bool}; hz) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, u)), 1)) == False{} : Bool}}
            cp.kid_tm(f, x, m, u, d, 2n, t,
              &f2:Nat -> &d2:Nat -> &t2:Bk.Term -> {1n+f == 1n+f2 : Nat} & {Hp.V.tm(f2, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>}, e, hk,
              t2 => et2 => (f, (Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, u), 2n)), (t2, ({==},
                (%ev : {Hp.V.tm(f, x, m, _, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, u), 2n))) == Some{t2} : Maybe<&2, Bk.Term>}; et2)))))))),
        hr2 => cp.or_case(
          {U32.is_zero(U32.and(mk, 2)) == False{} : Bool} & {Hp.Fd(3n, m, u) == v : U32},
          {K.Mem(Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, u), []), v) == True{} : Bool},
          &f2:Nat -> &d2:Nat -> &t2:Bk.Term -> {1n+f == 1n+f2 : Nat} & {Hp.V.tm(f2, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>},
          cp.vopt_mem(U32.and(mk, 2), Hp.Fd(3n, m, u), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, u), []), v, hr2),
          p3 => cp.pair_case({U32.is_zero(U32.and(mk, 2)) == False{} : Bool}, {Hp.Fd(3n, m, u) == v : U32},
            &f2:Nat -> &d2:Nat -> &t2:Bk.Term -> {1n+f == 1n+f2 : Nat} & {Hp.V.tm(f2, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>}, p3,
            hz => ev => (
              +hk = {(%emk : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; hz) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, u)), 2)) == False{} : Bool}}
              cp.kid_tm(f, x, m, u, d, 3n, t,
                &f2:Nat -> &d2:Nat -> &t2:Bk.Term -> {1n+f == 1n+f2 : Nat} & {Hp.V.tm(f2, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>}, e, hk,
                t2 => et2 => (f, (Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, u), 3n)), (t2, ({==},
                  (%ev : {Hp.V.tm(f, x, m, _, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, u), 3n))) == Some{t2} : Maybe<&2, Bk.Term>}; et2)))))))),
          hr3 => cp.or_case(
            {U32.is_zero(U32.and(mk, 4)) == False{} : Bool} & {Hp.Fd(4n, m, u) == v : U32},
            {K.Mem([], v) == True{} : Bool},
            &f2:Nat -> &d2:Nat -> &t2:Bk.Term -> {1n+f == 1n+f2 : Nat} & {Hp.V.tm(f2, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>},
            cp.vopt_mem(U32.and(mk, 4), Hp.Fd(4n, m, u), [], v, hr3),
            p4 => cp.pair_case({U32.is_zero(U32.and(mk, 4)) == False{} : Bool}, {Hp.Fd(4n, m, u) == v : U32},
              &f2:Nat -> &d2:Nat -> &t2:Bk.Term -> {1n+f == 1n+f2 : Nat} & {Hp.V.tm(f2, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>}, p4,
              hz => ev => (
                +hk = {(%emk : {U32.is_zero(U32.and(_, 4)) == False{} : Bool}; hz) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, u)), 4)) == False{} : Bool}}
                cp.kid_tm(f, x, m, u, d, 4n, t,
                  &f2:Nat -> &d2:Nat -> &t2:Bk.Term -> {1n+f == 1n+f2 : Nat} & {Hp.V.tm(f2, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>}, e, hk,
                  t2 => et2 => (f, (Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, u), 4n)), (t2, ({==},
                    (%ev : {Hp.V.tm(f, x, m, _, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, u), 4n))) == Some{t2} : Maybe<&2, Bk.Term>}; et2)))))))),
            hr4 => K.bool.ff(
              &f2:Nat -> &d2:Nat -> &t2:Bk.Term -> {1n+f == 1n+f2 : Nat} & {Hp.V.tm(f2, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>}, hr4))))

def cp.path_drops_tm(+m: Cr.Cir.Cells, ps: List<&2, U32>, +x: Hp.Cx, +g: Nat, +u: U32, +v: U32, +d: Nat, +t: Bk.Term,
  +e: {Hp.V.tm(g, x, m, u, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hp: {cp.path(m, ps, u, v) == True{} : Bool}) ->
  &g2:Nat -> &d2:Nat -> &t2:Bk.Term -> {Nat.is_lt(g2, g) == True{} : Bool} & {Hp.V.tm(g2, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>}:
  match ps:
    case Nil{}:
      cp.sig_case(Nat, f => &d2:Nat -> &t2:Bk.Term -> {g == 1n+f : Nat} & {Hp.V.tm(f, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>},
        &g2:Nat -> &d2:Nat -> &t2:Bk.Term -> {Nat.is_lt(g2, g) == True{} : Bool} & {Hp.V.tm(g2, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>},
        cp.step_drops_tm(g, x, m, u, v, d, t, e, hp),
        f => s1 => cp.sig_case(Nat, d2 => &t2:Bk.Term -> {g == 1n+f : Nat} & {Hp.V.tm(f, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>},
          &g2:Nat -> &d2:Nat -> &t2:Bk.Term -> {Nat.is_lt(g2, g) == True{} : Bool} & {Hp.V.tm(g2, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>}, s1,
          d2 => s2 => cp.sig_case(Bk.Term, t2 => {g == 1n+f : Nat} & {Hp.V.tm(f, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>},
            &g2:Nat -> &d2:Nat -> &t2:Bk.Term -> {Nat.is_lt(g2, g) == True{} : Bool} & {Hp.V.tm(g2, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>}, s2,
            t2 => p => cp.pair_case({g == 1n+f : Nat}, {Hp.V.tm(f, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>},
              &g2:Nat -> &d2:Nat -> &t2:Bk.Term -> {Nat.is_lt(g2, g) == True{} : Bool} & {Hp.V.tm(g2, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>}, p,
              eg => et => (f, (d2, (t2, ((%Equal.sym(Nat, g, 1n+f, eg) : {Nat.is_lt(f, _) == True{} : Bool};
                cp.nat_lt_of_le_succ(f, 1n+f, N.le_refl(1n+f))), et))))))))
    case Con{+w, +rest}:
      +hs = K.bool.and_l(cp.step(m, u, w), cp.path(m, rest, w, v), hp)
      +hpr = K.bool.and_r(cp.step(m, u, w), cp.path(m, rest, w, v), hp)
      cp.sig_case(Nat, f => &dw:Nat -> &tw:Bk.Term -> {g == 1n+f : Nat} & {Hp.V.tm(f, x, m, w, dw) == Some{tw} : Maybe<&2, Bk.Term>},
        &g2:Nat -> &d2:Nat -> &t2:Bk.Term -> {Nat.is_lt(g2, g) == True{} : Bool} & {Hp.V.tm(g2, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>},
        cp.step_drops_tm(g, x, m, u, w, d, t, e, hs),
        f => s1 => cp.sig_case(Nat, dw => &tw:Bk.Term -> {g == 1n+f : Nat} & {Hp.V.tm(f, x, m, w, dw) == Some{tw} : Maybe<&2, Bk.Term>},
          &g2:Nat -> &d2:Nat -> &t2:Bk.Term -> {Nat.is_lt(g2, g) == True{} : Bool} & {Hp.V.tm(g2, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>}, s1,
          dw => s2 => cp.sig_case(Bk.Term, tw => {g == 1n+f : Nat} & {Hp.V.tm(f, x, m, w, dw) == Some{tw} : Maybe<&2, Bk.Term>},
            &g2:Nat -> &d2:Nat -> &t2:Bk.Term -> {Nat.is_lt(g2, g) == True{} : Bool} & {Hp.V.tm(g2, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>}, s2,
            tw => p => cp.pair_case({g == 1n+f : Nat}, {Hp.V.tm(f, x, m, w, dw) == Some{tw} : Maybe<&2, Bk.Term>},
              &g2:Nat -> &d2:Nat -> &t2:Bk.Term -> {Nat.is_lt(g2, g) == True{} : Bool} & {Hp.V.tm(g2, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>}, p,
              eg => ew => cp.sig_case(Nat, g2 => &d2:Nat -> &t2:Bk.Term -> {Nat.is_lt(g2, f) == True{} : Bool} & {Hp.V.tm(g2, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>},
                &g2:Nat -> &d2:Nat -> &t2:Bk.Term -> {Nat.is_lt(g2, g) == True{} : Bool} & {Hp.V.tm(g2, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>},
                cp.path_drops_tm(m, rest, x, f, w, v, dw, tw, ew, hpr),
                g2 => r1 => cp.sig_case(Nat, d2 => &t2:Bk.Term -> {Nat.is_lt(g2, f) == True{} : Bool} & {Hp.V.tm(g2, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>},
                  &g2:Nat -> &d2:Nat -> &t2:Bk.Term -> {Nat.is_lt(g2, g) == True{} : Bool} & {Hp.V.tm(g2, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>}, r1,
                  d2 => r2 => cp.sig_case(Bk.Term, t2 => {Nat.is_lt(g2, f) == True{} : Bool} & {Hp.V.tm(g2, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>},
                    &g2:Nat -> &d2:Nat -> &t2:Bk.Term -> {Nat.is_lt(g2, g) == True{} : Bool} & {Hp.V.tm(g2, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>}, r2,
                    t2 => q => cp.pair_case({Nat.is_lt(g2, f) == True{} : Bool}, {Hp.V.tm(g2, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>},
                      &g2:Nat -> &d2:Nat -> &t2:Bk.Term -> {Nat.is_lt(g2, g) == True{} : Bool} & {Hp.V.tm(g2, x, m, v, d2) == Some{t2} : Maybe<&2, Bk.Term>}, q,
                      hlt2 => et2 => (
                        +hl = N.le_trans(1n+g2, f, 1n+f, cp.nat_le_succ_of_lt(g2, f, hlt2), N.le_succ(f, f, N.le_refl(f)))
                        +hlt = {(%Equal.sym(Nat, g, 1n+f, eg) : {Nat.is_lt(g2, _) == True{} : Bool}; cp.nat_lt_of_le_succ(g2, 1n+f, hl)) :
                          {Nat.is_lt(g2, g) == True{} : Bool}}
                        (g2, (d2, (t2, (hlt, et2)))))))))))))

def cp.no_cycle_tm(+bound: Nat, +m: Cr.Cir.Cells, +ps: List<&2, U32>, +x: Hp.Cx, +g: Nat, +u: U32, +d: Nat, +t: Bk.Term,
  +hb: {Nat.is_le(g, bound) == True{} : Bool},
  +hp: {cp.path(m, ps, u, u) == True{} : Bool},
  +e: {Hp.V.tm(g, x, m, u, d) == Some{t} : Maybe<&2, Bk.Term>}) -> Empty:
  match bound:
    case 0n:
      +eg0 = cp.nat_le_zero_eq(g, N.toLe(g, 0n, hb))
      cp.none_ne_some(Bk.Term, Empty, t, (%eg0 : {Hp.V.tm(_, x, m, u, d) == Some{t} : Maybe<&2, Bk.Term>}; e))
    case 1n++p:
      cp.sig_case(Nat, g2 => &d2:Nat -> &t2:Bk.Term -> {Nat.is_lt(g2, g) == True{} : Bool} & {Hp.V.tm(g2, x, m, u, d2) == Some{t2} : Maybe<&2, Bk.Term>},
        Empty, cp.path_drops_tm(m, ps, x, g, u, u, d, t, e, hp),
        g2 => r1 => cp.sig_case(Nat, d2 => &t2:Bk.Term -> {Nat.is_lt(g2, g) == True{} : Bool} & {Hp.V.tm(g2, x, m, u, d2) == Some{t2} : Maybe<&2, Bk.Term>},
          Empty, r1,
          d2 => r2 => cp.sig_case(Bk.Term, t2 => {Nat.is_lt(g2, g) == True{} : Bool} & {Hp.V.tm(g2, x, m, u, d2) == Some{t2} : Maybe<&2, Bk.Term>},
            Empty, r2,
            t2 => q => cp.pair_case({Nat.is_lt(g2, g) == True{} : Bool}, {Hp.V.tm(g2, x, m, u, d2) == Some{t2} : Maybe<&2, Bk.Term>}, Empty, q,
              hlt => et2 => (
                +hlep = cp.fromT(Nat.is_le(g2, p), N.le_trans(1n+g2, g, 1n+p, cp.nat_le_succ_of_lt(g2, g, hlt), N.toLe(g, 1n+p, hb)))
                cp.no_cycle_tm(p, m, ps, x, g2, u, d2, t2, hlep, hp, et2))))))

def cp.mem_app_elim(xs: List<&2, U32>, +ys: List<&2, U32>, +v: U32,
  +h: {K.Mem(List.append(&2, U32, xs, ys), v) == True{} : Bool}) ->
  Or({K.Mem(xs, v) == True{} : Bool}, {K.Mem(ys, v) == True{} : Bool}):
  match xs:
    case Nil{}:
      Inr{h}
    case Con{+a, +rest}:
      cp.or_elim(U32.is_eq(a, v), K.Mem(List.append(&2, U32, rest, ys), v),
        Or({U32.is_eq(a, v) || K.Mem(rest, v) == True{} : Bool}, {K.Mem(ys, v) == True{} : Bool}), h,
        ha => Inl{K.bool.or_l(U32.is_eq(a, v), K.Mem(rest, v), ha)},
        hr => cp.or_case({K.Mem(rest, v) == True{} : Bool}, {K.Mem(ys, v) == True{} : Bool},
          Or({U32.is_eq(a, v) || K.Mem(rest, v) == True{} : Bool}, {K.Mem(ys, v) == True{} : Bool}),
          cp.mem_app_elim(rest, ys, v, hr),
          hrx => Inl{K.bool.or_r(U32.is_eq(a, v), K.Mem(rest, v), hrx)},
          hy => Inr{hy}))

def cp.mem_vapp_elim(+b: U32, +xs: List<&2, U32>, +ys: List<&2, U32>, +v: U32,
  +h: {K.Mem(Hp.V.app(b, xs, ys), v) == True{} : Bool}) ->
  Or({U32.is_zero(b) == False{} : Bool} & {K.Mem(xs, v) == True{} : Bool}, {K.Mem(ys, v) == True{} : Bool}):
  K.bool.case(U32.is_zero(b),
    Or({U32.is_zero(b) == False{} : Bool} & {K.Mem(xs, v) == True{} : Bool}, {K.Mem(ys, v) == True{} : Bool}),
    hz => Inr{(%hz : {K.Mem(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), v) == True{} : Bool}; h)},
    hnz => cp.or_case({K.Mem(xs, v) == True{} : Bool}, {K.Mem(ys, v) == True{} : Bool},
      Or({U32.is_zero(b) == False{} : Bool} & {K.Mem(xs, v) == True{} : Bool}, {K.Mem(ys, v) == True{} : Bool}),
      cp.mem_app_elim(xs, ys, v, (%hnz : {K.Mem(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), v) == True{} : Bool}; h)),
      hx => Inl{(hnz, hx)}, hy => Inr{hy}))

def cp.mem_cells_or_path(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +u: U32, +v: U32, +d: Nat, +t: Bk.Term,
  +e: {Hp.V.tm(g, x, m, u, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hm: {K.Mem(Hp.V.cells(g, m, u), v) == True{} : Bool}) ->
  Or({u == v : U32}, &ps:List<&2, U32> -> {cp.path(m, ps, u, v) == True{} : Bool}):
  match g:
    case 0n:
      K.bool.ff(Or({u == v : U32}, &ps:List<&2, U32> -> {cp.path(m, ps, u, v) == True{} : Bool}), hm)
    case 1n++f:
      +hb = cp.chk_not_build(x, m, u, d, t, Hp.view.chk(1n+f, x, m, u, d, t, e))
      +emk = cp.vmask_not_build(m, u, hb)
      +mk = Hp.V.mask(m, u)
      +s4 = Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, u)), [])
      +s3 = Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, u)), s4)
      +s2 = Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, u)), s3)
      cp.or_elim(U32.is_eq(u, v), K.Mem(s2, v),
        Or({u == v : U32}, &ps:List<&2, U32> -> {cp.path(m, ps, u, v) == True{} : Bool}), hm,
        he => Inl{cp.u32_is_eq_ok(u, v, he)},
        hr2 => cp.or_case(
          {U32.is_zero(U32.and(mk, 1)) == False{} : Bool} & {K.Mem(Hp.V.cells(f, m, Hp.Fd(2n, m, u)), v) == True{} : Bool},
          {K.Mem(s3, v) == True{} : Bool},
          Or({u == v : U32}, &ps:List<&2, U32> -> {cp.path(m, ps, u, v) == True{} : Bool}),
          cp.mem_vapp_elim(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, u)), s3, v, hr2),
          p2 => cp.pair_case({U32.is_zero(U32.and(mk, 1)) == False{} : Bool}, {K.Mem(Hp.V.cells(f, m, Hp.Fd(2n, m, u)), v) == True{} : Bool},
            Or({u == v : U32}, &ps:List<&2, U32> -> {cp.path(m, ps, u, v) == True{} : Bool}), p2,
            hz => hm2 => (
              +hk = {(%emk : {U32.is_zero(U32.and(_, 1)) == False{} : Bool}; hz) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, u)), 1)) == False{} : Bool}}
              +hst = K.bool.and_i(Bool.not(Hp.Fl(m, u, Mc.F.build())), K.Mem(Hp.Ptrs(m, u), Hp.Fd(2n, m, u)),
                K.bool.not_f(Hp.Fl(m, u, Mc.F.build()), hb),
                cp.vopt_mem_hd(U32.and(mk, 1), Hp.Fd(2n, m, u),
                  Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, u), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, u), [])), hz))
              cp.kid_tm(f, x, m, u, d, 2n, t, Or({u == v : U32}, &ps:List<&2, U32> -> {cp.path(m, ps, u, v) == True{} : Bool}), e, hk,
                u2 => eu2 => cp.or_case({Hp.Fd(2n, m, u) == v : U32}, &ps:List<&2, U32> -> {cp.path(m, ps, Hp.Fd(2n, m, u), v) == True{} : Bool},
                  Or({u == v : U32}, &ps:List<&2, U32> -> {cp.path(m, ps, u, v) == True{} : Bool}),
                  cp.mem_cells_or_path(f, x, m, Hp.Fd(2n, m, u), v, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, u), 2n)), u2, eu2, hm2),
                  ev => Inr{([], (%ev : {cp.step(m, u, _) == True{} : Bool}; hst))},
                  sp => cp.sig_case(List<&2, U32>, ps => {cp.path(m, ps, Hp.Fd(2n, m, u), v) == True{} : Bool},
                    Or({u == v : U32}, &ps:List<&2, U32> -> {cp.path(m, ps, u, v) == True{} : Bool}), sp,
                    ps => hp => Inr{(Con{Hp.Fd(2n, m, u), ps}, K.bool.and_i(cp.step(m, u, Hp.Fd(2n, m, u)), cp.path(m, ps, Hp.Fd(2n, m, u), v), hst, hp))}))))),
          hr3 => cp.or_case(
            {U32.is_zero(U32.and(mk, 2)) == False{} : Bool} & {K.Mem(Hp.V.cells(f, m, Hp.Fd(3n, m, u)), v) == True{} : Bool},
            {K.Mem(s4, v) == True{} : Bool},
            Or({u == v : U32}, &ps:List<&2, U32> -> {cp.path(m, ps, u, v) == True{} : Bool}),
            cp.mem_vapp_elim(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, u)), s4, v, hr3),
            p3 => cp.pair_case({U32.is_zero(U32.and(mk, 2)) == False{} : Bool}, {K.Mem(Hp.V.cells(f, m, Hp.Fd(3n, m, u)), v) == True{} : Bool},
              Or({u == v : U32}, &ps:List<&2, U32> -> {cp.path(m, ps, u, v) == True{} : Bool}), p3,
              hz => hm3 => (
                +hk = {(%emk : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; hz) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, u)), 2)) == False{} : Bool}}
                +hst = K.bool.and_i(Bool.not(Hp.Fl(m, u, Mc.F.build())), K.Mem(Hp.Ptrs(m, u), Hp.Fd(3n, m, u)),
                  K.bool.not_f(Hp.Fl(m, u, Mc.F.build()), hb),
                  cp.vopt_mem_tl(U32.and(mk, 1), Hp.Fd(2n, m, u),
                    Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, u), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, u), [])), Hp.Fd(3n, m, u),
                    cp.vopt_mem_hd(U32.and(mk, 2), Hp.Fd(3n, m, u), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, u), []), hz)))
                cp.kid_tm(f, x, m, u, d, 3n, t, Or({u == v : U32}, &ps:List<&2, U32> -> {cp.path(m, ps, u, v) == True{} : Bool}), e, hk,
                  u3 => eu3 => cp.or_case({Hp.Fd(3n, m, u) == v : U32}, &ps:List<&2, U32> -> {cp.path(m, ps, Hp.Fd(3n, m, u), v) == True{} : Bool},
                    Or({u == v : U32}, &ps:List<&2, U32> -> {cp.path(m, ps, u, v) == True{} : Bool}),
                    cp.mem_cells_or_path(f, x, m, Hp.Fd(3n, m, u), v, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, u), 3n)), u3, eu3, hm3),
                    ev => Inr{([], (%ev : {cp.step(m, u, _) == True{} : Bool}; hst))},
                    sp => cp.sig_case(List<&2, U32>, ps => {cp.path(m, ps, Hp.Fd(3n, m, u), v) == True{} : Bool},
                      Or({u == v : U32}, &ps:List<&2, U32> -> {cp.path(m, ps, u, v) == True{} : Bool}), sp,
                      ps => hp => Inr{(Con{Hp.Fd(3n, m, u), ps}, K.bool.and_i(cp.step(m, u, Hp.Fd(3n, m, u)), cp.path(m, ps, Hp.Fd(3n, m, u), v), hst, hp))}))))),
            hr4 => cp.or_case(
              {U32.is_zero(U32.and(mk, 4)) == False{} : Bool} & {K.Mem(Hp.V.cells(f, m, Hp.Fd(4n, m, u)), v) == True{} : Bool},
              {K.Mem([], v) == True{} : Bool},
              Or({u == v : U32}, &ps:List<&2, U32> -> {cp.path(m, ps, u, v) == True{} : Bool}),
              cp.mem_vapp_elim(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, u)), [], v, hr4),
              p4 => cp.pair_case({U32.is_zero(U32.and(mk, 4)) == False{} : Bool}, {K.Mem(Hp.V.cells(f, m, Hp.Fd(4n, m, u)), v) == True{} : Bool},
                Or({u == v : U32}, &ps:List<&2, U32> -> {cp.path(m, ps, u, v) == True{} : Bool}), p4,
                hz => hm4 => (
                  +hk = {(%emk : {U32.is_zero(U32.and(_, 4)) == False{} : Bool}; hz) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, u)), 4)) == False{} : Bool}}
                  +hst = K.bool.and_i(Bool.not(Hp.Fl(m, u, Mc.F.build())), K.Mem(Hp.Ptrs(m, u), Hp.Fd(4n, m, u)),
                    K.bool.not_f(Hp.Fl(m, u, Mc.F.build()), hb),
                    cp.vopt_mem_tl(U32.and(mk, 1), Hp.Fd(2n, m, u),
                      Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, u), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, u), [])), Hp.Fd(4n, m, u),
                      cp.vopt_mem_tl(U32.and(mk, 2), Hp.Fd(3n, m, u), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, u), []), Hp.Fd(4n, m, u),
                        cp.vopt_mem_hd(U32.and(mk, 4), Hp.Fd(4n, m, u), [], hz))))
                  cp.kid_tm(f, x, m, u, d, 4n, t, Or({u == v : U32}, &ps:List<&2, U32> -> {cp.path(m, ps, u, v) == True{} : Bool}), e, hk,
                    u4 => eu4 => cp.or_case({Hp.Fd(4n, m, u) == v : U32}, &ps:List<&2, U32> -> {cp.path(m, ps, Hp.Fd(4n, m, u), v) == True{} : Bool},
                      Or({u == v : U32}, &ps:List<&2, U32> -> {cp.path(m, ps, u, v) == True{} : Bool}),
                      cp.mem_cells_or_path(f, x, m, Hp.Fd(4n, m, u), v, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, u), 4n)), u4, eu4, hm4),
                      ev => Inr{([], (%ev : {cp.step(m, u, _) == True{} : Bool}; hst))},
                      sp => cp.sig_case(List<&2, U32>, ps => {cp.path(m, ps, Hp.Fd(4n, m, u), v) == True{} : Bool},
                        Or({u == v : U32}, &ps:List<&2, U32> -> {cp.path(m, ps, u, v) == True{} : Bool}), sp,
                        ps => hp => Inr{(Con{Hp.Fd(4n, m, u), ps}, K.bool.and_i(cp.step(m, u, Hp.Fd(4n, m, u)), cp.path(m, ps, Hp.Fd(4n, m, u), v), hst, hp))}))))),
              hr5 => K.bool.ff(Or({u == v : U32}, &ps:List<&2, U32> -> {cp.path(m, ps, u, v) == True{} : Bool}), hr5)))))

# List removal for pigeonhole fuel shrinking
def cp.rem(cs: List<&2, U32>, +c: U32) -> List<&2, U32>:
  match cs:
    case Nil{}:
      []
    case Con{+a, +rest}:
      Bool.pick(List<&2, U32>, U32.is_eq(a, c), rest, Con{a, cp.rem(rest, c)})

def cp.rem_mem_other(cs: List<&2, U32>, +c: U32, +v: U32, +hm: {K.Mem(cs, v) == True{} : Bool},
  +hne: {U32.is_eq(v, c) == False{} : Bool}) -> {K.Mem(cp.rem(cs, c), v) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({K.Mem([], v) == True{} : Bool}, hm)
    case Con{+a, +rest}:
      K.bool.case(U32.is_eq(a, c), {K.Mem(Bool.pick(List<&2, U32>, U32.is_eq(a, c), rest, Con{a, cp.rem(rest, c)}), v) == True{} : Bool},
        hac => (
          %Equal.sym(Bool, U32.is_eq(a, c), True{}, hac) : {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{a, cp.rem(rest, c)}), v) == True{} : Bool}
          +ea = cp.u32_is_eq_ok(a, c, hac)
          cp.or_elim(U32.is_eq(a, v), K.Mem(rest, v), {K.Mem(rest, v) == True{} : Bool}, hm,
            hav => (
              +ev = Equal.trans(U32, v, a, c, Equal.sym(U32, a, v, cp.u32_is_eq_ok(a, v, hav)), ea)
              K.bool.tf2({K.Mem(rest, v) == True{} : Bool}, U32.is_eq(v, c),
                (%Equal.sym(U32, v, c, ev) : {U32.is_eq(_, c) == True{} : Bool}; cp.u32_eq_refl(c)), hne)),
            hr => hr)),
        hnac => (
          %Equal.sym(Bool, U32.is_eq(a, c), False{}, hnac) : {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{a, cp.rem(rest, c)}), v) == True{} : Bool}
          cp.or_elim(U32.is_eq(a, v), K.Mem(rest, v), {U32.is_eq(a, v) || K.Mem(cp.rem(rest, c), v) == True{} : Bool}, hm,
            hav => K.bool.or_l(U32.is_eq(a, v), K.Mem(cp.rem(rest, c), v), hav),
            hr => K.bool.or_r(U32.is_eq(a, v), K.Mem(cp.rem(rest, c), v), cp.rem_mem_other(rest, c, v, hr, hne)))))

def cp.rem_mem_sub(cs: List<&2, U32>, +c: U32, +v: U32, +hm: {K.Mem(cp.rem(cs, c), v) == True{} : Bool}) ->
  {K.Mem(cs, v) == True{} : Bool}:
  match cs:
    case Nil{}:
      hm
    case Con{+a, +rest}:
      K.bool.case(U32.is_eq(a, c), {U32.is_eq(a, v) || K.Mem(rest, v) == True{} : Bool},
        hac => K.bool.or_r(U32.is_eq(a, v), K.Mem(rest, v),
          (%hac : {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{a, cp.rem(rest, c)}), v) == True{} : Bool}; hm)),
        hnac => (
          +h2 = {(%hnac : {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{a, cp.rem(rest, c)}), v) == True{} : Bool}; hm) :
            {U32.is_eq(a, v) || K.Mem(cp.rem(rest, c), v) == True{} : Bool}}
          cp.or_elim(U32.is_eq(a, v), K.Mem(cp.rem(rest, c), v), {U32.is_eq(a, v) || K.Mem(rest, v) == True{} : Bool}, h2,
            hav => K.bool.or_l(U32.is_eq(a, v), K.Mem(rest, v), hav),
            hr => K.bool.or_r(U32.is_eq(a, v), K.Mem(rest, v), cp.rem_mem_sub(rest, c, v, hr)))))

def cp.rem_nodup(cs: List<&2, U32>, +c: U32, +hd: {Hp.V.nodup(cs) == True{} : Bool}) -> {Hp.V.nodup(cp.rem(cs, c)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +hnm = K.bool.not_t(K.Mem(rest, a), K.bool.and_l(Bool.not(K.Mem(rest, a)), Hp.V.nodup(rest), hd))
      +hdr = K.bool.and_r(Bool.not(K.Mem(rest, a)), Hp.V.nodup(rest), hd)
      K.bool.case(U32.is_eq(a, c), {Hp.V.nodup(Bool.pick(List<&2, U32>, U32.is_eq(a, c), rest, Con{a, cp.rem(rest, c)})) == True{} : Bool},
        hac => (%Equal.sym(Bool, U32.is_eq(a, c), True{}, hac) : {Hp.V.nodup(Bool.pick(List<&2, U32>, _, rest, Con{a, cp.rem(rest, c)})) == True{} : Bool}; hdr),
        hnac => (
          %Equal.sym(Bool, U32.is_eq(a, c), False{}, hnac) : {Hp.V.nodup(Bool.pick(List<&2, U32>, _, rest, Con{a, cp.rem(rest, c)})) == True{} : Bool}
          +hna = K.bool.case(K.Mem(cp.rem(rest, c), a), {Bool.not(K.Mem(cp.rem(rest, c), a)) == True{} : Bool},
            ht => K.bool.tf2({Bool.not(K.Mem(cp.rem(rest, c), a)) == True{} : Bool}, K.Mem(rest, a), cp.rem_mem_sub(rest, c, a, ht), hnm),
            hf => K.bool.not_f(K.Mem(cp.rem(rest, c), a), hf))
          K.bool.and_i(Bool.not(K.Mem(cp.rem(rest, c), a)), Hp.V.nodup(cp.rem(rest, c)), hna, cp.rem_nodup(rest, c, hdr))))

def cp.rem_len(cs: List<&2, U32>, +c: U32, +hm: {K.Mem(cs, c) == True{} : Bool}) ->
  {1n+List.length(&2, U32, cp.rem(cs, c)) == List.length(&2, U32, cs) : Nat}:
  match cs:
    case Nil{}:
      K.bool.ff({1n == 0n : Nat}, hm)
    case Con{+a, +rest}:
      K.bool.case(U32.is_eq(a, c),
        {1n+List.length(&2, U32, Bool.pick(List<&2, U32>, U32.is_eq(a, c), rest, Con{a, cp.rem(rest, c)})) == 1n+List.length(&2, U32, rest) : Nat},
        hac => (%Equal.sym(Bool, U32.is_eq(a, c), True{}, hac) :
          {1n+List.length(&2, U32, Bool.pick(List<&2, U32>, _, rest, Con{a, cp.rem(rest, c)})) == 1n+List.length(&2, U32, rest) : Nat}; {==}),
        hnac => (
          %Equal.sym(Bool, U32.is_eq(a, c), False{}, hnac) :
            {1n+List.length(&2, U32, Bool.pick(List<&2, U32>, _, rest, Con{a, cp.rem(rest, c)})) == 1n+List.length(&2, U32, rest) : Nat}
          +hmr = {(%hnac : {Bool.or(_, K.Mem(rest, c)) == True{} : Bool}; hm) : {K.Mem(rest, c) == True{} : Bool}}
          Equal.cong(Nat, Nat, z => 1n+z, 1n+List.length(&2, U32, cp.rem(rest, c)), List.length(&2, U32, rest), cp.rem_len(rest, c, hmr))))

def cp.sub_mem(xs: List<&2, U32>, +ys: List<&2, U32>, +v: U32, +hs: {R.Live.sub(xs, ys) == True{} : Bool},
  +hm: {K.Mem(xs, v) == True{} : Bool}) -> {K.Mem(ys, v) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({K.Mem(ys, v) == True{} : Bool}, hm)
    case Con{+a, +rest}:
      +ha = K.bool.and_l(K.Mem(ys, a), R.Live.sub(rest, ys), hs)
      +hr = K.bool.and_r(K.Mem(ys, a), R.Live.sub(rest, ys), hs)
      cp.or_elim(U32.is_eq(a, v), K.Mem(rest, v), {K.Mem(ys, v) == True{} : Bool}, hm,
        hev => (%cp.u32_is_eq_ok(a, v, hev) : {K.Mem(ys, _) == True{} : Bool}; ha),
        hmr => cp.sub_mem(rest, ys, v, hr, hmr))

def cp.sub_app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>,
  +h: {R.Live.sub(List.append(&2, U32, xs, ys), zs) == True{} : Bool}) -> {R.Live.sub(xs, zs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      K.bool.and_i(K.Mem(zs, a), R.Live.sub(rest, zs),
        K.bool.and_l(K.Mem(zs, a), R.Live.sub(List.append(&2, U32, rest, ys), zs), h),
        cp.sub_app_l(rest, ys, zs, K.bool.and_r(K.Mem(zs, a), R.Live.sub(List.append(&2, U32, rest, ys), zs), h)))

def cp.sub_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>,
  +h: {R.Live.sub(List.append(&2, U32, xs, ys), zs) == True{} : Bool}) -> {R.Live.sub(ys, zs) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+a, +rest}:
      cp.sub_app_r(rest, ys, zs, K.bool.and_r(K.Mem(zs, a), R.Live.sub(List.append(&2, U32, rest, ys), zs), h))

def cp.sub_vapp_l(+b: U32, +xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>,
  +hb: {U32.is_zero(b) == False{} : Bool}, +h: {R.Live.sub(Hp.V.app(b, xs, ys), zs) == True{} : Bool}) ->
  {R.Live.sub(xs, zs) == True{} : Bool}:
  cp.sub_app_l(xs, ys, zs, (%hb : {R.Live.sub(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), zs) == True{} : Bool}; h))

def cp.sub_vapp_r(+b: U32, +xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>,
  +h: {R.Live.sub(Hp.V.app(b, xs, ys), zs) == True{} : Bool}) -> {R.Live.sub(ys, zs) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {R.Live.sub(ys, zs) == True{} : Bool},
    ht => (%ht : {R.Live.sub(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), zs) == True{} : Bool}; h),
    hf => cp.sub_app_r(xs, ys, zs, (%hf : {R.Live.sub(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), zs) == True{} : Bool}; h)))

def cp.sub_rem(xs: List<&2, U32>, +S: List<&2, U32>, +c: U32,
  +hs: {R.Live.sub(xs, S) == True{} : Bool},
  +hn: {K.Mem(xs, c) == False{} : Bool}) -> {R.Live.sub(xs, cp.rem(S, c)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +ha = K.bool.and_l(K.Mem(S, a), R.Live.sub(rest, S), hs)
      +hr = K.bool.and_r(K.Mem(S, a), R.Live.sub(rest, S), hs)
      +hne = cp.or_fl(U32.is_eq(a, c), K.Mem(rest, c), hn)
      +hnr = cp.or_fr(U32.is_eq(a, c), K.Mem(rest, c), hn)
      K.bool.and_i(K.Mem(cp.rem(S, c), a), R.Live.sub(rest, cp.rem(S, c)),
        cp.rem_mem_other(S, c, a, ha, hne), cp.sub_rem(rest, S, c, hr, hnr))

def cp.kid_no_parent(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +k: Nat, +t: Bk.Term,
  +e: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), Hp.V.bit(k))) == False{} : Bool},
  +hst: {cp.step(m, c, Hp.Fd(k, m, c)) == True{} : Bool}) ->
  {K.Mem(Hp.V.cells(f, m, Hp.Fd(k, m, c)), c) == False{} : Bool}:
  K.bool.case(K.Mem(Hp.V.cells(f, m, Hp.Fd(k, m, c)), c),
    {K.Mem(Hp.V.cells(f, m, Hp.Fd(k, m, c)), c) == False{} : Bool},
    ht => cp.kid_tm(f, x, m, c, d, k, t, {K.Mem(Hp.V.cells(f, m, Hp.Fd(k, m, c)), c) == False{} : Bool}, e, hk,
      uk => euk => cp.or_case({Hp.Fd(k, m, c) == c : U32}, &ps:List<&2, U32> -> {cp.path(m, ps, Hp.Fd(k, m, c), c) == True{} : Bool},
        {K.Mem(Hp.V.cells(f, m, Hp.Fd(k, m, c)), c) == False{} : Bool},
        cp.mem_cells_or_path(f, x, m, Hp.Fd(k, m, c), c, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k)), uk, euk, ht),
        eqc => Empty.absurd({K.Mem(Hp.V.cells(f, m, Hp.Fd(k, m, c)), c) == False{} : Bool},
          cp.no_cycle_tm(1n+f, m, [], x, 1n+f, c, d, t, cp.nat_le_refl(1n+f), (%eqc : {cp.step(m, c, _) == True{} : Bool}; hst), e)),
        sp => cp.sig_case(List<&2, U32>, ps => {cp.path(m, ps, Hp.Fd(k, m, c), c) == True{} : Bool},
          {K.Mem(Hp.V.cells(f, m, Hp.Fd(k, m, c)), c) == False{} : Bool}, sp,
          ps => hp => Empty.absurd({K.Mem(Hp.V.cells(f, m, Hp.Fd(k, m, c)), c) == False{} : Bool},
            cp.no_cycle_tm(1n+f, m, Con{Hp.Fd(k, m, c), ps}, x, 1n+f, c, d, t, cp.nat_le_refl(1n+f),
              K.bool.and_i(cp.step(m, c, Hp.Fd(k, m, c)), cp.path(m, ps, Hp.Fd(k, m, c), c), hst, hp), e))))),
    hf => hf)

def cp.vbuild_same_kids(tag: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, q: Bk.Quan, +f1: Nat, +f2: Nat, +t: Bk.Term,
  +et: {U32.to_nat(Hp.Tg(m, c)) == tag : Nat},
  h2: @+hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool} ->
    {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) ==
     Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Maybe<&2, Bk.Term>},
  h3: @+hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == False{} : Bool} ->
    {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) ==
     Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>},
  h4: @+hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4)) == False{} : Bool} ->
    {Hp.V.tm(f2, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))) ==
     Hp.V.tm(f1, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))) : Maybe<&2, Bk.Term>}) ->
  {Hp.V.build(tag, x, m, c, d, q, e => Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(f2, x, m, Hp.Fd(4n, m, c), e)) ==
   Hp.V.build(tag, x, m, c, d, q, e => Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(f1, x, m, Hp.Fd(4n, m, c), e)) : Maybe<&2, Bk.Term>}:
  match tag:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      +eg = cp.u32_to_nat_inj(Hp.Tg(m, c), 2, et)
      +e2 = {(%N.add_zero(d) : {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), _) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), _) : Maybe<&2, Bk.Term>};
        (%eg : {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) : Maybe<&2, Bk.Term>};
          h2((%Equal.sym(U32, Hp.Tg(m, c), 2, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==})))) :
        {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), d) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d) : Maybe<&2, Bk.Term>}}
      +e3 = {(%N.add_zero(d) : {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), _) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), _) : Maybe<&2, Bk.Term>};
        (%eg : {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) : Maybe<&2, Bk.Term>};
          h3((%Equal.sym(U32, Hp.Tg(m, c), 2, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==})))) :
        {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), d) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), d) : Maybe<&2, Bk.Term>}}
      %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), e2) :
        {Hp.V.mk2(a => b => Bk.Term.Ann{a, b}, _, Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), d)) == Hp.V.mk2(a => b => Bk.Term.Ann{a, b}, Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), d)) : Maybe<&2, Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(a => b => Bk.Term.Ann{a, b}, Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), z),
        Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), d), e3)
    case 3n:
      +eg = cp.u32_to_nat_inj(Hp.Tg(m, c), 3, et)
      +e2 = {(%N.add_zero(d) : {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), _) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), _) : Maybe<&2, Bk.Term>};
        (%eg : {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) : Maybe<&2, Bk.Term>};
          h2((%Equal.sym(U32, Hp.Tg(m, c), 3, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==})))) :
        {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), d) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d) : Maybe<&2, Bk.Term>}}
      +e3 = {(%cp.nat_add_1(d) : {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), _) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), _) : Maybe<&2, Bk.Term>};
        (%eg : {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) : Maybe<&2, Bk.Term>};
          h3((%Equal.sym(U32, Hp.Tg(m, c), 3, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==})))) :
        {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), 1n+d) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), 1n+d) : Maybe<&2, Bk.Term>}}
      %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), e2) :
        {Hp.V.mk2(a => b => Bk.Term.Let{q, a, b}, _, Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), 1n+d)) == Hp.V.mk2(a => b => Bk.Term.Let{q, a, b}, Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), 1n+d)) : Maybe<&2, Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(a => b => Bk.Term.Let{q, a, b}, Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), z),
        Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), 1n+d), Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), 1n+d), e3)
    case 4n:
      +eg = cp.u32_to_nat_inj(Hp.Tg(m, c), 4, et)
      +e2 = {(%N.add_zero(d) : {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), _) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), _) : Maybe<&2, Bk.Term>};
        (%eg : {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) : Maybe<&2, Bk.Term>};
          h2((%Equal.sym(U32, Hp.Tg(m, c), 4, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==})))) :
        {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), d) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d) : Maybe<&2, Bk.Term>}}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk1(a => Bk.Term.Typ{a}, z),
        Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), e2)
    case 5n:
      +eg = cp.u32_to_nat_inj(Hp.Tg(m, c), 5, et)
      +e2 = {(%N.add_zero(d) : {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), _) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), _) : Maybe<&2, Bk.Term>};
        (%eg : {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) : Maybe<&2, Bk.Term>};
          h2((%Equal.sym(U32, Hp.Tg(m, c), 5, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==})))) :
        {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), d) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d) : Maybe<&2, Bk.Term>}}
      +e3 = {(%N.add_zero(d) : {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), _) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), _) : Maybe<&2, Bk.Term>};
        (%eg : {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) : Maybe<&2, Bk.Term>};
          h3((%Equal.sym(U32, Hp.Tg(m, c), 5, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==})))) :
        {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), d) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), d) : Maybe<&2, Bk.Term>}}
      %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), e2) :
        {Hp.V.mk2(a => b => Bk.Term.Min{a, b}, _, Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), d)) == Hp.V.mk2(a => b => Bk.Term.Min{a, b}, Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), d)) : Maybe<&2, Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(a => b => Bk.Term.Min{a, b}, Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), z),
        Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), d), e3)
    case 6n:
      +eg = cp.u32_to_nat_inj(Hp.Tg(m, c), 6, et)
      +e2 = {(%N.add_zero(d) : {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), _) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), _) : Maybe<&2, Bk.Term>};
        (%eg : {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) : Maybe<&2, Bk.Term>};
          h2((%Equal.sym(U32, Hp.Tg(m, c), 6, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==})))) :
        {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), d) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d) : Maybe<&2, Bk.Term>}}
      +e3 = {(%cp.nat_add_1(d) : {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), _) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), _) : Maybe<&2, Bk.Term>};
        (%eg : {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) : Maybe<&2, Bk.Term>};
          h3((%Equal.sym(U32, Hp.Tg(m, c), 6, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==})))) :
        {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), 1n+d) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), 1n+d) : Maybe<&2, Bk.Term>}}
      %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), e2) :
        {Hp.V.mk2(a => b => Bk.Term.All{q, a, b}, _, Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), 1n+d)) == Hp.V.mk2(a => b => Bk.Term.All{q, a, b}, Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), 1n+d)) : Maybe<&2, Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(a => b => Bk.Term.All{q, a, b}, Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), z),
        Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), 1n+d), Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), 1n+d), e3)
    case 7n:
      +eg = cp.u32_to_nat_inj(Hp.Tg(m, c), 7, et)
      +e2 = {(%cp.nat_add_1(d) : {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), _) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), _) : Maybe<&2, Bk.Term>};
        (%eg : {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) : Maybe<&2, Bk.Term>};
          h2((%Equal.sym(U32, Hp.Tg(m, c), 7, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==})))) :
        {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), 1n+d) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), 1n+d) : Maybe<&2, Bk.Term>}}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk1(a => Bk.Term.Lam{q, a}, z),
        Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), 1n+d), Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), 1n+d), e2)
    case 8n:
      +eg = cp.u32_to_nat_inj(Hp.Tg(m, c), 8, et)
      +e2 = {(%N.add_zero(d) : {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), _) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), _) : Maybe<&2, Bk.Term>};
        (%eg : {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) : Maybe<&2, Bk.Term>};
          h2((%Equal.sym(U32, Hp.Tg(m, c), 8, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==})))) :
        {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), d) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d) : Maybe<&2, Bk.Term>}}
      +e3 = {(%N.add_zero(d) : {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), _) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), _) : Maybe<&2, Bk.Term>};
        (%eg : {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) : Maybe<&2, Bk.Term>};
          h3((%Equal.sym(U32, Hp.Tg(m, c), 8, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==})))) :
        {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), d) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), d) : Maybe<&2, Bk.Term>}}
      %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), e2) :
        {Hp.V.mk2(a => b => Bk.Term.App{q, a, b}, _, Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), d)) == Hp.V.mk2(a => b => Bk.Term.App{q, a, b}, Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), d)) : Maybe<&2, Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(a => b => Bk.Term.App{q, a, b}, Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), z),
        Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), d), e3)
    case 9n:
      +eg = cp.u32_to_nat_inj(Hp.Tg(m, c), 9, et)
      +e2 = {(%N.add_zero(d) : {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), _) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), _) : Maybe<&2, Bk.Term>};
        (%eg : {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) : Maybe<&2, Bk.Term>};
          h2((%Equal.sym(U32, Hp.Tg(m, c), 9, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==})))) :
        {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), d) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d) : Maybe<&2, Bk.Term>}}
      +e3 = {(%cp.nat_add_1(d) : {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), _) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), _) : Maybe<&2, Bk.Term>};
        (%eg : {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) : Maybe<&2, Bk.Term>};
          h3((%Equal.sym(U32, Hp.Tg(m, c), 9, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==})))) :
        {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), 1n+d) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), 1n+d) : Maybe<&2, Bk.Term>}}
      %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), e2) :
        {Hp.V.mk2(a => b => Bk.Term.Sig{q, a, b}, _, Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), 1n+d)) == Hp.V.mk2(a => b => Bk.Term.Sig{q, a, b}, Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), 1n+d)) : Maybe<&2, Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(a => b => Bk.Term.Sig{q, a, b}, Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), z),
        Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), 1n+d), Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), 1n+d), e3)
    case 10n:
      +eg = cp.u32_to_nat_inj(Hp.Tg(m, c), 10, et)
      +e2 = {(%N.add_zero(d) : {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), _) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), _) : Maybe<&2, Bk.Term>};
        (%eg : {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) : Maybe<&2, Bk.Term>};
          h2((%Equal.sym(U32, Hp.Tg(m, c), 10, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==})))) :
        {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), d) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d) : Maybe<&2, Bk.Term>}}
      +e3 = {(%N.add_zero(d) : {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), _) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), _) : Maybe<&2, Bk.Term>};
        (%eg : {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) : Maybe<&2, Bk.Term>};
          h3((%Equal.sym(U32, Hp.Tg(m, c), 10, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==})))) :
        {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), d) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), d) : Maybe<&2, Bk.Term>}}
      %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), e2) :
        {Hp.V.mk2(a => b => Bk.Term.Tup{q, a, b}, _, Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), d)) == Hp.V.mk2(a => b => Bk.Term.Tup{q, a, b}, Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), d)) : Maybe<&2, Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(a => b => Bk.Term.Tup{q, a, b}, Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), z),
        Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), d), e3)
    case 11n:
      +eg = cp.u32_to_nat_inj(Hp.Tg(m, c), 11, et)
      +e2 = {(%N.add_zero(d) : {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), _) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), _) : Maybe<&2, Bk.Term>};
        (%eg : {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) : Maybe<&2, Bk.Term>};
          h2((%Equal.sym(U32, Hp.Tg(m, c), 11, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==})))) :
        {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), d) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d) : Maybe<&2, Bk.Term>}}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk1(a => Bk.Term.Prj{a}, z),
        Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), e2)
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      +eg = cp.u32_to_nat_inj(Hp.Tg(m, c), 14, et)
      +e3 = {(%N.add_zero(d) : {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), _) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), _) : Maybe<&2, Bk.Term>};
        (%eg : {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) : Maybe<&2, Bk.Term>};
          h3((%Equal.sym(U32, Hp.Tg(m, c), 14, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==})))) :
        {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), d) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), d) : Maybe<&2, Bk.Term>}}
      +e4 = {(%N.add_zero(d) : {Hp.V.tm(f2, x, m, Hp.Fd(4n, m, c), _) == Hp.V.tm(f1, x, m, Hp.Fd(4n, m, c), _) : Maybe<&2, Bk.Term>};
        (%eg : {Hp.V.tm(f2, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(_, 4n))) == Hp.V.tm(f1, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(_, 4n))) : Maybe<&2, Bk.Term>};
          h4((%Equal.sym(U32, Hp.Tg(m, c), 14, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)) == False{} : Bool}; {==})))) :
        {Hp.V.tm(f2, x, m, Hp.Fd(4n, m, c), d) == Hp.V.tm(f1, x, m, Hp.Fd(4n, m, c), d) : Maybe<&2, Bk.Term>}}
      %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), d), e3) :
        {Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), _, Hp.V.tm(f2, x, m, Hp.Fd(4n, m, c), d)) == Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(4n, m, c), d)) : Maybe<&2, Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), d), z),
        Hp.V.tm(f2, x, m, Hp.Fd(4n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(4n, m, c), d), e4)
    case 15n:
      {==}
    case 16n:
      +eg = cp.u32_to_nat_inj(Hp.Tg(m, c), 16, et)
      +e2 = {(%N.add_zero(d) : {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), _) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), _) : Maybe<&2, Bk.Term>};
        (%eg : {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) : Maybe<&2, Bk.Term>};
          h2((%Equal.sym(U32, Hp.Tg(m, c), 16, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==})))) :
        {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), d) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d) : Maybe<&2, Bk.Term>}}
      +e3 = {(%N.add_zero(d) : {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), _) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), _) : Maybe<&2, Bk.Term>};
        (%eg : {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) : Maybe<&2, Bk.Term>};
          h3((%Equal.sym(U32, Hp.Tg(m, c), 16, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==})))) :
        {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), d) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), d) : Maybe<&2, Bk.Term>}}
      +e4 = {(%N.add_zero(d) : {Hp.V.tm(f2, x, m, Hp.Fd(4n, m, c), _) == Hp.V.tm(f1, x, m, Hp.Fd(4n, m, c), _) : Maybe<&2, Bk.Term>};
        (%eg : {Hp.V.tm(f2, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(_, 4n))) == Hp.V.tm(f1, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(_, 4n))) : Maybe<&2, Bk.Term>};
          h4((%Equal.sym(U32, Hp.Tg(m, c), 16, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)) == False{} : Bool}; {==})))) :
        {Hp.V.tm(f2, x, m, Hp.Fd(4n, m, c), d) == Hp.V.tm(f1, x, m, Hp.Fd(4n, m, c), d) : Maybe<&2, Bk.Term>}}
      %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), e2) :
        {Hp.V.mk3(a => b => u => Bk.Term.Eql{a, b, u}, _, Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(f2, x, m, Hp.Fd(4n, m, c), d)) ==
         Hp.V.mk3(a => b => u => Bk.Term.Eql{a, b, u}, Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(4n, m, c), d)) : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), d), e3) :
        {Hp.V.mk3(a => b => u => Bk.Term.Eql{a, b, u}, Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), _, Hp.V.tm(f2, x, m, Hp.Fd(4n, m, c), d)) ==
         Hp.V.mk3(a => b => u => Bk.Term.Eql{a, b, u}, Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(4n, m, c), d)) : Maybe<&2, Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk3(a => b => u => Bk.Term.Eql{a, b, u}, Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), d), z),
        Hp.V.tm(f2, x, m, Hp.Fd(4n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(4n, m, c), d), e4)
    case 17n:
      {==}
    case 18n:
      +eg = cp.u32_to_nat_inj(Hp.Tg(m, c), 18, et)
      +e2 = {(%N.add_zero(d) : {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), _) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), _) : Maybe<&2, Bk.Term>};
        (%eg : {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) : Maybe<&2, Bk.Term>};
          h2((%Equal.sym(U32, Hp.Tg(m, c), 18, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==})))) :
        {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), d) == Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d) : Maybe<&2, Bk.Term>}}
      +e3 = {(%cp.nat_add_2(d) : {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), _) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), _) : Maybe<&2, Bk.Term>};
        (%eg : {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) : Maybe<&2, Bk.Term>};
          h3((%Equal.sym(U32, Hp.Tg(m, c), 18, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==})))) :
        {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), 2n+d) == Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), 2n+d) : Maybe<&2, Bk.Term>}}
      +e4 = {(%N.add_zero(d) : {Hp.V.tm(f2, x, m, Hp.Fd(4n, m, c), _) == Hp.V.tm(f1, x, m, Hp.Fd(4n, m, c), _) : Maybe<&2, Bk.Term>};
        (%eg : {Hp.V.tm(f2, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(_, 4n))) == Hp.V.tm(f1, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(_, 4n))) : Maybe<&2, Bk.Term>};
          h4((%Equal.sym(U32, Hp.Tg(m, c), 18, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)) == False{} : Bool}; {==})))) :
        {Hp.V.tm(f2, x, m, Hp.Fd(4n, m, c), d) == Hp.V.tm(f1, x, m, Hp.Fd(4n, m, c), d) : Maybe<&2, Bk.Term>}}
      %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), e2) :
        {Hp.V.mk3(a => b => u => Bk.Term.Rwt{a, b, u}, _, Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), 2n+d), Hp.V.tm(f2, x, m, Hp.Fd(4n, m, c), d)) ==
         Hp.V.mk3(a => b => u => Bk.Term.Rwt{a, b, u}, Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), 2n+d), Hp.V.tm(f1, x, m, Hp.Fd(4n, m, c), d)) : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), 2n+d), Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), 2n+d), e3) :
        {Hp.V.mk3(a => b => u => Bk.Term.Rwt{a, b, u}, Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), _, Hp.V.tm(f2, x, m, Hp.Fd(4n, m, c), d)) ==
         Hp.V.mk3(a => b => u => Bk.Term.Rwt{a, b, u}, Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), 2n+d), Hp.V.tm(f1, x, m, Hp.Fd(4n, m, c), d)) : Maybe<&2, Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk3(a => b => u => Bk.Term.Rwt{a, b, u}, Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), 2n+d), z),
        Hp.V.tm(f2, x, m, Hp.Fd(4n, m, c), d), Hp.V.tm(f1, x, m, Hp.Fd(4n, m, c), d), e4)
    case 19n+_:
      {==}

def cp.nat_pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+q:
      q

def cp.tm_fuel_nodup(+n: Nat, +S: List<&2, U32>, +g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +elen: {List.length(&2, U32, S) == n : Nat},
  +hnd: {Hp.V.nodup(S) == True{} : Bool},
  +hsub: {R.Live.sub(Hp.V.cells(g, m, c), S) == True{} : Bool},
  +etm: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.tm(n, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  match n g:
    case _ 0n:
      cp.none_ne_some(Bk.Term, {Hp.V.tm(n, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}, t, etm)
    case 0n 1n++f:
      +mk = Hp.V.mask(m, c)
      +s4 = Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])
      +s3 = Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), s4)
      +s2 = Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), s3)
      +hcS = K.bool.and_l(K.Mem(S, c), R.Live.sub(s2, S), hsub)
      +Sp = cp.rem(S, c)
      +elS = Equal.trans(Nat, 1n+List.length(&2, U32, Sp), List.length(&2, U32, S), 0n, cp.rem_len(S, c, hcS), elen)
      Empty.absurd({Hp.V.tm(0n, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
        N.false_ne_true(Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+List.length(&2, U32, Sp), 0n, elS)))
    case 1n++np 1n++f:
      +mk = Hp.V.mask(m, c)
      +s4 = Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])
      +s3 = Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), s4)
      +s2 = Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), s3)
      +hcS = K.bool.and_l(K.Mem(S, c), R.Live.sub(s2, S), hsub)
      +hrS = K.bool.and_r(K.Mem(S, c), R.Live.sub(s2, S), hsub)
      +Sp = cp.rem(S, c)
      +elS = Equal.trans(Nat, 1n+List.length(&2, U32, Sp), List.length(&2, U32, S), 1n+np, cp.rem_len(S, c, hcS), elen)
      +elSp = Equal.cong(Nat, Nat, cp.nat_pred, 1n+List.length(&2, U32, Sp), 1n+np, elS)
      +hndp = cp.rem_nodup(S, c, hnd)
      +hb = cp.chk_not_build(x, m, c, d, t, Hp.view.chk(1n+f, x, m, c, d, t, etm))
      +emk = cp.vmask_not_build(m, c, hb)
      +hr3 = cp.sub_vapp_r(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), s3, S, hrS)
      +hr4 = cp.sub_vapp_r(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), s4, S, hr3)
      +eb = cp.vbuild_same_kids(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), f, np, t, {==},
        hk => (
          +hz = {(%Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 1)) == False{} : Bool}; hk) : {U32.is_zero(U32.and(mk, 1)) == False{} : Bool}}
          +hst = K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.build())), K.Mem(Hp.Ptrs(m, c), Hp.Fd(2n, m, c)),
            K.bool.not_f(Hp.Fl(m, c, Mc.F.build()), hb),
            cp.vopt_mem_hd(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), [])), hz))
          +hs2 = cp.sub_rem(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), S, c,
            cp.sub_vapp_l(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), s3, S, hz, hrS),
            cp.kid_no_parent(f, x, m, c, d, 2n, t, etm, hk, hst))
          cp.kid_tm(f, x, m, c, d, 2n, t,
            {Hp.V.tm(np, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Maybe<&2, Bk.Term>},
            etm, hk, u => eu => Equal.trans(Maybe<&2, Bk.Term>,
              Hp.V.tm(np, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))), Some{u},
              Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
              cp.tm_fuel_nodup(np, Sp, f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), u, elSp, hndp, hs2, eu),
              Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))), Some{u}, eu)))),
        hk => (
          +hz = {(%Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; hk) : {U32.is_zero(U32.and(mk, 2)) == False{} : Bool}}
          +hst = K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.build())), K.Mem(Hp.Ptrs(m, c), Hp.Fd(3n, m, c)),
            K.bool.not_f(Hp.Fl(m, c, Mc.F.build()), hb),
            cp.vopt_mem_tl(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), [])), Hp.Fd(3n, m, c),
              cp.vopt_mem_hd(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), []), hz)))
          +hs3 = cp.sub_rem(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), S, c,
            cp.sub_vapp_l(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), s4, S, hz, hr3),
            cp.kid_no_parent(f, x, m, c, d, 3n, t, etm, hk, hst))
          cp.kid_tm(f, x, m, c, d, 3n, t,
            {Hp.V.tm(np, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>},
            etm, hk, u => eu => Equal.trans(Maybe<&2, Bk.Term>,
              Hp.V.tm(np, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))), Some{u},
              Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
              cp.tm_fuel_nodup(np, Sp, f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), u, elSp, hndp, hs3, eu),
              Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))), Some{u}, eu)))),
        hk => (
          +hz = {(%Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 4)) == False{} : Bool}; hk) : {U32.is_zero(U32.and(mk, 4)) == False{} : Bool}}
          +hst = K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.build())), K.Mem(Hp.Ptrs(m, c), Hp.Fd(4n, m, c)),
            K.bool.not_f(Hp.Fl(m, c, Mc.F.build()), hb),
            cp.vopt_mem_tl(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), [])), Hp.Fd(4n, m, c),
              cp.vopt_mem_tl(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), []), Hp.Fd(4n, m, c),
                cp.vopt_mem_hd(U32.and(mk, 4), Hp.Fd(4n, m, c), [], hz))))
          +hs4 = cp.sub_rem(Hp.V.cells(f, m, Hp.Fd(4n, m, c)), S, c,
            cp.sub_vapp_l(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], S, hz, hr4),
            cp.kid_no_parent(f, x, m, c, d, 4n, t, etm, hk, hst))
          cp.kid_tm(f, x, m, c, d, 4n, t,
            {Hp.V.tm(np, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))) == Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))) : Maybe<&2, Bk.Term>},
            etm, hk, u => eu => Equal.trans(Maybe<&2, Bk.Term>,
              Hp.V.tm(np, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))), Some{u},
              Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))),
              cp.tm_fuel_nodup(np, Sp, f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), u, elSp, hndp, hs4, eu),
              Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))), Some{u}, eu)))))
      Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n+np, x, m, c, d), Hp.V.tm(1n+f, x, m, c, d), Some{t},
        Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.keep(U32.is_zero(c), z, x, m, c, d),
          Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
            e2 => Hp.V.tm(np, x, m, Hp.Fd(2n, m, c), e2), e2 => Hp.V.tm(np, x, m, Hp.Fd(3n, m, c), e2), e2 => Hp.V.tm(np, x, m, Hp.Fd(4n, m, c), e2)),
          Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
            e2 => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e2), e2 => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e2), e2 => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e2)),
          eb), etm)

def cp.rc_fuel_nodup(+n: Nat, +S: List<&2, U32>, +g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +elen: {List.length(&2, U32, S) == n : Nat},
  +hnd: {Hp.V.nodup(S) == True{} : Bool},
  +hsub: {R.Live.sub(Hp.V.cells(g, m, c), S) == True{} : Bool},
  +etm: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hrc: {Hp.V.rc(g, m, c, d) == True{} : Bool}) ->
  {Hp.V.rc(n, m, c, d) == True{} : Bool}:
  match n g:
    case _ 0n:
      K.bool.ff({Hp.V.rc(n, m, c, d) == True{} : Bool}, hrc)
    case 0n 1n++f:
      +mk = Hp.V.mask(m, c)
      +s4 = Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])
      +s3 = Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), s4)
      +s2 = Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), s3)
      +hcS = K.bool.and_l(K.Mem(S, c), R.Live.sub(s2, S), hsub)
      +Sp = cp.rem(S, c)
      +elS = Equal.trans(Nat, 1n+List.length(&2, U32, Sp), List.length(&2, U32, S), 0n, cp.rem_len(S, c, hcS), elen)
      Empty.absurd({Hp.V.rc(0n, m, c, d) == True{} : Bool},
        N.false_ne_true(Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+List.length(&2, U32, Sp), 0n, elS)))
    case 1n++np 1n++f:
      +mk = Hp.V.mask(m, c)
      +s4 = Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])
      +s3 = Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), s4)
      +s2 = Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), s3)
      +hcS = K.bool.and_l(K.Mem(S, c), R.Live.sub(s2, S), hsub)
      +hrS = K.bool.and_r(K.Mem(S, c), R.Live.sub(s2, S), hsub)
      +Sp = cp.rem(S, c)
      +elS = Equal.trans(Nat, 1n+List.length(&2, U32, Sp), List.length(&2, U32, S), 1n+np, cp.rem_len(S, c, hcS), elen)
      +elSp = Equal.cong(Nat, Nat, cp.nat_pred, 1n+List.length(&2, U32, Sp), 1n+np, elS)
      +hndp = cp.rem_nodup(S, c, hnd)
      +hb = cp.chk_not_build(x, m, c, d, t, Hp.view.chk(1n+f, x, m, c, d, t, etm))
      +emk = cp.vmask_not_build(m, c, hb)
      K.bool.case(U32.is_zero(Hp.Tg(m, c)), {Hp.V.rc(1n+np, m, c, d) == True{} : Bool},
        hz0 => (
          %Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), True{}, hz0) :
            {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
              Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(np, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(np, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
              Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(np, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == True{} : Bool}
          %hz0 : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
            Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
            Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
            Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == True{} : Bool}
          hrc),
        hnz0 => (
          %Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), False{}, hnz0) :
            {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
              Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(np, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(np, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
              Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(np, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == True{} : Bool}
          +hr3 = cp.sub_vapp_r(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), s3, S, hrS)
          +hr4 = cp.sub_vapp_r(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), s4, S, hr3)
          +hrc_k = {(%hnz0 : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
            Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
            Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
            Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == True{} : Bool}; hrc) :
            {Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
             Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
             Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))) == True{} : Bool}}
          +rc12 = K.bool.and_l(
            Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
            Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
            Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))), hrc_k)
          +rc4f = K.bool.and_r(
            Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
            Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
            Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))), hrc_k)
          +rc2f = K.bool.and_l(
            Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
            Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))), rc12)
          +rc3f = K.bool.and_r(
            Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
            Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))), rc12)
          +rc2p = K.bool.case(U32.is_zero(U32.and(mk, 1)),
            {Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(np, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) == True{} : Bool},
            hz => K.bool.or_l(U32.is_zero(U32.and(mk, 1)), Hp.V.rc(np, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))), hz),
            hnz => (
              +hk = {(%emk : {U32.is_zero(U32.and(_, 1)) == False{} : Bool}; hnz) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool}}
              +hst = K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.build())), K.Mem(Hp.Ptrs(m, c), Hp.Fd(2n, m, c)),
                K.bool.not_f(Hp.Fl(m, c, Mc.F.build()), hb),
                cp.vopt_mem_hd(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), [])), hnz))
              +hs2 = cp.sub_rem(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), S, c,
                cp.sub_vapp_l(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), s3, S, hnz, hrS),
                cp.kid_no_parent(f, x, m, c, d, 2n, t, etm, hk, hst))
              +hr2_in = {(%hnz : {Bool.or(_, Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) == True{} : Bool}; rc2f) :
                {Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == True{} : Bool}}
              K.bool.or_r(U32.is_zero(U32.and(mk, 1)), Hp.V.rc(np, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
                cp.kid_tm(f, x, m, c, d, 2n, t, {Hp.V.rc(np, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == True{} : Bool},
                  etm, hk, u => eu => cp.rc_fuel_nodup(np, Sp, f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), u, elSp, hndp, hs2, eu, hr2_in)))))
          +rc3p = K.bool.case(U32.is_zero(U32.and(mk, 2)),
            {Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(np, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool},
            hz => K.bool.or_l(U32.is_zero(U32.and(mk, 2)), Hp.V.rc(np, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))), hz),
            hnz => (
              +hk = {(%emk : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; hnz) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == False{} : Bool}}
              +hst = K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.build())), K.Mem(Hp.Ptrs(m, c), Hp.Fd(3n, m, c)),
                K.bool.not_f(Hp.Fl(m, c, Mc.F.build()), hb),
                cp.vopt_mem_tl(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), [])), Hp.Fd(3n, m, c),
                  cp.vopt_mem_hd(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), []), hnz)))
              +hs3 = cp.sub_rem(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), S, c,
                cp.sub_vapp_l(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), s4, S, hnz, hr3),
                cp.kid_no_parent(f, x, m, c, d, 3n, t, etm, hk, hst))
              +hr3_in = {(%hnz : {Bool.or(_, Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}; rc3f) :
                {Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == True{} : Bool}}
              K.bool.or_r(U32.is_zero(U32.and(mk, 2)), Hp.V.rc(np, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
                cp.kid_tm(f, x, m, c, d, 3n, t, {Hp.V.rc(np, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == True{} : Bool},
                  etm, hk, u => eu => cp.rc_fuel_nodup(np, Sp, f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), u, elSp, hndp, hs3, eu, hr3_in)))))
          +rc4p = K.bool.case(U32.is_zero(U32.and(mk, 4)),
            {Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(np, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))) == True{} : Bool},
            hz => K.bool.or_l(U32.is_zero(U32.and(mk, 4)), Hp.V.rc(np, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))), hz),
            hnz => (
              +hk = {(%emk : {U32.is_zero(U32.and(_, 4)) == False{} : Bool}; hnz) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4)) == False{} : Bool}}
              +hst = K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.build())), K.Mem(Hp.Ptrs(m, c), Hp.Fd(4n, m, c)),
                K.bool.not_f(Hp.Fl(m, c, Mc.F.build()), hb),
                cp.vopt_mem_tl(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), [])), Hp.Fd(4n, m, c),
                  cp.vopt_mem_tl(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), []), Hp.Fd(4n, m, c),
                    cp.vopt_mem_hd(U32.and(mk, 4), Hp.Fd(4n, m, c), [], hnz))))
              +hs4 = cp.sub_rem(Hp.V.cells(f, m, Hp.Fd(4n, m, c)), S, c,
                cp.sub_vapp_l(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], S, hnz, hr4),
                cp.kid_no_parent(f, x, m, c, d, 4n, t, etm, hk, hst))
              +hr4_in = {(%hnz : {Bool.or(_, Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))) == True{} : Bool}; rc4f) :
                {Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))) == True{} : Bool}}
              K.bool.or_r(U32.is_zero(U32.and(mk, 4)), Hp.V.rc(np, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))),
                cp.kid_tm(f, x, m, c, d, 4n, t, {Hp.V.rc(np, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))) == True{} : Bool},
                  etm, hk, u => eu => cp.rc_fuel_nodup(np, Sp, f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), u, elSp, hndp, hs4, eu, hr4_in)))))
          K.bool.and_i(
            Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(np, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
            Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(np, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
            Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(np, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))),
            K.bool.and_i(
              Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(np, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
              Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(np, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
              rc2p, rc3p), rc4p)))

# =============================================================================
# Section 3A: Poison view, Compound finish view, Range & Fuel normalization
# =============================================================================

def cp.bool_or_comm(a: Bool, b: Bool) -> {Bool.or(a, b) == Bool.or(b, a) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def cp.quan_of_img(q: Bk.Quan) -> {Hp.V.quan(Mc.Img.quan(q)) == q : Bk.Quan}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def cp.quan_live_zero(q: Bk.Quan) -> {U32.is_zero(Mc.Img.quan(q)) == Bool.not(El.Quan.live(q)) : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def cp.poison_tm(+x: Hp.Cx, +m: Cr.Cir.Cells, +nd: U32, +d: Nat,
  +hnz: {U32.is_zero(nd) == False{} : Bool},
  +ec: {Cr.Cir.Cells.get(m, nd) == Cr.Cir.Cell{0, 1, 0, 0, 0} : Cr.Cir.Cell}) ->
  {Hp.V.tm(1n, x, m, nd, d) == Some{Bk.Term.Var{d}} : Maybe<&2, Bk.Term>}:
  %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m, nd), Cr.Cir.Cell{0, 1, 0, 0, 0}, ec) :
    {Hp.V.keep(U32.is_zero(nd),
      Hp.V.build(U32.to_nat(U32.and(Cr.Cir.Cell.get(0n, _), 63)), x, m, nd, d,
        Hp.V.quan(U32.and(U32.shrn(Cr.Cir.Cell.get(0n, _), 6n), 3)),
        e => Hp.V.tm(0n, x, m, Cr.Cir.Cell.get(2n, _), e),
        e => Hp.V.tm(0n, x, m, Cr.Cir.Cell.get(3n, _), e),
        e => Hp.V.tm(0n, x, m, Cr.Cir.Cell.get(4n, _), e)),
      x, m, nd, d) == Some{Bk.Term.Var{d}} : Maybe<&2, Bk.Term>}
  %Equal.sym(Bool, U32.is_zero(nd), False{}, hnz) :
    {Hp.V.keep(_, Some{Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, nd)), d, U32.to_nat(Hp.Fd(2n, m, nd)))}}, x, m, nd, d) == Some{Bk.Term.Var{d}} : Maybe<&2, Bk.Term>}
  %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m, nd), Cr.Cir.Cell{0, 1, 0, 0, 0}, ec) :
    {Bool.pick(Maybe<&2, Bk.Term>,
      Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.build()), 0)) &&
      Hp.V.beq(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.data()), 0),
        El.Term.is_data(Bk.Term.Var{Bool.pick(Nat, U32.is_zero(U32.shrn(Cr.Cir.Cell.get(0n, _), 13n)), d, U32.to_nat(Cr.Cir.Cell.get(2n, _)))})) &&
      (Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.value()), 0)) ||
        El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Var{Bool.pick(Nat, U32.is_zero(U32.shrn(Cr.Cir.Cell.get(0n, _), 13n)), d, U32.to_nat(Cr.Cir.Cell.get(2n, _)))}, False{})) &&
      Hp.V.q.ok(U32.and(U32.shrn(Cr.Cir.Cell.get(0n, _), 6n), 3),
        Bk.Term.Var{Bool.pick(Nat, U32.is_zero(U32.shrn(Cr.Cir.Cell.get(0n, _), 13n)), d, U32.to_nat(Cr.Cir.Cell.get(2n, _)))}) &&
      Hp.V.leaf.ok(x, U32.is_zero(U32.shrn(Cr.Cir.Cell.get(0n, _), 13n)), Cr.Cir.Cell.get(2n, _), d,
        Bk.Term.Var{Bool.pick(Nat, U32.is_zero(U32.shrn(Cr.Cir.Cell.get(0n, _), 13n)), d, U32.to_nat(Cr.Cir.Cell.get(2n, _)))}) &&
      Bool.pick(Bool, U32.is_zero(U32.and(Cr.Cir.Cell.get(0n, _), 63)),
        U32.is_zero(U32.shrn(Cr.Cir.Cell.get(0n, _), 13n)) || U32.is_eq(U32.shrn(Cr.Cir.Cell.get(0n, _), 13n), Hp.V.fv.var(Cr.Cir.Cell.get(2n, _))),
        U32.is_eq(U32.shrn(Cr.Cir.Cell.get(0n, _), 13n), Hp.V.fv.kids(m, nd))) &&
      (Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.static()), 0)) ||
        (Hp.V.all.static(Hp.Ptrs(m, nd), m) && (Bool.not(U32.is_zero(U32.and(Cr.Cir.Cell.get(0n, _), 63))) || Bool.not(U32.is_zero(U32.shrn(Cr.Cir.Cell.get(0n, _), 13n)))))),
      Some{Bk.Term.Var{Bool.pick(Nat, U32.is_zero(U32.shrn(Cr.Cir.Cell.get(0n, _), 13n)), d, U32.to_nat(Cr.Cir.Cell.get(2n, _)))}}, None{}) == Some{Bk.Term.Var{d}} : Maybe<&2, Bk.Term>}
  %Equal.sym(Bool, Nat.is_eq(d, d), True{}, K.nat.is_eq_refl(d)) :
    {Bool.pick(Maybe<&2, Bk.Term>, Bool.and(Bool.and(_, True{}), True{}), Some{Bk.Term.Var{d}}, None{}) == Some{Bk.Term.Var{d}} : Maybe<&2, Bk.Term>}
  {==}

def cp.poison_rc(+m: Cr.Cir.Cells, +nd: U32, +d: Nat,
  +ec: {Cr.Cir.Cells.get(m, nd) == Cr.Cir.Cell{0, 1, 0, 0, 0} : Cr.Cir.Cell}) ->
  {Hp.V.rc(1n, m, nd, d) == True{} : Bool}:
  %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m, nd), Cr.Cir.Cell{0, 1, 0, 0, 0}, ec) :
    {Bool.pick(Bool, U32.is_zero(U32.and(Cr.Cir.Cell.get(0n, _), 63)),
      U32.is_zero(U32.shrn(Cr.Cir.Cell.get(0n, _), 13n)) || Nat.is_lt(U32.to_nat(Cr.Cir.Cell.get(2n, _)), d),
      Hp.V.rc.kid(U32.and(Hp.V.mask(m, nd), 1), Hp.V.rc(0n, m, Hp.Fd(2n, m, nd), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, nd), 2n)))) &&
      Hp.V.rc.kid(U32.and(Hp.V.mask(m, nd), 2), Hp.V.rc(0n, m, Hp.Fd(3n, m, nd), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, nd), 3n)))) &&
      Hp.V.rc.kid(U32.and(Hp.V.mask(m, nd), 4), Hp.V.rc(0n, m, Hp.Fd(4n, m, nd), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, nd), 4n))))) == True{} : Bool}
  {==}

def cp.poison_cells(+m: Cr.Cir.Cells, +nd: U32,
  +ec: {Cr.Cir.Cells.get(m, nd) == Cr.Cir.Cell{0, 1, 0, 0, 0} : Cr.Cir.Cell}) ->
  {Hp.V.cells(1n, m, nd) == [nd] : List<&2, U32>}:
  %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m, nd), Cr.Cir.Cell{0, 1, 0, 0, 0}, ec) :
    {Con{nd, Hp.V.app(U32.and(Bool.pick(U32, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.build()), 0),
        U32.and(Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, _), 63)), U32.not(U32.shrn(U32.and(Cr.Cir.Cell.get(0n, _), 57344), 13n))),
        Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, _), 63))), 1), Hp.V.cells(0n, m, Hp.Fd(2n, m, nd)),
      Hp.V.app(U32.and(Bool.pick(U32, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.build()), 0),
        U32.and(Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, _), 63)), U32.not(U32.shrn(U32.and(Cr.Cir.Cell.get(0n, _), 57344), 13n))),
        Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, _), 63))), 2), Hp.V.cells(0n, m, Hp.Fd(3n, m, nd)),
        Hp.V.app(U32.and(Bool.pick(U32, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.build()), 0),
          U32.and(Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, _), 63)), U32.not(U32.shrn(U32.and(Cr.Cir.Cell.get(0n, _), 57344), 13n))),
          Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, _), 63))), 4), Hp.V.cells(0n, m, Hp.Fd(4n, m, nd)), [])))} == [nd] : List<&2, U32>}
  {==}

# Mat name check for compound finish
def cp.mat_ok(+x: Hp.Cx, +m: Cr.Cir.Cells, +nd: U32, tm: Bk.Term) -> Type:
  match tm:
    case Bk.Term.Mat{k, _, _}:
      {Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, nd)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>} &
      {U32.is_eq(Hp.Fd(2n, m, nd), Mc.Img.id(Hp.Cx.ks(x), k, 0)) == True{} : Bool}
    case _:
      Unit

def cp.mat_k(z: Bk.Term) -> Maybe<&2, List<&2, Word(8n)>>:
  match z:
    case Bk.Term.Mat{j, _, _}:
      Some{j}
    case _:
      None{}

def cp.mat_name_of(n: Maybe<&2, List<&2, Word(8n)>>, r: Maybe<&2, Bk.Term>, s: Maybe<&2, Bk.Term>,
  +k: List<&2, Word(8n)>, +h: Bk.Term, +b: Bk.Term,
  +e: {Hp.V.mat(n, r, s) == Some{Bk.Term.Mat{k, h, b}} : Maybe<&2, Bk.Term>}) ->
  {n == Some{k} : Maybe<&2, List<&2, Word(8n)>>}:
  match n r s:
    case Some{k1} Some{h1} Some{b1}:
      +et = cp.some_eq(Bk.Term, Bk.Term.Mat{k1, h1, b1}, Bk.Term.Mat{k, h, b}, e)
      Equal.cong(Bk.Term, Maybe<&2, List<&2, Word(8n)>>, cp.mat_k, Bk.Term.Mat{k1, h1, b1}, Bk.Term.Mat{k, h, b}, et)
    case None{} _ _:
      cp.none_ne_some(Bk.Term, {None{} == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, Bk.Term.Mat{k, h, b}, e)
    case Some{+k1} None{} _:
      cp.none_ne_some(Bk.Term, {Some{k1} == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, Bk.Term.Mat{k, h, b}, e)
    case Some{+k1} Some{_} None{}:
      cp.none_ne_some(Bk.Term, {Some{k1} == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, Bk.Term.Mat{k, h, b}, e)

def cp.mat_ok_of_view(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, tm: Bk.Term,
  +etm: {Hp.V.tm(g, x, m, c, d) == Some{tm} : Maybe<&2, Bk.Term>}) -> cp.mat_ok(x, m, c, tm):
  match g tm:
    case 0n Bk.Term.Mat{+k, +h, +b}:
      cp.none_ne_some(Bk.Term, cp.mat_ok(x, m, c, Bk.Term.Mat{k, h, b}), Bk.Term.Mat{k, h, b}, etm)
    case 1n++f Bk.Term.Mat{+k, +h, +b}:
      +etg = Hp.view.tag(1n+f, x, m, c, d, Bk.Term.Mat{k, h, b}, etm)
      +e14 = Equal.cong(U32, Nat, U32.to_nat, Hp.Tg(m, c), 14, etg)
      cp.vkeep_inv(U32.is_zero(c),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
          e => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e),
          e => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e),
          e => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e)),
        x, m, c, d, Bk.Term.Mat{k, h, b}, cp.mat_ok(x, m, c, Bk.Term.Mat{k, h, b}), etm,
        _ => eb0 => hchk => (
          +eb = {(%e14 : {Hp.V.build(_, x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
              e => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e),
              e => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e),
              e => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e)) == Some{Bk.Term.Mat{k, h, b}} : Maybe<&2, Bk.Term>}; eb0) :
            {Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), d)) == Some{Bk.Term.Mat{k, h, b}} : Maybe<&2, Bk.Term>}}
          +en = cp.mat_name_of(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), d), k, h, b, eb)
          +c5 = HpV.view.chk.c12345(x, m, c, d, Bk.Term.Mat{k, h, b}, hchk)
          +hlf = K.bool.and_r(
            Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), False{}) &&
            (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Mat{k, h, b}, False{})) &&
            True{},
            U32.is_eq(Hp.Fd(2n, m, c), Mc.Img.id(Hp.Cx.ks(x), k, 0)), c5)
          (en, hlf)))
    case _ Bk.Term.Var{_}:
      Unit{}
    case _ Bk.Term.Ref{_}:
      Unit{}
    case _ Bk.Term.Ann{_, _}:
      Unit{}
    case _ Bk.Term.Let{_, _, _}:
      Unit{}
    case _ Bk.Term.Typ{_}:
      Unit{}
    case _ Bk.Term.Min{_, _}:
      Unit{}
    case _ Bk.Term.All{_, _, _}:
      Unit{}
    case _ Bk.Term.Lam{_, _}:
      Unit{}
    case _ Bk.Term.App{_, _, _}:
      Unit{}
    case _ Bk.Term.Sig{_, _, _}:
      Unit{}
    case _ Bk.Term.Tup{_, _, _}:
      Unit{}
    case _ Bk.Term.Prj{_}:
      Unit{}
    case _ Bk.Term.Enu{_}:
      Unit{}
    case _ Bk.Term.Lab{_}:
      Unit{}
    case _ Bk.Term.Efq{}:
      Unit{}
    case _ Bk.Term.Eql{_, _, _}:
      Unit{}
    case _ Bk.Term.Rfl{}:
      Unit{}
    case _ Bk.Term.Rwt{_, _, _}:
      Unit{}

def cp.mat_ok_eq(+x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +c2: U32, tm: Bk.Term,
  +e2: {Hp.Fd(2n, m2, c2) == Hp.Fd(2n, m, c) : U32}, h: cp.mat_ok(x, m, c, tm)) -> cp.mat_ok(x, m2, c2, tm):
  match tm:
    case Bk.Term.Mat{+k, _, _}:
      cp.pair_case(
        {Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>},
        {U32.is_eq(Hp.Fd(2n, m, c), Mc.Img.id(Hp.Cx.ks(x), k, 0)) == True{} : Bool},
        cp.mat_ok(x, m2, c2, Bk.Term.Mat{k, Bk.Term.Efq{}, Bk.Term.Efq{}}), h,
        en => eid => (
          (%Equal.sym(U32, Hp.Fd(2n, m2, c2), Hp.Fd(2n, m, c), e2) : {Hp.V.name(Hp.Cx.ks(x), _) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}; en),
          (%Equal.sym(U32, Hp.Fd(2n, m2, c2), Hp.Fd(2n, m, c), e2) : {U32.is_eq(_, Mc.Img.id(Hp.Cx.ks(x), k, 0)) == True{} : Bool}; eid)))
    case Bk.Term.Var{_}:
      Unit{}
    case Bk.Term.Ref{_}:
      Unit{}
    case Bk.Term.Ann{_, _}:
      Unit{}
    case Bk.Term.Let{_, _, _}:
      Unit{}
    case Bk.Term.Typ{_}:
      Unit{}
    case Bk.Term.Min{_, _}:
      Unit{}
    case Bk.Term.All{_, _, _}:
      Unit{}
    case Bk.Term.Lam{_, _}:
      Unit{}
    case Bk.Term.App{_, _, _}:
      Unit{}
    case Bk.Term.Sig{_, _, _}:
      Unit{}
    case Bk.Term.Tup{_, _, _}:
      Unit{}
    case Bk.Term.Prj{_}:
      Unit{}
    case Bk.Term.Enu{_}:
      Unit{}
    case Bk.Term.Lab{_}:
      Unit{}
    case Bk.Term.Efq{}:
      Unit{}
    case Bk.Term.Eql{_, _, _}:
      Unit{}
    case Bk.Term.Rfl{}:
      Unit{}
    case Bk.Term.Rwt{_, _, _}:
      Unit{}

# Helper to assemble V.chk for a finished compound node
def cp.finish_chk(+x: Hp.Cx, +m: Cr.Cir.Cells, +nd: U32, +d: Nat, +t: Bk.Term,
  +hb: {Hp.Fl(m, nd, Mc.F.build()) == False{} : Bool},
  +hd: {Hp.Fl(m, nd, Mc.F.data()) == El.Term.is_data(t) : Bool},
  +hv: {Hp.Fl(m, nd, Mc.F.value()) == False{} : Bool},
  +hq: {Hp.V.q.ok(Hp.Qn(m, nd), t) == True{} : Bool},
  +hlf: {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, nd)), Hp.Fd(2n, m, nd), d, t) == True{} : Bool},
  +hnz: {U32.is_zero(Hp.Tg(m, nd)) == False{} : Bool},
  +hfv: {Hp.Fv(m, nd) == Hp.V.fv.kids(m, nd) : U32},
  +hs: {Hp.Fl(m, nd, Mc.F.static()) == False{} : Bool}) ->
  {Hp.V.chk(x, m, nd, d, t) == True{} : Bool}:
  +c1 = K.bool.not_f(Hp.Fl(m, nd, Mc.F.build()), hb)
  +c2 = {(%Equal.sym(Bool, Hp.Fl(m, nd, Mc.F.data()), El.Term.is_data(t), hd) : {Hp.V.beq(_, El.Term.is_data(t)) == True{} : Bool}; cp.beq_refl(El.Term.is_data(t))) :
    {Hp.V.beq(Hp.Fl(m, nd, Mc.F.data()), El.Term.is_data(t)) == True{} : Bool}}
  +c3 = K.bool.or_l(Bool.not(Hp.Fl(m, nd, Mc.F.value())), El.Eval.vals(Hp.Cx.ds(x), t, False{}), K.bool.not_f(Hp.Fl(m, nd, Mc.F.value()), hv))
  +c6 = {(%Equal.sym(Bool, U32.is_zero(Hp.Tg(m, nd)), False{}, hnz) :
    {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, nd)) || U32.is_eq(Hp.Fv(m, nd), Hp.V.fv.var(Hp.Fd(2n, m, nd))), U32.is_eq(Hp.Fv(m, nd), Hp.V.fv.kids(m, nd))) == True{} : Bool};
    (%Equal.sym(U32, Hp.Fv(m, nd), Hp.V.fv.kids(m, nd), hfv) : {U32.is_eq(_, Hp.V.fv.kids(m, nd)) == True{} : Bool}; cp.u32_eq_refl(Hp.V.fv.kids(m, nd)))) :
    {Hp.V.fv.ok(m, nd) == True{} : Bool}}
  +c7 = K.bool.or_l(Bool.not(Hp.Fl(m, nd, Mc.F.static())),
    Hp.V.all.static(Hp.Ptrs(m, nd), m) && (Bool.not(U32.is_zero(Hp.Tg(m, nd))) || Bool.not(U32.is_zero(Hp.Fv(m, nd)))),
    K.bool.not_f(Hp.Fl(m, nd, Mc.F.static()), hs))
  +p2 = K.bool.and_i(Bool.not(Hp.Fl(m, nd, Mc.F.build())), Hp.V.beq(Hp.Fl(m, nd, Mc.F.data()), El.Term.is_data(t)), c1, c2)
  +p3 = K.bool.and_i(Bool.not(Hp.Fl(m, nd, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, nd, Mc.F.data()), El.Term.is_data(t)),
    Bool.not(Hp.Fl(m, nd, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}), p2, c3)
  +p4 = K.bool.and_i(Bool.not(Hp.Fl(m, nd, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, nd, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, nd, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), Hp.V.q.ok(Hp.Qn(m, nd), t), p3, hq)
  +p5 = K.bool.and_i(Bool.not(Hp.Fl(m, nd, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, nd, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, nd, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, nd), t),
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, nd)), Hp.Fd(2n, m, nd), d, t), p4, hlf)
  +p6 = K.bool.and_i(Bool.not(Hp.Fl(m, nd, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, nd, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, nd, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, nd), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, nd)), Hp.Fd(2n, m, nd), d, t), Hp.V.fv.ok(m, nd), p5, c6)
  K.bool.and_i(Bool.not(Hp.Fl(m, nd, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, nd, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, nd, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, nd), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, nd)), Hp.Fd(2n, m, nd), d, t) && Hp.V.fv.ok(m, nd), Hp.V.st.ok(m, nd), p6, c7)

# Helper to assemble V.rc for a finished compound node
def cp.finish_rc(+g: Nat, +m: Cr.Cir.Cells, +nd: U32, +d: Nat, +tg: U32,
  +etg: {Hp.Tg(m, nd) == tg : U32},
  +hnz: {U32.is_zero(tg) == False{} : Bool},
  +hb: {Hp.Fl(m, nd, Mc.F.build()) == False{} : Bool},
  +r2: {Hp.V.rc.kid(U32.and(Hs.Tbl.mask(tg), 1), Hp.V.rc(g, m, Hp.Fd(2n, m, nd), Nat.add(d, Hs.Tbl.bind(tg, 2n)))) == True{} : Bool},
  +r3: {Hp.V.rc.kid(U32.and(Hs.Tbl.mask(tg), 2), Hp.V.rc(g, m, Hp.Fd(3n, m, nd), Nat.add(d, Hs.Tbl.bind(tg, 3n)))) == True{} : Bool},
  +r4: {Hp.V.rc.kid(U32.and(Hs.Tbl.mask(tg), 4), Hp.V.rc(g, m, Hp.Fd(4n, m, nd), Nat.add(d, Hs.Tbl.bind(tg, 4n)))) == True{} : Bool}) ->
  {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}:
  +emk = Equal.trans(U32, Hp.V.mask(m, nd), Hs.Tbl.mask(Hp.Tg(m, nd)), Hs.Tbl.mask(tg),
    cp.vmask_not_build(m, nd, hb), Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, nd), tg, etg))
  %Equal.sym(U32, Hp.V.mask(m, nd), Hs.Tbl.mask(tg), emk) :
    {Bool.pick(Bool, U32.is_zero(Hp.Tg(m, nd)), U32.is_zero(Hp.Fv(m, nd)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, nd)), d),
      Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(g, m, Hp.Fd(2n, m, nd), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, nd), 2n)))) &&
      Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(g, m, Hp.Fd(3n, m, nd), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, nd), 3n)))) &&
      Hp.V.rc.kid(U32.and(_, 4), Hp.V.rc(g, m, Hp.Fd(4n, m, nd), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, nd), 4n))))) == True{} : Bool}
  %Equal.sym(U32, Hp.Tg(m, nd), tg, etg) :
    {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m, nd)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, nd)), d),
      Hp.V.rc.kid(U32.and(Hs.Tbl.mask(tg), 1), Hp.V.rc(g, m, Hp.Fd(2n, m, nd), Nat.add(d, Hs.Tbl.bind(_, 2n)))) &&
      Hp.V.rc.kid(U32.and(Hs.Tbl.mask(tg), 2), Hp.V.rc(g, m, Hp.Fd(3n, m, nd), Nat.add(d, Hs.Tbl.bind(_, 3n)))) &&
      Hp.V.rc.kid(U32.and(Hs.Tbl.mask(tg), 4), Hp.V.rc(g, m, Hp.Fd(4n, m, nd), Nat.add(d, Hs.Tbl.bind(_, 4n))))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_zero(tg), False{}, hnz) :
    {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, nd)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, nd)), d),
      Hp.V.rc.kid(U32.and(Hs.Tbl.mask(tg), 1), Hp.V.rc(g, m, Hp.Fd(2n, m, nd), Nat.add(d, Hs.Tbl.bind(tg, 2n)))) &&
      Hp.V.rc.kid(U32.and(Hs.Tbl.mask(tg), 2), Hp.V.rc(g, m, Hp.Fd(3n, m, nd), Nat.add(d, Hs.Tbl.bind(tg, 3n)))) &&
      Hp.V.rc.kid(U32.and(Hs.Tbl.mask(tg), 4), Hp.V.rc(g, m, Hp.Fd(4n, m, nd), Nat.add(d, Hs.Tbl.bind(tg, 4n))))) == True{} : Bool}
  K.bool.and_i(
    Hp.V.rc.kid(U32.and(Hs.Tbl.mask(tg), 1), Hp.V.rc(g, m, Hp.Fd(2n, m, nd), Nat.add(d, Hs.Tbl.bind(tg, 2n)))) &&
    Hp.V.rc.kid(U32.and(Hs.Tbl.mask(tg), 2), Hp.V.rc(g, m, Hp.Fd(3n, m, nd), Nat.add(d, Hs.Tbl.bind(tg, 3n)))),
    Hp.V.rc.kid(U32.and(Hs.Tbl.mask(tg), 4), Hp.V.rc(g, m, Hp.Fd(4n, m, nd), Nat.add(d, Hs.Tbl.bind(tg, 4n)))),
    K.bool.and_i(
      Hp.V.rc.kid(U32.and(Hs.Tbl.mask(tg), 1), Hp.V.rc(g, m, Hp.Fd(2n, m, nd), Nat.add(d, Hs.Tbl.bind(tg, 2n)))),
      Hp.V.rc.kid(U32.and(Hs.Tbl.mask(tg), 2), Hp.V.rc(g, m, Hp.Fd(3n, m, nd), Nat.add(d, Hs.Tbl.bind(tg, 3n)))), r2, r3), r4)

# Extract DATA flag equality from V.tm
def cp.data_eq_of_tm(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +etm: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.Fl(m, c, Mc.F.data()) == El.Term.is_data(t) : Bool}:
  +hchk = Hp.view.chk(g, x, m, c, d, t, etm)
  +c4 = HpV.view.chk.c1234(x, m, c, d, t, hchk)
  +c3 = K.bool.and_l(
    Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), Hp.V.q.ok(Hp.Qn(m, c), t), c4)
  +c2 = K.bool.and_l(
    Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)),
    Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}), c3)
  cp.beq_ok(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t),
    K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)), c2))

# Main compound finish view lemma: V.tm and V.rc for any finished compound node
def cp.finish_view(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +nd: U32, +d: Nat, tm: Bk.Term, +ts: List<&2, Bk.Term>,
  +hnz: {U32.is_zero(nd) == False{} : Bool},
  +etg: {Hp.Tg(m, nd) == Hp.V.tag(tm) : U32},
  +hcmp: {U32.is_zero(Hs.Tbl.mask(Hp.V.tag(tm))) == False{} : Bool},
  +hb: {Hp.Fl(m, nd, Mc.F.build()) == False{} : Bool},
  +hs: {Hp.Fl(m, nd, Mc.F.static()) == False{} : Bool},
  +hv: {Hp.Fl(m, nd, Mc.F.value()) == False{} : Bool},
  +hfv: {Hp.Fv(m, nd) == Hp.V.fv.kids(m, nd) : U32},
  +hdat: {Hp.Fl(m, nd, Mc.F.data()) == Bool.pick(Bool, U32.is_eq(Hp.Tg(m, nd), Mc.T.tup()),
    Hp.Fl(m, Hp.Fd(3n, m, nd), Mc.F.data()) && (Hp.Fl(m, Hp.Fd(2n, m, nd), Mc.F.data()) || U32.is_zero(Hp.Qn(m, nd))), False{}) : Bool},
  +hq: {Hp.V.q.ok(Hp.Qn(m, nd), tm) == True{} : Bool},
  hmat: cp.mat_ok(x, m, nd, tm),
  hk2: @+u: Bk.Term -> @+ek: {Hp.V.kid(tm, 2n) == Some{u} : Maybe<&2, Bk.Term>} ->
    {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), Nat.add(d, Hs.Tbl.bind(Hp.V.tag(tm), 2n))) ==
      Some{C.Canon.term(El.Term.subst(u, ts, Nat.add(d, Hs.Tbl.bind(Hp.V.tag(tm), 2n))), Nat.add(d, Hs.Tbl.bind(Hp.V.tag(tm), 2n)))} : Maybe<&2, Bk.Term>} &
    {Hp.V.rc(g, m, Hp.Fd(2n, m, nd), Nat.add(d, Hs.Tbl.bind(Hp.V.tag(tm), 2n))) == True{} : Bool},
  hk3: @+u: Bk.Term -> @+ek: {Hp.V.kid(tm, 3n) == Some{u} : Maybe<&2, Bk.Term>} ->
    {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), Nat.add(d, Hs.Tbl.bind(Hp.V.tag(tm), 3n))) ==
      Some{C.Canon.term(El.Term.subst(u, ts, Nat.add(d, Hs.Tbl.bind(Hp.V.tag(tm), 3n))), Nat.add(d, Hs.Tbl.bind(Hp.V.tag(tm), 3n)))} : Maybe<&2, Bk.Term>} &
    {Hp.V.rc(g, m, Hp.Fd(3n, m, nd), Nat.add(d, Hs.Tbl.bind(Hp.V.tag(tm), 3n))) == True{} : Bool},
  hk4: @+u: Bk.Term -> @+ek: {Hp.V.kid(tm, 4n) == Some{u} : Maybe<&2, Bk.Term>} ->
    {Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), Nat.add(d, Hs.Tbl.bind(Hp.V.tag(tm), 4n))) ==
      Some{C.Canon.term(El.Term.subst(u, ts, Nat.add(d, Hs.Tbl.bind(Hp.V.tag(tm), 4n))), Nat.add(d, Hs.Tbl.bind(Hp.V.tag(tm), 4n)))} : Maybe<&2, Bk.Term>} &
    {Hp.V.rc(g, m, Hp.Fd(4n, m, nd), Nat.add(d, Hs.Tbl.bind(Hp.V.tag(tm), 4n))) == True{} : Bool}) ->
  {Hp.V.tm(1n+g, x, m, nd, d) == Some{C.Canon.term(El.Term.subst(tm, ts, d), d)} : Maybe<&2, Bk.Term>} &
  {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}:
  match tm:
    case Bk.Term.Var{i}:
      K.bool.tf({Hp.V.tm(1n+g, x, m, nd, d) == Some{C.Canon.term(El.Term.subst(Bk.Term.Var{i}, ts, d), d)} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hcmp)
    case Bk.Term.Ref{k}:
      K.bool.tf({Hp.V.tm(1n+g, x, m, nd, d) == Some{C.Canon.term(El.Term.subst(Bk.Term.Ref{k}, ts, d), d)} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hcmp)
    case Bk.Term.Enu{ks}:
      K.bool.tf({Hp.V.tm(1n+g, x, m, nd, d) == Some{C.Canon.term(El.Term.subst(Bk.Term.Enu{ks}, ts, d), d)} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hcmp)
    case Bk.Term.Lab{k}:
      K.bool.tf({Hp.V.tm(1n+g, x, m, nd, d) == Some{C.Canon.term(El.Term.subst(Bk.Term.Lab{k}, ts, d), d)} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hcmp)
    case Bk.Term.Efq{}:
      K.bool.tf({Hp.V.tm(1n+g, x, m, nd, d) == Some{C.Canon.term(El.Term.subst(Bk.Term.Efq{}, ts, d), d)} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hcmp)
    case Bk.Term.Rfl{}:
      K.bool.tf({Hp.V.tm(1n+g, x, m, nd, d) == Some{C.Canon.term(El.Term.subst(Bk.Term.Rfl{}, ts, d), d)} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hcmp)
    case Bk.Term.Ann{+a, +b}:
      +a2 = C.Canon.term(El.Term.subst(a, ts, d), d)
      +b2 = C.Canon.term(El.Term.subst(b, ts, d), d)
      +t2 = {Bk.Term.Ann{a2, b2} : Bk.Term}
      +ez = N.add_zero(d)
      cp.pair_case(
        {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), Nat.add(d, 0n)) == Some{C.Canon.term(El.Term.subst(a, ts, Nat.add(d, 0n)), Nat.add(d, 0n))} : Maybe<&2, Bk.Term>},
        {Hp.V.rc(g, m, Hp.Fd(2n, m, nd), Nat.add(d, 0n)) == True{} : Bool},
        {Hp.V.tm(1n+g, x, m, nd, d) == Some{t2} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hk2(a, {==}),
        e20 => r2 => cp.pair_case(
          {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), Nat.add(d, 0n)) == Some{C.Canon.term(El.Term.subst(b, ts, Nat.add(d, 0n)), Nat.add(d, 0n))} : Maybe<&2, Bk.Term>},
          {Hp.V.rc(g, m, Hp.Fd(3n, m, nd), Nat.add(d, 0n)) == True{} : Bool},
          {Hp.V.tm(1n+g, x, m, nd, d) == Some{t2} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hk3(b, {==}),
          e30 => r3 => (
            +e2 = {(%ez : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), _) == Some{C.Canon.term(El.Term.subst(a, ts, _), _)} : Maybe<&2, Bk.Term>}; e20) : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), d) == Some{a2} : Maybe<&2, Bk.Term>}}
            +e3 = {(%ez : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), _) == Some{C.Canon.term(El.Term.subst(b, ts, _), _)} : Maybe<&2, Bk.Term>}; e30) : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), d) == Some{b2} : Maybe<&2, Bk.Term>}}
            +eb = {(%Equal.sym(Nat, U32.to_nat(Hp.Tg(m, nd)), 2n, Equal.cong(U32, Nat, U32.to_nat, Hp.Tg(m, nd), 2, etg)) :
              {Hp.V.build(_, x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)) == Some{t2} : Maybe<&2, Bk.Term>};
              (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), d), Some{a2}, e2) : {Hp.V.mk2(p => q => Bk.Term.Ann{p, q}, _, Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), d)) == Some{t2} : Maybe<&2, Bk.Term>};
              (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), d), Some{b2}, e3) : {Hp.V.mk2(p => q => Bk.Term.Ann{p, q}, Some{a2}, _) == Some{t2} : Maybe<&2, Bk.Term>}; {==}))) :
              {Hp.V.build(U32.to_nat(Hp.Tg(m, nd)), x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)) == Some{t2} : Maybe<&2, Bk.Term>}}
            +hd = {(%etg : {Hp.Fl(m, nd, Mc.F.data()) == Bool.pick(Bool, U32.is_eq(_, Mc.T.tup()), Hp.Fl(m, Hp.Fd(3n, m, nd), Mc.F.data()) && (Hp.Fl(m, Hp.Fd(2n, m, nd), Mc.F.data()) || U32.is_zero(Hp.Qn(m, nd))), False{}) : Bool}; hdat) : {Hp.Fl(m, nd, Mc.F.data()) == False{} : Bool}}
            +hchk = cp.finish_chk(x, m, nd, d, t2, hb, hd, hv, {==}, {==}, (%Equal.sym(U32, Hp.Tg(m, nd), 2, etg) : {U32.is_zero(_) == False{} : Bool}; {==}), hfv, hs)
            (cp.vkeep_intro(U32.is_zero(nd), Hp.V.build(U32.to_nat(Hp.Tg(m, nd)), x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)), x, m, nd, d, t2, hnz, eb, hchk),
             cp.finish_rc(g, m, nd, d, 2, etg, {==}, hb, r2, r3, {==})))))
    case Bk.Term.Let{+q, +a, +b}:
      +a2 = C.Canon.term(El.Term.subst(a, ts, d), d)
      +b2 = C.Canon.term(El.Term.subst(b, ts, 1n+d), 1n+d)
      +t2 = {Bk.Term.Let{q, a2, b2} : Bk.Term}
      +ez = N.add_zero(d)
      +e1 = cp.nat_add_1(d)
      +eqq = cp.u32_is_eq_ok(Hp.Qn(m, nd), Mc.Img.quan(q), hq)
      +evq = Equal.trans(Bk.Quan, Hp.V.quan(Hp.Qn(m, nd)), Hp.V.quan(Mc.Img.quan(q)), q, Equal.cong(U32, Bk.Quan, z => Hp.V.quan(z), Hp.Qn(m, nd), Mc.Img.quan(q), eqq), cp.quan_of_img(q))
      cp.pair_case(
        {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), Nat.add(d, 0n)) == Some{C.Canon.term(El.Term.subst(a, ts, Nat.add(d, 0n)), Nat.add(d, 0n))} : Maybe<&2, Bk.Term>},
        {Hp.V.rc(g, m, Hp.Fd(2n, m, nd), Nat.add(d, 0n)) == True{} : Bool},
        {Hp.V.tm(1n+g, x, m, nd, d) == Some{t2} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hk2(a, {==}),
        e20 => r2 => cp.pair_case(
          {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), Nat.add(d, 1n)) == Some{C.Canon.term(El.Term.subst(b, ts, Nat.add(d, 1n)), Nat.add(d, 1n))} : Maybe<&2, Bk.Term>},
          {Hp.V.rc(g, m, Hp.Fd(3n, m, nd), Nat.add(d, 1n)) == True{} : Bool},
          {Hp.V.tm(1n+g, x, m, nd, d) == Some{t2} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hk3(b, {==}),
          e30 => r3 => (
            +e2 = {(%ez : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), _) == Some{C.Canon.term(El.Term.subst(a, ts, _), _)} : Maybe<&2, Bk.Term>}; e20) : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), d) == Some{a2} : Maybe<&2, Bk.Term>}}
            +e3 = {(%e1 : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), _) == Some{C.Canon.term(El.Term.subst(b, ts, _), _)} : Maybe<&2, Bk.Term>}; e30) : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), 1n+d) == Some{b2} : Maybe<&2, Bk.Term>}}
            +eb = {(%Equal.sym(Nat, U32.to_nat(Hp.Tg(m, nd)), 3n, Equal.cong(U32, Nat, U32.to_nat, Hp.Tg(m, nd), 3, etg)) :
              {Hp.V.build(_, x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)) == Some{t2} : Maybe<&2, Bk.Term>};
              (%Equal.sym(Bk.Quan, Hp.V.quan(Hp.Qn(m, nd)), q, evq) : {Hp.V.mk2(p => r => Bk.Term.Let{_, p, r}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), d), Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), 1n+d)) == Some{t2} : Maybe<&2, Bk.Term>};
              (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), d), Some{a2}, e2) : {Hp.V.mk2(p => r => Bk.Term.Let{q, p, r}, _, Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), 1n+d)) == Some{t2} : Maybe<&2, Bk.Term>};
              (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), 1n+d), Some{b2}, e3) : {Hp.V.mk2(p => r => Bk.Term.Let{q, p, r}, Some{a2}, _) == Some{t2} : Maybe<&2, Bk.Term>}; {==})))) :
              {Hp.V.build(U32.to_nat(Hp.Tg(m, nd)), x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)) == Some{t2} : Maybe<&2, Bk.Term>}}
            +hd = {(%etg : {Hp.Fl(m, nd, Mc.F.data()) == Bool.pick(Bool, U32.is_eq(_, Mc.T.tup()), Hp.Fl(m, Hp.Fd(3n, m, nd), Mc.F.data()) && (Hp.Fl(m, Hp.Fd(2n, m, nd), Mc.F.data()) || U32.is_zero(Hp.Qn(m, nd))), False{}) : Bool}; hdat) : {Hp.Fl(m, nd, Mc.F.data()) == False{} : Bool}}
            +hchk = cp.finish_chk(x, m, nd, d, t2, hb, hd, hv, hq, {==}, (%Equal.sym(U32, Hp.Tg(m, nd), 3, etg) : {U32.is_zero(_) == False{} : Bool}; {==}), hfv, hs)
            (cp.vkeep_intro(U32.is_zero(nd), Hp.V.build(U32.to_nat(Hp.Tg(m, nd)), x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)), x, m, nd, d, t2, hnz, eb, hchk),
             cp.finish_rc(g, m, nd, d, 3, etg, {==}, hb, r2, r3, {==})))))
    case Bk.Term.Typ{+a}:
      +a2 = C.Canon.term(El.Term.subst(a, ts, d), d)
      +t2 = {Bk.Term.Typ{a2} : Bk.Term}
      +ez = N.add_zero(d)
      cp.pair_case(
        {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), Nat.add(d, 0n)) == Some{C.Canon.term(El.Term.subst(a, ts, Nat.add(d, 0n)), Nat.add(d, 0n))} : Maybe<&2, Bk.Term>},
        {Hp.V.rc(g, m, Hp.Fd(2n, m, nd), Nat.add(d, 0n)) == True{} : Bool},
        {Hp.V.tm(1n+g, x, m, nd, d) == Some{t2} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hk2(a, {==}),
        e20 => r2 => (
          +e2 = {(%ez : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), _) == Some{C.Canon.term(El.Term.subst(a, ts, _), _)} : Maybe<&2, Bk.Term>}; e20) : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), d) == Some{a2} : Maybe<&2, Bk.Term>}}
          +eb = {(%Equal.sym(Nat, U32.to_nat(Hp.Tg(m, nd)), 4n, Equal.cong(U32, Nat, U32.to_nat, Hp.Tg(m, nd), 4, etg)) :
            {Hp.V.build(_, x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)) == Some{t2} : Maybe<&2, Bk.Term>};
            (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), d), Some{a2}, e2) : {Hp.V.mk1(p => Bk.Term.Typ{p}, _) == Some{t2} : Maybe<&2, Bk.Term>}; {==})) :
            {Hp.V.build(U32.to_nat(Hp.Tg(m, nd)), x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)) == Some{t2} : Maybe<&2, Bk.Term>}}
          +hd = {(%etg : {Hp.Fl(m, nd, Mc.F.data()) == Bool.pick(Bool, U32.is_eq(_, Mc.T.tup()), Hp.Fl(m, Hp.Fd(3n, m, nd), Mc.F.data()) && (Hp.Fl(m, Hp.Fd(2n, m, nd), Mc.F.data()) || U32.is_zero(Hp.Qn(m, nd))), False{}) : Bool}; hdat) : {Hp.Fl(m, nd, Mc.F.data()) == False{} : Bool}}
          +hchk = cp.finish_chk(x, m, nd, d, t2, hb, hd, hv, {==}, {==}, (%Equal.sym(U32, Hp.Tg(m, nd), 4, etg) : {U32.is_zero(_) == False{} : Bool}; {==}), hfv, hs)
          (cp.vkeep_intro(U32.is_zero(nd), Hp.V.build(U32.to_nat(Hp.Tg(m, nd)), x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)), x, m, nd, d, t2, hnz, eb, hchk),
           cp.finish_rc(g, m, nd, d, 4, etg, {==}, hb, r2, {==}, {==}))))
    case Bk.Term.Min{+a, +b}:
      +a2 = C.Canon.term(El.Term.subst(a, ts, d), d)
      +b2 = C.Canon.term(El.Term.subst(b, ts, d), d)
      +t2 = {Bk.Term.Min{a2, b2} : Bk.Term}
      +ez = N.add_zero(d)
      cp.pair_case(
        {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), Nat.add(d, 0n)) == Some{C.Canon.term(El.Term.subst(a, ts, Nat.add(d, 0n)), Nat.add(d, 0n))} : Maybe<&2, Bk.Term>},
        {Hp.V.rc(g, m, Hp.Fd(2n, m, nd), Nat.add(d, 0n)) == True{} : Bool},
        {Hp.V.tm(1n+g, x, m, nd, d) == Some{t2} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hk2(a, {==}),
        e20 => r2 => cp.pair_case(
          {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), Nat.add(d, 0n)) == Some{C.Canon.term(El.Term.subst(b, ts, Nat.add(d, 0n)), Nat.add(d, 0n))} : Maybe<&2, Bk.Term>},
          {Hp.V.rc(g, m, Hp.Fd(3n, m, nd), Nat.add(d, 0n)) == True{} : Bool},
          {Hp.V.tm(1n+g, x, m, nd, d) == Some{t2} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hk3(b, {==}),
          e30 => r3 => (
            +e2 = {(%ez : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), _) == Some{C.Canon.term(El.Term.subst(a, ts, _), _)} : Maybe<&2, Bk.Term>}; e20) : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), d) == Some{a2} : Maybe<&2, Bk.Term>}}
            +e3 = {(%ez : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), _) == Some{C.Canon.term(El.Term.subst(b, ts, _), _)} : Maybe<&2, Bk.Term>}; e30) : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), d) == Some{b2} : Maybe<&2, Bk.Term>}}
            +eb = {(%Equal.sym(Nat, U32.to_nat(Hp.Tg(m, nd)), 5n, Equal.cong(U32, Nat, U32.to_nat, Hp.Tg(m, nd), 5, etg)) :
              {Hp.V.build(_, x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)) == Some{t2} : Maybe<&2, Bk.Term>};
              (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), d), Some{a2}, e2) : {Hp.V.mk2(p => q => Bk.Term.Min{p, q}, _, Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), d)) == Some{t2} : Maybe<&2, Bk.Term>};
              (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), d), Some{b2}, e3) : {Hp.V.mk2(p => q => Bk.Term.Min{p, q}, Some{a2}, _) == Some{t2} : Maybe<&2, Bk.Term>}; {==}))) :
              {Hp.V.build(U32.to_nat(Hp.Tg(m, nd)), x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)) == Some{t2} : Maybe<&2, Bk.Term>}}
            +hd = {(%etg : {Hp.Fl(m, nd, Mc.F.data()) == Bool.pick(Bool, U32.is_eq(_, Mc.T.tup()), Hp.Fl(m, Hp.Fd(3n, m, nd), Mc.F.data()) && (Hp.Fl(m, Hp.Fd(2n, m, nd), Mc.F.data()) || U32.is_zero(Hp.Qn(m, nd))), False{}) : Bool}; hdat) : {Hp.Fl(m, nd, Mc.F.data()) == False{} : Bool}}
            +hchk = cp.finish_chk(x, m, nd, d, t2, hb, hd, hv, {==}, {==}, (%Equal.sym(U32, Hp.Tg(m, nd), 5, etg) : {U32.is_zero(_) == False{} : Bool}; {==}), hfv, hs)
            (cp.vkeep_intro(U32.is_zero(nd), Hp.V.build(U32.to_nat(Hp.Tg(m, nd)), x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)), x, m, nd, d, t2, hnz, eb, hchk),
             cp.finish_rc(g, m, nd, d, 5, etg, {==}, hb, r2, r3, {==})))))
    case Bk.Term.All{+q, +a, +b}:
      +a2 = C.Canon.term(El.Term.subst(a, ts, d), d)
      +b2 = C.Canon.term(El.Term.subst(b, ts, 1n+d), 1n+d)
      +t2 = {Bk.Term.All{q, a2, b2} : Bk.Term}
      +ez = N.add_zero(d)
      +e1 = cp.nat_add_1(d)
      +eqq = cp.u32_is_eq_ok(Hp.Qn(m, nd), Mc.Img.quan(q), hq)
      +evq = Equal.trans(Bk.Quan, Hp.V.quan(Hp.Qn(m, nd)), Hp.V.quan(Mc.Img.quan(q)), q, Equal.cong(U32, Bk.Quan, z => Hp.V.quan(z), Hp.Qn(m, nd), Mc.Img.quan(q), eqq), cp.quan_of_img(q))
      cp.pair_case(
        {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), Nat.add(d, 0n)) == Some{C.Canon.term(El.Term.subst(a, ts, Nat.add(d, 0n)), Nat.add(d, 0n))} : Maybe<&2, Bk.Term>},
        {Hp.V.rc(g, m, Hp.Fd(2n, m, nd), Nat.add(d, 0n)) == True{} : Bool},
        {Hp.V.tm(1n+g, x, m, nd, d) == Some{t2} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hk2(a, {==}),
        e20 => r2 => cp.pair_case(
          {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), Nat.add(d, 1n)) == Some{C.Canon.term(El.Term.subst(b, ts, Nat.add(d, 1n)), Nat.add(d, 1n))} : Maybe<&2, Bk.Term>},
          {Hp.V.rc(g, m, Hp.Fd(3n, m, nd), Nat.add(d, 1n)) == True{} : Bool},
          {Hp.V.tm(1n+g, x, m, nd, d) == Some{t2} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hk3(b, {==}),
          e30 => r3 => (
            +e2 = {(%ez : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), _) == Some{C.Canon.term(El.Term.subst(a, ts, _), _)} : Maybe<&2, Bk.Term>}; e20) : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), d) == Some{a2} : Maybe<&2, Bk.Term>}}
            +e3 = {(%e1 : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), _) == Some{C.Canon.term(El.Term.subst(b, ts, _), _)} : Maybe<&2, Bk.Term>}; e30) : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), 1n+d) == Some{b2} : Maybe<&2, Bk.Term>}}
            +eb = {(%Equal.sym(Nat, U32.to_nat(Hp.Tg(m, nd)), 6n, Equal.cong(U32, Nat, U32.to_nat, Hp.Tg(m, nd), 6, etg)) :
              {Hp.V.build(_, x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)) == Some{t2} : Maybe<&2, Bk.Term>};
              (%Equal.sym(Bk.Quan, Hp.V.quan(Hp.Qn(m, nd)), q, evq) : {Hp.V.mk2(p => r => Bk.Term.All{_, p, r}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), d), Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), 1n+d)) == Some{t2} : Maybe<&2, Bk.Term>};
              (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), d), Some{a2}, e2) : {Hp.V.mk2(p => r => Bk.Term.All{q, p, r}, _, Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), 1n+d)) == Some{t2} : Maybe<&2, Bk.Term>};
              (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), 1n+d), Some{b2}, e3) : {Hp.V.mk2(p => r => Bk.Term.All{q, p, r}, Some{a2}, _) == Some{t2} : Maybe<&2, Bk.Term>}; {==})))) :
              {Hp.V.build(U32.to_nat(Hp.Tg(m, nd)), x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)) == Some{t2} : Maybe<&2, Bk.Term>}}
            +hd = {(%etg : {Hp.Fl(m, nd, Mc.F.data()) == Bool.pick(Bool, U32.is_eq(_, Mc.T.tup()), Hp.Fl(m, Hp.Fd(3n, m, nd), Mc.F.data()) && (Hp.Fl(m, Hp.Fd(2n, m, nd), Mc.F.data()) || U32.is_zero(Hp.Qn(m, nd))), False{}) : Bool}; hdat) : {Hp.Fl(m, nd, Mc.F.data()) == False{} : Bool}}
            +hchk = cp.finish_chk(x, m, nd, d, t2, hb, hd, hv, hq, {==}, (%Equal.sym(U32, Hp.Tg(m, nd), 6, etg) : {U32.is_zero(_) == False{} : Bool}; {==}), hfv, hs)
            (cp.vkeep_intro(U32.is_zero(nd), Hp.V.build(U32.to_nat(Hp.Tg(m, nd)), x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)), x, m, nd, d, t2, hnz, eb, hchk),
             cp.finish_rc(g, m, nd, d, 6, etg, {==}, hb, r2, r3, {==})))))
    case Bk.Term.Lam{+q, +a}:
      +a2 = C.Canon.term(El.Term.subst(a, ts, 1n+d), 1n+d)
      +t2 = {Bk.Term.Lam{q, a2} : Bk.Term}
      +e1 = cp.nat_add_1(d)
      +eqq = cp.u32_is_eq_ok(Hp.Qn(m, nd), Mc.Img.quan(q), hq)
      +evq = Equal.trans(Bk.Quan, Hp.V.quan(Hp.Qn(m, nd)), Hp.V.quan(Mc.Img.quan(q)), q, Equal.cong(U32, Bk.Quan, z => Hp.V.quan(z), Hp.Qn(m, nd), Mc.Img.quan(q), eqq), cp.quan_of_img(q))
      cp.pair_case(
        {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), Nat.add(d, 1n)) == Some{C.Canon.term(El.Term.subst(a, ts, Nat.add(d, 1n)), Nat.add(d, 1n))} : Maybe<&2, Bk.Term>},
        {Hp.V.rc(g, m, Hp.Fd(2n, m, nd), Nat.add(d, 1n)) == True{} : Bool},
        {Hp.V.tm(1n+g, x, m, nd, d) == Some{t2} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hk2(a, {==}),
        e20 => r2 => (
          +e2 = {(%e1 : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), _) == Some{C.Canon.term(El.Term.subst(a, ts, _), _)} : Maybe<&2, Bk.Term>}; e20) : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), 1n+d) == Some{a2} : Maybe<&2, Bk.Term>}}
          +eb = {(%Equal.sym(Nat, U32.to_nat(Hp.Tg(m, nd)), 7n, Equal.cong(U32, Nat, U32.to_nat, Hp.Tg(m, nd), 7, etg)) :
            {Hp.V.build(_, x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)) == Some{t2} : Maybe<&2, Bk.Term>};
            (%Equal.sym(Bk.Quan, Hp.V.quan(Hp.Qn(m, nd)), q, evq) : {Hp.V.mk1(p => Bk.Term.Lam{_, p}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), 1n+d)) == Some{t2} : Maybe<&2, Bk.Term>};
            (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), 1n+d), Some{a2}, e2) : {Hp.V.mk1(p => Bk.Term.Lam{q, p}, _) == Some{t2} : Maybe<&2, Bk.Term>}; {==}))) :
            {Hp.V.build(U32.to_nat(Hp.Tg(m, nd)), x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)) == Some{t2} : Maybe<&2, Bk.Term>}}
          +hd = {(%etg : {Hp.Fl(m, nd, Mc.F.data()) == Bool.pick(Bool, U32.is_eq(_, Mc.T.tup()), Hp.Fl(m, Hp.Fd(3n, m, nd), Mc.F.data()) && (Hp.Fl(m, Hp.Fd(2n, m, nd), Mc.F.data()) || U32.is_zero(Hp.Qn(m, nd))), False{}) : Bool}; hdat) : {Hp.Fl(m, nd, Mc.F.data()) == False{} : Bool}}
          +hchk = cp.finish_chk(x, m, nd, d, t2, hb, hd, hv, hq, {==}, (%Equal.sym(U32, Hp.Tg(m, nd), 7, etg) : {U32.is_zero(_) == False{} : Bool}; {==}), hfv, hs)
          (cp.vkeep_intro(U32.is_zero(nd), Hp.V.build(U32.to_nat(Hp.Tg(m, nd)), x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)), x, m, nd, d, t2, hnz, eb, hchk),
           cp.finish_rc(g, m, nd, d, 7, etg, {==}, hb, r2, {==}, {==}))))
    case Bk.Term.App{+q, +a, +b}:
      +a2 = C.Canon.term(El.Term.subst(a, ts, d), d)
      +b2 = C.Canon.term(El.Term.subst(b, ts, d), d)
      +t2 = {Bk.Term.App{q, a2, b2} : Bk.Term}
      +ez = N.add_zero(d)
      +eqq = cp.u32_is_eq_ok(Hp.Qn(m, nd), Mc.Img.quan(q), hq)
      +evq = Equal.trans(Bk.Quan, Hp.V.quan(Hp.Qn(m, nd)), Hp.V.quan(Mc.Img.quan(q)), q, Equal.cong(U32, Bk.Quan, z => Hp.V.quan(z), Hp.Qn(m, nd), Mc.Img.quan(q), eqq), cp.quan_of_img(q))
      cp.pair_case(
        {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), Nat.add(d, 0n)) == Some{C.Canon.term(El.Term.subst(a, ts, Nat.add(d, 0n)), Nat.add(d, 0n))} : Maybe<&2, Bk.Term>},
        {Hp.V.rc(g, m, Hp.Fd(2n, m, nd), Nat.add(d, 0n)) == True{} : Bool},
        {Hp.V.tm(1n+g, x, m, nd, d) == Some{t2} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hk2(a, {==}),
        e20 => r2 => cp.pair_case(
          {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), Nat.add(d, 0n)) == Some{C.Canon.term(El.Term.subst(b, ts, Nat.add(d, 0n)), Nat.add(d, 0n))} : Maybe<&2, Bk.Term>},
          {Hp.V.rc(g, m, Hp.Fd(3n, m, nd), Nat.add(d, 0n)) == True{} : Bool},
          {Hp.V.tm(1n+g, x, m, nd, d) == Some{t2} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hk3(b, {==}),
          e30 => r3 => (
            +e2 = {(%ez : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), _) == Some{C.Canon.term(El.Term.subst(a, ts, _), _)} : Maybe<&2, Bk.Term>}; e20) : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), d) == Some{a2} : Maybe<&2, Bk.Term>}}
            +e3 = {(%ez : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), _) == Some{C.Canon.term(El.Term.subst(b, ts, _), _)} : Maybe<&2, Bk.Term>}; e30) : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), d) == Some{b2} : Maybe<&2, Bk.Term>}}
            +eb = {(%Equal.sym(Nat, U32.to_nat(Hp.Tg(m, nd)), 8n, Equal.cong(U32, Nat, U32.to_nat, Hp.Tg(m, nd), 8, etg)) :
              {Hp.V.build(_, x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)) == Some{t2} : Maybe<&2, Bk.Term>};
              (%Equal.sym(Bk.Quan, Hp.V.quan(Hp.Qn(m, nd)), q, evq) : {Hp.V.mk2(p => r => Bk.Term.App{_, p, r}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), d), Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), d)) == Some{t2} : Maybe<&2, Bk.Term>};
              (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), d), Some{a2}, e2) : {Hp.V.mk2(p => r => Bk.Term.App{q, p, r}, _, Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), d)) == Some{t2} : Maybe<&2, Bk.Term>};
              (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), d), Some{b2}, e3) : {Hp.V.mk2(p => r => Bk.Term.App{q, p, r}, Some{a2}, _) == Some{t2} : Maybe<&2, Bk.Term>}; {==})))) :
              {Hp.V.build(U32.to_nat(Hp.Tg(m, nd)), x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)) == Some{t2} : Maybe<&2, Bk.Term>}}
            +hd = {(%etg : {Hp.Fl(m, nd, Mc.F.data()) == Bool.pick(Bool, U32.is_eq(_, Mc.T.tup()), Hp.Fl(m, Hp.Fd(3n, m, nd), Mc.F.data()) && (Hp.Fl(m, Hp.Fd(2n, m, nd), Mc.F.data()) || U32.is_zero(Hp.Qn(m, nd))), False{}) : Bool}; hdat) : {Hp.Fl(m, nd, Mc.F.data()) == False{} : Bool}}
            +hchk = cp.finish_chk(x, m, nd, d, t2, hb, hd, hv, hq, {==}, (%Equal.sym(U32, Hp.Tg(m, nd), 8, etg) : {U32.is_zero(_) == False{} : Bool}; {==}), hfv, hs)
            (cp.vkeep_intro(U32.is_zero(nd), Hp.V.build(U32.to_nat(Hp.Tg(m, nd)), x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)), x, m, nd, d, t2, hnz, eb, hchk),
             cp.finish_rc(g, m, nd, d, 8, etg, {==}, hb, r2, r3, {==})))))
    case Bk.Term.Sig{+q, +a, +b}:
      +a2 = C.Canon.term(El.Term.subst(a, ts, d), d)
      +b2 = C.Canon.term(El.Term.subst(b, ts, 1n+d), 1n+d)
      +t2 = {Bk.Term.Sig{q, a2, b2} : Bk.Term}
      +ez = N.add_zero(d)
      +e1 = cp.nat_add_1(d)
      +eqq = cp.u32_is_eq_ok(Hp.Qn(m, nd), Mc.Img.quan(q), hq)
      +evq = Equal.trans(Bk.Quan, Hp.V.quan(Hp.Qn(m, nd)), Hp.V.quan(Mc.Img.quan(q)), q, Equal.cong(U32, Bk.Quan, z => Hp.V.quan(z), Hp.Qn(m, nd), Mc.Img.quan(q), eqq), cp.quan_of_img(q))
      cp.pair_case(
        {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), Nat.add(d, 0n)) == Some{C.Canon.term(El.Term.subst(a, ts, Nat.add(d, 0n)), Nat.add(d, 0n))} : Maybe<&2, Bk.Term>},
        {Hp.V.rc(g, m, Hp.Fd(2n, m, nd), Nat.add(d, 0n)) == True{} : Bool},
        {Hp.V.tm(1n+g, x, m, nd, d) == Some{t2} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hk2(a, {==}),
        e20 => r2 => cp.pair_case(
          {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), Nat.add(d, 1n)) == Some{C.Canon.term(El.Term.subst(b, ts, Nat.add(d, 1n)), Nat.add(d, 1n))} : Maybe<&2, Bk.Term>},
          {Hp.V.rc(g, m, Hp.Fd(3n, m, nd), Nat.add(d, 1n)) == True{} : Bool},
          {Hp.V.tm(1n+g, x, m, nd, d) == Some{t2} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hk3(b, {==}),
          e30 => r3 => (
            +e2 = {(%ez : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), _) == Some{C.Canon.term(El.Term.subst(a, ts, _), _)} : Maybe<&2, Bk.Term>}; e20) : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), d) == Some{a2} : Maybe<&2, Bk.Term>}}
            +e3 = {(%e1 : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), _) == Some{C.Canon.term(El.Term.subst(b, ts, _), _)} : Maybe<&2, Bk.Term>}; e30) : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), 1n+d) == Some{b2} : Maybe<&2, Bk.Term>}}
            +eb = {(%Equal.sym(Nat, U32.to_nat(Hp.Tg(m, nd)), 9n, Equal.cong(U32, Nat, U32.to_nat, Hp.Tg(m, nd), 9, etg)) :
              {Hp.V.build(_, x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)) == Some{t2} : Maybe<&2, Bk.Term>};
              (%Equal.sym(Bk.Quan, Hp.V.quan(Hp.Qn(m, nd)), q, evq) : {Hp.V.mk2(p => r => Bk.Term.Sig{_, p, r}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), d), Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), 1n+d)) == Some{t2} : Maybe<&2, Bk.Term>};
              (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), d), Some{a2}, e2) : {Hp.V.mk2(p => r => Bk.Term.Sig{q, p, r}, _, Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), 1n+d)) == Some{t2} : Maybe<&2, Bk.Term>};
              (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), 1n+d), Some{b2}, e3) : {Hp.V.mk2(p => r => Bk.Term.Sig{q, p, r}, Some{a2}, _) == Some{t2} : Maybe<&2, Bk.Term>}; {==})))) :
              {Hp.V.build(U32.to_nat(Hp.Tg(m, nd)), x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)) == Some{t2} : Maybe<&2, Bk.Term>}}
            +hd = {(%etg : {Hp.Fl(m, nd, Mc.F.data()) == Bool.pick(Bool, U32.is_eq(_, Mc.T.tup()), Hp.Fl(m, Hp.Fd(3n, m, nd), Mc.F.data()) && (Hp.Fl(m, Hp.Fd(2n, m, nd), Mc.F.data()) || U32.is_zero(Hp.Qn(m, nd))), False{}) : Bool}; hdat) : {Hp.Fl(m, nd, Mc.F.data()) == False{} : Bool}}
            +hchk = cp.finish_chk(x, m, nd, d, t2, hb, hd, hv, hq, {==}, (%Equal.sym(U32, Hp.Tg(m, nd), 9, etg) : {U32.is_zero(_) == False{} : Bool}; {==}), hfv, hs)
            (cp.vkeep_intro(U32.is_zero(nd), Hp.V.build(U32.to_nat(Hp.Tg(m, nd)), x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)), x, m, nd, d, t2, hnz, eb, hchk),
             cp.finish_rc(g, m, nd, d, 9, etg, {==}, hb, r2, r3, {==})))))
    case Bk.Term.Tup{+q, +a, +b}:
      +a2 = C.Canon.term(El.Term.subst(a, ts, d), d)
      +b2 = C.Canon.term(El.Term.subst(b, ts, d), d)
      +t2 = {Bk.Term.Tup{q, a2, b2} : Bk.Term}
      +ez = N.add_zero(d)
      +eqq = cp.u32_is_eq_ok(Hp.Qn(m, nd), Mc.Img.quan(q), hq)
      +evq = Equal.trans(Bk.Quan, Hp.V.quan(Hp.Qn(m, nd)), Hp.V.quan(Mc.Img.quan(q)), q, Equal.cong(U32, Bk.Quan, z => Hp.V.quan(z), Hp.Qn(m, nd), Mc.Img.quan(q), eqq), cp.quan_of_img(q))
      +eq0 = Equal.trans(Bool, U32.is_zero(Hp.Qn(m, nd)), U32.is_zero(Mc.Img.quan(q)), Bool.not(El.Quan.live(q)),
        Equal.cong(U32, Bool, U32.is_zero, Hp.Qn(m, nd), Mc.Img.quan(q), eqq), cp.quan_live_zero(q))
      cp.pair_case(
        {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), Nat.add(d, 0n)) == Some{C.Canon.term(El.Term.subst(a, ts, Nat.add(d, 0n)), Nat.add(d, 0n))} : Maybe<&2, Bk.Term>},
        {Hp.V.rc(g, m, Hp.Fd(2n, m, nd), Nat.add(d, 0n)) == True{} : Bool},
        {Hp.V.tm(1n+g, x, m, nd, d) == Some{t2} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hk2(a, {==}),
        e20 => r2 => cp.pair_case(
          {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), Nat.add(d, 0n)) == Some{C.Canon.term(El.Term.subst(b, ts, Nat.add(d, 0n)), Nat.add(d, 0n))} : Maybe<&2, Bk.Term>},
          {Hp.V.rc(g, m, Hp.Fd(3n, m, nd), Nat.add(d, 0n)) == True{} : Bool},
          {Hp.V.tm(1n+g, x, m, nd, d) == Some{t2} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hk3(b, {==}),
          e30 => r3 => (
            +e2 = {(%ez : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), _) == Some{C.Canon.term(El.Term.subst(a, ts, _), _)} : Maybe<&2, Bk.Term>}; e20) : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), d) == Some{a2} : Maybe<&2, Bk.Term>}}
            +e3 = {(%ez : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), _) == Some{C.Canon.term(El.Term.subst(b, ts, _), _)} : Maybe<&2, Bk.Term>}; e30) : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), d) == Some{b2} : Maybe<&2, Bk.Term>}}
            +da = cp.data_eq_of_tm(g, x, m, Hp.Fd(2n, m, nd), d, a2, e2)
            +db = cp.data_eq_of_tm(g, x, m, Hp.Fd(3n, m, nd), d, b2, e3)
            +hd0 = {(%etg : {Hp.Fl(m, nd, Mc.F.data()) == Bool.pick(Bool, U32.is_eq(_, Mc.T.tup()), Hp.Fl(m, Hp.Fd(3n, m, nd), Mc.F.data()) && (Hp.Fl(m, Hp.Fd(2n, m, nd), Mc.F.data()) || U32.is_zero(Hp.Qn(m, nd))), False{}) : Bool}; hdat) :
              {Hp.Fl(m, nd, Mc.F.data()) == Hp.Fl(m, Hp.Fd(3n, m, nd), Mc.F.data()) && (Hp.Fl(m, Hp.Fd(2n, m, nd), Mc.F.data()) || U32.is_zero(Hp.Qn(m, nd))) : Bool}}
            +hd1 = {(%db : {Hp.Fl(m, nd, Mc.F.data()) == _ && (El.Term.is_data(a2) || Bool.not(El.Quan.live(q))) : Bool};
              (%da : {Hp.Fl(m, nd, Mc.F.data()) == Hp.Fl(m, Hp.Fd(3n, m, nd), Mc.F.data()) && (_ || Bool.not(El.Quan.live(q))) : Bool};
              (%eq0 : {Hp.Fl(m, nd, Mc.F.data()) == Hp.Fl(m, Hp.Fd(3n, m, nd), Mc.F.data()) && (Hp.Fl(m, Hp.Fd(2n, m, nd), Mc.F.data()) || _) : Bool}; hd0))) :
              {Hp.Fl(m, nd, Mc.F.data()) == El.Term.is_data(b2) && (El.Term.is_data(a2) || Bool.not(El.Quan.live(q))) : Bool}}
            +hd = Equal.trans(Bool, Hp.Fl(m, nd, Mc.F.data()),
              El.Term.is_data(b2) && (El.Term.is_data(a2) || Bool.not(El.Quan.live(q))),
              (Bool.not(El.Quan.live(q)) || El.Term.is_data(a2)) && El.Term.is_data(b2), hd1,
              Equal.trans(Bool, El.Term.is_data(b2) && (El.Term.is_data(a2) || Bool.not(El.Quan.live(q))),
                (El.Term.is_data(a2) || Bool.not(El.Quan.live(q))) && El.Term.is_data(b2),
                (Bool.not(El.Quan.live(q)) || El.Term.is_data(a2)) && El.Term.is_data(b2),
                cp.bool_and_comm(El.Term.is_data(b2), El.Term.is_data(a2) || Bool.not(El.Quan.live(q))),
                Equal.cong(Bool, Bool, z => z && El.Term.is_data(b2),
                  El.Term.is_data(a2) || Bool.not(El.Quan.live(q)), Bool.not(El.Quan.live(q)) || El.Term.is_data(a2),
                  cp.bool_or_comm(El.Term.is_data(a2), Bool.not(El.Quan.live(q))))))
            +eb = {(%Equal.sym(Nat, U32.to_nat(Hp.Tg(m, nd)), 10n, Equal.cong(U32, Nat, U32.to_nat, Hp.Tg(m, nd), 10, etg)) :
              {Hp.V.build(_, x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)) == Some{t2} : Maybe<&2, Bk.Term>};
              (%Equal.sym(Bk.Quan, Hp.V.quan(Hp.Qn(m, nd)), q, evq) : {Hp.V.mk2(p => r => Bk.Term.Tup{_, p, r}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), d), Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), d)) == Some{t2} : Maybe<&2, Bk.Term>};
              (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), d), Some{a2}, e2) : {Hp.V.mk2(p => r => Bk.Term.Tup{q, p, r}, _, Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), d)) == Some{t2} : Maybe<&2, Bk.Term>};
              (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), d), Some{b2}, e3) : {Hp.V.mk2(p => r => Bk.Term.Tup{q, p, r}, Some{a2}, _) == Some{t2} : Maybe<&2, Bk.Term>}; {==})))) :
              {Hp.V.build(U32.to_nat(Hp.Tg(m, nd)), x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)) == Some{t2} : Maybe<&2, Bk.Term>}}
            +hchk = cp.finish_chk(x, m, nd, d, t2, hb, hd, hv, hq, {==}, (%Equal.sym(U32, Hp.Tg(m, nd), 10, etg) : {U32.is_zero(_) == False{} : Bool}; {==}), hfv, hs)
            (cp.vkeep_intro(U32.is_zero(nd), Hp.V.build(U32.to_nat(Hp.Tg(m, nd)), x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)), x, m, nd, d, t2, hnz, eb, hchk),
             cp.finish_rc(g, m, nd, d, 10, etg, {==}, hb, r2, r3, {==})))))
    case Bk.Term.Prj{+a}:
      +a2 = C.Canon.term(El.Term.subst(a, ts, d), d)
      +t2 = {Bk.Term.Prj{a2} : Bk.Term}
      +ez = N.add_zero(d)
      cp.pair_case(
        {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), Nat.add(d, 0n)) == Some{C.Canon.term(El.Term.subst(a, ts, Nat.add(d, 0n)), Nat.add(d, 0n))} : Maybe<&2, Bk.Term>},
        {Hp.V.rc(g, m, Hp.Fd(2n, m, nd), Nat.add(d, 0n)) == True{} : Bool},
        {Hp.V.tm(1n+g, x, m, nd, d) == Some{t2} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hk2(a, {==}),
        e20 => r2 => (
          +e2 = {(%ez : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), _) == Some{C.Canon.term(El.Term.subst(a, ts, _), _)} : Maybe<&2, Bk.Term>}; e20) : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), d) == Some{a2} : Maybe<&2, Bk.Term>}}
          +eb = {(%Equal.sym(Nat, U32.to_nat(Hp.Tg(m, nd)), 11n, Equal.cong(U32, Nat, U32.to_nat, Hp.Tg(m, nd), 11, etg)) :
            {Hp.V.build(_, x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)) == Some{t2} : Maybe<&2, Bk.Term>};
            (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), d), Some{a2}, e2) : {Hp.V.mk1(p => Bk.Term.Prj{p}, _) == Some{t2} : Maybe<&2, Bk.Term>}; {==})) :
            {Hp.V.build(U32.to_nat(Hp.Tg(m, nd)), x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)) == Some{t2} : Maybe<&2, Bk.Term>}}
          +hd = {(%etg : {Hp.Fl(m, nd, Mc.F.data()) == Bool.pick(Bool, U32.is_eq(_, Mc.T.tup()), Hp.Fl(m, Hp.Fd(3n, m, nd), Mc.F.data()) && (Hp.Fl(m, Hp.Fd(2n, m, nd), Mc.F.data()) || U32.is_zero(Hp.Qn(m, nd))), False{}) : Bool}; hdat) : {Hp.Fl(m, nd, Mc.F.data()) == False{} : Bool}}
          +hchk = cp.finish_chk(x, m, nd, d, t2, hb, hd, hv, {==}, {==}, (%Equal.sym(U32, Hp.Tg(m, nd), 11, etg) : {U32.is_zero(_) == False{} : Bool}; {==}), hfv, hs)
          (cp.vkeep_intro(U32.is_zero(nd), Hp.V.build(U32.to_nat(Hp.Tg(m, nd)), x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)), x, m, nd, d, t2, hnz, eb, hchk),
           cp.finish_rc(g, m, nd, d, 11, etg, {==}, hb, r2, {==}, {==}))))
    case Bk.Term.Mat{+k, +a, +b}:
      +a2 = C.Canon.term(El.Term.subst(a, ts, d), d)
      +b2 = C.Canon.term(El.Term.subst(b, ts, d), d)
      +t2 = {Bk.Term.Mat{k, a2, b2} : Bk.Term}
      +ez = N.add_zero(d)
      cp.pair_case(
        {Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, nd)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>},
        {U32.is_eq(Hp.Fd(2n, m, nd), Mc.Img.id(Hp.Cx.ks(x), k, 0)) == True{} : Bool},
        {Hp.V.tm(1n+g, x, m, nd, d) == Some{t2} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hmat,
        en => eid => cp.pair_case(
          {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), Nat.add(d, 0n)) == Some{C.Canon.term(El.Term.subst(a, ts, Nat.add(d, 0n)), Nat.add(d, 0n))} : Maybe<&2, Bk.Term>},
          {Hp.V.rc(g, m, Hp.Fd(3n, m, nd), Nat.add(d, 0n)) == True{} : Bool},
          {Hp.V.tm(1n+g, x, m, nd, d) == Some{t2} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hk3(a, {==}),
          e30 => r3 => cp.pair_case(
            {Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), Nat.add(d, 0n)) == Some{C.Canon.term(El.Term.subst(b, ts, Nat.add(d, 0n)), Nat.add(d, 0n))} : Maybe<&2, Bk.Term>},
            {Hp.V.rc(g, m, Hp.Fd(4n, m, nd), Nat.add(d, 0n)) == True{} : Bool},
            {Hp.V.tm(1n+g, x, m, nd, d) == Some{t2} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hk4(b, {==}),
            e40 => r4 => (
              +e3 = {(%ez : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), _) == Some{C.Canon.term(El.Term.subst(a, ts, _), _)} : Maybe<&2, Bk.Term>}; e30) : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), d) == Some{a2} : Maybe<&2, Bk.Term>}}
              +e4 = {(%ez : {Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), _) == Some{C.Canon.term(El.Term.subst(b, ts, _), _)} : Maybe<&2, Bk.Term>}; e40) : {Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), d) == Some{b2} : Maybe<&2, Bk.Term>}}
              +eb = {(%Equal.sym(Nat, U32.to_nat(Hp.Tg(m, nd)), 14n, Equal.cong(U32, Nat, U32.to_nat, Hp.Tg(m, nd), 14, etg)) :
                {Hp.V.build(_, x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)) == Some{t2} : Maybe<&2, Bk.Term>};
                (%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, nd)), Some{k}, en) : {Hp.V.mat(_, Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), d), Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), d)) == Some{t2} : Maybe<&2, Bk.Term>};
                (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), d), Some{a2}, e3) : {Hp.V.mat(Some{k}, _, Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), d)) == Some{t2} : Maybe<&2, Bk.Term>};
                (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), d), Some{b2}, e4) : {Hp.V.mat(Some{k}, Some{a2}, _) == Some{t2} : Maybe<&2, Bk.Term>}; {==})))) :
                {Hp.V.build(U32.to_nat(Hp.Tg(m, nd)), x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)) == Some{t2} : Maybe<&2, Bk.Term>}}
              +hd = {(%etg : {Hp.Fl(m, nd, Mc.F.data()) == Bool.pick(Bool, U32.is_eq(_, Mc.T.tup()), Hp.Fl(m, Hp.Fd(3n, m, nd), Mc.F.data()) && (Hp.Fl(m, Hp.Fd(2n, m, nd), Mc.F.data()) || U32.is_zero(Hp.Qn(m, nd))), False{}) : Bool}; hdat) : {Hp.Fl(m, nd, Mc.F.data()) == False{} : Bool}}
              +hchk = cp.finish_chk(x, m, nd, d, t2, hb, hd, hv, {==}, eid, (%Equal.sym(U32, Hp.Tg(m, nd), 14, etg) : {U32.is_zero(_) == False{} : Bool}; {==}), hfv, hs)
              (cp.vkeep_intro(U32.is_zero(nd), Hp.V.build(U32.to_nat(Hp.Tg(m, nd)), x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)), x, m, nd, d, t2, hnz, eb, hchk),
               cp.finish_rc(g, m, nd, d, 14, etg, {==}, hb, {==}, r3, r4))))))
    case Bk.Term.Eql{+a, +b, +c}:
      +a2 = C.Canon.term(El.Term.subst(a, ts, d), d)
      +b2 = C.Canon.term(El.Term.subst(b, ts, d), d)
      +c2 = C.Canon.term(El.Term.subst(c, ts, d), d)
      +t2 = {Bk.Term.Eql{a2, b2, c2} : Bk.Term}
      +ez = N.add_zero(d)
      cp.pair_case(
        {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), Nat.add(d, 0n)) == Some{C.Canon.term(El.Term.subst(a, ts, Nat.add(d, 0n)), Nat.add(d, 0n))} : Maybe<&2, Bk.Term>},
        {Hp.V.rc(g, m, Hp.Fd(2n, m, nd), Nat.add(d, 0n)) == True{} : Bool},
        {Hp.V.tm(1n+g, x, m, nd, d) == Some{t2} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hk2(a, {==}),
        e20 => r2 => cp.pair_case(
          {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), Nat.add(d, 0n)) == Some{C.Canon.term(El.Term.subst(b, ts, Nat.add(d, 0n)), Nat.add(d, 0n))} : Maybe<&2, Bk.Term>},
          {Hp.V.rc(g, m, Hp.Fd(3n, m, nd), Nat.add(d, 0n)) == True{} : Bool},
          {Hp.V.tm(1n+g, x, m, nd, d) == Some{t2} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hk3(b, {==}),
          e30 => r3 => cp.pair_case(
            {Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), Nat.add(d, 0n)) == Some{C.Canon.term(El.Term.subst(c, ts, Nat.add(d, 0n)), Nat.add(d, 0n))} : Maybe<&2, Bk.Term>},
            {Hp.V.rc(g, m, Hp.Fd(4n, m, nd), Nat.add(d, 0n)) == True{} : Bool},
            {Hp.V.tm(1n+g, x, m, nd, d) == Some{t2} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hk4(c, {==}),
            e40 => r4 => (
              +e2 = {(%ez : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), _) == Some{C.Canon.term(El.Term.subst(a, ts, _), _)} : Maybe<&2, Bk.Term>}; e20) : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), d) == Some{a2} : Maybe<&2, Bk.Term>}}
              +e3 = {(%ez : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), _) == Some{C.Canon.term(El.Term.subst(b, ts, _), _)} : Maybe<&2, Bk.Term>}; e30) : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), d) == Some{b2} : Maybe<&2, Bk.Term>}}
              +e4 = {(%ez : {Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), _) == Some{C.Canon.term(El.Term.subst(c, ts, _), _)} : Maybe<&2, Bk.Term>}; e40) : {Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), d) == Some{c2} : Maybe<&2, Bk.Term>}}
              +eb = {(%Equal.sym(Nat, U32.to_nat(Hp.Tg(m, nd)), 16n, Equal.cong(U32, Nat, U32.to_nat, Hp.Tg(m, nd), 16, etg)) :
                {Hp.V.build(_, x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)) == Some{t2} : Maybe<&2, Bk.Term>};
                (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), d), Some{a2}, e2) : {Hp.V.mk3(p => q => r => Bk.Term.Eql{p, q, r}, _, Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), d), Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), d)) == Some{t2} : Maybe<&2, Bk.Term>};
                (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), d), Some{b2}, e3) : {Hp.V.mk3(p => q => r => Bk.Term.Eql{p, q, r}, Some{a2}, _, Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), d)) == Some{t2} : Maybe<&2, Bk.Term>};
                (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), d), Some{c2}, e4) : {Hp.V.mk3(p => q => r => Bk.Term.Eql{p, q, r}, Some{a2}, Some{b2}, _) == Some{t2} : Maybe<&2, Bk.Term>}; {==})))) :
                {Hp.V.build(U32.to_nat(Hp.Tg(m, nd)), x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)) == Some{t2} : Maybe<&2, Bk.Term>}}
              +hd = {(%etg : {Hp.Fl(m, nd, Mc.F.data()) == Bool.pick(Bool, U32.is_eq(_, Mc.T.tup()), Hp.Fl(m, Hp.Fd(3n, m, nd), Mc.F.data()) && (Hp.Fl(m, Hp.Fd(2n, m, nd), Mc.F.data()) || U32.is_zero(Hp.Qn(m, nd))), False{}) : Bool}; hdat) : {Hp.Fl(m, nd, Mc.F.data()) == False{} : Bool}}
              +hchk = cp.finish_chk(x, m, nd, d, t2, hb, hd, hv, {==}, {==}, (%Equal.sym(U32, Hp.Tg(m, nd), 16, etg) : {U32.is_zero(_) == False{} : Bool}; {==}), hfv, hs)
              (cp.vkeep_intro(U32.is_zero(nd), Hp.V.build(U32.to_nat(Hp.Tg(m, nd)), x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)), x, m, nd, d, t2, hnz, eb, hchk),
               cp.finish_rc(g, m, nd, d, 16, etg, {==}, hb, r2, r3, r4))))))
    case Bk.Term.Rwt{+a, +b, +c}:
      +a2 = C.Canon.term(El.Term.subst(a, ts, d), d)
      +b2 = C.Canon.term(El.Term.subst(b, ts, 2n+d), 2n+d)
      +c2 = C.Canon.term(El.Term.subst(c, ts, d), d)
      +t2 = {Bk.Term.Rwt{a2, b2, c2} : Bk.Term}
      +ez = N.add_zero(d)
      +e2d = cp.nat_add_2(d)
      cp.pair_case(
        {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), Nat.add(d, 0n)) == Some{C.Canon.term(El.Term.subst(a, ts, Nat.add(d, 0n)), Nat.add(d, 0n))} : Maybe<&2, Bk.Term>},
        {Hp.V.rc(g, m, Hp.Fd(2n, m, nd), Nat.add(d, 0n)) == True{} : Bool},
        {Hp.V.tm(1n+g, x, m, nd, d) == Some{t2} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hk2(a, {==}),
        e20 => r2 => cp.pair_case(
          {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), Nat.add(d, 2n)) == Some{C.Canon.term(El.Term.subst(b, ts, Nat.add(d, 2n)), Nat.add(d, 2n))} : Maybe<&2, Bk.Term>},
          {Hp.V.rc(g, m, Hp.Fd(3n, m, nd), Nat.add(d, 2n)) == True{} : Bool},
          {Hp.V.tm(1n+g, x, m, nd, d) == Some{t2} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hk3(b, {==}),
          e30 => r3 => cp.pair_case(
            {Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), Nat.add(d, 0n)) == Some{C.Canon.term(El.Term.subst(c, ts, Nat.add(d, 0n)), Nat.add(d, 0n))} : Maybe<&2, Bk.Term>},
            {Hp.V.rc(g, m, Hp.Fd(4n, m, nd), Nat.add(d, 0n)) == True{} : Bool},
            {Hp.V.tm(1n+g, x, m, nd, d) == Some{t2} : Maybe<&2, Bk.Term>} & {Hp.V.rc(1n+g, m, nd, d) == True{} : Bool}, hk4(c, {==}),
            e40 => r4 => (
              +e2 = {(%ez : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), _) == Some{C.Canon.term(El.Term.subst(a, ts, _), _)} : Maybe<&2, Bk.Term>}; e20) : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), d) == Some{a2} : Maybe<&2, Bk.Term>}}
              +e3 = {(%e2d : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), _) == Some{C.Canon.term(El.Term.subst(b, ts, _), _)} : Maybe<&2, Bk.Term>}; e30) : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), 2n+d) == Some{b2} : Maybe<&2, Bk.Term>}}
              +e4 = {(%ez : {Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), _) == Some{C.Canon.term(El.Term.subst(c, ts, _), _)} : Maybe<&2, Bk.Term>}; e40) : {Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), d) == Some{c2} : Maybe<&2, Bk.Term>}}
              +eb = {(%Equal.sym(Nat, U32.to_nat(Hp.Tg(m, nd)), 18n, Equal.cong(U32, Nat, U32.to_nat, Hp.Tg(m, nd), 18, etg)) :
                {Hp.V.build(_, x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)) == Some{t2} : Maybe<&2, Bk.Term>};
                (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), d), Some{a2}, e2) : {Hp.V.mk3(p => q => r => Bk.Term.Rwt{p, q, r}, _, Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), 2n+d), Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), d)) == Some{t2} : Maybe<&2, Bk.Term>};
                (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), 2n+d), Some{b2}, e3) : {Hp.V.mk3(p => q => r => Bk.Term.Rwt{p, q, r}, Some{a2}, _, Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), d)) == Some{t2} : Maybe<&2, Bk.Term>};
                (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), d), Some{c2}, e4) : {Hp.V.mk3(p => q => r => Bk.Term.Rwt{p, q, r}, Some{a2}, Some{b2}, _) == Some{t2} : Maybe<&2, Bk.Term>}; {==})))) :
                {Hp.V.build(U32.to_nat(Hp.Tg(m, nd)), x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)) == Some{t2} : Maybe<&2, Bk.Term>}}
              +hd = {(%etg : {Hp.Fl(m, nd, Mc.F.data()) == Bool.pick(Bool, U32.is_eq(_, Mc.T.tup()), Hp.Fl(m, Hp.Fd(3n, m, nd), Mc.F.data()) && (Hp.Fl(m, Hp.Fd(2n, m, nd), Mc.F.data()) || U32.is_zero(Hp.Qn(m, nd))), False{}) : Bool}; hdat) : {Hp.Fl(m, nd, Mc.F.data()) == False{} : Bool}}
              +hchk = cp.finish_chk(x, m, nd, d, t2, hb, hd, hv, {==}, {==}, (%Equal.sym(U32, Hp.Tg(m, nd), 18, etg) : {U32.is_zero(_) == False{} : Bool}; {==}), hfv, hs)
              (cp.vkeep_intro(U32.is_zero(nd), Hp.V.build(U32.to_nat(Hp.Tg(m, nd)), x, m, nd, d, Hp.V.quan(Hp.Qn(m, nd)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nd), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nd), e)), x, m, nd, d, t2, hnz, eb, hchk),
               cp.finish_rc(g, m, nd, d, 18, etg, {==}, hb, r2, r3, r4))))))

# V.all.in helpers
def cp.all_in_app(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hx: {Hp.V.all.in(xs, x, st, L) == True{} : Bool}, +hy: {Hp.V.all.in(ys, x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(List.append(&2, U32, xs, ys), x, st, L) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L),
        K.bool.and_l(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L), hx),
        cp.all_in_app(rest, ys, x, st, L, K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L), hx), hy))

def cp.all_in_vapp(+b: U32, +xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  hx: @+hz: {U32.is_zero(b) == False{} : Bool} -> {Hp.V.all.in(xs, x, st, L) == True{} : Bool},
  +hy: {Hp.V.all.in(ys, x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.V.app(b, xs, ys), x, st, L) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {Hp.V.all.in(Hp.V.app(b, xs, ys), x, st, L) == True{} : Bool},
    hz => (%Equal.sym(Bool, U32.is_zero(b), True{}, hz) : {Hp.V.all.in(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), x, st, L) == True{} : Bool}; hy),
    hnz => (%Equal.sym(Bool, U32.is_zero(b), False{}, hnz) : {Hp.V.all.in(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), x, st, L) == True{} : Bool};
      cp.all_in_app(xs, ys, x, st, L, hx(hnz), hy)))

def cp.all_in_node(+g: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +nd: U32,
  +hin: {Hp.V.in(x, st, L, nd) == True{} : Bool},
  +hb: {Hp.Fl(Lg.St.cells(st), nd, Mc.F.build()) == False{} : Bool},
  h2: @+hz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(Lg.St.cells(st), nd)), 1)) == False{} : Bool} ->
    {Hp.V.all.in(Hp.V.cells(g, Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), nd)), x, st, L) == True{} : Bool},
  h3: @+hz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(Lg.St.cells(st), nd)), 2)) == False{} : Bool} ->
    {Hp.V.all.in(Hp.V.cells(g, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), nd)), x, st, L) == True{} : Bool},
  h4: @+hz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(Lg.St.cells(st), nd)), 4)) == False{} : Bool} ->
    {Hp.V.all.in(Hp.V.cells(g, Lg.St.cells(st), Hp.Fd(4n, Lg.St.cells(st), nd)), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.V.cells(1n+g, Lg.St.cells(st), nd), x, st, L) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +mk = Hp.V.mask(m, nd)
  +emk = cp.vmask_not_build(m, nd, hb)
  +s4 = Hp.V.app(U32.and(mk, 4), Hp.V.cells(g, m, Hp.Fd(4n, m, nd)), [])
  +s3 = Hp.V.app(U32.and(mk, 2), Hp.V.cells(g, m, Hp.Fd(3n, m, nd)), s4)
  +s2 = Hp.V.app(U32.and(mk, 1), Hp.V.cells(g, m, Hp.Fd(2n, m, nd)), s3)
  +a4 = cp.all_in_vapp(U32.and(mk, 4), Hp.V.cells(g, m, Hp.Fd(4n, m, nd)), [], x, st, L,
    hz => h4((%emk : {U32.is_zero(U32.and(_, 4)) == False{} : Bool}; hz)), {==})
  +a3 = cp.all_in_vapp(U32.and(mk, 2), Hp.V.cells(g, m, Hp.Fd(3n, m, nd)), s4, x, st, L,
    hz => h3((%emk : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; hz)), a4)
  +a2 = cp.all_in_vapp(U32.and(mk, 1), Hp.V.cells(g, m, Hp.Fd(2n, m, nd)), s3, x, st, L,
    hz => h2((%emk : {U32.is_zero(U32.and(_, 1)) == False{} : Bool}; hz)), a3)
  K.bool.and_i(Hp.V.in(x, st, L, nd), Hp.V.all.in(s2, x, st, L), hin, a2)

# Range [s .. s+n-1] for fuel normalization via cp.tm_fuel_nodup / cp.rc_fuel_nodup
def cp.range_u32(n: Nat, +s: U32) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+k:
      Con{s, cp.range_u32(k, U32.inc(s))}

def cp.range_len(n: Nat, +s: U32) -> {List.length(&2, U32, cp.range_u32(n, s)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, cp.range_u32(k, U32.inc(s))), k, cp.range_len(k, U32.inc(s)))

def cp.range_mem_in(+n: Nat, +s: U32, +u: U32, +lim: U32,
  +hlo: N.Le(U32.to_nat(s), U32.to_nat(u)),
  +hhi: N.Le(1n+U32.to_nat(u), Nat.add(U32.to_nat(s), n)),
  +hb: N.Le(Nat.add(U32.to_nat(s), n), U32.to_nat(lim))) ->
  {K.Mem(cp.range_u32(n, s), u) == True{} : Bool}:
  match n:
    case 0n:
      +h1 = N.le_rw_r(1n+U32.to_nat(u), Nat.add(U32.to_nat(s), 0n), U32.to_nat(s), N.add_zero(U32.to_nat(s)), hhi)
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(U32.to_nat(u), N.le_trans(1n+U32.to_nat(u), U32.to_nat(s), U32.to_nat(u), h1, hlo)))
    case 1n++k:
      +hsb = N.le_trans(1n+U32.to_nat(s), Nat.add(U32.to_nat(s), 1n+k), U32.to_nat(lim),
        N.le_rw_l(Nat.add(U32.to_nat(s), 1n), 1n+U32.to_nat(s), Nat.add(U32.to_nat(s), 1n+k), cp.nat_add_1(U32.to_nat(s)),
          cp.nat_le_add_both(U32.to_nat(s), U32.to_nat(s), 1n, 1n+k, N.le_refl(U32.to_nat(s)), N.le_zero(k))), hb)
      +einc = HpV.view.u32.inc_exact(s, lim, cp.u32_lt_of_nat(s, lim, hsb))
      K.bool.case(U32.is_eq(s, u), {U32.is_eq(s, u) || K.Mem(cp.range_u32(k, U32.inc(s)), u) == True{} : Bool},
        he => K.bool.or_l(U32.is_eq(s, u), K.Mem(cp.range_u32(k, U32.inc(s)), u), he),
        hne => (
          +hlt = K.bool.case(U32.is_lt(s, u), {U32.is_lt(s, u) == True{} : Bool}, ht => ht, hf => (
            +hle = HpV.view.u32.not_lt_le(s, u, hf)
            +eeq = cp.nat_le_antisym(U32.to_nat(s), U32.to_nat(u), hlo, hle)
            K.bool.tf2({U32.is_lt(s, u) == True{} : Bool}, U32.is_eq(s, u), cp.u32_eq_of_nat(s, u, eeq), hne)))
          +hlo2 = N.le_rw_l(1n+U32.to_nat(s), U32.to_nat(U32.inc(s)), U32.to_nat(u), Equal.sym(Nat, U32.to_nat(U32.inc(s)), 1n+U32.to_nat(s), einc), cp.u32_lt_to_nat(s, u, hlt))
          +eadd = Equal.trans(Nat, Nat.add(U32.to_nat(s), 1n+k), 1n+Nat.add(U32.to_nat(s), k), Nat.add(U32.to_nat(U32.inc(s)), k),
            N.add_succ_r(U32.to_nat(s), k), Equal.cong(Nat, Nat, z => Nat.add(z, k), 1n+U32.to_nat(s), U32.to_nat(U32.inc(s)), Equal.sym(Nat, U32.to_nat(U32.inc(s)), 1n+U32.to_nat(s), einc)))
          +hhi2 = N.le_rw_r(1n+U32.to_nat(u), Nat.add(U32.to_nat(s), 1n+k), Nat.add(U32.to_nat(U32.inc(s)), k), eadd, hhi)
          +hb2 = N.le_rw_l(Nat.add(U32.to_nat(s), 1n+k), Nat.add(U32.to_nat(U32.inc(s)), k), U32.to_nat(lim), eadd, hb)
          K.bool.or_r(U32.is_eq(s, u), K.Mem(cp.range_u32(k, U32.inc(s)), u), cp.range_mem_in(k, U32.inc(s), u, lim, hlo2, hhi2, hb2))))

def cp.range_mem_lt(+n: Nat, +s: U32, +u: U32, +lim: U32,
  +hlt: N.Le(1n+U32.to_nat(u), U32.to_nat(s)),
  +hb: N.Le(Nat.add(U32.to_nat(s), n), U32.to_nat(lim))) ->
  {K.Mem(cp.range_u32(n, s), u) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++k:
      +hsb = N.le_trans(1n+U32.to_nat(s), Nat.add(U32.to_nat(s), 1n+k), U32.to_nat(lim),
        N.le_rw_l(Nat.add(U32.to_nat(s), 1n), 1n+U32.to_nat(s), Nat.add(U32.to_nat(s), 1n+k), cp.nat_add_1(U32.to_nat(s)),
          cp.nat_le_add_both(U32.to_nat(s), U32.to_nat(s), 1n, 1n+k, N.le_refl(U32.to_nat(s)), N.le_zero(k))), hb)
      +einc = HpV.view.u32.inc_exact(s, lim, cp.u32_lt_of_nat(s, lim, hsb))
      +hne = K.bool.case(U32.is_eq(s, u), {U32.is_eq(s, u) == False{} : Bool},
        ht => Empty.absurd({U32.is_eq(s, u) == False{} : Bool}, N.not_succ_le(U32.to_nat(u), N.le_rw_r(1n+U32.to_nat(u), U32.to_nat(s), U32.to_nat(u), cp.u32_eq_to_nat(s, u, ht), hlt))),
        hf => hf)
      +hlt2 = N.le_rw_r(1n+U32.to_nat(u), 1n+U32.to_nat(s), U32.to_nat(U32.inc(s)), Equal.sym(Nat, U32.to_nat(U32.inc(s)), 1n+U32.to_nat(s), einc), N.le_succ(1n+U32.to_nat(u), U32.to_nat(s), hlt))
      +eadd = Equal.trans(Nat, Nat.add(U32.to_nat(s), 1n+k), 1n+Nat.add(U32.to_nat(s), k), Nat.add(U32.to_nat(U32.inc(s)), k),
        N.add_succ_r(U32.to_nat(s), k), Equal.cong(Nat, Nat, z => Nat.add(z, k), 1n+U32.to_nat(s), U32.to_nat(U32.inc(s)), Equal.sym(Nat, U32.to_nat(U32.inc(s)), 1n+U32.to_nat(s), einc)))
      +hb2 = N.le_rw_l(Nat.add(U32.to_nat(s), 1n+k), Nat.add(U32.to_nat(U32.inc(s)), k), U32.to_nat(lim), eadd, hb)
      K.bool.or_f(U32.is_eq(s, u), K.Mem(cp.range_u32(k, U32.inc(s)), u), hne, cp.range_mem_lt(k, U32.inc(s), u, lim, hlt2, hb2))

def cp.range_mem_ge(+n: Nat, +s: U32, +u: U32, +lim: U32,
  +hge: N.Le(Nat.add(U32.to_nat(s), n), U32.to_nat(u)),
  +hb: N.Le(Nat.add(U32.to_nat(s), n), U32.to_nat(lim))) ->
  {K.Mem(cp.range_u32(n, s), u) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++k:
      +hsb = N.le_trans(1n+U32.to_nat(s), Nat.add(U32.to_nat(s), 1n+k), U32.to_nat(lim),
        N.le_rw_l(Nat.add(U32.to_nat(s), 1n), 1n+U32.to_nat(s), Nat.add(U32.to_nat(s), 1n+k), cp.nat_add_1(U32.to_nat(s)),
          cp.nat_le_add_both(U32.to_nat(s), U32.to_nat(s), 1n, 1n+k, N.le_refl(U32.to_nat(s)), N.le_zero(k))), hb)
      +einc = HpV.view.u32.inc_exact(s, lim, cp.u32_lt_of_nat(s, lim, hsb))
      +hslt = N.le_trans(1n+U32.to_nat(s), Nat.add(U32.to_nat(s), 1n+k), U32.to_nat(u),
        N.le_rw_l(Nat.add(U32.to_nat(s), 1n), 1n+U32.to_nat(s), Nat.add(U32.to_nat(s), 1n+k), cp.nat_add_1(U32.to_nat(s)),
          cp.nat_le_add_both(U32.to_nat(s), U32.to_nat(s), 1n, 1n+k, N.le_refl(U32.to_nat(s)), N.le_zero(k))), hge)
      +hne = K.bool.case(U32.is_eq(s, u), {U32.is_eq(s, u) == False{} : Bool},
        ht => Empty.absurd({U32.is_eq(s, u) == False{} : Bool}, N.not_succ_le(U32.to_nat(s), N.le_rw_r(1n+U32.to_nat(s), U32.to_nat(u), U32.to_nat(s), Equal.sym(Nat, U32.to_nat(s), U32.to_nat(u), cp.u32_eq_to_nat(s, u, ht)), hslt))),
        hf => hf)
      +eadd = Equal.trans(Nat, Nat.add(U32.to_nat(s), 1n+k), 1n+Nat.add(U32.to_nat(s), k), Nat.add(U32.to_nat(U32.inc(s)), k),
        N.add_succ_r(U32.to_nat(s), k), Equal.cong(Nat, Nat, z => Nat.add(z, k), 1n+U32.to_nat(s), U32.to_nat(U32.inc(s)), Equal.sym(Nat, U32.to_nat(U32.inc(s)), 1n+U32.to_nat(s), einc)))
      +hge2 = N.le_rw_l(Nat.add(U32.to_nat(s), 1n+k), Nat.add(U32.to_nat(U32.inc(s)), k), U32.to_nat(u), eadd, hge)
      +hb2 = N.le_rw_l(Nat.add(U32.to_nat(s), 1n+k), Nat.add(U32.to_nat(U32.inc(s)), k), U32.to_nat(lim), eadd, hb)
      K.bool.or_f(U32.is_eq(s, u), K.Mem(cp.range_u32(k, U32.inc(s)), u), hne, cp.range_mem_ge(k, U32.inc(s), u, lim, hge2, hb2))

def cp.range_nodup(+n: Nat, +s: U32, +lim: U32, +hb: N.Le(Nat.add(U32.to_nat(s), n), U32.to_nat(lim))) ->
  {Hp.V.nodup(cp.range_u32(n, s)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++k:
      +hsb = N.le_trans(1n+U32.to_nat(s), Nat.add(U32.to_nat(s), 1n+k), U32.to_nat(lim),
        N.le_rw_l(Nat.add(U32.to_nat(s), 1n), 1n+U32.to_nat(s), Nat.add(U32.to_nat(s), 1n+k), cp.nat_add_1(U32.to_nat(s)),
          cp.nat_le_add_both(U32.to_nat(s), U32.to_nat(s), 1n, 1n+k, N.le_refl(U32.to_nat(s)), N.le_zero(k))), hb)
      +einc = HpV.view.u32.inc_exact(s, lim, cp.u32_lt_of_nat(s, lim, hsb))
      +eadd = Equal.trans(Nat, Nat.add(U32.to_nat(s), 1n+k), 1n+Nat.add(U32.to_nat(s), k), Nat.add(U32.to_nat(U32.inc(s)), k),
        N.add_succ_r(U32.to_nat(s), k), Equal.cong(Nat, Nat, z => Nat.add(z, k), 1n+U32.to_nat(s), U32.to_nat(U32.inc(s)), Equal.sym(Nat, U32.to_nat(U32.inc(s)), 1n+U32.to_nat(s), einc)))
      +hb2 = N.le_rw_l(Nat.add(U32.to_nat(s), 1n+k), Nat.add(U32.to_nat(U32.inc(s)), k), U32.to_nat(lim), eadd, hb)
      +hlt = N.le_rw_r(1n+U32.to_nat(s), 1n+U32.to_nat(s), U32.to_nat(U32.inc(s)), Equal.sym(Nat, U32.to_nat(U32.inc(s)), 1n+U32.to_nat(s), einc), N.le_refl(1n+U32.to_nat(s)))
      K.bool.and_i(Bool.not(K.Mem(cp.range_u32(k, U32.inc(s)), s)), Hp.V.nodup(cp.range_u32(k, U32.inc(s))),
        K.bool.not_f(K.Mem(cp.range_u32(k, U32.inc(s)), s), cp.range_mem_lt(k, U32.inc(s), s, lim, hlt, hb2)),
        cp.range_nodup(k, U32.inc(s), lim, hb2))

def cp.mem_app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +v: U32, +h: {K.Mem(xs, v) == True{} : Bool}) ->
  {K.Mem(List.append(&2, U32, xs, ys), v) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({K.Mem(ys, v) == True{} : Bool}, h)
    case Con{+a, +rest}:
      cp.or_elim(U32.is_eq(a, v), K.Mem(rest, v), {U32.is_eq(a, v) || K.Mem(List.append(&2, U32, rest, ys), v) == True{} : Bool}, h,
        ha => K.bool.or_l(U32.is_eq(a, v), K.Mem(List.append(&2, U32, rest, ys), v), ha),
        hr => K.bool.or_r(U32.is_eq(a, v), K.Mem(List.append(&2, U32, rest, ys), v), cp.mem_app_l(rest, ys, v, hr)))

def cp.mem_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +v: U32, +h: {K.Mem(ys, v) == True{} : Bool}) ->
  {K.Mem(List.append(&2, U32, xs, ys), v) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+a, +rest}:
      K.bool.or_r(U32.is_eq(a, v), K.Mem(List.append(&2, U32, rest, ys), v), cp.mem_app_r(rest, ys, v, h))

def cp.mem_app_f(xs: List<&2, U32>, +ys: List<&2, U32>, +v: U32,
  +hx: {K.Mem(xs, v) == False{} : Bool}, +hy: {K.Mem(ys, v) == False{} : Bool}) ->
  {K.Mem(List.append(&2, U32, xs, ys), v) == False{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+a, +rest}:
      K.bool.or_f(U32.is_eq(a, v), K.Mem(List.append(&2, U32, rest, ys), v),
        cp.or_fl(U32.is_eq(a, v), K.Mem(rest, v), hx),
        cp.mem_app_f(rest, ys, v, cp.or_fr(U32.is_eq(a, v), K.Mem(rest, v), hx), hy))

def cp.disj(xs: List<&2, U32>, +ys: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Bool.not(K.Mem(ys, x)) && cp.disj(rest, ys)

def cp.nodup_app(xs: List<&2, U32>, +ys: List<&2, U32>,
  +hx: {Hp.V.nodup(xs) == True{} : Bool}, +hy: {Hp.V.nodup(ys) == True{} : Bool},
  +hd: {cp.disj(xs, ys) == True{} : Bool}) ->
  {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+a, +rest}:
      +hnm = K.bool.not_t(K.Mem(rest, a), K.bool.and_l(Bool.not(K.Mem(rest, a)), Hp.V.nodup(rest), hx))
      +hdr = K.bool.and_r(Bool.not(K.Mem(rest, a)), Hp.V.nodup(rest), hx)
      +hny = K.bool.not_t(K.Mem(ys, a), K.bool.and_l(Bool.not(K.Mem(ys, a)), cp.disj(rest, ys), hd))
      +hd2 = K.bool.and_r(Bool.not(K.Mem(ys, a)), cp.disj(rest, ys), hd)
      K.bool.and_i(Bool.not(K.Mem(List.append(&2, U32, rest, ys), a)), Hp.V.nodup(List.append(&2, U32, rest, ys)),
        K.bool.not_f(K.Mem(List.append(&2, U32, rest, ys), a), cp.mem_app_f(rest, ys, a, hnm, hny)),
        cp.nodup_app(rest, ys, hdr, hy, hd2))

def cp.len_app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) ->
  {List.length(&2, A, List.append(&2, A, xs, ys)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, A, List.append(&2, A, rest, ys)),
        Nat.add(List.length(&2, A, rest), List.length(&2, A, ys)), cp.len_app(A, rest, ys))

def cp.nodup_app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +h: {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool}) ->
  {Hp.V.nodup(xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +h1 = K.bool.not_t(K.Mem(List.append(&2, U32, rest, ys), a), K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, rest, ys), a)), Hp.V.nodup(List.append(&2, U32, rest, ys)), h))
      +h2 = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, ys), a)), Hp.V.nodup(List.append(&2, U32, rest, ys)), h)
      +hnm = K.bool.case(K.Mem(rest, a), {Bool.not(K.Mem(rest, a)) == True{} : Bool},
        ht => K.bool.tf2({Bool.not(K.Mem(rest, a)) == True{} : Bool}, K.Mem(List.append(&2, U32, rest, ys), a), cp.mem_app_l(rest, ys, a, ht), h1),
        hf => K.bool.not_f(K.Mem(rest, a), hf))
      K.bool.and_i(Bool.not(K.Mem(rest, a)), Hp.V.nodup(rest), hnm, cp.nodup_app_l(rest, ys, h2))

def cp.all_own_app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State,
  +h: {Hp.V.all.own(List.append(&2, U32, xs, ys), x, st) == True{} : Bool}) ->
  {Hp.V.all.own(xs, x, st) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      K.bool.and_i(Hp.V.own(x, st, a), Hp.V.all.own(rest, x, st),
        K.bool.and_l(Hp.V.own(x, st, a), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st), h),
        cp.all_own_app_l(rest, ys, x, st, K.bool.and_r(Hp.V.own(x, st, a), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st), h)))

def cp.all_own_mem(xs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +u: U32,
  +ho: {Hp.V.all.own(xs, x, st) == True{} : Bool}, +hm: {K.Mem(xs, u) == True{} : Bool}) ->
  {Hp.V.own(x, st, u) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({Hp.V.own(x, st, u) == True{} : Bool}, hm)
    case Con{+a, +rest}:
      +ha = K.bool.and_l(Hp.V.own(x, st, a), Hp.V.all.own(rest, x, st), ho)
      +hr = K.bool.and_r(Hp.V.own(x, st, a), Hp.V.all.own(rest, x, st), ho)
      cp.or_elim(U32.is_eq(a, u), K.Mem(rest, u), {Hp.V.own(x, st, u) == True{} : Bool}, hm,
        he => (%cp.u32_is_eq_ok(a, u, he) : {Hp.V.own(x, st, _) == True{} : Bool}; ha),
        hmr => cp.all_own_mem(rest, x, st, u, hr, hmr))

def cp.part_info(r: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hp: {Hp.Part.of(r, x, st, L) == True{} : Bool}) ->
  {Hp.V.nodup(L) == True{} : Bool} &
  ({Hp.V.all.own(L, x, st) == True{} : Bool} &
   {Nat.is_le(List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}):
  match r:
    case None{}:
      K.bool.ff({Hp.V.nodup(L) == True{} : Bool} & ({Hp.V.all.own(L, x, st) == True{} : Bool} &
        {Nat.is_le(List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}), hp)
    case Some{+F}:
      +all = List.append(&2, U32, L, F)
      +h12 = K.bool.and_l(Hp.V.nodup(all) && Hp.V.all.own(all, x, st),
        Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp)
      +h3 = K.bool.and_r(Hp.V.nodup(all) && Hp.V.all.own(all, x, st),
        Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp)
      +hnd = cp.nodup_app_l(L, F, K.bool.and_l(Hp.V.nodup(all), Hp.V.all.own(all, x, st), h12))
      +ho = cp.all_own_app_l(L, F, x, st, K.bool.and_r(Hp.V.nodup(all), Hp.V.all.own(all, x, st), h12))
      +elen = Equal.trans(Nat, Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)),
        List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
        Equal.sym(Nat, List.length(&2, U32, all), Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)), cp.len_app(U32, L, F)),
        K.nat.is_eq_ok(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), h3))
      +hle = cp.fromT(Nat.is_le(List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))),
        N.le_rw_r(List.length(&2, U32, L), Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)),
          Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), elen,
          N.le_rw_l(Nat.add(List.length(&2, U32, L), 0n), List.length(&2, U32, L),
            Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)), N.add_zero(List.length(&2, U32, L)),
            cp.nat_le_add_both(List.length(&2, U32, L), List.length(&2, U32, L), 0n, List.length(&2, U32, F),
              N.le_refl(List.length(&2, U32, L)), N.le_zero(List.length(&2, U32, F))))))
      (hnd, (ho, hle))

def cp.fix_bounds(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool} &
  ({U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool} &
   {U32.is_le(Lg.St.next(st), 214748364) == True{} : Bool}):
  +p9 = K.bool.and_l(
    Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)),
    U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), hf)
  +p8 = K.bool.and_l(
    Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)), Hp.V.no_out(Lg.St.out(st)), p9)
  +p7 = K.bool.and_l(
    Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), U32.is_zero(Lg.St.outn(st)), p8)
  +p6 = K.bool.and_l(
    Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364),
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), p7)
  +h6 = K.bool.and_r(
    Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_le(Lg.St.next(st), 214748364), p6)
  +p5 = K.bool.and_l(
    Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_le(Lg.St.next(st), 214748364), p6)
  +h5 = K.bool.and_r(
    Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), p5)
  +p4 = K.bool.and_l(
    Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), p5)
  +h4 = K.bool.and_r(
    Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)),
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), p4)
  (h4, (h5, h6))

def cp.all_in_sub_S(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +lim: U32,
  +him: N.Le(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(lim)),
  +ha: {Hp.V.all.in(cs, x, st, L) == True{} : Bool}) ->
  {R.Live.sub(cs, List.append(&2, U32, L, cp.range_u32(U32.to_nat(Hp.Cx.im(x)), 1))) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      +hu = K.bool.and_l(Hp.V.in(x, st, L, u), Hp.V.all.in(rest, x, st, L), ha)
      +hr = K.bool.and_r(Hp.V.in(x, st, L, u), Hp.V.all.in(rest, x, st, L), ha)
      +R = cp.range_u32(U32.to_nat(Hp.Cx.im(x)), 1)
      +hm = cp.or_elim(K.Mem(L, u), Hp.V.img(x, Lg.St.cells(st), u), {K.Mem(List.append(&2, U32, L, R), u) == True{} : Bool}, hu,
        hl => cp.mem_app_l(L, R, u, hl),
        hg => (
          +h12 = K.bool.and_l(Bool.not(U32.is_zero(u)) && U32.is_le(u, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), u, Mc.F.static()), hg)
          +hnz = K.bool.not_t(U32.is_zero(u), K.bool.and_l(Bool.not(U32.is_zero(u)), U32.is_le(u, Hp.Cx.im(x)), h12))
          +hle = cp.u32_le_to_nat(u, Hp.Cx.im(x), K.bool.and_r(Bool.not(U32.is_zero(u)), U32.is_le(u, Hp.Cx.im(x)), h12))
          +hlo = cp.u32_lt_to_nat(0, u, K.bool.case(U32.is_lt(0, u), {U32.is_lt(0, u) == True{} : Bool}, ht => ht, hf => (
            +hz = cp.nat_le_zero_eq(U32.to_nat(u), HpV.view.u32.not_lt_le(0, u, hf))
            K.bool.tf2({U32.is_lt(0, u) == True{} : Bool}, U32.is_zero(u), cp.u32_eq_of_nat(u, 0, hz), hnz))))
          cp.mem_app_r(L, R, u, cp.range_mem_in(U32.to_nat(Hp.Cx.im(x)), 1, u, lim, hlo, hle, him))))
      K.bool.and_i(K.Mem(List.append(&2, U32, L, R), u), R.Live.sub(rest, List.append(&2, U32, L, R)), hm, cp.all_in_sub_S(rest, x, st, L, lim, him, hr))

def cp.disj_own_range(xs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State,
  +h1im_fi: N.Le(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x))),
  +him_nx: N.Le(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Lg.St.next(st))),
  +ho: {Hp.V.all.own(xs, x, st) == True{} : Bool}) ->
  {cp.disj(xs, cp.range_u32(U32.to_nat(Hp.Cx.im(x)), 1)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      +hu = K.bool.and_l(Hp.V.own(x, st, u), Hp.V.all.own(rest, x, st), ho)
      +hr = K.bool.and_r(Hp.V.own(x, st, u), Hp.V.all.own(rest, x, st), ho)
      +hfiu = cp.u32_le_to_nat(Hp.Cx.fi(x), u, K.bool.and_l(U32.is_le(Hp.Cx.fi(x), u), U32.is_lt(u, Lg.St.next(st)), hu))
      +hnm = cp.range_mem_ge(U32.to_nat(Hp.Cx.im(x)), 1, u, Lg.St.next(st),
        N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(u), h1im_fi, hfiu), him_nx)
      K.bool.and_i(Bool.not(K.Mem(cp.range_u32(U32.to_nat(Hp.Cx.im(x)), 1), u)),
        cp.disj(rest, cp.range_u32(U32.to_nat(Hp.Cx.im(x)), 1)),
        K.bool.not_f(K.Mem(cp.range_u32(U32.to_nat(Hp.Cx.im(x)), 1), u), hnm),
        cp.disj_own_range(rest, x, st, h1im_fi, him_nx, hr))

def cp.pair_t(-A: Data, -B: Type, -G: Type, p: A & B, f: @+a: A -> B -> G) -> G:
  match p:
    case (a, b):
      f(a, b)

# Normalize ANY ghost fuel g for V.tm, V.rc, and V.all.in to state fuel Lg.St.next(st)
def cp.to_at_rc(+g: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +d: Nat, +t: Bk.Term,
  +hrm: {Hp.Room(x, st, L) == True{} : Bool},
  +etm: {Hp.V.tm(g, x, Lg.St.cells(st), c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hrc: {Hp.V.rc(g, Lg.St.cells(st), c, d) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells(g, Lg.St.cells(st), c), x, st, L) == True{} : Bool}) ->
  {Hp.V.at(x, st, c, d) == Some{t} : Maybe<&2, Bk.Term>} &
  ({Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d) == True{} : Bool} &
   {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}):
  +m = Lg.St.cells(st)
  +nxu = Lg.St.next(st)
  +nx = U32.to_nat(nxu)
  +im = U32.to_nat(Hp.Cx.im(x))
  +fi = U32.to_nat(Hp.Cx.fi(x))
  +hpt = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hrm)
  +hfx = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hrm)
  cp.pair_t({Hp.V.nodup(L) == True{} : Bool},
    {Hp.V.all.own(L, x, st) == True{} : Bool} & {Nat.is_le(List.length(&2, U32, L), Nat.sub(nx, fi)) == True{} : Bool},
    {Hp.V.at(x, st, c, d) == Some{t} : Maybe<&2, Bk.Term>} &
    ({Hp.V.rc(nx, m, c, d) == True{} : Bool} & {Hp.V.all.in(Hp.V.cells(nx, m, c), x, st, L) == True{} : Bool}),
    cp.part_info(Hp.V.free(st), x, st, L, hpt),
    hndL => p2 => cp.pair_case({Hp.V.all.own(L, x, st) == True{} : Bool},
      {Nat.is_le(List.length(&2, U32, L), Nat.sub(nx, fi)) == True{} : Bool},
      {Hp.V.at(x, st, c, d) == Some{t} : Maybe<&2, Bk.Term>} &
      ({Hp.V.rc(nx, m, c, d) == True{} : Bool} & {Hp.V.all.in(Hp.V.cells(nx, m, c), x, st, L) == True{} : Bool}), p2,
      hoL => hlenL => cp.pair_t({U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
        {U32.is_le(Hp.Cx.fi(x), nxu) == True{} : Bool} & {U32.is_le(nxu, 214748364) == True{} : Bool},
        {Hp.V.at(x, st, c, d) == Some{t} : Maybe<&2, Bk.Term>} &
        ({Hp.V.rc(nx, m, c, d) == True{} : Bool} & {Hp.V.all.in(Hp.V.cells(nx, m, c), x, st, L) == True{} : Bool}),
        cp.fix_bounds(x, st, hfx),
        himfi => q2 => cp.pair_case({U32.is_le(Hp.Cx.fi(x), nxu) == True{} : Bool},
          {U32.is_le(nxu, 214748364) == True{} : Bool},
          {Hp.V.at(x, st, c, d) == Some{t} : Maybe<&2, Bk.Term>} &
          ({Hp.V.rc(nx, m, c, d) == True{} : Bool} & {Hp.V.all.in(Hp.V.cells(nx, m, c), x, st, L) == True{} : Bool}), q2,
          hfinx => _ => (
            +h1im_fi = cp.u32_lt_to_nat(Hp.Cx.im(x), Hp.Cx.fi(x), himfi)
            +hfi_nx = cp.u32_le_to_nat(Hp.Cx.fi(x), nxu, hfinx)
            +him_nx = N.le_trans(1n+im, fi, nx, h1im_fi, hfi_nx)
            +R = cp.range_u32(im, 1)
            +S = List.append(&2, U32, L, R)
            +n = List.length(&2, U32, S)
            +hndS = cp.nodup_app(L, R, hndL, cp.range_nodup(im, 1, nxu, him_nx),
              cp.disj_own_range(L, x, st, h1im_fi, him_nx, hoL))
            +hsub = cp.all_in_sub_S(Hp.V.cells(g, m, c), x, st, L, nxu, him_nx, hin)
            +etm_n = cp.tm_fuel_nodup(n, S, g, x, m, c, d, t, {==}, hndS, hsub, etm)
            +hrc_n = cp.rc_fuel_nodup(n, S, g, x, m, c, d, t, {==}, hndS, hsub, etm, hrc)
            +en = Equal.trans(Nat, n, Nat.add(List.length(&2, U32, L), List.length(&2, U32, R)), Nat.add(List.length(&2, U32, L), im),
              cp.len_app(U32, L, R), Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, U32, L), z), List.length(&2, U32, R), im, cp.range_len(im, 1)))
            +hlen_le = N.le_rw_l(Nat.add(List.length(&2, U32, L), im), n, nx, Equal.sym(Nat, n, Nat.add(List.length(&2, U32, L), im), en),
              N.le_trans(Nat.add(List.length(&2, U32, L), im), Nat.add(Nat.sub(nx, fi), fi), nx,
                cp.nat_le_add_both(List.length(&2, U32, L), Nat.sub(nx, fi), im, fi, N.toLe(List.length(&2, U32, L), Nat.sub(nx, fi), hlenL), N.weaken(im, fi, h1im_fi)),
                N.le_rw_l(Nat.add(fi, Nat.sub(nx, fi)), Nat.add(Nat.sub(nx, fi), fi), nx, cp.nat_add_comm(fi, Nat.sub(nx, fi)),
                  N.le_rw_l(nx, Nat.add(fi, Nat.sub(nx, fi)), nx, Equal.sym(Nat, Nat.add(fi, Nat.sub(nx, fi)), nx, cp.nat_sub_add(fi, nx, hfi_nx)), N.le_refl(nx)))))
            +esum = cp.nat_sub_add(n, nx, hlen_le)
            +eat = {(%esum : {Hp.V.tm(_, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}; Hp.view.more(n, Nat.sub(nx, n), x, m, c, d, t, etm_n)) :
              {Hp.V.at(x, st, c, d) == Some{t} : Maybe<&2, Bk.Term>}}
            +erc = {(%esum : {Hp.V.rc(_, m, c, d) == True{} : Bool}; Hp.view.rc_more(n, Nat.sub(nx, n), m, c, d, hrc_n)) :
              {Hp.V.rc(nx, m, c, d) == True{} : Bool}}
            +ecells = cp.cells_eq_of_tm(nx, g, x, m, c, d, t, t, eat, etm)
            +eall = {(%Equal.sym(List<&2, U32>, Hp.V.cells(nx, m, c), Hp.V.cells(g, m, c), ecells) : {Hp.V.all.in(_, x, st, L) == True{} : Bool}; hin) :
              {Hp.V.all.in(Hp.V.cells(nx, m, c), x, st, L) == True{} : Bool}}
            (eat, (erc, eall)))))))

# =============================================================================
# Section 3B: Heap Invariant Preservation Helpers
# =============================================================================

# --- Basic U32 / Cell / State helpers ---

def cp.u32_eq_sym(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {U32.is_eq(b, a) == True{} : Bool}:
  cp.u32_eq_of_nat(b, a, Equal.sym(Nat, U32.to_nat(a), U32.to_nat(b), cp.u32_eq_to_nat(a, b, h)))

def cp.u32_ne_sym(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == False{} : Bool}) -> {U32.is_eq(b, a) == False{} : Bool}:
  K.bool.case(U32.is_eq(b, a), {U32.is_eq(b, a) == False{} : Bool},
    ht => K.bool.tf2({U32.is_eq(b, a) == False{} : Bool}, U32.is_eq(a, b), cp.u32_eq_sym(b, a, ht), h),
    hf => hf)

def cp.u32_le_trans(+a: U32, +b: U32, +c: U32, +h1: {U32.is_le(a, b) == True{} : Bool},
  +h2: {U32.is_le(b, c) == True{} : Bool}) -> {U32.is_le(a, c) == True{} : Bool}:
  cp.u32_le_of_nat(a, c, N.le_trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c),
    cp.u32_le_to_nat(a, b, h1), cp.u32_le_to_nat(b, c, h2)))

def cp.u32_lt_le_trans(+a: U32, +b: U32, +c: U32, +h1: {U32.is_lt(a, b) == True{} : Bool},
  +h2: {U32.is_le(b, c) == True{} : Bool}) -> {U32.is_lt(a, c) == True{} : Bool}:
  cp.u32_lt_of_nat(a, c, N.le_trans(1n+U32.to_nat(a), U32.to_nat(b), U32.to_nat(c),
    cp.u32_lt_to_nat(a, b, h1), cp.u32_le_to_nat(b, c, h2)))

def cp.u32_le_lt_trans(+a: U32, +b: U32, +c: U32, +h1: {U32.is_le(a, b) == True{} : Bool},
  +h2: {U32.is_lt(b, c) == True{} : Bool}) -> {U32.is_lt(a, c) == True{} : Bool}:
  cp.u32_lt_of_nat(a, c, N.le_trans(1n+U32.to_nat(a), 1n+U32.to_nat(b), U32.to_nat(c),
    HpV.view.nat.le_succ_both(U32.to_nat(a), U32.to_nat(b), cp.u32_le_to_nat(a, b, h1)),
    cp.u32_lt_to_nat(b, c, h2)))

def cp.u32_ne_of_lt(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_eq(a, b) == False{} : Bool}:
  K.bool.case(U32.is_eq(a, b), {U32.is_eq(a, b) == False{} : Bool},
    ht => Empty.absurd({U32.is_eq(a, b) == False{} : Bool},
      N.not_succ_le(U32.to_nat(a), N.le_rw_r(1n+U32.to_nat(a), U32.to_nat(b), U32.to_nat(a),
        Equal.sym(Nat, U32.to_nat(a), U32.to_nat(b), cp.u32_eq_to_nat(a, b, ht)), cp.u32_lt_to_nat(a, b, h)))),
    hf => hf)

def cp.u32_lt_of_le_ne(+a: U32, +b: U32, +hle: {U32.is_le(a, b) == True{} : Bool},
  +hne: {U32.is_eq(a, b) == False{} : Bool}) -> {U32.is_lt(a, b) == True{} : Bool}:
  HpV.view.u32.le_ne_lt(a, b, hle, hne)

def cp.vsame_refl(+m: Cr.Cir.Cells, +u: U32) -> {Hp.V.same(m, m, u) == True{} : Bool}:
  +e0 = cp.u32_eq_refl(Hp.Fd(0n, m, u))
  +e2 = cp.u32_eq_refl(Hp.Fd(2n, m, u))
  +e3 = cp.u32_eq_refl(Hp.Fd(3n, m, u))
  +e4 = cp.u32_eq_refl(Hp.Fd(4n, m, u))
  K.bool.and_i(U32.is_eq(Hp.Fd(0n, m, u), Hp.Fd(0n, m, u)) && U32.is_eq(Hp.Fd(2n, m, u), Hp.Fd(2n, m, u)) && U32.is_eq(Hp.Fd(3n, m, u), Hp.Fd(3n, m, u)),
    U32.is_eq(Hp.Fd(4n, m, u), Hp.Fd(4n, m, u)),
    K.bool.and_i(U32.is_eq(Hp.Fd(0n, m, u), Hp.Fd(0n, m, u)) && U32.is_eq(Hp.Fd(2n, m, u), Hp.Fd(2n, m, u)),
      U32.is_eq(Hp.Fd(3n, m, u), Hp.Fd(3n, m, u)),
      K.bool.and_i(U32.is_eq(Hp.Fd(0n, m, u), Hp.Fd(0n, m, u)), U32.is_eq(Hp.Fd(2n, m, u), Hp.Fd(2n, m, u)), e0, e2),
      e3), e4)

def cp.vsame_trans(+m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells, +u: U32,
  +h1: {Hp.V.same(m1, m2, u) == True{} : Bool}, +h2: {Hp.V.same(m2, m3, u) == True{} : Bool}) ->
  {Hp.V.same(m1, m3, u) == True{} : Bool}:
  cp.same_fds(m1, m2, u, {Hp.V.same(m1, m3, u) == True{} : Bool}, h1,
    e01 => e21 => e31 => e41 => cp.same_fds(m2, m3, u, {Hp.V.same(m1, m3, u) == True{} : Bool}, h2,
      e02 => e22 => e32 => e42 => (
        +e0 = Equal.trans(U32, Hp.Fd(0n, m3, u), Hp.Fd(0n, m2, u), Hp.Fd(0n, m1, u), e02, e01)
        +e2 = Equal.trans(U32, Hp.Fd(2n, m3, u), Hp.Fd(2n, m2, u), Hp.Fd(2n, m1, u), e22, e21)
        +e3 = Equal.trans(U32, Hp.Fd(3n, m3, u), Hp.Fd(3n, m2, u), Hp.Fd(3n, m1, u), e32, e31)
        +e4 = Equal.trans(U32, Hp.Fd(4n, m3, u), Hp.Fd(4n, m2, u), Hp.Fd(4n, m1, u), e42, e41)
        %Equal.sym(U32, Hp.Fd(0n, m3, u), Hp.Fd(0n, m1, u), e0) :
          {U32.is_eq(_, Hp.Fd(0n, m1, u)) && U32.is_eq(Hp.Fd(2n, m3, u), Hp.Fd(2n, m1, u)) && U32.is_eq(Hp.Fd(3n, m3, u), Hp.Fd(3n, m1, u)) && U32.is_eq(Hp.Fd(4n, m3, u), Hp.Fd(4n, m1, u)) == True{} : Bool}
        %Equal.sym(U32, Hp.Fd(2n, m3, u), Hp.Fd(2n, m1, u), e2) :
          {U32.is_eq(Hp.Fd(0n, m1, u), Hp.Fd(0n, m1, u)) && U32.is_eq(_, Hp.Fd(2n, m1, u)) && U32.is_eq(Hp.Fd(3n, m3, u), Hp.Fd(3n, m1, u)) && U32.is_eq(Hp.Fd(4n, m3, u), Hp.Fd(4n, m1, u)) == True{} : Bool}
        %Equal.sym(U32, Hp.Fd(3n, m3, u), Hp.Fd(3n, m1, u), e3) :
          {U32.is_eq(Hp.Fd(0n, m1, u), Hp.Fd(0n, m1, u)) && U32.is_eq(Hp.Fd(2n, m1, u), Hp.Fd(2n, m1, u)) && U32.is_eq(_, Hp.Fd(3n, m1, u)) && U32.is_eq(Hp.Fd(4n, m3, u), Hp.Fd(4n, m1, u)) == True{} : Bool}
        %Equal.sym(U32, Hp.Fd(4n, m3, u), Hp.Fd(4n, m1, u), e4) :
          {U32.is_eq(Hp.Fd(0n, m1, u), Hp.Fd(0n, m1, u)) && U32.is_eq(Hp.Fd(2n, m1, u), Hp.Fd(2n, m1, u)) && U32.is_eq(Hp.Fd(3n, m1, u), Hp.Fd(3n, m1, u)) && U32.is_eq(_, Hp.Fd(4n, m1, u)) == True{} : Bool}
        cp.vsame_refl(m1, u))))

def cp.vsame_put_other(+m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell, +u: U32,
  +hne: {U32.is_eq(o, u) == False{} : Bool}) -> {Hp.V.same(m, Cr.Cir.Cells.set(m, o, v), u) == True{} : Bool}:
  +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), u),
    Bool.pick(Cr.Cir.Cell, U32.is_eq(o, u), v, Cr.Cir.Cells.get(m, u)), Cr.Cir.Cells.get(m, u),
    Lg.cells.get_set(m, o, v, u),
    (%Equal.sym(Bool, U32.is_eq(o, u), False{}, hne) : {Bool.pick(Cr.Cir.Cell, _, v, Cr.Cir.Cells.get(m, u)) == Cr.Cir.Cells.get(m, u) : Cr.Cir.Cell}; {==}))
  %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), u), Cr.Cir.Cells.get(m, u), eg) :
    {U32.is_eq(Cr.Cir.Cell.get(0n, _), Hp.Fd(0n, m, u)) && U32.is_eq(Cr.Cir.Cell.get(2n, _), Hp.Fd(2n, m, u)) &&
     U32.is_eq(Cr.Cir.Cell.get(3n, _), Hp.Fd(3n, m, u)) && U32.is_eq(Cr.Cir.Cell.get(4n, _), Hp.Fd(4n, m, u)) == True{} : Bool}
  cp.vsame_refl(m, u)

def cp.vsame_store1(+m: Cr.Cir.Cells, +o: U32, +v: U32, +u: U32) ->
  {Hp.V.same(m, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), u) == True{} : Bool}:
  +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
  K.bool.case(U32.is_eq(o, u), {Hp.V.same(m, m2, u) == True{} : Bool},
    heq => (
      +eo = cp.u32_is_eq_ok(o, u, heq)
      +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, u),
        Bool.pick(Cr.Cir.Cell, U32.is_eq(o, u), Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v), Cr.Cir.Cells.get(m, u)),
        Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, u), v),
        Lg.cells.get_set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v), u),
        (%Equal.sym(Bool, U32.is_eq(o, u), True{}, heq) :
          {Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v), Cr.Cir.Cells.get(m, u)) == Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, u), v) : Cr.Cir.Cell};
         %eo : {Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v) == Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, _), v) : Cr.Cir.Cell}; {==}))
      +e0 = Equal.trans(U32, Hp.Fd(0n, m2, u), Cr.Cir.Cell.get(0n, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, u), v)), Hp.Fd(0n, m, u),
        Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, u), Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, u), v), eg),
        Lg.cell.get_set(1n, Cr.Cir.Cells.get(m, u), v, 0n, {==}, {==}))
      +e2 = Equal.trans(U32, Hp.Fd(2n, m2, u), Cr.Cir.Cell.get(2n, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, u), v)), Hp.Fd(2n, m, u),
        Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m2, u), Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, u), v), eg),
        Lg.cell.get_set(1n, Cr.Cir.Cells.get(m, u), v, 2n, {==}, {==}))
      +e3 = Equal.trans(U32, Hp.Fd(3n, m2, u), Cr.Cir.Cell.get(3n, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, u), v)), Hp.Fd(3n, m, u),
        Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(3n, z), Cr.Cir.Cells.get(m2, u), Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, u), v), eg),
        Lg.cell.get_set(1n, Cr.Cir.Cells.get(m, u), v, 3n, {==}, {==}))
      +e4 = Equal.trans(U32, Hp.Fd(4n, m2, u), Cr.Cir.Cell.get(4n, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, u), v)), Hp.Fd(4n, m, u),
        Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(4n, z), Cr.Cir.Cells.get(m2, u), Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, u), v), eg),
        Lg.cell.get_set(1n, Cr.Cir.Cells.get(m, u), v, 4n, {==}, {==}))
      %Equal.sym(U32, Hp.Fd(0n, m2, u), Hp.Fd(0n, m, u), e0) :
        {U32.is_eq(_, Hp.Fd(0n, m, u)) && U32.is_eq(Hp.Fd(2n, m2, u), Hp.Fd(2n, m, u)) && U32.is_eq(Hp.Fd(3n, m2, u), Hp.Fd(3n, m, u)) && U32.is_eq(Hp.Fd(4n, m2, u), Hp.Fd(4n, m, u)) == True{} : Bool}
      %Equal.sym(U32, Hp.Fd(2n, m2, u), Hp.Fd(2n, m, u), e2) :
        {U32.is_eq(Hp.Fd(0n, m, u), Hp.Fd(0n, m, u)) && U32.is_eq(_, Hp.Fd(2n, m, u)) && U32.is_eq(Hp.Fd(3n, m2, u), Hp.Fd(3n, m, u)) && U32.is_eq(Hp.Fd(4n, m2, u), Hp.Fd(4n, m, u)) == True{} : Bool}
      %Equal.sym(U32, Hp.Fd(3n, m2, u), Hp.Fd(3n, m, u), e3) :
        {U32.is_eq(Hp.Fd(0n, m, u), Hp.Fd(0n, m, u)) && U32.is_eq(Hp.Fd(2n, m, u), Hp.Fd(2n, m, u)) && U32.is_eq(_, Hp.Fd(3n, m, u)) && U32.is_eq(Hp.Fd(4n, m2, u), Hp.Fd(4n, m, u)) == True{} : Bool}
      %Equal.sym(U32, Hp.Fd(4n, m2, u), Hp.Fd(4n, m, u), e4) :
        {U32.is_eq(Hp.Fd(0n, m, u), Hp.Fd(0n, m, u)) && U32.is_eq(Hp.Fd(2n, m, u), Hp.Fd(2n, m, u)) && U32.is_eq(Hp.Fd(3n, m, u), Hp.Fd(3n, m, u)) && U32.is_eq(_, Hp.Fd(4n, m, u)) == True{} : Bool}
      cp.vsame_refl(m, u)),
    hne => cp.vsame_put_other(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v), u, hne))

# --- Keep0: fields 0,2,3,4 of all cells < fi and all cells of L0 match m0 ---

def cp.keep0_range(n: Nat, +s: U32, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+k:
      Hp.V.same(m0, m, s) && cp.keep0_range(k, U32.inc(s), m0, m)

def cp.Keep0(+x: Hp.Cx, +L0: List<&2, U32>, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells) -> Bool:
  cp.keep0_range(U32.to_nat(Hp.Cx.fi(x)), 0, m0, m) && Hp.Agree(L0, m0, m)

def cp.keep0_range_refl(n: Nat, +s: U32, +m: Cr.Cir.Cells) -> {cp.keep0_range(n, s, m, m) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      K.bool.and_i(Hp.V.same(m, m, s), cp.keep0_range(k, U32.inc(s), m, m), cp.vsame_refl(m, s), cp.keep0_range_refl(k, U32.inc(s), m))

def cp.keep0_refl(+x: Hp.Cx, +L0: List<&2, U32>, +m: Cr.Cir.Cells) -> {cp.Keep0(x, L0, m, m) == True{} : Bool}:
  K.bool.and_i(cp.keep0_range(U32.to_nat(Hp.Cx.fi(x)), 0, m, m), Hp.Agree(L0, m, m),
    cp.keep0_range_refl(U32.to_nat(Hp.Cx.fi(x)), 0, m), Hp.agree.refl(L0, m))

def cp.keep0_range_get(+n: Nat, +s: U32, +u: U32, +lim: U32, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells,
  +hlo: N.Le(U32.to_nat(s), U32.to_nat(u)),
  +hhi: N.Le(1n+U32.to_nat(u), Nat.add(U32.to_nat(s), n)),
  +hb: N.Le(Nat.add(U32.to_nat(s), n), U32.to_nat(lim)),
  +hk: {cp.keep0_range(n, s, m0, m) == True{} : Bool}) -> {Hp.V.same(m0, m, u) == True{} : Bool}:
  match n:
    case 0n:
      +h1 = N.le_rw_r(1n+U32.to_nat(u), Nat.add(U32.to_nat(s), 0n), U32.to_nat(s), N.add_zero(U32.to_nat(s)), hhi)
      Empty.absurd({Hp.V.same(m0, m, u) == True{} : Bool}, N.not_succ_le(U32.to_nat(u), N.le_trans(1n+U32.to_nat(u), U32.to_nat(s), U32.to_nat(u), h1, hlo)))
    case 1n++k:
      +hs = K.bool.and_l(Hp.V.same(m0, m, s), cp.keep0_range(k, U32.inc(s), m0, m), hk)
      +hr = K.bool.and_r(Hp.V.same(m0, m, s), cp.keep0_range(k, U32.inc(s), m0, m), hk)
      +hsb = N.le_trans(1n+U32.to_nat(s), Nat.add(U32.to_nat(s), 1n+k), U32.to_nat(lim),
        N.le_rw_l(Nat.add(U32.to_nat(s), 1n), 1n+U32.to_nat(s), Nat.add(U32.to_nat(s), 1n+k), cp.nat_add_1(U32.to_nat(s)),
          cp.nat_le_add_both(U32.to_nat(s), U32.to_nat(s), 1n, 1n+k, N.le_refl(U32.to_nat(s)), N.le_zero(k))), hb)
      +einc = HpV.view.u32.inc_exact(s, lim, cp.u32_lt_of_nat(s, lim, hsb))
      K.bool.case(U32.is_eq(s, u), {Hp.V.same(m0, m, u) == True{} : Bool},
        he => (%cp.u32_is_eq_ok(s, u, he) : {Hp.V.same(m0, m, _) == True{} : Bool}; hs),
        hne => (
          +hlt = K.bool.case(U32.is_lt(s, u), {U32.is_lt(s, u) == True{} : Bool}, ht => ht, hf => (
            +hle = HpV.view.u32.not_lt_le(s, u, hf)
            +eeq = cp.nat_le_antisym(U32.to_nat(s), U32.to_nat(u), hlo, hle)
            K.bool.tf2({U32.is_lt(s, u) == True{} : Bool}, U32.is_eq(s, u), cp.u32_eq_of_nat(s, u, eeq), hne)))
          +hlo2 = N.le_rw_l(1n+U32.to_nat(s), U32.to_nat(U32.inc(s)), U32.to_nat(u), Equal.sym(Nat, U32.to_nat(U32.inc(s)), 1n+U32.to_nat(s), einc), cp.u32_lt_to_nat(s, u, hlt))
          +eadd = Equal.trans(Nat, Nat.add(U32.to_nat(s), 1n+k), 1n+Nat.add(U32.to_nat(s), k), Nat.add(U32.to_nat(U32.inc(s)), k),
            N.add_succ_r(U32.to_nat(s), k), Equal.cong(Nat, Nat, z => Nat.add(z, k), 1n+U32.to_nat(s), U32.to_nat(U32.inc(s)), Equal.sym(Nat, U32.to_nat(U32.inc(s)), 1n+U32.to_nat(s), einc)))
          +hhi2 = N.le_rw_r(1n+U32.to_nat(u), Nat.add(U32.to_nat(s), 1n+k), Nat.add(U32.to_nat(U32.inc(s)), k), eadd, hhi)
          +hb2 = N.le_rw_l(Nat.add(U32.to_nat(s), 1n+k), Nat.add(U32.to_nat(U32.inc(s)), k), U32.to_nat(lim), eadd, hb)
          cp.keep0_range_get(k, U32.inc(s), u, lim, m0, m, hlo2, hhi2, hb2, hr)))

def cp.keep0_get_lt(+x: Hp.Cx, +L0: List<&2, U32>, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +u: U32,
  +hlt: {U32.is_lt(u, Hp.Cx.fi(x)) == True{} : Bool},
  +hk: {cp.Keep0(x, L0, m0, m) == True{} : Bool}) -> {Hp.V.same(m0, m, u) == True{} : Bool}:
  +hr = K.bool.and_l(cp.keep0_range(U32.to_nat(Hp.Cx.fi(x)), 0, m0, m), Hp.Agree(L0, m0, m), hk)
  cp.keep0_range_get(U32.to_nat(Hp.Cx.fi(x)), 0, u, Hp.Cx.fi(x), m0, m,
    N.le_zero(U32.to_nat(u)), cp.u32_lt_to_nat(u, Hp.Cx.fi(x), hlt), N.le_refl(U32.to_nat(Hp.Cx.fi(x))), hr)

def cp.agree_mem(cs: List<&2, U32>, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +u: U32,
  +ha: {Hp.Agree(cs, m0, m) == True{} : Bool}, +hm: {K.Mem(cs, u) == True{} : Bool}) ->
  {Hp.V.same(m0, m, u) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({Hp.V.same(m0, m, u) == True{} : Bool}, hm)
    case Con{+c, +rest}:
      +hc = K.bool.and_l(Hp.V.same(m0, m, c), Hp.Agree(rest, m0, m), ha)
      +hr = K.bool.and_r(Hp.V.same(m0, m, c), Hp.Agree(rest, m0, m), ha)
      cp.or_elim(U32.is_eq(c, u), K.Mem(rest, u), {Hp.V.same(m0, m, u) == True{} : Bool}, hm,
        he => (%cp.u32_is_eq_ok(c, u, he) : {Hp.V.same(m0, m, _) == True{} : Bool}; hc),
        hrm => cp.agree_mem(rest, m0, m, u, hr, hrm))

def cp.keep0_get_L0(+x: Hp.Cx, +L0: List<&2, U32>, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +u: U32,
  +hm: {K.Mem(L0, u) == True{} : Bool}, +hk: {cp.Keep0(x, L0, m0, m) == True{} : Bool}) ->
  {Hp.V.same(m0, m, u) == True{} : Bool}:
  cp.agree_mem(L0, m0, m, u, K.bool.and_r(cp.keep0_range(U32.to_nat(Hp.Cx.fi(x)), 0, m0, m), Hp.Agree(L0, m0, m), hk), hm)

def cp.keep0_agree_in(cs: List<&2, U32>, +x: Hp.Cx, +st0: Cr.Cir.State, +L0: List<&2, U32>, +m: Cr.Cir.Cells,
  +himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hin: {Hp.V.all.in(cs, x, st0, L0) == True{} : Bool},
  +hk: {cp.Keep0(x, L0, Lg.St.cells(st0), m) == True{} : Bool}) ->
  {Hp.Agree(cs, Lg.St.cells(st0), m) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      +hu = K.bool.and_l(Hp.V.in(x, st0, L0, u), Hp.V.all.in(rest, x, st0, L0), hin)
      +hr = K.bool.and_r(Hp.V.in(x, st0, L0, u), Hp.V.all.in(rest, x, st0, L0), hin)
      +hs = cp.or_elim(K.Mem(L0, u), Hp.V.img(x, Lg.St.cells(st0), u), {Hp.V.same(Lg.St.cells(st0), m, u) == True{} : Bool}, hu,
        hl => cp.keep0_get_L0(x, L0, Lg.St.cells(st0), m, u, hl, hk),
        hg => (
          +h12 = K.bool.and_l(Bool.not(U32.is_zero(u)) && U32.is_le(u, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st0), u, Mc.F.static()), hg)
          +hle = K.bool.and_r(Bool.not(U32.is_zero(u)), U32.is_le(u, Hp.Cx.im(x)), h12)
          cp.keep0_get_lt(x, L0, Lg.St.cells(st0), m, u, cp.u32_le_lt_trans(u, Hp.Cx.im(x), Hp.Cx.fi(x), hle, himfi), hk)))
      K.bool.and_i(Hp.V.same(Lg.St.cells(st0), m, u), Hp.Agree(rest, Lg.St.cells(st0), m), hs,
        cp.keep0_agree_in(rest, x, st0, L0, m, himfi, hr, hk))

def cp.keep0_range_store1(+n: Nat, +s: U32, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +o: U32, +v: U32,
  +hk: {cp.keep0_range(n, s, m0, m) == True{} : Bool}) ->
  {cp.keep0_range(n, s, m0, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
      +hs = K.bool.and_l(Hp.V.same(m0, m, s), cp.keep0_range(k, U32.inc(s), m0, m), hk)
      +hr = K.bool.and_r(Hp.V.same(m0, m, s), cp.keep0_range(k, U32.inc(s), m0, m), hk)
      K.bool.and_i(Hp.V.same(m0, m2, s), cp.keep0_range(k, U32.inc(s), m0, m2),
        cp.vsame_trans(m0, m, m2, s, hs, cp.vsame_store1(m, o, v, s)),
        cp.keep0_range_store1(k, U32.inc(s), m0, m, o, v, hr))

def cp.keep0_store1(+x: Hp.Cx, +L0: List<&2, U32>, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +o: U32, +v: U32,
  +hk: {cp.Keep0(x, L0, m0, m) == True{} : Bool}) ->
  {cp.Keep0(x, L0, m0, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))) == True{} : Bool}:
  +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
  +hr = K.bool.and_l(cp.keep0_range(U32.to_nat(Hp.Cx.fi(x)), 0, m0, m), Hp.Agree(L0, m0, m), hk)
  +ha = K.bool.and_r(cp.keep0_range(U32.to_nat(Hp.Cx.fi(x)), 0, m0, m), Hp.Agree(L0, m0, m), hk)
  K.bool.and_i(cp.keep0_range(U32.to_nat(Hp.Cx.fi(x)), 0, m0, m2), Hp.Agree(L0, m0, m2),
    cp.keep0_range_store1(U32.to_nat(Hp.Cx.fi(x)), 0, m0, m, o, v, hr),
    Hp.agree.trans(L0, m0, m, m2, ha, Hp.agree.store1(L0, m, o, v)))

def cp.keep0_range_put_ge(+n: Nat, +s: U32, +lim: U32, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +nd: U32, +cell: Cr.Cir.Cell,
  +hge: N.Le(Nat.add(U32.to_nat(s), n), U32.to_nat(nd)),
  +hb: N.Le(Nat.add(U32.to_nat(s), n), U32.to_nat(lim)),
  +hk: {cp.keep0_range(n, s, m0, m) == True{} : Bool}) ->
  {cp.keep0_range(n, s, m0, Cr.Cir.Cells.set(m, nd, cell)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++k:
      +m2 = Cr.Cir.Cells.set(m, nd, cell)
      +hs = K.bool.and_l(Hp.V.same(m0, m, s), cp.keep0_range(k, U32.inc(s), m0, m), hk)
      +hr = K.bool.and_r(Hp.V.same(m0, m, s), cp.keep0_range(k, U32.inc(s), m0, m), hk)
      +hsb = N.le_trans(1n+U32.to_nat(s), Nat.add(U32.to_nat(s), 1n+k), U32.to_nat(lim),
        N.le_rw_l(Nat.add(U32.to_nat(s), 1n), 1n+U32.to_nat(s), Nat.add(U32.to_nat(s), 1n+k), cp.nat_add_1(U32.to_nat(s)),
          cp.nat_le_add_both(U32.to_nat(s), U32.to_nat(s), 1n, 1n+k, N.le_refl(U32.to_nat(s)), N.le_zero(k))), hb)
      +einc = HpV.view.u32.inc_exact(s, lim, cp.u32_lt_of_nat(s, lim, hsb))
      +hslt = N.le_trans(1n+U32.to_nat(s), Nat.add(U32.to_nat(s), 1n+k), U32.to_nat(nd),
        N.le_rw_l(Nat.add(U32.to_nat(s), 1n), 1n+U32.to_nat(s), Nat.add(U32.to_nat(s), 1n+k), cp.nat_add_1(U32.to_nat(s)),
          cp.nat_le_add_both(U32.to_nat(s), U32.to_nat(s), 1n, 1n+k, N.le_refl(U32.to_nat(s)), N.le_zero(k))), hge)
      +hne = cp.u32_ne_sym(s, nd, cp.u32_ne_of_lt(s, nd, cp.u32_lt_of_nat(s, nd, hslt)))
      +eadd = Equal.trans(Nat, Nat.add(U32.to_nat(s), 1n+k), 1n+Nat.add(U32.to_nat(s), k), Nat.add(U32.to_nat(U32.inc(s)), k),
        N.add_succ_r(U32.to_nat(s), k), Equal.cong(Nat, Nat, z => Nat.add(z, k), 1n+U32.to_nat(s), U32.to_nat(U32.inc(s)), Equal.sym(Nat, U32.to_nat(U32.inc(s)), 1n+U32.to_nat(s), einc)))
      +hge2 = N.le_rw_l(Nat.add(U32.to_nat(s), 1n+k), Nat.add(U32.to_nat(U32.inc(s)), k), U32.to_nat(nd), eadd, hge)
      +hb2 = N.le_rw_l(Nat.add(U32.to_nat(s), 1n+k), Nat.add(U32.to_nat(U32.inc(s)), k), U32.to_nat(lim), eadd, hb)
      K.bool.and_i(Hp.V.same(m0, m2, s), cp.keep0_range(k, U32.inc(s), m0, m2),
        cp.vsame_trans(m0, m, m2, s, hs, cp.vsame_put_other(m, nd, cell, s, hne)),
        cp.keep0_range_put_ge(k, U32.inc(s), lim, m0, m, nd, cell, hge2, hb2, hr))

def cp.keep0_put_new(+x: Hp.Cx, +L0: List<&2, U32>, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +nd: U32, +cell: Cr.Cir.Cell,
  +hge: {U32.is_le(Hp.Cx.fi(x), nd) == True{} : Bool},
  +hnm: {K.Mem(L0, nd) == False{} : Bool},
  +hk: {cp.Keep0(x, L0, m0, m) == True{} : Bool}) ->
  {cp.Keep0(x, L0, m0, Cr.Cir.Cells.set(m, nd, cell)) == True{} : Bool}:
  +m2 = Cr.Cir.Cells.set(m, nd, cell)
  +hr = K.bool.and_l(cp.keep0_range(U32.to_nat(Hp.Cx.fi(x)), 0, m0, m), Hp.Agree(L0, m0, m), hk)
  +ha = K.bool.and_r(cp.keep0_range(U32.to_nat(Hp.Cx.fi(x)), 0, m0, m), Hp.Agree(L0, m0, m), hk)
  K.bool.and_i(cp.keep0_range(U32.to_nat(Hp.Cx.fi(x)), 0, m0, m2), Hp.Agree(L0, m0, m2),
    cp.keep0_range_put_ge(U32.to_nat(Hp.Cx.fi(x)), 0, Hp.Cx.fi(x), m0, m, nd, cell,
      cp.u32_le_to_nat(Hp.Cx.fi(x), nd, hge), N.le_refl(U32.to_nat(Hp.Cx.fi(x))), hr),
    Hp.agree.trans(L0, m0, m, m2, ha, Hp.agree.put(L0, m, nd, cell, hnm)))

def cp.keep0_store_new(+x: Hp.Cx, +L0: List<&2, U32>, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +nd: U32, +k: Nat, +v: U32,
  +hge: {U32.is_le(Hp.Cx.fi(x), nd) == True{} : Bool},
  +hnm: {K.Mem(L0, nd) == False{} : Bool},
  +hk: {cp.Keep0(x, L0, m0, m) == True{} : Bool}) ->
  {cp.Keep0(x, L0, m0, Cr.Cir.Cells.set(m, nd, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, nd), v))) == True{} : Bool}:
  cp.keep0_put_new(x, L0, m0, m, nd, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, nd), v), hge, hnm, hk)

# --- SameF1: field 1 of all frame & chain cells matches m0 ---

def cp.SameF1(cs: List<&2, U32>, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{+c, rest}:
      U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m0, c)) && cp.SameF1(rest, m0, m)

def cp.samef1_refl(cs: List<&2, U32>, +m: Cr.Cir.Cells) -> {cp.SameF1(cs, m, m) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m, c)), cp.SameF1(rest, m, m),
        cp.u32_eq_refl(Hp.Fd(1n, m, c)), cp.samef1_refl(rest, m))

def cp.samef1_mem(cs: List<&2, U32>, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +u: U32,
  +hs: {cp.SameF1(cs, m0, m) == True{} : Bool}, +hm: {K.Mem(cs, u) == True{} : Bool}) ->
  {Hp.Fd(1n, m, u) == Hp.Fd(1n, m0, u) : U32}:
  match cs:
    case Nil{}:
      K.bool.ff({Hp.Fd(1n, m, u) == Hp.Fd(1n, m0, u) : U32}, hm)
    case Con{+c, +rest}:
      +hc = K.bool.and_l(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m0, c)), cp.SameF1(rest, m0, m), hs)
      +hr = K.bool.and_r(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m0, c)), cp.SameF1(rest, m0, m), hs)
      cp.or_elim(U32.is_eq(c, u), K.Mem(rest, u), {Hp.Fd(1n, m, u) == Hp.Fd(1n, m0, u) : U32}, hm,
        he => (%cp.u32_is_eq_ok(c, u, he) : {Hp.Fd(1n, m, _) == Hp.Fd(1n, m0, _) : U32}; cp.u32_is_eq_ok(Hp.Fd(1n, m, c), Hp.Fd(1n, m0, c), hc)),
        hrm => cp.samef1_mem(rest, m0, m, u, hr, hrm))

def cp.samef1_put_out(cs: List<&2, U32>, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +o: U32, +cell: Cr.Cir.Cell,
  +hnm: {K.Mem(cs, o) == False{} : Bool}, +hs: {cp.SameF1(cs, m0, m) == True{} : Bool}) ->
  {cp.SameF1(cs, m0, Cr.Cir.Cells.set(m, o, cell)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +m2 = Cr.Cir.Cells.set(m, o, cell)
      +hc = K.bool.and_l(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m0, c)), cp.SameF1(rest, m0, m), hs)
      +hr = K.bool.and_r(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m0, c)), cp.SameF1(rest, m0, m), hs)
      +hne = cp.u32_ne_sym(c, o, cp.or_fl(U32.is_eq(c, o), K.Mem(rest, o), hnm))
      +hnr = cp.or_fr(U32.is_eq(c, o), K.Mem(rest, o), hnm)
      +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c),
        Bool.pick(Cr.Cir.Cell, U32.is_eq(o, c), cell, Cr.Cir.Cells.get(m, c)), Cr.Cir.Cells.get(m, c),
        Lg.cells.get_set(m, o, cell, c),
        (%Equal.sym(Bool, U32.is_eq(o, c), False{}, hne) : {Bool.pick(Cr.Cir.Cell, _, cell, Cr.Cir.Cells.get(m, c)) == Cr.Cir.Cells.get(m, c) : Cr.Cir.Cell}; {==}))
      +hc2 = {(%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg) :
        {U32.is_eq(Cr.Cir.Cell.get(1n, _), Hp.Fd(1n, m0, c)) == True{} : Bool}; hc) :
        {U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m0, c)) == True{} : Bool}}
      K.bool.and_i(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m0, c)), cp.SameF1(rest, m0, m2),
        hc2, cp.samef1_put_out(rest, m0, m, o, cell, hnr, hr))

def cp.samef1_store_out(cs: List<&2, U32>, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +o: U32, +k: Nat, +v: U32,
  +hnm: {K.Mem(cs, o) == False{} : Bool}, +hs: {cp.SameF1(cs, m0, m) == True{} : Bool}) ->
  {cp.SameF1(cs, m0, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))) == True{} : Bool}:
  cp.samef1_put_out(cs, m0, m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v), hnm, hs)

def cp.all_nonterm(cs: List<&2, U32>, +m: Cr.Cir.Cells) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{c, rest}:
      Bool.not(U32.is_lt(Hp.Tg(m, c), 19)) && cp.all_nonterm(rest, m)

def cp.all_nonterm_mem(cs: List<&2, U32>, +m: Cr.Cir.Cells, +u: U32,
  +ha: {cp.all_nonterm(cs, m) == True{} : Bool}, +hm: {K.Mem(cs, u) == True{} : Bool}) ->
  {U32.is_lt(Hp.Tg(m, u), 19) == False{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({U32.is_lt(Hp.Tg(m, u), 19) == False{} : Bool}, hm)
    case Con{+c, +rest}:
      +hc = K.bool.not_t(U32.is_lt(Hp.Tg(m, c), 19), K.bool.and_l(Bool.not(U32.is_lt(Hp.Tg(m, c), 19)), cp.all_nonterm(rest, m), ha))
      +hr = K.bool.and_r(Bool.not(U32.is_lt(Hp.Tg(m, c), 19)), cp.all_nonterm(rest, m), ha)
      cp.or_elim(U32.is_eq(c, u), K.Mem(rest, u), {U32.is_lt(Hp.Tg(m, u), 19) == False{} : Bool}, hm,
        he => (%cp.u32_is_eq_ok(c, u, he) : {U32.is_lt(Hp.Tg(m, _), 19) == False{} : Bool}; hc),
        hrm => cp.all_nonterm_mem(rest, m, u, hr, hrm))

def cp.nonterm_not_mem(+cs: List<&2, U32>, +x: Hp.Cx, +L0: List<&2, U32>, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +c: U32,
  +hsub: {R.Live.sub(cs, L0) == True{} : Bool},
  +hnt: {cp.all_nonterm(cs, m0) == True{} : Bool},
  +hk0: {cp.Keep0(x, L0, m0, m) == True{} : Bool},
  +hlt: {U32.is_lt(Hp.Tg(m, c), 19) == True{} : Bool}) ->
  {K.Mem(cs, c) == False{} : Bool}:
  K.bool.case(K.Mem(cs, c), {K.Mem(cs, c) == False{} : Bool},
    hm => (
      +hL0 = cp.sub_mem(cs, L0, c, hsub, hm)
      +hsm = cp.keep0_get_L0(x, L0, m0, m, c, hL0, hk0)
      +hf0 = cp.all_nonterm_mem(cs, m0, c, hnt, hm)
      cp.same_fds(m0, m, c, {K.Mem(cs, c) == False{} : Bool}, hsm,
        e0 => _ => _ => _ => (
          +htg = Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c), e0)
          +h1 = {(%htg : {U32.is_lt(_, 19) == True{} : Bool}; hlt) : {U32.is_lt(Hp.Tg(m0, c), 19) == True{} : Bool}}
          K.bool.tf2({K.Mem(cs, c) == False{} : Bool}, U32.is_lt(Hp.Tg(m0, c), 19), h1, hf0)))),
    hf => hf)

def cp.not_mem_of_sub(+cs: List<&2, U32>, +L0: List<&2, U32>, +u: U32,
  +hsub: {R.Live.sub(cs, L0) == True{} : Bool}, +hnm: {K.Mem(L0, u) == False{} : Bool}) ->
  {K.Mem(cs, u) == False{} : Bool}:
  K.bool.case(K.Mem(cs, u), {K.Mem(cs, u) == False{} : Bool},
    hm => K.bool.tf2({K.Mem(cs, u) == False{} : Bool}, K.Mem(L0, u), cp.sub_mem(cs, L0, u, hsub, hm), hnm),
    hf => hf)

# --- Make.st / Alloc.st / Release.st cell & state accessors ---

def cp.cells_get_make_case(z: Bool, +st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell, +j: U32,
  +ez: {U32.is_zero(Lg.St.reg(st, Mc.R.free())) == z : Bool}) ->
  {Cr.Cir.Cells.get(Lg.St.cells(R.Make.st(st, r, v)), j) ==
    Bool.pick(Cr.Cir.Cell, U32.is_eq(R.Alloc.cell(st), j), v, Cr.Cir.Cells.get(Lg.St.cells(st), j)) : Cr.Cir.Cell}:
  match z st:
    case True{} Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(s0, Mc.R.free())), True{}, ez) :
        {Cr.Cir.Cells.get(Lg.St.cells(R.Alloc.put(R.Alloc.st.of(_, s0, r), Bool.pick(U32, _, next, Lg.St.reg(s0, Mc.R.free())), v)), j) ==
          Bool.pick(Cr.Cir.Cell, U32.is_eq(Bool.pick(U32, _, next, Lg.St.reg(s0, Mc.R.free())), j), v, Cr.Cir.Cells.get(cells, j)) : Cr.Cir.Cell}
      +m1 = Cr.Cir.Cells.set(cells, next, Cr.Cir.Cell.zero())
      +e1 = Lg.cells.get_set(m1, next, v, j)
      +e2 = Lg.cells.get_set(cells, next, Cr.Cir.Cell.zero(), j)
      K.bool.case(U32.is_eq(next, j),
        {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m1, next, v), j) == Bool.pick(Cr.Cir.Cell, U32.is_eq(next, j), v, Cr.Cir.Cells.get(cells, j)) : Cr.Cir.Cell},
        ht => Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m1, next, v), j),
          Bool.pick(Cr.Cir.Cell, U32.is_eq(next, j), v, Cr.Cir.Cells.get(m1, j)),
          Bool.pick(Cr.Cir.Cell, U32.is_eq(next, j), v, Cr.Cir.Cells.get(cells, j)), e1,
          (%Equal.sym(Bool, U32.is_eq(next, j), True{}, ht) :
            {Bool.pick(Cr.Cir.Cell, _, v, Cr.Cir.Cells.get(m1, j)) == Bool.pick(Cr.Cir.Cell, _, v, Cr.Cir.Cells.get(cells, j)) : Cr.Cir.Cell}; {==})),
        hf => Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m1, next, v), j),
          Bool.pick(Cr.Cir.Cell, U32.is_eq(next, j), v, Cr.Cir.Cells.get(m1, j)),
          Bool.pick(Cr.Cir.Cell, U32.is_eq(next, j), v, Cr.Cir.Cells.get(cells, j)), e1,
          (%Equal.sym(Bool, U32.is_eq(next, j), False{}, hf) :
            {Bool.pick(Cr.Cir.Cell, _, v, Cr.Cir.Cells.get(m1, j)) == Bool.pick(Cr.Cir.Cell, _, v, Cr.Cir.Cells.get(cells, j)) : Cr.Cir.Cell};
           Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m1, j), Bool.pick(Cr.Cir.Cell, U32.is_eq(next, j), Cr.Cir.Cell.zero(), Cr.Cir.Cells.get(cells, j)), Cr.Cir.Cells.get(cells, j), e2,
             (%Equal.sym(Bool, U32.is_eq(next, j), False{}, hf) : {Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell.zero(), Cr.Cir.Cells.get(cells, j)) == Cr.Cir.Cells.get(cells, j) : Cr.Cir.Cell}; {==})))))
    case False{} Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +f = Lg.St.reg(s0, Mc.R.free())
      +m1 = Cr.Cir.Cells.set(cells, f, Cr.Cir.Cell.zero())
      %Equal.sym(Bool, U32.is_zero(f), False{}, ez) :
        {Cr.Cir.Cells.get(Lg.St.cells(R.Alloc.put(R.Alloc.st.of(_, s0, r), Bool.pick(U32, _, next, f), v)), j) ==
          Bool.pick(Cr.Cir.Cell, U32.is_eq(Bool.pick(U32, _, next, f), j), v, Cr.Cir.Cells.get(cells, j)) : Cr.Cir.Cell}
      +e1 = Lg.cells.get_set(m1, f, v, j)
      +e2 = Lg.cells.get_set(cells, f, Cr.Cir.Cell.zero(), j)
      K.bool.case(U32.is_eq(f, j),
        {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m1, f, v), j) == Bool.pick(Cr.Cir.Cell, U32.is_eq(f, j), v, Cr.Cir.Cells.get(cells, j)) : Cr.Cir.Cell},
        ht => Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m1, f, v), j),
          Bool.pick(Cr.Cir.Cell, U32.is_eq(f, j), v, Cr.Cir.Cells.get(m1, j)),
          Bool.pick(Cr.Cir.Cell, U32.is_eq(f, j), v, Cr.Cir.Cells.get(cells, j)), e1,
          (%Equal.sym(Bool, U32.is_eq(f, j), True{}, ht) :
            {Bool.pick(Cr.Cir.Cell, _, v, Cr.Cir.Cells.get(m1, j)) == Bool.pick(Cr.Cir.Cell, _, v, Cr.Cir.Cells.get(cells, j)) : Cr.Cir.Cell}; {==})),
        hf => Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m1, f, v), j),
          Bool.pick(Cr.Cir.Cell, U32.is_eq(f, j), v, Cr.Cir.Cells.get(m1, j)),
          Bool.pick(Cr.Cir.Cell, U32.is_eq(f, j), v, Cr.Cir.Cells.get(cells, j)), e1,
          (%Equal.sym(Bool, U32.is_eq(f, j), False{}, hf) :
            {Bool.pick(Cr.Cir.Cell, _, v, Cr.Cir.Cells.get(m1, j)) == Bool.pick(Cr.Cir.Cell, _, v, Cr.Cir.Cells.get(cells, j)) : Cr.Cir.Cell};
           Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m1, j), Bool.pick(Cr.Cir.Cell, U32.is_eq(f, j), Cr.Cir.Cell.zero(), Cr.Cir.Cells.get(cells, j)), Cr.Cir.Cells.get(cells, j), e2,
             (%Equal.sym(Bool, U32.is_eq(f, j), False{}, hf) : {Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell.zero(), Cr.Cir.Cells.get(cells, j)) == Cr.Cir.Cells.get(cells, j) : Cr.Cir.Cell}; {==})))))

def cp.cells_get_make(+st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell, +j: U32) ->
  {Cr.Cir.Cells.get(Lg.St.cells(R.Make.st(st, r, v)), j) ==
    Bool.pick(Cr.Cir.Cell, U32.is_eq(R.Alloc.cell(st), j), v, Cr.Cir.Cells.get(Lg.St.cells(st), j)) : Cr.Cir.Cell}:
  K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())),
    {Cr.Cir.Cells.get(Lg.St.cells(R.Make.st(st, r, v)), j) ==
      Bool.pick(Cr.Cir.Cell, U32.is_eq(R.Alloc.cell(st), j), v, Cr.Cir.Cells.get(Lg.St.cells(st), j)) : Cr.Cir.Cell},
    ht => cp.cells_get_make_case(True{}, st, r, v, j, ht),
    hf => cp.cells_get_make_case(False{}, st, r, v, j, hf))

# --- Free.list lemmas ---

def cp.free_cons_inv(r: Maybe<&2, List<&2, U32>>, +c: U32, +F: List<&2, U32>, -G: Type,
  +e: {Hp.V.cons(c, r) == Some{F} : Maybe<&2, List<&2, U32>>},
  k: @+rest: List<&2, U32> -> @+hr: {r == Some{rest} : Maybe<&2, List<&2, U32>>} -> @+eF: {F == Con{c, rest} : List<&2, U32>} -> G) -> G:
  match r:
    case None{}:
      cp.none_ne_some(List<&2, U32>, G, F, e)
    case Some{+rest}:
      k(rest, {==}, Equal.sym(List<&2, U32>, Con{c, rest}, F, cp.some_eq(List<&2, U32>, Con{c, rest}, F, e)))

def cp.free_list_put_out(+n: Nat, +m: Cr.Cir.Cells, +c: U32, +o: U32, +cell: Cr.Cir.Cell, +F: List<&2, U32>,
  +hf: {Hp.Free.list(n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
  +hnm: {K.Mem(F, o) == False{} : Bool}) ->
  {Hp.Free.list(n, Cr.Cir.Cells.set(m, o, cell), c) == Some{F} : Maybe<&2, List<&2, U32>>}:
  match n:
    case 0n:
      +m2 = Cr.Cir.Cells.set(m, o, cell)
      K.bool.case(U32.is_zero(c), {Hp.Free.list(0n, m2, c) == Some{F} : Maybe<&2, List<&2, U32>>},
        hz => (
          +e1 = {(%hz : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) :
            {Some{[]} == Some{F} : Maybe<&2, List<&2, U32>>}}
          %Equal.sym(Bool, U32.is_zero(c), True{}, hz) : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{F} : Maybe<&2, List<&2, U32>>}
          e1),
        hnz => (
          +e1 = {(%hnz : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) :
            {None{} == Some{F} : Maybe<&2, List<&2, U32>>}}
          cp.none_ne_some(List<&2, U32>, {Hp.Free.list(0n, m2, c) == Some{F} : Maybe<&2, List<&2, U32>>}, F, e1)))
    case 1n++k:
      +m2 = Cr.Cir.Cells.set(m, o, cell)
      K.bool.case(U32.is_zero(c), {Hp.Free.list(1n+k, m2, c) == Some{F} : Maybe<&2, List<&2, U32>>},
        hz => (
          +e1 = {(%hz :
            {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) :
            {Some{[]} == Some{F} : Maybe<&2, List<&2, U32>>}}
          %Equal.sym(Bool, U32.is_zero(c), True{}, hz) :
            {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m2, c), Mc.K.free()), c, Hp.Free.list(k, m2, Hp.Fd(1n, m2, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
          e1),
        hnz => (
          K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.K.free()), {Hp.Free.list(1n+k, m2, c) == Some{F} : Maybe<&2, List<&2, U32>>},
            hfr => (
              +e0 = {(%hnz : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) :
                {Hp.V.free.step(False{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}}
              +e1 = {(%hfr : {Hp.V.free.step(False{}, _, c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; e0) :
                {Hp.V.cons(c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}}
              cp.free_cons_inv(Hp.Free.list(k, m, Hp.Fd(1n, m, c)), c, F, {Hp.Free.list(1n+k, m2, c) == Some{F} : Maybe<&2, List<&2, U32>>}, e1,
                rest => hrec => eF => (
                  +hnm2 = {(%eF : {K.Mem(_, o) == False{} : Bool}; hnm) : {U32.is_eq(c, o) || K.Mem(rest, o) == False{} : Bool}}
                  +hne = cp.u32_ne_sym(c, o, cp.or_fl(U32.is_eq(c, o), K.Mem(rest, o), hnm2))
                  +hnr = cp.or_fr(U32.is_eq(c, o), K.Mem(rest, o), hnm2)
                  +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c),
                    Bool.pick(Cr.Cir.Cell, U32.is_eq(o, c), cell, Cr.Cir.Cells.get(m, c)), Cr.Cir.Cells.get(m, c),
                    Lg.cells.get_set(m, o, cell, c),
                    (%Equal.sym(Bool, U32.is_eq(o, c), False{}, hne) : {Bool.pick(Cr.Cir.Cell, _, cell, Cr.Cir.Cells.get(m, c)) == Cr.Cir.Cells.get(m, c) : Cr.Cir.Cell}; {==}))
                  +ih = cp.free_list_put_out(k, m, Hp.Fd(1n, m, c), o, cell, rest, hrec, hnr)
                  %Equal.sym(Bool, U32.is_zero(c), False{}, hnz) :
                    {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m2, c), Mc.K.free()), c, Hp.Free.list(k, m2, Hp.Fd(1n, m2, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
                  %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg) :
                    {Hp.V.free.step(False{}, U32.is_eq(U32.and(Cr.Cir.Cell.get(0n, _), 63), Mc.K.free()), c, Hp.Free.list(k, m2, Cr.Cir.Cell.get(1n, _))) == Some{F} : Maybe<&2, List<&2, U32>>}
                  %Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), True{}, hfr) :
                    {Hp.V.free.step(False{}, _, c, Hp.Free.list(k, m2, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
                  %Equal.sym(Maybe<&2, List<&2, U32>>, Hp.Free.list(k, m2, Hp.Fd(1n, m, c)), Some{rest}, ih) :
                    {Hp.V.cons(c, _) == Some{F} : Maybe<&2, List<&2, U32>>}
                  Equal.cong(List<&2, U32>, Maybe<&2, List<&2, U32>>, z => Some{z}, Con{c, rest}, F, Equal.sym(List<&2, U32>, F, Con{c, rest}, eF))))),
            hnfr => (
              +e0 = {(%hnz : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) :
                {Hp.V.free.step(False{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}}
              +e1 = {(%hnfr : {Hp.V.free.step(False{}, _, c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; e0) :
                {None{} == Some{F} : Maybe<&2, List<&2, U32>>}}
              cp.none_ne_some(List<&2, U32>, {Hp.Free.list(1n+k, m2, c) == Some{F} : Maybe<&2, List<&2, U32>>}, F, e1)))))

def cp.free_list_more(+n: Nat, +d: Nat, +m: Cr.Cir.Cells, +c: U32, +F: List<&2, U32>,
  +hf: {Hp.Free.list(n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}) ->
  {Hp.Free.list(Nat.add(n, d), m, c) == Some{F} : Maybe<&2, List<&2, U32>>}:
  match n d:
    case 0n 0n:
      hf
    case 0n 1n+j:
      K.bool.case(U32.is_zero(c), {Hp.Free.list(1n+j, m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
        hz => (
          +e1 = {(%hz : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) :
            {Some{[]} == Some{F} : Maybe<&2, List<&2, U32>>}}
          %Equal.sym(Bool, U32.is_zero(c), True{}, hz) : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(j, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
          e1),
        hnz => (
          +e1 = {(%hnz : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) :
            {None{} == Some{F} : Maybe<&2, List<&2, U32>>}}
          cp.none_ne_some(List<&2, U32>, {Hp.Free.list(1n+j, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}, F, e1)))
    case 1n++k _:
      K.bool.case(U32.is_zero(c), {Hp.Free.list(1n+Nat.add(k, d), m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
        hz => (
          +e1 = {(%hz : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) :
            {Some{[]} == Some{F} : Maybe<&2, List<&2, U32>>}}
          %Equal.sym(Bool, U32.is_zero(c), True{}, hz) : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(Nat.add(k, d), m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
          e1),
        hnz => K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.K.free()), {Hp.Free.list(1n+Nat.add(k, d), m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
          hfr => (
            +e0 = {(%hnz : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) :
              {Hp.V.free.step(False{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}}
            +e1 = {(%hfr : {Hp.V.free.step(False{}, _, c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; e0) :
              {Hp.V.cons(c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}}
            cp.free_cons_inv(Hp.Free.list(k, m, Hp.Fd(1n, m, c)), c, F, {Hp.Free.list(1n+Nat.add(k, d), m, c) == Some{F} : Maybe<&2, List<&2, U32>>}, e1,
              rest => hrec => eF => (
                +ih = cp.free_list_more(k, d, m, Hp.Fd(1n, m, c), rest, hrec)
                %Equal.sym(Bool, U32.is_zero(c), False{}, hnz) : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(Nat.add(k, d), m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
                %Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), True{}, hfr) : {Hp.V.free.step(False{}, _, c, Hp.Free.list(Nat.add(k, d), m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
                %Equal.sym(Maybe<&2, List<&2, U32>>, Hp.Free.list(Nat.add(k, d), m, Hp.Fd(1n, m, c)), Some{rest}, ih) : {Hp.V.cons(c, _) == Some{F} : Maybe<&2, List<&2, U32>>}
                Equal.cong(List<&2, U32>, Maybe<&2, List<&2, U32>>, z => Some{z}, Con{c, rest}, F, Equal.sym(List<&2, U32>, F, Con{c, rest}, eF))))),
          hnfr => (
            +e0 = {(%hnz : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) :
              {Hp.V.free.step(False{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}}
            +e1 = {(%hnfr : {Hp.V.free.step(False{}, _, c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; e0) :
              {None{} == Some{F} : Maybe<&2, List<&2, U32>>}}
            cp.none_ne_some(List<&2, U32>, {Hp.Free.list(1n+Nat.add(k, d), m, c) == Some{F} : Maybe<&2, List<&2, U32>>}, F, e1))))

def cp.free_list_len(+n: Nat, +m: Cr.Cir.Cells, +c: U32, +F: List<&2, U32>,
  +hf: {Hp.Free.list(n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}) ->
  {Hp.Free.list(List.length(&2, U32, F), m, c) == Some{F} : Maybe<&2, List<&2, U32>>}:
  match n:
    case 0n:
      K.bool.case(U32.is_zero(c), {Hp.Free.list(List.length(&2, U32, F), m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
        hz => (
          +e1 = {(%hz : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) :
            {Some{[]} == Some{F} : Maybe<&2, List<&2, U32>>}}
          +eF = Equal.sym(List<&2, U32>, [], F, cp.some_eq(List<&2, U32>, [], F, e1))
          %Equal.sym(List<&2, U32>, F, [], eF) : {Hp.Free.list(List.length(&2, U32, _), m, c) == Some{_} : Maybe<&2, List<&2, U32>>}
          %Equal.sym(Bool, U32.is_zero(c), True{}, hz) : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{[]} : Maybe<&2, List<&2, U32>>}
          {==}),
        hnz => (
          +e1 = {(%hnz : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) :
            {None{} == Some{F} : Maybe<&2, List<&2, U32>>}}
          cp.none_ne_some(List<&2, U32>, {Hp.Free.list(List.length(&2, U32, F), m, c) == Some{F} : Maybe<&2, List<&2, U32>>}, F, e1)))
    case 1n++k:
      K.bool.case(U32.is_zero(c), {Hp.Free.list(List.length(&2, U32, F), m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
        hz => (
          +e1 = {(%hz : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) :
            {Some{[]} == Some{F} : Maybe<&2, List<&2, U32>>}}
          +eF = Equal.sym(List<&2, U32>, [], F, cp.some_eq(List<&2, U32>, [], F, e1))
          %Equal.sym(List<&2, U32>, F, [], eF) : {Hp.Free.list(List.length(&2, U32, _), m, c) == Some{_} : Maybe<&2, List<&2, U32>>}
          %Equal.sym(Bool, U32.is_zero(c), True{}, hz) : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{[]} : Maybe<&2, List<&2, U32>>}
          {==}),
        hnz => K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.K.free()), {Hp.Free.list(List.length(&2, U32, F), m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
          hfr => (
            +e0 = {(%hnz : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) :
              {Hp.V.free.step(False{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}}
            +e1 = {(%hfr : {Hp.V.free.step(False{}, _, c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; e0) :
              {Hp.V.cons(c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}}
            cp.free_cons_inv(Hp.Free.list(k, m, Hp.Fd(1n, m, c)), c, F, {Hp.Free.list(List.length(&2, U32, F), m, c) == Some{F} : Maybe<&2, List<&2, U32>>}, e1,
              rest => hrec => eF => (
                +ih = cp.free_list_len(k, m, Hp.Fd(1n, m, c), rest, hrec)
                %Equal.sym(List<&2, U32>, F, Con{c, rest}, eF) : {Hp.Free.list(List.length(&2, U32, _), m, c) == Some{_} : Maybe<&2, List<&2, U32>>}
                %Equal.sym(Bool, U32.is_zero(c), False{}, hnz) : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(List.length(&2, U32, rest), m, Hp.Fd(1n, m, c))) == Some{Con{c, rest}} : Maybe<&2, List<&2, U32>>}
                %Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), True{}, hfr) : {Hp.V.free.step(False{}, _, c, Hp.Free.list(List.length(&2, U32, rest), m, Hp.Fd(1n, m, c))) == Some{Con{c, rest}} : Maybe<&2, List<&2, U32>>}
                %Equal.sym(Maybe<&2, List<&2, U32>>, Hp.Free.list(List.length(&2, U32, rest), m, Hp.Fd(1n, m, c)), Some{rest}, ih) : {Hp.V.cons(c, _) == Some{Con{c, rest}} : Maybe<&2, List<&2, U32>>}
                {==}))),
          hnfr => (
            +e0 = {(%hnz : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) :
              {Hp.V.free.step(False{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}}
            +e1 = {(%hnfr : {Hp.V.free.step(False{}, _, c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; e0) :
              {None{} == Some{F} : Maybe<&2, List<&2, U32>>}}
            cp.none_ne_some(List<&2, U32>, {Hp.Free.list(List.length(&2, U32, F), m, c) == Some{F} : Maybe<&2, List<&2, U32>>}, F, e1))))

def cp.part_elim(r: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, -G: Type,
  +h: {Hp.Part.of(r, x, st, L) == True{} : Bool},
  k: @+F: List<&2, U32> -> @+er: {r == Some{F} : Maybe<&2, List<&2, U32>>} ->
     @+hnd: {Hp.V.nodup(List.append(&2, U32, L, F)) == True{} : Bool} ->
     @+ho: {Hp.V.all.own(List.append(&2, U32, L, F), x, st) == True{} : Bool} ->
     @+hlen: {Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool} -> G) -> G:
  match r:
    case None{}:
      K.bool.ff(G, h)
    case Some{+F}:
      +all = List.append(&2, U32, L, F)
      +p12 = K.bool.and_l(Hp.V.nodup(all) && Hp.V.all.own(all, x, st),
        Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), h)
      +hnd = K.bool.and_l(Hp.V.nodup(all), Hp.V.all.own(all, x, st), p12)
      +ho = K.bool.and_r(Hp.V.nodup(all), Hp.V.all.own(all, x, st), p12)
      +hlen = K.bool.and_r(Hp.V.nodup(all) && Hp.V.all.own(all, x, st),
        Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), h)
      k(F, {==}, hnd, ho, hlen)

def cp.nodup_app_disj(xs: List<&2, U32>, +ys: List<&2, U32>, +u: U32,
  +hnd: {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool},
  +hx: {K.Mem(xs, u) == True{} : Bool}) -> {K.Mem(ys, u) == False{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({K.Mem(ys, u) == False{} : Bool}, hx)
    case Con{+a, +rest}:
      +h1 = K.bool.not_t(K.Mem(List.append(&2, U32, rest, ys), a),
        K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, rest, ys), a)), Hp.V.nodup(List.append(&2, U32, rest, ys)), hnd))
      +h2 = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, ys), a)), Hp.V.nodup(List.append(&2, U32, rest, ys)), hnd)
      cp.or_elim(U32.is_eq(a, u), K.Mem(rest, u), {K.Mem(ys, u) == False{} : Bool}, hx,
        he => (
          %cp.u32_is_eq_ok(a, u, he) : {K.Mem(ys, _) == False{} : Bool}
          K.bool.case(K.Mem(ys, a), {K.Mem(ys, a) == False{} : Bool},
            ht => K.bool.tf2({K.Mem(ys, a) == False{} : Bool}, K.Mem(List.append(&2, U32, rest, ys), a), cp.mem_app_r(rest, ys, a, ht), h1),
            hf => hf)),
        hr => cp.nodup_app_disj(rest, ys, u, h2, hr))

def cp.nodup_app_r(xs: List<&2, U32>, +ys: List<&2, U32>,
  +h: {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool}) -> {Hp.V.nodup(ys) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+a, +rest}:
      cp.nodup_app_r(rest, ys, K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, ys), a)), Hp.V.nodup(List.append(&2, U32, rest, ys)), h))

def cp.all_own_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State,
  +h: {Hp.V.all.own(List.append(&2, U32, xs, ys), x, st) == True{} : Bool}) ->
  {Hp.V.all.own(ys, x, st) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{a, +rest}:
      cp.all_own_app_r(rest, ys, x, st, K.bool.and_r(Hp.V.own(x, st, a), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st), h))

def cp.all_own_app_i(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State,
  +hx: {Hp.V.all.own(xs, x, st) == True{} : Bool}, +hy: {Hp.V.all.own(ys, x, st) == True{} : Bool}) ->
  {Hp.V.all.own(List.append(&2, U32, xs, ys), x, st) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+a, +rest}:
      K.bool.and_i(Hp.V.own(x, st, a), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st),
        K.bool.and_l(Hp.V.own(x, st, a), Hp.V.all.own(rest, x, st), hx),
        cp.all_own_app_i(rest, ys, x, st, K.bool.and_r(Hp.V.own(x, st, a), Hp.V.all.own(rest, x, st), hx), hy))

def cp.all_own_mono(xs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +hle: {U32.is_le(Lg.St.next(st), Lg.St.next(st2)) == True{} : Bool},
  +ho: {Hp.V.all.own(xs, x, st) == True{} : Bool}) -> {Hp.V.all.own(xs, x, st2) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +ha = K.bool.and_l(Hp.V.own(x, st, a), Hp.V.all.own(rest, x, st), ho)
      +hr = K.bool.and_r(Hp.V.own(x, st, a), Hp.V.all.own(rest, x, st), ho)
      +h1 = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), a), U32.is_lt(a, Lg.St.next(st)), ha)
      +h2 = K.bool.and_r(U32.is_le(Hp.Cx.fi(x), a), U32.is_lt(a, Lg.St.next(st)), ha)
      K.bool.and_i(Hp.V.own(x, st2, a), Hp.V.all.own(rest, x, st2),
        K.bool.and_i(U32.is_le(Hp.Cx.fi(x), a), U32.is_lt(a, Lg.St.next(st2)), h1, cp.u32_lt_le_trans(a, Lg.St.next(st), Lg.St.next(st2), h2, hle)),
        cp.all_own_mono(rest, x, st, st2, hle, hr))

def cp.nodup_move_head(L: List<&2, U32>, +f: U32, +F2: List<&2, U32>,
  +h: {Hp.V.nodup(List.append(&2, U32, L, Con{f, F2})) == True{} : Bool}) ->
  {Hp.V.nodup(Con{f, List.append(&2, U32, L, F2)}) == True{} : Bool}:
  match L:
    case Nil{}:
      h
    case Con{+a, +rest}:
      +h1 = K.bool.not_t(K.Mem(List.append(&2, U32, rest, Con{f, F2}), a),
        K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, rest, Con{f, F2}), a)), Hp.V.nodup(List.append(&2, U32, rest, Con{f, F2})), h))
      +h2 = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, Con{f, F2}), a)), Hp.V.nodup(List.append(&2, U32, rest, Con{f, F2})), h)
      +ih = cp.nodup_move_head(rest, f, F2, h2)
      +hnf_rest = K.bool.not_t(K.Mem(List.append(&2, U32, rest, F2), f),
        K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, rest, F2), f)), Hp.V.nodup(List.append(&2, U32, rest, F2)), ih))
      +hnd_rest = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, F2), f)), Hp.V.nodup(List.append(&2, U32, rest, F2)), ih)
      +hne = K.bool.case(U32.is_eq(a, f), {U32.is_eq(a, f) == False{} : Bool},
        ht => K.bool.tf2({U32.is_eq(a, f) == False{} : Bool}, K.Mem(List.append(&2, U32, rest, Con{f, F2}), a),
          cp.mem_app_r(rest, Con{f, F2}, a, K.bool.or_l(U32.is_eq(f, a), K.Mem(F2, a), cp.u32_eq_sym(a, f, ht))), h1),
        hf => hf)
      +hna = K.bool.case(K.Mem(List.append(&2, U32, rest, F2), a), {K.Mem(List.append(&2, U32, rest, F2), a) == False{} : Bool},
        ht => cp.or_case({K.Mem(rest, a) == True{} : Bool}, {K.Mem(F2, a) == True{} : Bool}, {K.Mem(List.append(&2, U32, rest, F2), a) == False{} : Bool},
          cp.mem_app_elim(rest, F2, a, ht),
          hl => K.bool.tf2({K.Mem(List.append(&2, U32, rest, F2), a) == False{} : Bool}, K.Mem(List.append(&2, U32, rest, Con{f, F2}), a), cp.mem_app_l(rest, Con{f, F2}, a, hl), h1),
          hr => K.bool.tf2({K.Mem(List.append(&2, U32, rest, F2), a) == False{} : Bool}, K.Mem(List.append(&2, U32, rest, Con{f, F2}), a),
            cp.mem_app_r(rest, Con{f, F2}, a, K.bool.or_r(U32.is_eq(f, a), K.Mem(F2, a), hr)), h1)),
        hf => hf)
      K.bool.and_i(Bool.not(U32.is_eq(a, f) || K.Mem(List.append(&2, U32, rest, F2), f)),
        Bool.not(K.Mem(List.append(&2, U32, rest, F2), a)) && Hp.V.nodup(List.append(&2, U32, rest, F2)),
        K.bool.not_f(U32.is_eq(a, f) || K.Mem(List.append(&2, U32, rest, F2), f), K.bool.or_f(U32.is_eq(a, f), K.Mem(List.append(&2, U32, rest, F2), f), hne, hnf_rest)),
        K.bool.and_i(Bool.not(K.Mem(List.append(&2, U32, rest, F2), a)), Hp.V.nodup(List.append(&2, U32, rest, F2)),
          K.bool.not_f(K.Mem(List.append(&2, U32, rest, F2), a), hna), hnd_rest))

def cp.nodup_move_mid(L: List<&2, U32>, +c: U32, +F: List<&2, U32>,
  +h: {Hp.V.nodup(Con{c, List.append(&2, U32, L, F)}) == True{} : Bool}) ->
  {Hp.V.nodup(List.append(&2, U32, L, Con{c, F})) == True{} : Bool}:
  match L:
    case Nil{}:
      h
    case Con{+a, +rest}:
      +h1 = K.bool.not_t(K.Mem(Con{a, List.append(&2, U32, rest, F)}, c),
        K.bool.and_l(Bool.not(K.Mem(Con{a, List.append(&2, U32, rest, F)}, c)), Hp.V.nodup(Con{a, List.append(&2, U32, rest, F)}), h))
      +h2 = K.bool.and_r(Bool.not(K.Mem(Con{a, List.append(&2, U32, rest, F)}, c)), Hp.V.nodup(Con{a, List.append(&2, U32, rest, F)}), h)
      +hca = cp.or_fl(U32.is_eq(a, c), K.Mem(List.append(&2, U32, rest, F), c), h1)
      +hcr = cp.or_fr(U32.is_eq(a, c), K.Mem(List.append(&2, U32, rest, F), c), h1)
      +har = K.bool.not_t(K.Mem(List.append(&2, U32, rest, F), a),
        K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, rest, F), a)), Hp.V.nodup(List.append(&2, U32, rest, F)), h2))
      +hnd = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, F), a)), Hp.V.nodup(List.append(&2, U32, rest, F)), h2)
      +ih = cp.nodup_move_mid(rest, c, F, K.bool.and_i(Bool.not(K.Mem(List.append(&2, U32, rest, F), c)), Hp.V.nodup(List.append(&2, U32, rest, F)),
        K.bool.not_f(K.Mem(List.append(&2, U32, rest, F), c), hcr), hnd))
      +hna = K.bool.case(K.Mem(List.append(&2, U32, rest, Con{c, F}), a), {K.Mem(List.append(&2, U32, rest, Con{c, F}), a) == False{} : Bool},
        ht => cp.or_case({K.Mem(rest, a) == True{} : Bool}, {K.Mem(Con{c, F}, a) == True{} : Bool}, {K.Mem(List.append(&2, U32, rest, Con{c, F}), a) == False{} : Bool},
          cp.mem_app_elim(rest, Con{c, F}, a, ht),
          hl => K.bool.tf2({K.Mem(List.append(&2, U32, rest, Con{c, F}), a) == False{} : Bool}, K.Mem(List.append(&2, U32, rest, F), a), cp.mem_app_l(rest, F, a, hl), har),
          hr => cp.or_elim(U32.is_eq(c, a), K.Mem(F, a), {K.Mem(List.append(&2, U32, rest, Con{c, F}), a) == False{} : Bool}, hr,
            he => K.bool.tf2({K.Mem(List.append(&2, U32, rest, Con{c, F}), a) == False{} : Bool}, U32.is_eq(a, c), cp.u32_eq_sym(c, a, he), hca),
            hfa => K.bool.tf2({K.Mem(List.append(&2, U32, rest, Con{c, F}), a) == False{} : Bool}, K.Mem(List.append(&2, U32, rest, F), a), cp.mem_app_r(rest, F, a, hfa), har))),
        hf => hf)
      K.bool.and_i(Bool.not(K.Mem(List.append(&2, U32, rest, Con{c, F}), a)), Hp.V.nodup(List.append(&2, U32, rest, Con{c, F})),
        K.bool.not_f(K.Mem(List.append(&2, U32, rest, Con{c, F}), a), hna), ih)

def cp.len_move_head(+L: List<&2, U32>, +f: U32, +F2: List<&2, U32>) ->
  {List.length(&2, U32, Con{f, List.append(&2, U32, L, F2)}) == List.length(&2, U32, List.append(&2, U32, L, Con{f, F2})) : Nat}:
  Equal.trans(Nat, 1n+List.length(&2, U32, List.append(&2, U32, L, F2)),
    1n+Nat.add(List.length(&2, U32, L), List.length(&2, U32, F2)),
    List.length(&2, U32, List.append(&2, U32, L, Con{f, F2})),
    Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, List.append(&2, U32, L, F2)), Nat.add(List.length(&2, U32, L), List.length(&2, U32, F2)), cp.len_app(U32, L, F2)),
    Equal.trans(Nat, 1n+Nat.add(List.length(&2, U32, L), List.length(&2, U32, F2)),
      Nat.add(List.length(&2, U32, L), 1n+List.length(&2, U32, F2)),
      List.length(&2, U32, List.append(&2, U32, L, Con{f, F2})),
      Equal.sym(Nat, Nat.add(List.length(&2, U32, L), 1n+List.length(&2, U32, F2)), 1n+Nat.add(List.length(&2, U32, L), List.length(&2, U32, F2)), N.add_succ_r(List.length(&2, U32, L), List.length(&2, U32, F2))),
      Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, L, Con{f, F2})), Nat.add(List.length(&2, U32, L), 1n+List.length(&2, U32, F2)), cp.len_app(U32, L, Con{f, F2}))))

# --- Room preservation ---

def cp.fix_elim(+x: Hp.Cx, +st: Cr.Cir.State, -G: Type, +hf: {Hp.Fix(x, st) == True{} : Bool},
  k: @+himg: {Hp.ImgOK(x, Lg.St.cells(st)) == True{} : Bool} ->
     @+eim: {U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) == True{} : Bool} ->
     @+efi: {U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) == True{} : Bool} ->
     @+himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool} ->
     @+hfinx: {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool} ->
     @+hnx: {U32.is_le(Lg.St.next(st), 214748364) == True{} : Bool} ->
     @+hnr: {Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) == True{} : Bool} ->
     @+hon: {U32.is_zero(Lg.St.outn(st)) == True{} : Bool} ->
     @+ho: {Hp.V.no_out(Lg.St.out(st)) == True{} : Bool} ->
     @+hfr: {U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) == True{} : Bool} -> G) -> G:
  +p1 = Hp.ImgOK(x, Lg.St.cells(st))
  +p2 = p1 && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +p3 = p2 && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +p4 = p3 && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +p5 = p4 && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +p6 = p5 && U32.is_le(Lg.St.next(st), 214748364)
  +p7 = p6 && Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs())
  +p8 = p7 && U32.is_zero(Lg.St.outn(st))
  +p9 = p8 && Hp.V.no_out(Lg.St.out(st))
  +q9 = K.bool.and_l(p9, U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), hf)
  +hfr = K.bool.and_r(p9, U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), hf)
  +q8 = K.bool.and_l(p8, Hp.V.no_out(Lg.St.out(st)), q9)
  +ho = K.bool.and_r(p8, Hp.V.no_out(Lg.St.out(st)), q9)
  +q7 = K.bool.and_l(p7, U32.is_zero(Lg.St.outn(st)), q8)
  +hon = K.bool.and_r(p7, U32.is_zero(Lg.St.outn(st)), q8)
  +q6 = K.bool.and_l(p6, Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), q7)
  +hnr = K.bool.and_r(p6, Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), q7)
  +q5 = K.bool.and_l(p5, U32.is_le(Lg.St.next(st), 214748364), q6)
  +hnx = K.bool.and_r(p5, U32.is_le(Lg.St.next(st), 214748364), q6)
  +q4 = K.bool.and_l(p4, U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), q5)
  +hfinx = K.bool.and_r(p4, U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), q5)
  +q3 = K.bool.and_l(p3, U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), q4)
  +himfi = K.bool.and_r(p3, U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), q4)
  +q2 = K.bool.and_l(p2, U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), q3)
  +efi = K.bool.and_r(p2, U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), q3)
  +himg = K.bool.and_l(p1, U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), q2)
  +eim = K.bool.and_r(p1, U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), q2)
  k(himg, eim, efi, himfi, hfinx, hnx, hnr, hon, ho, hfr)

def cp.fix_intro(+x: Hp.Cx, +st: Cr.Cir.State,
  +himg: {Hp.ImgOK(x, Lg.St.cells(st)) == True{} : Bool},
  +eim: {U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) == True{} : Bool},
  +efi: {U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) == True{} : Bool},
  +himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hfinx: {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool},
  +hnx: {U32.is_le(Lg.St.next(st), 214748364) == True{} : Bool},
  +hnr: {Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) == True{} : Bool},
  +hon: {U32.is_zero(Lg.St.outn(st)) == True{} : Bool},
  +ho: {Hp.V.no_out(Lg.St.out(st)) == True{} : Bool},
  +hfr: {U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) == True{} : Bool}) ->
  {Hp.Fix(x, st) == True{} : Bool}:
  +q2 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), himg, eim)
  +q3 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), q2, efi)
  +q4 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), q3, himfi)
  +q5 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), q4, hfinx)
  +q6 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_le(Lg.St.next(st), 214748364), q5, hnx)
  +q7 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364), Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), q6, hnr)
  +q8 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) && Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), U32.is_zero(Lg.St.outn(st)), q7, hon)
  +q9 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) && Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)), Hp.V.no_out(Lg.St.out(st)), q8, ho)
  K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) && Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)),
    U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), q9, hfr)

def cp.own_is_cell(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +efi: {U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) == True{} : Bool},
  +ho: {Hp.V.own(x, st, c) == True{} : Bool}) ->
  {Lg.St.is_cell(st, c) == True{} : Bool}:
  +ef = cp.u32_is_eq_ok(Hp.Cx.fi(x), Lg.St.first(st), efi)
  +h1 = {(%ef : {U32.is_le(_, c) && U32.is_lt(c, Lg.St.next(st)) == True{} : Bool}; ho) :
    {U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)) == True{} : Bool}}
  K.bool.or_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)),
    U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)), h1)

def cp.img_is_cell(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +eim: {U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) == True{} : Bool},
  +hg: {Hp.V.img(x, Lg.St.cells(st), c) == True{} : Bool}) ->
  {Lg.St.is_cell(st, c) == True{} : Bool}:
  +ei = cp.u32_is_eq_ok(Hp.Cx.im(x), Lg.St.image(st), eim)
  +h12 = K.bool.and_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), hg)
  +h1 = {(%ei : {Bool.not(U32.is_zero(c)) && U32.is_le(c, _) == True{} : Bool}; h12) :
    {Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)) == True{} : Bool}}
  K.bool.or_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)),
    U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)), h1)

def cp.in_is_cell(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hrm: {Hp.Room(x, st, L) == True{} : Bool},
  +hin: {Hp.V.in(x, st, L, c) == True{} : Bool}) ->
  {Lg.St.is_cell(st, c) == True{} : Bool}:
  +hpt = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hrm)
  +hfx = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hrm)
  cp.fix_elim(x, st, {Lg.St.is_cell(st, c) == True{} : Bool}, hfx,
    _ => eim => efi => _ => _ => _ => _ => _ => _ => _ =>
    cp.or_elim(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st), c), {Lg.St.is_cell(st, c) == True{} : Bool}, hin,
      hl => cp.part_elim(Hp.V.free(st), x, st, L, {Lg.St.is_cell(st, c) == True{} : Bool}, hpt,
        F => _ => _ => ho => _ => cp.own_is_cell(x, st, c, efi, cp.all_own_mem(L, x, st, c, cp.all_own_app_l(L, F, x, st, ho), hl))),
      hg => cp.img_is_cell(x, st, c, eim, hg)))

def cp.all_own_next(+cs: List<&2, U32>, +x: Hp.Cx, +s0: Cr.Cir.State, +s1: Cr.Cir.State,
  +en: {Lg.St.next(s1) == Lg.St.next(s0) : U32},
  +h: {Hp.V.all.own(cs, x, s0) == True{} : Bool}) -> {Hp.V.all.own(cs, x, s1) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +h1 = K.bool.and_l(Hp.V.own(x, s0, c), Hp.V.all.own(rest, x, s0), h)
      +h2 = K.bool.and_r(Hp.V.own(x, s0, c), Hp.V.all.own(rest, x, s0), h)
      +h1b = {(%Equal.sym(U32, Lg.St.next(s1), Lg.St.next(s0), en) :
        {U32.is_le(Hp.Cx.fi(x), c) && U32.is_lt(c, _) == True{} : Bool}; h1) :
        {Hp.V.own(x, s1, c) == True{} : Bool}}
      K.bool.and_i(Hp.V.own(x, s1, c), Hp.V.all.own(rest, x, s1), h1b, cp.all_own_next(rest, x, s0, s1, en, h2))

def cp.room_set(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: U32,
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) && Bool.not(Nat.is_eq(r, Mc.R.free())) == True{} : Bool},
  +hrm: {Hp.Room(x, st, L) == True{} : Bool}) ->
  {Hp.Room(x, Lg.St.set(st, r, v), L) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +hpt = K.bool.and_l(Hp.Part(x, s0, L), Hp.Fix(x, s0), hrm)
      +hfx = K.bool.and_r(Hp.Part(x, s0, L), Hp.Fix(x, s0), hrm)
      +hr1 = K.bool.and_l(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.free())), hr)
      +hr2 = K.bool.not_t(Nat.is_eq(r, Mc.R.free()), K.bool.and_r(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.free())), hr))
      +s1 = Lg.St.set(s0, r, v)
      cp.fix_elim(x, s0, {Hp.Room(x, s1, L) == True{} : Bool}, hfx,
        himg => eim => efi => himfi => hfinx => hnx => hnr => hon => ho => hfr => (
          +hlt = {(%Equal.sym(Nat, Lg.St.nregs(s0), Mc.Mach.regs(), K.nat.is_eq_ok(Lg.St.nregs(s0), Mc.Mach.regs(), hnr)) : {Nat.is_lt(r, _) == True{} : Bool}; hr1) : {Nat.is_lt(r, Lg.St.nregs(s0)) == True{} : Bool}}
          +erf = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.free()),
            Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, Mc.R.free()), Some{v}, Lg.Reg(s0, Mc.R.free())), Lg.Reg(s0, Mc.R.free()),
            Lg.reg.set(s0, r, v, Mc.R.free(), hlt),
            (%Equal.sym(Bool, Nat.is_eq(r, Mc.R.free()), False{}, hr2) : {Bool.pick(Maybe<&2, U32>, _, Some{v}, Lg.Reg(s0, Mc.R.free())) == Lg.Reg(s0, Mc.R.free()) : Maybe<&2, U32>}; {==}))
          +esrf = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(s1, Mc.R.free()), Lg.Reg(s0, Mc.R.free()), erf)
          +enr = Lg.nregs.set(s0, r, v)
          +hpt1 = cp.part_elim(Hp.V.free(s0), x, s0, L, {Hp.Part(x, s1, L) == True{} : Bool}, hpt,
            F => er => hnd => hown => hlen => (
              +er1 = Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.free(s1), Hp.V.free(s0), Some{F},
                Equal.cong(U32, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(U32.to_nat(next), cells, z), Lg.St.reg(s1, Mc.R.free()), Lg.St.reg(s0, Mc.R.free()), esrf), er)
              +hown1 = cp.all_own_next(List.append(&2, U32, L, F), x, s0, s1, {==}, hown)
              %Equal.sym(Maybe<&2, List<&2, U32>>, Hp.V.free(s1), Some{F}, er1) : {Hp.Part.of(_, x, s1, L) == True{} : Bool}
              K.bool.and_i(Hp.V.nodup(List.append(&2, U32, L, F)) && Hp.V.all.own(List.append(&2, U32, L, F), x, s1),
                Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))),
                K.bool.and_i(Hp.V.nodup(List.append(&2, U32, L, F)), Hp.V.all.own(List.append(&2, U32, L, F), x, s1), hnd, hown1), hlen)))
          +hfx1 = cp.fix_intro(x, s1, himg, eim, efi, himfi, hfinx, hnx,
            (%Equal.sym(Nat, Lg.St.nregs(s1), Lg.St.nregs(s0), enr) : {Nat.is_eq(_, Mc.Mach.regs()) == True{} : Bool}; hnr),
            hon, ho,
            (%Equal.sym(U32, Lg.St.reg(s1, Mc.R.free()), Lg.St.reg(s0, Mc.R.free()), esrf) :
              {U32.is_zero(_) || Cr.Cir.is_cell(_, image, first, next) == True{} : Bool}; hfr))
          K.bool.and_i(Hp.Part(x, s1, L), Hp.Fix(x, s1), hpt1, hfx1)))

def cp.room_store_live(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +k: Nat, +nd: U32, +v: U32,
  +hrm: {Hp.Room(x, st, L) == True{} : Bool},
  +hmem: {K.Mem(L, nd) == True{} : Bool},
  +himg2: {Hp.ImgOK(x, Lg.St.cells(Lg.St.store(st, k, nd, v))) == True{} : Bool}) ->
  {Hp.Room(x, Lg.St.store(st, k, nd, v), L) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +hpt = K.bool.and_l(Hp.Part(x, s0, L), Hp.Fix(x, s0), hrm)
      +hfx = K.bool.and_r(Hp.Part(x, s0, L), Hp.Fix(x, s0), hrm)
      +s1 = Lg.St.store(s0, k, nd, v)
      cp.fix_elim(x, s0, {Hp.Room(x, s1, L) == True{} : Bool}, hfx,
        _ => eim => efi => himfi => hfinx => hnx => hnr => hon => ho => hfr =>
        cp.part_elim(Hp.V.free(s0), x, s0, L, {Hp.Room(x, s1, L) == True{} : Bool}, hpt,
          F => er => hnd => hown => hlen => (
            +hnF = cp.nodup_app_disj(L, F, nd, hnd, hmem)
            +er1 = cp.free_list_put_out(U32.to_nat(next), cells, Lg.St.reg(s0, Mc.R.free()), nd,
              Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cells, nd), v), F, er, hnF)
            +hown1 = cp.all_own_next(List.append(&2, U32, L, F), x, s0, s1, {==}, hown)
            +hpt1 = {(%Equal.sym(Maybe<&2, List<&2, U32>>, Hp.V.free(s1), Some{F}, er1) : {Hp.Part.of(_, x, s1, L) == True{} : Bool};
              K.bool.and_i(Hp.V.nodup(List.append(&2, U32, L, F)) && Hp.V.all.own(List.append(&2, U32, L, F), x, s1),
                Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))),
                K.bool.and_i(Hp.V.nodup(List.append(&2, U32, L, F)), Hp.V.all.own(List.append(&2, U32, L, F), x, s1), hnd, hown1), hlen)) :
              {Hp.Part(x, s1, L) == True{} : Bool}}
            +hfx1 = cp.fix_intro(x, s1, himg2, eim, efi, himfi, hfinx, hnx, hnr, hon, ho, hfr)
            K.bool.and_i(Hp.Part(x, s1, L), Hp.Fix(x, s1), hpt1, hfx1))))

def cp.free_list_zero(+n: Nat, +m: Cr.Cir.Cells, +c: U32, +F: List<&2, U32>,
  +hz: {U32.is_zero(c) == True{} : Bool},
  +hf: {Hp.Free.list(n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}) -> {F == [] : List<&2, U32>}:
  match n:
    case 0n:
      +e1 = {(%hz : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) :
        {Some{[]} == Some{F} : Maybe<&2, List<&2, U32>>}}
      Equal.sym(List<&2, U32>, [], F, cp.some_eq(List<&2, U32>, [], F, e1))
    case 1n+k:
      +e1 = {(%hz : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) :
        {Some{[]} == Some{F} : Maybe<&2, List<&2, U32>>}}
      Equal.sym(List<&2, U32>, [], F, cp.some_eq(List<&2, U32>, [], F, e1))

def cp.free_list_of_zero(+n: Nat, +m: Cr.Cir.Cells, +c: U32, +hz: {U32.is_zero(c) == True{} : Bool}) ->
  {Hp.Free.list(n, m, c) == Some{[]} : Maybe<&2, List<&2, U32>>}:
  match n:
    case 0n:
      %Equal.sym(Bool, U32.is_zero(c), True{}, hz) : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{[]} : Maybe<&2, List<&2, U32>>}
      {==}
    case 1n+k:
      %Equal.sym(Bool, U32.is_zero(c), True{}, hz) : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{[]} : Maybe<&2, List<&2, U32>>}
      {==}

def cp.app_nil_r(-A: Data, xs: List<&2, A>) -> {List.append(&2, A, xs, []) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{a, rest}:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{a, z}, List.append(&2, A, rest, []), rest, cp.app_nil_r(A, rest))

# Room preservation for Make.st (uniformly over empty and non-empty free list)
def cp.room_make_zero(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +cell: Cr.Cir.Cell,
  +hz: {U32.is_zero(Lg.St.reg(st, Mc.R.free())) == True{} : Bool},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) && Bool.not(Nat.is_eq(r, Mc.R.free())) == True{} : Bool},
  +hrm: {Hp.Room(x, st, L) == True{} : Bool},
  +hnx2: {U32.is_le(Lg.St.next(R.Make.st(st, r, cell)), 214748364) == True{} : Bool},
  +himg2: {Hp.ImgOK(x, Lg.St.cells(R.Make.st(st, r, cell))) == True{} : Bool}) ->
  {Hp.Room(x, R.Make.st(st, r, cell), Con{R.Alloc.cell(st), L}) &&
   Bool.not(K.Mem(L, R.Alloc.cell(st))) &&
   U32.is_le(Hp.Cx.fi(x), R.Alloc.cell(st)) &&
   U32.is_le(Lg.St.next(st), Lg.St.next(R.Make.st(st, r, cell))) &&
   Nat.is_le(U32.to_nat(Lg.St.next(R.Make.st(st, r, cell))), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +hpt = K.bool.and_l(Hp.Part(x, s0, L), Hp.Fix(x, s0), hrm)
      +hfx = K.bool.and_r(Hp.Part(x, s0, L), Hp.Fix(x, s0), hrm)
      +hr1 = K.bool.and_l(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.free())), hr)
      +hr2 = K.bool.not_t(Nat.is_eq(r, Mc.R.free()), K.bool.and_r(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.free())), hr))
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(s0, Mc.R.free())), True{}, hz) :
        {Hp.Room(x, R.Alloc.put(R.Alloc.st.of(_, s0, r), Bool.pick(U32, _, next, Lg.St.reg(s0, Mc.R.free())), cell), Con{Bool.pick(U32, _, next, Lg.St.reg(s0, Mc.R.free())), L}) &&
         Bool.not(K.Mem(L, Bool.pick(U32, _, next, Lg.St.reg(s0, Mc.R.free())))) &&
         U32.is_le(Hp.Cx.fi(x), Bool.pick(U32, _, next, Lg.St.reg(s0, Mc.R.free()))) &&
         U32.is_le(next, Lg.St.next(R.Alloc.put(R.Alloc.st.of(_, s0, r), Bool.pick(U32, _, next, Lg.St.reg(s0, Mc.R.free())), cell))) &&
         Nat.is_le(U32.to_nat(Lg.St.next(R.Alloc.put(R.Alloc.st.of(_, s0, r), Bool.pick(U32, _, next, Lg.St.reg(s0, Mc.R.free())), cell))),
           Nat.max(U32.to_nat(next), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))) == True{} : Bool}
      +s2 = R.Alloc.put(Lg.St.alloc(s0, r, R.Alloc.pages(s0)), next, cell)
      +himg2b = {(%hz :
        {Hp.ImgOK(x, Lg.St.cells(R.Alloc.put(R.Alloc.st.of(_, s0, r), Bool.pick(U32, _, next, Lg.St.reg(s0, Mc.R.free())), cell))) == True{} : Bool}; himg2) :
        {Hp.ImgOK(x, Lg.St.cells(s2)) == True{} : Bool}}
      +hnx2b = {(%hz :
        {U32.is_le(Lg.St.next(R.Alloc.put(R.Alloc.st.of(_, s0, r), Bool.pick(U32, _, next, Lg.St.reg(s0, Mc.R.free())), cell)), 214748364) == True{} : Bool}; hnx2) :
        {U32.is_le(U32.inc(next), 214748364) == True{} : Bool}}
      cp.fix_elim(x, s0,
        {Hp.Room(x, s2, Con{next, L}) && Bool.not(K.Mem(L, next)) && U32.is_le(Hp.Cx.fi(x), next) &&
         U32.is_le(next, U32.inc(next)) && Nat.is_le(U32.to_nat(U32.inc(next)), Nat.max(U32.to_nat(next), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))) == True{} : Bool},
        hfx,
        _ => eim => efi => himfi => hfinx => hnx => hnr => hon => ho => _ =>
        cp.part_elim(Hp.V.free(s0), x, s0, L,
          {Hp.Room(x, s2, Con{next, L}) && Bool.not(K.Mem(L, next)) && U32.is_le(Hp.Cx.fi(x), next) &&
           U32.is_le(next, U32.inc(next)) && Nat.is_le(U32.to_nat(U32.inc(next)), Nat.max(U32.to_nat(next), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))) == True{} : Bool},
          hpt,
          F => er => hnd => hown => hlen => (
            +eF0 = cp.free_list_zero(U32.to_nat(next), cells, Lg.St.reg(s0, Mc.R.free()), F, hz, er)
            +eall = Equal.trans(List<&2, U32>, List.append(&2, U32, L, F), List.append(&2, U32, L, []), L,
              Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, L, z), F, [], eF0), cp.app_nil_r(U32, L))
            +hndL = {(%eall : {Hp.V.nodup(_) == True{} : Bool}; hnd) : {Hp.V.nodup(L) == True{} : Bool}}
            +hownL = {(%eall : {Hp.V.all.own(_, x, s0) == True{} : Bool}; hown) : {Hp.V.all.own(L, x, s0) == True{} : Bool}}
            +hlenL = {(%eall : {Nat.is_eq(List.length(&2, U32, _), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}; hlen) :
              {Nat.is_eq(List.length(&2, U32, L), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}}
            +einc = HpV.view.u32.inc_exact(next, 214748365, cp.u32_le_lt_trans(next, 214748364, 214748365, hnx, {==}))
            +hlt_inc = cp.u32_lt_of_nat(next, U32.inc(next), N.le_rw_r(1n+U32.to_nat(next), 1n+U32.to_nat(next), U32.to_nat(U32.inc(next)), Equal.sym(Nat, U32.to_nat(U32.inc(next)), 1n+U32.to_nat(next), einc), N.le_refl(1n+U32.to_nat(next))))
            +hle_inc = cp.u32_le_of_nat(next, U32.inc(next), N.weaken(U32.to_nat(next), U32.to_nat(U32.inc(next)), cp.u32_lt_to_nat(next, U32.inc(next), hlt_inc)))
            +hnm = K.bool.case(K.Mem(L, next), {K.Mem(L, next) == False{} : Bool},
              hm => (
                +ho1 = cp.all_own_mem(L, x, s0, next, hownL, hm)
                +hlt1 = K.bool.and_r(U32.is_le(Hp.Cx.fi(x), next), U32.is_lt(next, next), ho1)
                Empty.absurd({K.Mem(L, next) == False{} : Bool}, N.not_succ_le(U32.to_nat(next), cp.u32_lt_to_nat(next, next, hlt1)))),
              hf => hf)
            +hlt_r = {(%Equal.sym(Nat, Lg.St.nregs(s0), Mc.Mach.regs(), K.nat.is_eq_ok(Lg.St.nregs(s0), Mc.Mach.regs(), hnr)) : {Nat.is_lt(r, _) == True{} : Bool}; hr1) : {Nat.is_lt(r, Lg.St.nregs(s0)) == True{} : Bool}}
            +erf = Equal.trans(Maybe<&2, U32>, Lg.Reg(Lg.St.alloc(s0, r, R.Alloc.pages(s0)), Mc.R.free()),
              Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, Mc.R.free()), Some{next}, Lg.Reg(s0, Mc.R.free())), Lg.Reg(s0, Mc.R.free()),
              Lg.reg.alloc(s0, r, R.Alloc.pages(s0), Mc.R.free(), hlt_r),
              (%Equal.sym(Bool, Nat.is_eq(r, Mc.R.free()), False{}, hr2) : {Bool.pick(Maybe<&2, U32>, _, Some{next}, Lg.Reg(s0, Mc.R.free())) == Lg.Reg(s0, Mc.R.free()) : Maybe<&2, U32>}; {==}))
            +esrf = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(s2, Mc.R.free()), Lg.Reg(s0, Mc.R.free()), erf)
            +hz2 = {(%Equal.sym(U32, Lg.St.reg(s2, Mc.R.free()), Lg.St.reg(s0, Mc.R.free()), esrf) : {U32.is_zero(_) == True{} : Bool}; hz) : {U32.is_zero(Lg.St.reg(s2, Mc.R.free())) == True{} : Bool}}
            +efree2 = cp.free_list_of_zero(U32.to_nat(U32.inc(next)), Lg.St.cells(s2), Lg.St.reg(s2, Mc.R.free()), hz2)
            +eapp2 = cp.app_nil_r(U32, Con{next, L})
            +hnd2 = K.bool.and_i(Bool.not(K.Mem(L, next)), Hp.V.nodup(L), K.bool.not_f(K.Mem(L, next), hnm), hndL)
            +hown2 = K.bool.and_i(Hp.V.own(x, s2, next), Hp.V.all.own(L, x, s2),
              K.bool.and_i(U32.is_le(Hp.Cx.fi(x), next), U32.is_lt(next, U32.inc(next)), hfinx, hlt_inc),
              cp.all_own_mono(L, x, s0, s2, hle_inc, hownL))
            +esub2 = Equal.trans(Nat, Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(Hp.Cx.fi(x))),
              Nat.sub(1n+U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))), 1n+Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))),
              Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(Hp.Cx.fi(x))), U32.to_nat(U32.inc(next)), 1n+U32.to_nat(next), einc),
              cp.nat_sub_succ_l(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(next), cp.u32_le_to_nat(Hp.Cx.fi(x), next, hfinx)))
            +elen2 = Equal.trans(Nat, 1n+List.length(&2, U32, L), 1n+Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))), Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(Hp.Cx.fi(x))),
              Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, L), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))), K.nat.is_eq_ok(List.length(&2, U32, L), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))), hlenL)),
              Equal.sym(Nat, Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(Hp.Cx.fi(x))), 1n+Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))), esub2))
            +hlen2 = {(%Equal.sym(Nat, 1n+List.length(&2, U32, L), Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(Hp.Cx.fi(x))), elen2) :
              {Nat.is_eq(_, Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool};
              K.nat.is_eq_refl(Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(Hp.Cx.fi(x))))) :
              {Nat.is_eq(1n+List.length(&2, U32, L), Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}}
            +hpt2 = {(%Equal.sym(Maybe<&2, List<&2, U32>>, Hp.V.free(s2), Some{[]}, efree2) : {Hp.Part.of(_, x, s2, Con{next, L}) == True{} : Bool};
              (%Equal.sym(List<&2, U32>, List.append(&2, U32, Con{next, L}, []), Con{next, L}, eapp2) :
                {Hp.V.nodup(_) && Hp.V.all.own(_, x, s2) && Nat.is_eq(List.length(&2, U32, _), Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool};
               K.bool.and_i(Hp.V.nodup(Con{next, L}) && Hp.V.all.own(Con{next, L}, x, s2),
                 Nat.is_eq(1n+List.length(&2, U32, L), Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(Hp.Cx.fi(x)))),
                 K.bool.and_i(Hp.V.nodup(Con{next, L}), Hp.V.all.own(Con{next, L}, x, s2), hnd2, hown2), hlen2))) :
              {Hp.Part(x, s2, Con{next, L}) == True{} : Bool}}
            +enr2 = Lg.nregs.alloc(s0, r, R.Alloc.pages(s0))
            +hfx2 = cp.fix_intro(x, s2, himg2b, eim, efi, himfi, cp.u32_le_trans(Hp.Cx.fi(x), next, U32.inc(next), hfinx, hle_inc), hnx2b,
              (%Equal.sym(Nat, Lg.St.nregs(s2), Lg.St.nregs(s0), enr2) : {Nat.is_eq(_, Mc.Mach.regs()) == True{} : Bool}; hnr),
              hon, ho, K.bool.or_l(U32.is_zero(Lg.St.reg(s2, Mc.R.free())), Cr.Cir.is_cell(Lg.St.reg(s2, Mc.R.free()), image, first, U32.inc(next)), hz2))
            +hrm2 = K.bool.and_i(Hp.Part(x, s2, Con{next, L}), Hp.Fix(x, s2), hpt2, hfx2)
            +enx_eq = Equal.trans(Nat, U32.to_nat(U32.inc(next)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(Hp.Cx.fi(x)))),
              Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
              Equal.sym(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(Hp.Cx.fi(x)))), U32.to_nat(U32.inc(next)),
                cp.nat_sub_add(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(U32.inc(next)), cp.u32_le_to_nat(Hp.Cx.fi(x), U32.inc(next), cp.u32_le_trans(Hp.Cx.fi(x), next, U32.inc(next), hfinx, hle_inc)))),
              Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(Hp.Cx.fi(x)), z), Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(Hp.Cx.fi(x))), 1n+List.length(&2, U32, L),
                Equal.sym(Nat, 1n+List.length(&2, U32, L), Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(Hp.Cx.fi(x))), elen2)))
            +hhw = {(%Equal.sym(Nat, U32.to_nat(U32.inc(next)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)), enx_eq) :
              {Nat.is_le(_, Nat.max(U32.to_nat(next), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))) == True{} : Bool};
              cp.nat_max_le_r(U32.to_nat(next), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))) :
              {Nat.is_le(U32.to_nat(U32.inc(next)), Nat.max(U32.to_nat(next), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))) == True{} : Bool}}
            +p12 = K.bool.and_i(Hp.Room(x, s2, Con{next, L}), Bool.not(K.Mem(L, next)), hrm2, K.bool.not_f(K.Mem(L, next), hnm))
            +p123 = K.bool.and_i(Hp.Room(x, s2, Con{next, L}) && Bool.not(K.Mem(L, next)), U32.is_le(Hp.Cx.fi(x), next), p12, hfinx)
            +p1234 = K.bool.and_i(Hp.Room(x, s2, Con{next, L}) && Bool.not(K.Mem(L, next)) && U32.is_le(Hp.Cx.fi(x), next), U32.is_le(next, U32.inc(next)), p123, hle_inc)
            K.bool.and_i(Hp.Room(x, s2, Con{next, L}) && Bool.not(K.Mem(L, next)) && U32.is_le(Hp.Cx.fi(x), next) && U32.is_le(next, U32.inc(next)),
              Nat.is_le(U32.to_nat(U32.inc(next)), Nat.max(U32.to_nat(next), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))), p1234, hhw))))

def cp.free_list_nz(+n: Nat, +m: Cr.Cir.Cells, +c: U32, +F: List<&2, U32>, -G: Type,
  +hnz: {U32.is_zero(c) == False{} : Bool},
  +hf: {Hp.Free.list(n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
  k: @+F2: List<&2, U32> -> @+eF: {F == Con{c, F2} : List<&2, U32>} ->
     @+hf2: {Hp.Free.list(n, m, Hp.Fd(1n, m, c)) == Some{F2} : Maybe<&2, List<&2, U32>>} -> G) -> G:
  match n:
    case 0n:
      +e1 = {(%hnz : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) :
        {None{} == Some{F} : Maybe<&2, List<&2, U32>>}}
      cp.none_ne_some(List<&2, U32>, G, F, e1)
    case 1n++j:
      K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.K.free()), G,
        hfr => (
          +e0 = {(%hnz :
            {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(j, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) :
            {Hp.V.free.step(False{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(j, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}}
          +e1 = {(%hfr :
            {Hp.V.free.step(False{}, _, c, Hp.Free.list(j, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; e0) :
            {Hp.V.cons(c, Hp.Free.list(j, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}}
          cp.free_cons_inv(Hp.Free.list(j, m, Hp.Fd(1n, m, c)), c, F, G, e1,
            F2 => hrec => eF => (
              +hf2 = {(%cp.nat_add_1(j) : {Hp.Free.list(_, m, Hp.Fd(1n, m, c)) == Some{F2} : Maybe<&2, List<&2, U32>>};
                cp.free_list_more(j, 1n, m, Hp.Fd(1n, m, c), F2, hrec)) : {Hp.Free.list(1n+j, m, Hp.Fd(1n, m, c)) == Some{F2} : Maybe<&2, List<&2, U32>>}}
              k(F2, eF, hf2)))),
        hnfr => (
          +e0 = {(%hnz :
            {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(j, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) :
            {Hp.V.free.step(False{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(j, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}}
          +e1 = {(%hnfr :
            {Hp.V.free.step(False{}, _, c, Hp.Free.list(j, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; e0) :
            {None{} == Some{F} : Maybe<&2, List<&2, U32>>}}
          cp.none_ne_some(List<&2, U32>, G, F, e1)))

def cp.free_head_zero_or_in(+n: Nat, +m: Cr.Cir.Cells, +c: U32, +F: List<&2, U32>,
  +hf: {Hp.Free.list(n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}) ->
  {U32.is_zero(c) || K.Mem(F, c) == True{} : Bool}:
  K.bool.case(U32.is_zero(c), {U32.is_zero(c) || K.Mem(F, c) == True{} : Bool},
    hz => K.bool.or_l(U32.is_zero(c), K.Mem(F, c), hz),
    hnz => cp.free_list_nz(n, m, c, F, {U32.is_zero(c) || K.Mem(F, c) == True{} : Bool}, hnz, hf,
      F2 => eF => _ => (
        %Equal.sym(List<&2, U32>, F, Con{c, F2}, eF) : {U32.is_zero(c) || K.Mem(_, c) == True{} : Bool}
        K.bool.or_r(U32.is_zero(c), U32.is_eq(c, c) || K.Mem(F2, c), K.bool.or_l(U32.is_eq(c, c), K.Mem(F2, c), cp.u32_eq_refl(c))))))

def cp.room_make_nz(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +cell: Cr.Cir.Cell,
  +hnz: {U32.is_zero(Lg.St.reg(st, Mc.R.free())) == False{} : Bool},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) && Bool.not(Nat.is_eq(r, Mc.R.free())) == True{} : Bool},
  +hrm: {Hp.Room(x, st, L) == True{} : Bool},
  +himg2: {Hp.ImgOK(x, Lg.St.cells(R.Make.st(st, r, cell))) == True{} : Bool}) ->
  {Hp.Room(x, R.Make.st(st, r, cell), Con{R.Alloc.cell(st), L}) &&
   Bool.not(K.Mem(L, R.Alloc.cell(st))) &&
   U32.is_le(Hp.Cx.fi(x), R.Alloc.cell(st)) &&
   U32.is_le(Lg.St.next(st), Lg.St.next(R.Make.st(st, r, cell))) &&
   Nat.is_le(U32.to_nat(Lg.St.next(R.Make.st(st, r, cell))), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +hpt = K.bool.and_l(Hp.Part(x, s0, L), Hp.Fix(x, s0), hrm)
      +hfx = K.bool.and_r(Hp.Part(x, s0, L), Hp.Fix(x, s0), hrm)
      +hr1 = K.bool.and_l(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.free())), hr)
      +hr2 = K.bool.not_t(Nat.is_eq(r, Mc.R.free()), K.bool.and_r(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.free())), hr))
      +f = Lg.St.reg(s0, Mc.R.free())
      %Equal.sym(Bool, U32.is_zero(f), False{}, hnz) :
        {Hp.Room(x, R.Alloc.put(R.Alloc.st.of(_, s0, r), Bool.pick(U32, _, next, f), cell), Con{Bool.pick(U32, _, next, f), L}) &&
         Bool.not(K.Mem(L, Bool.pick(U32, _, next, f))) &&
         U32.is_le(Hp.Cx.fi(x), Bool.pick(U32, _, next, f)) &&
         U32.is_le(next, Lg.St.next(R.Alloc.put(R.Alloc.st.of(_, s0, r), Bool.pick(U32, _, next, f), cell))) &&
         Nat.is_le(U32.to_nat(Lg.St.next(R.Alloc.put(R.Alloc.st.of(_, s0, r), Bool.pick(U32, _, next, f), cell))),
           Nat.max(U32.to_nat(next), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))) == True{} : Bool}
      +s_mid = Lg.St.set(Lg.St.set(s0, r, f), Mc.R.free(), Hp.Fd(1n, cells, f))
      +s2 = R.Alloc.put(R.Alloc.put(s_mid, f, Cr.Cir.Cell.zero()), f, cell)
      +himg2b = {(%hnz :
        {Hp.ImgOK(x, Lg.St.cells(R.Alloc.put(R.Alloc.st.of(_, s0, r), Bool.pick(U32, _, next, f), cell))) == True{} : Bool}; himg2) :
        {Hp.ImgOK(x, Lg.St.cells(s2)) == True{} : Bool}}
      cp.fix_elim(x, s0,
        {Hp.Room(x, s2, Con{f, L}) && Bool.not(K.Mem(L, f)) && U32.is_le(Hp.Cx.fi(x), f) &&
         U32.is_le(next, next) && Nat.is_le(U32.to_nat(next), Nat.max(U32.to_nat(next), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))) == True{} : Bool},
        hfx,
        _ => eim => efi => himfi => hfinx => hnx => hnr => hon => ho => _ =>
        cp.part_elim(Hp.V.free(s0), x, s0, L,
          {Hp.Room(x, s2, Con{f, L}) && Bool.not(K.Mem(L, f)) && U32.is_le(Hp.Cx.fi(x), f) &&
           U32.is_le(next, next) && Nat.is_le(U32.to_nat(next), Nat.max(U32.to_nat(next), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))) == True{} : Bool},
          hpt,
          F => er => hnd => hown => hlen =>
          cp.free_list_nz(U32.to_nat(next), cells, f, F,
            {Hp.Room(x, s2, Con{f, L}) && Bool.not(K.Mem(L, f)) && U32.is_le(Hp.Cx.fi(x), f) &&
             U32.is_le(next, next) && Nat.is_le(U32.to_nat(next), Nat.max(U32.to_nat(next), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))) == True{} : Bool},
            hnz, er,
            F2 => eF => hf2 => (
              +hnd_c = {(%eF : {Hp.V.nodup(List.append(&2, U32, L, _)) == True{} : Bool}; hnd) : {Hp.V.nodup(List.append(&2, U32, L, Con{f, F2})) == True{} : Bool}}
              +hnd2 = cp.nodup_move_head(L, f, F2, hnd_c)
              +hnm_all = K.bool.not_t(K.Mem(List.append(&2, U32, L, F2), f),
                K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, L, F2), f)), Hp.V.nodup(List.append(&2, U32, L, F2)), hnd2))
              +hnmL = K.bool.case(K.Mem(L, f), {K.Mem(L, f) == False{} : Bool},
                ht => K.bool.tf2({K.Mem(L, f) == False{} : Bool}, K.Mem(List.append(&2, U32, L, F2), f), cp.mem_app_l(L, F2, f, ht), hnm_all), hf => hf)
              +hnmF2 = K.bool.case(K.Mem(F2, f), {K.Mem(F2, f) == False{} : Bool},
                ht => K.bool.tf2({K.Mem(F2, f) == False{} : Bool}, K.Mem(List.append(&2, U32, L, F2), f), cp.mem_app_r(L, F2, f, ht), hnm_all), hf => hf)
              +hown_c = {(%eF : {Hp.V.all.own(List.append(&2, U32, L, _), x, s0) == True{} : Bool}; hown) : {Hp.V.all.own(List.append(&2, U32, L, Con{f, F2}), x, s0) == True{} : Bool}}
              +hownL = cp.all_own_app_l(L, Con{f, F2}, x, s0, hown_c)
              +hownF = cp.all_own_app_r(L, Con{f, F2}, x, s0, hown_c)
              +hown_f = K.bool.and_l(Hp.V.own(x, s0, f), Hp.V.all.own(F2, x, s0), hownF)
              +hownF2 = K.bool.and_r(Hp.V.own(x, s0, f), Hp.V.all.own(F2, x, s0), hownF)
              +hown2 = K.bool.and_i(Hp.V.own(x, s2, f), Hp.V.all.own(List.append(&2, U32, L, F2), x, s2),
                hown_f, cp.all_own_app_i(L, F2, x, s2, cp.all_own_next(L, x, s0, s2, {==}, hownL), cp.all_own_next(F2, x, s0, s2, {==}, hownF2)))
              +hfif = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), f), U32.is_lt(f, next), hown_f)
              +enr1 = Equal.trans(Nat, Lg.St.nregs(s_mid), Lg.St.nregs(Lg.St.set(s0, r, f)), Lg.St.nregs(s0),
                Lg.nregs.set(Lg.St.set(s0, r, f), Mc.R.free(), Hp.Fd(1n, cells, f)), Lg.nregs.set(s0, r, f))
              +hfree_lt = {(%Equal.sym(Nat, Lg.St.nregs(Lg.St.set(s0, r, f)), Mc.Mach.regs(),
                Equal.trans(Nat, Lg.St.nregs(Lg.St.set(s0, r, f)), Lg.St.nregs(s0), Mc.Mach.regs(), Lg.nregs.set(s0, r, f), K.nat.is_eq_ok(Lg.St.nregs(s0), Mc.Mach.regs(), hnr))) :
                {Nat.is_lt(Mc.R.free(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.free(), Lg.St.nregs(Lg.St.set(s0, r, f))) == True{} : Bool}}
              +erf2 = Lg.reg.set(Lg.St.set(s0, r, f), Mc.R.free(), Hp.Fd(1n, cells, f), Mc.R.free(), hfree_lt)
              +esrf2 = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(s2, Mc.R.free()), Some{Hp.Fd(1n, cells, f)}, erf2)
              +hf2_m1 = cp.free_list_put_out(U32.to_nat(next), cells, Hp.Fd(1n, cells, f), f, Cr.Cir.Cell.zero(), F2, hf2, hnmF2)
              +hf2_m2 = cp.free_list_put_out(U32.to_nat(next), Cr.Cir.Cells.set(cells, f, Cr.Cir.Cell.zero()), Hp.Fd(1n, cells, f), f, cell, F2, hf2_m1, hnmF2)
              +efree2 = {(%Equal.sym(U32, Lg.St.reg(s2, Mc.R.free()), Hp.Fd(1n, cells, f), esrf2) :
                {Hp.Free.list(U32.to_nat(next), Lg.St.cells(s2), _) == Some{F2} : Maybe<&2, List<&2, U32>>}; hf2_m2) :
                {Hp.V.free(s2) == Some{F2} : Maybe<&2, List<&2, U32>>}}
              +hlen_c = {(%eF : {Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, _)), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}; hlen) :
                {Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, Con{f, F2})), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}}
              +hlen2 = {(%Equal.sym(Nat, List.length(&2, U32, Con{f, List.append(&2, U32, L, F2)}), List.length(&2, U32, List.append(&2, U32, L, Con{f, F2})), cp.len_move_head(L, f, F2)) :
                {Nat.is_eq(_, Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}; hlen_c) :
                {Nat.is_eq(List.length(&2, U32, Con{f, List.append(&2, U32, L, F2)}), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}}
              +hpt2 = {(%Equal.sym(Maybe<&2, List<&2, U32>>, Hp.V.free(s2), Some{F2}, efree2) : {Hp.Part.of(_, x, s2, Con{f, L}) == True{} : Bool};
                K.bool.and_i(Hp.V.nodup(Con{f, List.append(&2, U32, L, F2)}) && Hp.V.all.own(Con{f, List.append(&2, U32, L, F2)}, x, s2),
                  Nat.is_eq(List.length(&2, U32, Con{f, List.append(&2, U32, L, F2)}), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))),
                  K.bool.and_i(Hp.V.nodup(Con{f, List.append(&2, U32, L, F2)}), Hp.V.all.own(Con{f, List.append(&2, U32, L, F2)}, x, s2), hnd2, hown2), hlen2)) :
                {Hp.Part(x, s2, Con{f, L}) == True{} : Bool}}
              +hfr2 = cp.or_elim(U32.is_zero(Hp.Fd(1n, cells, f)), K.Mem(F2, Hp.Fd(1n, cells, f)),
                {U32.is_zero(Lg.St.reg(s2, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(s2, Mc.R.free()), image, first, next) == True{} : Bool},
                cp.free_head_zero_or_in(U32.to_nat(next), cells, Hp.Fd(1n, cells, f), F2, hf2),
                hz3 => (%Equal.sym(U32, Lg.St.reg(s2, Mc.R.free()), Hp.Fd(1n, cells, f), esrf2) : {U32.is_zero(_) || Cr.Cir.is_cell(_, image, first, next) == True{} : Bool};
                  K.bool.or_l(U32.is_zero(Hp.Fd(1n, cells, f)), Cr.Cir.is_cell(Hp.Fd(1n, cells, f), image, first, next), hz3)),
                hm3 => (%Equal.sym(U32, Lg.St.reg(s2, Mc.R.free()), Hp.Fd(1n, cells, f), esrf2) : {U32.is_zero(_) || Cr.Cir.is_cell(_, image, first, next) == True{} : Bool};
                  K.bool.or_r(U32.is_zero(Hp.Fd(1n, cells, f)), Cr.Cir.is_cell(Hp.Fd(1n, cells, f), image, first, next),
                    cp.own_is_cell(x, s0, Hp.Fd(1n, cells, f), efi, cp.all_own_mem(F2, x, s0, Hp.Fd(1n, cells, f), hownF2, hm3)))))
              +hfx2 = cp.fix_intro(x, s2, himg2b, eim, efi, himfi, hfinx, hnx,
                (%Equal.sym(Nat, Lg.St.nregs(s_mid), Lg.St.nregs(s0), enr1) : {Nat.is_eq(_, Mc.Mach.regs()) == True{} : Bool}; hnr),
                hon, ho, hfr2)
              +hrm2 = K.bool.and_i(Hp.Part(x, s2, Con{f, L}), Hp.Fix(x, s2), hpt2, hfx2)
              +p12 = K.bool.and_i(Hp.Room(x, s2, Con{f, L}), Bool.not(K.Mem(L, f)), hrm2, K.bool.not_f(K.Mem(L, f), hnmL))
              +p123 = K.bool.and_i(Hp.Room(x, s2, Con{f, L}) && Bool.not(K.Mem(L, f)), U32.is_le(Hp.Cx.fi(x), f), p12, hfif)
              +p1234 = K.bool.and_i(Hp.Room(x, s2, Con{f, L}) && Bool.not(K.Mem(L, f)) && U32.is_le(Hp.Cx.fi(x), f), U32.is_le(next, next), p123, cp.u32_le_refl(next))
              K.bool.and_i(Hp.Room(x, s2, Con{f, L}) && Bool.not(K.Mem(L, f)) && U32.is_le(Hp.Cx.fi(x), f) && U32.is_le(next, next),
                Nat.is_le(U32.to_nat(next), Nat.max(U32.to_nat(next), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))),
                p1234, cp.nat_max_le_l(U32.to_nat(next), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L))))))))

def cp.room_make(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +cell: Cr.Cir.Cell,
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) && Bool.not(Nat.is_eq(r, Mc.R.free())) == True{} : Bool},
  +hrm: {Hp.Room(x, st, L) == True{} : Bool},
  +hnx2: {U32.is_le(Lg.St.next(R.Make.st(st, r, cell)), 214748364) == True{} : Bool},
  +himg2: {Hp.ImgOK(x, Lg.St.cells(R.Make.st(st, r, cell))) == True{} : Bool}) ->
  {Hp.Room(x, R.Make.st(st, r, cell), Con{R.Alloc.cell(st), L}) &&
   Bool.not(K.Mem(L, R.Alloc.cell(st))) &&
   U32.is_le(Hp.Cx.fi(x), R.Alloc.cell(st)) &&
   U32.is_le(Lg.St.next(st), Lg.St.next(R.Make.st(st, r, cell))) &&
   Nat.is_le(U32.to_nat(Lg.St.next(R.Make.st(st, r, cell))), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))) == True{} : Bool}:
  K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())),
    {Hp.Room(x, R.Make.st(st, r, cell), Con{R.Alloc.cell(st), L}) && Bool.not(K.Mem(L, R.Alloc.cell(st))) &&
     U32.is_le(Hp.Cx.fi(x), R.Alloc.cell(st)) && U32.is_le(Lg.St.next(st), Lg.St.next(R.Make.st(st, r, cell))) &&
     Nat.is_le(U32.to_nat(Lg.St.next(R.Make.st(st, r, cell))), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))) == True{} : Bool},
    hz => cp.room_make_zero(x, st, L, r, cell, hz, hr, hrm, hnx2, himg2),
    hnz => cp.room_make_nz(x, st, L, r, cell, hnz, hr, hrm, himg2))

def cp.room_release(+x: Hp.Cx, +st: Cr.Cir.State, +croot: U32, +L2: List<&2, U32>,
  +hrm: {Hp.Room(x, st, Con{croot, L2}) == True{} : Bool},
  +himg2: {Hp.ImgOK(x, Lg.St.cells(R.Release.st(st, croot))) == True{} : Bool}) ->
  {Hp.Room(x, R.Release.st(st, croot), L2) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +hpt = K.bool.and_l(Hp.Part(x, s0, Con{croot, L2}), Hp.Fix(x, s0), hrm)
      +hfx = K.bool.and_r(Hp.Part(x, s0, Con{croot, L2}), Hp.Fix(x, s0), hrm)
      +s1 = R.Release.st(s0, croot)
      +m1 = Cr.Cir.Cells.set(cells, croot, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(cells, croot), Mc.K.free()))
      +m2 = Cr.Cir.Cells.set(m1, croot, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, croot), Lg.St.reg(s0, Mc.R.free())))
      cp.fix_elim(x, s0, {Hp.Room(x, s1, L2) == True{} : Bool}, hfx,
        _ => eim => efi => himfi => hfinx => hnx => hnr => hon => ho => _ =>
        cp.part_elim(Hp.V.free(s0), x, s0, Con{croot, L2}, {Hp.Room(x, s1, L2) == True{} : Bool}, hpt,
          F => er => hnd => hown => hlen => (
            +hnd2 = cp.nodup_move_mid(L2, croot, F, hnd)
            +hown_c = K.bool.and_l(Hp.V.own(x, s0, croot), Hp.V.all.own(List.append(&2, U32, L2, F), x, s0), hown)
            +hown_r = K.bool.and_r(Hp.V.own(x, s0, croot), Hp.V.all.own(List.append(&2, U32, L2, F), x, s0), hown)
            +hown2 = cp.all_own_app_i(L2, Con{croot, F}, x, s1, cp.all_own_next(L2, x, s0, s1, {==}, cp.all_own_app_l(L2, F, x, s0, hown_r)),
              K.bool.and_i(Hp.V.own(x, s1, croot), Hp.V.all.own(F, x, s1), hown_c, cp.all_own_next(F, x, s0, s1, {==}, cp.all_own_app_r(L2, F, x, s0, hown_r))))
            +hnm_all = K.bool.not_t(K.Mem(List.append(&2, U32, L2, F), croot),
              K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, L2, F), croot)), Hp.V.nodup(List.append(&2, U32, L2, F)), hnd))
            +hnmF = K.bool.case(K.Mem(F, croot), {K.Mem(F, croot) == False{} : Bool},
              ht => K.bool.tf2({K.Mem(F, croot) == False{} : Bool}, K.Mem(List.append(&2, U32, L2, F), croot), cp.mem_app_r(L2, F, croot, ht), hnm_all), hf => hf)
            +elen_eq = K.nat.is_eq_ok(List.length(&2, U32, Con{croot, List.append(&2, U32, L2, F)}), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))), hlen)
            +hF_lt_nx = N.le_trans(1n+List.length(&2, U32, F), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))), U32.to_nat(next),
              N.le_rw_r(1n+List.length(&2, U32, F), 1n+List.length(&2, U32, List.append(&2, U32, L2, F)), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))), elen_eq,
                HpV.view.nat.le_succ_both(List.length(&2, U32, F), List.length(&2, U32, List.append(&2, U32, L2, F)),
                  N.le_rw_r(List.length(&2, U32, F), Nat.add(List.length(&2, U32, L2), List.length(&2, U32, F)), List.length(&2, U32, List.append(&2, U32, L2, F)),
                    Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, L2, F)), Nat.add(List.length(&2, U32, L2), List.length(&2, U32, F)), cp.len_app(U32, L2, F)),
                    N.le_add_l(List.length(&2, U32, L2), List.length(&2, U32, F))))),
              N.le_rw_r(Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))), Nat.add(U32.to_nat(Hp.Cx.fi(x)), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))), U32.to_nat(next),
                cp.nat_sub_add(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(next), cp.u32_le_to_nat(Hp.Cx.fi(x), next, hfinx)),
                N.le_add_l(U32.to_nat(Hp.Cx.fi(x)), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))))))
            +esum = cp.nat_sub_add(1n+List.length(&2, U32, F), U32.to_nat(next), hF_lt_nx)
            +hfl_m1 = cp.free_list_put_out(List.length(&2, U32, F), cells, Lg.St.reg(s0, Mc.R.free()), croot,
              Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(cells, croot), Mc.K.free()), F, cp.free_list_len(U32.to_nat(next), cells, Lg.St.reg(s0, Mc.R.free()), F, er), hnmF)
            +hfl_m2 = cp.free_list_put_out(List.length(&2, U32, F), m1, Lg.St.reg(s0, Mc.R.free()), croot,
              Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, croot), Lg.St.reg(s0, Mc.R.free())), F, hfl_m1, hnmF)
            +hc_nz = cp.u32_ne_sym(0, croot, cp.u32_ne_of_lt(0, croot, cp.u32_lt_le_trans(0, Hp.Cx.fi(x), croot,
              cp.u32_lt_of_nat(0, Hp.Cx.fi(x), N.le_trans(1n, 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), N.le_zero(U32.to_nat(Hp.Cx.im(x))), cp.u32_lt_to_nat(Hp.Cx.im(x), Hp.Cx.fi(x), himfi))),
              K.bool.and_l(U32.is_le(Hp.Cx.fi(x), croot), U32.is_lt(croot, next), hown_c))))
            +eg2 = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, croot),
              Bool.pick(Cr.Cir.Cell, U32.is_eq(croot, croot), Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, croot), Lg.St.reg(s0, Mc.R.free())), Cr.Cir.Cells.get(m1, croot)),
              Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, croot), Lg.St.reg(s0, Mc.R.free())),
              Lg.cells.get_set(m1, croot, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, croot), Lg.St.reg(s0, Mc.R.free())), croot),
              (%Equal.sym(Bool, U32.is_eq(croot, croot), True{}, cp.u32_eq_refl(croot)) :
                {Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, croot), Lg.St.reg(s0, Mc.R.free())), Cr.Cir.Cells.get(m1, croot)) == Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, croot), Lg.St.reg(s0, Mc.R.free())) : Cr.Cir.Cell}; {==}))
            +eg1 = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m1, croot),
              Bool.pick(Cr.Cir.Cell, U32.is_eq(croot, croot), Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(cells, croot), Mc.K.free()), Cr.Cir.Cells.get(cells, croot)),
              Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(cells, croot), Mc.K.free()),
              Lg.cells.get_set(cells, croot, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(cells, croot), Mc.K.free()), croot),
              (%Equal.sym(Bool, U32.is_eq(croot, croot), True{}, cp.u32_eq_refl(croot)) :
                {Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(cells, croot), Mc.K.free()), Cr.Cir.Cells.get(cells, croot)) == Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(cells, croot), Mc.K.free()) : Cr.Cir.Cell}; {==}))
            +ef0 = Equal.trans(U32, Hp.Fd(0n, m2, croot), Cr.Cir.Cell.get(0n, Cr.Cir.Cells.get(m1, croot)), Mc.K.free(),
              Equal.trans(U32, Hp.Fd(0n, m2, croot), Cr.Cir.Cell.get(0n, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, croot), Lg.St.reg(s0, Mc.R.free()))), Cr.Cir.Cell.get(0n, Cr.Cir.Cells.get(m1, croot)),
                Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, croot), Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, croot), Lg.St.reg(s0, Mc.R.free())), eg2),
                Lg.cell.get_set(1n, Cr.Cir.Cells.get(m1, croot), Lg.St.reg(s0, Mc.R.free()), 0n, {==}, {==})),
              Equal.trans(U32, Cr.Cir.Cell.get(0n, Cr.Cir.Cells.get(m1, croot)), Cr.Cir.Cell.get(0n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(cells, croot), Mc.K.free())), Mc.K.free(),
                Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m1, croot), Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(cells, croot), Mc.K.free()), eg1),
                Lg.cell.get_set(0n, Cr.Cir.Cells.get(cells, croot), Mc.K.free(), 0n, {==}, {==})))
            +ef1 = Equal.trans(U32, Hp.Fd(1n, m2, croot), Cr.Cir.Cell.get(1n, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, croot), Lg.St.reg(s0, Mc.R.free()))), Lg.St.reg(s0, Mc.R.free()),
              Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, croot), Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, croot), Lg.St.reg(s0, Mc.R.free())), eg2),
              Lg.cell.get_set(1n, Cr.Cir.Cells.get(m1, croot), Lg.St.reg(s0, Mc.R.free()), 1n, {==}, {==}))
            +hfl_c = {(%Equal.sym(Bool, U32.is_zero(croot), False{}, hc_nz) :
              {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m2, croot), Mc.K.free()), croot, Hp.Free.list(List.length(&2, U32, F), m2, Hp.Fd(1n, m2, croot))) == Some{Con{croot, F}} : Maybe<&2, List<&2, U32>>};
              (%Equal.sym(U32, Hp.Fd(0n, m2, croot), Mc.K.free(), ef0) :
                {Hp.V.free.step(False{}, U32.is_eq(U32.and(_, 63), Mc.K.free()), croot, Hp.Free.list(List.length(&2, U32, F), m2, Hp.Fd(1n, m2, croot))) == Some{Con{croot, F}} : Maybe<&2, List<&2, U32>>};
              (%Equal.sym(U32, Hp.Fd(1n, m2, croot), Lg.St.reg(s0, Mc.R.free()), ef1) :
                {Hp.V.cons(croot, Hp.Free.list(List.length(&2, U32, F), m2, _)) == Some{Con{croot, F}} : Maybe<&2, List<&2, U32>>};
              (%Equal.sym(Maybe<&2, List<&2, U32>>, Hp.Free.list(List.length(&2, U32, F), m2, Lg.St.reg(s0, Mc.R.free())), Some{F}, hfl_m2) :
                {Hp.V.cons(croot, _) == Some{Con{croot, F}} : Maybe<&2, List<&2, U32>>}; {==})))) :
              {Hp.Free.list(1n+List.length(&2, U32, F), m2, croot) == Some{Con{croot, F}} : Maybe<&2, List<&2, U32>>}}
            +hfl_nx = {(%esum : {Hp.Free.list(_, m2, croot) == Some{Con{croot, F}} : Maybe<&2, List<&2, U32>>};
              cp.free_list_more(1n+List.length(&2, U32, F), Nat.sub(U32.to_nat(next), 1n+List.length(&2, U32, F)), m2, croot, Con{croot, F}, hfl_c)) :
              {Hp.Free.list(U32.to_nat(next), m2, croot) == Some{Con{croot, F}} : Maybe<&2, List<&2, U32>>}}
            +hfr_lt = {(%Equal.sym(Nat, Lg.St.nregs(s0), Mc.Mach.regs(), K.nat.is_eq_ok(Lg.St.nregs(s0), Mc.Mach.regs(), hnr)) : {Nat.is_lt(Mc.R.free(), _) == True{} : Bool}; {==}) :
              {Nat.is_lt(Mc.R.free(), Lg.St.nregs(Lg.St.store(Lg.St.store(s0, 0n, croot, Mc.K.free()), 1n, croot, Lg.St.reg(s0, Mc.R.free())))) == True{} : Bool}}
            +erf1 = Lg.reg.set(Lg.St.store(Lg.St.store(s0, 0n, croot, Mc.K.free()), 1n, croot, Lg.St.reg(s0, Mc.R.free())), Mc.R.free(), croot, Mc.R.free(), hfr_lt)
            +esrf1 = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(s1, Mc.R.free()), Some{croot}, erf1)
            +efree1 = {(%Equal.sym(U32, Lg.St.reg(s1, Mc.R.free()), croot, esrf1) : {Hp.Free.list(U32.to_nat(next), m2, _) == Some{Con{croot, F}} : Maybe<&2, List<&2, U32>>}; hfl_nx) :
              {Hp.V.free(s1) == Some{Con{croot, F}} : Maybe<&2, List<&2, U32>>}}
            +hlen2 = {(%cp.len_move_head(L2, croot, F) : {Nat.is_eq(_, Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}; hlen) :
              {Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L2, Con{croot, F})), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}}
            +hpt1 = {(%Equal.sym(Maybe<&2, List<&2, U32>>, Hp.V.free(s1), Some{Con{croot, F}}, efree1) : {Hp.Part.of(_, x, s1, L2) == True{} : Bool};
              K.bool.and_i(Hp.V.nodup(List.append(&2, U32, L2, Con{croot, F})) && Hp.V.all.own(List.append(&2, U32, L2, Con{croot, F}), x, s1),
                Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L2, Con{croot, F})), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))),
                K.bool.and_i(Hp.V.nodup(List.append(&2, U32, L2, Con{croot, F})), Hp.V.all.own(List.append(&2, U32, L2, Con{croot, F}), x, s1), hnd2, hown2), hlen2)) :
              {Hp.Part(x, s1, L2) == True{} : Bool}}
            +enr1 = Lg.nregs.set(Lg.St.store(Lg.St.store(s0, 0n, croot, Mc.K.free()), 1n, croot, Lg.St.reg(s0, Mc.R.free())), Mc.R.free(), croot)
            +hfr1 = {(%Equal.sym(U32, Lg.St.reg(s1, Mc.R.free()), croot, esrf1) :
              {U32.is_zero(_) || Cr.Cir.is_cell(_, image, first, next) == True{} : Bool};
              K.bool.or_r(U32.is_zero(croot), Cr.Cir.is_cell(croot, image, first, next), cp.own_is_cell(x, s0, croot, efi, hown_c))) :
              {U32.is_zero(Lg.St.reg(s1, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(s1, Mc.R.free()), image, first, next) == True{} : Bool}}
            +hfx1 = cp.fix_intro(x, s1, himg2, eim, efi, himfi, hfinx, hnx,
              (%Equal.sym(Nat, Lg.St.nregs(s1), Lg.St.nregs(s0), enr1) : {Nat.is_eq(_, Mc.Mach.regs()) == True{} : Bool}; hnr),
              hon, ho, hfr1)
            K.bool.and_i(Hp.Part(x, s1, L2), Hp.Fix(x, s1), hpt1, hfx1))))

# --- Stat preservation ---

def cp.stat_go_put_nonstat(+n: Nat, +c: U32, +m: Cr.Cir.Cells, +o: U32, +cell: Cr.Cir.Cell,
  +hns: {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, cell), Mc.F.static()), 0) == False{} : Bool}) ->
  N.Le(R.Stat.go(n, Cr.Cir.Cells.set(m, o, cell), c), R.Stat.go(n, m, c)):
  match n:
    case 0n:
      Unit{}
    case 1n+k:
      +m2 = Cr.Cir.Cells.set(m, o, cell)
      +ih = cp.stat_go_put_nonstat(k, U32.inc(c), m, o, cell, hns)
      +hbit = K.bool.case(U32.is_eq(o, c),
        N.Le(Bool.pick(Nat, Hp.Fl(m2, c, Mc.F.static()), 1n, 0n), Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)),
        heq => (
          +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c), Bool.pick(Cr.Cir.Cell, U32.is_eq(o, c), cell, Cr.Cir.Cells.get(m, c)), cell,
            Lg.cells.get_set(m, o, cell, c),
            (%Equal.sym(Bool, U32.is_eq(o, c), True{}, heq) : {Bool.pick(Cr.Cir.Cell, _, cell, Cr.Cir.Cells.get(m, c)) == cell : Cr.Cir.Cell}; {==}))
          +efl = Equal.trans(Bool, Hp.Fl(m2, c, Mc.F.static()), U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, cell), Mc.F.static()), 0), False{},
            Equal.cong(Cr.Cir.Cell, Bool, z => U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.static()), 0), Cr.Cir.Cells.get(m2, c), cell, eg), hns)
          %Equal.sym(Bool, Hp.Fl(m2, c, Mc.F.static()), False{}, efl) :
            N.Le(Bool.pick(Nat, _, 1n, 0n), Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n))
          N.le_zero(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n))),
        hne => (
          +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c), Bool.pick(Cr.Cir.Cell, U32.is_eq(o, c), cell, Cr.Cir.Cells.get(m, c)), Cr.Cir.Cells.get(m, c),
            Lg.cells.get_set(m, o, cell, c),
            (%Equal.sym(Bool, U32.is_eq(o, c), False{}, hne) : {Bool.pick(Cr.Cir.Cell, _, cell, Cr.Cir.Cells.get(m, c)) == Cr.Cir.Cells.get(m, c) : Cr.Cir.Cell}; {==}))
          %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg) :
            N.Le(Bool.pick(Nat, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.static()), 0), 1n, 0n), Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n))
          N.le_refl(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n))))
      cp.nat_le_add_both(Bool.pick(Nat, Hp.Fl(m2, c, Mc.F.static()), 1n, 0n), Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n),
        R.Stat.go(k, m2, U32.inc(c)), R.Stat.go(k, m, U32.inc(c)), hbit, ih)

def cp.stat_go_store1(+n: Nat, +c: U32, +m: Cr.Cir.Cells, +o: U32, +v: U32) ->
  {R.Stat.go(n, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c) == R.Stat.go(n, m, c) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
      +e0 = cp.same_fds(m, m2, c, {Hp.Fd(0n, m2, c) == Hp.Fd(0n, m, c) : U32}, cp.vsame_store1(m, o, v, c), a => _ => _ => _ => a)
      %Equal.sym(U32, Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0) :
        {Nat.add(Bool.pick(Nat, U32.is_ne(U32.and(_, Mc.F.static()), 0), 1n, 0n), R.Stat.go(k, m2, U32.inc(c))) ==
         Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), R.Stat.go(k, m, U32.inc(c))) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), z),
        R.Stat.go(k, m2, U32.inc(c)), R.Stat.go(k, m, U32.inc(c)), cp.stat_go_store1(k, U32.inc(c), m, o, v))

def cp.stat_go_succ_nonstat(+n: Nat, +c: U32, +m: Cr.Cir.Cells, +last: U32, +lim: U32,
  +el: {U32.to_nat(last) == Nat.add(U32.to_nat(c), n) : Nat},
  +hb: N.Le(Nat.add(U32.to_nat(c), n), U32.to_nat(lim)),
  +hns: {Hp.Fl(m, last, Mc.F.static()) == False{} : Bool}) ->
  {R.Stat.go(1n+n, m, c) == R.Stat.go(n, m, c) : Nat}:
  match n:
    case 0n:
      +ec = cp.u32_to_nat_inj(last, c, Equal.trans(Nat, U32.to_nat(last), Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), el, N.add_zero(U32.to_nat(c))))
      +hns_c = {(%ec : {Hp.Fl(m, _, Mc.F.static()) == False{} : Bool}; hns) : {Hp.Fl(m, c, Mc.F.static()) == False{} : Bool}}
      %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.static()), False{}, hns_c) : {Nat.add(Bool.pick(Nat, _, 1n, 0n), 0n) == 0n : Nat}
      {==}
    case 1n++k:
      +hsb = N.le_trans(1n+U32.to_nat(c), Nat.add(U32.to_nat(c), 1n+k), U32.to_nat(lim),
        N.le_rw_l(Nat.add(U32.to_nat(c), 1n), 1n+U32.to_nat(c), Nat.add(U32.to_nat(c), 1n+k), cp.nat_add_1(U32.to_nat(c)),
          cp.nat_le_add_both(U32.to_nat(c), U32.to_nat(c), 1n, 1n+k, N.le_refl(U32.to_nat(c)), N.le_zero(k))), hb)
      +einc = HpV.view.u32.inc_exact(c, lim, cp.u32_lt_of_nat(c, lim, hsb))
      +eadd = Equal.trans(Nat, Nat.add(U32.to_nat(c), 1n+k), 1n+Nat.add(U32.to_nat(c), k), Nat.add(U32.to_nat(U32.inc(c)), k),
        N.add_succ_r(U32.to_nat(c), k), Equal.cong(Nat, Nat, z => Nat.add(z, k), 1n+U32.to_nat(c), U32.to_nat(U32.inc(c)), Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc)))
      +el2 = Equal.trans(Nat, U32.to_nat(last), Nat.add(U32.to_nat(c), 1n+k), Nat.add(U32.to_nat(U32.inc(c)), k), el, eadd)
      +hb2 = N.le_rw_l(Nat.add(U32.to_nat(c), 1n+k), Nat.add(U32.to_nat(U32.inc(c)), k), U32.to_nat(lim), eadd, hb)
      Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), z),
        R.Stat.go(1n+k, m, U32.inc(c)), R.Stat.go(k, m, U32.inc(c)), cp.stat_go_succ_nonstat(k, U32.inc(c), m, last, lim, el2, hb2, hns))

def cp.stat_set(+st: Cr.Cir.State, +r: Nat, +v: U32) -> {R.Stat(Lg.St.set(st, r, v)) == R.Stat(st) : Nat}:
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def cp.stat_store1(+st: Cr.Cir.State, +o: U32, +v: U32) -> {R.Stat(Lg.St.store(st, 1n, o, v)) == R.Stat(st) : Nat}:
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      cp.stat_go_store1(Nat.sub(U32.to_nat(next), U32.to_nat(first)), first, cells, o, v)

def cp.stat_store_nonstat(+st: Cr.Cir.State, +k: Nat, +o: U32, +v: U32,
  +hns: {Hp.Fl(Lg.St.cells(Lg.St.store(st, k, o, v)), o, Mc.F.static()) == False{} : Bool}) ->
  {Nat.is_le(R.Stat(Lg.St.store(st, k, o, v)), R.Stat(st)) == True{} : Bool}:
  match st:
    case Cr.Cir.State{regs, +cells, +next, +first, image, pages, limit, input, out, outn}:
      +nc = Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cells, o), v)
      +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(cells, o, nc), o),
        Bool.pick(Cr.Cir.Cell, U32.is_eq(o, o), nc, Cr.Cir.Cells.get(cells, o)), nc,
        Lg.cells.get_set(cells, o, nc, o),
        (%Equal.sym(Bool, U32.is_eq(o, o), True{}, cp.u32_eq_refl(o)) : {Bool.pick(Cr.Cir.Cell, _, nc, Cr.Cir.Cells.get(cells, o)) == nc : Cr.Cir.Cell}; {==}))
      +hns2 = {(%eg : {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.static()), 0) == False{} : Bool}; hns) :
        {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, nc), Mc.F.static()), 0) == False{} : Bool}}
      HpV.view.nat.le_from_T(R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), Cr.Cir.Cells.set(cells, o, nc), first),
        R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), cells, first),
        cp.stat_go_put_nonstat(Nat.sub(U32.to_nat(next), U32.to_nat(first)), first, cells, o, nc, hns2))

def cp.stat_make_nonstat(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +cell: Cr.Cir.Cell,
  +hrm: {Hp.Room(x, st, L) == True{} : Bool},
  +hns: {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, cell), Mc.F.static()), 0) == False{} : Bool}) ->
  {Nat.is_le(R.Stat(R.Make.st(st, r, cell)), R.Stat(st)) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +hfx = K.bool.and_r(Hp.Part(x, s0, L), Hp.Fix(x, s0), hrm)
      cp.fix_elim(x, s0, {Nat.is_le(R.Stat(R.Make.st(s0, r, cell)), R.Stat(s0)) == True{} : Bool}, hfx,
        _ => _ => efi => _ => hfinx => hnx => _ => _ => _ => _ => (
          +ef = cp.u32_is_eq_ok(Hp.Cx.fi(x), first, efi)
          +hfn = {(%ef : {U32.is_le(_, next) == True{} : Bool}; hfinx) : {U32.is_le(first, next) == True{} : Bool}}
          K.bool.case(U32.is_zero(Lg.St.reg(s0, Mc.R.free())),
            {Nat.is_le(R.Stat(R.Make.st(s0, r, cell)), R.Stat(s0)) == True{} : Bool},
            hz => (
              %Equal.sym(Bool, U32.is_zero(Lg.St.reg(s0, Mc.R.free())), True{}, hz) :
                {Nat.is_le(R.Stat(R.Alloc.put(R.Alloc.st.of(_, s0, r), Bool.pick(U32, _, next, Lg.St.reg(s0, Mc.R.free())), cell)), R.Stat(s0)) == True{} : Bool}
              +m1 = Cr.Cir.Cells.set(cells, next, Cr.Cir.Cell.zero())
              +m2 = Cr.Cir.Cells.set(m1, next, cell)
              +einc = HpV.view.u32.inc_exact(next, 214748365, cp.u32_le_lt_trans(next, 214748364, 214748365, hnx, {==}))
              +esub = Equal.trans(Nat, Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(first)),
                Nat.sub(1n+U32.to_nat(next), U32.to_nat(first)), 1n+Nat.sub(U32.to_nat(next), U32.to_nat(first)),
                Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(first)), U32.to_nat(U32.inc(next)), 1n+U32.to_nat(next), einc),
                cp.nat_sub_succ_l(U32.to_nat(first), U32.to_nat(next), cp.u32_le_to_nat(first, next, hfn)))
              +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, next), Bool.pick(Cr.Cir.Cell, U32.is_eq(next, next), cell, Cr.Cir.Cells.get(m1, next)), cell,
                Lg.cells.get_set(m1, next, cell, next),
                (%Equal.sym(Bool, U32.is_eq(next, next), True{}, cp.u32_eq_refl(next)) : {Bool.pick(Cr.Cir.Cell, _, cell, Cr.Cir.Cells.get(m1, next)) == cell : Cr.Cir.Cell}; {==}))
              +hns_m2 = Equal.trans(Bool, Hp.Fl(m2, next, Mc.F.static()), U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, cell), Mc.F.static()), 0), False{},
                Equal.cong(Cr.Cir.Cell, Bool, z => U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.static()), 0), Cr.Cir.Cells.get(m2, next), cell, eg), hns)
              +eadd = cp.nat_sub_add(U32.to_nat(first), U32.to_nat(next), cp.u32_le_to_nat(first, next, hfn))
              +esucc = cp.stat_go_succ_nonstat(Nat.sub(U32.to_nat(next), U32.to_nat(first)), first, m2, next, next,
                Equal.sym(Nat, Nat.add(U32.to_nat(first), Nat.sub(U32.to_nat(next), U32.to_nat(first))), U32.to_nat(next), eadd),
                N.le_rw_l(U32.to_nat(next), Nat.add(U32.to_nat(first), Nat.sub(U32.to_nat(next), U32.to_nat(first))), U32.to_nat(next),
                  Equal.sym(Nat, Nat.add(U32.to_nat(first), Nat.sub(U32.to_nat(next), U32.to_nat(first))), U32.to_nat(next), eadd), N.le_refl(U32.to_nat(next))), hns_m2)
              +h1 = cp.stat_go_put_nonstat(Nat.sub(U32.to_nat(next), U32.to_nat(first)), first, m1, next, cell, hns)
              +h2 = cp.stat_go_put_nonstat(Nat.sub(U32.to_nat(next), U32.to_nat(first)), first, cells, next, Cr.Cir.Cell.zero(), {==})
              +h12 = N.le_trans(R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m2, first),
                R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m1, first),
                R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), cells, first), h1, h2)
              +h3 = N.le_rw_l(R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m2, first),
                R.Stat.go(Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(first)), m2, first),
                R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), cells, first),
                Equal.sym(Nat, R.Stat.go(Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(first)), m2, first), R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m2, first),
                  Equal.trans(Nat, R.Stat.go(Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(first)), m2, first),
                    R.Stat.go(1n+Nat.sub(U32.to_nat(next), U32.to_nat(first)), m2, first),
                    R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m2, first),
                    Equal.cong(Nat, Nat, z => R.Stat.go(z, m2, first), Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(first)), 1n+Nat.sub(U32.to_nat(next), U32.to_nat(first)), esub), esucc)),
                h12)
              HpV.view.nat.le_from_T(R.Stat.go(Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(first)), m2, first),
                R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), cells, first), h3)),
            hnz => (
              +f = Lg.St.reg(s0, Mc.R.free())
              %Equal.sym(Bool, U32.is_zero(f), False{}, hnz) :
                {Nat.is_le(R.Stat(R.Alloc.put(R.Alloc.st.of(_, s0, r), Bool.pick(U32, _, next, f), cell)), R.Stat(s0)) == True{} : Bool}
              +m1 = Cr.Cir.Cells.set(cells, f, Cr.Cir.Cell.zero())
              +m2 = Cr.Cir.Cells.set(m1, f, cell)
              +h1 = cp.stat_go_put_nonstat(Nat.sub(U32.to_nat(next), U32.to_nat(first)), first, m1, f, cell, hns)
              +h2 = cp.stat_go_put_nonstat(Nat.sub(U32.to_nat(next), U32.to_nat(first)), first, cells, f, Cr.Cir.Cell.zero(), {==})
              HpV.view.nat.le_from_T(R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m2, first),
                R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), cells, first),
                N.le_trans(R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m2, first),
                  R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m1, first),
                  R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), cells, first), h1, h2))))))

def cp.stat_release(+st: Cr.Cir.State, +c: U32) -> {Nat.is_le(R.Stat(R.Release.st(st, c)), R.Stat(st)) == True{} : Bool}:
  +s1 = Lg.St.store(st, 0n, c, Mc.K.free())
  +s2 = Lg.St.store(s1, 1n, c, Lg.St.reg(st, Mc.R.free()))
  +s3 = Lg.St.set(s2, Mc.R.free(), c)
  +e32 = cp.stat_set(s2, Mc.R.free(), c)
  +e21 = cp.stat_store1(s1, c, Lg.St.reg(st, Mc.R.free()))
  +m0 = Lg.St.cells(st)
  +nc = Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m0, c), Mc.K.free())
  +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Lg.St.cells(s1), c),
    Bool.pick(Cr.Cir.Cell, U32.is_eq(c, c), nc, Cr.Cir.Cells.get(m0, c)), nc,
    Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Lg.St.cells(s1), c), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m0, c, nc), c),
      Bool.pick(Cr.Cir.Cell, U32.is_eq(c, c), nc, Cr.Cir.Cells.get(m0, c)),
      Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, c), Lg.St.cells(s1), Cr.Cir.Cells.set(m0, c, nc), Lg.cells.store(st, 0n, c, Mc.K.free())),
      Lg.cells.get_set(m0, c, nc, c)),
    (%Equal.sym(Bool, U32.is_eq(c, c), True{}, cp.u32_eq_refl(c)) : {Bool.pick(Cr.Cir.Cell, _, nc, Cr.Cir.Cells.get(m0, c)) == nc : Cr.Cir.Cell}; {==}))
  +ef0 = Equal.trans(U32, Hp.Fd(0n, Lg.St.cells(s1), c), Cr.Cir.Cell.get(0n, nc), Mc.K.free(),
    Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(Lg.St.cells(s1), c), nc, eg),
    Lg.cell.get_set(0n, Cr.Cir.Cells.get(m0, c), Mc.K.free(), 0n, {==}, {==}))
  +hns1 = Equal.trans(Bool, Hp.Fl(Lg.St.cells(s1), c, Mc.F.static()), U32.is_ne(U32.and(Mc.K.free(), Mc.F.static()), 0), False{},
    Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, Lg.St.cells(s1), c), Mc.K.free(), ef0), {==})
  +h10 = cp.stat_store_nonstat(st, 0n, c, Mc.K.free(), hns1)
  %Equal.sym(Nat, R.Stat(s3), R.Stat(s1), Equal.trans(Nat, R.Stat(s3), R.Stat(s2), R.Stat(s1), e32, e21)) :
    {Nat.is_le(_, R.Stat(st)) == True{} : Bool}
  h10

# =============================================================================
# Section 4: Bit/Cells/Eval helpers, Tot combinators, and Atomic Routines
# =============================================================================

# --- Bit / Word / U32 / Cells helpers ---

def cp.word_and_all1(+n: Nat, a: Word(n)) -> {Word.and(n, a, Word.not(n, K.word.zero(n))) == a : Word(n)}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{ab, at}:
          %Equal.sym(Bool, Bool.and(ab, True{}), ab, cp.and_r_true(ab)) :
            {WCon{_, Word.and(p, at, Word.not(p, K.word.zero(p)))} == WCon{ab, at} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), z => WCon{ab, z}, Word.and(p, at, Word.not(p, K.word.zero(p))), at,
            cp.word_and_all1(p, at))

def cp.u32_and_all1(+a: U32) -> {U32.and(a, 4294967295) == a : U32}:
  match a:
    case U32{w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, w, Word.not(32n, K.word.zero(32n))), w,
        cp.word_and_all1(32n, w))

def cp.pick_1(+a: U32, +b: U32) -> {U32.or(U32.and(a, 4294967295), U32.and(b, 0)) == a : U32}:
  Equal.trans(U32, U32.or(U32.and(a, 4294967295), U32.and(b, 0)), U32.or(a, 0), a,
    (%Equal.sym(U32, U32.and(a, 4294967295), a, cp.u32_and_all1(a)) :
      {U32.or(_, U32.and(b, 0)) == U32.or(a, 0) : U32};
     Equal.cong(U32, U32, z => U32.or(a, z), U32.and(b, 0), 0, Hs.mask.and_zero(b))),
    Hs.mask.or_zero(a))

def cp.pick_0(+a: U32, +b: U32) -> {U32.or(U32.and(a, 0), U32.and(b, 4294967295)) == b : U32}:
  Equal.trans(U32, U32.or(U32.and(a, 0), U32.and(b, 4294967295)), U32.or(0, b), b,
    (%Equal.sym(U32, U32.and(a, 0), 0, Hs.mask.and_zero(a)) :
      {U32.or(_, U32.and(b, 4294967295)) == U32.or(0, b) : U32};
     Equal.cong(U32, U32, z => U32.or(0, z), U32.and(b, 4294967295), b, cp.u32_and_all1(b))),
    Hs.mask.zero_or(b))

def cp.word_and_zero_r(+n: Nat, a: Word(n)) -> {Word.and(n, a, K.word.zero(n)) == K.word.zero(n) : Word(n)}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{ab, at}:
          %Equal.sym(Bool, Bool.and(ab, False{}), False{}, cp.and_r_false(ab)) :
            {WCon{_, Word.and(p, at, K.word.zero(p))} == WCon{False{}, K.word.zero(p)} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, at, K.word.zero(p)), K.word.zero(p),
            cp.word_and_zero_r(p, at))

def cp.word_or_zero_l(+n: Nat, a: Word(n)) -> {Word.or(n, K.word.zero(n), a) == a : Word(n)}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{ab, at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{ab, z}, Word.or(p, K.word.zero(p), at), at,
            cp.word_or_zero_l(p, at))

def cp.u32_and_255_parts(+h: U32) ->
  {U32.and(h, 255) == U32.or(U32.and(h, 63), U32.shln(U32.and(U32.shrn(h, 6n), 3), 6n)) : U32}:
  match h:
    case U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, w}}}}}}}}}:
      +w2 = Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, w))))))
      +lhs_t = {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, K.word.zero(24n)}}}}}}}}} : U32}
      +lo_t = {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{False{}, WCon{False{}, K.word.zero(24n)}}}}}}}}} : U32}
      +hi_t = {U32{WCon{b6, WCon{b7, K.word.zero(30n)}}} : U32}
      +e_lhs = {(%Equal.sym(Bool, Bool.and(b0, True{}), b0, cp.and_r_true(b0)) :
        {U32{WCon{_, WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, w, K.word.zero(24n))}}}}}}}}} == lhs_t : U32};
        %Equal.sym(Bool, Bool.and(b1, True{}), b1, cp.and_r_true(b1)) :
        {U32{WCon{b0, WCon{_, WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, w, K.word.zero(24n))}}}}}}}}} == lhs_t : U32};
        %Equal.sym(Bool, Bool.and(b2, True{}), b2, cp.and_r_true(b2)) :
        {U32{WCon{b0, WCon{b1, WCon{_, WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, w, K.word.zero(24n))}}}}}}}}} == lhs_t : U32};
        %Equal.sym(Bool, Bool.and(b3, True{}), b3, cp.and_r_true(b3)) :
        {U32{WCon{b0, WCon{b1, WCon{b2, WCon{_, WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, w, K.word.zero(24n))}}}}}}}}} == lhs_t : U32};
        %Equal.sym(Bool, Bool.and(b4, True{}), b4, cp.and_r_true(b4)) :
        {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{_, WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, w, K.word.zero(24n))}}}}}}}}} == lhs_t : U32};
        %Equal.sym(Bool, Bool.and(b5, True{}), b5, cp.and_r_true(b5)) :
        {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{_, WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, w, K.word.zero(24n))}}}}}}}}} == lhs_t : U32};
        %Equal.sym(Bool, Bool.and(b6, True{}), b6, cp.and_r_true(b6)) :
        {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{_, WCon{Bool.and(b7, True{}), Word.and(24n, w, K.word.zero(24n))}}}}}}}}} == lhs_t : U32};
        %Equal.sym(Bool, Bool.and(b7, True{}), b7, cp.and_r_true(b7)) :
        {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{_, Word.and(24n, w, K.word.zero(24n))}}}}}}}}} == lhs_t : U32};
        %Equal.sym(Word(24n), Word.and(24n, w, K.word.zero(24n)), K.word.zero(24n), cp.word_and_zero_r(24n, w)) :
        {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, _}}}}}}}}} == lhs_t : U32}; {==}) :
        {U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, w}}}}}}}}}, 255) == lhs_t : U32}}
      +e_lo = {(%Equal.sym(Bool, Bool.and(b0, True{}), b0, cp.and_r_true(b0)) :
        {U32{WCon{_, WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), Word.and(24n, w, K.word.zero(24n))}}}}}}}}} == lo_t : U32};
        %Equal.sym(Bool, Bool.and(b1, True{}), b1, cp.and_r_true(b1)) :
        {U32{WCon{b0, WCon{_, WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), Word.and(24n, w, K.word.zero(24n))}}}}}}}}} == lo_t : U32};
        %Equal.sym(Bool, Bool.and(b2, True{}), b2, cp.and_r_true(b2)) :
        {U32{WCon{b0, WCon{b1, WCon{_, WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), Word.and(24n, w, K.word.zero(24n))}}}}}}}}} == lo_t : U32};
        %Equal.sym(Bool, Bool.and(b3, True{}), b3, cp.and_r_true(b3)) :
        {U32{WCon{b0, WCon{b1, WCon{b2, WCon{_, WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), Word.and(24n, w, K.word.zero(24n))}}}}}}}}} == lo_t : U32};
        %Equal.sym(Bool, Bool.and(b4, True{}), b4, cp.and_r_true(b4)) :
        {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{_, WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), Word.and(24n, w, K.word.zero(24n))}}}}}}}}} == lo_t : U32};
        %Equal.sym(Bool, Bool.and(b5, True{}), b5, cp.and_r_true(b5)) :
        {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{_, WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), Word.and(24n, w, K.word.zero(24n))}}}}}}}}} == lo_t : U32};
        %Equal.sym(Bool, Bool.and(b6, False{}), False{}, cp.and_r_false(b6)) :
        {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{_, WCon{Bool.and(b7, False{}), Word.and(24n, w, K.word.zero(24n))}}}}}}}}} == lo_t : U32};
        %Equal.sym(Bool, Bool.and(b7, False{}), False{}, cp.and_r_false(b7)) :
        {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{False{}, WCon{_, Word.and(24n, w, K.word.zero(24n))}}}}}}}}} == lo_t : U32};
        %Equal.sym(Word(24n), Word.and(24n, w, K.word.zero(24n)), K.word.zero(24n), cp.word_and_zero_r(24n, w)) :
        {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{False{}, WCon{False{}, _}}}}}}}}} == lo_t : U32}; {==}) :
        {U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, w}}}}}}}}}, 63) == lo_t : U32}}
      +e_hi = {(%Equal.sym(Bool, Bool.and(b6, True{}), b6, cp.and_r_true(b6)) :
        {U32{WCon{_, WCon{Bool.and(b7, True{}), Word.and(30n, w2, K.word.zero(30n))}}} == hi_t : U32};
        %Equal.sym(Bool, Bool.and(b7, True{}), b7, cp.and_r_true(b7)) :
        {U32{WCon{b6, WCon{_, Word.and(30n, w2, K.word.zero(30n))}}} == hi_t : U32};
        %Equal.sym(Word(30n), Word.and(30n, w2, K.word.zero(30n)), K.word.zero(30n), cp.word_and_zero_r(30n, w2)) :
        {U32{WCon{b6, WCon{b7, _}}} == hi_t : U32}; {==}) :
        {U32.and(U32.shrn(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, w}}}}}}}}}, 6n), 3) == hi_t : U32}}
      +e_or = {(%Equal.sym(Bool, Bool.or(b0, False{}), b0, cp.or_r_false(b0)) :
        {U32{WCon{_, WCon{Bool.or(b1, False{}), WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{b6, WCon{b7, Word.or(24n, K.word.zero(24n), K.word.zero(24n))}}}}}}}}} == lhs_t : U32};
        %Equal.sym(Bool, Bool.or(b1, False{}), b1, cp.or_r_false(b1)) :
        {U32{WCon{b0, WCon{_, WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{b6, WCon{b7, Word.or(24n, K.word.zero(24n), K.word.zero(24n))}}}}}}}}} == lhs_t : U32};
        %Equal.sym(Bool, Bool.or(b2, False{}), b2, cp.or_r_false(b2)) :
        {U32{WCon{b0, WCon{b1, WCon{_, WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{b6, WCon{b7, Word.or(24n, K.word.zero(24n), K.word.zero(24n))}}}}}}}}} == lhs_t : U32};
        %Equal.sym(Bool, Bool.or(b3, False{}), b3, cp.or_r_false(b3)) :
        {U32{WCon{b0, WCon{b1, WCon{b2, WCon{_, WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{b6, WCon{b7, Word.or(24n, K.word.zero(24n), K.word.zero(24n))}}}}}}}}} == lhs_t : U32};
        %Equal.sym(Bool, Bool.or(b4, False{}), b4, cp.or_r_false(b4)) :
        {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{_, WCon{Bool.or(b5, False{}), WCon{b6, WCon{b7, Word.or(24n, K.word.zero(24n), K.word.zero(24n))}}}}}}}}} == lhs_t : U32};
        %Equal.sym(Bool, Bool.or(b5, False{}), b5, cp.or_r_false(b5)) :
        {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{_, WCon{b6, WCon{b7, Word.or(24n, K.word.zero(24n), K.word.zero(24n))}}}}}}}}} == lhs_t : U32};
        %Equal.sym(Word(24n), Word.or(24n, K.word.zero(24n), K.word.zero(24n)), K.word.zero(24n), cp.word_or_zero_l(24n, K.word.zero(24n))) :
        {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, _}}}}}}}}} == lhs_t : U32}; {==}) :
        {U32.or(lo_t, U32.shln(hi_t, 6n)) == lhs_t : U32}}
      +e_rhs = Equal.trans(U32,
        U32.or(U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, w}}}}}}}}}, 63),
               U32.shln(U32.and(U32.shrn(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, w}}}}}}}}}, 6n), 3), 6n)),
        U32.or(lo_t, U32.shln(hi_t, 6n)), lhs_t,
        Equal.trans(U32,
          U32.or(U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, w}}}}}}}}}, 63),
                 U32.shln(U32.and(U32.shrn(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, w}}}}}}}}}, 6n), 3), 6n)),
          U32.or(lo_t, U32.shln(U32.and(U32.shrn(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, w}}}}}}}}}, 6n), 3), 6n)),
          U32.or(lo_t, U32.shln(hi_t, 6n)),
          Equal.cong(U32, U32, z => U32.or(z, U32.shln(U32.and(U32.shrn(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, w}}}}}}}}}, 6n), 3), 6n)),
            U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, w}}}}}}}}}, 63), lo_t, e_lo),
          Equal.cong(U32, U32, z => U32.or(lo_t, U32.shln(z, 6n)),
            U32.and(U32.shrn(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, w}}}}}}}}}, 6n), 3), hi_t, e_hi)),
        e_or)
      Equal.trans(U32,
        U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, w}}}}}}}}}, 255), lhs_t,
        U32.or(U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, w}}}}}}}}}, 63),
               U32.shln(U32.and(U32.shrn(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, w}}}}}}}}}, 6n), 3), 6n)),
        e_lhs, Equal.sym(U32,
          U32.or(U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, w}}}}}}}}}, 63),
                 U32.shln(U32.and(U32.shrn(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, w}}}}}}}}}, 6n), 3), 6n)),
          lhs_t, e_rhs))

def cp.u32_shrn_13_le(+h: U32) -> {U32.is_le(U32.shrn(h, 13n), 524287) == True{} : Bool}:
  +hlt = cp.u32_lt_to_nat(U32.shrn(h, 13n), 524288, cp.u32_shrn_13_lt(h))
  +hle = N.le_rw_r(1n+U32.to_nat(U32.shrn(h, 13n)), U32.to_nat(524288), 1n+U32.to_nat(524287),
    Equal.sym(Nat, 1n+U32.to_nat(524287), U32.to_nat(524288),
      Equal.sym(Nat, U32.to_nat(U32.inc(524287)), 1n+U32.to_nat(524287), HpV.view.u32.inc_exact(524287, 524288, {==}))), hlt)
  cp.u32_le_of_nat(U32.shrn(h, 13n), 524287, hle)

def cp.u32_and_3_lt(+a: U32) -> {U32.is_lt(U32.and(a, 3), 4) == True{} : Bool}:
  match a:
    case U32{WCon{False{}, WCon{False{}, w}}}:
      %Equal.sym(Word(30n), Word.and(30n, w, K.word.zero(30n)), K.word.zero(30n), cp.word_and_zero_r(30n, w)) :
        {U32.is_lt(U32{WCon{False{}, WCon{False{}, _}}}, 4) == True{} : Bool}
      {==}
    case U32{WCon{True{}, WCon{False{}, w}}}:
      %Equal.sym(Word(30n), Word.and(30n, w, K.word.zero(30n)), K.word.zero(30n), cp.word_and_zero_r(30n, w)) :
        {U32.is_lt(U32{WCon{True{}, WCon{False{}, _}}}, 4) == True{} : Bool}
      {==}
    case U32{WCon{False{}, WCon{True{}, w}}}:
      %Equal.sym(Word(30n), Word.and(30n, w, K.word.zero(30n)), K.word.zero(30n), cp.word_and_zero_r(30n, w)) :
        {U32.is_lt(U32{WCon{False{}, WCon{True{}, _}}}, 4) == True{} : Bool}
      {==}
    case U32{WCon{True{}, WCon{True{}, w}}}:
      %Equal.sym(Word(30n), Word.and(30n, w, K.word.zero(30n)), K.word.zero(30n), cp.word_and_zero_r(30n, w)) :
        {U32.is_lt(U32{WCon{True{}, WCon{True{}, _}}}, 4) == True{} : Bool}
      {==}

def cp.u32_lt_64_of_19(+tg: U32, +h: {U32.is_lt(tg, 19) == True{} : Bool}) -> {U32.is_lt(tg, 64) == True{} : Bool}:
  cp.u32_le_lt_trans(tg, 19, 64, cp.u32_le_of_nat(tg, 19, N.weaken(U32.to_nat(tg), U32.to_nat(19), cp.u32_lt_to_nat(tg, 19, h))), {==})

def cp.cells_set_same_at(+n: Nat, w: Word(n), m: Cr.Cir.Cells, +c1: Cr.Cir.Cell, +c2: Cr.Cir.Cell) ->
  {Cr.Cir.Cells.set.at(n, w, Cr.Cir.Cells.set.at(n, w, m, c1), c2) == Cr.Cir.Cells.set.at(n, w, m, c2) : Cr.Cir.Cells}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{False{}, t}:
          match m:
            case Cr.Cir.Cells.node{lo, hi}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{z, hi},
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, lo, c1), c2), Cr.Cir.Cells.set.at(p, t, lo, c2),
                cp.cells_set_same_at(p, t, lo, c1, c2))
            case Cr.Cir.Cells.none{}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{z, Cr.Cir.Cells.none{}},
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, c1), c2), Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, c2),
                cp.cells_set_same_at(p, t, Cr.Cir.Cells.none{}, c1, c2))
            case Cr.Cir.Cells.one{_}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{z, Cr.Cir.Cells.none{}},
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, c1), c2), Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, c2),
                cp.cells_set_same_at(p, t, Cr.Cir.Cells.none{}, c1, c2))
        case WCon{True{}, t}:
          match m:
            case Cr.Cir.Cells.node{lo, hi}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{lo, z},
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, hi, c1), c2), Cr.Cir.Cells.set.at(p, t, hi, c2),
                cp.cells_set_same_at(p, t, hi, c1, c2))
            case Cr.Cir.Cells.none{}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{Cr.Cir.Cells.none{}, z},
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, c1), c2), Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, c2),
                cp.cells_set_same_at(p, t, Cr.Cir.Cells.none{}, c1, c2))
            case Cr.Cir.Cells.one{_}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{Cr.Cir.Cells.none{}, z},
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, c1), c2), Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, c2),
                cp.cells_set_same_at(p, t, Cr.Cir.Cells.none{}, c1, c2))

def cp.cells_set_same(+m: Cr.Cir.Cells, +i: U32, +c1: Cr.Cir.Cell, +c2: Cr.Cir.Cell) ->
  {Cr.Cir.Cells.set(Cr.Cir.Cells.set(m, i, c1), i, c2) == Cr.Cir.Cells.set(m, i, c2) : Cr.Cir.Cells}:
  match i:
    case U32{w}:
      cp.cells_set_same_at(32n, w, m, c1, c2)

# --- Table helpers ---

def cp.tbl_add_bounds_go(n: Nat, +tg: U32, +en: {U32.to_nat(tg) == n : Nat}, hlt: N.Le(1n+n, 19n)) ->
  {U32.is_zero(U32.add(Mc.I.table(), tg)) == False{} : Bool} & {U32.is_le(U32.add(Mc.I.table(), tg), 290) == True{} : Bool}:
  match n:
    case 0n:
      +et = cp.u32_to_nat_inj(tg, 0, en)
      %Equal.sym(U32, tg, 0, et) : {U32.is_zero(U32.add(Mc.I.table(), _)) == False{} : Bool} & {U32.is_le(U32.add(Mc.I.table(), _), 290) == True{} : Bool}
      ({==}, {==})
    case 1n:
      +et = cp.u32_to_nat_inj(tg, 1, en)
      %Equal.sym(U32, tg, 1, et) : {U32.is_zero(U32.add(Mc.I.table(), _)) == False{} : Bool} & {U32.is_le(U32.add(Mc.I.table(), _), 290) == True{} : Bool}
      ({==}, {==})
    case 2n:
      +et = cp.u32_to_nat_inj(tg, 2, en)
      %Equal.sym(U32, tg, 2, et) : {U32.is_zero(U32.add(Mc.I.table(), _)) == False{} : Bool} & {U32.is_le(U32.add(Mc.I.table(), _), 290) == True{} : Bool}
      ({==}, {==})
    case 3n:
      +et = cp.u32_to_nat_inj(tg, 3, en)
      %Equal.sym(U32, tg, 3, et) : {U32.is_zero(U32.add(Mc.I.table(), _)) == False{} : Bool} & {U32.is_le(U32.add(Mc.I.table(), _), 290) == True{} : Bool}
      ({==}, {==})
    case 4n:
      +et = cp.u32_to_nat_inj(tg, 4, en)
      %Equal.sym(U32, tg, 4, et) : {U32.is_zero(U32.add(Mc.I.table(), _)) == False{} : Bool} & {U32.is_le(U32.add(Mc.I.table(), _), 290) == True{} : Bool}
      ({==}, {==})
    case 5n:
      +et = cp.u32_to_nat_inj(tg, 5, en)
      %Equal.sym(U32, tg, 5, et) : {U32.is_zero(U32.add(Mc.I.table(), _)) == False{} : Bool} & {U32.is_le(U32.add(Mc.I.table(), _), 290) == True{} : Bool}
      ({==}, {==})
    case 6n:
      +et = cp.u32_to_nat_inj(tg, 6, en)
      %Equal.sym(U32, tg, 6, et) : {U32.is_zero(U32.add(Mc.I.table(), _)) == False{} : Bool} & {U32.is_le(U32.add(Mc.I.table(), _), 290) == True{} : Bool}
      ({==}, {==})
    case 7n:
      +et = cp.u32_to_nat_inj(tg, 7, en)
      %Equal.sym(U32, tg, 7, et) : {U32.is_zero(U32.add(Mc.I.table(), _)) == False{} : Bool} & {U32.is_le(U32.add(Mc.I.table(), _), 290) == True{} : Bool}
      ({==}, {==})
    case 8n:
      +et = cp.u32_to_nat_inj(tg, 8, en)
      %Equal.sym(U32, tg, 8, et) : {U32.is_zero(U32.add(Mc.I.table(), _)) == False{} : Bool} & {U32.is_le(U32.add(Mc.I.table(), _), 290) == True{} : Bool}
      ({==}, {==})
    case 9n:
      +et = cp.u32_to_nat_inj(tg, 9, en)
      %Equal.sym(U32, tg, 9, et) : {U32.is_zero(U32.add(Mc.I.table(), _)) == False{} : Bool} & {U32.is_le(U32.add(Mc.I.table(), _), 290) == True{} : Bool}
      ({==}, {==})
    case 10n:
      +et = cp.u32_to_nat_inj(tg, 10, en)
      %Equal.sym(U32, tg, 10, et) : {U32.is_zero(U32.add(Mc.I.table(), _)) == False{} : Bool} & {U32.is_le(U32.add(Mc.I.table(), _), 290) == True{} : Bool}
      ({==}, {==})
    case 11n:
      +et = cp.u32_to_nat_inj(tg, 11, en)
      %Equal.sym(U32, tg, 11, et) : {U32.is_zero(U32.add(Mc.I.table(), _)) == False{} : Bool} & {U32.is_le(U32.add(Mc.I.table(), _), 290) == True{} : Bool}
      ({==}, {==})
    case 12n:
      +et = cp.u32_to_nat_inj(tg, 12, en)
      %Equal.sym(U32, tg, 12, et) : {U32.is_zero(U32.add(Mc.I.table(), _)) == False{} : Bool} & {U32.is_le(U32.add(Mc.I.table(), _), 290) == True{} : Bool}
      ({==}, {==})
    case 13n:
      +et = cp.u32_to_nat_inj(tg, 13, en)
      %Equal.sym(U32, tg, 13, et) : {U32.is_zero(U32.add(Mc.I.table(), _)) == False{} : Bool} & {U32.is_le(U32.add(Mc.I.table(), _), 290) == True{} : Bool}
      ({==}, {==})
    case 14n:
      +et = cp.u32_to_nat_inj(tg, 14, en)
      %Equal.sym(U32, tg, 14, et) : {U32.is_zero(U32.add(Mc.I.table(), _)) == False{} : Bool} & {U32.is_le(U32.add(Mc.I.table(), _), 290) == True{} : Bool}
      ({==}, {==})
    case 15n:
      +et = cp.u32_to_nat_inj(tg, 15, en)
      %Equal.sym(U32, tg, 15, et) : {U32.is_zero(U32.add(Mc.I.table(), _)) == False{} : Bool} & {U32.is_le(U32.add(Mc.I.table(), _), 290) == True{} : Bool}
      ({==}, {==})
    case 16n:
      +et = cp.u32_to_nat_inj(tg, 16, en)
      %Equal.sym(U32, tg, 16, et) : {U32.is_zero(U32.add(Mc.I.table(), _)) == False{} : Bool} & {U32.is_le(U32.add(Mc.I.table(), _), 290) == True{} : Bool}
      ({==}, {==})
    case 17n:
      +et = cp.u32_to_nat_inj(tg, 17, en)
      %Equal.sym(U32, tg, 17, et) : {U32.is_zero(U32.add(Mc.I.table(), _)) == False{} : Bool} & {U32.is_le(U32.add(Mc.I.table(), _), 290) == True{} : Bool}
      ({==}, {==})
    case 18n:
      +et = cp.u32_to_nat_inj(tg, 18, en)
      %Equal.sym(U32, tg, 18, et) : {U32.is_zero(U32.add(Mc.I.table(), _)) == False{} : Bool} & {U32.is_le(U32.add(Mc.I.table(), _), 290) == True{} : Bool}
      ({==}, {==})
    case 19n+_:
      Empty.absurd({U32.is_zero(U32.add(Mc.I.table(), tg)) == False{} : Bool} & {U32.is_le(U32.add(Mc.I.table(), tg), 290) == True{} : Bool}, hlt)

def cp.tbl_cell_is_cell(+x: Hp.Cx, +st: Cr.Cir.State, +tg: U32,
  +hfx: {Hp.Fix(x, st) == True{} : Bool}, +htg: {U32.is_lt(tg, 19) == True{} : Bool}) ->
  {Lg.St.is_cell(st, U32.add(Mc.I.table(), tg)) == True{} : Bool}:
  cp.fix_elim(x, st, {Lg.St.is_cell(st, U32.add(Mc.I.table(), tg)) == True{} : Bool}, hfx,
    himg => eim => _ => _ => _ => _ => _ => _ => _ => _ => (
      +h290_b = K.bool.and_l(U32.is_le(290, Hp.Cx.im(x)) &&
        Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(st)) &&
        Hp.ImgOK.table(Mc.Img.table([]), Lg.St.cells(st), Mc.I.table()),
        Hp.ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(st), Mc.I.book()), himg)
      +h290_a = K.bool.and_l(U32.is_le(290, Hp.Cx.im(x)) &&
        Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(st)),
        Hp.ImgOK.table(Mc.Img.table([]), Lg.St.cells(st), Mc.I.table()), h290_b)
      +h290 = K.bool.and_l(U32.is_le(290, Hp.Cx.im(x)),
        Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(st)), h290_a)
      cp.pair_case({U32.is_zero(U32.add(Mc.I.table(), tg)) == False{} : Bool},
        {U32.is_le(U32.add(Mc.I.table(), tg), 290) == True{} : Bool},
        {Lg.St.is_cell(st, U32.add(Mc.I.table(), tg)) == True{} : Bool},
        cp.tbl_add_bounds_go(U32.to_nat(tg), tg, {==}, cp.u32_lt_to_nat(tg, 19, htg)),
        hnz => hle290 => (
          +hle_im = cp.u32_le_trans(U32.add(Mc.I.table(), tg), 290, Hp.Cx.im(x), hle290, h290)
          +hle_st = {(%cp.u32_is_eq_ok(Hp.Cx.im(x), Lg.St.image(st), eim) : {U32.is_le(U32.add(Mc.I.table(), tg), _) == True{} : Bool}; hle_im) :
            {U32.is_le(U32.add(Mc.I.table(), tg), Lg.St.image(st)) == True{} : Bool}}
          K.bool.or_l(Bool.not(U32.is_zero(U32.add(Mc.I.table(), tg))) && U32.is_le(U32.add(Mc.I.table(), tg), Lg.St.image(st)),
            U32.is_le(Lg.St.first(st), U32.add(Mc.I.table(), tg)) && U32.is_lt(U32.add(Mc.I.table(), tg), Lg.St.next(st)),
            K.bool.and_i(Bool.not(U32.is_zero(U32.add(Mc.I.table(), tg))), U32.is_le(U32.add(Mc.I.table(), tg), Lg.St.image(st)),
              K.bool.not_f(U32.is_zero(U32.add(Mc.I.table(), tg)), hnz), hle_st))))))

def cp.tbl_elim(+x: Hp.Cx, +m: Cr.Cir.Cells, +tg: U32, -G: Type,
  +himg: {Hp.ImgOK(x, m) == True{} : Bool}, +htg: {U32.is_lt(tg, 19) == True{} : Bool},
  f: @+em: {Hp.Fd(2n, m, U32.add(Mc.I.table(), tg)) == Hs.Tbl.mask(tg) : U32} ->
     @+eb2: {U32.and(Hp.Fd(3n, m, U32.add(Mc.I.table(), tg)), 3) == U32.from_nat(Hs.Tbl.bind(tg, 2n)) : U32} ->
     @+eb3: {U32.and(U32.shrn(Hp.Fd(3n, m, U32.add(Mc.I.table(), tg)), 2n), 3) == U32.from_nat(Hs.Tbl.bind(tg, 3n)) : U32} ->
     @+eb4: {U32.and(U32.shrn(Hp.Fd(3n, m, U32.add(Mc.I.table(), tg)), 4n), 3) == U32.from_nat(Hs.Tbl.bind(tg, 4n)) : U32} -> G) -> G:
  +c = U32.add(Mc.I.table(), tg)
  +ht = I.img.table(x, m, tg, himg, htg)
  +h4 = K.bool.and_l(U32.is_eq(Hp.Fd(2n, m, c), Hs.Tbl.mask(tg)) &&
    Nat.is_eq(U32.to_nat(U32.and(Hp.Fd(3n, m, c), 3)), Hs.Tbl.bind(tg, 2n)) &&
    Nat.is_eq(U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, c), 2n), 3)), Hs.Tbl.bind(tg, 3n)) &&
    Nat.is_eq(U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, c), 4n), 3)), Hs.Tbl.bind(tg, 4n)),
    Hp.V.beq(U32.is_ne(Hp.Fd(4n, m, c), 0), Hs.Tbl.former(tg)), ht)
  +h3 = K.bool.and_l(U32.is_eq(Hp.Fd(2n, m, c), Hs.Tbl.mask(tg)) &&
    Nat.is_eq(U32.to_nat(U32.and(Hp.Fd(3n, m, c), 3)), Hs.Tbl.bind(tg, 2n)) &&
    Nat.is_eq(U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, c), 2n), 3)), Hs.Tbl.bind(tg, 3n)),
    Nat.is_eq(U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, c), 4n), 3)), Hs.Tbl.bind(tg, 4n)), h4)
  +hb4 = K.bool.and_r(U32.is_eq(Hp.Fd(2n, m, c), Hs.Tbl.mask(tg)) &&
    Nat.is_eq(U32.to_nat(U32.and(Hp.Fd(3n, m, c), 3)), Hs.Tbl.bind(tg, 2n)) &&
    Nat.is_eq(U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, c), 2n), 3)), Hs.Tbl.bind(tg, 3n)),
    Nat.is_eq(U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, c), 4n), 3)), Hs.Tbl.bind(tg, 4n)), h4)
  +h2 = K.bool.and_l(U32.is_eq(Hp.Fd(2n, m, c), Hs.Tbl.mask(tg)) &&
    Nat.is_eq(U32.to_nat(U32.and(Hp.Fd(3n, m, c), 3)), Hs.Tbl.bind(tg, 2n)),
    Nat.is_eq(U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, c), 2n), 3)), Hs.Tbl.bind(tg, 3n)), h3)
  +hb3 = K.bool.and_r(U32.is_eq(Hp.Fd(2n, m, c), Hs.Tbl.mask(tg)) &&
    Nat.is_eq(U32.to_nat(U32.and(Hp.Fd(3n, m, c), 3)), Hs.Tbl.bind(tg, 2n)),
    Nat.is_eq(U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, c), 2n), 3)), Hs.Tbl.bind(tg, 3n)), h3)
  +hm = K.bool.and_l(U32.is_eq(Hp.Fd(2n, m, c), Hs.Tbl.mask(tg)),
    Nat.is_eq(U32.to_nat(U32.and(Hp.Fd(3n, m, c), 3)), Hs.Tbl.bind(tg, 2n)), h2)
  +hb2 = K.bool.and_r(U32.is_eq(Hp.Fd(2n, m, c), Hs.Tbl.mask(tg)),
    Nat.is_eq(U32.to_nat(U32.and(Hp.Fd(3n, m, c), 3)), Hs.Tbl.bind(tg, 2n)), h2)
  +eb2 = Equal.trans(U32, U32.and(Hp.Fd(3n, m, c), 3), U32.from_nat(U32.to_nat(U32.and(Hp.Fd(3n, m, c), 3))), U32.from_nat(Hs.Tbl.bind(tg, 2n)),
    Equal.sym(U32, U32.from_nat(U32.to_nat(U32.and(Hp.Fd(3n, m, c), 3))), U32.and(Hp.Fd(3n, m, c), 3), cp.u32_to_nat_from_nat(U32.and(Hp.Fd(3n, m, c), 3))),
    Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(U32.and(Hp.Fd(3n, m, c), 3)), Hs.Tbl.bind(tg, 2n), K.nat.is_eq_ok(U32.to_nat(U32.and(Hp.Fd(3n, m, c), 3)), Hs.Tbl.bind(tg, 2n), hb2)))
  +eb3 = Equal.trans(U32, U32.and(U32.shrn(Hp.Fd(3n, m, c), 2n), 3), U32.from_nat(U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, c), 2n), 3))), U32.from_nat(Hs.Tbl.bind(tg, 3n)),
    Equal.sym(U32, U32.from_nat(U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, c), 2n), 3))), U32.and(U32.shrn(Hp.Fd(3n, m, c), 2n), 3), cp.u32_to_nat_from_nat(U32.and(U32.shrn(Hp.Fd(3n, m, c), 2n), 3))),
    Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, c), 2n), 3)), Hs.Tbl.bind(tg, 3n), K.nat.is_eq_ok(U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, c), 2n), 3)), Hs.Tbl.bind(tg, 3n), hb3)))
  +eb4 = Equal.trans(U32, U32.and(U32.shrn(Hp.Fd(3n, m, c), 4n), 3), U32.from_nat(U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, c), 4n), 3))), U32.from_nat(Hs.Tbl.bind(tg, 4n)),
    Equal.sym(U32, U32.from_nat(U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, c), 4n), 3))), U32.and(U32.shrn(Hp.Fd(3n, m, c), 4n), 3), cp.u32_to_nat_from_nat(U32.and(U32.shrn(Hp.Fd(3n, m, c), 4n), 3))),
    Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, c), 4n), 3)), Hs.Tbl.bind(tg, 4n), K.nat.is_eq_ok(U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, c), 4n), 3)), Hs.Tbl.bind(tg, 4n), hb4)))
  f(cp.u32_is_eq_ok(Hp.Fd(2n, m, c), Hs.Tbl.mask(tg), hm), eb2, eb3, eb4)

def cp.tbl_bind_le_3(+tg: U32, +k: Nat) -> N.Le(Hs.Tbl.bind(tg, k), 3n):
  +v = U32.and(U32.shrn(Cr.Cir.Cell.get(3n, Hs.Tbl.cell(tg)), Nat.mul(2n, Nat.sub(k, 2n))), 3)
  +hl = cp.u32_lt_to_nat(v, 4, cp.u32_and_3_lt(U32.shrn(Cr.Cir.Cell.get(3n, Hs.Tbl.cell(tg)), Nat.mul(2n, Nat.sub(k, 2n)))))
  hl

# --- with_regs & Regs.kept helpers ---

def cp.with_regs(st: Cr.Cir.State, regs2: List<&2, U32>) -> Cr.Cir.State:
  match st:
    case Cr.Cir.State{_, cells, next, first, image, pages, limit, input, out, outn}:
      Cr.Cir.State{regs2, cells, next, first, image, pages, limit, input, out, outn}

def cp.with_regs_self(st: Cr.Cir.State) -> {cp.with_regs(st, Lg.St.regs(st)) == st : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def cp.with_regs_set(st: Cr.Cir.State, +rs: List<&2, U32>, +r: Nat, +v: U32) ->
  {Lg.St.set(cp.with_regs(st, rs), r, v) == cp.with_regs(st, List.set(&2, U32, rs, r, v)) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{_, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def cp.with_regs_cells(st: Cr.Cir.State, +rs: List<&2, U32>) ->
  {Lg.St.cells(cp.with_regs(st, rs)) == Lg.St.cells(st) : Cr.Cir.Cells}:
  match st:
    case Cr.Cir.State{_, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def cp.with_regs_is_cell(st: Cr.Cir.State, +rs: List<&2, U32>, +c: U32) ->
  {Lg.St.is_cell(cp.with_regs(st, rs), c) == Lg.St.is_cell(st, c) : Bool}:
  match st:
    case Cr.Cir.State{_, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def cp.with_regs_nregs(st: Cr.Cir.State, +rs: List<&2, U32>) ->
  {Lg.St.nregs(cp.with_regs(st, rs)) == List.length(&2, U32, rs) : Nat}:
  match st:
    case Cr.Cir.State{_, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def cp.with_regs_regs(st: Cr.Cir.State, +rs: List<&2, U32>) ->
  {Lg.St.regs(cp.with_regs(st, rs)) == rs : List<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def cp.with_regs_comp(st: Cr.Cir.State, +r1: List<&2, U32>, +r2: List<&2, U32>) ->
  {cp.with_regs(cp.with_regs(st, r1), r2) == cp.with_regs(st, r2) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{_, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def cp.st_store_regs(st: Cr.Cir.State, +k: Nat, +c: U32, +v: U32) ->
  {Lg.St.regs(Lg.St.store(st, k, c, v)) == Lg.St.regs(st) : List<&2, U32>}:
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def cp.st_store_is_cell(st: Cr.Cir.State, +k: Nat, +c: U32, +v: U32, +u: U32) ->
  {Lg.St.is_cell(Lg.St.store(st, k, c, v), u) == Lg.St.is_cell(st, u) : Bool}:
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def cp.st_set_is_cell(st: Cr.Cir.State, +r: Nat, +v: U32, +u: U32) ->
  {Lg.St.is_cell(Lg.St.set(st, r, v), u) == Lg.St.is_cell(st, u) : Bool}:
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def cp.alloc_put_next(st: Cr.Cir.State, +c: U32, +v: Cr.Cir.Cell) ->
  {Lg.St.next(R.Alloc.put(st, c, v)) == Lg.St.next(st) : U32}:
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def cp.st_store_fix(+x: Hp.Cx, st: Cr.Cir.State, +k: Nat, +c: U32, +v: U32,
  +hfx: {Hp.Fix(x, st) == True{} : Bool},
  +himg: {Hp.ImgOK(x, Lg.St.cells(Lg.St.store(st, k, c, v))) == True{} : Bool}) ->
  {Hp.Fix(x, Lg.St.store(st, k, c, v)) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      cp.fix_elim(x, s0, {Hp.Fix(x, Lg.St.store(s0, k, c, v)) == True{} : Bool}, hfx,
        _ => eim => efi => himfi => hfinx => hnx => hnr => hon => ho => hfr =>
          cp.fix_intro(x, Lg.St.store(s0, k, c, v), himg, eim, efi, himfi, hfinx, hnx, hnr, hon, ho, hfr))

def cp.st_set_fix(+x: Hp.Cx, st: Cr.Cir.State, +r: Nat, +v: U32,
  +hfx: {Hp.Fix(x, st) == True{} : Bool},
  +hlt: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hne: {Nat.is_eq(r, Mc.R.free()) == False{} : Bool}) ->
  {Hp.Fix(x, Lg.St.set(st, r, v)) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +s1 = Lg.St.set(s0, r, v)
      +efr = {(%hne : {Lg.Reg(s1, Mc.R.free()) == Bool.pick(Maybe<&2, U32>, _, Some{v}, Lg.Reg(s0, Mc.R.free())) : Maybe<&2, U32>};
        Lg.reg.set(s0, r, v, Mc.R.free(), hlt)) : {Lg.Reg(s1, Mc.R.free()) == Lg.Reg(s0, Mc.R.free()) : Maybe<&2, U32>}}
      +esfr = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(s1, Mc.R.free()), Lg.Reg(s0, Mc.R.free()), efr)
      cp.fix_elim(x, s0, {Hp.Fix(x, s1) == True{} : Bool}, hfx,
        himg => eim => efi => himfi => hfinx => hnx => hnr => hon => ho => hfr =>
          cp.fix_intro(x, s1, himg, eim, efi, himfi, hfinx, hnx,
            Equal.trans(Bool, Nat.is_eq(Lg.St.nregs(s1), Mc.Mach.regs()), Nat.is_eq(Lg.St.nregs(s0), Mc.Mach.regs()), True{},
              Equal.cong(Nat, Bool, z => Nat.is_eq(z, Mc.Mach.regs()), Lg.St.nregs(s1), Lg.St.nregs(s0), Lg.nregs.set(s0, r, v)), hnr),
            hon, ho,
            (%Equal.sym(U32, Lg.St.reg(s1, Mc.R.free()), Lg.St.reg(s0, Mc.R.free()), esfr) :
              {U32.is_zero(_) || Cr.Cir.is_cell(_, image, first, next) == True{} : Bool}; hfr)))

def cp.nat_is_le_refl(+n: Nat) -> {Nat.is_le(n, n) == True{} : Bool}:
  HpV.view.nat.le_from_T(n, n, N.le_refl(n))

def cp.regs_kept_refl(rs: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat) ->
  {Lg.Regs.kept(rs, rs, ws, i) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+x, +xr}:
      K.bool.and_i(K.Has(ws, i) || U32.is_eq(x, x), Lg.Regs.kept(xr, xr, ws, 1n+i),
        K.bool.or_r(K.Has(ws, i), U32.is_eq(x, x), cp.u32_eq_refl(x)),
        cp.regs_kept_refl(xr, ws, 1n+i))

def cp.regs_kept_trans(rs1: List<&2, U32>, rs2: List<&2, U32>, rs3: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat,
  +h1: {Lg.Regs.kept(rs1, rs2, ws, i) == True{} : Bool},
  +h2: {Lg.Regs.kept(rs2, rs3, ws, i) == True{} : Bool}) ->
  {Lg.Regs.kept(rs1, rs3, ws, i) == True{} : Bool}:
  match rs1 rs2 rs3:
    case Nil{} Nil{} Nil{}:
      {==}
    case Con{+a, +ar} Con{+b, +br} Con{+c, +cr}:
      +ha = K.bool.and_l(K.Has(ws, i) || U32.is_eq(a, b), Lg.Regs.kept(ar, br, ws, 1n+i), h1)
      +hr1 = K.bool.and_r(K.Has(ws, i) || U32.is_eq(a, b), Lg.Regs.kept(ar, br, ws, 1n+i), h1)
      +hb = K.bool.and_l(K.Has(ws, i) || U32.is_eq(b, c), Lg.Regs.kept(br, cr, ws, 1n+i), h2)
      +hr2 = K.bool.and_r(K.Has(ws, i) || U32.is_eq(b, c), Lg.Regs.kept(br, cr, ws, 1n+i), h2)
      +habc = cp.or_elim(K.Has(ws, i), U32.is_eq(a, b), {K.Has(ws, i) || U32.is_eq(a, c) == True{} : Bool}, ha,
        hw => K.bool.or_l(K.Has(ws, i), U32.is_eq(a, c), hw),
        eab => cp.or_elim(K.Has(ws, i), U32.is_eq(b, c), {K.Has(ws, i) || U32.is_eq(a, c) == True{} : Bool}, hb,
          hw => K.bool.or_l(K.Has(ws, i), U32.is_eq(a, c), hw),
          ebc => K.bool.or_r(K.Has(ws, i), U32.is_eq(a, c),
            Equal.trans(Bool, U32.is_eq(a, c), U32.is_eq(b, c), True{},
              Equal.cong(U32, Bool, z => U32.is_eq(z, c), a, b, cp.u32_is_eq_ok(a, b, eab)), ebc))))
      K.bool.and_i(K.Has(ws, i) || U32.is_eq(a, c), Lg.Regs.kept(ar, cr, ws, 1n+i), habc,
        cp.regs_kept_trans(ar, br, cr, ws, 1n+i, hr1, hr2))
    case Nil{} Con{_, _} _:
      K.bool.ff({Lg.Regs.kept([], rs3, ws, i) == True{} : Bool}, h1)
    case Con{_, _} Nil{} _:
      K.bool.ff({Lg.Regs.kept(rs1, rs3, ws, i) == True{} : Bool}, h1)
    case Nil{} Nil{} Con{_, _}:
      K.bool.ff({Lg.Regs.kept([], rs3, ws, i) == True{} : Bool}, h2)
    case Con{_, _} Con{_, _} Nil{}:
      K.bool.ff({Lg.Regs.kept(rs1, [], ws, i) == True{} : Bool}, h2)

def cp.regs_kept_set(rs: List<&2, U32>, +r: Nat, +v: U32, +ws: List<&2, Nat>, +i: Nat,
  +hw: {K.Has(ws, Nat.add(i, r)) == True{} : Bool}) ->
  {Lg.Regs.kept(rs, List.set(&2, U32, rs, r, v), ws, i) == True{} : Bool}:
  match rs r:
    case Nil{} _:
      {==}
    case Con{+x, +xr} 0n:
      +hw0 = {(%N.add_zero(i) : {K.Has(ws, _) == True{} : Bool}; hw) : {K.Has(ws, i) == True{} : Bool}}
      K.bool.and_i(K.Has(ws, i) || U32.is_eq(x, v), Lg.Regs.kept(xr, xr, ws, 1n+i),
        K.bool.or_l(K.Has(ws, i), U32.is_eq(x, v), hw0), cp.regs_kept_refl(xr, ws, 1n+i))
    case Con{+x, +xr} 1n++p:
      +hw1 = {(%Equal.trans(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), Nat.add(1n+i, p), N.add_succ_r(i, p), {==}) :
        {K.Has(ws, _) == True{} : Bool}; hw) : {K.Has(ws, Nat.add(1n+i, p)) == True{} : Bool}}
      K.bool.and_i(K.Has(ws, i) || U32.is_eq(x, x), Lg.Regs.kept(xr, List.set(&2, U32, xr, p, v), ws, 1n+i),
        K.bool.or_r(K.Has(ws, i), U32.is_eq(x, x), cp.u32_eq_refl(x)),
        cp.regs_kept_set(xr, p, v, ws, 1n+i, hw1))

def cp.regs_kept_get(rs1: List<&2, U32>, rs2: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat, q: Nat,
  +hk: {Lg.Regs.kept(rs1, rs2, ws, i) == True{} : Bool},
  +hnw: {K.Has(ws, Nat.add(i, q)) == False{} : Bool}) ->
  {List.get(&2, U32, rs2, q) == List.get(&2, U32, rs1, q) : Maybe<&2, U32>}:
  match rs1 rs2 q:
    case Nil{} Nil{} _:
      {==}
    case Con{+a, +ar} Con{+b, +br} 0n:
      +ha = K.bool.and_l(K.Has(ws, i) || U32.is_eq(a, b), Lg.Regs.kept(ar, br, ws, 1n+i), hk)
      +hn0 = {(%N.add_zero(i) : {K.Has(ws, _) == False{} : Bool}; hnw) : {K.Has(ws, i) == False{} : Bool}}
      +eab = cp.or_elim(K.Has(ws, i), U32.is_eq(a, b), {U32.is_eq(a, b) == True{} : Bool}, ha,
        ht => K.bool.tf2({U32.is_eq(a, b) == True{} : Bool}, K.Has(ws, i), ht, hn0), he => he)
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, b, a, Equal.sym(U32, a, b, cp.u32_is_eq_ok(a, b, eab)))
    case Con{+a, +ar} Con{+b, +br} 1n++p:
      +hr = K.bool.and_r(K.Has(ws, i) || U32.is_eq(a, b), Lg.Regs.kept(ar, br, ws, 1n+i), hk)
      +hn1 = {(%Equal.trans(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), Nat.add(1n+i, p), N.add_succ_r(i, p), {==}) :
        {K.Has(ws, _) == False{} : Bool}; hnw) : {K.Has(ws, Nat.add(1n+i, p)) == False{} : Bool}}
      cp.regs_kept_get(ar, br, ws, 1n+i, p, hr, hn1)
    case Nil{} Con{_, _} _:
      K.bool.ff({List.get(&2, U32, rs2, q) == List.get(&2, U32, [], q) : Maybe<&2, U32>}, hk)
    case Con{_, _} Nil{} _:
      K.bool.ff({List.get(&2, U32, [], q) == List.get(&2, U32, rs1, q) : Maybe<&2, U32>}, hk)

def cp.with_regs_reg(st: Cr.Cir.State, +rs: List<&2, U32>, +ws: List<&2, Nat>, +q: Nat,
  +hk: {Lg.Regs.kept(Lg.St.regs(st), rs, ws, 0n) == True{} : Bool},
  +hnw: {K.Has(ws, q) == False{} : Bool}) ->
  {Lg.Reg(cp.with_regs(st, rs), q) == Lg.Reg(st, q) : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{regs, _, _, _, _, _, _, _, _, _}:
      cp.regs_kept_get(regs, rs, ws, 0n, q, hk, hnw)

def cp.regs_kept_len(rs1: List<&2, U32>, rs2: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat,
  +hk: {Lg.Regs.kept(rs1, rs2, ws, i) == True{} : Bool}) ->
  {List.length(&2, U32, rs2) == List.length(&2, U32, rs1) : Nat}:
  match rs1 rs2:
    case Nil{} Nil{}:
      {==}
    case Con{+a, +ar} Con{+b, +br}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, br), List.length(&2, U32, ar),
        cp.regs_kept_len(ar, br, ws, 1n+i, K.bool.and_r(K.Has(ws, i) || U32.is_eq(a, b), Lg.Regs.kept(ar, br, ws, 1n+i), hk)))
    case Nil{} Con{_, _}:
      K.bool.ff({List.length(&2, U32, rs2) == 0n : Nat}, hk)
    case Con{_, _} Nil{}:
      K.bool.ff({0n == List.length(&2, U32, rs1) : Nat}, hk)

# --- Cir expression evaluation helpers ---

def cp.eval_op(+o: Wa.Wasm.Op, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +st: Cr.Cir.State, +va: U32, +vb: U32,
  +ha: {Cr.Cir.eval(a, st) == Some{va} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval(b, st) == Some{vb} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Cr.Cir.Expr.op{o, a, b}, st) == Some{Wa.Wasm.op(o, va, vb)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(a, st), Some{va}, ha) :
    {Cr.Cir.eval.op(o, _, Cr.Cir.eval(b, st)) == Some{Wa.Wasm.op(o, va, vb)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(b, st), Some{vb}, hb) :
    {Cr.Cir.eval.op(o, Some{va}, _) == Some{Wa.Wasm.op(o, va, vb)} : Maybe<&2, U32>}
  {==}

def cp.eval_eqz(+a: Cr.Cir.Expr, +st: Cr.Cir.State, +va: U32,
  +ha: {Cr.Cir.eval(a, st) == Some{va} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Cr.Cir.Expr.eqz{a}, st) == Some{Bool.to_u32(U32.is_zero(va))} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(a, st), Some{va}, ha) :
    {Cr.Cir.eval.eqz(_) == Some{Bool.to_u32(U32.is_zero(va))} : Maybe<&2, U32>}
  {==}

def cp.eval_field(+k: Nat, +c: Cr.Cir.Expr, +st: Cr.Cir.State, +i: U32,
  +hc: {Cr.Cir.eval(c, st) == Some{i} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}) ->
  {Cr.Cir.eval(Cr.Cir.Expr.field{k, c}, st) == Some{Hp.Fd(k, Lg.St.cells(st), i)} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(c, s0), Some{i}, hc) :
        {Cr.Cir.eval.field(k, _, s0) == Some{Hp.Fd(k, cells, i)} : Maybe<&2, U32>}
      %Equal.sym(Bool, Cr.Cir.is_cell(i, image, first, next), True{}, hi) :
        {Cr.Cir.eval.field.if(_, k, cells, i) == Some{Hp.Fd(k, cells, i)} : Maybe<&2, U32>}
      {==}

def cp.eval_tag(+c: Cr.Cir.Expr, +st: Cr.Cir.State, +i: U32,
  +hc: {Cr.Cir.eval(c, st) == Some{i} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.tag(c), st) == Some{Hp.Tg(Lg.St.cells(st), i)} : Maybe<&2, U32>}:
  cp.eval_op(Wa.Wasm.Op.and{}, Mc.M.f(0n, c), Mc.M.c(63), st, Hp.Fd(0n, Lg.St.cells(st), i), 63,
    cp.eval_field(0n, c, st, i, hc, hi), {==})

def cp.eval_q(+c: Cr.Cir.Expr, +st: Cr.Cir.State, +i: U32,
  +hc: {Cr.Cir.eval(c, st) == Some{i} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.q(c), st) == Some{Hp.Qn(Lg.St.cells(st), i)} : Maybe<&2, U32>}:
  cp.eval_op(Wa.Wasm.Op.and{}, Mc.M.shr(Mc.M.f(0n, c), Mc.M.c(6)), Mc.M.c(3), st,
    U32.shrn(Hp.Fd(0n, Lg.St.cells(st), i), 6n), 3,
    cp.eval_op(Wa.Wasm.Op.shr_u{}, Mc.M.f(0n, c), Mc.M.c(6), st, Hp.Fd(0n, Lg.St.cells(st), i), 6,
      cp.eval_field(0n, c, st, i, hc, hi), {==}), {==})

def cp.eval_flag(+c: Cr.Cir.Expr, +fl: U32, +st: Cr.Cir.State, +i: U32,
  +hc: {Cr.Cir.eval(c, st) == Some{i} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.flag(c, fl), st) == Some{Bool.to_u32(Hp.Fl(Lg.St.cells(st), i, fl))} : Maybe<&2, U32>}:
  cp.eval_op(Wa.Wasm.Op.ne{}, Mc.M.and(Mc.M.f(0n, c), Mc.M.c(fl)), Mc.M.c(0), st,
    U32.and(Hp.Fd(0n, Lg.St.cells(st), i), fl), 0,
    cp.eval_op(Wa.Wasm.Op.and{}, Mc.M.f(0n, c), Mc.M.c(fl), st, Hp.Fd(0n, Lg.St.cells(st), i), fl,
      cp.eval_field(0n, c, st, i, hc, hi), {==}), {==})

def cp.eval_fv(+c: Cr.Cir.Expr, +st: Cr.Cir.State, +i: U32,
  +hc: {Cr.Cir.eval(c, st) == Some{i} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.fv(c), st) == Some{Hp.Fv(Lg.St.cells(st), i)} : Maybe<&2, U32>}:
  cp.eval_op(Wa.Wasm.Op.shr_u{}, Mc.M.f(0n, c), Mc.M.c(13), st, Hp.Fd(0n, Lg.St.cells(st), i), 13,
    cp.eval_field(0n, c, st, i, hc, hi), {==})

def cp.eval_entry(+x: Hp.Cx, +k: Nat, +c: Cr.Cir.Expr, +st: Cr.Cir.State, +i: U32,
  +hfx: {Hp.Fix(x, st) == True{} : Bool},
  +hc: {Cr.Cir.eval(c, st) == Some{i} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool},
  +htg: {U32.is_lt(Hp.Tg(Lg.St.cells(st), i), 19) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.entry(k, c), st) == Some{Hp.Fd(k, Lg.St.cells(st), U32.add(Mc.I.table(), Hp.Tg(Lg.St.cells(st), i)))} : Maybe<&2, U32>}:
  cp.eval_field(k, Mc.M.add(Mc.M.c(Mc.I.table()), Mc.M.tag(c)), st, U32.add(Mc.I.table(), Hp.Tg(Lg.St.cells(st), i)),
    cp.eval_op(Wa.Wasm.Op.add{}, Mc.M.c(Mc.I.table()), Mc.M.tag(c), st, Mc.I.table(), Hp.Tg(Lg.St.cells(st), i),
      {==}, cp.eval_tag(c, st, i, hc, hi)),
    cp.tbl_cell_is_cell(x, st, Hp.Tg(Lg.St.cells(st), i), hfx, htg))

def cp.eval_pick(+c: Cr.Cir.Expr, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +st: Cr.Cir.State, cond: Bool, +va: U32, +vb: U32,
  +hc: {Cr.Cir.eval(c, st) == Some{Bool.to_u32(cond)} : Maybe<&2, U32>},
  +ha: {Cr.Cir.eval(a, st) == Some{va} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval(b, st) == Some{vb} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Mc.M.pick(c, a, b), st) == Some{Bool.pick(U32, cond, va, vb)} : Maybe<&2, U32>}:
  match cond:
    case True{}:
      +e1 = cp.eval_op(Wa.Wasm.Op.and{}, a, Mc.M.sub(Mc.M.c(0), c), st, va, 4294967295,
        ha, cp.eval_op(Wa.Wasm.Op.sub{}, Mc.M.c(0), c, st, 0, 1, {==}, hc))
      +e2 = cp.eval_op(Wa.Wasm.Op.and{}, b, Mc.M.sub(c, Mc.M.c(1)), st, vb, 0,
        hb, cp.eval_op(Wa.Wasm.Op.sub{}, c, Mc.M.c(1), st, 1, 1, hc, {==}))
      +e3 = cp.eval_op(Wa.Wasm.Op.or{}, Mc.M.and(a, Mc.M.sub(Mc.M.c(0), c)), Mc.M.and(b, Mc.M.sub(c, Mc.M.c(1))), st,
        U32.and(va, 4294967295), U32.and(vb, 0), e1, e2)
      Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.pick(c, a, b), st),
        Some{U32.or(U32.and(va, 4294967295), U32.and(vb, 0))}, Some{va}, e3,
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.or(U32.and(va, 4294967295), U32.and(vb, 0)), va, cp.pick_1(va, vb)))
    case False{}:
      +e1 = cp.eval_op(Wa.Wasm.Op.and{}, a, Mc.M.sub(Mc.M.c(0), c), st, va, 0,
        ha, cp.eval_op(Wa.Wasm.Op.sub{}, Mc.M.c(0), c, st, 0, 0, {==}, hc))
      +e2 = cp.eval_op(Wa.Wasm.Op.and{}, b, Mc.M.sub(c, Mc.M.c(1)), st, vb, 4294967295,
        hb, cp.eval_op(Wa.Wasm.Op.sub{}, c, Mc.M.c(1), st, 0, 1, hc, {==}))
      +e3 = cp.eval_op(Wa.Wasm.Op.or{}, Mc.M.and(a, Mc.M.sub(Mc.M.c(0), c)), Mc.M.and(b, Mc.M.sub(c, Mc.M.c(1))), st,
        U32.and(va, 0), U32.and(vb, 4294967295), e1, e2)
      Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.pick(c, a, b), st),
        Some{U32.or(U32.and(va, 0), U32.and(vb, 4294967295))}, Some{vb}, e3,
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.or(U32.and(va, 0), U32.and(vb, 4294967295)), vb, cp.pick_0(va, vb)))

def cp.eval_get_2(+c: Cr.Cir.Expr, +k: Cr.Cir.Expr, +st: Cr.Cir.State, +i: U32,
  +hc: {Cr.Cir.eval(c, st) == Some{i} : Maybe<&2, U32>},
  +hk: {Cr.Cir.eval(k, st) == Some{2} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.get(c, k), st) == Some{Hp.Fd(2n, Lg.St.cells(st), i)} : Maybe<&2, U32>}:
  +ef2 = cp.eval_field(2n, c, st, i, hc, hi)
  +ef3 = cp.eval_field(3n, c, st, i, hc, hi)
  +ef4 = cp.eval_field(4n, c, st, i, hc, hi)
  +ec2 = cp.eval_op(Wa.Wasm.Op.eq{}, k, Mc.M.c(2), st, 2, 2, hk, {==})
  +ec3 = cp.eval_op(Wa.Wasm.Op.eq{}, k, Mc.M.c(3), st, 2, 3, hk, {==})
  +ep2 = cp.eval_pick(Mc.M.eq(k, Mc.M.c(3)), Mc.M.f(3n, c), Mc.M.f(4n, c), st, False{}, Hp.Fd(3n, Lg.St.cells(st), i), Hp.Fd(4n, Lg.St.cells(st), i), ec3, ef3, ef4)
  cp.eval_pick(Mc.M.eq(k, Mc.M.c(2)), Mc.M.f(2n, c), Mc.M.pick(Mc.M.eq(k, Mc.M.c(3)), Mc.M.f(3n, c), Mc.M.f(4n, c)), st,
    True{}, Hp.Fd(2n, Lg.St.cells(st), i), Hp.Fd(4n, Lg.St.cells(st), i), ec2, ef2, ep2)

def cp.eval_get_3(+c: Cr.Cir.Expr, +k: Cr.Cir.Expr, +st: Cr.Cir.State, +i: U32,
  +hc: {Cr.Cir.eval(c, st) == Some{i} : Maybe<&2, U32>},
  +hk: {Cr.Cir.eval(k, st) == Some{3} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.get(c, k), st) == Some{Hp.Fd(3n, Lg.St.cells(st), i)} : Maybe<&2, U32>}:
  +ef2 = cp.eval_field(2n, c, st, i, hc, hi)
  +ef3 = cp.eval_field(3n, c, st, i, hc, hi)
  +ef4 = cp.eval_field(4n, c, st, i, hc, hi)
  +ec2 = cp.eval_op(Wa.Wasm.Op.eq{}, k, Mc.M.c(2), st, 3, 2, hk, {==})
  +ec3 = cp.eval_op(Wa.Wasm.Op.eq{}, k, Mc.M.c(3), st, 3, 3, hk, {==})
  +ep2 = cp.eval_pick(Mc.M.eq(k, Mc.M.c(3)), Mc.M.f(3n, c), Mc.M.f(4n, c), st, True{}, Hp.Fd(3n, Lg.St.cells(st), i), Hp.Fd(4n, Lg.St.cells(st), i), ec3, ef3, ef4)
  cp.eval_pick(Mc.M.eq(k, Mc.M.c(2)), Mc.M.f(2n, c), Mc.M.pick(Mc.M.eq(k, Mc.M.c(3)), Mc.M.f(3n, c), Mc.M.f(4n, c)), st,
    False{}, Hp.Fd(2n, Lg.St.cells(st), i), Hp.Fd(3n, Lg.St.cells(st), i), ec2, ef2, ep2)

def cp.eval_get_4(+c: Cr.Cir.Expr, +k: Cr.Cir.Expr, +st: Cr.Cir.State, +i: U32,
  +hc: {Cr.Cir.eval(c, st) == Some{i} : Maybe<&2, U32>},
  +hk: {Cr.Cir.eval(k, st) == Some{4} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.get(c, k), st) == Some{Hp.Fd(4n, Lg.St.cells(st), i)} : Maybe<&2, U32>}:
  +ef2 = cp.eval_field(2n, c, st, i, hc, hi)
  +ef3 = cp.eval_field(3n, c, st, i, hc, hi)
  +ef4 = cp.eval_field(4n, c, st, i, hc, hi)
  +ec2 = cp.eval_op(Wa.Wasm.Op.eq{}, k, Mc.M.c(2), st, 4, 2, hk, {==})
  +ec3 = cp.eval_op(Wa.Wasm.Op.eq{}, k, Mc.M.c(3), st, 4, 3, hk, {==})
  +ep2 = cp.eval_pick(Mc.M.eq(k, Mc.M.c(3)), Mc.M.f(3n, c), Mc.M.f(4n, c), st, False{}, Hp.Fd(3n, Lg.St.cells(st), i), Hp.Fd(4n, Lg.St.cells(st), i), ec3, ef3, ef4)
  cp.eval_pick(Mc.M.eq(k, Mc.M.c(2)), Mc.M.f(2n, c), Mc.M.pick(Mc.M.eq(k, Mc.M.c(3)), Mc.M.f(3n, c), Mc.M.f(4n, c)), st,
    False{}, Hp.Fd(2n, Lg.St.cells(st), i), Hp.Fd(4n, Lg.St.cells(st), i), ec2, ef2, ep2)

def cp.eval_bump(+x: Hp.Cx, +c: Cr.Cir.Expr, +k: Cr.Cir.Expr, +st: Cr.Cir.State, +i: U32, kn: Nat,
  +hfx: {Hp.Fix(x, st) == True{} : Bool},
  +hc: {Cr.Cir.eval(c, st) == Some{i} : Maybe<&2, U32>},
  +hk: {Cr.Cir.eval(k, st) == Some{U32.from_nat(kn)} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool},
  +htg: {U32.is_lt(Hp.Tg(Lg.St.cells(st), i), 19) == True{} : Bool},
  +hkn: {Nat.is_eq(kn, 2n) || Nat.is_eq(kn, 3n) || Nat.is_eq(kn, 4n) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.bump(c, k), st) == Some{U32.from_nat(Hs.Tbl.bind(Hp.Tg(Lg.St.cells(st), i), kn))} : Maybe<&2, U32>}:
  match kn:
    case 2n:
      +m = Lg.St.cells(st)
      +tg = Hp.Tg(m, i)
      +e3 = cp.eval_entry(x, 3n, c, st, i, hfx, hc, hi, htg)
      +himg = cp.fix_elim(x, st, {Hp.ImgOK(x, m) == True{} : Bool}, hfx, h => _ => _ => _ => _ => _ => _ => _ => _ => _ => h)
      cp.tbl_elim(x, m, tg, {Cr.Cir.eval(Mc.M.bump(c, k), st) == Some{U32.from_nat(Hs.Tbl.bind(tg, 2n))} : Maybe<&2, U32>}, himg, htg,
        _ => eb2 => _ => _ => (
          +esub = cp.eval_op(Wa.Wasm.Op.sub{}, k, Mc.M.c(2), st, 2, 2, hk, {==})
          +eshl = cp.eval_op(Wa.Wasm.Op.shl{}, Mc.M.sub(k, Mc.M.c(2)), Mc.M.c(1), st, 0, 1, esub, {==})
          +eshr = cp.eval_op(Wa.Wasm.Op.shr_u{}, Mc.M.entry(3n, c), Mc.M.shl(Mc.M.sub(k, Mc.M.c(2)), Mc.M.c(1)), st,
            Hp.Fd(3n, m, U32.add(Mc.I.table(), tg)), 0, e3, eshl)
          +eand = cp.eval_op(Wa.Wasm.Op.and{}, Mc.M.shr(Mc.M.entry(3n, c), Mc.M.shl(Mc.M.sub(k, Mc.M.c(2)), Mc.M.c(1))), Mc.M.c(3), st,
            Hp.Fd(3n, m, U32.add(Mc.I.table(), tg)), 3, eshr, {==})
          Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.bump(c, k), st),
            Some{U32.and(Hp.Fd(3n, m, U32.add(Mc.I.table(), tg)), 3)}, Some{U32.from_nat(Hs.Tbl.bind(tg, 2n))},
            eand, Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(Hp.Fd(3n, m, U32.add(Mc.I.table(), tg)), 3), U32.from_nat(Hs.Tbl.bind(tg, 2n)), eb2))))
    case 3n:
      +m = Lg.St.cells(st)
      +tg = Hp.Tg(m, i)
      +e3 = cp.eval_entry(x, 3n, c, st, i, hfx, hc, hi, htg)
      +himg = cp.fix_elim(x, st, {Hp.ImgOK(x, m) == True{} : Bool}, hfx, h => _ => _ => _ => _ => _ => _ => _ => _ => _ => h)
      cp.tbl_elim(x, m, tg, {Cr.Cir.eval(Mc.M.bump(c, k), st) == Some{U32.from_nat(Hs.Tbl.bind(tg, 3n))} : Maybe<&2, U32>}, himg, htg,
        _ => _ => eb3 => _ => (
          +esub = cp.eval_op(Wa.Wasm.Op.sub{}, k, Mc.M.c(2), st, 3, 2, hk, {==})
          +eshl = cp.eval_op(Wa.Wasm.Op.shl{}, Mc.M.sub(k, Mc.M.c(2)), Mc.M.c(1), st, 1, 1, esub, {==})
          +eshr = cp.eval_op(Wa.Wasm.Op.shr_u{}, Mc.M.entry(3n, c), Mc.M.shl(Mc.M.sub(k, Mc.M.c(2)), Mc.M.c(1)), st,
            Hp.Fd(3n, m, U32.add(Mc.I.table(), tg)), 2, e3, eshl)
          +eand = cp.eval_op(Wa.Wasm.Op.and{}, Mc.M.shr(Mc.M.entry(3n, c), Mc.M.shl(Mc.M.sub(k, Mc.M.c(2)), Mc.M.c(1))), Mc.M.c(3), st,
            U32.shrn(Hp.Fd(3n, m, U32.add(Mc.I.table(), tg)), 2n), 3, eshr, {==})
          Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.bump(c, k), st),
            Some{U32.and(U32.shrn(Hp.Fd(3n, m, U32.add(Mc.I.table(), tg)), 2n), 3)}, Some{U32.from_nat(Hs.Tbl.bind(tg, 3n))},
            eand, Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(U32.shrn(Hp.Fd(3n, m, U32.add(Mc.I.table(), tg)), 2n), 3), U32.from_nat(Hs.Tbl.bind(tg, 3n)), eb3))))
    case 4n:
      +m = Lg.St.cells(st)
      +tg = Hp.Tg(m, i)
      +e3 = cp.eval_entry(x, 3n, c, st, i, hfx, hc, hi, htg)
      +himg = cp.fix_elim(x, st, {Hp.ImgOK(x, m) == True{} : Bool}, hfx, h => _ => _ => _ => _ => _ => _ => _ => _ => _ => h)
      cp.tbl_elim(x, m, tg, {Cr.Cir.eval(Mc.M.bump(c, k), st) == Some{U32.from_nat(Hs.Tbl.bind(tg, 4n))} : Maybe<&2, U32>}, himg, htg,
        _ => _ => _ => eb4 => (
          +esub = cp.eval_op(Wa.Wasm.Op.sub{}, k, Mc.M.c(2), st, 4, 2, hk, {==})
          +eshl = cp.eval_op(Wa.Wasm.Op.shl{}, Mc.M.sub(k, Mc.M.c(2)), Mc.M.c(1), st, 2, 1, esub, {==})
          +eshr = cp.eval_op(Wa.Wasm.Op.shr_u{}, Mc.M.entry(3n, c), Mc.M.shl(Mc.M.sub(k, Mc.M.c(2)), Mc.M.c(1)), st,
            Hp.Fd(3n, m, U32.add(Mc.I.table(), tg)), 4, e3, eshl)
          +eand = cp.eval_op(Wa.Wasm.Op.and{}, Mc.M.shr(Mc.M.entry(3n, c), Mc.M.shl(Mc.M.sub(k, Mc.M.c(2)), Mc.M.c(1))), Mc.M.c(3), st,
            U32.shrn(Hp.Fd(3n, m, U32.add(Mc.I.table(), tg)), 4n), 3, eshr, {==})
          Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.bump(c, k), st),
            Some{U32.and(U32.shrn(Hp.Fd(3n, m, U32.add(Mc.I.table(), tg)), 4n), 3)}, Some{U32.from_nat(Hs.Tbl.bind(tg, 4n))},
            eand, Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(U32.shrn(Hp.Fd(3n, m, U32.add(Mc.I.table(), tg)), 4n), 3), U32.from_nat(Hs.Tbl.bind(tg, 4n)), eb4))))
    case 0n:
      K.bool.ff({Cr.Cir.eval(Mc.M.bump(c, k), st) == Some{U32.from_nat(Hs.Tbl.bind(Hp.Tg(Lg.St.cells(st), i), 0n))} : Maybe<&2, U32>}, hkn)
    case 1n:
      K.bool.ff({Cr.Cir.eval(Mc.M.bump(c, k), st) == Some{U32.from_nat(Hs.Tbl.bind(Hp.Tg(Lg.St.cells(st), i), 1n))} : Maybe<&2, U32>}, hkn)
    case 5n+p:
      K.bool.ff({Cr.Cir.eval(Mc.M.bump(c, k), st) == Some{U32.from_nat(Hs.Tbl.bind(Hp.Tg(Lg.St.cells(st), i), 5n+p))} : Maybe<&2, U32>}, hkn)

# --- Basic Tot combinators ---

def cp.tot_nop(+st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, q: Q(st)) ->
  Lg.Tot(Cr.Cir.Stmt.nop{}, st, b, Q, H):
  Lg.tot.of_wp(Cr.Cir.Stmt.nop{}, st, b, _ => s => Q(s), H, q)

def cp.tot_set(+r: Nat, +e: Cr.Cir.Expr, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +v: U32, +he: {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>}, +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  q: Q(Lg.St.set(st, r, v))) -> Lg.Tot(Cr.Cir.Stmt.set{r, e}, st, b, Q, H):
  Lg.tot.of_wp(Cr.Cir.Stmt.set{r, e}, st, b, _ => s => Q(s), H,
    Lg.wp.set(r, e, st, b, _ => s => Q(s), H, v, he, hr, q))

def cp.tot_store(+k: Nat, +c: Cr.Cir.Expr, +e: Cr.Cir.Expr, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, +i: U32, +v: U32,
  +hc: {Cr.Cir.eval(c, st) == Some{i} : Maybe<&2, U32>},
  +he: {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool},
  q: Q(Lg.St.store(st, k, i, v))) -> Lg.Tot(Cr.Cir.Stmt.store{k, c, e}, st, b, Q, H):
  Lg.tot.of_wp(Cr.Cir.Stmt.store{k, c, e}, st, b, _ => s => Q(s), H,
    Lg.wp.store(k, c, e, st, b, _ => s => Q(s), H, i, v, hc, he, hi, q))

def cp.tot_when_t(+c: Cr.Cir.Expr, +t: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval(c, st) == Some{v} : Maybe<&2, U32>},
  +hz: {U32.is_zero(v) == False{} : Bool},
  qt: Lg.Tot(t, st, b, Q, H)) -> Lg.Tot(Mc.M.when(c, t), st, b, Q, H):
  Lg.tot.if(c, t, Cr.Cir.Stmt.nop{}, st, b, Q, H, v, he,
    (%Equal.sym(Bool, U32.is_zero(v), False{}, hz) : Lg.Tot(Bool.pick(Cr.Cir.Stmt, _, Cr.Cir.Stmt.nop{}, t), st, b, Q, H); qt))

def cp.tot_when_f(+c: Cr.Cir.Expr, +t: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval(c, st) == Some{v} : Maybe<&2, U32>},
  +hz: {U32.is_zero(v) == True{} : Bool},
  qn: Q(st)) -> Lg.Tot(Mc.M.when(c, t), st, b, Q, H):
  Lg.tot.if(c, t, Cr.Cir.Stmt.nop{}, st, b, Q, H, v, he,
    (%Equal.sym(Bool, U32.is_zero(v), True{}, hz) : Lg.Tot(Bool.pick(Cr.Cir.Stmt, _, Cr.Cir.Stmt.nop{}, t), st, b, Q, H);
     cp.tot_nop(st, b, Q, H, qn)))

# --- M.make exact state lemma (from R.alloc.spec) ---

def cp.cell_set_all5(cell: Cr.Cir.Cell, +hv: U32, +av: U32, +bv: U32, +cv: U32) ->
  {Cr.Cir.Cell.set(4n, Cr.Cir.Cell.set(3n, Cr.Cir.Cell.set(2n, Cr.Cir.Cell.set(1n, Cr.Cir.Cell.set(0n, cell, hv), 1), av), bv), cv) ==
    Cr.Cir.Cell{hv, 1, av, bv, cv} : Cr.Cir.Cell}:
  match cell:
    case Cr.Cir.Cell{_, _, _, _, _}:
      {==}

def cp.make_stores_eq(st1: Cr.Cir.State, +nd: U32, +hv: U32, +av: U32, +bv: U32, +cv: U32) ->
  {Lg.St.store(Lg.St.store(Lg.St.store(Lg.St.store(Lg.St.store(st1, 0n, nd, hv), 1n, nd, 1), 2n, nd, av), 3n, nd, bv), 4n, nd, cv) ==
    R.Alloc.put(st1, nd, Cr.Cir.Cell{hv, 1, av, bv, cv}) : Cr.Cir.State}:
  match st1:
    case Cr.Cir.State{regs, +cells, next, first, image, pages, limit, input, out, outn}:
      +c0 = Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(cells, nd), hv)
      +m1 = Cr.Cir.Cells.set(cells, nd, c0)
      +eg1 = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m1, nd), Bool.pick(Cr.Cir.Cell, U32.is_eq(nd, nd), c0, Cr.Cir.Cells.get(cells, nd)), c0,
        Lg.cells.get_set(cells, nd, c0, nd),
        (%Equal.sym(Bool, U32.is_eq(nd, nd), True{}, cp.u32_eq_refl(nd)) : {Bool.pick(Cr.Cir.Cell, _, c0, Cr.Cir.Cells.get(cells, nd)) == c0 : Cr.Cir.Cell}; {==}))
      +c1 = Cr.Cir.Cell.set(1n, c0, 1)
      +m2 = Cr.Cir.Cells.set(m1, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, nd), 1))
      +em2 = Equal.trans(Cr.Cir.Cells, m2, Cr.Cir.Cells.set(m1, nd, c1), Cr.Cir.Cells.set(cells, nd, c1),
        Equal.cong(Cr.Cir.Cell, Cr.Cir.Cells, z => Cr.Cir.Cells.set(m1, nd, Cr.Cir.Cell.set(1n, z, 1)), Cr.Cir.Cells.get(m1, nd), c0, eg1),
        cp.cells_set_same(cells, nd, c0, c1))
      +eg2 = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, nd), Cr.Cir.Cells.get(Cr.Cir.Cells.set(cells, nd, c1), nd), c1,
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, nd), m2, Cr.Cir.Cells.set(cells, nd, c1), em2),
        Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(cells, nd, c1), nd), Bool.pick(Cr.Cir.Cell, U32.is_eq(nd, nd), c1, Cr.Cir.Cells.get(cells, nd)), c1,
          Lg.cells.get_set(cells, nd, c1, nd),
          (%Equal.sym(Bool, U32.is_eq(nd, nd), True{}, cp.u32_eq_refl(nd)) : {Bool.pick(Cr.Cir.Cell, _, c1, Cr.Cir.Cells.get(cells, nd)) == c1 : Cr.Cir.Cell}; {==})))
      +c2 = Cr.Cir.Cell.set(2n, c1, av)
      +m3 = Cr.Cir.Cells.set(m2, nd, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m2, nd), av))
      +em3 = Equal.trans(Cr.Cir.Cells, m3, Cr.Cir.Cells.set(Cr.Cir.Cells.set(cells, nd, c1), nd, c2), Cr.Cir.Cells.set(cells, nd, c2),
        Equal.trans(Cr.Cir.Cells, m3, Cr.Cir.Cells.set(m2, nd, c2), Cr.Cir.Cells.set(Cr.Cir.Cells.set(cells, nd, c1), nd, c2),
          Equal.cong(Cr.Cir.Cell, Cr.Cir.Cells, z => Cr.Cir.Cells.set(m2, nd, Cr.Cir.Cell.set(2n, z, av)), Cr.Cir.Cells.get(m2, nd), c1, eg2),
          Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.set(z, nd, c2), m2, Cr.Cir.Cells.set(cells, nd, c1), em2)),
        cp.cells_set_same(cells, nd, c1, c2))
      +eg3 = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m3, nd), Cr.Cir.Cells.get(Cr.Cir.Cells.set(cells, nd, c2), nd), c2,
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, nd), m3, Cr.Cir.Cells.set(cells, nd, c2), em3),
        Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(cells, nd, c2), nd), Bool.pick(Cr.Cir.Cell, U32.is_eq(nd, nd), c2, Cr.Cir.Cells.get(cells, nd)), c2,
          Lg.cells.get_set(cells, nd, c2, nd),
          (%Equal.sym(Bool, U32.is_eq(nd, nd), True{}, cp.u32_eq_refl(nd)) : {Bool.pick(Cr.Cir.Cell, _, c2, Cr.Cir.Cells.get(cells, nd)) == c2 : Cr.Cir.Cell}; {==})))
      +c3 = Cr.Cir.Cell.set(3n, c2, bv)
      +m4 = Cr.Cir.Cells.set(m3, nd, Cr.Cir.Cell.set(3n, Cr.Cir.Cells.get(m3, nd), bv))
      +em4 = Equal.trans(Cr.Cir.Cells, m4, Cr.Cir.Cells.set(Cr.Cir.Cells.set(cells, nd, c2), nd, c3), Cr.Cir.Cells.set(cells, nd, c3),
        Equal.trans(Cr.Cir.Cells, m4, Cr.Cir.Cells.set(m3, nd, c3), Cr.Cir.Cells.set(Cr.Cir.Cells.set(cells, nd, c2), nd, c3),
          Equal.cong(Cr.Cir.Cell, Cr.Cir.Cells, z => Cr.Cir.Cells.set(m3, nd, Cr.Cir.Cell.set(3n, z, bv)), Cr.Cir.Cells.get(m3, nd), c2, eg3),
          Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.set(z, nd, c3), m3, Cr.Cir.Cells.set(cells, nd, c2), em3)),
        cp.cells_set_same(cells, nd, c2, c3))
      +eg4 = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m4, nd), Cr.Cir.Cells.get(Cr.Cir.Cells.set(cells, nd, c3), nd), c3,
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, nd), m4, Cr.Cir.Cells.set(cells, nd, c3), em4),
        Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(cells, nd, c3), nd), Bool.pick(Cr.Cir.Cell, U32.is_eq(nd, nd), c3, Cr.Cir.Cells.get(cells, nd)), c3,
          Lg.cells.get_set(cells, nd, c3, nd),
          (%Equal.sym(Bool, U32.is_eq(nd, nd), True{}, cp.u32_eq_refl(nd)) : {Bool.pick(Cr.Cir.Cell, _, c3, Cr.Cir.Cells.get(cells, nd)) == c3 : Cr.Cir.Cell}; {==})))
      +c4 = Cr.Cir.Cell.set(4n, c3, cv)
      +m5 = Cr.Cir.Cells.set(m4, nd, Cr.Cir.Cell.set(4n, Cr.Cir.Cells.get(m4, nd), cv))
      +em5 = Equal.trans(Cr.Cir.Cells, m5, Cr.Cir.Cells.set(Cr.Cir.Cells.set(cells, nd, c3), nd, c4), Cr.Cir.Cells.set(cells, nd, c4),
        Equal.trans(Cr.Cir.Cells, m5, Cr.Cir.Cells.set(m4, nd, c4), Cr.Cir.Cells.set(Cr.Cir.Cells.set(cells, nd, c3), nd, c4),
          Equal.cong(Cr.Cir.Cell, Cr.Cir.Cells, z => Cr.Cir.Cells.set(m4, nd, Cr.Cir.Cell.set(4n, z, cv)), Cr.Cir.Cells.get(m4, nd), c3, eg4),
          Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.set(z, nd, c4), m4, Cr.Cir.Cells.set(cells, nd, c3), em4)),
        cp.cells_set_same(cells, nd, c3, c4))
      +ec4 = cp.cell_set_all5(Cr.Cir.Cells.get(cells, nd), hv, av, bv, cv)
      Equal.cong(Cr.Cir.Cells, Cr.Cir.State, z => Cr.Cir.State{regs, z, next, first, image, pages, limit, input, out, outn},
        m5, Cr.Cir.Cells.set(cells, nd, Cr.Cir.Cell{hv, 1, av, bv, cv}),
        Equal.trans(Cr.Cir.Cells, m5, Cr.Cir.Cells.set(cells, nd, c4), Cr.Cir.Cells.set(cells, nd, Cr.Cir.Cell{hv, 1, av, bv, cv}),
          em5, Equal.cong(Cr.Cir.Cell, Cr.Cir.Cells, z => Cr.Cir.Cells.set(cells, nd, z), c4, Cr.Cir.Cell{hv, 1, av, bv, cv}, ec4)))

def cp.tot_make(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +h: Cr.Cir.Expr, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +c: Cr.Cir.Expr,
  +hv: U32, +av: U32, +bv: U32, +cv: U32, +bud: Nat, -Q: Cr.Cir.State -> Type,
  +hrm: {Hp.Room(x, st, L) == True{} : Bool},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) && Bool.not(Nat.is_eq(r, Mc.R.free())) == True{} : Bool},
  +hbud: {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), bud) == True{} : Bool},
  +heh: {Cr.Cir.eval(h, R.Alloc.st(st, r)) == Some{hv} : Maybe<&2, U32>},
  +hea: {Cr.Cir.eval(a, Lg.St.store(Lg.St.store(R.Alloc.st(st, r), 0n, R.Alloc.cell(st), hv), 1n, R.Alloc.cell(st), 1)) == Some{av} : Maybe<&2, U32>},
  +heb: {Cr.Cir.eval(b, Lg.St.store(Lg.St.store(Lg.St.store(R.Alloc.st(st, r), 0n, R.Alloc.cell(st), hv), 1n, R.Alloc.cell(st), 1), 2n, R.Alloc.cell(st), av)) == Some{bv} : Maybe<&2, U32>},
  +hec: {Cr.Cir.eval(c, Lg.St.store(Lg.St.store(Lg.St.store(Lg.St.store(R.Alloc.st(st, r), 0n, R.Alloc.cell(st), hv), 1n, R.Alloc.cell(st), 1), 2n, R.Alloc.cell(st), av), 3n, R.Alloc.cell(st), bv)) == Some{cv} : Maybe<&2, U32>},
  hq: @+hnx: {U32.is_le(Lg.St.next(R.Make.st(st, r, Cr.Cir.Cell{hv, 1, av, bv, cv})), 214748364) == True{} : Bool} ->
      Q(R.Make.st(st, r, Cr.Cir.Cell{hv, 1, av, bv, cv}))) ->
  Lg.Tot(Mc.M.make(r, h, a, b, c), st, bud, Q, Lg.No):
  +st1 = R.Alloc.st(st, r)
  +nd = R.Alloc.cell(st)
  +st2 = Lg.St.store(st1, 0n, nd, hv)
  +st3 = Lg.St.store(st2, 1n, nd, 1)
  +st4 = Lg.St.store(st3, 2n, nd, av)
  +st5 = Lg.St.store(st4, 3n, nd, bv)
  +st6 = Lg.St.store(st5, 4n, nd, cv)
  +hfx = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hrm)
  +hnr = cp.fix_elim(x, st, {Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) == True{} : Bool}, hfx, _ => _ => _ => _ => _ => _ => h => _ => _ => _ => h)
  +enr = K.nat.is_eq_ok(Lg.St.nregs(st), Mc.Mach.regs(), hnr)
  +hr_lt = K.bool.and_l(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.free())), hr)
  +hr_ne = K.bool.and_r(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.free())), hr)
  +hr_st = K.bool.and_i(Nat.is_lt(r, Lg.St.nregs(st)) && Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)), Bool.not(Nat.is_eq(r, Mc.R.free())),
    K.bool.and_i(Nat.is_lt(r, Lg.St.nregs(st)), Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)),
      (%Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), enr) : {Nat.is_lt(r, _) == True{} : Bool}; hr_lt),
      (%Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), enr) : {Nat.is_lt(Mc.R.free(), _) == True{} : Bool}; {==})), hr_ne)
  +er1 = {(%K.nat.is_eq_refl(r) :
    {Lg.Reg(st1, r) == Bool.pick(Maybe<&2, U32>, _, Some{nd}, Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), r), Some{R.Alloc.free(st)}, Lg.Reg(st, r))) : Maybe<&2, U32>};
    R.alloc.regs(st, r, r, hr_st)) : {Lg.Reg(st1, r) == Some{nd} : Maybe<&2, U32>}}
  +er2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, r), Lg.Reg(st1, r), Some{nd}, Lg.reg.store(st1, 0n, nd, hv, r), er1)
  +er3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st3, r), Lg.Reg(st2, r), Some{nd}, Lg.reg.store(st2, 1n, nd, 1, r), er2)
  +er4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st4, r), Lg.Reg(st3, r), Some{nd}, Lg.reg.store(st3, 2n, nd, av, r), er3)
  +er5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st5, r), Lg.Reg(st4, r), Some{nd}, Lg.reg.store(st4, 3n, nd, bv, r), er4)
  +hi1 = R.alloc.cell(x, st, L, r, hrm, hr)
  +hi2 = Equal.trans(Bool, Lg.St.is_cell(st2, nd), Lg.St.is_cell(st1, nd), True{}, cp.st_store_is_cell(st1, 0n, nd, hv, nd), hi1)
  +hi3 = Equal.trans(Bool, Lg.St.is_cell(st3, nd), Lg.St.is_cell(st2, nd), True{}, cp.st_store_is_cell(st2, 1n, nd, 1, nd), hi2)
  +hi4 = Equal.trans(Bool, Lg.St.is_cell(st4, nd), Lg.St.is_cell(st3, nd), True{}, cp.st_store_is_cell(st3, 2n, nd, av, nd), hi3)
  +hi5 = Equal.trans(Bool, Lg.St.is_cell(st5, nd), Lg.St.is_cell(st4, nd), True{}, cp.st_store_is_cell(st4, 3n, nd, bv, nd), hi4)
  +es_fin = cp.make_stores_eq(st1, nd, hv, av, bv, cv)
  +enx_put = cp.alloc_put_next(st1, nd, Cr.Cir.Cell{hv, 1, av, bv, cv})
  Lg.tot.seq(Mc.M.alloc(r), Mc.M.do([Mc.M.st(0n, Mc.M.g(r), h), Mc.M.st(1n, Mc.M.g(r), Mc.M.c(1)), Mc.M.st(2n, Mc.M.g(r), a), Mc.M.st(3n, Mc.M.g(r), b), Mc.M.st(4n, Mc.M.g(r), c)]), st, bud, Q, Lg.No,
    Lg.tot.wk(Mc.M.alloc(r), st, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), bud,
      s => {s == st1 : Cr.Cir.State} & {U32.is_le(Lg.St.next(s), 214748364) == True{} : Bool},
      s => Lg.Tot(Mc.M.do([Mc.M.st(0n, Mc.M.g(r), h), Mc.M.st(1n, Mc.M.g(r), Mc.M.c(1)), Mc.M.st(2n, Mc.M.g(r), a), Mc.M.st(3n, Mc.M.g(r), b), Mc.M.st(4n, Mc.M.g(r), c)]), s, bud, Q, Lg.No),
      Lg.No, Lg.No, hbud,
      s => p => cp.pair_case({s == st1 : Cr.Cir.State}, {U32.is_le(Lg.St.next(s), 214748364) == True{} : Bool},
        Lg.Tot(Mc.M.do([Mc.M.st(0n, Mc.M.g(r), h), Mc.M.st(1n, Mc.M.g(r), Mc.M.c(1)), Mc.M.st(2n, Mc.M.g(r), a), Mc.M.st(3n, Mc.M.g(r), b), Mc.M.st(4n, Mc.M.g(r), c)]), s, bud, Q, Lg.No), p,
        es => hnx1 => (
          +hnx_mk = {(%Equal.sym(U32, Lg.St.next(R.Make.st(st, r, Cr.Cir.Cell{hv, 1, av, bv, cv})), Lg.St.next(st1), enx_put) : {U32.is_le(_, 214748364) == True{} : Bool};
            (%es : {U32.is_le(Lg.St.next(_), 214748364) == True{} : Bool}; hnx1)) :
            {U32.is_le(Lg.St.next(R.Make.st(st, r, Cr.Cir.Cell{hv, 1, av, bv, cv})), 214748364) == True{} : Bool}}
          %Equal.sym(Cr.Cir.State, s, st1, es) :
            Lg.Tot(Mc.M.do([Mc.M.st(0n, Mc.M.g(r), h), Mc.M.st(1n, Mc.M.g(r), Mc.M.c(1)), Mc.M.st(2n, Mc.M.g(r), a), Mc.M.st(3n, Mc.M.g(r), b), Mc.M.st(4n, Mc.M.g(r), c)]), _, bud, Q, Lg.No)
          Lg.tot.seq(Mc.M.st(0n, Mc.M.g(r), h), Mc.M.do([Mc.M.st(1n, Mc.M.g(r), Mc.M.c(1)), Mc.M.st(2n, Mc.M.g(r), a), Mc.M.st(3n, Mc.M.g(r), b), Mc.M.st(4n, Mc.M.g(r), c)]), st1, bud, Q, Lg.No,
            cp.tot_store(0n, Mc.M.g(r), h, st1, bud, s2 => Lg.Tot(Mc.M.do([Mc.M.st(1n, Mc.M.g(r), Mc.M.c(1)), Mc.M.st(2n, Mc.M.g(r), a), Mc.M.st(3n, Mc.M.g(r), b), Mc.M.st(4n, Mc.M.g(r), c)]), s2, bud, Q, Lg.No), Lg.No,
              nd, hv, er1, heh, hi1,
              Lg.tot.seq(Mc.M.st(1n, Mc.M.g(r), Mc.M.c(1)), Mc.M.do([Mc.M.st(2n, Mc.M.g(r), a), Mc.M.st(3n, Mc.M.g(r), b), Mc.M.st(4n, Mc.M.g(r), c)]), st2, bud, Q, Lg.No,
                cp.tot_store(1n, Mc.M.g(r), Mc.M.c(1), st2, bud, s3 => Lg.Tot(Mc.M.do([Mc.M.st(2n, Mc.M.g(r), a), Mc.M.st(3n, Mc.M.g(r), b), Mc.M.st(4n, Mc.M.g(r), c)]), s3, bud, Q, Lg.No), Lg.No,
                  nd, 1, er2, {==}, hi2,
                  Lg.tot.seq(Mc.M.st(2n, Mc.M.g(r), a), Mc.M.do([Mc.M.st(3n, Mc.M.g(r), b), Mc.M.st(4n, Mc.M.g(r), c)]), st3, bud, Q, Lg.No,
                    cp.tot_store(2n, Mc.M.g(r), a, st3, bud, s4 => Lg.Tot(Mc.M.do([Mc.M.st(3n, Mc.M.g(r), b), Mc.M.st(4n, Mc.M.g(r), c)]), s4, bud, Q, Lg.No), Lg.No,
                      nd, av, er3, hea, hi3,
                      Lg.tot.seq(Mc.M.st(3n, Mc.M.g(r), b), Mc.M.do([Mc.M.st(4n, Mc.M.g(r), c)]), st4, bud, Q, Lg.No,
                        cp.tot_store(3n, Mc.M.g(r), b, st4, bud, s5 => Lg.Tot(Mc.M.do([Mc.M.st(4n, Mc.M.g(r), c)]), s5, bud, Q, Lg.No), Lg.No,
                          nd, bv, er4, heb, hi4,
                          Lg.tot.seq(Mc.M.st(4n, Mc.M.g(r), c), Cr.Cir.Stmt.nop{}, st5, bud, Q, Lg.No,
                            cp.tot_store(4n, Mc.M.g(r), c, st5, bud, s6 => Lg.Tot(Cr.Cir.Stmt.nop{}, s6, bud, Q, Lg.No), Lg.No,
                              nd, cv, er5, hec, hi5,
                              cp.tot_nop(st6, bud, Q, Lg.No,
                                (%Equal.sym(Cr.Cir.State, st6, R.Make.st(st, r, Cr.Cir.Cell{hv, 1, av, bv, cv}), es_fin) : Q(_);
                                 hq(hnx_mk))))))))))))))),
      k => s => e => e, R.alloc.spec(x, st, L, r, hrm, hr)))

# --- M.inc exact state lemma ---

def cp.inc_st(+st: Cr.Cir.State, +v: U32) -> Cr.Cir.State:
  Bool.pick(Cr.Cir.State, Hp.Fl(Lg.St.cells(st), v, Mc.F.static()), st,
    Lg.St.store(st, 1n, v, U32.add(Hp.Fd(1n, Lg.St.cells(st), v), 1)))

def cp.tot_inc(+r: Nat, +st: Cr.Cir.State, +v: U32, +bud: Nat, -Q: Cr.Cir.State -> Type,
  +hr: {Lg.Reg(st, r) == Some{v} : Maybe<&2, U32>},
  +hnz: {U32.is_zero(v) == False{} : Bool},
  +hi: {Lg.St.is_cell(st, v) == True{} : Bool},
  q: Q(cp.inc_st(st, v))) -> Lg.Tot(Mc.M.inc(r), st, bud, Q, Lg.No):
  +ene = cp.eval_op(Wa.Wasm.Op.ne{}, Mc.M.g(r), Mc.M.c(0), st, v, 0, hr, {==})
  +ene_v = Equal.trans(Bool, U32.is_ne(v, 0), Bool.not(U32.is_zero(v)), True{},
    {==}, K.bool.not_f(U32.is_zero(v), hnz))
  +ec1 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.ne(Mc.M.g(r), Mc.M.c(0)), st), Some{Bool.to_u32(U32.is_ne(v, 0))}, Some{1},
    ene, Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_ne(v, 0), True{}, ene_v))
  +efl = cp.eval_flag(Mc.M.g(r), Mc.F.static(), st, v, hr, hi)
  +ec2 = cp.eval_eqz(Mc.M.flag(Mc.M.g(r), Mc.F.static()), st, Bool.to_u32(Hp.Fl(Lg.St.cells(st), v, Mc.F.static())), efl)
  cp.tot_when_t(Mc.M.ne(Mc.M.g(r), Mc.M.c(0)),
    Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))),
    st, bud, Q, Lg.No, 1, ec1, {==},
    K.bool.case(Hp.Fl(Lg.St.cells(st), v, Mc.F.static()),
      Q(cp.inc_st(st, v)) -> Lg.Tot(Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), st, bud, Q, Lg.No),
      hst => q1 => (
        +ec2_0 = {(%hst :
          {Cr.Cir.eval(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), st) == Some{Bool.to_u32(U32.is_zero(Bool.to_u32(_)))} : Maybe<&2, U32>}; ec2) :
          {Cr.Cir.eval(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), st) == Some{0} : Maybe<&2, U32>}}
        cp.tot_when_f(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))),
          st, bud, Q, Lg.No, 0, ec2_0, {==},
          (%hst : Q(Bool.pick(Cr.Cir.State, _, st, Lg.St.store(st, 1n, v, U32.add(Hp.Fd(1n, Lg.St.cells(st), v), 1)))); q1))),
      hnst => q1 => (
        +ec2_1 = {(%hnst :
          {Cr.Cir.eval(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), st) == Some{Bool.to_u32(U32.is_zero(Bool.to_u32(_)))} : Maybe<&2, U32>}; ec2) :
          {Cr.Cir.eval(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), st) == Some{1} : Maybe<&2, U32>}}
        +eadd = cp.eval_op(Wa.Wasm.Op.add{}, Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1), st, Hp.Fd(1n, Lg.St.cells(st), v), 1,
          cp.eval_field(1n, Mc.M.g(r), st, v, hr, hi), {==})
        cp.tot_when_t(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))),
          st, bud, Q, Lg.No, 1, ec2_1, {==},
          cp.tot_store(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)), st, bud, Q, Lg.No, v, U32.add(Hp.Fd(1n, Lg.St.cells(st), v), 1),
            hr, eadd, hi,
            (%hnst : Q(Bool.pick(Cr.Cir.State, _, st, Lg.St.store(st, 1n, v, U32.add(Hp.Fd(1n, Lg.St.cells(st), v), 1)))); q1)))))(q))

# --- M.put exact state lemma ---

def cp.tot_put(+rd: Nat, +rk: Nat, +ve: Cr.Cir.Expr, +st: Cr.Cir.State, +d: U32, kn: Nat, +val: U32, +bud: Nat,
  -Q: Cr.Cir.State -> Type,
  +hrd: {Lg.Reg(st, rd) == Some{d} : Maybe<&2, U32>},
  +hrk: {Lg.Reg(st, rk) == Some{U32.from_nat(kn)} : Maybe<&2, U32>},
  +hv: {Cr.Cir.eval(ve, st) == Some{val} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, d) == True{} : Bool},
  +hkn: {Nat.is_eq(kn, 2n) || Nat.is_eq(kn, 3n) || Nat.is_eq(kn, 4n) == True{} : Bool},
  q: Q(Lg.St.store(st, kn, d, val))) -> Lg.Tot(Mc.M.put(rd, rk, ve), st, bud, Q, Lg.No):
  match kn:
    case 2n:
      Lg.tot.if(Mc.M.eq(Mc.M.g(rk), Mc.M.c(2)), Mc.M.st(2n, Mc.M.g(rd), ve),
        Mc.M.if(Mc.M.eq(Mc.M.g(rk), Mc.M.c(3)), Mc.M.st(3n, Mc.M.g(rd), ve), Mc.M.st(4n, Mc.M.g(rd), ve)),
        st, bud, Q, Lg.No, 1, cp.eval_op(Wa.Wasm.Op.eq{}, Mc.M.g(rk), Mc.M.c(2), st, 2, 2, hrk, {==}),
        cp.tot_store(2n, Mc.M.g(rd), ve, st, bud, Q, Lg.No, d, val, hrd, hv, hi, q))
    case 3n:
      Lg.tot.if(Mc.M.eq(Mc.M.g(rk), Mc.M.c(2)), Mc.M.st(2n, Mc.M.g(rd), ve),
        Mc.M.if(Mc.M.eq(Mc.M.g(rk), Mc.M.c(3)), Mc.M.st(3n, Mc.M.g(rd), ve), Mc.M.st(4n, Mc.M.g(rd), ve)),
        st, bud, Q, Lg.No, 0, cp.eval_op(Wa.Wasm.Op.eq{}, Mc.M.g(rk), Mc.M.c(2), st, 3, 2, hrk, {==}),
        Lg.tot.if(Mc.M.eq(Mc.M.g(rk), Mc.M.c(3)), Mc.M.st(3n, Mc.M.g(rd), ve), Mc.M.st(4n, Mc.M.g(rd), ve),
          st, bud, Q, Lg.No, 1, cp.eval_op(Wa.Wasm.Op.eq{}, Mc.M.g(rk), Mc.M.c(3), st, 3, 3, hrk, {==}),
          cp.tot_store(3n, Mc.M.g(rd), ve, st, bud, Q, Lg.No, d, val, hrd, hv, hi, q)))
    case 4n:
      Lg.tot.if(Mc.M.eq(Mc.M.g(rk), Mc.M.c(2)), Mc.M.st(2n, Mc.M.g(rd), ve),
        Mc.M.if(Mc.M.eq(Mc.M.g(rk), Mc.M.c(3)), Mc.M.st(3n, Mc.M.g(rd), ve), Mc.M.st(4n, Mc.M.g(rd), ve)),
        st, bud, Q, Lg.No, 0, cp.eval_op(Wa.Wasm.Op.eq{}, Mc.M.g(rk), Mc.M.c(2), st, 4, 2, hrk, {==}),
        Lg.tot.if(Mc.M.eq(Mc.M.g(rk), Mc.M.c(3)), Mc.M.st(3n, Mc.M.g(rd), ve), Mc.M.st(4n, Mc.M.g(rd), ve),
          st, bud, Q, Lg.No, 0, cp.eval_op(Wa.Wasm.Op.eq{}, Mc.M.g(rk), Mc.M.c(3), st, 4, 3, hrk, {==}),
          cp.tot_store(4n, Mc.M.g(rd), ve, st, bud, Q, Lg.No, d, val, hrd, hv, hi, q)))
    case 0n:
      K.bool.ff(Lg.Tot(Mc.M.put(rd, rk, ve), st, bud, Q, Lg.No), hkn)
    case 1n:
      K.bool.ff(Lg.Tot(Mc.M.put(rd, rk, ve), st, bud, Q, Lg.No), hkn)
    case 5n+_:
      K.bool.ff(Lg.Tot(Mc.M.put(rd, rk, ve), st, bud, Q, Lg.No), hkn)

# --- M.fv.part and M.finish exact state lemmas ---

def cp.fv_part_post(+st: Cr.Cir.State, +nd: U32, +k: Nat, +bit: U32, +cm: U32, +st2: Cr.Cir.State) -> Type:
  &regs2: List<&2, U32> ->
    {st2 == cp.with_regs(st, regs2) : Cr.Cir.State} &
    ({Lg.Regs.kept(Lg.St.regs(st), regs2, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n) == True{} : Bool} &
     {Lg.Reg(st2, Mc.R.cm()) == Some{U32.max(cm, Hp.V.fv.kid(Lg.St.cells(st), nd, k, bit))} : Maybe<&2, U32>})

def cp.fv_part_inner(+st: Cr.Cir.State, +nd: U32, +k: Nat, +bit: U32, +cm: U32, +t1: U32, +t2: U32, +bud: Nat,
  +hnr: {Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) == True{} : Bool},
  +hcm_r: {Lg.Reg(st, Mc.R.cm()) == Some{cm} : Maybe<&2, U32>},
  +ht1_r: {Lg.Reg(st, Mc.R.t1()) == Some{t1} : Maybe<&2, U32>},
  +ht2_r: {Lg.Reg(st, Mc.R.t2()) == Some{t2} : Maybe<&2, U32>},
  +hcm_le: {U32.is_le(cm, 524287) == True{} : Bool},
  +ht1_le: {U32.is_le(t1, 524287) == True{} : Bool},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(Lg.St.cells(st), nd)), bit)) == False{} : Bool},
  +et1: {t1 == Hp.Fv(Lg.St.cells(st), Hp.Fd(k, Lg.St.cells(st), nd)) : U32},
  +et2: {t2 == U32.from_nat(Hs.Tbl.bind(Hp.Tg(Lg.St.cells(st), nd), k)) : U32}) ->
  Lg.Tot(Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.F.fv_max())),
      Mc.M.set(Mc.R.cm(), Mc.M.c(Mc.F.fv_max())),
      Mc.M.when(Mc.M.gt(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())),
        Mc.M.when(Mc.M.gt(Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.g(Mc.R.cm())),
          Mc.M.when(Mc.M.ne(Mc.M.g(Mc.R.cm()), Mc.M.c(Mc.F.fv_max())),
            Mc.M.set(Mc.R.cm(), Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))))))),
    st, bud, st2 => cp.fv_part_post(st, nd, k, bit, cm, st2), Lg.No):
  +m = Lg.St.cells(st)
  +enr = K.nat.is_eq_ok(Lg.St.nregs(st), Mc.Mach.regs(), hnr)
  +hcm_lt = {(%Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), enr) : {Nat.is_lt(Mc.R.cm(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.cm(), Lg.St.nregs(st)) == True{} : Bool}}
  +ekid = {(%Equal.sym(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, nd)), bit)), False{}, hmb) :
    {Bool.pick(U32, _, 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(k, m, nd)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, nd), k)))) == Mc.Img.down(t1, t2) : U32};
    %et1 : {Mc.Img.down(_, U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, nd), k))) == Mc.Img.down(t1, t2) : U32};
    %et2 : {Mc.Img.down(t1, _) == Mc.Img.down(t1, t2) : U32}; {==}) :
    {Hp.V.fv.kid(m, nd, k, bit) == Mc.Img.down(t1, t2) : U32}}
  +e_eq = cp.eval_op(Wa.Wasm.Op.eq{}, Mc.M.g(Mc.R.t1()), Mc.M.c(524287), st, t1, 524287, ht1_r, {==})
  K.bool.case(U32.is_eq(t1, 524287),
    Lg.Tot(Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(524287)),
      Mc.M.set(Mc.R.cm(), Mc.M.c(524287)),
      Mc.M.when(Mc.M.gt(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())),
        Mc.M.when(Mc.M.gt(Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.g(Mc.R.cm())),
          Mc.M.when(Mc.M.ne(Mc.M.g(Mc.R.cm()), Mc.M.c(524287)),
            Mc.M.set(Mc.R.cm(), Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))))))),
      st, bud, st2 => cp.fv_part_post(st, nd, k, bit, cm, st2), Lg.No),
    heq => (
      +e1 = {(%heq : {Cr.Cir.eval(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(524287)), st) == Some{Bool.to_u32(_)} : Maybe<&2, U32>}; e_eq) :
        {Cr.Cir.eval(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(524287)), st) == Some{1} : Maybe<&2, U32>}}
      +edown = {(%Equal.sym(Bool, U32.is_eq(t1, 524287), True{}, heq) : {Bool.pick(U32, _, 524287, Bool.pick(U32, U32.is_gt(t1, t2), U32.sub(t1, t2), 0)) == 524287 : U32}; {==}) :
        {Mc.Img.down(t1, t2) == 524287 : U32}}
      +emax = Equal.trans(U32, U32.max(cm, Hp.V.fv.kid(m, nd, k, bit)), U32.max(cm, 524287), 524287,
        Equal.cong(U32, U32, z => U32.max(cm, z), Hp.V.fv.kid(m, nd, k, bit), 524287, Equal.trans(U32, Hp.V.fv.kid(m, nd, k, bit), Mc.Img.down(t1, t2), 524287, ekid, edown)),
        cp.u32_max_of_le(cm, 524287, hcm_le))
      +st1 = Lg.St.set(st, Mc.R.cm(), 524287)
      +rs1 = List.set(&2, U32, Lg.St.regs(st), Mc.R.cm(), 524287)
      +ew = Equal.trans(Cr.Cir.State, st1, Lg.St.set(cp.with_regs(st, Lg.St.regs(st)), Mc.R.cm(), 524287), cp.with_regs(st, rs1),
        Equal.cong(Cr.Cir.State, Cr.Cir.State, z => Lg.St.set(z, Mc.R.cm(), 524287), st, cp.with_regs(st, Lg.St.regs(st)), Equal.sym(Cr.Cir.State, cp.with_regs(st, Lg.St.regs(st)), st, cp.with_regs_self(st))),
        cp.with_regs_set(st, Lg.St.regs(st), Mc.R.cm(), 524287))
      +ercm = Equal.trans(Maybe<&2, U32>, Lg.Reg(st1, Mc.R.cm()), Some{524287}, Some{U32.max(cm, Hp.V.fv.kid(m, nd, k, bit))},
        Lg.reg.set(st, Mc.R.cm(), 524287, Mc.R.cm(), hcm_lt),
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, 524287, U32.max(cm, Hp.V.fv.kid(m, nd, k, bit)), Equal.sym(U32, U32.max(cm, Hp.V.fv.kid(m, nd, k, bit)), 524287, emax)))
      Lg.tot.if(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(524287)), Mc.M.set(Mc.R.cm(), Mc.M.c(524287)),
        Mc.M.when(Mc.M.gt(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())),
          Mc.M.when(Mc.M.gt(Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.g(Mc.R.cm())),
            Mc.M.when(Mc.M.ne(Mc.M.g(Mc.R.cm()), Mc.M.c(524287)),
              Mc.M.set(Mc.R.cm(), Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())))))),
        st, bud, st2 => cp.fv_part_post(st, nd, k, bit, cm, st2), Lg.No, 1, e1,
        cp.tot_set(Mc.R.cm(), Mc.M.c(524287), st, bud, st2 => cp.fv_part_post(st, nd, k, bit, cm, st2), Lg.No, 524287, {==}, hcm_lt,
          (rs1, (ew, (cp.regs_kept_set(Lg.St.regs(st), Mc.R.cm(), 524287, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n, {==}), ercm)))))),
    hne => (
      +e0 = {(%hne : {Cr.Cir.eval(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(524287)), st) == Some{Bool.to_u32(_)} : Maybe<&2, U32>}; e_eq) :
        {Cr.Cir.eval(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(524287)), st) == Some{0} : Maybe<&2, U32>}}
      +egt = cp.eval_op(Wa.Wasm.Op.gt_u{}, Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()), st, t1, t2, ht1_r, ht2_r)
      Lg.tot.if(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(524287)), Mc.M.set(Mc.R.cm(), Mc.M.c(524287)),
        Mc.M.when(Mc.M.gt(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())),
          Mc.M.when(Mc.M.gt(Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.g(Mc.R.cm())),
            Mc.M.when(Mc.M.ne(Mc.M.g(Mc.R.cm()), Mc.M.c(524287)),
              Mc.M.set(Mc.R.cm(), Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())))))),
        st, bud, st2 => cp.fv_part_post(st, nd, k, bit, cm, st2), Lg.No, 0, e0,
        K.bool.case(U32.is_gt(t1, t2),
          Lg.Tot(Mc.M.when(Mc.M.gt(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())),
            Mc.M.when(Mc.M.gt(Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.g(Mc.R.cm())),
              Mc.M.when(Mc.M.ne(Mc.M.g(Mc.R.cm()), Mc.M.c(524287)),
                Mc.M.set(Mc.R.cm(), Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())))))),
            st, bud, st2 => cp.fv_part_post(st, nd, k, bit, cm, st2), Lg.No),
          hgt => (
            +eg1 = {(%hgt : {Cr.Cir.eval(Mc.M.gt(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), st) == Some{Bool.to_u32(_)} : Maybe<&2, U32>}; egt) :
              {Cr.Cir.eval(Mc.M.gt(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), st) == Some{1} : Maybe<&2, U32>}}
            +d = U32.sub(t1, t2)
            +edown = {(%Equal.sym(Bool, U32.is_eq(t1, 524287), False{}, hne) : {Bool.pick(U32, _, 524287, Bool.pick(U32, U32.is_gt(t1, t2), d, 0)) == d : U32};
              %Equal.sym(Bool, U32.is_gt(t1, t2), True{}, hgt) : {Bool.pick(U32, _, d, 0) == d : U32}; {==}) :
              {Mc.Img.down(t1, t2) == d : U32}}
            +esub = cp.eval_op(Wa.Wasm.Op.sub{}, Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()), st, t1, t2, ht1_r, ht2_r)
            +egc = cp.eval_op(Wa.Wasm.Op.gt_u{}, Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.g(Mc.R.cm()), st, d, cm, esub, hcm_r)
            cp.tot_when_t(Mc.M.gt(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())),
              Mc.M.when(Mc.M.gt(Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.g(Mc.R.cm())),
                Mc.M.when(Mc.M.ne(Mc.M.g(Mc.R.cm()), Mc.M.c(524287)),
                  Mc.M.set(Mc.R.cm(), Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))))),
              st, bud, st2 => cp.fv_part_post(st, nd, k, bit, cm, st2), Lg.No, 1, eg1, {==},
              K.bool.case(U32.is_gt(d, cm),
                Lg.Tot(Mc.M.when(Mc.M.gt(Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.g(Mc.R.cm())),
                  Mc.M.when(Mc.M.ne(Mc.M.g(Mc.R.cm()), Mc.M.c(524287)),
                    Mc.M.set(Mc.R.cm(), Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))))),
                  st, bud, st2 => cp.fv_part_post(st, nd, k, bit, cm, st2), Lg.No),
                hdgt => (
                  +egc1 = {(%hdgt : {Cr.Cir.eval(Mc.M.gt(Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.g(Mc.R.cm())), st) == Some{Bool.to_u32(_)} : Maybe<&2, U32>}; egc) :
                    {Cr.Cir.eval(Mc.M.gt(Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.g(Mc.R.cm())), st) == Some{1} : Maybe<&2, U32>}}
                  +hd_le = {(%edown : {U32.is_le(_, 524287) == True{} : Bool}; cp.down_le(t1, t2, ht1_le)) : {U32.is_le(d, 524287) == True{} : Bool}}
                  +hcm_lt_max = cp.u32_lt_le_trans(cm, d, 524287, cp.u32_lt_of_nat(cm, d, HpV.view.u32.gt_to_nat(d, cm, hdgt)), hd_le)
                  +hcm_ne_max = Equal.trans(Bool, U32.is_ne(cm, 524287), Bool.not(U32.is_eq(cm, 524287)), True{}, {==},
                    K.bool.not_f(U32.is_eq(cm, 524287), cp.u32_ne_of_lt(cm, 524287, hcm_lt_max)))
                  +enc = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.ne(Mc.M.g(Mc.R.cm()), Mc.M.c(524287)), st),
                    Some{Bool.to_u32(U32.is_ne(cm, 524287))}, Some{1},
                    cp.eval_op(Wa.Wasm.Op.ne{}, Mc.M.g(Mc.R.cm()), Mc.M.c(524287), st, cm, 524287, hcm_r, {==}),
                    Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_ne(cm, 524287), True{}, hcm_ne_max))
                  +emax = Equal.trans(U32, U32.max(cm, Hp.V.fv.kid(m, nd, k, bit)), U32.max(cm, d), d,
                    Equal.cong(U32, U32, z => U32.max(cm, z), Hp.V.fv.kid(m, nd, k, bit), d, Equal.trans(U32, Hp.V.fv.kid(m, nd, k, bit), Mc.Img.down(t1, t2), d, ekid, edown)),
                    cp.u32_max_of_le(cm, d, cp.u32_le_of_nat(cm, d, N.weaken(U32.to_nat(cm), U32.to_nat(d), HpV.view.u32.gt_to_nat(d, cm, hdgt)))))
                  +st1 = Lg.St.set(st, Mc.R.cm(), d)
                  +rs1 = List.set(&2, U32, Lg.St.regs(st), Mc.R.cm(), d)
                  +ew = Equal.trans(Cr.Cir.State, st1, Lg.St.set(cp.with_regs(st, Lg.St.regs(st)), Mc.R.cm(), d), cp.with_regs(st, rs1),
                    Equal.cong(Cr.Cir.State, Cr.Cir.State, z => Lg.St.set(z, Mc.R.cm(), d), st, cp.with_regs(st, Lg.St.regs(st)), Equal.sym(Cr.Cir.State, cp.with_regs(st, Lg.St.regs(st)), st, cp.with_regs_self(st))),
                    cp.with_regs_set(st, Lg.St.regs(st), Mc.R.cm(), d))
                  +ercm = Equal.trans(Maybe<&2, U32>, Lg.Reg(st1, Mc.R.cm()), Some{d}, Some{U32.max(cm, Hp.V.fv.kid(m, nd, k, bit))},
                    Lg.reg.set(st, Mc.R.cm(), d, Mc.R.cm(), hcm_lt),
                    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, d, U32.max(cm, Hp.V.fv.kid(m, nd, k, bit)), Equal.sym(U32, U32.max(cm, Hp.V.fv.kid(m, nd, k, bit)), d, emax)))
                  cp.tot_when_t(Mc.M.gt(Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.g(Mc.R.cm())),
                    Mc.M.when(Mc.M.ne(Mc.M.g(Mc.R.cm()), Mc.M.c(524287)), Mc.M.set(Mc.R.cm(), Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())))),
                    st, bud, st2 => cp.fv_part_post(st, nd, k, bit, cm, st2), Lg.No, 1, egc1, {==},
                    cp.tot_when_t(Mc.M.ne(Mc.M.g(Mc.R.cm()), Mc.M.c(524287)), Mc.M.set(Mc.R.cm(), Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))),
                      st, bud, st2 => cp.fv_part_post(st, nd, k, bit, cm, st2), Lg.No, 1, enc, {==},
                      cp.tot_set(Mc.R.cm(), Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), st, bud, st2 => cp.fv_part_post(st, nd, k, bit, cm, st2), Lg.No, d, esub, hcm_lt,
                        (rs1, (ew, (cp.regs_kept_set(Lg.St.regs(st), Mc.R.cm(), d, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n, {==}), ercm))))))),
                hdng => (
                  +egc0 = {(%hdng : {Cr.Cir.eval(Mc.M.gt(Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.g(Mc.R.cm())), st) == Some{Bool.to_u32(_)} : Maybe<&2, U32>}; egc) :
                    {Cr.Cir.eval(Mc.M.gt(Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.g(Mc.R.cm())), st) == Some{0} : Maybe<&2, U32>}}
                  +emax = Equal.trans(U32, U32.max(cm, Hp.V.fv.kid(m, nd, k, bit)), U32.max(cm, d), cm,
                    Equal.cong(U32, U32, z => U32.max(cm, z), Hp.V.fv.kid(m, nd, k, bit), d, Equal.trans(U32, Hp.V.fv.kid(m, nd, k, bit), Mc.Img.down(t1, t2), d, ekid, edown)),
                    K.bool.case(U32.is_gt(cm, d), {U32.max(cm, d) == cm : U32},
                      hgt2 => cp.u32_max_of_gt(cm, d, hgt2),
                      hng2 => Equal.trans(U32, U32.max(cm, d), d, cm,
                        cp.u32_max_of_le(cm, d, cp.u32_le_of_nat(cm, d, HpV.view.u32.not_gt_le(cm, d, hng2))),
                        cp.u32_to_nat_inj(d, cm, cp.nat_le_antisym(U32.to_nat(d), U32.to_nat(cm), HpV.view.u32.not_gt_le(d, cm, hdng), HpV.view.u32.not_gt_le(cm, d, hng2))))))
                  cp.tot_when_f(Mc.M.gt(Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.g(Mc.R.cm())),
                    Mc.M.when(Mc.M.ne(Mc.M.g(Mc.R.cm()), Mc.M.c(524287)), Mc.M.set(Mc.R.cm(), Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())))),
                    st, bud, st2 => cp.fv_part_post(st, nd, k, bit, cm, st2), Lg.No, 0, egc0, {==},
                    (Lg.St.regs(st), (Equal.sym(Cr.Cir.State, cp.with_regs(st, Lg.St.regs(st)), st, cp.with_regs_self(st)),
                      (cp.regs_kept_refl(Lg.St.regs(st), [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n),
                       Equal.trans(Maybe<&2, U32>, Lg.Reg(st, Mc.R.cm()), Some{cm}, Some{U32.max(cm, Hp.V.fv.kid(m, nd, k, bit))}, hcm_r,
                         Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, cm, U32.max(cm, Hp.V.fv.kid(m, nd, k, bit)), Equal.sym(U32, U32.max(cm, Hp.V.fv.kid(m, nd, k, bit)), cm, emax))))))))))),
          hng => (
            +eg0 = {(%hng : {Cr.Cir.eval(Mc.M.gt(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), st) == Some{Bool.to_u32(_)} : Maybe<&2, U32>}; egt) :
              {Cr.Cir.eval(Mc.M.gt(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), st) == Some{0} : Maybe<&2, U32>}}
            +edown = {(%Equal.sym(Bool, U32.is_eq(t1, 524287), False{}, hne) : {Bool.pick(U32, _, 524287, Bool.pick(U32, U32.is_gt(t1, t2), U32.sub(t1, t2), 0)) == 0 : U32};
              %Equal.sym(Bool, U32.is_gt(t1, t2), False{}, hng) : {Bool.pick(U32, _, U32.sub(t1, t2), 0) == 0 : U32}; {==}) :
              {Mc.Img.down(t1, t2) == 0 : U32}}
            +emax = Equal.trans(U32, U32.max(cm, Hp.V.fv.kid(m, nd, k, bit)), U32.max(cm, 0), cm,
              Equal.cong(U32, U32, z => U32.max(cm, z), Hp.V.fv.kid(m, nd, k, bit), 0, Equal.trans(U32, Hp.V.fv.kid(m, nd, k, bit), Mc.Img.down(t1, t2), 0, ekid, edown)),
              cp.u32_max_zero_r(cm))
            cp.tot_when_f(Mc.M.gt(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())),
              Mc.M.when(Mc.M.gt(Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.g(Mc.R.cm())),
                Mc.M.when(Mc.M.ne(Mc.M.g(Mc.R.cm()), Mc.M.c(524287)),
                  Mc.M.set(Mc.R.cm(), Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))))),
              st, bud, st2 => cp.fv_part_post(st, nd, k, bit, cm, st2), Lg.No, 0, eg0, {==},
              (Lg.St.regs(st), (Equal.sym(Cr.Cir.State, cp.with_regs(st, Lg.St.regs(st)), st, cp.with_regs_self(st)),
                (cp.regs_kept_refl(Lg.St.regs(st), [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n),
                 Equal.trans(Maybe<&2, U32>, Lg.Reg(st, Mc.R.cm()), Some{cm}, Some{U32.max(cm, Hp.V.fv.kid(m, nd, k, bit))}, hcm_r,
                   Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, cm, U32.max(cm, Hp.V.fv.kid(m, nd, k, bit)), Equal.sym(U32, U32.max(cm, Hp.V.fv.kid(m, nd, k, bit)), cm, emax))))))))))))

def cp.tot_fv_part(+x: Hp.Cx, +st: Cr.Cir.State, +nd: U32, +k: Nat, +bit: U32, +shift: U32, +cm: U32, +bud: Nat,
  +hfx: {Hp.Fix(x, st) == True{} : Bool},
  +hc: {Lg.Reg(st, Mc.R.cnew()) == Some{nd} : Maybe<&2, U32>},
  +hcm: {Lg.Reg(st, Mc.R.cm()) == Some{cm} : Maybe<&2, U32>},
  +hcm_le: {U32.is_le(cm, 524287) == True{} : Bool},
  +hi: {Lg.St.is_cell(st, nd) == True{} : Bool},
  +htg: {U32.is_lt(Hp.Tg(Lg.St.cells(st), nd), 19) == True{} : Bool},
  +hkc: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(Lg.St.cells(st), nd)), bit)) || Lg.St.is_cell(st, Hp.Fd(k, Lg.St.cells(st), nd)) == True{} : Bool},
  +es: {U32.and(U32.shrn(Hp.Fd(3n, Lg.St.cells(st), U32.add(Mc.I.table(), Hp.Tg(Lg.St.cells(st), nd))), U32.to_nat(U32.and(shift, 31))), 3) ==
        U32.from_nat(Hs.Tbl.bind(Hp.Tg(Lg.St.cells(st), nd), k)) : U32}) ->
  Lg.Tot(Mc.M.fv.part(Mc.R.cnew(), k, bit, shift), st, bud, st2 => cp.fv_part_post(st, nd, k, bit, cm, st2), Lg.No):
  +m = Lg.St.cells(st)
  +tg = Hp.Tg(m, nd)
  +himg = cp.fix_elim(x, st, {Hp.ImgOK(x, m) == True{} : Bool}, hfx, h => _ => _ => _ => _ => _ => _ => _ => _ => _ => h)
  +hnr = cp.fix_elim(x, st, {Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) == True{} : Bool}, hfx, _ => _ => _ => _ => _ => _ => h => _ => _ => _ => h)
  +enr = K.nat.is_eq_ok(Lg.St.nregs(st), Mc.Mach.regs(), hnr)
  +ht1_lt = {(%Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), enr) : {Nat.is_lt(Mc.R.t1(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.t1(), Lg.St.nregs(st)) == True{} : Bool}}
  +e2 = cp.eval_entry(x, 2n, Mc.M.g(Mc.R.cnew()), st, nd, hfx, hc, hi, htg)
  +emask = cp.tbl_elim(x, m, tg, {Hp.Fd(2n, m, U32.add(Mc.I.table(), tg)) == Hs.Tbl.mask(tg) : U32}, himg, htg, em => _ => _ => _ => em)
  +e2m = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.entry(2n, Mc.M.g(Mc.R.cnew())), st),
    Some{Hp.Fd(2n, m, U32.add(Mc.I.table(), tg))}, Some{Hs.Tbl.mask(tg)},
    e2, Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Fd(2n, m, U32.add(Mc.I.table(), tg)), Hs.Tbl.mask(tg), emask))
  +ecnd = cp.eval_op(Wa.Wasm.Op.ne{}, Mc.M.and(Mc.M.entry(2n, Mc.M.g(Mc.R.cnew())), Mc.M.c(bit)), Mc.M.c(0), st,
    U32.and(Hs.Tbl.mask(tg), bit), 0,
    cp.eval_op(Wa.Wasm.Op.and{}, Mc.M.entry(2n, Mc.M.g(Mc.R.cnew())), Mc.M.c(bit), st, Hs.Tbl.mask(tg), bit, e2m, {==}), {==})
  K.bool.case(U32.is_zero(U32.and(Hs.Tbl.mask(tg), bit)),
    Lg.Tot(Mc.M.fv.part(Mc.R.cnew(), k, bit, shift), st, bud, st2 => cp.fv_part_post(st, nd, k, bit, cm, st2), Lg.No),
    hz => (
      +ec0 = {(%hz :
        {Cr.Cir.eval(Mc.M.ne(Mc.M.and(Mc.M.entry(2n, Mc.M.g(Mc.R.cnew())), Mc.M.c(bit)), Mc.M.c(0)), st) == Some{Bool.to_u32(Bool.not(_))} : Maybe<&2, U32>}; ecnd) :
        {Cr.Cir.eval(Mc.M.ne(Mc.M.and(Mc.M.entry(2n, Mc.M.g(Mc.R.cnew())), Mc.M.c(bit)), Mc.M.c(0)), st) == Some{0} : Maybe<&2, U32>}}
      +ek0 = {(%Equal.sym(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(tg), bit)), True{}, hz) :
        {Bool.pick(U32, _, 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(k, m, nd)), U32.from_nat(Hs.Tbl.bind(tg, k)))) == 0 : U32}; {==}) :
        {Hp.V.fv.kid(m, nd, k, bit) == 0 : U32}}
      +emax = Equal.trans(U32, U32.max(cm, Hp.V.fv.kid(m, nd, k, bit)), U32.max(cm, 0), cm,
        Equal.cong(U32, U32, z => U32.max(cm, z), Hp.V.fv.kid(m, nd, k, bit), 0, ek0), cp.u32_max_zero_r(cm))
      cp.tot_when_f(Mc.M.ne(Mc.M.and(Mc.M.entry(2n, Mc.M.g(Mc.R.cnew())), Mc.M.c(bit)), Mc.M.c(0)),
        Mc.M.do([
          Mc.M.set(Mc.R.t1(), Mc.M.fv(Mc.M.f(k, Mc.M.g(Mc.R.cnew())))),
          Mc.M.set(Mc.R.t2(), Mc.M.and(Mc.M.shr(Mc.M.entry(3n, Mc.M.g(Mc.R.cnew())), Mc.M.c(shift)), Mc.M.c(3))),
          Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(524287)),
            Mc.M.set(Mc.R.cm(), Mc.M.c(524287)),
            Mc.M.when(Mc.M.gt(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())),
              Mc.M.when(Mc.M.gt(Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.g(Mc.R.cm())),
                Mc.M.when(Mc.M.ne(Mc.M.g(Mc.R.cm()), Mc.M.c(524287)),
                  Mc.M.set(Mc.R.cm(), Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())))))))]),
        st, bud, st2 => cp.fv_part_post(st, nd, k, bit, cm, st2), Lg.No, 0, ec0, {==},
        (Lg.St.regs(st), (Equal.sym(Cr.Cir.State, cp.with_regs(st, Lg.St.regs(st)), st, cp.with_regs_self(st)),
          (cp.regs_kept_refl(Lg.St.regs(st), [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n),
           Equal.trans(Maybe<&2, U32>, Lg.Reg(st, Mc.R.cm()), Some{cm}, Some{U32.max(cm, Hp.V.fv.kid(m, nd, k, bit))}, hcm,
             Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, cm, U32.max(cm, Hp.V.fv.kid(m, nd, k, bit)), Equal.sym(U32, U32.max(cm, Hp.V.fv.kid(m, nd, k, bit)), cm, emax)))))))),
    hnz => (
      +ec1 = {(%hnz :
        {Cr.Cir.eval(Mc.M.ne(Mc.M.and(Mc.M.entry(2n, Mc.M.g(Mc.R.cnew())), Mc.M.c(bit)), Mc.M.c(0)), st) == Some{Bool.to_u32(Bool.not(_))} : Maybe<&2, U32>}; ecnd) :
        {Cr.Cir.eval(Mc.M.ne(Mc.M.and(Mc.M.entry(2n, Mc.M.g(Mc.R.cnew())), Mc.M.c(bit)), Mc.M.c(0)), st) == Some{1} : Maybe<&2, U32>}}
      +hk_cell = cp.or_elim(U32.is_zero(U32.and(Hs.Tbl.mask(tg), bit)), Lg.St.is_cell(st, Hp.Fd(k, m, nd)),
        {Lg.St.is_cell(st, Hp.Fd(k, m, nd)) == True{} : Bool}, hkc,
        ht => K.bool.tf2({Lg.St.is_cell(st, Hp.Fd(k, m, nd)) == True{} : Bool}, U32.is_zero(U32.and(Hs.Tbl.mask(tg), bit)), ht, hnz), hc2 => hc2)
      +t1v = Hp.Fv(m, Hp.Fd(k, m, nd))
      +et1_ev = cp.eval_fv(Mc.M.f(k, Mc.M.g(Mc.R.cnew())), st, Hp.Fd(k, m, nd), cp.eval_field(k, Mc.M.g(Mc.R.cnew()), st, nd, hc, hi), hk_cell)
      +s1 = Lg.St.set(st, Mc.R.t1(), t1v)
      +hnr1 = Equal.trans(Bool, Nat.is_eq(Lg.St.nregs(s1), Mc.Mach.regs()), Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_eq(z, Mc.Mach.regs()), Lg.St.nregs(s1), Lg.St.nregs(st), Lg.nregs.set(st, Mc.R.t1(), t1v)), hnr)
      +ht2_lt1 = {(%Equal.sym(Nat, Lg.St.nregs(s1), Mc.Mach.regs(), K.nat.is_eq_ok(Lg.St.nregs(s1), Mc.Mach.regs(), hnr1)) : {Nat.is_lt(Mc.R.t2(), _) == True{} : Bool}; {==}) :
        {Nat.is_lt(Mc.R.t2(), Lg.St.nregs(s1)) == True{} : Bool}}
      +hc1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.cnew()), Lg.Reg(st, Mc.R.cnew()), Some{nd}, Lg.reg.set(st, Mc.R.t1(), t1v, Mc.R.cnew(), ht1_lt), hc)
      +hcm1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.cm()), Lg.Reg(st, Mc.R.cm()), Some{cm}, Lg.reg.set(st, Mc.R.t1(), t1v, Mc.R.cm(), ht1_lt), hcm)
      +ht1_1 = Lg.reg.set(st, Mc.R.t1(), t1v, Mc.R.t1(), ht1_lt)
      +hfx1 = cp.st_set_fix(x, st, Mc.R.t1(), t1v, hfx, ht1_lt, {==})
      +hi1_s = Equal.trans(Bool, Lg.St.is_cell(s1, nd), Lg.St.is_cell(st, nd), True{}, cp.st_set_is_cell(st, Mc.R.t1(), t1v, nd), hi)
      +es1c = Lg.cells.set(st, Mc.R.t1(), t1v)
      +htg1_s = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(s1), m, es1c) : {U32.is_lt(Hp.Tg(_, nd), 19) == True{} : Bool}; htg) :
        {U32.is_lt(Hp.Tg(Lg.St.cells(s1), nd), 19) == True{} : Bool}}
      +e_en3 = {(%es1c :
        {Cr.Cir.eval(Mc.M.entry(3n, Mc.M.g(Mc.R.cnew())), s1) == Some{Hp.Fd(3n, _, U32.add(Mc.I.table(), Hp.Tg(_, nd)))} : Maybe<&2, U32>};
        cp.eval_entry(x, 3n, Mc.M.g(Mc.R.cnew()), s1, nd, hfx1, hc1, hi1_s, htg1_s)) :
        {Cr.Cir.eval(Mc.M.entry(3n, Mc.M.g(Mc.R.cnew())), s1) == Some{Hp.Fd(3n, m, U32.add(Mc.I.table(), tg))} : Maybe<&2, U32>}}
      +t2v = U32.from_nat(Hs.Tbl.bind(tg, k))
      +et2_ev = Equal.trans(Maybe<&2, U32>,
        Cr.Cir.eval(Mc.M.and(Mc.M.shr(Mc.M.entry(3n, Mc.M.g(Mc.R.cnew())), Mc.M.c(shift)), Mc.M.c(3)), s1),
        Some{U32.and(U32.shrn(Hp.Fd(3n, m, U32.add(Mc.I.table(), tg)), U32.to_nat(U32.and(shift, 31))), 3)}, Some{t2v},
        cp.eval_op(Wa.Wasm.Op.and{}, Mc.M.shr(Mc.M.entry(3n, Mc.M.g(Mc.R.cnew())), Mc.M.c(shift)), Mc.M.c(3), s1,
          U32.shrn(Hp.Fd(3n, m, U32.add(Mc.I.table(), tg)), U32.to_nat(U32.and(shift, 31))), 3,
          cp.eval_op(Wa.Wasm.Op.shr_u{}, Mc.M.entry(3n, Mc.M.g(Mc.R.cnew())), Mc.M.c(shift), s1,
            Hp.Fd(3n, m, U32.add(Mc.I.table(), tg)), shift, e_en3, {==}), {==}),
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(U32.shrn(Hp.Fd(3n, m, U32.add(Mc.I.table(), tg)), U32.to_nat(U32.and(shift, 31))), 3), t2v, es))
      +s2 = Lg.St.set(s1, Mc.R.t2(), t2v)
      +hnr2 = Equal.trans(Bool, Nat.is_eq(Lg.St.nregs(s2), Mc.Mach.regs()), Nat.is_eq(Lg.St.nregs(s1), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_eq(z, Mc.Mach.regs()), Lg.St.nregs(s2), Lg.St.nregs(s1), Lg.nregs.set(s1, Mc.R.t2(), t2v)), hnr1)
      +hcm2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.cm()), Lg.Reg(s1, Mc.R.cm()), Some{cm}, Lg.reg.set(s1, Mc.R.t2(), t2v, Mc.R.cm(), ht2_lt1), hcm1)
      +ht1_2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.t1()), Lg.Reg(s1, Mc.R.t1()), Some{t1v}, Lg.reg.set(s1, Mc.R.t2(), t2v, Mc.R.t1(), ht2_lt1), ht1_1)
      +ht2_2 = Lg.reg.set(s1, Mc.R.t2(), t2v, Mc.R.t2(), ht2_lt1)
      +ew12 = Equal.trans(Cr.Cir.State, s2, Lg.St.set(cp.with_regs(st, List.set(&2, U32, Lg.St.regs(st), Mc.R.t1(), t1v)), Mc.R.t2(), t2v),
        cp.with_regs(st, List.set(&2, U32, List.set(&2, U32, Lg.St.regs(st), Mc.R.t1(), t1v), Mc.R.t2(), t2v)),
        Equal.cong(Cr.Cir.State, Cr.Cir.State, z => Lg.St.set(z, Mc.R.t2(), t2v), s1, cp.with_regs(st, List.set(&2, U32, Lg.St.regs(st), Mc.R.t1(), t1v)),
          Equal.trans(Cr.Cir.State, s1, Lg.St.set(cp.with_regs(st, Lg.St.regs(st)), Mc.R.t1(), t1v), cp.with_regs(st, List.set(&2, U32, Lg.St.regs(st), Mc.R.t1(), t1v)),
            Equal.cong(Cr.Cir.State, Cr.Cir.State, z => Lg.St.set(z, Mc.R.t1(), t1v), st, cp.with_regs(st, Lg.St.regs(st)), Equal.sym(Cr.Cir.State, cp.with_regs(st, Lg.St.regs(st)), st, cp.with_regs_self(st))),
            cp.with_regs_set(st, Lg.St.regs(st), Mc.R.t1(), t1v))),
        cp.with_regs_set(st, List.set(&2, U32, Lg.St.regs(st), Mc.R.t1(), t1v), Mc.R.t2(), t2v))
      +rs12 = List.set(&2, U32, List.set(&2, U32, Lg.St.regs(st), Mc.R.t1(), t1v), Mc.R.t2(), t2v)
      +ers2 = Equal.trans(List<&2, U32>, Lg.St.regs(s2), Lg.St.regs(cp.with_regs(st, rs12)), rs12,
        Equal.cong(Cr.Cir.State, List<&2, U32>, z => Lg.St.regs(z), s2, cp.with_regs(st, rs12), ew12),
        cp.with_regs_regs(st, rs12))
      +hk12 = cp.regs_kept_trans(Lg.St.regs(st), List.set(&2, U32, Lg.St.regs(st), Mc.R.t1(), t1v), Lg.St.regs(s2), [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n,
        cp.regs_kept_set(Lg.St.regs(st), Mc.R.t1(), t1v, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n, {==}),
        (%Equal.sym(List<&2, U32>, Lg.St.regs(s2), rs12, ers2) :
          {Lg.Regs.kept(List.set(&2, U32, Lg.St.regs(st), Mc.R.t1(), t1v), _, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n) == True{} : Bool};
         cp.regs_kept_set(List.set(&2, U32, Lg.St.regs(st), Mc.R.t1(), t1v), Mc.R.t2(), t2v, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n, {==})))
      +es2c = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s2), Lg.St.cells(s1), m, Lg.cells.set(s1, Mc.R.t2(), t2v), Lg.cells.set(st, Mc.R.t1(), t1v))
      +hinner = cp.fv_part_inner(s2, nd, k, bit, cm, t1v, t2v, bud, hnr2, hcm2, ht1_2, ht2_2, hcm_le, cp.u32_shrn_13_le(Hp.Fd(0n, m, Hp.Fd(k, m, nd))),
        (%Equal.sym(Cr.Cir.Cells, Lg.St.cells(s2), m, es2c) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(_, nd)), bit)) == False{} : Bool}; hnz),
        (%Equal.sym(Cr.Cir.Cells, Lg.St.cells(s2), m, es2c) : {t1v == Hp.Fv(_, Hp.Fd(k, _, nd)) : U32}; {==}),
        (%Equal.sym(Cr.Cir.Cells, Lg.St.cells(s2), m, es2c) : {t2v == U32.from_nat(Hs.Tbl.bind(Hp.Tg(_, nd), k)) : U32}; {==}))
      cp.tot_when_t(Mc.M.ne(Mc.M.and(Mc.M.entry(2n, Mc.M.g(Mc.R.cnew())), Mc.M.c(bit)), Mc.M.c(0)),
        Mc.M.do([
          Mc.M.set(Mc.R.t1(), Mc.M.fv(Mc.M.f(k, Mc.M.g(Mc.R.cnew())))),
          Mc.M.set(Mc.R.t2(), Mc.M.and(Mc.M.shr(Mc.M.entry(3n, Mc.M.g(Mc.R.cnew())), Mc.M.c(shift)), Mc.M.c(3))),
          Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(524287)),
            Mc.M.set(Mc.R.cm(), Mc.M.c(524287)),
            Mc.M.when(Mc.M.gt(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())),
              Mc.M.when(Mc.M.gt(Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.g(Mc.R.cm())),
                Mc.M.when(Mc.M.ne(Mc.M.g(Mc.R.cm()), Mc.M.c(524287)),
                  Mc.M.set(Mc.R.cm(), Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())))))))]),
        st, bud, st2 => cp.fv_part_post(st, nd, k, bit, cm, st2), Lg.No, 1, ec1, {==},
        Lg.tot.seq(Mc.M.set(Mc.R.t1(), Mc.M.fv(Mc.M.f(k, Mc.M.g(Mc.R.cnew())))),
          Mc.M.do([
            Mc.M.set(Mc.R.t2(), Mc.M.and(Mc.M.shr(Mc.M.entry(3n, Mc.M.g(Mc.R.cnew())), Mc.M.c(shift)), Mc.M.c(3))),
            Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(524287)),
              Mc.M.set(Mc.R.cm(), Mc.M.c(524287)),
              Mc.M.when(Mc.M.gt(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())),
                Mc.M.when(Mc.M.gt(Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.g(Mc.R.cm())),
                  Mc.M.when(Mc.M.ne(Mc.M.g(Mc.R.cm()), Mc.M.c(524287)),
                    Mc.M.set(Mc.R.cm(), Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())))))))]),
          st, bud, st2 => cp.fv_part_post(st, nd, k, bit, cm, st2), Lg.No,
          cp.tot_set(Mc.R.t1(), Mc.M.fv(Mc.M.f(k, Mc.M.g(Mc.R.cnew()))), st, bud,
            s => Lg.Tot(Mc.M.do([
              Mc.M.set(Mc.R.t2(), Mc.M.and(Mc.M.shr(Mc.M.entry(3n, Mc.M.g(Mc.R.cnew())), Mc.M.c(shift)), Mc.M.c(3))),
              Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(524287)),
                Mc.M.set(Mc.R.cm(), Mc.M.c(524287)),
                Mc.M.when(Mc.M.gt(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())),
                  Mc.M.when(Mc.M.gt(Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.g(Mc.R.cm())),
                    Mc.M.when(Mc.M.ne(Mc.M.g(Mc.R.cm()), Mc.M.c(524287)),
                      Mc.M.set(Mc.R.cm(), Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())))))))]),
              s, bud, st2 => cp.fv_part_post(st, nd, k, bit, cm, st2), Lg.No), Lg.No, t1v, et1_ev, ht1_lt,
            Lg.tot.seq(Mc.M.set(Mc.R.t2(), Mc.M.and(Mc.M.shr(Mc.M.entry(3n, Mc.M.g(Mc.R.cnew())), Mc.M.c(shift)), Mc.M.c(3))),
              Mc.M.do([
                Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(524287)),
                  Mc.M.set(Mc.R.cm(), Mc.M.c(524287)),
                  Mc.M.when(Mc.M.gt(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())),
                    Mc.M.when(Mc.M.gt(Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.g(Mc.R.cm())),
                      Mc.M.when(Mc.M.ne(Mc.M.g(Mc.R.cm()), Mc.M.c(524287)),
                        Mc.M.set(Mc.R.cm(), Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())))))))]),
              s1, bud, st2 => cp.fv_part_post(st, nd, k, bit, cm, st2), Lg.No,
              cp.tot_set(Mc.R.t2(), Mc.M.and(Mc.M.shr(Mc.M.entry(3n, Mc.M.g(Mc.R.cnew())), Mc.M.c(shift)), Mc.M.c(3)), s1, bud,
                s => Lg.Tot(Mc.M.do([
                  Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(524287)),
                    Mc.M.set(Mc.R.cm(), Mc.M.c(524287)),
                    Mc.M.when(Mc.M.gt(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())),
                      Mc.M.when(Mc.M.gt(Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.g(Mc.R.cm())),
                        Mc.M.when(Mc.M.ne(Mc.M.g(Mc.R.cm()), Mc.M.c(524287)),
                          Mc.M.set(Mc.R.cm(), Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())))))))]),
                  s, bud, st2 => cp.fv_part_post(st, nd, k, bit, cm, st2), Lg.No), Lg.No, t2v, et2_ev, ht2_lt1,
                Lg.tot.seq(
                  Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(524287)),
                    Mc.M.set(Mc.R.cm(), Mc.M.c(524287)),
                    Mc.M.when(Mc.M.gt(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())),
                      Mc.M.when(Mc.M.gt(Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.g(Mc.R.cm())),
                        Mc.M.when(Mc.M.ne(Mc.M.g(Mc.R.cm()), Mc.M.c(524287)),
                          Mc.M.set(Mc.R.cm(), Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))))))),
                  Cr.Cir.Stmt.nop{}, s2, bud, st2 => cp.fv_part_post(st, nd, k, bit, cm, st2), Lg.No,
                  Lg.tot.wk(
                    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(524287)),
                      Mc.M.set(Mc.R.cm(), Mc.M.c(524287)),
                      Mc.M.when(Mc.M.gt(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())),
                        Mc.M.when(Mc.M.gt(Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.g(Mc.R.cm())),
                          Mc.M.when(Mc.M.ne(Mc.M.g(Mc.R.cm()), Mc.M.c(524287)),
                            Mc.M.set(Mc.R.cm(), Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))))))),
                    s2, bud, bud, st2 => cp.fv_part_post(s2, nd, k, bit, cm, st2),
                    st2 => Lg.Tot(Cr.Cir.Stmt.nop{}, st2, bud, st3 => cp.fv_part_post(st, nd, k, bit, cm, st3), Lg.No),
                    Lg.No, Lg.No, cp.nat_is_le_refl(bud),
                    st3 => p => cp.sig_case(List<&2, U32>,
                      rs3 => {st3 == cp.with_regs(s2, rs3) : Cr.Cir.State} &
                        ({Lg.Regs.kept(Lg.St.regs(s2), rs3, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n) == True{} : Bool} &
                         {Lg.Reg(st3, Mc.R.cm()) == Some{U32.max(cm, Hp.V.fv.kid(Lg.St.cells(s2), nd, k, bit))} : Maybe<&2, U32>}),
                      Lg.Tot(Cr.Cir.Stmt.nop{}, st3, bud, st4 => cp.fv_part_post(st, nd, k, bit, cm, st4), Lg.No), p,
                      rs3 => q => cp.pair_t({st3 == cp.with_regs(s2, rs3) : Cr.Cir.State},
                        {Lg.Regs.kept(Lg.St.regs(s2), rs3, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n) == True{} : Bool} &
                        {Lg.Reg(st3, Mc.R.cm()) == Some{U32.max(cm, Hp.V.fv.kid(Lg.St.cells(s2), nd, k, bit))} : Maybe<&2, U32>},
                        Lg.Tot(Cr.Cir.Stmt.nop{}, st3, bud, st4 => cp.fv_part_post(st, nd, k, bit, cm, st4), Lg.No), q,
                        es3 => q2 => cp.pair_case({Lg.Regs.kept(Lg.St.regs(s2), rs3, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n) == True{} : Bool},
                          {Lg.Reg(st3, Mc.R.cm()) == Some{U32.max(cm, Hp.V.fv.kid(Lg.St.cells(s2), nd, k, bit))} : Maybe<&2, U32>},
                          Lg.Tot(Cr.Cir.Stmt.nop{}, st3, bud, st4 => cp.fv_part_post(st, nd, k, bit, cm, st4), Lg.No), q2,
                          hk3 => ercm3 => (
                            +ew3 = Equal.trans(Cr.Cir.State, st3, cp.with_regs(s2, rs3), cp.with_regs(st, rs3), es3,
                              Equal.trans(Cr.Cir.State, cp.with_regs(s2, rs3), cp.with_regs(cp.with_regs(st, List.set(&2, U32, List.set(&2, U32, Lg.St.regs(st), Mc.R.t1(), t1v), Mc.R.t2(), t2v)), rs3), cp.with_regs(st, rs3),
                                Equal.cong(Cr.Cir.State, Cr.Cir.State, z => cp.with_regs(z, rs3), s2, cp.with_regs(st, List.set(&2, U32, List.set(&2, U32, Lg.St.regs(st), Mc.R.t1(), t1v), Mc.R.t2(), t2v)), ew12),
                                cp.with_regs_comp(st, List.set(&2, U32, List.set(&2, U32, Lg.St.regs(st), Mc.R.t1(), t1v), Mc.R.t2(), t2v), rs3)))
                            +hk_all = cp.regs_kept_trans(Lg.St.regs(st), Lg.St.regs(s2), rs3, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n, hk12, hk3)
                            +ercm_f = {(%es2c : {Lg.Reg(st3, Mc.R.cm()) == Some{U32.max(cm, Hp.V.fv.kid(_, nd, k, bit))} : Maybe<&2, U32>}; ercm3) :
                              {Lg.Reg(st3, Mc.R.cm()) == Some{U32.max(cm, Hp.V.fv.kid(m, nd, k, bit))} : Maybe<&2, U32>}}
                            cp.tot_nop(st3, bud, st4 => cp.fv_part_post(st, nd, k, bit, cm, st4), Lg.No, (rs3, (ew3, (hk_all, ercm_f)))))))),
                    k2 => s => e => e, hinner)))))))))

def cp.fin_data(+m: Cr.Cir.Cells, +nd: U32) -> U32:
  Bool.pick(U32, U32.is_eq(Hp.Tg(m, nd), Mc.T.tup()),
    Bool.pick(U32, (U32.is_eq(Hp.Qn(m, nd), 0) || Hp.Fl(m, Hp.Fd(2n, m, nd), 512)) && Hp.Fl(m, Hp.Fd(3n, m, nd), 512), 512, 0), 0)

def cp.fin_hdr(+m: Cr.Cir.Cells, +nd: U32) -> U32:
  Mc.Img.header(Hp.Tg(m, nd), Hp.Qn(m, nd), cp.fin_data(m, nd), Hp.V.fv.kids(m, nd))

def cp.finish_post(+st: Cr.Cir.State, +nd: U32, +st2: Cr.Cir.State) -> Type:
  &regs2: List<&2, U32> ->
    {st2 == Lg.St.store(cp.with_regs(Lg.St.store(st, 1n, nd, 1), regs2), 0n, nd, cp.fin_hdr(Lg.St.cells(st), nd)) : Cr.Cir.State} &
    {Lg.Regs.kept(Lg.St.regs(st), regs2, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n) == True{} : Bool}

def cp.with_regs_fix(+x: Hp.Cx, +st: Cr.Cir.State, +rs: List<&2, U32>,
  +hfx: {Hp.Fix(x, st) == True{} : Bool},
  +hk: {Lg.Regs.kept(Lg.St.regs(st), rs, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n) == True{} : Bool}) ->
  {Hp.Fix(x, cp.with_regs(st, rs)) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +s1 = cp.with_regs(s0, rs)
      +elen = cp.regs_kept_len(regs, rs, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n, hk)
      +efr = cp.with_regs_reg(s0, rs, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], Mc.R.free(), hk, {==})
      +esfr = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(s1, Mc.R.free()), Lg.Reg(s0, Mc.R.free()), efr)
      cp.fix_elim(x, s0, {Hp.Fix(x, s1) == True{} : Bool}, hfx,
        himg => eim => efi => himfi => hfinx => hnx => hnr => hon => ho => hfr =>
          cp.fix_intro(x, s1, himg, eim, efi, himfi, hfinx, hnx,
            (%Equal.sym(Nat, List.length(&2, U32, rs), List.length(&2, U32, regs), elen) : {Nat.is_eq(_, Mc.Mach.regs()) == True{} : Bool}; hnr),
            hon, ho,
            (%Equal.sym(U32, Lg.St.reg(s1, Mc.R.free()), Lg.St.reg(s0, Mc.R.free()), esfr) :
              {U32.is_zero(_) || Cr.Cir.is_cell(_, image, first, next) == True{} : Bool}; hfr)))

def cp.fd_store1_k(+m: Cr.Cir.Cells, +nd: U32, k: Nat,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) || Nat.is_eq(k, 4n) == True{} : Bool}) ->
  {Hp.Fd(k, Cr.Cir.Cells.set(m, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, nd), 1)), nd) == Hp.Fd(k, m, nd) : U32}:
  match k:
    case 2n:
      cp.same_fds(m, Cr.Cir.Cells.set(m, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, nd), 1)), nd,
        {Hp.Fd(2n, Cr.Cir.Cells.set(m, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, nd), 1)), nd) == Hp.Fd(2n, m, nd) : U32},
        cp.vsame_store1(m, nd, 1, nd), _ => b => _ => _ => b)
    case 3n:
      cp.same_fds(m, Cr.Cir.Cells.set(m, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, nd), 1)), nd,
        {Hp.Fd(3n, Cr.Cir.Cells.set(m, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, nd), 1)), nd) == Hp.Fd(3n, m, nd) : U32},
        cp.vsame_store1(m, nd, 1, nd), _ => _ => c => _ => c)
    case 4n:
      cp.same_fds(m, Cr.Cir.Cells.set(m, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, nd), 1)), nd,
        {Hp.Fd(4n, Cr.Cir.Cells.set(m, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, nd), 1)), nd) == Hp.Fd(4n, m, nd) : U32},
        cp.vsame_store1(m, nd, 1, nd), _ => _ => _ => d => d)
    case 0n:
      K.bool.ff({Hp.Fd(0n, Cr.Cir.Cells.set(m, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, nd), 1)), nd) == Hp.Fd(0n, m, nd) : U32}, hk)
    case 1n:
      K.bool.ff({Hp.Fd(1n, Cr.Cir.Cells.set(m, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, nd), 1)), nd) == Hp.Fd(1n, m, nd) : U32}, hk)
    case 5n+p:
      K.bool.ff({Hp.Fd(5n+p, Cr.Cir.Cells.set(m, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, nd), 1)), nd) == Hp.Fd(5n+p, m, nd) : U32}, hk)

def cp.fv_kid_store1(+m: Cr.Cir.Cells, +nd: U32, +k: Nat, +bit: U32,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) || Nat.is_eq(k, 4n) == True{} : Bool}) ->
  {Hp.V.fv.kid(Cr.Cir.Cells.set(m, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, nd), 1)), nd, k, bit) == Hp.V.fv.kid(m, nd, k, bit) : U32}:
  +m1 = Cr.Cir.Cells.set(m, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, nd), 1))
  +ef0 = cp.same_fds(m, m1, nd, {Hp.Fd(0n, m1, nd) == Hp.Fd(0n, m, nd) : U32}, cp.vsame_store1(m, nd, 1, nd), a => _ => _ => _ => a)
  +efk = cp.fd_store1_k(m, nd, k, hk)
  +etg = Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m1, nd), Hp.Fd(0n, m, nd), ef0)
  +ec0 = cp.same_fds(m, m1, Hp.Fd(k, m, nd), {Hp.Fd(0n, m1, Hp.Fd(k, m, nd)) == Hp.Fd(0n, m, Hp.Fd(k, m, nd)) : U32},
    cp.vsame_store1(m, nd, 1, Hp.Fd(k, m, nd)), a => _ => _ => _ => a)
  +efv = Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, m1, Hp.Fd(k, m1, nd)), Hp.Fd(0n, m, Hp.Fd(k, m, nd)),
    Equal.trans(U32, Hp.Fd(0n, m1, Hp.Fd(k, m1, nd)), Hp.Fd(0n, m1, Hp.Fd(k, m, nd)), Hp.Fd(0n, m, Hp.Fd(k, m, nd)),
      Equal.cong(U32, U32, z => Hp.Fd(0n, m1, z), Hp.Fd(k, m1, nd), Hp.Fd(k, m, nd), efk), ec0))
  %Equal.sym(U32, Hp.Tg(m1, nd), Hp.Tg(m, nd), etg) :
    {Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), bit)), 0, Mc.Img.down(Hp.Fv(m1, Hp.Fd(k, m1, nd)), U32.from_nat(Hs.Tbl.bind(_, k)))) == Hp.V.fv.kid(m, nd, k, bit) : U32}
  %Equal.sym(U32, Hp.Fv(m1, Hp.Fd(k, m1, nd)), Hp.Fv(m, Hp.Fd(k, m, nd)), efv) :
    {Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, nd)), bit)), 0, Mc.Img.down(_, U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, nd), k)))) == Hp.V.fv.kid(m, nd, k, bit) : U32}
  {==}

def cp.fv_kid_le(+m: Cr.Cir.Cells, +nd: U32, +k: Nat, +bit: U32) -> {U32.is_le(Hp.V.fv.kid(m, nd, k, bit), 524287) == True{} : Bool}:
  K.bool.case(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, nd)), bit)), {U32.is_le(Hp.V.fv.kid(m, nd, k, bit), 524287) == True{} : Bool},
    hz => (%Equal.sym(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, nd)), bit)), True{}, hz) :
      {U32.is_le(Bool.pick(U32, _, 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(k, m, nd)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, nd), k)))), 524287) == True{} : Bool}; {==}),
    hnz => (%Equal.sym(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, nd)), bit)), False{}, hnz) :
      {U32.is_le(Bool.pick(U32, _, 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(k, m, nd)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, nd), k)))), 524287) == True{} : Bool};
      cp.down_le(Hp.Fv(m, Hp.Fd(k, m, nd)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, nd), k)), cp.u32_shrn_13_le(Hp.Fd(0n, m, Hp.Fd(k, m, nd))))))

def cp.finish_tail(+x: Hp.Cx, +st0: Cr.Cir.State, +st1: Cr.Cir.State, +st: Cr.Cir.State, +rs_prev: List<&2, U32>, +nd: U32, +bud: Nat,
  +es1: {st1 == Lg.St.store(st0, 1n, nd, 1) : Cr.Cir.State},
  +ew: {st == cp.with_regs(st1, rs_prev) : Cr.Cir.State},
  +hk_prev: {Lg.Regs.kept(Lg.St.regs(st0), rs_prev, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n) == True{} : Bool},
  +hfx0: {Hp.Fix(x, st0) == True{} : Bool},
  +hc0: {Lg.Reg(st0, Mc.R.cnew()) == Some{nd} : Maybe<&2, U32>},
  +hcm: {Lg.Reg(st, Mc.R.cm()) == Some{Hp.V.fv.kids(Lg.St.cells(st0), nd)} : Maybe<&2, U32>},
  +hi0: {Lg.St.is_cell(st0, nd) == True{} : Bool},
  +hk2: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(Lg.St.cells(st0), nd)), 1)) || Lg.St.is_cell(st0, Hp.Fd(2n, Lg.St.cells(st0), nd)) == True{} : Bool},
  +hk3: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(Lg.St.cells(st0), nd)), 2)) || Lg.St.is_cell(st0, Hp.Fd(3n, Lg.St.cells(st0), nd)) == True{} : Bool}) ->
  Lg.Tot(Mc.M.do([
      Mc.M.set(Mc.R.t1(), Mc.M.c(0)),
      Mc.M.when(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.cnew())), Mc.M.c(Mc.T.tup())),
        Mc.M.set(Mc.R.t1(), Mc.M.data.of(Mc.M.f(2n, Mc.M.g(Mc.R.cnew())), Mc.M.f(3n, Mc.M.g(Mc.R.cnew())), Mc.M.q(Mc.M.g(Mc.R.cnew()))))),
      Mc.M.st(0n, Mc.M.g(Mc.R.cnew()), Mc.M.or(Mc.M.or(Mc.M.and(Mc.M.f(0n, Mc.M.g(Mc.R.cnew())), Mc.M.c(255)), Mc.M.g(Mc.R.t1())), Mc.M.shl(Mc.M.g(Mc.R.cm()), Mc.M.c(13))))]),
    st, bud, st2 => cp.finish_post(st0, nd, st2), Lg.No):
  +m0 = Lg.St.cells(st0)
  +m1 = Lg.St.cells(st1)
  +em1 = Equal.trans(Cr.Cir.Cells, m1, Lg.St.cells(Lg.St.store(st0, 1n, nd, 1)),
    Cr.Cir.Cells.set(m0, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m0, nd), 1)),
    Equal.cong(Cr.Cir.State, Cr.Cir.Cells, z => Lg.St.cells(z), st1, Lg.St.store(st0, 1n, nd, 1), es1),
    Lg.cells.store(st0, 1n, nd, 1))
  +ec_st = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st), m1, Cr.Cir.Cells.set(m0, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m0, nd), 1)),
    Equal.trans(Cr.Cir.Cells, Lg.St.cells(st), Lg.St.cells(cp.with_regs(st1, rs_prev)), m1,
      Equal.cong(Cr.Cir.State, Cr.Cir.Cells, z => Lg.St.cells(z), st, cp.with_regs(st1, rs_prev), ew),
      cp.with_regs_cells(st1, rs_prev)), em1)
  +ef0 = cp.same_fds(m0, Lg.St.cells(st), nd, {Hp.Fd(0n, Lg.St.cells(st), nd) == Hp.Fd(0n, m0, nd) : U32},
    (%Equal.sym(Cr.Cir.Cells, Lg.St.cells(st), Cr.Cir.Cells.set(m0, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m0, nd), 1)), ec_st) :
      {Hp.V.same(m0, _, nd) == True{} : Bool}; cp.vsame_store1(m0, nd, 1, nd)), a => _ => _ => _ => a)
  +ef2 = cp.same_fds(m0, Lg.St.cells(st), nd, {Hp.Fd(2n, Lg.St.cells(st), nd) == Hp.Fd(2n, m0, nd) : U32},
    (%Equal.sym(Cr.Cir.Cells, Lg.St.cells(st), Cr.Cir.Cells.set(m0, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m0, nd), 1)), ec_st) :
      {Hp.V.same(m0, _, nd) == True{} : Bool}; cp.vsame_store1(m0, nd, 1, nd)), _ => b => _ => _ => b)
  +ef3 = cp.same_fds(m0, Lg.St.cells(st), nd, {Hp.Fd(3n, Lg.St.cells(st), nd) == Hp.Fd(3n, m0, nd) : U32},
    (%Equal.sym(Cr.Cir.Cells, Lg.St.cells(st), Cr.Cir.Cells.set(m0, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m0, nd), 1)), ec_st) :
      {Hp.V.same(m0, _, nd) == True{} : Bool}; cp.vsame_store1(m0, nd, 1, nd)), _ => _ => c => _ => c)
  +hnr0 = cp.fix_elim(x, st0, {Nat.is_eq(Lg.St.nregs(st0), Mc.Mach.regs()) == True{} : Bool}, hfx0, _ => _ => _ => _ => _ => _ => h => _ => _ => _ => h)
  +elen = cp.regs_kept_len(Lg.St.regs(st0), rs_prev, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n, hk_prev)
  +enr_st = Equal.trans(Nat, Lg.St.nregs(st), List.length(&2, U32, rs_prev), Mc.Mach.regs(),
    Equal.trans(Nat, Lg.St.nregs(st), Lg.St.nregs(cp.with_regs(st1, rs_prev)), List.length(&2, U32, rs_prev),
      Equal.cong(Cr.Cir.State, Nat, z => Lg.St.nregs(z), st, cp.with_regs(st1, rs_prev), ew), cp.with_regs_nregs(st1, rs_prev)),
    Equal.trans(Nat, List.length(&2, U32, rs_prev), Lg.St.nregs(st0), Mc.Mach.regs(), elen, K.nat.is_eq_ok(Lg.St.nregs(st0), Mc.Mach.regs(), hnr0)))
  +ht1_lt = {(%Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), enr_st) : {Nat.is_lt(Mc.R.t1(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.t1(), Lg.St.nregs(st)) == True{} : Bool}}
  +er_s1 = Equal.trans(List<&2, U32>, Lg.St.regs(st1), Lg.St.regs(Lg.St.store(st0, 1n, nd, 1)), Lg.St.regs(st0),
    Equal.cong(Cr.Cir.State, List<&2, U32>, z => Lg.St.regs(z), st1, Lg.St.store(st0, 1n, nd, 1), es1),
    cp.st_store_regs(st0, 1n, nd, 1))
  +hk_s1 = {(%Equal.sym(List<&2, U32>, Lg.St.regs(st1), Lg.St.regs(st0), er_s1) :
    {Lg.Regs.kept(_, rs_prev, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n) == True{} : Bool}; hk_prev) :
    {Lg.Regs.kept(Lg.St.regs(st1), rs_prev, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n) == True{} : Bool}}
  +hc1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st1, Mc.R.cnew()), Lg.Reg(Lg.St.store(st0, 1n, nd, 1), Mc.R.cnew()), Some{nd},
    Equal.cong(Cr.Cir.State, Maybe<&2, U32>, z => Lg.Reg(z, Mc.R.cnew()), st1, Lg.St.store(st0, 1n, nd, 1), es1),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(Lg.St.store(st0, 1n, nd, 1), Mc.R.cnew()), Lg.Reg(st0, Mc.R.cnew()), Some{nd},
      Lg.reg.store(st0, 1n, nd, 1, Mc.R.cnew()), hc0))
  +hc_st = Equal.trans(Maybe<&2, U32>, Lg.Reg(st, Mc.R.cnew()), Lg.Reg(st1, Mc.R.cnew()), Some{nd},
    Equal.trans(Maybe<&2, U32>, Lg.Reg(st, Mc.R.cnew()), Lg.Reg(cp.with_regs(st1, rs_prev), Mc.R.cnew()), Lg.Reg(st1, Mc.R.cnew()),
      Equal.cong(Cr.Cir.State, Maybe<&2, U32>, z => Lg.Reg(z, Mc.R.cnew()), st, cp.with_regs(st1, rs_prev), ew),
      cp.with_regs_reg(st1, rs_prev, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], Mc.R.cnew(), hk_s1, {==})), hc1)
  +hi1 = Equal.trans(Bool, Lg.St.is_cell(st1, nd), Lg.St.is_cell(Lg.St.store(st0, 1n, nd, 1), nd), True{},
    Equal.cong(Cr.Cir.State, Bool, z => Lg.St.is_cell(z, nd), st1, Lg.St.store(st0, 1n, nd, 1), es1),
    Equal.trans(Bool, Lg.St.is_cell(Lg.St.store(st0, 1n, nd, 1), nd), Lg.St.is_cell(st0, nd), True{}, cp.st_store_is_cell(st0, 1n, nd, 1, nd), hi0))
  +hi_st = Equal.trans(Bool, Lg.St.is_cell(st, nd), Lg.St.is_cell(st1, nd), True{},
    Equal.trans(Bool, Lg.St.is_cell(st, nd), Lg.St.is_cell(cp.with_regs(st1, rs_prev), nd), Lg.St.is_cell(st1, nd),
      Equal.cong(Cr.Cir.State, Bool, z => Lg.St.is_cell(z, nd), st, cp.with_regs(st1, rs_prev), ew),
      cp.with_regs_is_cell(st1, rs_prev, nd)), hi1)
  +sa = Lg.St.set(st, Mc.R.t1(), 0)
  +rsa = List.set(&2, U32, rs_prev, Mc.R.t1(), 0)
  +ewa = Equal.trans(Cr.Cir.State, sa, Lg.St.set(cp.with_regs(st1, rs_prev), Mc.R.t1(), 0), cp.with_regs(st1, rsa),
    Equal.cong(Cr.Cir.State, Cr.Cir.State, z => Lg.St.set(z, Mc.R.t1(), 0), st, cp.with_regs(st1, rs_prev), ew),
    cp.with_regs_set(st1, rs_prev, Mc.R.t1(), 0))
  +hka = cp.regs_kept_trans(Lg.St.regs(st0), rs_prev, rsa, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n, hk_prev,
    cp.regs_kept_set(rs_prev, Mc.R.t1(), 0, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n, {==}))
  +hca = Equal.trans(Maybe<&2, U32>, Lg.Reg(sa, Mc.R.cnew()), Lg.Reg(st, Mc.R.cnew()), Some{nd}, Lg.reg.set(st, Mc.R.t1(), 0, Mc.R.cnew(), ht1_lt), hc_st)
  +hcma = Equal.trans(Maybe<&2, U32>, Lg.Reg(sa, Mc.R.cm()), Lg.Reg(st, Mc.R.cm()), Some{Hp.V.fv.kids(m0, nd)}, Lg.reg.set(st, Mc.R.t1(), 0, Mc.R.cm(), ht1_lt), hcm)
  +ht1a = Lg.reg.set(st, Mc.R.t1(), 0, Mc.R.t1(), ht1_lt)
  +ht1_lta = {(%Equal.sym(Nat, Lg.St.nregs(sa), Lg.St.nregs(st), Lg.nregs.set(st, Mc.R.t1(), 0)) : {Nat.is_lt(Mc.R.t1(), _) == True{} : Bool}; ht1_lt) :
    {Nat.is_lt(Mc.R.t1(), Lg.St.nregs(sa)) == True{} : Bool}}
  +hia = Equal.trans(Bool, Lg.St.is_cell(sa, nd), Lg.St.is_cell(st, nd), True{}, cp.st_set_is_cell(st, Mc.R.t1(), 0, nd), hi_st)
  +eca = Equal.trans(Cr.Cir.Cells, Lg.St.cells(sa), Lg.St.cells(st), Cr.Cir.Cells.set(m0, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m0, nd), 1)),
    Lg.cells.set(st, Mc.R.t1(), 0), ec_st)
  +ef0a = Equal.trans(U32, Hp.Fd(0n, Lg.St.cells(sa), nd), Hp.Fd(0n, Lg.St.cells(st), nd), Hp.Fd(0n, m0, nd),
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(0n, z, nd), Lg.St.cells(sa), Lg.St.cells(st), Lg.cells.set(st, Mc.R.t1(), 0)), ef0)
  +etga = Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, Lg.St.cells(sa), nd), Hp.Fd(0n, m0, nd), ef0a)
  +e_tup = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.cnew())), Mc.M.c(Mc.T.tup())), sa),
    Some{Bool.to_u32(U32.is_eq(Hp.Tg(Lg.St.cells(sa), nd), Mc.T.tup()))}, Some{Bool.to_u32(U32.is_eq(Hp.Tg(m0, nd), Mc.T.tup()))},
    cp.eval_op(Wa.Wasm.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.cnew())), Mc.M.c(Mc.T.tup()), sa, Hp.Tg(Lg.St.cells(sa), nd), Mc.T.tup(),
      cp.eval_tag(Mc.M.g(Mc.R.cnew()), sa, nd, hca, hia), {==}),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{Bool.to_u32(U32.is_eq(z, Mc.T.tup()))}, Hp.Tg(Lg.St.cells(sa), nd), Hp.Tg(m0, nd), etga))
  Lg.tot.seq(Mc.M.set(Mc.R.t1(), Mc.M.c(0)),
    Mc.M.do([
      Mc.M.when(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.cnew())), Mc.M.c(Mc.T.tup())),
        Mc.M.set(Mc.R.t1(), Mc.M.data.of(Mc.M.f(2n, Mc.M.g(Mc.R.cnew())), Mc.M.f(3n, Mc.M.g(Mc.R.cnew())), Mc.M.q(Mc.M.g(Mc.R.cnew()))))),
      Mc.M.st(0n, Mc.M.g(Mc.R.cnew()), Mc.M.or(Mc.M.or(Mc.M.and(Mc.M.f(0n, Mc.M.g(Mc.R.cnew())), Mc.M.c(255)), Mc.M.g(Mc.R.t1())), Mc.M.shl(Mc.M.g(Mc.R.cm()), Mc.M.c(13))))]),
    st, bud, st2 => cp.finish_post(st0, nd, st2), Lg.No,
    cp.tot_set(Mc.R.t1(), Mc.M.c(0), st, bud,
      s => Lg.Tot(Mc.M.do([
        Mc.M.when(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.cnew())), Mc.M.c(Mc.T.tup())),
          Mc.M.set(Mc.R.t1(), Mc.M.data.of(Mc.M.f(2n, Mc.M.g(Mc.R.cnew())), Mc.M.f(3n, Mc.M.g(Mc.R.cnew())), Mc.M.q(Mc.M.g(Mc.R.cnew()))))),
        Mc.M.st(0n, Mc.M.g(Mc.R.cnew()), Mc.M.or(Mc.M.or(Mc.M.and(Mc.M.f(0n, Mc.M.g(Mc.R.cnew())), Mc.M.c(255)), Mc.M.g(Mc.R.t1())), Mc.M.shl(Mc.M.g(Mc.R.cm()), Mc.M.c(13))))]),
        s, bud, st2 => cp.finish_post(st0, nd, st2), Lg.No), Lg.No, 0, {==}, ht1_lt,
      Lg.tot.seq(
        Mc.M.when(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.cnew())), Mc.M.c(Mc.T.tup())),
          Mc.M.set(Mc.R.t1(), Mc.M.data.of(Mc.M.f(2n, Mc.M.g(Mc.R.cnew())), Mc.M.f(3n, Mc.M.g(Mc.R.cnew())), Mc.M.q(Mc.M.g(Mc.R.cnew()))))),
        Mc.M.do([Mc.M.st(0n, Mc.M.g(Mc.R.cnew()), Mc.M.or(Mc.M.or(Mc.M.and(Mc.M.f(0n, Mc.M.g(Mc.R.cnew())), Mc.M.c(255)), Mc.M.g(Mc.R.t1())), Mc.M.shl(Mc.M.g(Mc.R.cm()), Mc.M.c(13))))]),
        sa, bud, st2 => cp.finish_post(st0, nd, st2), Lg.No,
        K.bool.case(U32.is_eq(Hp.Tg(m0, nd), Mc.T.tup()),
          Lg.Tot(Mc.M.when(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.cnew())), Mc.M.c(Mc.T.tup())),
              Mc.M.set(Mc.R.t1(), Mc.M.data.of(Mc.M.f(2n, Mc.M.g(Mc.R.cnew())), Mc.M.f(3n, Mc.M.g(Mc.R.cnew())), Mc.M.q(Mc.M.g(Mc.R.cnew()))))),
            sa, bud,
            s => Lg.Tot(Mc.M.do([Mc.M.st(0n, Mc.M.g(Mc.R.cnew()), Mc.M.or(Mc.M.or(Mc.M.and(Mc.M.f(0n, Mc.M.g(Mc.R.cnew())), Mc.M.c(255)), Mc.M.g(Mc.R.t1())), Mc.M.shl(Mc.M.g(Mc.R.cm()), Mc.M.c(13))))]), s, bud, st2 => cp.finish_post(st0, nd, st2), Lg.No), Lg.No),
          htup => (
            +et1 = {(%htup :
              {Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.cnew())), Mc.M.c(Mc.T.tup())), sa) == Some{Bool.to_u32(_)} : Maybe<&2, U32>}; e_tup) :
              {Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.cnew())), Mc.M.c(Mc.T.tup())), sa) == Some{1} : Maybe<&2, U32>}}
            +etg_eq = cp.u32_is_eq_ok(Hp.Tg(m0, nd), Mc.T.tup(), htup)
            +hi_k2 = cp.or_elim(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m0, nd)), 1)), Lg.St.is_cell(st0, Hp.Fd(2n, m0, nd)),
              {Lg.St.is_cell(st0, Hp.Fd(2n, m0, nd)) == True{} : Bool}, hk2,
              hz => K.bool.tf({Lg.St.is_cell(st0, Hp.Fd(2n, m0, nd)) == True{} : Bool}, (%etg_eq : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == True{} : Bool}; hz)), h => h)
            +hi_k3 = cp.or_elim(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m0, nd)), 2)), Lg.St.is_cell(st0, Hp.Fd(3n, m0, nd)),
              {Lg.St.is_cell(st0, Hp.Fd(3n, m0, nd)) == True{} : Bool}, hk3,
              hz => K.bool.tf({Lg.St.is_cell(st0, Hp.Fd(3n, m0, nd)) == True{} : Bool}, (%etg_eq : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == True{} : Bool}; hz)), h => h)
            +ef2a = Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(sa), nd), Hp.Fd(2n, Lg.St.cells(st), nd), Hp.Fd(2n, m0, nd),
              Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, nd), Lg.St.cells(sa), Lg.St.cells(st), Lg.cells.set(st, Mc.R.t1(), 0)), ef2)
            +ef3a = Equal.trans(U32, Hp.Fd(3n, Lg.St.cells(sa), nd), Hp.Fd(3n, Lg.St.cells(st), nd), Hp.Fd(3n, m0, nd),
              Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(3n, z, nd), Lg.St.cells(sa), Lg.St.cells(st), Lg.cells.set(st, Mc.R.t1(), 0)), ef3)
            +eqna = Equal.cong(U32, U32, z => U32.and(U32.shrn(z, 6n), 3), Hp.Fd(0n, Lg.St.cells(sa), nd), Hp.Fd(0n, m0, nd), ef0a)
            +hi_k2a = Equal.trans(Bool, Lg.St.is_cell(sa, Hp.Fd(2n, m0, nd)), Lg.St.is_cell(st1, Hp.Fd(2n, m0, nd)), True{},
              Equal.trans(Bool, Lg.St.is_cell(sa, Hp.Fd(2n, m0, nd)), Lg.St.is_cell(cp.with_regs(st1, rsa), Hp.Fd(2n, m0, nd)), Lg.St.is_cell(st1, Hp.Fd(2n, m0, nd)),
                Equal.cong(Cr.Cir.State, Bool, z => Lg.St.is_cell(z, Hp.Fd(2n, m0, nd)), sa, cp.with_regs(st1, rsa), ewa), cp.with_regs_is_cell(st1, rsa, Hp.Fd(2n, m0, nd))),
              Equal.trans(Bool, Lg.St.is_cell(st1, Hp.Fd(2n, m0, nd)), Lg.St.is_cell(Lg.St.store(st0, 1n, nd, 1), Hp.Fd(2n, m0, nd)), True{},
                Equal.cong(Cr.Cir.State, Bool, z => Lg.St.is_cell(z, Hp.Fd(2n, m0, nd)), st1, Lg.St.store(st0, 1n, nd, 1), es1),
                Equal.trans(Bool, Lg.St.is_cell(Lg.St.store(st0, 1n, nd, 1), Hp.Fd(2n, m0, nd)), Lg.St.is_cell(st0, Hp.Fd(2n, m0, nd)), True{},
                  cp.st_store_is_cell(st0, 1n, nd, 1, Hp.Fd(2n, m0, nd)), hi_k2)))
            +hi_k3a = Equal.trans(Bool, Lg.St.is_cell(sa, Hp.Fd(3n, m0, nd)), Lg.St.is_cell(st1, Hp.Fd(3n, m0, nd)), True{},
              Equal.trans(Bool, Lg.St.is_cell(sa, Hp.Fd(3n, m0, nd)), Lg.St.is_cell(cp.with_regs(st1, rsa), Hp.Fd(3n, m0, nd)), Lg.St.is_cell(st1, Hp.Fd(3n, m0, nd)),
                Equal.cong(Cr.Cir.State, Bool, z => Lg.St.is_cell(z, Hp.Fd(3n, m0, nd)), sa, cp.with_regs(st1, rsa), ewa), cp.with_regs_is_cell(st1, rsa, Hp.Fd(3n, m0, nd))),
              Equal.trans(Bool, Lg.St.is_cell(st1, Hp.Fd(3n, m0, nd)), Lg.St.is_cell(Lg.St.store(st0, 1n, nd, 1), Hp.Fd(3n, m0, nd)), True{},
                Equal.cong(Cr.Cir.State, Bool, z => Lg.St.is_cell(z, Hp.Fd(3n, m0, nd)), st1, Lg.St.store(st0, 1n, nd, 1), es1),
                Equal.trans(Bool, Lg.St.is_cell(Lg.St.store(st0, 1n, nd, 1), Hp.Fd(3n, m0, nd)), Lg.St.is_cell(st0, Hp.Fd(3n, m0, nd)), True{},
                  cp.st_store_is_cell(st0, 1n, nd, 1, Hp.Fd(3n, m0, nd)), hi_k3)))
            +efa2 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(2n, Mc.M.g(Mc.R.cnew())), sa), Some{Hp.Fd(2n, Lg.St.cells(sa), nd)}, Some{Hp.Fd(2n, m0, nd)},
              cp.eval_field(2n, Mc.M.g(Mc.R.cnew()), sa, nd, hca, hia), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Fd(2n, Lg.St.cells(sa), nd), Hp.Fd(2n, m0, nd), ef2a))
            +efa3 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(3n, Mc.M.g(Mc.R.cnew())), sa), Some{Hp.Fd(3n, Lg.St.cells(sa), nd)}, Some{Hp.Fd(3n, m0, nd)},
              cp.eval_field(3n, Mc.M.g(Mc.R.cnew()), sa, nd, hca, hia), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Fd(3n, Lg.St.cells(sa), nd), Hp.Fd(3n, m0, nd), ef3a))
            +eqa = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.q(Mc.M.g(Mc.R.cnew())), sa), Some{Hp.Qn(Lg.St.cells(sa), nd)}, Some{Hp.Qn(m0, nd)},
              cp.eval_q(Mc.M.g(Mc.R.cnew()), sa, nd, hca, hia), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Qn(Lg.St.cells(sa), nd), Hp.Qn(m0, nd), eqna))
            +eha = Equal.trans(U32, Hp.Fd(0n, Lg.St.cells(sa), Hp.Fd(2n, m0, nd)), Hp.Fd(0n, m0, Hp.Fd(2n, m0, nd)), Hp.Fd(0n, m0, Hp.Fd(2n, m0, nd)),
              cp.same_fds(m0, Lg.St.cells(sa), Hp.Fd(2n, m0, nd), {Hp.Fd(0n, Lg.St.cells(sa), Hp.Fd(2n, m0, nd)) == Hp.Fd(0n, m0, Hp.Fd(2n, m0, nd)) : U32},
                (%Equal.sym(Cr.Cir.Cells, Lg.St.cells(sa), Cr.Cir.Cells.set(m0, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m0, nd), 1)), eca) :
                  {Hp.V.same(m0, _, Hp.Fd(2n, m0, nd)) == True{} : Bool}; cp.vsame_store1(m0, nd, 1, Hp.Fd(2n, m0, nd))), a => _ => _ => _ => a), {==})
            +ehb = cp.same_fds(m0, Lg.St.cells(sa), Hp.Fd(3n, m0, nd), {Hp.Fd(0n, Lg.St.cells(sa), Hp.Fd(3n, m0, nd)) == Hp.Fd(0n, m0, Hp.Fd(3n, m0, nd)) : U32},
              (%Equal.sym(Cr.Cir.Cells, Lg.St.cells(sa), Cr.Cir.Cells.set(m0, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m0, nd), 1)), eca) :
                {Hp.V.same(m0, _, Hp.Fd(3n, m0, nd)) == True{} : Bool}; cp.vsame_store1(m0, nd, 1, Hp.Fd(3n, m0, nd))), a => _ => _ => _ => a)
            +e_f0a = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(0n, Mc.M.f(2n, Mc.M.g(Mc.R.cnew()))), sa),
              Some{Hp.Fd(0n, Lg.St.cells(sa), Hp.Fd(2n, m0, nd))}, Some{Hp.Fd(0n, m0, Hp.Fd(2n, m0, nd))},
              cp.eval_field(0n, Mc.M.f(2n, Mc.M.g(Mc.R.cnew())), sa, Hp.Fd(2n, m0, nd), efa2, hi_k2a),
              Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Fd(0n, Lg.St.cells(sa), Hp.Fd(2n, m0, nd)), Hp.Fd(0n, m0, Hp.Fd(2n, m0, nd)), eha))
            +e_f0b = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(0n, Mc.M.f(3n, Mc.M.g(Mc.R.cnew()))), sa),
              Some{Hp.Fd(0n, Lg.St.cells(sa), Hp.Fd(3n, m0, nd))}, Some{Hp.Fd(0n, m0, Hp.Fd(3n, m0, nd))},
              cp.eval_field(0n, Mc.M.f(3n, Mc.M.g(Mc.R.cnew())), sa, Hp.Fd(3n, m0, nd), efa3, hi_k3a),
              Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Fd(0n, Lg.St.cells(sa), Hp.Fd(3n, m0, nd)), Hp.Fd(0n, m0, Hp.Fd(3n, m0, nd)), ehb))
            +datv = cp.fin_data(m0, nd)
            +e_datv = {(%Equal.sym(Bool, U32.is_eq(Hp.Tg(m0, nd), Mc.T.tup()), True{}, htup) :
              {Bool.pick(U32, (U32.is_eq(Hp.Qn(m0, nd), 0) || Hp.Fl(m0, Hp.Fd(2n, m0, nd), 512)) && Hp.Fl(m0, Hp.Fd(3n, m0, nd), 512), 512, 0) ==
               Bool.pick(U32, _, Bool.pick(U32, (U32.is_eq(Hp.Qn(m0, nd), 0) || Hp.Fl(m0, Hp.Fd(2n, m0, nd), 512)) && Hp.Fl(m0, Hp.Fd(3n, m0, nd), 512), 512, 0), 0) : U32}; {==}) :
              {Bool.pick(U32, (U32.is_eq(Hp.Qn(m0, nd), 0) || Hp.Fl(m0, Hp.Fd(2n, m0, nd), 512)) && Hp.Fl(m0, Hp.Fd(3n, m0, nd), 512), 512, 0) == datv : U32}}
            +e_dof = Equal.trans(Maybe<&2, U32>,
              Cr.Cir.eval(Mc.M.data.of(Mc.M.f(2n, Mc.M.g(Mc.R.cnew())), Mc.M.f(3n, Mc.M.g(Mc.R.cnew())), Mc.M.q(Mc.M.g(Mc.R.cnew()))), sa),
              Some{U32.and(U32.and(Hp.Fd(0n, m0, Hp.Fd(3n, m0, nd)), U32.or(Hp.Fd(0n, m0, Hp.Fd(2n, m0, nd)), U32.sub(0, Bool.to_u32(U32.is_eq(Hp.Qn(m0, nd), 0))))), 512)},
              Some{datv},
              cp.eval_op(Wa.Wasm.Op.and{},
                Mc.M.and(Mc.M.f(0n, Mc.M.f(3n, Mc.M.g(Mc.R.cnew()))), Mc.M.or(Mc.M.f(0n, Mc.M.f(2n, Mc.M.g(Mc.R.cnew()))), Mc.M.sub(Mc.M.c(0), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.cnew())), Mc.M.c(0))))),
                Mc.M.c(512), sa,
                U32.and(Hp.Fd(0n, m0, Hp.Fd(3n, m0, nd)), U32.or(Hp.Fd(0n, m0, Hp.Fd(2n, m0, nd)), U32.sub(0, Bool.to_u32(U32.is_eq(Hp.Qn(m0, nd), 0))))), 512,
                cp.eval_op(Wa.Wasm.Op.and{},
                  Mc.M.f(0n, Mc.M.f(3n, Mc.M.g(Mc.R.cnew()))),
                  Mc.M.or(Mc.M.f(0n, Mc.M.f(2n, Mc.M.g(Mc.R.cnew()))), Mc.M.sub(Mc.M.c(0), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.cnew())), Mc.M.c(0)))), sa,
                  Hp.Fd(0n, m0, Hp.Fd(3n, m0, nd)), U32.or(Hp.Fd(0n, m0, Hp.Fd(2n, m0, nd)), U32.sub(0, Bool.to_u32(U32.is_eq(Hp.Qn(m0, nd), 0)))),
                  e_f0b, cp.eval_op(Wa.Wasm.Op.or{}, Mc.M.f(0n, Mc.M.f(2n, Mc.M.g(Mc.R.cnew()))), Mc.M.sub(Mc.M.c(0), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.cnew())), Mc.M.c(0))), sa,
                    Hp.Fd(0n, m0, Hp.Fd(2n, m0, nd)), U32.sub(0, Bool.to_u32(U32.is_eq(Hp.Qn(m0, nd), 0))), e_f0a,
                    cp.eval_op(Wa.Wasm.Op.sub{}, Mc.M.c(0), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.cnew())), Mc.M.c(0)), sa, 0, Bool.to_u32(U32.is_eq(Hp.Qn(m0, nd), 0)),
                      {==}, cp.eval_op(Wa.Wasm.Op.eq{}, Mc.M.q(Mc.M.g(Mc.R.cnew())), Mc.M.c(0), sa, Hp.Qn(m0, nd), 0, eqa, {==})))), {==}),
              Equal.cong(U32, Maybe<&2, U32>, z => Some{z},
                U32.and(U32.and(Hp.Fd(0n, m0, Hp.Fd(3n, m0, nd)), U32.or(Hp.Fd(0n, m0, Hp.Fd(2n, m0, nd)), U32.sub(0, Bool.to_u32(U32.is_eq(Hp.Qn(m0, nd), 0))))), 512), datv,
                Equal.trans(U32, U32.and(U32.and(Hp.Fd(0n, m0, Hp.Fd(3n, m0, nd)), U32.or(Hp.Fd(0n, m0, Hp.Fd(2n, m0, nd)), U32.sub(0, Bool.to_u32(U32.is_eq(Hp.Qn(m0, nd), 0))))), 512),
                  Bool.pick(U32, (U32.is_eq(Hp.Qn(m0, nd), 0) || Hp.Fl(m0, Hp.Fd(2n, m0, nd), 512)) && Hp.Fl(m0, Hp.Fd(3n, m0, nd), 512), 512, 0), datv,
                  cp.data_of_val(Hp.Fd(0n, m0, Hp.Fd(2n, m0, nd)), Hp.Fd(0n, m0, Hp.Fd(3n, m0, nd)), Hp.Qn(m0, nd)), e_datv)))
            +sb = Lg.St.set(sa, Mc.R.t1(), datv)
            +rsb = List.set(&2, U32, rsa, Mc.R.t1(), datv)
            +ewb = Equal.trans(Cr.Cir.State, sb, Lg.St.set(cp.with_regs(st1, rsa), Mc.R.t1(), datv), cp.with_regs(st1, rsb),
              Equal.cong(Cr.Cir.State, Cr.Cir.State, z => Lg.St.set(z, Mc.R.t1(), datv), sa, cp.with_regs(st1, rsa), ewa),
              cp.with_regs_set(st1, rsa, Mc.R.t1(), datv))
            +hkb = cp.regs_kept_trans(Lg.St.regs(st0), rsa, rsb, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n, hka,
              cp.regs_kept_set(rsa, Mc.R.t1(), datv, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n, {==}))
            +hcb = Equal.trans(Maybe<&2, U32>, Lg.Reg(sb, Mc.R.cnew()), Lg.Reg(sa, Mc.R.cnew()), Some{nd}, Lg.reg.set(sa, Mc.R.t1(), datv, Mc.R.cnew(), ht1_lta), hca)
            +hcmb = Equal.trans(Maybe<&2, U32>, Lg.Reg(sb, Mc.R.cm()), Lg.Reg(sa, Mc.R.cm()), Some{Hp.V.fv.kids(m0, nd)}, Lg.reg.set(sa, Mc.R.t1(), datv, Mc.R.cm(), ht1_lta), hcma)
            +ht1b = Lg.reg.set(sa, Mc.R.t1(), datv, Mc.R.t1(), ht1_lta)
            +hib = Equal.trans(Bool, Lg.St.is_cell(sb, nd), Lg.St.is_cell(sa, nd), True{}, cp.st_set_is_cell(sa, Mc.R.t1(), datv, nd), hia)
            +ef0b = Equal.trans(U32, Hp.Fd(0n, Lg.St.cells(sb), nd), Hp.Fd(0n, Lg.St.cells(sa), nd), Hp.Fd(0n, m0, nd),
              Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(0n, z, nd), Lg.St.cells(sb), Lg.St.cells(sa), Lg.cells.set(sa, Mc.R.t1(), datv)), ef0a)
            +e_hdr = Equal.trans(Maybe<&2, U32>,
              Cr.Cir.eval(Mc.M.or(Mc.M.or(Mc.M.and(Mc.M.f(0n, Mc.M.g(Mc.R.cnew())), Mc.M.c(255)), Mc.M.g(Mc.R.t1())), Mc.M.shl(Mc.M.g(Mc.R.cm()), Mc.M.c(13))), sb),
              Some{U32.or(U32.or(U32.and(Hp.Fd(0n, m0, nd), 255), datv), U32.shln(Hp.V.fv.kids(m0, nd), 13n))},
              Some{cp.fin_hdr(m0, nd)},
              cp.eval_op(Wa.Wasm.Op.or{}, Mc.M.or(Mc.M.and(Mc.M.f(0n, Mc.M.g(Mc.R.cnew())), Mc.M.c(255)), Mc.M.g(Mc.R.t1())), Mc.M.shl(Mc.M.g(Mc.R.cm()), Mc.M.c(13)), sb,
                U32.or(U32.and(Hp.Fd(0n, m0, nd), 255), datv), U32.shln(Hp.V.fv.kids(m0, nd), 13n),
                cp.eval_op(Wa.Wasm.Op.or{}, Mc.M.and(Mc.M.f(0n, Mc.M.g(Mc.R.cnew())), Mc.M.c(255)), Mc.M.g(Mc.R.t1()), sb,
                  U32.and(Hp.Fd(0n, m0, nd), 255), datv,
                  cp.eval_op(Wa.Wasm.Op.and{}, Mc.M.f(0n, Mc.M.g(Mc.R.cnew())), Mc.M.c(255), sb, Hp.Fd(0n, m0, nd), 255,
                    Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(0n, Mc.M.g(Mc.R.cnew())), sb), Some{Hp.Fd(0n, Lg.St.cells(sb), nd)}, Some{Hp.Fd(0n, m0, nd)},
                      cp.eval_field(0n, Mc.M.g(Mc.R.cnew()), sb, nd, hcb, hib), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Fd(0n, Lg.St.cells(sb), nd), Hp.Fd(0n, m0, nd), ef0b)), {==}), ht1b),
                cp.eval_op(Wa.Wasm.Op.shl{}, Mc.M.g(Mc.R.cm()), Mc.M.c(13), sb, Hp.V.fv.kids(m0, nd), 13, hcmb, {==})),
              Equal.cong(U32, Maybe<&2, U32>, z => Some{U32.or(U32.or(z, datv), U32.shln(Hp.V.fv.kids(m0, nd), 13n))},
                U32.and(Hp.Fd(0n, m0, nd), 255), U32.or(Hp.Tg(m0, nd), U32.shln(Hp.Qn(m0, nd), 6n)), cp.u32_and_255_parts(Hp.Fd(0n, m0, nd))))
            cp.tot_when_t(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.cnew())), Mc.M.c(Mc.T.tup())),
              Mc.M.set(Mc.R.t1(), Mc.M.data.of(Mc.M.f(2n, Mc.M.g(Mc.R.cnew())), Mc.M.f(3n, Mc.M.g(Mc.R.cnew())), Mc.M.q(Mc.M.g(Mc.R.cnew())))),
              sa, bud,
              s => Lg.Tot(Mc.M.do([Mc.M.st(0n, Mc.M.g(Mc.R.cnew()), Mc.M.or(Mc.M.or(Mc.M.and(Mc.M.f(0n, Mc.M.g(Mc.R.cnew())), Mc.M.c(255)), Mc.M.g(Mc.R.t1())), Mc.M.shl(Mc.M.g(Mc.R.cm()), Mc.M.c(13))))]), s, bud, st2 => cp.finish_post(st0, nd, st2), Lg.No), Lg.No, 1, et1, {==},
              cp.tot_set(Mc.R.t1(), Mc.M.data.of(Mc.M.f(2n, Mc.M.g(Mc.R.cnew())), Mc.M.f(3n, Mc.M.g(Mc.R.cnew())), Mc.M.q(Mc.M.g(Mc.R.cnew()))), sa, bud,
                s => Lg.Tot(Mc.M.do([Mc.M.st(0n, Mc.M.g(Mc.R.cnew()), Mc.M.or(Mc.M.or(Mc.M.and(Mc.M.f(0n, Mc.M.g(Mc.R.cnew())), Mc.M.c(255)), Mc.M.g(Mc.R.t1())), Mc.M.shl(Mc.M.g(Mc.R.cm()), Mc.M.c(13))))]), s, bud, st2 => cp.finish_post(st0, nd, st2), Lg.No), Lg.No, datv, e_dof, ht1_lta,
                Lg.tot.seq(Mc.M.st(0n, Mc.M.g(Mc.R.cnew()), Mc.M.or(Mc.M.or(Mc.M.and(Mc.M.f(0n, Mc.M.g(Mc.R.cnew())), Mc.M.c(255)), Mc.M.g(Mc.R.t1())), Mc.M.shl(Mc.M.g(Mc.R.cm()), Mc.M.c(13)))),
                  Cr.Cir.Stmt.nop{}, sb, bud, st2 => cp.finish_post(st0, nd, st2), Lg.No,
                  cp.tot_store(0n, Mc.M.g(Mc.R.cnew()), Mc.M.or(Mc.M.or(Mc.M.and(Mc.M.f(0n, Mc.M.g(Mc.R.cnew())), Mc.M.c(255)), Mc.M.g(Mc.R.t1())), Mc.M.shl(Mc.M.g(Mc.R.cm()), Mc.M.c(13))), sb, bud,
                    s => Lg.Tot(Cr.Cir.Stmt.nop{}, s, bud, st2 => cp.finish_post(st0, nd, st2), Lg.No), Lg.No, nd, cp.fin_hdr(m0, nd), hcb, e_hdr, hib,
                    cp.tot_nop(Lg.St.store(sb, 0n, nd, cp.fin_hdr(m0, nd)), bud, st2 => cp.finish_post(st0, nd, st2), Lg.No,
                      (rsb, (Equal.trans(Cr.Cir.State, Lg.St.store(sb, 0n, nd, cp.fin_hdr(m0, nd)),
                        Lg.St.store(cp.with_regs(st1, rsb), 0n, nd, cp.fin_hdr(m0, nd)),
                        Lg.St.store(cp.with_regs(Lg.St.store(st0, 1n, nd, 1), rsb), 0n, nd, cp.fin_hdr(m0, nd)),
                        Equal.cong(Cr.Cir.State, Cr.Cir.State, z => Lg.St.store(z, 0n, nd, cp.fin_hdr(m0, nd)), sb, cp.with_regs(st1, rsb), ewb),
                        Equal.cong(Cr.Cir.State, Cr.Cir.State, z => Lg.St.store(cp.with_regs(z, rsb), 0n, nd, cp.fin_hdr(m0, nd)), st1, Lg.St.store(st0, 1n, nd, 1), es1)), hkb)))))))),
          hntup => (
            +et0 = {(%hntup :
              {Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.cnew())), Mc.M.c(Mc.T.tup())), sa) == Some{Bool.to_u32(_)} : Maybe<&2, U32>}; e_tup) :
              {Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.cnew())), Mc.M.c(Mc.T.tup())), sa) == Some{0} : Maybe<&2, U32>}}
            +e_dat0 = {(%Equal.sym(Bool, U32.is_eq(Hp.Tg(m0, nd), Mc.T.tup()), False{}, hntup) :
              {0 == Bool.pick(U32, _, Bool.pick(U32, (U32.is_eq(Hp.Qn(m0, nd), 0) || Hp.Fl(m0, Hp.Fd(2n, m0, nd), 512)) && Hp.Fl(m0, Hp.Fd(3n, m0, nd), 512), 512, 0), 0) : U32}; {==}) :
              {0 == cp.fin_data(m0, nd) : U32}}
            +e_hdr = Equal.trans(Maybe<&2, U32>,
              Cr.Cir.eval(Mc.M.or(Mc.M.or(Mc.M.and(Mc.M.f(0n, Mc.M.g(Mc.R.cnew())), Mc.M.c(255)), Mc.M.g(Mc.R.t1())), Mc.M.shl(Mc.M.g(Mc.R.cm()), Mc.M.c(13))), sa),
              Some{U32.or(U32.or(U32.and(Hp.Fd(0n, m0, nd), 255), 0), U32.shln(Hp.V.fv.kids(m0, nd), 13n))},
              Some{cp.fin_hdr(m0, nd)},
              cp.eval_op(Wa.Wasm.Op.or{}, Mc.M.or(Mc.M.and(Mc.M.f(0n, Mc.M.g(Mc.R.cnew())), Mc.M.c(255)), Mc.M.g(Mc.R.t1())), Mc.M.shl(Mc.M.g(Mc.R.cm()), Mc.M.c(13)), sa,
                U32.or(U32.and(Hp.Fd(0n, m0, nd), 255), 0), U32.shln(Hp.V.fv.kids(m0, nd), 13n),
                cp.eval_op(Wa.Wasm.Op.or{}, Mc.M.and(Mc.M.f(0n, Mc.M.g(Mc.R.cnew())), Mc.M.c(255)), Mc.M.g(Mc.R.t1()), sa,
                  U32.and(Hp.Fd(0n, m0, nd), 255), 0,
                  cp.eval_op(Wa.Wasm.Op.and{}, Mc.M.f(0n, Mc.M.g(Mc.R.cnew())), Mc.M.c(255), sa, Hp.Fd(0n, m0, nd), 255,
                    Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(0n, Mc.M.g(Mc.R.cnew())), sa), Some{Hp.Fd(0n, Lg.St.cells(sa), nd)}, Some{Hp.Fd(0n, m0, nd)},
                      cp.eval_field(0n, Mc.M.g(Mc.R.cnew()), sa, nd, hca, hia), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Fd(0n, Lg.St.cells(sa), nd), Hp.Fd(0n, m0, nd), ef0a)), {==}), ht1a),
                cp.eval_op(Wa.Wasm.Op.shl{}, Mc.M.g(Mc.R.cm()), Mc.M.c(13), sa, Hp.V.fv.kids(m0, nd), 13, hcma, {==})),
              Equal.trans(Maybe<&2, U32>, Some{U32.or(U32.or(U32.and(Hp.Fd(0n, m0, nd), 255), 0), U32.shln(Hp.V.fv.kids(m0, nd), 13n))},
                Some{U32.or(U32.or(U32.or(Hp.Tg(m0, nd), U32.shln(Hp.Qn(m0, nd), 6n)), 0), U32.shln(Hp.V.fv.kids(m0, nd), 13n))}, Some{cp.fin_hdr(m0, nd)},
                Equal.cong(U32, Maybe<&2, U32>, z => Some{U32.or(U32.or(z, 0), U32.shln(Hp.V.fv.kids(m0, nd), 13n))},
                  U32.and(Hp.Fd(0n, m0, nd), 255), U32.or(Hp.Tg(m0, nd), U32.shln(Hp.Qn(m0, nd), 6n)), cp.u32_and_255_parts(Hp.Fd(0n, m0, nd))),
                Equal.cong(U32, Maybe<&2, U32>, z => Some{Mc.Img.header(Hp.Tg(m0, nd), Hp.Qn(m0, nd), z, Hp.V.fv.kids(m0, nd))}, 0, cp.fin_data(m0, nd), e_dat0)))
            cp.tot_when_f(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.cnew())), Mc.M.c(Mc.T.tup())),
              Mc.M.set(Mc.R.t1(), Mc.M.data.of(Mc.M.f(2n, Mc.M.g(Mc.R.cnew())), Mc.M.f(3n, Mc.M.g(Mc.R.cnew())), Mc.M.q(Mc.M.g(Mc.R.cnew())))),
              sa, bud,
              s => Lg.Tot(Mc.M.do([Mc.M.st(0n, Mc.M.g(Mc.R.cnew()), Mc.M.or(Mc.M.or(Mc.M.and(Mc.M.f(0n, Mc.M.g(Mc.R.cnew())), Mc.M.c(255)), Mc.M.g(Mc.R.t1())), Mc.M.shl(Mc.M.g(Mc.R.cm()), Mc.M.c(13))))]), s, bud, st2 => cp.finish_post(st0, nd, st2), Lg.No), Lg.No, 0, et0, {==},
              Lg.tot.seq(Mc.M.st(0n, Mc.M.g(Mc.R.cnew()), Mc.M.or(Mc.M.or(Mc.M.and(Mc.M.f(0n, Mc.M.g(Mc.R.cnew())), Mc.M.c(255)), Mc.M.g(Mc.R.t1())), Mc.M.shl(Mc.M.g(Mc.R.cm()), Mc.M.c(13)))),
                Cr.Cir.Stmt.nop{}, sa, bud, st2 => cp.finish_post(st0, nd, st2), Lg.No,
                cp.tot_store(0n, Mc.M.g(Mc.R.cnew()), Mc.M.or(Mc.M.or(Mc.M.and(Mc.M.f(0n, Mc.M.g(Mc.R.cnew())), Mc.M.c(255)), Mc.M.g(Mc.R.t1())), Mc.M.shl(Mc.M.g(Mc.R.cm()), Mc.M.c(13))), sa, bud,
                  s => Lg.Tot(Cr.Cir.Stmt.nop{}, s, bud, st2 => cp.finish_post(st0, nd, st2), Lg.No), Lg.No, nd, cp.fin_hdr(m0, nd), hca, e_hdr, hia,
                  cp.tot_nop(Lg.St.store(sa, 0n, nd, cp.fin_hdr(m0, nd)), bud, st2 => cp.finish_post(st0, nd, st2), Lg.No,
                    (rsa, (Equal.trans(Cr.Cir.State, Lg.St.store(sa, 0n, nd, cp.fin_hdr(m0, nd)),
                      Lg.St.store(cp.with_regs(st1, rsa), 0n, nd, cp.fin_hdr(m0, nd)),
                      Lg.St.store(cp.with_regs(Lg.St.store(st0, 1n, nd, 1), rsa), 0n, nd, cp.fin_hdr(m0, nd)),
                      Equal.cong(Cr.Cir.State, Cr.Cir.State, z => Lg.St.store(z, 0n, nd, cp.fin_hdr(m0, nd)), sa, cp.with_regs(st1, rsa), ewa),
                      Equal.cong(Cr.Cir.State, Cr.Cir.State, z => Lg.St.store(cp.with_regs(z, rsa), 0n, nd, cp.fin_hdr(m0, nd)), st1, Lg.St.store(st0, 1n, nd, 1), es1)), hka)))))))))))

def cp.fv_part_chain(+x: Hp.Cx, +st1: Cr.Cir.State, +st: Cr.Cir.State, +rs: List<&2, U32>, +nd: U32,
  +k: Nat, +bit: U32, +shift: U32, +cm: U32, +bud: Nat, +rest: Cr.Cir.Stmt, -Q: Cr.Cir.State -> Type,
  +ew: {st == cp.with_regs(st1, rs) : Cr.Cir.State},
  +hk_r: {Lg.Regs.kept(Lg.St.regs(st1), rs, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n) == True{} : Bool},
  +hfx1: {Hp.Fix(x, st1) == True{} : Bool},
  +hc1: {Lg.Reg(st1, Mc.R.cnew()) == Some{nd} : Maybe<&2, U32>},
  +hcm: {Lg.Reg(st, Mc.R.cm()) == Some{cm} : Maybe<&2, U32>},
  +hcm_le: {U32.is_le(cm, 524287) == True{} : Bool},
  +hi1: {Lg.St.is_cell(st1, nd) == True{} : Bool},
  +htg1: {U32.is_lt(Hp.Tg(Lg.St.cells(st1), nd), 19) == True{} : Bool},
  +hk1: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(Lg.St.cells(st1), nd)), bit)) || Lg.St.is_cell(st1, Hp.Fd(k, Lg.St.cells(st1), nd)) == True{} : Bool},
  +eb1: {U32.and(U32.shrn(Hp.Fd(3n, Lg.St.cells(st1), U32.add(Mc.I.table(), Hp.Tg(Lg.St.cells(st1), nd))), U32.to_nat(U32.and(shift, 31))), 3) ==
         U32.from_nat(Hs.Tbl.bind(Hp.Tg(Lg.St.cells(st1), nd), k)) : U32},
  cont: @+st2: Cr.Cir.State -> @+rs2: List<&2, U32> ->
    @+ew2: {st2 == cp.with_regs(st1, rs2) : Cr.Cir.State} ->
    @+hk2: {Lg.Regs.kept(Lg.St.regs(st1), rs2, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n) == True{} : Bool} ->
    @+hcm2: {Lg.Reg(st2, Mc.R.cm()) == Some{U32.max(cm, Hp.V.fv.kid(Lg.St.cells(st1), nd, k, bit))} : Maybe<&2, U32>} ->
    Lg.Tot(rest, st2, bud, Q, Lg.No)) ->
  Lg.Tot(Cr.Cir.Stmt.seq{Mc.M.fv.part(Mc.R.cnew(), k, bit, shift), rest}, st, bud, Q, Lg.No):
  +m1 = Lg.St.cells(st1)
  +ec = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st), Lg.St.cells(cp.with_regs(st1, rs)), m1,
    Equal.cong(Cr.Cir.State, Cr.Cir.Cells, z => Lg.St.cells(z), st, cp.with_regs(st1, rs), ew), cp.with_regs_cells(st1, rs))
  +hfx = {(%Equal.sym(Cr.Cir.State, st, cp.with_regs(st1, rs), ew) : {Hp.Fix(x, _) == True{} : Bool}; cp.with_regs_fix(x, st1, rs, hfx1, hk_r)) : {Hp.Fix(x, st) == True{} : Bool}}
  +hc = Equal.trans(Maybe<&2, U32>, Lg.Reg(st, Mc.R.cnew()), Lg.Reg(st1, Mc.R.cnew()), Some{nd},
    Equal.trans(Maybe<&2, U32>, Lg.Reg(st, Mc.R.cnew()), Lg.Reg(cp.with_regs(st1, rs), Mc.R.cnew()), Lg.Reg(st1, Mc.R.cnew()),
      Equal.cong(Cr.Cir.State, Maybe<&2, U32>, z => Lg.Reg(z, Mc.R.cnew()), st, cp.with_regs(st1, rs), ew),
      cp.with_regs_reg(st1, rs, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], Mc.R.cnew(), hk_r, {==})), hc1)
  +hi = Equal.trans(Bool, Lg.St.is_cell(st, nd), Lg.St.is_cell(st1, nd), True{},
    Equal.trans(Bool, Lg.St.is_cell(st, nd), Lg.St.is_cell(cp.with_regs(st1, rs), nd), Lg.St.is_cell(st1, nd),
      Equal.cong(Cr.Cir.State, Bool, z => Lg.St.is_cell(z, nd), st, cp.with_regs(st1, rs), ew), cp.with_regs_is_cell(st1, rs, nd)), hi1)
  +htg = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(st), m1, ec) : {U32.is_lt(Hp.Tg(_, nd), 19) == True{} : Bool}; htg1) :
    {U32.is_lt(Hp.Tg(Lg.St.cells(st), nd), 19) == True{} : Bool}}
  +hk = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(st), m1, ec) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(_, nd)), bit)) || Lg.St.is_cell(st, Hp.Fd(k, _, nd)) == True{} : Bool};
    %Equal.sym(Bool, Lg.St.is_cell(st, Hp.Fd(k, m1, nd)), Lg.St.is_cell(st1, Hp.Fd(k, m1, nd)),
      Equal.trans(Bool, Lg.St.is_cell(st, Hp.Fd(k, m1, nd)), Lg.St.is_cell(cp.with_regs(st1, rs), Hp.Fd(k, m1, nd)), Lg.St.is_cell(st1, Hp.Fd(k, m1, nd)),
        Equal.cong(Cr.Cir.State, Bool, z => Lg.St.is_cell(z, Hp.Fd(k, m1, nd)), st, cp.with_regs(st1, rs), ew), cp.with_regs_is_cell(st1, rs, Hp.Fd(k, m1, nd)))) :
      {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m1, nd)), bit)) || _ == True{} : Bool}; hk1) :
    {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(Lg.St.cells(st), nd)), bit)) || Lg.St.is_cell(st, Hp.Fd(k, Lg.St.cells(st), nd)) == True{} : Bool}}
  +eb = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(st), m1, ec) :
    {U32.and(U32.shrn(Hp.Fd(3n, _, U32.add(Mc.I.table(), Hp.Tg(_, nd))), U32.to_nat(U32.and(shift, 31))), 3) == U32.from_nat(Hs.Tbl.bind(Hp.Tg(_, nd), k)) : U32}; eb1) :
    {U32.and(U32.shrn(Hp.Fd(3n, Lg.St.cells(st), U32.add(Mc.I.table(), Hp.Tg(Lg.St.cells(st), nd))), U32.to_nat(U32.and(shift, 31))), 3) == U32.from_nat(Hs.Tbl.bind(Hp.Tg(Lg.St.cells(st), nd), k)) : U32}}
  +hp = cp.tot_fv_part(x, st, nd, k, bit, shift, cm, bud, hfx, hc, hcm, hcm_le, hi, htg, hk, eb)
  Lg.tot.seq(Mc.M.fv.part(Mc.R.cnew(), k, bit, shift), rest, st, bud, Q, Lg.No,
    Lg.tot.wk(Mc.M.fv.part(Mc.R.cnew(), k, bit, shift), st, bud, bud,
      st2 => cp.fv_part_post(st, nd, k, bit, cm, st2),
      st2 => Lg.Tot(rest, st2, bud, Q, Lg.No),
      Lg.No, Lg.No, cp.nat_is_le_refl(bud),
      st2 => p => cp.sig_case(List<&2, U32>,
        rs2 => {st2 == cp.with_regs(st, rs2) : Cr.Cir.State} &
          ({Lg.Regs.kept(Lg.St.regs(st), rs2, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n) == True{} : Bool} &
           {Lg.Reg(st2, Mc.R.cm()) == Some{U32.max(cm, Hp.V.fv.kid(Lg.St.cells(st), nd, k, bit))} : Maybe<&2, U32>}),
        Lg.Tot(rest, st2, bud, Q, Lg.No), p,
        rs2 => q => cp.pair_t({st2 == cp.with_regs(st, rs2) : Cr.Cir.State},
          {Lg.Regs.kept(Lg.St.regs(st), rs2, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n) == True{} : Bool} &
          {Lg.Reg(st2, Mc.R.cm()) == Some{U32.max(cm, Hp.V.fv.kid(Lg.St.cells(st), nd, k, bit))} : Maybe<&2, U32>},
          Lg.Tot(rest, st2, bud, Q, Lg.No), q,
          ew2_s => qb => cp.pair_case({Lg.Regs.kept(Lg.St.regs(st), rs2, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n) == True{} : Bool},
            {Lg.Reg(st2, Mc.R.cm()) == Some{U32.max(cm, Hp.V.fv.kid(Lg.St.cells(st), nd, k, bit))} : Maybe<&2, U32>},
            Lg.Tot(rest, st2, bud, Q, Lg.No), qb,
            hk2_s => hcm2_raw => (
              +ew2 = Equal.trans(Cr.Cir.State, st2, cp.with_regs(st, rs2), cp.with_regs(st1, rs2), ew2_s,
                Equal.trans(Cr.Cir.State, cp.with_regs(st, rs2), cp.with_regs(cp.with_regs(st1, rs), rs2), cp.with_regs(st1, rs2),
                  Equal.cong(Cr.Cir.State, Cr.Cir.State, z => cp.with_regs(z, rs2), st, cp.with_regs(st1, rs), ew),
                  cp.with_regs_comp(st1, rs, rs2)))
              +ers_st = Equal.trans(List<&2, U32>, Lg.St.regs(st), Lg.St.regs(cp.with_regs(st1, rs)), rs,
                Equal.cong(Cr.Cir.State, List<&2, U32>, z => Lg.St.regs(z), st, cp.with_regs(st1, rs), ew),
                cp.with_regs_regs(st1, rs))
              +hk2 = cp.regs_kept_trans(Lg.St.regs(st1), rs, rs2, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n, hk_r,
                (%ers_st : {Lg.Regs.kept(_, rs2, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n) == True{} : Bool}; hk2_s))
              +hcm2 = {(%ec : {Lg.Reg(st2, Mc.R.cm()) == Some{U32.max(cm, Hp.V.fv.kid(_, nd, k, bit))} : Maybe<&2, U32>}; hcm2_raw) :
                {Lg.Reg(st2, Mc.R.cm()) == Some{U32.max(cm, Hp.V.fv.kid(m1, nd, k, bit))} : Maybe<&2, U32>}}
              cont(st2, rs2, ew2, hk2, hcm2))))),
      k2 => s => e => e, hp))

def cp.tot_finish(+x: Hp.Cx, +st0: Cr.Cir.State, +nd: U32, +bud: Nat,
  +hfx0: {Hp.Fix(x, st0) == True{} : Bool},
  +hc0: {Lg.Reg(st0, Mc.R.cnew()) == Some{nd} : Maybe<&2, U32>},
  +hi0: {Lg.St.is_cell(st0, nd) == True{} : Bool},
  +htg0: {U32.is_lt(Hp.Tg(Lg.St.cells(st0), nd), 19) == True{} : Bool},
  +hk2: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(Lg.St.cells(st0), nd)), 1)) || Lg.St.is_cell(st0, Hp.Fd(2n, Lg.St.cells(st0), nd)) == True{} : Bool},
  +hk3: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(Lg.St.cells(st0), nd)), 2)) || Lg.St.is_cell(st0, Hp.Fd(3n, Lg.St.cells(st0), nd)) == True{} : Bool},
  +hk4: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(Lg.St.cells(st0), nd)), 4)) || Lg.St.is_cell(st0, Hp.Fd(4n, Lg.St.cells(st0), nd)) == True{} : Bool}) ->
  Lg.Tot(Mc.M.finish(Mc.R.cnew()), st0, bud, st2 => cp.finish_post(st0, nd, st2), Lg.No):
  +m0 = Lg.St.cells(st0)
  +st1 = Lg.St.store(st0, 1n, nd, 1)
  +m1 = Lg.St.cells(st1)
  +em1 = Lg.cells.store(st0, 1n, nd, 1)
  +himg0 = cp.fix_elim(x, st0, {Hp.ImgOK(x, m0) == True{} : Bool}, hfx0, h => _ => _ => _ => _ => _ => _ => _ => _ => _ => h)
  +himg1 = I.img.frame(x, m0, m1, himg0,
    (%Equal.sym(Cr.Cir.Cells, m1, Cr.Cir.Cells.set(m0, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m0, nd), 1)), em1) : {I.ImgOK.agree(x, m0, _) == True{} : Bool};
     I.img.store(x, m0, nd, 1n, 1, {==})))
  +hfx1 = cp.st_store_fix(x, st0, 1n, nd, 1, hfx0, himg1)
  +hnr1 = cp.fix_elim(x, st1, {Nat.is_eq(Lg.St.nregs(st1), Mc.Mach.regs()) == True{} : Bool}, hfx1, _ => _ => _ => _ => _ => _ => h => _ => _ => _ => h)
  +hcm_lt1 = {(%Equal.sym(Nat, Lg.St.nregs(st1), Mc.Mach.regs(), K.nat.is_eq_ok(Lg.St.nregs(st1), Mc.Mach.regs(), hnr1)) : {Nat.is_lt(Mc.R.cm(), _) == True{} : Bool}; {==}) :
    {Nat.is_lt(Mc.R.cm(), Lg.St.nregs(st1)) == True{} : Bool}}
  +st2 = Lg.St.set(st1, Mc.R.cm(), 0)
  +rs2 = List.set(&2, U32, Lg.St.regs(st1), Mc.R.cm(), 0)
  +ew2 = Equal.trans(Cr.Cir.State, st2, Lg.St.set(cp.with_regs(st1, Lg.St.regs(st1)), Mc.R.cm(), 0), cp.with_regs(st1, rs2),
    Equal.cong(Cr.Cir.State, Cr.Cir.State, z => Lg.St.set(z, Mc.R.cm(), 0), st1, cp.with_regs(st1, Lg.St.regs(st1)), Equal.sym(Cr.Cir.State, cp.with_regs(st1, Lg.St.regs(st1)), st1, cp.with_regs_self(st1))),
    cp.with_regs_set(st1, Lg.St.regs(st1), Mc.R.cm(), 0))
  +er_s1 = cp.st_store_regs(st0, 1n, nd, 1)
  +hk2_r = cp.regs_kept_set(Lg.St.regs(st1), Mc.R.cm(), 0, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n, {==})
  +hc1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st1, Mc.R.cnew()), Lg.Reg(st0, Mc.R.cnew()), Some{nd}, Lg.reg.store(st0, 1n, nd, 1, Mc.R.cnew()), hc0)
  +hcm2 = Lg.reg.set(st1, Mc.R.cm(), 0, Mc.R.cm(), hcm_lt1)
  +hi1 = Equal.trans(Bool, Lg.St.is_cell(st1, nd), Lg.St.is_cell(st0, nd), True{}, cp.st_store_is_cell(st0, 1n, nd, 1, nd), hi0)
  +ef0_1 = cp.same_fds(m0, m1, nd, {Hp.Fd(0n, m1, nd) == Hp.Fd(0n, m0, nd) : U32},
    (%Equal.sym(Cr.Cir.Cells, m1, Cr.Cir.Cells.set(m0, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m0, nd), 1)), em1) : {Hp.V.same(m0, _, nd) == True{} : Bool};
     cp.vsame_store1(m0, nd, 1, nd)), a => _ => _ => _ => a)
  +ef2_1 = cp.same_fds(m0, m1, nd, {Hp.Fd(2n, m1, nd) == Hp.Fd(2n, m0, nd) : U32},
    (%Equal.sym(Cr.Cir.Cells, m1, Cr.Cir.Cells.set(m0, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m0, nd), 1)), em1) : {Hp.V.same(m0, _, nd) == True{} : Bool};
     cp.vsame_store1(m0, nd, 1, nd)), _ => b => _ => _ => b)
  +ef3_1 = cp.same_fds(m0, m1, nd, {Hp.Fd(3n, m1, nd) == Hp.Fd(3n, m0, nd) : U32},
    (%Equal.sym(Cr.Cir.Cells, m1, Cr.Cir.Cells.set(m0, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m0, nd), 1)), em1) : {Hp.V.same(m0, _, nd) == True{} : Bool};
     cp.vsame_store1(m0, nd, 1, nd)), _ => _ => c => _ => c)
  +ef4_1 = cp.same_fds(m0, m1, nd, {Hp.Fd(4n, m1, nd) == Hp.Fd(4n, m0, nd) : U32},
    (%Equal.sym(Cr.Cir.Cells, m1, Cr.Cir.Cells.set(m0, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m0, nd), 1)), em1) : {Hp.V.same(m0, _, nd) == True{} : Bool};
     cp.vsame_store1(m0, nd, 1, nd)), _ => _ => _ => d => d)
  +etg1 = Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m1, nd), Hp.Fd(0n, m0, nd), ef0_1)
  +htg1 = {(%Equal.sym(U32, Hp.Tg(m1, nd), Hp.Tg(m0, nd), etg1) : {U32.is_lt(_, 19) == True{} : Bool}; htg0) : {U32.is_lt(Hp.Tg(m1, nd), 19) == True{} : Bool}}
  +ek2_1 = Equal.trans(U32, Hp.V.fv.kid(m1, nd, 2n, 1), Hp.V.fv.kid(Cr.Cir.Cells.set(m0, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m0, nd), 1)), nd, 2n, 1), Hp.V.fv.kid(m0, nd, 2n, 1),
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.V.fv.kid(z, nd, 2n, 1), m1, Cr.Cir.Cells.set(m0, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m0, nd), 1)), em1), cp.fv_kid_store1(m0, nd, 2n, 1, {==}))
  +ek3_1 = Equal.trans(U32, Hp.V.fv.kid(m1, nd, 3n, 2), Hp.V.fv.kid(Cr.Cir.Cells.set(m0, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m0, nd), 1)), nd, 3n, 2), Hp.V.fv.kid(m0, nd, 3n, 2),
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.V.fv.kid(z, nd, 3n, 2), m1, Cr.Cir.Cells.set(m0, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m0, nd), 1)), em1), cp.fv_kid_store1(m0, nd, 3n, 2, {==}))
  +ek4_1 = Equal.trans(U32, Hp.V.fv.kid(m1, nd, 4n, 4), Hp.V.fv.kid(Cr.Cir.Cells.set(m0, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m0, nd), 1)), nd, 4n, 4), Hp.V.fv.kid(m0, nd, 4n, 4),
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.V.fv.kid(z, nd, 4n, 4), m1, Cr.Cir.Cells.set(m0, nd, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m0, nd), 1)), em1), cp.fv_kid_store1(m0, nd, 4n, 4, {==}))
  +hk2_1 = {(%Equal.sym(U32, Hp.Tg(m1, nd), Hp.Tg(m0, nd), etg1) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) || Lg.St.is_cell(st1, Hp.Fd(2n, m1, nd)) == True{} : Bool};
    %Equal.sym(U32, Hp.Fd(2n, m1, nd), Hp.Fd(2n, m0, nd), ef2_1) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m0, nd)), 1)) || Lg.St.is_cell(st1, _) == True{} : Bool};
    %Equal.sym(Bool, Lg.St.is_cell(st1, Hp.Fd(2n, m0, nd)), Lg.St.is_cell(st0, Hp.Fd(2n, m0, nd)), cp.st_store_is_cell(st0, 1n, nd, 1, Hp.Fd(2n, m0, nd))) :
      {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m0, nd)), 1)) || _ == True{} : Bool}; hk2) :
    {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m1, nd)), 1)) || Lg.St.is_cell(st1, Hp.Fd(2n, m1, nd)) == True{} : Bool}}
  +hk3_1 = {(%Equal.sym(U32, Hp.Tg(m1, nd), Hp.Tg(m0, nd), etg1) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) || Lg.St.is_cell(st1, Hp.Fd(3n, m1, nd)) == True{} : Bool};
    %Equal.sym(U32, Hp.Fd(3n, m1, nd), Hp.Fd(3n, m0, nd), ef3_1) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m0, nd)), 2)) || Lg.St.is_cell(st1, _) == True{} : Bool};
    %Equal.sym(Bool, Lg.St.is_cell(st1, Hp.Fd(3n, m0, nd)), Lg.St.is_cell(st0, Hp.Fd(3n, m0, nd)), cp.st_store_is_cell(st0, 1n, nd, 1, Hp.Fd(3n, m0, nd))) :
      {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m0, nd)), 2)) || _ == True{} : Bool}; hk3) :
    {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m1, nd)), 2)) || Lg.St.is_cell(st1, Hp.Fd(3n, m1, nd)) == True{} : Bool}}
  +hk4_1 = {(%Equal.sym(U32, Hp.Tg(m1, nd), Hp.Tg(m0, nd), etg1) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)) || Lg.St.is_cell(st1, Hp.Fd(4n, m1, nd)) == True{} : Bool};
    %Equal.sym(U32, Hp.Fd(4n, m1, nd), Hp.Fd(4n, m0, nd), ef4_1) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m0, nd)), 4)) || Lg.St.is_cell(st1, _) == True{} : Bool};
    %Equal.sym(Bool, Lg.St.is_cell(st1, Hp.Fd(4n, m0, nd)), Lg.St.is_cell(st0, Hp.Fd(4n, m0, nd)), cp.st_store_is_cell(st0, 1n, nd, 1, Hp.Fd(4n, m0, nd))) :
      {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m0, nd)), 4)) || _ == True{} : Bool}; hk4) :
    {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m1, nd)), 4)) || Lg.St.is_cell(st1, Hp.Fd(4n, m1, nd)) == True{} : Bool}}
  +tail = Mc.M.do([
    Mc.M.set(Mc.R.t1(), Mc.M.c(0)),
    Mc.M.when(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.cnew())), Mc.M.c(Mc.T.tup())),
      Mc.M.set(Mc.R.t1(), Mc.M.data.of(Mc.M.f(2n, Mc.M.g(Mc.R.cnew())), Mc.M.f(3n, Mc.M.g(Mc.R.cnew())), Mc.M.q(Mc.M.g(Mc.R.cnew()))))),
    Mc.M.st(0n, Mc.M.g(Mc.R.cnew()), Mc.M.or(Mc.M.or(Mc.M.and(Mc.M.f(0n, Mc.M.g(Mc.R.cnew())), Mc.M.c(255)), Mc.M.g(Mc.R.t1())), Mc.M.shl(Mc.M.g(Mc.R.cm()), Mc.M.c(13))))])
  +rest4 = {Cr.Cir.Stmt.seq{Mc.M.fv.part(Mc.R.cnew(), 4n, 4, 4), tail} : Cr.Cir.Stmt}
  +rest3 = {Cr.Cir.Stmt.seq{Mc.M.fv.part(Mc.R.cnew(), 3n, 2, 2), rest4} : Cr.Cir.Stmt}
  +rest2 = {Cr.Cir.Stmt.seq{Mc.M.fv.part(Mc.R.cnew(), 2n, 1, 0), rest3} : Cr.Cir.Stmt}
  +rest1 = {Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cm(), Mc.M.c(0)), rest2} : Cr.Cir.Stmt}
  cp.tbl_elim(x, m1, Hp.Tg(m1, nd), Lg.Tot(Mc.M.finish(Mc.R.cnew()), st0, bud, s => cp.finish_post(st0, nd, s), Lg.No), himg1, htg1,
    _ => eb2 => eb3 => eb4 =>
      Lg.tot.seq(Mc.M.st(1n, Mc.M.g(Mc.R.cnew()), Mc.M.c(1)), rest1, st0, bud, s => cp.finish_post(st0, nd, s), Lg.No,
        cp.tot_store(1n, Mc.M.g(Mc.R.cnew()), Mc.M.c(1), st0, bud, s => Lg.Tot(rest1, s, bud, s2 => cp.finish_post(st0, nd, s2), Lg.No), Lg.No, nd, 1, hc0, {==}, hi0,
          Lg.tot.seq(Mc.M.set(Mc.R.cm(), Mc.M.c(0)), rest2, st1, bud, s => cp.finish_post(st0, nd, s), Lg.No,
            cp.tot_set(Mc.R.cm(), Mc.M.c(0), st1, bud, s => Lg.Tot(rest2, s, bud, s2 => cp.finish_post(st0, nd, s2), Lg.No), Lg.No, 0, {==}, hcm_lt1,
              cp.fv_part_chain(x, st1, st2, rs2, nd, 2n, 1, 0, 0, bud, rest3, s => cp.finish_post(st0, nd, s),
                ew2, hk2_r, hfx1, hc1, hcm2, {==}, hi1, htg1, hk2_1, eb2,
                st3 => rs3 => ew3 => hk3_r => hcm3_raw => (
                  +cm3 = Hp.V.fv.kid(m0, nd, 2n, 1)
                  +hcm3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st3, Mc.R.cm()), Some{U32.max(0, Hp.V.fv.kid(m1, nd, 2n, 1))}, Some{cm3},
                    hcm3_raw, Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.max(0, Hp.V.fv.kid(m1, nd, 2n, 1)), cm3,
                      Equal.trans(U32, U32.max(0, Hp.V.fv.kid(m1, nd, 2n, 1)), Hp.V.fv.kid(m1, nd, 2n, 1), cm3, cp.u32_max_zero_l(Hp.V.fv.kid(m1, nd, 2n, 1)), ek2_1)))
                  cp.fv_part_chain(x, st1, st3, rs3, nd, 3n, 2, 2, cm3, bud, rest4, s => cp.finish_post(st0, nd, s),
                    ew3, hk3_r, hfx1, hc1, hcm3, cp.fv_kid_le(m0, nd, 2n, 1), hi1, htg1, hk3_1, eb3,
                    st4 => rs4 => ew4 => hk4_r => hcm4_raw => (
                      +cm4 = U32.max(cm3, Hp.V.fv.kid(m0, nd, 3n, 2))
                      +hcm4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st4, Mc.R.cm()), Some{U32.max(cm3, Hp.V.fv.kid(m1, nd, 3n, 2))}, Some{cm4},
                        hcm4_raw, Equal.cong(U32, Maybe<&2, U32>, z => Some{U32.max(cm3, z)}, Hp.V.fv.kid(m1, nd, 3n, 2), Hp.V.fv.kid(m0, nd, 3n, 2), ek3_1))
                      cp.fv_part_chain(x, st1, st4, rs4, nd, 4n, 4, 4, cm4, bud, tail, s => cp.finish_post(st0, nd, s),
                        ew4, hk4_r, hfx1, hc1, hcm4, cp.u32_max_le_bound(cm3, Hp.V.fv.kid(m0, nd, 3n, 2), 524287, cp.fv_kid_le(m0, nd, 2n, 1), cp.fv_kid_le(m0, nd, 3n, 2)),
                        hi1, htg1, hk4_1, eb4,
                        st5 => rs5 => ew5 => hk5_r => hcm5_raw => (
                          +hk5_0 = {(%er_s1 : {Lg.Regs.kept(_, rs5, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n) == True{} : Bool}; hk5_r) :
                            {Lg.Regs.kept(Lg.St.regs(st0), rs5, [Mc.R.cm(), Mc.R.t1(), Mc.R.t2()], 0n) == True{} : Bool}}
                          +hcm5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st5, Mc.R.cm()), Some{U32.max(cm4, Hp.V.fv.kid(m1, nd, 4n, 4))}, Some{Hp.V.fv.kids(m0, nd)},
                            hcm5_raw, Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.max(cm4, Hp.V.fv.kid(m1, nd, 4n, 4)), Hp.V.fv.kids(m0, nd),
                              Equal.trans(U32, U32.max(cm4, Hp.V.fv.kid(m1, nd, 4n, 4)), U32.max(cm4, Hp.V.fv.kid(m0, nd, 4n, 4)), Hp.V.fv.kids(m0, nd),
                                Equal.cong(U32, U32, z => U32.max(cm4, z), Hp.V.fv.kid(m1, nd, 4n, 4), Hp.V.fv.kid(m0, nd, 4n, 4), ek4_1),
                                cp.u32_max_assoc(Hp.V.fv.kid(m0, nd, 2n, 1), Hp.V.fv.kid(m0, nd, 3n, 2), Hp.V.fv.kid(m0, nd, 4n, 4)))))
                          cp.finish_tail(x, st0, st1, st5, rs5, nd, bud, {==}, ew5, hk5_0, hfx0, hc0, hcm5, hi0, hk2, hk3))))))))))))

def R.copy.spec(x, st, L, rs, fs, chs, wt, c, t, ce, es, hs, hc, he, hb):
  ?TODO

