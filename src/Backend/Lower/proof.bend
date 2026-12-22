import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../../Eval/impl.bend as El
import ../Value/impl.bend as Vl
import ../Value/proof.bend as Vp
import ../Ir/impl.bend as Ir
import ../Ir/sem.bend as Sm
import ../Ir/proof.bend as Bp
import ../WasmEmit/impl.bend as Em
import ./impl.bend as Lo

# Backend.Lower.Proof
# ===================
#
# Layer B soundness proofs connecting target-independent native lowering
# (src/Backend/Lower/impl.bend) to Bir operational semantics
# (src/Backend/Ir/sem.bend) and Bend2 Eval (src/Eval/impl.bend):
#
#   1. Value representation relation `LP.ValRel(labs, mem, v64, term)` relating
#      64-bit tagged words + linear memory to Bend2 `Lab`, `Rfl`, and `Tup`
#      values, with tag-disjointness and `Eval.vals` / `Term.is_data` lemmas.
#   2. Label table soundness: `Lower.seed_labs()` maps all 12 built-in names to
#      their exact reserved IDs (0..11), and `Lower.build_labs(ds)` preserves
#      every reserved ID for every book `ds`.
#   3. Quantity & meet soundness: `Lower.is_live == El.Quan.live`,
#      `Lower.lives_as == El.Quan.lives_as`, and `LP.min_sound` proving
#      `Lower.emit_min` computes exact `El.Eval.meet` for all 9 quantity pairs
#      and halts with status 2 on every non-quantity value.
#   4. Pure expression & statement lowering simulation against `Sem.exec` and
#      `Eval.steps`: `Var`, `Lab`, `Rfl`, `Ann`, `Let` (Q0/Q1/Q2), `Min`,
#      `Rwt`, `Mat` (matching, non-matching, `Efq`, dead Q0), `Tup` (fresh
#      alloc, OOM, and RC-with-in-place-reuse), and `Prj`.
#   5. Host byte-list codec invariants: `Lower.tup_q1_lo()`, `Lower.tup_header`,
#      `Lower.emit_check_tup`, `Lower.emit_expect_eq`, and `Lower.emit_alloc_tup`
#      constructing `Program.bit`, `Program.word(0n, WNil{})`, and
#      `Program.bytes([])` values under `LP.ValRel`.

# ==============================================================================
# 1. Logic, Arithmetic, Word, Name, Memory & Semantics Utilities
# ==============================================================================

def LP.T(b: Bool) -> Data:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def LP.ft_empty(h: {False{} == True{} : Bool}) -> Empty:
  %Equal.sym(Bool, False{}, True{}, h) : LP.T(_)
  Unit{}

def LP.ft(-G: Type, h: {False{} == True{} : Bool}) -> G:
  Empty.absurd(G, LP.ft_empty(h))

def LP.tf(-G: Type, h: {True{} == False{} : Bool}) -> G:
  LP.ft(G, Equal.sym(Bool, True{}, False{}, h))

def LP.dup_eq(-A: Type, -a: A, -b: A, h: {a == b : A}, -R: Type) ->
  ({a == b : A} -> {a == b : A} -> R) -> R:
  %h : ({a == _ : A} -> {a == _ : A} -> R) -> R
  k => k({==}, {==})

def LP.dup_eq3(-A: Type, -a: A, -b: A, h: {a == b : A}, -R: Type) ->
  ({a == b : A} -> {a == b : A} -> {a == b : A} -> R) -> R:
  %h : ({a == _ : A} -> {a == _ : A} -> {a == _ : A} -> R) -> R
  k => k({==}, {==}, {==})

def LP.maybe_or(-A: Data, d: A, m: Maybe<&2, A>) -> A:
  match m:
    case None{}:
      d
    case Some{v}:
      v

def LP.maybe_is_some(-A: Data, m: Maybe<&2, A>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_}:
      True{}

def LP.maybe1_or(-A: Data, d: A, m: Maybe<A>) -> A:
  match m:
    case None{}:
      d
    case Some{v}:
      v

def LP.maybe1_is_some(-A: Data, m: Maybe<A>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_}:
      True{}

def LP.some_inj(-A: Data, +x: A, -y: A, h: {Some{x} == Some{y} : Maybe<&2, A>}) -> {x == y : A}:
  Equal.cong(Maybe<&2, A>, A, m => LP.maybe_or(A, x, m), Some{x}, Some{y}, h)

def LP.none_ne_some(-A: Data, -G: Type, -x: A, h: {None{} == Some{x} : Maybe<&2, A>}) -> G:
  LP.ft(G, Equal.cong(Maybe<&2, A>, Bool, m => LP.maybe_is_some(A, m), None{}, Some{x}, h))

def LP.some1_inj(-A: Data, +x: A, -y: A, h: {Some{x} == Some{y} : Maybe<A>}) -> {x == y : A}:
  Equal.cong(Maybe<A>, A, m => LP.maybe1_or(A, x, m), Some{x}, Some{y}, h)

def LP.none1_ne_some(-A: Data, -G: Type, -x: A, h: {None{} == Some{x} : Maybe<A>}) -> G:
  LP.ft(G, Equal.cong(Maybe<A>, Bool, m => LP.maybe1_is_some(A, m), None{}, Some{x}, h))

def LP.bool_or_t(b: Bool) -> {Bool.or(b, True{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def LP.w64_b0(w: Word(64n)) -> Bool:
  match w:
    case WCon{x, _}:
      x

def LP.w64_b1(w: Word(64n)) -> Bool:
  match w:
    case WCon{_, WCon{x, _}}:
      x

def LP.w64_b2(w: Word(64n)) -> Bool:
  match w:
    case WCon{_, WCon{_, WCon{x, _}}}:
      x

def LP.bit_lab(b: Bool) -> U32:
  match b:
    case True{}:
      Lo.Lower.lab.true()
    case False{}:
      Lo.Lower.lab.false()

def LP.bool_or_f(b: Bool) -> {Bool.or(b, False{}) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def LP.bool_and_eq_true_l(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      LP.ft({False{} == True{} : Bool}, h)

def LP.bool_and_eq_true_r(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      LP.ft({b == True{} : Bool}, h)

def LP.u32_word(u: U32) -> Word(32n):
  match u:
    case U32{w}:
      w

def LP.cmp_fin_refl(b: Bool) -> {Word.cmp.fin(b, b, EQ{}) == EQ{} : Cmp}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def LP.word_cmp_refl(n: Nat, a: Word(n)) -> {Word.cmp(n, a, a) == EQ{} : Cmp}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{+b, t}:
      %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, LP.word_cmp_refl(p, t)) :
        {Word.cmp.fin(b, b, _) == EQ{} : Cmp}
      LP.cmp_fin_refl(b)

def LP.cmp_fin_eq_bit(a: Bool, b: Bool, c: Cmp, h: {Cmp.is_eq(Word.cmp.fin(a, b, c)) == True{} : Bool}) -> {a == b : Bool}:
  match a b c:
    case _ _ LT{}:
      LP.ft({a == b : Bool}, h)
    case _ _ GT{}:
      LP.ft({a == b : Bool}, h)
    case True{} True{} EQ{}:
      {==}
    case False{} False{} EQ{}:
      {==}
    case True{} False{} EQ{}:
      LP.ft({True{} == False{} : Bool}, h)
    case False{} True{} EQ{}:
      LP.ft({False{} == True{} : Bool}, h)

def LP.cmp_fin_eq_rest(a: Bool, b: Bool, c: Cmp, h: {Cmp.is_eq(Word.cmp.fin(a, b, c)) == True{} : Bool}) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      LP.ft({False{} == True{} : Bool}, h)
    case GT{}:
      LP.ft({False{} == True{} : Bool}, h)
    case EQ{}:
      {==}

def LP.word_cmp_eq_implies(n: Nat, a: Word(n), b: Word(n), +h: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) ->
  {a == b : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{+x, +ta} WCon{+y, +tb}:
      +c = Word.cmp(p, ta, tb)
      %Equal.sym(Bool, x, y, LP.cmp_fin_eq_bit(x, y, c, h)) : {WCon{_, ta} == WCon{y, tb} : Word(1n+p)}
      %Equal.sym(Word(p), ta, tb, LP.word_cmp_eq_implies(p, ta, tb, LP.cmp_fin_eq_rest(x, y, c, h))) :
        {WCon{y, _} == WCon{y, tb} : Word(1n+p)}
      {==}

def LP.word_cmp_ne_false.go(+n: Nat, +a: Word(n), +b: Word(n), ne: {a != b : Word(n)}, res: Bool, h: {Cmp.is_eq(Word.cmp(n, a, b)) == res : Bool}) ->
  {res == False{} : Bool}:
  match res:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, ne(LP.word_cmp_eq_implies(n, a, b, h)))

def LP.word_cmp_ne_false(+n: Nat, +a: Word(n), +b: Word(n), ne: {a != b : Word(n)}) ->
  {Cmp.is_eq(Word.cmp(n, a, b)) == False{} : Bool}:
  LP.word_cmp_ne_false.go(n, a, b, ne, Cmp.is_eq(Word.cmp(n, a, b)), {==})

def LP.word_and_zero_l(n: Nat, w: Word(n)) -> {Word.and(n, Word.zero(n), w) == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{_, t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r},
        Word.and(p, Word.zero(p), t), Word.zero(p), LP.word_and_zero_l(p, t))

def LP.word_or_zero_r(n: Nat, w: Word(n)) -> {Word.or(n, w, Word.zero(n)) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{+b, t}:
      %Equal.sym(Bool, Bool.or(b, False{}), b, LP.bool_or_f(b)) :
        {WCon{_, Word.or(p, t, Word.zero(p))} == WCon{b, t} : Word(1n+p)}
      Equal.cong(Word(p), Word(1n+p), r => WCon{b, r},
        Word.or(p, t, Word.zero(p)), t, LP.word_or_zero_r(p, t))

def LP.low_cat(n: Nat, +m: Nat, a: Word(n), b: Word(m)) ->
  {Sd.Word.low(n, m, Sd.Word.cat(n, m, a, b)) == a : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{+x, t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{x, r},
        Sd.Word.low(p, m, Sd.Word.cat(p, m, t, b)), t, LP.low_cat(p, m, t, b))

def LP.low_cat8(+n: Nat, +m: Nat, a: Word(8n), b: Word(Nat.add(n, m))) ->
  {Sd.Word.low(Nat.add(8n, n), m, Sd.Word.cat(8n, Nat.add(n, m), a, b))
    == Sd.Word.cat(8n, n, a, Sd.Word.low(n, m, b)) : Word(Nat.add(8n, n))}:
  match a:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def LP.pad_is_cat(n: Nat, +m: Nat, w: Word(n)) ->
  {Sd.Word.pad(n, m, w) == Sd.Word.cat(n, m, w, Word.zero(m)) : Word(Nat.add(n, m))}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{+b, t}:
      Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), r => WCon{b, r},
        Sd.Word.pad(p, m, t), Sd.Word.cat(p, m, t, Word.zero(m)), LP.pad_is_cat(p, m, t))

def LP.resize_zero(m: Nat, b: Word(m)) -> {Sd.Word.resize(m, 0n, b) == WNil{} : Word(0n)}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def LP.resize_cat(n: Nat, +m: Nat, a: Word(n), b: Word(m)) ->
  {Sd.Word.resize(Nat.add(n, m), n, Sd.Word.cat(n, m, a, b)) == a : Word(n)}:
  match n a:
    case 0n WNil{}:
      LP.resize_zero(m, b)
    case 1n+p WCon{+x, t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{x, r},
        Sd.Word.resize(Nat.add(p, m), p, Sd.Word.cat(p, m, t, b)), t, LP.resize_cat(p, m, t, b))

def LP.resize_or(n: Nat, m: Nat, a: Word(n), b: Word(n)) ->
  {Sd.Word.resize(n, m, Word.or(n, a, b)) == Word.or(m, Sd.Word.resize(n, m, a), Sd.Word.resize(n, m, b)) : Word(m)}:
  match n m a b:
    case _ 0n _ _:
      {==}
    case 0n 1n+(+q) WNil{} WNil{}:
      Equal.sym(Word(1n+q), Word.or(1n+q, Word.zero(1n+q), Word.zero(1n+q)), Word.zero(1n+q),
        Vp.VP.or_zero_l(1n+q, Word.zero(1n+q)))
    case 1n+(+p) 1n+(+q) WCon{+x, ta} WCon{+y, tb}:
      Equal.cong(Word(q), Word(1n+q), r => WCon{Bool.or(x, y), r},
        Sd.Word.resize(p, q, Word.or(p, ta, tb)),
        Word.or(q, Sd.Word.resize(p, q, ta), Sd.Word.resize(p, q, tb)),
        LP.resize_or(p, q, ta, tb))

def LP.resize_shl_put(k: Nat, +p: Nat, +c: Bool, w: Word(1n+Nat.add(k, p))) ->
  {Sd.Word.resize(1n+Nat.add(k, p), 1n+k, Word.shl.put(1n+Nat.add(k, p), c, w))
    == WCon{c, Sd.Word.resize(1n+Nat.add(k, p), k, w)} : Word(1n+k)}:
  match k w:
    case 0n WCon{b, t}:
      Equal.cong(Word(0n), Word(1n), r => WCon{c, r},
        Sd.Word.resize(p, 0n, Word.shl.put(p, b, t)), WNil{},
        LP.resize_zero(p, Word.shl.put(p, b, t)))
    case 1n+(+k2) WCon{+b, t}:
      Equal.cong(Word(1n+k2), Word(2n+k2), r => WCon{c, r},
        Sd.Word.resize(1n+Nat.add(k2, p), 1n+k2, Word.shl.put(1n+Nat.add(k2, p), b, t)),
        WCon{b, Sd.Word.resize(1n+Nat.add(k2, p), k2, t)},
        LP.resize_shl_put(k2, p, b, t))

def LP.resize_shl(k: Nat, +p: Nat, w: Word(1n+Nat.add(k, p))) ->
  {Sd.Word.resize(1n+Nat.add(k, p), 1n+k, Word.shl(1n+Nat.add(k, p), w))
    == WCon{False{}, Sd.Word.resize(1n+Nat.add(k, p), k, w)} : Word(1n+k)}:
  match k w:
    case 0n WCon{b, t}:
      Equal.cong(Word(0n), Word(1n), r => WCon{False{}, r},
        Sd.Word.resize(p, 0n, Word.shl.put(p, b, t)), WNil{},
        LP.resize_zero(p, Word.shl.put(p, b, t)))
    case 1n+(+k2) WCon{+b, t}:
      Equal.cong(Word(1n+k2), Word(2n+k2), r => WCon{False{}, r},
        Sd.Word.resize(1n+Nat.add(k2, p), 1n+k2, Word.shl.put(1n+Nat.add(k2, p), b, t)),
        WCon{b, Sd.Word.resize(1n+Nat.add(k2, p), k2, t)},
        LP.resize_shl_put(k2, p, b, t))

# Name equality laws
def LP.name_eq_refl(a: List<&2, Word(8n)>) -> {Sd.Name.is_eq(a, a) == True{} : Bool}:
  match a:
    case Nil{}:
      {==}
    case Con{+b, rest}:
      %Equal.sym(Cmp, Word.cmp(8n, b, b), EQ{}, LP.word_cmp_refl(8n, b)) :
        {Bool.and(Cmp.is_eq(_), Sd.Name.is_eq(rest, rest)) == True{} : Bool}
      LP.name_eq_refl(rest)

def LP.name_eq_implies(a: List<&2, Word(8n)>, b: List<&2, Word(8n)>, +h: {Sd.Name.is_eq(a, b) == True{} : Bool}) ->
  {a == b : List<&2, Word(8n)>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      LP.ft({Nil{} == b : List<&2, Word(8n)>}, h)
    case Con{_, _} Nil{}:
      LP.ft({a == Nil{} : List<&2, Word(8n)>}, h)
    case Con{+x, +xs} Con{+y, +ys}:
      +hx = LP.bool_and_eq_true_l(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xs, ys), h)
      +hxs = LP.bool_and_eq_true_r(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xs, ys), h)
      %Equal.sym(Word(8n), x, y, LP.word_cmp_eq_implies(8n, x, y, hx)) :
        {Con{_, xs} == Con{y, ys} : List<&2, Word(8n)>}
      %Equal.sym(List<&2, Word(8n)>, xs, ys, LP.name_eq_implies(xs, ys, hxs)) :
        {Con{y, _} == Con{y, ys} : List<&2, Word(8n)>}
      {==}

def LP.name_eq_sym.f(+a: List<&2, Word(8n)>, +b: List<&2, Word(8n)>, hab: {Sd.Name.is_eq(a, b) == False{} : Bool}, s: Bool, hba: {Sd.Name.is_eq(b, a) == s : Bool}) ->
  {False{} == s : Bool}:
  match s:
    case False{}:
      {==}
    case True{}:
      +eqba = LP.name_eq_implies(b, a, hba)
      LP.ft({False{} == True{} : Bool},
        Equal.trans(Bool, False{}, Sd.Name.is_eq(a, b), True{},
          Equal.sym(Bool, Sd.Name.is_eq(a, b), False{}, hab),
          (%Equal.sym(List<&2, Word(8n)>, b, a, eqba) : {Sd.Name.is_eq(a, _) == True{} : Bool};
           LP.name_eq_refl(a))))

def LP.name_eq_sym.go(+a: List<&2, Word(8n)>, +b: List<&2, Word(8n)>, r: Bool, h: {Sd.Name.is_eq(a, b) == r : Bool}) ->
  {r == Sd.Name.is_eq(b, a) : Bool}:
  match r:
    case True{}:
      %LP.name_eq_implies(a, b, h) : {True{} == Sd.Name.is_eq(_, a) : Bool}
      Equal.sym(Bool, Sd.Name.is_eq(a, a), True{}, LP.name_eq_refl(a))
    case False{}:
      LP.name_eq_sym.f(a, b, h, Sd.Name.is_eq(b, a), {==})

def LP.name_eq_sym(+a: List<&2, Word(8n)>, +b: List<&2, Word(8n)>) ->
  {Sd.Name.is_eq(a, b) == Sd.Name.is_eq(b, a) : Bool}:
  LP.name_eq_sym.go(a, b, Sd.Name.is_eq(a, b), {==})

# Nat arithmetic & memory frame laws
def LP.nat_add_zero_r(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 0n), p, LP.nat_add_zero_r(p))

def LP.nat_add_succ_r(a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 1n+b), 1n+Nat.add(p, b), LP.nat_add_succ_r(p, b))

def LP.nat_not_lt_zero(n: Nat, h: {Nat.is_lt(n, 0n) == True{} : Bool}) -> Empty:
  match n:
    case 0n:
      LP.ft_empty(h)
    case 1n+_:
      LP.ft_empty(h)

def LP.lt_base_from_add(base: Nat, p: Nat, start: Nat, h: {Nat.is_lt(Nat.add(base, 1n+p), 1n+start) == True{} : Bool}) ->
  {Nat.is_lt(base, start) == True{} : Bool}:
  match base start:
    case 0n 0n:
      Empty.absurd({False{} == True{} : Bool}, LP.nat_not_lt_zero(p, h))
    case 0n 1n+_:
      {==}
    case 1n+b 0n:
      Empty.absurd({False{} == True{} : Bool}, LP.nat_not_lt_zero(Nat.add(b, 1n+p), h))
    case 1n+b 1n+s:
      LP.lt_base_from_add(b, p, s, h)

def LP.lt_succ_shift(+base: Nat, +p: Nat, +start: Nat, h: {Nat.is_lt(Nat.add(base, 1n+p), 1n+start) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(1n+base, p), 1n+start) == True{} : Bool}:
  %LP.nat_add_succ_r(base, p) : {Nat.is_lt(_, 1n+start) == True{} : Bool}
  h

def LP.load_le_store_lt(
  m: Nat,
  +n: Nat,
  +mem: List<&2, Word(8n)>,
  +base: Nat,
  +start: Nat,
  +w: Word(Nat.mul(n, 8n))
) ->
  {Nat.is_lt(Nat.add(base, m), 1n+start) == True{} : Bool} ->
  {Sm.Sem.load_le(m, Sm.Sem.store_le(n, mem, start, w), base) == Sm.Sem.load_le(m, mem, base) : Word(Nat.mul(m, 8n))}:
  match m:
    case 0n:
      _ => {==}
    case 1n+(+p):
      h =>
        LP.dup_eq(Bool, Nat.is_lt(Nat.add(base, 1n+p), 1n+start), True{}, h,
          {Sm.Sem.load_le(1n+p, Sm.Sem.store_le(n, mem, start, w), base) == Sm.Sem.load_le(1n+p, mem, base) : Word(Nat.mul(1n+p, 8n))})(
          h1 => h2 =>
            +hlt_base = LP.lt_base_from_add(base, p, start, h1)
            +hlt_next = LP.lt_succ_shift(base, p, start, h2)
            %Equal.sym(Word(8n), Sm.Sem.byte_get(Sm.Sem.store_le(n, mem, start, w), base), Sm.Sem.byte_get(mem, base),
              Bp.BirP.byte_get_store_lt(n, mem, start, base, w)(hlt_base)) :
              {Sd.Word.cat(8n, Nat.mul(p, 8n), _, Sm.Sem.load_le(p, Sm.Sem.store_le(n, mem, start, w), 1n+base))
                == Sd.Word.cat(8n, Nat.mul(p, 8n), Sm.Sem.byte_get(mem, base), Sm.Sem.load_le(p, mem, 1n+base)) : Word(Nat.add(8n, Nat.mul(p, 8n)))}
            Equal.cong(Word(Nat.mul(p, 8n)), Word(Nat.add(8n, Nat.mul(p, 8n))),
              r => Sd.Word.cat(8n, Nat.mul(p, 8n), Sm.Sem.byte_get(mem, base), r),
              Sm.Sem.load_le(p, Sm.Sem.store_le(n, mem, start, w), 1n+base),
              Sm.Sem.load_le(p, mem, 1n+base),
              LP.load_le_store_lt(p, n, mem, 1n+base, start, w)(hlt_next)))

def LP.nat_lt_8_16(p: Nat) -> {Nat.is_lt(Nat.add(Nat.add(p, 8n), 8n), 1n+Nat.add(p, 16n)) == True{} : Bool}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      LP.nat_lt_8_16(q)

def LP.load64_store64_plus8(+mem: List<&2, Word(8n)>, +p: Nat, +v: Word(64n)) ->
  {Sm.Sem.load64(Sm.Sem.store64(mem, Nat.add(p, 8n), v), p) == Sm.Sem.load64(mem, p) : Word(64n)}:
  LP.load_le_store_lt(8n, 8n, mem, p, Nat.add(p, 8n), v)(Bp.BirP.lt_succ_self(Nat.add(p, 8n)))

def LP.nat_lt_8_17(p: Nat) -> {Nat.is_lt(Nat.add(p, 8n), 1n+Nat.add(p, 16n)) == True{} : Bool}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      LP.nat_lt_8_17(q)

def LP.load64_store64_plus16(+mem: List<&2, Word(8n)>, +p: Nat, +v: Word(64n)) ->
  {Sm.Sem.load64(Sm.Sem.store64(mem, Nat.add(p, 16n), v), p) == Sm.Sem.load64(mem, p) : Word(64n)}:
  LP.load_le_store_lt(8n, 8n, mem, p, Nat.add(p, 16n), v)(LP.nat_lt_8_17(p))

def LP.load64_store64_8_16(+mem: List<&2, Word(8n)>, +p: Nat, +v: Word(64n)) ->
  {Sm.Sem.load64(Sm.Sem.store64(mem, Nat.add(p, 16n), v), Nat.add(p, 8n)) == Sm.Sem.load64(mem, Nat.add(p, 8n)) : Word(64n)}:
  LP.load_le_store_lt(8n, 8n, mem, Nat.add(p, 8n), Nat.add(p, 16n), v)(LP.nat_lt_8_16(p))

# load32(mem, addr) equals zero-extended low 32 bits of load64(mem, addr)
def LP.load32_from_load64(+mem: List<&2, Word(8n)>, +addr: Nat) ->
  {Sm.Sem.load32(mem, addr) == Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Sm.Sem.load64(mem, addr))) : Word(64n)}:
  +b0 = Sm.Sem.byte_get(mem, addr)
  +b1 = Sm.Sem.byte_get(mem, 1n+addr)
  +b2 = Sm.Sem.byte_get(mem, 2n+addr)
  +b3 = Sm.Sem.byte_get(mem, 3n+addr)
  +hi32 = Sm.Sem.load_le(4n, mem, 4n+addr)
  +e0 = LP.low_cat8(24n, 32n, b0, Sd.Word.cat(8n, 48n, b1, Sd.Word.cat(8n, 40n, b2, Sd.Word.cat(8n, 32n, b3, hi32))))
  +e1 = LP.low_cat8(16n, 32n, b1, Sd.Word.cat(8n, 40n, b2, Sd.Word.cat(8n, 32n, b3, hi32)))
  +e2 = LP.low_cat8(8n, 32n, b2, Sd.Word.cat(8n, 32n, b3, hi32))
  +e3 = LP.low_cat8(0n, 32n, b3, hi32)
  Equal.cong(Word(32n), Word(64n), w => Sd.Word.pad(32n, 32n, w),
    Sm.Sem.load_le(4n, mem, addr),
    Sd.Word.low(32n, 32n, Sm.Sem.load64(mem, addr)),
    Equal.sym(Word(32n),
      Sd.Word.low(32n, 32n, Sm.Sem.load64(mem, addr)),
      Sm.Sem.load_le(4n, mem, addr),
      Equal.trans(Word(32n),
        Sd.Word.low(32n, 32n, Sm.Sem.load64(mem, addr)),
        Sd.Word.cat(8n, 24n, b0, Sd.Word.low(24n, 32n, Sd.Word.cat(8n, 48n, b1, Sd.Word.cat(8n, 40n, b2, Sd.Word.cat(8n, 32n, b3, hi32))))),
        Sm.Sem.load_le(4n, mem, addr),
        e0,
        Equal.cong(Word(24n), Word(32n), r => Sd.Word.cat(8n, 24n, b0, r),
          Sd.Word.low(24n, 32n, Sd.Word.cat(8n, 48n, b1, Sd.Word.cat(8n, 40n, b2, Sd.Word.cat(8n, 32n, b3, hi32)))),
          Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, Sd.Word.cat(8n, 0n, b3, WNil{}))),
          Equal.trans(Word(24n),
            Sd.Word.low(24n, 32n, Sd.Word.cat(8n, 48n, b1, Sd.Word.cat(8n, 40n, b2, Sd.Word.cat(8n, 32n, b3, hi32)))),
            Sd.Word.cat(8n, 16n, b1, Sd.Word.low(16n, 32n, Sd.Word.cat(8n, 40n, b2, Sd.Word.cat(8n, 32n, b3, hi32)))),
            Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, Sd.Word.cat(8n, 0n, b3, WNil{}))),
            e1,
            Equal.cong(Word(16n), Word(24n), r => Sd.Word.cat(8n, 16n, b1, r),
              Sd.Word.low(16n, 32n, Sd.Word.cat(8n, 40n, b2, Sd.Word.cat(8n, 32n, b3, hi32))),
              Sd.Word.cat(8n, 8n, b2, Sd.Word.cat(8n, 0n, b3, WNil{})),
              Equal.trans(Word(16n),
                Sd.Word.low(16n, 32n, Sd.Word.cat(8n, 40n, b2, Sd.Word.cat(8n, 32n, b3, hi32))),
                Sd.Word.cat(8n, 8n, b2, Sd.Word.low(8n, 32n, Sd.Word.cat(8n, 32n, b3, hi32))),
                Sd.Word.cat(8n, 8n, b2, Sd.Word.cat(8n, 0n, b3, WNil{})),
                e2,
                Equal.cong(Word(8n), Word(16n), r => Sd.Word.cat(8n, 8n, b2, r),
                  Sd.Word.low(8n, 32n, Sd.Word.cat(8n, 32n, b3, hi32)),
                  Sd.Word.cat(8n, 0n, b3, WNil{}),
                  e3))))))))

# Fuel monotonicity and composition for Bir operational semantics (`Sm.Sem.exec`)
def LP.step_not_done(st: Sm.Bir.Step) -> Bool:
  match st:
    case Sm.Bir.Step.not_done{}:
      False{}
    case _:
      True{}

def LP.When(b: Bool, T: Data) -> Data:
  match b:
    case True{}:
      T
    case False{}:
      Unit

def LP.when_refl(b: Bool, -A: Data, -x: A) -> LP.When(b, {x == x : A}):
  match b:
    case True{}:
      {==}
    case False{}:
      Unit{}

def LP.step_regs(st: Sm.Bir.Step) -> List<&2, Word(64n)>:
  match st:
    case Sm.Bir.Step.cont{rs, _}: rs
    case _: []

def LP.step_mem(st: Sm.Bir.Step) -> List<&2, Word(8n)>:
  match st:
    case Sm.Bir.Step.cont{_, m}: m
    case _: []

def LP.sem_exec_mono.seq(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +f: Nat,
  +d: Nat,
  +a: Ir.Bir.Stmt,
  +b: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  ra: Sm.Bir.Step,
  +ha: {Sm.Sem.exec(~on_call, f, a, regs, mem) == ra : Sm.Bir.Step},
  wa: LP.When(LP.step_not_done(ra), {Sm.Sem.exec(~on_call, Nat.add(f, d), a, regs, mem) == Sm.Sem.exec(~on_call, f, a, regs, mem) : Sm.Bir.Step}),
  wb: LP.When(LP.step_not_done(Sm.Sem.exec(~on_call, f, b, LP.step_regs(ra), LP.step_mem(ra))),
        {Sm.Sem.exec(~on_call, Nat.add(f, d), b, LP.step_regs(ra), LP.step_mem(ra)) == Sm.Sem.exec(~on_call, f, b, LP.step_regs(ra), LP.step_mem(ra)) : Sm.Bir.Step})
) ->
  LP.When(LP.step_not_done(Sm.Sem.exec.seq_next(ra, rs2 => m2 => Sm.Sem.exec(~on_call, f, b, rs2, m2))),
    {Sm.Sem.exec.seq_next(Sm.Sem.exec(~on_call, Nat.add(f, d), a, regs, mem),
        rs2 => m2 => Sm.Sem.exec(~on_call, Nat.add(f, d), b, rs2, m2))
      == Sm.Sem.exec.seq_next(ra, rs2 => m2 => Sm.Sem.exec(~on_call, f, b, rs2, m2)) : Sm.Bir.Step}):
  match ra:
    case Sm.Bir.Step.cont{+rs2, +m2}:
      +ha_eq = Equal.trans(Sm.Bir.Step, Sm.Sem.exec(~on_call, Nat.add(f, d), a, regs, mem), Sm.Sem.exec(~on_call, f, a, regs, mem), Sm.Bir.Step.cont{rs2, m2}, wa, ha)
      %Equal.sym(Sm.Bir.Step, Sm.Sem.exec(~on_call, Nat.add(f, d), a, regs, mem), Sm.Bir.Step.cont{rs2, m2}, ha_eq) :
        LP.When(LP.step_not_done(Sm.Sem.exec(~on_call, f, b, rs2, m2)),
          {Sm.Sem.exec.seq_next(_, rs3 => m3 => Sm.Sem.exec(~on_call, Nat.add(f, d), b, rs3, m3))
            == Sm.Sem.exec(~on_call, f, b, rs2, m2) : Sm.Bir.Step})
      wb
    case Sm.Bir.Step.ret{+v, +m2}:
      +ha_eq = Equal.trans(Sm.Bir.Step, Sm.Sem.exec(~on_call, Nat.add(f, d), a, regs, mem), Sm.Sem.exec(~on_call, f, a, regs, mem), Sm.Bir.Step.ret{v, m2}, wa, ha)
      Equal.cong(Sm.Bir.Step, Sm.Bir.Step, r => Sm.Sem.exec.seq_next(r, rs3 => m3 => Sm.Sem.exec(~on_call, Nat.add(f, d), b, rs3, m3)),
        Sm.Sem.exec(~on_call, Nat.add(f, d), a, regs, mem), Sm.Bir.Step.ret{v, m2}, ha_eq)
    case Sm.Bir.Step.halt{+st, +m2}:
      +ha_eq = Equal.trans(Sm.Bir.Step, Sm.Sem.exec(~on_call, Nat.add(f, d), a, regs, mem), Sm.Sem.exec(~on_call, f, a, regs, mem), Sm.Bir.Step.halt{st, m2}, wa, ha)
      Equal.cong(Sm.Bir.Step, Sm.Bir.Step, r => Sm.Sem.exec.seq_next(r, rs3 => m3 => Sm.Sem.exec(~on_call, Nat.add(f, d), b, rs3, m3)),
        Sm.Sem.exec(~on_call, Nat.add(f, d), a, regs, mem), Sm.Bir.Step.halt{st, m2}, ha_eq)
    case Sm.Bir.Step.trap{}:
      +ha_eq = Equal.trans(Sm.Bir.Step, Sm.Sem.exec(~on_call, Nat.add(f, d), a, regs, mem), Sm.Sem.exec(~on_call, f, a, regs, mem), Sm.Bir.Step.trap{}, wa, ha)
      Equal.cong(Sm.Bir.Step, Sm.Bir.Step, r => Sm.Sem.exec.seq_next(r, rs3 => m3 => Sm.Sem.exec(~on_call, Nat.add(f, d), b, rs3, m3)),
        Sm.Sem.exec(~on_call, Nat.add(f, d), a, regs, mem), Sm.Bir.Step.trap{}, ha_eq)
    case Sm.Bir.Step.not_done{}:
      Unit{}

def LP.sem_exec_mono.data(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  fuel: Nat,
  +d: Nat,
  s: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>
) ->
  LP.When(LP.step_not_done(Sm.Sem.exec(~on_call, fuel, s, regs, mem)),
    {Sm.Sem.exec(~on_call, Nat.add(fuel, d), s, regs, mem) == Sm.Sem.exec(~on_call, fuel, s, regs, mem) : Sm.Bir.Step}):
  match fuel:
    case 0n:
      Unit{}
    case 1n+(+f):
      match s:
        case Ir.Bir.Stmt.nop{}: {==}
        case Ir.Bir.Stmt.seq{+a, +b}:
          +ra = Sm.Sem.exec(~on_call, f, a, regs, mem)
          LP.sem_exec_mono.seq(~on_call, f, d, a, b, regs, mem, ra, {==},
            LP.sem_exec_mono.data(~on_call, f, d, a, regs, mem),
            LP.sem_exec_mono.data(~on_call, f, d, b, LP.step_regs(ra), LP.step_mem(ra)))
        case Ir.Bir.Stmt.set{_, _}: {==}
        case Ir.Bir.Stmt.store64{_, _, _}: {==}
        case Ir.Bir.Stmt.store32{_, _, _}: {==}
        case Ir.Bir.Stmt.mem_copy{_, _, _}: {==}
        case Ir.Bir.Stmt.if{+cond, +yes, +no}:
          LP.sem_exec_mono.data(~on_call, f, d,
            Sm.Sem.exec.if(Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)), yes, no),
            regs, mem)
        case Ir.Bir.Stmt.while{+cond, +body}:
          LP.sem_exec_mono.data(~on_call, f, d,
            Sm.Sem.exec.if(Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)),
              Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}},
              Ir.Bir.Stmt.nop{}),
            regs, mem)
        case Ir.Bir.Stmt.call{fn_idx, args, dst}:
          LP.when_refl(
            LP.step_not_done(Sm.Sem.exec.call_done(dst, regs, on_call(fn_idx, Sm.Sem.eval_exprs(args, regs, mem), mem))),
            Sm.Bir.Step,
            Sm.Sem.exec.call_done(dst, regs, on_call(fn_idx, Sm.Sem.eval_exprs(args, regs, mem), mem)))
        case Ir.Bir.Stmt.ret{_}: {==}
        case Ir.Bir.Stmt.halt{_}: {==}
        case Ir.Bir.Stmt.switch{_, _, _, _}: {==}
        case Ir.Bir.Stmt.arm{_, _, _}: {==}
        case Ir.Bir.Stmt.call_ref{_, _, _, _}: {==}

# Any completed `Sem.exec` run (not `not_done`) produces the identical result
# with any additional fuel `d`.
def LP.sem_exec_mono(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat,
  +d: Nat,
  +s: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  hnd: {LP.step_not_done(Sm.Sem.exec(~on_call, fuel, s, regs, mem)) == True{} : Bool}
) ->
  {Sm.Sem.exec(~on_call, Nat.add(fuel, d), s, regs, mem) == Sm.Sem.exec(~on_call, fuel, s, regs, mem) : Sm.Bir.Step}:
  %hnd : LP.When(_, {Sm.Sem.exec(~on_call, Nat.add(fuel, d), s, regs, mem) == Sm.Sem.exec(~on_call, fuel, s, regs, mem) : Sm.Bir.Step})
  LP.sem_exec_mono.data(~on_call, fuel, d, s, regs, mem)

def LP.sem_exec_seq(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +f: Nat,
  +a: Ir.Bir.Stmt,
  +b: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +regs2: List<&2, Word(64n)>,
  +mem2: List<&2, Word(8n)>,
  +res: Sm.Bir.Step,
  ha: {Sm.Sem.exec(~on_call, f, a, regs, mem) == Sm.Bir.Step.cont{regs2, mem2} : Sm.Bir.Step},
  hb: {Sm.Sem.exec(~on_call, f, b, regs2, mem2) == res : Sm.Bir.Step}
) ->
  {Sm.Sem.exec(~on_call, 1n+f, Ir.Bir.Stmt.seq{a, b}, regs, mem) == res : Sm.Bir.Step}:
  %Equal.sym(Sm.Bir.Step, Sm.Sem.exec(~on_call, f, a, regs, mem), Sm.Bir.Step.cont{regs2, mem2}, ha) :
    {Sm.Sem.exec.seq_next(_, rs => m => Sm.Sem.exec(~on_call, f, b, rs, m)) == res : Sm.Bir.Step}
  hb

def LP.sem_exec_if_true(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +f: Nat,
  +cond: Ir.Bir.Expr,
  +yes: Ir.Bir.Stmt,
  +no: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  hc: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)) == True{} : Bool}
) ->
  {Sm.Sem.exec(~on_call, 1n+f, Ir.Bir.Stmt.if{cond, yes, no}, regs, mem) == Sm.Sem.exec(~on_call, f, yes, regs, mem) : Sm.Bir.Step}:
  %Equal.sym(Bool, Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)), True{}, hc) :
    {Sm.Sem.exec(~on_call, f, Sm.Sem.exec.if(_, yes, no), regs, mem) == Sm.Sem.exec(~on_call, f, yes, regs, mem) : Sm.Bir.Step}
  {==}

def LP.sem_exec_if_false(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +f: Nat,
  +cond: Ir.Bir.Expr,
  +yes: Ir.Bir.Stmt,
  +no: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  hc: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)) == False{} : Bool}
) ->
  {Sm.Sem.exec(~on_call, 1n+f, Ir.Bir.Stmt.if{cond, yes, no}, regs, mem) == Sm.Sem.exec(~on_call, f, no, regs, mem) : Sm.Bir.Step}:
  %Equal.sym(Bool, Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)), False{}, hc) :
    {Sm.Sem.exec(~on_call, f, Sm.Sem.exec.if(_, yes, no), regs, mem) == Sm.Sem.exec(~on_call, f, no, regs, mem) : Sm.Bir.Step}
  {==}

def LP.eval_run_none(m: Nat, +ds: List<&2, Bk.Def>) -> {El.Eval.run(m, ds, None{}) == None{} : Maybe<Bk.Term>}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

# Eval multi-step transitivity & congruence lemmas
def LP.eval_run_trans(m: Nat, +n: Nat, +ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>, +u: Bk.Term,
  h1: {El.Eval.run(m, ds, r) == Some{u} : Maybe<Bk.Term>}) ->
  {El.Eval.run(Nat.add(m, n), ds, r) == El.Eval.steps(n, ds, u) : Maybe<Bk.Term>}:
  match m r:
    case 0n s:
      Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, x => El.Eval.run(n, ds, x), s, Some{u}, h1)
    case 1n+_ None{}:
      LP.none1_ne_some(Bk.Term, {None{} == El.Eval.steps(n, ds, u) : Maybe<Bk.Term>}, u, h1)
    case 1n+p Some{t}:
      LP.eval_run_trans(p, n, ds, El.Eval.step(ds, t), u, h1)

def LP.eval_steps_trans(m: Nat, +n: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term,
  h1: {El.Eval.steps(m, ds, t) == Some{u} : Maybe<Bk.Term>}) ->
  {El.Eval.steps(Nat.add(m, n), ds, t) == El.Eval.steps(n, ds, u) : Maybe<Bk.Term>}:
  LP.eval_run_trans(m, n, ds, Some{t}, u, h1)

# ==============================================================================
# 2. Value Representation Relation `LP.ValRel` & Tag Disjointness
# ==============================================================================

def LP.tup_flags(q: Bk.Quan) -> U32:
  match q:
    case Bk.Quan.Q0{}:
      U32.or(Vl.NodeFlag.value(), Vl.NodeFlag.q0_fst())
    case Bk.Quan.Q1{}:
      Vl.NodeFlag.value()
    case Bk.Quan.Q2{}:
      U32.or(Vl.NodeFlag.value(), Vl.NodeFlag.q2_fst())

def LP.tup_header_eq(q: Bk.Quan) ->
  {Lo.Lower.tup_header(q) == Vl.Node.header(1, Vl.NodeKind.tup{}, LP.tup_flags(q), 2) : Word(64n)}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def LP.Exists2(-A: Data, -B: @-x: A -> Data) -> Data:
  Sigma<&2, &2, A, B>

def LP.And2(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, A, _ => B>

# Value representation relation: 64-bit tagged word `v64` in linear memory `mem`
# under label table `labs` represents Bend2 value term `t`.
def LP.ValRel(+labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, +v64: Word(64n), t: Bk.Term) -> Data:
  match t:
    case Bk.Term.Lab{k}:
      LP.Exists2(U32, id =>
        LP.And2({Lo.Lower.lookup_name(labs, k) == Some{id} : Maybe<&2, U32>},
                {v64 == Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab()) : Word(64n)}))
    case Bk.Term.Rfl{}:
      {v64 == Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()) : Word(64n)}
    case Bk.Term.Tup{q, a, b}:
      LP.Exists2(U32, rc =>
        LP.And2({Nat.is_lt(0n, U32.to_nat(rc)) == True{} : Bool},
        LP.And2({Sd.Word.low(3n, 61n, v64) == Word.zero(3n) : Word(3n)},
        LP.And2({Sd.Word.is_zero(64n, v64) == False{} : Bool},
        LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 0)) == Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.tup_flags(q), 2) : Word(64n)},
        LP.And2(LP.ValRel(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8)), a),
                LP.ValRel(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 16)), b)))))))
    case _:
      Empty

# Every term represented by LP.ValRel is Data (`El.Term.is_data(t) == True`)
def LP.val_rel_is_data(+labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, t: Bk.Term, +v64: Word(64n),
  rel: LP.ValRel(labs, mem, v64, t)) -> {El.Term.is_data(t) == True{} : Bool}:
  match t:
    case Bk.Term.Lab{_}: {==}
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Tup{q, a, b}:
      (_, (_, (_, (_, (_, (ra, rb)))))) = rel
      +ha = LP.val_rel_is_data(labs, mem, a, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8)), ra)
      +hb = LP.val_rel_is_data(labs, mem, b, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 16)), rb)
      %Equal.sym(Bool, El.Term.is_data(a), True{}, ha) :
        {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), _), El.Term.is_data(b)) == True{} : Bool}
      %Equal.sym(Bool, El.Term.is_data(b), True{}, hb) :
        {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), True{}), _) == True{} : Bool}
      %Equal.sym(Bool, Bool.or(Bool.not(El.Quan.live(q)), True{}), True{}, LP.bool_or_t(Bool.not(El.Quan.live(q)))) :
        {Bool.and(_, True{}) == True{} : Bool}
      {==}
    case Bk.Term.Var{_}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Ref{_}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Ann{_, _}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Let{_, _, _}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Typ{_}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Min{_, _}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.All{_, _, _}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Lam{_, _}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.App{_, _, _}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Sig{_, _, _}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Prj{_}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Enu{_}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Mat{_, _, _}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Efq{}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Eql{_, _, _}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Rwt{_, _, _}: Empty.absurd({False{} == True{} : Bool}, rel)

# Every term represented by LP.ValRel fits every quantity (`El.Quan.fits(q, t) == True`)
def LP.val_rel_fits(+labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, +v64: Word(64n), q: Bk.Quan, +t: Bk.Term,
  rel: LP.ValRel(labs, mem, v64, t)) -> {El.Quan.fits(q, t) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{}: LP.val_rel_is_data(labs, mem, t, v64, rel)

# Every term represented by LP.ValRel is an Eval value (`El.Eval.vals(ds, t, False) == True`)
def LP.val_rel_is_val(+ds: List<&2, Bk.Def>, +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, t: Bk.Term, +v64: Word(64n),
  rel: LP.ValRel(labs, mem, v64, t)) -> {El.Eval.vals(ds, t, False{}) == True{} : Bool}:
  match t:
    case Bk.Term.Lab{_}: {==}
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Tup{q, a, b}:
      (_, (_, (_, (_, (_, (ra, rb)))))) = rel
      +ha = LP.val_rel_is_val(ds, labs, mem, a, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8)), ra)
      +hb = LP.val_rel_is_val(ds, labs, mem, b, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 16)), rb)
      %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, ha) :
        {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), _), El.Eval.vals(ds, b, False{})) == True{} : Bool}
      %Equal.sym(Bool, El.Eval.vals(ds, b, False{}), True{}, hb) :
        {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), True{}), _) == True{} : Bool}
      %Equal.sym(Bool, Bool.or(Bool.not(El.Quan.live(q)), True{}), True{}, LP.bool_or_t(Bool.not(El.Quan.live(q)))) :
        {Bool.and(_, True{}) == True{} : Bool}
      {==}
    case Bk.Term.Var{i}: Empty.absurd({El.Eval.vals(ds, Bk.Term.Var{i}, False{}) == True{} : Bool}, rel)
    case Bk.Term.Ref{k}: Empty.absurd({El.Eval.vals(ds, Bk.Term.Ref{k}, False{}) == True{} : Bool}, rel)
    case Bk.Term.Ann{x, T}: Empty.absurd({El.Eval.vals(ds, Bk.Term.Ann{x, T}, False{}) == True{} : Bool}, rel)
    case Bk.Term.Let{q, v, f}: Empty.absurd({El.Eval.vals(ds, Bk.Term.Let{q, v, f}, False{}) == True{} : Bool}, rel)
    case Bk.Term.Typ{q}: Empty.absurd({El.Eval.vals(ds, Bk.Term.Typ{q}, False{}) == True{} : Bool}, rel)
    case Bk.Term.Min{a, b}: Empty.absurd({El.Eval.vals(ds, Bk.Term.Min{a, b}, False{}) == True{} : Bool}, rel)
    case Bk.Term.All{q, A, B}: Empty.absurd({El.Eval.vals(ds, Bk.Term.All{q, A, B}, False{}) == True{} : Bool}, rel)
    case Bk.Term.Lam{q, f}: Empty.absurd({El.Eval.vals(ds, Bk.Term.Lam{q, f}, False{}) == True{} : Bool}, rel)
    case Bk.Term.App{q, f, x}: Empty.absurd({El.Eval.vals(ds, Bk.Term.App{q, f, x}, False{}) == True{} : Bool}, rel)
    case Bk.Term.Sig{q, A, B}: Empty.absurd({El.Eval.vals(ds, Bk.Term.Sig{q, A, B}, False{}) == True{} : Bool}, rel)
    case Bk.Term.Prj{h}: Empty.absurd({El.Eval.vals(ds, Bk.Term.Prj{h}, False{}) == True{} : Bool}, rel)
    case Bk.Term.Enu{ks}: Empty.absurd({El.Eval.vals(ds, Bk.Term.Enu{ks}, False{}) == True{} : Bool}, rel)
    case Bk.Term.Mat{k, h, m}: Empty.absurd({El.Eval.vals(ds, Bk.Term.Mat{k, h, m}, False{}) == True{} : Bool}, rel)
    case Bk.Term.Efq{}: Empty.absurd({El.Eval.vals(ds, Bk.Term.Efq{}, False{}) == True{} : Bool}, rel)
    case Bk.Term.Eql{a, b, T}: Empty.absurd({El.Eval.vals(ds, Bk.Term.Eql{a, b, T}, False{}) == True{} : Bool}, rel)
    case Bk.Term.Rwt{e, P, f}: Empty.absurd({El.Eval.vals(ds, Bk.Term.Rwt{e, P, f}, False{}) == True{} : Bool}, rel)

def LP.step_tup_none(q: Bk.Quan, a: Bk.Term, b: Bk.Term, va: Bool) ->
  {El.Eval.step.tup(q, a, b, El.Quan.live(q), None{}, va, None{}) == None{} : Maybe<Bk.Term>}:
  match q va:
    case Bk.Quan.Q0{} _: {==}
    case Bk.Quan.Q1{} True{}: {==}
    case Bk.Quan.Q1{} False{}: {==}
    case Bk.Quan.Q2{} True{}: {==}
    case Bk.Quan.Q2{} False{}: {==}

# Every term represented by LP.ValRel is stuck-free (cannot step further in Eval)
def LP.val_rel_step_none(+ds: List<&2, Bk.Def>, +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, t: Bk.Term, +v64: Word(64n),
  rel: LP.ValRel(labs, mem, v64, t)) -> {El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}:
  match t:
    case Bk.Term.Lab{_}: {==}
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Tup{q, +a, +b}:
      (_, (_, (_, (_, (_, (ra, rb)))))) = rel
      +hsa = LP.val_rel_step_none(ds, labs, mem, a, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8)), ra)
      +hsb = LP.val_rel_step_none(ds, labs, mem, b, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 16)), rb)
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, hsa) :
        {El.Eval.step.tup(q, a, b, El.Quan.live(q), _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, b), None{}, hsb) :
        {El.Eval.step.tup(q, a, b, El.Quan.live(q), None{}, El.Eval.vals(ds, a, False{}), _) == None{} : Maybe<Bk.Term>}
      LP.step_tup_none(q, a, b, El.Eval.vals(ds, a, False{}))
    case Bk.Term.Var{i}: Empty.absurd({El.Eval.step(ds, Bk.Term.Var{i}) == None{} : Maybe<Bk.Term>}, rel)
    case Bk.Term.Ref{k}: Empty.absurd({El.Eval.step(ds, Bk.Term.Ref{k}) == None{} : Maybe<Bk.Term>}, rel)
    case Bk.Term.Ann{x, T}: Empty.absurd({El.Eval.step(ds, Bk.Term.Ann{x, T}) == None{} : Maybe<Bk.Term>}, rel)
    case Bk.Term.Let{q, v, f}: Empty.absurd({El.Eval.step(ds, Bk.Term.Let{q, v, f}) == None{} : Maybe<Bk.Term>}, rel)
    case Bk.Term.Typ{q}: Empty.absurd({El.Eval.step(ds, Bk.Term.Typ{q}) == None{} : Maybe<Bk.Term>}, rel)
    case Bk.Term.Min{a, b}: Empty.absurd({El.Eval.step(ds, Bk.Term.Min{a, b}) == None{} : Maybe<Bk.Term>}, rel)
    case Bk.Term.All{q, A, B}: Empty.absurd({El.Eval.step(ds, Bk.Term.All{q, A, B}) == None{} : Maybe<Bk.Term>}, rel)
    case Bk.Term.Lam{q, f}: Empty.absurd({El.Eval.step(ds, Bk.Term.Lam{q, f}) == None{} : Maybe<Bk.Term>}, rel)
    case Bk.Term.App{q, f, x}: Empty.absurd({El.Eval.step(ds, Bk.Term.App{q, f, x}) == None{} : Maybe<Bk.Term>}, rel)
    case Bk.Term.Sig{q, A, B}: Empty.absurd({El.Eval.step(ds, Bk.Term.Sig{q, A, B}) == None{} : Maybe<Bk.Term>}, rel)
    case Bk.Term.Prj{h}: Empty.absurd({El.Eval.step(ds, Bk.Term.Prj{h}) == None{} : Maybe<Bk.Term>}, rel)
    case Bk.Term.Enu{ks}: Empty.absurd({El.Eval.step(ds, Bk.Term.Enu{ks}) == None{} : Maybe<Bk.Term>}, rel)
    case Bk.Term.Mat{k, h, m}: Empty.absurd({El.Eval.step(ds, Bk.Term.Mat{k, h, m}) == None{} : Maybe<Bk.Term>}, rel)
    case Bk.Term.Efq{}: Empty.absurd({El.Eval.step(ds, Bk.Term.Efq{}) == None{} : Maybe<Bk.Term>}, rel)
    case Bk.Term.Eql{a, b, T}: Empty.absurd({El.Eval.step(ds, Bk.Term.Eql{a, b, T}) == None{} : Maybe<Bk.Term>}, rel)
    case Bk.Term.Rwt{e, P, f}: Empty.absurd({El.Eval.step(ds, Bk.Term.Rwt{e, P, f}) == None{} : Maybe<Bk.Term>}, rel)

# Lossless unpacking & injectivity of immediate Lab words
def LP.unpack_imm_u32(w64: Word(64n)) -> U32:
  U32{Sd.Word.high(3n, 32n, Sd.Word.resize(64n, 35n, w64))}

def LP.resize35_shl3_w64(+lo: Word(32n)) ->
  {Sd.Word.resize(64n, 35n,
      Word.shl(64n, Word.shl(64n, Word.shl(64n, Sd.Word.cat(32n, 32n, lo, Word.zero(32n))))))
    == WCon{False{}, WCon{False{}, WCon{False{}, lo}}} : Word(35n)}:
  +w0 = Sd.Word.cat(32n, 32n, lo, Word.zero(32n))
  +w1 = Word.shl(64n, w0)
  +w2 = Word.shl(64n, w1)
  +w3 = Word.shl(64n, w2)
  +s1 = LP.resize_shl(34n, 29n, w2)
  +s2 = LP.resize_shl(33n, 30n, w1)
  +s3 = LP.resize_shl(32n, 31n, w0)
  +s4 = LP.resize_cat(32n, 32n, lo, Word.zero(32n))
  Equal.trans(Word(35n),
    Sd.Word.resize(64n, 35n, w3),
    WCon{False{}, Sd.Word.resize(64n, 34n, w2)},
    WCon{False{}, WCon{False{}, WCon{False{}, lo}}},
    s1,
    Equal.cong(Word(34n), Word(35n), r => WCon{False{}, r},
      Sd.Word.resize(64n, 34n, w2),
      WCon{False{}, WCon{False{}, lo}},
      Equal.trans(Word(34n),
        Sd.Word.resize(64n, 34n, w2),
        WCon{False{}, Sd.Word.resize(64n, 33n, w1)},
        WCon{False{}, WCon{False{}, lo}},
        s2,
        Equal.cong(Word(33n), Word(34n), r => WCon{False{}, r},
          Sd.Word.resize(64n, 33n, w1),
          WCon{False{}, lo},
          Equal.trans(Word(33n),
            Sd.Word.resize(64n, 33n, w1),
            WCon{False{}, Sd.Word.resize(64n, 32n, w0)},
            WCon{False{}, lo},
            s3,
            Equal.cong(Word(32n), Word(33n), r => WCon{False{}, r},
              Sd.Word.resize(64n, 32n, w0), lo, s4))))))

def LP.unpack_imm_lab(id: U32) ->
  {LP.unpack_imm_u32(Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab())) == id : U32}:
  match id:
    case U32{+lo}:
      +w0 = Sd.Word.cat(32n, 32n, lo, Word.zero(32n))
      +sh = Word.shl(64n, Word.shl(64n, Word.shl(64n, w0)))
      +tg = Sd.Word.pad(32n, 32n, LP.u32_word(Vl.Val.tag.lab()))
      +e1 = LP.resize_or(64n, 35n, sh, tg)
      +e2 = LP.resize35_shl3_w64(lo)
      +e3 = Equal.trans(Word(35n),
        Sd.Word.resize(64n, 35n, Word.or(64n, sh, tg)),
        Word.or(35n, Sd.Word.resize(64n, 35n, sh), Sd.Word.resize(64n, 35n, tg)),
        WCon{True{}, WCon{False{}, WCon{False{}, lo}}},
        e1,
        (%Equal.sym(Word(35n), Sd.Word.resize(64n, 35n, sh), WCon{False{}, WCon{False{}, WCon{False{}, lo}}}, e2) :
          {Word.or(35n, _, Sd.Word.resize(64n, 35n, tg)) == WCon{True{}, WCon{False{}, WCon{False{}, lo}}} : Word(35n)};
         Equal.cong(Word(32n), Word(35n), r => WCon{True{}, WCon{False{}, WCon{False{}, r}}},
           Word.or(32n, lo, Word.zero(32n)), lo, LP.word_or_zero_r(32n, lo))))
      Equal.cong(Word(35n), U32, w => U32{Sd.Word.high(3n, 32n, w)},
        Sd.Word.resize(64n, 35n, Word.or(64n, sh, tg)),
        WCon{True{}, WCon{False{}, WCon{False{}, lo}}},
        e3)

def LP.imm_lab_inj(+id1: U32, +id2: U32,
  h: {Vl.Val.pack_imm(Lo.Lower.w64(id1), Vl.Val.tag.lab()) == Vl.Val.pack_imm(Lo.Lower.w64(id2), Vl.Val.tag.lab()) : Word(64n)}) ->
  {id1 == id2 : U32}:
  Equal.trans(U32, id1, LP.unpack_imm_u32(Vl.Val.pack_imm(Lo.Lower.w64(id1), Vl.Val.tag.lab())), id2,
    Equal.sym(U32, LP.unpack_imm_u32(Vl.Val.pack_imm(Lo.Lower.w64(id1), Vl.Val.tag.lab())), id1, LP.unpack_imm_lab(id1)),
    Equal.trans(U32,
      LP.unpack_imm_u32(Vl.Val.pack_imm(Lo.Lower.w64(id1), Vl.Val.tag.lab())),
      LP.unpack_imm_u32(Vl.Val.pack_imm(Lo.Lower.w64(id2), Vl.Val.tag.lab())),
      id2,
      Equal.cong(Word(64n), U32, w => LP.unpack_imm_u32(w),
        Vl.Val.pack_imm(Lo.Lower.w64(id1), Vl.Val.tag.lab()),
        Vl.Val.pack_imm(Lo.Lower.w64(id2), Vl.Val.tag.lab()), h),
      LP.unpack_imm_lab(id2)))

def LP.imm_lab_ne(+id1: U32, +id2: U32, hne: {id1 != id2 : U32}) ->
  {Vl.Val.pack_imm(Lo.Lower.w64(id1), Vl.Val.tag.lab()) != Vl.Val.pack_imm(Lo.Lower.w64(id2), Vl.Val.tag.lab()) : Word(64n)}:
  heq => hne(LP.imm_lab_inj(id1, id2, heq))

# Tag disjointness between Lab, Rfl, and HeapPtr (Tup)
def LP.is_lab_tag3(w: Word(3n)) -> Data:
  match w:
    case WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}:
      Unit
    case _:
      Empty

def LP.imm_lab_ne_rfl(+id: U32) ->
  {Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab()) != Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()) : Word(64n)}:
  h =>
    +hlow = Equal.cong(Word(64n), Word(3n), w => Sd.Word.low(3n, 61n, w),
      Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab()),
      Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()), h)
    +h13 = Equal.trans(Word(3n),
      WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}},
      Sd.Word.low(3n, 61n, Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab())),
      WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}},
      Equal.sym(Word(3n), Sd.Word.low(3n, 61n, Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab())),
        WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}, Vp.VP.pack_imm_tag(Lo.Lower.w64(id), Vl.Val.tag.lab())),
      Equal.trans(Word(3n),
        Sd.Word.low(3n, 61n, Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab())),
        Sd.Word.low(3n, 61n, Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec())),
        WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}},
        hlow,
        Vp.VP.pack_imm_tag(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec())))
    %h13 : LP.is_lab_tag3(_)
    Unit{}

def LP.ptr_ne_imm_lab(+v64: Word(64n), hptr: {Sd.Word.low(3n, 61n, v64) == Word.zero(3n) : Word(3n)}, +id: U32) ->
  {v64 != Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab()) : Word(64n)}:
  heq =>
    Vp.VP.imm_lab_ne_ptr(Lo.Lower.w64(id))(
      Equal.trans(Word(3n),
        Sd.Word.low(3n, 61n, Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab())),
        Sd.Word.low(3n, 61n, v64),
        Word.zero(3n),
        Equal.cong(Word(64n), Word(3n), w => Sd.Word.low(3n, 61n, w),
          Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab()), v64,
          Equal.sym(Word(64n), v64, Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab()), heq)),
        hptr))

def LP.ptr_ne_imm_rfl(+v64: Word(64n), hptr: {Sd.Word.low(3n, 61n, v64) == Word.zero(3n) : Word(3n)}) ->
  {v64 != Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()) : Word(64n)}:
  heq =>
    Vp.VP.imm_spec_ne_ptr(Lo.Lower.w64(Vl.Val.spec.rfl()))(
      Equal.trans(Word(3n),
        Sd.Word.low(3n, 61n, Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec())),
        Sd.Word.low(3n, 61n, v64),
        Word.zero(3n),
        Equal.cong(Word(64n), Word(3n), w => Sd.Word.low(3n, 61n, w),
          Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()), v64,
          Equal.sym(Word(64n), v64, Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()), heq)),
        hptr))

def LP.val_rel_tup_ne_rfl(+labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, +v64: Word(64n),
  +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  rel: LP.ValRel(labs, mem, v64, Bk.Term.Tup{q, a, b})) ->
  {v64 != Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()) : Word(64n)}:
  (_, (_, (hptr, _))) = rel
  LP.ptr_ne_imm_rfl(v64, hptr)

def LP.val_rel_tup_ne_lab(+labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, +v64: Word(64n),
  +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  rel: LP.ValRel(labs, mem, v64, Bk.Term.Tup{q, a, b}), +id: U32) ->
  {v64 != Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab()) : Word(64n)}:
  (_, (_, (hptr, _))) = rel
  LP.ptr_ne_imm_lab(v64, hptr, id)

# ==============================================================================
# 3. Label Table Soundness (`Lower.seed_labs()` & `Lower.build_labs`)
# ==============================================================================

def LP.name.halt() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(72), Sd.Byte.from_u32(97), Sd.Byte.from_u32(108), Sd.Byte.from_u32(116)]

def LP.name.do() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(68), Sd.Byte.from_u32(111)]

def LP.seed_unit() -> {Lo.Lower.lookup_name(Lo.Lower.seed_labs(), Pg.Program.name.unit()) == Some{0} : Maybe<&2, U32>}:
  {==}

def LP.seed_false() -> {Lo.Lower.lookup_name(Lo.Lower.seed_labs(), Pg.Program.name.false()) == Some{1} : Maybe<&2, U32>}:
  {==}

def LP.seed_true() -> {Lo.Lower.lookup_name(Lo.Lower.seed_labs(), Pg.Program.name.true()) == Some{2} : Maybe<&2, U32>}:
  {==}

def LP.seed_nil() -> {Lo.Lower.lookup_name(Lo.Lower.seed_labs(), Pg.Program.name.nil()) == Some{3} : Maybe<&2, U32>}:
  {==}

def LP.seed_con() -> {Lo.Lower.lookup_name(Lo.Lower.seed_labs(), Pg.Program.name.con()) == Some{4} : Maybe<&2, U32>}:
  {==}

def LP.seed_wnil() -> {Lo.Lower.lookup_name(Lo.Lower.seed_labs(), Pg.Program.name.wnil()) == Some{5} : Maybe<&2, U32>}:
  {==}

def LP.seed_wcon() -> {Lo.Lower.lookup_name(Lo.Lower.seed_labs(), Pg.Program.name.wcon()) == Some{6} : Maybe<&2, U32>}:
  {==}

def LP.seed_halt() -> {Lo.Lower.lookup_name(Lo.Lower.seed_labs(), LP.name.halt()) == Some{7} : Maybe<&2, U32>}:
  {==}

def LP.seed_do() -> {Lo.Lower.lookup_name(Lo.Lower.seed_labs(), LP.name.do()) == Some{8} : Maybe<&2, U32>}:
  {==}

def LP.seed_q0() -> {Lo.Lower.lookup_name(Lo.Lower.seed_labs(), El.Quan.name(Bk.Quan.Q0{})) == Some{9} : Maybe<&2, U32>}:
  {==}

def LP.seed_q1() -> {Lo.Lower.lookup_name(Lo.Lower.seed_labs(), El.Quan.name(Bk.Quan.Q1{})) == Some{10} : Maybe<&2, U32>}:
  {==}

def LP.seed_q2() -> {Lo.Lower.lookup_name(Lo.Lower.seed_labs(), El.Quan.name(Bk.Quan.Q2{})) == Some{11} : Maybe<&2, U32>}:
  {==}

def LP.quan_lab(q: Bk.Quan) -> U32:
  match q:
    case Bk.Quan.Q0{}: Lo.Lower.lab.q0()
    case Bk.Quan.Q1{}: Lo.Lower.lab.q1()
    case Bk.Quan.Q2{}: Lo.Lower.lab.q2()

def LP.seed_quan(q: Bk.Quan) ->
  {Lo.Lower.lookup_name(Lo.Lower.seed_labs(), El.Quan.name(q)) == Some{LP.quan_lab(q)} : Maybe<&2, U32>}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{}: {==}

# Interning any label preserves every existing lookup in the label table!
def LP.intern_lab_preserves.go(
  +k: List<&2, Word(8n)>,
  +nxt: U32,
  +tbl: List<&2, Lo.NameEntry>,
  +target: List<&2, Word(8n)>,
  +id: U32,
  ht: {Lo.Lower.lookup_name(tbl, target) == Some{id} : Maybe<&2, U32>},
  found: Maybe<&2, U32>,
  hf: {Lo.Lower.lookup_name(tbl, k) == found : Maybe<&2, U32>},
  eq_kt: Bool,
  heq: {Sd.Name.is_eq(k, target) == eq_kt : Bool}
) ->
  {Lo.Lower.lookup_name(Lo.Lower.lab_acc_tbl(Lo.Lower.intern_lab.if(found, k, Lo.LabAcc{nxt, tbl})), target)
    == Some{id} : Maybe<&2, U32>}:
  match found eq_kt:
    case Some{_} _:
      ht
    case None{} False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, target), False{}, heq) :
        {Lo.Lower.lookup_name.if(_, nxt, Lo.Lower.lookup_name(tbl, target)) == Some{id} : Maybe<&2, U32>}
      ht
    case None{} True{}:
      +keqt = LP.name_eq_implies(k, target, heq)
      +hnone_some = Equal.trans(Maybe<&2, U32>, None{}, Lo.Lower.lookup_name(tbl, k), Some{id},
        Equal.sym(Maybe<&2, U32>, Lo.Lower.lookup_name(tbl, k), None{}, hf),
        (%Equal.sym(List<&2, Word(8n)>, k, target, keqt) : {Lo.Lower.lookup_name(tbl, _) == Some{id} : Maybe<&2, U32>}; ht))
      LP.none_ne_some(U32,
        {Lo.Lower.lookup_name.if(Sd.Name.is_eq(k, target), nxt, Lo.Lower.lookup_name(tbl, target)) == Some{id} : Maybe<&2, U32>},
        id, hnone_some)

def LP.intern_lab_preserves(
  +k: List<&2, Word(8n)>,
  acc: Lo.LabAcc,
  +target: List<&2, Word(8n)>,
  +id: U32,
  ht: {Lo.Lower.lookup_name(Lo.Lower.lab_acc_tbl(acc), target) == Some{id} : Maybe<&2, U32>}
) ->
  {Lo.Lower.lookup_name(Lo.Lower.lab_acc_tbl(Lo.Lower.intern_lab(k, acc)), target) == Some{id} : Maybe<&2, U32>}:
  match acc:
    case Lo.LabAcc{+nxt, +tbl}:
      LP.intern_lab_preserves.go(k, nxt, tbl, target, id, ht,
        Lo.Lower.lookup_name(tbl, k), {==}, Sd.Name.is_eq(k, target), {==})

def LP.scan_term_preserves(
  t: Bk.Term,
  +acc: Lo.LabAcc,
  +target: List<&2, Word(8n)>,
  +id: U32,
  ht: {Lo.Lower.lookup_name(Lo.Lower.lab_acc_tbl(acc), target) == Some{id} : Maybe<&2, U32>}
) ->
  {Lo.Lower.lookup_name(Lo.Lower.lab_acc_tbl(Lo.Lower.scan_term(t, acc)), target) == Some{id} : Maybe<&2, U32>}:
  match t:
    case Bk.Term.Lab{k}:
      LP.intern_lab_preserves(k, acc, target, id, ht)
    case Bk.Term.Mat{+k, +h, m}:
      LP.scan_term_preserves(m, Lo.Lower.scan_term(h, Lo.Lower.intern_lab(k, acc)), target, id,
        LP.scan_term_preserves(h, Lo.Lower.intern_lab(k, acc), target, id,
          LP.intern_lab_preserves(k, acc, target, id, ht)))
    case Bk.Term.Ann{x, _}:
      LP.scan_term_preserves(x, acc, target, id, ht)
    case Bk.Term.Let{_, +v, f}:
      LP.scan_term_preserves(f, Lo.Lower.scan_term(v, acc), target, id,
        LP.scan_term_preserves(v, acc, target, id, ht))
    case Bk.Term.Lam{_, f}:
      LP.scan_term_preserves(f, acc, target, id, ht)
    case Bk.Term.App{_, +f, x}:
      LP.scan_term_preserves(x, Lo.Lower.scan_term(f, acc), target, id,
        LP.scan_term_preserves(f, acc, target, id, ht))
    case Bk.Term.Tup{_, +a, b}:
      LP.scan_term_preserves(b, Lo.Lower.scan_term(a, acc), target, id,
        LP.scan_term_preserves(a, acc, target, id, ht))
    case Bk.Term.Prj{h}:
      LP.scan_term_preserves(h, acc, target, id, ht)
    case Bk.Term.Rwt{+e, _, f}:
      LP.scan_term_preserves(f, Lo.Lower.scan_term(e, acc), target, id,
        LP.scan_term_preserves(e, acc, target, id, ht))
    case Bk.Term.Min{+a, b}:
      LP.scan_term_preserves(b, Lo.Lower.scan_term(a, acc), target, id,
        LP.scan_term_preserves(a, acc, target, id, ht))
    case Bk.Term.Var{_}: ht
    case Bk.Term.Ref{_}: ht
    case Bk.Term.Typ{_}: ht
    case Bk.Term.All{_, _, _}: ht
    case Bk.Term.Sig{_, _, _}: ht
    case Bk.Term.Enu{_}: ht
    case Bk.Term.Efq{}: ht
    case Bk.Term.Eql{_, _, _}: ht
    case Bk.Term.Rfl{}: ht

def LP.scan_defs_preserves(
  ds: List<&2, Bk.Def>,
  +acc: Lo.LabAcc,
  +target: List<&2, Word(8n)>,
  +id: U32,
  ht: {Lo.Lower.lookup_name(Lo.Lower.lab_acc_tbl(acc), target) == Some{id} : Maybe<&2, U32>}
) ->
  {Lo.Lower.lookup_name(Lo.Lower.lab_acc_tbl(Lo.Lower.scan_defs(ds, acc)), target) == Some{id} : Maybe<&2, U32>}:
  match ds:
    case Nil{}:
      ht
    case Con{Bk.Def{_, _, +v, _}, rest}:
      LP.scan_defs_preserves(rest, Lo.Lower.scan_term(v, acc), target, id,
        LP.scan_term_preserves(v, acc, target, id, ht))

# For EVERY book `ds`, `Lower.build_labs(ds)` preserves EVERY reserved seed ID!
def LP.build_labs_preserves(
  ds: List<&2, Bk.Def>,
  +target: List<&2, Word(8n)>,
  +id: U32,
  ht: {Lo.Lower.lookup_name(Lo.Lower.seed_labs(), target) == Some{id} : Maybe<&2, U32>}
) ->
  {Lo.Lower.lookup_name(Lo.Lower.build_labs(ds), target) == Some{id} : Maybe<&2, U32>}:
  LP.scan_defs_preserves(ds, Lo.LabAcc{Lo.Lower.lab.user_base(), Lo.Lower.seed_labs()}, target, id, ht)

def LP.build_labs_quan(ds: List<&2, Bk.Def>, +q: Bk.Quan) ->
  {Lo.Lower.lookup_name(Lo.Lower.build_labs(ds), El.Quan.name(q)) == Some{LP.quan_lab(q)} : Maybe<&2, U32>}:
  LP.build_labs_preserves(ds, El.Quan.name(q), LP.quan_lab(q), LP.seed_quan(q))

# Boolean & Data invariants on a label table `labs` guaranteeing that
# Q0/Q1/Q2 map to 9/10/11 and no non-quantity label maps to 9/10/11.
def LP.LabsHasQuan(+labs: List<&2, Lo.NameEntry>) -> Data:
  LP.And2({Lo.Lower.lookup_name(labs, El.Quan.name(Bk.Quan.Q0{})) == Some{Lo.Lower.lab.q0()} : Maybe<&2, U32>},
  LP.And2({Lo.Lower.lookup_name(labs, El.Quan.name(Bk.Quan.Q1{})) == Some{Lo.Lower.lab.q1()} : Maybe<&2, U32>},
          {Lo.Lower.lookup_name(labs, El.Quan.name(Bk.Quan.Q2{})) == Some{Lo.Lower.lab.q2()} : Maybe<&2, U32>}))

def LP.labs_has_quan_get(+labs: List<&2, Lo.NameEntry>, hq: LP.LabsHasQuan(labs), q: Bk.Quan) ->
  {Lo.Lower.lookup_name(labs, El.Quan.name(q)) == Some{LP.quan_lab(q)} : Maybe<&2, U32>}:
  (h0, (h1, h2)) = hq
  match q:
    case Bk.Quan.Q0{}: h0
    case Bk.Quan.Q1{}: h1
    case Bk.Quan.Q2{}: h2

def LP.entry_quan_ok(+nm: List<&2, Word(8n)>, +id: U32) -> Bool:
  (Bool.not(U32.is_eq(id, 9))  || Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q0{}))) &&
  (Bool.not(U32.is_eq(id, 10)) || Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q1{}))) &&
  (Bool.not(U32.is_eq(id, 11)) || Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q2{})))

def LP.labs_quan_ok(labs: List<&2, Lo.NameEntry>) -> Bool:
  match labs:
    case Nil{}:
      True{}
    case Con{Lo.NameEntry{nm, id}, rest}:
      LP.entry_quan_ok(nm, id) && LP.labs_quan_ok(rest)

def LP.entry_quan_ok_implies.q(
  +nm: List<&2, Word(8n)>,
  +id: U32,
  h0: {Bool.or(Bool.not(U32.is_eq(id, 9)), Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q0{}))) == True{} : Bool},
  h1: {Bool.or(Bool.not(U32.is_eq(id, 10)), Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q1{}))) == True{} : Bool},
  h2: {Bool.or(Bool.not(U32.is_eq(id, 11)), Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q2{}))) == True{} : Bool},
  q: Bk.Quan,
  hid: {id == LP.quan_lab(q) : U32}
) -> {Sd.Name.is_eq(nm, El.Quan.name(q)) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      Equal.trans(Bool, Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q0{})),
        Bool.or(Bool.not(U32.is_eq(id, 9)), Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q0{}))), True{},
        Equal.cong(U32, Bool, u => Bool.or(Bool.not(U32.is_eq(u, 9)), Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q0{}))),
          9, id, Equal.sym(U32, id, 9, hid)), h0)
    case Bk.Quan.Q1{}:
      Equal.trans(Bool, Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q1{})),
        Bool.or(Bool.not(U32.is_eq(id, 10)), Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q1{}))), True{},
        Equal.cong(U32, Bool, u => Bool.or(Bool.not(U32.is_eq(u, 10)), Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q1{}))),
          10, id, Equal.sym(U32, id, 10, hid)), h1)
    case Bk.Quan.Q2{}:
      Equal.trans(Bool, Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q2{})),
        Bool.or(Bool.not(U32.is_eq(id, 11)), Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q2{}))), True{},
        Equal.cong(U32, Bool, u => Bool.or(Bool.not(U32.is_eq(u, 11)), Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q2{}))),
          11, id, Equal.sym(U32, id, 11, hid)), h2)

def LP.entry_quan_ok_implies(
  +nm: List<&2, Word(8n)>,
  +id: U32,
  +hok: {LP.entry_quan_ok(nm, id) == True{} : Bool},
  q: Bk.Quan,
  hid: {id == LP.quan_lab(q) : U32}
) -> {Sd.Name.is_eq(nm, El.Quan.name(q)) == True{} : Bool}:
  +h01 = LP.bool_and_eq_true_l(
    (Bool.not(U32.is_eq(id, 9)) || Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q0{}))) &&
    (Bool.not(U32.is_eq(id, 10)) || Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q1{}))),
    Bool.not(U32.is_eq(id, 11)) || Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q2{})), hok)
  +h0 = LP.bool_and_eq_true_l(
    Bool.not(U32.is_eq(id, 9)) || Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q0{})),
    Bool.not(U32.is_eq(id, 10)) || Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q1{})), h01)
  +h1 = LP.bool_and_eq_true_r(
    Bool.not(U32.is_eq(id, 9)) || Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q0{})),
    Bool.not(U32.is_eq(id, 10)) || Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q1{})), h01)
  +h2 = LP.bool_and_eq_true_r(
    (Bool.not(U32.is_eq(id, 9)) || Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q0{}))) &&
    (Bool.not(U32.is_eq(id, 10)) || Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q1{}))),
    Bool.not(U32.is_eq(id, 11)) || Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q2{})), hok)
  LP.entry_quan_ok_implies.q(nm, id, h0, h1, h2, q, hid)

def LP.labs_quan_ok_implies.step(
  +nm: List<&2, Word(8n)>,
  +cid: U32,
  +rest: List<&2, Lo.NameEntry>,
  +k: List<&2, Word(8n)>,
  +id: U32,
  +q: Bk.Quan,
  hok_e: {LP.entry_quan_ok(nm, cid) == True{} : Bool},
  hit: Bool,
  hhit: {Sd.Name.is_eq(nm, k) == hit : Bool},
  hlook: {Lo.Lower.lookup_name.if(hit, cid, Lo.Lower.lookup_name(rest, k)) == Some{id} : Maybe<&2, U32>},
  hid: {id == LP.quan_lab(q) : U32},
  ih: {Lo.Lower.lookup_name(rest, k) == Some{id} : Maybe<&2, U32>} ->
      {Sd.Name.is_eq(k, El.Quan.name(q)) == True{} : Bool}
) -> {Sd.Name.is_eq(k, El.Quan.name(q)) == True{} : Bool}:
  match hit:
    case True{}:
      +cid_eq = Equal.trans(U32, cid, id, LP.quan_lab(q), LP.some_inj(U32, cid, id, hlook), hid)
      +hnm_q = LP.entry_quan_ok_implies(nm, cid, hok_e, q, cid_eq)
      +nm_eq_k = LP.name_eq_implies(nm, k, hhit)
      %nm_eq_k : {Sd.Name.is_eq(_, El.Quan.name(q)) == True{} : Bool}
      hnm_q
    case False{}:
      ih(hlook)

def LP.labs_quan_ok_implies(
  labs: List<&2, Lo.NameEntry>,
  +k: List<&2, Word(8n)>,
  +id: U32,
  +q: Bk.Quan,
  +hok: {LP.labs_quan_ok(labs) == True{} : Bool},
  hlook: {Lo.Lower.lookup_name(labs, k) == Some{id} : Maybe<&2, U32>},
  +hid: {id == LP.quan_lab(q) : U32}
) -> {Sd.Name.is_eq(k, El.Quan.name(q)) == True{} : Bool}:
  match labs:
    case Nil{}:
      LP.none_ne_some(U32, {Sd.Name.is_eq(k, El.Quan.name(q)) == True{} : Bool}, id, hlook)
    case Con{Lo.NameEntry{+nm, +cid}, +rest}:
      +he = LP.bool_and_eq_true_l(LP.entry_quan_ok(nm, cid), LP.labs_quan_ok(rest), hok)
      +hr = LP.bool_and_eq_true_r(LP.entry_quan_ok(nm, cid), LP.labs_quan_ok(rest), hok)
      LP.labs_quan_ok_implies.step(nm, cid, rest, k, id, q, he, Sd.Name.is_eq(nm, k), {==}, hlook, hid,
        hl2 => LP.labs_quan_ok_implies(rest, k, id, q, hr, hl2, hid))

# `Lower.seed_labs()` satisfies both `LP.LabsHasQuan` and `LP.labs_quan_ok`!
def LP.seed_labs_has_quan() -> LP.LabsHasQuan(Lo.Lower.seed_labs()):
  (LP.seed_q0(), (LP.seed_q1(), LP.seed_q2()))

def LP.seed_labs_quan_ok() -> {LP.labs_quan_ok(Lo.Lower.seed_labs()) == True{} : Bool}:
  {==}

def LP.build_labs_has_quan(+ds: List<&2, Bk.Def>) -> LP.LabsHasQuan(Lo.Lower.build_labs(ds)):
  (LP.build_labs_quan(ds, Bk.Quan.Q0{}), (LP.build_labs_quan(ds, Bk.Quan.Q1{}), LP.build_labs_quan(ds, Bk.Quan.Q2{})))

# ==============================================================================
# 4. Quantity Liveness & Meet Soundness (`LP.min_sound`)
# ==============================================================================

def LP.is_live_eq(q: Bk.Quan) -> {Lo.Lower.is_live(q) == El.Quan.live(q) : Bool}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{}: {==}

def LP.lives_as_eq(p: Bk.Quan, q: Bk.Quan) ->
  {Lo.Lower.lives_as(p, q) == El.Quan.lives_as(p, q) : Bool}:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q0{} Bk.Quan.Q2{}: {==}
    case Bk.Quan.Q1{} Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}: {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q2{} Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}: {==}

def LP.quan_word(q: Bk.Quan) -> Word(64n):
  Vl.Val.pack_imm(Lo.Lower.w64(LP.quan_lab(q)), Vl.Val.tag.lab())

def LP.quan_read_name(q: Bk.Quan) -> {El.Quan.read(El.Quan.name(q)) == Some{q} : Maybe<Bk.Quan>}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{}: {==}

def LP.eval_meet_quan(p: Bk.Quan, q: Bk.Quan) ->
  {El.Eval.meet(Bk.Term.Lab{El.Quan.name(p)}, Bk.Term.Lab{El.Quan.name(q)})
    == Some{Bk.Term.Lab{El.Quan.name(El.Quan.min(p, q))}} : Maybe<Bk.Term>}:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q0{} Bk.Quan.Q2{}: {==}
    case Bk.Quan.Q1{} Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}: {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q2{} Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}: {==}

def LP.is_quan_word_true(q: Bk.Quan) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.or{},
    Sm.Sem.eval_op(Ir.Bir.Op.eq{}, LP.quan_word(q), LP.quan_word(Bk.Quan.Q0{})),
    Sm.Sem.eval_op(Ir.Bir.Op.or{},
      Sm.Sem.eval_op(Ir.Bir.Op.eq{}, LP.quan_word(q), LP.quan_word(Bk.Quan.Q1{})),
      Sm.Sem.eval_op(Ir.Bir.Op.eq{}, LP.quan_word(q), LP.quan_word(Bk.Quan.Q2{}))))
    == Ir.Bir.u64(1, 0) : Word(64n)}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{}: {==}

# `Lower.is_quan_expr(r)` evaluates to 1 for all 3 quantity words (Q0, Q1, Q2)
def LP.is_quan_expr_true(
  +r: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +q: Bk.Quan,
  hr: {Sm.Sem.reg_get(regs, r) == LP.quan_word(q) : Word(64n)}
) -> {Sm.Sem.eval_expr(Lo.Lower.is_quan_expr(r), regs, mem) == Ir.Bir.u64(1, 0) : Word(64n)}:
  %Equal.sym(Word(64n), Sm.Sem.reg_get(regs, r), LP.quan_word(q), hr) :
    {Sm.Sem.eval_op(Ir.Bir.Op.or{},
      Sm.Sem.eval_op(Ir.Bir.Op.eq{}, _, LP.quan_word(Bk.Quan.Q0{})),
      Sm.Sem.eval_op(Ir.Bir.Op.or{},
        Sm.Sem.eval_op(Ir.Bir.Op.eq{}, _, LP.quan_word(Bk.Quan.Q1{})),
        Sm.Sem.eval_op(Ir.Bir.Op.eq{}, _, LP.quan_word(Bk.Quan.Q2{}))))
      == Ir.Bir.u64(1, 0) : Word(64n)}
  LP.is_quan_word_true(q)

# `Lower.is_quan_expr(r)` evaluates to 0 for any word unequal to Q0, Q1, and Q2
def LP.is_quan_expr_false(
  +r: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  ne0: {Sm.Sem.reg_get(regs, r) != LP.quan_word(Bk.Quan.Q0{}) : Word(64n)},
  ne1: {Sm.Sem.reg_get(regs, r) != LP.quan_word(Bk.Quan.Q1{}) : Word(64n)},
  ne2: {Sm.Sem.reg_get(regs, r) != LP.quan_word(Bk.Quan.Q2{}) : Word(64n)}
) -> {Sm.Sem.eval_expr(Lo.Lower.is_quan_expr(r), regs, mem) == Word.zero(64n) : Word(64n)}:
  +v = Sm.Sem.reg_get(regs, r)
  +f0 = LP.word_cmp_ne_false(64n, v, LP.quan_word(Bk.Quan.Q0{}), ne0)
  +f1 = LP.word_cmp_ne_false(64n, v, LP.quan_word(Bk.Quan.Q1{}), ne1)
  +f2 = LP.word_cmp_ne_false(64n, v, LP.quan_word(Bk.Quan.Q2{}), ne2)
  %Equal.sym(Bool, Cmp.is_eq(Word.cmp(64n, v, LP.quan_word(Bk.Quan.Q0{}))), False{}, f0) :
    {Word.or(64n, Sm.Sem.w64_bool(_),
      Word.or(64n, Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, v, LP.quan_word(Bk.Quan.Q1{})))),
        Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, v, LP.quan_word(Bk.Quan.Q2{}))))))
      == Word.zero(64n) : Word(64n)}
  %Equal.sym(Bool, Cmp.is_eq(Word.cmp(64n, v, LP.quan_word(Bk.Quan.Q1{}))), False{}, f1) :
    {Word.or(64n, Word.zero(64n),
      Word.or(64n, Sm.Sem.w64_bool(_),
        Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, v, LP.quan_word(Bk.Quan.Q2{}))))))
      == Word.zero(64n) : Word(64n)}
  %Equal.sym(Bool, Cmp.is_eq(Word.cmp(64n, v, LP.quan_word(Bk.Quan.Q2{}))), False{}, f2) :
    {Word.or(64n, Word.zero(64n), Word.or(64n, Word.zero(64n), Sm.Sem.w64_bool(_)))
      == Word.zero(64n) : Word(64n)}
  {==}

def LP.lower_out_stmt(o: Lo.LowerOut) -> Ir.Bir.Stmt:
  match o:
    case Lo.LowerOut{_, s, _, _, _}:
      s

def LP.min_sound_quan.pick(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +f: Nat,
  +ra: Nat,
  +rb: Nat,
  +dst: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  p: Bk.Quan,
  q: Bk.Quan,
  ha: {Sm.Sem.reg_get(regs, ra) == LP.quan_word(p) : Word(64n)},
  hb: {Sm.Sem.reg_get(regs, rb) == LP.quan_word(q) : Word(64n)}
) ->
  {Sm.Sem.exec(~on_call, 1n+f,
    Sm.Sem.exec.if(Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, LP.quan_word(p), LP.quan_word(q))))),
      Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{ra}}, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rb}}), regs, mem)
    == Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, LP.quan_word(El.Quan.min(p, q))), mem} : Sm.Bir.Step}:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      Equal.cong(Word(64n), Sm.Bir.Step, v => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, v), mem},
        Sm.Sem.reg_get(regs, rb), LP.quan_word(Bk.Quan.Q0{}), hb)
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      Equal.cong(Word(64n), Sm.Bir.Step, v => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, v), mem},
        Sm.Sem.reg_get(regs, ra), LP.quan_word(Bk.Quan.Q0{}), ha)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      Equal.cong(Word(64n), Sm.Bir.Step, v => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, v), mem},
        Sm.Sem.reg_get(regs, ra), LP.quan_word(Bk.Quan.Q0{}), ha)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      Equal.cong(Word(64n), Sm.Bir.Step, v => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, v), mem},
        Sm.Sem.reg_get(regs, rb), LP.quan_word(Bk.Quan.Q0{}), hb)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      Equal.cong(Word(64n), Sm.Bir.Step, v => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, v), mem},
        Sm.Sem.reg_get(regs, rb), LP.quan_word(Bk.Quan.Q1{}), hb)
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      Equal.cong(Word(64n), Sm.Bir.Step, v => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, v), mem},
        Sm.Sem.reg_get(regs, ra), LP.quan_word(Bk.Quan.Q1{}), ha)
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      Equal.cong(Word(64n), Sm.Bir.Step, v => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, v), mem},
        Sm.Sem.reg_get(regs, rb), LP.quan_word(Bk.Quan.Q0{}), hb)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      Equal.cong(Word(64n), Sm.Bir.Step, v => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, v), mem},
        Sm.Sem.reg_get(regs, rb), LP.quan_word(Bk.Quan.Q1{}), hb)
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      Equal.cong(Word(64n), Sm.Bir.Step, v => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, v), mem},
        Sm.Sem.reg_get(regs, rb), LP.quan_word(Bk.Quan.Q2{}), hb)

# Exact quantity meet for all 9 (p, q) pairs of Q0/Q1/Q2
def LP.min_sound_quan(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +f: Nat,
  +ra: Nat,
  +rb: Nat,
  +dst: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +p: Bk.Quan,
  +q: Bk.Quan,
  ha: {Sm.Sem.reg_get(regs, ra) == LP.quan_word(p) : Word(64n)},
  hb: {Sm.Sem.reg_get(regs, rb) == LP.quan_word(q) : Word(64n)}
) ->
  {Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem)
    == Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, LP.quan_word(El.Quan.min(p, q))), mem} : Sm.Bir.Step}:
  LP.dup_eq(Word(64n), Sm.Sem.reg_get(regs, ra), LP.quan_word(p), ha,
    {Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem)
      == Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, LP.quan_word(El.Quan.min(p, q))), mem} : Sm.Bir.Step})(
    ha0 => ha12 =>
    LP.dup_eq(Word(64n), Sm.Sem.reg_get(regs, rb), LP.quan_word(q), hb,
      {Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem)
        == Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, LP.quan_word(El.Quan.min(p, q))), mem} : Sm.Bir.Step})(
      hb0 => hb12 =>
      +hqa = LP.is_quan_expr_true(ra, regs, mem, p, ha0)
      +hqb = LP.is_quan_expr_true(rb, regs, mem, q, hb0)
      +hboth = Equal.trans(Bool,
        Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.eval_expr(Lo.Lower.is_quan_expr(ra), regs, mem), Sm.Sem.eval_expr(Lo.Lower.is_quan_expr(rb), regs, mem))),
        Sm.Sem.is_nonzero(Word.and(64n, Ir.Bir.u64(1, 0), Ir.Bir.u64(1, 0))),
        True{},
        (%Equal.sym(Word(64n), Sm.Sem.eval_expr(Lo.Lower.is_quan_expr(ra), regs, mem), Ir.Bir.u64(1, 0), hqa) :
          {Sm.Sem.is_nonzero(Word.and(64n, _, Sm.Sem.eval_expr(Lo.Lower.is_quan_expr(rb), regs, mem)))
            == Sm.Sem.is_nonzero(Word.and(64n, Ir.Bir.u64(1, 0), Ir.Bir.u64(1, 0))) : Bool};
         %Equal.sym(Word(64n), Sm.Sem.eval_expr(Lo.Lower.is_quan_expr(rb), regs, mem), Ir.Bir.u64(1, 0), hqb) :
          {Sm.Sem.is_nonzero(Word.and(64n, Ir.Bir.u64(1, 0), _))
            == Sm.Sem.is_nonzero(Word.and(64n, Ir.Bir.u64(1, 0), Ir.Bir.u64(1, 0))) : Bool};
         {==}),
        {==})
      +pick = {Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{ra}, Ir.Bir.Expr.get{rb}},
        Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{ra}},
        Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rb}}
      } : Ir.Bir.Stmt}
      +step1 = LP.sem_exec_if_true(~on_call, 2n+f,
        Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Lo.Lower.is_quan_expr(ra), Lo.Lower.is_quan_expr(rb)},
        pick, Ir.Bir.Stmt.halt{2}, regs, mem, hboth)
      Equal.trans(Sm.Bir.Step,
        Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem),
        Sm.Sem.exec(~on_call, 2n+f, pick, regs, mem),
        Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, LP.quan_word(El.Quan.min(p, q))), mem},
        step1,
        LP.dup_eq(Word(64n), Sm.Sem.reg_get(regs, ra), LP.quan_word(p), ha12,
          {Sm.Sem.exec(~on_call, 2n+f, pick, regs, mem)
            == Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, LP.quan_word(El.Quan.min(p, q))), mem} : Sm.Bir.Step})(
          ha1 => ha2 =>
          LP.dup_eq(Word(64n), Sm.Sem.reg_get(regs, rb), LP.quan_word(q), hb12,
            {Sm.Sem.exec(~on_call, 2n+f, pick, regs, mem)
              == Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, LP.quan_word(El.Quan.min(p, q))), mem} : Sm.Bir.Step})(
            hb1 => hb2 =>
            %Equal.sym(Word(64n), Sm.Sem.reg_get(regs, ra), LP.quan_word(p), ha1) :
              {Sm.Sem.exec(~on_call, 1n+f,
                Sm.Sem.exec.if(Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, _, Sm.Sem.reg_get(regs, rb))))),
                  Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{ra}}, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rb}}), regs, mem)
                == Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, LP.quan_word(El.Quan.min(p, q))), mem} : Sm.Bir.Step}
            %Equal.sym(Word(64n), Sm.Sem.reg_get(regs, rb), LP.quan_word(q), hb1) :
              {Sm.Sem.exec(~on_call, 1n+f,
                Sm.Sem.exec.if(Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, LP.quan_word(p), _)))),
                  Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{ra}}, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rb}}), regs, mem)
                == Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, LP.quan_word(El.Quan.min(p, q))), mem} : Sm.Bir.Step}
            LP.min_sound_quan.pick(~on_call, f, ra, rb, dst, regs, mem, p, q, ha2, hb2))))))

# `Lower.emit_min` halts with status 2 whenever left operand is not a quantity
def LP.min_sound_halt_l(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +f: Nat,
  +ra: Nat,
  +rb: Nat,
  +dst: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  ne0: {Sm.Sem.reg_get(regs, ra) != LP.quan_word(Bk.Quan.Q0{}) : Word(64n)},
  ne1: {Sm.Sem.reg_get(regs, ra) != LP.quan_word(Bk.Quan.Q1{}) : Word(64n)},
  ne2: {Sm.Sem.reg_get(regs, ra) != LP.quan_word(Bk.Quan.Q2{}) : Word(64n)}
) ->
  {Sm.Sem.exec(~on_call, 2n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem)
    == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}:
  +hfa = LP.is_quan_expr_false(ra, regs, mem, ne0, ne1, ne2)
  +hb = Sm.Sem.eval_expr(Lo.Lower.is_quan_expr(rb), regs, mem)
  +hzero = Equal.trans(Word(64n),
    Word.and(64n, Sm.Sem.eval_expr(Lo.Lower.is_quan_expr(ra), regs, mem), hb),
    Word.and(64n, Word.zero(64n), hb),
    Word.zero(64n),
    Equal.cong(Word(64n), Word(64n), w => Word.and(64n, w, hb),
      Sm.Sem.eval_expr(Lo.Lower.is_quan_expr(ra), regs, mem), Word.zero(64n), hfa),
    LP.word_and_zero_l(64n, hb))
  +hcond = Equal.trans(Bool,
    Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.eval_expr(Lo.Lower.is_quan_expr(ra), regs, mem), hb)),
    Sm.Sem.is_nonzero(Word.zero(64n)),
    False{},
    Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w),
      Word.and(64n, Sm.Sem.eval_expr(Lo.Lower.is_quan_expr(ra), regs, mem), hb), Word.zero(64n), hzero),
    {==})
  +pick = {Ir.Bir.Stmt.if{
    Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{ra}, Ir.Bir.Expr.get{rb}},
    Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{ra}},
    Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rb}}
  } : Ir.Bir.Stmt}
  LP.sem_exec_if_false(~on_call, 1n+f,
    Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Lo.Lower.is_quan_expr(ra), Lo.Lower.is_quan_expr(rb)},
    pick, Ir.Bir.Stmt.halt{2}, regs, mem, hcond)

# `Lower.emit_min` halts with status 2 whenever right operand is not a quantity
def LP.min_sound_halt_r(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +f: Nat,
  +ra: Nat,
  +rb: Nat,
  +dst: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  ne0: {Sm.Sem.reg_get(regs, rb) != LP.quan_word(Bk.Quan.Q0{}) : Word(64n)},
  ne1: {Sm.Sem.reg_get(regs, rb) != LP.quan_word(Bk.Quan.Q1{}) : Word(64n)},
  ne2: {Sm.Sem.reg_get(regs, rb) != LP.quan_word(Bk.Quan.Q2{}) : Word(64n)}
) ->
  {Sm.Sem.exec(~on_call, 2n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem)
    == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}:
  +hfb = LP.is_quan_expr_false(rb, regs, mem, ne0, ne1, ne2)
  +ha = Sm.Sem.eval_expr(Lo.Lower.is_quan_expr(ra), regs, mem)
  +hzero = Equal.trans(Word(64n),
    Word.and(64n, ha, Sm.Sem.eval_expr(Lo.Lower.is_quan_expr(rb), regs, mem)),
    Word.and(64n, ha, Word.zero(64n)),
    Word.zero(64n),
    Equal.cong(Word(64n), Word(64n), w => Word.and(64n, ha, w),
      Sm.Sem.eval_expr(Lo.Lower.is_quan_expr(rb), regs, mem), Word.zero(64n), hfb),
    Bp.BirP.word_and_zero(64n, ha))
  +hcond = Equal.trans(Bool,
    Sm.Sem.is_nonzero(Word.and(64n, ha, Sm.Sem.eval_expr(Lo.Lower.is_quan_expr(rb), regs, mem))),
    Sm.Sem.is_nonzero(Word.zero(64n)),
    False{},
    Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w),
      Word.and(64n, ha, Sm.Sem.eval_expr(Lo.Lower.is_quan_expr(rb), regs, mem)), Word.zero(64n), hzero),
    {==})
  +pick = {Ir.Bir.Stmt.if{
    Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{ra}, Ir.Bir.Expr.get{rb}},
    Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{ra}},
    Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rb}}
  } : Ir.Bir.Stmt}
  LP.sem_exec_if_false(~on_call, 1n+f,
    Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Lo.Lower.is_quan_expr(ra), Lo.Lower.is_quan_expr(rb)},
    pick, Ir.Bir.Stmt.halt{2}, regs, mem, hcond)

# Helper: relate `ValRel` for `Lab{k}` to `Quan.read(k)`
def LP.val_rel_lab_not_quan(
  +labs: List<&2, Lo.NameEntry>,
  +mem: List<&2, Word(8n)>,
  +v64: Word(64n),
  +k: List<&2, Word(8n)>,
  +hlok: {LP.labs_quan_ok(labs) == True{} : Bool},
  rel: LP.ValRel(labs, mem, v64, Bk.Term.Lab{k}),
  hnone: {El.Quan.read(k) == None{} : Maybe<Bk.Quan>},
  +q: Bk.Quan
) -> {v64 != LP.quan_word(q) : Word(64n)}:
  (+id, (hlook, hv)) = rel
  heq =>
    +hpack = Equal.trans(Word(64n),
      Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab()),
      v64,
      LP.quan_word(q),
      Equal.sym(Word(64n), v64, Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab()), hv),
      heq)
    +hid = LP.imm_lab_inj(id, LP.quan_lab(q), hpack)
    +hkeq = LP.labs_quan_ok_implies(labs, k, id, q, hlok, hlook, hid)
    +keq = LP.name_eq_implies(k, El.Quan.name(q), hkeq)
    +hsome = Equal.trans(Maybe<Bk.Quan>, None{}, El.Quan.read(k), Some{q},
      Equal.sym(Maybe<Bk.Quan>, El.Quan.read(k), None{}, hnone),
      (%Equal.sym(List<&2, Word(8n)>, k, El.Quan.name(q), keq) : {El.Quan.read(_) == Some{q} : Maybe<Bk.Quan>};
       LP.quan_read_name(q)))
    LP.none1_ne_some(Bk.Quan, Empty, q, hsome)

def LP.quan_read_some_name.go(
  +k: List<&2, Word(8n)>,
  q: Bk.Quan,
  b0: Bool, h0: {Sd.Name.is_eq(k, El.Quan.name(Bk.Quan.Q0{})) == b0 : Bool},
  b1: Bool, h1: {Sd.Name.is_eq(k, El.Quan.name(Bk.Quan.Q1{})) == b1 : Bool},
  b2: Bool, h2: {Sd.Name.is_eq(k, El.Quan.name(Bk.Quan.Q2{})) == b2 : Bool},
  hr: {El.Quan.read.if(b0, Bk.Quan.Q0{}, El.Quan.read.if(b1, Bk.Quan.Q1{}, El.Quan.read.if(b2, Bk.Quan.Q2{}, None{})))
    == Some{q} : Maybe<Bk.Quan>}
) -> {k == El.Quan.name(q) : List<&2, Word(8n)>}:
  match b0 b1 b2:
    case True{} _ _:
      +eqq = LP.some1_inj(Bk.Quan, Bk.Quan.Q0{}, q, hr)
      %eqq : {k == El.Quan.name(_) : List<&2, Word(8n)>}
      LP.name_eq_implies(k, El.Quan.name(Bk.Quan.Q0{}), h0)
    case False{} True{} _:
      +eqq = LP.some1_inj(Bk.Quan, Bk.Quan.Q1{}, q, hr)
      %eqq : {k == El.Quan.name(_) : List<&2, Word(8n)>}
      LP.name_eq_implies(k, El.Quan.name(Bk.Quan.Q1{}), h1)
    case False{} False{} True{}:
      +eqq = LP.some1_inj(Bk.Quan, Bk.Quan.Q2{}, q, hr)
      %eqq : {k == El.Quan.name(_) : List<&2, Word(8n)>}
      LP.name_eq_implies(k, El.Quan.name(Bk.Quan.Q2{}), h2)
    case False{} False{} False{}:
      LP.none1_ne_some(Bk.Quan, {k == El.Quan.name(q) : List<&2, Word(8n)>}, q, hr)

def LP.quan_read_some_name(+k: List<&2, Word(8n)>, q: Bk.Quan,
  h: {El.Quan.read(k) == Some{q} : Maybe<Bk.Quan>}) -> {k == El.Quan.name(q) : List<&2, Word(8n)>}:
  LP.quan_read_some_name.go(k, q,
    Sd.Name.is_eq(k, El.Quan.name(Bk.Quan.Q0{})), {==},
    Sd.Name.is_eq(k, El.Quan.name(Bk.Quan.Q1{})), {==},
    Sd.Name.is_eq(k, El.Quan.name(Bk.Quan.Q2{})), {==}, h)

def LP.val_rel_quan_word(
  +labs: List<&2, Lo.NameEntry>,
  +mem: List<&2, Word(8n)>,
  +v64: Word(64n),
  +k: List<&2, Word(8n)>,
  +q: Bk.Quan,
  hlq: {Lo.Lower.lookup_name(labs, El.Quan.name(q)) == Some{LP.quan_lab(q)} : Maybe<&2, U32>},
  hr: {El.Quan.read(k) == Some{q} : Maybe<Bk.Quan>},
  rel: LP.ValRel(labs, mem, v64, Bk.Term.Lab{k})
) -> {v64 == LP.quan_word(q) : Word(64n)}:
  (+id, (hlook, hv)) = rel
  +keq = LP.quan_read_some_name(k, q, hr)
  +hids = Equal.trans(Maybe<&2, U32>, Some{id}, Lo.Lower.lookup_name(labs, k), Some{LP.quan_lab(q)},
    Equal.sym(Maybe<&2, U32>, Lo.Lower.lookup_name(labs, k), Some{id}, hlook),
    (%Equal.sym(List<&2, Word(8n)>, k, El.Quan.name(q), keq) : {Lo.Lower.lookup_name(labs, _) == Some{LP.quan_lab(q)} : Maybe<&2, U32>};
     hlq))
  +hid = LP.some_inj(U32, id, LP.quan_lab(q), hids)
  Equal.trans(Word(64n), v64, Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab()), LP.quan_word(q),
    hv,
    Equal.cong(U32, Word(64n), u => Vl.Val.pack_imm(Lo.Lower.w64(u), Vl.Val.tag.lab()), id, LP.quan_lab(q), hid))

# Specification of `Lower.emit_min` outcome matching `El.Eval.meet(ta, tb)`
def LP.MinOutcome(
  +labs: List<&2, Lo.NameEntry>,
  +mem: List<&2, Word(8n)>,
  +dst: Nat,
  st: Sm.Bir.Step,
  m: Maybe<Bk.Term>
) -> Data:
  match m:
    case Some{res}:
      LP.Exists2(List<&2, Word(64n)>, regs2 =>
        LP.And2({st == Sm.Bir.Step.cont{regs2, mem} : Sm.Bir.Step},
                LP.ValRel(labs, mem, Sm.Sem.reg_get(regs2, dst), res)))
    case None{}:
      {st == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}

def LP.min_sound.labs(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +f: Nat,
  +labs: List<&2, Lo.NameEntry>,
  +ra: Nat,
  +rb: Nat,
  +dst: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +ka: List<&2, Word(8n)>,
  +kb: List<&2, Word(8n)>,
  +hq: LP.LabsHasQuan(labs),
  +hlok: {LP.labs_quan_ok(labs) == True{} : Bool},
  +rela: LP.ValRel(labs, mem, Sm.Sem.reg_get(regs, ra), Bk.Term.Lab{ka}),
  +relb: LP.ValRel(labs, mem, Sm.Sem.reg_get(regs, rb), Bk.Term.Lab{kb}),
  qa: Maybe<Bk.Quan>,
  hqa: {El.Quan.read(ka) == qa : Maybe<Bk.Quan>},
  qb: Maybe<Bk.Quan>,
  hqb: {El.Quan.read(kb) == qb : Maybe<Bk.Quan>}
) -> LP.MinOutcome(labs, mem, dst, Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem), El.Eval.meet.of(qa, qb)):
  match qa qb:
    case Some{+p} Some{+q}:
      +hva = LP.val_rel_quan_word(labs, mem, Sm.Sem.reg_get(regs, ra), ka, p, LP.labs_has_quan_get(labs, hq, p), hqa, rela)
      +hvb = LP.val_rel_quan_word(labs, mem, Sm.Sem.reg_get(regs, rb), kb, q, LP.labs_has_quan_get(labs, hq, q), hqb, relb)
      +hex = LP.min_sound_quan(~on_call, f, ra, rb, dst, regs, mem, p, q, hva, hvb)
      +rs2 = Sm.Sem.reg_set(regs, dst, LP.quan_word(El.Quan.min(p, q)))
      +hget = Bp.BirP.reg_get_set_same(regs, dst, LP.quan_word(El.Quan.min(p, q)))
      (rs2, (hex, (LP.quan_lab(El.Quan.min(p, q)), (LP.labs_has_quan_get(labs, hq, El.Quan.min(p, q)), hget))))
    case None{} _:
      LP.dup_eq3(Maybe<Bk.Quan>, El.Quan.read(ka), None{}, hqa,
        {Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step})(
        h0 => h1 => h2 =>
          LP.min_sound_halt_l(~on_call, 1n+f, ra, rb, dst, regs, mem,
            LP.val_rel_lab_not_quan(labs, mem, Sm.Sem.reg_get(regs, ra), ka, hlok, rela, h0, Bk.Quan.Q0{}),
            LP.val_rel_lab_not_quan(labs, mem, Sm.Sem.reg_get(regs, ra), ka, hlok, rela, h1, Bk.Quan.Q1{}),
            LP.val_rel_lab_not_quan(labs, mem, Sm.Sem.reg_get(regs, ra), ka, hlok, rela, h2, Bk.Quan.Q2{})))
    case Some{_} None{}:
      LP.dup_eq3(Maybe<Bk.Quan>, El.Quan.read(kb), None{}, hqb,
        {Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step})(
        h0 => h1 => h2 =>
          LP.min_sound_halt_r(~on_call, 1n+f, ra, rb, dst, regs, mem,
            LP.val_rel_lab_not_quan(labs, mem, Sm.Sem.reg_get(regs, rb), kb, hlok, relb, h0, Bk.Quan.Q0{}),
            LP.val_rel_lab_not_quan(labs, mem, Sm.Sem.reg_get(regs, rb), kb, hlok, relb, h1, Bk.Quan.Q1{}),
            LP.val_rel_lab_not_quan(labs, mem, Sm.Sem.reg_get(regs, rb), kb, hlok, relb, h2, Bk.Quan.Q2{})))

def LP.min_sound.lab_r(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +f: Nat,
  +labs: List<&2, Lo.NameEntry>,
  +ra: Nat,
  +rb: Nat,
  +dst: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +ka: List<&2, Word(8n)>,
  tb: Bk.Term,
  +hq: LP.LabsHasQuan(labs),
  +hlok: {LP.labs_quan_ok(labs) == True{} : Bool},
  +rela: LP.ValRel(labs, mem, Sm.Sem.reg_get(regs, ra), Bk.Term.Lab{ka}),
  +relb: LP.ValRel(labs, mem, Sm.Sem.reg_get(regs, rb), tb)
) -> LP.MinOutcome(labs, mem, dst, Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem), El.Eval.meet(Bk.Term.Lab{ka}, tb)):
  match tb:
    case Bk.Term.Lab{+kb}:
      LP.min_sound.labs(~on_call, f, labs, ra, rb, dst, regs, mem, ka, kb, hq, hlok, rela, relb,
        El.Quan.read(ka), {==}, El.Quan.read(kb), {==})
    case Bk.Term.Rfl{}:
      LP.min_sound_halt_r(~on_call, 1n+f, ra, rb, dst, regs, mem,
        h => LP.imm_lab_ne_rfl(LP.quan_lab(Bk.Quan.Q0{}))(Equal.trans(Word(64n), LP.quan_word(Bk.Quan.Q0{}), Sm.Sem.reg_get(regs, rb), Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()), Equal.sym(Word(64n), Sm.Sem.reg_get(regs, rb), LP.quan_word(Bk.Quan.Q0{}), h), relb)),
        h => LP.imm_lab_ne_rfl(LP.quan_lab(Bk.Quan.Q1{}))(Equal.trans(Word(64n), LP.quan_word(Bk.Quan.Q1{}), Sm.Sem.reg_get(regs, rb), Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()), Equal.sym(Word(64n), Sm.Sem.reg_get(regs, rb), LP.quan_word(Bk.Quan.Q1{}), h), relb)),
        h => LP.imm_lab_ne_rfl(LP.quan_lab(Bk.Quan.Q2{}))(Equal.trans(Word(64n), LP.quan_word(Bk.Quan.Q2{}), Sm.Sem.reg_get(regs, rb), Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()), Equal.sym(Word(64n), Sm.Sem.reg_get(regs, rb), LP.quan_word(Bk.Quan.Q2{}), h), relb)))
    case Bk.Term.Tup{+qb, +a2, +b2}:
      LP.min_sound_halt_r(~on_call, 1n+f, ra, rb, dst, regs, mem,
        LP.val_rel_tup_ne_lab(labs, mem, Sm.Sem.reg_get(regs, rb), qb, a2, b2, relb, LP.quan_lab(Bk.Quan.Q0{})),
        LP.val_rel_tup_ne_lab(labs, mem, Sm.Sem.reg_get(regs, rb), qb, a2, b2, relb, LP.quan_lab(Bk.Quan.Q1{})),
        LP.val_rel_tup_ne_lab(labs, mem, Sm.Sem.reg_get(regs, rb), qb, a2, b2, relb, LP.quan_lab(Bk.Quan.Q2{})))
    case Bk.Term.Var{_}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, relb)
    case Bk.Term.Ref{_}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, relb)
    case Bk.Term.Ann{_, _}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, relb)
    case Bk.Term.Let{_, _, _}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, relb)
    case Bk.Term.Typ{_}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, relb)
    case Bk.Term.Min{_, _}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, relb)
    case Bk.Term.All{_, _, _}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, relb)
    case Bk.Term.Lam{_, _}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, relb)
    case Bk.Term.App{_, _, _}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, relb)
    case Bk.Term.Sig{_, _, _}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, relb)
    case Bk.Term.Prj{_}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, relb)
    case Bk.Term.Enu{_}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, relb)
    case Bk.Term.Mat{_, _, _}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, relb)
    case Bk.Term.Efq{}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, relb)
    case Bk.Term.Eql{_, _, _}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, relb)
    case Bk.Term.Rwt{_, _, _}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, relb)

# Unified `LP.min_sound`: for ANY terms `ta, tb` represented by `ra, rb` under
# `LP.ValRel(labs, mem, ...)` (with `LP.LabsHasQuan(labs)` & `LP.labs_quan_ok`),
# `Lower.emit_min` computes exact `El.Eval.meet(ta, tb)` — returning `LP.ValRel`
# for the meet label on all 9 quantity pairs, and halting with status 2 for EVERY non-quantity!
def LP.min_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +f: Nat,
  +labs: List<&2, Lo.NameEntry>,
  +ra: Nat,
  +rb: Nat,
  +dst: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  ta: Bk.Term,
  +tb: Bk.Term,
  +hq: LP.LabsHasQuan(labs),
  +hlok: {LP.labs_quan_ok(labs) == True{} : Bool},
  +rela: LP.ValRel(labs, mem, Sm.Sem.reg_get(regs, ra), ta),
  +relb: LP.ValRel(labs, mem, Sm.Sem.reg_get(regs, rb), tb)
) -> LP.MinOutcome(labs, mem, dst, Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem), El.Eval.meet(ta, tb)):
  match ta:
    case Bk.Term.Lab{+ka}:
      LP.min_sound.lab_r(~on_call, f, labs, ra, rb, dst, regs, mem, ka, tb, hq, hlok, rela, relb)
    case Bk.Term.Rfl{}:
      LP.min_sound_halt_l(~on_call, 1n+f, ra, rb, dst, regs, mem,
        h => LP.imm_lab_ne_rfl(LP.quan_lab(Bk.Quan.Q0{}))(Equal.trans(Word(64n), LP.quan_word(Bk.Quan.Q0{}), Sm.Sem.reg_get(regs, ra), Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()), Equal.sym(Word(64n), Sm.Sem.reg_get(regs, ra), LP.quan_word(Bk.Quan.Q0{}), h), rela)),
        h => LP.imm_lab_ne_rfl(LP.quan_lab(Bk.Quan.Q1{}))(Equal.trans(Word(64n), LP.quan_word(Bk.Quan.Q1{}), Sm.Sem.reg_get(regs, ra), Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()), Equal.sym(Word(64n), Sm.Sem.reg_get(regs, ra), LP.quan_word(Bk.Quan.Q1{}), h), rela)),
        h => LP.imm_lab_ne_rfl(LP.quan_lab(Bk.Quan.Q2{}))(Equal.trans(Word(64n), LP.quan_word(Bk.Quan.Q2{}), Sm.Sem.reg_get(regs, ra), Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()), Equal.sym(Word(64n), Sm.Sem.reg_get(regs, ra), LP.quan_word(Bk.Quan.Q2{}), h), rela)))
    case Bk.Term.Tup{+qa, +a1, +b1}:
      LP.min_sound_halt_l(~on_call, 1n+f, ra, rb, dst, regs, mem,
        LP.val_rel_tup_ne_lab(labs, mem, Sm.Sem.reg_get(regs, ra), qa, a1, b1, rela, LP.quan_lab(Bk.Quan.Q0{})),
        LP.val_rel_tup_ne_lab(labs, mem, Sm.Sem.reg_get(regs, ra), qa, a1, b1, rela, LP.quan_lab(Bk.Quan.Q1{})),
        LP.val_rel_tup_ne_lab(labs, mem, Sm.Sem.reg_get(regs, ra), qa, a1, b1, rela, LP.quan_lab(Bk.Quan.Q2{})))
    case Bk.Term.Var{_}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, rela)
    case Bk.Term.Ref{_}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, rela)
    case Bk.Term.Ann{_, _}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, rela)
    case Bk.Term.Let{_, _, _}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, rela)
    case Bk.Term.Typ{_}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, rela)
    case Bk.Term.Min{_, _}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, rela)
    case Bk.Term.All{_, _, _}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, rela)
    case Bk.Term.Lam{_, _}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, rela)
    case Bk.Term.App{_, _, _}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, rela)
    case Bk.Term.Sig{_, _, _}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, rela)
    case Bk.Term.Prj{_}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, rela)
    case Bk.Term.Enu{_}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, rela)
    case Bk.Term.Mat{_, _, _}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, rela)
    case Bk.Term.Efq{}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, rela)
    case Bk.Term.Eql{_, _, _}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, rela)
    case Bk.Term.Rwt{_, _, _}: Empty.absurd({Sm.Sem.exec(~on_call, 3n+f, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, dst)), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}, rela)

# ==============================================================================
# 5. Expression & Statement Lowering Simulation (`Lower.go` -> `Sem.exec` <-> `Eval`)
# ==============================================================================

# --- 5.1 Var ---
def LP.lower_var_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat,
  +efuel: Nat,
  +ctx: Lo.LowerCtx,
  +i: Nat,
  +r: Nat,
  +tail_pos: Bool,
  +next_reg: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +tenv: List<&2, Bk.Term>,
  henv: {Lo.Lower.env_get(Lo.Lower.ctx_env(ctx), i) == Some{r} : Maybe<&2, Nat>},
  hrel: LP.ValRel(Lo.Lower.ctx_labs(ctx), mem, Sm.Sem.reg_get(regs, r), El.Env.sub(tenv, i))
) ->
  {Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.Var{i}, tail_pos}, ctx, next_reg)
    == Lo.LowerOut{True{}, Ir.Bir.Stmt.nop{}, r, next_reg, False{}} : Lo.LowerOut} &
  {Sm.Sem.exec(~on_call, 1n+efuel, Ir.Bir.Stmt.nop{}, regs, mem) == Sm.Bir.Step.cont{regs, mem} : Sm.Bir.Step} &
  LP.ValRel(Lo.Lower.ctx_labs(ctx), mem, Sm.Sem.reg_get(regs, r), El.Env.sub(tenv, i)):
  (Equal.cong(Maybe<&2, Nat>, Lo.LowerOut, m => Lo.Lower.bind_var(m, next_reg),
     Lo.Lower.env_get(Lo.Lower.ctx_env(ctx), i), Some{r}, henv),
   ({==}, hrel))

# --- 5.2 Lab ---
def LP.lower_lab_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat,
  +efuel: Nat,
  +ds: List<&2, Bk.Def>,
  +ctx: Lo.LowerCtx,
  +k: List<&2, Word(8n)>,
  +id: U32,
  +tail_pos: Bool,
  +next_reg: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  hlook: {Lo.Lower.lookup_name(Lo.Lower.ctx_labs(ctx), k) == Some{id} : Maybe<&2, U32>}
) ->
  {Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.Lab{k}, tail_pos}, ctx, next_reg)
    == Lo.LowerOut{True{}, Ir.Bir.Stmt.set{next_reg, Lo.Lower.imm_lab(id)}, next_reg, 1n+next_reg, False{}} : Lo.LowerOut} &
  {Sm.Sem.exec(~on_call, 1n+efuel, Ir.Bir.Stmt.set{next_reg, Lo.Lower.imm_lab(id)}, regs, mem)
    == Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, next_reg, Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab())), mem} : Sm.Bir.Step} &
  {El.Eval.steps(0n, ds, Bk.Term.Lab{k}) == Some{Bk.Term.Lab{k}} : Maybe<Bk.Term>} &
  LP.ValRel(Lo.Lower.ctx_labs(ctx), mem,
    Sm.Sem.reg_get(Sm.Sem.reg_set(regs, next_reg, Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab())), next_reg),
    Bk.Term.Lab{k}):
  LP.dup_eq(Maybe<&2, U32>, Lo.Lower.lookup_name(Lo.Lower.ctx_labs(ctx), k), Some{id}, hlook,
    {Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.Lab{k}, tail_pos}, ctx, next_reg)
      == Lo.LowerOut{True{}, Ir.Bir.Stmt.set{next_reg, Lo.Lower.imm_lab(id)}, next_reg, 1n+next_reg, False{}} : Lo.LowerOut} &
    {Sm.Sem.exec(~on_call, 1n+efuel, Ir.Bir.Stmt.set{next_reg, Lo.Lower.imm_lab(id)}, regs, mem)
      == Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, next_reg, Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab())), mem} : Sm.Bir.Step} &
    {El.Eval.steps(0n, ds, Bk.Term.Lab{k}) == Some{Bk.Term.Lab{k}} : Maybe<Bk.Term>} &
    LP.ValRel(Lo.Lower.ctx_labs(ctx), mem,
      Sm.Sem.reg_get(Sm.Sem.reg_set(regs, next_reg, Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab())), next_reg),
      Bk.Term.Lab{k}))(
    hl1 => hl2 =>
      +hgo = Equal.cong(Maybe<&2, U32>, Lo.LowerOut, m => Lo.Lower.bind_lab(m, next_reg),
        Lo.Lower.lookup_name(Lo.Lower.ctx_labs(ctx), k), Some{id}, hl1)
      (hgo, ({==}, ({==}, (id, (hl2, Bp.BirP.reg_get_set_same(regs, next_reg, Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab()))))))))

# --- 5.3 Rfl ---
def LP.lower_rfl_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat,
  +efuel: Nat,
  +ds: List<&2, Bk.Def>,
  +ctx: Lo.LowerCtx,
  +tail_pos: Bool,
  +next_reg: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>
) ->
  {Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.Rfl{}, tail_pos}, ctx, next_reg)
    == Lo.LowerOut{True{}, Ir.Bir.Stmt.set{next_reg, Lo.Lower.imm_rfl()}, next_reg, 1n+next_reg, False{}} : Lo.LowerOut} &
  {Sm.Sem.exec(~on_call, 1n+efuel, Ir.Bir.Stmt.set{next_reg, Lo.Lower.imm_rfl()}, regs, mem)
    == Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, next_reg, Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec())), mem} : Sm.Bir.Step} &
  {El.Eval.steps(0n, ds, Bk.Term.Rfl{}) == Some{Bk.Term.Rfl{}} : Maybe<Bk.Term>} &
  LP.ValRel(Lo.Lower.ctx_labs(ctx), mem,
    Sm.Sem.reg_get(Sm.Sem.reg_set(regs, next_reg, Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec())), next_reg),
    Bk.Term.Rfl{}):
  ({==}, ({==}, ({==}, Bp.BirP.reg_get_set_same(regs, next_reg, Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec())))))

# --- 5.4 Ann ---
def LP.lower_ann_sound(
  +fuel: Nat,
  +n: Nat,
  +ds: List<&2, Bk.Def>,
  +ctx: Lo.LowerCtx,
  +x: Bk.Term,
  +T: Bk.Term,
  +tail_pos: Bool,
  +next_reg: Nat
) ->
  {Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.Ann{x, T}, tail_pos}, ctx, next_reg)
    == Lo.Lower.go(fuel, Lo.LowerMode.expr{x, tail_pos}, ctx, next_reg) : Lo.LowerOut} &
  {El.Eval.steps(1n+n, ds, Bk.Term.Ann{x, T}) == El.Eval.steps(n, ds, x) : Maybe<Bk.Term>}:
  ({==}, {==})

# --- 5.5 Let (Q0, Q1, Q2) ---

# Eval congruence: Let{q, v, f_body} with live q reduces v in nv steps to value vv
def LP.eval_steps_let_live.step(
  m: Nat,
  +ds: List<&2, Bk.Def>,
  +q: Bk.Quan,
  +v: Bk.Term,
  +f_body: Bk.Term,
  +vv: Bk.Term,
  hlive: {El.Quan.live(q) == True{} : Bool},
  sv: Maybe<Bk.Term>,
  hsv: {El.Eval.step(ds, v) == sv : Maybe<Bk.Term>},
  hrest: {El.Eval.run(m, ds, sv) == Some{vv} : Maybe<Bk.Term>},
  ih: @v2: Bk.Term -> {El.Eval.steps(m, ds, v2) == Some{vv} : Maybe<Bk.Term>} ->
      {El.Eval.steps(m, ds, Bk.Term.Let{q, v2, f_body}) == Some{Bk.Term.Let{q, vv, f_body}} : Maybe<Bk.Term>}
) ->
  {El.Eval.run(m, ds, El.Eval.step.let(q, v, f_body, El.Quan.live(q), El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)))
    == Some{Bk.Term.Let{q, vv, f_body}} : Maybe<Bk.Term>}:
  match sv:
    case None{}:
      LP.none1_ne_some(Bk.Term,
        {El.Eval.run(m, ds, El.Eval.step.let(q, v, f_body, El.Quan.live(q), El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)))
          == Some{Bk.Term.Let{q, vv, f_body}} : Maybe<Bk.Term>},
        vv,
        Equal.trans(Maybe<Bk.Term>, None{}, El.Eval.run(m, ds, None{}), Some{vv},
          Equal.sym(Maybe<Bk.Term>, El.Eval.run(m, ds, None{}), None{}, LP.eval_run_none(m, ds)), hrest))
    case Some{+v2}:
      %Equal.sym(Bool, El.Quan.live(q), True{}, hlive) :
        {El.Eval.run(m, ds, El.Eval.step.let(q, v, f_body, _, El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)))
          == Some{Bk.Term.Let{q, vv, f_body}} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, v), Some{v2}, hsv) :
        {El.Eval.run(m, ds, El.Eval.step.let(q, v, f_body, True{}, _, El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)))
          == Some{Bk.Term.Let{q, vv, f_body}} : Maybe<Bk.Term>}
      ih(v2, hrest)

def LP.eval_steps_let_live(
  nv: Nat,
  +ds: List<&2, Bk.Def>,
  +q: Bk.Quan,
  +v: Bk.Term,
  +f_body: Bk.Term,
  +vv: Bk.Term,
  +hlive: {El.Quan.live(q) == True{} : Bool},
  hv: {El.Eval.steps(nv, ds, v) == Some{vv} : Maybe<Bk.Term>}
) ->
  {El.Eval.steps(nv, ds, Bk.Term.Let{q, v, f_body}) == Some{Bk.Term.Let{q, vv, f_body}} : Maybe<Bk.Term>}:
  match nv:
    case 0n:
      +veq = LP.some1_inj(Bk.Term, v, vv, hv)
      Equal.cong(Bk.Term, Maybe<Bk.Term>, t => Some{Bk.Term.Let{q, t, f_body}}, v, vv, veq)
    case 1n+(+m):
      LP.eval_steps_let_live.step(m, ds, q, v, f_body, vv, hlive, El.Eval.step(ds, v), {==}, hv,
        v2 => h => LP.eval_steps_let_live(m, ds, q, v2, f_body, vv, hlive, h))

# Let{Q0, v, f_body}: skips evaluating `v`, binds `imm_q0()` in `next_reg`,
# preserves every existing register `< next_reg`, and simulates `Eval.step`.
def LP.lower_let_q0_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat,
  +efuel: Nat,
  +ds: List<&2, Bk.Def>,
  +ctx: Lo.LowerCtx,
  +v: Bk.Term,
  +f_body: Bk.Term,
  +tail_pos: Bool,
  +next_reg: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +sf: Ir.Bir.Stmt,
  +rf: Nat,
  +nrf: Nat,
  +ulf: Bool,
  +res: Sm.Bir.Step,
  hf: {Lo.Lower.go(fuel, Lo.LowerMode.expr{f_body, tail_pos}, Lo.Lower.ctx_push(ctx, next_reg), 1n+next_reg)
        == Lo.LowerOut{True{}, sf, rf, nrf, ulf} : Lo.LowerOut},
  hex: {Sm.Sem.exec(~on_call, 1n+efuel, sf, Sm.Sem.reg_set(regs, next_reg, Vl.Val.pack_imm(Word.zero(64n), Vl.Val.tag.q0())), mem)
        == res : Sm.Bir.Step}
) ->
  {Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.Let{Bk.Quan.Q0{}, v, f_body}, tail_pos}, ctx, next_reg)
    == Lo.LowerOut{True{}, Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{next_reg, Lo.Lower.imm_q0()}, sf}, rf, nrf, ulf} : Lo.LowerOut} &
  {Sm.Sem.exec(~on_call, 2n+efuel, Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{next_reg, Lo.Lower.imm_q0()}, sf}, regs, mem)
    == res : Sm.Bir.Step} &
  {El.Eval.step(ds, Bk.Term.Let{Bk.Quan.Q0{}, v, f_body}) == Some{El.Term.inst(f_body, v)} : Maybe<Bk.Term>}:
  +hgo = Equal.cong(Lo.LowerOut, Lo.LowerOut, o => Lo.Lower.seq2.join(Ir.Bir.Stmt.set{next_reg, Lo.Lower.imm_q0()}, False{}, o),
    Lo.Lower.go(fuel, Lo.LowerMode.expr{f_body, tail_pos}, Lo.Lower.ctx_push(ctx, next_reg), 1n+next_reg),
    Lo.LowerOut{True{}, sf, rf, nrf, ulf}, hf)
  +hsem = LP.sem_exec_seq(~on_call, 1n+efuel,
    Ir.Bir.Stmt.set{next_reg, Lo.Lower.imm_q0()}, sf,
    regs, mem,
    Sm.Sem.reg_set(regs, next_reg, Vl.Val.pack_imm(Word.zero(64n), Vl.Val.tag.q0())), mem,
    res, {==}, hex)
  (hgo, (hsem, {==}))

# Let{Q1/Q2, v, f_body}: lowers `v` then `f_body` with `ctx_push(ctx, rv)`;
# simulates `Eval.steps(nv + 1, ds, Let{q, v, f_body}) == Some{Term.inst(f_body, vv)}`
# using `LP.val_rel_fits` (so `Q2` data-fit holds automatically for any `ValRel` value!).
def LP.eval_step_let_val(
  +ds: List<&2, Bk.Def>,
  +labs: List<&2, Lo.NameEntry>,
  +mem: List<&2, Word(8n)>,
  +v64: Word(64n),
  q: Bk.Quan,
  +vv: Bk.Term,
  +f_body: Bk.Term,
  hlive: {El.Quan.live(q) == True{} : Bool},
  +rel: LP.ValRel(labs, mem, v64, vv)
) -> {El.Eval.step(ds, Bk.Term.Let{q, vv, f_body}) == Some{El.Term.inst(f_body, vv)} : Maybe<Bk.Term>}:
  +hsn = LP.val_rel_step_none(ds, labs, mem, vv, v64, rel)
  +hval = LP.val_rel_is_val(ds, labs, mem, vv, v64, rel)
  +hfit = LP.val_rel_fits(labs, mem, v64, q, vv, rel)
  %Equal.sym(Bool, El.Quan.live(q), True{}, hlive) :
    {El.Eval.step.let(q, vv, f_body, _, El.Eval.step(ds, vv), El.Eval.vals(ds, vv, False{}), El.Quan.fits(q, vv))
      == Some{El.Term.inst(f_body, vv)} : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, vv), None{}, hsn) :
    {El.Eval.step.let(q, vv, f_body, True{}, _, El.Eval.vals(ds, vv, False{}), El.Quan.fits(q, vv))
      == Some{El.Term.inst(f_body, vv)} : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Eval.vals(ds, vv, False{}), True{}, hval) :
    {El.Eval.step.let(q, vv, f_body, True{}, None{}, _, El.Quan.fits(q, vv))
      == Some{El.Term.inst(f_body, vv)} : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Quan.fits(q, vv), True{}, hfit) :
    {El.Eval.step.unlet(_, f_body, vv) == Some{El.Term.inst(f_body, vv)} : Maybe<Bk.Term>}
  {==}

def LP.lower_let_live_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat,
  +efuel: Nat,
  +nv: Nat,
  +ds: List<&2, Bk.Def>,
  +ctx: Lo.LowerCtx,
  q: Bk.Quan,
  +v: Bk.Term,
  +f_body: Bk.Term,
  +vv: Bk.Term,
  +tail_pos: Bool,
  +next_reg: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +sv: Ir.Bir.Stmt,
  +rv: Nat,
  +nrv: Nat,
  +ulv: Bool,
  +sf: Ir.Bir.Stmt,
  +rf: Nat,
  +nrf: Nat,
  +ulf: Bool,
  +regs1: List<&2, Word(64n)>,
  +mem1: List<&2, Word(8n)>,
  +res: Sm.Bir.Step,
  hlive: {El.Quan.live(q) == True{} : Bool},
  hv_lo: {Lo.Lower.go(fuel, Lo.LowerMode.expr{v, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), next_reg)
          == Lo.LowerOut{True{}, sv, rv, nrv, ulv} : Lo.LowerOut},
  hf_lo: {Lo.Lower.go(fuel, Lo.LowerMode.expr{f_body, tail_pos}, Lo.Lower.ctx_push(ctx, rv), nrv)
          == Lo.LowerOut{True{}, sf, rf, nrf, ulf} : Lo.LowerOut},
  hv_ex: {Sm.Sem.exec(~on_call, efuel, sv, regs, mem) == Sm.Bir.Step.cont{regs1, mem1} : Sm.Bir.Step},
  hf_ex: {Sm.Sem.exec(~on_call, efuel, sf, regs1, mem1) == res : Sm.Bir.Step},
  hv_ev: {El.Eval.steps(nv, ds, v) == Some{vv} : Maybe<Bk.Term>},
  hrel_v: LP.ValRel(Lo.Lower.ctx_labs(ctx), mem1, Sm.Sem.reg_get(regs1, rv), vv)
) ->
  {Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.Let{q, v, f_body}, tail_pos}, ctx, next_reg)
    == Lo.LowerOut{True{}, Ir.Bir.Stmt.seq{sv, sf}, rf, nrf, ulv || ulf} : Lo.LowerOut} &
  {Sm.Sem.exec(~on_call, 1n+efuel, Ir.Bir.Stmt.seq{sv, sf}, regs, mem) == res : Sm.Bir.Step} &
  {El.Eval.steps(Nat.add(nv, 1n), ds, Bk.Term.Let{q, v, f_body}) == Some{El.Term.inst(f_body, vv)} : Maybe<Bk.Term>}:
  match q:
    case Bk.Quan.Q0{}:
      LP.ft(
        {Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.Let{Bk.Quan.Q0{}, v, f_body}, tail_pos}, ctx, next_reg)
          == Lo.LowerOut{True{}, Ir.Bir.Stmt.seq{sv, sf}, rf, nrf, ulv || ulf} : Lo.LowerOut} &
        {Sm.Sem.exec(~on_call, 1n+efuel, Ir.Bir.Stmt.seq{sv, sf}, regs, mem) == res : Sm.Bir.Step} &
        {El.Eval.steps(Nat.add(nv, 1n), ds, Bk.Term.Let{Bk.Quan.Q0{}, v, f_body}) == Some{El.Term.inst(f_body, vv)} : Maybe<Bk.Term>},
        hlive)
    case Bk.Quan.Q1{}:
      +hgo = Equal.trans(Lo.LowerOut,
        Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.Let{Bk.Quan.Q1{}, v, f_body}, tail_pos}, ctx, next_reg),
        Lo.Lower.seq2.join(sv, ulv, Lo.Lower.go(fuel, Lo.LowerMode.expr{f_body, tail_pos}, Lo.Lower.ctx_push(ctx, rv), nrv)),
        Lo.LowerOut{True{}, Ir.Bir.Stmt.seq{sv, sf}, rf, nrf, ulv || ulf},
        Equal.cong(Lo.LowerOut, Lo.LowerOut, o => Lo.Lower.seq2(o, +ov => Lo.Lower.go(fuel, Lo.LowerMode.expr{f_body, tail_pos}, Lo.Lower.ctx_push(ctx, Lo.Lower.out_reg(ov)), Lo.Lower.out_next(ov))),
          Lo.Lower.go(fuel, Lo.LowerMode.expr{v, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), next_reg),
          Lo.LowerOut{True{}, sv, rv, nrv, ulv}, hv_lo),
        Equal.cong(Lo.LowerOut, Lo.LowerOut, o => Lo.Lower.seq2.join(sv, ulv, o),
          Lo.Lower.go(fuel, Lo.LowerMode.expr{f_body, tail_pos}, Lo.Lower.ctx_push(ctx, rv), nrv),
          Lo.LowerOut{True{}, sf, rf, nrf, ulf}, hf_lo))
      +hsem = LP.sem_exec_seq(~on_call, efuel, sv, sf, regs, mem, regs1, mem1, res, hv_ex, hf_ex)
      +hev = Equal.trans(Maybe<Bk.Term>,
        El.Eval.steps(Nat.add(nv, 1n), ds, Bk.Term.Let{Bk.Quan.Q1{}, v, f_body}),
        El.Eval.steps(1n, ds, Bk.Term.Let{Bk.Quan.Q1{}, vv, f_body}),
        Some{El.Term.inst(f_body, vv)},
        LP.eval_steps_trans(nv, 1n, ds, Bk.Term.Let{Bk.Quan.Q1{}, v, f_body}, Bk.Term.Let{Bk.Quan.Q1{}, vv, f_body},
          LP.eval_steps_let_live(nv, ds, Bk.Quan.Q1{}, v, f_body, vv, {==}, hv_ev)),
        LP.eval_step_let_val(ds, Lo.Lower.ctx_labs(ctx), mem1, Sm.Sem.reg_get(regs1, rv), Bk.Quan.Q1{}, vv, f_body, {==}, hrel_v))
      (hgo, (hsem, hev))
    case Bk.Quan.Q2{}:
      +hgo = Equal.trans(Lo.LowerOut,
        Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.Let{Bk.Quan.Q2{}, v, f_body}, tail_pos}, ctx, next_reg),
        Lo.Lower.seq2.join(sv, ulv, Lo.Lower.go(fuel, Lo.LowerMode.expr{f_body, tail_pos}, Lo.Lower.ctx_push(ctx, rv), nrv)),
        Lo.LowerOut{True{}, Ir.Bir.Stmt.seq{sv, sf}, rf, nrf, ulv || ulf},
        Equal.cong(Lo.LowerOut, Lo.LowerOut, o => Lo.Lower.seq2(o, +ov => Lo.Lower.go(fuel, Lo.LowerMode.expr{f_body, tail_pos}, Lo.Lower.ctx_push(ctx, Lo.Lower.out_reg(ov)), Lo.Lower.out_next(ov))),
          Lo.Lower.go(fuel, Lo.LowerMode.expr{v, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), next_reg),
          Lo.LowerOut{True{}, sv, rv, nrv, ulv}, hv_lo),
        Equal.cong(Lo.LowerOut, Lo.LowerOut, o => Lo.Lower.seq2.join(sv, ulv, o),
          Lo.Lower.go(fuel, Lo.LowerMode.expr{f_body, tail_pos}, Lo.Lower.ctx_push(ctx, rv), nrv),
          Lo.LowerOut{True{}, sf, rf, nrf, ulf}, hf_lo))
      +hsem = LP.sem_exec_seq(~on_call, efuel, sv, sf, regs, mem, regs1, mem1, res, hv_ex, hf_ex)
      +hev = Equal.trans(Maybe<Bk.Term>,
        El.Eval.steps(Nat.add(nv, 1n), ds, Bk.Term.Let{Bk.Quan.Q2{}, v, f_body}),
        El.Eval.steps(1n, ds, Bk.Term.Let{Bk.Quan.Q2{}, vv, f_body}),
        Some{El.Term.inst(f_body, vv)},
        LP.eval_steps_trans(nv, 1n, ds, Bk.Term.Let{Bk.Quan.Q2{}, v, f_body}, Bk.Term.Let{Bk.Quan.Q2{}, vv, f_body},
          LP.eval_steps_let_live(nv, ds, Bk.Quan.Q2{}, v, f_body, vv, {==}, hv_ev)),
        LP.eval_step_let_val(ds, Lo.Lower.ctx_labs(ctx), mem1, Sm.Sem.reg_get(regs1, rv), Bk.Quan.Q2{}, vv, f_body, {==}, hrel_v))
      (hgo, (hsem, hev))

# --- 5.6 Min ---
def LP.lower_min_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat,
  +efuel: Nat,
  +ds: List<&2, Bk.Def>,
  +ctx: Lo.LowerCtx,
  +a: Bk.Term,
  +b: Bk.Term,
  +va: Bk.Term,
  +vb: Bk.Term,
  +tail_pos: Bool,
  +next_reg: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +sa: Ir.Bir.Stmt,
  +ra: Nat,
  +nra: Nat,
  +ula: Bool,
  +sb: Ir.Bir.Stmt,
  +rb: Nat,
  +nrb: Nat,
  +ulb: Bool,
  +regs1: List<&2, Word(64n)>,
  +mem1: List<&2, Word(8n)>,
  +regs2: List<&2, Word(64n)>,
  +mem2: List<&2, Word(8n)>,
  +hq: LP.LabsHasQuan(Lo.Lower.ctx_labs(ctx)),
  +hlok: {LP.labs_quan_ok(Lo.Lower.ctx_labs(ctx)) == True{} : Bool},
  ha_lo: {Lo.Lower.go(fuel, Lo.LowerMode.expr{a, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), next_reg)
          == Lo.LowerOut{True{}, sa, ra, nra, ula} : Lo.LowerOut},
  hb_lo: {Lo.Lower.go(fuel, Lo.LowerMode.expr{b, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), nra)
          == Lo.LowerOut{True{}, sb, rb, nrb, ulb} : Lo.LowerOut},
  ha_ex: {Sm.Sem.exec(~on_call, 4n+efuel, sa, regs, mem) == Sm.Bir.Step.cont{regs1, mem1} : Sm.Bir.Step},
  hb_ex: {Sm.Sem.exec(~on_call, 3n+efuel, sb, regs1, mem1) == Sm.Bir.Step.cont{regs2, mem2} : Sm.Bir.Step},
  +hrela: LP.ValRel(Lo.Lower.ctx_labs(ctx), mem2, Sm.Sem.reg_get(regs2, ra), va),
  +hrelb: LP.ValRel(Lo.Lower.ctx_labs(ctx), mem2, Sm.Sem.reg_get(regs2, rb), vb)
) ->
  {Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.Min{a, b}, tail_pos}, ctx, next_reg)
    == Lo.LowerOut{True{}, Ir.Bir.Stmt.seq{sa, Ir.Bir.Stmt.seq{sb, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, nrb))}}, nrb, 1n+nrb, ula || (ulb || False{})} : Lo.LowerOut} &
  LP.MinOutcome(Lo.Lower.ctx_labs(ctx), mem2, nrb,
    Sm.Sem.exec(~on_call, 5n+efuel, Ir.Bir.Stmt.seq{sa, Ir.Bir.Stmt.seq{sb, LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, nrb))}}, regs, mem),
    El.Eval.meet(va, vb)):
  +smin = LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, nrb))
  +hgo = Equal.trans(Lo.LowerOut,
    Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.Min{a, b}, tail_pos}, ctx, next_reg),
    Lo.Lower.seq2.join(sa, ula, Lo.Lower.seq2(Lo.Lower.go(fuel, Lo.LowerMode.expr{b, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), nra),
      +ob => Lo.Lower.emit_min(ra, Lo.Lower.out_reg(ob), Lo.Lower.out_next(ob)))),
    Lo.LowerOut{True{}, Ir.Bir.Stmt.seq{sa, Ir.Bir.Stmt.seq{sb, smin}}, nrb, 1n+nrb, ula || (ulb || False{})},
    Equal.cong(Lo.LowerOut, Lo.LowerOut, o => Lo.Lower.seq2(o, +oa =>
      Lo.Lower.seq2(Lo.Lower.go(fuel, Lo.LowerMode.expr{b, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), Lo.Lower.out_next(oa)), +ob =>
        Lo.Lower.emit_min(Lo.Lower.out_reg(oa), Lo.Lower.out_reg(ob), Lo.Lower.out_next(ob)))),
      Lo.Lower.go(fuel, Lo.LowerMode.expr{a, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), next_reg),
      Lo.LowerOut{True{}, sa, ra, nra, ula}, ha_lo),
    Equal.cong(Lo.LowerOut, Lo.LowerOut, o => Lo.Lower.seq2.join(sa, ula, Lo.Lower.seq2(o, +ob => Lo.Lower.emit_min(ra, Lo.Lower.out_reg(ob), Lo.Lower.out_next(ob)))),
      Lo.Lower.go(fuel, Lo.LowerMode.expr{b, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), nra),
      Lo.LowerOut{True{}, sb, rb, nrb, ulb}, hb_lo))
  +hstep = LP.sem_exec_seq(~on_call, 4n+efuel, sa, Ir.Bir.Stmt.seq{sb, smin}, regs, mem, regs1, mem1,
    Sm.Sem.exec(~on_call, 3n+efuel, smin, regs2, mem2),
    ha_ex,
    LP.sem_exec_seq(~on_call, 3n+efuel, sb, smin, regs1, mem1, regs2, mem2,
      Sm.Sem.exec(~on_call, 3n+efuel, smin, regs2, mem2), hb_ex, {==}))
  +hout = LP.min_sound(~on_call, efuel, Lo.Lower.ctx_labs(ctx), ra, rb, nrb, regs2, mem2, va, vb, hq, hlok, hrela, hrelb)
  (hgo,
    (%Equal.sym(Sm.Bir.Step,
        Sm.Sem.exec(~on_call, 5n+efuel, Ir.Bir.Stmt.seq{sa, Ir.Bir.Stmt.seq{sb, smin}}, regs, mem),
        Sm.Sem.exec(~on_call, 3n+efuel, smin, regs2, mem2), hstep) :
      LP.MinOutcome(Lo.Lower.ctx_labs(ctx), mem2, nrb, _, El.Eval.meet(va, vb));
     hout))

# --- 5.7 Rwt (success on Rfl & halt 2 on non-Rfl) ---
def LP.eval_steps_rwt.step(
  m: Nat,
  +ds: List<&2, Bk.Def>,
  +e: Bk.Term,
  +P: Bk.Term,
  +f_body: Bk.Term,
  +ve: Bk.Term,
  se: Maybe<Bk.Term>,
  hse: {El.Eval.step(ds, e) == se : Maybe<Bk.Term>},
  hrest: {El.Eval.run(m, ds, se) == Some{ve} : Maybe<Bk.Term>},
  ih: @e2: Bk.Term -> {El.Eval.steps(m, ds, e2) == Some{ve} : Maybe<Bk.Term>} ->
      {El.Eval.steps(m, ds, Bk.Term.Rwt{e2, P, f_body}) == Some{Bk.Term.Rwt{ve, P, f_body}} : Maybe<Bk.Term>}
) ->
  {El.Eval.run(m, ds, El.Eval.step.rwt(e, P, f_body, El.Eval.step(ds, e), El.Eval.vals(ds, e, False{})))
    == Some{Bk.Term.Rwt{ve, P, f_body}} : Maybe<Bk.Term>}:
  match se:
    case None{}:
      LP.none1_ne_some(Bk.Term,
        {El.Eval.run(m, ds, El.Eval.step.rwt(e, P, f_body, El.Eval.step(ds, e), El.Eval.vals(ds, e, False{})))
          == Some{Bk.Term.Rwt{ve, P, f_body}} : Maybe<Bk.Term>},
        ve,
        Equal.trans(Maybe<Bk.Term>, None{}, El.Eval.run(m, ds, None{}), Some{ve},
          Equal.sym(Maybe<Bk.Term>, El.Eval.run(m, ds, None{}), None{}, LP.eval_run_none(m, ds)), hrest))
    case Some{+e2}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, e), Some{e2}, hse) :
        {El.Eval.run(m, ds, El.Eval.step.rwt(e, P, f_body, _, El.Eval.vals(ds, e, False{})))
          == Some{Bk.Term.Rwt{ve, P, f_body}} : Maybe<Bk.Term>}
      ih(e2, hrest)

def LP.eval_steps_rwt(
  ne: Nat,
  +ds: List<&2, Bk.Def>,
  +e: Bk.Term,
  +P: Bk.Term,
  +f_body: Bk.Term,
  +ve: Bk.Term,
  he: {El.Eval.steps(ne, ds, e) == Some{ve} : Maybe<Bk.Term>}
) ->
  {El.Eval.steps(ne, ds, Bk.Term.Rwt{e, P, f_body}) == Some{Bk.Term.Rwt{ve, P, f_body}} : Maybe<Bk.Term>}:
  match ne:
    case 0n:
      +eeq = LP.some1_inj(Bk.Term, e, ve, he)
      Equal.cong(Bk.Term, Maybe<Bk.Term>, t => Some{Bk.Term.Rwt{t, P, f_body}}, e, ve, eeq)
    case 1n+(+m):
      LP.eval_steps_rwt.step(m, ds, e, P, f_body, ve, El.Eval.step(ds, e), {==}, he,
        e2 => h => LP.eval_steps_rwt(m, ds, e2, P, f_body, ve, h))

def LP.rwt_chk(re: Nat, sf: Ir.Bir.Stmt) -> Ir.Bir.Stmt:
  Ir.Bir.Stmt.if{Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{re}, Lo.Lower.imm_rfl()}, sf, Ir.Bir.Stmt.halt{2}}

# Rwt{e, P, f_body} when `e` evaluates to `Rfl{}`
def LP.lower_rwt_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat,
  +efuel: Nat,
  +ne: Nat,
  +ds: List<&2, Bk.Def>,
  +ctx: Lo.LowerCtx,
  +e: Bk.Term,
  +P: Bk.Term,
  +f_body: Bk.Term,
  +tail_pos: Bool,
  +next_reg: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +se: Ir.Bir.Stmt,
  +re: Nat,
  +nre: Nat,
  +ule: Bool,
  +sf: Ir.Bir.Stmt,
  +rf: Nat,
  +nrf: Nat,
  +ulf: Bool,
  +regs1: List<&2, Word(64n)>,
  +mem1: List<&2, Word(8n)>,
  +res: Sm.Bir.Step,
  he_lo: {Lo.Lower.go(fuel, Lo.LowerMode.expr{e, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), next_reg)
          == Lo.LowerOut{True{}, se, re, nre, ule} : Lo.LowerOut},
  hf_lo: {Lo.Lower.go(fuel, Lo.LowerMode.expr{f_body, tail_pos}, ctx, nre)
          == Lo.LowerOut{True{}, sf, rf, nrf, ulf} : Lo.LowerOut},
  he_ex: {Sm.Sem.exec(~on_call, 1n+efuel, se, regs, mem) == Sm.Bir.Step.cont{regs1, mem1} : Sm.Bir.Step},
  hf_ex: {Sm.Sem.exec(~on_call, efuel, sf, regs1, mem1) == res : Sm.Bir.Step},
  he_ev: {El.Eval.steps(ne, ds, e) == Some{Bk.Term.Rfl{}} : Maybe<Bk.Term>},
  hrel_e: LP.ValRel(Lo.Lower.ctx_labs(ctx), mem1, Sm.Sem.reg_get(regs1, re), Bk.Term.Rfl{})
) ->
  {Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.Rwt{e, P, f_body}, tail_pos}, ctx, next_reg)
    == Lo.LowerOut{True{}, Ir.Bir.Stmt.seq{se, LP.rwt_chk(re, sf)}, rf, nrf, ule || ulf} : Lo.LowerOut} &
  {Sm.Sem.exec(~on_call, 2n+efuel, Ir.Bir.Stmt.seq{se, LP.rwt_chk(re, sf)}, regs, mem) == res : Sm.Bir.Step} &
  {El.Eval.steps(Nat.add(ne, 1n), ds, Bk.Term.Rwt{e, P, f_body}) == Some{f_body} : Maybe<Bk.Term>}:
  +chk = {Ir.Bir.Stmt.if{Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{re}, Lo.Lower.imm_rfl()}, sf, Ir.Bir.Stmt.halt{2}} : Ir.Bir.Stmt}
  +hgo = Equal.trans(Lo.LowerOut,
    Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.Rwt{e, P, f_body}, tail_pos}, ctx, next_reg),
    Lo.Lower.seq2.join(se, ule, Lo.Lower.rwt.wrap(re, Lo.Lower.go(fuel, Lo.LowerMode.expr{f_body, tail_pos}, ctx, nre))),
    Lo.LowerOut{True{}, Ir.Bir.Stmt.seq{se, chk}, rf, nrf, ule || ulf},
    Equal.cong(Lo.LowerOut, Lo.LowerOut, o => Lo.Lower.seq2(o, +oe => Lo.Lower.rwt.wrap(Lo.Lower.out_reg(oe), Lo.Lower.go(fuel, Lo.LowerMode.expr{f_body, tail_pos}, ctx, Lo.Lower.out_next(oe)))),
      Lo.Lower.go(fuel, Lo.LowerMode.expr{e, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), next_reg),
      Lo.LowerOut{True{}, se, re, nre, ule}, he_lo),
    Equal.cong(Lo.LowerOut, Lo.LowerOut, o => Lo.Lower.seq2.join(se, ule, Lo.Lower.rwt.wrap(re, o)),
      Lo.Lower.go(fuel, Lo.LowerMode.expr{f_body, tail_pos}, ctx, nre),
      Lo.LowerOut{True{}, sf, rf, nrf, ulf}, hf_lo))
  +hcond = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, w, Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()))))),
    Sm.Sem.reg_get(regs1, re), Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()), hrel_e)
  +hchk = Equal.trans(Sm.Bir.Step,
    Sm.Sem.exec(~on_call, 1n+efuel, chk, regs1, mem1),
    Sm.Sem.exec(~on_call, efuel, sf, regs1, mem1),
    res,
    LP.sem_exec_if_true(~on_call, efuel, Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{re}, Lo.Lower.imm_rfl()}, sf, Ir.Bir.Stmt.halt{2}, regs1, mem1, hcond),
    hf_ex)
  +hsem = LP.sem_exec_seq(~on_call, 1n+efuel, se, chk, regs, mem, regs1, mem1, res, he_ex, hchk)
  +hev = LP.eval_steps_trans(ne, 1n, ds, Bk.Term.Rwt{e, P, f_body}, Bk.Term.Rwt{Bk.Term.Rfl{}, P, f_body},
    LP.eval_steps_rwt(ne, ds, e, P, f_body, Bk.Term.Rfl{}, he_ev))
  (hgo, (hsem, hev))

# Rwt{e, P, f_body} halts with status 2 when `e` evaluates to a non-Rfl value
def LP.lower_rwt_halt(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +efuel: Nat,
  +re: Nat,
  +sf: Ir.Bir.Stmt,
  +regs1: List<&2, Word(64n)>,
  +mem1: List<&2, Word(8n)>,
  hne: {Sm.Sem.reg_get(regs1, re) != Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()) : Word(64n)}
) ->
  {Sm.Sem.exec(~on_call, 2n+efuel, LP.rwt_chk(re, sf), regs1, mem1) == Sm.Bir.Step.halt{2, mem1} : Sm.Bir.Step}:
  +hf = LP.word_cmp_ne_false(64n, Sm.Sem.reg_get(regs1, re), Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()), hne)
  +hcond = Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(b)),
    Cmp.is_eq(Word.cmp(64n, Sm.Sem.reg_get(regs1, re), Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()))),
    False{}, hf)
  LP.sem_exec_if_false(~on_call, 1n+efuel,
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{re}, Lo.Lower.imm_rfl()},
    sf, Ir.Bir.Stmt.halt{2}, regs1, mem1, hcond)

# --- 5.8 Mat (matching label, non-matching label, Efq, and dead Q0) ---

def LP.mat_stmt(sr: Nat, lid: U32, sh: Ir.Bir.Stmt, rh: Nat, sm: Ir.Bir.Stmt, rm: Nat, +dst: Nat) -> Ir.Bir.Stmt:
  Ir.Bir.Stmt.if{
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{sr}, Lo.Lower.imm_lab(lid)},
    Ir.Bir.Stmt.seq{sh, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rh}}},
    Ir.Bir.Stmt.seq{sm, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rm}}}
  }

# Matching label: `LowerMode.mat{Mat{k, h, rest_m}, sr, tail}` takes `h` branch
# and simulates `Eval.redex(ds, q, Mat{k, h, rest_m}, Lab{j}) == Some{h}`.
def LP.lower_mat_hit_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat,
  +efuel: Nat,
  +ds: List<&2, Bk.Def>,
  +ctx: Lo.LowerCtx,
  +k: List<&2, Word(8n)>,
  +j: List<&2, Word(8n)>,
  +lid: U32,
  +q: Bk.Quan,
  +h: Bk.Term,
  +rest_m: Bk.Term,
  +sr: Nat,
  +tail_pos: Bool,
  +next_reg: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +sh: Ir.Bir.Stmt,
  +rh: Nat,
  +nrh: Nat,
  +ulh: Bool,
  +sm: Ir.Bir.Stmt,
  +rm: Nat,
  +nrm: Nat,
  +ulm: Bool,
  +regs1: List<&2, Word(64n)>,
  +mem1: List<&2, Word(8n)>,
  +res_t: Bk.Term,
  hlive: {El.Quan.live(q) == True{} : Bool},
  heq_jk: {Sd.Name.is_eq(j, k) == True{} : Bool},
  hlook: {Lo.Lower.lookup_name(Lo.Lower.ctx_labs(ctx), k) == Some{lid} : Maybe<&2, U32>},
  hscrut: LP.ValRel(Lo.Lower.ctx_labs(ctx), mem, Sm.Sem.reg_get(regs, sr), Bk.Term.Lab{j}),
  hh_lo: {Lo.Lower.go(fuel, Lo.LowerMode.expr{h, tail_pos}, ctx, next_reg) == Lo.LowerOut{True{}, sh, rh, nrh, ulh} : Lo.LowerOut},
  hm_lo: {Lo.Lower.go(fuel, Lo.LowerMode.mat{rest_m, sr, tail_pos}, ctx, next_reg) == Lo.LowerOut{True{}, sm, rm, nrm, ulm} : Lo.LowerOut},
  hh_ex: {Sm.Sem.exec(~on_call, 1n+efuel, sh, regs, mem) == Sm.Bir.Step.cont{regs1, mem1} : Sm.Bir.Step},
  hrel_res: LP.ValRel(Lo.Lower.ctx_labs(ctx), mem1, Sm.Sem.reg_get(regs1, rh), res_t)
) ->
  {Lo.Lower.go(1n+fuel, Lo.LowerMode.mat{Bk.Term.Mat{k, h, rest_m}, sr, tail_pos}, ctx, next_reg)
    == Lo.LowerOut{True{}, LP.mat_stmt(sr, lid, sh, rh, sm, rm, Nat.max(nrh, nrm)), Nat.max(nrh, nrm), 1n+Nat.max(nrh, nrm), ulh || ulm} : Lo.LowerOut} &
  {Sm.Sem.exec(~on_call, 3n+efuel, LP.mat_stmt(sr, lid, sh, rh, sm, rm, Nat.max(nrh, nrm)), regs, mem)
    == Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, Nat.max(nrh, nrm), Sm.Sem.reg_get(regs1, rh)), mem1} : Sm.Bir.Step} &
  {El.Eval.redex(ds, q, Bk.Term.Mat{k, h, rest_m}, Bk.Term.Lab{j}) == Some{h} : Maybe<Bk.Term>} &
  LP.ValRel(Lo.Lower.ctx_labs(ctx), mem1, Sm.Sem.reg_get(Sm.Sem.reg_set(regs1, Nat.max(nrh, nrm), Sm.Sem.reg_get(regs1, rh)), Nat.max(nrh, nrm)), res_t):
  (+id_j, (hlook_j, hv_j)) = hscrut
  +dst = Nat.max(nrh, nrm)
  +cond = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{sr}, Lo.Lower.imm_lab(lid)} : Ir.Bir.Expr}
  +s = {Ir.Bir.Stmt.if{cond, Ir.Bir.Stmt.seq{sh, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rh}}}, Ir.Bir.Stmt.seq{sm, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rm}}}} : Ir.Bir.Stmt}
  LP.dup_eq(Maybe<&2, U32>, Lo.Lower.lookup_name(Lo.Lower.ctx_labs(ctx), k), Some{lid}, hlook,
    {Lo.Lower.go(1n+fuel, Lo.LowerMode.mat{Bk.Term.Mat{k, h, rest_m}, sr, tail_pos}, ctx, next_reg)
      == Lo.LowerOut{True{}, s, dst, 1n+dst, ulh || ulm} : Lo.LowerOut} &
    {Sm.Sem.exec(~on_call, 3n+efuel, s, regs, mem) == Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, dst, Sm.Sem.reg_get(regs1, rh)), mem1} : Sm.Bir.Step} &
    {El.Eval.redex(ds, q, Bk.Term.Mat{k, h, rest_m}, Bk.Term.Lab{j}) == Some{h} : Maybe<Bk.Term>} &
    LP.ValRel(Lo.Lower.ctx_labs(ctx), mem1, Sm.Sem.reg_get(Sm.Sem.reg_set(regs1, dst, Sm.Sem.reg_get(regs1, rh)), dst), res_t))(
    hl1 => hl2 =>
    LP.dup_eq(Bool, Sd.Name.is_eq(j, k), True{}, heq_jk,
      {Lo.Lower.go(1n+fuel, Lo.LowerMode.mat{Bk.Term.Mat{k, h, rest_m}, sr, tail_pos}, ctx, next_reg)
        == Lo.LowerOut{True{}, s, dst, 1n+dst, ulh || ulm} : Lo.LowerOut} &
      {Sm.Sem.exec(~on_call, 3n+efuel, s, regs, mem) == Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, dst, Sm.Sem.reg_get(regs1, rh)), mem1} : Sm.Bir.Step} &
      {El.Eval.redex(ds, q, Bk.Term.Mat{k, h, rest_m}, Bk.Term.Lab{j}) == Some{h} : Maybe<Bk.Term>} &
      LP.ValRel(Lo.Lower.ctx_labs(ctx), mem1, Sm.Sem.reg_get(Sm.Sem.reg_set(regs1, dst, Sm.Sem.reg_get(regs1, rh)), dst), res_t))(
      heq1 => heq2 =>
        +jeqk = LP.name_eq_implies(j, k, heq1)
        +hids = Equal.trans(Maybe<&2, U32>, Some{id_j}, Lo.Lower.lookup_name(Lo.Lower.ctx_labs(ctx), j), Some{lid},
          Equal.sym(Maybe<&2, U32>, Lo.Lower.lookup_name(Lo.Lower.ctx_labs(ctx), j), Some{id_j}, hlook_j),
          (%Equal.sym(List<&2, Word(8n)>, j, k, jeqk) : {Lo.Lower.lookup_name(Lo.Lower.ctx_labs(ctx), _) == Some{lid} : Maybe<&2, U32>}; hl2))
        +id_eq = LP.some_inj(U32, id_j, lid, hids)
        +vsr_eq = Equal.trans(Word(64n), Sm.Sem.reg_get(regs, sr), Vl.Val.pack_imm(Lo.Lower.w64(id_j), Vl.Val.tag.lab()),
          Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab()), hv_j,
          Equal.cong(U32, Word(64n), u => Vl.Val.pack_imm(Lo.Lower.w64(u), Vl.Val.tag.lab()), id_j, lid, id_eq))
        +w_lid = Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab())
        +hcond = Equal.trans(Bool,
          Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, Sm.Sem.reg_get(regs, sr), w_lid)))),
          Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, w_lid, w_lid)))),
          True{},
          Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, w, w_lid)))),
            Sm.Sem.reg_get(regs, sr), w_lid, vsr_eq),
          Equal.cong(Cmp, Bool, c => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(c))),
            Word.cmp(64n, w_lid, w_lid), EQ{}, LP.word_cmp_refl(64n, w_lid)))
        +hgo = Equal.trans(Lo.LowerOut,
          Lo.Lower.go(1n+fuel, Lo.LowerMode.mat{Bk.Term.Mat{k, h, rest_m}, sr, tail_pos}, ctx, next_reg),
          Lo.Lower.mat_if(Some{lid}, sr, Lo.Lower.go(fuel, Lo.LowerMode.expr{h, tail_pos}, ctx, next_reg), Lo.Lower.go(fuel, Lo.LowerMode.mat{rest_m, sr, tail_pos}, ctx, next_reg), next_reg),
          Lo.LowerOut{True{}, s, dst, 1n+dst, ulh || ulm},
          Equal.cong(Maybe<&2, U32>, Lo.LowerOut, m => Lo.Lower.mat_if(m, sr, Lo.Lower.go(fuel, Lo.LowerMode.expr{h, tail_pos}, ctx, next_reg), Lo.Lower.go(fuel, Lo.LowerMode.mat{rest_m, sr, tail_pos}, ctx, next_reg), next_reg),
            Lo.Lower.lookup_name(Lo.Lower.ctx_labs(ctx), k), Some{lid}, hl1),
          Equal.trans(Lo.LowerOut,
            Lo.Lower.mat_if(Some{lid}, sr, Lo.Lower.go(fuel, Lo.LowerMode.expr{h, tail_pos}, ctx, next_reg), Lo.Lower.go(fuel, Lo.LowerMode.mat{rest_m, sr, tail_pos}, ctx, next_reg), next_reg),
            Lo.Lower.mat_if(Some{lid}, sr, Lo.LowerOut{True{}, sh, rh, nrh, ulh}, Lo.Lower.go(fuel, Lo.LowerMode.mat{rest_m, sr, tail_pos}, ctx, next_reg), next_reg),
            Lo.LowerOut{True{}, s, dst, 1n+dst, ulh || ulm},
            Equal.cong(Lo.LowerOut, Lo.LowerOut, o => Lo.Lower.mat_if(Some{lid}, sr, o, Lo.Lower.go(fuel, Lo.LowerMode.mat{rest_m, sr, tail_pos}, ctx, next_reg), next_reg),
              Lo.Lower.go(fuel, Lo.LowerMode.expr{h, tail_pos}, ctx, next_reg), Lo.LowerOut{True{}, sh, rh, nrh, ulh}, hh_lo),
            Equal.cong(Lo.LowerOut, Lo.LowerOut, o => Lo.Lower.mat_if(Some{lid}, sr, Lo.LowerOut{True{}, sh, rh, nrh, ulh}, o, next_reg),
              Lo.Lower.go(fuel, Lo.LowerMode.mat{rest_m, sr, tail_pos}, ctx, next_reg), Lo.LowerOut{True{}, sm, rm, nrm, ulm}, hm_lo)))
        +hsem = Equal.trans(Sm.Bir.Step,
          Sm.Sem.exec(~on_call, 3n+efuel, s, regs, mem),
          Sm.Sem.exec(~on_call, 2n+efuel, Ir.Bir.Stmt.seq{sh, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rh}}}, regs, mem),
          Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, dst, Sm.Sem.reg_get(regs1, rh)), mem1},
          LP.sem_exec_if_true(~on_call, 2n+efuel, cond,
            Ir.Bir.Stmt.seq{sh, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rh}}},
            Ir.Bir.Stmt.seq{sm, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rm}}}, regs, mem, hcond),
          LP.sem_exec_seq(~on_call, 1n+efuel, sh, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rh}},
            regs, mem, regs1, mem1, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, dst, Sm.Sem.reg_get(regs1, rh)), mem1}, hh_ex, {==}))
        +hred = Equal.trans(Maybe<Bk.Term>,
          El.Eval.redex(ds, q, Bk.Term.Mat{k, h, rest_m}, Bk.Term.Lab{j}),
          Some{El.Eval.redex.pick(Sd.Name.is_eq(j, k), h, Bk.Term.App{q, rest_m, Bk.Term.Lab{j}})},
          Some{h},
          Equal.cong(Bool, Maybe<Bk.Term>, b => El.Eval.redex.if(b, El.Eval.redex.pick(Sd.Name.is_eq(j, k), h, Bk.Term.App{q, rest_m, Bk.Term.Lab{j}})),
            El.Quan.live(q), True{}, hlive),
          Equal.cong(Bool, Maybe<Bk.Term>, b => Some{El.Eval.redex.pick(b, h, Bk.Term.App{q, rest_m, Bk.Term.Lab{j}})},
            Sd.Name.is_eq(j, k), True{}, heq2))
        (hgo, (hsem, (hred,
          (%Equal.sym(Word(64n), Sm.Sem.reg_get(Sm.Sem.reg_set(regs1, dst, Sm.Sem.reg_get(regs1, rh)), dst), Sm.Sem.reg_get(regs1, rh),
            Bp.BirP.reg_get_set_same(regs1, dst, Sm.Sem.reg_get(regs1, rh))) :
            LP.ValRel(Lo.Lower.ctx_labs(ctx), mem1, _, res_t);
            hrel_res))))))

# Non-matching label: `LowerMode.mat{Mat{k, h, rest_m}, sr, tail}` takes `rest_m`
# branch and simulates `Eval.redex(ds, q, Mat{k, h, rest_m}, Lab{j}) == Some{App{q, rest_m, Lab{j}}}`.
def LP.lower_mat_miss_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat,
  +efuel: Nat,
  +ds: List<&2, Bk.Def>,
  +ctx: Lo.LowerCtx,
  +k: List<&2, Word(8n)>,
  +j: List<&2, Word(8n)>,
  +lid: U32,
  +id_j: U32,
  +q: Bk.Quan,
  +h: Bk.Term,
  +rest_m: Bk.Term,
  +sr: Nat,
  +tail_pos: Bool,
  +next_reg: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +sh: Ir.Bir.Stmt,
  +rh: Nat,
  +nrh: Nat,
  +ulh: Bool,
  +sm: Ir.Bir.Stmt,
  +rm: Nat,
  +nrm: Nat,
  +ulm: Bool,
  +regs1: List<&2, Word(64n)>,
  +mem1: List<&2, Word(8n)>,
  +res_t: Bk.Term,
  hlive: {El.Quan.live(q) == True{} : Bool},
  hne_jk: {Sd.Name.is_eq(j, k) == False{} : Bool},
  hne_id: {id_j != lid : U32},
  hlook: {Lo.Lower.lookup_name(Lo.Lower.ctx_labs(ctx), k) == Some{lid} : Maybe<&2, U32>},
  hvsr: {Sm.Sem.reg_get(regs, sr) == Vl.Val.pack_imm(Lo.Lower.w64(id_j), Vl.Val.tag.lab()) : Word(64n)},
  hh_lo: {Lo.Lower.go(fuel, Lo.LowerMode.expr{h, tail_pos}, ctx, next_reg) == Lo.LowerOut{True{}, sh, rh, nrh, ulh} : Lo.LowerOut},
  hm_lo: {Lo.Lower.go(fuel, Lo.LowerMode.mat{rest_m, sr, tail_pos}, ctx, next_reg) == Lo.LowerOut{True{}, sm, rm, nrm, ulm} : Lo.LowerOut},
  hm_ex: {Sm.Sem.exec(~on_call, 1n+efuel, sm, regs, mem) == Sm.Bir.Step.cont{regs1, mem1} : Sm.Bir.Step},
  hrel_res: LP.ValRel(Lo.Lower.ctx_labs(ctx), mem1, Sm.Sem.reg_get(regs1, rm), res_t)
) ->
  {Lo.Lower.go(1n+fuel, Lo.LowerMode.mat{Bk.Term.Mat{k, h, rest_m}, sr, tail_pos}, ctx, next_reg)
    == Lo.LowerOut{True{}, LP.mat_stmt(sr, lid, sh, rh, sm, rm, Nat.max(nrh, nrm)), Nat.max(nrh, nrm), 1n+Nat.max(nrh, nrm), ulh || ulm} : Lo.LowerOut} &
  {Sm.Sem.exec(~on_call, 3n+efuel, LP.mat_stmt(sr, lid, sh, rh, sm, rm, Nat.max(nrh, nrm)), regs, mem)
    == Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, Nat.max(nrh, nrm), Sm.Sem.reg_get(regs1, rm)), mem1} : Sm.Bir.Step} &
  {El.Eval.redex(ds, q, Bk.Term.Mat{k, h, rest_m}, Bk.Term.Lab{j}) == Some{Bk.Term.App{q, rest_m, Bk.Term.Lab{j}}} : Maybe<Bk.Term>} &
  LP.ValRel(Lo.Lower.ctx_labs(ctx), mem1, Sm.Sem.reg_get(Sm.Sem.reg_set(regs1, Nat.max(nrh, nrm), Sm.Sem.reg_get(regs1, rm)), Nat.max(nrh, nrm)), res_t):
  +dst = Nat.max(nrh, nrm)
  +cond = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{sr}, Lo.Lower.imm_lab(lid)} : Ir.Bir.Expr}
  +s = {Ir.Bir.Stmt.if{cond, Ir.Bir.Stmt.seq{sh, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rh}}}, Ir.Bir.Stmt.seq{sm, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rm}}}} : Ir.Bir.Stmt}
  +w_j = Vl.Val.pack_imm(Lo.Lower.w64(id_j), Vl.Val.tag.lab())
  +w_lid = Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab())
  hne64 = LP.imm_lab_ne(id_j, lid, hne_id)
  +hcmp = LP.word_cmp_ne_false(64n, w_j, w_lid, hne64)
  +hcond = Equal.trans(Bool,
    Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, Sm.Sem.reg_get(regs, sr), w_lid)))),
    Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, w_j, w_lid)))),
    False{},
    Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, w, w_lid)))),
      Sm.Sem.reg_get(regs, sr), w_j, hvsr),
    Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(b)),
      Cmp.is_eq(Word.cmp(64n, w_j, w_lid)), False{}, hcmp))
  +hgo = Equal.trans(Lo.LowerOut,
    Lo.Lower.go(1n+fuel, Lo.LowerMode.mat{Bk.Term.Mat{k, h, rest_m}, sr, tail_pos}, ctx, next_reg),
    Lo.Lower.mat_if(Some{lid}, sr, Lo.Lower.go(fuel, Lo.LowerMode.expr{h, tail_pos}, ctx, next_reg), Lo.Lower.go(fuel, Lo.LowerMode.mat{rest_m, sr, tail_pos}, ctx, next_reg), next_reg),
    Lo.LowerOut{True{}, s, dst, 1n+dst, ulh || ulm},
    Equal.cong(Maybe<&2, U32>, Lo.LowerOut, m => Lo.Lower.mat_if(m, sr, Lo.Lower.go(fuel, Lo.LowerMode.expr{h, tail_pos}, ctx, next_reg), Lo.Lower.go(fuel, Lo.LowerMode.mat{rest_m, sr, tail_pos}, ctx, next_reg), next_reg),
      Lo.Lower.lookup_name(Lo.Lower.ctx_labs(ctx), k), Some{lid}, hlook),
    Equal.trans(Lo.LowerOut,
      Lo.Lower.mat_if(Some{lid}, sr, Lo.Lower.go(fuel, Lo.LowerMode.expr{h, tail_pos}, ctx, next_reg), Lo.Lower.go(fuel, Lo.LowerMode.mat{rest_m, sr, tail_pos}, ctx, next_reg), next_reg),
      Lo.Lower.mat_if(Some{lid}, sr, Lo.LowerOut{True{}, sh, rh, nrh, ulh}, Lo.Lower.go(fuel, Lo.LowerMode.mat{rest_m, sr, tail_pos}, ctx, next_reg), next_reg),
      Lo.LowerOut{True{}, s, dst, 1n+dst, ulh || ulm},
      Equal.cong(Lo.LowerOut, Lo.LowerOut, o => Lo.Lower.mat_if(Some{lid}, sr, o, Lo.Lower.go(fuel, Lo.LowerMode.mat{rest_m, sr, tail_pos}, ctx, next_reg), next_reg),
        Lo.Lower.go(fuel, Lo.LowerMode.expr{h, tail_pos}, ctx, next_reg), Lo.LowerOut{True{}, sh, rh, nrh, ulh}, hh_lo),
      Equal.cong(Lo.LowerOut, Lo.LowerOut, o => Lo.Lower.mat_if(Some{lid}, sr, Lo.LowerOut{True{}, sh, rh, nrh, ulh}, o, next_reg),
        Lo.Lower.go(fuel, Lo.LowerMode.mat{rest_m, sr, tail_pos}, ctx, next_reg), Lo.LowerOut{True{}, sm, rm, nrm, ulm}, hm_lo)))
  +hsem = Equal.trans(Sm.Bir.Step,
    Sm.Sem.exec(~on_call, 3n+efuel, s, regs, mem),
    Sm.Sem.exec(~on_call, 2n+efuel, Ir.Bir.Stmt.seq{sm, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rm}}}, regs, mem),
    Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, dst, Sm.Sem.reg_get(regs1, rm)), mem1},
    LP.sem_exec_if_false(~on_call, 2n+efuel, cond,
      Ir.Bir.Stmt.seq{sh, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rh}}},
      Ir.Bir.Stmt.seq{sm, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rm}}}, regs, mem, hcond),
    LP.sem_exec_seq(~on_call, 1n+efuel, sm, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rm}},
      regs, mem, regs1, mem1, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, dst, Sm.Sem.reg_get(regs1, rm)), mem1}, hm_ex, {==}))
  +hred = Equal.trans(Maybe<Bk.Term>,
    El.Eval.redex(ds, q, Bk.Term.Mat{k, h, rest_m}, Bk.Term.Lab{j}),
    Some{El.Eval.redex.pick(Sd.Name.is_eq(j, k), h, Bk.Term.App{q, rest_m, Bk.Term.Lab{j}})},
    Some{Bk.Term.App{q, rest_m, Bk.Term.Lab{j}}},
    Equal.cong(Bool, Maybe<Bk.Term>, b => El.Eval.redex.if(b, El.Eval.redex.pick(Sd.Name.is_eq(j, k), h, Bk.Term.App{q, rest_m, Bk.Term.Lab{j}})),
      El.Quan.live(q), True{}, hlive),
    Equal.cong(Bool, Maybe<Bk.Term>, b => Some{El.Eval.redex.pick(b, h, Bk.Term.App{q, rest_m, Bk.Term.Lab{j}})},
      Sd.Name.is_eq(j, k), False{}, hne_jk))
  (hgo, (hsem, (hred,
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(Sm.Sem.reg_set(regs1, dst, Sm.Sem.reg_get(regs1, rm)), dst), Sm.Sem.reg_get(regs1, rm),
      Bp.BirP.reg_get_set_same(regs1, dst, Sm.Sem.reg_get(regs1, rm))) :
      LP.ValRel(Lo.Lower.ctx_labs(ctx), mem1, _, res_t);
      hrel_res))))

# Exhausted Mat chain (`Efq{}`): halts with status 2
def LP.lower_mat_efq_halt(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat,
  +efuel: Nat,
  +ctx: Lo.LowerCtx,
  +sr: Nat,
  +tail_pos: Bool,
  +next_reg: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>
) ->
  {Lo.Lower.go(1n+fuel, Lo.LowerMode.mat{Bk.Term.Efq{}, sr, tail_pos}, ctx, next_reg)
    == Lo.LowerOut{True{}, Ir.Bir.Stmt.halt{2}, next_reg, 1n+next_reg, False{}} : Lo.LowerOut} &
  {Sm.Sem.exec(~on_call, 1n+efuel, Ir.Bir.Stmt.halt{2}, regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}:
  ({==}, {==})

# Dead Q0 application to Mat halts with status 2, matching `Eval.redex == None{}`
def LP.lower_app_mat_q0_halt(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat,
  +efuel: Nat,
  +ds: List<&2, Bk.Def>,
  +ctx: Lo.LowerCtx,
  +k: List<&2, Word(8n)>,
  +h: Bk.Term,
  +m: Bk.Term,
  +scrut: Bk.Term,
  +j: List<&2, Word(8n)>,
  +tail_pos: Bool,
  +next_reg: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>
) ->
  {Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Mat{k, h, m}, scrut}, tail_pos}, ctx, next_reg)
    == Lo.LowerOut{True{}, Ir.Bir.Stmt.halt{2}, next_reg, 1n+next_reg, False{}} : Lo.LowerOut} &
  {Sm.Sem.exec(~on_call, 1n+efuel, Ir.Bir.Stmt.halt{2}, regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step} &
  {El.Eval.redex(ds, Bk.Quan.Q0{}, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}) == None{} : Maybe<Bk.Term>}:
  ({==}, ({==}, {==}))

# Full `Lower.go` on `Bk.Term.App{q, Bk.Term.Mat{k, h, m}, scrut}` for live `q`:
# sequences `scrut` lowering with `LowerMode.mat` on `sr = out_reg(os)`!
def LP.lower_app_mat_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat,
  +efuel: Nat,
  +ctx: Lo.LowerCtx,
  +q: Bk.Quan,
  +k: List<&2, Word(8n)>,
  +h: Bk.Term,
  +m: Bk.Term,
  +scrut: Bk.Term,
  +tail_pos: Bool,
  +next_reg: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +ss: Ir.Bir.Stmt,
  +sr: Nat,
  +nrs: Nat,
  +uls: Bool,
  +sm: Ir.Bir.Stmt,
  +rm: Nat,
  +nrm: Nat,
  +ulm: Bool,
  +regs1: List<&2, Word(64n)>,
  +mem1: List<&2, Word(8n)>,
  +res: Sm.Bir.Step,
  hlive: {El.Quan.live(q) == True{} : Bool},
  hs_lo: {Lo.Lower.go(fuel, Lo.LowerMode.expr{scrut, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), next_reg)
          == Lo.LowerOut{True{}, ss, sr, nrs, uls} : Lo.LowerOut},
  hm_lo: {Lo.Lower.go(fuel, Lo.LowerMode.mat{Bk.Term.Mat{k, h, m}, sr, tail_pos}, ctx, nrs)
          == Lo.LowerOut{True{}, sm, rm, nrm, ulm} : Lo.LowerOut},
  hs_ex: {Sm.Sem.exec(~on_call, efuel, ss, regs, mem) == Sm.Bir.Step.cont{regs1, mem1} : Sm.Bir.Step},
  hm_ex: {Sm.Sem.exec(~on_call, efuel, sm, regs1, mem1) == res : Sm.Bir.Step}
) ->
  {Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.App{q, Bk.Term.Mat{k, h, m}, scrut}, tail_pos}, ctx, next_reg)
    == Lo.LowerOut{True{}, Ir.Bir.Stmt.seq{ss, sm}, rm, nrm, uls || ulm} : Lo.LowerOut} &
  {Sm.Sem.exec(~on_call, 1n+efuel, Ir.Bir.Stmt.seq{ss, sm}, regs, mem) == res : Sm.Bir.Step}:
  +hlive_lo = Equal.trans(Bool, Lo.Lower.is_live(q), El.Quan.live(q), True{}, LP.is_live_eq(q), hlive)
  +hgo = Equal.trans(Lo.LowerOut,
    Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.App{q, Bk.Term.Mat{k, h, m}, scrut}, tail_pos}, ctx, next_reg),
    Lo.Lower.seq2(Lo.Lower.go(fuel, Lo.LowerMode.expr{scrut, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), next_reg), +os =>
      Lo.Lower.go(fuel, Lo.LowerMode.mat{Bk.Term.Mat{k, h, m}, Lo.Lower.out_reg(os), tail_pos}, ctx, Lo.Lower.out_next(os))),
    Lo.LowerOut{True{}, Ir.Bir.Stmt.seq{ss, sm}, rm, nrm, uls || ulm},
    Equal.cong(Bool, Lo.LowerOut, b => Lo.Lower.live_guard(b, next_reg, _ =>
      Lo.Lower.seq2(Lo.Lower.go(fuel, Lo.LowerMode.expr{scrut, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), next_reg), +os =>
        Lo.Lower.go(fuel, Lo.LowerMode.mat{Bk.Term.Mat{k, h, m}, Lo.Lower.out_reg(os), tail_pos}, ctx, Lo.Lower.out_next(os)))),
      Lo.Lower.is_live(q), True{}, hlive_lo),
    Equal.trans(Lo.LowerOut,
      Lo.Lower.seq2(Lo.Lower.go(fuel, Lo.LowerMode.expr{scrut, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), next_reg), +os =>
        Lo.Lower.go(fuel, Lo.LowerMode.mat{Bk.Term.Mat{k, h, m}, Lo.Lower.out_reg(os), tail_pos}, ctx, Lo.Lower.out_next(os))),
      Lo.Lower.seq2.join(ss, uls, Lo.Lower.go(fuel, Lo.LowerMode.mat{Bk.Term.Mat{k, h, m}, sr, tail_pos}, ctx, nrs)),
      Lo.LowerOut{True{}, Ir.Bir.Stmt.seq{ss, sm}, rm, nrm, uls || ulm},
      Equal.cong(Lo.LowerOut, Lo.LowerOut, o => Lo.Lower.seq2(o, +os =>
        Lo.Lower.go(fuel, Lo.LowerMode.mat{Bk.Term.Mat{k, h, m}, Lo.Lower.out_reg(os), tail_pos}, ctx, Lo.Lower.out_next(os))),
        Lo.Lower.go(fuel, Lo.LowerMode.expr{scrut, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), next_reg),
        Lo.LowerOut{True{}, ss, sr, nrs, uls}, hs_lo),
      Equal.cong(Lo.LowerOut, Lo.LowerOut, o => Lo.Lower.seq2.join(ss, uls, o),
        Lo.Lower.go(fuel, Lo.LowerMode.mat{Bk.Term.Mat{k, h, m}, sr, tail_pos}, ctx, nrs),
        Lo.LowerOut{True{}, sm, rm, nrm, ulm}, hm_lo)))
  (hgo, LP.sem_exec_seq(~on_call, efuel, ss, sm, regs, mem, regs1, mem1, res, hs_ex, hm_ex))

# --- 5.9 Tup (fresh allocation, OOM halt, & RC-with-in-place-reuse!) ---

# Helper: `addr32(p, 0)` equals `p32 = Word.to_nat(32n, low(32, 32, p))`
def LP.addr32_zero(p: Word(64n)) ->
  {Sm.Sem.addr32(p, 0) == Word.to_nat(32n, Sd.Word.low(32n, 32n, p)) : Nat}:
  LP.nat_add_zero_r(Word.to_nat(32n, Sd.Word.low(32n, 32n, p)))

def LP.tup_mem(mem: List<&2, Word(8n)>, +p: Word(64n), q: Bk.Quan, va: Word(64n), vb: Word(64n)) -> List<&2, Word(8n)>:
  Sm.Sem.store64(Sm.Sem.store64(Sm.Sem.store64(mem, Sm.Sem.addr32(p, 0), Lo.Lower.tup_header(q)),
    Sm.Sem.addr32(p, 8), va), Sm.Sem.addr32(p, 16), vb)

# Fresh allocation path (`reuse = None{}`): when `rt_alloc(2)` returns a fresh
# non-null 8-byte aligned pointer `p` (with `dst != reg_a`, `dst != reg_b`),
# `Lower.emit_tup` writes `[p+0] = tup_header(q)`, `[p+8] = va`, `[p+16] = vb`,
# producing `LP.ValRel(labs, mem4, p, Bk.Term.Tup{q, a, b})`!
def LP.emit_tup_alloc_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +efuel: Nat,
  +labs: List<&2, Lo.NameEntry>,
  +q: Bk.Quan,
  +a: Bk.Term,
  +b: Bk.Term,
  +reg_a: Nat,
  +reg_b: Nat,
  +dst: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +p: Word(64n),
  +mem1: List<&2, Word(8n)>,
  halloc: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(2)], mem) == Sm.Bir.Step.ret{p, mem1} : Sm.Bir.Step},
  halign: {Sd.Word.low(3n, 61n, p) == Word.zero(3n) : Word(3n)},
  hnonnull: {Sd.Word.is_zero(64n, p) == False{} : Bool},
  hne_a: {Nat.is_eq(dst, reg_a) == False{} : Bool},
  hne_b: {Nat.is_eq(dst, reg_b) == False{} : Bool},
  hrela: LP.ValRel(labs, LP.tup_mem(mem1, p, q, Sm.Sem.reg_get(regs, reg_a), Sm.Sem.reg_get(regs, reg_b)),
    Sm.Sem.reg_get(regs, reg_a), a),
  hrelb: LP.ValRel(labs, LP.tup_mem(mem1, p, q, Sm.Sem.reg_get(regs, reg_a), Sm.Sem.reg_get(regs, reg_b)),
    Sm.Sem.reg_get(regs, reg_b), b)
) ->
  {Sm.Sem.exec(~on_call, 5n+efuel, LP.lower_out_stmt(Lo.Lower.emit_tup(None{}, q, reg_a, reg_b, dst)), regs, mem)
    == Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, p), LP.tup_mem(mem1, p, q, Sm.Sem.reg_get(regs, reg_a), Sm.Sem.reg_get(regs, reg_b))} : Sm.Bir.Step} &
  LP.ValRel(labs, LP.tup_mem(mem1, p, q, Sm.Sem.reg_get(regs, reg_a), Sm.Sem.reg_get(regs, reg_b)),
    Sm.Sem.reg_get(Sm.Sem.reg_set(regs, dst, p), dst), Bk.Term.Tup{q, a, b}):
  +va = Sm.Sem.reg_get(regs, reg_a)
  +vb = Sm.Sem.reg_get(regs, reg_b)
  +hdr = Lo.Lower.tup_header(q)
  +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, p))
  +m2 = Sm.Sem.store64(mem1, Sm.Sem.addr32(p, 0), hdr)
  +m3 = Sm.Sem.store64(m2, Sm.Sem.addr32(p, 8), va)
  +m4 = Sm.Sem.store64(m3, Sm.Sem.addr32(p, 16), vb)
  +regs1 = Sm.Sem.reg_set(regs, dst, p)
  +hget_dst = Bp.BirP.reg_get_set_same(regs, dst, p)
  +hget_a = Bp.BirP.reg_get_set_other(regs, dst, reg_a, p)(hne_a)
  +hget_b = Bp.BirP.reg_get_set_other(regs, dst, reg_b, p)(hne_b)
  LP.dup_eq(Bool, Sd.Word.is_zero(64n, p), False{}, hnonnull,
    {Sm.Sem.exec(~on_call, 5n+efuel, LP.lower_out_stmt(Lo.Lower.emit_tup(None{}, q, reg_a, reg_b, dst)), regs, mem)
      == Sm.Bir.Step.cont{regs1, m4} : Sm.Bir.Step} &
    LP.ValRel(labs, m4, Sm.Sem.reg_get(regs1, dst), Bk.Term.Tup{q, a, b}))(
    hnn1 => hnn2 =>
    LP.dup_eq(Word(64n), Sm.Sem.reg_get(regs1, dst), p, hget_dst,
      {Sm.Sem.exec(~on_call, 5n+efuel, LP.lower_out_stmt(Lo.Lower.emit_tup(None{}, q, reg_a, reg_b, dst)), regs, mem)
        == Sm.Bir.Step.cont{regs1, m4} : Sm.Bir.Step} &
      LP.ValRel(labs, m4, Sm.Sem.reg_get(regs1, dst), Bk.Term.Tup{q, a, b}))(
      hd1 => hd2 =>
      LP.dup_eq(Word(64n), Sm.Sem.reg_get(regs1, dst), p, hd1,
        {Sm.Sem.exec(~on_call, 5n+efuel, LP.lower_out_stmt(Lo.Lower.emit_tup(None{}, q, reg_a, reg_b, dst)), regs, mem)
          == Sm.Bir.Step.cont{regs1, m4} : Sm.Bir.Step} &
        LP.ValRel(labs, m4, Sm.Sem.reg_get(regs1, dst), Bk.Term.Tup{q, a, b}))(
        hd1a => hd1b =>
        LP.dup_eq(Word(64n), Sm.Sem.reg_get(regs1, dst), p, hd1a,
          {Sm.Sem.exec(~on_call, 5n+efuel, LP.lower_out_stmt(Lo.Lower.emit_tup(None{}, q, reg_a, reg_b, dst)), regs, mem)
            == Sm.Bir.Step.cont{regs1, m4} : Sm.Bir.Step} &
          LP.ValRel(labs, m4, Sm.Sem.reg_get(regs1, dst), Bk.Term.Tup{q, a, b}))(
          hd1c => hd1d =>
          +hcall = Equal.cong(Sm.Bir.Step, Sm.Bir.Step, r => Sm.Sem.exec.call_done(dst, regs, r),
            on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(2)], mem), Sm.Bir.Step.ret{p, mem1}, halloc)
          +hcond = Equal.trans(Bool,
            Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs1, dst)))),
            Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, p))),
            False{},
            Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
              Sm.Sem.reg_get(regs1, dst), p, hd1c),
            Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(b)),
              Sd.Word.is_zero(64n, p), False{}, hnn1))
          +s0 = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}} : Ir.Bir.Stmt}
          +s8 = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.get{reg_a}} : Ir.Bir.Stmt}
          +s16 = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 16, Ir.Bir.Expr.get{reg_b}} : Ir.Bir.Stmt}
          +hs0 = Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{regs1, Sm.Sem.store64(mem1, Sm.Sem.addr32(w, 0), hdr)},
            Sm.Sem.reg_get(regs1, dst), p, hd1d)
          +hs8 = Equal.trans(Sm.Bir.Step,
            Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m2, Sm.Sem.addr32(Sm.Sem.reg_get(regs1, dst), 8), Sm.Sem.reg_get(regs1, reg_a))},
            Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m2, Sm.Sem.addr32(p, 8), Sm.Sem.reg_get(regs1, reg_a))},
            Sm.Bir.Step.cont{regs1, m3},
            Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m2, Sm.Sem.addr32(w, 8), Sm.Sem.reg_get(regs1, reg_a))},
              Sm.Sem.reg_get(regs1, dst), p, hd1b),
            Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m2, Sm.Sem.addr32(p, 8), w)},
              Sm.Sem.reg_get(regs1, reg_a), va, hget_a))
          LP.dup_eq(Word(64n), Sm.Sem.reg_get(regs1, dst), p, hd2,
            {Sm.Sem.exec(~on_call, 5n+efuel, LP.lower_out_stmt(Lo.Lower.emit_tup(None{}, q, reg_a, reg_b, dst)), regs, mem)
              == Sm.Bir.Step.cont{regs1, m4} : Sm.Bir.Step} &
            LP.ValRel(labs, m4, Sm.Sem.reg_get(regs1, dst), Bk.Term.Tup{q, a, b}))(
            hd2a => hd2b =>
            +he16 = Equal.trans(Sm.Bir.Step,
              Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m3, Sm.Sem.addr32(Sm.Sem.reg_get(regs1, dst), 16), Sm.Sem.reg_get(regs1, reg_b))},
              Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m3, Sm.Sem.addr32(p, 16), Sm.Sem.reg_get(regs1, reg_b))},
              Sm.Bir.Step.cont{regs1, m4},
              Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m3, Sm.Sem.addr32(w, 16), Sm.Sem.reg_get(regs1, reg_b))},
                Sm.Sem.reg_get(regs1, dst), p, hd2a),
              Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m3, Sm.Sem.addr32(p, 16), w)},
                Sm.Sem.reg_get(regs1, reg_b), vb, hget_b))
            +ha0 = LP.addr32_zero(p)
            +hld0 = Equal.trans(Word(64n),
              Sm.Sem.load64(m4, Sm.Sem.addr32(p, 0)),
              Sm.Sem.load64(m2, Sm.Sem.addr32(p, 0)),
              Vl.Node.header(1, Vl.NodeKind.tup{}, LP.tup_flags(q), 2),
              (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) :
                {Sm.Sem.load64(Sm.Sem.store64(Sm.Sem.store64(m2, Nat.add(p0, 8n), va), Nat.add(p0, 16n), vb), _)
                  == Sm.Sem.load64(m2, _) : Word(64n)};
               Equal.trans(Word(64n),
                Sm.Sem.load64(Sm.Sem.store64(Sm.Sem.store64(m2, Nat.add(p0, 8n), va), Nat.add(p0, 16n), vb), p0),
                Sm.Sem.load64(Sm.Sem.store64(m2, Nat.add(p0, 8n), va), p0),
                Sm.Sem.load64(m2, p0),
                LP.load64_store64_plus16(Sm.Sem.store64(m2, Nat.add(p0, 8n), va), p0, vb),
                LP.load64_store64_plus8(m2, p0, va))),
              Equal.trans(Word(64n),
                Sm.Sem.load64(m2, Sm.Sem.addr32(p, 0)),
                hdr,
                Vl.Node.header(1, Vl.NodeKind.tup{}, LP.tup_flags(q), 2),
                Bp.BirP.load64_store64_same(mem1, Sm.Sem.addr32(p, 0), hdr),
                LP.tup_header_eq(q)))
            +hld8 = Equal.trans(Word(64n),
              Sm.Sem.load64(m4, Sm.Sem.addr32(p, 8)),
              Sm.Sem.load64(m3, Sm.Sem.addr32(p, 8)),
              va,
              LP.load64_store64_8_16(m3, p0, vb),
              Bp.BirP.load64_store64_same(m2, Sm.Sem.addr32(p, 8), va))
            +hld16 = Bp.BirP.load64_store64_same(m3, Sm.Sem.addr32(p, 16), vb)
            +hstores = LP.sem_exec_seq(~on_call, 2n+efuel, s0, Ir.Bir.Stmt.seq{s8, s16}, regs1, mem1, regs1, m2, Sm.Bir.Step.cont{regs1, m4},
              hs0, LP.sem_exec_seq(~on_call, 1n+efuel, s8, s16, regs1, m2, regs1, m3, Sm.Bir.Step.cont{regs1, m4}, hs8, he16))
            +hif = Equal.trans(Sm.Bir.Step,
              Sm.Sem.exec(~on_call, 4n+efuel, Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.seq{s0, Ir.Bir.Stmt.seq{s8, s16}}}, regs1, mem1),
              Sm.Sem.exec(~on_call, 3n+efuel, Ir.Bir.Stmt.seq{s0, Ir.Bir.Stmt.seq{s8, s16}}, regs1, mem1),
              Sm.Bir.Step.cont{regs1, m4},
              LP.sem_exec_if_false(~on_call, 3n+efuel, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.seq{s0, Ir.Bir.Stmt.seq{s8, s16}}, regs1, mem1, hcond),
              hstores)
            +hfull = LP.sem_exec_seq(~on_call, 4n+efuel,
              Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(2)}], dst},
              Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.seq{s0, Ir.Bir.Stmt.seq{s8, s16}}},
              regs, mem, regs1, mem1, Sm.Bir.Step.cont{regs1, m4}, hcall, hif)
            (hfull,
              (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs1, dst), p, hd2b) : LP.ValRel(labs, m4, _, Bk.Term.Tup{q, a, b});
               (1, ({==}, (halign, (hnn2, (hld0,
                 ((%Equal.sym(Word(64n), Sm.Sem.load64(m4, Sm.Sem.addr32(p, 8)), va, hld8) : LP.ValRel(labs, m4, _, a); hrela),
                  (%Equal.sym(Word(64n), Sm.Sem.load64(m4, Sm.Sem.addr32(p, 16)), vb, hld16) : LP.ValRel(labs, m4, _, b); hrelb)))))))))
              )))))

# OOM path (`reuse = None{}`): when `rt_alloc(2)` returns 0, `Lower.emit_tup` halts with status 1
def LP.emit_tup_oom_halt(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +efuel: Nat,
  +q: Bk.Quan,
  +reg_a: Nat,
  +reg_b: Nat,
  +dst: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +mem1: List<&2, Word(8n)>,
  halloc: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(2)], mem) == Sm.Bir.Step.ret{Word.zero(64n), mem1} : Sm.Bir.Step}
) ->
  {Sm.Sem.exec(~on_call, 3n+efuel, LP.lower_out_stmt(Lo.Lower.emit_tup(None{}, q, reg_a, reg_b, dst)), regs, mem)
    == Sm.Bir.Step.halt{1, mem1} : Sm.Bir.Step}:
  +regs1 = Sm.Sem.reg_set(regs, dst, Word.zero(64n))
  +hcall = Equal.cong(Sm.Bir.Step, Sm.Bir.Step, r => Sm.Sem.exec.call_done(dst, regs, r),
    on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(2)], mem), Sm.Bir.Step.ret{Word.zero(64n), mem1}, halloc)
  +hcond = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
    Sm.Sem.reg_get(regs1, dst), Word.zero(64n), Bp.BirP.reg_get_set_same(regs, dst, Word.zero(64n)))
  +hdr = Lo.Lower.tup_header(q)
  +body = Ir.Bir.do([
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}},
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.get{reg_a}},
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 16, Ir.Bir.Expr.get{reg_b}}
  ])
  LP.sem_exec_seq(~on_call, 2n+efuel,
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(2)}], dst},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, body},
    regs, mem, regs1, mem1, Sm.Bir.Step.halt{1, mem1},
    hcall,
    LP.sem_exec_if_true(~on_call, 1n+efuel, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, body, regs1, mem1, hcond))

# Full `Lower.go` on `Bk.Term.Tup{q, a, b}` composing `a`, `b`, and `Lower.emit_tup`
def LP.lower_tup_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat,
  +efuel: Nat,
  +ctx: Lo.LowerCtx,
  +q: Bk.Quan,
  +a: Bk.Term,
  +b: Bk.Term,
  +tail_pos: Bool,
  +next_reg: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +sa: Ir.Bir.Stmt,
  +ra: Nat,
  +nra: Nat,
  +ula: Bool,
  +sb: Ir.Bir.Stmt,
  +rb: Nat,
  +nrb: Nat,
  +ulb: Bool,
  +regs1: List<&2, Word(64n)>,
  +mem1: List<&2, Word(8n)>,
  +regs2: List<&2, Word(64n)>,
  +mem2: List<&2, Word(8n)>,
  +res: Sm.Bir.Step,
  ha_lo: {Lo.Lower.go(fuel, Lo.LowerMode.expr{a, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), next_reg)
          == Lo.LowerOut{True{}, sa, ra, nra, ula} : Lo.LowerOut},
  hb_lo: {Lo.Lower.go(fuel, Lo.LowerMode.expr{b, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), nra)
          == Lo.LowerOut{True{}, sb, rb, nrb, ulb} : Lo.LowerOut},
  ha_ex: {Sm.Sem.exec(~on_call, 1n+efuel, sa, regs, mem) == Sm.Bir.Step.cont{regs1, mem1} : Sm.Bir.Step},
  hb_ex: {Sm.Sem.exec(~on_call, efuel, sb, regs1, mem1) == Sm.Bir.Step.cont{regs2, mem2} : Sm.Bir.Step},
  ht_ex: {Sm.Sem.exec(~on_call, efuel, LP.lower_out_stmt(Lo.Lower.emit_tup(Lo.Lower.ctx_reuse(ctx), q, ra, rb, nrb)), regs2, mem2) == res : Sm.Bir.Step}
) ->
  {Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.Tup{q, a, b}, tail_pos}, ctx, next_reg)
    == Lo.Lower.seq2.join(sa, ula, Lo.Lower.seq2.join(sb, ulb, Lo.Lower.emit_tup(Lo.Lower.ctx_reuse(ctx), q, ra, rb, nrb))) : Lo.LowerOut} &
  {Sm.Sem.exec(~on_call, 2n+efuel,
    Ir.Bir.Stmt.seq{sa, Ir.Bir.Stmt.seq{sb, LP.lower_out_stmt(Lo.Lower.emit_tup(Lo.Lower.ctx_reuse(ctx), q, ra, rb, nrb))}},
    regs, mem) == res : Sm.Bir.Step}:
  +hgo = Equal.trans(Lo.LowerOut,
    Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.Tup{q, a, b}, tail_pos}, ctx, next_reg),
    Lo.Lower.seq2.join(sa, ula, Lo.Lower.seq2(Lo.Lower.go(fuel, Lo.LowerMode.expr{b, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), nra),
      +ob => Lo.Lower.emit_tup(Lo.Lower.ctx_reuse(ctx), q, ra, Lo.Lower.out_reg(ob), Lo.Lower.out_next(ob)))),
    Lo.Lower.seq2.join(sa, ula, Lo.Lower.seq2.join(sb, ulb, Lo.Lower.emit_tup(Lo.Lower.ctx_reuse(ctx), q, ra, rb, nrb))),
    Equal.cong(Lo.LowerOut, Lo.LowerOut, o => Lo.Lower.seq2(o, +oa =>
      Lo.Lower.seq2(Lo.Lower.go(fuel, Lo.LowerMode.expr{b, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), Lo.Lower.out_next(oa)), +ob =>
        Lo.Lower.emit_tup(Lo.Lower.ctx_reuse(ctx), q, Lo.Lower.out_reg(oa), Lo.Lower.out_reg(ob), Lo.Lower.out_next(ob)))),
      Lo.Lower.go(fuel, Lo.LowerMode.expr{a, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), next_reg),
      Lo.LowerOut{True{}, sa, ra, nra, ula}, ha_lo),
    Equal.cong(Lo.LowerOut, Lo.LowerOut, o => Lo.Lower.seq2.join(sa, ula, Lo.Lower.seq2(o,
      +ob => Lo.Lower.emit_tup(Lo.Lower.ctx_reuse(ctx), q, ra, Lo.Lower.out_reg(ob), Lo.Lower.out_next(ob)))),
      Lo.Lower.go(fuel, Lo.LowerMode.expr{b, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), nra),
      Lo.LowerOut{True{}, sb, rb, nrb, ulb}, hb_lo))
  +st = LP.lower_out_stmt(Lo.Lower.emit_tup(Lo.Lower.ctx_reuse(ctx), q, ra, rb, nrb))
  +hsem = LP.sem_exec_seq(~on_call, 1n+efuel, sa, Ir.Bir.Stmt.seq{sb, st}, regs, mem, regs1, mem1, res,
    ha_ex, LP.sem_exec_seq(~on_call, efuel, sb, st, regs1, mem1, regs2, mem2, res, hb_ex, ht_ex))
  (hgo, hsem)

# --- 5.10 Prj (field destructuring + Eval.redex simulation) ---

def LP.prj_load_stmt(+sr: Nat, +next_reg: Nat) -> Ir.Bir.Stmt:
  Ir.Bir.do([
    Ir.Bir.Stmt.set{next_reg, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 8}},
    Ir.Bir.Stmt.set{1n+next_reg, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 16}}
  ])

def LP.prj_regs(+regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +sr: Nat, +next_reg: Nat) -> List<&2, Word(64n)>:
  Sm.Sem.reg_set(
    Sm.Sem.reg_set(regs, next_reg, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 8))),
    1n+next_reg, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 16)))

# `Lower.prj_body` loads field `a` at `[sr+8]` into `ra = next_reg` and field
# `b` at `[sr+16]` into `rb = 1n+next_reg`, preserving `LP.ValRel` for both fields!
def LP.lower_prj_body_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~body_fn: Nat -> Nat -> Nat -> Lo.LowerOut,
  +efuel: Nat,
  +labs: List<&2, Lo.NameEntry>,
  +sr: Nat,
  +next_reg: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +r: Bk.Quan,
  +a: Bk.Term,
  +b: Bk.Term,
  +sb: Ir.Bir.Stmt,
  +rb_out: Nat,
  +nrb: Nat,
  +ulb: Bool,
  +res: Sm.Bir.Step,
  hne_sr: {Nat.is_eq(next_reg, sr) == False{} : Bool},
  hbf: {body_fn(next_reg, 1n+next_reg, 2n+next_reg) == Lo.LowerOut{True{}, sb, rb_out, nrb, ulb} : Lo.LowerOut},
  hrel_tup: LP.ValRel(labs, mem, Sm.Sem.reg_get(regs, sr), Bk.Term.Tup{r, a, b}),
  +hex_b: {Sm.Sem.exec(~on_call, 2n+efuel, sb, LP.prj_regs(regs, mem, sr, next_reg), mem) == res : Sm.Bir.Step}
) ->
  {Lo.Lower.prj_body(sr, next_reg, body_fn)
    == Lo.LowerOut{True{}, Ir.Bir.Stmt.seq{LP.prj_load_stmt(sr, next_reg), sb}, rb_out, nrb, ulb} : Lo.LowerOut} &
  {Sm.Sem.exec(~on_call, 3n+efuel, Ir.Bir.Stmt.seq{LP.prj_load_stmt(sr, next_reg), sb}, regs, mem) == res : Sm.Bir.Step} &
  LP.ValRel(labs, mem, Sm.Sem.reg_get(LP.prj_regs(regs, mem, sr, next_reg), next_reg), a) &
  LP.ValRel(labs, mem, Sm.Sem.reg_get(LP.prj_regs(regs, mem, sr, next_reg), 1n+next_reg), b):
  (_, (_, (_, (_, (_, (hrela, hrelb)))))) = hrel_tup
  +va = Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 8))
  +vb = Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 16))
  +regs1 = Sm.Sem.reg_set(regs, next_reg, va)
  +regs2 = Sm.Sem.reg_set(regs1, 1n+next_reg, vb)
  +s_a = {Ir.Bir.Stmt.set{next_reg, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 8}} : Ir.Bir.Stmt}
  +s_b = {Ir.Bir.Stmt.set{1n+next_reg, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 16}} : Ir.Bir.Stmt}
  +hgo = Equal.cong(Lo.LowerOut, Lo.LowerOut, o => Lo.Lower.seq2.join(Ir.Bir.Stmt.seq{s_a, s_b}, False{}, o),
    body_fn(next_reg, 1n+next_reg, 2n+next_reg), Lo.LowerOut{True{}, sb, rb_out, nrb, ulb}, hbf)
  +hget_sr = Bp.BirP.reg_get_set_other(regs, next_reg, sr, va)(hne_sr)
  +hsb = Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, 1n+next_reg, Sm.Sem.load64(mem, Sm.Sem.addr32(w, 16))), mem},
    Sm.Sem.reg_get(regs1, sr), Sm.Sem.reg_get(regs, sr), hget_sr)
  +hload = LP.sem_exec_seq(~on_call, 1n+efuel, s_a, s_b, regs, mem, regs1, mem, Sm.Bir.Step.cont{regs2, mem}, {==}, hsb)
  +hsem = LP.sem_exec_seq(~on_call, 2n+efuel, Ir.Bir.Stmt.seq{s_a, s_b}, sb, regs, mem, regs2, mem, res, hload, hex_b)
  +hne_ab = Bp.BirP.lt_ne(next_reg, 1n+next_reg, Bp.BirP.lt_succ_self(next_reg))
  +hget_ra = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, next_reg), Sm.Sem.reg_get(regs1, next_reg), va,
    Bp.BirP.reg_get_set_other(regs1, 1n+next_reg, next_reg, vb)(hne_ab),
    Bp.BirP.reg_get_set_same(regs, next_reg, va))
  +hget_rb = Bp.BirP.reg_get_set_same(regs1, 1n+next_reg, vb)
  (hgo, (hsem,
    ((%Equal.sym(Word(64n), Sm.Sem.reg_get(regs2, next_reg), va, hget_ra) : LP.ValRel(labs, mem, _, a); hrela),
     (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs2, 1n+next_reg), vb, hget_rb) : LP.ValRel(labs, mem, _, b); hrelb))))

# Dead Q0 application to Prj halts with status 2, matching `Eval.redex == None{}`
def LP.lower_app_prj_q0_halt(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat,
  +efuel: Nat,
  +ds: List<&2, Bk.Def>,
  +ctx: Lo.LowerCtx,
  +p1: Bk.Quan,
  +p2: Bk.Quan,
  +body: Bk.Term,
  +scrut: Bk.Term,
  +r: Bk.Quan,
  +a: Bk.Term,
  +b: Bk.Term,
  +tail_pos: Bool,
  +next_reg: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>
) ->
  {Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Lam{p2, body}}}, scrut}, tail_pos}, ctx, next_reg)
    == Lo.LowerOut{True{}, Ir.Bir.Stmt.halt{2}, next_reg, 1n+next_reg, False{}} : Lo.LowerOut} &
  {Sm.Sem.exec(~on_call, 1n+efuel, Ir.Bir.Stmt.halt{2}, regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step} &
  {El.Eval.redex(ds, Bk.Quan.Q0{}, Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Lam{p2, body}}}, Bk.Term.Tup{r, a, b}) == None{} : Maybe<Bk.Term>}:
  ({==}, ({==}, {==}))

# Eval.redex for live Prj on Tup
def LP.eval_redex_prj_live(
  +ds: List<&2, Bk.Def>,
  +q: Bk.Quan,
  +h: Bk.Term,
  +r: Bk.Quan,
  +a: Bk.Term,
  +b: Bk.Term,
  hlive: {El.Quan.live(q) == True{} : Bool}
) ->
  {El.Eval.redex(ds, q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b})
    == Some{Bk.Term.App{q, Bk.Term.App{El.Quan.fld(r, q), h, a}, b}} : Maybe<Bk.Term>}:
  %Equal.sym(Bool, El.Quan.live(q), True{}, hlive) :
    {El.Eval.redex.if(_, Bk.Term.App{q, Bk.Term.App{El.Quan.fld(r, q), h, a}, b})
      == Some{Bk.Term.App{q, Bk.Term.App{El.Quan.fld(r, q), h, a}, b}} : Maybe<Bk.Term>}
  {==}

# Full `Lower.go` on live `Bk.Term.App{q, Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Lam{p2, body}}}, scrut}`:
# evaluates `scrut` -> loads `ra, rb` -> executes `body` with `reuse_reg = Some{sr}` & `env = [rb, ra, ...]`!
def LP.lower_app_prj_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat,
  +efuel: Nat,
  +ctx: Lo.LowerCtx,
  +q: Bk.Quan,
  +p1: Bk.Quan,
  +p2: Bk.Quan,
  +body: Bk.Term,
  +scrut: Bk.Term,
  +tail_pos: Bool,
  +next_reg: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +ss: Ir.Bir.Stmt,
  +sr: Nat,
  +nrs: Nat,
  +uls: Bool,
  +sb: Ir.Bir.Stmt,
  +rb_out: Nat,
  +nrb: Nat,
  +ulb: Bool,
  +regs1: List<&2, Word(64n)>,
  +mem1: List<&2, Word(8n)>,
  +r: Bk.Quan,
  +a: Bk.Term,
  +b: Bk.Term,
  +res: Sm.Bir.Step,
  hlive: {El.Quan.live(q) == True{} : Bool},
  hne_sr: {Nat.is_eq(nrs, sr) == False{} : Bool},
  hs_lo: {Lo.Lower.go(fuel, Lo.LowerMode.expr{scrut, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), next_reg)
          == Lo.LowerOut{True{}, ss, sr, nrs, uls} : Lo.LowerOut},
  hb_lo: {Lo.Lower.go(fuel, Lo.LowerMode.expr{body, tail_pos},
            Lo.Lower.ctx_push(Lo.Lower.ctx_push(Lo.Lower.ctx_with_reuse(ctx, Some{sr}), nrs), 1n+nrs), 2n+nrs)
          == Lo.LowerOut{True{}, sb, rb_out, nrb, ulb} : Lo.LowerOut},
  hs_ex: {Sm.Sem.exec(~on_call, 3n+efuel, ss, regs, mem) == Sm.Bir.Step.cont{regs1, mem1} : Sm.Bir.Step},
  hrel_tup: LP.ValRel(Lo.Lower.ctx_labs(ctx), mem1, Sm.Sem.reg_get(regs1, sr), Bk.Term.Tup{r, a, b}),
  hb_ex: {Sm.Sem.exec(~on_call, 2n+efuel, sb, LP.prj_regs(regs1, mem1, sr, nrs), mem1) == res : Sm.Bir.Step}
) ->
  {Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.App{q, Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Lam{p2, body}}}, scrut}, tail_pos}, ctx, next_reg)
    == Lo.LowerOut{True{}, Ir.Bir.Stmt.seq{ss, Ir.Bir.Stmt.seq{LP.prj_load_stmt(sr, nrs), sb}}, rb_out, nrb, uls || (False{} || ulb)} : Lo.LowerOut} &
  {Sm.Sem.exec(~on_call, 4n+efuel, Ir.Bir.Stmt.seq{ss, Ir.Bir.Stmt.seq{LP.prj_load_stmt(sr, nrs), sb}}, regs, mem) == res : Sm.Bir.Step} &
  LP.ValRel(Lo.Lower.ctx_labs(ctx), mem1, Sm.Sem.reg_get(LP.prj_regs(regs1, mem1, sr, nrs), nrs), a) &
  LP.ValRel(Lo.Lower.ctx_labs(ctx), mem1, Sm.Sem.reg_get(LP.prj_regs(regs1, mem1, sr, nrs), 1n+nrs), b):
  (_, (_, (_, (_, (_, (hrela, hrelb)))))) = hrel_tup
  +hlive_lo = Equal.trans(Bool, Lo.Lower.is_live(q), El.Quan.live(q), True{}, LP.is_live_eq(q), hlive)
  +ctx_r = Lo.Lower.ctx_with_reuse(ctx, Some{sr})
  +hgo = Equal.trans(Lo.LowerOut,
    Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.App{q, Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Lam{p2, body}}}, scrut}, tail_pos}, ctx, next_reg),
    Lo.Lower.seq2(Lo.Lower.go(fuel, Lo.LowerMode.expr{scrut, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), next_reg), +os =>
      Lo.Lower.prj_body(Lo.Lower.out_reg(os), Lo.Lower.out_next(os), ra => rb => nr =>
        Lo.Lower.go(fuel, Lo.LowerMode.expr{body, tail_pos}, Lo.Lower.ctx_push(Lo.Lower.ctx_push(Lo.Lower.ctx_with_reuse(ctx, Some{Lo.Lower.out_reg(os)}), ra), rb), nr))),
    Lo.LowerOut{True{}, Ir.Bir.Stmt.seq{ss, Ir.Bir.Stmt.seq{LP.prj_load_stmt(sr, nrs), sb}}, rb_out, nrb, uls || (False{} || ulb)},
    Equal.cong(Bool, Lo.LowerOut, b0 => Lo.Lower.live_guard(b0, next_reg, _ =>
      Lo.Lower.seq2(Lo.Lower.go(fuel, Lo.LowerMode.expr{scrut, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), next_reg), +os =>
        Lo.Lower.prj_body(Lo.Lower.out_reg(os), Lo.Lower.out_next(os), ra => rb => nr =>
          Lo.Lower.go(fuel, Lo.LowerMode.expr{body, tail_pos}, Lo.Lower.ctx_push(Lo.Lower.ctx_push(Lo.Lower.ctx_with_reuse(ctx, Some{Lo.Lower.out_reg(os)}), ra), rb), nr)))),
      Lo.Lower.is_live(q), True{}, hlive_lo),
    Equal.trans(Lo.LowerOut,
      Lo.Lower.seq2(Lo.Lower.go(fuel, Lo.LowerMode.expr{scrut, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), next_reg), +os =>
        Lo.Lower.prj_body(Lo.Lower.out_reg(os), Lo.Lower.out_next(os), ra => rb => nr =>
          Lo.Lower.go(fuel, Lo.LowerMode.expr{body, tail_pos}, Lo.Lower.ctx_push(Lo.Lower.ctx_push(Lo.Lower.ctx_with_reuse(ctx, Some{Lo.Lower.out_reg(os)}), ra), rb), nr))),
      Lo.Lower.seq2.join(ss, uls, Lo.Lower.seq2.join(LP.prj_load_stmt(sr, nrs), False{},
        Lo.Lower.go(fuel, Lo.LowerMode.expr{body, tail_pos}, Lo.Lower.ctx_push(Lo.Lower.ctx_push(ctx_r, nrs), 1n+nrs), 2n+nrs))),
      Lo.LowerOut{True{}, Ir.Bir.Stmt.seq{ss, Ir.Bir.Stmt.seq{LP.prj_load_stmt(sr, nrs), sb}}, rb_out, nrb, uls || (False{} || ulb)},
      Equal.cong(Lo.LowerOut, Lo.LowerOut, o => Lo.Lower.seq2(o, +os =>
        Lo.Lower.prj_body(Lo.Lower.out_reg(os), Lo.Lower.out_next(os), ra => rb => nr =>
          Lo.Lower.go(fuel, Lo.LowerMode.expr{body, tail_pos}, Lo.Lower.ctx_push(Lo.Lower.ctx_push(Lo.Lower.ctx_with_reuse(ctx, Some{Lo.Lower.out_reg(os)}), ra), rb), nr))),
        Lo.Lower.go(fuel, Lo.LowerMode.expr{scrut, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), next_reg),
        Lo.LowerOut{True{}, ss, sr, nrs, uls}, hs_lo),
      Equal.cong(Lo.LowerOut, Lo.LowerOut, o => Lo.Lower.seq2.join(ss, uls, Lo.Lower.seq2.join(LP.prj_load_stmt(sr, nrs), False{}, o)),
        Lo.Lower.go(fuel, Lo.LowerMode.expr{body, tail_pos}, Lo.Lower.ctx_push(Lo.Lower.ctx_push(ctx_r, nrs), 1n+nrs), 2n+nrs),
        Lo.LowerOut{True{}, sb, rb_out, nrb, ulb}, hb_lo)))
  +va = Sm.Sem.load64(mem1, Sm.Sem.addr32(Sm.Sem.reg_get(regs1, sr), 8))
  +vb = Sm.Sem.load64(mem1, Sm.Sem.addr32(Sm.Sem.reg_get(regs1, sr), 16))
  +regs1a = Sm.Sem.reg_set(regs1, nrs, va)
  +regs2 = Sm.Sem.reg_set(regs1a, 1n+nrs, vb)
  +s_a = {Ir.Bir.Stmt.set{nrs, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 8}} : Ir.Bir.Stmt}
  +s_b = {Ir.Bir.Stmt.set{1n+nrs, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 16}} : Ir.Bir.Stmt}
  +hget_sr = Bp.BirP.reg_get_set_other(regs1, nrs, sr, va)(hne_sr)
  +hsb = Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1a, 1n+nrs, Sm.Sem.load64(mem1, Sm.Sem.addr32(w, 16))), mem1},
    Sm.Sem.reg_get(regs1a, sr), Sm.Sem.reg_get(regs1, sr), hget_sr)
  +hload = LP.sem_exec_seq(~on_call, 1n+efuel, s_a, s_b, regs1, mem1, regs1a, mem1, Sm.Bir.Step.cont{regs2, mem1}, {==}, hsb)
  +hprj = LP.sem_exec_seq(~on_call, 2n+efuel, LP.prj_load_stmt(sr, nrs), sb, regs1, mem1, regs2, mem1, res, hload, hb_ex)
  +hsem = LP.sem_exec_seq(~on_call, 3n+efuel, ss, Ir.Bir.Stmt.seq{LP.prj_load_stmt(sr, nrs), sb}, regs, mem, regs1, mem1, res, hs_ex, hprj)
  +hne_ab = Bp.BirP.lt_ne(nrs, 1n+nrs, Bp.BirP.lt_succ_self(nrs))
  +hget_ra = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, nrs), Sm.Sem.reg_get(regs1a, nrs), va,
    Bp.BirP.reg_get_set_other(regs1a, 1n+nrs, nrs, vb)(hne_ab),
    Bp.BirP.reg_get_set_same(regs1, nrs, va))
  +hget_rb = Bp.BirP.reg_get_set_same(regs1a, 1n+nrs, vb)
  (hgo, (hsem,
    ((%Equal.sym(Word(64n), Sm.Sem.reg_get(regs2, nrs), va, hget_ra) : LP.ValRel(Lo.Lower.ctx_labs(ctx), mem1, _, a); hrela),
     (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs2, 1n+nrs), vb, hget_rb) : LP.ValRel(Lo.Lower.ctx_labs(ctx), mem1, _, b); hrelb))))

# ==============================================================================
# 6. Host Byte-List Codec & Header Helper Invariants
# ==============================================================================

# `Lower.tup_q1_lo()` has the EXACT low 32 header bits for (kind=tup, flag=value, arity=2),
# and matches the zero-extended low 32 bits of `Node.header(rc, tup, value, 2)` for EVERY `rc`!
def LP.tup_q1_lo_header_eq(rc: U32) ->
  {Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Vl.Node.header(rc, Vl.NodeKind.tup{}, Vl.NodeFlag.value(), 2)))
    == Lo.Lower.w64(Lo.Lower.tup_q1_lo()) : Word(64n)}:
  match rc:
    case U32{rw}:
      Equal.trans(Word(64n),
        Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Sd.Word.cat(32n, 32n, LP.u32_word(Lo.Lower.tup_q1_lo()), rw))),
        Sd.Word.pad(32n, 32n, LP.u32_word(Lo.Lower.tup_q1_lo())),
        Lo.Lower.w64(Lo.Lower.tup_q1_lo()),
        Equal.cong(Word(32n), Word(64n), w => Sd.Word.pad(32n, 32n, w),
          Sd.Word.low(32n, 32n, Sd.Word.cat(32n, 32n, LP.u32_word(Lo.Lower.tup_q1_lo()), rw)),
          LP.u32_word(Lo.Lower.tup_q1_lo()),
          LP.low_cat(32n, 32n, LP.u32_word(Lo.Lower.tup_q1_lo()), rw)),
        LP.pad_is_cat(32n, 32n, LP.u32_word(Lo.Lower.tup_q1_lo())))

# High 32 bits of `Lower.tup_header(q)` equal rc = 1 for every quantity q
def LP.tup_header_rc(q: Bk.Quan) ->
  {U32{Sd.Word.high(32n, 32n, Lo.Lower.tup_header(q))} == 1 : U32}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{}: {==}

# Masking `Lower.tup_header(q)` with `Bir.reuse_or_alloc`'s mask `0xffffffff_0000ffff`
# yields `Ir.Bir.u64(2, 1)` (arity=2, rc=1) for EVERY quantity q!
def LP.tup_header_reuse_mask(q: Bk.Quan) ->
  {Word.and(64n, Lo.Lower.tup_header(q), Ir.Bir.u64(65535, 4294967295)) == Ir.Bir.u64(2, 1) : Word(64n)}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{}: {==}

# RC-with-in-place-reuse fast path: when `old_r` holds an 8-byte aligned heap
# pointer `p` whose header at `[p+0]` is `Lower.tup_header(q_old)` (rc==1, arity==2),
# `Lower.emit_tup(Some{old_r}, q, reg_a, reg_b, dst)` reuses `p` in place WITHOUT
# calling `rt_reuse_fb`, and yields `LP.ValRel(labs, mem4, p, Bk.Term.Tup{q, a, b})`!
def LP.word_and_7_zero(+w: Word(64n), h: {Sd.Word.low(3n, 61n, w) == Word.zero(3n) : Word(3n)}) ->
  {Word.and(64n, w, Ir.Bir.u64(7, 0)) == Word.zero(64n) : Word(64n)}:
  match w:
    case WCon{b0, WCon{b1, WCon{b2, t}}}:
      %Equal.sym(Word(3n), WCon{b0, WCon{b1, WCon{b2, WNil{}}}}, Word.zero(3n), h) :
        {Word.and(64n, Sd.Word.cat(3n, 61n, _, t), Ir.Bir.u64(7, 0)) == Word.zero(64n) : Word(64n)}
      Equal.cong(Word(61n), Word(64n), r => WCon{False{}, WCon{False{}, WCon{False{}, r}}},
        Word.and(61n, t, Word.zero(61n)), Word.zero(61n), Bp.BirP.word_and_zero(61n, t))

def LP.word_and_7_nonzero(+w: Word(64n), hne: {Sd.Word.low(3n, 61n, w) != Word.zero(3n) : Word(3n)}) ->
  {Sd.Word.is_zero(64n, Word.and(64n, w, Ir.Bir.u64(7, 0))) == False{} : Bool}:
  match w:
    case WCon{False{}, WCon{False{}, WCon{False{}, _}}}:
      Empty.absurd({Sd.Word.is_zero(64n, Word.and(64n, w, Ir.Bir.u64(7, 0))) == False{} : Bool}, hne({==}))
    case WCon{True{}, WCon{+b1, WCon{+b2, +t}}}:
      LP.word_cmp_ne_false(64n, Word.and(64n, WCon{True{}, WCon{b1, WCon{b2, t}}}, Ir.Bir.u64(7, 0)), Word.zero(64n),
        heq => LP.tf(Empty, Equal.cong(Word(64n), Bool, u => LP.w64_b0(u),
          Word.and(64n, WCon{True{}, WCon{b1, WCon{b2, t}}}, Ir.Bir.u64(7, 0)), Word.zero(64n), heq)))
    case WCon{False{}, WCon{True{}, WCon{+b2, +t}}}:
      LP.word_cmp_ne_false(64n, Word.and(64n, WCon{False{}, WCon{True{}, WCon{b2, t}}}, Ir.Bir.u64(7, 0)), Word.zero(64n),
        heq => LP.tf(Empty, Equal.cong(Word(64n), Bool, u => LP.w64_b1(u),
          Word.and(64n, WCon{False{}, WCon{True{}, WCon{b2, t}}}, Ir.Bir.u64(7, 0)), Word.zero(64n), heq)))
    case WCon{False{}, WCon{False{}, WCon{True{}, +t}}}:
      LP.word_cmp_ne_false(64n, Word.and(64n, WCon{False{}, WCon{False{}, WCon{True{}, t}}}, Ir.Bir.u64(7, 0)), Word.zero(64n),
        heq => LP.tf(Empty, Equal.cong(Word(64n), Bool, u => LP.w64_b2(u),
          Word.and(64n, WCon{False{}, WCon{False{}, WCon{True{}, t}}}, Ir.Bir.u64(7, 0)), Word.zero(64n), heq)))

# RC-with-in-place-reuse fast path: when `old_r` holds an 8-byte aligned non-null
# heap pointer `p` whose header at `[p+0]` is `Lower.tup_header(q_old)` (rc==1, arity==2),
# `Lower.emit_tup(Some{old_r}, q, reg_a, reg_b, dst)` reuses `p` in place WITHOUT
# calling `rt_reuse_fb`, and yields `LP.ValRel(labs, mem4, p, Bk.Term.Tup{q, a, b})`!
def LP.emit_tup_reuse_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +efuel: Nat,
  +labs: List<&2, Lo.NameEntry>,
  +q_old: Bk.Quan,
  +q: Bk.Quan,
  +a: Bk.Term,
  +b: Bk.Term,
  +old_r: Nat,
  +reg_a: Nat,
  +reg_b: Nat,
  +dst: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +halign: {Sd.Word.low(3n, 61n, Sm.Sem.reg_get(regs, old_r)) == Word.zero(3n) : Word(3n)},
  hnonnull: {Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs, old_r)) == False{} : Bool},
  hhdr_old: {Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, old_r), 0)) == Lo.Lower.tup_header(q_old) : Word(64n)},
  hne_tmp_old: {Nat.is_eq(1n+dst, old_r) == False{} : Bool},
  hne_tmp_a: {Nat.is_eq(1n+dst, reg_a) == False{} : Bool},
  hne_tmp_b: {Nat.is_eq(1n+dst, reg_b) == False{} : Bool},
  hne_dst_a: {Nat.is_eq(dst, reg_a) == False{} : Bool},
  hne_dst_b: {Nat.is_eq(dst, reg_b) == False{} : Bool},
  hrela: LP.ValRel(labs, LP.tup_mem(mem, Sm.Sem.reg_get(regs, old_r), q, Sm.Sem.reg_get(regs, reg_a), Sm.Sem.reg_get(regs, reg_b)),
    Sm.Sem.reg_get(regs, reg_a), a),
  hrelb: LP.ValRel(labs, LP.tup_mem(mem, Sm.Sem.reg_get(regs, old_r), q, Sm.Sem.reg_get(regs, reg_a), Sm.Sem.reg_get(regs, reg_b)),
    Sm.Sem.reg_get(regs, reg_b), b)
) ->
  {Sm.Sem.exec(~on_call, 6n+efuel, LP.lower_out_stmt(Lo.Lower.emit_tup(Some{old_r}, q, reg_a, reg_b, dst)), regs, mem)
    == Sm.Bir.Step.cont{
         Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 1n+dst, Lo.Lower.tup_header(q_old)), dst, Sm.Sem.reg_get(regs, old_r)),
         LP.tup_mem(mem, Sm.Sem.reg_get(regs, old_r), q, Sm.Sem.reg_get(regs, reg_a), Sm.Sem.reg_get(regs, reg_b))} : Sm.Bir.Step} &
  LP.ValRel(labs, LP.tup_mem(mem, Sm.Sem.reg_get(regs, old_r), q, Sm.Sem.reg_get(regs, reg_a), Sm.Sem.reg_get(regs, reg_b)),
    Sm.Sem.reg_get(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 1n+dst, Lo.Lower.tup_header(q_old)), dst, Sm.Sem.reg_get(regs, old_r)), dst),
    Bk.Term.Tup{q, a, b}):
  +p = Sm.Sem.reg_get(regs, old_r)
  +va = Sm.Sem.reg_get(regs, reg_a)
  +vb = Sm.Sem.reg_get(regs, reg_b)
  +hdr_old = Lo.Lower.tup_header(q_old)
  +hdr = Lo.Lower.tup_header(q)
  +tmp = {1n+dst : Nat}
  +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, p))
  +regs1 = Sm.Sem.reg_set(regs, tmp, hdr_old)
  +regs2 = Sm.Sem.reg_set(regs1, dst, p)
  +m2 = Sm.Sem.store64(mem, Sm.Sem.addr32(p, 0), hdr)
  +m3 = Sm.Sem.store64(m2, Sm.Sem.addr32(p, 8), va)
  +m4 = Sm.Sem.store64(m3, Sm.Sem.addr32(p, 16), vb)
  +ha7 = LP.word_and_7_zero(p, halign)
  +hcond1 = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
    Word.and(64n, p, Ir.Bir.u64(7, 0)), Word.zero(64n), ha7)
  +hset_tmp = Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, tmp, w), mem},
    Sm.Sem.load64(mem, Sm.Sem.addr32(p, 0)), hdr_old, hhdr_old)
  +hget_tmp = Bp.BirP.reg_get_set_same(regs, tmp, hdr_old)
  +hget_old1 = Bp.BirP.reg_get_set_other(regs, tmp, old_r, hdr_old)(hne_tmp_old)
  +hget_dst2 = Bp.BirP.reg_get_set_same(regs1, dst, p)
  +hget_a2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, reg_a), Sm.Sem.reg_get(regs1, reg_a), va,
    Bp.BirP.reg_get_set_other(regs1, dst, reg_a, p)(hne_dst_a),
    Bp.BirP.reg_get_set_other(regs, tmp, reg_a, hdr_old)(hne_tmp_a))
  +hget_b2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, reg_b), Sm.Sem.reg_get(regs1, reg_b), vb,
    Bp.BirP.reg_get_set_other(regs1, dst, reg_b, p)(hne_dst_b),
    Bp.BirP.reg_get_set_other(regs, tmp, reg_b, hdr_old)(hne_tmp_b))
  +hmask = Equal.trans(Word(64n),
    Word.and(64n, Sm.Sem.reg_get(regs1, tmp), Ir.Bir.u64(65535, 4294967295)),
    Word.and(64n, hdr_old, Ir.Bir.u64(65535, 4294967295)),
    Ir.Bir.u64(2, 1),
    Equal.cong(Word(64n), Word(64n), w => Word.and(64n, w, Ir.Bir.u64(65535, 4294967295)),
      Sm.Sem.reg_get(regs1, tmp), hdr_old, hget_tmp),
    LP.tup_header_reuse_mask(q_old))
  +hcond2 = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, w, Ir.Bir.u64(2, 1))))),
    Word.and(64n, Sm.Sem.reg_get(regs1, tmp), Ir.Bir.u64(65535, 4294967295)), Ir.Bir.u64(2, 1), hmask)
  +hset_dst = Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, dst, w), mem},
    Sm.Sem.reg_get(regs1, old_r), p, hget_old1)
  +fb = {Ir.Bir.Stmt.call{Em.Emit.fn.rt_reuse_fb(), [Ir.Bir.Expr.get{old_r}, Ir.Bir.Expr.const64{hdr}], dst} : Ir.Bir.Stmt}
  +s_reuse = {Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{old_r}}, Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}}} : Ir.Bir.Stmt}
  +c2 = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{tmp}, Ir.Bir.Expr.const64{Ir.Bir.u64(65535, 4294967295)}}, Ir.Bir.Expr.const64{Ir.Bir.u64(2, 1)}} : Ir.Bir.Expr}
  +c1 = {Ir.Bir.Expr.eqz{Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{old_r}, Ir.Bir.Expr.const64{Ir.Bir.u64(7, 0)}}} : Ir.Bir.Expr}
  +s8 = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.get{reg_a}} : Ir.Bir.Stmt}
  +s16 = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 16, Ir.Bir.Expr.get{reg_b}} : Ir.Bir.Stmt}
  LP.dup_eq(Word(64n), Sm.Sem.reg_get(regs2, dst), p, hget_dst2,
    {Sm.Sem.exec(~on_call, 6n+efuel, LP.lower_out_stmt(Lo.Lower.emit_tup(Some{old_r}, q, reg_a, reg_b, dst)), regs, mem)
      == Sm.Bir.Step.cont{regs2, m4} : Sm.Bir.Step} &
    LP.ValRel(labs, m4, Sm.Sem.reg_get(regs2, dst), Bk.Term.Tup{q, a, b}))(
    hd1 => hd2 =>
    LP.dup_eq(Word(64n), Sm.Sem.reg_get(regs2, dst), p, hd1,
      {Sm.Sem.exec(~on_call, 6n+efuel, LP.lower_out_stmt(Lo.Lower.emit_tup(Some{old_r}, q, reg_a, reg_b, dst)), regs, mem)
        == Sm.Bir.Step.cont{regs2, m4} : Sm.Bir.Step} &
      LP.ValRel(labs, m4, Sm.Sem.reg_get(regs2, dst), Bk.Term.Tup{q, a, b}))(
      hd1a => hd1b =>
      LP.dup_eq(Word(64n), Sm.Sem.reg_get(regs2, dst), p, hd2,
        {Sm.Sem.exec(~on_call, 6n+efuel, LP.lower_out_stmt(Lo.Lower.emit_tup(Some{old_r}, q, reg_a, reg_b, dst)), regs, mem)
          == Sm.Bir.Step.cont{regs2, m4} : Sm.Bir.Step} &
        LP.ValRel(labs, m4, Sm.Sem.reg_get(regs2, dst), Bk.Term.Tup{q, a, b}))(
        hd2a => hd2b =>
        +hst0 = Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{regs2, Sm.Sem.store64(mem, Sm.Sem.addr32(w, 0), hdr)},
          Sm.Sem.reg_get(regs2, dst), p, hd1a)
        +hreuse_yes = LP.sem_exec_seq(~on_call, 1n+efuel, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{old_r}},
          Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}},
          regs1, mem, regs2, mem, Sm.Bir.Step.cont{regs2, m2}, hset_dst, hst0)
        +hif2 = Equal.trans(Sm.Bir.Step,
          Sm.Sem.exec(~on_call, 3n+efuel, Ir.Bir.Stmt.if{c2, s_reuse, fb}, regs1, mem),
          Sm.Sem.exec(~on_call, 2n+efuel, s_reuse, regs1, mem),
          Sm.Bir.Step.cont{regs2, m2},
          LP.sem_exec_if_true(~on_call, 2n+efuel, c2, s_reuse, fb, regs1, mem, hcond2),
          hreuse_yes)
        +hbody1 = LP.sem_exec_seq(~on_call, 3n+efuel,
          Ir.Bir.Stmt.set{tmp, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{old_r}, 0}},
          Ir.Bir.Stmt.if{c2, s_reuse, fb},
          regs, mem, regs1, mem, Sm.Bir.Step.cont{regs2, m2}, hset_tmp, hif2)
        +halloc = Equal.trans(Sm.Bir.Step,
          Sm.Sem.exec(~on_call, 5n+efuel, Ir.Bir.reuse_or_alloc(old_r, 2, hdr, Em.Emit.fn.rt_reuse_fb(), dst, tmp), regs, mem),
          Sm.Sem.exec(~on_call, 4n+efuel, Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{tmp, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{old_r}, 0}}, Ir.Bir.Stmt.if{c2, s_reuse, fb}}, regs, mem),
          Sm.Bir.Step.cont{regs2, m2},
          LP.sem_exec_if_true(~on_call, 4n+efuel, c1,
            Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{tmp, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{old_r}, 0}}, Ir.Bir.Stmt.if{c2, s_reuse, fb}},
            fb, regs, mem, hcond1),
          hbody1)
        +hs8 = Equal.trans(Sm.Bir.Step,
          Sm.Bir.Step.cont{regs2, Sm.Sem.store64(m2, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, dst), 8), Sm.Sem.reg_get(regs2, reg_a))},
          Sm.Bir.Step.cont{regs2, Sm.Sem.store64(m2, Sm.Sem.addr32(p, 8), Sm.Sem.reg_get(regs2, reg_a))},
          Sm.Bir.Step.cont{regs2, m3},
          Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{regs2, Sm.Sem.store64(m2, Sm.Sem.addr32(w, 8), Sm.Sem.reg_get(regs2, reg_a))},
            Sm.Sem.reg_get(regs2, dst), p, hd1b),
          Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{regs2, Sm.Sem.store64(m2, Sm.Sem.addr32(p, 8), w)},
            Sm.Sem.reg_get(regs2, reg_a), va, hget_a2))
        +hs16 = Equal.trans(Sm.Bir.Step,
          Sm.Bir.Step.cont{regs2, Sm.Sem.store64(m3, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, dst), 16), Sm.Sem.reg_get(regs2, reg_b))},
          Sm.Bir.Step.cont{regs2, Sm.Sem.store64(m3, Sm.Sem.addr32(p, 16), Sm.Sem.reg_get(regs2, reg_b))},
          Sm.Bir.Step.cont{regs2, m4},
          Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{regs2, Sm.Sem.store64(m3, Sm.Sem.addr32(w, 16), Sm.Sem.reg_get(regs2, reg_b))},
            Sm.Sem.reg_get(regs2, dst), p, hd2a),
          Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{regs2, Sm.Sem.store64(m3, Sm.Sem.addr32(p, 16), w)},
            Sm.Sem.reg_get(regs2, reg_b), vb, hget_b2))
        +hfull = LP.sem_exec_seq(~on_call, 5n+efuel,
          Ir.Bir.reuse_or_alloc(old_r, 2, hdr, Em.Emit.fn.rt_reuse_fb(), dst, tmp),
          Ir.Bir.Stmt.seq{s8, s16}, regs, mem, regs2, m2, Sm.Bir.Step.cont{regs2, m4},
          halloc,
          LP.sem_exec_seq(~on_call, 4n+efuel, s8, s16, regs2, m2, regs2, m3, Sm.Bir.Step.cont{regs2, m4}, hs8, hs16))
        +ha0 = LP.addr32_zero(p)
        +hld0 = Equal.trans(Word(64n),
          Sm.Sem.load64(m4, Sm.Sem.addr32(p, 0)),
          Sm.Sem.load64(m2, Sm.Sem.addr32(p, 0)),
          Vl.Node.header(1, Vl.NodeKind.tup{}, LP.tup_flags(q), 2),
          (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) :
            {Sm.Sem.load64(Sm.Sem.store64(Sm.Sem.store64(m2, Nat.add(p0, 8n), va), Nat.add(p0, 16n), vb), _)
              == Sm.Sem.load64(m2, _) : Word(64n)};
           Equal.trans(Word(64n),
            Sm.Sem.load64(Sm.Sem.store64(Sm.Sem.store64(m2, Nat.add(p0, 8n), va), Nat.add(p0, 16n), vb), p0),
            Sm.Sem.load64(Sm.Sem.store64(m2, Nat.add(p0, 8n), va), p0),
            Sm.Sem.load64(m2, p0),
            LP.load64_store64_plus16(Sm.Sem.store64(m2, Nat.add(p0, 8n), va), p0, vb),
            LP.load64_store64_plus8(m2, p0, va))),
          Equal.trans(Word(64n),
            Sm.Sem.load64(m2, Sm.Sem.addr32(p, 0)),
            hdr,
            Vl.Node.header(1, Vl.NodeKind.tup{}, LP.tup_flags(q), 2),
            Bp.BirP.load64_store64_same(mem, Sm.Sem.addr32(p, 0), hdr),
            LP.tup_header_eq(q)))
        +hld8 = Equal.trans(Word(64n),
          Sm.Sem.load64(m4, Sm.Sem.addr32(p, 8)),
          Sm.Sem.load64(m3, Sm.Sem.addr32(p, 8)),
          va,
          LP.load64_store64_8_16(m3, p0, vb),
          Bp.BirP.load64_store64_same(m2, Sm.Sem.addr32(p, 8), va))
        +hld16 = Bp.BirP.load64_store64_same(m3, Sm.Sem.addr32(p, 16), vb)
        (hfull,
          (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs2, dst), p, hd2b) : LP.ValRel(labs, m4, _, Bk.Term.Tup{q, a, b});
           (1, ({==}, (halign, (hnonnull, (hld0,
             ((%Equal.sym(Word(64n), Sm.Sem.load64(m4, Sm.Sem.addr32(p, 8)), va, hld8) : LP.ValRel(labs, m4, _, a); hrela),
              (%Equal.sym(Word(64n), Sm.Sem.load64(m4, Sm.Sem.addr32(p, 16)), vb, hld16) : LP.ValRel(labs, m4, _, b); hrelb)))))))))
          )))

# `Lower.emit_expect_eq` continues when operands are equal and halts 2 otherwise
def LP.emit_expect_eq_pass(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +efuel: Nat,
  +lhs: Ir.Bir.Expr,
  +rhs: Ir.Bir.Expr,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  heq: {Sm.Sem.eval_expr(lhs, regs, mem) == Sm.Sem.eval_expr(rhs, regs, mem) : Word(64n)}
) ->
  {Sm.Sem.exec(~on_call, 2n+efuel, Lo.Lower.emit_expect_eq(lhs, rhs), regs, mem)
    == Sm.Bir.Step.cont{regs, mem} : Sm.Bir.Step}:
  +v = Sm.Sem.eval_expr(rhs, regs, mem)
  +hcond = Equal.trans(Bool,
    Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, Sm.Sem.eval_expr(lhs, regs, mem), v)))),
    Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, v, v)))),
    True{},
    Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, w, v)))),
      Sm.Sem.eval_expr(lhs, regs, mem), v, heq),
    Equal.cong(Cmp, Bool, c => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(c))),
      Word.cmp(64n, v, v), EQ{}, LP.word_cmp_refl(64n, v)))
  LP.sem_exec_if_true(~on_call, 1n+efuel, Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lhs, rhs},
    Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.halt{2}, regs, mem, hcond)

def LP.emit_expect_eq_halt(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +efuel: Nat,
  +lhs: Ir.Bir.Expr,
  +rhs: Ir.Bir.Expr,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  hne: {Sm.Sem.eval_expr(lhs, regs, mem) != Sm.Sem.eval_expr(rhs, regs, mem) : Word(64n)}
) ->
  {Sm.Sem.exec(~on_call, 2n+efuel, Lo.Lower.emit_expect_eq(lhs, rhs), regs, mem)
    == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}:
  +hf = LP.word_cmp_ne_false(64n, Sm.Sem.eval_expr(lhs, regs, mem), Sm.Sem.eval_expr(rhs, regs, mem), hne)
  +hcond = Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(b)),
    Cmp.is_eq(Word.cmp(64n, Sm.Sem.eval_expr(lhs, regs, mem), Sm.Sem.eval_expr(rhs, regs, mem))), False{}, hf)
  LP.sem_exec_if_false(~on_call, 1n+efuel, Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lhs, rhs},
    Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.halt{2}, regs, mem, hcond)

# `Lower.emit_check_tup(r)` passes cleanly on EVERY `Tup{Q1, a, b}` value in `LP.ValRel`!
def LP.emit_check_tup_pass(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +efuel: Nat,
  +labs: List<&2, Lo.NameEntry>,
  +r: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +a: Bk.Term,
  +b: Bk.Term,
  hrel: LP.ValRel(labs, mem, Sm.Sem.reg_get(regs, r), Bk.Term.Tup{Bk.Quan.Q1{}, a, b})
) ->
  {Sm.Sem.exec(~on_call, 3n+efuel, Lo.Lower.emit_check_tup(r), regs, mem)
    == Sm.Bir.Step.cont{regs, mem} : Sm.Bir.Step}:
  (+rc, (_, (halign, (hnn, (hhdr, _))))) = hrel
  +v = Sm.Sem.reg_get(regs, r)
  +ha7 = LP.word_and_7_zero(v, halign)
  +hnot0 = LP.word_cmp_ne_false(64n, v, Word.zero(64n),
    heq => LP.ft_empty(Equal.trans(Bool, False{}, Sd.Word.is_zero(64n, v), True{},
      Equal.sym(Bool, Sd.Word.is_zero(64n, v), False{}, hnn),
      (%Equal.sym(Word(64n), v, Word.zero(64n), heq) : {Sd.Word.is_zero(64n, _) == True{} : Bool}; {==}))))
  +his_ptr = Equal.trans(Bool,
    Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Word.and(64n, v, Ir.Bir.u64(7, 0)))),
      Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, v, Word.zero(64n))))))),
    Sm.Sem.is_nonzero(Word.and(64n, Ir.Bir.u64(1, 0), Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, v, Word.zero(64n))))))),
    True{},
    Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w)),
        Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, v, Word.zero(64n))))))),
      Word.and(64n, v, Ir.Bir.u64(7, 0)), Word.zero(64n), ha7),
    Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Word.and(64n, Ir.Bir.u64(1, 0), Sm.Sem.w64_bool(Bool.not(b)))),
      Cmp.is_eq(Word.cmp(64n, v, Word.zero(64n))), False{}, hnot0))
  +hld32 = Equal.trans(Word(64n),
    Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0)),
    Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Sm.Sem.load64(mem, Sm.Sem.addr32(v, 0)))),
    Lo.Lower.w64(Lo.Lower.tup_q1_lo()),
    LP.load32_from_load64(mem, Sm.Sem.addr32(v, 0)),
    Equal.trans(Word(64n),
      Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Sm.Sem.load64(mem, Sm.Sem.addr32(v, 0)))),
      Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Vl.Node.header(rc, Vl.NodeKind.tup{}, Vl.NodeFlag.value(), 2))),
      Lo.Lower.w64(Lo.Lower.tup_q1_lo()),
      Equal.cong(Word(64n), Word(64n), w => Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, w)),
        Sm.Sem.load64(mem, Sm.Sem.addr32(v, 0)),
        Vl.Node.header(rc, Vl.NodeKind.tup{}, Vl.NodeFlag.value(), 2), hhdr),
      LP.tup_q1_lo_header_eq(rc)))
  +hinner = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, w, Lo.Lower.w64(Lo.Lower.tup_q1_lo()))))),
    Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0)), Lo.Lower.w64(Lo.Lower.tup_q1_lo()), hld32)
  +is_ptr_e = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{r}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}},
    Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{r}, Ir.Bir.Expr.const64{Word.zero(64n)}}} : Ir.Bir.Expr}
  +inner_s = {Ir.Bir.Stmt.if{
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{r}, 0}, Ir.Bir.Expr.const64{Lo.Lower.w64(Lo.Lower.tup_q1_lo())}},
    Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.halt{2}} : Ir.Bir.Stmt}
  Equal.trans(Sm.Bir.Step,
    Sm.Sem.exec(~on_call, 3n+efuel, Lo.Lower.emit_check_tup(r), regs, mem),
    Sm.Sem.exec(~on_call, 2n+efuel, inner_s, regs, mem),
    Sm.Bir.Step.cont{regs, mem},
    LP.sem_exec_if_true(~on_call, 2n+efuel, is_ptr_e, inner_s, Ir.Bir.Stmt.halt{2}, regs, mem, his_ptr),
    LP.sem_exec_if_true(~on_call, 1n+efuel,
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{r}, 0}, Ir.Bir.Expr.const64{Lo.Lower.w64(Lo.Lower.tup_q1_lo())}},
      Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.halt{2}, regs, mem, hinner))

# `Lower.emit_check_tup(r)` halts with status 2 on any immediate (non-pointer tag) value
def LP.emit_check_tup_halt_imm(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +efuel: Nat,
  +r: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  hne: {Sd.Word.low(3n, 61n, Sm.Sem.reg_get(regs, r)) != Word.zero(3n) : Word(3n)}
) ->
  {Sm.Sem.exec(~on_call, 2n+efuel, Lo.Lower.emit_check_tup(r), regs, mem)
    == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}:
  +v = Sm.Sem.reg_get(regs, r)
  +h0 = LP.word_and_7_nonzero(v, hne)
  +rhs = Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, v, Word.zero(64n)))))
  +hcond = Equal.trans(Bool,
    Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Word.and(64n, v, Ir.Bir.u64(7, 0)))), rhs)),
    Sm.Sem.is_nonzero(Word.and(64n, Word.zero(64n), rhs)),
    False{},
    Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.w64_bool(b), rhs)),
      Sd.Word.is_zero(64n, Word.and(64n, v, Ir.Bir.u64(7, 0))), False{}, h0),
    Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w),
      Word.and(64n, Word.zero(64n), rhs), Word.zero(64n), LP.word_and_zero_l(64n, rhs)))
  +is_ptr_e = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{r}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}},
    Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{r}, Ir.Bir.Expr.const64{Word.zero(64n)}}} : Ir.Bir.Expr}
  +inner_s = {Ir.Bir.Stmt.if{
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{r}, 0}, Ir.Bir.Expr.const64{Lo.Lower.w64(Lo.Lower.tup_q1_lo())}},
    Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.halt{2}} : Ir.Bir.Stmt}
  LP.sem_exec_if_false(~on_call, 1n+efuel, is_ptr_e, inner_s, Ir.Bir.Stmt.halt{2}, regs, mem, hcond)

# `Lower.emit_check_tup(r)` also halts with status 2 on a null pointer (0)
def LP.emit_check_tup_halt_null(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +efuel: Nat,
  +r: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  hzero: {Sm.Sem.reg_get(regs, r) == Word.zero(64n) : Word(64n)}
) ->
  {Sm.Sem.exec(~on_call, 2n+efuel, Lo.Lower.emit_check_tup(r), regs, mem)
    == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}:
  +is_ptr_e = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{r}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}},
    Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{r}, Ir.Bir.Expr.const64{Word.zero(64n)}}} : Ir.Bir.Expr}
  +inner_s = {Ir.Bir.Stmt.if{
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{r}, 0}, Ir.Bir.Expr.const64{Lo.Lower.w64(Lo.Lower.tup_q1_lo())}},
    Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.halt{2}} : Ir.Bir.Stmt}
  +hcond = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Word.and(64n,
      Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Word.and(64n, w, Ir.Bir.u64(7, 0)))),
      Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, w, Word.zero(64n))))))),
    Sm.Sem.reg_get(regs, r), Word.zero(64n), hzero)
  LP.sem_exec_if_false(~on_call, 1n+efuel, is_ptr_e, inner_s, Ir.Bir.Stmt.halt{2}, regs, mem, hcond)

def LP.lab_word(id: U32) -> Word(64n):
  Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab())

# `Lower.emit_alloc_tup` with immediate label operands constructs exact
# `Program.bit(b)`, `Program.word(0n, WNil{})`, and `Program.bytes([])` values!
def LP.emit_alloc_tup_imm_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +efuel: Nat,
  +labs: List<&2, Lo.NameEntry>,
  +ka: List<&2, Word(8n)>,
  +kb: List<&2, Word(8n)>,
  +ida: U32,
  +idb: U32,
  +dst: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +p: Word(64n),
  +mem1: List<&2, Word(8n)>,
  halloc: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(2)], mem) == Sm.Bir.Step.ret{p, mem1} : Sm.Bir.Step},
  halign: {Sd.Word.low(3n, 61n, p) == Word.zero(3n) : Word(3n)},
  hnonnull: {Sd.Word.is_zero(64n, p) == False{} : Bool},
  hla: {Lo.Lower.lookup_name(labs, ka) == Some{ida} : Maybe<&2, U32>},
  hlb: {Lo.Lower.lookup_name(labs, kb) == Some{idb} : Maybe<&2, U32>}
) ->
  {Sm.Sem.exec(~on_call, 5n+efuel, Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(ida), Lo.Lower.imm_lab(idb), dst), regs, mem)
    == Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, p), LP.tup_mem(mem1, p, Bk.Quan.Q1{}, LP.lab_word(ida), LP.lab_word(idb))} : Sm.Bir.Step} &
  LP.ValRel(labs, LP.tup_mem(mem1, p, Bk.Quan.Q1{}, LP.lab_word(ida), LP.lab_word(idb)),
    Sm.Sem.reg_get(Sm.Sem.reg_set(regs, dst, p), dst), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{ka}, Bk.Term.Lab{kb}}):
  +va = Vl.Val.pack_imm(Lo.Lower.w64(ida), Vl.Val.tag.lab())
  +vb = Vl.Val.pack_imm(Lo.Lower.w64(idb), Vl.Val.tag.lab())
  +hdr = Lo.Lower.tup_header(Bk.Quan.Q1{})
  +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, p))
  +m2 = Sm.Sem.store64(mem1, Sm.Sem.addr32(p, 0), hdr)
  +m3 = Sm.Sem.store64(m2, Sm.Sem.addr32(p, 8), va)
  +m4 = Sm.Sem.store64(m3, Sm.Sem.addr32(p, 16), vb)
  +regs1 = Sm.Sem.reg_set(regs, dst, p)
  +hget_dst = Bp.BirP.reg_get_set_same(regs, dst, p)
  LP.dup_eq(Bool, Sd.Word.is_zero(64n, p), False{}, hnonnull,
    {Sm.Sem.exec(~on_call, 5n+efuel, Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(ida), Lo.Lower.imm_lab(idb), dst), regs, mem)
      == Sm.Bir.Step.cont{regs1, m4} : Sm.Bir.Step} &
    LP.ValRel(labs, m4, Sm.Sem.reg_get(regs1, dst), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{ka}, Bk.Term.Lab{kb}}))(
    hnn1 => hnn2 =>
    LP.dup_eq(Word(64n), Sm.Sem.reg_get(regs1, dst), p, hget_dst,
      {Sm.Sem.exec(~on_call, 5n+efuel, Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(ida), Lo.Lower.imm_lab(idb), dst), regs, mem)
        == Sm.Bir.Step.cont{regs1, m4} : Sm.Bir.Step} &
      LP.ValRel(labs, m4, Sm.Sem.reg_get(regs1, dst), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{ka}, Bk.Term.Lab{kb}}))(
      hd1 => hd2 =>
      LP.dup_eq(Word(64n), Sm.Sem.reg_get(regs1, dst), p, hd1,
        {Sm.Sem.exec(~on_call, 5n+efuel, Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(ida), Lo.Lower.imm_lab(idb), dst), regs, mem)
          == Sm.Bir.Step.cont{regs1, m4} : Sm.Bir.Step} &
        LP.ValRel(labs, m4, Sm.Sem.reg_get(regs1, dst), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{ka}, Bk.Term.Lab{kb}}))(
        hd1a => hd1b =>
        LP.dup_eq(Word(64n), Sm.Sem.reg_get(regs1, dst), p, hd1a,
          {Sm.Sem.exec(~on_call, 5n+efuel, Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(ida), Lo.Lower.imm_lab(idb), dst), regs, mem)
            == Sm.Bir.Step.cont{regs1, m4} : Sm.Bir.Step} &
          LP.ValRel(labs, m4, Sm.Sem.reg_get(regs1, dst), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{ka}, Bk.Term.Lab{kb}}))(
          hd1c => hd1d =>
          LP.dup_eq(Word(64n), Sm.Sem.reg_get(regs1, dst), p, hd2,
            {Sm.Sem.exec(~on_call, 5n+efuel, Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(ida), Lo.Lower.imm_lab(idb), dst), regs, mem)
              == Sm.Bir.Step.cont{regs1, m4} : Sm.Bir.Step} &
            LP.ValRel(labs, m4, Sm.Sem.reg_get(regs1, dst), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{ka}, Bk.Term.Lab{kb}}))(
            hd2a => hd2b =>
            +hcall = Equal.cong(Sm.Bir.Step, Sm.Bir.Step, r => Sm.Sem.exec.call_done(dst, regs, r),
              on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(2)], mem), Sm.Bir.Step.ret{p, mem1}, halloc)
            +hcond = Equal.trans(Bool,
              Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs1, dst)))),
              Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, p))),
              False{},
              Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
                Sm.Sem.reg_get(regs1, dst), p, hd1c),
              Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(b)),
                Sd.Word.is_zero(64n, p), False{}, hnn1))
            +s0 = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}} : Ir.Bir.Stmt}
            +s8 = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Lo.Lower.imm_lab(ida)} : Ir.Bir.Stmt}
            +s16 = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 16, Lo.Lower.imm_lab(idb)} : Ir.Bir.Stmt}
            +hs0 = Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{regs1, Sm.Sem.store64(mem1, Sm.Sem.addr32(w, 0), hdr)},
              Sm.Sem.reg_get(regs1, dst), p, hd1d)
            +hs8 = Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m2, Sm.Sem.addr32(w, 8), va)},
              Sm.Sem.reg_get(regs1, dst), p, hd1b)
            +hs16 = Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m3, Sm.Sem.addr32(w, 16), vb)},
              Sm.Sem.reg_get(regs1, dst), p, hd2a)
            +hstores = LP.sem_exec_seq(~on_call, 2n+efuel, s0, Ir.Bir.Stmt.seq{s8, s16}, regs1, mem1, regs1, m2, Sm.Bir.Step.cont{regs1, m4},
              hs0, LP.sem_exec_seq(~on_call, 1n+efuel, s8, s16, regs1, m2, regs1, m3, Sm.Bir.Step.cont{regs1, m4}, hs8, hs16))
            +hif = Equal.trans(Sm.Bir.Step,
              Sm.Sem.exec(~on_call, 4n+efuel, Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.seq{s0, Ir.Bir.Stmt.seq{s8, s16}}}, regs1, mem1),
              Sm.Sem.exec(~on_call, 3n+efuel, Ir.Bir.Stmt.seq{s0, Ir.Bir.Stmt.seq{s8, s16}}, regs1, mem1),
              Sm.Bir.Step.cont{regs1, m4},
              LP.sem_exec_if_false(~on_call, 3n+efuel, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.seq{s0, Ir.Bir.Stmt.seq{s8, s16}}, regs1, mem1, hcond),
              hstores)
            +hfull = LP.sem_exec_seq(~on_call, 4n+efuel,
              Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(2)}], dst},
              Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.seq{s0, Ir.Bir.Stmt.seq{s8, s16}}},
              regs, mem, regs1, mem1, Sm.Bir.Step.cont{regs1, m4}, hcall, hif)
            +ha0 = LP.addr32_zero(p)
            +hld0 = Equal.trans(Word(64n),
              Sm.Sem.load64(m4, Sm.Sem.addr32(p, 0)),
              Sm.Sem.load64(m2, Sm.Sem.addr32(p, 0)),
              Vl.Node.header(1, Vl.NodeKind.tup{}, Vl.NodeFlag.value(), 2),
              (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) :
                {Sm.Sem.load64(Sm.Sem.store64(Sm.Sem.store64(m2, Nat.add(p0, 8n), va), Nat.add(p0, 16n), vb), _)
                  == Sm.Sem.load64(m2, _) : Word(64n)};
               Equal.trans(Word(64n),
                Sm.Sem.load64(Sm.Sem.store64(Sm.Sem.store64(m2, Nat.add(p0, 8n), va), Nat.add(p0, 16n), vb), p0),
                Sm.Sem.load64(Sm.Sem.store64(m2, Nat.add(p0, 8n), va), p0),
                Sm.Sem.load64(m2, p0),
                LP.load64_store64_plus16(Sm.Sem.store64(m2, Nat.add(p0, 8n), va), p0, vb),
                LP.load64_store64_plus8(m2, p0, va))),
              Bp.BirP.load64_store64_same(mem1, Sm.Sem.addr32(p, 0), hdr))
            +hld8 = Equal.trans(Word(64n),
              Sm.Sem.load64(m4, Sm.Sem.addr32(p, 8)),
              Sm.Sem.load64(m3, Sm.Sem.addr32(p, 8)),
              va,
              LP.load64_store64_8_16(m3, p0, vb),
              Bp.BirP.load64_store64_same(m2, Sm.Sem.addr32(p, 8), va))
            +hld16 = Bp.BirP.load64_store64_same(m3, Sm.Sem.addr32(p, 16), vb)
            (hfull,
              (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs1, dst), p, hd2b) : LP.ValRel(labs, m4, _, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{ka}, Bk.Term.Lab{kb}});
               (1, ({==}, (halign, (hnn2, (hld0, ((ida, (hla, hld8)), (idb, (hlb, hld16))))))))))
              )))))

# Direct corollaries for `Lower.emit_decode_bytes` constructors under `Lower.seed_labs()`:
# `Program.bytes([])`, `Program.word(0n, WNil{})`, and `Program.bit(b)`!
def LP.decode_nil_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +efuel: Nat,
  +dst: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +p: Word(64n),
  +mem1: List<&2, Word(8n)>,
  halloc: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(2)], mem) == Sm.Bir.Step.ret{p, mem1} : Sm.Bir.Step},
  halign: {Sd.Word.low(3n, 61n, p) == Word.zero(3n) : Word(3n)},
  hnonnull: {Sd.Word.is_zero(64n, p) == False{} : Bool}
) ->
  {Sm.Sem.exec(~on_call, 5n+efuel, Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.nil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), dst), regs, mem)
    == Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, p), LP.tup_mem(mem1, p, Bk.Quan.Q1{}, LP.lab_word(Lo.Lower.lab.nil()), LP.lab_word(Lo.Lower.lab.unit()))} : Sm.Bir.Step} &
  LP.ValRel(Lo.Lower.seed_labs(), LP.tup_mem(mem1, p, Bk.Quan.Q1{}, LP.lab_word(Lo.Lower.lab.nil()), LP.lab_word(Lo.Lower.lab.unit())),
    Sm.Sem.reg_get(Sm.Sem.reg_set(regs, dst, p), dst), Pg.Program.bytes([])):
  LP.emit_alloc_tup_imm_sound(~on_call, efuel, Lo.Lower.seed_labs(),
    Pg.Program.name.nil(), Pg.Program.name.unit(), Lo.Lower.lab.nil(), Lo.Lower.lab.unit(),
    dst, regs, mem, p, mem1, halloc, halign, hnonnull, LP.seed_nil(), LP.seed_unit())

def LP.decode_wnil_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +efuel: Nat,
  +dst: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +p: Word(64n),
  +mem1: List<&2, Word(8n)>,
  halloc: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(2)], mem) == Sm.Bir.Step.ret{p, mem1} : Sm.Bir.Step},
  halign: {Sd.Word.low(3n, 61n, p) == Word.zero(3n) : Word(3n)},
  hnonnull: {Sd.Word.is_zero(64n, p) == False{} : Bool}
) ->
  {Sm.Sem.exec(~on_call, 5n+efuel, Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.wnil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), dst), regs, mem)
    == Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, p), LP.tup_mem(mem1, p, Bk.Quan.Q1{}, LP.lab_word(Lo.Lower.lab.wnil()), LP.lab_word(Lo.Lower.lab.unit()))} : Sm.Bir.Step} &
  LP.ValRel(Lo.Lower.seed_labs(), LP.tup_mem(mem1, p, Bk.Quan.Q1{}, LP.lab_word(Lo.Lower.lab.wnil()), LP.lab_word(Lo.Lower.lab.unit())),
    Sm.Sem.reg_get(Sm.Sem.reg_set(regs, dst, p), dst), Pg.Program.word(0n, WNil{})):
  LP.emit_alloc_tup_imm_sound(~on_call, efuel, Lo.Lower.seed_labs(),
    Pg.Program.name.wnil(), Pg.Program.name.unit(), Lo.Lower.lab.wnil(), Lo.Lower.lab.unit(),
    dst, regs, mem, p, mem1, halloc, halign, hnonnull, LP.seed_wnil(), LP.seed_unit())

def LP.decode_bit_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +efuel: Nat,
  +dst: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +p: Word(64n),
  +mem1: List<&2, Word(8n)>,
  b: Bool,
  halloc: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(2)], mem) == Sm.Bir.Step.ret{p, mem1} : Sm.Bir.Step},
  halign: {Sd.Word.low(3n, 61n, p) == Word.zero(3n) : Word(3n)},
  hnonnull: {Sd.Word.is_zero(64n, p) == False{} : Bool}
) ->
  {Sm.Sem.exec(~on_call, 5n+efuel, Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(LP.bit_lab(b)), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), dst), regs, mem)
    == Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, p), LP.tup_mem(mem1, p, Bk.Quan.Q1{}, LP.lab_word(LP.bit_lab(b)), LP.lab_word(Lo.Lower.lab.unit()))} : Sm.Bir.Step} &
  LP.ValRel(Lo.Lower.seed_labs(), LP.tup_mem(mem1, p, Bk.Quan.Q1{}, LP.lab_word(LP.bit_lab(b)), LP.lab_word(Lo.Lower.lab.unit())),
    Sm.Sem.reg_get(Sm.Sem.reg_set(regs, dst, p), dst), Pg.Program.bit(b)):
  match b:
    case True{}:
      LP.emit_alloc_tup_imm_sound(~on_call, efuel, Lo.Lower.seed_labs(),
        Pg.Program.name.true(), Pg.Program.name.unit(), Lo.Lower.lab.true(), Lo.Lower.lab.unit(),
        dst, regs, mem, p, mem1, halloc, halign, hnonnull, LP.seed_true(), LP.seed_unit())
    case False{}:
      LP.emit_alloc_tup_imm_sound(~on_call, efuel, Lo.Lower.seed_labs(),
        Pg.Program.name.false(), Pg.Program.name.unit(), Lo.Lower.lab.false(), Lo.Lower.lab.unit(),
        dst, regs, mem, p, mem1, halloc, halign, hnonnull, LP.seed_false(), LP.seed_unit())


