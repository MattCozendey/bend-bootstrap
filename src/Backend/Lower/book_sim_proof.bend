import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../../Eval/impl.bend as El
import ../impl.bend as BkEnd
import ../Value/impl.bend as Vl
import ../Value/proof.bend as Vp
import ../Ir/impl.bend as Ir
import ../Ir/sem.bend as Sm
import ../Ir/proof.bend as Bp
import ../WasmEmit/impl.bend as Em
import ./impl.bend as Lo
import ./proof.bend as LP

# Backend.Lower.BookSimProof
# ==========================
#
# Layer B soundness proofs extending `src/Backend/Lower/proof.bend` (`LP.ValRel`)
# to multi-def books, self-tail-recursion loops, lifted closures (`call_ref`),
# and the host byte-list codec (`Lower.emit_decode_bytes`, `Lower.emit_encode_bytes`,
# `Lower.entry_wrapper`):
#
#   0. Core arithmetic, memory-frame, and existential-fuel `BSp.ExecTo` combinators.
#   1. Multi-def signatures, direct calls (`Lower.emit_call.self(False, ...)`),
#      self-tail-call staged parameter shuffle (`assign_params` + `copy_from_temps`),
#      structured `Bir.Stmt.while` tail-recursion loops (`Lower.wrap_body`),
#      `Lower.def_to_unit`, and `Lower.book`.
#   2. Lifted closures: `BSp.exec_ref` (extending `Sm.Sem.exec` with `call_ref`),
#      `BSp.ClosRel` / `BSp.ValRel`, `Lower.emit_closure_alloc`,
#      `Lower.unpack_env.go` / `Lower.closure_to_unit`, and `Lower.emit_open_app`
#      simulating Bend2 `Eval.redex` beta-reduction `(Lam{p, body} x)`.
#   3. Host byte-list codec: bounded `BSp.ValRelBound` & abstract bump allocator,
#      `Lower.emit_decode_bytes`, `Lower.emit_encode_bytes`, and `Lower.entry_wrapper`.

# ==============================================================================
# 0. Core Logic, Nat Arithmetic, Memory Frame, & `BSp.ExecTo` Combinators
# ==============================================================================

type BSp.Or2<A: Data, B: Data> is Data:
  BSp.Or2.inl{x: A}
  BSp.Or2.inr{y: B}

def BSp.use_ex2(-A: Data, -B: @-x: A -> Data, -R: Type, p: LP.LP.Exists2(A, B), k: @+x: A -> B(x) -> R) -> R:
  (+x, y) = p
  k(x, y)

def BSp.use_sig21(-A: Data, -B: @-x: A -> Type, -R: Type, p: Sigma<&2, &1, A, B>, k: @+x: A -> B(x) -> R) -> R:
  (+x, y) = p
  k(x, y)

def BSp.use_and(-A: Type, -B: Type, -R: Type, p: A & B, k: A -> B -> R) -> R:
  (a, b) = p
  k(a, b)

def BSp.use_and2(-A: Data, -B: Data, -R: Type, p: LP.LP.And2(A, B), k: A -> B -> R) -> R:
  (a, b) = p
  k(a, b)

def BSp.use_or2(-A: Data, -B: Data, -R: Type, p: BSp.Or2<A, B>, on_l: A -> R, on_r: B -> R) -> R:
  match p:
    case BSp.Or2.inl{x}: on_l(x)
    case BSp.Or2.inr{y}: on_r(y)

def BSp.nat_add_comm(a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, LP.LP.nat_add_zero_r(b))
    case 1n+(+p):
      Equal.trans(Nat, 1n+Nat.add(p, b), 1n+Nat.add(b, p), Nat.add(b, 1n+p),
        Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, b), Nat.add(b, p), BSp.nat_add_comm(p, b)),
        Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), LP.LP.nat_add_succ_r(b, p)))

def BSp.nat_add_assoc(a: Nat, +b: Nat, +c: Nat) ->
  {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x,
        Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), BSp.nat_add_assoc(p, b, c))

def BSp.nat_eq_refl(a: Nat) -> {Nat.is_eq(a, a) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+p: BSp.nat_eq_refl(p)

def BSp.nat_eq_implies(a: Nat, b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: LP.LP.ft({0n == b : Nat}, h)
    case 1n+_ 0n: LP.LP.ft({a == 0n : Nat}, h)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, x => 1n+x, p, q, BSp.nat_eq_implies(p, q, h))

def BSp.nat_eq_sym(a: Nat, b: Nat) -> {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+p 1n+q: BSp.nat_eq_sym(p, q)

def BSp.nat_ne_sym(+a: Nat, +b: Nat, h: {Nat.is_eq(a, b) == False{} : Bool}) ->
  {Nat.is_eq(b, a) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(b, a), Nat.is_eq(a, b), False{}, BSp.nat_eq_sym(b, a), h)

def BSp.nat_lt_trans(a: Nat, b: Nat, c: Nat,
  hab: {Nat.is_lt(a, b) == True{} : Bool},
  hbc: {Nat.is_lt(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case _ 0n _:
      Empty.absurd({Nat.is_lt(a, c) == True{} : Bool}, LP.LP.nat_not_lt_zero(a, hab))
    case _ _ 0n:
      Empty.absurd({Nat.is_lt(a, 0n) == True{} : Bool}, LP.LP.nat_not_lt_zero(b, hbc))
    case 0n 1n+_ 1n+_:
      {==}
    case 1n+p 1n+q 1n+r:
      BSp.nat_lt_trans(p, q, r, hab, hbc)

def BSp.nat_lt_add_r(a: Nat, b: Nat, +c: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(a, Nat.add(b, c)) == True{} : Bool}:
  match a b:
    case _ 0n:
      Empty.absurd({Nat.is_lt(a, c) == True{} : Bool}, LP.LP.nat_not_lt_zero(a, h))
    case 0n 1n+_:
      {==}
    case 1n+p 1n+q:
      BSp.nat_lt_add_r(p, q, c, h)

def BSp.nat_lt_add_l(k: Nat, +a: Nat, +b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(k, a), Nat.add(k, b)) == True{} : Bool}:
  match k:
    case 0n: h
    case 1n+p: BSp.nat_lt_add_l(p, a, b, h)

def BSp.nat_lt_add_r_both(a: Nat, b: Nat, +k: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(a, k), Nat.add(b, k)) == True{} : Bool}:
  match a b:
    case _ 0n:
      Empty.absurd({Nat.is_lt(Nat.add(a, k), k) == True{} : Bool}, LP.LP.nat_not_lt_zero(a, h))
    case 0n 1n+(+q):
      %BSp.nat_add_comm(k, q) : {Nat.is_lt(k, 1n+_) == True{} : Bool}
      BSp.nat_lt_add_r(k, 1n+k, q, Bp.BirP.lt_succ_self(k))
    case 1n+p 1n+q:
      BSp.nat_lt_add_r_both(p, q, k, h)

def BSp.nat_le_refl(a: Nat) -> {Nat.is_lt(a, 1n+a) == True{} : Bool}:
  Bp.BirP.lt_succ_self(a)

def BSp.nat_le_trans(a: Nat, b: Nat, c: Nat,
  hab: {Nat.is_lt(a, 1n+b) == True{} : Bool},
  hbc: {Nat.is_lt(b, 1n+c) == True{} : Bool}) -> {Nat.is_lt(a, 1n+c) == True{} : Bool}:
  match a b c:
    case 0n _ _: {==}
    case 1n+p 0n _:
      Empty.absurd({Nat.is_lt(1n+p, 1n+c) == True{} : Bool}, LP.LP.nat_not_lt_zero(p, hab))
    case 1n+p 1n+q 0n:
      Empty.absurd({Nat.is_lt(1n+p, 1n) == True{} : Bool}, LP.LP.nat_not_lt_zero(q, hbc))
    case 1n+p 1n+q 1n+r:
      BSp.nat_le_trans(p, q, r, hab, hbc)

def BSp.nat_lt_of_lt_le(a: Nat, b: Nat, c: Nat,
  hab: {Nat.is_lt(a, b) == True{} : Bool},
  hbc: {Nat.is_lt(b, 1n+c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case _ 0n _:
      Empty.absurd({Nat.is_lt(a, c) == True{} : Bool}, LP.LP.nat_not_lt_zero(a, hab))
    case _ 1n+q 0n:
      Empty.absurd({Nat.is_lt(a, 0n) == True{} : Bool}, LP.LP.nat_not_lt_zero(q, hbc))
    case 0n 1n+_ 1n+_:
      {==}
    case 1n+p 1n+q 1n+r:
      BSp.nat_lt_of_lt_le(p, q, r, hab, hbc)

def BSp.nat_lt_of_le_lt(a: Nat, b: Nat, c: Nat,
  hab: {Nat.is_lt(a, 1n+b) == True{} : Bool},
  hbc: {Nat.is_lt(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case _ _ 0n:
      Empty.absurd({Nat.is_lt(a, 0n) == True{} : Bool}, LP.LP.nat_not_lt_zero(b, hbc))
    case 0n _ 1n+_:
      {==}
    case 1n+p 0n 1n+_:
      Empty.absurd({Nat.is_lt(1n+p, c) == True{} : Bool}, LP.LP.nat_not_lt_zero(p, hab))
    case 1n+p 1n+q 1n+r:
      BSp.nat_lt_of_le_lt(p, q, r, hab, hbc)

def BSp.nat_lt_ne_lr(+a: Nat, +b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_eq(a, b) == False{} : Bool}:
  BSp.nat_ne_sym(b, a, Bp.BirP.lt_ne(a, b, h))

def BSp.nat_not_lt_self(a: Nat) -> {Nat.is_lt(a, a) == False{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+p: BSp.nat_not_lt_self(p)

def BSp.nat_not_lt_of_ge(a: Nat, b: Nat, h: {Nat.is_lt(b, 1n+a) == True{} : Bool}) ->
  {Nat.is_lt(a, b) == False{} : Bool}:
  match a b:
    case _ 0n: {==}
    case 0n 1n+q:
      Empty.absurd({True{} == False{} : Bool}, LP.LP.nat_not_lt_zero(q, h))
    case 1n+p 1n+q:
      BSp.nat_not_lt_of_ge(p, q, h)

def BSp.nat_ge_of_not_lt(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == False{} : Bool}) ->
  {Nat.is_lt(b, 1n+a) == True{} : Bool}:
  match a b:
    case _ 0n: {==}
    case 0n 1n+_:
      LP.LP.tf({Nat.is_lt(b, 1n) == True{} : Bool}, h)
    case 1n+p 1n+q:
      BSp.nat_ge_of_not_lt(p, q, h)

# Memory agreement predicates (in `Data` for free reuse) and store/load frame laws
def BSp.MemAgreeBelow(+m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>, bound: Nat) -> Data:
  match bound:
    case 0n: Unit
    case 1n+p:
      LP.LP.And2({Sm.Sem.byte_get(m1, p) == Sm.Sem.byte_get(m2, p) : Word(8n)},
                 BSp.MemAgreeBelow(m1, m2, p))

def BSp.MemAgreeRange(+m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>, +start: Nat, len: Nat) -> Data:
  match len:
    case 0n: Unit
    case 1n+p:
      LP.LP.And2({Sm.Sem.byte_get(m1, start) == Sm.Sem.byte_get(m2, start) : Word(8n)},
                 BSp.MemAgreeRange(m1, m2, 1n+start, p))

def BSp.mem_agree_below_refl(+m: List<&2, Word(8n)>, bound: Nat) -> BSp.MemAgreeBelow(m, m, bound):
  match bound:
    case 0n: Unit{}
    case 1n+p: ({==}, BSp.mem_agree_below_refl(m, p))

def BSp.mem_agree_below_sym(
  +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>, bound: Nat,
  h: BSp.MemAgreeBelow(m1, m2, bound)
) -> BSp.MemAgreeBelow(m2, m1, bound):
  match bound:
    case 0n: Unit{}
    case 1n+p:
      (hp, hrest) = h
      (Equal.sym(Word(8n), Sm.Sem.byte_get(m1, p), Sm.Sem.byte_get(m2, p), hp),
       BSp.mem_agree_below_sym(m1, m2, p, hrest))

def BSp.mem_agree_below_trans(
  +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>, +m3: List<&2, Word(8n)>, bound: Nat,
  h12: BSp.MemAgreeBelow(m1, m2, bound), h23: BSp.MemAgreeBelow(m2, m3, bound)
) -> BSp.MemAgreeBelow(m1, m3, bound):
  match bound:
    case 0n: Unit{}
    case 1n+p:
      (a12, r12) = h12
      (a23, r23) = h23
      (Equal.trans(Word(8n), Sm.Sem.byte_get(m1, p), Sm.Sem.byte_get(m2, p), Sm.Sem.byte_get(m3, p), a12, a23),
       BSp.mem_agree_below_trans(m1, m2, m3, p, r12, r23))

def BSp.nat_lt_of_le_ne(a: Nat, b: Nat,
  hle: {Nat.is_lt(a, 1n+b) == True{} : Bool},
  hne: {Nat.is_eq(a, b) == False{} : Bool}
) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n: LP.LP.tf({False{} == True{} : Bool}, hne)
    case 0n 1n+_: {==}
    case 1n+p 0n: Empty.absurd({False{} == True{} : Bool}, LP.LP.nat_not_lt_zero(p, hle))
    case 1n+p 1n+q: BSp.nat_lt_of_le_ne(p, q, hle, hne)

def BSp.mem_agree_below_get.eq(
  +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>, +p: Nat, +a: Nat,
  hp: {Sm.Sem.byte_get(m1, p) == Sm.Sem.byte_get(m2, p) : Word(8n)},
  hrest: BSp.MemAgreeBelow(m1, m2, p),
  hlt: {Nat.is_lt(a, 1n+p) == True{} : Bool},
  eq: Bool, heq: {Nat.is_eq(a, p) == eq : Bool},
  ih: {Nat.is_lt(a, p) == True{} : Bool} -> {Sm.Sem.byte_get(m1, a) == Sm.Sem.byte_get(m2, a) : Word(8n)}
) -> {Sm.Sem.byte_get(m1, a) == Sm.Sem.byte_get(m2, a) : Word(8n)}:
  match eq:
    case True{}:
      %Equal.sym(Nat, a, p, BSp.nat_eq_implies(a, p, heq)) :
        {Sm.Sem.byte_get(m1, _) == Sm.Sem.byte_get(m2, _) : Word(8n)}
      hp
    case False{}:
      ih(BSp.nat_lt_of_le_ne(a, p, hlt, heq))

def BSp.mem_agree_below_get(
  +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>, bound: Nat, +a: Nat,
  h: BSp.MemAgreeBelow(m1, m2, bound),
  hlt: {Nat.is_lt(a, bound) == True{} : Bool}
) -> {Sm.Sem.byte_get(m1, a) == Sm.Sem.byte_get(m2, a) : Word(8n)}:
  match bound:
    case 0n:
      Empty.absurd({Sm.Sem.byte_get(m1, a) == Sm.Sem.byte_get(m2, a) : Word(8n)}, LP.LP.nat_not_lt_zero(a, hlt))
    case 1n+(+p):
      (hp, +hrest) = h
      BSp.mem_agree_below_get.eq(m1, m2, p, a, hp, hrest, hlt, Nat.is_eq(a, p), {==},
        h2 => BSp.mem_agree_below_get(m1, m2, p, a, hrest, h2))

def BSp.mem_agree_below_weaken(
  +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>, b1: Nat, +b2: Nat,
  +hle: {Nat.is_lt(b1, 1n+b2) == True{} : Bool},
  +h: BSp.MemAgreeBelow(m1, m2, b2)
) -> BSp.MemAgreeBelow(m1, m2, b1):
  match b1:
    case 0n: Unit{}
    case 1n+(+p):
      (BSp.mem_agree_below_get(m1, m2, b2, p, h, hle),
       BSp.mem_agree_below_weaken(m1, m2, p, b2, Bp.BirP.lt_step(p, b2, hle), h))

def BSp.byte_get_store_ge(
  n: Nat, +mem: List<&2, Word(8n)>, +start: Nat, +c: Nat, +w: Word(Nat.mul(n, 8n))
) ->
  {Nat.is_lt(Nat.add(start, n), 1n+c) == True{} : Bool} ->
  {Sm.Sem.byte_get(Sm.Sem.store_le(n, mem, start, w), c) == Sm.Sem.byte_get(mem, c) : Word(8n)}:
  match n w:
    case 0n _:
      _ => {==}
    case 1n+(+p) w0:
      hge =>
        LP.LP.dup_eq(Bool, Nat.is_lt(Nat.add(start, 1n+p), 1n+c), True{}, hge,
          {Sm.Sem.byte_get(Sm.Sem.store_le(1n+p, mem, start, w0), c) == Sm.Sem.byte_get(mem, c) : Word(8n)})(
          h1 => h2 =>
            +lo = Sd.Word.low(8n, Nat.mul(p, 8n), w0)
            +hi = Sd.Word.high(8n, Nat.mul(p, 8n), w0)
            +hnext = LP.LP.lt_succ_shift(start, p, c, h1)
            +hlt = LP.LP.lt_base_from_add(start, p, c, h2)
            Equal.trans(Word(8n),
              Sm.Sem.byte_get(Sm.Sem.store_le(p, Sm.Sem.byte_set(mem, start, lo), 1n+start, hi), c),
              Sm.Sem.byte_get(Sm.Sem.byte_set(mem, start, lo), c),
              Sm.Sem.byte_get(mem, c),
              BSp.byte_get_store_ge(p, Sm.Sem.byte_set(mem, start, lo), 1n+start, c, hi)(hnext),
              Bp.BirP.byte_get_set_other(mem, start, c, lo)(BSp.nat_lt_ne_lr(start, c, hlt))))

def BSp.store_le_agree_below.go(
  +n: Nat, +mem: List<&2, Word(8n)>, +start: Nat, +w: Word(Nat.mul(n, 8n)),
  bound: Nat, +hle: {Nat.is_lt(bound, 1n+start) == True{} : Bool}
) -> BSp.MemAgreeBelow(Sm.Sem.store_le(n, mem, start, w), mem, bound):
  match bound:
    case 0n: Unit{}
    case 1n+(+p):
      (Bp.BirP.byte_get_store_lt(n, mem, start, p, w)(hle),
       BSp.store_le_agree_below.go(n, mem, start, w, p, Bp.BirP.lt_step(p, start, hle)))

def BSp.store_le_agree_below(
  +n: Nat, +mem: List<&2, Word(8n)>, +start: Nat, +w: Word(Nat.mul(n, 8n))
) -> BSp.MemAgreeBelow(Sm.Sem.store_le(n, mem, start, w), mem, start):
  BSp.store_le_agree_below.go(n, mem, start, w, start, Bp.BirP.lt_succ_self(start))

def BSp.store_le_agree_above_range(
  len: Nat, +n: Nat, +mem: List<&2, Word(8n)>, +start: Nat, +w: Word(Nat.mul(n, 8n)),
  +base: Nat, +hge: {Nat.is_lt(Nat.add(start, n), 1n+base) == True{} : Bool}
) -> BSp.MemAgreeRange(Sm.Sem.store_le(n, mem, start, w), mem, base, len):
  match len:
    case 0n: Unit{}
    case 1n+p:
      (BSp.byte_get_store_ge(n, mem, start, base, w)(hge),
       BSp.store_le_agree_above_range(p, n, mem, start, w, 1n+base, Bp.BirP.lt_step(Nat.add(start, n), 1n+base, hge)))

def BSp.load_le_agree_range(
  m: Nat, +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>, +base: Nat,
  hag: BSp.MemAgreeRange(m1, m2, base, m)
) -> {Sm.Sem.load_le(m, m1, base) == Sm.Sem.load_le(m, m2, base) : Word(Nat.mul(m, 8n))}:
  match m:
    case 0n: {==}
    case 1n+(+p):
      (hb, hrest) = hag
      +hr = BSp.load_le_agree_range(p, m1, m2, 1n+base, hrest)
      %Equal.sym(Word(8n), Sm.Sem.byte_get(m1, base), Sm.Sem.byte_get(m2, base), hb) :
        {Sd.Word.cat(8n, Nat.mul(p, 8n), _, Sm.Sem.load_le(p, m1, 1n+base))
          == Sd.Word.cat(8n, Nat.mul(p, 8n), Sm.Sem.byte_get(m2, base), Sm.Sem.load_le(p, m2, 1n+base)) : Word(Nat.add(8n, Nat.mul(p, 8n)))}
      Equal.cong(Word(Nat.mul(p, 8n)), Word(Nat.add(8n, Nat.mul(p, 8n))),
        r => Sd.Word.cat(8n, Nat.mul(p, 8n), Sm.Sem.byte_get(m2, base), r),
        Sm.Sem.load_le(p, m1, 1n+base), Sm.Sem.load_le(p, m2, 1n+base), hr)

def BSp.mem_agree_below_to_range(
  m: Nat, +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>, +base: Nat, +bound: Nat,
  +hag: BSp.MemAgreeBelow(m1, m2, bound),
  +hle: {Nat.is_lt(Nat.add(base, m), 1n+bound) == True{} : Bool}
) -> BSp.MemAgreeRange(m1, m2, base, m):
  match m:
    case 0n: Unit{}
    case 1n+(+p):
      (BSp.mem_agree_below_get(m1, m2, bound, base, hag, LP.LP.lt_base_from_add(base, p, bound, hle)),
       BSp.mem_agree_below_to_range(p, m1, m2, 1n+base, bound, hag, LP.LP.lt_succ_shift(base, p, bound, hle)))

def BSp.load_le_agree_below(
  +m: Nat, +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>, +base: Nat, +bound: Nat,
  +hag: BSp.MemAgreeBelow(m1, m2, bound),
  +hle: {Nat.is_lt(Nat.add(base, m), 1n+bound) == True{} : Bool}
) -> {Sm.Sem.load_le(m, m1, base) == Sm.Sem.load_le(m, m2, base) : Word(Nat.mul(m, 8n))}:
  BSp.load_le_agree_range(m, m1, m2, base, BSp.mem_agree_below_to_range(m, m1, m2, base, bound, hag, hle))

# Existential-fuel Bir execution predicate & composable combinators
def BSp.ExecTo(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +s: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +res: Sm.Bir.Step
) -> Data:
  LP.LP.Exists2(Nat, fuel => {Sm.Sem.exec(~on_call, fuel, s, regs, mem) == res : Sm.Bir.Step})

def BSp.exec_to_nop(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>
) -> BSp.ExecTo(~on_call, Ir.Bir.Stmt.nop{}, regs, mem, Sm.Bir.Step.cont{regs, mem}):
  (1n, {==})

def BSp.exec_to_set(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +r: Nat, +e: Ir.Bir.Expr, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>
) -> BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{r, e}, regs, mem,
       Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, r, Sm.Sem.eval_expr(e, regs, mem)), mem}):
  (1n, {==})

def BSp.exec_to_store64(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +addr: Ir.Bir.Expr, +off: U32, +val: Ir.Bir.Expr,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>
) -> BSp.ExecTo(~on_call, Ir.Bir.Stmt.store64{addr, off, val}, regs, mem,
       Sm.Bir.Step.cont{regs, Sm.Sem.store64(mem, Sm.Sem.addr32(Sm.Sem.eval_expr(addr, regs, mem), off), Sm.Sem.eval_expr(val, regs, mem))}):
  (1n, {==})

def BSp.exec_to_store32(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +addr: Ir.Bir.Expr, +off: U32, +val: Ir.Bir.Expr,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>
) -> BSp.ExecTo(~on_call, Ir.Bir.Stmt.store32{addr, off, val}, regs, mem,
       Sm.Bir.Step.cont{regs, Sm.Sem.store32(mem, Sm.Sem.addr32(Sm.Sem.eval_expr(addr, regs, mem), off), Sm.Sem.eval_expr(val, regs, mem))}):
  (1n, {==})

def BSp.exec_to_ret(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +e: Ir.Bir.Expr, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>
) -> BSp.ExecTo(~on_call, Ir.Bir.Stmt.ret{e}, regs, mem,
       Sm.Bir.Step.ret{Sm.Sem.eval_expr(e, regs, mem), mem}):
  (1n, {==})

def BSp.exec_to_halt(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +st: U32, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>
) -> BSp.ExecTo(~on_call, Ir.Bir.Stmt.halt{st}, regs, mem, Sm.Bir.Step.halt{st, mem}):
  (1n, {==})

def BSp.exec_to_call_ret(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fi: U32, +args: List<&2, Ir.Bir.Expr>, +dst: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +v: Word(64n), +mem2: List<&2, Word(8n)>,
  hc: {on_call(fi, Sm.Sem.eval_exprs(args, regs, mem), mem) == Sm.Bir.Step.ret{v, mem2} : Sm.Bir.Step}
) -> BSp.ExecTo(~on_call, Ir.Bir.Stmt.call{fi, args, dst}, regs, mem,
       Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, v), mem2}):
  (1n, Equal.cong(Sm.Bir.Step, Sm.Bir.Step, r => Sm.Sem.exec.call_done(dst, regs, r),
    on_call(fi, Sm.Sem.eval_exprs(args, regs, mem), mem), Sm.Bir.Step.ret{v, mem2}, hc))

def BSp.exec_to_call_halt(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fi: U32, +args: List<&2, Ir.Bir.Expr>, +dst: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +st: U32, +mem2: List<&2, Word(8n)>,
  hc: {on_call(fi, Sm.Sem.eval_exprs(args, regs, mem), mem) == Sm.Bir.Step.halt{st, mem2} : Sm.Bir.Step}
) -> BSp.ExecTo(~on_call, Ir.Bir.Stmt.call{fi, args, dst}, regs, mem, Sm.Bir.Step.halt{st, mem2}):
  (1n, Equal.cong(Sm.Bir.Step, Sm.Bir.Step, r => Sm.Sem.exec.call_done(dst, regs, r),
    on_call(fi, Sm.Sem.eval_exprs(args, regs, mem), mem), Sm.Bir.Step.halt{st, mem2}, hc))

def BSp.exec_to_seq(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +a: Ir.Bir.Stmt, +b: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +regs1: List<&2, Word(64n)>, +mem1: List<&2, Word(8n)>,
  +res: Sm.Bir.Step,
  hnd: {LP.LP.step_not_done(res) == True{} : Bool},
  ea: BSp.ExecTo(~on_call, a, regs, mem, Sm.Bir.Step.cont{regs1, mem1}),
  eb: BSp.ExecTo(~on_call, b, regs1, mem1, res)
) -> BSp.ExecTo(~on_call, Ir.Bir.Stmt.seq{a, b}, regs, mem, res):
  (+fa, ha) = ea
  (+fb, hb) = eb
  LP.LP.dup_eq(Sm.Bir.Step, Sm.Sem.exec(~on_call, fa, a, regs, mem), Sm.Bir.Step.cont{regs1, mem1}, ha,
    BSp.ExecTo(~on_call, Ir.Bir.Stmt.seq{a, b}, regs, mem, res))(
    ha1 => ha2 =>
    LP.LP.dup_eq(Sm.Bir.Step, Sm.Sem.exec(~on_call, fb, b, regs1, mem1), res, hb,
      BSp.ExecTo(~on_call, Ir.Bir.Stmt.seq{a, b}, regs, mem, res))(
      hb1 => hb2 =>
      +hnd_a = Equal.cong(Sm.Bir.Step, Bool, r => LP.LP.step_not_done(r),
        Sm.Sem.exec(~on_call, fa, a, regs, mem), Sm.Bir.Step.cont{regs1, mem1}, ha1)
      +hnd_b = Equal.trans(Bool, LP.LP.step_not_done(Sm.Sem.exec(~on_call, fb, b, regs1, mem1)),
        LP.LP.step_not_done(res), True{},
        Equal.cong(Sm.Bir.Step, Bool, r => LP.LP.step_not_done(r),
          Sm.Sem.exec(~on_call, fb, b, regs1, mem1), res, hb1), hnd)
      +ha_lift = Equal.trans(Sm.Bir.Step,
        Sm.Sem.exec(~on_call, Nat.add(fa, fb), a, regs, mem),
        Sm.Sem.exec(~on_call, fa, a, regs, mem),
        Sm.Bir.Step.cont{regs1, mem1},
        LP.LP.sem_exec_mono(~on_call, fa, fb, a, regs, mem, hnd_a), ha2)
      +hb_lift = Equal.trans(Sm.Bir.Step,
        Sm.Sem.exec(~on_call, Nat.add(fa, fb), b, regs1, mem1),
        Sm.Sem.exec(~on_call, Nat.add(fb, fa), b, regs1, mem1),
        res,
        Equal.cong(Nat, Sm.Bir.Step, f => Sm.Sem.exec(~on_call, f, b, regs1, mem1),
          Nat.add(fa, fb), Nat.add(fb, fa), BSp.nat_add_comm(fa, fb)),
        Equal.trans(Sm.Bir.Step,
          Sm.Sem.exec(~on_call, Nat.add(fb, fa), b, regs1, mem1),
          Sm.Sem.exec(~on_call, fb, b, regs1, mem1),
          res,
          LP.LP.sem_exec_mono(~on_call, fb, fa, b, regs1, mem1, hnd_b), hb2))
      (1n+Nat.add(fa, fb),
        LP.LP.sem_exec_seq(~on_call, Nat.add(fa, fb), a, b, regs, mem, regs1, mem1, res, ha_lift, hb_lift))))

def BSp.exec_to_seq_halt(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +a: Ir.Bir.Stmt, +b: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +st: U32, +mem1: List<&2, Word(8n)>,
  ea: BSp.ExecTo(~on_call, a, regs, mem, Sm.Bir.Step.halt{st, mem1})
) -> BSp.ExecTo(~on_call, Ir.Bir.Stmt.seq{a, b}, regs, mem, Sm.Bir.Step.halt{st, mem1}):
  (+fa, ha) = ea
  (1n+fa,
    Equal.cong(Sm.Bir.Step, Sm.Bir.Step,
      r => Sm.Sem.exec.seq_next(r, rs2 => m2 => Sm.Sem.exec(~on_call, fa, b, rs2, m2)),
      Sm.Sem.exec(~on_call, fa, a, regs, mem), Sm.Bir.Step.halt{st, mem1}, ha))

def BSp.exec_to_seq_ret(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +a: Ir.Bir.Stmt, +b: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +v: Word(64n), +mem1: List<&2, Word(8n)>,
  ea: BSp.ExecTo(~on_call, a, regs, mem, Sm.Bir.Step.ret{v, mem1})
) -> BSp.ExecTo(~on_call, Ir.Bir.Stmt.seq{a, b}, regs, mem, Sm.Bir.Step.ret{v, mem1}):
  (+fa, ha) = ea
  (1n+fa,
    Equal.cong(Sm.Bir.Step, Sm.Bir.Step,
      r => Sm.Sem.exec.seq_next(r, rs2 => m2 => Sm.Sem.exec(~on_call, fa, b, rs2, m2)),
      Sm.Sem.exec(~on_call, fa, a, regs, mem), Sm.Bir.Step.ret{v, mem1}, ha))

def BSp.exec_to_if_true(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +cond: Ir.Bir.Expr, +yes: Ir.Bir.Stmt, +no: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +res: Sm.Bir.Step,
  hc: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)) == True{} : Bool},
  ey: BSp.ExecTo(~on_call, yes, regs, mem, res)
) -> BSp.ExecTo(~on_call, Ir.Bir.Stmt.if{cond, yes, no}, regs, mem, res):
  (+fy, hy) = ey
  (1n+fy, Equal.trans(Sm.Bir.Step,
    Sm.Sem.exec(~on_call, 1n+fy, Ir.Bir.Stmt.if{cond, yes, no}, regs, mem),
    Sm.Sem.exec(~on_call, fy, yes, regs, mem), res,
    LP.LP.sem_exec_if_true(~on_call, fy, cond, yes, no, regs, mem, hc), hy))

def BSp.exec_to_if_false(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +cond: Ir.Bir.Expr, +yes: Ir.Bir.Stmt, +no: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +res: Sm.Bir.Step,
  hc: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)) == False{} : Bool},
  en: BSp.ExecTo(~on_call, no, regs, mem, res)
) -> BSp.ExecTo(~on_call, Ir.Bir.Stmt.if{cond, yes, no}, regs, mem, res):
  (+fn, hn) = en
  (1n+fn, Equal.trans(Sm.Bir.Step,
    Sm.Sem.exec(~on_call, 1n+fn, Ir.Bir.Stmt.if{cond, yes, no}, regs, mem),
    Sm.Sem.exec(~on_call, fn, no, regs, mem), res,
    LP.LP.sem_exec_if_false(~on_call, fn, cond, yes, no, regs, mem, hc), hn))

def BSp.exec_to_while_done(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +cond: Ir.Bir.Expr, +body: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  hc: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)) == False{} : Bool}
) -> BSp.ExecTo(~on_call, Ir.Bir.Stmt.while{cond, body}, regs, mem, Sm.Bir.Step.cont{regs, mem}):
  (2n,
    %Equal.sym(Bool, Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)), False{}, hc) :
      {Sm.Sem.exec(~on_call, 1n,
        Sm.Sem.exec.if(_, Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, Ir.Bir.Stmt.nop{}),
        regs, mem) == Sm.Bir.Step.cont{regs, mem} : Sm.Bir.Step};
    {==})

def BSp.exec_to_while_step(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +cond: Ir.Bir.Expr, +body: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +regs1: List<&2, Word(64n)>, +mem1: List<&2, Word(8n)>,
  +res: Sm.Bir.Step,
  hc: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)) == True{} : Bool},
  hnd: {LP.LP.step_not_done(res) == True{} : Bool},
  eb: BSp.ExecTo(~on_call, body, regs, mem, Sm.Bir.Step.cont{regs1, mem1}),
  ew: BSp.ExecTo(~on_call, Ir.Bir.Stmt.while{cond, body}, regs1, mem1, res)
) -> BSp.ExecTo(~on_call, Ir.Bir.Stmt.while{cond, body}, regs, mem, res):
  BSp.use_ex2(Nat, f => {Sm.Sem.exec(~on_call, f, Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, regs, mem) == res : Sm.Bir.Step},
    BSp.ExecTo(~on_call, Ir.Bir.Stmt.while{cond, body}, regs, mem, res),
    BSp.exec_to_seq(~on_call, body, Ir.Bir.Stmt.while{cond, body}, regs, mem, regs1, mem1, res, hnd, eb, ew),
    fs => hs =>
      (1n+fs,
        (%Equal.sym(Bool, Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)), True{}, hc) :
          {Sm.Sem.exec(~on_call, fs,
            Sm.Sem.exec.if(_, Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, Ir.Bir.Stmt.nop{}),
            regs, mem) == res : Sm.Bir.Step};
         hs)))

def BSp.exec_to_while_halt(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +cond: Ir.Bir.Expr, +body: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +st: U32, +mem1: List<&2, Word(8n)>,
  hc: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)) == True{} : Bool},
  eb: BSp.ExecTo(~on_call, body, regs, mem, Sm.Bir.Step.halt{st, mem1})
) -> BSp.ExecTo(~on_call, Ir.Bir.Stmt.while{cond, body}, regs, mem, Sm.Bir.Step.halt{st, mem1}):
  BSp.use_ex2(Nat, f => {Sm.Sem.exec(~on_call, f, Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, regs, mem) == Sm.Bir.Step.halt{st, mem1} : Sm.Bir.Step},
    BSp.ExecTo(~on_call, Ir.Bir.Stmt.while{cond, body}, regs, mem, Sm.Bir.Step.halt{st, mem1}),
    BSp.exec_to_seq_halt(~on_call, body, Ir.Bir.Stmt.while{cond, body}, regs, mem, st, mem1, eb),
    fs => hs =>
      (1n+fs,
        (%Equal.sym(Bool, Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)), True{}, hc) :
          {Sm.Sem.exec(~on_call, fs,
            Sm.Sem.exec.if(_, Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, Ir.Bir.Stmt.nop{}),
            regs, mem) == Sm.Bir.Step.halt{st, mem1} : Sm.Bir.Step};
         hs)))

# ==============================================================================
# 1. Multi-Def Signatures, Direct Calls, Self-Tail-Recursion, & `Lower.book`
# ==============================================================================

# --- 1.1 `Lower.collect_sigs` & `Lower.lookup_sig` match `El.Book.get` ---

def BSp.def_name(d: Bk.Def) -> List<&2, Word(8n)>:
  match d:
    case Bk.Def{x, _, _, _}: x

def BSp.def_val(d: Bk.Def) -> Bk.Term:
  match d:
    case Bk.Def{_, _, x, _}: x

def BSp.sig_of_peel(k: List<&2, Word(8n)>, idx: U32, pr: Lo.PeelRes) -> Lo.DefSig:
  match pr:
    case Lo.PeelRes{ar, qm, _}:
      Lo.DefSig{k, idx, ar, qm}

def BSp.collect_sigs_one_eq(+k: List<&2, Word(8n)>, +idx: U32, pr: Lo.PeelRes, +rest: List<&2, Lo.DefSig>) ->
  {Lo.Lower.collect_sigs.one(k, idx, pr, rest) == Con{BSp.sig_of_peel(k, idx, pr), rest} : List<&2, Lo.DefSig>}:
  match pr:
    case Lo.PeelRes{_, _, _}:
      {==}

def BSp.lookup_sig_collect_none.step(
  +nm: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +rest: List<&2, Bk.Def>, +idx: U32, +k: List<&2, Word(8n)>,
  pr: Lo.PeelRes,
  hit: Bool,
  +hhit: {Sd.Name.is_eq(nm, k) == hit : Bool},
  hget: {El.Book.get.if(hit, Bk.Def{nm, T, v, o}, El.Book.get(rest, k)) == None{} : Maybe<Bk.Def>},
  ih: {El.Book.get(rest, k) == None{} : Maybe<Bk.Def>} ->
      {Lo.Lower.lookup_sig(Lo.Lower.collect_sigs.go(rest, U32.add(idx, 1)), k) == None{} : Maybe<&2, Lo.DefSig>}
) ->
  {Lo.Lower.lookup_sig(Lo.Lower.collect_sigs.one(nm, idx, pr, Lo.Lower.collect_sigs.go(rest, U32.add(idx, 1))), k)
    == None{} : Maybe<&2, Lo.DefSig>}:
  match pr hit:
    case _ True{}:
      LP.LP.none1_ne_some(Bk.Def,
        {Lo.Lower.lookup_sig(Lo.Lower.collect_sigs.one(nm, idx, pr, Lo.Lower.collect_sigs.go(rest, U32.add(idx, 1))), k) == None{} : Maybe<&2, Lo.DefSig>},
        Bk.Def{nm, T, v, o}, Equal.sym(Maybe<Bk.Def>, Some{Bk.Def{nm, T, v, o}}, None{}, hget))
    case Lo.PeelRes{ar, qm, _} False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(nm, k), False{}, hhit) :
        {Lo.Lower.lookup_sig.if(_, Lo.DefSig{nm, idx, ar, qm},
          Lo.Lower.lookup_sig(Lo.Lower.collect_sigs.go(rest, U32.add(idx, 1)), k)) == None{} : Maybe<&2, Lo.DefSig>}
      ih(hget)

# When `k` is absent from `ds`, `Lower.lookup_sig(Lower.collect_sigs.go(ds, idx), k)` is `None{}`.
def BSp.lookup_sig_collect_none(
  ds: List<&2, Bk.Def>, +idx: U32, +k: List<&2, Word(8n)>,
  hget: {El.Book.get(ds, k) == None{} : Maybe<Bk.Def>}
) -> {Lo.Lower.lookup_sig(Lo.Lower.collect_sigs.go(ds, idx), k) == None{} : Maybe<&2, Lo.DefSig>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+nm, +T, +v, +o}, +rest}:
      BSp.lookup_sig_collect_none.step(nm, T, v, o, rest, idx, k, Lo.Lower.peel(v),
        Sd.Name.is_eq(nm, k), {==}, hget,
        hr => BSp.lookup_sig_collect_none(rest, U32.add(idx, 1), k, hr))

def BSp.lookup_sig_collect_some.step(
  +nm: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +rest: List<&2, Bk.Def>, +idx: U32, +k: List<&2, Word(8n)>,
  +d_nm: List<&2, Word(8n)>, +d_T: Bk.Term, +d_v: Bk.Term, +d_o: Bool,
  pr: Lo.PeelRes,
  hpr: {Lo.Lower.peel(v) == pr : Lo.PeelRes},
  hit: Bool,
  +hhit: {Sd.Name.is_eq(nm, k) == hit : Bool},
  hget: {El.Book.get.if(hit, Bk.Def{nm, T, v, o}, El.Book.get(rest, k)) == Some{Bk.Def{d_nm, d_T, d_v, d_o}} : Maybe<Bk.Def>},
  ih: {El.Book.get(rest, k) == Some{Bk.Def{d_nm, d_T, d_v, d_o}} : Maybe<Bk.Def>} ->
      LP.LP.Exists2(U32, fi =>
        LP.LP.And2(
          {Lo.Lower.lookup_sig(Lo.Lower.collect_sigs.go(rest, U32.add(idx, 1)), k) == Some{BSp.sig_of_peel(d_nm, fi, Lo.Lower.peel(d_v))} : Maybe<&2, Lo.DefSig>},
          {d_nm == k : List<&2, Word(8n)>}))
) ->
  LP.LP.Exists2(U32, fi =>
    LP.LP.And2(
      {Lo.Lower.lookup_sig(Lo.Lower.collect_sigs.one(nm, idx, pr, Lo.Lower.collect_sigs.go(rest, U32.add(idx, 1))), k)
        == Some{BSp.sig_of_peel(d_nm, fi, Lo.Lower.peel(d_v))} : Maybe<&2, Lo.DefSig>},
      {d_nm == k : List<&2, Word(8n)>})):
  match pr hit:
    case Lo.PeelRes{+ar, +qm, +bd} True{}:
      +hdef = LP.LP.some1_inj(Bk.Def, Bk.Def{nm, T, v, o}, Bk.Def{d_nm, d_T, d_v, d_o}, hget)
      +hnm_eq = Equal.cong(Bk.Def, List<&2, Word(8n)>, d => BSp.def_name(d),
        Bk.Def{nm, T, v, o}, Bk.Def{d_nm, d_T, d_v, d_o}, hdef)
      +hv_eq = Equal.cong(Bk.Def, Bk.Term, d => BSp.def_val(d),
        Bk.Def{nm, T, v, o}, Bk.Def{d_nm, d_T, d_v, d_o}, hdef)
      +hd_nm_k = Equal.trans(List<&2, Word(8n)>, d_nm, nm, k,
        Equal.sym(List<&2, Word(8n)>, nm, d_nm, hnm_eq), LP.LP.name_eq_implies(nm, k, hhit))
      +hpeel_dv = Equal.trans(Lo.PeelRes, Lo.Lower.peel(d_v), Lo.Lower.peel(v), Lo.PeelRes{ar, qm, bd},
        Equal.cong(Bk.Term, Lo.PeelRes, t => Lo.Lower.peel(t), d_v, v, Equal.sym(Bk.Term, v, d_v, hv_eq)), hpr)
      +hsig_eq = Equal.trans(Lo.DefSig,
        Lo.DefSig{nm, idx, ar, qm},
        BSp.sig_of_peel(d_nm, idx, Lo.PeelRes{ar, qm, bd}),
        BSp.sig_of_peel(d_nm, idx, Lo.Lower.peel(d_v)),
        Equal.cong(List<&2, Word(8n)>, Lo.DefSig, x => Lo.DefSig{x, idx, ar, qm}, nm, d_nm, hnm_eq),
        Equal.cong(Lo.PeelRes, Lo.DefSig, p => BSp.sig_of_peel(d_nm, idx, p),
          Lo.PeelRes{ar, qm, bd}, Lo.Lower.peel(d_v), Equal.sym(Lo.PeelRes, Lo.Lower.peel(d_v), Lo.PeelRes{ar, qm, bd}, hpeel_dv)))
      (idx, (
        (%Equal.sym(Bool, Sd.Name.is_eq(nm, k), True{}, hhit) :
          {Lo.Lower.lookup_sig.if(_, Lo.DefSig{nm, idx, ar, qm},
            Lo.Lower.lookup_sig(Lo.Lower.collect_sigs.go(rest, U32.add(idx, 1)), k))
            == Some{BSp.sig_of_peel(d_nm, idx, Lo.Lower.peel(d_v))} : Maybe<&2, Lo.DefSig>};
         Equal.cong(Lo.DefSig, Maybe<&2, Lo.DefSig>, s => Some{s},
           Lo.DefSig{nm, idx, ar, qm}, BSp.sig_of_peel(d_nm, idx, Lo.Lower.peel(d_v)), hsig_eq)),
        hd_nm_k))
    case Lo.PeelRes{+ar, +qm, +bd} False{}:
      BSp.use_ex2(U32, fi =>
        LP.LP.And2(
          {Lo.Lower.lookup_sig(Lo.Lower.collect_sigs.go(rest, U32.add(idx, 1)), k) == Some{BSp.sig_of_peel(d_nm, fi, Lo.Lower.peel(d_v))} : Maybe<&2, Lo.DefSig>},
          {d_nm == k : List<&2, Word(8n)>}),
        LP.LP.Exists2(U32, fi =>
          LP.LP.And2(
            {Lo.Lower.lookup_sig(Lo.Lower.collect_sigs.one(nm, idx, Lo.PeelRes{ar, qm, bd}, Lo.Lower.collect_sigs.go(rest, U32.add(idx, 1))), k)
              == Some{BSp.sig_of_peel(d_nm, fi, Lo.Lower.peel(d_v))} : Maybe<&2, Lo.DefSig>},
            {d_nm == k : List<&2, Word(8n)>})),
        ih(hget),
        fi => p =>
          BSp.use_and2(
            {Lo.Lower.lookup_sig(Lo.Lower.collect_sigs.go(rest, U32.add(idx, 1)), k) == Some{BSp.sig_of_peel(d_nm, fi, Lo.Lower.peel(d_v))} : Maybe<&2, Lo.DefSig>},
            {d_nm == k : List<&2, Word(8n)>},
            LP.LP.Exists2(U32, fi2 =>
              LP.LP.And2(
                {Lo.Lower.lookup_sig(Lo.Lower.collect_sigs.one(nm, idx, Lo.PeelRes{ar, qm, bd}, Lo.Lower.collect_sigs.go(rest, U32.add(idx, 1))), k)
                  == Some{BSp.sig_of_peel(d_nm, fi2, Lo.Lower.peel(d_v))} : Maybe<&2, Lo.DefSig>},
                {d_nm == k : List<&2, Word(8n)>})),
            p,
            hrec => hdk =>
              (fi, (
                (%Equal.sym(Bool, Sd.Name.is_eq(nm, k), False{}, hhit) :
                  {Lo.Lower.lookup_sig.if(_, Lo.DefSig{nm, idx, ar, qm},
                    Lo.Lower.lookup_sig(Lo.Lower.collect_sigs.go(rest, U32.add(idx, 1)), k))
                    == Some{BSp.sig_of_peel(d_nm, fi, Lo.Lower.peel(d_v))} : Maybe<&2, Lo.DefSig>};
                 hrec),
                hdk))))

# When `El.Book.get(ds, k) == Some{Bk.Def{nm, T, v, o}}`, `Lower.lookup_sig(Lower.collect_sigs.go(ds, idx), k)`
# finds `Some{DefSig{nm, fn_idx, ar, qm}}` matching `Lower.peel(v)` with `nm == k`!
def BSp.lookup_sig_collect_some(
  ds: List<&2, Bk.Def>, +idx: U32, +k: List<&2, Word(8n)>,
  +d_nm: List<&2, Word(8n)>, +d_T: Bk.Term, +d_v: Bk.Term, +d_o: Bool,
  hget: {El.Book.get(ds, k) == Some{Bk.Def{d_nm, d_T, d_v, d_o}} : Maybe<Bk.Def>}
) ->
  LP.LP.Exists2(U32, fi =>
    LP.LP.And2(
      {Lo.Lower.lookup_sig(Lo.Lower.collect_sigs.go(ds, idx), k) == Some{BSp.sig_of_peel(d_nm, fi, Lo.Lower.peel(d_v))} : Maybe<&2, Lo.DefSig>},
      {d_nm == k : List<&2, Word(8n)>})):
  match ds:
    case Nil{}:
      LP.LP.none1_ne_some(Bk.Def,
        LP.LP.Exists2(U32, fi =>
          LP.LP.And2(
            {None{} == Some{BSp.sig_of_peel(d_nm, fi, Lo.Lower.peel(d_v))} : Maybe<&2, Lo.DefSig>},
            {d_nm == k : List<&2, Word(8n)>})),
        Bk.Def{d_nm, d_T, d_v, d_o}, hget)
    case Con{Bk.Def{+nm, +T, +v, +o}, +rest}:
      BSp.lookup_sig_collect_some.step(nm, T, v, o, rest, idx, k, d_nm, d_T, d_v, d_o,
        Lo.Lower.peel(v), {==}, Sd.Name.is_eq(nm, k), {==}, hget,
        hr => BSp.lookup_sig_collect_some(rest, U32.add(idx, 1), k, d_nm, d_T, d_v, d_o, hr))

# Top-level theorem for `Lower.collect_sigs(ds)` matching `El.Book.get(ds, k)`
def BSp.lookup_sig_collect_book(
  +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>,
  +d_nm: List<&2, Word(8n)>, +d_T: Bk.Term, +d_v: Bk.Term, +d_o: Bool,
  hget: {El.Book.get(ds, k) == Some{Bk.Def{d_nm, d_T, d_v, d_o}} : Maybe<Bk.Def>}
) ->
  LP.LP.Exists2(U32, fi =>
    LP.LP.And2(
      {Lo.Lower.lookup_sig(Lo.Lower.collect_sigs(ds), k) == Some{BSp.sig_of_peel(d_nm, fi, Lo.Lower.peel(d_v))} : Maybe<&2, Lo.DefSig>},
      {d_nm == k : List<&2, Word(8n)>})):
  BSp.lookup_sig_collect_some(ds, Em.Emit.fn.user_base(), k, d_nm, d_T, d_v, d_o, hget)

# --- 1.2 `Lower.init_env.go` & `Lower.peel` correspondence with `Eval.walk` ---

def BSp.ArgRel(+labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, +v: Word(64n), a: El.Arg) -> Data:
  match a:
    case El.Arg{Bk.Quan.Q0{}, _}:
      Unit
    case El.Arg{Bk.Quan.Q1{}, t}:
      LP.LP.ValRel(labs, mem, v, t)
    case El.Arg{Bk.Quan.Q2{}, t}:
      LP.LP.ValRel(labs, mem, v, t)

def BSp.ArgsRel(+labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, vs: List<&2, Word(64n)>, xs: List<&2, El.Arg>) -> Data:
  match vs xs:
    case Nil{} Nil{}:
      Unit
    case Con{v, vrest} Con{a, arest}:
      LP.LP.And2(BSp.ArgRel(labs, mem, v, a), BSp.ArgsRel(labs, mem, vrest, arest))
    case _ _:
      Empty

# Environment agreement between `Lower.ctx_env(ctx)` registers and `El.Env.sub(tenv, i)`
def BSp.EnvRel(
  +labs: List<&2, Lo.NameEntry>,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  env: List<&2, Nat>,
  tenv: List<&2, El.Arg>
) -> Data:
  match env tenv:
    case Nil{} Nil{}:
      Unit
    case Con{r, erest} Con{a, arest}:
      LP.LP.And2(BSp.ArgRel(labs, mem, Sm.Sem.reg_get(regs, r), a), BSp.EnvRel(labs, regs, mem, erest, arest))
    case _ _:
      Empty

def BSp.rev_args.go(xs: List<&2, El.Arg>, acc: List<&2, El.Arg>) -> List<&2, El.Arg>:
  match xs:
    case Nil{}: acc
    case Con{a, rest}: BSp.rev_args.go(rest, Con{a, acc})

def BSp.list_nth_arg(xs: List<&2, El.Arg>, i: Nat) -> Maybe<&2, El.Arg>:
  match xs i:
    case Nil{} _: None{}
    case Con{a, _} 0n: Some{a}
    case Con{_, rest} 1n+j: BSp.list_nth_arg(rest, j)

def BSp.RegsArgsRel(
  +labs: List<&2, Lo.NameEntry>,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +cur: Nat,
  xs: List<&2, El.Arg>
) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{a, rest}:
      LP.LP.And2(BSp.ArgRel(labs, mem, Sm.Sem.reg_get(regs, cur), a),
                 BSp.RegsArgsRel(labs, regs, mem, 1n+cur, rest))

# When registers `cur .. cur + len(xs) - 1` hold values matching `xs` via `BSp.RegsArgsRel`,
# `Lower.init_env.go(len(xs), cur, env_acc)` matches `BSp.rev_args.go(xs, tenv_acc)`!
def BSp.init_env_sound(
  +labs: List<&2, Lo.NameEntry>,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  xs: List<&2, El.Arg>,
  +cur: Nat,
  +env_acc: List<&2, Nat>,
  +tenv_acc: List<&2, El.Arg>,
  hacc: BSp.EnvRel(labs, regs, mem, env_acc, tenv_acc),
  hcur: BSp.RegsArgsRel(labs, regs, mem, cur, xs)
) -> BSp.EnvRel(labs, regs, mem, Lo.Lower.init_env.go(List.length(&2, El.Arg, xs), cur, env_acc), BSp.rev_args.go(xs, tenv_acc)):
  match xs:
    case Nil{}:
      hacc
    case Con{+a0, +rest}:
      (ha0, hrest) = hcur
      BSp.init_env_sound(labs, regs, mem, rest, 1n+cur, Con{cur, env_acc}, Con{a0, tenv_acc}, (ha0, hacc), hrest)

# --- 1.3 Direct Multi-Arg Calls (`Lower.emit_call.self(False{}, ...)`) ---

def BSp.read_regs(+regs: List<&2, Word(64n)>, rs: List<&2, Nat>) -> List<&2, Word(64n)>:
  match rs:
    case Nil{}: []
    case Con{r, rest}: Con{Sm.Sem.reg_get(regs, r), BSp.read_regs(regs, rest)}

def BSp.eval_regs_to_exprs(rs: List<&2, Nat>, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>) ->
  {Sm.Sem.eval_exprs(Lo.Lower.regs_to_exprs(rs), regs, mem) == BSp.read_regs(regs, rs) : List<&2, Word(64n)>}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, rest}:
      Equal.cong(List<&2, Word(64n)>, List<&2, Word(64n)>,
        xs => Con{Sm.Sem.reg_get(regs, r), xs},
        Sm.Sem.eval_exprs(Lo.Lower.regs_to_exprs(rest), regs, mem),
        BSp.read_regs(regs, rest),
        BSp.eval_regs_to_exprs(rest, regs, mem))

# Outcome of a book call-oracle invocation against `Eval.steps` and `LP.ValRel`
def BSp.OracleOutcome(
  +ds: List<&2, Bk.Def>,
  +labs: List<&2, Lo.NameEntry>,
  +call_t: Bk.Term,
  +st: Sm.Bir.Step
) -> Data:
  BSp.Or2<
    LP.LP.Exists2(Word(64n), v_out =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.Exists2(Nat, steps =>
    LP.LP.Exists2(Bk.Term, res_t =>
      LP.LP.And2({st == Sm.Bir.Step.ret{v_out, mem2} : Sm.Bir.Step},
      LP.LP.And2({El.Eval.steps(steps, ds, call_t) == Some{res_t} : Maybe<Bk.Term>},
                 LP.LP.ValRel(labs, mem2, v_out, res_t))))))),
    LP.LP.Exists2(U32, code =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
      {st == Sm.Bir.Step.halt{code, mem2} : Sm.Bir.Step}))>

# Inductive book call-oracle certifying that every direct call `on_call(fi, vs, mem)`
# matching a def signature in `sigs` simulates `Eval.steps` under `LP.ValRel` (or halts).
def BSp.BookOracle(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ds: List<&2, Bk.Def>,
  +sigs: List<&2, Lo.DefSig>,
  +labs: List<&2, Lo.NameEntry>
) -> Type:
  @+k: List<&2, Word(8n)> ->
  @+fi: U32 -> @+ar: Nat -> @+qm: U32 ->
  {Lo.Lower.lookup_sig(sigs, k) == Some{Lo.DefSig{k, fi, ar, qm}} : Maybe<&2, Lo.DefSig>} ->
  @+vs: List<&2, Word(64n)> -> @+xs: List<&2, El.Arg> -> @+mem: List<&2, Word(8n)> ->
  {List.length(&2, El.Arg, xs) == ar : Nat} ->
  BSp.ArgsRel(labs, mem, vs, xs) ->
  BSp.OracleOutcome(ds, labs, El.Term.spine(xs, Bk.Term.Ref{k}), on_call(fi, vs, mem))

# Direct multi-arg call (`Lower.emit_call.self(False, ...)`): either continues with
# `dst` holding a `LP.ValRel`-valid result matching `Eval.steps(steps, ds, spine(xs, Ref{k}))`,
# or halts cleanly if the callee halts!
def BSp.DirectCallOutcome(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ds: List<&2, Bk.Def>,
  +labs: List<&2, Lo.NameEntry>,
  +stmt: Ir.Bir.Stmt,
  +dst: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +call_t: Bk.Term
) -> Data:
  BSp.Or2<
    LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.Exists2(Nat, steps =>
    LP.LP.Exists2(Bk.Term, res_t =>
      LP.LP.And2(BSp.ExecTo(~on_call, stmt, regs, mem, Sm.Bir.Step.cont{regs2, mem2}),
      LP.LP.And2({El.Eval.steps(steps, ds, call_t) == Some{res_t} : Maybe<Bk.Term>},
                 LP.LP.ValRel(labs, mem2, Sm.Sem.reg_get(regs2, dst), res_t))))))),
    LP.LP.Exists2(U32, code =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
      BSp.ExecTo(~on_call, stmt, regs, mem, Sm.Bir.Step.halt{code, mem2})))>

def BSp.emit_call_direct_sound.of(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ds: List<&2, Bk.Def>,
  +ctx: Lo.LowerCtx,
  +k: List<&2, Word(8n)>,
  +fi: U32,
  +args_s: Ir.Bir.Stmt,
  +arg_regs: List<&2, Nat>,
  +xs: List<&2, El.Arg>,
  +next_reg: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +regs1: List<&2, Word(64n)>,
  +mem1: List<&2, Word(8n)>,
  hargs_ex: BSp.ExecTo(~on_call, args_s, regs, mem, Sm.Bir.Step.cont{regs1, mem1}),
  out_or: BSp.OracleOutcome(ds, Lo.Lower.ctx_labs(ctx), El.Term.spine(xs, Bk.Term.Ref{k}),
            on_call(fi, BSp.read_regs(regs1, arg_regs), mem1))
) ->
  BSp.DirectCallOutcome(~on_call, ds, Lo.Lower.ctx_labs(ctx),
    LP.LP.lower_out_stmt(Lo.Lower.emit_call.self(False{}, fi, args_s, arg_regs, ctx, next_reg)),
    next_reg, regs, mem, El.Term.spine(xs, Bk.Term.Ref{k})):
  match out_or:
    case BSp.Or2.inl{(+v_out, (+mem2, (+steps, (+res_t, (hst, (hev, hrel))))))}:
      +vs = BSp.read_regs(regs1, arg_regs)
      +heval = BSp.eval_regs_to_exprs(arg_regs, regs1, mem1)
      +call_stmt = {Ir.Bir.Stmt.call{fi, Lo.Lower.regs_to_exprs(arg_regs), next_reg} : Ir.Bir.Stmt}
      +hc = Equal.trans(Sm.Bir.Step,
        on_call(fi, Sm.Sem.eval_exprs(Lo.Lower.regs_to_exprs(arg_regs), regs1, mem1), mem1),
        on_call(fi, vs, mem1), Sm.Bir.Step.ret{v_out, mem2},
        Equal.cong(List<&2, Word(64n)>, Sm.Bir.Step, a => on_call(fi, a, mem1),
          Sm.Sem.eval_exprs(Lo.Lower.regs_to_exprs(arg_regs), regs1, mem1), vs, heval), hst)
      +ecall = BSp.exec_to_call_ret(~on_call, fi, Lo.Lower.regs_to_exprs(arg_regs), next_reg, regs1, mem1, v_out, mem2, hc)
      +eseq = BSp.exec_to_seq(~on_call, args_s, call_stmt, regs, mem, regs1, mem1,
        Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, next_reg, v_out), mem2}, {==}, hargs_ex, ecall)
      BSp.Or2.inl{(Sm.Sem.reg_set(regs1, next_reg, v_out), (mem2, (steps, (res_t, (eseq, (hev,
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(Sm.Sem.reg_set(regs1, next_reg, v_out), next_reg), v_out,
          Bp.BirP.reg_get_set_same(regs1, next_reg, v_out)) : LP.LP.ValRel(Lo.Lower.ctx_labs(ctx), mem2, _, res_t); hrel)))))))}
    case BSp.Or2.inr{(+code, (+mem2, hst))}:
      +vs = BSp.read_regs(regs1, arg_regs)
      +heval = BSp.eval_regs_to_exprs(arg_regs, regs1, mem1)
      +call_stmt = {Ir.Bir.Stmt.call{fi, Lo.Lower.regs_to_exprs(arg_regs), next_reg} : Ir.Bir.Stmt}
      +hc = Equal.trans(Sm.Bir.Step,
        on_call(fi, Sm.Sem.eval_exprs(Lo.Lower.regs_to_exprs(arg_regs), regs1, mem1), mem1),
        on_call(fi, vs, mem1), Sm.Bir.Step.halt{code, mem2},
        Equal.cong(List<&2, Word(64n)>, Sm.Bir.Step, a => on_call(fi, a, mem1),
          Sm.Sem.eval_exprs(Lo.Lower.regs_to_exprs(arg_regs), regs1, mem1), vs, heval), hst)
      +ecall = BSp.exec_to_call_halt(~on_call, fi, Lo.Lower.regs_to_exprs(arg_regs), next_reg, regs1, mem1, code, mem2, hc)
      +eseq = BSp.exec_to_seq(~on_call, args_s, call_stmt, regs, mem, regs1, mem1,
        Sm.Bir.Step.halt{code, mem2}, {==}, hargs_ex, ecall)
      BSp.Or2.inr{(code, (mem2, eseq))}

def BSp.emit_call_direct_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ds: List<&2, Bk.Def>,
  +ctx: Lo.LowerCtx,
  +k: List<&2, Word(8n)>,
  +fi: U32,
  +ar: Nat,
  +qm: U32,
  +args_s: Ir.Bir.Stmt,
  +arg_regs: List<&2, Nat>,
  +xs: List<&2, El.Arg>,
  +next_reg: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +regs1: List<&2, Word(64n)>,
  +mem1: List<&2, Word(8n)>,
  horacle: BSp.BookOracle(~on_call, ds, Lo.Lower.ctx_sigs(ctx), Lo.Lower.ctx_labs(ctx)),
  hsig: {Lo.Lower.lookup_sig(Lo.Lower.ctx_sigs(ctx), k) == Some{Lo.DefSig{k, fi, ar, qm}} : Maybe<&2, Lo.DefSig>},
  hlen: {List.length(&2, El.Arg, xs) == ar : Nat},
  hargs_ex: BSp.ExecTo(~on_call, args_s, regs, mem, Sm.Bir.Step.cont{regs1, mem1}),
  hargs_rel: BSp.ArgsRel(Lo.Lower.ctx_labs(ctx), mem1, BSp.read_regs(regs1, arg_regs), xs)
) ->
  BSp.DirectCallOutcome(~on_call, ds, Lo.Lower.ctx_labs(ctx),
    LP.LP.lower_out_stmt(Lo.Lower.emit_call.self(False{}, fi, args_s, arg_regs, ctx, next_reg)),
    next_reg, regs, mem, El.Term.spine(xs, Bk.Term.Ref{k})):
  BSp.emit_call_direct_sound.of(~on_call, ds, ctx, k, fi, args_s, arg_regs, xs, next_reg, regs, mem, regs1, mem1, hargs_ex,
    horacle(k, fi, ar, qm, hsig, BSp.read_regs(regs1, arg_regs), xs, mem1, hlen, hargs_rel))

# --- 1.4 Self-Tail-Call Staged Shuffle (`assign_params` + `copy_from_temps`) ---

def BSp.all_lt(rs: List<&2, Nat>, +bound: Nat) -> Bool:
  match rs:
    case Nil{}: True{}
    case Con{r, rest}: Nat.is_lt(r, bound) && BSp.all_lt(rest, bound)

def BSp.all_lt_step(rs: List<&2, Nat>, +bound: Nat, +h: {BSp.all_lt(rs, bound) == True{} : Bool}) ->
  {BSp.all_lt(rs, 1n+bound) == True{} : Bool}:
  match rs:
    case Nil{}: {==}
    case Con{+r, +rest}:
      +hr = LP.LP.bool_and_eq_true_l(Nat.is_lt(r, bound), BSp.all_lt(rest, bound), h)
      +ht = LP.LP.bool_and_eq_true_r(Nat.is_lt(r, bound), BSp.all_lt(rest, bound), h)
      %Equal.sym(Bool, Nat.is_lt(r, 1n+bound), True{}, Bp.BirP.lt_step(r, bound, hr)) :
        {Bool.and(_, BSp.all_lt(rest, 1n+bound)) == True{} : Bool}
      BSp.all_lt_step(rest, bound, ht)

def BSp.list_nth_w64(xs: List<&2, Word(64n)>, i: Nat) -> Maybe<&2, Word(64n)>:
  match xs i:
    case Nil{} _: None{}
    case Con{v, _} 0n: Some{v}
    case Con{_, rest} 1n+j: BSp.list_nth_w64(rest, j)

def BSp.read_regs_set_lt(
  rs: List<&2, Nat>, +regs: List<&2, Word(64n)>, +base: Nat, +v: Word(64n),
  +hlt: {BSp.all_lt(rs, base) == True{} : Bool}
) -> {BSp.read_regs(Sm.Sem.reg_set(regs, base, v), rs) == BSp.read_regs(regs, rs) : List<&2, Word(64n)>}:
  match rs:
    case Nil{}: {==}
    case Con{+r, +rest}:
      +hr = LP.LP.bool_and_eq_true_l(Nat.is_lt(r, base), BSp.all_lt(rest, base), hlt)
      +ht = LP.LP.bool_and_eq_true_r(Nat.is_lt(r, base), BSp.all_lt(rest, base), hlt)
      %Equal.sym(Word(64n), Sm.Sem.reg_get(Sm.Sem.reg_set(regs, base, v), r), Sm.Sem.reg_get(regs, r),
        Bp.BirP.reg_get_set_other(regs, base, r, v)(Bp.BirP.lt_ne(r, base, hr))) :
        {Con{_, BSp.read_regs(Sm.Sem.reg_set(regs, base, v), rest)} == Con{Sm.Sem.reg_get(regs, r), BSp.read_regs(regs, rest)} : List<&2, Word(64n)>}
      Equal.cong(List<&2, Word(64n)>, List<&2, Word(64n)>, xs => Con{Sm.Sem.reg_get(regs, r), xs},
        BSp.read_regs(Sm.Sem.reg_set(regs, base, v), rest), BSp.read_regs(regs, rest),
        BSp.read_regs_set_lt(rest, regs, base, v, ht))

# Register-bank frame & value-holding predicates in `Data`
def BSp.RegsAgreeBelow(+r1: List<&2, Word(64n)>, +r2: List<&2, Word(64n)>, bound: Nat) -> Data:
  match bound:
    case 0n: Unit
    case 1n+p:
      LP.LP.And2({Sm.Sem.reg_get(r1, p) == Sm.Sem.reg_get(r2, p) : Word(64n)},
                 BSp.RegsAgreeBelow(r1, r2, p))

def BSp.RegsHold(+regs: List<&2, Word(64n)>, +base: Nat, vals: List<&2, Word(64n)>) -> Data:
  match vals:
    case Nil{}: Unit
    case Con{v, rest}:
      LP.LP.And2({Sm.Sem.reg_get(regs, base) == v : Word(64n)},
                 BSp.RegsHold(regs, 1n+base, rest))

def BSp.regs_agree_below_refl(+regs: List<&2, Word(64n)>, bound: Nat) -> BSp.RegsAgreeBelow(regs, regs, bound):
  match bound:
    case 0n: Unit{}
    case 1n+p: ({==}, BSp.regs_agree_below_refl(regs, p))

def BSp.regs_agree_below_get.eq(
  +r1: List<&2, Word(64n)>, +r2: List<&2, Word(64n)>, +p: Nat, +j: Nat,
  hp: {Sm.Sem.reg_get(r1, p) == Sm.Sem.reg_get(r2, p) : Word(64n)},
  hlt: {Nat.is_lt(j, 1n+p) == True{} : Bool},
  eq: Bool, heq: {Nat.is_eq(j, p) == eq : Bool},
  ih: {Nat.is_lt(j, p) == True{} : Bool} -> {Sm.Sem.reg_get(r1, j) == Sm.Sem.reg_get(r2, j) : Word(64n)}
) -> {Sm.Sem.reg_get(r1, j) == Sm.Sem.reg_get(r2, j) : Word(64n)}:
  match eq:
    case True{}:
      %Equal.sym(Nat, j, p, BSp.nat_eq_implies(j, p, heq)) :
        {Sm.Sem.reg_get(r1, _) == Sm.Sem.reg_get(r2, _) : Word(64n)}
      hp
    case False{}:
      ih(BSp.nat_lt_of_le_ne(j, p, hlt, heq))

def BSp.regs_agree_below_get(
  +r1: List<&2, Word(64n)>, +r2: List<&2, Word(64n)>, bound: Nat, +j: Nat,
  h: BSp.RegsAgreeBelow(r1, r2, bound),
  hlt: {Nat.is_lt(j, bound) == True{} : Bool}
) -> {Sm.Sem.reg_get(r1, j) == Sm.Sem.reg_get(r2, j) : Word(64n)}:
  match bound:
    case 0n:
      Empty.absurd({Sm.Sem.reg_get(r1, j) == Sm.Sem.reg_get(r2, j) : Word(64n)}, LP.LP.nat_not_lt_zero(j, hlt))
    case 1n+(+p):
      (hp, hrest) = h
      BSp.regs_agree_below_get.eq(r1, r2, p, j, hp, hlt, Nat.is_eq(j, p), {==},
        h2 => BSp.regs_agree_below_get(r1, r2, p, j, hrest, h2))

def BSp.regs_agree_below_set_above(
  +regs: List<&2, Word(64n)>, +r: Nat, +v: Word(64n), bound: Nat,
  +hle: {Nat.is_lt(bound, 1n+r) == True{} : Bool}
) -> BSp.RegsAgreeBelow(Sm.Sem.reg_set(regs, r, v), regs, bound):
  match bound:
    case 0n: Unit{}
    case 1n+(+p):
      (Bp.BirP.reg_get_set_other(regs, r, p, v)(Bp.BirP.lt_ne(p, r, hle)),
       BSp.regs_agree_below_set_above(regs, r, v, p, Bp.BirP.lt_step(p, r, hle)))

def BSp.regs_agree_below_trans(
  +r1: List<&2, Word(64n)>, +r2: List<&2, Word(64n)>, +r3: List<&2, Word(64n)>, bound: Nat,
  h12: BSp.RegsAgreeBelow(r1, r2, bound), h23: BSp.RegsAgreeBelow(r2, r3, bound)
) -> BSp.RegsAgreeBelow(r1, r3, bound):
  match bound:
    case 0n: Unit{}
    case 1n+p:
      (a12, b12) = h12
      (a23, b23) = h23
      (Equal.trans(Word(64n), Sm.Sem.reg_get(r1, p), Sm.Sem.reg_get(r2, p), Sm.Sem.reg_get(r3, p), a12, a23),
       BSp.regs_agree_below_trans(r1, r2, r3, p, b12, b23))

def BSp.regs_hold_set_below(
  vals: List<&2, Word(64n)>, +regs: List<&2, Word(64n)>, +r: Nat, +w: Word(64n), +base: Nat,
  +hlt: {Nat.is_lt(r, base) == True{} : Bool},
  hhold: BSp.RegsHold(regs, base, vals)
) -> BSp.RegsHold(Sm.Sem.reg_set(regs, r, w), base, vals):
  match vals:
    case Nil{}: Unit{}
    case Con{+v, +rest}:
      (hv, hrest) = hhold
      (Equal.trans(Word(64n), Sm.Sem.reg_get(Sm.Sem.reg_set(regs, r, w), base), Sm.Sem.reg_get(regs, base), v,
        Bp.BirP.reg_get_set_other(regs, r, base, w)(BSp.nat_lt_ne_lr(r, base, hlt)), hv),
       BSp.regs_hold_set_below(rest, regs, r, w, 1n+base, Bp.BirP.lt_step(r, base, hlt), hrest))

def BSp.regs_hold_set_above(
  vals: List<&2, Word(64n)>, +regs: List<&2, Word(64n)>, +r: Nat, +w: Word(64n), +base: Nat,
  +hle: {Nat.is_lt(Nat.add(base, List.length(&2, Word(64n), vals)), 1n+r) == True{} : Bool},
  hhold: BSp.RegsHold(regs, base, vals)
) -> BSp.RegsHold(Sm.Sem.reg_set(regs, r, w), base, vals):
  match vals:
    case Nil{}: Unit{}
    case Con{+v, +rest}:
      (hv, hrest) = hhold
      +hlt = LP.LP.lt_base_from_add(base, List.length(&2, Word(64n), rest), r, hle)
      +hnext = LP.LP.lt_succ_shift(base, List.length(&2, Word(64n), rest), r, hle)
      (Equal.trans(Word(64n), Sm.Sem.reg_get(Sm.Sem.reg_set(regs, r, w), base), Sm.Sem.reg_get(regs, base), v,
        Bp.BirP.reg_get_set_other(regs, r, base, w)(Bp.BirP.lt_ne(base, r, hlt)), hv),
       BSp.regs_hold_set_above(rest, regs, r, w, 1n+base, hnext, hrest))

def BSp.read_regs_len(+regs: List<&2, Word(64n)>, rs: List<&2, Nat>) ->
  {List.length(&2, Word(64n), BSp.read_regs(regs, rs)) == List.length(&2, Nat, rs) : Nat}:
  match rs:
    case Nil{}: {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, x => 1n+x,
        List.length(&2, Word(64n), BSp.read_regs(regs, rest)), List.length(&2, Nat, rest),
        BSp.read_regs_len(regs, rest))

def BSp.assign_params_sound.cons(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +r: Nat, +rest: List<&2, Nat>, +base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hrest: {BSp.all_lt(rest, base) == True{} : Bool},
  rec: LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.And2(BSp.ExecTo(~on_call, Lo.Lower.assign_params.go(rest, 1n+base), Sm.Sem.reg_set(regs, base, Sm.Sem.reg_get(regs, r)), mem, Sm.Bir.Step.cont{regs2, mem}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs2, Sm.Sem.reg_set(regs, base, Sm.Sem.reg_get(regs, r)), 1n+base),
               BSp.RegsHold(regs2, 1n+base, BSp.read_regs(Sm.Sem.reg_set(regs, base, Sm.Sem.reg_get(regs, r)), rest)))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.And2(BSp.ExecTo(~on_call, Lo.Lower.assign_params.go(Con{r, rest}, base), regs, mem, Sm.Bir.Step.cont{regs2, mem}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs2, regs, base),
               BSp.RegsHold(regs2, base, BSp.read_regs(regs, Con{r, rest}))))):
  (+regs2, (e2, (hframe2, hhold2))) = rec
  (hf_base, hf_below) = hframe2
  +v0 = Sm.Sem.reg_get(regs, r)
  +regs1 = Sm.Sem.reg_set(regs, base, v0)
  +e1 = BSp.exec_to_set(~on_call, base, Ir.Bir.Expr.get{r}, regs, mem)
  +eseq = BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.set{base, Ir.Bir.Expr.get{r}}, Lo.Lower.assign_params.go(rest, 1n+base),
    regs, mem, regs1, mem, Sm.Bir.Step.cont{regs2, mem}, {==}, e1, e2)
  +hread_eq = BSp.read_regs_set_lt(rest, regs, base, v0, hrest)
  +h0 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, base), Sm.Sem.reg_get(regs1, base), v0,
    hf_base, Bp.BirP.reg_get_set_same(regs, base, v0))
  +hframe = BSp.regs_agree_below_trans(regs2, regs1, regs, base, hf_below,
    BSp.regs_agree_below_set_above(regs, base, v0, base, Bp.BirP.lt_succ_self(base)))
  (regs2, (eseq, (hframe, (h0,
    (%hread_eq : BSp.RegsHold(regs2, 1n+base, _); hhold2)))))

# Staging `arg_regs` into temporary registers `base .. base + len - 1` (when every
# `r in arg_regs` satisfies `r < base`): preserves every register `< base`, and
# writes `read_regs(regs, arg_regs)` into `[base .. base+len-1]`!
def BSp.assign_params_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  rs: List<&2, Nat>,
  +base: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  hlt: {BSp.all_lt(rs, base) == True{} : Bool}
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.And2(BSp.ExecTo(~on_call, Lo.Lower.assign_params.go(rs, base), regs, mem, Sm.Bir.Step.cont{regs2, mem}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs2, regs, base),
               BSp.RegsHold(regs2, base, BSp.read_regs(regs, rs))))):
  match rs:
    case Nil{}:
      (regs, (BSp.exec_to_nop(~on_call, regs, mem), (BSp.regs_agree_below_refl(regs, base), Unit{})))
    case Con{+r, +rest}:
      +hrest = LP.LP.bool_and_eq_true_r(Nat.is_lt(r, base), BSp.all_lt(rest, base), hlt)
      +regs1 = Sm.Sem.reg_set(regs, base, Sm.Sem.reg_get(regs, r))
      BSp.assign_params_sound.cons(~on_call, r, rest, base, regs, mem, hrest,
        BSp.assign_params_sound(~on_call, rest, 1n+base, regs1, mem, BSp.all_lt_step(rest, base, hrest)))

def BSp.copy_from_temps_sound.cons(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +v0: Word(64n), +rest: List<&2, Word(64n)>, +src: Nat, +dst: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  hv0: {Sm.Sem.reg_get(regs, src) == v0 : Word(64n)},
  rec: LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.And2(BSp.ExecTo(~on_call, Lo.Lower.copy_from_temps.go(List.length(&2, Word(64n), rest), 1n+src, 1n+dst),
                 Sm.Sem.reg_set(regs, dst, Sm.Sem.reg_get(regs, src)), mem, Sm.Bir.Step.cont{regs2, mem}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs2, Sm.Sem.reg_set(regs, dst, Sm.Sem.reg_get(regs, src)), 1n+dst),
               BSp.RegsHold(regs2, 1n+dst, rest))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.And2(BSp.ExecTo(~on_call, Lo.Lower.copy_from_temps.go(1n+List.length(&2, Word(64n), rest), src, dst),
                 regs, mem, Sm.Bir.Step.cont{regs2, mem}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs2, regs, dst),
               BSp.RegsHold(regs2, dst, Con{v0, rest})))):
  (+regs2, (e2, (hframe2, hhold2))) = rec
  (hf_dst, hf_below) = hframe2
  +vsrc = Sm.Sem.reg_get(regs, src)
  +regs1 = Sm.Sem.reg_set(regs, dst, vsrc)
  +e1 = BSp.exec_to_set(~on_call, dst, Ir.Bir.Expr.get{src}, regs, mem)
  +eseq = BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{src}}, Lo.Lower.copy_from_temps.go(List.length(&2, Word(64n), rest), 1n+src, 1n+dst),
    regs, mem, regs1, mem, Sm.Bir.Step.cont{regs2, mem}, {==}, e1, e2)
  +h0 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, dst), Sm.Sem.reg_get(regs1, dst), v0,
    hf_dst, Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, dst), vsrc, v0, Bp.BirP.reg_get_set_same(regs, dst, vsrc), hv0))
  +hframe = BSp.regs_agree_below_trans(regs2, regs1, regs, dst, hf_below,
    BSp.regs_agree_below_set_above(regs, dst, vsrc, dst, Bp.BirP.lt_succ_self(dst)))
  (regs2, (eseq, (hframe, (h0, hhold2))))

# Copying `len(vals)` temporary registers `[src .. src+n-1]` (holding `vals`) into
# `[dst .. dst+n-1]` (when `dst + n <= src`): sets `[dst .. dst+n-1]` to `vals`!
def BSp.copy_from_temps_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  vals: List<&2, Word(64n)>,
  +src: Nat,
  +dst: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +hdisj: {Nat.is_lt(Nat.add(dst, List.length(&2, Word(64n), vals)), 1n+src) == True{} : Bool},
  hhold: BSp.RegsHold(regs, src, vals)
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.And2(BSp.ExecTo(~on_call, Lo.Lower.copy_from_temps.go(List.length(&2, Word(64n), vals), src, dst), regs, mem, Sm.Bir.Step.cont{regs2, mem}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs2, regs, dst),
               BSp.RegsHold(regs2, dst, vals)))):
  match vals:
    case Nil{}:
      (regs, (BSp.exec_to_nop(~on_call, regs, mem), (BSp.regs_agree_below_refl(regs, dst), Unit{})))
    case Con{+v0, +rest}:
      (hv0, hrest) = hhold
      +regs1 = Sm.Sem.reg_set(regs, dst, Sm.Sem.reg_get(regs, src))
      +hdst_lt_src = LP.LP.lt_base_from_add(dst, List.length(&2, Word(64n), rest), src, hdisj)
      +hdisj_next = Bp.BirP.lt_step(Nat.add(1n+dst, List.length(&2, Word(64n), rest)), 1n+src,
        LP.LP.lt_succ_shift(dst, List.length(&2, Word(64n), rest), src, hdisj))
      +hrest1 = BSp.regs_hold_set_below(rest, regs, dst, Sm.Sem.reg_get(regs, src), 1n+src,
        Bp.BirP.lt_step(dst, src, hdst_lt_src), hrest)
      BSp.copy_from_temps_sound.cons(~on_call, v0, rest, src, dst, regs, mem, hv0,
        BSp.copy_from_temps_sound(~on_call, rest, 1n+src, 1n+dst, regs1, mem, hdisj_next, hrest1))

def BSp.emit_call_self_tail_sound.join(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fi: U32, +args_s: Ir.Bir.Stmt, +arg_regs: List<&2, Nat>, +ctx: Lo.LowerCtx, +next_reg: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +regs1: List<&2, Word(64n)>, +mem1: List<&2, Word(8n)>,
  hargs_ex: BSp.ExecTo(~on_call, args_s, regs, mem, Sm.Bir.Step.cont{regs1, mem1}),
  +hcont_ge: {Nat.is_lt(List.length(&2, Nat, arg_regs), 1n+Lo.Lower.ctx_cont(ctx)) == True{} : Bool},
  +regs2: List<&2, Word(64n)>,
  e_stg: BSp.ExecTo(~on_call, Lo.Lower.assign_params.go(arg_regs, next_reg), regs1, mem1, Sm.Bir.Step.cont{regs2, mem1}),
  cpy_res: LP.LP.Exists2(List<&2, Word(64n)>, regs3 =>
    LP.LP.And2(BSp.ExecTo(~on_call, Lo.Lower.copy_from_temps.go(List.length(&2, Word(64n), BSp.read_regs(regs1, arg_regs)), next_reg, 0n),
                 regs2, mem1, Sm.Bir.Step.cont{regs3, mem1}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs3, regs2, 0n),
               BSp.RegsHold(regs3, 0n, BSp.read_regs(regs1, arg_regs)))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.ExecTo(~on_call,
      LP.LP.lower_out_stmt(Lo.Lower.emit_call.self(True{}, fi, args_s, arg_regs, ctx, next_reg)),
      regs, mem, Sm.Bir.Step.cont{regs_f, mem1}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, Lo.Lower.ctx_cont(ctx)) == Ir.Bir.u64(1, 0) : Word(64n)},
               BSp.RegsHold(regs_f, 0n, BSp.read_regs(regs1, arg_regs))))):
  (+regs3, (e_cpy_w, (_, hhold3))) = cpy_res
  +n = List.length(&2, Nat, arg_regs)
  +vs = BSp.read_regs(regs1, arg_regs)
  +hlen = BSp.read_regs_len(regs1, arg_regs)
  +cont_r = Lo.Lower.ctx_cont(ctx)
  +regs_f = Sm.Sem.reg_set(regs3, cont_r, Ir.Bir.u64(1, 0))
  +e_cont = BSp.exec_to_set(~on_call, cont_r, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}, regs3, mem1)
  +s_setc = {Ir.Bir.Stmt.set{cont_r, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}} : Ir.Bir.Stmt}
  +e34 = BSp.exec_to_seq(~on_call, Lo.Lower.copy_from_temps.go(n, next_reg, 0n), s_setc,
    regs2, mem1, regs3, mem1, Sm.Bir.Step.cont{regs_f, mem1}, {==},
    (%hlen : BSp.ExecTo(~on_call, Lo.Lower.copy_from_temps.go(_, next_reg, 0n), regs2, mem1, Sm.Bir.Step.cont{regs3, mem1}); e_cpy_w),
    e_cont)
  +e24 = BSp.exec_to_seq(~on_call, Lo.Lower.assign_params.go(arg_regs, next_reg),
    Ir.Bir.Stmt.seq{Lo.Lower.copy_from_temps.go(n, next_reg, 0n), s_setc},
    regs1, mem1, regs2, mem1, Sm.Bir.Step.cont{regs_f, mem1}, {==}, e_stg, e34)
  +efull = BSp.exec_to_seq(~on_call, args_s,
    Ir.Bir.Stmt.seq{Lo.Lower.assign_params.go(arg_regs, next_reg),
      Ir.Bir.Stmt.seq{Lo.Lower.copy_from_temps.go(n, next_reg, 0n), s_setc}},
    regs, mem, regs1, mem1, Sm.Bir.Step.cont{regs_f, mem1}, {==}, hargs_ex, e24)
  (regs_f, (efull, (Bp.BirP.reg_get_set_same(regs3, cont_r, Ir.Bir.u64(1, 0)),
    BSp.regs_hold_set_above(vs, regs3, cont_r, Ir.Bir.u64(1, 0), 0n,
      (%Equal.sym(Nat, List.length(&2, Word(64n), vs), n, hlen) : {Nat.is_lt(_, 1n+cont_r) == True{} : Bool}; hcont_ge),
      hhold3))))

def BSp.emit_call_self_tail_sound.stg(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fi: U32, +args_s: Ir.Bir.Stmt, +arg_regs: List<&2, Nat>, +ctx: Lo.LowerCtx, +next_reg: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +regs1: List<&2, Word(64n)>, +mem1: List<&2, Word(8n)>,
  hargs_ex: BSp.ExecTo(~on_call, args_s, regs, mem, Sm.Bir.Step.cont{regs1, mem1}),
  hdisj: {Nat.is_lt(List.length(&2, Nat, arg_regs), 1n+next_reg) == True{} : Bool},
  +hcont_ge: {Nat.is_lt(List.length(&2, Nat, arg_regs), 1n+Lo.Lower.ctx_cont(ctx)) == True{} : Bool},
  stg_res: LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.And2(BSp.ExecTo(~on_call, Lo.Lower.assign_params.go(arg_regs, next_reg), regs1, mem1, Sm.Bir.Step.cont{regs2, mem1}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs2, regs1, next_reg),
               BSp.RegsHold(regs2, next_reg, BSp.read_regs(regs1, arg_regs)))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.ExecTo(~on_call,
      LP.LP.lower_out_stmt(Lo.Lower.emit_call.self(True{}, fi, args_s, arg_regs, ctx, next_reg)),
      regs, mem, Sm.Bir.Step.cont{regs_f, mem1}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, Lo.Lower.ctx_cont(ctx)) == Ir.Bir.u64(1, 0) : Word(64n)},
               BSp.RegsHold(regs_f, 0n, BSp.read_regs(regs1, arg_regs))))):
  (+regs2, (e_stg, (_, hhold2))) = stg_res
  +vs = BSp.read_regs(regs1, arg_regs)
  BSp.emit_call_self_tail_sound.join(~on_call, fi, args_s, arg_regs, ctx, next_reg, regs, mem, regs1, mem1,
    hargs_ex, hcont_ge, regs2, e_stg,
    BSp.copy_from_temps_sound(~on_call, vs, next_reg, 0n, regs2, mem1,
      (%Equal.sym(Nat, List.length(&2, Word(64n), vs), List.length(&2, Nat, arg_regs), BSp.read_regs_len(regs1, arg_regs)) :
        {Nat.is_lt(_, 1n+next_reg) == True{} : Bool}; hdisj),
      hhold2))

# Full `Lower.emit_call.self(True{}, ...)` soundness: executes `args_s`, stages
# all `arg_regs` into `[next_reg .. next_reg+n-1]`, copies into parameter registers
# `0 .. n-1` without clobbering, and sets `cont_r = 1`!
def BSp.emit_call_self_tail_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fi: U32,
  +args_s: Ir.Bir.Stmt,
  +arg_regs: List<&2, Nat>,
  +ctx: Lo.LowerCtx,
  +next_reg: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +regs1: List<&2, Word(64n)>,
  +mem1: List<&2, Word(8n)>,
  hargs_ex: BSp.ExecTo(~on_call, args_s, regs, mem, Sm.Bir.Step.cont{regs1, mem1}),
  hlt_args: {BSp.all_lt(arg_regs, next_reg) == True{} : Bool},
  hdisj: {Nat.is_lt(List.length(&2, Nat, arg_regs), 1n+next_reg) == True{} : Bool},
  hcont_ge: {Nat.is_lt(List.length(&2, Nat, arg_regs), 1n+Lo.Lower.ctx_cont(ctx)) == True{} : Bool}
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.ExecTo(~on_call,
      LP.LP.lower_out_stmt(Lo.Lower.emit_call.self(True{}, fi, args_s, arg_regs, ctx, next_reg)),
      regs, mem, Sm.Bir.Step.cont{regs_f, mem1}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, Lo.Lower.ctx_cont(ctx)) == Ir.Bir.u64(1, 0) : Word(64n)},
               BSp.RegsHold(regs_f, 0n, BSp.read_regs(regs1, arg_regs))))):
  BSp.emit_call_self_tail_sound.stg(~on_call, fi, args_s, arg_regs, ctx, next_reg, regs, mem, regs1, mem1,
    hargs_ex, hdisj, hcont_ge,
    BSp.assign_params_sound(~on_call, arg_regs, next_reg, regs1, mem1, hlt_args))

# --- 1.5 `Lower.wrap_body` (non-loop & self-tail-recursion `while` loop) ---

def BSp.wrap_body_false_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +cont_r: Nat, +res_r: Nat, +body_s: Ir.Bir.Stmt, +out_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +regs1: List<&2, Word(64n)>, +mem1: List<&2, Word(8n)>,
  eb: BSp.ExecTo(~on_call, body_s, regs, mem, Sm.Bir.Step.cont{regs1, mem1})
) -> BSp.ExecTo(~on_call, Lo.Lower.wrap_body(False{}, cont_r, res_r, body_s, out_r),
       regs, mem, Sm.Bir.Step.ret{Sm.Sem.reg_get(regs1, out_r), mem1}):
  BSp.exec_to_seq(~on_call, body_s, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{out_r}},
    regs, mem, regs1, mem1, Sm.Bir.Step.ret{Sm.Sem.reg_get(regs1, out_r), mem1},
    {==}, eb, BSp.exec_to_ret(~on_call, Ir.Bir.Expr.get{out_r}, regs1, mem1))

def BSp.wrap_loop_body(+cont_r: Nat, +res_r: Nat, body_s: Ir.Bir.Stmt, out_r: Nat) -> Ir.Bir.Stmt:
  Ir.Bir.do([
    Ir.Bir.Stmt.set{cont_r, Ir.Bir.Expr.const64{Lo.Lower.w64(0)}},
    body_s,
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{cont_r}},
      Ir.Bir.Stmt.set{res_r, Ir.Bir.Expr.get{out_r}},
      Ir.Bir.Stmt.nop{}
    }
  ])

# Single iteration of `wrap_body`'s `while` loop when `body_s` triggers a self-tail-call
# (leaving `cont_r == 1`): skips `res_r` update and continues looping with `(regs1, mem1)`!
def BSp.wrap_body_iter_cont(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +cont_r: Nat, +res_r: Nat, +body_s: Ir.Bir.Stmt, +out_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +regs1: List<&2, Word(64n)>, +mem1: List<&2, Word(8n)>,
  eb: BSp.ExecTo(~on_call, body_s, Sm.Sem.reg_set(regs, cont_r, Word.zero(64n)), mem, Sm.Bir.Step.cont{regs1, mem1}),
  hcont1: {Sm.Sem.reg_get(regs1, cont_r) == Ir.Bir.u64(1, 0) : Word(64n)}
) -> BSp.ExecTo(~on_call, BSp.wrap_loop_body(cont_r, res_r, body_s, out_r),
       regs, mem, Sm.Bir.Step.cont{regs1, mem1}):
  +regs0 = Sm.Sem.reg_set(regs, cont_r, Word.zero(64n))
  +s_if = {Ir.Bir.Stmt.if{
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{cont_r}},
    Ir.Bir.Stmt.set{res_r, Ir.Bir.Expr.get{out_r}},
    Ir.Bir.Stmt.nop{}} : Ir.Bir.Stmt}
  +hcond = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
    Sm.Sem.reg_get(regs1, cont_r), Ir.Bir.u64(1, 0), hcont1)
  +eif = BSp.exec_to_if_false(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{cont_r}},
    Ir.Bir.Stmt.set{res_r, Ir.Bir.Expr.get{out_r}}, Ir.Bir.Stmt.nop{}, regs1, mem1, Sm.Bir.Step.cont{regs1, mem1},
    hcond, BSp.exec_to_nop(~on_call, regs1, mem1))
  BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.set{cont_r, Ir.Bir.Expr.const64{Lo.Lower.w64(0)}},
    Ir.Bir.Stmt.seq{body_s, s_if},
    regs, mem, regs0, mem, Sm.Bir.Step.cont{regs1, mem1}, {==},
    BSp.exec_to_set(~on_call, cont_r, Ir.Bir.Expr.const64{Lo.Lower.w64(0)}, regs, mem),
    BSp.exec_to_seq(~on_call, body_s, s_if, regs0, mem, regs1, mem1, Sm.Bir.Step.cont{regs1, mem1}, {==}, eb, eif))

# Final iteration of `wrap_body`'s `while` loop when `body_s` returns (leaving `cont_r == 0`,
# with `res_r != cont_r`): writes `res_r = out_r`, exits the `while` loop, and returns `out_r`!
def BSp.wrap_body_iter_done(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +cont_r: Nat, +res_r: Nat, +body_s: Ir.Bir.Stmt, +out_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +regs1: List<&2, Word(64n)>, +mem1: List<&2, Word(8n)>,
  hne: {Nat.is_eq(res_r, cont_r) == False{} : Bool},
  hcont_in: {Sm.Sem.reg_get(regs, cont_r) == Ir.Bir.u64(1, 0) : Word(64n)},
  eb: BSp.ExecTo(~on_call, body_s, Sm.Sem.reg_set(regs, cont_r, Word.zero(64n)), mem, Sm.Bir.Step.cont{regs1, mem1}),
  hcont0: {Sm.Sem.reg_get(regs1, cont_r) == Word.zero(64n) : Word(64n)}
) ->
  BSp.ExecTo(~on_call,
    Ir.Bir.Stmt.while{Ir.Bir.Expr.get{cont_r}, BSp.wrap_loop_body(cont_r, res_r, body_s, out_r)},
    regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, res_r, Sm.Sem.reg_get(regs1, out_r)), mem1}):
  LP.LP.dup_eq(Word(64n), Sm.Sem.reg_get(regs1, cont_r), Word.zero(64n), hcont0,
    BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.while{Ir.Bir.Expr.get{cont_r}, BSp.wrap_loop_body(cont_r, res_r, body_s, out_r)},
      regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, res_r, Sm.Sem.reg_get(regs1, out_r)), mem1}))(
    hc1 => hc2 =>
      +regs0 = Sm.Sem.reg_set(regs, cont_r, Word.zero(64n))
      +regs2 = Sm.Sem.reg_set(regs1, res_r, Sm.Sem.reg_get(regs1, out_r))
      +s_if = {Ir.Bir.Stmt.if{
        Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{cont_r}},
        Ir.Bir.Stmt.set{res_r, Ir.Bir.Expr.get{out_r}},
        Ir.Bir.Stmt.nop{}} : Ir.Bir.Stmt}
      +hcond_in = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w), Sm.Sem.reg_get(regs, cont_r), Ir.Bir.u64(1, 0), hcont_in)
      +hcond_eqz = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
        Sm.Sem.reg_get(regs1, cont_r), Word.zero(64n), hc1)
      +eif = BSp.exec_to_if_true(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{cont_r}},
        Ir.Bir.Stmt.set{res_r, Ir.Bir.Expr.get{out_r}}, Ir.Bir.Stmt.nop{}, regs1, mem1, Sm.Bir.Step.cont{regs2, mem1},
        hcond_eqz, BSp.exec_to_set(~on_call, res_r, Ir.Bir.Expr.get{out_r}, regs1, mem1))
      +ebody = BSp.exec_to_seq(~on_call,
        Ir.Bir.Stmt.set{cont_r, Ir.Bir.Expr.const64{Lo.Lower.w64(0)}},
        Ir.Bir.Stmt.seq{body_s, s_if},
        regs, mem, regs0, mem, Sm.Bir.Step.cont{regs2, mem1}, {==},
        BSp.exec_to_set(~on_call, cont_r, Ir.Bir.Expr.const64{Lo.Lower.w64(0)}, regs, mem),
        BSp.exec_to_seq(~on_call, body_s, s_if, regs0, mem, regs1, mem1, Sm.Bir.Step.cont{regs2, mem1}, {==}, eb, eif))
      +hcont_after = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, cont_r), Sm.Sem.reg_get(regs1, cont_r), Word.zero(64n),
        Bp.BirP.reg_get_set_other(regs1, res_r, cont_r, Sm.Sem.reg_get(regs1, out_r))(hne), hc2)
      +hcond_exit = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w), Sm.Sem.reg_get(regs2, cont_r), Word.zero(64n), hcont_after)
      BSp.exec_to_while_step(~on_call, Ir.Bir.Expr.get{cont_r}, BSp.wrap_loop_body(cont_r, res_r, body_s, out_r),
        regs, mem, regs2, mem1, Sm.Bir.Step.cont{regs2, mem1}, hcond_in, {==}, ebody,
        BSp.exec_to_while_done(~on_call, Ir.Bir.Expr.get{cont_r}, BSp.wrap_loop_body(cont_r, res_r, body_s, out_r),
          regs2, mem1, hcond_exit)))

# Multi-iteration self-tail-recursion loop simulation trace against `El.Eval.steps`!
# Inductive trace of `k` self-tail-call iterations followed by a terminating iteration
# returning a `LP.ValRel`-valid value (or halting with status `code`).
def BSp.TailLoopSim(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ds: List<&2, Bk.Def>,
  +labs: List<&2, Lo.NameEntry>,
  +cont_r: Nat,
  +res_r: Nat,
  +body_s: Ir.Bir.Stmt,
  +out_r: Nat,
  iters: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +cur_t: Bk.Term
) -> Data:
  match iters:
    case 0n:
      BSp.Or2<
        LP.LP.Exists2(List<&2, Word(64n)>, regs1 =>
        LP.LP.Exists2(List<&2, Word(8n)>, mem1 =>
        LP.LP.Exists2(Nat, steps =>
        LP.LP.Exists2(Bk.Term, res_t =>
          LP.LP.And2(BSp.ExecTo(~on_call, body_s, Sm.Sem.reg_set(regs, cont_r, Word.zero(64n)), mem, Sm.Bir.Step.cont{regs1, mem1}),
          LP.LP.And2({Sm.Sem.reg_get(regs1, cont_r) == Word.zero(64n) : Word(64n)},
          LP.LP.And2({El.Eval.steps(steps, ds, cur_t) == Some{res_t} : Maybe<Bk.Term>},
                     LP.LP.ValRel(labs, mem1, Sm.Sem.reg_get(regs1, out_r), res_t)))))))),
        LP.LP.Exists2(U32, code =>
        LP.LP.Exists2(List<&2, Word(8n)>, mem1 =>
          BSp.ExecTo(~on_call, body_s, Sm.Sem.reg_set(regs, cont_r, Word.zero(64n)), mem, Sm.Bir.Step.halt{code, mem1})))>
    case 1n+m:
      LP.LP.Exists2(List<&2, Word(64n)>, regs1 =>
      LP.LP.Exists2(List<&2, Word(8n)>, mem1 =>
      LP.LP.Exists2(Nat, step_k =>
      LP.LP.Exists2(Bk.Term, next_t =>
        LP.LP.And2(BSp.ExecTo(~on_call, body_s, Sm.Sem.reg_set(regs, cont_r, Word.zero(64n)), mem, Sm.Bir.Step.cont{regs1, mem1}),
        LP.LP.And2({Sm.Sem.reg_get(regs1, cont_r) == Ir.Bir.u64(1, 0) : Word(64n)},
        LP.LP.And2({El.Eval.steps(step_k, ds, cur_t) == Some{next_t} : Maybe<Bk.Term>},
                   BSp.TailLoopSim(~on_call, ds, labs, cont_r, res_r, body_s, out_r, m, regs1, mem1, next_t))))))))

def BSp.LoopOutcome(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ds: List<&2, Bk.Def>,
  +labs: List<&2, Lo.NameEntry>,
  +stmt: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +init_t: Bk.Term
) -> Data:
  BSp.Or2<
    LP.LP.Exists2(Word(64n), v_out =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.Exists2(Nat, total_steps =>
    LP.LP.Exists2(Bk.Term, res_t =>
      LP.LP.And2(BSp.ExecTo(~on_call, stmt, regs, mem, Sm.Bir.Step.ret{v_out, mem_f}),
      LP.LP.And2({El.Eval.steps(total_steps, ds, init_t) == Some{res_t} : Maybe<Bk.Term>},
                 LP.LP.ValRel(labs, mem_f, v_out, res_t))))))),
    LP.LP.Exists2(U32, code =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
      BSp.ExecTo(~on_call, stmt, regs, mem, Sm.Bir.Step.halt{code, mem_f})))>

def BSp.WhileOutcome(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ds: List<&2, Bk.Def>,
  +labs: List<&2, Lo.NameEntry>,
  +cont_r: Nat, +res_r: Nat, +body_s: Ir.Bir.Stmt, +out_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +cur_t: Bk.Term
) -> Data:
  +wstmt = {Ir.Bir.Stmt.while{Ir.Bir.Expr.get{cont_r}, BSp.wrap_loop_body(cont_r, res_r, body_s, out_r)} : Ir.Bir.Stmt}
  BSp.Or2<
    LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.Exists2(Nat, total_steps =>
    LP.LP.Exists2(Bk.Term, res_t =>
      LP.LP.And2(BSp.ExecTo(~on_call, wstmt, regs, mem, Sm.Bir.Step.cont{regs_f, mem_f}),
      LP.LP.And2({El.Eval.steps(total_steps, ds, cur_t) == Some{res_t} : Maybe<Bk.Term>},
                 LP.LP.ValRel(labs, mem_f, Sm.Sem.reg_get(regs_f, res_r), res_t))))))),
    LP.LP.Exists2(U32, code =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
      BSp.ExecTo(~on_call, wstmt, regs, mem, Sm.Bir.Step.halt{code, mem_f})))>

def BSp.wrap_while_sim.step_of(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ds: List<&2, Bk.Def>, +labs: List<&2, Lo.NameEntry>,
  +cont_r: Nat, +res_r: Nat, +body_s: Ir.Bir.Stmt, +out_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +cur_t: Bk.Term,
  +regs1: List<&2, Word(64n)>, +mem1: List<&2, Word(8n)>, +step_k: Nat, +next_t: Bk.Term,
  hcond_in: {Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, cont_r)) == True{} : Bool},
  eiter: BSp.ExecTo(~on_call, BSp.wrap_loop_body(cont_r, res_r, body_s, out_r), regs, mem, Sm.Bir.Step.cont{regs1, mem1}),
  hev1: {El.Eval.steps(step_k, ds, cur_t) == Some{next_t} : Maybe<Bk.Term>},
  rec: BSp.WhileOutcome(~on_call, ds, labs, cont_r, res_r, body_s, out_r, regs1, mem1, next_t)
) -> BSp.WhileOutcome(~on_call, ds, labs, cont_r, res_r, body_s, out_r, regs, mem, cur_t):
  match rec:
    case BSp.Or2.inl{(+regs_f, (+mem_f, (+steps2, (+res_t, (ew2, (hev2, hrel2))))))}:
      +wbody = BSp.wrap_loop_body(cont_r, res_r, body_s, out_r)
      +ew_all = BSp.exec_to_while_step(~on_call, Ir.Bir.Expr.get{cont_r}, wbody,
        regs, mem, regs1, mem1, Sm.Bir.Step.cont{regs_f, mem_f}, hcond_in, {==}, eiter, ew2)
      +hev_all = Equal.trans(Maybe<Bk.Term>,
        El.Eval.steps(Nat.add(step_k, steps2), ds, cur_t),
        El.Eval.steps(steps2, ds, next_t), Some{res_t},
        LP.LP.eval_steps_trans(step_k, steps2, ds, cur_t, next_t, hev1), hev2)
      BSp.Or2.inl{(regs_f, (mem_f, (Nat.add(step_k, steps2), (res_t, (ew_all, (hev_all, hrel2))))))}
    case BSp.Or2.inr{(+code, (+mem_f, ewh))}:
      +wbody = BSp.wrap_loop_body(cont_r, res_r, body_s, out_r)
      BSp.Or2.inr{(code, (mem_f,
        BSp.exec_to_while_step(~on_call, Ir.Bir.Expr.get{cont_r}, wbody,
          regs, mem, regs1, mem1, Sm.Bir.Step.halt{code, mem_f}, hcond_in, {==}, eiter, ewh)))}

def BSp.wrap_while_sim(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ds: List<&2, Bk.Def>,
  +labs: List<&2, Lo.NameEntry>,
  +cont_r: Nat,
  +res_r: Nat,
  +body_s: Ir.Bir.Stmt,
  +out_r: Nat,
  iters: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +cur_t: Bk.Term,
  +hne: {Nat.is_eq(res_r, cont_r) == False{} : Bool},
  hcont_in: {Sm.Sem.reg_get(regs, cont_r) == Ir.Bir.u64(1, 0) : Word(64n)},
  htrace: BSp.TailLoopSim(~on_call, ds, labs, cont_r, res_r, body_s, out_r, iters, regs, mem, cur_t)
) -> BSp.WhileOutcome(~on_call, ds, labs, cont_r, res_r, body_s, out_r, regs, mem, cur_t):
  match iters:
    case 0n:
      match htrace:
        case BSp.Or2.inl{(+regs1, (+mem1, (+steps, (+res_t, (eb, (hc0, (hev, hrel)))))))}:
          +ew = BSp.wrap_body_iter_done(~on_call, cont_r, res_r, body_s, out_r, regs, mem, regs1, mem1, hne, hcont_in, eb, hc0)
          +regs2 = Sm.Sem.reg_set(regs1, res_r, Sm.Sem.reg_get(regs1, out_r))
          BSp.Or2.inl{(regs2, (mem1, (steps, (res_t, (ew, (hev,
            (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs2, res_r), Sm.Sem.reg_get(regs1, out_r),
              Bp.BirP.reg_get_set_same(regs1, res_r, Sm.Sem.reg_get(regs1, out_r))) :
              LP.LP.ValRel(labs, mem1, _, res_t); hrel)))))))}
        case BSp.Or2.inr{(+code, (+mem1, ehalt))}:
          +wbody = BSp.wrap_loop_body(cont_r, res_r, body_s, out_r)
          +hcond_in = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w), Sm.Sem.reg_get(regs, cont_r), Ir.Bir.u64(1, 0), hcont_in)
          +regs0 = Sm.Sem.reg_set(regs, cont_r, Word.zero(64n))
          +s_if = {Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{cont_r}}, Ir.Bir.Stmt.set{res_r, Ir.Bir.Expr.get{out_r}}, Ir.Bir.Stmt.nop{}} : Ir.Bir.Stmt}
          +ebh = BSp.exec_to_seq(~on_call,
            Ir.Bir.Stmt.set{cont_r, Ir.Bir.Expr.const64{Lo.Lower.w64(0)}},
            Ir.Bir.Stmt.seq{body_s, s_if},
            regs, mem, regs0, mem, Sm.Bir.Step.halt{code, mem1}, {==},
            BSp.exec_to_set(~on_call, cont_r, Ir.Bir.Expr.const64{Lo.Lower.w64(0)}, regs, mem),
            BSp.exec_to_seq_halt(~on_call, body_s, s_if, regs0, mem, code, mem1, ehalt))
          BSp.Or2.inr{(code, (mem1, BSp.exec_to_while_halt(~on_call, Ir.Bir.Expr.get{cont_r}, wbody, regs, mem, code, mem1, hcond_in, ebh)))}
    case 1n+m:
      (+regs1, (+mem1, (+step_k, (+next_t, (eb, (hc1, (hev1, hrest))))))) = htrace
      LP.LP.dup_eq(Word(64n), Sm.Sem.reg_get(regs1, cont_r), Ir.Bir.u64(1, 0), hc1,
        BSp.WhileOutcome(~on_call, ds, labs, cont_r, res_r, body_s, out_r, regs, mem, cur_t))(
        hc1a => hc1b =>
          +hcond_in = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w), Sm.Sem.reg_get(regs, cont_r), Ir.Bir.u64(1, 0), hcont_in)
          +eiter = BSp.wrap_body_iter_cont(~on_call, cont_r, res_r, body_s, out_r, regs, mem, regs1, mem1, eb, hc1a)
          BSp.wrap_while_sim.step_of(~on_call, ds, labs, cont_r, res_r, body_s, out_r, regs, mem, cur_t,
            regs1, mem1, step_k, next_t, hcond_in, eiter, hev1,
            BSp.wrap_while_sim(~on_call, ds, labs, cont_r, res_r, body_s, out_r, m, regs1, mem1, next_t, hne, hc1b, hrest)))

def BSp.wrap_body_loop_sim.of(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ds: List<&2, Bk.Def>, +labs: List<&2, Lo.NameEntry>,
  +cont_r: Nat, +res_r: Nat, +body_s: Ir.Bir.Stmt, +out_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +init_t: Bk.Term,
  wres: BSp.WhileOutcome(~on_call, ds, labs, cont_r, res_r, body_s, out_r,
          Sm.Sem.reg_set(regs, cont_r, Ir.Bir.u64(1, 0)), mem, init_t)
) -> BSp.LoopOutcome(~on_call, ds, labs, Lo.Lower.wrap_body(True{}, cont_r, res_r, body_s, out_r), regs, mem, init_t):
  match wres:
    case BSp.Or2.inl{(+regs_f, (+mem_f, (+total_steps, (+res_t, (ew, (hev, hrel))))))}:
      +regs0 = Sm.Sem.reg_set(regs, cont_r, Ir.Bir.u64(1, 0))
      +wstmt = {Ir.Bir.Stmt.while{Ir.Bir.Expr.get{cont_r}, BSp.wrap_loop_body(cont_r, res_r, body_s, out_r)} : Ir.Bir.Stmt}
      +s_init = {Ir.Bir.Stmt.set{cont_r, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}} : Ir.Bir.Stmt}
      +s_ret = {Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{res_r}} : Ir.Bir.Stmt}
      +einit = BSp.exec_to_set(~on_call, cont_r, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}, regs, mem)
      +v_out = Sm.Sem.reg_get(regs_f, res_r)
      +ewr = BSp.exec_to_seq(~on_call, wstmt, s_ret, regs0, mem, regs_f, mem_f, Sm.Bir.Step.ret{v_out, mem_f},
        {==}, ew, BSp.exec_to_ret(~on_call, Ir.Bir.Expr.get{res_r}, regs_f, mem_f))
      +efull = BSp.exec_to_seq(~on_call, s_init, Ir.Bir.Stmt.seq{wstmt, s_ret},
        regs, mem, regs0, mem, Sm.Bir.Step.ret{v_out, mem_f}, {==}, einit, ewr)
      BSp.Or2.inl{(v_out, (mem_f, (total_steps, (res_t, (efull, (hev, hrel))))))}
    case BSp.Or2.inr{(+code, (+mem_f, ewh))}:
      +regs0 = Sm.Sem.reg_set(regs, cont_r, Ir.Bir.u64(1, 0))
      +wstmt = {Ir.Bir.Stmt.while{Ir.Bir.Expr.get{cont_r}, BSp.wrap_loop_body(cont_r, res_r, body_s, out_r)} : Ir.Bir.Stmt}
      +s_init = {Ir.Bir.Stmt.set{cont_r, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}} : Ir.Bir.Stmt}
      +s_ret = {Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{res_r}} : Ir.Bir.Stmt}
      +einit = BSp.exec_to_set(~on_call, cont_r, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}, regs, mem)
      +ewr = BSp.exec_to_seq_halt(~on_call, wstmt, s_ret, regs0, mem, code, mem_f, ewh)
      +efull = BSp.exec_to_seq(~on_call, s_init, Ir.Bir.Stmt.seq{wstmt, s_ret},
        regs, mem, regs0, mem, Sm.Bir.Step.halt{code, mem_f}, {==}, einit, ewr)
      BSp.Or2.inr{(code, (mem_f, efull))}

# Main self-tail-recursion theorem for `Lower.wrap_body(True{}, cont_r, res_r, body_s, out_r)`:
# simulates arbitrary multi-iteration self-tail-call loops against `El.Eval.steps` and `LP.ValRel`!
def BSp.wrap_body_loop_sim(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ds: List<&2, Bk.Def>,
  +labs: List<&2, Lo.NameEntry>,
  +cont_r: Nat,
  +res_r: Nat,
  +body_s: Ir.Bir.Stmt,
  +out_r: Nat,
  +iters: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +init_t: Bk.Term,
  hne: {Nat.is_eq(res_r, cont_r) == False{} : Bool},
  htrace: BSp.TailLoopSim(~on_call, ds, labs, cont_r, res_r, body_s, out_r, iters,
            Sm.Sem.reg_set(regs, cont_r, Ir.Bir.u64(1, 0)), mem, init_t)
) -> BSp.LoopOutcome(~on_call, ds, labs, Lo.Lower.wrap_body(True{}, cont_r, res_r, body_s, out_r), regs, mem, init_t):
  +regs0 = Sm.Sem.reg_set(regs, cont_r, Ir.Bir.u64(1, 0))
  BSp.wrap_body_loop_sim.of(~on_call, ds, labs, cont_r, res_r, body_s, out_r, regs, mem, init_t,
    BSp.wrap_while_sim(~on_call, ds, labs, cont_r, res_r, body_s, out_r, iters, regs0, mem, init_t,
      hne, Bp.BirP.reg_get_set_same(regs, cont_r, Ir.Bir.u64(1, 0)), htrace))

# --- 1.6 `Lower.def_to_unit` & `Lower.book` structural & semantic invariants ---

def BSp.func_body(f: Ir.Bir.Func) -> Ir.Bir.Stmt:
  match f:
    case Ir.Bir.Func{_, _, body, _}:
      body

def BSp.func_params(f: Ir.Bir.Func) -> Nat:
  match f:
    case Ir.Bir.Func{params, _, _, _}:
      params

# `Lower.def_to_unit` produces a `CompiledUnit` emitted from a `Bir.Func` whose
# `params == arity` and whose `body == Lower.wrap_body(uses_loop, arity, 1n+arity, body_s, out_r)`!
def BSp.def_to_unit_shape(
  +sigs: List<&2, Lo.DefSig>,
  +labs: List<&2, Lo.NameEntry>,
  +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +id: U32, +bh: Word(64n), +orig: U32,
  +ar: Nat, +qm: U32, +bd: Bk.Term,
  +s: Ir.Bir.Stmt, +out_r: Nat, +nr: Nat, +ul: Bool,
  hpeel: {Lo.Lower.peel(v) == Lo.PeelRes{ar, qm, bd} : Lo.PeelRes},
  hterm: {Lo.Lower.term(bd,
            Lo.LowerCtx{k, ar, ar, 1n+ar, sigs, labs, Lo.Lower.init_env.go(ar, 0n, []), None{}, None{}},
            2n+ar, True{}) == Lo.LowerOut{True{}, s, out_r, nr, ul} : Lo.LowerOut}
) ->
  {Lo.Lower.def_to_unit(sigs, labs, Bk.Def{k, T, v, o}, id, bh, orig)
    == Some{Em.Emit.unit(id, bh, [],
         Ir.Bir.Func{ar, Nat.sub(nr, ar), Lo.Lower.wrap_body(ul, ar, 1n+ar, s, out_r), orig})} : Maybe<&2, BkEnd.CompiledUnit>}:
  Equal.trans(Maybe<&2, BkEnd.CompiledUnit>,
    Lo.Lower.def_to_unit.peeled(k, sigs, labs, id, bh, orig, Lo.Lower.peel(v)),
    Lo.Lower.def_to_unit.peeled(k, sigs, labs, id, bh, orig, Lo.PeelRes{ar, qm, bd}),
    Some{Em.Emit.unit(id, bh, [], Ir.Bir.Func{ar, Nat.sub(nr, ar), Lo.Lower.wrap_body(ul, ar, 1n+ar, s, out_r), orig})},
    Equal.cong(Lo.PeelRes, Maybe<&2, BkEnd.CompiledUnit>,
      pr => Lo.Lower.def_to_unit.peeled(k, sigs, labs, id, bh, orig, pr),
      Lo.Lower.peel(v), Lo.PeelRes{ar, qm, bd}, hpeel),
    Equal.cong(Lo.LowerOut, Maybe<&2, BkEnd.CompiledUnit>,
      out => Lo.Lower.def_to_unit.fin(ar, ar, 1n+ar, id, bh, orig, out),
      Lo.Lower.term(bd, Lo.LowerCtx{k, ar, ar, 1n+ar, sigs, labs, Lo.Lower.init_env.go(ar, 0n, []), None{}, None{}}, 2n+ar, True{}),
      Lo.LowerOut{True{}, s, out_r, nr, ul}, hterm))

# Note that in `Lower.def_to_unit`, `res_r = 1n+ar` and `cont_r = ar`, so
# `Nat.is_eq(res_r, cont_r) == False{}` holds automatically for EVERY arity `ar`!
def BSp.def_to_unit_loop_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ds: List<&2, Bk.Def>,
  +sigs: List<&2, Lo.DefSig>,
  +labs: List<&2, Lo.NameEntry>,
  +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +id: U32, +bh: Word(64n), +orig: U32,
  +ar: Nat, +qm: U32, +bd: Bk.Term,
  +s: Ir.Bir.Stmt, +out_r: Nat, +nr: Nat,
  +iters: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +init_t: Bk.Term,
  hpeel: {Lo.Lower.peel(v) == Lo.PeelRes{ar, qm, bd} : Lo.PeelRes},
  hterm: {Lo.Lower.term(bd,
            Lo.LowerCtx{k, ar, ar, 1n+ar, sigs, labs, Lo.Lower.init_env.go(ar, 0n, []), None{}, None{}},
            2n+ar, True{}) == Lo.LowerOut{True{}, s, out_r, nr, True{}} : Lo.LowerOut},
  htrace: BSp.TailLoopSim(~on_call, ds, labs, ar, 1n+ar, s, out_r, iters,
            Sm.Sem.reg_set(regs, ar, Ir.Bir.u64(1, 0)), mem, init_t)
) ->
  LP.LP.Exists2(Ir.Bir.Func, fn =>
    LP.LP.And2(
      {Lo.Lower.def_to_unit(sigs, labs, Bk.Def{k, T, v, o}, id, bh, orig) == Some{Em.Emit.unit(id, bh, [], fn)} : Maybe<&2, BkEnd.CompiledUnit>},
      BSp.LoopOutcome(~on_call, ds, labs, BSp.func_body(fn), regs, mem, init_t))):
  +fn = {Ir.Bir.Func{ar, Nat.sub(nr, ar), Lo.Lower.wrap_body(True{}, ar, 1n+ar, s, out_r), orig} : Ir.Bir.Func}
  +hsh = BSp.def_to_unit_shape(sigs, labs, k, T, v, o, id, bh, orig, ar, qm, bd, s, out_r, nr, True{}, hpeel, hterm)
  +hne = Bp.BirP.lt_ne(ar, 1n+ar, Bp.BirP.lt_succ_self(ar))
  (fn, (hsh, BSp.wrap_body_loop_sim(~on_call, ds, labs, ar, 1n+ar, s, out_r, iters, regs, mem, init_t, hne, htrace)))

# `Lower.book.go` length & type_indices invariant whenever `all_ok == True{}`
def BSp.book_out_ok(o: Lo.LowerBookOut) -> Bool:
  match o:
    case Lo.LowerBookOut{_, _, _, _, ok}: ok

def BSp.book_out_units(o: Lo.LowerBookOut) -> List<&2, BkEnd.CompiledUnit>:
  match o:
    case Lo.LowerBookOut{us, _, _, _, _}: us

def BSp.book_out_types(o: Lo.LowerBookOut) -> List<&2, U32>:
  match o:
    case Lo.LowerBookOut{_, ts, _, _, _}: ts

def BSp.book_out_names(o: Lo.LowerBookOut) -> List<&2, List<&2, Word(8n)>>:
  match o:
    case Lo.LowerBookOut{_, _, nms, _, _}: nms

def BSp.lower_book_go_lens.step(
  +k: List<&2, Word(8n)>, +ar: Nat,
  mu: Maybe<&2, BkEnd.CompiledUnit>,
  rest_out: Lo.LowerBookOut,
  hok: {BSp.book_out_ok(Lo.Lower.book.cons(k, ar, mu, rest_out)) == True{} : Bool},
  ih: {BSp.book_out_ok(rest_out) == True{} : Bool} ->
      ({List.length(&2, BkEnd.CompiledUnit, BSp.book_out_units(rest_out)) == List.length(&2, U32, BSp.book_out_types(rest_out)) : Nat} &
       {List.length(&2, U32, BSp.book_out_types(rest_out)) == List.length(&2, List<&2, Word(8n)>, BSp.book_out_names(rest_out)) : Nat})
) ->
  {List.length(&2, BkEnd.CompiledUnit, BSp.book_out_units(Lo.Lower.book.cons(k, ar, mu, rest_out)))
    == List.length(&2, U32, BSp.book_out_types(Lo.Lower.book.cons(k, ar, mu, rest_out))) : Nat} &
  {List.length(&2, U32, BSp.book_out_types(Lo.Lower.book.cons(k, ar, mu, rest_out)))
    == List.length(&2, List<&2, Word(8n)>, BSp.book_out_names(Lo.Lower.book.cons(k, ar, mu, rest_out))) : Nat}:
  match mu rest_out:
    case None{} Lo.LowerBookOut{_, _, _, _, _}:
      LP.LP.ft(
        {List.length(&2, BkEnd.CompiledUnit, BSp.book_out_units(Lo.Lower.book.cons(k, ar, None{}, rest_out)))
          == List.length(&2, U32, BSp.book_out_types(Lo.Lower.book.cons(k, ar, None{}, rest_out))) : Nat} &
        {List.length(&2, U32, BSp.book_out_types(Lo.Lower.book.cons(k, ar, None{}, rest_out)))
          == List.length(&2, List<&2, Word(8n)>, BSp.book_out_names(Lo.Lower.book.cons(k, ar, None{}, rest_out))) : Nat},
        hok)
    case Some{_} Lo.LowerBookOut{+us, +ts, +nms, _, _}:
      BSp.use_and(
        {List.length(&2, BkEnd.CompiledUnit, us) == List.length(&2, U32, ts) : Nat},
        {List.length(&2, U32, ts) == List.length(&2, List<&2, Word(8n)>, nms) : Nat},
        {1n+List.length(&2, BkEnd.CompiledUnit, us) == 1n+List.length(&2, U32, ts) : Nat} &
        {1n+List.length(&2, U32, ts) == 1n+List.length(&2, List<&2, Word(8n)>, nms) : Nat},
        ih(hok),
        h1 => h2 =>
          (Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, BkEnd.CompiledUnit, us), List.length(&2, U32, ts), h1),
           Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, U32, ts), List.length(&2, List<&2, Word(8n)>, nms), h2)))

def BSp.lower_book_go_lens(
  ds: List<&2, Bk.Def>, +sigs: List<&2, Lo.DefSig>, +labs: List<&2, Lo.NameEntry>, +next_id: U32,
  hok: {BSp.book_out_ok(Lo.Lower.book.go(ds, sigs, labs, next_id)) == True{} : Bool}
) ->
  {List.length(&2, BkEnd.CompiledUnit, BSp.book_out_units(Lo.Lower.book.go(ds, sigs, labs, next_id)))
    == List.length(&2, U32, BSp.book_out_types(Lo.Lower.book.go(ds, sigs, labs, next_id))) : Nat} &
  {List.length(&2, U32, BSp.book_out_types(Lo.Lower.book.go(ds, sigs, labs, next_id)))
    == List.length(&2, List<&2, Word(8n)>, BSp.book_out_names(Lo.Lower.book.go(ds, sigs, labs, next_id))) : Nat}:
  match ds:
    case Nil{}:
      ({==}, {==})
    case Con{Bk.Def{+k, T, +v, o}, +rest}:
      +ar = Lo.Lower.peel_arity(Lo.Lower.peel(v))
      +mu = Lo.Lower.def_to_unit(sigs, labs, Bk.Def{k, T, v, o}, next_id, Word.zero(64n), next_id)
      BSp.lower_book_go_lens.step(k, ar, mu, Lo.Lower.book.go(rest, sigs, labs, U32.add(next_id, 1)), hok,
        hr => BSp.lower_book_go_lens(rest, sigs, labs, U32.add(next_id, 1), hr))

def BSp.lower_book_lens(
  +ds: List<&2, Bk.Def>,
  hok: {BSp.book_out_ok(Lo.Lower.book(ds)) == True{} : Bool}
) ->
  {List.length(&2, BkEnd.CompiledUnit, BSp.book_out_units(Lo.Lower.book(ds)))
    == List.length(&2, U32, BSp.book_out_types(Lo.Lower.book(ds))) : Nat} &
  {List.length(&2, U32, BSp.book_out_types(Lo.Lower.book(ds)))
    == List.length(&2, List<&2, Word(8n)>, BSp.book_out_names(Lo.Lower.book(ds))) : Nat}:
  BSp.lower_book_go_lens(ds, Lo.Lower.collect_sigs(ds), Lo.Lower.build_labs(ds), 0, hok)

# ==============================================================================
# 2. Lifted Closures, Env Unpacking, & Open Application (`Bir.Stmt.call_ref`)
# ==============================================================================

# --- 2.1 Extended Bir Semantics `BSp.exec_ref` with `Bir.Stmt.call_ref` ---

def BSp.exec_ref(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: Word(64n) -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  fuel: Nat,
  s: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>
) -> Sm.Bir.Step:
  match fuel:
    case 0n:
      Sm.Bir.Step.not_done{}
    case 1n+f:
      match s:
        case Ir.Bir.Stmt.nop{}:
          Sm.Bir.Step.cont{regs, mem}
        case Ir.Bir.Stmt.seq{a, b}:
          +f1 = f
          Sm.Sem.exec.seq_next(BSp.exec_ref(~on_call, ~on_call_ref, f1, a, regs, mem),
            rs2 => mem2 => BSp.exec_ref(~on_call, ~on_call_ref, f1, b, rs2, mem2))
        case Ir.Bir.Stmt.set{r, val}:
          Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, r, Sm.Sem.eval_expr(val, regs, mem)), mem}
        case Ir.Bir.Stmt.store64{addr, off, val}:
          +a = Sm.Sem.addr32(Sm.Sem.eval_expr(addr, regs, mem), off)
          +v = Sm.Sem.eval_expr(val, regs, mem)
          Sm.Bir.Step.cont{regs, Sm.Sem.store64(mem, a, v)}
        case Ir.Bir.Stmt.store32{addr, off, val}:
          +a = Sm.Sem.addr32(Sm.Sem.eval_expr(addr, regs, mem), off)
          +v = Sm.Sem.eval_expr(val, regs, mem)
          Sm.Bir.Step.cont{regs, Sm.Sem.store32(mem, a, v)}
        case Ir.Bir.Stmt.mem_copy{dst, src, len}:
          +d = Sm.Sem.addr32(Sm.Sem.eval_expr(dst, regs, mem), 0)
          +sc = Sm.Sem.addr32(Sm.Sem.eval_expr(src, regs, mem), 0)
          +n = Sm.Sem.addr32(Sm.Sem.eval_expr(len, regs, mem), 0)
          Sm.Bir.Step.cont{regs, Sm.Sem.mem_copy.go(n, mem, d, sc)}
        case Ir.Bir.Stmt.if{cond, yes, no}:
          BSp.exec_ref(~on_call, ~on_call_ref, f,
            Sm.Sem.exec.if(Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)), yes, no), regs, mem)
        case Ir.Bir.Stmt.while{+cond, +body}:
          +f1 = f
          BSp.exec_ref(~on_call, ~on_call_ref, f1,
            Sm.Sem.exec.if(Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)),
              Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}},
              Ir.Bir.Stmt.nop{}),
            regs, mem)
        case Ir.Bir.Stmt.call{fn_idx, args, dst}:
          Sm.Sem.exec.call_done(dst, regs, on_call(fn_idx, Sm.Sem.eval_exprs(args, regs, mem), mem))
        case Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}:
          Sm.Sem.exec.call_done(dst, regs,
            on_call_ref(Sm.Sem.eval_expr(fn_ref, regs, mem), type_idx, Sm.Sem.eval_exprs(args, regs, mem), mem))
        case Ir.Bir.Stmt.ret{val}:
          Sm.Bir.Step.ret{Sm.Sem.eval_expr(val, regs, mem), mem}
        case Ir.Bir.Stmt.halt{st}:
          Sm.Bir.Step.halt{st, mem}
        case _:
          Sm.Bir.Step.trap{}

def BSp.no_call_ref(s: Ir.Bir.Stmt) -> Bool:
  match s:
    case Ir.Bir.Stmt.nop{}: True{}
    case Ir.Bir.Stmt.seq{a, b}: BSp.no_call_ref(a) && BSp.no_call_ref(b)
    case Ir.Bir.Stmt.set{_, _}: True{}
    case Ir.Bir.Stmt.store64{_, _, _}: True{}
    case Ir.Bir.Stmt.store32{_, _, _}: True{}
    case Ir.Bir.Stmt.mem_copy{_, _, _}: True{}
    case Ir.Bir.Stmt.if{_, yes, no}: BSp.no_call_ref(yes) && BSp.no_call_ref(no)
    case Ir.Bir.Stmt.while{_, body}: BSp.no_call_ref(body)
    case Ir.Bir.Stmt.call{_, _, _}: True{}
    case Ir.Bir.Stmt.ret{_}: True{}
    case Ir.Bir.Stmt.halt{_}: True{}
    case Ir.Bir.Stmt.switch{_, _, _, _}: True{}
    case Ir.Bir.Stmt.arm{_, _, _}: True{}
    case Ir.Bir.Stmt.call_ref{_, _, _, _}: False{}

def BSp.exec_ref_eq_sem.seq(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: Word(64n) -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +f: Nat, +a: Ir.Bir.Stmt, +b: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  ra: Sm.Bir.Step,
  ha_def: {Sm.Sem.exec(~on_call, f, a, regs, mem) == ra : Sm.Bir.Step},
  ha_eq: {BSp.exec_ref(~on_call, ~on_call_ref, f, a, regs, mem) == Sm.Sem.exec(~on_call, f, a, regs, mem) : Sm.Bir.Step},
  hb_eq: {BSp.exec_ref(~on_call, ~on_call_ref, f, b, LP.LP.step_regs(ra), LP.LP.step_mem(ra))
           == Sm.Sem.exec(~on_call, f, b, LP.LP.step_regs(ra), LP.LP.step_mem(ra)) : Sm.Bir.Step}
) ->
  {Sm.Sem.exec.seq_next(BSp.exec_ref(~on_call, ~on_call_ref, f, a, regs, mem),
      rs2 => m2 => BSp.exec_ref(~on_call, ~on_call_ref, f, b, rs2, m2))
    == Sm.Sem.exec.seq_next(ra, rs2 => m2 => Sm.Sem.exec(~on_call, f, b, rs2, m2)) : Sm.Bir.Step}:
  match ra:
    case Sm.Bir.Step.cont{+rs2, +m2}:
      +heq = Equal.trans(Sm.Bir.Step, BSp.exec_ref(~on_call, ~on_call_ref, f, a, regs, mem),
        Sm.Sem.exec(~on_call, f, a, regs, mem), Sm.Bir.Step.cont{rs2, m2}, ha_eq, ha_def)
      %Equal.sym(Sm.Bir.Step, BSp.exec_ref(~on_call, ~on_call_ref, f, a, regs, mem), Sm.Bir.Step.cont{rs2, m2}, heq) :
        {Sm.Sem.exec.seq_next(_, rs3 => m3 => BSp.exec_ref(~on_call, ~on_call_ref, f, b, rs3, m3))
          == Sm.Sem.exec(~on_call, f, b, rs2, m2) : Sm.Bir.Step}
      hb_eq
    case Sm.Bir.Step.ret{+v, +m2}:
      Equal.cong(Sm.Bir.Step, Sm.Bir.Step, r => Sm.Sem.exec.seq_next(r, rs3 => m3 => BSp.exec_ref(~on_call, ~on_call_ref, f, b, rs3, m3)),
        BSp.exec_ref(~on_call, ~on_call_ref, f, a, regs, mem), Sm.Bir.Step.ret{v, m2},
        Equal.trans(Sm.Bir.Step, BSp.exec_ref(~on_call, ~on_call_ref, f, a, regs, mem), Sm.Sem.exec(~on_call, f, a, regs, mem), Sm.Bir.Step.ret{v, m2}, ha_eq, ha_def))
    case Sm.Bir.Step.halt{+st, +m2}:
      Equal.cong(Sm.Bir.Step, Sm.Bir.Step, r => Sm.Sem.exec.seq_next(r, rs3 => m3 => BSp.exec_ref(~on_call, ~on_call_ref, f, b, rs3, m3)),
        BSp.exec_ref(~on_call, ~on_call_ref, f, a, regs, mem), Sm.Bir.Step.halt{st, m2},
        Equal.trans(Sm.Bir.Step, BSp.exec_ref(~on_call, ~on_call_ref, f, a, regs, mem), Sm.Sem.exec(~on_call, f, a, regs, mem), Sm.Bir.Step.halt{st, m2}, ha_eq, ha_def))
    case Sm.Bir.Step.trap{}:
      Equal.cong(Sm.Bir.Step, Sm.Bir.Step, r => Sm.Sem.exec.seq_next(r, rs3 => m3 => BSp.exec_ref(~on_call, ~on_call_ref, f, b, rs3, m3)),
        BSp.exec_ref(~on_call, ~on_call_ref, f, a, regs, mem), Sm.Bir.Step.trap{},
        Equal.trans(Sm.Bir.Step, BSp.exec_ref(~on_call, ~on_call_ref, f, a, regs, mem), Sm.Sem.exec(~on_call, f, a, regs, mem), Sm.Bir.Step.trap{}, ha_eq, ha_def))
    case Sm.Bir.Step.not_done{}:
      Equal.cong(Sm.Bir.Step, Sm.Bir.Step, r => Sm.Sem.exec.seq_next(r, rs3 => m3 => BSp.exec_ref(~on_call, ~on_call_ref, f, b, rs3, m3)),
        BSp.exec_ref(~on_call, ~on_call_ref, f, a, regs, mem), Sm.Bir.Step.not_done{},
        Equal.trans(Sm.Bir.Step, BSp.exec_ref(~on_call, ~on_call_ref, f, a, regs, mem), Sm.Sem.exec(~on_call, f, a, regs, mem), Sm.Bir.Step.not_done{}, ha_eq, ha_def))

def BSp.no_call_ref_if(b: Bool, +yes: Ir.Bir.Stmt, +no: Ir.Bir.Stmt,
  hy: {BSp.no_call_ref(yes) == True{} : Bool}, hn: {BSp.no_call_ref(no) == True{} : Bool}) ->
  {BSp.no_call_ref(Sm.Sem.exec.if(b, yes, no)) == True{} : Bool}:
  match b:
    case True{}: hy
    case False{}: hn

# `BSp.exec_ref` agrees identically with `Sm.Sem.exec` on EVERY statement without `call_ref`!
def BSp.exec_ref_eq_sem(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: Word(64n) -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  fuel: Nat, s: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hok: {BSp.no_call_ref(s) == True{} : Bool}
) -> {BSp.exec_ref(~on_call, ~on_call_ref, fuel, s, regs, mem) == Sm.Sem.exec(~on_call, fuel, s, regs, mem) : Sm.Bir.Step}:
  match fuel:
    case 0n: {==}
    case 1n+(+f):
      match s:
        case Ir.Bir.Stmt.nop{}: {==}
        case Ir.Bir.Stmt.seq{+a, +b}:
          +ha = LP.LP.bool_and_eq_true_l(BSp.no_call_ref(a), BSp.no_call_ref(b), hok)
          +hb = LP.LP.bool_and_eq_true_r(BSp.no_call_ref(a), BSp.no_call_ref(b), hok)
          +ra = Sm.Sem.exec(~on_call, f, a, regs, mem)
          BSp.exec_ref_eq_sem.seq(~on_call, ~on_call_ref, f, a, b, regs, mem, ra, {==},
            BSp.exec_ref_eq_sem(~on_call, ~on_call_ref, f, a, regs, mem, ha),
            BSp.exec_ref_eq_sem(~on_call, ~on_call_ref, f, b, LP.LP.step_regs(ra), LP.LP.step_mem(ra), hb))
        case Ir.Bir.Stmt.set{_, _}: {==}
        case Ir.Bir.Stmt.store64{_, _, _}: {==}
        case Ir.Bir.Stmt.store32{_, _, _}: {==}
        case Ir.Bir.Stmt.mem_copy{_, _, _}: {==}
        case Ir.Bir.Stmt.if{+cond, +yes, +no}:
          +hy = LP.LP.bool_and_eq_true_l(BSp.no_call_ref(yes), BSp.no_call_ref(no), hok)
          +hn = LP.LP.bool_and_eq_true_r(BSp.no_call_ref(yes), BSp.no_call_ref(no), hok)
          BSp.exec_ref_eq_sem(~on_call, ~on_call_ref, f,
            Sm.Sem.exec.if(Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)), yes, no),
            regs, mem, BSp.no_call_ref_if(Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)), yes, no, hy, hn))
        case Ir.Bir.Stmt.while{+cond, +body}:
          +hseq = {(%Equal.sym(Bool, BSp.no_call_ref(body), True{}, hok) : {Bool.and(_, BSp.no_call_ref(body)) == True{} : Bool}; hok) :
            {BSp.no_call_ref(Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}) == True{} : Bool}}
          BSp.exec_ref_eq_sem(~on_call, ~on_call_ref, f,
            Sm.Sem.exec.if(Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)),
              Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, Ir.Bir.Stmt.nop{}),
            regs, mem,
            BSp.no_call_ref_if(Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)),
              Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, Ir.Bir.Stmt.nop{}, hseq, {==}))
        case Ir.Bir.Stmt.call{_, _, _}: {==}
        case Ir.Bir.Stmt.ret{_}: {==}
        case Ir.Bir.Stmt.halt{_}: {==}
        case Ir.Bir.Stmt.switch{_, _, _, _}: {==}
        case Ir.Bir.Stmt.arm{_, _, _}: {==}
        case Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}:
          LP.LP.ft({BSp.exec_ref(~on_call, ~on_call_ref, 1n+f, Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}, regs, mem) == Sm.Bir.Step.trap{} : Sm.Bir.Step}, hok)

def BSp.ExecRefTo(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: Word(64n) -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +s: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +res: Sm.Bir.Step
) -> Data:
  LP.LP.Exists2(Nat, fuel => {BSp.exec_ref(~on_call, ~on_call_ref, fuel, s, regs, mem) == res : Sm.Bir.Step})

# --- 2.2 Word Shift & Closure Header Kind Soundness ---

def BSp.word_shr_pad_zero(m: Nat) ->
  {Word.shr.pad(m, Word.zero(m)) == Word.zero(1n+m) : Word(1n+m)}:
  match m:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Word(1n+p), Word(2n+p), r => WCon{False{}, r},
        Word.shr.pad(p, Word.zero(p)), Word.zero(1n+p), BSp.word_shr_pad_zero(p))

def BSp.shr_pad_cat_zero_8(b: Word(8n), +z: Nat) ->
  {Word.shr.pad(Nat.add(8n, z), Sd.Word.cat(8n, z, b, Word.zero(z)))
    == Sd.Word.cat(8n, 1n+z, b, Word.zero(1n+z)) : Word(1n+Nat.add(8n, z))}:
  match b:
    case WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}}:
      Equal.cong(Word(1n+z), Word(9n+z),
        r => WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, r}}}}}}}},
        Word.shr.pad(z, Word.zero(z)), Word.zero(1n+z), BSp.word_shr_pad_zero(z))

def BSp.shr_pad_cat_zero_16.of(lo: Word(8n), +hi: Word(8n), +z: Nat) ->
  {Word.shr.pad(Nat.add(16n, z), Sd.Word.cat(16n, z, Sd.Word.cat(8n, 8n, lo, hi), Word.zero(z)))
    == Sd.Word.cat(16n, 1n+z, Sd.Word.cat(8n, 8n, lo, hi), Word.zero(1n+z)) : Word(1n+Nat.add(16n, z))}:
  match lo:
    case WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}}:
      Equal.cong(Word(9n+z), Word(17n+z),
        r => WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, r}}}}}}}},
        Word.shr.pad(Nat.add(8n, z), Sd.Word.cat(8n, z, hi, Word.zero(z))),
        Sd.Word.cat(8n, 1n+z, hi, Word.zero(1n+z)),
        BSp.shr_pad_cat_zero_8(hi, z))

def BSp.shr_pad_cat_zero_16(+w: Word(16n), +z: Nat) ->
  {Word.shr.pad(Nat.add(16n, z), Sd.Word.cat(16n, z, w, Word.zero(z)))
    == Sd.Word.cat(16n, 1n+z, w, Word.zero(1n+z)) : Word(1n+Nat.add(16n, z))}:
  +lo = Sd.Word.low(8n, 8n, w)
  +hi = Sd.Word.high(8n, 8n, w)
  %Bp.BirP.word_cat_low_high(8n, 8n, w) :
    {Word.shr.pad(Nat.add(16n, z), Sd.Word.cat(16n, z, _, Word.zero(z)))
      == Sd.Word.cat(16n, 1n+z, _, Word.zero(1n+z)) : Word(1n+Nat.add(16n, z))}
  BSp.shr_pad_cat_zero_16.of(lo, hi, z)

def BSp.shr_pad_cat_zero_24.of(lo: Word(8n), +hi: Word(16n), +z: Nat) ->
  {Word.shr.pad(Nat.add(24n, z), Sd.Word.cat(24n, z, Sd.Word.cat(8n, 16n, lo, hi), Word.zero(z)))
    == Sd.Word.cat(24n, 1n+z, Sd.Word.cat(8n, 16n, lo, hi), Word.zero(1n+z)) : Word(1n+Nat.add(24n, z))}:
  match lo:
    case WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}}:
      Equal.cong(Word(17n+z), Word(25n+z),
        r => WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, r}}}}}}}},
        Word.shr.pad(Nat.add(16n, z), Sd.Word.cat(16n, z, hi, Word.zero(z))),
        Sd.Word.cat(16n, 1n+z, hi, Word.zero(1n+z)),
        BSp.shr_pad_cat_zero_16(hi, z))

def BSp.shr_pad_cat_zero_24(+w: Word(24n), +z: Nat) ->
  {Word.shr.pad(Nat.add(24n, z), Sd.Word.cat(24n, z, w, Word.zero(z)))
    == Sd.Word.cat(24n, 1n+z, w, Word.zero(1n+z)) : Word(1n+Nat.add(24n, z))}:
  +lo = Sd.Word.low(8n, 16n, w)
  +hi = Sd.Word.high(8n, 16n, w)
  %Bp.BirP.word_cat_low_high(8n, 16n, w) :
    {Word.shr.pad(Nat.add(24n, z), Sd.Word.cat(24n, z, _, Word.zero(z)))
      == Sd.Word.cat(24n, 1n+z, _, Word.zero(1n+z)) : Word(1n+Nat.add(24n, z))}
  BSp.shr_pad_cat_zero_24.of(lo, hi, z)

# Shifting a zero-padded 32-bit word right by 8, 16, or 24 bits drops the low bytes cleanly!
def BSp.shr8_32(b0: Word(8n), +hi24: Word(24n)) ->
  {Sm.Sem.shr_n(8n, Sd.Word.cat(8n, 56n, b0, Sd.Word.cat(24n, 32n, hi24, Word.zero(32n))))
    == Sd.Word.cat(24n, 40n, hi24, Word.zero(40n)) : Word(64n)}:
  match b0:
    case WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}}:
      +w1 = {WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, Sd.Word.cat(24n, 33n, hi24, Word.zero(33n))}}}}}}} : Word(64n)}
      +w2 = {WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, Sd.Word.cat(24n, 34n, hi24, Word.zero(34n))}}}}}} : Word(64n)}
      +w3 = {WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, Sd.Word.cat(24n, 35n, hi24, Word.zero(35n))}}}}} : Word(64n)}
      +w4 = {WCon{x4, WCon{x5, WCon{x6, WCon{x7, Sd.Word.cat(24n, 36n, hi24, Word.zero(36n))}}}} : Word(64n)}
      +w5 = {WCon{x5, WCon{x6, WCon{x7, Sd.Word.cat(24n, 37n, hi24, Word.zero(37n))}}} : Word(64n)}
      +w6 = {WCon{x6, WCon{x7, Sd.Word.cat(24n, 38n, hi24, Word.zero(38n))}} : Word(64n)}
      +w7 = {WCon{x7, Sd.Word.cat(24n, 39n, hi24, Word.zero(39n))} : Word(64n)}
      +wf = Sd.Word.cat(24n, 40n, hi24, Word.zero(40n))
      Equal.trans(Word(64n), Sm.Sem.shr_n(8n, Sd.Word.cat(8n, 56n, WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, Sd.Word.cat(24n, 32n, hi24, Word.zero(32n)))),
        Sm.Sem.shr_n(7n, w1), wf,
        Equal.cong(Word(57n), Word(64n), r => Sm.Sem.shr_n(7n, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, r}}}}}}}),
          Word.shr.pad(56n, Sd.Word.cat(24n, 32n, hi24, Word.zero(32n))), Sd.Word.cat(24n, 33n, hi24, Word.zero(33n)), BSp.shr_pad_cat_zero_24(hi24, 32n)),
        Equal.trans(Word(64n), Sm.Sem.shr_n(7n, w1), Sm.Sem.shr_n(6n, w2), wf,
          Equal.cong(Word(58n), Word(64n), r => Sm.Sem.shr_n(6n, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, r}}}}}}),
            Word.shr.pad(57n, Sd.Word.cat(24n, 33n, hi24, Word.zero(33n))), Sd.Word.cat(24n, 34n, hi24, Word.zero(34n)), BSp.shr_pad_cat_zero_24(hi24, 33n)),
          Equal.trans(Word(64n), Sm.Sem.shr_n(6n, w2), Sm.Sem.shr_n(5n, w3), wf,
            Equal.cong(Word(59n), Word(64n), r => Sm.Sem.shr_n(5n, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, r}}}}}),
              Word.shr.pad(58n, Sd.Word.cat(24n, 34n, hi24, Word.zero(34n))), Sd.Word.cat(24n, 35n, hi24, Word.zero(35n)), BSp.shr_pad_cat_zero_24(hi24, 34n)),
            Equal.trans(Word(64n), Sm.Sem.shr_n(5n, w3), Sm.Sem.shr_n(4n, w4), wf,
              Equal.cong(Word(60n), Word(64n), r => Sm.Sem.shr_n(4n, WCon{x4, WCon{x5, WCon{x6, WCon{x7, r}}}}),
                Word.shr.pad(59n, Sd.Word.cat(24n, 35n, hi24, Word.zero(35n))), Sd.Word.cat(24n, 36n, hi24, Word.zero(36n)), BSp.shr_pad_cat_zero_24(hi24, 35n)),
              Equal.trans(Word(64n), Sm.Sem.shr_n(4n, w4), Sm.Sem.shr_n(3n, w5), wf,
                Equal.cong(Word(61n), Word(64n), r => Sm.Sem.shr_n(3n, WCon{x5, WCon{x6, WCon{x7, r}}}),
                  Word.shr.pad(60n, Sd.Word.cat(24n, 36n, hi24, Word.zero(36n))), Sd.Word.cat(24n, 37n, hi24, Word.zero(37n)), BSp.shr_pad_cat_zero_24(hi24, 36n)),
                Equal.trans(Word(64n), Sm.Sem.shr_n(3n, w5), Sm.Sem.shr_n(2n, w6), wf,
                  Equal.cong(Word(62n), Word(64n), r => Sm.Sem.shr_n(2n, WCon{x6, WCon{x7, r}}),
                    Word.shr.pad(61n, Sd.Word.cat(24n, 37n, hi24, Word.zero(37n))), Sd.Word.cat(24n, 38n, hi24, Word.zero(38n)), BSp.shr_pad_cat_zero_24(hi24, 37n)),
                  Equal.trans(Word(64n), Sm.Sem.shr_n(2n, w6), Sm.Sem.shr_n(1n, w7), wf,
                    Equal.cong(Word(63n), Word(64n), r => Sm.Sem.shr_n(1n, WCon{x7, r}),
                      Word.shr.pad(62n, Sd.Word.cat(24n, 38n, hi24, Word.zero(38n))), Sd.Word.cat(24n, 39n, hi24, Word.zero(39n)), BSp.shr_pad_cat_zero_24(hi24, 38n)),
                    BSp.shr_pad_cat_zero_24(hi24, 39n))))))))

def BSp.shr8_24(b1: Word(8n), +hi16: Word(16n)) ->
  {Sm.Sem.shr_n(8n, Sd.Word.cat(8n, 56n, b1, Sd.Word.cat(16n, 40n, hi16, Word.zero(40n))))
    == Sd.Word.cat(16n, 48n, hi16, Word.zero(48n)) : Word(64n)}:
  match b1:
    case WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}}:
      +w1 = {WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, Sd.Word.cat(16n, 41n, hi16, Word.zero(41n))}}}}}}} : Word(64n)}
      +w2 = {WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, Sd.Word.cat(16n, 42n, hi16, Word.zero(42n))}}}}}} : Word(64n)}
      +w3 = {WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, Sd.Word.cat(16n, 43n, hi16, Word.zero(43n))}}}}} : Word(64n)}
      +w4 = {WCon{x4, WCon{x5, WCon{x6, WCon{x7, Sd.Word.cat(16n, 44n, hi16, Word.zero(44n))}}}} : Word(64n)}
      +w5 = {WCon{x5, WCon{x6, WCon{x7, Sd.Word.cat(16n, 45n, hi16, Word.zero(45n))}}} : Word(64n)}
      +w6 = {WCon{x6, WCon{x7, Sd.Word.cat(16n, 46n, hi16, Word.zero(46n))}} : Word(64n)}
      +w7 = {WCon{x7, Sd.Word.cat(16n, 47n, hi16, Word.zero(47n))} : Word(64n)}
      +wf = Sd.Word.cat(16n, 48n, hi16, Word.zero(48n))
      Equal.trans(Word(64n), Sm.Sem.shr_n(8n, Sd.Word.cat(8n, 56n, WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, Sd.Word.cat(16n, 40n, hi16, Word.zero(40n)))),
        Sm.Sem.shr_n(7n, w1), wf,
        Equal.cong(Word(57n), Word(64n), r => Sm.Sem.shr_n(7n, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, r}}}}}}}),
          Word.shr.pad(56n, Sd.Word.cat(16n, 40n, hi16, Word.zero(40n))), Sd.Word.cat(16n, 41n, hi16, Word.zero(41n)), BSp.shr_pad_cat_zero_16(hi16, 40n)),
        Equal.trans(Word(64n), Sm.Sem.shr_n(7n, w1), Sm.Sem.shr_n(6n, w2), wf,
          Equal.cong(Word(58n), Word(64n), r => Sm.Sem.shr_n(6n, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, r}}}}}}),
            Word.shr.pad(57n, Sd.Word.cat(16n, 41n, hi16, Word.zero(41n))), Sd.Word.cat(16n, 42n, hi16, Word.zero(42n)), BSp.shr_pad_cat_zero_16(hi16, 41n)),
          Equal.trans(Word(64n), Sm.Sem.shr_n(6n, w2), Sm.Sem.shr_n(5n, w3), wf,
            Equal.cong(Word(59n), Word(64n), r => Sm.Sem.shr_n(5n, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, r}}}}}),
              Word.shr.pad(58n, Sd.Word.cat(16n, 42n, hi16, Word.zero(42n))), Sd.Word.cat(16n, 43n, hi16, Word.zero(43n)), BSp.shr_pad_cat_zero_16(hi16, 42n)),
            Equal.trans(Word(64n), Sm.Sem.shr_n(5n, w3), Sm.Sem.shr_n(4n, w4), wf,
              Equal.cong(Word(60n), Word(64n), r => Sm.Sem.shr_n(4n, WCon{x4, WCon{x5, WCon{x6, WCon{x7, r}}}}),
                Word.shr.pad(59n, Sd.Word.cat(16n, 43n, hi16, Word.zero(43n))), Sd.Word.cat(16n, 44n, hi16, Word.zero(44n)), BSp.shr_pad_cat_zero_16(hi16, 43n)),
              Equal.trans(Word(64n), Sm.Sem.shr_n(4n, w4), Sm.Sem.shr_n(3n, w5), wf,
                Equal.cong(Word(61n), Word(64n), r => Sm.Sem.shr_n(3n, WCon{x5, WCon{x6, WCon{x7, r}}}),
                  Word.shr.pad(60n, Sd.Word.cat(16n, 44n, hi16, Word.zero(44n))), Sd.Word.cat(16n, 45n, hi16, Word.zero(45n)), BSp.shr_pad_cat_zero_16(hi16, 44n)),
                Equal.trans(Word(64n), Sm.Sem.shr_n(3n, w5), Sm.Sem.shr_n(2n, w6), wf,
                  Equal.cong(Word(62n), Word(64n), r => Sm.Sem.shr_n(2n, WCon{x6, WCon{x7, r}}),
                    Word.shr.pad(61n, Sd.Word.cat(16n, 45n, hi16, Word.zero(45n))), Sd.Word.cat(16n, 46n, hi16, Word.zero(46n)), BSp.shr_pad_cat_zero_16(hi16, 45n)),
                  Equal.trans(Word(64n), Sm.Sem.shr_n(2n, w6), Sm.Sem.shr_n(1n, w7), wf,
                    Equal.cong(Word(63n), Word(64n), r => Sm.Sem.shr_n(1n, WCon{x7, r}),
                      Word.shr.pad(62n, Sd.Word.cat(16n, 46n, hi16, Word.zero(46n))), Sd.Word.cat(16n, 47n, hi16, Word.zero(47n)), BSp.shr_pad_cat_zero_16(hi16, 46n)),
                    BSp.shr_pad_cat_zero_16(hi16, 47n))))))))

def BSp.shr8_16(b2: Word(8n), +hi8: Word(8n)) ->
  {Sm.Sem.shr_n(8n, Sd.Word.cat(8n, 56n, b2, Sd.Word.cat(8n, 48n, hi8, Word.zero(48n))))
    == Sd.Word.cat(8n, 56n, hi8, Word.zero(56n)) : Word(64n)}:
  match b2:
    case WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}}:
      +w1 = {WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, Sd.Word.cat(8n, 49n, hi8, Word.zero(49n))}}}}}}} : Word(64n)}
      +w2 = {WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, Sd.Word.cat(8n, 50n, hi8, Word.zero(50n))}}}}}} : Word(64n)}
      +w3 = {WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, Sd.Word.cat(8n, 51n, hi8, Word.zero(51n))}}}}} : Word(64n)}
      +w4 = {WCon{x4, WCon{x5, WCon{x6, WCon{x7, Sd.Word.cat(8n, 52n, hi8, Word.zero(52n))}}}} : Word(64n)}
      +w5 = {WCon{x5, WCon{x6, WCon{x7, Sd.Word.cat(8n, 53n, hi8, Word.zero(53n))}}} : Word(64n)}
      +w6 = {WCon{x6, WCon{x7, Sd.Word.cat(8n, 54n, hi8, Word.zero(54n))}} : Word(64n)}
      +w7 = {WCon{x7, Sd.Word.cat(8n, 55n, hi8, Word.zero(55n))} : Word(64n)}
      +wf = Sd.Word.cat(8n, 56n, hi8, Word.zero(56n))
      Equal.trans(Word(64n), Sm.Sem.shr_n(8n, Sd.Word.cat(8n, 56n, WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, Sd.Word.cat(8n, 48n, hi8, Word.zero(48n)))),
        Sm.Sem.shr_n(7n, w1), wf,
        Equal.cong(Word(57n), Word(64n), r => Sm.Sem.shr_n(7n, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, r}}}}}}}),
          Word.shr.pad(56n, Sd.Word.cat(8n, 48n, hi8, Word.zero(48n))), Sd.Word.cat(8n, 49n, hi8, Word.zero(49n)), BSp.shr_pad_cat_zero_8(hi8, 48n)),
        Equal.trans(Word(64n), Sm.Sem.shr_n(7n, w1), Sm.Sem.shr_n(6n, w2), wf,
          Equal.cong(Word(58n), Word(64n), r => Sm.Sem.shr_n(6n, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, r}}}}}}),
            Word.shr.pad(57n, Sd.Word.cat(8n, 49n, hi8, Word.zero(49n))), Sd.Word.cat(8n, 50n, hi8, Word.zero(50n)), BSp.shr_pad_cat_zero_8(hi8, 49n)),
          Equal.trans(Word(64n), Sm.Sem.shr_n(6n, w2), Sm.Sem.shr_n(5n, w3), wf,
            Equal.cong(Word(59n), Word(64n), r => Sm.Sem.shr_n(5n, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, r}}}}}),
              Word.shr.pad(58n, Sd.Word.cat(8n, 50n, hi8, Word.zero(50n))), Sd.Word.cat(8n, 51n, hi8, Word.zero(51n)), BSp.shr_pad_cat_zero_8(hi8, 50n)),
            Equal.trans(Word(64n), Sm.Sem.shr_n(5n, w3), Sm.Sem.shr_n(4n, w4), wf,
              Equal.cong(Word(60n), Word(64n), r => Sm.Sem.shr_n(4n, WCon{x4, WCon{x5, WCon{x6, WCon{x7, r}}}}),
                Word.shr.pad(59n, Sd.Word.cat(8n, 51n, hi8, Word.zero(51n))), Sd.Word.cat(8n, 52n, hi8, Word.zero(52n)), BSp.shr_pad_cat_zero_8(hi8, 51n)),
              Equal.trans(Word(64n), Sm.Sem.shr_n(4n, w4), Sm.Sem.shr_n(3n, w5), wf,
                Equal.cong(Word(61n), Word(64n), r => Sm.Sem.shr_n(3n, WCon{x5, WCon{x6, WCon{x7, r}}}),
                  Word.shr.pad(60n, Sd.Word.cat(8n, 52n, hi8, Word.zero(52n))), Sd.Word.cat(8n, 53n, hi8, Word.zero(53n)), BSp.shr_pad_cat_zero_8(hi8, 52n)),
                Equal.trans(Word(64n), Sm.Sem.shr_n(3n, w5), Sm.Sem.shr_n(2n, w6), wf,
                  Equal.cong(Word(62n), Word(64n), r => Sm.Sem.shr_n(2n, WCon{x6, WCon{x7, r}}),
                    Word.shr.pad(61n, Sd.Word.cat(8n, 53n, hi8, Word.zero(53n))), Sd.Word.cat(8n, 54n, hi8, Word.zero(54n)), BSp.shr_pad_cat_zero_8(hi8, 53n)),
                  Equal.trans(Word(64n), Sm.Sem.shr_n(2n, w6), Sm.Sem.shr_n(1n, w7), wf,
                    Equal.cong(Word(63n), Word(64n), r => Sm.Sem.shr_n(1n, WCon{x7, r}),
                      Word.shr.pad(62n, Sd.Word.cat(8n, 54n, hi8, Word.zero(54n))), Sd.Word.cat(8n, 55n, hi8, Word.zero(55n)), BSp.shr_pad_cat_zero_8(hi8, 54n)),
                    BSp.shr_pad_cat_zero_8(hi8, 55n))))))))

def BSp.shr_n_add(a: Nat, +b: Nat, w: Word(64n)) ->
  {Sm.Sem.shr_n(Nat.add(a, b), w) == Sm.Sem.shr_n(b, Sm.Sem.shr_n(a, w)) : Word(64n)}:
  match a:
    case 0n: {==}
    case 1n+p: BSp.shr_n_add(p, b, Word.shr(64n, w))

def BSp.cat8_assoc_32(b0: Word(8n), b1: Word(8n), b2: Word(8n), b3: Word(8n)) ->
  {Sd.Word.pad(32n, 32n, Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3))))
    == Sd.Word.cat(8n, 56n, b0, Sd.Word.cat(24n, 32n, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)), Word.zero(32n))) : Word(64n)}:
  match b0 b1 b2:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      match b3:
        case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
          {==}

def BSp.cat8_24_split(b1: Word(8n), b2: Word(8n), b3: Word(8n)) ->
  {Sd.Word.cat(24n, 40n, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)), Word.zero(40n))
    == Sd.Word.cat(8n, 56n, b1, Sd.Word.cat(16n, 40n, Sd.Word.cat(8n, 8n, b2, b3), Word.zero(40n))) : Word(64n)}:
  match b1 b2 b3:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def BSp.cat8_16_split(b2: Word(8n), b3: Word(8n)) ->
  {Sd.Word.cat(16n, 48n, Sd.Word.cat(8n, 8n, b2, b3), Word.zero(48n))
    == Sd.Word.cat(8n, 56n, b2, Sd.Word.cat(8n, 48n, b3, Word.zero(48n))) : Word(64n)}:
  match b2 b3:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

# Shifting ANY 4-byte zero-padded 32-bit word `[b0, b1, b2, b3]` right by 24 bits extracts `b3`!
def BSp.shr24_bytes(+b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n)) ->
  {Sm.Sem.shr_n(24n, Sd.Word.pad(32n, 32n, Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)))))
    == Sd.Word.cat(8n, 56n, b3, Word.zero(56n)) : Word(64n)}:
  +w0 = Sd.Word.pad(32n, 32n, Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3))))
  +s1 = Equal.trans(Word(64n), Sm.Sem.shr_n(8n, w0),
    Sm.Sem.shr_n(8n, Sd.Word.cat(8n, 56n, b0, Sd.Word.cat(24n, 32n, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)), Word.zero(32n)))),
    Sd.Word.cat(24n, 40n, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)), Word.zero(40n)),
    Equal.cong(Word(64n), Word(64n), w => Sm.Sem.shr_n(8n, w), w0,
      Sd.Word.cat(8n, 56n, b0, Sd.Word.cat(24n, 32n, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)), Word.zero(32n))),
      BSp.cat8_assoc_32(b0, b1, b2, b3)),
    BSp.shr8_32(b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3))))
  +s2 = Equal.trans(Word(64n), Sm.Sem.shr_n(16n, w0), Sm.Sem.shr_n(8n, Sm.Sem.shr_n(8n, w0)),
    Sd.Word.cat(16n, 48n, Sd.Word.cat(8n, 8n, b2, b3), Word.zero(48n)),
    BSp.shr_n_add(8n, 8n, w0),
    Equal.trans(Word(64n), Sm.Sem.shr_n(8n, Sm.Sem.shr_n(8n, w0)),
      Sm.Sem.shr_n(8n, Sd.Word.cat(8n, 56n, b1, Sd.Word.cat(16n, 40n, Sd.Word.cat(8n, 8n, b2, b3), Word.zero(40n)))),
      Sd.Word.cat(16n, 48n, Sd.Word.cat(8n, 8n, b2, b3), Word.zero(48n)),
      Equal.cong(Word(64n), Word(64n), w => Sm.Sem.shr_n(8n, w), Sm.Sem.shr_n(8n, w0),
        Sd.Word.cat(8n, 56n, b1, Sd.Word.cat(16n, 40n, Sd.Word.cat(8n, 8n, b2, b3), Word.zero(40n))),
        Equal.trans(Word(64n), Sm.Sem.shr_n(8n, w0),
          Sd.Word.cat(24n, 40n, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)), Word.zero(40n)),
          Sd.Word.cat(8n, 56n, b1, Sd.Word.cat(16n, 40n, Sd.Word.cat(8n, 8n, b2, b3), Word.zero(40n))),
          s1, BSp.cat8_24_split(b1, b2, b3))),
      BSp.shr8_24(b1, Sd.Word.cat(8n, 8n, b2, b3))))
  Equal.trans(Word(64n), Sm.Sem.shr_n(24n, w0), Sm.Sem.shr_n(8n, Sm.Sem.shr_n(16n, w0)),
    Sd.Word.cat(8n, 56n, b3, Word.zero(56n)),
    BSp.shr_n_add(16n, 8n, w0),
    Equal.trans(Word(64n), Sm.Sem.shr_n(8n, Sm.Sem.shr_n(16n, w0)),
      Sm.Sem.shr_n(8n, Sd.Word.cat(8n, 56n, b2, Sd.Word.cat(8n, 48n, b3, Word.zero(48n)))),
      Sd.Word.cat(8n, 56n, b3, Word.zero(56n)),
      Equal.cong(Word(64n), Word(64n), w => Sm.Sem.shr_n(8n, w), Sm.Sem.shr_n(16n, w0),
        Sd.Word.cat(8n, 56n, b2, Sd.Word.cat(8n, 48n, b3, Word.zero(48n))),
        Equal.trans(Word(64n), Sm.Sem.shr_n(16n, w0),
          Sd.Word.cat(16n, 48n, Sd.Word.cat(8n, 8n, b2, b3), Word.zero(48n)),
          Sd.Word.cat(8n, 56n, b2, Sd.Word.cat(8n, 48n, b3, Word.zero(48n))),
          s2, BSp.cat8_16_split(b2, b3))),
      BSp.shr8_16(b2, b3)))

def BSp.word_or_cat(n: Nat, +m: Nat, a1: Word(n), b1: Word(m), a2: Word(n), b2: Word(m)) ->
  {Word.or(Nat.add(n, m), Sd.Word.cat(n, m, a1, b1), Sd.Word.cat(n, m, a2, b2))
    == Sd.Word.cat(n, m, Word.or(n, a1, a2), Word.or(m, b1, b2)) : Word(Nat.add(n, m))}:
  match n a1 a2:
    case 0n WNil{} WNil{}: {==}
    case 1n+p WCon{+x1, t1} WCon{+x2, t2}:
      Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), r => WCon{Bool.or(x1, x2), r},
        Word.or(Nat.add(p, m), Sd.Word.cat(p, m, t1, b1), Sd.Word.cat(p, m, t2, b2)),
        Sd.Word.cat(p, m, Word.or(p, t1, t2), Word.or(m, b1, b2)),
        BSp.word_or_cat(p, m, t1, b1, t2, b2))

def BSp.cat16_to_8_24(b0: Word(8n), b1: Word(8n), b2: Word(8n), b3: Word(8n)) ->
  {Sd.Word.cat(16n, 16n, Sd.Word.cat(8n, 8n, b0, b1), Sd.Word.cat(8n, 8n, b2, b3))
    == Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3))) : Word(32n)}:
  match b0:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

# For ANY closure header `Node.header(rc, NodeKind.closure, NodeFlag.value, arity)`
# with `arity` fitting in 16 bits (`high(16n, 16n, arity) == 0`), `shr_u(load32(hdr), 24)`
# equals `1` (`NodeKind.code(NodeKind.closure{})`)!
def BSp.closure_header_kind.lo(+lo16: Word(16n)) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.shr_u{},
      Sd.Word.pad(32n, 32n,
        LP.LP.u32_word(U32.or(U32.or(U32.shln(Vl.NodeKind.code(Vl.NodeKind.closure{}), 24n),
          U32.shln(Vl.NodeFlag.value(), 16n)), U32{Sd.Word.cat(16n, 16n, lo16, Word.zero(16n))}))),
      Lo.Lower.w64(24))
    == Lo.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{})) : Word(64n)}:
  +b0 = Sd.Word.low(8n, 8n, lo16)
  +b1 = Sd.Word.high(8n, 8n, lo16)
  +c_b2 = Sd.Word.low(8n, 24n, LP.LP.u32_word(2))
  +c_b3 = Sd.Word.low(8n, 24n, LP.LP.u32_word(1))
  +c_hi16 = Sd.Word.cat(8n, 8n, c_b2, c_b3)
  +hcat_lo = Equal.sym(Word(16n), Sd.Word.cat(8n, 8n, b0, b1), lo16, Bp.BirP.word_cat_low_high(8n, 8n, lo16))
  +hor = Equal.trans(Word(32n),
    Word.or(32n, Sd.Word.cat(16n, 16n, Word.zero(16n), c_hi16), Sd.Word.cat(16n, 16n, lo16, Word.zero(16n))),
    Sd.Word.cat(16n, 16n, Word.or(16n, Word.zero(16n), lo16), Word.or(16n, c_hi16, Word.zero(16n))),
    Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, c_b2, c_b3))),
    BSp.word_or_cat(16n, 16n, Word.zero(16n), c_hi16, lo16, Word.zero(16n)),
    Equal.trans(Word(32n),
      Sd.Word.cat(16n, 16n, Word.or(16n, Word.zero(16n), lo16), Word.or(16n, c_hi16, Word.zero(16n))),
      Sd.Word.cat(16n, 16n, Sd.Word.cat(8n, 8n, b0, b1), c_hi16),
      Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, c_b2, c_b3))),
      (%Equal.sym(Word(16n), Word.or(16n, Word.zero(16n), lo16), lo16, Vp.VP.or_zero_l(16n, lo16)) :
        {Sd.Word.cat(16n, 16n, _, Word.or(16n, c_hi16, Word.zero(16n))) == Sd.Word.cat(16n, 16n, Sd.Word.cat(8n, 8n, b0, b1), c_hi16) : Word(32n)};
       %Equal.sym(Word(16n), Word.or(16n, c_hi16, Word.zero(16n)), c_hi16, LP.LP.word_or_zero_r(16n, c_hi16)) :
        {Sd.Word.cat(16n, 16n, lo16, _) == Sd.Word.cat(16n, 16n, Sd.Word.cat(8n, 8n, b0, b1), c_hi16) : Word(32n)};
       Equal.cong(Word(16n), Word(32n), w => Sd.Word.cat(16n, 16n, w, c_hi16), lo16, Sd.Word.cat(8n, 8n, b0, b1), hcat_lo)),
      BSp.cat16_to_8_24(b0, b1, c_b2, c_b3)))
  Equal.trans(Word(64n),
    Sm.Sem.shr_n(24n, Sd.Word.pad(32n, 32n, Word.or(32n, Sd.Word.cat(16n, 16n, Word.zero(16n), c_hi16), Sd.Word.cat(16n, 16n, lo16, Word.zero(16n))))),
    Sm.Sem.shr_n(24n, Sd.Word.pad(32n, 32n, Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, c_b2, c_b3))))),
    Lo.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{})),
    Equal.cong(Word(32n), Word(64n), w => Sm.Sem.shr_n(24n, Sd.Word.pad(32n, 32n, w)),
      Word.or(32n, Sd.Word.cat(16n, 16n, Word.zero(16n), c_hi16), Sd.Word.cat(16n, 16n, lo16, Word.zero(16n))),
      Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, c_b2, c_b3))), hor),
    BSp.shr24_bytes(b0, b1, c_b2, c_b3))

def BSp.closure_header_kind(rc: U32, arity: U32,
  har: {Sd.Word.high(16n, 16n, LP.LP.u32_word(arity)) == Word.zero(16n) : Word(16n)}
) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.shr_u{},
      Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Vl.Node.header(rc, Vl.NodeKind.closure{}, Vl.NodeFlag.value(), arity))),
      Lo.Lower.w64(24))
    == Lo.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{})) : Word(64n)}:
  match rc arity:
    case U32{rw} U32{+aw}:
      +lo16 = Sd.Word.low(16n, 16n, aw)
      +haw = Equal.trans(Word(32n), aw, Sd.Word.cat(16n, 16n, lo16, Sd.Word.high(16n, 16n, aw)),
        Sd.Word.cat(16n, 16n, lo16, Word.zero(16n)),
        Equal.sym(Word(32n), Sd.Word.cat(16n, 16n, lo16, Sd.Word.high(16n, 16n, aw)), aw, Bp.BirP.word_cat_low_high(16n, 16n, aw)),
        Equal.cong(Word(16n), Word(32n), h => Sd.Word.cat(16n, 16n, lo16, h), Sd.Word.high(16n, 16n, aw), Word.zero(16n), har))
      +lo_u32 = U32.or(U32.or(U32.shln(Vl.NodeKind.code(Vl.NodeKind.closure{}), 24n), U32.shln(Vl.NodeFlag.value(), 16n)), U32{aw})
      Equal.trans(Word(64n),
        Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Sd.Word.cat(32n, 32n, LP.LP.u32_word(lo_u32), rw))), Lo.Lower.w64(24)),
        Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sd.Word.pad(32n, 32n, LP.LP.u32_word(lo_u32)), Lo.Lower.w64(24)),
        Lo.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{})),
        Equal.cong(Word(32n), Word(64n), w => Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sd.Word.pad(32n, 32n, w), Lo.Lower.w64(24)),
          Sd.Word.low(32n, 32n, Sd.Word.cat(32n, 32n, LP.LP.u32_word(lo_u32), rw)), LP.LP.u32_word(lo_u32),
          LP.LP.low_cat(32n, 32n, LP.LP.u32_word(lo_u32), rw)),
        Equal.trans(Word(64n),
          Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sd.Word.pad(32n, 32n, LP.LP.u32_word(lo_u32)), Lo.Lower.w64(24)),
          Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sd.Word.pad(32n, 32n,
            LP.LP.u32_word(U32.or(U32.or(U32.shln(Vl.NodeKind.code(Vl.NodeKind.closure{}), 24n), U32.shln(Vl.NodeFlag.value(), 16n)),
              U32{Sd.Word.cat(16n, 16n, lo16, Word.zero(16n))}))), Lo.Lower.w64(24)),
          Lo.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{})),
          Equal.cong(Word(32n), Word(64n),
            w => Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sd.Word.pad(32n, 32n,
              LP.LP.u32_word(U32.or(U32.or(U32.shln(Vl.NodeKind.code(Vl.NodeKind.closure{}), 24n), U32.shln(Vl.NodeFlag.value(), 16n)), U32{w}))),
              Lo.Lower.w64(24)),
            aw, Sd.Word.cat(16n, 16n, lo16, Word.zero(16n)), haw),
          BSp.closure_header_kind.lo(lo16)))

# Same `tup_header_kind_zero` for proving `emit_open_app` halts 2 on any `Tup` node!
def BSp.tup_header_kind_zero(q: Bk.Quan, rc: U32) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.shr_u{},
      Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2))),
      Lo.Lower.w64(24))
    == Word.zero(64n) : Word(64n)}:
  match q rc:
    case Bk.Quan.Q0{} U32{rw}:
      +lo = U32.or(U32.or(U32.shln(Vl.NodeKind.code(Vl.NodeKind.tup{}), 24n), U32.shln(LP.LP.tup_flags(Bk.Quan.Q0{}), 16n)), 2)
      Equal.cong(Word(32n), Word(64n), w => Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sd.Word.pad(32n, 32n, w), Lo.Lower.w64(24)),
        Sd.Word.low(32n, 32n, Sd.Word.cat(32n, 32n, LP.LP.u32_word(lo), rw)), LP.LP.u32_word(lo),
        LP.LP.low_cat(32n, 32n, LP.LP.u32_word(lo), rw))
    case Bk.Quan.Q1{} U32{rw}:
      +lo = U32.or(U32.or(U32.shln(Vl.NodeKind.code(Vl.NodeKind.tup{}), 24n), U32.shln(LP.LP.tup_flags(Bk.Quan.Q1{}), 16n)), 2)
      Equal.cong(Word(32n), Word(64n), w => Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sd.Word.pad(32n, 32n, w), Lo.Lower.w64(24)),
        Sd.Word.low(32n, 32n, Sd.Word.cat(32n, 32n, LP.LP.u32_word(lo), rw)), LP.LP.u32_word(lo),
        LP.LP.low_cat(32n, 32n, LP.LP.u32_word(lo), rw))
    case Bk.Quan.Q2{} U32{rw}:
      +lo = U32.or(U32.or(U32.shln(Vl.NodeKind.code(Vl.NodeKind.tup{}), 24n), U32.shln(LP.LP.tup_flags(Bk.Quan.Q2{}), 16n)), 2)
      Equal.cong(Word(32n), Word(64n), w => Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sd.Word.pad(32n, 32n, w), Lo.Lower.w64(24)),
        Sd.Word.low(32n, 32n, Sd.Word.cat(32n, 32n, LP.LP.u32_word(lo), rw)), LP.LP.u32_word(lo),
        LP.LP.low_cat(32n, 32n, LP.LP.u32_word(lo), rw))

# --- 2.3 Closure Representation Relations (`BSp.ClosEnvMem`, `BSp.ClosRel`, `BSp.ValRel`) ---

def BSp.ClosEnvMem(+mem: List<&2, Word(8n)>, +p: Word(64n), +off: U32, vals: List<&2, Word(64n)>) -> Data:
  match vals:
    case Nil{}: Unit
    case Con{v, rest}:
      LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(p, off)) == v : Word(64n)},
                 BSp.ClosEnvMem(mem, p, U32.add(off, 8), rest))

def BSp.ValListRel(+labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, vs: List<&2, Word(64n)>, ts: List<&2, Bk.Term>) -> Data:
  match vs ts:
    case Nil{} Nil{}: Unit
    case Con{v, vr} Con{t, tr}:
      LP.LP.And2(LP.LP.ValRel(labs, mem, v, t), BSp.ValListRel(labs, mem, vr, tr))
    case _ _: Empty

# Closure heap-cell relation: `v64` is a non-null 8-byte aligned `NodeKind.closure`
# heap node `[hdr, w64(fn_idx), env_0, ..., env_{k-1}]` whose captured values match `env_terms`.
def BSp.ClosRel(
  +labs: List<&2, Lo.NameEntry>,
  +mem: List<&2, Word(8n)>,
  +v64: Word(64n),
  +fn_idx: U32,
  +env_vals: List<&2, Word(64n)>,
  +env_terms: List<&2, Bk.Term>
) -> Data:
  +arity = U32.add(1, U32.from_nat(List.length(&2, Word(64n), env_vals)))
  LP.LP.Exists2(U32, rc =>
    LP.LP.And2({Nat.is_lt(0n, U32.to_nat(rc)) == True{} : Bool},
    LP.LP.And2({Sd.Word.high(16n, 16n, LP.LP.u32_word(arity)) == Word.zero(16n) : Word(16n)},
    LP.LP.And2({Sd.Word.low(3n, 61n, v64) == Word.zero(3n) : Word(3n)},
    LP.LP.And2({Sd.Word.is_zero(64n, v64) == False{} : Bool},
    LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 0)) == Vl.Node.header(rc, Vl.NodeKind.closure{}, Vl.NodeFlag.value(), arity) : Word(64n)},
    LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8)) == Lo.Lower.w64(fn_idx) : Word(64n)},
    LP.LP.And2(BSp.ClosEnvMem(mem, v64, 16, env_vals),
               BSp.ValListRel(labs, mem, env_vals, env_terms)))))))))

# Extended value relation `BSp.ValRel` extending `LP.ValRel` (`Lab`, `Rfl`, `Tup`)
# to lifted closure heap cells representing Bend2 `Bk.Term.Lam{p_q, body}` values!
def BSp.ValRel(+labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, +v64: Word(64n), t: Bk.Term) -> Data:
  match t:
    case Bk.Term.Lab{k}:
      LP.LP.ValRel(labs, mem, v64, Bk.Term.Lab{k})
    case Bk.Term.Rfl{}:
      LP.LP.ValRel(labs, mem, v64, Bk.Term.Rfl{})
    case Bk.Term.Tup{q, a, b}:
      LP.LP.Exists2(U32, rc =>
        LP.LP.And2({Nat.is_lt(0n, U32.to_nat(rc)) == True{} : Bool},
        LP.LP.And2({Sd.Word.low(3n, 61n, v64) == Word.zero(3n) : Word(3n)},
        LP.LP.And2({Sd.Word.is_zero(64n, v64) == False{} : Bool},
        LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 0)) == Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2) : Word(64n)},
        LP.LP.And2(BSp.ValRel(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8)), a),
                   BSp.ValRel(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 16)), b)))))))
    case Bk.Term.Lam{_, body_closed}:
      LP.LP.Exists2(U32, fn_idx =>
      LP.LP.Exists2(List<&2, Word(64n)>, env_vals =>
      LP.LP.Exists2(List<&2, Bk.Term>, env_terms =>
      LP.LP.Exists2(Bk.Term, body_open =>
        LP.LP.And2({body_closed == El.Term.subst(body_open, env_terms, 1n) : Bk.Term},
                   BSp.ClosRel(labs, mem, v64, fn_idx, env_vals, env_terms))))))
    case _:
      Empty

def BSp.val_rel_from_lp(+labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, t: Bk.Term, +v64: Word(64n),
  rel: LP.LP.ValRel(labs, mem, v64, t)) -> BSp.ValRel(labs, mem, v64, t):
  match t:
    case Bk.Term.Lab{_}: rel
    case Bk.Term.Rfl{}: rel
    case Bk.Term.Tup{_, +a, +b}:
      (rc, (hrc, (hal, (hnn, (hhdr, (ra, rb)))))) = rel
      (rc, (hrc, (hal, (hnn, (hhdr,
        (BSp.val_rel_from_lp(labs, mem, a, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8)), ra),
         BSp.val_rel_from_lp(labs, mem, b, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 16)), rb)))))))
    case Bk.Term.Var{_}: rel
    case Bk.Term.Ref{_}: rel
    case Bk.Term.Ann{_, _}: rel
    case Bk.Term.Let{_, _, _}: rel
    case Bk.Term.Typ{_}: rel
    case Bk.Term.Min{_, _}: rel
    case Bk.Term.All{_, _, _}: rel
    case Bk.Term.Lam{_, _}: Empty.absurd(BSp.ValRel(labs, mem, v64, t), rel)
    case Bk.Term.App{_, _, _}: rel
    case Bk.Term.Sig{_, _, _}: rel
    case Bk.Term.Prj{_}: rel
    case Bk.Term.Enu{_}: rel
    case Bk.Term.Mat{_, _, _}: rel
    case Bk.Term.Efq{}: rel
    case Bk.Term.Eql{_, _, _}: rel
    case Bk.Term.Rwt{_, _, _}: rel

# Every term represented by `BSp.ValRel` (including closures!) is a Bend2 Eval value!
def BSp.val_rel_is_val(+ds: List<&2, Bk.Def>, +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>,
  t: Bk.Term, +v64: Word(64n), rel: BSp.ValRel(labs, mem, v64, t)) -> {El.Eval.vals(ds, t, False{}) == True{} : Bool}:
  match t:
    case Bk.Term.Lab{_}: {==}
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Lam{_, _}: {==}
    case Bk.Term.Tup{q, a, b}:
      (_, (_, (_, (_, (_, (ra, rb)))))) = rel
      +ha = BSp.val_rel_is_val(ds, labs, mem, a, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8)), ra)
      +hb = BSp.val_rel_is_val(ds, labs, mem, b, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 16)), rb)
      %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, ha) :
        {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), _), El.Eval.vals(ds, b, False{})) == True{} : Bool}
      %Equal.sym(Bool, El.Eval.vals(ds, b, False{}), True{}, hb) :
        {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), True{}), _) == True{} : Bool}
      %Equal.sym(Bool, Bool.or(Bool.not(El.Quan.live(q)), True{}), True{}, LP.LP.bool_or_t(Bool.not(El.Quan.live(q)))) :
        {Bool.and(_, True{}) == True{} : Bool}
      {==}
    case Bk.Term.Var{i}: Empty.absurd({El.Eval.vals(ds, Bk.Term.Var{i}, False{}) == True{} : Bool}, rel)
    case Bk.Term.Ref{k}: Empty.absurd({El.Eval.vals(ds, Bk.Term.Ref{k}, False{}) == True{} : Bool}, rel)
    case Bk.Term.Ann{x, T}: Empty.absurd({El.Eval.vals(ds, Bk.Term.Ann{x, T}, False{}) == True{} : Bool}, rel)
    case Bk.Term.Let{q, v, f}: Empty.absurd({El.Eval.vals(ds, Bk.Term.Let{q, v, f}, False{}) == True{} : Bool}, rel)
    case Bk.Term.Typ{q}: Empty.absurd({El.Eval.vals(ds, Bk.Term.Typ{q}, False{}) == True{} : Bool}, rel)
    case Bk.Term.Min{a, b}: Empty.absurd({El.Eval.vals(ds, Bk.Term.Min{a, b}, False{}) == True{} : Bool}, rel)
    case Bk.Term.All{q, A, B}: Empty.absurd({El.Eval.vals(ds, Bk.Term.All{q, A, B}, False{}) == True{} : Bool}, rel)
    case Bk.Term.App{q, f, x}: Empty.absurd({El.Eval.vals(ds, Bk.Term.App{q, f, x}, False{}) == True{} : Bool}, rel)
    case Bk.Term.Sig{q, A, B}: Empty.absurd({El.Eval.vals(ds, Bk.Term.Sig{q, A, B}, False{}) == True{} : Bool}, rel)
    case Bk.Term.Prj{h}: Empty.absurd({El.Eval.vals(ds, Bk.Term.Prj{h}, False{}) == True{} : Bool}, rel)
    case Bk.Term.Enu{ks}: Empty.absurd({El.Eval.vals(ds, Bk.Term.Enu{ks}, False{}) == True{} : Bool}, rel)
    case Bk.Term.Mat{k, h, m}: Empty.absurd({El.Eval.vals(ds, Bk.Term.Mat{k, h, m}, False{}) == True{} : Bool}, rel)
    case Bk.Term.Efq{}: Empty.absurd({El.Eval.vals(ds, Bk.Term.Efq{}, False{}) == True{} : Bool}, rel)
    case Bk.Term.Eql{a, b, T}: Empty.absurd({El.Eval.vals(ds, Bk.Term.Eql{a, b, T}, False{}) == True{} : Bool}, rel)
    case Bk.Term.Rwt{e, P, f}: Empty.absurd({El.Eval.vals(ds, Bk.Term.Rwt{e, P, f}, False{}) == True{} : Bool}, rel)

# --- 2.4 `Lower.store_env.go` & `Lower.emit_closure_alloc` Soundness ---

def BSp.env_offs_ok(n: Nat, +off: U32) -> Bool:
  match n:
    case 0n: True{}
    case 1n+m:
      Nat.is_eq(U32.to_nat(U32.add(off, 8)), Nat.add(U32.to_nat(off), 8n)) && BSp.env_offs_ok(m, U32.add(off, 8))

def BSp.store_env_sound.cons(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +dst: Nat, +r: Nat, +rest: List<&2, Nat>, +off: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p: Word(64n),
  +hdst: {Sm.Sem.reg_get(regs, dst) == p : Word(64n)},
  +hoff: {U32.to_nat(U32.add(off, 8)) == Nat.add(U32.to_nat(off), 8n) : Nat},
  rec: LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.And2(BSp.ExecTo(~on_call, Lo.Lower.store_env.go(dst, rest, U32.add(off, 8)),
                 regs, Sm.Sem.store64(mem, Sm.Sem.addr32(p, off), Sm.Sem.reg_get(regs, r)), Sm.Bir.Step.cont{regs, mem2}),
    LP.LP.And2(BSp.MemAgreeBelow(mem2, Sm.Sem.store64(mem, Sm.Sem.addr32(p, off), Sm.Sem.reg_get(regs, r)), Sm.Sem.addr32(p, U32.add(off, 8))),
               BSp.ClosEnvMem(mem2, p, U32.add(off, 8), BSp.read_regs(regs, rest)))))
) ->
  LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.And2(BSp.ExecTo(~on_call, Lo.Lower.store_env.go(dst, Con{r, rest}, off), regs, mem, Sm.Bir.Step.cont{regs, mem2}),
    LP.LP.And2(BSp.MemAgreeBelow(mem2, mem, Sm.Sem.addr32(p, off)),
               BSp.ClosEnvMem(mem2, p, off, BSp.read_regs(regs, Con{r, rest}))))):
  (+mem2, (e2, (+hag2, hcm2))) = rec
  +vr = Sm.Sem.reg_get(regs, r)
  +mem1 = Sm.Sem.store64(mem, Sm.Sem.addr32(p, off), vr)
  +e1_raw = BSp.exec_to_store64(~on_call, Ir.Bir.Expr.get{dst}, off, Ir.Bir.Expr.get{r}, regs, mem)
  +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, p))
  +ha_step = Equal.trans(Nat, Sm.Sem.addr32(p, U32.add(off, 8)),
    Nat.add(p0, Nat.add(U32.to_nat(off), 8n)), Nat.add(Sm.Sem.addr32(p, off), 8n),
    Equal.cong(Nat, Nat, x => Nat.add(p0, x), U32.to_nat(U32.add(off, 8)), Nat.add(U32.to_nat(off), 8n), hoff),
    Equal.sym(Nat, Nat.add(Sm.Sem.addr32(p, off), 8n), Nat.add(p0, Nat.add(U32.to_nat(off), 8n)),
      BSp.nat_add_assoc(p0, U32.to_nat(off), 8n)))
  +hle_8 = {(%Equal.sym(Nat, Sm.Sem.addr32(p, U32.add(off, 8)), Nat.add(Sm.Sem.addr32(p, off), 8n), ha_step) :
    {Nat.is_lt(Nat.add(Sm.Sem.addr32(p, off), 8n), 1n+_) == True{} : Bool};
    Bp.BirP.lt_succ_self(Nat.add(Sm.Sem.addr32(p, off), 8n))) :
    {Nat.is_lt(Nat.add(Sm.Sem.addr32(p, off), 8n), 1n+Sm.Sem.addr32(p, U32.add(off, 8))) == True{} : Bool}}
  +hld_off = Equal.trans(Word(64n),
    Sm.Sem.load64(mem2, Sm.Sem.addr32(p, off)), Sm.Sem.load64(mem1, Sm.Sem.addr32(p, off)), vr,
    BSp.load_le_agree_below(8n, mem2, mem1, Sm.Sem.addr32(p, off), Sm.Sem.addr32(p, U32.add(off, 8)), hag2, hle_8),
    Bp.BirP.load64_store64_same(mem, Sm.Sem.addr32(p, off), vr))
  +hle_off = {(%Equal.sym(Nat, Sm.Sem.addr32(p, U32.add(off, 8)), Nat.add(Sm.Sem.addr32(p, off), 8n), ha_step) :
    {Nat.is_lt(Sm.Sem.addr32(p, off), 1n+_) == True{} : Bool};
    BSp.nat_lt_add_r(Sm.Sem.addr32(p, off), 1n+Sm.Sem.addr32(p, off), 8n, Bp.BirP.lt_succ_self(Sm.Sem.addr32(p, off)))) :
    {Nat.is_lt(Sm.Sem.addr32(p, off), 1n+Sm.Sem.addr32(p, U32.add(off, 8))) == True{} : Bool}}
  +hag_all = BSp.mem_agree_below_trans(mem2, mem1, mem, Sm.Sem.addr32(p, off),
    BSp.mem_agree_below_weaken(mem2, mem1, Sm.Sem.addr32(p, off), Sm.Sem.addr32(p, U32.add(off, 8)), hle_off, hag2),
    BSp.store_le_agree_below(8n, mem, Sm.Sem.addr32(p, off), vr))
  +eseq = BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, off, Ir.Bir.Expr.get{r}},
    Lo.Lower.store_env.go(dst, rest, U32.add(off, 8)),
    regs, mem, regs, mem1, Sm.Bir.Step.cont{regs, mem2}, {==},
    (%hdst :
      BSp.ExecTo(~on_call, Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, off, Ir.Bir.Expr.get{r}}, regs, mem,
        Sm.Bir.Step.cont{regs, Sm.Sem.store64(mem, Sm.Sem.addr32(_, off), vr)}); e1_raw),
    e2)
  (mem2, (eseq, (hag_all, (hld_off, hcm2))))

def BSp.store_env_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +dst: Nat, rs: List<&2, Nat>, +off: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p: Word(64n),
  +hdst: {Sm.Sem.reg_get(regs, dst) == p : Word(64n)},
  +hoffs: {BSp.env_offs_ok(List.length(&2, Nat, rs), off) == True{} : Bool}
) ->
  LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.And2(BSp.ExecTo(~on_call, Lo.Lower.store_env.go(dst, rs, off), regs, mem, Sm.Bir.Step.cont{regs, mem2}),
    LP.LP.And2(BSp.MemAgreeBelow(mem2, mem, Sm.Sem.addr32(p, off)),
               BSp.ClosEnvMem(mem2, p, off, BSp.read_regs(regs, rs))))):
  match rs:
    case Nil{}:
      (mem, (BSp.exec_to_nop(~on_call, regs, mem), (BSp.mem_agree_below_refl(mem, Sm.Sem.addr32(p, off)), Unit{})))
    case Con{+r, +rest}:
      +h1 = BSp.nat_eq_implies(U32.to_nat(U32.add(off, 8)), Nat.add(U32.to_nat(off), 8n),
        LP.LP.bool_and_eq_true_l(Nat.is_eq(U32.to_nat(U32.add(off, 8)), Nat.add(U32.to_nat(off), 8n)),
          BSp.env_offs_ok(List.length(&2, Nat, rest), U32.add(off, 8)), hoffs))
      +h2 = LP.LP.bool_and_eq_true_r(Nat.is_eq(U32.to_nat(U32.add(off, 8)), Nat.add(U32.to_nat(off), 8n)),
        BSp.env_offs_ok(List.length(&2, Nat, rest), U32.add(off, 8)), hoffs)
      +mem1 = Sm.Sem.store64(mem, Sm.Sem.addr32(p, off), Sm.Sem.reg_get(regs, r))
      BSp.store_env_sound.cons(~on_call, dst, r, rest, off, regs, mem, p, hdst, h1,
        BSp.store_env_sound(~on_call, dst, rest, U32.add(off, 8), regs, mem1, p, hdst, h2))

def BSp.emit_closure_alloc_sound.of(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fn_idx: U32, +env_regs: List<&2, Nat>, +dst: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p: Word(64n), +mem1: List<&2, Word(8n)>,
  halloc: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(U32.add(1, U32.from_nat(List.length(&2, Nat, env_regs))))], mem) == Sm.Bir.Step.ret{p, mem1} : Sm.Bir.Step},
  hnn: {Sd.Word.is_zero(64n, p) == False{} : Bool},
  +hlt_env: {BSp.all_lt(env_regs, dst) == True{} : Bool},
  st_res: LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.ExecTo(~on_call, Lo.Lower.store_env.go(dst, env_regs, 16),
                 Sm.Sem.reg_set(regs, dst, p),
                 Sm.Sem.store64(Sm.Sem.store64(mem1, Sm.Sem.addr32(p, 0),
                   Vl.Node.header(1, Vl.NodeKind.closure{}, Vl.NodeFlag.value(), U32.add(1, U32.from_nat(List.length(&2, Nat, env_regs))))),
                   Sm.Sem.addr32(p, 8), Lo.Lower.w64(fn_idx)),
                 Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, p), mem_f}),
    LP.LP.And2(BSp.MemAgreeBelow(mem_f,
                 Sm.Sem.store64(Sm.Sem.store64(mem1, Sm.Sem.addr32(p, 0),
                   Vl.Node.header(1, Vl.NodeKind.closure{}, Vl.NodeFlag.value(), U32.add(1, U32.from_nat(List.length(&2, Nat, env_regs))))),
                   Sm.Sem.addr32(p, 8), Lo.Lower.w64(fn_idx)),
                 Sm.Sem.addr32(p, 16)),
               BSp.ClosEnvMem(mem_f, p, 16, BSp.read_regs(Sm.Sem.reg_set(regs, dst, p), env_regs)))))
) ->
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.ExecTo(~on_call, LP.LP.lower_out_stmt(Lo.Lower.emit_closure_alloc(fn_idx, env_regs, dst)),
                 regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, p), mem_f}),
    LP.LP.And2(BSp.MemAgreeBelow(mem_f, mem1, Sm.Sem.addr32(p, 0)),
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 0)) == Vl.Node.header(1, Vl.NodeKind.closure{}, Vl.NodeFlag.value(), U32.add(1, U32.from_nat(List.length(&2, Nat, env_regs)))) : Word(64n)},
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 8)) == Lo.Lower.w64(fn_idx) : Word(64n)},
               BSp.ClosEnvMem(mem_f, p, 16, BSp.read_regs(regs, env_regs))))))):
  (+mem_f, (e_env, (+hag_f, hcm_f))) = st_res
  +arity = U32.add(1, U32.from_nat(List.length(&2, Nat, env_regs)))
  +hdr = Vl.Node.header(1, Vl.NodeKind.closure{}, Vl.NodeFlag.value(), arity)
  +regs1 = Sm.Sem.reg_set(regs, dst, p)
  +m2 = Sm.Sem.store64(mem1, Sm.Sem.addr32(p, 0), hdr)
  +m3 = Sm.Sem.store64(m2, Sm.Sem.addr32(p, 8), Lo.Lower.w64(fn_idx))
  +hdst = Bp.BirP.reg_get_set_same(regs, dst, p)
  +s0 = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}} : Ir.Bir.Stmt}
  +s8 = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.const64{Lo.Lower.w64(fn_idx)}} : Ir.Bir.Stmt}
  +s_env = Lo.Lower.store_env.go(dst, env_regs, 16)
  +e0 = BSp.exec_to_store64(~on_call, Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}, regs1, mem1)
  +e8 = BSp.exec_to_store64(~on_call, Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.const64{Lo.Lower.w64(fn_idx)}, regs1, m2)
  +e8_env = BSp.exec_to_seq(~on_call, s8, s_env, regs1, m2, regs1, m3, Sm.Bir.Step.cont{regs1, mem_f}, {==},
    (%hdst :
      BSp.ExecTo(~on_call, s8, regs1, m2, Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m2, Sm.Sem.addr32(_, 8), Lo.Lower.w64(fn_idx))}); e8),
    e_env)
  +e_body = BSp.exec_to_seq(~on_call, s0, Ir.Bir.Stmt.seq{s8, s_env}, regs1, mem1, regs1, m2, Sm.Bir.Step.cont{regs1, mem_f}, {==},
    (%hdst :
      BSp.ExecTo(~on_call, s0, regs1, mem1, Sm.Bir.Step.cont{regs1, Sm.Sem.store64(mem1, Sm.Sem.addr32(_, 0), hdr)}); e0),
    e8_env)
  +hcond = Equal.trans(Bool,
    Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs1, dst)))),
    Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, p))), False{},
    Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))), Sm.Sem.reg_get(regs1, dst), p, hdst),
    Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(b)), Sd.Word.is_zero(64n, p), False{}, hnn))
  +e_if = BSp.exec_to_if_false(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1},
    Ir.Bir.Stmt.seq{s0, Ir.Bir.Stmt.seq{s8, s_env}}, regs1, mem1, Sm.Bir.Step.cont{regs1, mem_f}, hcond, e_body)
  +e_all = BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(arity)}], dst},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.seq{s0, Ir.Bir.Stmt.seq{s8, s_env}}},
    regs, mem, regs1, mem1, Sm.Bir.Step.cont{regs1, mem_f}, {==},
    BSp.exec_to_call_ret(~on_call, Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(arity)}], dst, regs, mem, p, mem1, halloc),
    e_if)
  +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, p))
  +ha0 = LP.LP.addr32_zero(p)
  +hle_0_16 = {(%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) : {Nat.is_lt(Nat.add(_, 8n), 1n+Nat.add(p0, 16n)) == True{} : Bool}; LP.LP.nat_lt_8_17(p0)) :
    {Nat.is_lt(Nat.add(Sm.Sem.addr32(p, 0), 8n), 1n+Sm.Sem.addr32(p, 16)) == True{} : Bool}}
  +hle_8_16 = LP.LP.nat_lt_8_16(p0)
  +hld0 = Equal.trans(Word(64n), Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 0)), Sm.Sem.load64(m3, Sm.Sem.addr32(p, 0)), hdr,
    BSp.load_le_agree_below(8n, mem_f, m3, Sm.Sem.addr32(p, 0), Sm.Sem.addr32(p, 16), hag_f, hle_0_16),
    Equal.trans(Word(64n), Sm.Sem.load64(m3, Sm.Sem.addr32(p, 0)), Sm.Sem.load64(m2, Sm.Sem.addr32(p, 0)), hdr,
      (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) : {Sm.Sem.load64(Sm.Sem.store64(m2, Nat.add(p0, 8n), Lo.Lower.w64(fn_idx)), _) == Sm.Sem.load64(m2, _) : Word(64n)};
       LP.LP.load64_store64_plus8(m2, p0, Lo.Lower.w64(fn_idx))),
      Bp.BirP.load64_store64_same(mem1, Sm.Sem.addr32(p, 0), hdr)))
  +hld8 = Equal.trans(Word(64n), Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 8)), Sm.Sem.load64(m3, Sm.Sem.addr32(p, 8)), Lo.Lower.w64(fn_idx),
    BSp.load_le_agree_below(8n, mem_f, m3, Sm.Sem.addr32(p, 8), Sm.Sem.addr32(p, 16), hag_f, hle_8_16),
    Bp.BirP.load64_store64_same(m2, Sm.Sem.addr32(p, 8), Lo.Lower.w64(fn_idx)))
  +hle_p0_16 = {(%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) : {Nat.is_lt(_, 1n+Nat.add(p0, 16n)) == True{} : Bool};
    BSp.nat_lt_add_r(p0, 1n+p0, 16n, Bp.BirP.lt_succ_self(p0))) :
    {Nat.is_lt(Sm.Sem.addr32(p, 0), 1n+Sm.Sem.addr32(p, 16)) == True{} : Bool}}
  +hle_p0_8 = {(%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) : {Nat.is_lt(_, 1n+Nat.add(p0, 8n)) == True{} : Bool};
    BSp.nat_lt_add_r(p0, 1n+p0, 8n, Bp.BirP.lt_succ_self(p0))) :
    {Nat.is_lt(Sm.Sem.addr32(p, 0), 1n+Sm.Sem.addr32(p, 8)) == True{} : Bool}}
  +hag_all = BSp.mem_agree_below_trans(mem_f, m3, mem1, Sm.Sem.addr32(p, 0),
    BSp.mem_agree_below_weaken(mem_f, m3, Sm.Sem.addr32(p, 0), Sm.Sem.addr32(p, 16), hle_p0_16, hag_f),
    BSp.mem_agree_below_trans(m3, m2, mem1, Sm.Sem.addr32(p, 0),
      BSp.mem_agree_below_weaken(m3, m2, Sm.Sem.addr32(p, 0), Sm.Sem.addr32(p, 8), hle_p0_8,
        BSp.store_le_agree_below(8n, m2, Sm.Sem.addr32(p, 8), Lo.Lower.w64(fn_idx))),
      BSp.store_le_agree_below(8n, mem1, Sm.Sem.addr32(p, 0), hdr)))
  (mem_f, (e_all, (hag_all, (hld0, (hld8,
    (%BSp.read_regs_set_lt(env_regs, regs, dst, p, hlt_env) : BSp.ClosEnvMem(mem_f, p, 16, _); hcm_f))))))

# `Lower.emit_closure_alloc` allocates a valid `NodeKind.closure` cell `[hdr, fn_idx, env_0, ...]`!
def BSp.emit_closure_alloc_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fn_idx: U32, +env_regs: List<&2, Nat>, +dst: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p: Word(64n), +mem1: List<&2, Word(8n)>,
  halloc: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(U32.add(1, U32.from_nat(List.length(&2, Nat, env_regs))))], mem) == Sm.Bir.Step.ret{p, mem1} : Sm.Bir.Step},
  hnn: {Sd.Word.is_zero(64n, p) == False{} : Bool},
  hlt_env: {BSp.all_lt(env_regs, dst) == True{} : Bool},
  hoffs: {BSp.env_offs_ok(List.length(&2, Nat, env_regs), 16) == True{} : Bool}
) ->
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.ExecTo(~on_call, LP.LP.lower_out_stmt(Lo.Lower.emit_closure_alloc(fn_idx, env_regs, dst)),
                 regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, p), mem_f}),
    LP.LP.And2(BSp.MemAgreeBelow(mem_f, mem1, Sm.Sem.addr32(p, 0)),
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 0)) == Vl.Node.header(1, Vl.NodeKind.closure{}, Vl.NodeFlag.value(), U32.add(1, U32.from_nat(List.length(&2, Nat, env_regs)))) : Word(64n)},
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 8)) == Lo.Lower.w64(fn_idx) : Word(64n)},
               BSp.ClosEnvMem(mem_f, p, 16, BSp.read_regs(regs, env_regs))))))):
  +arity = U32.add(1, U32.from_nat(List.length(&2, Nat, env_regs)))
  +hdr = Vl.Node.header(1, Vl.NodeKind.closure{}, Vl.NodeFlag.value(), arity)
  +regs1 = Sm.Sem.reg_set(regs, dst, p)
  +m3 = Sm.Sem.store64(Sm.Sem.store64(mem1, Sm.Sem.addr32(p, 0), hdr), Sm.Sem.addr32(p, 8), Lo.Lower.w64(fn_idx))
  BSp.emit_closure_alloc_sound.of(~on_call, fn_idx, env_regs, dst, regs, mem, p, mem1, halloc, hnn, hlt_env,
    BSp.store_env_sound(~on_call, dst, env_regs, 16, regs1, m3, p, Bp.BirP.reg_get_set_same(regs, dst, p), hoffs))

# `Lower.emit_closure_alloc` halts with status 1 on OOM (`rt_alloc` returns 0)!
def BSp.emit_closure_alloc_oom(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fn_idx: U32, +env_regs: List<&2, Nat>, +dst: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +mem1: List<&2, Word(8n)>,
  halloc: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(U32.add(1, U32.from_nat(List.length(&2, Nat, env_regs))))], mem) == Sm.Bir.Step.ret{Word.zero(64n), mem1} : Sm.Bir.Step}
) -> BSp.ExecTo(~on_call, LP.LP.lower_out_stmt(Lo.Lower.emit_closure_alloc(fn_idx, env_regs, dst)),
       regs, mem, Sm.Bir.Step.halt{1, mem1}):
  +arity = U32.add(1, U32.from_nat(List.length(&2, Nat, env_regs)))
  +hdr = Vl.Node.header(1, Vl.NodeKind.closure{}, Vl.NodeFlag.value(), arity)
  +regs1 = Sm.Sem.reg_set(regs, dst, Word.zero(64n))
  +body = Ir.Bir.do([
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}},
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.const64{Lo.Lower.w64(fn_idx)}},
    Lo.Lower.store_env.go(dst, env_regs, 16)
  ])
  +hcond = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
    Sm.Sem.reg_get(regs1, dst), Word.zero(64n), Bp.BirP.reg_get_set_same(regs, dst, Word.zero(64n)))
  BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(arity)}], dst},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, body},
    regs, mem, regs1, mem1, Sm.Bir.Step.halt{1, mem1}, {==},
    BSp.exec_to_call_ret(~on_call, Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(arity)}], dst, regs, mem, Word.zero(64n), mem1, halloc),
    BSp.exec_to_if_true(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, body,
      regs1, mem1, Sm.Bir.Step.halt{1, mem1}, hcond, BSp.exec_to_halt(~on_call, 1, regs1, mem1)))

# --- 2.5 `Lower.unpack_env.go` & `Lower.closure_to_unit` Soundness ---

def BSp.unpack_env_sound.cons(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +v0: Word(64n), +rest: List<&2, Word(64n)>, +reg: Nat, +off: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p: Word(64n),
  hp: {Sm.Sem.reg_get(regs, 0n) == p : Word(64n)},
  hld0: {Sm.Sem.load64(mem, Sm.Sem.addr32(p, off)) == v0 : Word(64n)},
  rec: LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.And2(BSp.ExecTo(~on_call, Lo.Lower.unpack_env.go(List.length(&2, Word(64n), rest), 1n+reg, U32.add(off, 8)),
                 Sm.Sem.reg_set(regs, reg, v0), mem, Sm.Bir.Step.cont{regs2, mem}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs2, Sm.Sem.reg_set(regs, reg, v0), 1n+reg),
               BSp.RegsHold(regs2, 1n+reg, rest))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.And2(BSp.ExecTo(~on_call, Lo.Lower.unpack_env.go(1n+List.length(&2, Word(64n), rest), reg, off),
                 regs, mem, Sm.Bir.Step.cont{regs2, mem}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs2, regs, reg),
               BSp.RegsHold(regs2, reg, Con{v0, rest})))):
  (+regs2, (e2, (hframe2, hhold2))) = rec
  (hf_reg, hf_below) = hframe2
  +regs1 = Sm.Sem.reg_set(regs, reg, v0)
  +hval = Equal.trans(Word(64n), Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, 0n), off)),
    Sm.Sem.load64(mem, Sm.Sem.addr32(p, off)), v0,
    Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, off)), Sm.Sem.reg_get(regs, 0n), p, hp), hld0)
  +e1_raw = BSp.exec_to_set(~on_call, reg, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{0n}, off}, regs, mem)
  +eseq = BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.set{reg, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{0n}, off}},
    Lo.Lower.unpack_env.go(List.length(&2, Word(64n), rest), 1n+reg, U32.add(off, 8)),
    regs, mem, regs1, mem, Sm.Bir.Step.cont{regs2, mem}, {==},
    (%hval :
      BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{reg, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{0n}, off}}, regs, mem,
        Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, reg, _), mem}); e1_raw),
    e2)
  +h0 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, reg), Sm.Sem.reg_get(regs1, reg), v0,
    hf_reg, Bp.BirP.reg_get_set_same(regs, reg, v0))
  +hframe = BSp.regs_agree_below_trans(regs2, regs1, regs, reg, hf_below,
    BSp.regs_agree_below_set_above(regs, reg, v0, reg, Bp.BirP.lt_succ_self(reg)))
  (regs2, (eseq, (hframe, (h0, hhold2))))

# `Lower.unpack_env.go` restores every captured value `env_0..env_{k-1}` into registers
# `reg .. reg + k - 1`, preserving all registers `< reg` (in particular `reg 0 = clos_ptr` & `reg 1 = arg`)!
def BSp.unpack_env_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  vals: List<&2, Word(64n)>, +reg: Nat, +off: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p: Word(64n),
  +hreg_pos: {Nat.is_lt(0n, reg) == True{} : Bool},
  +hp: {Sm.Sem.reg_get(regs, 0n) == p : Word(64n)},
  hcm: BSp.ClosEnvMem(mem, p, off, vals)
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.And2(BSp.ExecTo(~on_call, Lo.Lower.unpack_env.go(List.length(&2, Word(64n), vals), reg, off),
                 regs, mem, Sm.Bir.Step.cont{regs2, mem}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs2, regs, reg),
               BSp.RegsHold(regs2, reg, vals)))):
  match vals:
    case Nil{}:
      (regs, (BSp.exec_to_nop(~on_call, regs, mem), (BSp.regs_agree_below_refl(regs, reg), Unit{})))
    case Con{+v0, +rest}:
      (hld0, hrest) = hcm
      +regs1 = Sm.Sem.reg_set(regs, reg, v0)
      +hp1 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, 0n), Sm.Sem.reg_get(regs, 0n), p,
        Bp.BirP.reg_get_set_other(regs, reg, 0n, v0)(Bp.BirP.lt_ne(0n, reg, hreg_pos)), hp)
      BSp.unpack_env_sound.cons(~on_call, v0, rest, reg, off, regs, mem, p, hp, hld0,
        BSp.unpack_env_sound(~on_call, rest, 1n+reg, U32.add(off, 8), regs1, mem, p,
          Bp.BirP.lt_step(0n, reg, hreg_pos), hp1, hrest))

# Exact `Lower.closure_to_unit` shape: unpacks `env_0..env_{k-1}` into `2..2+k-1`,
# runs `body_s` under `env = Con{1n, unpack_regs.go(env_len, 2n)}`, and returns `out_r`!
def BSp.closure_to_unit_shape(
  +env_len: Nat, +body: Bk.Term, +sigs: List<&2, Lo.DefSig>, +labs: List<&2, Lo.NameEntry>,
  +id: U32, +bh: Word(64n), +orig: U32,
  +body_s: Ir.Bir.Stmt, +out_r: Nat, +nr: Nat, +ul: Bool,
  hterm: {Lo.Lower.term(body,
            Lo.LowerCtx{[], 0n, 2n+env_len, 3n+env_len, sigs, labs,
              Con{1n, Lo.Lower.unpack_regs.go(env_len, 2n)}, None{}, None{}},
            4n+env_len, False{}) == Lo.LowerOut{True{}, body_s, out_r, nr, ul} : Lo.LowerOut}
) ->
  {Lo.Lower.closure_to_unit(env_len, body, sigs, labs, id, bh, orig)
    == Some{Em.Emit.unit(id, bh, [],
         Ir.Bir.Func{2n, Nat.sub(nr, 2n),
           Ir.Bir.do([Lo.Lower.unpack_env.go(env_len, 2n, 16), body_s, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{out_r}}]), orig})} : Maybe<&2, BkEnd.CompiledUnit>}:
  Equal.cong(Lo.LowerOut, Maybe<&2, BkEnd.CompiledUnit>,
    out => Lo.Lower.closure_to_unit.fin(Lo.Lower.unpack_env.go(env_len, 2n, 16), id, bh, orig, out),
    Lo.Lower.term(body, Lo.LowerCtx{[], 0n, 2n+env_len, 3n+env_len, sigs, labs, Con{1n, Lo.Lower.unpack_regs.go(env_len, 2n)}, None{}, None{}}, 4n+env_len, False{}),
    Lo.LowerOut{True{}, body_s, out_r, nr, ul}, hterm)

# --- 2.6 `Lower.emit_open_app` (`Bir.Stmt.call_ref`) Simulates `El.Eval.redex` Beta Reduction ---

def BSp.ClosCallOutcome(
  +ds: List<&2, Bk.Def>, +labs: List<&2, Lo.NameEntry>,
  +red_t: Bk.Term, +st: Sm.Bir.Step
) -> Data:
  BSp.Or2<
    LP.LP.Exists2(Word(64n), v_out =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.Exists2(Nat, steps =>
    LP.LP.Exists2(Bk.Term, res_t =>
      LP.LP.And2({st == Sm.Bir.Step.ret{v_out, mem2} : Sm.Bir.Step},
      LP.LP.And2({El.Eval.steps(steps, ds, red_t) == Some{res_t} : Maybe<Bk.Term>},
                 BSp.ValRel(labs, mem2, v_out, res_t))))))),
    LP.LP.Exists2(U32, code =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
      {st == Sm.Bir.Step.halt{code, mem2} : Sm.Bir.Step}))>

def BSp.OpenAppOutcome(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: Word(64n) -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ds: List<&2, Bk.Def>, +labs: List<&2, Lo.NameEntry>,
  +stmt: Ir.Bir.Stmt, +dst: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +q: Bk.Quan, +clos_t: Bk.Term, +arg_t: Bk.Term
) -> Data:
  BSp.Or2<
    LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.Exists2(Nat, steps =>
    LP.LP.Exists2(Bk.Term, res_t =>
      LP.LP.And2(BSp.ExecRefTo(~on_call, ~on_call_ref, stmt, regs, mem, Sm.Bir.Step.cont{regs2, mem2}),
      LP.LP.And2({El.Eval.steps(1n+steps, ds, Bk.Term.App{q, clos_t, arg_t}) == Some{res_t} : Maybe<Bk.Term>},
                 BSp.ValRel(labs, mem2, Sm.Sem.reg_get(regs2, dst), res_t))))))),
    LP.LP.Exists2(U32, code =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
      BSp.ExecRefTo(~on_call, ~on_call_ref, stmt, regs, mem, Sm.Bir.Step.halt{code, mem2})))>

def BSp.eval_step_app_beta.live(
  q: Bk.Quan, +p_q: Bk.Quan, +body: Bk.Term, +x: Bk.Term, -r: Maybe<Bk.Term>, -u: Bk.Term,
  h: {r == Some{u} : Maybe<Bk.Term>}
) -> {El.Eval.step.app(q, Bk.Term.Lam{p_q, body}, x, None{}, True{}, El.Quan.live(q), None{}, True{}, r) == Some{u} : Maybe<Bk.Term>}:
  match q:
    case Bk.Quan.Q0{}: h
    case Bk.Quan.Q1{}: h
    case Bk.Quan.Q2{}: h

def BSp.eval_step_app_beta(
  +ds: List<&2, Bk.Def>, +q: Bk.Quan, +p_q: Bk.Quan, +body: Bk.Term, +x: Bk.Term,
  +hbinds: {El.Quan.binds(p_q, q, x) == True{} : Bool},
  +hx_step: {El.Eval.step(ds, x) == None{} : Maybe<Bk.Term>},
  +hx_val: {El.Eval.vals(ds, x, False{}) == True{} : Bool}
) ->
  {El.Eval.step(ds, Bk.Term.App{q, Bk.Term.Lam{p_q, body}, x}) == Some{El.Term.inst(body, x)} : Maybe<Bk.Term>}:
  +hred = {(%Equal.sym(Bool, El.Quan.binds(p_q, q, x), True{}, hbinds) :
    {El.Eval.redex.if(_, El.Term.inst(body, x)) == Some{El.Term.inst(body, x)} : Maybe<Bk.Term>}; {==}) :
    {El.Eval.redex(ds, q, Bk.Term.Lam{p_q, body}, x) == Some{El.Term.inst(body, x)} : Maybe<Bk.Term>}}
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, x), None{}, hx_step) :
    {El.Eval.step.app(q, Bk.Term.Lam{p_q, body}, x, None{}, True{}, El.Quan.live(q), _, El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, Bk.Term.Lam{p_q, body}, x))
      == Some{El.Term.inst(body, x)} : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Eval.vals(ds, x, False{}), True{}, hx_val) :
    {El.Eval.step.app(q, Bk.Term.Lam{p_q, body}, x, None{}, True{}, El.Quan.live(q), None{}, _, El.Eval.redex(ds, q, Bk.Term.Lam{p_q, body}, x))
      == Some{El.Term.inst(body, x)} : Maybe<Bk.Term>}
  BSp.eval_step_app_beta.live(q, p_q, body, x, El.Eval.redex(ds, q, Bk.Term.Lam{p_q, body}, x), El.Term.inst(body, x), hred)

def BSp.is_ptr_true_of(
  +v: Word(64n),
  halign: {Sd.Word.low(3n, 61n, v) == Word.zero(3n) : Word(3n)},
  hnn: {Sd.Word.is_zero(64n, v) == False{} : Bool}
) ->
  {Sm.Sem.is_nonzero(Word.and(64n,
      Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Word.and(64n, v, Ir.Bir.u64(7, 0)))),
      Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, v, Word.zero(64n))))))) == True{} : Bool}:
  +ha7 = LP.LP.word_and_7_zero(v, halign)
  +hnot0 = LP.LP.word_cmp_ne_false(64n, v, Word.zero(64n),
    heq => LP.LP.ft_empty(Equal.trans(Bool, False{}, Sd.Word.is_zero(64n, v), True{},
      Equal.sym(Bool, Sd.Word.is_zero(64n, v), False{}, hnn),
      (%Equal.sym(Word(64n), v, Word.zero(64n), heq) : {Sd.Word.is_zero(64n, _) == True{} : Bool}; {==}))))
  Equal.trans(Bool,
    Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Word.and(64n, v, Ir.Bir.u64(7, 0)))),
      Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, v, Word.zero(64n))))))),
    Sm.Sem.is_nonzero(Word.and(64n, Ir.Bir.u64(1, 0), Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, v, Word.zero(64n))))))),
    True{},
    Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w)),
        Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, v, Word.zero(64n))))))),
      Word.and(64n, v, Ir.Bir.u64(7, 0)), Word.zero(64n), ha7),
    Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Word.and(64n, Ir.Bir.u64(1, 0), Sm.Sem.w64_bool(Bool.not(b)))),
      Cmp.is_eq(Word.cmp(64n, v, Word.zero(64n))), False{}, hnot0))

def BSp.emit_open_app_sound.go(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: Word(64n) -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ds: List<&2, Bk.Def>, +labs: List<&2, Lo.NameEntry>,
  +fn_r: Nat, +arg_r: Nat, +next_reg: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +fn_idx: U32, +env_terms: List<&2, Bk.Term>,
  +p_q: Bk.Quan, +q: Bk.Quan, +body_open: Bk.Term, +x: Bk.Term,
  his_ptr: {Sm.Sem.is_nonzero(Word.and(64n,
      Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Word.and(64n, Sm.Sem.reg_get(regs, fn_r), Ir.Bir.u64(7, 0)))),
      Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, Sm.Sem.reg_get(regs, fn_r), Word.zero(64n))))))) == True{} : Bool},
  his_clos: {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n,
      Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, fn_r), 0)), Lo.Lower.w64(24)),
      Lo.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{})))))) == True{} : Bool},
  hfidx: {Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, fn_r), 8)) == Lo.Lower.w64(fn_idx) : Word(64n)},
  hne_fn: {Nat.is_eq(next_reg, fn_r) == False{} : Bool},
  hne_arg: {Nat.is_eq(next_reg, arg_r) == False{} : Bool},
  hbeta: {El.Eval.step(ds, Bk.Term.App{q, Bk.Term.Lam{p_q, El.Term.subst(body_open, env_terms, 1n)}, x})
           == Some{El.Term.inst(El.Term.subst(body_open, env_terms, 1n), x)} : Maybe<Bk.Term>},
  hcall_ref: BSp.ClosCallOutcome(ds, labs,
    El.Term.inst(El.Term.subst(body_open, env_terms, 1n), x),
    on_call_ref(Lo.Lower.w64(fn_idx), 4, [Sm.Sem.reg_get(regs, fn_r), Sm.Sem.reg_get(regs, arg_r)], mem))
) ->
  BSp.OpenAppOutcome(~on_call, ~on_call_ref, ds, labs,
    LP.LP.lower_out_stmt(Lo.Lower.emit_open_app(fn_r, arg_r, next_reg)), 1n+next_reg, regs, mem,
    q, Bk.Term.Lam{p_q, El.Term.subst(body_open, env_terms, 1n)}, x):
  match hcall_ref:
    case BSp.Or2.inl{(+v_out, (+mem2, (+steps, (+res_t, (hst, (hev, hrel))))))}:
      +p = Sm.Sem.reg_get(regs, fn_r)
      +av = Sm.Sem.reg_get(regs, arg_r)
      +regs1 = Sm.Sem.reg_set(regs, next_reg, Lo.Lower.w64(fn_idx))
      +hset_idx = Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, next_reg, w), mem},
        Sm.Sem.load64(mem, Sm.Sem.addr32(p, 8)), Lo.Lower.w64(fn_idx), hfidx)
      +hget_idx = Bp.BirP.reg_get_set_same(regs, next_reg, Lo.Lower.w64(fn_idx))
      +hget_fn = Bp.BirP.reg_get_set_other(regs, next_reg, fn_r, Lo.Lower.w64(fn_idx))(hne_fn)
      +hget_arg = Bp.BirP.reg_get_set_other(regs, next_reg, arg_r, Lo.Lower.w64(fn_idx))(hne_arg)
      +hargs_eq = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs1, fn_r), p, hget_fn) :
        {[_, Sm.Sem.reg_get(regs1, arg_r)] == [p, av] : List<&2, Word(64n)>};
        Equal.cong(Word(64n), List<&2, Word(64n)>, w => [p, w], Sm.Sem.reg_get(regs1, arg_r), av, hget_arg)) :
        {[Sm.Sem.reg_get(regs1, fn_r), Sm.Sem.reg_get(regs1, arg_r)] == [p, av] : List<&2, Word(64n)>}}
      +hcr = Equal.trans(Sm.Bir.Step,
        on_call_ref(Sm.Sem.reg_get(regs1, next_reg), 4, [Sm.Sem.reg_get(regs1, fn_r), Sm.Sem.reg_get(regs1, arg_r)], mem),
        on_call_ref(Lo.Lower.w64(fn_idx), 4, [p, av], mem), Sm.Bir.Step.ret{v_out, mem2},
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs1, next_reg), Lo.Lower.w64(fn_idx), hget_idx) :
          {on_call_ref(_, 4, [Sm.Sem.reg_get(regs1, fn_r), Sm.Sem.reg_get(regs1, arg_r)], mem) == on_call_ref(Lo.Lower.w64(fn_idx), 4, [p, av], mem) : Sm.Bir.Step};
         Equal.cong(List<&2, Word(64n)>, Sm.Bir.Step, a => on_call_ref(Lo.Lower.w64(fn_idx), 4, a, mem),
           [Sm.Sem.reg_get(regs1, fn_r), Sm.Sem.reg_get(regs1, arg_r)], [p, av], hargs_eq)), hst)
      +hdone = Equal.cong(Sm.Bir.Step, Sm.Bir.Step, r => Sm.Sem.exec.call_done(1n+next_reg, regs1, r),
        on_call_ref(Sm.Sem.reg_get(regs1, next_reg), 4, [Sm.Sem.reg_get(regs1, fn_r), Sm.Sem.reg_get(regs1, arg_r)], mem),
        Sm.Bir.Step.ret{v_out, mem2}, hcr)
      +regs2 = Sm.Sem.reg_set(regs1, 1n+next_reg, v_out)
      +hseq = {(%Equal.sym(Sm.Bir.Step, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, next_reg, Sm.Sem.load64(mem, Sm.Sem.addr32(p, 8))), mem},
        Sm.Bir.Step.cont{regs1, mem}, hset_idx) :
        {Sm.Sem.exec.seq_next(_, rs => m => BSp.exec_ref(~on_call, ~on_call_ref, 1n,
          Ir.Bir.Stmt.call_ref{Ir.Bir.Expr.get{next_reg}, 4, [Ir.Bir.Expr.get{fn_r}, Ir.Bir.Expr.get{arg_r}], 1n+next_reg}, rs, m))
          == Sm.Bir.Step.cont{regs2, mem2} : Sm.Bir.Step}; hdone) :
        {BSp.exec_ref(~on_call, ~on_call_ref, 2n,
          Ir.Bir.do([Ir.Bir.Stmt.set{next_reg, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fn_r}, 8}},
            Ir.Bir.Stmt.call_ref{Ir.Bir.Expr.get{next_reg}, 4, [Ir.Bir.Expr.get{fn_r}, Ir.Bir.Expr.get{arg_r}], 1n+next_reg}]),
          regs, mem) == Sm.Bir.Step.cont{regs2, mem2} : Sm.Bir.Step}}
      +hev_all = Equal.trans(Maybe<Bk.Term>,
        El.Eval.run(steps, ds, El.Eval.step(ds, Bk.Term.App{q, Bk.Term.Lam{p_q, El.Term.subst(body_open, env_terms, 1n)}, x})),
        El.Eval.steps(steps, ds, El.Term.inst(El.Term.subst(body_open, env_terms, 1n), x)), Some{res_t},
        Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, m => El.Eval.run(steps, ds, m),
          El.Eval.step(ds, Bk.Term.App{q, Bk.Term.Lam{p_q, El.Term.subst(body_open, env_terms, 1n)}, x}),
          Some{El.Term.inst(El.Term.subst(body_open, env_terms, 1n), x)}, hbeta), hev)
      BSp.Or2.inl{(regs2, (mem2, (steps, (res_t, ((4n,
        (%Equal.sym(Bool, Sm.Sem.is_nonzero(Word.and(64n,
            Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Word.and(64n, p, Ir.Bir.u64(7, 0)))),
            Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, p, Word.zero(64n))))))), True{}, his_ptr) :
          {BSp.exec_ref(~on_call, ~on_call_ref, 3n,
            Sm.Sem.exec.if(_, Ir.Bir.Stmt.if{
              Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{fn_r}, 0}, Ir.Bir.Expr.const64{Lo.Lower.w64(24)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{}))}},
              Ir.Bir.do([Ir.Bir.Stmt.set{next_reg, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fn_r}, 8}}, Ir.Bir.Stmt.call_ref{Ir.Bir.Expr.get{next_reg}, 4, [Ir.Bir.Expr.get{fn_r}, Ir.Bir.Expr.get{arg_r}], 1n+next_reg}]),
              Ir.Bir.Stmt.halt{2}}, Ir.Bir.Stmt.halt{2}), regs, mem) == Sm.Bir.Step.cont{regs2, mem2} : Sm.Bir.Step};
          %Equal.sym(Bool, Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n,
            Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.load32(mem, Sm.Sem.addr32(p, 0)), Lo.Lower.w64(24)),
            Lo.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{})))))), True{}, his_clos) :
          {BSp.exec_ref(~on_call, ~on_call_ref, 2n,
            Sm.Sem.exec.if(_, Ir.Bir.do([Ir.Bir.Stmt.set{next_reg, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fn_r}, 8}}, Ir.Bir.Stmt.call_ref{Ir.Bir.Expr.get{next_reg}, 4, [Ir.Bir.Expr.get{fn_r}, Ir.Bir.Expr.get{arg_r}], 1n+next_reg}]),
              Ir.Bir.Stmt.halt{2}), regs, mem) == Sm.Bir.Step.cont{regs2, mem2} : Sm.Bir.Step}; hseq)),
        (hev_all,
          (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs2, 1n+next_reg), v_out, Bp.BirP.reg_get_set_same(regs1, 1n+next_reg, v_out)) :
            BSp.ValRel(labs, mem2, _, res_t); hrel)))))))}
    case BSp.Or2.inr{(+code, (+mem2, hst))}:
      +p = Sm.Sem.reg_get(regs, fn_r)
      +av = Sm.Sem.reg_get(regs, arg_r)
      +regs1 = Sm.Sem.reg_set(regs, next_reg, Lo.Lower.w64(fn_idx))
      +hset_idx = Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, next_reg, w), mem},
        Sm.Sem.load64(mem, Sm.Sem.addr32(p, 8)), Lo.Lower.w64(fn_idx), hfidx)
      +hget_idx = Bp.BirP.reg_get_set_same(regs, next_reg, Lo.Lower.w64(fn_idx))
      +hget_fn = Bp.BirP.reg_get_set_other(regs, next_reg, fn_r, Lo.Lower.w64(fn_idx))(hne_fn)
      +hget_arg = Bp.BirP.reg_get_set_other(regs, next_reg, arg_r, Lo.Lower.w64(fn_idx))(hne_arg)
      +hargs_eq = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs1, fn_r), p, hget_fn) :
        {[_, Sm.Sem.reg_get(regs1, arg_r)] == [p, av] : List<&2, Word(64n)>};
        Equal.cong(Word(64n), List<&2, Word(64n)>, w => [p, w], Sm.Sem.reg_get(regs1, arg_r), av, hget_arg)) :
        {[Sm.Sem.reg_get(regs1, fn_r), Sm.Sem.reg_get(regs1, arg_r)] == [p, av] : List<&2, Word(64n)>}}
      +hcr = Equal.trans(Sm.Bir.Step,
        on_call_ref(Sm.Sem.reg_get(regs1, next_reg), 4, [Sm.Sem.reg_get(regs1, fn_r), Sm.Sem.reg_get(regs1, arg_r)], mem),
        on_call_ref(Lo.Lower.w64(fn_idx), 4, [p, av], mem), Sm.Bir.Step.halt{code, mem2},
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs1, next_reg), Lo.Lower.w64(fn_idx), hget_idx) :
          {on_call_ref(_, 4, [Sm.Sem.reg_get(regs1, fn_r), Sm.Sem.reg_get(regs1, arg_r)], mem) == on_call_ref(Lo.Lower.w64(fn_idx), 4, [p, av], mem) : Sm.Bir.Step};
         Equal.cong(List<&2, Word(64n)>, Sm.Bir.Step, a => on_call_ref(Lo.Lower.w64(fn_idx), 4, a, mem),
           [Sm.Sem.reg_get(regs1, fn_r), Sm.Sem.reg_get(regs1, arg_r)], [p, av], hargs_eq)), hst)
      +hdone = Equal.cong(Sm.Bir.Step, Sm.Bir.Step, r => Sm.Sem.exec.call_done(1n+next_reg, regs1, r),
        on_call_ref(Sm.Sem.reg_get(regs1, next_reg), 4, [Sm.Sem.reg_get(regs1, fn_r), Sm.Sem.reg_get(regs1, arg_r)], mem),
        Sm.Bir.Step.halt{code, mem2}, hcr)
      +hseq = {(%Equal.sym(Sm.Bir.Step, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, next_reg, Sm.Sem.load64(mem, Sm.Sem.addr32(p, 8))), mem},
        Sm.Bir.Step.cont{regs1, mem}, hset_idx) :
        {Sm.Sem.exec.seq_next(_, rs => m => BSp.exec_ref(~on_call, ~on_call_ref, 1n,
          Ir.Bir.Stmt.call_ref{Ir.Bir.Expr.get{next_reg}, 4, [Ir.Bir.Expr.get{fn_r}, Ir.Bir.Expr.get{arg_r}], 1n+next_reg}, rs, m))
          == Sm.Bir.Step.halt{code, mem2} : Sm.Bir.Step}; hdone) :
        {BSp.exec_ref(~on_call, ~on_call_ref, 2n,
          Ir.Bir.do([Ir.Bir.Stmt.set{next_reg, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fn_r}, 8}},
            Ir.Bir.Stmt.call_ref{Ir.Bir.Expr.get{next_reg}, 4, [Ir.Bir.Expr.get{fn_r}, Ir.Bir.Expr.get{arg_r}], 1n+next_reg}]),
          regs, mem) == Sm.Bir.Step.halt{code, mem2} : Sm.Bir.Step}}
      BSp.Or2.inr{(code, (mem2, (4n,
        (%Equal.sym(Bool, Sm.Sem.is_nonzero(Word.and(64n,
            Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Word.and(64n, p, Ir.Bir.u64(7, 0)))),
            Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, p, Word.zero(64n))))))), True{}, his_ptr) :
          {BSp.exec_ref(~on_call, ~on_call_ref, 3n,
            Sm.Sem.exec.if(_, Ir.Bir.Stmt.if{
              Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{fn_r}, 0}, Ir.Bir.Expr.const64{Lo.Lower.w64(24)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{}))}},
              Ir.Bir.do([Ir.Bir.Stmt.set{next_reg, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fn_r}, 8}}, Ir.Bir.Stmt.call_ref{Ir.Bir.Expr.get{next_reg}, 4, [Ir.Bir.Expr.get{fn_r}, Ir.Bir.Expr.get{arg_r}], 1n+next_reg}]),
              Ir.Bir.Stmt.halt{2}}, Ir.Bir.Stmt.halt{2}), regs, mem) == Sm.Bir.Step.halt{code, mem2} : Sm.Bir.Step};
          %Equal.sym(Bool, Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n,
            Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.load32(mem, Sm.Sem.addr32(p, 0)), Lo.Lower.w64(24)),
            Lo.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{})))))), True{}, his_clos) :
          {BSp.exec_ref(~on_call, ~on_call_ref, 2n,
            Sm.Sem.exec.if(_, Ir.Bir.do([Ir.Bir.Stmt.set{next_reg, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fn_r}, 8}}, Ir.Bir.Stmt.call_ref{Ir.Bir.Expr.get{next_reg}, 4, [Ir.Bir.Expr.get{fn_r}, Ir.Bir.Expr.get{arg_r}], 1n+next_reg}]),
              Ir.Bir.Stmt.halt{2}), regs, mem) == Sm.Bir.Step.halt{code, mem2} : Sm.Bir.Step}; hseq))))}

# Full `Lower.emit_open_app` (`Bir.Stmt.call_ref`) soundness:
# On any valid `BSp.ClosRel` closure representing `Lam{p_q, Term.subst(body_open, env_terms, 1n)}`
# and argument `x`, `Lower.emit_open_app` validates pointer + `NodeKind.closure`, loads `fn_idx`,
# dispatches `call_ref(w64(fn_idx), 4, [clos_ptr, arg_v], dst)`, and simulates Bend2 `Eval.redex`
# beta reduction `(Lam{p_q, body} x) -> Term.inst(body, x)`!
def BSp.emit_open_app_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: Word(64n) -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ds: List<&2, Bk.Def>, +labs: List<&2, Lo.NameEntry>,
  +fn_r: Nat, +arg_r: Nat, +next_reg: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +fn_idx: U32, +env_vals: List<&2, Word(64n)>, +env_terms: List<&2, Bk.Term>,
  +p_q: Bk.Quan, +q: Bk.Quan, +body_open: Bk.Term, +x: Bk.Term,
  hne_fn: {Nat.is_eq(next_reg, fn_r) == False{} : Bool},
  hne_arg: {Nat.is_eq(next_reg, arg_r) == False{} : Bool},
  hclos: BSp.ClosRel(labs, mem, Sm.Sem.reg_get(regs, fn_r), fn_idx, env_vals, env_terms),
  hbinds: {El.Quan.binds(p_q, q, x) == True{} : Bool},
  hx_step: {El.Eval.step(ds, x) == None{} : Maybe<Bk.Term>},
  hx_val: {El.Eval.vals(ds, x, False{}) == True{} : Bool},
  hcall_ref: BSp.ClosCallOutcome(ds, labs,
    El.Term.inst(El.Term.subst(body_open, env_terms, 1n), x),
    on_call_ref(Lo.Lower.w64(fn_idx), 4, [Sm.Sem.reg_get(regs, fn_r), Sm.Sem.reg_get(regs, arg_r)], mem))
) ->
  BSp.OpenAppOutcome(~on_call, ~on_call_ref, ds, labs,
    LP.LP.lower_out_stmt(Lo.Lower.emit_open_app(fn_r, arg_r, next_reg)), 1n+next_reg, regs, mem,
    q, Bk.Term.Lam{p_q, El.Term.subst(body_open, env_terms, 1n)}, x):
  (+rc, (_, (har, (halign, (hnn, (hhdr, (hfidx, _))))))) = hclos
  +p = Sm.Sem.reg_get(regs, fn_r)
  +arity = U32.add(1, U32.from_nat(List.length(&2, Word(64n), env_vals)))
  +his_ptr = BSp.is_ptr_true_of(p, halign, hnn)
  +hld32 = Equal.trans(Word(64n),
    Sm.Sem.load32(mem, Sm.Sem.addr32(p, 0)),
    Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Sm.Sem.load64(mem, Sm.Sem.addr32(p, 0)))),
    Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Vl.Node.header(rc, Vl.NodeKind.closure{}, Vl.NodeFlag.value(), arity))),
    LP.LP.load32_from_load64(mem, Sm.Sem.addr32(p, 0)),
    Equal.cong(Word(64n), Word(64n), w => Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, w)),
      Sm.Sem.load64(mem, Sm.Sem.addr32(p, 0)), Vl.Node.header(rc, Vl.NodeKind.closure{}, Vl.NodeFlag.value(), arity), hhdr))
  +hshr = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.load32(mem, Sm.Sem.addr32(p, 0)), Lo.Lower.w64(24)),
    Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Vl.Node.header(rc, Vl.NodeKind.closure{}, Vl.NodeFlag.value(), arity))), Lo.Lower.w64(24)),
    Lo.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{})),
    Equal.cong(Word(64n), Word(64n), w => Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, w, Lo.Lower.w64(24)),
      Sm.Sem.load32(mem, Sm.Sem.addr32(p, 0)),
      Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Vl.Node.header(rc, Vl.NodeKind.closure{}, Vl.NodeFlag.value(), arity))), hld32),
    BSp.closure_header_kind(rc, arity, har))
  +his_clos = Equal.cong(Word(64n), Bool,
    w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, w, Lo.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{})))))),
    Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.load32(mem, Sm.Sem.addr32(p, 0)), Lo.Lower.w64(24)),
    Lo.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{})), hshr)
  +hbeta = BSp.eval_step_app_beta(ds, q, p_q, El.Term.subst(body_open, env_terms, 1n), x, hbinds, hx_step, hx_val)
  BSp.emit_open_app_sound.go(~on_call, ~on_call_ref, ds, labs, fn_r, arg_r, next_reg, regs, mem,
    fn_idx, env_terms, p_q, q, body_open, x, his_ptr, his_clos, hfidx, hne_fn, hne_arg, hbeta, hcall_ref)

# `Lower.emit_open_app` halts with status 2 on any immediate, null pointer, or `Tup` node!
def BSp.emit_open_app_halt_imm(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: Word(64n) -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fn_r: Nat, +arg_r: Nat, +next_reg: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  hne: {Sd.Word.low(3n, 61n, Sm.Sem.reg_get(regs, fn_r)) != Word.zero(3n) : Word(3n)}
) -> BSp.ExecRefTo(~on_call, ~on_call_ref, LP.LP.lower_out_stmt(Lo.Lower.emit_open_app(fn_r, arg_r, next_reg)),
       regs, mem, Sm.Bir.Step.halt{2, mem}):
  +v = Sm.Sem.reg_get(regs, fn_r)
  +h0 = LP.LP.word_and_7_nonzero(v, hne)
  +rhs = Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, v, Word.zero(64n)))))
  +hcond = Equal.trans(Bool,
    Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Word.and(64n, v, Ir.Bir.u64(7, 0)))), rhs)),
    Sm.Sem.is_nonzero(Word.and(64n, Word.zero(64n), rhs)), False{},
    Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.w64_bool(b), rhs)),
      Sd.Word.is_zero(64n, Word.and(64n, v, Ir.Bir.u64(7, 0))), False{}, h0),
    Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w),
      Word.and(64n, Word.zero(64n), rhs), Word.zero(64n), LP.LP.word_and_zero_l(64n, rhs)))
  (2n,
    (%Equal.sym(Bool, Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Word.and(64n, v, Ir.Bir.u64(7, 0)))), rhs)), False{}, hcond) :
      {BSp.exec_ref(~on_call, ~on_call_ref, 1n,
        Sm.Sem.exec.if(_, Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{fn_r}, 0}, Ir.Bir.Expr.const64{Lo.Lower.w64(24)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{}))}},
          Ir.Bir.do([Ir.Bir.Stmt.set{next_reg, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fn_r}, 8}}, Ir.Bir.Stmt.call_ref{Ir.Bir.Expr.get{next_reg}, 4, [Ir.Bir.Expr.get{fn_r}, Ir.Bir.Expr.get{arg_r}], 1n+next_reg}]),
          Ir.Bir.Stmt.halt{2}}, Ir.Bir.Stmt.halt{2}), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step};
     {==}))

def BSp.emit_open_app_halt_tup(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: Word(64n) -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +fn_r: Nat, +arg_r: Nat, +next_reg: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  hrel: LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs, fn_r), Bk.Term.Tup{q, a, b})
) -> BSp.ExecRefTo(~on_call, ~on_call_ref, LP.LP.lower_out_stmt(Lo.Lower.emit_open_app(fn_r, arg_r, next_reg)),
       regs, mem, Sm.Bir.Step.halt{2, mem}):
  (+rc, (_, (halign, (hnn, (hhdr, _))))) = hrel
  +p = Sm.Sem.reg_get(regs, fn_r)
  +his_ptr = BSp.is_ptr_true_of(p, halign, hnn)
  +hld32 = Equal.trans(Word(64n), Sm.Sem.load32(mem, Sm.Sem.addr32(p, 0)),
    Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Sm.Sem.load64(mem, Sm.Sem.addr32(p, 0)))),
    Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2))),
    LP.LP.load32_from_load64(mem, Sm.Sem.addr32(p, 0)),
    Equal.cong(Word(64n), Word(64n), w => Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, w)),
      Sm.Sem.load64(mem, Sm.Sem.addr32(p, 0)), Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2), hhdr))
  +hshr = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.load32(mem, Sm.Sem.addr32(p, 0)), Lo.Lower.w64(24)),
    Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2))), Lo.Lower.w64(24)),
    Word.zero(64n),
    Equal.cong(Word(64n), Word(64n), w => Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, w, Lo.Lower.w64(24)),
      Sm.Sem.load32(mem, Sm.Sem.addr32(p, 0)),
      Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2))), hld32),
    BSp.tup_header_kind_zero(q, rc))
  +hnot_clos = Equal.cong(Word(64n), Bool,
    w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, w, Lo.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{})))))),
    Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.load32(mem, Sm.Sem.addr32(p, 0)), Lo.Lower.w64(24)), Word.zero(64n), hshr)
  (3n,
    (%Equal.sym(Bool, Sm.Sem.is_nonzero(Word.and(64n,
        Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Word.and(64n, p, Ir.Bir.u64(7, 0)))),
        Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, p, Word.zero(64n))))))), True{}, his_ptr) :
      {BSp.exec_ref(~on_call, ~on_call_ref, 2n,
        Sm.Sem.exec.if(_, Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{fn_r}, 0}, Ir.Bir.Expr.const64{Lo.Lower.w64(24)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{}))}},
          Ir.Bir.do([Ir.Bir.Stmt.set{next_reg, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fn_r}, 8}}, Ir.Bir.Stmt.call_ref{Ir.Bir.Expr.get{next_reg}, 4, [Ir.Bir.Expr.get{fn_r}, Ir.Bir.Expr.get{arg_r}], 1n+next_reg}]),
          Ir.Bir.Stmt.halt{2}}, Ir.Bir.Stmt.halt{2}), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step};
      %Equal.sym(Bool, Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n,
        Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.load32(mem, Sm.Sem.addr32(p, 0)), Lo.Lower.w64(24)),
        Lo.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{})))))), False{}, hnot_clos) :
      {BSp.exec_ref(~on_call, ~on_call_ref, 1n,
        Sm.Sem.exec.if(_, Ir.Bir.do([Ir.Bir.Stmt.set{next_reg, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fn_r}, 8}}, Ir.Bir.Stmt.call_ref{Ir.Bir.Expr.get{next_reg}, 4, [Ir.Bir.Expr.get{fn_r}, Ir.Bir.Expr.get{arg_r}], 1n+next_reg}]),
          Ir.Bir.Stmt.halt{2}), regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step};
      {==}))



# ==============================================================================
# 3. Host Byte-List Codec (`emit_decode_bytes`, `emit_encode_bytes`, `entry_wrapper`)
# ==============================================================================

# --- 3.1 Codec Labels, Word Arithmetic, `BSp.ValRelBound`, & Abstract Allocator ---

def BSp.LabsHasCodec(+labs: List<&2, Lo.NameEntry>) -> Data:
  LP.LP.And2({Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  LP.LP.And2({Lo.Lower.lookup_name(labs, Pg.Program.name.false()) == Some{Lo.Lower.lab.false()} : Maybe<&2, U32>},
  LP.LP.And2({Lo.Lower.lookup_name(labs, Pg.Program.name.true()) == Some{Lo.Lower.lab.true()} : Maybe<&2, U32>},
  LP.LP.And2({Lo.Lower.lookup_name(labs, Pg.Program.name.nil()) == Some{Lo.Lower.lab.nil()} : Maybe<&2, U32>},
  LP.LP.And2({Lo.Lower.lookup_name(labs, Pg.Program.name.con()) == Some{Lo.Lower.lab.con()} : Maybe<&2, U32>},
  LP.LP.And2({Lo.Lower.lookup_name(labs, Pg.Program.name.wnil()) == Some{Lo.Lower.lab.wnil()} : Maybe<&2, U32>},
             {Lo.Lower.lookup_name(labs, Pg.Program.name.wcon()) == Some{Lo.Lower.lab.wcon()} : Maybe<&2, U32>}))))))

def BSp.seed_labs_has_codec() -> BSp.LabsHasCodec(Lo.Lower.seed_labs()):
  (LP.LP.seed_unit(), (LP.LP.seed_false(), (LP.LP.seed_true(),
    (LP.LP.seed_nil(), (LP.LP.seed_con(), (LP.LP.seed_wnil(), LP.LP.seed_wcon()))))))

def BSp.build_labs_has_codec(+ds: List<&2, Bk.Def>) -> BSp.LabsHasCodec(Lo.Lower.build_labs(ds)):
  (LP.LP.build_labs_preserves(ds, Pg.Program.name.unit(), Lo.Lower.lab.unit(), LP.LP.seed_unit()),
  (LP.LP.build_labs_preserves(ds, Pg.Program.name.false(), Lo.Lower.lab.false(), LP.LP.seed_false()),
  (LP.LP.build_labs_preserves(ds, Pg.Program.name.true(), Lo.Lower.lab.true(), LP.LP.seed_true()),
  (LP.LP.build_labs_preserves(ds, Pg.Program.name.nil(), Lo.Lower.lab.nil(), LP.LP.seed_nil()),
  (LP.LP.build_labs_preserves(ds, Pg.Program.name.con(), Lo.Lower.lab.con(), LP.LP.seed_con()),
  (LP.LP.build_labs_preserves(ds, Pg.Program.name.wnil(), Lo.Lower.lab.wnil(), LP.LP.seed_wnil()),
   LP.LP.build_labs_preserves(ds, Pg.Program.name.wcon(), Lo.Lower.lab.wcon(), LP.LP.seed_wcon())))))))

# Word increment/decrement & bit-masking laws
def BSp.word_adc_zero_f(n: Nat, a: Word(n)) ->
  {Word.adc(n, a, Word.zero(n), False{}, False{}) == a : Word(n)}:
  match n a:
    case 0n WNil{}: {==}
    case 1n+p WCon{False{}, t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r},
        Word.adc(p, t, Word.zero(p), False{}, False{}), t, BSp.word_adc_zero_f(p, t))
    case 1n+p WCon{True{}, t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{True{}, r},
        Word.adc(p, t, Word.zero(p), False{}, False{}), t, BSp.word_adc_zero_f(p, t))

def BSp.word_adc_zero_t(n: Nat, a: Word(n)) ->
  {Word.adc(n, a, Word.zero(n), False{}, True{}) == Word.inc(n, a) : Word(n)}:
  match n a:
    case 0n WNil{}: {==}
    case 1n+p WCon{False{}, t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{True{}, r},
        Word.adc(p, t, Word.zero(p), False{}, False{}), t, BSp.word_adc_zero_f(p, t))
    case 1n+p WCon{True{}, t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r},
        Word.adc(p, t, Word.zero(p), False{}, True{}), Word.inc(p, t), BSp.word_adc_zero_t(p, t))

def BSp.word_add_one_eq_inc(w: Word(64n)) ->
  {Word.add(64n, w, Lo.Lower.w64(1)) == Word.inc(64n, w) : Word(64n)}:
  match w:
    case WCon{False{}, t}:
      Equal.cong(Word(63n), Word(64n), r => WCon{True{}, r},
        Word.adc(63n, t, Word.zero(63n), False{}, False{}), t, BSp.word_adc_zero_f(63n, t))
    case WCon{True{}, t}:
      Equal.cong(Word(63n), Word(64n), r => WCon{False{}, r},
        Word.adc(63n, t, Word.zero(63n), False{}, True{}), Word.inc(63n, t), BSp.word_adc_zero_t(63n, t))

def BSp.word_sub_zero_t(n: Nat, a: Word(n)) ->
  {Word.adc(n, a, Word.zero(n), True{}, True{}) == a : Word(n)}:
  match n a:
    case 0n WNil{}: {==}
    case 1n+p WCon{False{}, t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r},
        Word.adc(p, t, Word.zero(p), True{}, True{}), t, BSp.word_sub_zero_t(p, t))
    case 1n+p WCon{True{}, t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{True{}, r},
        Word.adc(p, t, Word.zero(p), True{}, True{}), t, BSp.word_sub_zero_t(p, t))

def BSp.word_sub_inc_f(n: Nat, a: Word(n)) ->
  {Word.adc(n, Word.inc(n, a), Word.zero(n), True{}, False{}) == a : Word(n)}:
  match n a:
    case 0n WNil{}: {==}
    case 1n+p WCon{False{}, t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r},
        Word.adc(p, t, Word.zero(p), True{}, True{}), t, BSp.word_sub_zero_t(p, t))
    case 1n+p WCon{True{}, t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{True{}, r},
        Word.adc(p, Word.inc(p, t), Word.zero(p), True{}, False{}), t, BSp.word_sub_inc_f(p, t))

def BSp.word_sub_one_inc(w: Word(64n)) ->
  {Word.sub(64n, Word.inc(64n, w), Lo.Lower.w64(1)) == w : Word(64n)}:
  match w:
    case WCon{False{}, t}:
      Equal.cong(Word(63n), Word(64n), r => WCon{False{}, r},
        Word.adc(63n, t, Word.zero(63n), True{}, True{}), t, BSp.word_sub_zero_t(63n, t))
    case WCon{True{}, t}:
      Equal.cong(Word(63n), Word(64n), r => WCon{True{}, r},
        Word.adc(63n, Word.inc(63n, t), Word.zero(63n), True{}, False{}), t, BSp.word_sub_inc_f(63n, t))

# Bounded value representation relation: every `Tup` heap node occupies `[p..p+24) ⊆ [lo..hi)`.
def BSp.ValRelBound(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, +v64: Word(64n),
  t: Bk.Term, +lo: Nat, +hi: Nat
) -> Data:
  match t:
    case Bk.Term.Lab{k}:
      LP.LP.ValRel(labs, mem, v64, Bk.Term.Lab{k})
    case Bk.Term.Rfl{}:
      LP.LP.ValRel(labs, mem, v64, Bk.Term.Rfl{})
    case Bk.Term.Tup{q, a, b}:
      LP.LP.Exists2(U32, rc =>
        LP.LP.And2({Nat.is_lt(0n, U32.to_nat(rc)) == True{} : Bool},
        LP.LP.And2({Sd.Word.low(3n, 61n, v64) == Word.zero(3n) : Word(3n)},
        LP.LP.And2({Sd.Word.is_zero(64n, v64) == False{} : Bool},
        LP.LP.And2({Nat.is_lt(lo, 1n+Sm.Sem.addr32(v64, 0)) == True{} : Bool},
        LP.LP.And2({Nat.is_lt(Nat.add(Sm.Sem.addr32(v64, 0), 24n), 1n+hi) == True{} : Bool},
        LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 0)) == Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2) : Word(64n)},
        LP.LP.And2(BSp.ValRelBound(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8)), a, lo, hi),
                   BSp.ValRelBound(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 16)), b, lo, hi)))))))))
    case _:
      Empty

def BSp.val_rel_bound_to_lp(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, t: Bk.Term, +v64: Word(64n),
  +lo: Nat, +hi: Nat, rel: BSp.ValRelBound(labs, mem, v64, t, lo, hi)
) -> LP.LP.ValRel(labs, mem, v64, t):
  match t:
    case Bk.Term.Lab{_}: rel
    case Bk.Term.Rfl{}: rel
    case Bk.Term.Tup{_, +a, +b}:
      (rc, (hrc, (hal, (hnn, (_, (_, (hhdr, (ra, rb)))))))) = rel
      (rc, (hrc, (hal, (hnn, (hhdr,
        (BSp.val_rel_bound_to_lp(labs, mem, a, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8)), lo, hi, ra),
         BSp.val_rel_bound_to_lp(labs, mem, b, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 16)), lo, hi, rb)))))))
    case Bk.Term.Var{_}: rel
    case Bk.Term.Ref{_}: rel
    case Bk.Term.Ann{_, _}: rel
    case Bk.Term.Let{_, _, _}: rel
    case Bk.Term.Typ{_}: rel
    case Bk.Term.Min{_, _}: rel
    case Bk.Term.All{_, _, _}: rel
    case Bk.Term.Lam{_, _}: rel
    case Bk.Term.App{_, _, _}: rel
    case Bk.Term.Sig{_, _, _}: rel
    case Bk.Term.Prj{_}: rel
    case Bk.Term.Enu{_}: rel
    case Bk.Term.Mat{_, _, _}: rel
    case Bk.Term.Efq{}: rel
    case Bk.Term.Eql{_, _, _}: rel
    case Bk.Term.Rwt{_, _, _}: rel

def BSp.val_rel_bound_weaken(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, t: Bk.Term, +v64: Word(64n),
  +lo1: Nat, +hi1: Nat, +lo2: Nat, +hi2: Nat,
  +hlo: {Nat.is_lt(lo2, 1n+lo1) == True{} : Bool},
  +hhi: {Nat.is_lt(hi1, 1n+hi2) == True{} : Bool},
  rel: BSp.ValRelBound(labs, mem, v64, t, lo1, hi1)
) -> BSp.ValRelBound(labs, mem, v64, t, lo2, hi2):
  match t:
    case Bk.Term.Lab{_}: rel
    case Bk.Term.Rfl{}: rel
    case Bk.Term.Tup{_, +a, +b}:
      (rc, (hrc, (hal, (hnn, (h1, (h2, (hhdr, (ra, rb)))))))) = rel
      (rc, (hrc, (hal, (hnn,
        (BSp.nat_le_trans(lo2, lo1, Sm.Sem.addr32(v64, 0), hlo, h1),
        (BSp.nat_le_trans(Nat.add(Sm.Sem.addr32(v64, 0), 24n), hi1, hi2, h2, hhi),
        (hhdr,
          (BSp.val_rel_bound_weaken(labs, mem, a, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8)), lo1, hi1, lo2, hi2, hlo, hhi, ra),
           BSp.val_rel_bound_weaken(labs, mem, b, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 16)), lo1, hi1, lo2, hi2, hlo, hhi, rb)))))))))
    case Bk.Term.Var{_}: rel
    case Bk.Term.Ref{_}: rel
    case Bk.Term.Ann{_, _}: rel
    case Bk.Term.Let{_, _, _}: rel
    case Bk.Term.Typ{_}: rel
    case Bk.Term.Min{_, _}: rel
    case Bk.Term.All{_, _, _}: rel
    case Bk.Term.Lam{_, _}: rel
    case Bk.Term.App{_, _, _}: rel
    case Bk.Term.Sig{_, _, _}: rel
    case Bk.Term.Prj{_}: rel
    case Bk.Term.Enu{_}: rel
    case Bk.Term.Mat{_, _, _}: rel
    case Bk.Term.Efq{}: rel
    case Bk.Term.Eql{_, _, _}: rel
    case Bk.Term.Rwt{_, _, _}: rel

def BSp.nat_le_add8_24(+p: Nat, +hi: Nat, h: {Nat.is_lt(Nat.add(p, 24n), 1n+hi) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(p, 8n), 1n+hi) == True{} : Bool}:
  BSp.nat_le_trans(Nat.add(p, 8n), Nat.add(p, 24n), hi,
    (%LP.LP.nat_add_succ_r(p, 24n) :
      {Nat.is_lt(Nat.add(p, 8n), _) == True{} : Bool};
     BSp.nat_lt_add_l(p, 8n, 25n, {==})), h)

def BSp.nat_le_add16_24(+p: Nat, +hi: Nat, h: {Nat.is_lt(Nat.add(p, 24n), 1n+hi) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(Nat.add(p, 8n), 8n), 1n+hi) == True{} : Bool}:
  BSp.nat_le_trans(Nat.add(Nat.add(p, 8n), 8n), Nat.add(p, 24n), hi,
    (%Equal.sym(Nat, Nat.add(Nat.add(p, 8n), 8n), Nat.add(p, 16n), BSp.nat_add_assoc(p, 8n, 8n)) :
      {Nat.is_lt(_, 1n+Nat.add(p, 24n)) == True{} : Bool};
     %LP.LP.nat_add_succ_r(p, 24n) :
      {Nat.is_lt(Nat.add(p, 16n), _) == True{} : Bool};
     BSp.nat_lt_add_l(p, 16n, 25n, {==})), h)

def BSp.nat_le_add24_24(+p: Nat, +hi: Nat, h: {Nat.is_lt(Nat.add(p, 24n), 1n+hi) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(Nat.add(p, 16n), 8n), 1n+hi) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(Nat.add(p, 16n), 8n), Nat.add(p, 24n), BSp.nat_add_assoc(p, 16n, 8n)) :
    {Nat.is_lt(_, 1n+hi) == True{} : Bool}
  h

# Frame theorem: any memory update touching only addresses `>= hi` preserves
# `BSp.ValRelBound(labs, mem, v64, t, lo, hi)` for EVERY term `t`!
def BSp.val_rel_bound_frame_below(
  +labs: List<&2, Lo.NameEntry>, +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>,
  t: Bk.Term, +v64: Word(64n), +lo: Nat, +hi: Nat,
  +hag: BSp.MemAgreeBelow(m2, m1, hi),
  rel: BSp.ValRelBound(labs, m1, v64, t, lo, hi)
) -> BSp.ValRelBound(labs, m2, v64, t, lo, hi):
  match t:
    case Bk.Term.Lab{_}: rel
    case Bk.Term.Rfl{}: rel
    case Bk.Term.Tup{q, +a, +b}:
      (+rc, (hrc, (hal, (hnn, (h1, (+h2, (hhdr, (ra, rb)))))))) = rel
      +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, v64))
      +ha0 = LP.LP.addr32_zero(v64)
      +h2_p0 = {(%ha0 : {Nat.is_lt(Nat.add(_, 24n), 1n+hi) == True{} : Bool}; h2) :
        {Nat.is_lt(Nat.add(p0, 24n), 1n+hi) == True{} : Bool}}
      +heq0 = BSp.load_le_agree_below(8n, m2, m1, Sm.Sem.addr32(v64, 0), hi, hag,
        BSp.nat_le_add8_24(Sm.Sem.addr32(v64, 0), hi, h2))
      +heq8 = BSp.load_le_agree_below(8n, m2, m1, Sm.Sem.addr32(v64, 8), hi, hag,
        BSp.nat_le_add16_24(p0, hi, h2_p0))
      +heq16 = BSp.load_le_agree_below(8n, m2, m1, Sm.Sem.addr32(v64, 16), hi, hag,
        BSp.nat_le_add24_24(p0, hi, h2_p0))
      (rc, (hrc, (hal, (hnn, (h1, (h2,
        (Equal.trans(Word(64n), Sm.Sem.load64(m2, Sm.Sem.addr32(v64, 0)), Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 0)),
          Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2), heq0, hhdr),
        ((%Equal.sym(Word(64n), Sm.Sem.load64(m2, Sm.Sem.addr32(v64, 8)), Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 8)), heq8) :
            BSp.ValRelBound(labs, m2, _, a, lo, hi);
          BSp.val_rel_bound_frame_below(labs, m1, m2, a, Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 8)), lo, hi, hag, ra)),
         (%Equal.sym(Word(64n), Sm.Sem.load64(m2, Sm.Sem.addr32(v64, 16)), Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 16)), heq16) :
            BSp.ValRelBound(labs, m2, _, b, lo, hi);
          BSp.val_rel_bound_frame_below(labs, m1, m2, b, Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 16)), lo, hi, hag, rb))))))))))
    case Bk.Term.Var{_}: rel
    case Bk.Term.Ref{_}: rel
    case Bk.Term.Ann{_, _}: rel
    case Bk.Term.Let{_, _, _}: rel
    case Bk.Term.Typ{_}: rel
    case Bk.Term.Min{_, _}: rel
    case Bk.Term.All{_, _, _}: rel
    case Bk.Term.Lam{_, _}: rel
    case Bk.Term.App{_, _, _}: rel
    case Bk.Term.Sig{_, _, _}: rel
    case Bk.Term.Prj{_}: rel
    case Bk.Term.Enu{_}: rel
    case Bk.Term.Mat{_, _, _}: rel
    case Bk.Term.Efq{}: rel
    case Bk.Term.Eql{_, _, _}: rel
    case Bk.Term.Rwt{_, _, _}: rel

# Every `LP.ValRel` value is non-zero (immediates have non-zero low 3 bits; `Tup` pointers are non-null)
def BSp.val_rel_nonzero(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, t: Bk.Term, +v64: Word(64n),
  rel: LP.LP.ValRel(labs, mem, v64, t)
) -> {Sd.Word.is_zero(64n, v64) == False{} : Bool}:
  match t:
    case Bk.Term.Lab{_}:
      (+id, (_, hv)) = rel
      LP.LP.word_cmp_ne_false(64n, v64, Word.zero(64n), heq =>
        Vp.VP.imm_lab_ne_ptr(Lo.Lower.w64(id))(
          Equal.cong(Word(64n), Word(3n), w => Sd.Word.low(3n, 61n, w),
            Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab()), Word.zero(64n),
            Equal.trans(Word(64n), Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab()), v64, Word.zero(64n),
              Equal.sym(Word(64n), v64, Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab()), hv), heq))))
    case Bk.Term.Rfl{}:
      LP.LP.word_cmp_ne_false(64n, v64, Word.zero(64n), heq =>
        Vp.VP.imm_spec_ne_ptr(Lo.Lower.w64(Vl.Val.spec.rfl()))(
          Equal.cong(Word(64n), Word(3n), w => Sd.Word.low(3n, 61n, w),
            Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()), Word.zero(64n),
            Equal.trans(Word(64n), Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()), v64, Word.zero(64n),
              Equal.sym(Word(64n), v64, Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()), rel), heq))))
    case Bk.Term.Tup{_, _, _}:
      (_, (_, (_, (hnn, _)))) = rel
      hnn
    case Bk.Term.Var{_}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.Ref{_}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.Ann{_, _}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.Let{_, _, _}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.Typ{_}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.Min{_, _}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.All{_, _, _}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.Lam{_, _}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.App{_, _, _}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.Sig{_, _, _}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.Prj{_}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.Enu{_}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.Mat{_, _, _}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.Efq{}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.Eql{_, _, _}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.Rwt{_, _, _}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)

# Abstract bump-allocator step specification for `rt_alloc(words)`!
def BSp.AllocStep(+st: Sm.Bir.Step, +mem: List<&2, Word(8n)>, +words: U32, +hp: Nat) -> Data:
  BSp.Or2<
    LP.LP.Exists2(Word(64n), p =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem1 =>
    LP.LP.Exists2(Nat, hp2 =>
      LP.LP.And2({st == Sm.Bir.Step.ret{p, mem1} : Sm.Bir.Step},
      LP.LP.And2({Sd.Word.low(3n, 61n, p) == Word.zero(3n) : Word(3n)},
      LP.LP.And2({Sd.Word.is_zero(64n, p) == False{} : Bool},
      LP.LP.And2({Nat.is_lt(hp, 1n+Sm.Sem.addr32(p, 0)) == True{} : Bool},
      LP.LP.And2({Nat.is_lt(Nat.add(Sm.Sem.addr32(p, 0), Nat.add(8n, Nat.mul(U32.to_nat(words), 8n))), 1n+hp2) == True{} : Bool},
                 BSp.MemAgreeBelow(mem1, mem, hp))))))))),
    LP.LP.Exists2(List<&2, Word(8n)>, mem1 =>
      {st == Sm.Bir.Step.ret{Word.zero(64n), mem1} : Sm.Bir.Step})>

# Memory byte-slice extraction: `mem[ptr .. ptr + len)`
def BSp.slice_bytes(len: Nat, +mem: List<&2, Word(8n)>, +ptr: Nat) -> List<&2, Word(8n)>:
  match len:
    case 0n: []
    case 1n+p: Con{Sm.Sem.byte_get(mem, ptr), BSp.slice_bytes(p, mem, 1n+ptr)}

def BSp.slice_bytes_agree_below(
  +len: Nat, +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>, +ptr: Nat, +bound: Nat,
  +hag: BSp.MemAgreeBelow(m1, m2, bound),
  +hle: {Nat.is_lt(Nat.add(ptr, len), 1n+bound) == True{} : Bool}
) -> {BSp.slice_bytes(len, m1, ptr) == BSp.slice_bytes(len, m2, ptr) : List<&2, Word(8n)>}:
  match len:
    case 0n: {==}
    case 1n+p:
      +hb = BSp.mem_agree_below_get(m1, m2, bound, ptr, hag, LP.LP.lt_base_from_add(ptr, p, bound, hle))
      +hr = BSp.slice_bytes_agree_below(p, m1, m2, 1n+ptr, bound, hag, LP.LP.lt_succ_shift(ptr, p, bound, hle))
      %Equal.sym(Word(8n), Sm.Sem.byte_get(m1, ptr), Sm.Sem.byte_get(m2, ptr), hb) :
        {Con{_, BSp.slice_bytes(p, m1, 1n+ptr)} == Con{Sm.Sem.byte_get(m2, ptr), BSp.slice_bytes(p, m2, 1n+ptr)} : List<&2, Word(8n)>}
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, xs => Con{Sm.Sem.byte_get(m2, ptr), xs},
        BSp.slice_bytes(p, m1, 1n+ptr), BSp.slice_bytes(p, m2, 1n+ptr), hr)

# --- 3.2 `Lower.emit_alloc_tup` Bounded Step & `read_byte` Exact Bit Extraction ---

def BSp.AllocTupOutcome(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +stmt: Ir.Bir.Stmt, +dst: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +t: Bk.Term, +lo: Nat, +hp: Nat
) -> Data:
  BSp.Or2<
    LP.LP.Exists2(Word(64n), p =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.Exists2(Nat, hp2 =>
      LP.LP.And2(BSp.ExecTo(~on_call, stmt, regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, p), mem2}),
      LP.LP.And2({Nat.is_lt(hp, 1n+hp2) == True{} : Bool},
      LP.LP.And2(BSp.MemAgreeBelow(mem2, mem, hp),
                 BSp.ValRelBound(labs, mem2, p, t, lo, hp2))))))),
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
      BSp.ExecTo(~on_call, stmt, regs, mem, Sm.Bir.Step.halt{1, mem2}))>

def BSp.expr_pure_no_reg(e: Ir.Bir.Expr, +dst: Nat) -> Bool:
  match e:
    case Ir.Bir.Expr.const64{_}: True{}
    case Ir.Bir.Expr.get{r}: Bool.not(Nat.is_eq(dst, r))
    case _: False{}

def BSp.bool_not_eq_true(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool}, LP.LP.ft_empty(h))

def BSp.eval_expr_pure_no_reg(
  +e: Ir.Bir.Expr, +dst: Nat, +regs: List<&2, Word(64n)>,
  +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>, +p: Word(64n),
  h: {BSp.expr_pure_no_reg(e, dst) == True{} : Bool}
) -> {Sm.Sem.eval_expr(e, Sm.Sem.reg_set(regs, dst, p), m2) == Sm.Sem.eval_expr(e, regs, m1) : Word(64n)}:
  match e:
    case Ir.Bir.Expr.const64{_}: {==}
    case Ir.Bir.Expr.get{r}:
      Bp.BirP.reg_get_set_other(regs, dst, r, p)(BSp.bool_not_eq_true(Nat.is_eq(dst, r), h))
    case Ir.Bir.Expr.op{_, _, _}:
      Empty.absurd({Sm.Sem.eval_expr(e, Sm.Sem.reg_set(regs, dst, p), m2) == Sm.Sem.eval_expr(e, regs, m1) : Word(64n)}, LP.LP.ft_empty(h))
    case Ir.Bir.Expr.eqz{_}:
      Empty.absurd({Sm.Sem.eval_expr(e, Sm.Sem.reg_set(regs, dst, p), m2) == Sm.Sem.eval_expr(e, regs, m1) : Word(64n)}, LP.LP.ft_empty(h))
    case Ir.Bir.Expr.load64{_, _}:
      Empty.absurd({Sm.Sem.eval_expr(e, Sm.Sem.reg_set(regs, dst, p), m2) == Sm.Sem.eval_expr(e, regs, m1) : Word(64n)}, LP.LP.ft_empty(h))
    case Ir.Bir.Expr.load32{_, _}:
      Empty.absurd({Sm.Sem.eval_expr(e, Sm.Sem.reg_set(regs, dst, p), m2) == Sm.Sem.eval_expr(e, regs, m1) : Word(64n)}, LP.LP.ft_empty(h))
    case Ir.Bir.Expr.simd_eq{_, _, _}:
      Empty.absurd({Sm.Sem.eval_expr(e, Sm.Sem.reg_set(regs, dst, p), m2) == Sm.Sem.eval_expr(e, regs, m1) : Word(64n)}, LP.LP.ft_empty(h))
    case Ir.Bir.Expr.hash64{_, _}:
      Empty.absurd({Sm.Sem.eval_expr(e, Sm.Sem.reg_set(regs, dst, p), m2) == Sm.Sem.eval_expr(e, regs, m1) : Word(64n)}, LP.LP.ft_empty(h))

# Generic bounded allocation of `Lower.emit_alloc_tup(a_e, b_e, dst)` when `a_e` and `b_e`
# are pure (const64 or reg != dst) and satisfy `BSp.ValRelBound(..., lo, hp)`!
def BSp.emit_alloc_tup_bound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +a_e: Ir.Bir.Expr, +b_e: Ir.Bir.Expr, +dst: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +ta: Bk.Term, +tb: Bk.Term, +lo: Nat, +hp: Nat,
  +hlo_hp: {Nat.is_lt(lo, 1n+hp) == True{} : Bool},
  +ha_ok: {BSp.expr_pure_no_reg(a_e, dst) == True{} : Bool},
  +hb_ok: {BSp.expr_pure_no_reg(b_e, dst) == True{} : Bool},
  +hrela: BSp.ValRelBound(labs, mem, Sm.Sem.eval_expr(a_e, regs, mem), ta, lo, hp),
  +hrelb: BSp.ValRelBound(labs, mem, Sm.Sem.eval_expr(b_e, regs, mem), tb, lo, hp),
  halloc_st: BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(2)], mem), mem, 2, hp)
) ->
  BSp.AllocTupOutcome(~on_call, labs, Lo.Lower.emit_alloc_tup(a_e, b_e, dst), dst, regs, mem,
    Bk.Term.Tup{Bk.Quan.Q1{}, ta, tb}, lo, hp):
  match halloc_st:
    case BSp.Or2.inl{ok_st}:
      (+p, r1) = ok_st
      (+mem1, r2) = r1
      (+hp2, r3) = r2
      (hcall, r4) = r3
      (halign, r5) = r4
      (+hnn, r6) = r5
      (+hp_le_p, r7) = r6
      (+hp2_ge, hag1) = r7
      +va = Sm.Sem.eval_expr(a_e, regs, mem)
      +vb = Sm.Sem.eval_expr(b_e, regs, mem)
      +hdr = Lo.Lower.tup_header(Bk.Quan.Q1{})
      +regs1 = Sm.Sem.reg_set(regs, dst, p)
      +m2 = Sm.Sem.store64(mem1, Sm.Sem.addr32(p, 0), hdr)
      +m3 = Sm.Sem.store64(m2, Sm.Sem.addr32(p, 8), va)
      +m4 = Sm.Sem.store64(m3, Sm.Sem.addr32(p, 16), vb)
      +hdst = Bp.BirP.reg_get_set_same(regs, dst, p)
      +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, p))
      +ha0 = LP.LP.addr32_zero(p)
      +hp_le_hp2 = BSp.nat_le_trans(hp, Sm.Sem.addr32(p, 0), hp2, hp_le_p,
        BSp.nat_le_trans(Sm.Sem.addr32(p, 0), Nat.add(Sm.Sem.addr32(p, 0), 24n), hp2,
          BSp.nat_lt_add_r(Sm.Sem.addr32(p, 0), 1n+Sm.Sem.addr32(p, 0), 24n, Bp.BirP.lt_succ_self(Sm.Sem.addr32(p, 0))), hp2_ge))
      +s0 = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}} : Ir.Bir.Stmt}
      +s8 = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, a_e} : Ir.Bir.Stmt}
      +s16 = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 16, b_e} : Ir.Bir.Stmt}
      +e0 = BSp.exec_to_store64(~on_call, Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}, regs1, mem1)
      +e8_raw = BSp.exec_to_store64(~on_call, Ir.Bir.Expr.get{dst}, 8, a_e, regs1, m2)
      +e16_raw = BSp.exec_to_store64(~on_call, Ir.Bir.Expr.get{dst}, 16, b_e, regs1, m3)
      +e16 = {(%hdst : BSp.ExecTo(~on_call, s16, regs1, m3,
          Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m3, Sm.Sem.addr32(_, 16), vb)});
        %BSp.eval_expr_pure_no_reg(b_e, dst, regs, mem, m3, p, hb_ok) : BSp.ExecTo(~on_call, s16, regs1, m3,
          Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m3, Sm.Sem.addr32(Sm.Sem.reg_get(regs1, dst), 16), _)}); e16_raw) :
        BSp.ExecTo(~on_call, s16, regs1, m3, Sm.Bir.Step.cont{regs1, m4})}
      +e8 = {(%hdst : BSp.ExecTo(~on_call, s8, regs1, m2,
          Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m2, Sm.Sem.addr32(_, 8), va)});
        %BSp.eval_expr_pure_no_reg(a_e, dst, regs, mem, m2, p, ha_ok) : BSp.ExecTo(~on_call, s8, regs1, m2,
          Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m2, Sm.Sem.addr32(Sm.Sem.reg_get(regs1, dst), 8), _)}); e8_raw) :
        BSp.ExecTo(~on_call, s8, regs1, m2, Sm.Bir.Step.cont{regs1, m3})}
      +e0_ok = {(%hdst : BSp.ExecTo(~on_call, s0, regs1, mem1,
          Sm.Bir.Step.cont{regs1, Sm.Sem.store64(mem1, Sm.Sem.addr32(_, 0), hdr)}); e0) :
        BSp.ExecTo(~on_call, s0, regs1, mem1, Sm.Bir.Step.cont{regs1, m2})}
      +e_body = BSp.exec_to_seq(~on_call, s0, Ir.Bir.Stmt.seq{s8, s16}, regs1, mem1, regs1, m2, Sm.Bir.Step.cont{regs1, m4}, {==},
        e0_ok, BSp.exec_to_seq(~on_call, s8, s16, regs1, m2, regs1, m3, Sm.Bir.Step.cont{regs1, m4}, {==}, e8, e16))
      +hcond = Equal.trans(Bool,
        Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs1, dst)))),
        Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, p))), False{},
        Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))), Sm.Sem.reg_get(regs1, dst), p, hdst),
        Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(b)), Sd.Word.is_zero(64n, p), False{}, hnn))
      +e_all = BSp.exec_to_seq(~on_call,
        Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(2)}], dst},
        Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.seq{s0, Ir.Bir.Stmt.seq{s8, s16}}},
        regs, mem, regs1, mem1, Sm.Bir.Step.cont{regs1, m4}, {==},
        BSp.exec_to_call_ret(~on_call, Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(2)}], dst, regs, mem, p, mem1, hcall),
        BSp.exec_to_if_false(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1},
          Ir.Bir.Stmt.seq{s0, Ir.Bir.Stmt.seq{s8, s16}}, regs1, mem1, Sm.Bir.Step.cont{regs1, m4}, hcond, e_body))
      +hle_hp_p8 = BSp.nat_le_trans(hp, Sm.Sem.addr32(p, 0), Sm.Sem.addr32(p, 8), hp_le_p,
        (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) : {Nat.is_lt(_, 1n+Nat.add(p0, 8n)) == True{} : Bool};
         BSp.nat_lt_add_r(p0, 1n+p0, 8n, Bp.BirP.lt_succ_self(p0))))
      +hle_hp_p16 = BSp.nat_le_trans(hp, Sm.Sem.addr32(p, 0), Sm.Sem.addr32(p, 16), hp_le_p,
        (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) : {Nat.is_lt(_, 1n+Nat.add(p0, 16n)) == True{} : Bool};
         BSp.nat_lt_add_r(p0, 1n+p0, 16n, Bp.BirP.lt_succ_self(p0))))
      +hag_m4_mem = BSp.mem_agree_below_trans(m4, m3, mem, hp,
        BSp.mem_agree_below_weaken(m4, m3, hp, Sm.Sem.addr32(p, 16), hle_hp_p16, BSp.store_le_agree_below(8n, m3, Sm.Sem.addr32(p, 16), vb)),
        BSp.mem_agree_below_trans(m3, m2, mem, hp,
          BSp.mem_agree_below_weaken(m3, m2, hp, Sm.Sem.addr32(p, 8), hle_hp_p8, BSp.store_le_agree_below(8n, m2, Sm.Sem.addr32(p, 8), va)),
          BSp.mem_agree_below_trans(m2, mem1, mem, hp,
            BSp.mem_agree_below_weaken(m2, mem1, hp, Sm.Sem.addr32(p, 0), hp_le_p, BSp.store_le_agree_below(8n, mem1, Sm.Sem.addr32(p, 0), hdr)),
            hag1)))
      +hld0 = Equal.trans(Word(64n), Sm.Sem.load64(m4, Sm.Sem.addr32(p, 0)), Sm.Sem.load64(m2, Sm.Sem.addr32(p, 0)),
        Vl.Node.header(1, Vl.NodeKind.tup{}, Vl.NodeFlag.value(), 2),
        (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) :
          {Sm.Sem.load64(Sm.Sem.store64(Sm.Sem.store64(m2, Nat.add(p0, 8n), va), Nat.add(p0, 16n), vb), _) == Sm.Sem.load64(m2, _) : Word(64n)};
         Equal.trans(Word(64n),
           Sm.Sem.load64(Sm.Sem.store64(Sm.Sem.store64(m2, Nat.add(p0, 8n), va), Nat.add(p0, 16n), vb), p0),
           Sm.Sem.load64(Sm.Sem.store64(m2, Nat.add(p0, 8n), va), p0), Sm.Sem.load64(m2, p0),
           LP.LP.load64_store64_plus16(Sm.Sem.store64(m2, Nat.add(p0, 8n), va), p0, vb),
           LP.LP.load64_store64_plus8(m2, p0, va))),
        Bp.BirP.load64_store64_same(mem1, Sm.Sem.addr32(p, 0), hdr))
      +hld8 = Equal.trans(Word(64n), Sm.Sem.load64(m4, Sm.Sem.addr32(p, 8)), Sm.Sem.load64(m3, Sm.Sem.addr32(p, 8)), va,
        LP.LP.load64_store64_8_16(m3, p0, vb), Bp.BirP.load64_store64_same(m2, Sm.Sem.addr32(p, 8), va))
      +hld16 = Bp.BirP.load64_store64_same(m3, Sm.Sem.addr32(p, 16), vb)
      +hrela_m4 = BSp.val_rel_bound_weaken(labs, m4, ta, va, lo, hp, lo, hp2, Bp.BirP.lt_succ_self(lo), hp_le_hp2,
        BSp.val_rel_bound_frame_below(labs, mem, m4, ta, va, lo, hp, hag_m4_mem, hrela))
      +hrelb_m4 = BSp.val_rel_bound_weaken(labs, m4, tb, vb, lo, hp, lo, hp2, Bp.BirP.lt_succ_self(lo), hp_le_hp2,
        BSp.val_rel_bound_frame_below(labs, mem, m4, tb, vb, lo, hp, hag_m4_mem, hrelb))
      BSp.Or2.inl{(p, (m4, (hp2, (e_all, (hp_le_hp2, (hag_m4_mem,
        (1, ({==}, (halign, (hnn, (BSp.nat_le_trans(lo, hp, Sm.Sem.addr32(p, 0), hlo_hp, hp_le_p), (hp2_ge, (hld0,
          ((%Equal.sym(Word(64n), Sm.Sem.load64(m4, Sm.Sem.addr32(p, 8)), va, hld8) : BSp.ValRelBound(labs, m4, _, ta, lo, hp2); hrela_m4),
           (%Equal.sym(Word(64n), Sm.Sem.load64(m4, Sm.Sem.addr32(p, 16)), vb, hld16) : BSp.ValRelBound(labs, m4, _, tb, lo, hp2); hrelb_m4)))))))))))))))}
    case BSp.Or2.inr{(+mem1, hoom)}:
      +regs1 = Sm.Sem.reg_set(regs, dst, Word.zero(64n))
      +hdr = Lo.Lower.tup_header(Bk.Quan.Q1{})
      +body = Ir.Bir.do([
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}},
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, a_e},
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 16, b_e}
      ])
      +hcond = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
        Sm.Sem.reg_get(regs1, dst), Word.zero(64n), Bp.BirP.reg_get_set_same(regs, dst, Word.zero(64n)))
      BSp.Or2.inr{(mem1, BSp.exec_to_seq(~on_call,
        Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(2)}], dst},
        Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, body},
        regs, mem, regs1, mem1, Sm.Bir.Step.halt{1, mem1}, {==},
        BSp.exec_to_call_ret(~on_call, Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(2)}], dst, regs, mem, Word.zero(64n), mem1, hoom),
        BSp.exec_to_if_true(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, body,
          regs1, mem1, Sm.Bir.Step.halt{1, mem1}, hcond, BSp.exec_to_halt(~on_call, 1, regs1, mem1))))}

# Exact bit-level proof of `read_byte` in `Lower.emit_decode_bytes`!
def BSp.shl_put_zero(n: Nat) ->
  {Word.shl.put(n, False{}, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r},
        Word.shl.put(p, False{}, Word.zero(p)), Word.zero(p), BSp.shl_put_zero(p))

def BSp.shl_put_cat_zero_8(w: Word(8n), +z: Nat, +c: Bool) ->
  {Word.shl.put(Nat.add(8n, 1n+z), c, Sd.Word.cat(8n, 1n+z, w, Word.zero(1n+z)))
    == WCon{c, Sd.Word.cat(8n, z, w, Word.zero(z))} : Word(1n+Nat.add(8n, z))}:
  match w:
    case WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}}:
      Equal.cong(Word(z), Word(9n+z),
        r => WCon{c, WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, r}}}}}}}}},
        Word.shl.put(z, False{}, Word.zero(z)), Word.zero(z), BSp.shl_put_zero(z))

def BSp.shl_put_cat_zero_16.of(lo: Word(8n), +hi: Word(8n), +z: Nat, +c: Bool) ->
  {Word.shl.put(Nat.add(16n, 1n+z), c, Sd.Word.cat(16n, 1n+z, Sd.Word.cat(8n, 8n, lo, hi), Word.zero(1n+z)))
    == WCon{c, Sd.Word.cat(16n, z, Sd.Word.cat(8n, 8n, lo, hi), Word.zero(z))} : Word(1n+Nat.add(16n, z))}:
  match lo:
    case WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}}:
      Equal.cong(Word(9n+z), Word(17n+z),
        r => WCon{c, WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, r}}}}}}}},
        Word.shl.put(Nat.add(8n, 1n+z), x7, Sd.Word.cat(8n, 1n+z, hi, Word.zero(1n+z))),
        WCon{x7, Sd.Word.cat(8n, z, hi, Word.zero(z))},
        BSp.shl_put_cat_zero_8(hi, z, x7))

def BSp.shl_put_cat_zero_16(+w: Word(16n), +z: Nat, +c: Bool) ->
  {Word.shl.put(Nat.add(16n, 1n+z), c, Sd.Word.cat(16n, 1n+z, w, Word.zero(1n+z)))
    == WCon{c, Sd.Word.cat(16n, z, w, Word.zero(z))} : Word(1n+Nat.add(16n, z))}:
  +lo = Sd.Word.low(8n, 8n, w)
  +hi = Sd.Word.high(8n, 8n, w)
  %Bp.BirP.word_cat_low_high(8n, 8n, w) :
    {Word.shl.put(Nat.add(16n, 1n+z), c, Sd.Word.cat(16n, 1n+z, _, Word.zero(1n+z)))
      == WCon{c, Sd.Word.cat(16n, z, _, Word.zero(z))} : Word(1n+Nat.add(16n, z))}
  BSp.shl_put_cat_zero_16.of(lo, hi, z, c)

def BSp.shl_put_cat_zero_24.of(lo: Word(8n), +hi: Word(16n), +z: Nat, +c: Bool) ->
  {Word.shl.put(Nat.add(24n, 1n+z), c, Sd.Word.cat(24n, 1n+z, Sd.Word.cat(8n, 16n, lo, hi), Word.zero(1n+z)))
    == WCon{c, Sd.Word.cat(24n, z, Sd.Word.cat(8n, 16n, lo, hi), Word.zero(z))} : Word(1n+Nat.add(24n, z))}:
  match lo:
    case WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}}:
      Equal.cong(Word(17n+z), Word(25n+z),
        r => WCon{c, WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, r}}}}}}}},
        Word.shl.put(Nat.add(16n, 1n+z), x7, Sd.Word.cat(16n, 1n+z, hi, Word.zero(1n+z))),
        WCon{x7, Sd.Word.cat(16n, z, hi, Word.zero(z))},
        BSp.shl_put_cat_zero_16(hi, z, x7))

def BSp.shl_put_cat_zero_24(+w: Word(24n), +z: Nat, +c: Bool) ->
  {Word.shl.put(Nat.add(24n, 1n+z), c, Sd.Word.cat(24n, 1n+z, w, Word.zero(1n+z)))
    == WCon{c, Sd.Word.cat(24n, z, w, Word.zero(z))} : Word(1n+Nat.add(24n, z))}:
  +lo = Sd.Word.low(8n, 16n, w)
  +hi = Sd.Word.high(8n, 16n, w)
  %Bp.BirP.word_cat_low_high(8n, 16n, w) :
    {Word.shl.put(Nat.add(24n, 1n+z), c, Sd.Word.cat(24n, 1n+z, _, Word.zero(1n+z)))
      == WCon{c, Sd.Word.cat(24n, z, _, Word.zero(z))} : Word(1n+Nat.add(24n, z))}
  BSp.shl_put_cat_zero_24.of(lo, hi, z, c)

def BSp.shl_put_cat_zero_29.of(lo: Word(5n), +hi: Word(24n), +z: Nat, +c: Bool) ->
  {Word.shl.put(Nat.add(29n, 1n+z), c, Sd.Word.cat(29n, 1n+z, Sd.Word.cat(5n, 24n, lo, hi), Word.zero(1n+z)))
    == WCon{c, Sd.Word.cat(29n, z, Sd.Word.cat(5n, 24n, lo, hi), Word.zero(z))} : Word(1n+Nat.add(29n, z))}:
  match lo:
    case WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WNil{}}}}}}:
      Equal.cong(Word(25n+z), Word(30n+z),
        r => WCon{c, WCon{x0, WCon{x1, WCon{x2, WCon{x3, r}}}}},
        Word.shl.put(Nat.add(24n, 1n+z), x4, Sd.Word.cat(24n, 1n+z, hi, Word.zero(1n+z))),
        WCon{x4, Sd.Word.cat(24n, z, hi, Word.zero(z))},
        BSp.shl_put_cat_zero_24(hi, z, x4))

def BSp.shl_put_cat_zero_29(+w: Word(29n), +z: Nat, +c: Bool) ->
  {Word.shl.put(Nat.add(29n, 1n+z), c, Sd.Word.cat(29n, 1n+z, w, Word.zero(1n+z)))
    == WCon{c, Sd.Word.cat(29n, z, w, Word.zero(z))} : Word(1n+Nat.add(29n, z))}:
  +lo = Sd.Word.low(5n, 24n, w)
  +hi = Sd.Word.high(5n, 24n, w)
  %Bp.BirP.word_cat_low_high(5n, 24n, w) :
    {Word.shl.put(Nat.add(29n, 1n+z), c, Sd.Word.cat(29n, 1n+z, _, Word.zero(1n+z)))
      == WCon{c, Sd.Word.cat(29n, z, _, Word.zero(z))} : Word(1n+Nat.add(29n, z))}
  BSp.shl_put_cat_zero_29.of(lo, hi, z, c)

def BSp.shr_pad_cat_zero_30.of(lo: Word(6n), +hi: Word(24n), +z: Nat) ->
  {Word.shr.pad(Nat.add(30n, z), Sd.Word.cat(30n, z, Sd.Word.cat(6n, 24n, lo, hi), Word.zero(z)))
    == Sd.Word.cat(30n, 1n+z, Sd.Word.cat(6n, 24n, lo, hi), Word.zero(1n+z)) : Word(1n+Nat.add(30n, z))}:
  match lo:
    case WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WNil{}}}}}}}:
      Equal.cong(Word(25n+z), Word(31n+z),
        r => WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, r}}}}}},
        Word.shr.pad(Nat.add(24n, z), Sd.Word.cat(24n, z, hi, Word.zero(z))),
        Sd.Word.cat(24n, 1n+z, hi, Word.zero(1n+z)),
        BSp.shr_pad_cat_zero_24(hi, z))

def BSp.shr_pad_cat_zero_30(+w: Word(30n), +z: Nat) ->
  {Word.shr.pad(Nat.add(30n, z), Sd.Word.cat(30n, z, w, Word.zero(z)))
    == Sd.Word.cat(30n, 1n+z, w, Word.zero(1n+z)) : Word(1n+Nat.add(30n, z))}:
  +lo = Sd.Word.low(6n, 24n, w)
  +hi = Sd.Word.high(6n, 24n, w)
  %Bp.BirP.word_cat_low_high(6n, 24n, w) :
    {Word.shr.pad(Nat.add(30n, z), Sd.Word.cat(30n, z, _, Word.zero(z)))
      == Sd.Word.cat(30n, 1n+z, _, Word.zero(1n+z)) : Word(1n+Nat.add(30n, z))}
  BSp.shr_pad_cat_zero_30.of(lo, hi, z)

def BSp.shl2_cat30(rest30: Word(30n)) ->
  {Sm.Sem.shl_n(2n, Sd.Word.cat(30n, 34n, rest30, Word.zero(34n)))
    == WCon{False{}, WCon{False{}, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}} : Word(64n)}:
  match rest30:
    case WCon{+r0, +rt}:
      +h1 = Equal.cong(Word(63n), Word(64n), r => Word.shl(64n, WCon{False{}, r}),
        Word.shl.put(63n, r0, Sd.Word.cat(29n, 34n, rt, Word.zero(34n))),
        WCon{r0, Sd.Word.cat(29n, 33n, rt, Word.zero(33n))},
        BSp.shl_put_cat_zero_29(rt, 33n, r0))
      Equal.trans(Word(64n),
        Word.shl(64n, Word.shl(64n, WCon{r0, Sd.Word.cat(29n, 34n, rt, Word.zero(34n))})),
        Word.shl(64n, WCon{False{}, WCon{r0, Sd.Word.cat(29n, 33n, rt, Word.zero(33n))}}),
        WCon{False{}, WCon{False{}, WCon{r0, Sd.Word.cat(29n, 32n, rt, Word.zero(32n))}}},
        h1,
        Equal.cong(Word(63n), Word(64n), r => WCon{False{}, r},
          Word.shl.put(63n, False{}, WCon{r0, Sd.Word.cat(29n, 33n, rt, Word.zero(33n))}),
          WCon{False{}, WCon{r0, Sd.Word.cat(29n, 32n, rt, Word.zero(32n))}},
          Equal.cong(Word(62n), Word(63n), r => WCon{False{}, r},
            Word.shl.put(62n, r0, Sd.Word.cat(29n, 33n, rt, Word.zero(33n))),
            WCon{r0, Sd.Word.cat(29n, 32n, rt, Word.zero(32n))},
            BSp.shl_put_cat_zero_29(rt, 32n, r0))))

# `(addr >> 2) << 2` clears the low 2 bits of any 32-bit padded address `addr`!
def BSp.align4_addr(b0: Bool, +b1: Bool, +rest30: Word(30n)) ->
  {Sm.Sem.shl_n(2n, Sm.Sem.shr_n(2n, WCon{b0, WCon{b1, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}}))
    == WCon{False{}, WCon{False{}, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}} : Word(64n)}:
  +s1 = Equal.cong(Word(63n), Word(64n), r => Sm.Sem.shl_n(2n, Word.shr(64n, WCon{b1, r})),
    Word.shr.pad(62n, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))),
    Sd.Word.cat(30n, 33n, rest30, Word.zero(33n)),
    BSp.shr_pad_cat_zero_30(rest30, 32n))
  +s2 = Equal.cong(Word(64n), Word(64n), r => Sm.Sem.shl_n(2n, r),
    Word.shr.pad(63n, Sd.Word.cat(30n, 33n, rest30, Word.zero(33n))),
    Sd.Word.cat(30n, 34n, rest30, Word.zero(34n)),
    BSp.shr_pad_cat_zero_30(rest30, 33n))
  Equal.trans(Word(64n),
    Sm.Sem.shl_n(2n, Sm.Sem.shr_n(2n, WCon{b0, WCon{b1, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}})),
    Sm.Sem.shl_n(2n, Sd.Word.cat(30n, 34n, rest30, Word.zero(34n))),
    WCon{False{}, WCon{False{}, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}},
    Equal.trans(Word(64n),
      Sm.Sem.shl_n(2n, Sm.Sem.shr_n(2n, WCon{b0, WCon{b1, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}})),
      Sm.Sem.shl_n(2n, Word.shr.pad(63n, Sd.Word.cat(30n, 33n, rest30, Word.zero(33n)))),
      Sm.Sem.shl_n(2n, Sd.Word.cat(30n, 34n, rest30, Word.zero(34n))), s1, s2),
    BSp.shl2_cat30(rest30))

def BSp.word_and_255(+b: Word(8n), +hi: Word(56n)) ->
  {Word.and(64n, Sd.Word.cat(8n, 56n, b, hi), Lo.Lower.w64(255))
    == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)}:
  Equal.trans(Word(64n),
    Word.and(64n, Sd.Word.cat(8n, 56n, b, hi), Sd.Word.cat(8n, 56n, Bp.BirP.word_ones(8n), Word.zero(56n))),
    Sd.Word.cat(8n, 56n, Word.and(8n, b, Bp.BirP.word_ones(8n)), Word.and(56n, hi, Word.zero(56n))),
    Sd.Word.cat(8n, 56n, b, Word.zero(56n)),
    Bp.BirP.word_and_cat(8n, 56n, b, hi, Bp.BirP.word_ones(8n), Word.zero(56n)),
    (%Equal.sym(Word(8n), Word.and(8n, b, Bp.BirP.word_ones(8n)), b, Bp.BirP.word_and_ones(8n, b)) :
      {Sd.Word.cat(8n, 56n, _, Word.and(56n, hi, Word.zero(56n))) == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)};
     Equal.cong(Word(56n), Word(64n), r => Sd.Word.cat(8n, 56n, b, r),
       Word.and(56n, hi, Word.zero(56n)), Word.zero(56n), Bp.BirP.word_and_zero(56n, hi))))

def BSp.word_and_3(b0: Bool, b1: Bool, rest: Word(62n)) ->
  {Word.and(64n, WCon{b0, WCon{b1, rest}}, Lo.Lower.w64(3))
    == WCon{b0, WCon{b1, Word.zero(62n)}} : Word(64n)}:
  match b0 b1:
    case False{} False{}:
      Equal.cong(Word(62n), Word(64n), r => WCon{False{}, WCon{False{}, r}},
        Word.and(62n, rest, Word.zero(62n)), Word.zero(62n), Bp.BirP.word_and_zero(62n, rest))
    case True{} False{}:
      Equal.cong(Word(62n), Word(64n), r => WCon{True{}, WCon{False{}, r}},
        Word.and(62n, rest, Word.zero(62n)), Word.zero(62n), Bp.BirP.word_and_zero(62n, rest))
    case False{} True{}:
      Equal.cong(Word(62n), Word(64n), r => WCon{False{}, WCon{True{}, r}},
        Word.and(62n, rest, Word.zero(62n)), Word.zero(62n), Bp.BirP.word_and_zero(62n, rest))
    case True{} True{}:
      Equal.cong(Word(62n), Word(64n), r => WCon{True{}, WCon{True{}, r}},
        Word.and(62n, rest, Word.zero(62n)), Word.zero(62n), Bp.BirP.word_and_zero(62n, rest))

def BSp.cat_zero_0(b: Word(8n)) -> {Sd.Word.cat(8n, 0n, b, WNil{}) == b : Word(8n)}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def BSp.pick4_byte(b0: Bool, b1: Bool, c0: Word(8n), c1: Word(8n), c2: Word(8n), c3: Word(8n)) -> Word(8n):
  match b0 b1:
    case False{} False{}: c0
    case True{} False{}: c1
    case False{} True{}: c2
    case True{} True{}: c3

def BSp.word_to_nat_low2(b0: Bool, b1: Bool, +rest30: Word(30n), +mem: List<&2, Word(8n)>) ->
  {Sm.Sem.byte_get(mem, Word.to_nat(32n, WCon{b0, WCon{b1, rest30}}))
    == BSp.pick4_byte(b0, b1,
         Sm.Sem.byte_get(mem, Word.to_nat(32n, WCon{False{}, WCon{False{}, rest30}})),
         Sm.Sem.byte_get(mem, 1n+Word.to_nat(32n, WCon{False{}, WCon{False{}, rest30}})),
         Sm.Sem.byte_get(mem, 2n+Word.to_nat(32n, WCon{False{}, WCon{False{}, rest30}})),
         Sm.Sem.byte_get(mem, 3n+Word.to_nat(32n, WCon{False{}, WCon{False{}, rest30}}))) : Word(8n)}:
  match b0 b1:
    case False{} False{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case True{} True{}: {==}

def BSp.read_byte_exact.cases(b0: Bool, b1: Bool, +c0: Word(8n), +c1: Word(8n), +c2: Word(8n), +c3: Word(8n)) ->
  {Word.and(64n,
      Sm.Sem.shr_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, WCon{b0, WCon{b1, Word.zero(62n)}})),
        Sd.Word.pad(32n, 32n, Sd.Word.cat(8n, 24n, c0, Sd.Word.cat(8n, 16n, c1, Sd.Word.cat(8n, 8n, c2, c3))))),
      Lo.Lower.w64(255))
    == Sd.Word.cat(8n, 56n, BSp.pick4_byte(b0, b1, c0, c1, c2, c3), Word.zero(56n)) : Word(64n)}:
  match b0 b1:
    case False{} False{}:
      +w0 = Sd.Word.pad(32n, 32n, Sd.Word.cat(8n, 24n, c0, Sd.Word.cat(8n, 16n, c1, Sd.Word.cat(8n, 8n, c2, c3))))
      Equal.trans(Word(64n), Word.and(64n, w0, Lo.Lower.w64(255)),
        Word.and(64n, Sd.Word.cat(8n, 56n, c0, Sd.Word.cat(24n, 32n, Sd.Word.cat(8n, 16n, c1, Sd.Word.cat(8n, 8n, c2, c3)), Word.zero(32n))), Lo.Lower.w64(255)),
        Sd.Word.cat(8n, 56n, c0, Word.zero(56n)),
        Equal.cong(Word(64n), Word(64n), w => Word.and(64n, w, Lo.Lower.w64(255)), w0,
          Sd.Word.cat(8n, 56n, c0, Sd.Word.cat(24n, 32n, Sd.Word.cat(8n, 16n, c1, Sd.Word.cat(8n, 8n, c2, c3)), Word.zero(32n))),
          BSp.cat8_assoc_32(c0, c1, c2, c3)),
        BSp.word_and_255(c0, Sd.Word.cat(24n, 32n, Sd.Word.cat(8n, 16n, c1, Sd.Word.cat(8n, 8n, c2, c3)), Word.zero(32n))))
    case True{} False{}:
      +w0 = Sd.Word.pad(32n, 32n, Sd.Word.cat(8n, 24n, c0, Sd.Word.cat(8n, 16n, c1, Sd.Word.cat(8n, 8n, c2, c3))))
      +s1 = Equal.trans(Word(64n), Sm.Sem.shr_n(8n, w0),
        Sd.Word.cat(24n, 40n, Sd.Word.cat(8n, 16n, c1, Sd.Word.cat(8n, 8n, c2, c3)), Word.zero(40n)),
        Sd.Word.cat(8n, 56n, c1, Sd.Word.cat(16n, 40n, Sd.Word.cat(8n, 8n, c2, c3), Word.zero(40n))),
        Equal.trans(Word(64n), Sm.Sem.shr_n(8n, w0),
          Sm.Sem.shr_n(8n, Sd.Word.cat(8n, 56n, c0, Sd.Word.cat(24n, 32n, Sd.Word.cat(8n, 16n, c1, Sd.Word.cat(8n, 8n, c2, c3)), Word.zero(32n)))),
          Sd.Word.cat(24n, 40n, Sd.Word.cat(8n, 16n, c1, Sd.Word.cat(8n, 8n, c2, c3)), Word.zero(40n)),
          Equal.cong(Word(64n), Word(64n), w => Sm.Sem.shr_n(8n, w), w0,
            Sd.Word.cat(8n, 56n, c0, Sd.Word.cat(24n, 32n, Sd.Word.cat(8n, 16n, c1, Sd.Word.cat(8n, 8n, c2, c3)), Word.zero(32n))),
            BSp.cat8_assoc_32(c0, c1, c2, c3)),
          BSp.shr8_32(c0, Sd.Word.cat(8n, 16n, c1, Sd.Word.cat(8n, 8n, c2, c3)))),
        BSp.cat8_24_split(c1, c2, c3))
      Equal.trans(Word(64n), Word.and(64n, Sm.Sem.shr_n(8n, w0), Lo.Lower.w64(255)),
        Word.and(64n, Sd.Word.cat(8n, 56n, c1, Sd.Word.cat(16n, 40n, Sd.Word.cat(8n, 8n, c2, c3), Word.zero(40n))), Lo.Lower.w64(255)),
        Sd.Word.cat(8n, 56n, c1, Word.zero(56n)),
        Equal.cong(Word(64n), Word(64n), w => Word.and(64n, w, Lo.Lower.w64(255)), Sm.Sem.shr_n(8n, w0),
          Sd.Word.cat(8n, 56n, c1, Sd.Word.cat(16n, 40n, Sd.Word.cat(8n, 8n, c2, c3), Word.zero(40n))), s1),
        BSp.word_and_255(c1, Sd.Word.cat(16n, 40n, Sd.Word.cat(8n, 8n, c2, c3), Word.zero(40n))))
    case False{} True{}:
      +w0 = Sd.Word.pad(32n, 32n, Sd.Word.cat(8n, 24n, c0, Sd.Word.cat(8n, 16n, c1, Sd.Word.cat(8n, 8n, c2, c3))))
      +s1 = Equal.trans(Word(64n), Sm.Sem.shr_n(8n, w0),
        Sd.Word.cat(24n, 40n, Sd.Word.cat(8n, 16n, c1, Sd.Word.cat(8n, 8n, c2, c3)), Word.zero(40n)),
        Sd.Word.cat(8n, 56n, c1, Sd.Word.cat(16n, 40n, Sd.Word.cat(8n, 8n, c2, c3), Word.zero(40n))),
        Equal.trans(Word(64n), Sm.Sem.shr_n(8n, w0),
          Sm.Sem.shr_n(8n, Sd.Word.cat(8n, 56n, c0, Sd.Word.cat(24n, 32n, Sd.Word.cat(8n, 16n, c1, Sd.Word.cat(8n, 8n, c2, c3)), Word.zero(32n)))),
          Sd.Word.cat(24n, 40n, Sd.Word.cat(8n, 16n, c1, Sd.Word.cat(8n, 8n, c2, c3)), Word.zero(40n)),
          Equal.cong(Word(64n), Word(64n), w => Sm.Sem.shr_n(8n, w), w0,
            Sd.Word.cat(8n, 56n, c0, Sd.Word.cat(24n, 32n, Sd.Word.cat(8n, 16n, c1, Sd.Word.cat(8n, 8n, c2, c3)), Word.zero(32n))),
            BSp.cat8_assoc_32(c0, c1, c2, c3)),
          BSp.shr8_32(c0, Sd.Word.cat(8n, 16n, c1, Sd.Word.cat(8n, 8n, c2, c3)))),
        BSp.cat8_24_split(c1, c2, c3))
      +s2 = Equal.trans(Word(64n), Sm.Sem.shr_n(16n, w0), Sm.Sem.shr_n(8n, Sm.Sem.shr_n(8n, w0)),
        Sd.Word.cat(8n, 56n, c2, Sd.Word.cat(8n, 48n, c3, Word.zero(48n))),
        BSp.shr_n_add(8n, 8n, w0),
        Equal.trans(Word(64n), Sm.Sem.shr_n(8n, Sm.Sem.shr_n(8n, w0)),
          Sd.Word.cat(16n, 48n, Sd.Word.cat(8n, 8n, c2, c3), Word.zero(48n)),
          Sd.Word.cat(8n, 56n, c2, Sd.Word.cat(8n, 48n, c3, Word.zero(48n))),
          Equal.trans(Word(64n), Sm.Sem.shr_n(8n, Sm.Sem.shr_n(8n, w0)),
            Sm.Sem.shr_n(8n, Sd.Word.cat(8n, 56n, c1, Sd.Word.cat(16n, 40n, Sd.Word.cat(8n, 8n, c2, c3), Word.zero(40n)))),
            Sd.Word.cat(16n, 48n, Sd.Word.cat(8n, 8n, c2, c3), Word.zero(48n)),
            Equal.cong(Word(64n), Word(64n), w => Sm.Sem.shr_n(8n, w), Sm.Sem.shr_n(8n, w0),
              Sd.Word.cat(8n, 56n, c1, Sd.Word.cat(16n, 40n, Sd.Word.cat(8n, 8n, c2, c3), Word.zero(40n))), s1),
            BSp.shr8_24(c1, Sd.Word.cat(8n, 8n, c2, c3))),
          BSp.cat8_16_split(c2, c3)))
      Equal.trans(Word(64n), Word.and(64n, Sm.Sem.shr_n(16n, w0), Lo.Lower.w64(255)),
        Word.and(64n, Sd.Word.cat(8n, 56n, c2, Sd.Word.cat(8n, 48n, c3, Word.zero(48n))), Lo.Lower.w64(255)),
        Sd.Word.cat(8n, 56n, c2, Word.zero(56n)),
        Equal.cong(Word(64n), Word(64n), w => Word.and(64n, w, Lo.Lower.w64(255)), Sm.Sem.shr_n(16n, w0),
          Sd.Word.cat(8n, 56n, c2, Sd.Word.cat(8n, 48n, c3, Word.zero(48n))), s2),
        BSp.word_and_255(c2, Sd.Word.cat(8n, 48n, c3, Word.zero(48n))))
    case True{} True{}:
      +w0 = Sd.Word.pad(32n, 32n, Sd.Word.cat(8n, 24n, c0, Sd.Word.cat(8n, 16n, c1, Sd.Word.cat(8n, 8n, c2, c3))))
      Equal.trans(Word(64n), Word.and(64n, Sm.Sem.shr_n(24n, w0), Lo.Lower.w64(255)),
        Word.and(64n, Sd.Word.cat(8n, 56n, c3, Word.zero(56n)), Lo.Lower.w64(255)),
        Sd.Word.cat(8n, 56n, c3, Word.zero(56n)),
        Equal.cong(Word(64n), Word(64n), w => Word.and(64n, w, Lo.Lower.w64(255)), Sm.Sem.shr_n(24n, w0),
          Sd.Word.cat(8n, 56n, c3, Word.zero(56n)), BSp.shr24_bytes(c0, c1, c2, c3)),
        BSp.word_and_255(c3, Word.zero(56n)))

def BSp.read_byte_val(+mem: List<&2, Word(8n)>, +addr: Word(64n)) -> Word(64n):
  +t2 = Sm.Sem.shl_n(2n, Sm.Sem.shr_n(2n, addr))
  +sh = Sm.Sem.shl_n(3n, Word.and(64n, addr, Lo.Lower.w64(3)))
  Word.and(64n, Sm.Sem.shr_n(Sm.Sem.shift_amt(sh), Sm.Sem.load32(mem, Sm.Sem.addr32(t2, 0))), Lo.Lower.w64(255))

# Exact 4-alignment byte-read theorem: for EVERY 32-bit address `addr` (all 4 alignments mod 4),
# `(load32((addr >> 2) << 2, 0) >> ((addr & 3) << 3)) & 255 == pad(8, 56, byte_get(mem, addr32(addr, 0)))`!
def BSp.read_byte_exact.bits(
  +mem: List<&2, Word(8n)>, +b0: Bool, +b1: Bool, +rest30: Word(30n)
) ->
  {BSp.read_byte_val(mem, WCon{b0, WCon{b1, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}})
    == Sd.Word.cat(8n, 56n, Sm.Sem.byte_get(mem, Sm.Sem.addr32(WCon{b0, WCon{b1, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}}, 0)), Word.zero(56n)) : Word(64n)}:
  +base = Word.to_nat(32n, WCon{False{}, WCon{False{}, rest30}})
  +c0 = Sm.Sem.byte_get(mem, base)
  +c1 = Sm.Sem.byte_get(mem, 1n+base)
  +c2 = Sm.Sem.byte_get(mem, 2n+base)
  +c3 = Sm.Sem.byte_get(mem, 3n+base)
  +t2_ex = {WCon{False{}, WCon{False{}, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}} : Word(64n)}
  +ht2 = BSp.align4_addr(b0, b1, rest30)
  +ht2_addr = Equal.trans(Nat, Sm.Sem.addr32(t2_ex, 0), Word.to_nat(32n, Sd.Word.low(32n, 32n, t2_ex)), base,
    LP.LP.addr32_zero(t2_ex),
    Equal.cong(Word(32n), Nat, w => Word.to_nat(32n, w), Sd.Word.low(32n, 32n, t2_ex), WCon{False{}, WCon{False{}, rest30}},
      Equal.cong(Word(30n), Word(32n), w => WCon{False{}, WCon{False{}, w}},
        Sd.Word.low(30n, 32n, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))), rest30,
        LP.LP.low_cat(30n, 32n, rest30, Word.zero(32n)))))
  +hld_t2 = Equal.trans(Word(64n), Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.shl_n(2n, Sm.Sem.shr_n(2n, WCon{b0, WCon{b1, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}})), 0)),
    Sm.Sem.load32(mem, base),
    Sd.Word.pad(32n, 32n, Sd.Word.cat(8n, 24n, c0, Sd.Word.cat(8n, 16n, c1, Sd.Word.cat(8n, 8n, c2, c3)))),
    Equal.cong(Nat, Word(64n), a => Sm.Sem.load32(mem, a),
      Sm.Sem.addr32(Sm.Sem.shl_n(2n, Sm.Sem.shr_n(2n, WCon{b0, WCon{b1, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}})), 0), base,
      Equal.trans(Nat, Sm.Sem.addr32(Sm.Sem.shl_n(2n, Sm.Sem.shr_n(2n, WCon{b0, WCon{b1, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}})), 0),
        Sm.Sem.addr32(t2_ex, 0), base,
        Equal.cong(Word(64n), Nat, w => Sm.Sem.addr32(w, 0), Sm.Sem.shl_n(2n, Sm.Sem.shr_n(2n, WCon{b0, WCon{b1, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}})), t2_ex, ht2),
        ht2_addr)),
    Equal.cong(Word(8n), Word(64n), r => Sd.Word.pad(32n, 32n, Sd.Word.cat(8n, 24n, c0, Sd.Word.cat(8n, 16n, c1, Sd.Word.cat(8n, 8n, c2, r)))),
      Sd.Word.cat(8n, 0n, c3, WNil{}), c3, BSp.cat_zero_0(c3)))
  +hsh_eq = Equal.cong(Word(64n), Nat, w => Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, w)),
    Word.and(64n, WCon{b0, WCon{b1, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}}, Lo.Lower.w64(3)),
    WCon{b0, WCon{b1, Word.zero(62n)}},
    BSp.word_and_3(b0, b1, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))))
  +haddr_nat = Equal.trans(Nat, Sm.Sem.addr32(WCon{b0, WCon{b1, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}}, 0),
    Word.to_nat(32n, Sd.Word.low(32n, 32n, WCon{b0, WCon{b1, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}})),
    Word.to_nat(32n, WCon{b0, WCon{b1, rest30}}),
    LP.LP.addr32_zero(WCon{b0, WCon{b1, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}}),
    Equal.cong(Word(30n), Nat, w => Word.to_nat(32n, WCon{b0, WCon{b1, w}}),
      Sd.Word.low(30n, 32n, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))), rest30,
      LP.LP.low_cat(30n, 32n, rest30, Word.zero(32n))))
  %Equal.sym(Word(64n), Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.shl_n(2n, Sm.Sem.shr_n(2n, WCon{b0, WCon{b1, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}})), 0)),
    Sd.Word.pad(32n, 32n, Sd.Word.cat(8n, 24n, c0, Sd.Word.cat(8n, 16n, c1, Sd.Word.cat(8n, 8n, c2, c3)))), hld_t2) :
    {Word.and(64n, Sm.Sem.shr_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Word.and(64n, WCon{b0, WCon{b1, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}}, Lo.Lower.w64(3)))), _), Lo.Lower.w64(255))
      == Sd.Word.cat(8n, 56n, Sm.Sem.byte_get(mem, Sm.Sem.addr32(WCon{b0, WCon{b1, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}}, 0)), Word.zero(56n)) : Word(64n)}
  %Equal.sym(Nat, Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Word.and(64n, WCon{b0, WCon{b1, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}}, Lo.Lower.w64(3)))),
    Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, WCon{b0, WCon{b1, Word.zero(62n)}})), hsh_eq) :
    {Word.and(64n, Sm.Sem.shr_n(_, Sd.Word.pad(32n, 32n, Sd.Word.cat(8n, 24n, c0, Sd.Word.cat(8n, 16n, c1, Sd.Word.cat(8n, 8n, c2, c3))))), Lo.Lower.w64(255))
      == Sd.Word.cat(8n, 56n, Sm.Sem.byte_get(mem, Sm.Sem.addr32(WCon{b0, WCon{b1, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}}, 0)), Word.zero(56n)) : Word(64n)}
  %Equal.sym(Nat, Sm.Sem.addr32(WCon{b0, WCon{b1, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}}, 0), Word.to_nat(32n, WCon{b0, WCon{b1, rest30}}), haddr_nat) :
    {Word.and(64n, Sm.Sem.shr_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, WCon{b0, WCon{b1, Word.zero(62n)}})),
      Sd.Word.pad(32n, 32n, Sd.Word.cat(8n, 24n, c0, Sd.Word.cat(8n, 16n, c1, Sd.Word.cat(8n, 8n, c2, c3))))), Lo.Lower.w64(255))
      == Sd.Word.cat(8n, 56n, Sm.Sem.byte_get(mem, _), Word.zero(56n)) : Word(64n)}
  %Equal.sym(Word(8n), Sm.Sem.byte_get(mem, Word.to_nat(32n, WCon{b0, WCon{b1, rest30}})), BSp.pick4_byte(b0, b1, c0, c1, c2, c3),
    BSp.word_to_nat_low2(b0, b1, rest30, mem)) :
    {Word.and(64n, Sm.Sem.shr_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, WCon{b0, WCon{b1, Word.zero(62n)}})),
      Sd.Word.pad(32n, 32n, Sd.Word.cat(8n, 24n, c0, Sd.Word.cat(8n, 16n, c1, Sd.Word.cat(8n, 8n, c2, c3))))), Lo.Lower.w64(255))
      == Sd.Word.cat(8n, 56n, _, Word.zero(56n)) : Word(64n)}
  BSp.read_byte_exact.cases(b0, b1, c0, c1, c2, c3)

def BSp.read_byte_exact.w32(+mem: List<&2, Word(8n)>, lo: Word(32n)) ->
  {BSp.read_byte_val(mem, Sd.Word.cat(32n, 32n, lo, Word.zero(32n)))
    == Sd.Word.cat(8n, 56n, Sm.Sem.byte_get(mem, Sm.Sem.addr32(Sd.Word.cat(32n, 32n, lo, Word.zero(32n)), 0)), Word.zero(56n)) : Word(64n)}:
  match lo:
    case WCon{b0, WCon{b1, rest30}}:
      BSp.read_byte_exact.bits(mem, b0, b1, rest30)

def BSp.read_byte_exact(+mem: List<&2, Word(8n)>, +addr: Word(64n),
  hhi: {Sd.Word.high(32n, 32n, addr) == Word.zero(32n) : Word(32n)}
) ->
  {BSp.read_byte_val(mem, addr)
    == Sd.Word.cat(8n, 56n, Sm.Sem.byte_get(mem, Sm.Sem.addr32(addr, 0)), Word.zero(56n)) : Word(64n)}:
  +lo = Sd.Word.low(32n, 32n, addr)
  +haddr = Equal.trans(Word(64n), addr, Sd.Word.cat(32n, 32n, lo, Sd.Word.high(32n, 32n, addr)),
    Sd.Word.cat(32n, 32n, lo, Word.zero(32n)),
    Equal.sym(Word(64n), Sd.Word.cat(32n, 32n, lo, Sd.Word.high(32n, 32n, addr)), addr, Bp.BirP.word_cat_low_high(32n, 32n, addr)),
    Equal.cong(Word(32n), Word(64n), h => Sd.Word.cat(32n, 32n, lo, h), Sd.Word.high(32n, 32n, addr), Word.zero(32n), hhi))
  %Equal.sym(Word(64n), addr, Sd.Word.cat(32n, 32n, lo, Word.zero(32n)), haddr) :
    {BSp.read_byte_val(mem, _) == Sd.Word.cat(8n, 56n, Sm.Sem.byte_get(mem, Sm.Sem.addr32(_, 0)), Word.zero(56n)) : Word(64n)}
  BSp.read_byte_exact.w32(mem, lo)


# --- 3.3 `Lower.emit_decode_bytes` Soundness ---

def BSp.nat_lt_plus(+k: Nat, +b: Nat) -> {Nat.is_lt(b, 1n+Nat.add(k, b)) == True{} : Bool}:
  match k:
    case 0n: Bp.BirP.lt_succ_self(b)
    case 1n+p: Bp.BirP.lt_step(b, 1n+Nat.add(p, b), BSp.nat_lt_plus(p, b))

def BSp.decode_read_byte_stmt(+ptr_r: Nat, +tmp_base: Nat) -> Ir.Bir.Stmt:
  +i_r = tmp_base
  +byte_r = {1n+tmp_base : Nat}
  +t1_r = {5n+tmp_base : Nat}
  +t2_r = {6n+tmp_base : Nat}
  Ir.Bir.do([
    Ir.Bir.Stmt.set{t1_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{ptr_r}, Ir.Bir.Expr.get{i_r}}},
    Ir.Bir.Stmt.set{t2_r, Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{t1_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(2)}}},
    Ir.Bir.Stmt.set{byte_r, Ir.Bir.Expr.op{Ir.Bir.Op.and{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{},
        Ir.Bir.Expr.load32{Ir.Bir.Expr.get{t2_r}, 0},
        Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
          Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{t1_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}},
          Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(255)}}}
  ])

def BSp.decode_read_byte_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ptr_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +ptr_w: Word(64n), +i_w: Word(64n),
  +hptr: {Sm.Sem.reg_get(regs, ptr_r) == ptr_w : Word(64n)},
  +hi: {Sm.Sem.reg_get(regs, tmp_base) == i_w : Word(64n)},
  +hhi: {Sd.Word.high(32n, 32n, Word.add(64n, ptr_w, i_w)) == Word.zero(32n) : Word(32n)}
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.And2(BSp.ExecTo(~on_call, BSp.decode_read_byte_stmt(ptr_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs2, mem}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs2, regs, 1n+tmp_base),
               {Sm.Sem.reg_get(regs2, 1n+tmp_base)
                 == Sd.Word.cat(8n, 56n, Sm.Sem.byte_get(mem, Sm.Sem.addr32(Word.add(64n, ptr_w, i_w), 0)), Word.zero(56n)) : Word(64n)}))):
  +t1_r = {5n+tmp_base : Nat}
  +t2_r = {6n+tmp_base : Nat}
  +byte_r = {1n+tmp_base : Nat}
  +addr = Word.add(64n, ptr_w, i_w)
  +t2_v = Sm.Sem.shl_n(2n, Sm.Sem.shr_n(2n, addr))
  +b_val = Sd.Word.cat(8n, 56n, Sm.Sem.byte_get(mem, Sm.Sem.addr32(addr, 0)), Word.zero(56n))
  +regs1 = Sm.Sem.reg_set(regs, t1_r, addr)
  +regs2 = Sm.Sem.reg_set(regs1, t2_r, t2_v)
  +regs3 = Sm.Sem.reg_set(regs2, byte_r, b_val)
  +h_add = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs, ptr_r), ptr_w, hptr) :
    {Word.add(64n, _, Sm.Sem.reg_get(regs, tmp_base)) == addr : Word(64n)};
    Equal.cong(Word(64n), Word(64n), w => Word.add(64n, ptr_w, w), Sm.Sem.reg_get(regs, tmp_base), i_w, hi)) :
    {Word.add(64n, Sm.Sem.reg_get(regs, ptr_r), Sm.Sem.reg_get(regs, tmp_base)) == addr : Word(64n)}}
  +e1 = {(%h_add : BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{t1_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{ptr_r}, Ir.Bir.Expr.get{tmp_base}}},
      regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, t1_r, _), mem});
    BSp.exec_to_set(~on_call, t1_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{ptr_r}, Ir.Bir.Expr.get{tmp_base}}, regs, mem)) :
    BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{t1_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{ptr_r}, Ir.Bir.Expr.get{tmp_base}}},
      regs, mem, Sm.Bir.Step.cont{regs1, mem})}
  +ht1_1 = Bp.BirP.reg_get_set_same(regs, t1_r, addr)
  +h_t2 = Equal.cong(Word(64n), Word(64n), w => Sm.Sem.shl_n(2n, Sm.Sem.shr_n(2n, w)),
    Sm.Sem.reg_get(regs1, t1_r), addr, ht1_1)
  +s2 = {Ir.Bir.Stmt.set{t2_r, Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
    Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{t1_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
    Ir.Bir.Expr.const64{Lo.Lower.w64(2)}}} : Ir.Bir.Stmt}
  +e2 = {(%h_t2 : BSp.ExecTo(~on_call, s2, regs1, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, t2_r, _), mem});
    BSp.exec_to_set(~on_call, t2_r, Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{t1_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(2)}}, regs1, mem)) :
    BSp.ExecTo(~on_call, s2, regs1, mem, Sm.Bir.Step.cont{regs2, mem})}
  +ht2_2 = Bp.BirP.reg_get_set_same(regs1, t2_r, t2_v)
  +hne_t2_t1 = Bp.BirP.lt_ne(t1_r, t2_r, Bp.BirP.lt_succ_self(t1_r))
  +ht1_2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, t1_r), Sm.Sem.reg_get(regs1, t1_r), addr,
    Bp.BirP.reg_get_set_other(regs1, t2_r, t1_r, t2_v)(hne_t2_t1), ht1_1)
  +e_byte_expr = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{},
      Ir.Bir.Expr.load32{Ir.Bir.Expr.get{t2_r}, 0},
      Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
        Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{t1_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}},
        Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}},
    Ir.Bir.Expr.const64{Lo.Lower.w64(255)}} : Ir.Bir.Expr}
  +h_bval = Equal.trans(Word(64n), Sm.Sem.eval_expr(e_byte_expr, regs2, mem), BSp.read_byte_val(mem, addr), b_val,
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs2, t2_r), t2_v, ht2_2) :
      {Word.and(64n, Sm.Sem.shr_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Word.and(64n, Sm.Sem.reg_get(regs2, t1_r), Lo.Lower.w64(3)))),
        Sm.Sem.load32(mem, Sm.Sem.addr32(_, 0))), Lo.Lower.w64(255)) == BSp.read_byte_val(mem, addr) : Word(64n)};
     Equal.cong(Word(64n), Word(64n), w => Word.and(64n, Sm.Sem.shr_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Word.and(64n, w, Lo.Lower.w64(3)))),
       Sm.Sem.load32(mem, Sm.Sem.addr32(t2_v, 0))), Lo.Lower.w64(255)),
       Sm.Sem.reg_get(regs2, t1_r), addr, ht1_2)),
    BSp.read_byte_exact(mem, addr, hhi))
  +s3 = {Ir.Bir.Stmt.set{byte_r, e_byte_expr} : Ir.Bir.Stmt}
  +e3 = {(%h_bval : BSp.ExecTo(~on_call, s3, regs2, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs2, byte_r, _), mem});
    BSp.exec_to_set(~on_call, byte_r, e_byte_expr, regs2, mem)) :
    BSp.ExecTo(~on_call, s3, regs2, mem, Sm.Bir.Step.cont{regs3, mem})}
  +e_all = BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.set{t1_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{ptr_r}, Ir.Bir.Expr.get{tmp_base}}},
    Ir.Bir.Stmt.seq{s2, s3}, regs, mem, regs1, mem, Sm.Bir.Step.cont{regs3, mem}, {==},
    e1, BSp.exec_to_seq(~on_call, s2, s3, regs1, mem, regs2, mem, Sm.Bir.Step.cont{regs3, mem}, {==}, e2, e3))
  +hag = BSp.regs_agree_below_trans(regs3, regs2, regs, 1n+tmp_base,
    BSp.regs_agree_below_set_above(regs2, byte_r, b_val, 1n+tmp_base, Bp.BirP.lt_succ_self(1n+tmp_base)),
    BSp.regs_agree_below_trans(regs2, regs1, regs, 1n+tmp_base,
      BSp.regs_agree_below_set_above(regs1, t2_r, t2_v, 1n+tmp_base, BSp.nat_lt_plus(5n, 1n+tmp_base)),
      BSp.regs_agree_below_set_above(regs, t1_r, addr, 1n+tmp_base, BSp.nat_lt_plus(4n, 1n+tmp_base))))
  (regs3, (e_all, (hag, Bp.BirP.reg_get_set_same(regs2, byte_r, b_val))))

# Bit extraction: `is_nonzero((WCon{bit, r} & 1)) == bit`!
def BSp.bit_mask_nonzero(bit: Bool, r: Word(63n)) ->
  {Sm.Sem.is_nonzero(Word.and(64n, WCon{bit, r}, Lo.Lower.w64(1))) == bit : Bool}:
  match bit:
    case False{}:
      Equal.cong(Word(63n), Bool, w => Sm.Sem.is_nonzero(WCon{False{}, w}),
        Word.and(63n, r, Word.zero(63n)), Word.zero(63n), Bp.BirP.word_and_zero(63n, r))
    case True{}:
      Equal.cong(Word(63n), Bool, w => Sm.Sem.is_nonzero(WCon{True{}, w}),
        Word.and(63n, r, Word.zero(63n)), Word.zero(63n), Bp.BirP.word_and_zero(63n, r))

def BSp.decode_bit_body_stmt(+tmp_base: Nat) -> Ir.Bir.Stmt:
  +byte_r = {1n+tmp_base : Nat}
  +bit_k_r = {2n+tmp_base : Nat}
  +word_r = {3n+tmp_base : Nat}
  +bit_r = {4n+tmp_base : Nat}
  +t1_r = {5n+tmp_base : Nat}
  +t2_r = {6n+tmp_base : Nat}
  Ir.Bir.do([
    Ir.Bir.Stmt.set{bit_k_r, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{bit_k_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.and{},
        Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{byte_r}, Ir.Bir.Expr.get{bit_k_r}},
        Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
      Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.true()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), bit_r),
      Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.false()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), bit_r)
    },
    Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{word_r}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), t1_r),
    Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{bit_r}, Ir.Bir.Expr.get{t1_r}, t2_r),
    Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.wcon()), Ir.Bir.Expr.get{t2_r}, word_r)
  ])

def BSp.decode_bit_loop_stmt(+tmp_base: Nat) -> Ir.Bir.Stmt:
  +bit_k_r = {2n+tmp_base : Nat}
  +word_r = {3n+tmp_base : Nat}
  Ir.Bir.do([
    Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.wnil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), word_r),
    Ir.Bir.Stmt.set{bit_k_r, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
    Ir.Bir.Stmt.while{
      Ir.Bir.Expr.get{bit_k_r},
      BSp.decode_bit_body_stmt(tmp_base)
    }
  ])

def BSp.decode_cons_byte_stmt(+dst_r: Nat, +tmp_base: Nat) -> Ir.Bir.Stmt:
  +word_r = {3n+tmp_base : Nat}
  +t1_r = {5n+tmp_base : Nat}
  +t2_r = {6n+tmp_base : Nat}
  Ir.Bir.do([
    Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{dst_r}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), t1_r),
    Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{word_r}, Ir.Bir.Expr.get{t1_r}, t2_r),
    Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.con()), Ir.Bir.Expr.get{t2_r}, dst_r)
  ])

def BSp.DecodeBitIterOutcome(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +tmp_base: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +k_w: Word(64n), +n: Nat, +bit: Bool, +w: Word(n), +lo: Nat, +hp: Nat
) -> Data:
  BSp.Or2<
    LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.Exists2(Nat, hp2 =>
      LP.LP.And2(BSp.ExecTo(~on_call, BSp.decode_bit_body_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs2, mem2}),
      LP.LP.And2(BSp.RegsAgreeBelow(regs2, regs, 2n+tmp_base),
      LP.LP.And2({Sm.Sem.reg_get(regs2, 2n+tmp_base) == k_w : Word(64n)},
      LP.LP.And2({Nat.is_lt(hp, 1n+hp2) == True{} : Bool},
      LP.LP.And2(BSp.MemAgreeBelow(mem2, mem, hp),
                 BSp.ValRelBound(labs, mem2, Sm.Sem.reg_get(regs2, 3n+tmp_base), Pg.Program.word(1n+n, WCon{bit, w}), lo, hp2))))))))),
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
      BSp.ExecTo(~on_call, BSp.decode_bit_body_stmt(tmp_base), regs, mem, Sm.Bir.Step.halt{1, mem2}))>

# Helper: chain the 3 tuple allocations `(word, ()), (bit, t1), (WCon, t2)` after `bit_r` is built!
def BSp.decode_bit_pack.s3(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +p1: Word(64n), +m1: List<&2, Word(8n)>, +hp1: Nat,
  +p2: Word(64n), +m2: List<&2, Word(8n)>, +hp2: Nat,
  +n: Nat, +bit: Bool, +w: Word(n), +lo: Nat, +hp: Nat,
  +e1: BSp.ExecTo(~on_call, Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{3n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 5n+tmp_base),
         regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 5n+tmp_base, p1), m1}),
  +hhp1: {Nat.is_lt(hp, 1n+hp1) == True{} : Bool},
  +hag1: BSp.MemAgreeBelow(m1, mem, hp),
  +e2: BSp.ExecTo(~on_call, Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.get{5n+tmp_base}, 6n+tmp_base),
         Sm.Sem.reg_set(regs, 5n+tmp_base, p1), m1, Sm.Bir.Step.cont{Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 5n+tmp_base, p1), 6n+tmp_base, p2), m2}),
  +hhp2: {Nat.is_lt(hp1, 1n+hp2) == True{} : Bool},
  +hag2: BSp.MemAgreeBelow(m2, m1, hp1),
  r3: BSp.AllocTupOutcome(~on_call, labs,
        Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.wcon()), Ir.Bir.Expr.get{6n+tmp_base}, 3n+tmp_base),
        3n+tmp_base, Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 5n+tmp_base, p1), 6n+tmp_base, p2), m2,
        Pg.Program.word(1n+n, WCon{bit, w}), lo, hp2)
) ->
  BSp.Or2<
    LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.Exists2(Nat, hp3 =>
      LP.LP.And2(BSp.ExecTo(~on_call,
                   Ir.Bir.do([
                     Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{3n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 5n+tmp_base),
                     Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.get{5n+tmp_base}, 6n+tmp_base),
                     Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.wcon()), Ir.Bir.Expr.get{6n+tmp_base}, 3n+tmp_base)
                   ]), regs, mem, Sm.Bir.Step.cont{regs2, mem2}),
      LP.LP.And2(BSp.RegsAgreeBelow(regs2, regs, 3n+tmp_base),
      LP.LP.And2({Nat.is_lt(hp, 1n+hp3) == True{} : Bool},
      LP.LP.And2(BSp.MemAgreeBelow(mem2, mem, hp),
                 BSp.ValRelBound(labs, mem2, Sm.Sem.reg_get(regs2, 3n+tmp_base), Pg.Program.word(1n+n, WCon{bit, w}), lo, hp3)))))))),
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
      BSp.ExecTo(~on_call,
        Ir.Bir.do([
          Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{3n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 5n+tmp_base),
          Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.get{5n+tmp_base}, 6n+tmp_base),
          Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.wcon()), Ir.Bir.Expr.get{6n+tmp_base}, 3n+tmp_base)
        ]), regs, mem, Sm.Bir.Step.halt{1, mem2}))>:
  match r3:
    case BSp.Or2.inr{(+mh, eh)}:
      +s1 = Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{3n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 5n+tmp_base)
      +s2 = Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.get{5n+tmp_base}, 6n+tmp_base)
      +s3 = Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.wcon()), Ir.Bir.Expr.get{6n+tmp_base}, 3n+tmp_base)
      +regs1 = Sm.Sem.reg_set(regs, 5n+tmp_base, p1)
      +regs2 = Sm.Sem.reg_set(regs1, 6n+tmp_base, p2)
      BSp.Or2.inr{(mh, BSp.exec_to_seq(~on_call, s1, Ir.Bir.Stmt.seq{s2, s3}, regs, mem, regs1, m1, Sm.Bir.Step.halt{1, mh}, {==},
        e1, BSp.exec_to_seq(~on_call, s2, s3, regs1, m1, regs2, m2, Sm.Bir.Step.halt{1, mh}, {==}, e2, eh)))}
    case BSp.Or2.inl{ok3}:
      (+p3, u1) = ok3
      (+m3, u2) = u1
      (+hp3, u3) = u2
      (e3, u4) = u3
      (+hhp3, u5) = u4
      (hag3, hrel3) = u5
      +s1 = Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{3n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 5n+tmp_base)
      +s2 = Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.get{5n+tmp_base}, 6n+tmp_base)
      +s3 = Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.wcon()), Ir.Bir.Expr.get{6n+tmp_base}, 3n+tmp_base)
      +regs1 = Sm.Sem.reg_set(regs, 5n+tmp_base, p1)
      +regs2 = Sm.Sem.reg_set(regs1, 6n+tmp_base, p2)
      +regs3 = Sm.Sem.reg_set(regs2, 3n+tmp_base, p3)
      +hhp_all = BSp.nat_le_trans(hp, hp2, hp3, BSp.nat_le_trans(hp, hp1, hp2, hhp1, hhp2), hhp3)
      +hag_all = BSp.mem_agree_below_trans(m3, m2, mem, hp,
        BSp.mem_agree_below_weaken(m3, m2, hp, hp2, BSp.nat_le_trans(hp, hp1, hp2, hhp1, hhp2), hag3),
        BSp.mem_agree_below_trans(m2, m1, mem, hp,
          BSp.mem_agree_below_weaken(m2, m1, hp, hp1, hhp1, hag2), hag1))
      +hrag = BSp.regs_agree_below_trans(regs3, regs2, regs, 3n+tmp_base,
        BSp.regs_agree_below_set_above(regs2, 3n+tmp_base, p3, 3n+tmp_base, Bp.BirP.lt_succ_self(3n+tmp_base)),
        BSp.regs_agree_below_trans(regs2, regs1, regs, 3n+tmp_base,
          BSp.regs_agree_below_set_above(regs1, 6n+tmp_base, p2, 3n+tmp_base, BSp.nat_lt_plus(3n, 3n+tmp_base)),
          BSp.regs_agree_below_set_above(regs, 5n+tmp_base, p1, 3n+tmp_base, BSp.nat_lt_plus(2n, 3n+tmp_base))))
      BSp.Or2.inl{(regs3, (m3, (hp3,
        (BSp.exec_to_seq(~on_call, s1, Ir.Bir.Stmt.seq{s2, s3}, regs, mem, regs1, m1, Sm.Bir.Step.cont{regs3, m3}, {==},
          e1, BSp.exec_to_seq(~on_call, s2, s3, regs1, m1, regs2, m2, Sm.Bir.Step.cont{regs3, m3}, {==}, e2, e3)),
        (hrag, (hhp_all, (hag_all,
          (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs3, 3n+tmp_base), p3, Bp.BirP.reg_get_set_same(regs2, 3n+tmp_base, p3)) :
            BSp.ValRelBound(labs, m3, _, Pg.Program.word(1n+n, WCon{bit, w}), lo, hp3); hrel3))))))))}

def BSp.decode_bit_pack.s2(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~alloc: @+m: List<&2, Word(8n)> -> @+w: U32 -> @+hp: Nat -> BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(w)], m), m, w, hp),
  +labs: List<&2, Lo.NameEntry>,
  +hl_wcon: {Lo.Lower.lookup_name(labs, Pg.Program.name.wcon()) == Some{Lo.Lower.lab.wcon()} : Maybe<&2, U32>},
  +tmp_base: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +p1: Word(64n), +m1: List<&2, Word(8n)>, +hp1: Nat,
  +n: Nat, +bit: Bool, +w: Word(n), +lo: Nat, +hp: Nat,
  +hlo_hp: {Nat.is_lt(lo, 1n+hp) == True{} : Bool},
  +e1: BSp.ExecTo(~on_call, Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{3n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 5n+tmp_base),
         regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 5n+tmp_base, p1), m1}),
  +hhp1: {Nat.is_lt(hp, 1n+hp1) == True{} : Bool},
  +hag1: BSp.MemAgreeBelow(m1, mem, hp),
  +hok_w_t2: {BSp.expr_pure_no_reg(Ir.Bir.Expr.get{6n+tmp_base}, 3n+tmp_base) == True{} : Bool},
  r2: BSp.AllocTupOutcome(~on_call, labs,
        Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.get{5n+tmp_base}, 6n+tmp_base),
        6n+tmp_base, Sm.Sem.reg_set(regs, 5n+tmp_base, p1), m1,
        Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bit(bit), Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(n, w), Bk.Term.Lab{Pg.Program.name.unit()}}},
        lo, hp1)
) ->
  BSp.Or2<
    LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.Exists2(Nat, hp2 =>
      LP.LP.And2(BSp.ExecTo(~on_call,
                   Ir.Bir.do([
                     Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{3n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 5n+tmp_base),
                     Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.get{5n+tmp_base}, 6n+tmp_base),
                     Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.wcon()), Ir.Bir.Expr.get{6n+tmp_base}, 3n+tmp_base)
                   ]), regs, mem, Sm.Bir.Step.cont{regs2, mem2}),
      LP.LP.And2(BSp.RegsAgreeBelow(regs2, regs, 3n+tmp_base),
      LP.LP.And2({Nat.is_lt(hp, 1n+hp2) == True{} : Bool},
      LP.LP.And2(BSp.MemAgreeBelow(mem2, mem, hp),
                 BSp.ValRelBound(labs, mem2, Sm.Sem.reg_get(regs2, 3n+tmp_base), Pg.Program.word(1n+n, WCon{bit, w}), lo, hp2)))))))),
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
      BSp.ExecTo(~on_call,
        Ir.Bir.do([
          Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{3n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 5n+tmp_base),
          Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.get{5n+tmp_base}, 6n+tmp_base),
          Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.wcon()), Ir.Bir.Expr.get{6n+tmp_base}, 3n+tmp_base)
        ]), regs, mem, Sm.Bir.Step.halt{1, mem2}))>:
  match r2:
    case BSp.Or2.inr{(+mh, eh)}:
      +s1 = Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{3n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 5n+tmp_base)
      +s2 = Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.get{5n+tmp_base}, 6n+tmp_base)
      +s3 = Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.wcon()), Ir.Bir.Expr.get{6n+tmp_base}, 3n+tmp_base)
      +regs1 = Sm.Sem.reg_set(regs, 5n+tmp_base, p1)
      BSp.Or2.inr{(mh, BSp.exec_to_seq(~on_call, s1, Ir.Bir.Stmt.seq{s2, s3}, regs, mem, regs1, m1, Sm.Bir.Step.halt{1, mh}, {==},
        e1, BSp.exec_to_seq_halt(~on_call, s2, s3, regs1, m1, 1, mh, eh)))}
    case BSp.Or2.inl{ok2}:
      (+p2, u1) = ok2
      (+m2, u2) = u1
      (+hp2, u3) = u2
      (e2, u4) = u3
      (+hhp2, u5) = u4
      (hag2, hrel2) = u5
      +regs1 = Sm.Sem.reg_set(regs, 5n+tmp_base, p1)
      +regs2 = Sm.Sem.reg_set(regs1, 6n+tmp_base, p2)
      +hlo_hp2 = BSp.nat_le_trans(lo, hp, hp2, hlo_hp, BSp.nat_le_trans(hp, hp1, hp2, hhp1, hhp2))
      +hrel2_r = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs2, 6n+tmp_base), p2, Bp.BirP.reg_get_set_same(regs1, 6n+tmp_base, p2)) :
        BSp.ValRelBound(labs, m2, _, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bit(bit),
          Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(n, w), Bk.Term.Lab{Pg.Program.name.unit()}}}, lo, hp2); hrel2) :
        BSp.ValRelBound(labs, m2, Sm.Sem.reg_get(regs2, 6n+tmp_base),
          Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bit(bit),
            Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(n, w), Bk.Term.Lab{Pg.Program.name.unit()}}}, lo, hp2)}
      +r3 = BSp.emit_alloc_tup_bound(~on_call, labs, Lo.Lower.imm_lab(Lo.Lower.lab.wcon()), Ir.Bir.Expr.get{6n+tmp_base}, 3n+tmp_base,
        regs2, m2, Bk.Term.Lab{Pg.Program.name.wcon()},
        Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bit(bit),
          Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(n, w), Bk.Term.Lab{Pg.Program.name.unit()}}},
        lo, hp2, hlo_hp2, {==}, hok_w_t2, (Lo.Lower.lab.wcon(), (hl_wcon, {==})), hrel2_r, alloc(m2, 2, hp2))
      BSp.decode_bit_pack.s3(~on_call, labs, tmp_base, regs, mem, p1, m1, hp1, p2, m2, hp2, n, bit, w, lo, hp,
        e1, hhp1, hag1, e2, hhp2, hag2, r3)

def BSp.decode_bit_pack.s1(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~alloc: @+m: List<&2, Word(8n)> -> @+w: U32 -> @+hp: Nat -> BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(w)], m), m, w, hp),
  +labs: List<&2, Lo.NameEntry>,
  +hl_wcon: {Lo.Lower.lookup_name(labs, Pg.Program.name.wcon()) == Some{Lo.Lower.lab.wcon()} : Maybe<&2, U32>},
  +tmp_base: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +n: Nat, +bit: Bool, +w: Word(n), +lo: Nat, +hp: Nat,
  +hlo_hp: {Nat.is_lt(lo, 1n+hp) == True{} : Bool},
  +hrel_b: BSp.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, 4n+tmp_base), Pg.Program.bit(bit), lo, hp),
  +hne_t1_b: {Nat.is_eq(5n+tmp_base, 4n+tmp_base) == False{} : Bool},
  +hok_t2_b: {BSp.expr_pure_no_reg(Ir.Bir.Expr.get{4n+tmp_base}, 6n+tmp_base) == True{} : Bool},
  +hok_t2_t1: {BSp.expr_pure_no_reg(Ir.Bir.Expr.get{5n+tmp_base}, 6n+tmp_base) == True{} : Bool},
  +hok_w_t2: {BSp.expr_pure_no_reg(Ir.Bir.Expr.get{6n+tmp_base}, 3n+tmp_base) == True{} : Bool},
  r1: BSp.AllocTupOutcome(~on_call, labs,
        Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{3n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 5n+tmp_base),
        5n+tmp_base, regs, mem, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(n, w), Bk.Term.Lab{Pg.Program.name.unit()}}, lo, hp)
) ->
  BSp.Or2<
    LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.Exists2(Nat, hp2 =>
      LP.LP.And2(BSp.ExecTo(~on_call,
                   Ir.Bir.do([
                     Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{3n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 5n+tmp_base),
                     Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.get{5n+tmp_base}, 6n+tmp_base),
                     Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.wcon()), Ir.Bir.Expr.get{6n+tmp_base}, 3n+tmp_base)
                   ]), regs, mem, Sm.Bir.Step.cont{regs2, mem2}),
      LP.LP.And2(BSp.RegsAgreeBelow(regs2, regs, 3n+tmp_base),
      LP.LP.And2({Nat.is_lt(hp, 1n+hp2) == True{} : Bool},
      LP.LP.And2(BSp.MemAgreeBelow(mem2, mem, hp),
                 BSp.ValRelBound(labs, mem2, Sm.Sem.reg_get(regs2, 3n+tmp_base), Pg.Program.word(1n+n, WCon{bit, w}), lo, hp2)))))))),
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
      BSp.ExecTo(~on_call,
        Ir.Bir.do([
          Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{3n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 5n+tmp_base),
          Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.get{5n+tmp_base}, 6n+tmp_base),
          Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.wcon()), Ir.Bir.Expr.get{6n+tmp_base}, 3n+tmp_base)
        ]), regs, mem, Sm.Bir.Step.halt{1, mem2}))>:
  match r1:
    case BSp.Or2.inr{(+mh, eh)}:
      +s1 = Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{3n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 5n+tmp_base)
      +s2 = Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.get{5n+tmp_base}, 6n+tmp_base)
      +s3 = Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.wcon()), Ir.Bir.Expr.get{6n+tmp_base}, 3n+tmp_base)
      BSp.Or2.inr{(mh, BSp.exec_to_seq_halt(~on_call, s1, Ir.Bir.Stmt.seq{s2, s3}, regs, mem, 1, mh, eh))}
    case BSp.Or2.inl{ok1}:
      (+p1, u1) = ok1
      (+m1, u2) = u1
      (+hp1, u3) = u2
      (e1, u4) = u3
      (+hhp1, u5) = u4
      (+hag1, hrel1) = u5
      +regs1 = Sm.Sem.reg_set(regs, 5n+tmp_base, p1)
      +hlo_hp1 = BSp.nat_le_trans(lo, hp, hp1, hlo_hp, hhp1)
      +hrel_b1 = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs1, 4n+tmp_base), Sm.Sem.reg_get(regs, 4n+tmp_base),
        Bp.BirP.reg_get_set_other(regs, 5n+tmp_base, 4n+tmp_base, p1)(hne_t1_b)) :
        BSp.ValRelBound(labs, m1, _, Pg.Program.bit(bit), lo, hp1);
        BSp.val_rel_bound_weaken(labs, m1, Pg.Program.bit(bit), Sm.Sem.reg_get(regs, 4n+tmp_base), lo, hp, lo, hp1,
          Bp.BirP.lt_succ_self(lo), hhp1,
          BSp.val_rel_bound_frame_below(labs, mem, m1, Pg.Program.bit(bit), Sm.Sem.reg_get(regs, 4n+tmp_base), lo, hp, hag1, hrel_b))) :
        BSp.ValRelBound(labs, m1, Sm.Sem.reg_get(regs1, 4n+tmp_base), Pg.Program.bit(bit), lo, hp1)}
      +hrel1_r = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs1, 5n+tmp_base), p1, Bp.BirP.reg_get_set_same(regs, 5n+tmp_base, p1)) :
        BSp.ValRelBound(labs, m1, _, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(n, w), Bk.Term.Lab{Pg.Program.name.unit()}}, lo, hp1); hrel1) :
        BSp.ValRelBound(labs, m1, Sm.Sem.reg_get(regs1, 5n+tmp_base),
          Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(n, w), Bk.Term.Lab{Pg.Program.name.unit()}}, lo, hp1)}
      +r2 = BSp.emit_alloc_tup_bound(~on_call, labs, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.get{5n+tmp_base}, 6n+tmp_base,
        regs1, m1, Pg.Program.bit(bit), Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(n, w), Bk.Term.Lab{Pg.Program.name.unit()}},
        lo, hp1, hlo_hp1, hok_t2_b, hok_t2_t1, hrel_b1, hrel1_r, alloc(m1, 2, hp1))
      BSp.decode_bit_pack.s2(~on_call, ~alloc, labs, hl_wcon, tmp_base, regs, mem, p1, m1, hp1, n, bit, w, lo, hp,
        hlo_hp, e1, hhp1, hag1, hok_w_t2, r2)

def BSp.decode_bit_pack(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~alloc: @+m: List<&2, Word(8n)> -> @+w: U32 -> @+hp: Nat -> BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(w)], m), m, w, hp),
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.LabsHasCodec(labs),
  +tmp_base: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +n: Nat, +bit: Bool, +w: Word(n), +lo: Nat, +hp: Nat,
  +hlo_hp: {Nat.is_lt(lo, 1n+hp) == True{} : Bool},
  +hrel_w: BSp.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, 3n+tmp_base), Pg.Program.word(n, w), lo, hp),
  +hrel_b: BSp.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, 4n+tmp_base), Pg.Program.bit(bit), lo, hp)
) ->
  BSp.Or2<
    LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.Exists2(Nat, hp2 =>
      LP.LP.And2(BSp.ExecTo(~on_call,
                   Ir.Bir.do([
                     Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{3n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 5n+tmp_base),
                     Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.get{5n+tmp_base}, 6n+tmp_base),
                     Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.wcon()), Ir.Bir.Expr.get{6n+tmp_base}, 3n+tmp_base)
                   ]), regs, mem, Sm.Bir.Step.cont{regs2, mem2}),
      LP.LP.And2(BSp.RegsAgreeBelow(regs2, regs, 3n+tmp_base),
      LP.LP.And2({Nat.is_lt(hp, 1n+hp2) == True{} : Bool},
      LP.LP.And2(BSp.MemAgreeBelow(mem2, mem, hp),
                 BSp.ValRelBound(labs, mem2, Sm.Sem.reg_get(regs2, 3n+tmp_base), Pg.Program.word(1n+n, WCon{bit, w}), lo, hp2)))))))),
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
      BSp.ExecTo(~on_call,
        Ir.Bir.do([
          Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{3n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 5n+tmp_base),
          Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.get{5n+tmp_base}, 6n+tmp_base),
          Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.wcon()), Ir.Bir.Expr.get{6n+tmp_base}, 3n+tmp_base)
        ]), regs, mem, Sm.Bir.Step.halt{1, mem2}))>:
  (hl_unit, (_, (_, (_, (_, (_, hl_wcon)))))) = hlabs
  +word_r = {3n+tmp_base : Nat}
  +bit_r = {4n+tmp_base : Nat}
  +t1_r = {5n+tmp_base : Nat}
  +t2_r = {6n+tmp_base : Nat}
  +hne_t1_w = Bp.BirP.lt_ne(word_r, t1_r, BSp.nat_lt_plus(1n, word_r))
  +hne_t1_b = Bp.BirP.lt_ne(bit_r, t1_r, Bp.BirP.lt_succ_self(bit_r))
  +hne_t2_b = Bp.BirP.lt_ne(bit_r, t2_r, BSp.nat_lt_plus(1n, bit_r))
  +hne_t2_t1 = Bp.BirP.lt_ne(t1_r, t2_r, Bp.BirP.lt_succ_self(t1_r))
  +hne_w_t2 = BSp.nat_ne_sym(t2_r, word_r, Bp.BirP.lt_ne(word_r, t2_r, BSp.nat_lt_plus(2n, word_r)))
  +hok_t1_w = Equal.cong(Bool, Bool, x => Bool.not(x), Nat.is_eq(t1_r, word_r), False{}, hne_t1_w)
  +hok_t2_b = Equal.cong(Bool, Bool, x => Bool.not(x), Nat.is_eq(t2_r, bit_r), False{}, hne_t2_b)
  +hok_t2_t1 = Equal.cong(Bool, Bool, x => Bool.not(x), Nat.is_eq(t2_r, t1_r), False{}, hne_t2_t1)
  +hok_w_t2 = Equal.cong(Bool, Bool, x => Bool.not(x), Nat.is_eq(word_r, t2_r), False{}, hne_w_t2)
  +r1 = BSp.emit_alloc_tup_bound(~on_call, labs, Ir.Bir.Expr.get{word_r}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), t1_r,
    regs, mem, Pg.Program.word(n, w), Bk.Term.Lab{Pg.Program.name.unit()}, lo, hp, hlo_hp,
    hok_t1_w, {==}, hrel_w, (Lo.Lower.lab.unit(), (hl_unit, {==})), alloc(mem, 2, hp))
  BSp.decode_bit_pack.s1(~on_call, ~alloc, labs, hl_wcon, tmp_base, regs, mem, n, bit, w, lo, hp,
    hlo_hp, hrel_b, hne_t1_b, hok_t2_b, hok_t2_t1, hok_w_t2, r1)

# Single iteration of `bit_loop` body!
def BSp.decode_bit_iter.join(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +k_w: Word(64n), +pb: Word(64n), +m1: List<&2, Word(8n)>, +hp1: Nat,
  +n: Nat, +bit: Bool, +w: Word(n), +lo: Nat, +hp: Nat,
  +e_set: BSp.ExecTo(~on_call,
    Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{2n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
    regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 2n+tmp_base, k_w), mem}),
  +e_if: BSp.ExecTo(~on_call,
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.and{},
        Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.get{2n+tmp_base}},
        Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
      Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.true()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 4n+tmp_base),
      Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.false()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 4n+tmp_base)},
    Sm.Sem.reg_set(regs, 2n+tmp_base, k_w), mem,
    Sm.Bir.Step.cont{Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 2n+tmp_base, k_w), 4n+tmp_base, pb), m1}),
  +hhp1: {Nat.is_lt(hp, 1n+hp1) == True{} : Bool},
  +hag1: BSp.MemAgreeBelow(m1, mem, hp),
  r_pack: BSp.Or2<
    LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.Exists2(Nat, hp2 =>
      LP.LP.And2(BSp.ExecTo(~on_call,
                   Ir.Bir.do([
                     Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{3n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 5n+tmp_base),
                     Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.get{5n+tmp_base}, 6n+tmp_base),
                     Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.wcon()), Ir.Bir.Expr.get{6n+tmp_base}, 3n+tmp_base)
                   ]), Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 2n+tmp_base, k_w), 4n+tmp_base, pb), m1, Sm.Bir.Step.cont{regs2, mem2}),
      LP.LP.And2(BSp.RegsAgreeBelow(regs2, Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 2n+tmp_base, k_w), 4n+tmp_base, pb), 3n+tmp_base),
      LP.LP.And2({Nat.is_lt(hp1, 1n+hp2) == True{} : Bool},
      LP.LP.And2(BSp.MemAgreeBelow(mem2, m1, hp1),
                 BSp.ValRelBound(labs, mem2, Sm.Sem.reg_get(regs2, 3n+tmp_base), Pg.Program.word(1n+n, WCon{bit, w}), lo, hp2)))))))),
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
      BSp.ExecTo(~on_call,
        Ir.Bir.do([
          Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{3n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 5n+tmp_base),
          Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.get{5n+tmp_base}, 6n+tmp_base),
          Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.wcon()), Ir.Bir.Expr.get{6n+tmp_base}, 3n+tmp_base)
        ]), Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 2n+tmp_base, k_w), 4n+tmp_base, pb), m1, Sm.Bir.Step.halt{1, mem2}))>
) -> BSp.DecodeBitIterOutcome(~on_call, labs, tmp_base, regs, mem, k_w, n, bit, w, lo, hp):
  match r_pack:
    case BSp.Or2.inr{(+mh, eh)}:
      +s_set = {Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{2n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}} : Ir.Bir.Stmt}
      +s_if = {Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.and{},
          Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.get{2n+tmp_base}},
          Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
        Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.true()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 4n+tmp_base),
        Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.false()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 4n+tmp_base)} : Ir.Bir.Stmt}
      +s_pack = Ir.Bir.do([
        Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{3n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 5n+tmp_base),
        Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.get{5n+tmp_base}, 6n+tmp_base),
        Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.wcon()), Ir.Bir.Expr.get{6n+tmp_base}, 3n+tmp_base)
      ])
      +regs1 = Sm.Sem.reg_set(regs, 2n+tmp_base, k_w)
      +regs2 = Sm.Sem.reg_set(regs1, 4n+tmp_base, pb)
      BSp.Or2.inr{(mh, BSp.exec_to_seq(~on_call, s_set, Ir.Bir.Stmt.seq{s_if, s_pack}, regs, mem, regs1, mem, Sm.Bir.Step.halt{1, mh}, {==},
        e_set, BSp.exec_to_seq(~on_call, s_if, s_pack, regs1, mem, regs2, m1, Sm.Bir.Step.halt{1, mh}, {==}, e_if, eh)))}
    case BSp.Or2.inl{okp}:
      (+regs3, u1) = okp
      (+m2, u2) = u1
      (+hp2, u3) = u2
      (ep, u4) = u3
      ((h_k3, hrag3), u5) = u4
      (+hhp2, u6) = u5
      (hag2, hrel2) = u6
      +s_set = {Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{2n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}} : Ir.Bir.Stmt}
      +s_if = {Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.and{},
          Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.get{2n+tmp_base}},
          Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
        Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.true()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 4n+tmp_base),
        Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.false()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 4n+tmp_base)} : Ir.Bir.Stmt}
      +s_pack = Ir.Bir.do([
        Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{3n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 5n+tmp_base),
        Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.get{5n+tmp_base}, 6n+tmp_base),
        Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.wcon()), Ir.Bir.Expr.get{6n+tmp_base}, 3n+tmp_base)
      ])
      +regs1 = Sm.Sem.reg_set(regs, 2n+tmp_base, k_w)
      +regs2 = Sm.Sem.reg_set(regs1, 4n+tmp_base, pb)
      +hne_4_2 = Bp.BirP.lt_ne(2n+tmp_base, 4n+tmp_base, BSp.nat_lt_plus(1n, 2n+tmp_base))
      +hk_out = Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, 2n+tmp_base), Sm.Sem.reg_get(regs2, 2n+tmp_base), k_w,
        h_k3, Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 2n+tmp_base), Sm.Sem.reg_get(regs1, 2n+tmp_base), k_w,
          Bp.BirP.reg_get_set_other(regs1, 4n+tmp_base, 2n+tmp_base, pb)(hne_4_2),
          Bp.BirP.reg_get_set_same(regs, 2n+tmp_base, k_w)))
      +hrag = BSp.regs_agree_below_trans(regs3, regs2, regs, 2n+tmp_base, hrag3,
        BSp.regs_agree_below_trans(regs2, regs1, regs, 2n+tmp_base,
          BSp.regs_agree_below_set_above(regs1, 4n+tmp_base, pb, 2n+tmp_base, BSp.nat_lt_plus(2n, 2n+tmp_base)),
          BSp.regs_agree_below_set_above(regs, 2n+tmp_base, k_w, 2n+tmp_base, Bp.BirP.lt_succ_self(2n+tmp_base))))
      +hhp_all = BSp.nat_le_trans(hp, hp1, hp2, hhp1, hhp2)
      +hag_all = BSp.mem_agree_below_trans(m2, m1, mem, hp,
        BSp.mem_agree_below_weaken(m2, m1, hp, hp1, hhp1, hag2), hag1)
      BSp.Or2.inl{(regs3, (m2, (hp2,
        (BSp.exec_to_seq(~on_call, s_set, Ir.Bir.Stmt.seq{s_if, s_pack}, regs, mem, regs1, mem, Sm.Bir.Step.cont{regs3, m2}, {==},
          e_set, BSp.exec_to_seq(~on_call, s_if, s_pack, regs1, mem, regs2, m1, Sm.Bir.Step.cont{regs3, m2}, {==}, e_if, ep)),
        (hrag, (hk_out, (hhp_all, (hag_all, hrel2))))))))}

def BSp.decode_bit_iter.if_res(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~alloc: @+m: List<&2, Word(8n)> -> @+w: U32 -> @+hp: Nat -> BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(w)], m), m, w, hp),
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.LabsHasCodec(labs), +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +k_w: Word(64n), +n: Nat, +bit: Bool, +w: Word(n), +lo: Nat, +hp: Nat,
  +hlo_hp: {Nat.is_lt(lo, 1n+hp) == True{} : Bool},
  +hrel_w: BSp.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, 3n+tmp_base), Pg.Program.word(n, w), lo, hp),
  +e_set: BSp.ExecTo(~on_call,
    Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{2n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
    regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 2n+tmp_base, k_w), mem}),
  r_if: BSp.AllocTupOutcome(~on_call, labs,
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.and{},
        Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.get{2n+tmp_base}},
        Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
      Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.true()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 4n+tmp_base),
      Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.false()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 4n+tmp_base)},
    4n+tmp_base, Sm.Sem.reg_set(regs, 2n+tmp_base, k_w), mem, Pg.Program.bit(bit), lo, hp)
) -> BSp.DecodeBitIterOutcome(~on_call, labs, tmp_base, regs, mem, k_w, n, bit, w, lo, hp):
  match r_if:
    case BSp.Or2.inr{(+mh, eh)}:
      +s_set = {Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{2n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}} : Ir.Bir.Stmt}
      +s_if = {Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.and{},
          Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.get{2n+tmp_base}},
          Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
        Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.true()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 4n+tmp_base),
        Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.false()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 4n+tmp_base)} : Ir.Bir.Stmt}
      +s_pack = Ir.Bir.do([
        Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{3n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 5n+tmp_base),
        Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.get{5n+tmp_base}, 6n+tmp_base),
        Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.wcon()), Ir.Bir.Expr.get{6n+tmp_base}, 3n+tmp_base)
      ])
      +regs1 = Sm.Sem.reg_set(regs, 2n+tmp_base, k_w)
      BSp.Or2.inr{(mh, BSp.exec_to_seq(~on_call, s_set, Ir.Bir.Stmt.seq{s_if, s_pack}, regs, mem, regs1, mem, Sm.Bir.Step.halt{1, mh}, {==},
        e_set, BSp.exec_to_seq_halt(~on_call, s_if, s_pack, regs1, mem, 1, mh, eh)))}
    case BSp.Or2.inl{okb}:
      (+pb, u1) = okb
      (+m1, u2) = u1
      (+hp1, u3) = u2
      (e_if, u4) = u3
      (+hhp1, u5) = u4
      (+hag1, hrel_b) = u5
      +regs1 = Sm.Sem.reg_set(regs, 2n+tmp_base, k_w)
      +regs2 = Sm.Sem.reg_set(regs1, 4n+tmp_base, pb)
      +hlo_hp1 = BSp.nat_le_trans(lo, hp, hp1, hlo_hp, hhp1)
      +hne_4_3 = Bp.BirP.lt_ne(3n+tmp_base, 4n+tmp_base, Bp.BirP.lt_succ_self(3n+tmp_base))
      +hne_2_3 = BSp.nat_ne_sym(3n+tmp_base, 2n+tmp_base, Bp.BirP.lt_ne(2n+tmp_base, 3n+tmp_base, Bp.BirP.lt_succ_self(2n+tmp_base)))
      +hw_eq = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 3n+tmp_base), Sm.Sem.reg_get(regs1, 3n+tmp_base), Sm.Sem.reg_get(regs, 3n+tmp_base),
        Bp.BirP.reg_get_set_other(regs1, 4n+tmp_base, 3n+tmp_base, pb)(hne_4_3),
        Bp.BirP.reg_get_set_other(regs, 2n+tmp_base, 3n+tmp_base, k_w)(hne_2_3))
      +hrel_w1 = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs2, 3n+tmp_base), Sm.Sem.reg_get(regs, 3n+tmp_base), hw_eq) :
        BSp.ValRelBound(labs, m1, _, Pg.Program.word(n, w), lo, hp1);
        BSp.val_rel_bound_weaken(labs, m1, Pg.Program.word(n, w), Sm.Sem.reg_get(regs, 3n+tmp_base), lo, hp, lo, hp1,
          Bp.BirP.lt_succ_self(lo), hhp1,
          BSp.val_rel_bound_frame_below(labs, mem, m1, Pg.Program.word(n, w), Sm.Sem.reg_get(regs, 3n+tmp_base), lo, hp, hag1, hrel_w))) :
        BSp.ValRelBound(labs, m1, Sm.Sem.reg_get(regs2, 3n+tmp_base), Pg.Program.word(n, w), lo, hp1)}
      +hrel_b1 = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs2, 4n+tmp_base), pb, Bp.BirP.reg_get_set_same(regs1, 4n+tmp_base, pb)) :
        BSp.ValRelBound(labs, m1, _, Pg.Program.bit(bit), lo, hp1); hrel_b) :
        BSp.ValRelBound(labs, m1, Sm.Sem.reg_get(regs2, 4n+tmp_base), Pg.Program.bit(bit), lo, hp1)}
      +r_pack = BSp.decode_bit_pack(~on_call, ~alloc, labs, hlabs, tmp_base, regs2, m1, n, bit, w, lo, hp1, hlo_hp1, hrel_w1, hrel_b1)
      BSp.decode_bit_iter.join(~on_call, labs, tmp_base, regs, mem, k_w, pb, m1, hp1, n, bit, w, lo, hp,
        e_set, e_if, hhp1, hag1, r_pack)

def BSp.decode_bit_iter.wrap_if(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +cond: Ir.Bir.Expr, +yes: Ir.Bir.Stmt, +no: Ir.Bir.Stmt, +dst: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +t: Bk.Term, +lo: Nat, +hp: Nat,
  +branch: Bool,
  +hcond: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)) == branch : Bool},
  out: BSp.AllocTupOutcome(~on_call, labs, Sm.Sem.exec.if(branch, yes, no), dst, regs, mem, t, lo, hp)
) -> BSp.AllocTupOutcome(~on_call, labs, Ir.Bir.Stmt.if{cond, yes, no}, dst, regs, mem, t, lo, hp):
  match branch out:
    case True{} BSp.Or2.inl{ok}:
      (+p, u1) = ok
      (+m2, u2) = u1
      (+hp2, u3) = u2
      (e, u4) = u3
      BSp.Or2.inl{(p, (m2, (hp2, (BSp.exec_to_if_true(~on_call, cond, yes, no, regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, p), m2}, hcond, e), u4))))}
    case True{} BSp.Or2.inr{(+mh, eh)}:
      BSp.Or2.inr{(mh, BSp.exec_to_if_true(~on_call, cond, yes, no, regs, mem, Sm.Bir.Step.halt{1, mh}, hcond, eh))}
    case False{} BSp.Or2.inl{ok}:
      (+p, u1) = ok
      (+m2, u2) = u1
      (+hp2, u3) = u2
      (e, u4) = u3
      BSp.Or2.inl{(p, (m2, (hp2, (BSp.exec_to_if_false(~on_call, cond, yes, no, regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, p), m2}, hcond, e), u4))))}
    case False{} BSp.Or2.inr{(+mh, eh)}:
      BSp.Or2.inr{(mh, BSp.exec_to_if_false(~on_call, cond, yes, no, regs, mem, Sm.Bir.Step.halt{1, mh}, hcond, eh))}

def BSp.decode_bit_iter.alloc_bit(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~alloc: @+m: List<&2, Word(8n)> -> @+w: U32 -> @+hp: Nat -> BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(w)], m), m, w, hp),
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.LabsHasCodec(labs), +tmp_base: Nat,
  +regs1: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +lo: Nat, +hp: Nat,
  +hlo_hp: {Nat.is_lt(lo, 1n+hp) == True{} : Bool},
  bit: Bool
) ->
  BSp.AllocTupOutcome(~on_call, labs,
    Sm.Sem.exec.if(bit,
      Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.true()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 4n+tmp_base),
      Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.false()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 4n+tmp_base)),
    4n+tmp_base, regs1, mem, Pg.Program.bit(bit), lo, hp):
  (hl_unit, (hl_false, (hl_true, _))) = hlabs
  match bit:
    case True{}:
      BSp.emit_alloc_tup_bound(~on_call, labs, Lo.Lower.imm_lab(Lo.Lower.lab.true()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 4n+tmp_base,
        regs1, mem, Bk.Term.Lab{Pg.Program.name.true()}, Bk.Term.Lab{Pg.Program.name.unit()}, lo, hp, hlo_hp, {==}, {==},
        (Lo.Lower.lab.true(), (hl_true, {==})), (Lo.Lower.lab.unit(), (hl_unit, {==})), alloc(mem, 2, hp))
    case False{}:
      BSp.emit_alloc_tup_bound(~on_call, labs, Lo.Lower.imm_lab(Lo.Lower.lab.false()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 4n+tmp_base,
        regs1, mem, Bk.Term.Lab{Pg.Program.name.false()}, Bk.Term.Lab{Pg.Program.name.unit()}, lo, hp, hlo_hp, {==}, {==},
        (Lo.Lower.lab.false(), (hl_false, {==})), (Lo.Lower.lab.unit(), (hl_unit, {==})), alloc(mem, 2, hp))

def BSp.decode_bit_iter(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~alloc: @+m: List<&2, Word(8n)> -> @+w: U32 -> @+hp: Nat -> BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(w)], m), m, w, hp),
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.LabsHasCodec(labs), +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +k_in: Word(64n), +k_out: Word(64n), +n: Nat, +bit: Bool, +w: Word(n), +lo: Nat, +hp: Nat,
  +hlo_hp: {Nat.is_lt(lo, 1n+hp) == True{} : Bool},
  +hk_in: {Sm.Sem.reg_get(regs, 2n+tmp_base) == k_in : Word(64n)},
  +hsub: {Word.sub(64n, k_in, Lo.Lower.w64(1)) == k_out : Word(64n)},
  +hbit: {Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.shr_n(Sm.Sem.shift_amt(k_out), Sm.Sem.reg_get(regs, 1n+tmp_base)), Lo.Lower.w64(1))) == bit : Bool},
  +hrel_w: BSp.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, 3n+tmp_base), Pg.Program.word(n, w), lo, hp)
) -> BSp.DecodeBitIterOutcome(~on_call, labs, tmp_base, regs, mem, k_out, n, bit, w, lo, hp):
  +regs1 = Sm.Sem.reg_set(regs, 2n+tmp_base, k_out)
  +hsub_reg = Equal.trans(Word(64n), Word.sub(64n, Sm.Sem.reg_get(regs, 2n+tmp_base), Lo.Lower.w64(1)),
    Word.sub(64n, k_in, Lo.Lower.w64(1)), k_out,
    Equal.cong(Word(64n), Word(64n), x => Word.sub(64n, x, Lo.Lower.w64(1)), Sm.Sem.reg_get(regs, 2n+tmp_base), k_in, hk_in), hsub)
  +e_set = {(%hsub_reg : BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{2n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
      regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 2n+tmp_base, _), mem});
    BSp.exec_to_set(~on_call, 2n+tmp_base,
      Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{2n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}, regs, mem)) :
    BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{2n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
      regs, mem, Sm.Bir.Step.cont{regs1, mem})}
  +hne_2_1 = Bp.BirP.lt_ne(1n+tmp_base, 2n+tmp_base, Bp.BirP.lt_succ_self(1n+tmp_base))
  +hbyte1 = Bp.BirP.reg_get_set_other(regs, 2n+tmp_base, 1n+tmp_base, k_out)(hne_2_1)
  +hk1 = Bp.BirP.reg_get_set_same(regs, 2n+tmp_base, k_out)
  +cond = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.get{2n+tmp_base}},
    Ir.Bir.Expr.const64{Lo.Lower.w64(1)}} : Ir.Bir.Expr}
  +hcond = Equal.trans(Bool, Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs1, mem)),
    Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.shr_n(Sm.Sem.shift_amt(k_out), Sm.Sem.reg_get(regs, 1n+tmp_base)), Lo.Lower.w64(1))), bit,
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs1, 1n+tmp_base), Sm.Sem.reg_get(regs, 1n+tmp_base), hbyte1) :
      {Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.shr_n(Sm.Sem.shift_amt(Sm.Sem.reg_get(regs1, 2n+tmp_base)), _), Lo.Lower.w64(1)))
        == Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.shr_n(Sm.Sem.shift_amt(k_out), Sm.Sem.reg_get(regs, 1n+tmp_base)), Lo.Lower.w64(1))) : Bool};
     Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.shr_n(Sm.Sem.shift_amt(x), Sm.Sem.reg_get(regs, 1n+tmp_base)), Lo.Lower.w64(1))),
       Sm.Sem.reg_get(regs1, 2n+tmp_base), k_out, hk1)), hbit)
  +s_true = Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.true()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 4n+tmp_base)
  +s_false = Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.false()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 4n+tmp_base)
  +r_branch = BSp.decode_bit_iter.alloc_bit(~on_call, ~alloc, labs, hlabs, tmp_base, regs1, mem, lo, hp, hlo_hp, bit)
  +r_if = BSp.decode_bit_iter.wrap_if(~on_call, labs, cond, s_true, s_false, 4n+tmp_base, regs1, mem, Pg.Program.bit(bit), lo, hp, bit, hcond, r_branch)
  BSp.decode_bit_iter.if_res(~on_call, ~alloc, labs, hlabs, tmp_base, regs, mem, k_out, n, bit, w, lo, hp, hlo_hp, hrel_w, e_set, r_if)

# Outcome of executing `while (get bit_k_r) { decode_bit_body }` to produce `Pg.Program.word(8n, b)`!
def BSp.DecodeBitWhileOutcome(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +b: Word(8n), +lo: Nat, +hp: Nat
) -> Data:
  BSp.Or2<
    LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.Exists2(Nat, hp2 =>
      LP.LP.And2(BSp.ExecTo(~on_call, Ir.Bir.Stmt.while{Ir.Bir.Expr.get{2n+tmp_base}, BSp.decode_bit_body_stmt(tmp_base)},
                   regs, mem, Sm.Bir.Step.cont{regs2, mem2}),
      LP.LP.And2(BSp.RegsAgreeBelow(regs2, regs, 2n+tmp_base),
      LP.LP.And2({Nat.is_lt(hp, 1n+hp2) == True{} : Bool},
      LP.LP.And2(BSp.MemAgreeBelow(mem2, mem, hp),
                 BSp.ValRelBound(labs, mem2, Sm.Sem.reg_get(regs2, 3n+tmp_base), Pg.Program.word(8n, b), lo, hp2)))))))),
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
      BSp.ExecTo(~on_call, Ir.Bir.Stmt.while{Ir.Bir.Expr.get{2n+tmp_base}, BSp.decode_bit_body_stmt(tmp_base)},
        regs, mem, Sm.Bir.Step.halt{1, mem2}))>

# Pure `Data` bit-decoding plan for `rem` iterations of `bit_loop`'s `while` loop!
def BSp.DecodeBitPlan(
  rem: Nat, +n: Nat, +k_w: Word(64n), +byte_v: Word(64n), +acc: Word(n), +b_final: Word(8n)
) -> Data:
  match rem:
    case 0n:
      LP.LP.And2({k_w == Word.zero(64n) : Word(64n)},
                 {Pg.Program.word(n, acc) == Pg.Program.word(8n, b_final) : Bk.Term})
    case 1n+p:
      LP.LP.Exists2(Word(64n), k_next =>
      LP.LP.Exists2(Bool, bit =>
        LP.LP.And2({Sm.Sem.is_nonzero(k_w) == True{} : Bool},
        LP.LP.And2({Word.sub(64n, k_w, Lo.Lower.w64(1)) == k_next : Word(64n)},
        LP.LP.And2({Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.shr_n(Sm.Sem.shift_amt(k_next), byte_v), Lo.Lower.w64(1))) == bit : Bool},
                   BSp.DecodeBitPlan(p, 1n+n, k_next, byte_v, WCon{bit, acc}, b_final))))))

def BSp.decode_bit_plan_8(b: Word(8n)) ->
  BSp.DecodeBitPlan(8n, 0n, Lo.Lower.w64(8), Sd.Word.cat(8n, 56n, b, Word.zero(56n)), WNil{}, b):
  match b:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WNil{}}}}}}}}}:
      +p1 = Word.shr.pad(56n, Word.zero(56n))
      +p2 = Word.shr.pad(57n, p1)
      +p3 = Word.shr.pad(58n, p2)
      +p4 = Word.shr.pad(59n, p3)
      +p5 = Word.shr.pad(60n, p4)
      +p6 = Word.shr.pad(61n, p5)
      +p7 = Word.shr.pad(62n, p6)
      +h7 = BSp.bit_mask_nonzero(b7, p7)
      +h6 = BSp.bit_mask_nonzero(b6, WCon{b7, p6})
      +h5 = BSp.bit_mask_nonzero(b5, WCon{b6, WCon{b7, p5}})
      +h4 = BSp.bit_mask_nonzero(b4, WCon{b5, WCon{b6, WCon{b7, p4}}})
      +h3 = BSp.bit_mask_nonzero(b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, p3}}}})
      +h2 = BSp.bit_mask_nonzero(b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, p2}}}}})
      +h1 = BSp.bit_mask_nonzero(b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, p1}}}}}})
      +h0 = BSp.bit_mask_nonzero(b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(56n)}}}}}}})
      (Lo.Lower.w64(7), (b7, ({==}, ({==}, (h7,
      (Lo.Lower.w64(6), (b6, ({==}, ({==}, (h6,
      (Lo.Lower.w64(5), (b5, ({==}, ({==}, (h5,
      (Lo.Lower.w64(4), (b4, ({==}, ({==}, (h4,
      (Lo.Lower.w64(3), (b3, ({==}, ({==}, (h3,
      (Lo.Lower.w64(2), (b2, ({==}, ({==}, (h2,
      (Lo.Lower.w64(1), (b1, ({==}, ({==}, (h1,
      (Lo.Lower.w64(0), (b0, ({==}, ({==}, (h0,
      ({==}, {==})))))))))))))))))))))))))))))))))))))))))

def BSp.decode_bit_while_plan.fin(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +regs1: List<&2, Word(64n)>, +mem1: List<&2, Word(8n)>,
  +b_final: Word(8n), +lo: Nat, +hp: Nat, +hp1: Nat,
  +hcond: {Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, 2n+tmp_base)) == True{} : Bool},
  +es: BSp.ExecTo(~on_call, BSp.decode_bit_body_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs1, mem1}),
  +hrag1: BSp.RegsAgreeBelow(regs1, regs, 2n+tmp_base),
  +hhp1: {Nat.is_lt(hp, 1n+hp1) == True{} : Bool},
  +hag1: BSp.MemAgreeBelow(mem1, mem, hp),
  rec: BSp.DecodeBitWhileOutcome(~on_call, labs, tmp_base, regs1, mem1, b_final, lo, hp1)
) -> BSp.DecodeBitWhileOutcome(~on_call, labs, tmp_base, regs, mem, b_final, lo, hp):
  match rec:
    case BSp.Or2.inr{(+mh, eh)}:
      BSp.Or2.inr{(mh, BSp.exec_to_while_step(~on_call, Ir.Bir.Expr.get{2n+tmp_base}, BSp.decode_bit_body_stmt(tmp_base),
        regs, mem, regs1, mem1, Sm.Bir.Step.halt{1, mh}, hcond, {==}, es, eh))}
    case BSp.Or2.inl{okr}:
      (+regs2, u1) = okr
      (+mem2, u2) = u1
      (+hp2, u3) = u2
      (er, u4) = u3
      (hrag2, u5) = u4
      (+hhp2, u6) = u5
      (hag2, hrel2) = u6
      BSp.Or2.inl{(regs2, (mem2, (hp2,
        (BSp.exec_to_while_step(~on_call, Ir.Bir.Expr.get{2n+tmp_base}, BSp.decode_bit_body_stmt(tmp_base),
          regs, mem, regs1, mem1, Sm.Bir.Step.cont{regs2, mem2}, hcond, {==}, es, er),
        (BSp.regs_agree_below_trans(regs2, regs1, regs, 2n+tmp_base, hrag2, hrag1),
        (BSp.nat_le_trans(hp, hp1, hp2, hhp1, hhp2),
        (BSp.mem_agree_below_trans(mem2, mem1, mem, hp, BSp.mem_agree_below_weaken(mem2, mem1, hp, hp1, hhp1, hag2), hag1),
         hrel2)))))))}

def BSp.decode_bit_while_plan.on_step(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +tmp_base: Nat,
  +n: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +k_next: Word(64n), +byte_v: Word(64n), +bit: Bool, +acc: Word(n), +b_final: Word(8n), +lo: Nat, +hp: Nat,
  +hlo_hp: {Nat.is_lt(lo, 1n+hp) == True{} : Bool},
  +hbyte: {Sm.Sem.reg_get(regs, 1n+tmp_base) == byte_v : Word(64n)},
  +hcond: {Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, 2n+tmp_base)) == True{} : Bool},
  r_step: BSp.DecodeBitIterOutcome(~on_call, labs, tmp_base, regs, mem, k_next, n, bit, acc, lo, hp),
  k_next_step: @+regs1: List<&2, Word(64n)> -> @+mem1: List<&2, Word(8n)> -> @+hp1: Nat ->
    @+hlo_hp1: {Nat.is_lt(lo, 1n+hp1) == True{} : Bool} ->
    @+hbyte1: {Sm.Sem.reg_get(regs1, 1n+tmp_base) == byte_v : Word(64n)} ->
    @+hk1: {Sm.Sem.reg_get(regs1, 2n+tmp_base) == k_next : Word(64n)} ->
    @+hrel1: BSp.ValRelBound(labs, mem1, Sm.Sem.reg_get(regs1, 3n+tmp_base), Pg.Program.word(1n+n, WCon{bit, acc}), lo, hp1) ->
    BSp.DecodeBitWhileOutcome(~on_call, labs, tmp_base, regs1, mem1, b_final, lo, hp1)
) -> BSp.DecodeBitWhileOutcome(~on_call, labs, tmp_base, regs, mem, b_final, lo, hp):
  match r_step:
    case BSp.Or2.inr{(+mh, eh)}:
      BSp.Or2.inr{(mh, BSp.exec_to_while_halt(~on_call, Ir.Bir.Expr.get{2n+tmp_base}, BSp.decode_bit_body_stmt(tmp_base),
        regs, mem, 1, mh, hcond, eh))}
    case BSp.Or2.inl{oks}:
      (+regs1, u1) = oks
      (+mem1, u2) = u1
      (+hp1, u3) = u2
      (es, u4) = u3
      (+hrag1, u5) = u4
      (hk1, u6) = u5
      (+hhp1, u7) = u6
      (hag1, hrel1) = u7
      +hbyte1 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, 1n+tmp_base), Sm.Sem.reg_get(regs, 1n+tmp_base), byte_v,
        BSp.regs_agree_below_get(regs1, regs, 2n+tmp_base, 1n+tmp_base, hrag1, Bp.BirP.lt_succ_self(1n+tmp_base)), hbyte)
      +hlo_hp1 = BSp.nat_le_trans(lo, hp, hp1, hlo_hp, hhp1)
      BSp.decode_bit_while_plan.fin(~on_call, labs, tmp_base, regs, mem, regs1, mem1, b_final, lo, hp, hp1,
        hcond, es, hrag1, hhp1, hag1, k_next_step(regs1, mem1, hp1, hlo_hp1, hbyte1, hk1, hrel1))

def BSp.decode_bit_while_plan(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~alloc: @+m: List<&2, Word(8n)> -> @+w: U32 -> @+hp: Nat -> BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(w)], m), m, w, hp),
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.LabsHasCodec(labs), +tmp_base: Nat,
  rem: Nat, +n: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +k_w: Word(64n), +byte_v: Word(64n), +acc: Word(n), +b_final: Word(8n), +lo: Nat, +hp: Nat,
  +hlo_hp: {Nat.is_lt(lo, 1n+hp) == True{} : Bool},
  +hbyte: {Sm.Sem.reg_get(regs, 1n+tmp_base) == byte_v : Word(64n)},
  +hk: {Sm.Sem.reg_get(regs, 2n+tmp_base) == k_w : Word(64n)},
  +hrel: BSp.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, 3n+tmp_base), Pg.Program.word(n, acc), lo, hp),
  plan: BSp.DecodeBitPlan(rem, n, k_w, byte_v, acc, b_final)
) -> BSp.DecodeBitWhileOutcome(~on_call, labs, tmp_base, regs, mem, b_final, lo, hp):
  match rem:
    case 0n:
      (hk0, hterm_eq) = plan
      +hcond = Equal.trans(Bool, Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, 2n+tmp_base)),
        Sm.Sem.is_nonzero(Word.zero(64n)), False{},
        Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(x), Sm.Sem.reg_get(regs, 2n+tmp_base), Word.zero(64n),
          Equal.trans(Word(64n), Sm.Sem.reg_get(regs, 2n+tmp_base), k_w, Word.zero(64n), hk, hk0)), {==})
      BSp.Or2.inl{(regs, (mem, (hp,
        (BSp.exec_to_while_done(~on_call, Ir.Bir.Expr.get{2n+tmp_base}, BSp.decode_bit_body_stmt(tmp_base), regs, mem, hcond),
        (BSp.regs_agree_below_refl(regs, 2n+tmp_base),
        (Bp.BirP.lt_succ_self(hp),
        (BSp.mem_agree_below_refl(mem, hp),
         (%hterm_eq : BSp.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, 3n+tmp_base), _, lo, hp); hrel))))))))}
    case 1n+p:
      (+k_next, q1) = plan
      (+bit, q2) = q1
      (hk_nz, q3) = q2
      (hsub, q4) = q3
      (hbit_bv, plan_rest) = q4
      +hbit = Equal.trans(Bool,
        Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.shr_n(Sm.Sem.shift_amt(k_next), Sm.Sem.reg_get(regs, 1n+tmp_base)), Lo.Lower.w64(1))),
        Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.shr_n(Sm.Sem.shift_amt(k_next), byte_v), Lo.Lower.w64(1))), bit,
        Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.shr_n(Sm.Sem.shift_amt(k_next), x), Lo.Lower.w64(1))),
          Sm.Sem.reg_get(regs, 1n+tmp_base), byte_v, hbyte), hbit_bv)
      +hcond = Equal.trans(Bool, Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, 2n+tmp_base)), Sm.Sem.is_nonzero(k_w), True{},
        Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(x), Sm.Sem.reg_get(regs, 2n+tmp_base), k_w, hk), hk_nz)
      +r_step = BSp.decode_bit_iter(~on_call, ~alloc, labs, hlabs, tmp_base, regs, mem, k_w, k_next, n, bit, acc, lo, hp,
        hlo_hp, hk, hsub, hbit, hrel)
      BSp.decode_bit_while_plan.on_step(~on_call, labs, tmp_base, n, regs, mem, k_next, byte_v, bit, acc, b_final, lo, hp,
        hlo_hp, hbyte, hcond, r_step,
        regs1 => mem1 => hp1 => hlo_hp1 => hbyte1 => hk1 => hrel1 =>
          BSp.decode_bit_while_plan(~on_call, ~alloc, labs, hlabs, tmp_base, p, 1n+n, regs1, mem1,
            k_next, byte_v, WCon{bit, acc}, b_final, lo, hp1, hlo_hp1, hbyte1, hk1, hrel1, plan_rest))

# Full `bit_loop` soundness: decodes `byte_r = pad(8, 56, b)` into `word_r ~ Pg.Program.word(8n, b)` (or `halt{1}` on OOM)!
def BSp.DecodeBitLoopOutcome(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +b: Word(8n), +lo: Nat, +hp: Nat
) -> Data:
  BSp.Or2<
    LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.Exists2(Nat, hp2 =>
      LP.LP.And2(BSp.ExecTo(~on_call, BSp.decode_bit_loop_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs2, mem2}),
      LP.LP.And2(BSp.RegsAgreeBelow(regs2, regs, 2n+tmp_base),
      LP.LP.And2({Nat.is_lt(hp, 1n+hp2) == True{} : Bool},
      LP.LP.And2(BSp.MemAgreeBelow(mem2, mem, hp),
                 BSp.ValRelBound(labs, mem2, Sm.Sem.reg_get(regs2, 3n+tmp_base), Pg.Program.word(8n, b), lo, hp2)))))))),
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
      BSp.ExecTo(~on_call, BSp.decode_bit_loop_stmt(tmp_base), regs, mem, Sm.Bir.Step.halt{1, mem2}))>

def BSp.decode_bit_loop_sound.join(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +p0: Word(64n), +m1: List<&2, Word(8n)>, +hp1: Nat,
  +b: Word(8n), +lo: Nat, +hp: Nat,
  +e0: BSp.ExecTo(~on_call, Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.wnil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 3n+tmp_base),
         regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 3n+tmp_base, p0), m1}),
  +hhp1: {Nat.is_lt(hp, 1n+hp1) == True{} : Bool},
  +hag1: BSp.MemAgreeBelow(m1, mem, hp),
  r_wh: BSp.DecodeBitWhileOutcome(~on_call, labs, tmp_base,
          Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 3n+tmp_base, p0), 2n+tmp_base, Lo.Lower.w64(8)), m1, b, lo, hp1)
) -> BSp.DecodeBitLoopOutcome(~on_call, labs, tmp_base, regs, mem, b, lo, hp):
  match r_wh:
    case BSp.Or2.inr{(+mh, eh)}:
      +s0 = Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.wnil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 3n+tmp_base)
      +s_k = {Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}} : Ir.Bir.Stmt}
      +s_wh = {Ir.Bir.Stmt.while{Ir.Bir.Expr.get{2n+tmp_base}, BSp.decode_bit_body_stmt(tmp_base)} : Ir.Bir.Stmt}
      +regs1 = Sm.Sem.reg_set(regs, 3n+tmp_base, p0)
      +regs2 = Sm.Sem.reg_set(regs1, 2n+tmp_base, Lo.Lower.w64(8))
      +e_k = BSp.exec_to_set(~on_call, 2n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}, regs1, m1)
      BSp.Or2.inr{(mh, BSp.exec_to_seq(~on_call, s0, Ir.Bir.Stmt.seq{s_k, s_wh}, regs, mem, regs1, m1, Sm.Bir.Step.halt{1, mh}, {==},
        e0, BSp.exec_to_seq(~on_call, s_k, s_wh, regs1, m1, regs2, m1, Sm.Bir.Step.halt{1, mh}, {==}, e_k, eh)))}
    case BSp.Or2.inl{okw}:
      (+regs3, u1) = okw
      (+m2, u2) = u1
      (+hp2, u3) = u2
      (ew, u4) = u3
      (hrag2, u5) = u4
      (+hhp2, u6) = u5
      (hag2, hrel2) = u6
      +s0 = Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.wnil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 3n+tmp_base)
      +s_k = {Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}} : Ir.Bir.Stmt}
      +s_wh = {Ir.Bir.Stmt.while{Ir.Bir.Expr.get{2n+tmp_base}, BSp.decode_bit_body_stmt(tmp_base)} : Ir.Bir.Stmt}
      +regs1 = Sm.Sem.reg_set(regs, 3n+tmp_base, p0)
      +regs2 = Sm.Sem.reg_set(regs1, 2n+tmp_base, Lo.Lower.w64(8))
      +e_k = BSp.exec_to_set(~on_call, 2n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}, regs1, m1)
      +hrag = BSp.regs_agree_below_trans(regs3, regs2, regs, 2n+tmp_base, hrag2,
        BSp.regs_agree_below_trans(regs2, regs1, regs, 2n+tmp_base,
          BSp.regs_agree_below_set_above(regs1, 2n+tmp_base, Lo.Lower.w64(8), 2n+tmp_base, Bp.BirP.lt_succ_self(2n+tmp_base)),
          BSp.regs_agree_below_set_above(regs, 3n+tmp_base, p0, 2n+tmp_base, BSp.nat_lt_plus(1n, 2n+tmp_base))))
      BSp.Or2.inl{(regs3, (m2, (hp2,
        (BSp.exec_to_seq(~on_call, s0, Ir.Bir.Stmt.seq{s_k, s_wh}, regs, mem, regs1, m1, Sm.Bir.Step.cont{regs3, m2}, {==},
          e0, BSp.exec_to_seq(~on_call, s_k, s_wh, regs1, m1, regs2, m1, Sm.Bir.Step.cont{regs3, m2}, {==}, e_k, ew)),
        (hrag, (BSp.nat_le_trans(hp, hp1, hp2, hhp1, hhp2),
          (BSp.mem_agree_below_trans(m2, m1, mem, hp, BSp.mem_agree_below_weaken(m2, m1, hp, hp1, hhp1, hag2), hag1), hrel2)))))))}

def BSp.decode_bit_loop_sound.r0(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~alloc: @+m: List<&2, Word(8n)> -> @+w: U32 -> @+hp: Nat -> BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(w)], m), m, w, hp),
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.LabsHasCodec(labs), +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +b: Word(8n), +lo: Nat, +hp: Nat,
  +hlo_hp: {Nat.is_lt(lo, 1n+hp) == True{} : Bool},
  +hbyte: {Sm.Sem.reg_get(regs, 1n+tmp_base) == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)},
  r0: BSp.AllocTupOutcome(~on_call, labs,
        Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.wnil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 3n+tmp_base),
        3n+tmp_base, regs, mem, Pg.Program.word(0n, WNil{}), lo, hp)
) -> BSp.DecodeBitLoopOutcome(~on_call, labs, tmp_base, regs, mem, b, lo, hp):
  match r0:
    case BSp.Or2.inr{(+mh, eh)}:
      +s0 = Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.wnil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 3n+tmp_base)
      +s_k = {Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}} : Ir.Bir.Stmt}
      +s_wh = {Ir.Bir.Stmt.while{Ir.Bir.Expr.get{2n+tmp_base}, BSp.decode_bit_body_stmt(tmp_base)} : Ir.Bir.Stmt}
      BSp.Or2.inr{(mh, BSp.exec_to_seq_halt(~on_call, s0, Ir.Bir.Stmt.seq{s_k, s_wh}, regs, mem, 1, mh, eh))}
    case BSp.Or2.inl{ok0}:
      (+p0, u1) = ok0
      (+m1, u2) = u1
      (+hp1, u3) = u2
      (e0, u4) = u3
      (+hhp1, u5) = u4
      (hag1, hrel0) = u5
      +regs1 = Sm.Sem.reg_set(regs, 3n+tmp_base, p0)
      +regs2 = Sm.Sem.reg_set(regs1, 2n+tmp_base, Lo.Lower.w64(8))
      +hlo_hp1 = BSp.nat_le_trans(lo, hp, hp1, hlo_hp, hhp1)
      +hne_2_1 = Bp.BirP.lt_ne(1n+tmp_base, 2n+tmp_base, Bp.BirP.lt_succ_self(1n+tmp_base))
      +hne_3_1 = Bp.BirP.lt_ne(1n+tmp_base, 3n+tmp_base, BSp.nat_lt_plus(1n, 1n+tmp_base))
      +hne_2_3 = BSp.nat_ne_sym(3n+tmp_base, 2n+tmp_base, Bp.BirP.lt_ne(2n+tmp_base, 3n+tmp_base, Bp.BirP.lt_succ_self(2n+tmp_base)))
      +hbyte2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 1n+tmp_base), Sm.Sem.reg_get(regs1, 1n+tmp_base), Sd.Word.cat(8n, 56n, b, Word.zero(56n)),
        Bp.BirP.reg_get_set_other(regs1, 2n+tmp_base, 1n+tmp_base, Lo.Lower.w64(8))(hne_2_1),
        Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, 1n+tmp_base), Sm.Sem.reg_get(regs, 1n+tmp_base), Sd.Word.cat(8n, 56n, b, Word.zero(56n)),
          Bp.BirP.reg_get_set_other(regs, 3n+tmp_base, 1n+tmp_base, p0)(hne_3_1), hbyte))
      +hw2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 3n+tmp_base), Sm.Sem.reg_get(regs1, 3n+tmp_base), p0,
        Bp.BirP.reg_get_set_other(regs1, 2n+tmp_base, 3n+tmp_base, Lo.Lower.w64(8))(hne_2_3),
        Bp.BirP.reg_get_set_same(regs, 3n+tmp_base, p0))
      +hrel0_2 = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs2, 3n+tmp_base), p0, hw2) :
        BSp.ValRelBound(labs, m1, _, Pg.Program.word(0n, WNil{}), lo, hp1); hrel0) :
        BSp.ValRelBound(labs, m1, Sm.Sem.reg_get(regs2, 3n+tmp_base), Pg.Program.word(0n, WNil{}), lo, hp1)}
      +r_wh = BSp.decode_bit_while_plan(~on_call, ~alloc, labs, hlabs, tmp_base, 8n, 0n, regs2, m1,
        Lo.Lower.w64(8), Sd.Word.cat(8n, 56n, b, Word.zero(56n)), WNil{}, b, lo, hp1,
        hlo_hp1, hbyte2, Bp.BirP.reg_get_set_same(regs1, 2n+tmp_base, Lo.Lower.w64(8)), hrel0_2, BSp.decode_bit_plan_8(b))
      BSp.decode_bit_loop_sound.join(~on_call, labs, tmp_base, regs, mem, p0, m1, hp1, b, lo, hp, e0, hhp1, hag1, r_wh)

def BSp.decode_bit_loop_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~alloc: @+m: List<&2, Word(8n)> -> @+w: U32 -> @+hp: Nat -> BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(w)], m), m, w, hp),
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.LabsHasCodec(labs), +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +b: Word(8n), +lo: Nat, +hp: Nat,
  +hlo_hp: {Nat.is_lt(lo, 1n+hp) == True{} : Bool},
  +hbyte: {Sm.Sem.reg_get(regs, 1n+tmp_base) == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)}
) -> BSp.DecodeBitLoopOutcome(~on_call, labs, tmp_base, regs, mem, b, lo, hp):
  (hl_unit, (_, (_, (_, (_, (hl_wnil, _)))))) = hlabs
  +r0 = BSp.emit_alloc_tup_bound(~on_call, labs, Lo.Lower.imm_lab(Lo.Lower.lab.wnil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 3n+tmp_base,
    regs, mem, Bk.Term.Lab{Pg.Program.name.wnil()}, Bk.Term.Lab{Pg.Program.name.unit()}, lo, hp, hlo_hp,
    {==}, {==}, (Lo.Lower.lab.wnil(), (hl_wnil, {==})), (Lo.Lower.lab.unit(), (hl_unit, {==})), alloc(mem, 2, hp))
  BSp.decode_bit_loop_sound.r0(~on_call, ~alloc, labs, hlabs, tmp_base, regs, mem, b, lo, hp, hlo_hp, hbyte, r0)

# `cons_byte` soundness: prepends `word_r ~ Pg.Program.word(8n, b)` onto `dst_r ~ Pg.Program.bytes(rest)`!
def BSp.DecodeConsOutcome(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +dst_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +b: Word(8n), +rest: List<&2, Word(8n)>, +lo: Nat, +hp: Nat
) -> Data:
  BSp.Or2<
    LP.LP.Exists2(Word(64n), p_new =>
    LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.Exists2(Nat, hp2 =>
      LP.LP.And2(BSp.ExecTo(~on_call, BSp.decode_cons_byte_stmt(dst_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs2, mem2}),
      LP.LP.And2({Sm.Sem.reg_get(regs2, dst_r) == p_new : Word(64n)},
      LP.LP.And2(BSp.RegsAgreeBelow(regs2, Sm.Sem.reg_set(regs, dst_r, p_new), 1n+tmp_base),
      LP.LP.And2({Nat.is_lt(hp, 1n+hp2) == True{} : Bool},
      LP.LP.And2(BSp.MemAgreeBelow(mem2, mem, hp),
                 BSp.ValRelBound(labs, mem2, p_new, Pg.Program.bytes(Con{b, rest}), lo, hp2)))))))))),
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
      BSp.ExecTo(~on_call, BSp.decode_cons_byte_stmt(dst_r, tmp_base), regs, mem, Sm.Bir.Step.halt{1, mem2}))>

def BSp.regs_agree_below_set_congr.step(
  +r1: List<&2, Word(64n)>, +r2: List<&2, Word(64n)>, +dst: Nat, +v: Word(64n), +p: Nat,
  +hp: {Sm.Sem.reg_get(r1, p) == Sm.Sem.reg_get(r2, p) : Word(64n)},
  eq: Bool,
  +heq: {Nat.is_eq(dst, p) == eq : Bool}
) -> {Sm.Sem.reg_get(Sm.Sem.reg_set(r1, dst, v), p) == Sm.Sem.reg_get(Sm.Sem.reg_set(r2, dst, v), p) : Word(64n)}:
  match eq:
    case True{}:
      +hdp = BSp.nat_eq_implies(dst, p, heq)
      %Equal.sym(Nat, dst, p, hdp) :
        {Sm.Sem.reg_get(Sm.Sem.reg_set(r1, _, v), p) == Sm.Sem.reg_get(Sm.Sem.reg_set(r2, _, v), p) : Word(64n)}
      Equal.trans(Word(64n), Sm.Sem.reg_get(Sm.Sem.reg_set(r1, p, v), p), v, Sm.Sem.reg_get(Sm.Sem.reg_set(r2, p, v), p),
        Bp.BirP.reg_get_set_same(r1, p, v), Equal.sym(Word(64n), Sm.Sem.reg_get(Sm.Sem.reg_set(r2, p, v), p), v, Bp.BirP.reg_get_set_same(r2, p, v)))
    case False{}:
      Equal.trans(Word(64n), Sm.Sem.reg_get(Sm.Sem.reg_set(r1, dst, v), p), Sm.Sem.reg_get(r1, p),
        Sm.Sem.reg_get(Sm.Sem.reg_set(r2, dst, v), p),
        Bp.BirP.reg_get_set_other(r1, dst, p, v)(heq),
        Equal.trans(Word(64n), Sm.Sem.reg_get(r1, p), Sm.Sem.reg_get(r2, p), Sm.Sem.reg_get(Sm.Sem.reg_set(r2, dst, v), p),
          hp, Equal.sym(Word(64n), Sm.Sem.reg_get(Sm.Sem.reg_set(r2, dst, v), p), Sm.Sem.reg_get(r2, p),
            Bp.BirP.reg_get_set_other(r2, dst, p, v)(heq))))

def BSp.regs_agree_below_set_congr(
  +bound: Nat, +r1: List<&2, Word(64n)>, +r2: List<&2, Word(64n)>, +dst: Nat, +v: Word(64n),
  h: BSp.RegsAgreeBelow(r1, r2, bound)
) -> BSp.RegsAgreeBelow(Sm.Sem.reg_set(r1, dst, v), Sm.Sem.reg_set(r2, dst, v), bound):
  match bound:
    case 0n: Unit{}
    case 1n+p:
      (hp, hr) = h
      (BSp.regs_agree_below_set_congr.step(r1, r2, dst, v, p, hp, Nat.is_eq(dst, p), {==}),
       BSp.regs_agree_below_set_congr(p, r1, r2, dst, v, hr))

def BSp.decode_cons_byte_sound.s3(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +dst_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +p1: Word(64n), +m1: List<&2, Word(8n)>, +hp1: Nat,
  +p2: Word(64n), +m2: List<&2, Word(8n)>, +hp2: Nat,
  +b: Word(8n), +rest: List<&2, Word(8n)>, +lo: Nat, +hp: Nat,
  +e1: BSp.ExecTo(~on_call, Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{dst_r}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 5n+tmp_base),
         regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 5n+tmp_base, p1), m1}),
  +hhp1: {Nat.is_lt(hp, 1n+hp1) == True{} : Bool},
  +hag1: BSp.MemAgreeBelow(m1, mem, hp),
  +e2: BSp.ExecTo(~on_call, Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{3n+tmp_base}, Ir.Bir.Expr.get{5n+tmp_base}, 6n+tmp_base),
         Sm.Sem.reg_set(regs, 5n+tmp_base, p1), m1,
         Sm.Bir.Step.cont{Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 5n+tmp_base, p1), 6n+tmp_base, p2), m2}),
  +hhp2: {Nat.is_lt(hp1, 1n+hp2) == True{} : Bool},
  +hag2: BSp.MemAgreeBelow(m2, m1, hp1),
  r3: BSp.AllocTupOutcome(~on_call, labs,
        Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.con()), Ir.Bir.Expr.get{6n+tmp_base}, dst_r),
        dst_r, Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 5n+tmp_base, p1), 6n+tmp_base, p2), m2,
        Pg.Program.bytes(Con{b, rest}), lo, hp2)
) -> BSp.DecodeConsOutcome(~on_call, labs, dst_r, tmp_base, regs, mem, b, rest, lo, hp):
  match r3:
    case BSp.Or2.inr{(+mh, eh)}:
      +s1 = Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{dst_r}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 5n+tmp_base)
      +s2 = Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{3n+tmp_base}, Ir.Bir.Expr.get{5n+tmp_base}, 6n+tmp_base)
      +s3 = Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.con()), Ir.Bir.Expr.get{6n+tmp_base}, dst_r)
      +regs1 = Sm.Sem.reg_set(regs, 5n+tmp_base, p1)
      +regs2 = Sm.Sem.reg_set(regs1, 6n+tmp_base, p2)
      BSp.Or2.inr{(mh, BSp.exec_to_seq(~on_call, s1, Ir.Bir.Stmt.seq{s2, s3}, regs, mem, regs1, m1, Sm.Bir.Step.halt{1, mh}, {==},
        e1, BSp.exec_to_seq(~on_call, s2, s3, regs1, m1, regs2, m2, Sm.Bir.Step.halt{1, mh}, {==}, e2, eh)))}
    case BSp.Or2.inl{ok3}:
      (+p3, u1) = ok3
      (+m3, u2) = u1
      (+hp3, u3) = u2
      (e3, u4) = u3
      (+hhp3, u5) = u4
      (hag3, hrel3) = u5
      +s1 = Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{dst_r}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 5n+tmp_base)
      +s2 = Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{3n+tmp_base}, Ir.Bir.Expr.get{5n+tmp_base}, 6n+tmp_base)
      +s3 = Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.con()), Ir.Bir.Expr.get{6n+tmp_base}, dst_r)
      +regs1 = Sm.Sem.reg_set(regs, 5n+tmp_base, p1)
      +regs2 = Sm.Sem.reg_set(regs1, 6n+tmp_base, p2)
      +regs3 = Sm.Sem.reg_set(regs2, dst_r, p3)
      +hhp_all = BSp.nat_le_trans(hp, hp2, hp3, BSp.nat_le_trans(hp, hp1, hp2, hhp1, hhp2), hhp3)
      +hag_all = BSp.mem_agree_below_trans(m3, m2, mem, hp,
        BSp.mem_agree_below_weaken(m3, m2, hp, hp2, BSp.nat_le_trans(hp, hp1, hp2, hhp1, hhp2), hag3),
        BSp.mem_agree_below_trans(m2, m1, mem, hp, BSp.mem_agree_below_weaken(m2, m1, hp, hp1, hhp1, hag2), hag1))
      +hrag_2 = BSp.regs_agree_below_trans(regs2, regs1, regs, 1n+tmp_base,
        BSp.regs_agree_below_set_above(regs1, 6n+tmp_base, p2, 1n+tmp_base, BSp.nat_lt_plus(5n, 1n+tmp_base)),
        BSp.regs_agree_below_set_above(regs, 5n+tmp_base, p1, 1n+tmp_base, BSp.nat_lt_plus(4n, 1n+tmp_base)))
      +hrag3 = BSp.regs_agree_below_set_congr(1n+tmp_base, regs2, regs, dst_r, p3, hrag_2)
      BSp.Or2.inl{(p3, (regs3, (m3, (hp3,
        (BSp.exec_to_seq(~on_call, s1, Ir.Bir.Stmt.seq{s2, s3}, regs, mem, regs1, m1, Sm.Bir.Step.cont{regs3, m3}, {==},
          e1, BSp.exec_to_seq(~on_call, s2, s3, regs1, m1, regs2, m2, Sm.Bir.Step.cont{regs3, m3}, {==}, e2, e3)),
        (Bp.BirP.reg_get_set_same(regs2, dst_r, p3), (hrag3, (hhp_all, (hag_all, hrel3)))))))))}

def BSp.decode_cons_byte_sound.s2(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~alloc: @+m: List<&2, Word(8n)> -> @+w: U32 -> @+hp: Nat -> BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(w)], m), m, w, hp),
  +labs: List<&2, Lo.NameEntry>,
  +hl_con: {Lo.Lower.lookup_name(labs, Pg.Program.name.con()) == Some{Lo.Lower.lab.con()} : Maybe<&2, U32>},
  +dst_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +p1: Word(64n), +m1: List<&2, Word(8n)>, +hp1: Nat,
  +b: Word(8n), +rest: List<&2, Word(8n)>, +lo: Nat, +hp: Nat,
  +hlo_hp: {Nat.is_lt(lo, 1n+hp) == True{} : Bool},
  +e1: BSp.ExecTo(~on_call, Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{dst_r}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 5n+tmp_base),
         regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 5n+tmp_base, p1), m1}),
  +hhp1: {Nat.is_lt(hp, 1n+hp1) == True{} : Bool},
  +hag1: BSp.MemAgreeBelow(m1, mem, hp),
  +hok_dst_t2: {BSp.expr_pure_no_reg(Ir.Bir.Expr.get{6n+tmp_base}, dst_r) == True{} : Bool},
  r2: BSp.AllocTupOutcome(~on_call, labs,
        Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{3n+tmp_base}, Ir.Bir.Expr.get{5n+tmp_base}, 6n+tmp_base),
        6n+tmp_base, Sm.Sem.reg_set(regs, 5n+tmp_base, p1), m1,
        Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(8n, b), Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bytes(rest), Bk.Term.Lab{Pg.Program.name.unit()}}},
        lo, hp1)
) -> BSp.DecodeConsOutcome(~on_call, labs, dst_r, tmp_base, regs, mem, b, rest, lo, hp):
  match r2:
    case BSp.Or2.inr{(+mh, eh)}:
      +s1 = Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{dst_r}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 5n+tmp_base)
      +s2 = Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{3n+tmp_base}, Ir.Bir.Expr.get{5n+tmp_base}, 6n+tmp_base)
      +s3 = Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.con()), Ir.Bir.Expr.get{6n+tmp_base}, dst_r)
      +regs1 = Sm.Sem.reg_set(regs, 5n+tmp_base, p1)
      BSp.Or2.inr{(mh, BSp.exec_to_seq(~on_call, s1, Ir.Bir.Stmt.seq{s2, s3}, regs, mem, regs1, m1, Sm.Bir.Step.halt{1, mh}, {==},
        e1, BSp.exec_to_seq_halt(~on_call, s2, s3, regs1, m1, 1, mh, eh)))}
    case BSp.Or2.inl{ok2}:
      (+p2, u1) = ok2
      (+m2, u2) = u1
      (+hp2, u3) = u2
      (e2, u4) = u3
      (+hhp2, u5) = u4
      (hag2, hrel2) = u5
      +regs1 = Sm.Sem.reg_set(regs, 5n+tmp_base, p1)
      +regs2 = Sm.Sem.reg_set(regs1, 6n+tmp_base, p2)
      +hlo_hp2 = BSp.nat_le_trans(lo, hp, hp2, hlo_hp, BSp.nat_le_trans(hp, hp1, hp2, hhp1, hhp2))
      +hrel2_r = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs2, 6n+tmp_base), p2, Bp.BirP.reg_get_set_same(regs1, 6n+tmp_base, p2)) :
        BSp.ValRelBound(labs, m2, _, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(8n, b),
          Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bytes(rest), Bk.Term.Lab{Pg.Program.name.unit()}}}, lo, hp2); hrel2) :
        BSp.ValRelBound(labs, m2, Sm.Sem.reg_get(regs2, 6n+tmp_base),
          Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(8n, b),
            Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bytes(rest), Bk.Term.Lab{Pg.Program.name.unit()}}}, lo, hp2)}
      +r3 = BSp.emit_alloc_tup_bound(~on_call, labs, Lo.Lower.imm_lab(Lo.Lower.lab.con()), Ir.Bir.Expr.get{6n+tmp_base}, dst_r,
        regs2, m2, Bk.Term.Lab{Pg.Program.name.con()},
        Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(8n, b),
          Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bytes(rest), Bk.Term.Lab{Pg.Program.name.unit()}}},
        lo, hp2, hlo_hp2, {==}, hok_dst_t2, (Lo.Lower.lab.con(), (hl_con, {==})), hrel2_r, alloc(m2, 2, hp2))
      BSp.decode_cons_byte_sound.s3(~on_call, labs, dst_r, tmp_base, regs, mem, p1, m1, hp1, p2, m2, hp2, b, rest, lo, hp,
        e1, hhp1, hag1, e2, hhp2, hag2, r3)

def BSp.decode_cons_byte_sound.s1(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~alloc: @+m: List<&2, Word(8n)> -> @+w: U32 -> @+hp: Nat -> BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(w)], m), m, w, hp),
  +labs: List<&2, Lo.NameEntry>,
  +hl_con: {Lo.Lower.lookup_name(labs, Pg.Program.name.con()) == Some{Lo.Lower.lab.con()} : Maybe<&2, U32>},
  +dst_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +b: Word(8n), +rest: List<&2, Word(8n)>, +lo: Nat, +hp: Nat,
  +hlo_hp: {Nat.is_lt(lo, 1n+hp) == True{} : Bool},
  +hrel_w: BSp.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, 3n+tmp_base), Pg.Program.word(8n, b), lo, hp),
  +hok_dst_t2: {BSp.expr_pure_no_reg(Ir.Bir.Expr.get{6n+tmp_base}, dst_r) == True{} : Bool},
  r1: BSp.AllocTupOutcome(~on_call, labs,
        Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{dst_r}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 5n+tmp_base),
        5n+tmp_base, regs, mem, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bytes(rest), Bk.Term.Lab{Pg.Program.name.unit()}}, lo, hp)
) -> BSp.DecodeConsOutcome(~on_call, labs, dst_r, tmp_base, regs, mem, b, rest, lo, hp):
  match r1:
    case BSp.Or2.inr{(+mh, eh)}:
      +s1 = Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{dst_r}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 5n+tmp_base)
      +s2 = Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{3n+tmp_base}, Ir.Bir.Expr.get{5n+tmp_base}, 6n+tmp_base)
      +s3 = Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.con()), Ir.Bir.Expr.get{6n+tmp_base}, dst_r)
      BSp.Or2.inr{(mh, BSp.exec_to_seq_halt(~on_call, s1, Ir.Bir.Stmt.seq{s2, s3}, regs, mem, 1, mh, eh))}
    case BSp.Or2.inl{ok1}:
      (+p1, u1) = ok1
      (+m1, u2) = u1
      (+hp1, u3) = u2
      (e1, u4) = u3
      (+hhp1, u5) = u4
      (+hag1, hrel1) = u5
      +regs1 = Sm.Sem.reg_set(regs, 5n+tmp_base, p1)
      +hlo_hp1 = BSp.nat_le_trans(lo, hp, hp1, hlo_hp, hhp1)
      +hne_t1_w = Bp.BirP.lt_ne(3n+tmp_base, 5n+tmp_base, BSp.nat_lt_plus(1n, 3n+tmp_base))
      +hne_t2_w = Bp.BirP.lt_ne(3n+tmp_base, 6n+tmp_base, BSp.nat_lt_plus(2n, 3n+tmp_base))
      +hne_t2_t1 = Bp.BirP.lt_ne(5n+tmp_base, 6n+tmp_base, Bp.BirP.lt_succ_self(5n+tmp_base))
      +hok_t2_w = Equal.cong(Bool, Bool, x => Bool.not(x), Nat.is_eq(6n+tmp_base, 3n+tmp_base), False{}, hne_t2_w)
      +hok_t2_t1 = Equal.cong(Bool, Bool, x => Bool.not(x), Nat.is_eq(6n+tmp_base, 5n+tmp_base), False{}, hne_t2_t1)
      +hrel_w1 = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs1, 3n+tmp_base), Sm.Sem.reg_get(regs, 3n+tmp_base),
        Bp.BirP.reg_get_set_other(regs, 5n+tmp_base, 3n+tmp_base, p1)(hne_t1_w)) :
        BSp.ValRelBound(labs, m1, _, Pg.Program.word(8n, b), lo, hp1);
        BSp.val_rel_bound_weaken(labs, m1, Pg.Program.word(8n, b), Sm.Sem.reg_get(regs, 3n+tmp_base), lo, hp, lo, hp1,
          Bp.BirP.lt_succ_self(lo), hhp1,
          BSp.val_rel_bound_frame_below(labs, mem, m1, Pg.Program.word(8n, b), Sm.Sem.reg_get(regs, 3n+tmp_base), lo, hp, hag1, hrel_w))) :
        BSp.ValRelBound(labs, m1, Sm.Sem.reg_get(regs1, 3n+tmp_base), Pg.Program.word(8n, b), lo, hp1)}
      +hrel1_r = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs1, 5n+tmp_base), p1, Bp.BirP.reg_get_set_same(regs, 5n+tmp_base, p1)) :
        BSp.ValRelBound(labs, m1, _, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bytes(rest), Bk.Term.Lab{Pg.Program.name.unit()}}, lo, hp1); hrel1) :
        BSp.ValRelBound(labs, m1, Sm.Sem.reg_get(regs1, 5n+tmp_base),
          Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bytes(rest), Bk.Term.Lab{Pg.Program.name.unit()}}, lo, hp1)}
      +r2 = BSp.emit_alloc_tup_bound(~on_call, labs, Ir.Bir.Expr.get{3n+tmp_base}, Ir.Bir.Expr.get{5n+tmp_base}, 6n+tmp_base,
        regs1, m1, Pg.Program.word(8n, b), Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bytes(rest), Bk.Term.Lab{Pg.Program.name.unit()}},
        lo, hp1, hlo_hp1, hok_t2_w, hok_t2_t1, hrel_w1, hrel1_r, alloc(m1, 2, hp1))
      BSp.decode_cons_byte_sound.s2(~on_call, ~alloc, labs, hl_con, dst_r, tmp_base, regs, mem, p1, m1, hp1, b, rest, lo, hp,
        hlo_hp, e1, hhp1, hag1, hok_dst_t2, r2)

def BSp.decode_cons_byte_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~alloc: @+m: List<&2, Word(8n)> -> @+w: U32 -> @+hp: Nat -> BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(w)], m), m, w, hp),
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.LabsHasCodec(labs), +dst_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +b: Word(8n), +rest: List<&2, Word(8n)>, +lo: Nat, +hp: Nat,
  +hdst_lt: {Nat.is_lt(dst_r, tmp_base) == True{} : Bool},
  +hlo_hp: {Nat.is_lt(lo, 1n+hp) == True{} : Bool},
  +hrel_dst: BSp.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, dst_r), Pg.Program.bytes(rest), lo, hp),
  +hrel_w: BSp.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, 3n+tmp_base), Pg.Program.word(8n, b), lo, hp)
) -> BSp.DecodeConsOutcome(~on_call, labs, dst_r, tmp_base, regs, mem, b, rest, lo, hp):
  (hl_unit, (_, (_, (_, (hl_con, _))))) = hlabs
  +hlt_dst_5 = BSp.nat_lt_trans(dst_r, tmp_base, 5n+tmp_base, hdst_lt, BSp.nat_lt_plus(4n, tmp_base))
  +hlt_dst_6 = BSp.nat_lt_trans(dst_r, tmp_base, 6n+tmp_base, hdst_lt, BSp.nat_lt_plus(5n, tmp_base))
  +hok_t1_dst = Equal.cong(Bool, Bool, x => Bool.not(x), Nat.is_eq(5n+tmp_base, dst_r), False{},
    Bp.BirP.lt_ne(dst_r, 5n+tmp_base, hlt_dst_5))
  +hok_dst_t2 = Equal.cong(Bool, Bool, x => Bool.not(x), Nat.is_eq(dst_r, 6n+tmp_base), False{},
    BSp.nat_ne_sym(6n+tmp_base, dst_r, Bp.BirP.lt_ne(dst_r, 6n+tmp_base, hlt_dst_6)))
  +r1 = BSp.emit_alloc_tup_bound(~on_call, labs, Ir.Bir.Expr.get{dst_r}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 5n+tmp_base,
    regs, mem, Pg.Program.bytes(rest), Bk.Term.Lab{Pg.Program.name.unit()}, lo, hp, hlo_hp,
    hok_t1_dst, {==}, hrel_dst, (Lo.Lower.lab.unit(), (hl_unit, {==})), alloc(mem, 2, hp))
  BSp.decode_cons_byte_sound.s1(~on_call, ~alloc, labs, hl_con, dst_r, tmp_base, regs, mem, b, rest, lo, hp,
    hlo_hp, hrel_w, hok_dst_t2, r1)

# Non-overflowing 32-bit address range `[ptr_w .. ptr_w + len)` (no large unary Nat literals!)
def BSp.AddrRangeOk(rem: Nat, +ptr_w: Word(64n), +i_w: Word(64n)) -> Data:
  match rem:
    case 0n:
      {i_w == Word.zero(64n) : Word(64n)}
    case 1n+m:
      LP.LP.Exists2(Word(64n), i_prev =>
        LP.LP.And2({i_w == Word.inc(64n, i_prev) : Word(64n)},
        LP.LP.And2({Sd.Word.is_zero(64n, i_w) == False{} : Bool},
        LP.LP.And2({Sd.Word.high(32n, 32n, Word.add(64n, ptr_w, i_prev)) == Word.zero(32n) : Word(32n)},
        LP.LP.And2({Sm.Sem.addr32(Word.add(64n, ptr_w, i_prev), 0) == Nat.add(Sm.Sem.addr32(ptr_w, 0), m) : Nat},
                   BSp.AddrRangeOk(m, ptr_w, i_prev))))))

def BSp.decode_outer_body_stmt(+ptr_r: Nat, +dst_r: Nat, +tmp_base: Nat) -> Ir.Bir.Stmt:
  Ir.Bir.do([
    Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
    BSp.decode_read_byte_stmt(ptr_r, tmp_base),
    BSp.decode_bit_loop_stmt(tmp_base),
    BSp.decode_cons_byte_stmt(dst_r, tmp_base)
  ])

def BSp.DecodeOutcome(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +stmt: Ir.Bir.Stmt, +dst_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +bs: List<&2, Word(8n)>, +lo: Nat, +hp: Nat
) -> Data:
  BSp.Or2<
    LP.LP.Exists2(Word(64n), p_out =>
    LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.Exists2(Nat, hp2 =>
      LP.LP.And2(BSp.ExecTo(~on_call, stmt, regs, mem, Sm.Bir.Step.cont{regs2, mem2}),
      LP.LP.And2({Sm.Sem.reg_get(regs2, dst_r) == p_out : Word(64n)},
      LP.LP.And2(BSp.RegsAgreeBelow(regs2, Sm.Sem.reg_set(regs, dst_r, p_out), tmp_base),
      LP.LP.And2({Nat.is_lt(hp, 1n+hp2) == True{} : Bool},
      LP.LP.And2(BSp.MemAgreeBelow(mem2, mem, hp),
                 BSp.ValRelBound(labs, mem2, p_out, Pg.Program.bytes(bs), lo, hp2)))))))))),
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
      BSp.ExecTo(~on_call, stmt, regs, mem, Sm.Bir.Step.halt{1, mem2}))>

def BSp.regs_agree_below_weaken(
  +r1: List<&2, Word(64n)>, +r2: List<&2, Word(64n)>, +b1: Nat, +b2: Nat,
  +hle: {Nat.is_lt(b1, 1n+b2) == True{} : Bool},
  +h: BSp.RegsAgreeBelow(r1, r2, b2)
) -> BSp.RegsAgreeBelow(r1, r2, b1):
  match b1:
    case 0n: Unit{}
    case 1n+p:
      (BSp.regs_agree_below_get(r1, r2, b2, p, h, hle),
       BSp.regs_agree_below_weaken(r1, r2, p, b2, BSp.nat_le_trans(p, 1n+p, b2, Bp.BirP.lt_step(p, 1n+p, Bp.BirP.lt_succ_self(p)), hle), h))

def BSp.regs_agree_below_set_same_twice.pt(
  +regs: List<&2, Word(64n)>, +dst: Nat, +v1: Word(64n), +v2: Word(64n), +p: Nat,
  eq: Bool, +heq: {Nat.is_eq(dst, p) == eq : Bool}
) -> {Sm.Sem.reg_get(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, dst, v1), dst, v2), p) == Sm.Sem.reg_get(Sm.Sem.reg_set(regs, dst, v2), p) : Word(64n)}:
  match eq:
    case True{}:
      +hdp = BSp.nat_eq_implies(dst, p, heq)
      %Equal.sym(Nat, dst, p, hdp) :
        {Sm.Sem.reg_get(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, _, v1), _, v2), p) == Sm.Sem.reg_get(Sm.Sem.reg_set(regs, _, v2), p) : Word(64n)}
      Equal.trans(Word(64n), Sm.Sem.reg_get(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, p, v1), p, v2), p), v2,
        Sm.Sem.reg_get(Sm.Sem.reg_set(regs, p, v2), p),
        Bp.BirP.reg_get_set_same(Sm.Sem.reg_set(regs, p, v1), p, v2),
        Equal.sym(Word(64n), Sm.Sem.reg_get(Sm.Sem.reg_set(regs, p, v2), p), v2, Bp.BirP.reg_get_set_same(regs, p, v2)))
    case False{}:
      Equal.trans(Word(64n),
        Sm.Sem.reg_get(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, dst, v1), dst, v2), p),
        Sm.Sem.reg_get(Sm.Sem.reg_set(regs, dst, v1), p),
        Sm.Sem.reg_get(Sm.Sem.reg_set(regs, dst, v2), p),
        Bp.BirP.reg_get_set_other(Sm.Sem.reg_set(regs, dst, v1), dst, p, v2)(heq),
        Equal.trans(Word(64n), Sm.Sem.reg_get(Sm.Sem.reg_set(regs, dst, v1), p), Sm.Sem.reg_get(regs, p),
          Sm.Sem.reg_get(Sm.Sem.reg_set(regs, dst, v2), p),
          Bp.BirP.reg_get_set_other(regs, dst, p, v1)(heq),
          Equal.sym(Word(64n), Sm.Sem.reg_get(Sm.Sem.reg_set(regs, dst, v2), p), Sm.Sem.reg_get(regs, p),
            Bp.BirP.reg_get_set_other(regs, dst, p, v2)(heq))))

def BSp.regs_agree_below_set_same_twice(
  +bound: Nat, +regs: List<&2, Word(64n)>, +dst: Nat, +v1: Word(64n), +v2: Word(64n)
) -> BSp.RegsAgreeBelow(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, dst, v1), dst, v2), Sm.Sem.reg_set(regs, dst, v2), bound):
  match bound:
    case 0n: Unit{}
    case 1n+p:
      (BSp.regs_agree_below_set_same_twice.pt(regs, dst, v1, v2, p, Nat.is_eq(dst, p), {==}),
       BSp.regs_agree_below_set_same_twice(p, regs, dst, v1, v2))

# Helper: join `decode_loop_sound` step `cons` -> recursive `while`!
def BSp.decode_loop_sound.join_rec(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +ptr_r: Nat, +dst_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +p_mid: Word(64n), +regs_mid: List<&2, Word(64n)>, +mem_mid: List<&2, Word(8n)>,
  +bs_final: List<&2, Word(8n)>, +lo: Nat, +hp: Nat, +hp_mid: Nat,
  +hcond: {Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, tmp_base)) == True{} : Bool},
  +e_body: BSp.ExecTo(~on_call, BSp.decode_outer_body_stmt(ptr_r, dst_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs_mid, mem_mid}),
  +hrag_mid: BSp.RegsAgreeBelow(regs_mid, Sm.Sem.reg_set(regs, dst_r, p_mid), tmp_base),
  +hhp_mid: {Nat.is_lt(hp, 1n+hp_mid) == True{} : Bool},
  +hag_mid: BSp.MemAgreeBelow(mem_mid, mem, hp),
  rec: BSp.DecodeOutcome(~on_call, labs,
         Ir.Bir.Stmt.while{Ir.Bir.Expr.get{tmp_base}, BSp.decode_outer_body_stmt(ptr_r, dst_r, tmp_base)},
         dst_r, tmp_base, regs_mid, mem_mid, bs_final, lo, hp_mid)
) ->
  BSp.DecodeOutcome(~on_call, labs,
    Ir.Bir.Stmt.while{Ir.Bir.Expr.get{tmp_base}, BSp.decode_outer_body_stmt(ptr_r, dst_r, tmp_base)},
    dst_r, tmp_base, regs, mem, bs_final, lo, hp):
  match rec:
    case BSp.Or2.inr{(+mh, eh)}:
      BSp.Or2.inr{(mh, BSp.exec_to_while_step(~on_call, Ir.Bir.Expr.get{tmp_base}, BSp.decode_outer_body_stmt(ptr_r, dst_r, tmp_base),
        regs, mem, regs_mid, mem_mid, Sm.Bir.Step.halt{1, mh}, hcond, {==}, e_body, eh))}
    case BSp.Or2.inl{okr}:
      (+p_out, u1) = okr
      (+regs_f, u2) = u1
      (+mem_f, u3) = u2
      (+hp_f, u4) = u3
      (er, u5) = u4
      (hdst_f, u6) = u5
      (hrag_f, u7) = u6
      (+hhp_f, u8) = u7
      (hag_f, hrel_f) = u8
      +hrag_all = BSp.regs_agree_below_trans(regs_f, Sm.Sem.reg_set(regs_mid, dst_r, p_out), Sm.Sem.reg_set(regs, dst_r, p_out), tmp_base,
        hrag_f,
        BSp.regs_agree_below_trans(Sm.Sem.reg_set(regs_mid, dst_r, p_out),
          Sm.Sem.reg_set(Sm.Sem.reg_set(regs, dst_r, p_mid), dst_r, p_out),
          Sm.Sem.reg_set(regs, dst_r, p_out), tmp_base,
          BSp.regs_agree_below_set_congr(tmp_base, regs_mid, Sm.Sem.reg_set(regs, dst_r, p_mid), dst_r, p_out, hrag_mid),
          BSp.regs_agree_below_set_same_twice(tmp_base, regs, dst_r, p_mid, p_out)))
      BSp.Or2.inl{(p_out, (regs_f, (mem_f, (hp_f,
        (BSp.exec_to_while_step(~on_call, Ir.Bir.Expr.get{tmp_base}, BSp.decode_outer_body_stmt(ptr_r, dst_r, tmp_base),
          regs, mem, regs_mid, mem_mid, Sm.Bir.Step.cont{regs_f, mem_f}, hcond, {==}, e_body, er),
        (hdst_f, (hrag_all, (BSp.nat_le_trans(hp, hp_mid, hp_f, hhp_mid, hhp_f),
          (BSp.mem_agree_below_trans(mem_f, mem_mid, mem, hp, BSp.mem_agree_below_weaken(mem_f, mem_mid, hp, hp_mid, hhp_mid, hag_f), hag_mid),
           hrel_f)))))))))}

def BSp.DecodeOuterBodyOutcome(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +ptr_r: Nat, +dst_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +i_prev: Word(64n), +b: Word(8n), +acc: List<&2, Word(8n)>, +lo: Nat, +hp: Nat
) -> Data:
  BSp.Or2<
    LP.LP.Exists2(Word(64n), p_new =>
    LP.LP.Exists2(List<&2, Word(64n)>, regs_mid =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem_mid =>
    LP.LP.Exists2(Nat, hp_mid =>
      LP.LP.And2(BSp.ExecTo(~on_call, BSp.decode_outer_body_stmt(ptr_r, dst_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs_mid, mem_mid}),
      LP.LP.And2({Sm.Sem.reg_get(regs_mid, dst_r) == p_new : Word(64n)},
      LP.LP.And2({Sm.Sem.reg_get(regs_mid, tmp_base) == i_prev : Word(64n)},
      LP.LP.And2(BSp.RegsAgreeBelow(regs_mid, Sm.Sem.reg_set(regs, dst_r, p_new), tmp_base),
      LP.LP.And2({Nat.is_lt(hp, 1n+hp_mid) == True{} : Bool},
      LP.LP.And2(BSp.MemAgreeBelow(mem_mid, mem, hp),
                 BSp.ValRelBound(labs, mem_mid, p_new, Pg.Program.bytes(Con{b, acc}), lo, hp_mid))))))))))),
    LP.LP.Exists2(List<&2, Word(8n)>, mem_h =>
      BSp.ExecTo(~on_call, BSp.decode_outer_body_stmt(ptr_r, dst_r, tmp_base), regs, mem, Sm.Bir.Step.halt{1, mem_h}))>

def BSp.decode_loop_sound.step_cb(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +ptr_r: Nat, +dst_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +regs1: List<&2, Word(64n)>, +regs2: List<&2, Word(64n)>, +regs3: List<&2, Word(64n)>,
  +m3: List<&2, Word(8n)>, +hp3: Nat,
  +i_prev: Word(64n), +b: Word(8n), +acc: List<&2, Word(8n)>, +lo: Nat, +hp: Nat,
  +hdst_lt: {Nat.is_lt(dst_r, tmp_base) == True{} : Bool},
  +e_dec: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
            regs, mem, Sm.Bir.Step.cont{regs1, mem}),
  +e_rb: BSp.ExecTo(~on_call, BSp.decode_read_byte_stmt(ptr_r, tmp_base), regs1, mem, Sm.Bir.Step.cont{regs2, mem}),
  +e_bl: BSp.ExecTo(~on_call, BSp.decode_bit_loop_stmt(tmp_base), regs2, mem, Sm.Bir.Step.cont{regs3, m3}),
  +hrag3_1: BSp.RegsAgreeBelow(regs3, regs1, 1n+tmp_base),
  +hrag1_0: BSp.RegsAgreeBelow(regs1, regs, tmp_base),
  +hi1: {Sm.Sem.reg_get(regs1, tmp_base) == i_prev : Word(64n)},
  +hhp3: {Nat.is_lt(hp, 1n+hp3) == True{} : Bool},
  +hag3: BSp.MemAgreeBelow(m3, mem, hp),
  r_cb: BSp.DecodeConsOutcome(~on_call, labs, dst_r, tmp_base, regs3, m3, b, acc, lo, hp3)
) -> BSp.DecodeOuterBodyOutcome(~on_call, labs, ptr_r, dst_r, tmp_base, regs, mem, i_prev, b, acc, lo, hp):
  match r_cb:
    case BSp.Or2.inr{(+mh, eh)}:
      +s_dec = {Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}} : Ir.Bir.Stmt}
      +s_rb = BSp.decode_read_byte_stmt(ptr_r, tmp_base)
      +s_bl = BSp.decode_bit_loop_stmt(tmp_base)
      +s_cb = BSp.decode_cons_byte_stmt(dst_r, tmp_base)
      BSp.Or2.inr{(mh, BSp.exec_to_seq(~on_call, s_dec, Ir.Bir.Stmt.seq{s_rb, Ir.Bir.Stmt.seq{s_bl, s_cb}},
        regs, mem, regs1, mem, Sm.Bir.Step.halt{1, mh}, {==}, e_dec,
        BSp.exec_to_seq(~on_call, s_rb, Ir.Bir.Stmt.seq{s_bl, s_cb},
          regs1, mem, regs2, mem, Sm.Bir.Step.halt{1, mh}, {==}, e_rb,
          BSp.exec_to_seq(~on_call, s_bl, s_cb, regs2, mem, regs3, m3, Sm.Bir.Step.halt{1, mh}, {==}, e_bl, eh))))}
    case BSp.Or2.inl{okc}:
      (+p_new, u1) = okc
      (+regs4, u2) = u1
      (+m4, u3) = u2
      (+hp4, u4) = u3
      (e_cb, u5) = u4
      (hdst4, u6) = u5
      (+hrag4, u7) = u6
      (+hhp4, u8) = u7
      (hag4, hrel4) = u8
      +s_dec = {Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}} : Ir.Bir.Stmt}
      +s_rb = BSp.decode_read_byte_stmt(ptr_r, tmp_base)
      +s_bl = BSp.decode_bit_loop_stmt(tmp_base)
      +s_cb = BSp.decode_cons_byte_stmt(dst_r, tmp_base)
      +hne_dst_i = BSp.nat_ne_sym(tmp_base, dst_r, Bp.BirP.lt_ne(dst_r, tmp_base, hdst_lt))
      +hi3 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, tmp_base), Sm.Sem.reg_get(regs1, tmp_base), i_prev,
        BSp.regs_agree_below_get(regs3, regs1, 1n+tmp_base, tmp_base, hrag3_1, Bp.BirP.lt_succ_self(tmp_base)), hi1)
      +hi4 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs4, tmp_base), Sm.Sem.reg_get(Sm.Sem.reg_set(regs3, dst_r, p_new), tmp_base), i_prev,
        BSp.regs_agree_below_get(regs4, Sm.Sem.reg_set(regs3, dst_r, p_new), 1n+tmp_base, tmp_base, hrag4, Bp.BirP.lt_succ_self(tmp_base)),
        Equal.trans(Word(64n), Sm.Sem.reg_get(Sm.Sem.reg_set(regs3, dst_r, p_new), tmp_base), Sm.Sem.reg_get(regs3, tmp_base), i_prev,
          Bp.BirP.reg_get_set_other(regs3, dst_r, tmp_base, p_new)(hne_dst_i), hi3))
      +hrag3_0 = BSp.regs_agree_below_trans(regs3, regs1, regs, tmp_base,
        BSp.regs_agree_below_weaken(regs3, regs1, tmp_base, 1n+tmp_base, Bp.BirP.lt_step(tmp_base, 1n+tmp_base, Bp.BirP.lt_succ_self(tmp_base)), hrag3_1), hrag1_0)
      +hrag4_0 = BSp.regs_agree_below_trans(regs4, Sm.Sem.reg_set(regs3, dst_r, p_new), Sm.Sem.reg_set(regs, dst_r, p_new), tmp_base,
        BSp.regs_agree_below_weaken(regs4, Sm.Sem.reg_set(regs3, dst_r, p_new), tmp_base, 1n+tmp_base, Bp.BirP.lt_step(tmp_base, 1n+tmp_base, Bp.BirP.lt_succ_self(tmp_base)), hrag4),
        BSp.regs_agree_below_set_congr(tmp_base, regs3, regs, dst_r, p_new, hrag3_0))
      BSp.Or2.inl{(p_new, (regs4, (m4, (hp4,
        (BSp.exec_to_seq(~on_call, s_dec, Ir.Bir.Stmt.seq{s_rb, Ir.Bir.Stmt.seq{s_bl, s_cb}},
          regs, mem, regs1, mem, Sm.Bir.Step.cont{regs4, m4}, {==}, e_dec,
          BSp.exec_to_seq(~on_call, s_rb, Ir.Bir.Stmt.seq{s_bl, s_cb},
            regs1, mem, regs2, mem, Sm.Bir.Step.cont{regs4, m4}, {==}, e_rb,
            BSp.exec_to_seq(~on_call, s_bl, s_cb, regs2, mem, regs3, m3, Sm.Bir.Step.cont{regs4, m4}, {==}, e_bl, e_cb))),
        (hdst4, (hi4, (hrag4_0, (BSp.nat_le_trans(hp, hp3, hp4, hhp3, hhp4),
          (BSp.mem_agree_below_trans(m4, m3, mem, hp, BSp.mem_agree_below_weaken(m4, m3, hp, hp3, hhp3, hag4), hag3),
           hrel4))))))))))}

def BSp.decode_loop_sound.step_bl(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~alloc: @+m: List<&2, Word(8n)> -> @+w: U32 -> @+hp: Nat -> BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(w)], m), m, w, hp),
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.LabsHasCodec(labs),
  +ptr_r: Nat, +dst_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +regs1: List<&2, Word(64n)>, +regs2: List<&2, Word(64n)>,
  +i_prev: Word(64n), +b: Word(8n), +acc: List<&2, Word(8n)>, +lo: Nat, +hp: Nat,
  +hdst_lt: {Nat.is_lt(dst_r, tmp_base) == True{} : Bool},
  +hlo_hp: {Nat.is_lt(lo, 1n+hp) == True{} : Bool},
  +hrel_acc: BSp.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, dst_r), Pg.Program.bytes(acc), lo, hp),
  +e_dec: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
            regs, mem, Sm.Bir.Step.cont{regs1, mem}),
  +e_rb: BSp.ExecTo(~on_call, BSp.decode_read_byte_stmt(ptr_r, tmp_base), regs1, mem, Sm.Bir.Step.cont{regs2, mem}),
  +hrag2_1: BSp.RegsAgreeBelow(regs2, regs1, 1n+tmp_base),
  +hrag1_0: BSp.RegsAgreeBelow(regs1, regs, tmp_base),
  +hi1: {Sm.Sem.reg_get(regs1, tmp_base) == i_prev : Word(64n)},
  r_bl: BSp.DecodeBitLoopOutcome(~on_call, labs, tmp_base, regs2, mem, b, lo, hp)
) -> BSp.DecodeOuterBodyOutcome(~on_call, labs, ptr_r, dst_r, tmp_base, regs, mem, i_prev, b, acc, lo, hp):
  match r_bl:
    case BSp.Or2.inr{(+mh, eh)}:
      +s_dec = {Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}} : Ir.Bir.Stmt}
      +s_rb = BSp.decode_read_byte_stmt(ptr_r, tmp_base)
      +s_bl = BSp.decode_bit_loop_stmt(tmp_base)
      +s_cb = BSp.decode_cons_byte_stmt(dst_r, tmp_base)
      BSp.Or2.inr{(mh, BSp.exec_to_seq(~on_call, s_dec, Ir.Bir.Stmt.seq{s_rb, Ir.Bir.Stmt.seq{s_bl, s_cb}},
        regs, mem, regs1, mem, Sm.Bir.Step.halt{1, mh}, {==}, e_dec,
        BSp.exec_to_seq(~on_call, s_rb, Ir.Bir.Stmt.seq{s_bl, s_cb},
          regs1, mem, regs2, mem, Sm.Bir.Step.halt{1, mh}, {==}, e_rb,
          BSp.exec_to_seq_halt(~on_call, s_bl, s_cb, regs2, mem, 1, mh, eh))))}
    case BSp.Or2.inl{okb}:
      (+regs3, u1) = okb
      (+m3, u2) = u1
      (+hp3, u3) = u2
      (e_bl, u4) = u3
      (hrag3_2, u5) = u4
      (+hhp3, u6) = u5
      (+hag3, hrel_w) = u6
      +hrag3_1 = BSp.regs_agree_below_trans(regs3, regs2, regs1, 1n+tmp_base,
        BSp.regs_agree_below_weaken(regs3, regs2, 1n+tmp_base, 2n+tmp_base, Bp.BirP.lt_step(1n+tmp_base, 2n+tmp_base, Bp.BirP.lt_succ_self(1n+tmp_base)), hrag3_2), hrag2_1)
      +hdst3 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, dst_r), Sm.Sem.reg_get(regs1, dst_r), Sm.Sem.reg_get(regs, dst_r),
        BSp.regs_agree_below_get(regs3, regs1, 1n+tmp_base, dst_r, hrag3_1, Bp.BirP.lt_step(dst_r, tmp_base, hdst_lt)),
        BSp.regs_agree_below_get(regs1, regs, tmp_base, dst_r, hrag1_0, hdst_lt))
      +hrel_acc3 = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs3, dst_r), Sm.Sem.reg_get(regs, dst_r), hdst3) :
        BSp.ValRelBound(labs, m3, _, Pg.Program.bytes(acc), lo, hp3);
        BSp.val_rel_bound_weaken(labs, m3, Pg.Program.bytes(acc), Sm.Sem.reg_get(regs, dst_r), lo, hp, lo, hp3,
          Bp.BirP.lt_succ_self(lo), hhp3,
          BSp.val_rel_bound_frame_below(labs, mem, m3, Pg.Program.bytes(acc), Sm.Sem.reg_get(regs, dst_r), lo, hp, hag3, hrel_acc))) :
        BSp.ValRelBound(labs, m3, Sm.Sem.reg_get(regs3, dst_r), Pg.Program.bytes(acc), lo, hp3)}
      +r_cb = BSp.decode_cons_byte_sound(~on_call, ~alloc, labs, hlabs, dst_r, tmp_base, regs3, m3, b, acc, lo, hp3,
        hdst_lt, BSp.nat_le_trans(lo, hp, hp3, hlo_hp, hhp3), hrel_acc3, hrel_w)
      BSp.decode_loop_sound.step_cb(~on_call, labs, ptr_r, dst_r, tmp_base, regs, mem, regs1, regs2, regs3, m3, hp3,
        i_prev, b, acc, lo, hp, hdst_lt, e_dec, e_rb, e_bl, hrag3_1, hrag1_0, hi1, hhp3, hag3, r_cb)

def BSp.decode_loop_sound.step_rb(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~alloc: @+m: List<&2, Word(8n)> -> @+w: U32 -> @+hp: Nat -> BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(w)], m), m, w, hp),
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.LabsHasCodec(labs),
  +ptr_r: Nat, +dst_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +regs1: List<&2, Word(64n)>,
  +ptr_w: Word(64n), +i_prev: Word(64n), +b: Word(8n), +acc: List<&2, Word(8n)>, +lo: Nat, +hp: Nat,
  +hdst_lt: {Nat.is_lt(dst_r, tmp_base) == True{} : Bool},
  +hlo_hp: {Nat.is_lt(lo, 1n+hp) == True{} : Bool},
  +hb_eq: {Sm.Sem.byte_get(mem, Sm.Sem.addr32(Word.add(64n, ptr_w, i_prev), 0)) == b : Word(8n)},
  +hrel_acc: BSp.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, dst_r), Pg.Program.bytes(acc), lo, hp),
  +e_dec: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
            regs, mem, Sm.Bir.Step.cont{regs1, mem}),
  +hrag1_0: BSp.RegsAgreeBelow(regs1, regs, tmp_base),
  +hi1: {Sm.Sem.reg_get(regs1, tmp_base) == i_prev : Word(64n)},
  r_rb: LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.And2(BSp.ExecTo(~on_call, BSp.decode_read_byte_stmt(ptr_r, tmp_base), regs1, mem, Sm.Bir.Step.cont{regs2, mem}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs2, regs1, 1n+tmp_base),
               {Sm.Sem.reg_get(regs2, 1n+tmp_base)
                 == Sd.Word.cat(8n, 56n, Sm.Sem.byte_get(mem, Sm.Sem.addr32(Word.add(64n, ptr_w, i_prev), 0)), Word.zero(56n)) : Word(64n)})))
) -> BSp.DecodeOuterBodyOutcome(~on_call, labs, ptr_r, dst_r, tmp_base, regs, mem, i_prev, b, acc, lo, hp):
  (+regs2, (e_rb, (hrag2, hbyte2_raw))) = r_rb
  +hbyte2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 1n+tmp_base),
    Sd.Word.cat(8n, 56n, Sm.Sem.byte_get(mem, Sm.Sem.addr32(Word.add(64n, ptr_w, i_prev), 0)), Word.zero(56n)),
    Sd.Word.cat(8n, 56n, b, Word.zero(56n)), hbyte2_raw,
    Equal.cong(Word(8n), Word(64n), x => Sd.Word.cat(8n, 56n, x, Word.zero(56n)),
      Sm.Sem.byte_get(mem, Sm.Sem.addr32(Word.add(64n, ptr_w, i_prev), 0)), b, hb_eq))
  +r_bl = BSp.decode_bit_loop_sound(~on_call, ~alloc, labs, hlabs, tmp_base, regs2, mem, b, lo, hp, hlo_hp, hbyte2)
  BSp.decode_loop_sound.step_bl(~on_call, ~alloc, labs, hlabs, ptr_r, dst_r, tmp_base, regs, mem, regs1, regs2, i_prev, b, acc, lo, hp,
    hdst_lt, hlo_hp, hrel_acc, e_dec, e_rb, hrag2, hrag1_0, hi1, r_bl)

def BSp.decode_loop_sound.step_body(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~alloc: @+m: List<&2, Word(8n)> -> @+w: U32 -> @+hp: Nat -> BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(w)], m), m, w, hp),
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.LabsHasCodec(labs),
  +ptr_r: Nat, +dst_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +ptr_w: Word(64n), +i_prev: Word(64n), +b: Word(8n), +acc: List<&2, Word(8n)>, +lo: Nat, +hp: Nat,
  +hptr_lt: {Nat.is_lt(ptr_r, tmp_base) == True{} : Bool},
  +hdst_lt: {Nat.is_lt(dst_r, tmp_base) == True{} : Bool},
  +hlo_hp: {Nat.is_lt(lo, 1n+hp) == True{} : Bool},
  +hptr: {Sm.Sem.reg_get(regs, ptr_r) == ptr_w : Word(64n)},
  +hi_dec: {Word.sub(64n, Sm.Sem.reg_get(regs, tmp_base), Lo.Lower.w64(1)) == i_prev : Word(64n)},
  +hhi_addr: {Sd.Word.high(32n, 32n, Word.add(64n, ptr_w, i_prev)) == Word.zero(32n) : Word(32n)},
  +hb_eq: {Sm.Sem.byte_get(mem, Sm.Sem.addr32(Word.add(64n, ptr_w, i_prev), 0)) == b : Word(8n)},
  +hrel_acc: BSp.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, dst_r), Pg.Program.bytes(acc), lo, hp)
) -> BSp.DecodeOuterBodyOutcome(~on_call, labs, ptr_r, dst_r, tmp_base, regs, mem, i_prev, b, acc, lo, hp):
  +s_dec = {Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}} : Ir.Bir.Stmt}
  +regs1 = Sm.Sem.reg_set(regs, tmp_base, i_prev)
  +e_dec = {(%hi_dec : BSp.ExecTo(~on_call, s_dec, regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, tmp_base, _), mem});
    BSp.exec_to_set(~on_call, tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}, regs, mem)) :
    BSp.ExecTo(~on_call, s_dec, regs, mem, Sm.Bir.Step.cont{regs1, mem})}
  +hptr1 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, ptr_r), Sm.Sem.reg_get(regs, ptr_r), ptr_w,
    Bp.BirP.reg_get_set_other(regs, tmp_base, ptr_r, i_prev)(Bp.BirP.lt_ne(ptr_r, tmp_base, hptr_lt)), hptr)
  +hi1 = Bp.BirP.reg_get_set_same(regs, tmp_base, i_prev)
  +hrag1_0 = BSp.regs_agree_below_set_above(regs, tmp_base, i_prev, tmp_base, Bp.BirP.lt_succ_self(tmp_base))
  BSp.decode_loop_sound.step_rb(~on_call, ~alloc, labs, hlabs, ptr_r, dst_r, tmp_base, regs, mem, regs1,
    ptr_w, i_prev, b, acc, lo, hp, hdst_lt, hlo_hp, hb_eq, hrel_acc, e_dec, hrag1_0, hi1,
    BSp.decode_read_byte_sound(~on_call, ptr_r, tmp_base, regs1, mem, ptr_w, i_prev, hptr1, hi1, hhi_addr))

def BSp.regs_agree_below_set_same_id.pt(
  +regs: List<&2, Word(64n)>, +dst: Nat, +p: Nat, eq: Bool, heq: {Nat.is_eq(dst, p) == eq : Bool}
) -> {Sm.Sem.reg_get(regs, p) == Sm.Sem.reg_get(Sm.Sem.reg_set(regs, dst, Sm.Sem.reg_get(regs, dst)), p) : Word(64n)}:
  match eq:
    case True{}:
      +hdp = BSp.nat_eq_implies(dst, p, heq)
      %Equal.sym(Nat, dst, p, hdp) :
        {Sm.Sem.reg_get(regs, p) == Sm.Sem.reg_get(Sm.Sem.reg_set(regs, _, Sm.Sem.reg_get(regs, _)), p) : Word(64n)}
      Equal.sym(Word(64n), Sm.Sem.reg_get(Sm.Sem.reg_set(regs, p, Sm.Sem.reg_get(regs, p)), p), Sm.Sem.reg_get(regs, p),
        Bp.BirP.reg_get_set_same(regs, p, Sm.Sem.reg_get(regs, p)))
    case False{}:
      Equal.sym(Word(64n), Sm.Sem.reg_get(Sm.Sem.reg_set(regs, dst, Sm.Sem.reg_get(regs, dst)), p), Sm.Sem.reg_get(regs, p),
        Bp.BirP.reg_get_set_other(regs, dst, p, Sm.Sem.reg_get(regs, dst))(heq))

def BSp.regs_agree_below_set_same_id(
  +bound: Nat, +regs: List<&2, Word(64n)>, +dst: Nat
) -> BSp.RegsAgreeBelow(regs, Sm.Sem.reg_set(regs, dst, Sm.Sem.reg_get(regs, dst)), bound):
  match bound:
    case 0n: Unit{}
    case 1n+p:
      (BSp.regs_agree_below_set_same_id.pt(regs, dst, p, Nat.is_eq(dst, p), {==}),
       BSp.regs_agree_below_set_same_id(p, regs, dst))

def BSp.decode_loop_sound.on_step(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +ptr_r: Nat, +dst_r: Nat, +tmp_base: Nat,
  +m: Nat, +done: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +mem0: List<&2, Word(8n)>,
  +ptr_w: Word(64n), +i_prev: Word(64n), +lo: Nat, +hp: Nat,
  +hptr_lt: {Nat.is_lt(ptr_r, tmp_base) == True{} : Bool},
  +hptr_ne_dst: {Nat.is_eq(dst_r, ptr_r) == False{} : Bool},
  +hlo_hp: {Nat.is_lt(lo, 1n+hp) == True{} : Bool},
  +hmem_lo: BSp.MemAgreeBelow(mem, mem0, lo),
  +hptr: {Sm.Sem.reg_get(regs, ptr_r) == ptr_w : Word(64n)},
  +hcond: {Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, tmp_base)) == True{} : Bool},
  r_step: BSp.DecodeOuterBodyOutcome(~on_call, labs, ptr_r, dst_r, tmp_base, regs, mem, i_prev,
            Sm.Sem.byte_get(mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), m)),
            BSp.slice_bytes(done, mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), 1n+m)), lo, hp),
  k_next: @+regs_mid: List<&2, Word(64n)> -> @+mem_mid: List<&2, Word(8n)> -> @+hp_mid: Nat ->
    @+hlo_mid: {Nat.is_lt(lo, 1n+hp_mid) == True{} : Bool} ->
    @+hmem_mid_lo: BSp.MemAgreeBelow(mem_mid, mem0, lo) ->
    @+hptr_mid: {Sm.Sem.reg_get(regs_mid, ptr_r) == ptr_w : Word(64n)} ->
    @+hi_mid: {Sm.Sem.reg_get(regs_mid, tmp_base) == i_prev : Word(64n)} ->
    @+hrel_mid: BSp.ValRelBound(labs, mem_mid, Sm.Sem.reg_get(regs_mid, dst_r),
                  Pg.Program.bytes(BSp.slice_bytes(1n+done, mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), m))), lo, hp_mid) ->
    BSp.DecodeOutcome(~on_call, labs,
      Ir.Bir.Stmt.while{Ir.Bir.Expr.get{tmp_base}, BSp.decode_outer_body_stmt(ptr_r, dst_r, tmp_base)},
      dst_r, tmp_base, regs_mid, mem_mid, BSp.slice_bytes(Nat.add(m, 1n+done), mem0, Sm.Sem.addr32(ptr_w, 0)), lo, hp_mid)
) ->
  BSp.DecodeOutcome(~on_call, labs,
    Ir.Bir.Stmt.while{Ir.Bir.Expr.get{tmp_base}, BSp.decode_outer_body_stmt(ptr_r, dst_r, tmp_base)},
    dst_r, tmp_base, regs, mem, BSp.slice_bytes(1n+Nat.add(m, done), mem0, Sm.Sem.addr32(ptr_w, 0)), lo, hp):
  match r_step:
    case BSp.Or2.inr{(+mh, eh)}:
      BSp.Or2.inr{(mh, BSp.exec_to_while_halt(~on_call, Ir.Bir.Expr.get{tmp_base}, BSp.decode_outer_body_stmt(ptr_r, dst_r, tmp_base),
        regs, mem, 1, mh, hcond, eh))}
    case BSp.Or2.inl{oks}:
      (+p_mid, u1) = oks
      (+regs_mid, u2) = u1
      (+mem_mid, u3) = u2
      (+hp_mid, u4) = u3
      (e_body, u5) = u4
      (hdst_mid, u6) = u5
      (hi_mid, u7) = u6
      (+hrag_mid, u8) = u7
      (+hhp_mid, u9) = u8
      (+hag_mid, hrel_mid) = u9
      +hptr_mid = Equal.trans(Word(64n), Sm.Sem.reg_get(regs_mid, ptr_r), Sm.Sem.reg_get(Sm.Sem.reg_set(regs, dst_r, p_mid), ptr_r), ptr_w,
        BSp.regs_agree_below_get(regs_mid, Sm.Sem.reg_set(regs, dst_r, p_mid), tmp_base, ptr_r, hrag_mid, hptr_lt),
        Equal.trans(Word(64n), Sm.Sem.reg_get(Sm.Sem.reg_set(regs, dst_r, p_mid), ptr_r), Sm.Sem.reg_get(regs, ptr_r), ptr_w,
          Bp.BirP.reg_get_set_other(regs, dst_r, ptr_r, p_mid)(hptr_ne_dst), hptr))
      +hmem_mid_lo = BSp.mem_agree_below_trans(mem_mid, mem, mem0, lo,
        BSp.mem_agree_below_weaken(mem_mid, mem, lo, hp, hlo_hp, hag_mid), hmem_lo)
      +hrel_mid_r = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs_mid, dst_r), p_mid, hdst_mid) :
        BSp.ValRelBound(labs, mem_mid, _, Pg.Program.bytes(BSp.slice_bytes(1n+done, mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), m))), lo, hp_mid);
        %LP.LP.nat_add_succ_r(Sm.Sem.addr32(ptr_w, 0), m) :
        BSp.ValRelBound(labs, mem_mid, p_mid, Pg.Program.bytes(Con{Sm.Sem.byte_get(mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), m)), BSp.slice_bytes(done, mem0, _)}), lo, hp_mid);
        hrel_mid) :
        BSp.ValRelBound(labs, mem_mid, Sm.Sem.reg_get(regs_mid, dst_r),
          Pg.Program.bytes(BSp.slice_bytes(1n+done, mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), m))), lo, hp_mid)}
      +rec = k_next(regs_mid, mem_mid, hp_mid, BSp.nat_le_trans(lo, hp, hp_mid, hlo_hp, hhp_mid), hmem_mid_lo, hptr_mid, hi_mid, hrel_mid_r)
      +rec_eq = {(%LP.LP.nat_add_succ_r(m, done) :
        BSp.DecodeOutcome(~on_call, labs,
          Ir.Bir.Stmt.while{Ir.Bir.Expr.get{tmp_base}, BSp.decode_outer_body_stmt(ptr_r, dst_r, tmp_base)},
          dst_r, tmp_base, regs_mid, mem_mid, BSp.slice_bytes(_, mem0, Sm.Sem.addr32(ptr_w, 0)), lo, hp_mid); rec) :
        BSp.DecodeOutcome(~on_call, labs,
          Ir.Bir.Stmt.while{Ir.Bir.Expr.get{tmp_base}, BSp.decode_outer_body_stmt(ptr_r, dst_r, tmp_base)},
          dst_r, tmp_base, regs_mid, mem_mid, BSp.slice_bytes(1n+Nat.add(m, done), mem0, Sm.Sem.addr32(ptr_w, 0)), lo, hp_mid)}
      BSp.decode_loop_sound.join_rec(~on_call, labs, ptr_r, dst_r, tmp_base, regs, mem, p_mid, regs_mid, mem_mid,
        BSp.slice_bytes(1n+Nat.add(m, done), mem0, Sm.Sem.addr32(ptr_w, 0)), lo, hp, hp_mid,
        hcond, e_body, hrag_mid, hhp_mid, hag_mid, rec_eq)

# Main induction for `Lower.emit_decode_bytes`'s outer `while` loop!
def BSp.decode_loop_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~alloc: @+m: List<&2, Word(8n)> -> @+w: U32 -> @+hp: Nat -> BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(w)], m), m, w, hp),
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.LabsHasCodec(labs),
  +ptr_r: Nat, +dst_r: Nat, +tmp_base: Nat,
  +rem: Nat, +done: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +mem0: List<&2, Word(8n)>,
  +ptr_w: Word(64n), +i_w: Word(64n), +lo: Nat, +hp: Nat,
  +hptr_lt: {Nat.is_lt(ptr_r, tmp_base) == True{} : Bool},
  +hdst_lt: {Nat.is_lt(dst_r, tmp_base) == True{} : Bool},
  +hptr_ne_dst: {Nat.is_eq(dst_r, ptr_r) == False{} : Bool},
  +hlo_hp: {Nat.is_lt(lo, 1n+hp) == True{} : Bool},
  +hslice_lo: {Nat.is_lt(Nat.add(Sm.Sem.addr32(ptr_w, 0), rem), 1n+lo) == True{} : Bool},
  +hmem_lo: BSp.MemAgreeBelow(mem, mem0, lo),
  +hptr: {Sm.Sem.reg_get(regs, ptr_r) == ptr_w : Word(64n)},
  +hi_eq: {Sm.Sem.reg_get(regs, tmp_base) == i_w : Word(64n)},
  +hrel_acc: BSp.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, dst_r),
               Pg.Program.bytes(BSp.slice_bytes(done, mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), rem))), lo, hp),
  hrange: BSp.AddrRangeOk(rem, ptr_w, i_w)
) ->
  BSp.DecodeOutcome(~on_call, labs,
    Ir.Bir.Stmt.while{Ir.Bir.Expr.get{tmp_base}, BSp.decode_outer_body_stmt(ptr_r, dst_r, tmp_base)},
    dst_r, tmp_base, regs, mem,
    BSp.slice_bytes(Nat.add(rem, done), mem0, Sm.Sem.addr32(ptr_w, 0)), lo, hp):
  match rem:
    case 0n:
      +hcond = Equal.trans(Bool, Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, tmp_base)), Sm.Sem.is_nonzero(Word.zero(64n)), False{},
        Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(x), Sm.Sem.reg_get(regs, tmp_base), Word.zero(64n),
          Equal.trans(Word(64n), Sm.Sem.reg_get(regs, tmp_base), i_w, Word.zero(64n), hi_eq, hrange)), {==})
      +hadd0 = LP.LP.nat_add_zero_r(Sm.Sem.addr32(ptr_w, 0))
      +hrel_done = {(%hadd0 :
        BSp.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, dst_r), Pg.Program.bytes(BSp.slice_bytes(done, mem0, _)), lo, hp); hrel_acc) :
        BSp.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, dst_r), Pg.Program.bytes(BSp.slice_bytes(done, mem0, Sm.Sem.addr32(ptr_w, 0))), lo, hp)}
      +hrag_self = BSp.regs_agree_below_set_same_id(tmp_base, regs, dst_r)
      BSp.Or2.inl{(Sm.Sem.reg_get(regs, dst_r), (regs, (mem, (hp,
        (BSp.exec_to_while_done(~on_call, Ir.Bir.Expr.get{tmp_base}, BSp.decode_outer_body_stmt(ptr_r, dst_r, tmp_base), regs, mem, hcond),
        ({==}, (hrag_self, (Bp.BirP.lt_succ_self(hp), (BSp.mem_agree_below_refl(mem, hp), hrel_done)))))))))}
    case 1n+m:
      (+i_prev, q1) = hrange
      (+hi_inc, q2) = q1
      (hi_nz, q3) = q2
      (hhi_addr, q4) = q3
      (+haddr_eq, hrange_m) = q4
      +hcond = Equal.trans(Bool, Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, tmp_base)), Sm.Sem.is_nonzero(i_w), True{},
        Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(x), Sm.Sem.reg_get(regs, tmp_base), i_w, hi_eq),
        Equal.cong(Bool, Bool, x => Bool.not(x), Sd.Word.is_zero(64n, i_w), False{}, hi_nz))
      +hi_dec = Equal.trans(Word(64n), Word.sub(64n, Sm.Sem.reg_get(regs, tmp_base), Lo.Lower.w64(1)),
        Word.sub(64n, Word.inc(64n, i_prev), Lo.Lower.w64(1)), i_prev,
        Equal.cong(Word(64n), Word(64n), x => Word.sub(64n, x, Lo.Lower.w64(1)), Sm.Sem.reg_get(regs, tmp_base), Word.inc(64n, i_prev),
          Equal.trans(Word(64n), Sm.Sem.reg_get(regs, tmp_base), i_w, Word.inc(64n, i_prev), hi_eq, hi_inc)),
        BSp.word_sub_one_inc(i_prev))
      +hidx_lt_lo = {(%LP.LP.nat_add_succ_r(Sm.Sem.addr32(ptr_w, 0), m) :
        {Nat.is_lt(_, 1n+lo) == True{} : Bool}; hslice_lo) :
        {Nat.is_lt(Nat.add(Sm.Sem.addr32(ptr_w, 0), m), lo) == True{} : Bool}}
      +hb_eq = Equal.trans(Word(8n),
        Sm.Sem.byte_get(mem, Sm.Sem.addr32(Word.add(64n, ptr_w, i_prev), 0)),
        Sm.Sem.byte_get(mem, Nat.add(Sm.Sem.addr32(ptr_w, 0), m)),
        Sm.Sem.byte_get(mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), m)),
        Equal.cong(Nat, Word(8n), a => Sm.Sem.byte_get(mem, a), Sm.Sem.addr32(Word.add(64n, ptr_w, i_prev), 0), Nat.add(Sm.Sem.addr32(ptr_w, 0), m), haddr_eq),
        BSp.mem_agree_below_get(mem, mem0, lo, Nat.add(Sm.Sem.addr32(ptr_w, 0), m), hmem_lo, hidx_lt_lo))
      +r_step = BSp.decode_loop_sound.step_body(~on_call, ~alloc, labs, hlabs, ptr_r, dst_r, tmp_base, regs, mem,
        ptr_w, i_prev, Sm.Sem.byte_get(mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), m)),
        BSp.slice_bytes(done, mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), 1n+m)), lo, hp,
        hptr_lt, hdst_lt, hlo_hp, hptr, hi_dec, hhi_addr, hb_eq, hrel_acc)
      BSp.decode_loop_sound.on_step(~on_call, labs, ptr_r, dst_r, tmp_base, m, done, regs, mem, mem0, ptr_w, i_prev, lo, hp,
        hptr_lt, hptr_ne_dst, hlo_hp, hmem_lo, hptr, hcond, r_step,
        regs_mid => mem_mid => hp_mid => hlo_mid => hmem_mid_lo => hptr_mid => hi_mid => hrel_mid_r =>
          BSp.decode_loop_sound(~on_call, ~alloc, labs, hlabs, ptr_r, dst_r, tmp_base, m, 1n+done,
            regs_mid, mem_mid, mem0, ptr_w, i_prev, lo, hp_mid,
            hptr_lt, hdst_lt, hptr_ne_dst, hlo_mid, Bp.BirP.lt_step(Nat.add(Sm.Sem.addr32(ptr_w, 0), m), lo, hidx_lt_lo),
            hmem_mid_lo, hptr_mid, hi_mid, hrel_mid_r, hrange_m))

# Top-level theorem for `Lower.emit_decode_bytes`:
# Decodes ANY linear-memory byte slice `mem[ptr .. ptr + len)` into a heap value satisfying
# `BSp.ValRelBound(labs, mem2, dst_val, Pg.Program.bytes(BSp.slice_bytes(len, mem, ptr)), lo, hp2)`
# (hence `LP.LP.ValRel`) or halts cleanly with status 1 on OOM!
def BSp.emit_decode_bytes_sound.join(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +ptr_r: Nat, +len_r: Nat, +dst_r: Nat, +tmp_base: Nat,
  +len: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +p0: Word(64n), +m1: List<&2, Word(8n)>, +hp1: Nat, +ptr_w: Word(64n), +len_w: Word(64n),
  +lo: Nat, +hp: Nat,
  +e0: BSp.ExecTo(~on_call, Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.nil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), dst_r),
         regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst_r, p0), m1}),
  +e_set: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{len_r}},
            Sm.Sem.reg_set(regs, dst_r, p0), m1, Sm.Bir.Step.cont{Sm.Sem.reg_set(Sm.Sem.reg_set(regs, dst_r, p0), tmp_base, len_w), m1}),
  +hhp1: {Nat.is_lt(hp, 1n+hp1) == True{} : Bool},
  +hag1: BSp.MemAgreeBelow(m1, mem, hp),
  r_wh: BSp.DecodeOutcome(~on_call, labs,
          Ir.Bir.Stmt.while{Ir.Bir.Expr.get{tmp_base}, BSp.decode_outer_body_stmt(ptr_r, dst_r, tmp_base)},
          dst_r, tmp_base, Sm.Sem.reg_set(Sm.Sem.reg_set(regs, dst_r, p0), tmp_base, len_w), m1,
          BSp.slice_bytes(len, mem, Sm.Sem.addr32(ptr_w, 0)), lo, hp1)
) ->
  BSp.DecodeOutcome(~on_call, labs, Lo.Lower.emit_decode_bytes(ptr_r, len_r, dst_r, tmp_base),
    dst_r, tmp_base, regs, mem, BSp.slice_bytes(len, mem, Sm.Sem.addr32(ptr_w, 0)), lo, hp):
  match r_wh:
    case BSp.Or2.inr{(+mh, eh)}:
      +s0 = Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.nil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), dst_r)
      +s_set = {Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{len_r}} : Ir.Bir.Stmt}
      +s_wh = {Ir.Bir.Stmt.while{Ir.Bir.Expr.get{tmp_base}, BSp.decode_outer_body_stmt(ptr_r, dst_r, tmp_base)} : Ir.Bir.Stmt}
      +regs1 = Sm.Sem.reg_set(regs, dst_r, p0)
      +regs2 = Sm.Sem.reg_set(regs1, tmp_base, len_w)
      BSp.Or2.inr{(mh, BSp.exec_to_seq(~on_call, s0, Ir.Bir.Stmt.seq{s_set, s_wh}, regs, mem, regs1, m1, Sm.Bir.Step.halt{1, mh}, {==},
        e0, BSp.exec_to_seq(~on_call, s_set, s_wh, regs1, m1, regs2, m1, Sm.Bir.Step.halt{1, mh}, {==}, e_set, eh)))}
    case BSp.Or2.inl{okw}:
      (+p_out, u1) = okw
      (+regs_f, u2) = u1
      (+m_f, u3) = u2
      (+hp_f, u4) = u3
      (ew, u5) = u4
      (hdst_f, u6) = u5
      (hrag_f, u7) = u6
      (+hhp_f, u8) = u7
      (hag_f, hrel_f) = u8
      +s0 = Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.nil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), dst_r)
      +s_set = {Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{len_r}} : Ir.Bir.Stmt}
      +s_wh = {Ir.Bir.Stmt.while{Ir.Bir.Expr.get{tmp_base}, BSp.decode_outer_body_stmt(ptr_r, dst_r, tmp_base)} : Ir.Bir.Stmt}
      +regs1 = Sm.Sem.reg_set(regs, dst_r, p0)
      +regs2 = Sm.Sem.reg_set(regs1, tmp_base, len_w)
      +hrag2_1 = BSp.regs_agree_below_set_above(regs1, tmp_base, len_w, tmp_base, Bp.BirP.lt_succ_self(tmp_base))
      +hrag_all = BSp.regs_agree_below_trans(regs_f, Sm.Sem.reg_set(regs2, dst_r, p_out), Sm.Sem.reg_set(regs, dst_r, p_out), tmp_base,
        hrag_f,
        BSp.regs_agree_below_trans(Sm.Sem.reg_set(regs2, dst_r, p_out), Sm.Sem.reg_set(regs1, dst_r, p_out), Sm.Sem.reg_set(regs, dst_r, p_out), tmp_base,
          BSp.regs_agree_below_set_congr(tmp_base, regs2, regs1, dst_r, p_out, hrag2_1),
          BSp.regs_agree_below_set_same_twice(tmp_base, regs, dst_r, p0, p_out)))
      BSp.Or2.inl{(p_out, (regs_f, (m_f, (hp_f,
        (BSp.exec_to_seq(~on_call, s0, Ir.Bir.Stmt.seq{s_set, s_wh}, regs, mem, regs1, m1, Sm.Bir.Step.cont{regs_f, m_f}, {==},
          e0, BSp.exec_to_seq(~on_call, s_set, s_wh, regs1, m1, regs2, m1, Sm.Bir.Step.cont{regs_f, m_f}, {==}, e_set, ew)),
        (hdst_f, (hrag_all, (BSp.nat_le_trans(hp, hp1, hp_f, hhp1, hhp_f),
          (BSp.mem_agree_below_trans(m_f, m1, mem, hp, BSp.mem_agree_below_weaken(m_f, m1, hp, hp1, hhp1, hag_f), hag1),
           hrel_f)))))))))}

def BSp.emit_decode_bytes_sound.r0(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~alloc: @+m: List<&2, Word(8n)> -> @+w: U32 -> @+hp: Nat -> BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(w)], m), m, w, hp),
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.LabsHasCodec(labs),
  +ptr_r: Nat, +len_r: Nat, +dst_r: Nat, +tmp_base: Nat,
  +len: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +ptr_w: Word(64n), +len_w: Word(64n), +lo: Nat, +hp: Nat,
  +hptr_lt: {Nat.is_lt(ptr_r, tmp_base) == True{} : Bool},
  +hdst_lt: {Nat.is_lt(dst_r, tmp_base) == True{} : Bool},
  +hptr_ne_dst: {Nat.is_eq(dst_r, ptr_r) == False{} : Bool},
  +hlen_ne_dst: {Nat.is_eq(dst_r, len_r) == False{} : Bool},
  +hlo_hp: {Nat.is_lt(lo, 1n+hp) == True{} : Bool},
  +hslice_lo: {Nat.is_lt(Nat.add(Sm.Sem.addr32(ptr_w, 0), len), 1n+lo) == True{} : Bool},
  +hptr: {Sm.Sem.reg_get(regs, ptr_r) == ptr_w : Word(64n)},
  +hlen: {Sm.Sem.reg_get(regs, len_r) == len_w : Word(64n)},
  hrange: BSp.AddrRangeOk(len, ptr_w, len_w),
  r0: BSp.AllocTupOutcome(~on_call, labs,
        Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.nil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), dst_r),
        dst_r, regs, mem, Pg.Program.bytes([]), lo, hp)
) ->
  BSp.DecodeOutcome(~on_call, labs, Lo.Lower.emit_decode_bytes(ptr_r, len_r, dst_r, tmp_base),
    dst_r, tmp_base, regs, mem, BSp.slice_bytes(len, mem, Sm.Sem.addr32(ptr_w, 0)), lo, hp):
  match r0:
    case BSp.Or2.inr{(+mh, eh)}:
      +s0 = Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.nil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), dst_r)
      +s_set = {Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{len_r}} : Ir.Bir.Stmt}
      +s_wh = {Ir.Bir.Stmt.while{Ir.Bir.Expr.get{tmp_base}, BSp.decode_outer_body_stmt(ptr_r, dst_r, tmp_base)} : Ir.Bir.Stmt}
      BSp.Or2.inr{(mh, BSp.exec_to_seq_halt(~on_call, s0, Ir.Bir.Stmt.seq{s_set, s_wh}, regs, mem, 1, mh, eh))}
    case BSp.Or2.inl{ok0}:
      (+p0, u1) = ok0
      (+m1, u2) = u1
      (+hp1, u3) = u2
      (e0, u4) = u3
      (+hhp1, u5) = u4
      (+hag1, hrel0) = u5
      +s_set = {Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{len_r}} : Ir.Bir.Stmt}
      +s_wh = {Ir.Bir.Stmt.while{Ir.Bir.Expr.get{tmp_base}, BSp.decode_outer_body_stmt(ptr_r, dst_r, tmp_base)} : Ir.Bir.Stmt}
      +regs1 = Sm.Sem.reg_set(regs, dst_r, p0)
      +regs2 = Sm.Sem.reg_set(regs1, tmp_base, len_w)
      +hlen1 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, len_r), Sm.Sem.reg_get(regs, len_r), len_w,
        Bp.BirP.reg_get_set_other(regs, dst_r, len_r, p0)(hlen_ne_dst), hlen)
      +e_set = {(%hlen1 : BSp.ExecTo(~on_call, s_set, regs1, m1, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, tmp_base, _), m1});
        BSp.exec_to_set(~on_call, tmp_base, Ir.Bir.Expr.get{len_r}, regs1, m1)) :
        BSp.ExecTo(~on_call, s_set, regs1, m1, Sm.Bir.Step.cont{regs2, m1})}
      +hptr2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, ptr_r), Sm.Sem.reg_get(regs1, ptr_r), ptr_w,
        Bp.BirP.reg_get_set_other(regs1, tmp_base, ptr_r, len_w)(Bp.BirP.lt_ne(ptr_r, tmp_base, hptr_lt)),
        Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, ptr_r), Sm.Sem.reg_get(regs, ptr_r), ptr_w,
          Bp.BirP.reg_get_set_other(regs, dst_r, ptr_r, p0)(hptr_ne_dst), hptr))
      +hdst2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, dst_r), Sm.Sem.reg_get(regs1, dst_r), p0,
        Bp.BirP.reg_get_set_other(regs1, tmp_base, dst_r, len_w)(Bp.BirP.lt_ne(dst_r, tmp_base, hdst_lt)),
        Bp.BirP.reg_get_set_same(regs, dst_r, p0))
      +hrel0_2 = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs2, dst_r), p0, hdst2) :
        BSp.ValRelBound(labs, m1, _, Pg.Program.bytes([]), lo, hp1); hrel0) :
        BSp.ValRelBound(labs, m1, Sm.Sem.reg_get(regs2, dst_r), Pg.Program.bytes([]), lo, hp1)}
      +r_wh_raw = BSp.decode_loop_sound(~on_call, ~alloc, labs, hlabs, ptr_r, dst_r, tmp_base, len, 0n,
        regs2, m1, mem, ptr_w, len_w, lo, hp1,
        hptr_lt, hdst_lt, hptr_ne_dst, BSp.nat_le_trans(lo, hp, hp1, hlo_hp, hhp1), hslice_lo,
        BSp.mem_agree_below_weaken(m1, mem, lo, hp, hlo_hp, hag1), hptr2, Bp.BirP.reg_get_set_same(regs1, tmp_base, len_w),
        hrel0_2, hrange)
      +r_wh = {(%LP.LP.nat_add_zero_r(len) :
        BSp.DecodeOutcome(~on_call, labs, s_wh, dst_r, tmp_base, regs2, m1,
          BSp.slice_bytes(_, mem, Sm.Sem.addr32(ptr_w, 0)), lo, hp1); r_wh_raw) :
        BSp.DecodeOutcome(~on_call, labs, s_wh, dst_r, tmp_base, regs2, m1,
          BSp.slice_bytes(len, mem, Sm.Sem.addr32(ptr_w, 0)), lo, hp1)}
      BSp.emit_decode_bytes_sound.join(~on_call, labs, ptr_r, len_r, dst_r, tmp_base, len, regs, mem,
        p0, m1, hp1, ptr_w, len_w, lo, hp, e0, e_set, hhp1, hag1, r_wh)

def BSp.emit_decode_bytes_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~alloc: @+m: List<&2, Word(8n)> -> @+w: U32 -> @+hp: Nat -> BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(w)], m), m, w, hp),
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.LabsHasCodec(labs),
  +ptr_r: Nat, +len_r: Nat, +dst_r: Nat, +tmp_base: Nat,
  +len: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +ptr_w: Word(64n), +len_w: Word(64n), +lo: Nat, +hp: Nat,
  +hptr_lt: {Nat.is_lt(ptr_r, tmp_base) == True{} : Bool},
  +hdst_lt: {Nat.is_lt(dst_r, tmp_base) == True{} : Bool},
  +hptr_ne_dst: {Nat.is_eq(dst_r, ptr_r) == False{} : Bool},
  +hlen_ne_dst: {Nat.is_eq(dst_r, len_r) == False{} : Bool},
  +hlo_hp: {Nat.is_lt(lo, 1n+hp) == True{} : Bool},
  +hslice_lo: {Nat.is_lt(Nat.add(Sm.Sem.addr32(ptr_w, 0), len), 1n+lo) == True{} : Bool},
  +hptr: {Sm.Sem.reg_get(regs, ptr_r) == ptr_w : Word(64n)},
  +hlen: {Sm.Sem.reg_get(regs, len_r) == len_w : Word(64n)},
  hrange: BSp.AddrRangeOk(len, ptr_w, len_w)
) ->
  BSp.DecodeOutcome(~on_call, labs, Lo.Lower.emit_decode_bytes(ptr_r, len_r, dst_r, tmp_base),
    dst_r, tmp_base, regs, mem, BSp.slice_bytes(len, mem, Sm.Sem.addr32(ptr_w, 0)), lo, hp):
  (hl_unit, (_, (_, (hl_nil, _)))) = hlabs
  +r0 = BSp.emit_alloc_tup_bound(~on_call, labs, Lo.Lower.imm_lab(Lo.Lower.lab.nil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), dst_r,
    regs, mem, Bk.Term.Lab{Pg.Program.name.nil()}, Bk.Term.Lab{Pg.Program.name.unit()}, lo, hp, hlo_hp,
    {==}, {==}, (Lo.Lower.lab.nil(), (hl_nil, {==})), (Lo.Lower.lab.unit(), (hl_unit, {==})), alloc(mem, 2, hp))
  BSp.emit_decode_bytes_sound.r0(~on_call, ~alloc, labs, hlabs, ptr_r, len_r, dst_r, tmp_base, len, regs, mem,
    ptr_w, len_w, lo, hp, hptr_lt, hdst_lt, hptr_ne_dst, hlen_ne_dst, hlo_hp, hslice_lo, hptr, hlen, hrange, r0)





def BSp.oom_on_call(fn_idx: U32, args: List<&2, Word(64n)>, mem: List<&2, Word(8n)>) -> Sm.Bir.Step:
  Sm.Bir.Step.ret{Word.zero(64n), mem}

def BSp.oom_alloc(+m: List<&2, Word(8n)>, +w: U32, +hp: Nat) ->
  BSp.AllocStep(BSp.oom_on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(w)], m), m, w, hp):
  BSp.Or2.inr{(m, {==})}

def BSp.decode_oom_witness(+regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +ptr_w: Word(64n), +hptr: {Sm.Sem.reg_get(regs, 0n) == ptr_w : Word(64n)},
  +hlen: {Sm.Sem.reg_get(regs, 1n) == Word.zero(64n) : Word(64n)}
) ->
  BSp.DecodeOutcome(~BSp.oom_on_call, Lo.Lower.seed_labs(), Lo.Lower.emit_decode_bytes(0n, 1n, 2n, 6n),
    2n, 6n, regs, mem, [], Sm.Sem.addr32(ptr_w, 0), Sm.Sem.addr32(ptr_w, 0)):
  +p0 = Sm.Sem.addr32(ptr_w, 0)
  BSp.emit_decode_bytes_sound(~BSp.oom_on_call, ~BSp.oom_alloc, Lo.Lower.seed_labs(), BSp.seed_labs_has_codec(),
    0n, 1n, 2n, 6n, 0n, regs, mem, ptr_w, Word.zero(64n), p0, p0,
    {==}, {==}, {==}, {==}, Bp.BirP.lt_succ_self(p0),
    (%Equal.sym(Nat, Nat.add(p0, 0n), p0, LP.LP.nat_add_zero_r(p0)) : {Nat.is_lt(_, 1n+p0) == True{} : Bool}; Bp.BirP.lt_succ_self(p0)),
    hptr, hlen, {==})


# ==============================================================================
# 3.4 `Lower.emit_encode_bytes` Soundness & Invalid-Value Traps
# ==============================================================================

def BSp.exec_check_tup_ok(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +a: Bk.Term, +b: Bk.Term,
  hrel: LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs, r), Bk.Term.Tup{Bk.Quan.Q1{}, a, b})
) -> BSp.ExecTo(~on_call, Lo.Lower.emit_check_tup(r), regs, mem, Sm.Bir.Step.cont{regs, mem}):
  (3n, LP.LP.emit_check_tup_pass(~on_call, 0n, labs, r, regs, mem, a, b, hrel))

def BSp.exec_expect_eq_ok(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +lhs: Ir.Bir.Expr, +rhs: Ir.Bir.Expr,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  heq: {Sm.Sem.eval_expr(lhs, regs, mem) == Sm.Sem.eval_expr(rhs, regs, mem) : Word(64n)}
) -> BSp.ExecTo(~on_call, Lo.Lower.emit_expect_eq(lhs, rhs), regs, mem, Sm.Bir.Step.cont{regs, mem}):
  (2n, LP.LP.emit_expect_eq_pass(~on_call, 0n, lhs, rhs, regs, mem, heq))

def BSp.exec_expect_eq_halt(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +lhs: Ir.Bir.Expr, +rhs: Ir.Bir.Expr,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  hne: {Sm.Sem.eval_expr(lhs, regs, mem) != Sm.Sem.eval_expr(rhs, regs, mem) : Word(64n)}
) -> BSp.ExecTo(~on_call, Lo.Lower.emit_expect_eq(lhs, rhs), regs, mem, Sm.Bir.Step.halt{2, mem}):
  (2n, LP.LP.emit_expect_eq_halt(~on_call, 0n, lhs, rhs, regs, mem, hne))

def BSp.word64_of_nat(n: Nat) -> Word(64n):
  match n:
    case 0n: Word.zero(64n)
    case 1n+p: Word.inc(64n, BSp.word64_of_nat(p))

def BSp.word64_add_nat(n: Nat, +acc: Word(64n)) -> Word(64n):
  match n:
    case 0n: acc
    case 1n+p: BSp.word64_add_nat(p, Word.inc(64n, acc))

def BSp.word64_add_nat_eq(n: Nat, +acc: Word(64n)) ->
  {BSp.word64_add_nat(n, Word.inc(64n, acc)) == Word.inc(64n, BSp.word64_add_nat(n, acc)) : Word(64n)}:
  match n:
    case 0n: {==}
    case 1n+p: BSp.word64_add_nat_eq(p, Word.inc(64n, acc))

def BSp.word64_add_nat_zero(+n: Nat) ->
  {BSp.word64_add_nat(n, Word.zero(64n)) == BSp.word64_of_nat(n) : Word(64n)}:
  match n:
    case 0n: {==}
    case 1n+p:
      Equal.trans(Word(64n), BSp.word64_add_nat(p, Word.inc(64n, Word.zero(64n))),
        Word.inc(64n, BSp.word64_add_nat(p, Word.zero(64n))), Word.inc(64n, BSp.word64_of_nat(p)),
        BSp.word64_add_nat_eq(p, Word.zero(64n)),
        Equal.cong(Word(64n), Word(64n), x => Word.inc(64n, x),
          BSp.word64_add_nat(p, Word.zero(64n)), BSp.word64_of_nat(p), BSp.word64_add_nat_zero(p)))

def BSp.encode_count_body_stmt(+out_len_r: Nat, +tmp_base: Nat) -> Ir.Bir.Stmt:
  +cur_r = tmp_base
  +tag_r = {1n+tmp_base : Nat}
  +fs_r = {2n+tmp_base : Nat}
  +done_r = {8n+tmp_base : Nat}
  Ir.Bir.do([
    Lo.Lower.emit_check_tup(cur_r),
    Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{cur_r}, 8}},
    Ir.Bir.Stmt.set{fs_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{cur_r}, 16}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{tag_r}, Lo.Lower.imm_lab(Lo.Lower.lab.nil())},
      Ir.Bir.do([
        Lo.Lower.emit_expect_eq(Ir.Bir.Expr.get{fs_r}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
        Ir.Bir.Stmt.set{done_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
      ]),
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{tag_r}, Lo.Lower.imm_lab(Lo.Lower.lab.con())},
        Ir.Bir.do([
          Lo.Lower.emit_check_tup(fs_r),
          Ir.Bir.Stmt.set{fs_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fs_r}, 16}},
          Lo.Lower.emit_check_tup(fs_r),
          Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fs_r}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
          Ir.Bir.Stmt.set{cur_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fs_r}, 8}},
          Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}
        ]),
        Ir.Bir.Stmt.halt{2}
      }
    }
  ])

def BSp.encode_count_pass_stmt(+val_r: Nat, +out_len_r: Nat, +tmp_base: Nat) -> Ir.Bir.Stmt:
  +cur_r = tmp_base
  +done_r = {8n+tmp_base : Nat}
  Ir.Bir.do([
    Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
    Ir.Bir.Stmt.set{cur_r, Ir.Bir.Expr.get{val_r}},
    Ir.Bir.Stmt.set{done_r, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
    Ir.Bir.Stmt.while{Ir.Bir.Expr.get{done_r}, BSp.encode_count_body_stmt(out_len_r, tmp_base)}
  ])

def BSp.encode_alloc_buf_stmt(+out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat) -> Ir.Bir.Stmt:
  +tag_r = {1n+tmp_base : Nat}
  Ir.Bir.Stmt.if{
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{out_len_r}},
    Ir.Bir.Stmt.set{out_ptr_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
    Ir.Bir.do([
      Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{},
        Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
        Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}},
      Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.get{tag_r}], out_ptr_r},
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{out_ptr_r}},
        Ir.Bir.Stmt.halt{1},
        Ir.Bir.Stmt.set{out_ptr_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_ptr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}}}
      }
    ])
  }

def BSp.encode_decode_bit_body_stmt(+tmp_base: Nat) -> Ir.Bir.Stmt:
  +tag_r = {1n+tmp_base : Nat}
  +fs_r = {2n+tmp_base : Nat}
  +word_r = {3n+tmp_base : Nat}
  +byte_r = {4n+tmp_base : Nat}
  +bit_k_r = {5n+tmp_base : Nat}
  +bit_r = {7n+tmp_base : Nat}
  Ir.Bir.do([
    Lo.Lower.emit_check_tup(word_r),
    Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{word_r}, 8}, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())),
    Ir.Bir.Stmt.set{fs_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{word_r}, 16}},
    Lo.Lower.emit_check_tup(fs_r),
    Ir.Bir.Stmt.set{bit_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fs_r}, 8}},
    Lo.Lower.emit_check_tup(bit_r),
    Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{bit_r}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
    Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{bit_r}, 8}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{tag_r}, Lo.Lower.imm_lab(Lo.Lower.lab.true())},
      Ir.Bir.Stmt.set{byte_r, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
        Ir.Bir.Expr.get{byte_r},
        Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}, Ir.Bir.Expr.get{bit_k_r}}}},
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{tag_r}, Lo.Lower.imm_lab(Lo.Lower.lab.false())},
        Ir.Bir.Stmt.nop{},
        Ir.Bir.Stmt.halt{2}
      }
    },
    Ir.Bir.Stmt.set{fs_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fs_r}, 16}},
    Lo.Lower.emit_check_tup(fs_r),
    Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fs_r}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
    Ir.Bir.Stmt.set{word_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fs_r}, 8}},
    Ir.Bir.Stmt.set{bit_k_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{bit_k_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}
  ])

def BSp.encode_decode_word_stmt(+tmp_base: Nat) -> Ir.Bir.Stmt:
  +word_r = {3n+tmp_base : Nat}
  +byte_r = {4n+tmp_base : Nat}
  +bit_k_r = {5n+tmp_base : Nat}
  Ir.Bir.do([
    Ir.Bir.Stmt.set{byte_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
    Ir.Bir.Stmt.set{bit_k_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
    Ir.Bir.Stmt.while{
      Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{bit_k_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
      BSp.encode_decode_bit_body_stmt(tmp_base)
    },
    Lo.Lower.emit_check_tup(word_r),
    Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{word_r}, 8}, Lo.Lower.imm_lab(Lo.Lower.lab.wnil())),
    Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{word_r}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()))
  ])

def BSp.encode_store_byte_stmt(+out_ptr_r: Nat, +tmp_base: Nat) -> Ir.Bir.Stmt:
  +tag_r = {1n+tmp_base : Nat}
  +byte_r = {4n+tmp_base : Nat}
  +idx_r = {6n+tmp_base : Nat}
  +bit_r = {7n+tmp_base : Nat}
  Ir.Bir.do([
    Ir.Bir.Stmt.set{bit_r, Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{},
        Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_ptr_r}, Ir.Bir.Expr.get{idx_r}},
        Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(2)}}},
    Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{idx_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{tag_r}},
      Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{bit_r}, 0, Ir.Bir.Expr.get{byte_r}},
      Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{bit_r}, 0,
        Ir.Bir.Expr.op{Ir.Bir.Op.or{},
          Ir.Bir.Expr.load32{Ir.Bir.Expr.get{bit_r}, 0},
          Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
            Ir.Bir.Expr.get{byte_r},
            Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{tag_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}}}}
    }
  ])

def BSp.encode_write_body_stmt(+out_ptr_r: Nat, +tmp_base: Nat) -> Ir.Bir.Stmt:
  +cur_r = tmp_base
  +fs_r = {2n+tmp_base : Nat}
  +word_r = {3n+tmp_base : Nat}
  +idx_r = {6n+tmp_base : Nat}
  Ir.Bir.do([
    Ir.Bir.Stmt.set{fs_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{cur_r}, 16}},
    Ir.Bir.Stmt.set{word_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fs_r}, 8}},
    Ir.Bir.Stmt.set{fs_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fs_r}, 16}},
    Ir.Bir.Stmt.set{cur_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fs_r}, 8}},
    BSp.encode_decode_word_stmt(tmp_base),
    BSp.encode_store_byte_stmt(out_ptr_r, tmp_base),
    Ir.Bir.Stmt.set{idx_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{idx_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}
  ])

def BSp.encode_write_pass_stmt(+val_r: Nat, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat) -> Ir.Bir.Stmt:
  +cur_r = tmp_base
  +idx_r = {6n+tmp_base : Nat}
  Ir.Bir.do([
    Ir.Bir.Stmt.set{cur_r, Ir.Bir.Expr.get{val_r}},
    Ir.Bir.Stmt.set{idx_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
    Ir.Bir.Stmt.while{
      Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{idx_r}, Ir.Bir.Expr.get{out_len_r}},
      BSp.encode_write_body_stmt(out_ptr_r, tmp_base)
    }
  ])

def BSp.unwrap_u32(defv: U32, m: Maybe<&2, U32>) -> U32:
  match m:
    case Some{x}: x
    case None{}: defv

def BSp.some_u32_inj(+a: U32, +b: U32, h: {Some{a} == Some{b} : Maybe<&2, U32>}) -> {a == b : U32}:
  Equal.cong(Maybe<&2, U32>, U32, m => BSp.unwrap_u32(a, m), Some{a}, Some{b}, h)

# Helper: extract the concrete `ValRel` equality for any codec label!
def BSp.val_rel_lab_eq(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, +v: Word(64n),
  +nm: List<&2, Word(8n)>, +id: U32,
  hl: {Lo.Lower.lookup_name(labs, nm) == Some{id} : Maybe<&2, U32>},
  hrel: LP.LP.ValRel(labs, mem, v, Bk.Term.Lab{nm})
) -> {v == Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab()) : Word(64n)}:
  (+id2, (hl2, hv)) = hrel
  +hid = BSp.some_u32_inj(id2, id, Equal.trans(Maybe<&2, U32>, Some{id2}, Lo.Lower.lookup_name(labs, nm), Some{id},
    Equal.sym(Maybe<&2, U32>, Lo.Lower.lookup_name(labs, nm), Some{id2}, hl2), hl))
  Equal.trans(Word(64n), v, Vl.Val.pack_imm(Lo.Lower.w64(id2), Vl.Val.tag.lab()), Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab()),
    hv, Equal.cong(U32, Word(64n), i => Vl.Val.pack_imm(Lo.Lower.w64(i), Vl.Val.tag.lab()), id2, id, hid))

# `count_pass` loop soundness by induction on `rem: List<&2, Word(8n)>`!
def BSp.encode_count_while_sound.cons_join(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +out_len_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +regs_mid: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +acc: Word(64n), +rest: List<&2, Word(8n)>,
  +hcond: {Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, 8n+tmp_base)) == True{} : Bool},
  +e_body: BSp.ExecTo(~on_call, BSp.encode_count_body_stmt(out_len_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs_mid, mem}),
  +hrag_mid: BSp.RegsAgreeBelow(regs_mid, Sm.Sem.reg_set(regs, out_len_r, Word.inc(64n, acc)), tmp_base),
  rec: LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.ExecTo(~on_call, Ir.Bir.Stmt.while{Ir.Bir.Expr.get{8n+tmp_base}, BSp.encode_count_body_stmt(out_len_r, tmp_base)},
                 regs_mid, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, out_len_r) == BSp.word64_add_nat(List.length(&2, Word(8n), rest), Word.inc(64n, acc)) : Word(64n)},
               BSp.RegsAgreeBelow(regs_f, Sm.Sem.reg_set(regs_mid, out_len_r, BSp.word64_add_nat(List.length(&2, Word(8n), rest), Word.inc(64n, acc))), tmp_base))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.ExecTo(~on_call, Ir.Bir.Stmt.while{Ir.Bir.Expr.get{8n+tmp_base}, BSp.encode_count_body_stmt(out_len_r, tmp_base)},
                 regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, out_len_r) == BSp.word64_add_nat(1n+List.length(&2, Word(8n), rest), acc) : Word(64n)},
               BSp.RegsAgreeBelow(regs_f, Sm.Sem.reg_set(regs, out_len_r, BSp.word64_add_nat(1n+List.length(&2, Word(8n), rest), acc)), tmp_base)))):
  (+regs_f, (er, (hlen_f, hrag_f))) = rec
  +w_f = BSp.word64_add_nat(List.length(&2, Word(8n), rest), Word.inc(64n, acc))
  +hrag_all = BSp.regs_agree_below_trans(regs_f, Sm.Sem.reg_set(regs_mid, out_len_r, w_f), Sm.Sem.reg_set(regs, out_len_r, w_f), tmp_base,
    hrag_f,
    BSp.regs_agree_below_trans(Sm.Sem.reg_set(regs_mid, out_len_r, w_f),
      Sm.Sem.reg_set(Sm.Sem.reg_set(regs, out_len_r, Word.inc(64n, acc)), out_len_r, w_f),
      Sm.Sem.reg_set(regs, out_len_r, w_f), tmp_base,
      BSp.regs_agree_below_set_congr(tmp_base, regs_mid, Sm.Sem.reg_set(regs, out_len_r, Word.inc(64n, acc)), out_len_r, w_f, hrag_mid),
      BSp.regs_agree_below_set_same_twice(tmp_base, regs, out_len_r, Word.inc(64n, acc), w_f)))
  (regs_f, (BSp.exec_to_while_step(~on_call, Ir.Bir.Expr.get{8n+tmp_base}, BSp.encode_count_body_stmt(out_len_r, tmp_base),
    regs, mem, regs_mid, mem, Sm.Bir.Step.cont{regs_f, mem}, hcond, {==}, e_body, er),
    (hlen_f, hrag_all)))

def BSp.encode_count_while_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.LabsHasCodec(labs),
  +out_len_r: Nat, +tmp_base: Nat,
  rem: List<&2, Word(8n)>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +acc: Word(64n),
  +hout_lt: {Nat.is_lt(out_len_r, tmp_base) == True{} : Bool},
  +hdone: {Sm.Sem.reg_get(regs, 8n+tmp_base) == Lo.Lower.w64(1) : Word(64n)},
  +hacc: {Sm.Sem.reg_get(regs, out_len_r) == acc : Word(64n)},
  +hrel: LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs, tmp_base), Pg.Program.bytes(rem))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.ExecTo(~on_call, Ir.Bir.Stmt.while{Ir.Bir.Expr.get{8n+tmp_base}, BSp.encode_count_body_stmt(out_len_r, tmp_base)},
                 regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, out_len_r) == BSp.word64_add_nat(List.length(&2, Word(8n), rem), acc) : Word(64n)},
               BSp.RegsAgreeBelow(regs_f, Sm.Sem.reg_set(regs, out_len_r, BSp.word64_add_nat(List.length(&2, Word(8n), rem), acc)), tmp_base)))):
  (hl_unit, (_, (_, (hl_nil, (hl_con, _))))) = hlabs
  match rem:
    case Nil{}:
      (_, (_, (_, (_, (_, (r_nil, r_unit)))))) = hrel
      +cur = Sm.Sem.reg_get(regs, tmp_base)
      +tag = Sm.Sem.load64(mem, Sm.Sem.addr32(cur, 8))
      +fs = Sm.Sem.load64(mem, Sm.Sem.addr32(cur, 16))
      +htag = BSp.val_rel_lab_eq(labs, mem, tag, Pg.Program.name.nil(), Lo.Lower.lab.nil(), hl_nil, r_nil)
      +hfs = BSp.val_rel_lab_eq(labs, mem, fs, Pg.Program.name.unit(), Lo.Lower.lab.unit(), hl_unit, r_unit)
      +regs1 = Sm.Sem.reg_set(regs, 1n+tmp_base, tag)
      +regs2 = Sm.Sem.reg_set(regs1, 2n+tmp_base, fs)
      +regs3 = Sm.Sem.reg_set(regs2, 8n+tmp_base, Word.zero(64n))
      +e_chk = BSp.exec_check_tup_ok(~on_call, labs, tmp_base, regs, mem, Bk.Term.Lab{Pg.Program.name.nil()}, Bk.Term.Lab{Pg.Program.name.unit()}, hrel)
      +e_tag = BSp.exec_to_set(~on_call, 1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 8}, regs, mem)
      +hcur1 = Bp.BirP.reg_get_set_other(regs, 1n+tmp_base, tmp_base, tag)(Bp.BirP.lt_ne(tmp_base, 1n+tmp_base, Bp.BirP.lt_succ_self(tmp_base)))
      +e_fs_raw = BSp.exec_to_set(~on_call, 2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}, regs1, mem)
      +e_fs = {(%Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 16)), Sm.Sem.reg_get(regs1, tmp_base), cur, hcur1) :
        BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}}, regs1, mem,
          Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, 2n+tmp_base, _), mem}); e_fs_raw) :
        BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}}, regs1, mem, Sm.Bir.Step.cont{regs2, mem})}
      +htag2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 1n+tmp_base), Sm.Sem.reg_get(regs1, 1n+tmp_base), Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.nil()), Vl.Val.tag.lab()),
        Bp.BirP.reg_get_set_other(regs1, 2n+tmp_base, 1n+tmp_base, fs)(Bp.BirP.lt_ne(1n+tmp_base, 2n+tmp_base, Bp.BirP.lt_succ_self(1n+tmp_base))),
        Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, 1n+tmp_base), tag, Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.nil()), Vl.Val.tag.lab()),
          Bp.BirP.reg_get_set_same(regs, 1n+tmp_base, tag), htag))
      +hfs2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 2n+tmp_base), fs, Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.unit()), Vl.Val.tag.lab()),
        Bp.BirP.reg_get_set_same(regs1, 2n+tmp_base, fs), hfs)
      +hcond_nil = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, w, Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.nil()), Vl.Val.tag.lab()))))),
        Sm.Sem.reg_get(regs2, 1n+tmp_base), Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.nil()), Vl.Val.tag.lab()), htag2)
      +e_br = BSp.exec_to_seq(~on_call, Lo.Lower.emit_expect_eq(Ir.Bir.Expr.get{2n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
        Ir.Bir.Stmt.set{8n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}, regs2, mem, regs2, mem, Sm.Bir.Step.cont{regs3, mem}, {==},
        BSp.exec_expect_eq_ok(~on_call, Ir.Bir.Expr.get{2n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), regs2, mem, hfs2),
        BSp.exec_to_set(~on_call, 8n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}, regs2, mem))
      +s_if = {Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.nil())},
        Ir.Bir.do([Lo.Lower.emit_expect_eq(Ir.Bir.Expr.get{2n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
          Ir.Bir.Stmt.set{8n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}]),
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.con())},
          Ir.Bir.do([
            Lo.Lower.emit_check_tup(2n+tmp_base),
            Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}},
            Lo.Lower.emit_check_tup(2n+tmp_base),
            Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
            Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
            Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}
          ]),
          Ir.Bir.Stmt.halt{2}}} : Ir.Bir.Stmt}
      +e_if = BSp.exec_to_if_true(~on_call, Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.nil())},
        Ir.Bir.do([Lo.Lower.emit_expect_eq(Ir.Bir.Expr.get{2n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
          Ir.Bir.Stmt.set{8n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}]),
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.con())},
          Ir.Bir.do([
            Lo.Lower.emit_check_tup(2n+tmp_base),
            Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}},
            Lo.Lower.emit_check_tup(2n+tmp_base),
            Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
            Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
            Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}
          ]),
          Ir.Bir.Stmt.halt{2}}, regs2, mem, Sm.Bir.Step.cont{regs3, mem}, hcond_nil, e_br)
      +e_body = BSp.exec_to_seq(~on_call, Lo.Lower.emit_check_tup(tmp_base),
        Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 8}},
          Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}}, s_if}},
        regs, mem, regs, mem, Sm.Bir.Step.cont{regs3, mem}, {==}, e_chk,
        BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 8}},
          Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}}, s_if},
          regs, mem, regs1, mem, Sm.Bir.Step.cont{regs3, mem}, {==}, e_tag,
          BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}}, s_if,
            regs1, mem, regs2, mem, Sm.Bir.Step.cont{regs3, mem}, {==}, e_fs, e_if)))
      +hcond_in = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w), Sm.Sem.reg_get(regs, 8n+tmp_base), Lo.Lower.w64(1), hdone)
      +hcond_out = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w), Sm.Sem.reg_get(regs3, 8n+tmp_base), Word.zero(64n),
        Bp.BirP.reg_get_set_same(regs2, 8n+tmp_base, Word.zero(64n)))
      +e_wh = BSp.exec_to_while_step(~on_call, Ir.Bir.Expr.get{8n+tmp_base}, BSp.encode_count_body_stmt(out_len_r, tmp_base),
        regs, mem, regs3, mem, Sm.Bir.Step.cont{regs3, mem}, hcond_in, {==}, e_body,
        BSp.exec_to_while_done(~on_call, Ir.Bir.Expr.get{8n+tmp_base}, BSp.encode_count_body_stmt(out_len_r, tmp_base), regs3, mem, hcond_out))
      +hrag3 = BSp.regs_agree_below_trans(regs3, regs2, regs, tmp_base,
        BSp.regs_agree_below_set_above(regs2, 8n+tmp_base, Word.zero(64n), tmp_base, BSp.nat_lt_plus(8n, tmp_base)),
        BSp.regs_agree_below_trans(regs2, regs1, regs, tmp_base,
          BSp.regs_agree_below_set_above(regs1, 2n+tmp_base, fs, tmp_base, BSp.nat_lt_plus(2n, tmp_base)),
          BSp.regs_agree_below_set_above(regs, 1n+tmp_base, tag, tmp_base, BSp.nat_lt_plus(1n, tmp_base))))
      +hout3 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, out_len_r), Sm.Sem.reg_get(regs, out_len_r), acc,
        BSp.regs_agree_below_get(regs3, regs, tmp_base, out_len_r, hrag3, hout_lt), hacc)
      +hrag_set = BSp.regs_agree_below_trans(regs3, regs, Sm.Sem.reg_set(regs, out_len_r, acc), tmp_base, hrag3,
        (%hacc : BSp.RegsAgreeBelow(regs, Sm.Sem.reg_set(regs, out_len_r, _), tmp_base); BSp.regs_agree_below_set_same_id(tmp_base, regs, out_len_r)))
      (regs3, (e_wh, (hout3, hrag_set)))
    case Con{+b, +rest}:
      (_, (_, (_, (_, (_, (r_con, +r_fs1)))))) = hrel
      (_, (_, (_, (_, (_, (_, +r_fs2)))))) = r_fs1
      (_, (_, (_, (_, (_, (r_rest, r_unit)))))) = r_fs2
      +cur = Sm.Sem.reg_get(regs, tmp_base)
      +tag = Sm.Sem.load64(mem, Sm.Sem.addr32(cur, 8))
      +fs1 = Sm.Sem.load64(mem, Sm.Sem.addr32(cur, 16))
      +fs2 = Sm.Sem.load64(mem, Sm.Sem.addr32(fs1, 16))
      +nxt = Sm.Sem.load64(mem, Sm.Sem.addr32(fs2, 8))
      +end_u = Sm.Sem.load64(mem, Sm.Sem.addr32(fs2, 16))
      +htag = BSp.val_rel_lab_eq(labs, mem, tag, Pg.Program.name.con(), Lo.Lower.lab.con(), hl_con, r_con)
      +hend_u = BSp.val_rel_lab_eq(labs, mem, end_u, Pg.Program.name.unit(), Lo.Lower.lab.unit(), hl_unit, r_unit)
      +regs1 = Sm.Sem.reg_set(regs, 1n+tmp_base, tag)
      +regs2 = Sm.Sem.reg_set(regs1, 2n+tmp_base, fs1)
      +regs3 = Sm.Sem.reg_set(regs2, 2n+tmp_base, fs2)
      +regs4 = Sm.Sem.reg_set(regs3, tmp_base, nxt)
      +regs5 = Sm.Sem.reg_set(regs4, out_len_r, Word.inc(64n, acc))
      +e_chk0 = BSp.exec_check_tup_ok(~on_call, labs, tmp_base, regs, mem, Bk.Term.Lab{Pg.Program.name.con()},
        Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(8n, b), Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bytes(rest), Bk.Term.Lab{Pg.Program.name.unit()}}}, hrel)
      +e_tag = BSp.exec_to_set(~on_call, 1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 8}, regs, mem)
      +hcur1 = Bp.BirP.reg_get_set_other(regs, 1n+tmp_base, tmp_base, tag)(Bp.BirP.lt_ne(tmp_base, 1n+tmp_base, Bp.BirP.lt_succ_self(tmp_base)))
      +e_fs1 = {(%Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 16)), Sm.Sem.reg_get(regs1, tmp_base), cur, hcur1) :
        BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}}, regs1, mem,
          Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, 2n+tmp_base, _), mem});
        BSp.exec_to_set(~on_call, 2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}, regs1, mem)) :
        BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}}, regs1, mem, Sm.Bir.Step.cont{regs2, mem})}
      +htag2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 1n+tmp_base), Sm.Sem.reg_get(regs1, 1n+tmp_base), Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.con()), Vl.Val.tag.lab()),
        Bp.BirP.reg_get_set_other(regs1, 2n+tmp_base, 1n+tmp_base, fs1)(Bp.BirP.lt_ne(1n+tmp_base, 2n+tmp_base, Bp.BirP.lt_succ_self(1n+tmp_base))),
        Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, 1n+tmp_base), tag, Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.con()), Vl.Val.tag.lab()),
          Bp.BirP.reg_get_set_same(regs, 1n+tmp_base, tag), htag))
      +hcond_not_nil = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, w, Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.nil()), Vl.Val.tag.lab()))))),
        Sm.Sem.reg_get(regs2, 1n+tmp_base), Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.con()), Vl.Val.tag.lab()), htag2)
      +hcond_con = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, w, Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.con()), Vl.Val.tag.lab()))))),
        Sm.Sem.reg_get(regs2, 1n+tmp_base), Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.con()), Vl.Val.tag.lab()), htag2)
      +hfs1_2 = Bp.BirP.reg_get_set_same(regs1, 2n+tmp_base, fs1)
      +e_chk1 = BSp.exec_check_tup_ok(~on_call, labs, 2n+tmp_base, regs2, mem, Pg.Program.word(8n, b),
        Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bytes(rest), Bk.Term.Lab{Pg.Program.name.unit()}},
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs2, 2n+tmp_base), fs1, hfs1_2) :
          LP.LP.ValRel(labs, mem, _, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(8n, b), Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bytes(rest), Bk.Term.Lab{Pg.Program.name.unit()}}}); r_fs1))
      +e_fs2 = {(%Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 16)), Sm.Sem.reg_get(regs2, 2n+tmp_base), fs1, hfs1_2) :
        BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}}, regs2, mem,
          Sm.Bir.Step.cont{Sm.Sem.reg_set(regs2, 2n+tmp_base, _), mem});
        BSp.exec_to_set(~on_call, 2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, regs2, mem)) :
        BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}}, regs2, mem, Sm.Bir.Step.cont{regs3, mem})}
      +hfs2_3 = Bp.BirP.reg_get_set_same(regs2, 2n+tmp_base, fs2)
      +e_chk2 = BSp.exec_check_tup_ok(~on_call, labs, 2n+tmp_base, regs3, mem, Pg.Program.bytes(rest), Bk.Term.Lab{Pg.Program.name.unit()},
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs3, 2n+tmp_base), fs2, hfs2_3) :
          LP.LP.ValRel(labs, mem, _, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bytes(rest), Bk.Term.Lab{Pg.Program.name.unit()}}); r_fs2))
      +hend_eq = Equal.trans(Word(64n), Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs3, 2n+tmp_base), 16)), end_u,
        Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.unit()), Vl.Val.tag.lab()),
        Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 16)), Sm.Sem.reg_get(regs3, 2n+tmp_base), fs2, hfs2_3), hend_u)
      +e_exp = BSp.exec_expect_eq_ok(~on_call, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), regs3, mem, hend_eq)
      +e_nxt = {(%Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 8)), Sm.Sem.reg_get(regs3, 2n+tmp_base), fs2, hfs2_3) :
        BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, regs3, mem,
          Sm.Bir.Step.cont{Sm.Sem.reg_set(regs3, tmp_base, _), mem});
        BSp.exec_to_set(~on_call, tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}, regs3, mem)) :
        BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, regs3, mem, Sm.Bir.Step.cont{regs4, mem})}
      +hrag4_0 = BSp.regs_agree_below_trans(regs4, regs3, regs, tmp_base,
        BSp.regs_agree_below_set_above(regs3, tmp_base, nxt, tmp_base, Bp.BirP.lt_succ_self(tmp_base)),
        BSp.regs_agree_below_trans(regs3, regs2, regs, tmp_base,
          BSp.regs_agree_below_set_above(regs2, 2n+tmp_base, fs2, tmp_base, BSp.nat_lt_plus(2n, tmp_base)),
          BSp.regs_agree_below_trans(regs2, regs1, regs, tmp_base,
            BSp.regs_agree_below_set_above(regs1, 2n+tmp_base, fs1, tmp_base, BSp.nat_lt_plus(2n, tmp_base)),
            BSp.regs_agree_below_set_above(regs, 1n+tmp_base, tag, tmp_base, BSp.nat_lt_plus(1n, tmp_base)))))
      +hacc4 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs4, out_len_r), Sm.Sem.reg_get(regs, out_len_r), acc,
        BSp.regs_agree_below_get(regs4, regs, tmp_base, out_len_r, hrag4_0, hout_lt), hacc)
      +hinc = Equal.trans(Word(64n), Word.add(64n, Sm.Sem.reg_get(regs4, out_len_r), Lo.Lower.w64(1)),
        Word.add(64n, acc, Lo.Lower.w64(1)), Word.inc(64n, acc),
        Equal.cong(Word(64n), Word(64n), w => Word.add(64n, w, Lo.Lower.w64(1)), Sm.Sem.reg_get(regs4, out_len_r), acc, hacc4),
        BSp.word_add_one_eq_inc(acc))
      +e_inc = {(%hinc : BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
          regs4, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs4, out_len_r, _), mem});
        BSp.exec_to_set(~on_call, out_len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}, regs4, mem)) :
        BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
          regs4, mem, Sm.Bir.Step.cont{regs5, mem})}
      +s_con_br = Ir.Bir.do([
        Lo.Lower.emit_check_tup(2n+tmp_base),
        Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}},
        Lo.Lower.emit_check_tup(2n+tmp_base),
        Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
        Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
        Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}
      ])
      +e_con_br = BSp.exec_to_seq(~on_call, Lo.Lower.emit_check_tup(2n+tmp_base),
        Ir.Bir.do([
          Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}},
          Lo.Lower.emit_check_tup(2n+tmp_base),
          Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
          Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
          Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}
        ]), regs2, mem, regs2, mem, Sm.Bir.Step.cont{regs5, mem}, {==}, e_chk1,
        BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}},
          Ir.Bir.do([
            Lo.Lower.emit_check_tup(2n+tmp_base),
            Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
            Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
            Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}
          ]), regs2, mem, regs3, mem, Sm.Bir.Step.cont{regs5, mem}, {==}, e_fs2,
          BSp.exec_to_seq(~on_call, Lo.Lower.emit_check_tup(2n+tmp_base),
            Ir.Bir.do([
              Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
              Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
              Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}
            ]), regs3, mem, regs3, mem, Sm.Bir.Step.cont{regs5, mem}, {==}, e_chk2,
            BSp.exec_to_seq(~on_call, Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
              Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
                Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}},
              regs3, mem, regs3, mem, Sm.Bir.Step.cont{regs5, mem}, {==}, e_exp,
              BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
                Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
                regs3, mem, regs4, mem, Sm.Bir.Step.cont{regs5, mem}, {==}, e_nxt, e_inc)))))
      +s_if_con = {Ir.Bir.Stmt.if{Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.con())}, s_con_br, Ir.Bir.Stmt.halt{2}} : Ir.Bir.Stmt}
      +s_if = {Ir.Bir.Stmt.if{Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.nil())},
        Ir.Bir.do([Lo.Lower.emit_expect_eq(Ir.Bir.Expr.get{2n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
          Ir.Bir.Stmt.set{8n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}]), s_if_con} : Ir.Bir.Stmt}
      +e_if = BSp.exec_to_if_false(~on_call, Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.nil())},
        Ir.Bir.do([Lo.Lower.emit_expect_eq(Ir.Bir.Expr.get{2n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
          Ir.Bir.Stmt.set{8n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}]), s_if_con, regs2, mem, Sm.Bir.Step.cont{regs5, mem}, hcond_not_nil,
        BSp.exec_to_if_true(~on_call, Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.con())},
          s_con_br, Ir.Bir.Stmt.halt{2}, regs2, mem, Sm.Bir.Step.cont{regs5, mem}, hcond_con, e_con_br))
      +e_body = BSp.exec_to_seq(~on_call, Lo.Lower.emit_check_tup(tmp_base),
        Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 8}},
          Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}}, s_if}},
        regs, mem, regs, mem, Sm.Bir.Step.cont{regs5, mem}, {==}, e_chk0,
        BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 8}},
          Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}}, s_if},
          regs, mem, regs1, mem, Sm.Bir.Step.cont{regs5, mem}, {==}, e_tag,
          BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}}, s_if,
            regs1, mem, regs2, mem, Sm.Bir.Step.cont{regs5, mem}, {==}, e_fs1, e_if)))
      +hcond_in = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w), Sm.Sem.reg_get(regs, 8n+tmp_base), Lo.Lower.w64(1), hdone)
      +hdone5 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs5, 8n+tmp_base), Sm.Sem.reg_get(regs4, 8n+tmp_base), Lo.Lower.w64(1),
        Bp.BirP.reg_get_set_other(regs4, out_len_r, 8n+tmp_base, Word.inc(64n, acc))(
          BSp.nat_ne_sym(8n+tmp_base, out_len_r, Bp.BirP.lt_ne(out_len_r, 8n+tmp_base, BSp.nat_lt_trans(out_len_r, tmp_base, 8n+tmp_base, hout_lt, BSp.nat_lt_plus(7n, tmp_base))))),
        Equal.trans(Word(64n), Sm.Sem.reg_get(regs4, 8n+tmp_base), Sm.Sem.reg_get(regs3, 8n+tmp_base), Lo.Lower.w64(1),
          Bp.BirP.reg_get_set_other(regs3, tmp_base, 8n+tmp_base, nxt)(BSp.nat_ne_sym(8n+tmp_base, tmp_base, Bp.BirP.lt_ne(tmp_base, 8n+tmp_base, BSp.nat_lt_plus(7n, tmp_base)))),
          Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, 8n+tmp_base), Sm.Sem.reg_get(regs2, 8n+tmp_base), Lo.Lower.w64(1),
            Bp.BirP.reg_get_set_other(regs2, 2n+tmp_base, 8n+tmp_base, fs2)(BSp.nat_ne_sym(8n+tmp_base, 2n+tmp_base, Bp.BirP.lt_ne(2n+tmp_base, 8n+tmp_base, BSp.nat_lt_plus(5n, 2n+tmp_base)))),
            Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 8n+tmp_base), Sm.Sem.reg_get(regs1, 8n+tmp_base), Lo.Lower.w64(1),
              Bp.BirP.reg_get_set_other(regs1, 2n+tmp_base, 8n+tmp_base, fs1)(BSp.nat_ne_sym(8n+tmp_base, 2n+tmp_base, Bp.BirP.lt_ne(2n+tmp_base, 8n+tmp_base, BSp.nat_lt_plus(5n, 2n+tmp_base)))),
              Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, 8n+tmp_base), Sm.Sem.reg_get(regs, 8n+tmp_base), Lo.Lower.w64(1),
                Bp.BirP.reg_get_set_other(regs, 1n+tmp_base, 8n+tmp_base, tag)(BSp.nat_ne_sym(8n+tmp_base, 1n+tmp_base, Bp.BirP.lt_ne(1n+tmp_base, 8n+tmp_base, BSp.nat_lt_plus(6n, 1n+tmp_base)))),
                hdone)))))
      +hcur5 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs5, tmp_base), Sm.Sem.reg_get(regs4, tmp_base), nxt,
        Bp.BirP.reg_get_set_other(regs4, out_len_r, tmp_base, Word.inc(64n, acc))(BSp.nat_ne_sym(tmp_base, out_len_r, Bp.BirP.lt_ne(out_len_r, tmp_base, hout_lt))),
        Bp.BirP.reg_get_set_same(regs3, tmp_base, nxt))
      +r_rest5 = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs5, tmp_base), nxt, hcur5) : LP.LP.ValRel(labs, mem, _, Pg.Program.bytes(rest)); r_rest) :
        LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs5, tmp_base), Pg.Program.bytes(rest))}
      +hrag5 = BSp.regs_agree_below_set_congr(tmp_base, regs4, regs, out_len_r, Word.inc(64n, acc), hrag4_0)
      BSp.encode_count_while_sound.cons_join(~on_call, out_len_r, tmp_base, regs, regs5, mem, acc, rest, hcond_in, e_body, hrag5,
        BSp.encode_count_while_sound(~on_call, labs, hlabs, out_len_r, tmp_base, rest, regs5, mem, Word.inc(64n, acc),
          hout_lt, hdone5, Bp.BirP.reg_get_set_same(regs4, out_len_r, Word.inc(64n, acc)), r_rest5))

def BSp.encode_count_pass_sound.join(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +val_r: Nat, +out_len_r: Nat, +tmp_base: Nat, +out: List<&2, Word(8n)>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +v: Word(64n),
  +e1: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
         regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, out_len_r, Word.zero(64n)), mem}),
  +e2: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{val_r}},
         Sm.Sem.reg_set(regs, out_len_r, Word.zero(64n)), mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(Sm.Sem.reg_set(regs, out_len_r, Word.zero(64n)), tmp_base, v), mem}),
  +e3: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{8n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
         Sm.Sem.reg_set(Sm.Sem.reg_set(regs, out_len_r, Word.zero(64n)), tmp_base, v), mem,
         Sm.Bir.Step.cont{Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, out_len_r, Word.zero(64n)), tmp_base, v), 8n+tmp_base, Lo.Lower.w64(1)), mem}),
  rec: LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.ExecTo(~on_call, Ir.Bir.Stmt.while{Ir.Bir.Expr.get{8n+tmp_base}, BSp.encode_count_body_stmt(out_len_r, tmp_base)},
                 Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, out_len_r, Word.zero(64n)), tmp_base, v), 8n+tmp_base, Lo.Lower.w64(1)),
                 mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, out_len_r) == BSp.word64_add_nat(List.length(&2, Word(8n), out), Word.zero(64n)) : Word(64n)},
               BSp.RegsAgreeBelow(regs_f, Sm.Sem.reg_set(
                 Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, out_len_r, Word.zero(64n)), tmp_base, v), 8n+tmp_base, Lo.Lower.w64(1)),
                 out_len_r, BSp.word64_add_nat(List.length(&2, Word(8n), out), Word.zero(64n))), tmp_base))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.ExecTo(~on_call, BSp.encode_count_pass_stmt(val_r, out_len_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, out_len_r) == BSp.word64_of_nat(List.length(&2, Word(8n), out)) : Word(64n)},
               BSp.RegsAgreeBelow(regs_f, Sm.Sem.reg_set(regs, out_len_r, BSp.word64_of_nat(List.length(&2, Word(8n), out))), tmp_base)))):
  (+regs_f, (ew, (hlen_w, hrag_w))) = rec
  +regs1 = Sm.Sem.reg_set(regs, out_len_r, Word.zero(64n))
  +regs2 = Sm.Sem.reg_set(regs1, tmp_base, v)
  +regs3 = Sm.Sem.reg_set(regs2, 8n+tmp_base, Lo.Lower.w64(1))
  +w_len = BSp.word64_of_nat(List.length(&2, Word(8n), out))
  +hw_eq = BSp.word64_add_nat_zero(List.length(&2, Word(8n), out))
  +hrag3_1 = BSp.regs_agree_below_trans(regs3, regs2, regs1, tmp_base,
    BSp.regs_agree_below_set_above(regs2, 8n+tmp_base, Lo.Lower.w64(1), tmp_base, BSp.nat_lt_plus(8n, tmp_base)),
    BSp.regs_agree_below_set_above(regs1, tmp_base, v, tmp_base, Bp.BirP.lt_succ_self(tmp_base)))
  +hrag_all = BSp.regs_agree_below_trans(regs_f, Sm.Sem.reg_set(regs3, out_len_r, w_len), Sm.Sem.reg_set(regs, out_len_r, w_len), tmp_base,
    (%hw_eq : BSp.RegsAgreeBelow(regs_f, Sm.Sem.reg_set(regs3, out_len_r, _), tmp_base); hrag_w),
    BSp.regs_agree_below_trans(Sm.Sem.reg_set(regs3, out_len_r, w_len), Sm.Sem.reg_set(regs1, out_len_r, w_len), Sm.Sem.reg_set(regs, out_len_r, w_len), tmp_base,
      BSp.regs_agree_below_set_congr(tmp_base, regs3, regs1, out_len_r, w_len, hrag3_1),
      BSp.regs_agree_below_set_same_twice(tmp_base, regs, out_len_r, Word.zero(64n), w_len)))
  +e_all = BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
    Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{val_r}},
      Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{8n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
        Ir.Bir.Stmt.while{Ir.Bir.Expr.get{8n+tmp_base}, BSp.encode_count_body_stmt(out_len_r, tmp_base)}}},
    regs, mem, regs1, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e1,
    BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{val_r}},
      Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{8n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
        Ir.Bir.Stmt.while{Ir.Bir.Expr.get{8n+tmp_base}, BSp.encode_count_body_stmt(out_len_r, tmp_base)}},
      regs1, mem, regs2, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e2,
      BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{8n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
        Ir.Bir.Stmt.while{Ir.Bir.Expr.get{8n+tmp_base}, BSp.encode_count_body_stmt(out_len_r, tmp_base)},
        regs2, mem, regs3, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e3, ew)))
  (regs_f, (e_all, (Equal.trans(Word(64n), Sm.Sem.reg_get(regs_f, out_len_r), BSp.word64_add_nat(List.length(&2, Word(8n), out), Word.zero(64n)), w_len, hlen_w, hw_eq), hrag_all)))

def BSp.encode_count_pass_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.LabsHasCodec(labs),
  +val_r: Nat, +out_len_r: Nat, +tmp_base: Nat, +out: List<&2, Word(8n)>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hout_lt: {Nat.is_lt(out_len_r, tmp_base) == True{} : Bool},
  +hne_len_val: {Nat.is_eq(out_len_r, val_r) == False{} : Bool},
  hrel: LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs, val_r), Pg.Program.bytes(out))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.ExecTo(~on_call, BSp.encode_count_pass_stmt(val_r, out_len_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, out_len_r) == BSp.word64_of_nat(List.length(&2, Word(8n), out)) : Word(64n)},
               BSp.RegsAgreeBelow(regs_f, Sm.Sem.reg_set(regs, out_len_r, BSp.word64_of_nat(List.length(&2, Word(8n), out))), tmp_base)))):
  +v = Sm.Sem.reg_get(regs, val_r)
  +regs1 = Sm.Sem.reg_set(regs, out_len_r, Word.zero(64n))
  +regs2 = Sm.Sem.reg_set(regs1, tmp_base, v)
  +regs3 = Sm.Sem.reg_set(regs2, 8n+tmp_base, Lo.Lower.w64(1))
  +e1 = BSp.exec_to_set(~on_call, out_len_r, Ir.Bir.Expr.const64{Word.zero(64n)}, regs, mem)
  +hv1 = Bp.BirP.reg_get_set_other(regs, out_len_r, val_r, Word.zero(64n))(hne_len_val)
  +e2 = {(%hv1 : BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{val_r}}, regs1, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, tmp_base, _), mem});
    BSp.exec_to_set(~on_call, tmp_base, Ir.Bir.Expr.get{val_r}, regs1, mem)) :
    BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{val_r}}, regs1, mem, Sm.Bir.Step.cont{regs2, mem})}
  +e3 = BSp.exec_to_set(~on_call, 8n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}, regs2, mem)
  +hcur3 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, tmp_base), Sm.Sem.reg_get(regs2, tmp_base), v,
    Bp.BirP.reg_get_set_other(regs2, 8n+tmp_base, tmp_base, Lo.Lower.w64(1))(Bp.BirP.lt_ne(tmp_base, 8n+tmp_base, BSp.nat_lt_plus(7n, tmp_base))),
    Bp.BirP.reg_get_set_same(regs1, tmp_base, v))
  +hout3 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, out_len_r), Sm.Sem.reg_get(regs2, out_len_r), Word.zero(64n),
    Bp.BirP.reg_get_set_other(regs2, 8n+tmp_base, out_len_r, Lo.Lower.w64(1))(Bp.BirP.lt_ne(out_len_r, 8n+tmp_base, BSp.nat_lt_trans(out_len_r, tmp_base, 8n+tmp_base, hout_lt, BSp.nat_lt_plus(7n, tmp_base)))),
    Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, out_len_r), Sm.Sem.reg_get(regs1, out_len_r), Word.zero(64n),
      Bp.BirP.reg_get_set_other(regs1, tmp_base, out_len_r, v)(Bp.BirP.lt_ne(out_len_r, tmp_base, hout_lt)),
      Bp.BirP.reg_get_set_same(regs, out_len_r, Word.zero(64n))))
  +hrel3 = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs3, tmp_base), v, hcur3) : LP.LP.ValRel(labs, mem, _, Pg.Program.bytes(out)); hrel) :
    LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs3, tmp_base), Pg.Program.bytes(out))}
  BSp.encode_count_pass_sound.join(~on_call, val_r, out_len_r, tmp_base, out, regs, mem, v, e1, e2, e3,
    BSp.encode_count_while_sound(~on_call, labs, hlabs, out_len_r, tmp_base, out, regs3, mem, Word.zero(64n),
      hout_lt, Bp.BirP.reg_get_set_same(regs2, 8n+tmp_base, Lo.Lower.w64(1)), hout3, hrel3))

# Invalid-value trap theorems for `Lower.emit_encode_bytes`: halts with status 2 on immediate or null values!
def BSp.emit_encode_bytes_halt_imm(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +val_r: Nat, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hne_len_val: {Nat.is_eq(out_len_r, val_r) == False{} : Bool},
  hne_low: {Sd.Word.low(3n, 61n, Sm.Sem.reg_get(regs, val_r)) == Word.zero(3n) : Word(3n)} -> Empty
) -> BSp.ExecTo(~on_call, Lo.Lower.emit_encode_bytes(val_r, out_ptr_r, out_len_r, tmp_base), regs, mem, Sm.Bir.Step.halt{2, mem}):
  +v = Sm.Sem.reg_get(regs, val_r)
  +regs1 = Sm.Sem.reg_set(regs, out_len_r, Word.zero(64n))
  +regs2 = Sm.Sem.reg_set(regs1, tmp_base, v)
  +regs3 = Sm.Sem.reg_set(regs2, 8n+tmp_base, Lo.Lower.w64(1))
  +e1 = BSp.exec_to_set(~on_call, out_len_r, Ir.Bir.Expr.const64{Word.zero(64n)}, regs, mem)
  +hv1 = Bp.BirP.reg_get_set_other(regs, out_len_r, val_r, Word.zero(64n))(hne_len_val)
  +e2 = {(%hv1 : BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{val_r}}, regs1, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, tmp_base, _), mem});
    BSp.exec_to_set(~on_call, tmp_base, Ir.Bir.Expr.get{val_r}, regs1, mem)) :
    BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{val_r}}, regs1, mem, Sm.Bir.Step.cont{regs2, mem})}
  +e3 = BSp.exec_to_set(~on_call, 8n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}, regs2, mem)
  +hcur3 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, tmp_base), Sm.Sem.reg_get(regs2, tmp_base), v,
    Bp.BirP.reg_get_set_other(regs2, 8n+tmp_base, tmp_base, Lo.Lower.w64(1))(Bp.BirP.lt_ne(tmp_base, 8n+tmp_base, BSp.nat_lt_plus(7n, tmp_base))),
    Bp.BirP.reg_get_set_same(regs1, tmp_base, v))
  +hchk_halt = {(2n, LP.LP.emit_check_tup_halt_imm(~on_call, 0n, tmp_base, regs3, mem,
    heq => hne_low(Equal.trans(Word(3n), Sd.Word.low(3n, 61n, v), Sd.Word.low(3n, 61n, Sm.Sem.reg_get(regs3, tmp_base)), Word.zero(3n),
      Equal.cong(Word(64n), Word(3n), w => Sd.Word.low(3n, 61n, w), v, Sm.Sem.reg_get(regs3, tmp_base),
        Equal.sym(Word(64n), Sm.Sem.reg_get(regs3, tmp_base), v, hcur3)), heq))))
    : BSp.ExecTo(~on_call, Lo.Lower.emit_check_tup(tmp_base), regs3, mem, Sm.Bir.Step.halt{2, mem})}
  +e_body_h = BSp.exec_to_seq_halt(~on_call, Lo.Lower.emit_check_tup(tmp_base),
    Ir.Bir.do([
      Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 8}},
      Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}},
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.nil())},
        Ir.Bir.do([Lo.Lower.emit_expect_eq(Ir.Bir.Expr.get{2n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
          Ir.Bir.Stmt.set{8n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}]),
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.con())},
          Ir.Bir.do([
            Lo.Lower.emit_check_tup(2n+tmp_base),
            Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}},
            Lo.Lower.emit_check_tup(2n+tmp_base),
            Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
            Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
            Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}
          ]),
          Ir.Bir.Stmt.halt{2}}}]), regs3, mem, 2, mem, hchk_halt)
  +hcond3 = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w), Sm.Sem.reg_get(regs3, 8n+tmp_base), Lo.Lower.w64(1),
    Bp.BirP.reg_get_set_same(regs2, 8n+tmp_base, Lo.Lower.w64(1)))
  +e_cnt_h = BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
    Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{val_r}},
      Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{8n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
        Ir.Bir.Stmt.while{Ir.Bir.Expr.get{8n+tmp_base}, BSp.encode_count_body_stmt(out_len_r, tmp_base)}}},
    regs, mem, regs1, mem, Sm.Bir.Step.halt{2, mem}, {==}, e1,
    BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{val_r}},
      Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{8n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
        Ir.Bir.Stmt.while{Ir.Bir.Expr.get{8n+tmp_base}, BSp.encode_count_body_stmt(out_len_r, tmp_base)}},
      regs1, mem, regs2, mem, Sm.Bir.Step.halt{2, mem}, {==}, e2,
      BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{8n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
        Ir.Bir.Stmt.while{Ir.Bir.Expr.get{8n+tmp_base}, BSp.encode_count_body_stmt(out_len_r, tmp_base)},
        regs2, mem, regs3, mem, Sm.Bir.Step.halt{2, mem}, {==}, e3,
        BSp.exec_to_while_halt(~on_call, Ir.Bir.Expr.get{8n+tmp_base}, BSp.encode_count_body_stmt(out_len_r, tmp_base),
          regs3, mem, 2, mem, hcond3, e_body_h))))
  BSp.exec_to_seq_halt(~on_call, BSp.encode_count_pass_stmt(val_r, out_len_r, tmp_base),
    Ir.Bir.do([
      BSp.encode_alloc_buf_stmt(out_ptr_r, out_len_r, tmp_base),
      BSp.encode_write_pass_stmt(val_r, out_ptr_r, out_len_r, tmp_base),
      Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 0, Ir.Bir.Expr.get{out_ptr_r}},
      Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 4, Ir.Bir.Expr.get{out_len_r}}
    ]), regs, mem, 2, mem, e_cnt_h)

def BSp.emit_encode_bytes_halt_null(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +val_r: Nat, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hne_len_val: {Nat.is_eq(out_len_r, val_r) == False{} : Bool},
  hzero: {Sm.Sem.reg_get(regs, val_r) == Word.zero(64n) : Word(64n)}
) -> BSp.ExecTo(~on_call, Lo.Lower.emit_encode_bytes(val_r, out_ptr_r, out_len_r, tmp_base), regs, mem, Sm.Bir.Step.halt{2, mem}):
  +v = Sm.Sem.reg_get(regs, val_r)
  +regs1 = Sm.Sem.reg_set(regs, out_len_r, Word.zero(64n))
  +regs2 = Sm.Sem.reg_set(regs1, tmp_base, v)
  +regs3 = Sm.Sem.reg_set(regs2, 8n+tmp_base, Lo.Lower.w64(1))
  +e1 = BSp.exec_to_set(~on_call, out_len_r, Ir.Bir.Expr.const64{Word.zero(64n)}, regs, mem)
  +hv1 = Bp.BirP.reg_get_set_other(regs, out_len_r, val_r, Word.zero(64n))(hne_len_val)
  +e2 = {(%hv1 : BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{val_r}}, regs1, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, tmp_base, _), mem});
    BSp.exec_to_set(~on_call, tmp_base, Ir.Bir.Expr.get{val_r}, regs1, mem)) :
    BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{val_r}}, regs1, mem, Sm.Bir.Step.cont{regs2, mem})}
  +e3 = BSp.exec_to_set(~on_call, 8n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}, regs2, mem)
  +hcur3 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, tmp_base), Sm.Sem.reg_get(regs2, tmp_base), Word.zero(64n),
    Bp.BirP.reg_get_set_other(regs2, 8n+tmp_base, tmp_base, Lo.Lower.w64(1))(Bp.BirP.lt_ne(tmp_base, 8n+tmp_base, BSp.nat_lt_plus(7n, tmp_base))),
    Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, tmp_base), v, Word.zero(64n), Bp.BirP.reg_get_set_same(regs1, tmp_base, v), hzero))
  +hchk_halt = {(2n, LP.LP.emit_check_tup_halt_null(~on_call, 0n, tmp_base, regs3, mem, hcur3))
    : BSp.ExecTo(~on_call, Lo.Lower.emit_check_tup(tmp_base), regs3, mem, Sm.Bir.Step.halt{2, mem})}
  +e_body_h = BSp.exec_to_seq_halt(~on_call, Lo.Lower.emit_check_tup(tmp_base),
    Ir.Bir.do([
      Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 8}},
      Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}},
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.nil())},
        Ir.Bir.do([Lo.Lower.emit_expect_eq(Ir.Bir.Expr.get{2n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
          Ir.Bir.Stmt.set{8n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}]),
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.con())},
          Ir.Bir.do([
            Lo.Lower.emit_check_tup(2n+tmp_base),
            Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}},
            Lo.Lower.emit_check_tup(2n+tmp_base),
            Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
            Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
            Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}
          ]),
          Ir.Bir.Stmt.halt{2}}}]), regs3, mem, 2, mem, hchk_halt)
  +hcond3 = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w), Sm.Sem.reg_get(regs3, 8n+tmp_base), Lo.Lower.w64(1),
    Bp.BirP.reg_get_set_same(regs2, 8n+tmp_base, Lo.Lower.w64(1)))
  +e_cnt_h = BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
    Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{val_r}},
      Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{8n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
        Ir.Bir.Stmt.while{Ir.Bir.Expr.get{8n+tmp_base}, BSp.encode_count_body_stmt(out_len_r, tmp_base)}}},
    regs, mem, regs1, mem, Sm.Bir.Step.halt{2, mem}, {==}, e1,
    BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{val_r}},
      Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{8n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
        Ir.Bir.Stmt.while{Ir.Bir.Expr.get{8n+tmp_base}, BSp.encode_count_body_stmt(out_len_r, tmp_base)}},
      regs1, mem, regs2, mem, Sm.Bir.Step.halt{2, mem}, {==}, e2,
      BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{8n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
        Ir.Bir.Stmt.while{Ir.Bir.Expr.get{8n+tmp_base}, BSp.encode_count_body_stmt(out_len_r, tmp_base)},
        regs2, mem, regs3, mem, Sm.Bir.Step.halt{2, mem}, {==}, e3,
        BSp.exec_to_while_halt(~on_call, Ir.Bir.Expr.get{8n+tmp_base}, BSp.encode_count_body_stmt(out_len_r, tmp_base),
          regs3, mem, 2, mem, hcond3, e_body_h))))
  BSp.exec_to_seq_halt(~on_call, BSp.encode_count_pass_stmt(val_r, out_len_r, tmp_base),
    Ir.Bir.do([
      BSp.encode_alloc_buf_stmt(out_ptr_r, out_len_r, tmp_base),
      BSp.encode_write_pass_stmt(val_r, out_ptr_r, out_len_r, tmp_base),
      Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 0, Ir.Bir.Expr.get{out_ptr_r}},
      Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 4, Ir.Bir.Expr.get{out_len_r}}
    ]), regs, mem, 2, mem, e_cnt_h)


# --- 3.4b `alloc_buf`, `decode_word`, & `store_byte` Soundness ---

def BSp.word_add8_low3.of(low3: Word(3n), +hi61: Word(61n), h: {low3 == Word.zero(3n) : Word(3n)}) ->
  {Sd.Word.low(3n, 61n, Word.add(64n, Sd.Word.cat(3n, 61n, low3, hi61), Lo.Lower.w64(8))) == Word.zero(3n) : Word(3n)}:
  %Equal.sym(Word(3n), low3, Word.zero(3n), h) :
    {Sd.Word.low(3n, 61n, Word.add(64n, Sd.Word.cat(3n, 61n, _, hi61), Lo.Lower.w64(8))) == Word.zero(3n) : Word(3n)}
  {==}

def BSp.word_add8_low3(+p: Word(64n), h: {Sd.Word.low(3n, 61n, p) == Word.zero(3n) : Word(3n)}) ->
  {Sd.Word.low(3n, 61n, Word.add(64n, p, Lo.Lower.w64(8))) == Word.zero(3n) : Word(3n)}:
  +lo = Sd.Word.low(3n, 61n, p)
  +hi = Sd.Word.high(3n, 61n, p)
  %Bp.BirP.word_cat_low_high(3n, 61n, p) :
    {Sd.Word.low(3n, 61n, Word.add(64n, _, Lo.Lower.w64(8))) == Word.zero(3n) : Word(3n)}
  BSp.word_add8_low3.of(lo, hi, h)

def BSp.encode_alloc_buf_zero(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  hlen0: {Sm.Sem.reg_get(regs, out_len_r) == Word.zero(64n) : Word(64n)}
) ->
  BSp.ExecTo(~on_call, BSp.encode_alloc_buf_stmt(out_ptr_r, out_len_r, tmp_base),
    regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, out_ptr_r, Word.zero(64n)), mem}):
  +hcond = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
    Sm.Sem.reg_get(regs, out_len_r), Word.zero(64n), hlen0)
  BSp.exec_to_if_true(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{out_len_r}},
    Ir.Bir.Stmt.set{out_ptr_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
    Ir.Bir.do([
      Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{},
        Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
        Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}},
      Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.get{1n+tmp_base}], out_ptr_r},
      Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{out_ptr_r}}, Ir.Bir.Stmt.halt{1},
        Ir.Bir.Stmt.set{out_ptr_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_ptr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}}}}]),
    regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, out_ptr_r, Word.zero(64n)), mem}, hcond,
    BSp.exec_to_set(~on_call, out_ptr_r, Ir.Bir.Expr.const64{Word.zero(64n)}, regs, mem))

def BSp.EncodeAllocNonzeroOutcome(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +words: U32, +hp: Nat
) -> Data:
  BSp.Or2<
    LP.LP.Exists2(Word(64n), p =>
    LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.Exists2(Nat, hp2 =>
      LP.LP.And2(BSp.ExecTo(~on_call, BSp.encode_alloc_buf_stmt(out_ptr_r, out_len_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs2, mem2}),
      LP.LP.And2({Sm.Sem.reg_get(regs2, out_ptr_r) == Word.add(64n, p, Lo.Lower.w64(8)) : Word(64n)},
      LP.LP.And2(BSp.RegsAgreeBelow(regs2, Sm.Sem.reg_set(regs, out_ptr_r, Word.add(64n, p, Lo.Lower.w64(8))), tmp_base),
      LP.LP.And2({Sd.Word.low(3n, 61n, p) == Word.zero(3n) : Word(3n)},
      LP.LP.And2({Sd.Word.low(3n, 61n, Word.add(64n, p, Lo.Lower.w64(8))) == Word.zero(3n) : Word(3n)},
      LP.LP.And2({Nat.is_lt(hp, 1n+Sm.Sem.addr32(p, 0)) == True{} : Bool},
      LP.LP.And2({Nat.is_lt(Nat.add(Sm.Sem.addr32(p, 0), Nat.add(8n, Nat.mul(U32.to_nat(words), 8n))), 1n+hp2) == True{} : Bool},
                 BSp.MemAgreeBelow(mem2, mem, hp)))))))))))),
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
      BSp.ExecTo(~on_call, BSp.encode_alloc_buf_stmt(out_ptr_r, out_len_r, tmp_base), regs, mem, Sm.Bir.Step.halt{1, mem2}))>

def BSp.encode_alloc_buf_nonzero(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +len_w: Word(64n), +words: U32, +hp: Nat,
  +hlen_eq: {Sm.Sem.reg_get(regs, out_len_r) == len_w : Word(64n)},
  +hlen_nz: {Sd.Word.is_zero(64n, len_w) == False{} : Bool},
  +hwords: {Sm.Sem.shr_n(3n, Word.add(64n, len_w, Lo.Lower.w64(7))) == Lo.Lower.w64(words) : Word(64n)},
  halloc: BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(words)], mem), mem, words, hp)
) -> BSp.EncodeAllocNonzeroOutcome(~on_call, out_ptr_r, out_len_r, tmp_base, regs, mem, words, hp):
  match halloc:
    case BSp.Or2.inr{(+mem1, hoom)}:
      +tag_r = {1n+tmp_base : Nat}
      +regs1 = Sm.Sem.reg_set(regs, tag_r, Lo.Lower.w64(words))
      +regs2 = Sm.Sem.reg_set(regs1, out_ptr_r, Word.zero(64n))
      +hcond0 = Equal.trans(Bool, Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs, out_len_r)))),
        Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, len_w))), False{},
        Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))), Sm.Sem.reg_get(regs, out_len_r), len_w, hlen_eq),
        Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(b)), Sd.Word.is_zero(64n, len_w), False{}, hlen_nz))
      +htag_val = Equal.trans(Word(64n), Sm.Sem.shr_n(3n, Word.add(64n, Sm.Sem.reg_get(regs, out_len_r), Lo.Lower.w64(7))),
        Sm.Sem.shr_n(3n, Word.add(64n, len_w, Lo.Lower.w64(7))), Lo.Lower.w64(words),
        Equal.cong(Word(64n), Word(64n), w => Sm.Sem.shr_n(3n, Word.add(64n, w, Lo.Lower.w64(7))), Sm.Sem.reg_get(regs, out_len_r), len_w, hlen_eq), hwords)
      +s_tag = {Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{},
        Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
        Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}} : Ir.Bir.Stmt}
      +s_call = {Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.get{tag_r}], out_ptr_r} : Ir.Bir.Stmt}
      +s_if = {Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{out_ptr_r}}, Ir.Bir.Stmt.halt{1},
        Ir.Bir.Stmt.set{out_ptr_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_ptr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}}}} : Ir.Bir.Stmt}
      +e_tag = {(%htag_val : BSp.ExecTo(~on_call, s_tag, regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, tag_r, _), mem});
        BSp.exec_to_set(~on_call, tag_r, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{},
          Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
          Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}, regs, mem)) :
        BSp.ExecTo(~on_call, s_tag, regs, mem, Sm.Bir.Step.cont{regs1, mem})}
      +hcall1 = Equal.trans(Sm.Bir.Step, on_call(Em.Emit.fn.rt_alloc(), [Sm.Sem.reg_get(regs1, tag_r)], mem),
        on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(words)], mem), Sm.Bir.Step.ret{Word.zero(64n), mem1},
        Equal.cong(Word(64n), Sm.Bir.Step, w => on_call(Em.Emit.fn.rt_alloc(), [w], mem),
          Sm.Sem.reg_get(regs1, tag_r), Lo.Lower.w64(words), Bp.BirP.reg_get_set_same(regs, tag_r, Lo.Lower.w64(words))), hoom)
      +hcond_oom = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
        Sm.Sem.reg_get(regs2, out_ptr_r), Word.zero(64n), Bp.BirP.reg_get_set_same(regs1, out_ptr_r, Word.zero(64n)))
      BSp.Or2.inr{(mem1, BSp.exec_to_if_false(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{out_len_r}},
        Ir.Bir.Stmt.set{out_ptr_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
        Ir.Bir.Stmt.seq{s_tag, Ir.Bir.Stmt.seq{s_call, s_if}}, regs, mem, Sm.Bir.Step.halt{1, mem1}, hcond0,
        BSp.exec_to_seq(~on_call, s_tag, Ir.Bir.Stmt.seq{s_call, s_if}, regs, mem, regs1, mem, Sm.Bir.Step.halt{1, mem1}, {==}, e_tag,
          BSp.exec_to_seq(~on_call, s_call, s_if, regs1, mem, regs2, mem1, Sm.Bir.Step.halt{1, mem1}, {==},
            BSp.exec_to_call_ret(~on_call, Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.get{tag_r}], out_ptr_r, regs1, mem, Word.zero(64n), mem1, hcall1),
            BSp.exec_to_if_true(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{out_ptr_r}}, Ir.Bir.Stmt.halt{1},
              Ir.Bir.Stmt.set{out_ptr_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_ptr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}}},
              regs2, mem1, Sm.Bir.Step.halt{1, mem1}, hcond_oom, BSp.exec_to_halt(~on_call, 1, regs2, mem1))))))}
    case BSp.Or2.inl{ok_st}:
      (+p, r1) = ok_st
      (+mem1, r2) = r1
      (+hp2, r3) = r2
      (hcall, r4) = r3
      (+halign, r5) = r4
      (hnn, r6) = r5
      (hp_le_p, r7) = r6
      (hp2_ge, hag1) = r7
      +tag_r = {1n+tmp_base : Nat}
      +p8 = Word.add(64n, p, Lo.Lower.w64(8))
      +regs1 = Sm.Sem.reg_set(regs, tag_r, Lo.Lower.w64(words))
      +regs2 = Sm.Sem.reg_set(regs1, out_ptr_r, p)
      +regs3 = Sm.Sem.reg_set(regs2, out_ptr_r, p8)
      +hcond0 = Equal.trans(Bool, Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs, out_len_r)))),
        Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, len_w))), False{},
        Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))), Sm.Sem.reg_get(regs, out_len_r), len_w, hlen_eq),
        Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(b)), Sd.Word.is_zero(64n, len_w), False{}, hlen_nz))
      +htag_val = Equal.trans(Word(64n), Sm.Sem.shr_n(3n, Word.add(64n, Sm.Sem.reg_get(regs, out_len_r), Lo.Lower.w64(7))),
        Sm.Sem.shr_n(3n, Word.add(64n, len_w, Lo.Lower.w64(7))), Lo.Lower.w64(words),
        Equal.cong(Word(64n), Word(64n), w => Sm.Sem.shr_n(3n, Word.add(64n, w, Lo.Lower.w64(7))), Sm.Sem.reg_get(regs, out_len_r), len_w, hlen_eq), hwords)
      +s_tag = {Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{},
        Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
        Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}} : Ir.Bir.Stmt}
      +s_call = {Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.get{tag_r}], out_ptr_r} : Ir.Bir.Stmt}
      +s_add8 = {Ir.Bir.Stmt.set{out_ptr_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_ptr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}}} : Ir.Bir.Stmt}
      +s_if = {Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{out_ptr_r}}, Ir.Bir.Stmt.halt{1}, s_add8} : Ir.Bir.Stmt}
      +e_tag = {(%htag_val : BSp.ExecTo(~on_call, s_tag, regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, tag_r, _), mem});
        BSp.exec_to_set(~on_call, tag_r, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{},
          Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
          Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}, regs, mem)) :
        BSp.ExecTo(~on_call, s_tag, regs, mem, Sm.Bir.Step.cont{regs1, mem})}
      +hcall1 = Equal.trans(Sm.Bir.Step, on_call(Em.Emit.fn.rt_alloc(), [Sm.Sem.reg_get(regs1, tag_r)], mem),
        on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(words)], mem), Sm.Bir.Step.ret{p, mem1},
        Equal.cong(Word(64n), Sm.Bir.Step, w => on_call(Em.Emit.fn.rt_alloc(), [w], mem),
          Sm.Sem.reg_get(regs1, tag_r), Lo.Lower.w64(words), Bp.BirP.reg_get_set_same(regs, tag_r, Lo.Lower.w64(words))), hcall)
      +hptr2 = Bp.BirP.reg_get_set_same(regs1, out_ptr_r, p)
      +hcond_ok = Equal.trans(Bool, Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs2, out_ptr_r)))),
        Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, p))), False{},
        Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))), Sm.Sem.reg_get(regs2, out_ptr_r), p, hptr2),
        Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(b)), Sd.Word.is_zero(64n, p), False{}, hnn))
      +e_add8 = {(%Equal.cong(Word(64n), Word(64n), w => Word.add(64n, w, Lo.Lower.w64(8)), Sm.Sem.reg_get(regs2, out_ptr_r), p, hptr2) :
        BSp.ExecTo(~on_call, s_add8, regs2, mem1, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs2, out_ptr_r, _), mem1});
        BSp.exec_to_set(~on_call, out_ptr_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_ptr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}}, regs2, mem1)) :
        BSp.ExecTo(~on_call, s_add8, regs2, mem1, Sm.Bir.Step.cont{regs3, mem1})}
      +e_all = BSp.exec_to_if_false(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{out_len_r}},
        Ir.Bir.Stmt.set{out_ptr_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
        Ir.Bir.Stmt.seq{s_tag, Ir.Bir.Stmt.seq{s_call, s_if}}, regs, mem, Sm.Bir.Step.cont{regs3, mem1}, hcond0,
        BSp.exec_to_seq(~on_call, s_tag, Ir.Bir.Stmt.seq{s_call, s_if}, regs, mem, regs1, mem, Sm.Bir.Step.cont{regs3, mem1}, {==}, e_tag,
          BSp.exec_to_seq(~on_call, s_call, s_if, regs1, mem, regs2, mem1, Sm.Bir.Step.cont{regs3, mem1}, {==},
            BSp.exec_to_call_ret(~on_call, Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.get{tag_r}], out_ptr_r, regs1, mem, p, mem1, hcall1),
            BSp.exec_to_if_false(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{out_ptr_r}}, Ir.Bir.Stmt.halt{1}, s_add8,
              regs2, mem1, Sm.Bir.Step.cont{regs3, mem1}, hcond_ok, e_add8))))
      +hrag1 = BSp.regs_agree_below_set_above(regs, tag_r, Lo.Lower.w64(words), tmp_base, BSp.nat_lt_plus(1n, tmp_base))
      +hrag3 = BSp.regs_agree_below_trans(regs3, Sm.Sem.reg_set(regs1, out_ptr_r, p8), Sm.Sem.reg_set(regs, out_ptr_r, p8), tmp_base,
        BSp.regs_agree_below_set_same_twice(tmp_base, regs1, out_ptr_r, p, p8),
        BSp.regs_agree_below_set_congr(tmp_base, regs1, regs, out_ptr_r, p8, hrag1))
      BSp.Or2.inl{(p, (regs3, (mem1, (hp2, (e_all, (Bp.BirP.reg_get_set_same(regs2, out_ptr_r, p8),
        (hrag3, (halign, (BSp.word_add8_low3(p, halign), (hp_le_p, (hp2_ge, hag1)))))))))))}

# `decode_word` soundness: decodes `Pg.Program.word(8n, b)` into `byte_r == cat(8, 56, b, zero(56))`!
def BSp.if_w64(b: Bool, t: Word(64n), f: Word(64n)) -> Word(64n):
  match b:
    case True{}: t
    case False{}: f

def BSp.bit_lab(b: Bool) -> Bk.Term:
  match b:
    case True{}: Bk.Term.Lab{Pg.Program.name.true()}
    case False{}: Bk.Term.Lab{Pg.Program.name.false()}

def BSp.bit_rel_to_tup(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, +bv: Word(64n), bit: Bool,
  r: LP.LP.ValRel(labs, mem, bv, Pg.Program.bit(bit))
) -> LP.LP.ValRel(labs, mem, bv, Bk.Term.Tup{Bk.Quan.Q1{}, BSp.bit_lab(bit), Bk.Term.Lab{Pg.Program.name.unit()}}):
  match bit:
    case False{}: r
    case True{}: r

def BSp.EncodeBitPlan(
  rem: Nat, +k_w: Word(64n), +cur_byte: Word(64n), +w: Word(rem), +b_final: Word(8n)
) -> Data:
  match rem w:
    case 0n WNil{}:
      LP.LP.And2({Cmp.is_lt(Word.cmp(64n, k_w, Lo.Lower.w64(8))) == False{} : Bool},
                 {cur_byte == Sd.Word.cat(8n, 56n, b_final, Word.zero(56n)) : Word(64n)})
    case 1n+p WCon{bit, rest}:
      LP.LP.Exists2(Word(64n), k_next =>
      LP.LP.Exists2(Word(64n), next_byte =>
        LP.LP.And2({Cmp.is_lt(Word.cmp(64n, k_w, Lo.Lower.w64(8))) == True{} : Bool},
        LP.LP.And2({Word.add(64n, k_w, Lo.Lower.w64(1)) == k_next : Word(64n)},
        LP.LP.And2({BSp.if_w64(bit, Word.or(64n, cur_byte, Sm.Sem.shl_n(Sm.Sem.shift_amt(k_w), Lo.Lower.w64(1))), cur_byte) == next_byte : Word(64n)},
                   BSp.EncodeBitPlan(p, k_next, next_byte, rest, b_final))))))

def BSp.bool_or_false_l(b: Bool) -> {Bool.or(False{}, b) == b : Bool}:
  {==}

def BSp.bool_or_false_r(b: Bool) -> {Bool.or(b, False{}) == b : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def BSp.or_bit_if(b: Bool, +cur: Word(64n), +mask: Word(64n), f: Bool -> Word(64n),
  +hf: {cur == f(False{}) : Word(64n)},
  +ht: {Word.or(64n, cur, mask) == f(True{}) : Word(64n)}
) -> {BSp.if_w64(b, Word.or(64n, cur, mask), cur) == f(b) : Word(64n)}:
  match b:
    case False{}: hf
    case True{}: ht

def BSp.encode_bit_plan_8(b: Word(8n)) ->
  BSp.EncodeBitPlan(8n, Word.zero(64n), Word.zero(64n), b, b):
  match b:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WNil{}}}}}}}}}:
      +w0 = Word.zero(64n)
      +w1 = Sd.Word.cat(8n, 56n, WCon{b0, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n))
      +w2 = Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n))
      +w3 = Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n))
      +w4 = Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n))
      +w5 = Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n))
      +w6 = Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n))
      +w7 = Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n))
      +w8 = Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, Word.zero(56n))
      +h0 = BSp.or_bit_if(b0, w0, Sm.Sem.shl_n(0n, Lo.Lower.w64(1)),
        x => Sd.Word.cat(8n, 56n, WCon{x, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)),
        {==}, {==})
      +h1 = BSp.or_bit_if(b1, w1, Sm.Sem.shl_n(1n, Lo.Lower.w64(1)),
        x => Sd.Word.cat(8n, 56n, WCon{b0, WCon{x, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)),
        {==},
        Equal.cong(Bool, Word(64n), x => Sd.Word.cat(8n, 56n, WCon{x, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)),
          Bool.or(b0, False{}), b0, BSp.bool_or_false_r(b0)))
      +h2 = BSp.or_bit_if(b2, w2, Sm.Sem.shl_n(2n, Lo.Lower.w64(1)),
        x => Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{x, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)),
        {==},
        (%Equal.sym(Bool, Bool.or(b0, False{}), b0, BSp.bool_or_false_r(b0)) :
          {Sd.Word.cat(8n, 56n, WCon{_, WCon{Bool.or(b1, False{}), WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) ==
           Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) : Word(64n)};
         Equal.cong(Bool, Word(64n), x => Sd.Word.cat(8n, 56n, WCon{b0, WCon{x, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)),
          Bool.or(b1, False{}), b1, BSp.bool_or_false_r(b1))))
      +h3 = BSp.or_bit_if(b3, w3, Sm.Sem.shl_n(3n, Lo.Lower.w64(1)),
        x => Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{x, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)),
        {==},
        (%Equal.sym(Bool, Bool.or(b0, False{}), b0, BSp.bool_or_false_r(b0)) :
          {Sd.Word.cat(8n, 56n, WCon{_, WCon{Bool.or(b1, False{}), WCon{Bool.or(b2, False{}), WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) ==
           Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) : Word(64n)};
         %Equal.sym(Bool, Bool.or(b1, False{}), b1, BSp.bool_or_false_r(b1)) :
          {Sd.Word.cat(8n, 56n, WCon{b0, WCon{_, WCon{Bool.or(b2, False{}), WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) ==
           Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) : Word(64n)};
         Equal.cong(Bool, Word(64n), x => Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{x, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)),
          Bool.or(b2, False{}), b2, BSp.bool_or_false_r(b2))))
      +h4 = BSp.or_bit_if(b4, w4, Sm.Sem.shl_n(4n, Lo.Lower.w64(1)),
        x => Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{x, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)),
        {==},
        (%Equal.sym(Bool, Bool.or(b0, False{}), b0, BSp.bool_or_false_r(b0)) :
          {Sd.Word.cat(8n, 56n, WCon{_, WCon{Bool.or(b1, False{}), WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) ==
           Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) : Word(64n)};
         %Equal.sym(Bool, Bool.or(b1, False{}), b1, BSp.bool_or_false_r(b1)) :
          {Sd.Word.cat(8n, 56n, WCon{b0, WCon{_, WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) ==
           Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) : Word(64n)};
         %Equal.sym(Bool, Bool.or(b2, False{}), b2, BSp.bool_or_false_r(b2)) :
          {Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{_, WCon{Bool.or(b3, False{}), WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) ==
           Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) : Word(64n)};
         Equal.cong(Bool, Word(64n), x => Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{x, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)),
          Bool.or(b3, False{}), b3, BSp.bool_or_false_r(b3))))
      +h5 = BSp.or_bit_if(b5, w5, Sm.Sem.shl_n(5n, Lo.Lower.w64(1)),
        x => Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{x, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)),
        {==},
        (%Equal.sym(Bool, Bool.or(b0, False{}), b0, BSp.bool_or_false_r(b0)) :
          {Sd.Word.cat(8n, 56n, WCon{_, WCon{Bool.or(b1, False{}), WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) ==
           Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) : Word(64n)};
         %Equal.sym(Bool, Bool.or(b1, False{}), b1, BSp.bool_or_false_r(b1)) :
          {Sd.Word.cat(8n, 56n, WCon{b0, WCon{_, WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) ==
           Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) : Word(64n)};
         %Equal.sym(Bool, Bool.or(b2, False{}), b2, BSp.bool_or_false_r(b2)) :
          {Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{_, WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) ==
           Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) : Word(64n)};
         %Equal.sym(Bool, Bool.or(b3, False{}), b3, BSp.bool_or_false_r(b3)) :
          {Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{_, WCon{Bool.or(b4, False{}), WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) ==
           Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) : Word(64n)};
         Equal.cong(Bool, Word(64n), x => Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{x, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)),
          Bool.or(b4, False{}), b4, BSp.bool_or_false_r(b4))))
      +h6 = BSp.or_bit_if(b6, w6, Sm.Sem.shl_n(6n, Lo.Lower.w64(1)),
        x => Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{x, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)),
        {==},
        (%Equal.sym(Bool, Bool.or(b0, False{}), b0, BSp.bool_or_false_r(b0)) :
          {Sd.Word.cat(8n, 56n, WCon{_, WCon{Bool.or(b1, False{}), WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) ==
           Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) : Word(64n)};
         %Equal.sym(Bool, Bool.or(b1, False{}), b1, BSp.bool_or_false_r(b1)) :
          {Sd.Word.cat(8n, 56n, WCon{b0, WCon{_, WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) ==
           Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) : Word(64n)};
         %Equal.sym(Bool, Bool.or(b2, False{}), b2, BSp.bool_or_false_r(b2)) :
          {Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{_, WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) ==
           Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) : Word(64n)};
         %Equal.sym(Bool, Bool.or(b3, False{}), b3, BSp.bool_or_false_r(b3)) :
          {Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{_, WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) ==
           Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) : Word(64n)};
         %Equal.sym(Bool, Bool.or(b4, False{}), b4, BSp.bool_or_false_r(b4)) :
          {Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{_, WCon{Bool.or(b5, False{}), WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) ==
           Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)) : Word(64n)};
         Equal.cong(Bool, Word(64n), x => Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{x, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, Word.zero(56n)),
          Bool.or(b5, False{}), b5, BSp.bool_or_false_r(b5))))
      +h7 = BSp.or_bit_if(b7, w7, Sm.Sem.shl_n(7n, Lo.Lower.w64(1)),
        x => Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{x, WNil{}}}}}}}}}, Word.zero(56n)),
        {==},
        (%Equal.sym(Bool, Bool.or(b0, False{}), b0, BSp.bool_or_false_r(b0)) :
          {Sd.Word.cat(8n, 56n, WCon{_, WCon{Bool.or(b1, False{}), WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{True{}, WNil{}}}}}}}}}, Word.zero(56n)) ==
           Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}, Word.zero(56n)) : Word(64n)};
         %Equal.sym(Bool, Bool.or(b1, False{}), b1, BSp.bool_or_false_r(b1)) :
          {Sd.Word.cat(8n, 56n, WCon{b0, WCon{_, WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{True{}, WNil{}}}}}}}}}, Word.zero(56n)) ==
           Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}, Word.zero(56n)) : Word(64n)};
         %Equal.sym(Bool, Bool.or(b2, False{}), b2, BSp.bool_or_false_r(b2)) :
          {Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{_, WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{True{}, WNil{}}}}}}}}}, Word.zero(56n)) ==
           Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}, Word.zero(56n)) : Word(64n)};
         %Equal.sym(Bool, Bool.or(b3, False{}), b3, BSp.bool_or_false_r(b3)) :
          {Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{_, WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{True{}, WNil{}}}}}}}}}, Word.zero(56n)) ==
           Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}, Word.zero(56n)) : Word(64n)};
         %Equal.sym(Bool, Bool.or(b4, False{}), b4, BSp.bool_or_false_r(b4)) :
          {Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{_, WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{True{}, WNil{}}}}}}}}}, Word.zero(56n)) ==
           Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}, Word.zero(56n)) : Word(64n)};
         %Equal.sym(Bool, Bool.or(b5, False{}), b5, BSp.bool_or_false_r(b5)) :
          {Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{_, WCon{Bool.or(b6, False{}), WCon{True{}, WNil{}}}}}}}}}, Word.zero(56n)) ==
           Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}}, Word.zero(56n)) : Word(64n)};
         Equal.cong(Bool, Word(64n), x => Sd.Word.cat(8n, 56n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{x, WCon{True{}, WNil{}}}}}}}}}, Word.zero(56n)),
          Bool.or(b6, False{}), b6, BSp.bool_or_false_r(b6))))
      (Lo.Lower.w64(1), (w1, ({==}, ({==}, (h0,
      (Lo.Lower.w64(2), (w2, ({==}, ({==}, (h1,
      (Lo.Lower.w64(3), (w3, ({==}, ({==}, (h2,
      (Lo.Lower.w64(4), (w4, ({==}, ({==}, (h3,
      (Lo.Lower.w64(5), (w5, ({==}, ({==}, (h4,
      (Lo.Lower.w64(6), (w6, ({==}, ({==}, (h5,
      (Lo.Lower.w64(7), (w7, ({==}, ({==}, (h6,
      (Lo.Lower.w64(8), (w8, ({==}, ({==}, (h7,
      ({==}, {==})))))))))))))))))))))))))))))))))))))))))

# Helper: handle the `if (tag == true) { byte |= 1<<k } else if (tag == false) { nop } else { halt 2 }` branch!
def BSp.encode_decode_bit_branch(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_false: {Lo.Lower.lookup_name(labs, Pg.Program.name.false()) == Some{Lo.Lower.lab.false()} : Maybe<&2, U32>},
  +hl_true: {Lo.Lower.lookup_name(labs, Pg.Program.name.true()) == Some{Lo.Lower.lab.true()} : Maybe<&2, U32>},
  +tmp_base: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +cur_byte: Word(64n), +k_w: Word(64n), bit: Bool,
  +hbyte: {Sm.Sem.reg_get(regs, 4n+tmp_base) == cur_byte : Word(64n)},
  +hk: {Sm.Sem.reg_get(regs, 5n+tmp_base) == k_w : Word(64n)},
  +htag_rel: LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs, 1n+tmp_base), BSp.bit_lab(bit))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.And2(BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.true())},
        Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
          Ir.Bir.Expr.get{4n+tmp_base},
          Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}, Ir.Bir.Expr.get{5n+tmp_base}}}},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.false())},
          Ir.Bir.Stmt.nop{},
          Ir.Bir.Stmt.halt{2}}}, regs, mem, Sm.Bir.Step.cont{regs2, mem}),
    LP.LP.And2({Sm.Sem.reg_get(regs2, 4n+tmp_base) == BSp.if_w64(bit, Word.or(64n, cur_byte, Sm.Sem.shl_n(Sm.Sem.shift_amt(k_w), Lo.Lower.w64(1))), cur_byte) : Word(64n)},
               BSp.RegsAgreeBelow(regs2, Sm.Sem.reg_set(regs, 4n+tmp_base, BSp.if_w64(bit, Word.or(64n, cur_byte, Sm.Sem.shl_n(Sm.Sem.shift_amt(k_w), Lo.Lower.w64(1))), cur_byte)), 9n+tmp_base)))):
  match bit:
    case True{}:
      +htag = BSp.val_rel_lab_eq(labs, mem, Sm.Sem.reg_get(regs, 1n+tmp_base), Pg.Program.name.true(), Lo.Lower.lab.true(), hl_true, htag_rel)
      +hcond = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, w, Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.true()), Vl.Val.tag.lab()))))),
        Sm.Sem.reg_get(regs, 1n+tmp_base), Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.true()), Vl.Val.tag.lab()), htag)
      +nv = Word.or(64n, cur_byte, Sm.Sem.shl_n(Sm.Sem.shift_amt(k_w), Lo.Lower.w64(1)))
      +regs2 = Sm.Sem.reg_set(regs, 4n+tmp_base, nv)
      +hnv = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs, 4n+tmp_base), cur_byte, hbyte) :
        {Word.or(64n, _, Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.reg_get(regs, 5n+tmp_base)), Lo.Lower.w64(1))) == nv : Word(64n)};
        Equal.cong(Word(64n), Word(64n), w => Word.or(64n, cur_byte, Sm.Sem.shl_n(Sm.Sem.shift_amt(w), Lo.Lower.w64(1))),
          Sm.Sem.reg_get(regs, 5n+tmp_base), k_w, hk)) :
        {Word.or(64n, Sm.Sem.reg_get(regs, 4n+tmp_base), Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.reg_get(regs, 5n+tmp_base)), Lo.Lower.w64(1))) == nv : Word(64n)}}
      +e_set = {(%hnv : BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
          Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}, Ir.Bir.Expr.get{5n+tmp_base}}}},
          regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 4n+tmp_base, _), mem});
        BSp.exec_to_set(~on_call, 4n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
          Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}, Ir.Bir.Expr.get{5n+tmp_base}}}, regs, mem)) :
        BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
          Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}, Ir.Bir.Expr.get{5n+tmp_base}}}},
          regs, mem, Sm.Bir.Step.cont{regs2, mem})}
      (regs2, (BSp.exec_to_if_true(~on_call,
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.true())},
        Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
          Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}, Ir.Bir.Expr.get{5n+tmp_base}}}},
        Ir.Bir.Stmt.if{Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.false())},
          Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.halt{2}},
        regs, mem, Sm.Bir.Step.cont{regs2, mem}, hcond, e_set),
        (Bp.BirP.reg_get_set_same(regs, 4n+tmp_base, nv), BSp.regs_agree_below_refl(regs2, 9n+tmp_base))))
    case False{}:
      +htag = BSp.val_rel_lab_eq(labs, mem, Sm.Sem.reg_get(regs, 1n+tmp_base), Pg.Program.name.false(), Lo.Lower.lab.false(), hl_false, htag_rel)
      +hcond_nt = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, w, Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.true()), Vl.Val.tag.lab()))))),
        Sm.Sem.reg_get(regs, 1n+tmp_base), Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.false()), Vl.Val.tag.lab()), htag)
      +hcond_f = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, w, Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.false()), Vl.Val.tag.lab()))))),
        Sm.Sem.reg_get(regs, 1n+tmp_base), Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.false()), Vl.Val.tag.lab()), htag)
      (regs, (BSp.exec_to_if_false(~on_call,
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.true())},
        Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
          Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}, Ir.Bir.Expr.get{5n+tmp_base}}}},
        Ir.Bir.Stmt.if{Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.false())},
          Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.halt{2}},
        regs, mem, Sm.Bir.Step.cont{regs, mem}, hcond_nt,
        BSp.exec_to_if_true(~on_call,
          Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.false())},
          Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.halt{2}, regs, mem, Sm.Bir.Step.cont{regs, mem}, hcond_f, BSp.exec_to_nop(~on_call, regs, mem))),
        (hbyte, (%hbyte : BSp.RegsAgreeBelow(regs, Sm.Sem.reg_set(regs, 4n+tmp_base, _), 9n+tmp_base); BSp.regs_agree_below_set_same_id(9n+tmp_base, regs, 4n+tmp_base)))))

# Tail of `encode_decode_bit_body_stmt` (steps 10..14)
def BSp.encode_decode_bit_tail_stmt(+tmp_base: Nat) -> Ir.Bir.Stmt:
  Ir.Bir.do([
    Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}},
    Lo.Lower.emit_check_tup(2n+tmp_base),
    Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
    Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
    Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}
  ])

def BSp.encode_decode_bit_tail(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +tmp_base: Nat, +p: Nat, +rest: Word(p),
  +regs_b: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +fs1: Word(64n), +next_byte: Word(64n), +k_w: Word(64n), +k_next: Word(64n),
  +hfs1: {Sm.Sem.reg_get(regs_b, 2n+tmp_base) == fs1 : Word(64n)},
  +hbyte: {Sm.Sem.reg_get(regs_b, 4n+tmp_base) == next_byte : Word(64n)},
  +hk: {Sm.Sem.reg_get(regs_b, 5n+tmp_base) == k_w : Word(64n)},
  +hadd_k: {Word.add(64n, k_w, Lo.Lower.w64(1)) == k_next : Word(64n)},
  +r_fs2: LP.LP.ValRel(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(fs1, 16)),
            Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, rest), Bk.Term.Lab{Pg.Program.name.unit()}})
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.ExecTo(~on_call, BSp.encode_decode_bit_tail_stmt(tmp_base), regs_b, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs_f, regs_b, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs_b, 6n+tmp_base) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 4n+tmp_base) == next_byte : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 5n+tmp_base) == k_next : Word(64n)},
               LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, 3n+tmp_base), Pg.Program.word(p, rest)))))))):
  (_, (_, (_, (_, (_, (r_wnxt, r_u)))))) = r_fs2
  +fs2 = Sm.Sem.load64(mem, Sm.Sem.addr32(fs1, 16))
  +w_nxt = Sm.Sem.load64(mem, Sm.Sem.addr32(fs2, 8))
  +end_u = Sm.Sem.load64(mem, Sm.Sem.addr32(fs2, 16))
  +hu = BSp.val_rel_lab_eq(labs, mem, end_u, Pg.Program.name.unit(), Lo.Lower.lab.unit(), hl_unit, r_u)
  +regs1 = Sm.Sem.reg_set(regs_b, 2n+tmp_base, fs2)
  +regs2 = Sm.Sem.reg_set(regs1, 3n+tmp_base, w_nxt)
  +regs3 = Sm.Sem.reg_set(regs2, 5n+tmp_base, k_next)
  +e1 = {(%Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 16)), Sm.Sem.reg_get(regs_b, 2n+tmp_base), fs1, hfs1) :
    BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}}, regs_b, mem,
      Sm.Bir.Step.cont{Sm.Sem.reg_set(regs_b, 2n+tmp_base, _), mem});
    BSp.exec_to_set(~on_call, 2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, regs_b, mem)) :
    BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}}, regs_b, mem, Sm.Bir.Step.cont{regs1, mem})}
  +hfs2_1 = Bp.BirP.reg_get_set_same(regs_b, 2n+tmp_base, fs2)
  +e2 = BSp.exec_check_tup_ok(~on_call, labs, 2n+tmp_base, regs1, mem, Pg.Program.word(p, rest), Bk.Term.Lab{Pg.Program.name.unit()},
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs1, 2n+tmp_base), fs2, hfs2_1) :
      LP.LP.ValRel(labs, mem, _, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, rest), Bk.Term.Lab{Pg.Program.name.unit()}}); r_fs2))
  +hu1 = Equal.trans(Word(64n), Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs1, 2n+tmp_base), 16)), end_u,
    Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.unit()), Vl.Val.tag.lab()),
    Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 16)), Sm.Sem.reg_get(regs1, 2n+tmp_base), fs2, hfs2_1), hu)
  +e3 = BSp.exec_expect_eq_ok(~on_call, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), regs1, mem, hu1)
  +e4 = {(%Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 8)), Sm.Sem.reg_get(regs1, 2n+tmp_base), fs2, hfs2_1) :
    BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, regs1, mem,
      Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, 3n+tmp_base, _), mem});
    BSp.exec_to_set(~on_call, 3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}, regs1, mem)) :
    BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, regs1, mem, Sm.Bir.Step.cont{regs2, mem})}
  +hk2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 5n+tmp_base), Sm.Sem.reg_get(regs1, 5n+tmp_base), k_w,
    Bp.BirP.reg_get_set_other(regs1, 3n+tmp_base, 5n+tmp_base, w_nxt)(BSp.nat_ne_sym(5n+tmp_base, 3n+tmp_base, Bp.BirP.lt_ne(3n+tmp_base, 5n+tmp_base, BSp.nat_lt_plus(1n, 3n+tmp_base)))),
    Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, 5n+tmp_base), Sm.Sem.reg_get(regs_b, 5n+tmp_base), k_w,
      Bp.BirP.reg_get_set_other(regs_b, 2n+tmp_base, 5n+tmp_base, fs2)(BSp.nat_ne_sym(5n+tmp_base, 2n+tmp_base, Bp.BirP.lt_ne(2n+tmp_base, 5n+tmp_base, BSp.nat_lt_plus(2n, 2n+tmp_base)))),
      hk))
  +hk_add = Equal.trans(Word(64n), Word.add(64n, Sm.Sem.reg_get(regs2, 5n+tmp_base), Lo.Lower.w64(1)), Word.add(64n, k_w, Lo.Lower.w64(1)), k_next,
    Equal.cong(Word(64n), Word(64n), w => Word.add(64n, w, Lo.Lower.w64(1)), Sm.Sem.reg_get(regs2, 5n+tmp_base), k_w, hk2), hadd_k)
  +e5 = {(%hk_add : BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
      regs2, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs2, 5n+tmp_base, _), mem});
    BSp.exec_to_set(~on_call, 5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}, regs2, mem)) :
    BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
      regs2, mem, Sm.Bir.Step.cont{regs3, mem})}
  +e_tail = BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}},
    Ir.Bir.do([
      Lo.Lower.emit_check_tup(2n+tmp_base),
      Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
      Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
      Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}
    ]), regs_b, mem, regs1, mem, Sm.Bir.Step.cont{regs3, mem}, {==}, e1,
    BSp.exec_to_seq(~on_call, Lo.Lower.emit_check_tup(2n+tmp_base),
      Ir.Bir.do([
        Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
        Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
        Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}
      ]), regs1, mem, regs1, mem, Sm.Bir.Step.cont{regs3, mem}, {==}, e2,
      BSp.exec_to_seq(~on_call, Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
        Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
          Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}},
        regs1, mem, regs1, mem, Sm.Bir.Step.cont{regs3, mem}, {==}, e3,
        BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
          Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
          regs1, mem, regs2, mem, Sm.Bir.Step.cont{regs3, mem}, {==}, e4, e5))))
  +hrag = BSp.regs_agree_below_trans(regs3, regs2, regs_b, 1n+tmp_base,
    BSp.regs_agree_below_set_above(regs2, 5n+tmp_base, k_next, 1n+tmp_base, BSp.nat_lt_plus(4n, 1n+tmp_base)),
    BSp.regs_agree_below_trans(regs2, regs1, regs_b, 1n+tmp_base,
      BSp.regs_agree_below_set_above(regs1, 3n+tmp_base, w_nxt, 1n+tmp_base, BSp.nat_lt_plus(2n, 1n+tmp_base)),
      BSp.regs_agree_below_set_above(regs_b, 2n+tmp_base, fs2, 1n+tmp_base, BSp.nat_lt_plus(1n, 1n+tmp_base))))
  +h6 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, 6n+tmp_base), Sm.Sem.reg_get(regs2, 6n+tmp_base), Sm.Sem.reg_get(regs_b, 6n+tmp_base),
    Bp.BirP.reg_get_set_other(regs2, 5n+tmp_base, 6n+tmp_base, k_next)(BSp.nat_ne_sym(6n+tmp_base, 5n+tmp_base, Bp.BirP.lt_ne(5n+tmp_base, 6n+tmp_base, Bp.BirP.lt_succ_self(5n+tmp_base)))),
    Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 6n+tmp_base), Sm.Sem.reg_get(regs1, 6n+tmp_base), Sm.Sem.reg_get(regs_b, 6n+tmp_base),
      Bp.BirP.reg_get_set_other(regs1, 3n+tmp_base, 6n+tmp_base, w_nxt)(BSp.nat_ne_sym(6n+tmp_base, 3n+tmp_base, Bp.BirP.lt_ne(3n+tmp_base, 6n+tmp_base, BSp.nat_lt_plus(2n, 3n+tmp_base)))),
      Bp.BirP.reg_get_set_other(regs_b, 2n+tmp_base, 6n+tmp_base, fs2)(BSp.nat_ne_sym(6n+tmp_base, 2n+tmp_base, Bp.BirP.lt_ne(2n+tmp_base, 6n+tmp_base, BSp.nat_lt_plus(3n, 2n+tmp_base))))))
  +h4 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, 4n+tmp_base), Sm.Sem.reg_get(regs2, 4n+tmp_base), next_byte,
    Bp.BirP.reg_get_set_other(regs2, 5n+tmp_base, 4n+tmp_base, k_next)(Bp.BirP.lt_ne(4n+tmp_base, 5n+tmp_base, Bp.BirP.lt_succ_self(4n+tmp_base))),
    Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 4n+tmp_base), Sm.Sem.reg_get(regs1, 4n+tmp_base), next_byte,
      Bp.BirP.reg_get_set_other(regs1, 3n+tmp_base, 4n+tmp_base, w_nxt)(BSp.nat_ne_sym(4n+tmp_base, 3n+tmp_base, Bp.BirP.lt_ne(3n+tmp_base, 4n+tmp_base, Bp.BirP.lt_succ_self(3n+tmp_base)))),
      Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, 4n+tmp_base), Sm.Sem.reg_get(regs_b, 4n+tmp_base), next_byte,
        Bp.BirP.reg_get_set_other(regs_b, 2n+tmp_base, 4n+tmp_base, fs2)(BSp.nat_ne_sym(4n+tmp_base, 2n+tmp_base, Bp.BirP.lt_ne(2n+tmp_base, 4n+tmp_base, BSp.nat_lt_plus(1n, 2n+tmp_base)))),
        hbyte)))
  +h5 = Bp.BirP.reg_get_set_same(regs2, 5n+tmp_base, k_next)
  +h3 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, 3n+tmp_base), Sm.Sem.reg_get(regs2, 3n+tmp_base), w_nxt,
    Bp.BirP.reg_get_set_other(regs2, 5n+tmp_base, 3n+tmp_base, k_next)(Bp.BirP.lt_ne(3n+tmp_base, 5n+tmp_base, BSp.nat_lt_plus(1n, 3n+tmp_base))),
    Bp.BirP.reg_get_set_same(regs1, 3n+tmp_base, w_nxt))
  +r_w3 = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs3, 3n+tmp_base), w_nxt, h3) : LP.LP.ValRel(labs, mem, _, Pg.Program.word(p, rest)); r_wnxt) :
    LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs3, 3n+tmp_base), Pg.Program.word(p, rest))}
  (regs3, (e_tail, (hrag, (h6, (h4, (h5, r_w3))))))

def BSp.encode_decode_bit_step.join(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +tmp_base: Nat, +p: Nat, +rest: Word(p),
  +regs: List<&2, Word(64n)>, +regs1: List<&2, Word(64n)>, +regs2: List<&2, Word(64n)>, +regs3: List<&2, Word(64n)>,
  +regs_b: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +next_byte: Word(64n), +k_next: Word(64n),
  +e1: BSp.ExecTo(~on_call, Lo.Lower.emit_check_tup(3n+tmp_base), regs, mem, Sm.Bir.Step.cont{regs, mem}),
  +e2: BSp.ExecTo(~on_call, Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 8}, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())), regs, mem, Sm.Bir.Step.cont{regs, mem}),
  +e3: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 16}}, regs, mem, Sm.Bir.Step.cont{regs1, mem}),
  +e4: BSp.ExecTo(~on_call, Lo.Lower.emit_check_tup(2n+tmp_base), regs1, mem, Sm.Bir.Step.cont{regs1, mem}),
  +e5: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{7n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, regs1, mem, Sm.Bir.Step.cont{regs2, mem}),
  +e6: BSp.ExecTo(~on_call, Lo.Lower.emit_check_tup(7n+tmp_base), regs2, mem, Sm.Bir.Step.cont{regs2, mem}),
  +e7: BSp.ExecTo(~on_call, Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())), regs2, mem, Sm.Bir.Step.cont{regs2, mem}),
  +e8: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 8}}, regs2, mem, Sm.Bir.Step.cont{regs3, mem}),
  +e9: BSp.ExecTo(~on_call,
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.true())},
      Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
        Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}, Ir.Bir.Expr.get{5n+tmp_base}}}},
      Ir.Bir.Stmt.if{Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.false())},
        Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.halt{2}}},
    regs3, mem, Sm.Bir.Step.cont{regs_b, mem}),
  +hrag_b: BSp.RegsAgreeBelow(regs_b, regs, 1n+tmp_base),
  +h6_b: {Sm.Sem.reg_get(regs_b, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
  r_tail: LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.ExecTo(~on_call, BSp.encode_decode_bit_tail_stmt(tmp_base), regs_b, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs_f, regs_b, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs_b, 6n+tmp_base) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 4n+tmp_base) == next_byte : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 5n+tmp_base) == k_next : Word(64n)},
               LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, 3n+tmp_base), Pg.Program.word(p, rest))))))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.ExecTo(~on_call, BSp.encode_decode_bit_body_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 4n+tmp_base) == next_byte : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 5n+tmp_base) == k_next : Word(64n)},
               LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, 3n+tmp_base), Pg.Program.word(p, rest)))))))):
  (+regs_f, (e_tail, (hrag_f, (h6_f, (h4_f, (h5_f, r_wf)))))) = r_tail
  +s9 = {Ir.Bir.Stmt.if{
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.true())},
    Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
      Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}, Ir.Bir.Expr.get{5n+tmp_base}}}},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.false())},
      Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.halt{2}}} : Ir.Bir.Stmt}
  +s_9t = {Ir.Bir.Stmt.seq{s9, BSp.encode_decode_bit_tail_stmt(tmp_base)} : Ir.Bir.Stmt}
  +s_8t = {Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 8}}, s_9t} : Ir.Bir.Stmt}
  +s_7t = {Ir.Bir.Stmt.seq{Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())), s_8t} : Ir.Bir.Stmt}
  +s_6t = {Ir.Bir.Stmt.seq{Lo.Lower.emit_check_tup(7n+tmp_base), s_7t} : Ir.Bir.Stmt}
  +s_5t = {Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{7n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, s_6t} : Ir.Bir.Stmt}
  +s_4t = {Ir.Bir.Stmt.seq{Lo.Lower.emit_check_tup(2n+tmp_base), s_5t} : Ir.Bir.Stmt}
  +s_3t = {Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 16}}, s_4t} : Ir.Bir.Stmt}
  +s_2t = {Ir.Bir.Stmt.seq{Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 8}, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())), s_3t} : Ir.Bir.Stmt}
  +e_9t = BSp.exec_to_seq(~on_call, s9, BSp.encode_decode_bit_tail_stmt(tmp_base), regs3, mem, regs_b, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e9, e_tail)
  +e_8t = BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 8}}, s_9t, regs2, mem, regs3, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e8, e_9t)
  +e_7t = BSp.exec_to_seq(~on_call, Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())), s_8t, regs2, mem, regs2, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e7, e_8t)
  +e_6t = BSp.exec_to_seq(~on_call, Lo.Lower.emit_check_tup(7n+tmp_base), s_7t, regs2, mem, regs2, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e6, e_7t)
  +e_5t = BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{7n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, s_6t, regs1, mem, regs2, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e5, e_6t)
  +e_4t = BSp.exec_to_seq(~on_call, Lo.Lower.emit_check_tup(2n+tmp_base), s_5t, regs1, mem, regs1, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e4, e_5t)
  +e_3t = BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 16}}, s_4t, regs, mem, regs1, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e3, e_4t)
  +e_2t = BSp.exec_to_seq(~on_call, Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 8}, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())), s_3t, regs, mem, regs, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e2, e_3t)
  +e_1t = BSp.exec_to_seq(~on_call, Lo.Lower.emit_check_tup(3n+tmp_base), s_2t, regs, mem, regs, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e1, e_2t)
  (regs_f, (e_1t, (BSp.regs_agree_below_trans(regs_f, regs_b, regs, 1n+tmp_base, hrag_f, hrag_b),
    (Equal.trans(Word(64n), Sm.Sem.reg_get(regs_f, 6n+tmp_base), Sm.Sem.reg_get(regs_b, 6n+tmp_base), Sm.Sem.reg_get(regs, 6n+tmp_base), h6_f, h6_b),
     (h4_f, (h5_f, r_wf))))))

def BSp.encode_decode_bit_step.on_br2(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +tmp_base: Nat, +p: Nat, +bit: Bool, +rest: Word(p),
  +regs: List<&2, Word(64n)>, +regs_b: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +fs1: Word(64n), +bv: Word(64n), +tv: Word(64n),
  +cur_byte: Word(64n), +k_w: Word(64n), +k_next: Word(64n), +next_byte: Word(64n),
  +hadd_k: {Word.add(64n, k_w, Lo.Lower.w64(1)) == k_next : Word(64n)},
  +hnb_eq: {BSp.if_w64(bit, Word.or(64n, cur_byte, Sm.Sem.shl_n(Sm.Sem.shift_amt(k_w), Lo.Lower.w64(1))), cur_byte) == next_byte : Word(64n)},
  +e1: BSp.ExecTo(~on_call, Lo.Lower.emit_check_tup(3n+tmp_base), regs, mem, Sm.Bir.Step.cont{regs, mem}),
  +e2: BSp.ExecTo(~on_call, Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 8}, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())), regs, mem, Sm.Bir.Step.cont{regs, mem}),
  +e3: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 16}}, regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 2n+tmp_base, fs1), mem}),
  +e4: BSp.ExecTo(~on_call, Lo.Lower.emit_check_tup(2n+tmp_base), Sm.Sem.reg_set(regs, 2n+tmp_base, fs1), mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 2n+tmp_base, fs1), mem}),
  +e5: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{7n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, Sm.Sem.reg_set(regs, 2n+tmp_base, fs1), mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 2n+tmp_base, fs1), 7n+tmp_base, bv), mem}),
  +e6: BSp.ExecTo(~on_call, Lo.Lower.emit_check_tup(7n+tmp_base), Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 2n+tmp_base, fs1), 7n+tmp_base, bv), mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 2n+tmp_base, fs1), 7n+tmp_base, bv), mem}),
  +e7: BSp.ExecTo(~on_call, Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())), Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 2n+tmp_base, fs1), 7n+tmp_base, bv), mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 2n+tmp_base, fs1), 7n+tmp_base, bv), mem}),
  +e8: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 8}}, Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 2n+tmp_base, fs1), 7n+tmp_base, bv), mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 2n+tmp_base, fs1), 7n+tmp_base, bv), 1n+tmp_base, tv), mem}),
  +hk_pre: {Sm.Sem.reg_get(Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 2n+tmp_base, fs1), 7n+tmp_base, bv), 1n+tmp_base, tv), 5n+tmp_base) == k_w : Word(64n)},
  +r_fs2: LP.LP.ValRel(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(fs1, 16)),
            Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, rest), Bk.Term.Lab{Pg.Program.name.unit()}}),
  e9: BSp.ExecTo(~on_call,
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.true())},
      Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
        Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}, Ir.Bir.Expr.get{5n+tmp_base}}}},
      Ir.Bir.Stmt.if{Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.false())},
        Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.halt{2}}},
    Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 2n+tmp_base, fs1), 7n+tmp_base, bv), 1n+tmp_base, tv), mem, Sm.Bir.Step.cont{regs_b, mem}),
  h4_raw: {Sm.Sem.reg_get(regs_b, 4n+tmp_base) == BSp.if_w64(bit, Word.or(64n, cur_byte, Sm.Sem.shl_n(Sm.Sem.shift_amt(k_w), Lo.Lower.w64(1))), cur_byte) : Word(64n)},
  +hag_b: BSp.RegsAgreeBelow(regs_b, Sm.Sem.reg_set(
    Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 2n+tmp_base, fs1), 7n+tmp_base, bv), 1n+tmp_base, tv),
    4n+tmp_base, BSp.if_w64(bit, Word.or(64n, cur_byte, Sm.Sem.shl_n(Sm.Sem.shift_amt(k_w), Lo.Lower.w64(1))), cur_byte)), 9n+tmp_base)
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.ExecTo(~on_call, BSp.encode_decode_bit_body_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 4n+tmp_base) == next_byte : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 5n+tmp_base) == k_next : Word(64n)},
               LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, 3n+tmp_base), Pg.Program.word(p, rest)))))))):
  +regs1 = Sm.Sem.reg_set(regs, 2n+tmp_base, fs1)
  +regs2 = Sm.Sem.reg_set(regs1, 7n+tmp_base, bv)
  +regs3 = Sm.Sem.reg_set(regs2, 1n+tmp_base, tv)
  +nb_raw = BSp.if_w64(bit, Word.or(64n, cur_byte, Sm.Sem.shl_n(Sm.Sem.shift_amt(k_w), Lo.Lower.w64(1))), cur_byte)
  +regs4 = Sm.Sem.reg_set(regs3, 4n+tmp_base, nb_raw)
  +h4_b = Equal.trans(Word(64n), Sm.Sem.reg_get(regs_b, 4n+tmp_base), nb_raw, next_byte, h4_raw, hnb_eq)
  +hfs1_b = Equal.trans(Word(64n), Sm.Sem.reg_get(regs_b, 2n+tmp_base), Sm.Sem.reg_get(regs4, 2n+tmp_base), fs1,
    BSp.regs_agree_below_get(regs_b, regs4, 9n+tmp_base, 2n+tmp_base, hag_b, BSp.nat_lt_plus(6n, 2n+tmp_base)),
    Equal.trans(Word(64n), Sm.Sem.reg_get(regs4, 2n+tmp_base), Sm.Sem.reg_get(regs3, 2n+tmp_base), fs1,
      Bp.BirP.reg_get_set_other(regs3, 4n+tmp_base, 2n+tmp_base, nb_raw)(Bp.BirP.lt_ne(2n+tmp_base, 4n+tmp_base, BSp.nat_lt_plus(1n, 2n+tmp_base))),
      Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, 2n+tmp_base), Sm.Sem.reg_get(regs2, 2n+tmp_base), fs1,
        Bp.BirP.reg_get_set_other(regs2, 1n+tmp_base, 2n+tmp_base, tv)(BSp.nat_ne_sym(2n+tmp_base, 1n+tmp_base, Bp.BirP.lt_ne(1n+tmp_base, 2n+tmp_base, Bp.BirP.lt_succ_self(1n+tmp_base)))),
        Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 2n+tmp_base), Sm.Sem.reg_get(regs1, 2n+tmp_base), fs1,
          Bp.BirP.reg_get_set_other(regs1, 7n+tmp_base, 2n+tmp_base, bv)(Bp.BirP.lt_ne(2n+tmp_base, 7n+tmp_base, BSp.nat_lt_plus(4n, 2n+tmp_base))),
          Bp.BirP.reg_get_set_same(regs, 2n+tmp_base, fs1)))))
  +hk_b = Equal.trans(Word(64n), Sm.Sem.reg_get(regs_b, 5n+tmp_base), Sm.Sem.reg_get(regs4, 5n+tmp_base), k_w,
    BSp.regs_agree_below_get(regs_b, regs4, 9n+tmp_base, 5n+tmp_base, hag_b, BSp.nat_lt_plus(3n, 5n+tmp_base)),
    Equal.trans(Word(64n), Sm.Sem.reg_get(regs4, 5n+tmp_base), Sm.Sem.reg_get(regs3, 5n+tmp_base), k_w,
      Bp.BirP.reg_get_set_other(regs3, 4n+tmp_base, 5n+tmp_base, nb_raw)(BSp.nat_ne_sym(5n+tmp_base, 4n+tmp_base, Bp.BirP.lt_ne(4n+tmp_base, 5n+tmp_base, Bp.BirP.lt_succ_self(4n+tmp_base)))),
      hk_pre))
  +hrag_b = BSp.regs_agree_below_trans(regs_b, regs4, regs, 1n+tmp_base,
    BSp.regs_agree_below_weaken(regs_b, regs4, 1n+tmp_base, 9n+tmp_base, BSp.nat_lt_plus(8n, 1n+tmp_base), hag_b),
    BSp.regs_agree_below_trans(regs4, regs3, regs, 1n+tmp_base,
      BSp.regs_agree_below_set_above(regs3, 4n+tmp_base, nb_raw, 1n+tmp_base, BSp.nat_lt_plus(3n, 1n+tmp_base)),
      BSp.regs_agree_below_trans(regs3, regs2, regs, 1n+tmp_base,
        BSp.regs_agree_below_set_above(regs2, 1n+tmp_base, tv, 1n+tmp_base, Bp.BirP.lt_succ_self(1n+tmp_base)),
        BSp.regs_agree_below_trans(regs2, regs1, regs, 1n+tmp_base,
          BSp.regs_agree_below_set_above(regs1, 7n+tmp_base, bv, 1n+tmp_base, BSp.nat_lt_plus(6n, 1n+tmp_base)),
          BSp.regs_agree_below_set_above(regs, 2n+tmp_base, fs1, 1n+tmp_base, BSp.nat_lt_plus(1n, 1n+tmp_base))))))
  +h6_b = Equal.trans(Word(64n), Sm.Sem.reg_get(regs_b, 6n+tmp_base), Sm.Sem.reg_get(regs4, 6n+tmp_base), Sm.Sem.reg_get(regs, 6n+tmp_base),
    BSp.regs_agree_below_get(regs_b, regs4, 9n+tmp_base, 6n+tmp_base, hag_b, BSp.nat_lt_plus(2n, 6n+tmp_base)),
    Equal.trans(Word(64n), Sm.Sem.reg_get(regs4, 6n+tmp_base), Sm.Sem.reg_get(regs3, 6n+tmp_base), Sm.Sem.reg_get(regs, 6n+tmp_base),
      Bp.BirP.reg_get_set_other(regs3, 4n+tmp_base, 6n+tmp_base, nb_raw)(BSp.nat_ne_sym(6n+tmp_base, 4n+tmp_base, Bp.BirP.lt_ne(4n+tmp_base, 6n+tmp_base, BSp.nat_lt_plus(1n, 4n+tmp_base)))),
      Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, 6n+tmp_base), Sm.Sem.reg_get(regs2, 6n+tmp_base), Sm.Sem.reg_get(regs, 6n+tmp_base),
        Bp.BirP.reg_get_set_other(regs2, 1n+tmp_base, 6n+tmp_base, tv)(BSp.nat_ne_sym(6n+tmp_base, 1n+tmp_base, Bp.BirP.lt_ne(1n+tmp_base, 6n+tmp_base, BSp.nat_lt_plus(4n, 1n+tmp_base)))),
        Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 6n+tmp_base), Sm.Sem.reg_get(regs1, 6n+tmp_base), Sm.Sem.reg_get(regs, 6n+tmp_base),
          Bp.BirP.reg_get_set_other(regs1, 7n+tmp_base, 6n+tmp_base, bv)(Bp.BirP.lt_ne(6n+tmp_base, 7n+tmp_base, Bp.BirP.lt_succ_self(6n+tmp_base))),
          Bp.BirP.reg_get_set_other(regs, 2n+tmp_base, 6n+tmp_base, fs1)(BSp.nat_ne_sym(6n+tmp_base, 2n+tmp_base, Bp.BirP.lt_ne(2n+tmp_base, 6n+tmp_base, BSp.nat_lt_plus(3n, 2n+tmp_base))))))))
  BSp.encode_decode_bit_step.join(~on_call, labs, tmp_base, p, rest, regs, regs1, regs2, regs3, regs_b, mem,
    next_byte, k_next, e1, e2, e3, e4, e5, e6, e7, e8, e9, hrag_b, h6_b,
    BSp.encode_decode_bit_tail(~on_call, labs, hl_unit, tmp_base, p, rest, regs_b, mem, fs1, next_byte, k_w, k_next,
      hfs1_b, h4_b, hk_b, hadd_k, r_fs2))

def BSp.encode_decode_bit_step.on_br(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +tmp_base: Nat, +p: Nat, +bit: Bool, +rest: Word(p),
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +fs1: Word(64n), +bv: Word(64n), +tv: Word(64n),
  +cur_byte: Word(64n), +k_w: Word(64n), +k_next: Word(64n), +next_byte: Word(64n),
  +hadd_k: {Word.add(64n, k_w, Lo.Lower.w64(1)) == k_next : Word(64n)},
  +hnb_eq: {BSp.if_w64(bit, Word.or(64n, cur_byte, Sm.Sem.shl_n(Sm.Sem.shift_amt(k_w), Lo.Lower.w64(1))), cur_byte) == next_byte : Word(64n)},
  +e1: BSp.ExecTo(~on_call, Lo.Lower.emit_check_tup(3n+tmp_base), regs, mem, Sm.Bir.Step.cont{regs, mem}),
  +e2: BSp.ExecTo(~on_call, Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 8}, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())), regs, mem, Sm.Bir.Step.cont{regs, mem}),
  +e3: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 16}}, regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 2n+tmp_base, fs1), mem}),
  +e4: BSp.ExecTo(~on_call, Lo.Lower.emit_check_tup(2n+tmp_base), Sm.Sem.reg_set(regs, 2n+tmp_base, fs1), mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 2n+tmp_base, fs1), mem}),
  +e5: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{7n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, Sm.Sem.reg_set(regs, 2n+tmp_base, fs1), mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 2n+tmp_base, fs1), 7n+tmp_base, bv), mem}),
  +e6: BSp.ExecTo(~on_call, Lo.Lower.emit_check_tup(7n+tmp_base), Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 2n+tmp_base, fs1), 7n+tmp_base, bv), mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 2n+tmp_base, fs1), 7n+tmp_base, bv), mem}),
  +e7: BSp.ExecTo(~on_call, Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())), Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 2n+tmp_base, fs1), 7n+tmp_base, bv), mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 2n+tmp_base, fs1), 7n+tmp_base, bv), mem}),
  +e8: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 8}}, Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 2n+tmp_base, fs1), 7n+tmp_base, bv), mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 2n+tmp_base, fs1), 7n+tmp_base, bv), 1n+tmp_base, tv), mem}),
  +hk_pre: {Sm.Sem.reg_get(Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 2n+tmp_base, fs1), 7n+tmp_base, bv), 1n+tmp_base, tv), 5n+tmp_base) == k_w : Word(64n)},
  +r_fs2: LP.LP.ValRel(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(fs1, 16)),
            Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, rest), Bk.Term.Lab{Pg.Program.name.unit()}}),
  r_br: LP.LP.Exists2(List<&2, Word(64n)>, regs_b =>
    LP.LP.And2(BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.true())},
        Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
          Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}, Ir.Bir.Expr.get{5n+tmp_base}}}},
        Ir.Bir.Stmt.if{Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.false())},
          Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.halt{2}}},
      Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 2n+tmp_base, fs1), 7n+tmp_base, bv), 1n+tmp_base, tv), mem, Sm.Bir.Step.cont{regs_b, mem}),
    LP.LP.And2({Sm.Sem.reg_get(regs_b, 4n+tmp_base) == BSp.if_w64(bit, Word.or(64n, cur_byte, Sm.Sem.shl_n(Sm.Sem.shift_amt(k_w), Lo.Lower.w64(1))), cur_byte) : Word(64n)},
               BSp.RegsAgreeBelow(regs_b, Sm.Sem.reg_set(
                 Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 2n+tmp_base, fs1), 7n+tmp_base, bv), 1n+tmp_base, tv),
                 4n+tmp_base, BSp.if_w64(bit, Word.or(64n, cur_byte, Sm.Sem.shl_n(Sm.Sem.shift_amt(k_w), Lo.Lower.w64(1))), cur_byte)), 9n+tmp_base))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.ExecTo(~on_call, BSp.encode_decode_bit_body_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 4n+tmp_base) == next_byte : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 5n+tmp_base) == k_next : Word(64n)},
               LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, 3n+tmp_base), Pg.Program.word(p, rest)))))))):
  (+regs_b, (e9, (h4_raw, hag_b))) = r_br
  BSp.encode_decode_bit_step.on_br2(~on_call, labs, hl_unit, tmp_base, p, bit, rest, regs, regs_b, mem,
    fs1, bv, tv, cur_byte, k_w, k_next, next_byte, hadd_k, hnb_eq, e1, e2, e3, e4, e5, e6, e7, e8, hk_pre, r_fs2,
    e9, h4_raw, hag_b)

def BSp.encode_decode_bit_step.go(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +hl_false: {Lo.Lower.lookup_name(labs, Pg.Program.name.false()) == Some{Lo.Lower.lab.false()} : Maybe<&2, U32>},
  +hl_true: {Lo.Lower.lookup_name(labs, Pg.Program.name.true()) == Some{Lo.Lower.lab.true()} : Maybe<&2, U32>},
  +hl_wcon: {Lo.Lower.lookup_name(labs, Pg.Program.name.wcon()) == Some{Lo.Lower.lab.wcon()} : Maybe<&2, U32>},
  +tmp_base: Nat, +p: Nat, +bit: Bool, +rest: Word(p),
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +cur_byte: Word(64n), +k_w: Word(64n), +k_next: Word(64n), +next_byte: Word(64n),
  +hbyte: {Sm.Sem.reg_get(regs, 4n+tmp_base) == cur_byte : Word(64n)},
  +hk: {Sm.Sem.reg_get(regs, 5n+tmp_base) == k_w : Word(64n)},
  +hadd_k: {Word.add(64n, k_w, Lo.Lower.w64(1)) == k_next : Word(64n)},
  +hnb_eq: {BSp.if_w64(bit, Word.or(64n, cur_byte, Sm.Sem.shl_n(Sm.Sem.shift_amt(k_w), Lo.Lower.w64(1))), cur_byte) == next_byte : Word(64n)},
  +hrel: LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs, 3n+tmp_base), Pg.Program.word(1n+p, WCon{bit, rest})),
  +r_wcon: LP.LP.ValRel(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, 3n+tmp_base), 8)), Bk.Term.Lab{Pg.Program.name.wcon()}),
  +r_fs1: LP.LP.ValRel(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, 3n+tmp_base), 16)),
            Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bit(bit), Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, rest), Bk.Term.Lab{Pg.Program.name.unit()}}}),
  +r_fs2: LP.LP.ValRel(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, 3n+tmp_base), 16)), 16)),
            Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, rest), Bk.Term.Lab{Pg.Program.name.unit()}}),
  +r_bit_tup: LP.LP.ValRel(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, 3n+tmp_base), 16)), 8)),
               Bk.Term.Tup{Bk.Quan.Q1{}, BSp.bit_lab(bit), Bk.Term.Lab{Pg.Program.name.unit()}})
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.ExecTo(~on_call, BSp.encode_decode_bit_body_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 4n+tmp_base) == next_byte : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 5n+tmp_base) == k_next : Word(64n)},
               LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, 3n+tmp_base), Pg.Program.word(p, rest)))))))):
  (_, (_, (_, (_, (_, (r_tag, r_bit_u)))))) = r_bit_tup
  +wv = Sm.Sem.reg_get(regs, 3n+tmp_base)
  +fs1 = Sm.Sem.load64(mem, Sm.Sem.addr32(wv, 16))
  +bv = Sm.Sem.load64(mem, Sm.Sem.addr32(fs1, 8))
  +tv = Sm.Sem.load64(mem, Sm.Sem.addr32(bv, 8))
  +regs1 = Sm.Sem.reg_set(regs, 2n+tmp_base, fs1)
  +regs2 = Sm.Sem.reg_set(regs1, 7n+tmp_base, bv)
  +regs3 = Sm.Sem.reg_set(regs2, 1n+tmp_base, tv)
  +e1 = BSp.exec_check_tup_ok(~on_call, labs, 3n+tmp_base, regs, mem, Bk.Term.Lab{Pg.Program.name.wcon()},
    Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bit(bit), Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, rest), Bk.Term.Lab{Pg.Program.name.unit()}}}, hrel)
  +hwcon = BSp.val_rel_lab_eq(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(wv, 8)), Pg.Program.name.wcon(), Lo.Lower.lab.wcon(), hl_wcon, r_wcon)
  +e2 = BSp.exec_expect_eq_ok(~on_call, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 8}, Lo.Lower.imm_lab(Lo.Lower.lab.wcon()), regs, mem, hwcon)
  +e3 = BSp.exec_to_set(~on_call, 2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 16}, regs, mem)
  +hfs1_1 = Bp.BirP.reg_get_set_same(regs, 2n+tmp_base, fs1)
  +e4 = BSp.exec_check_tup_ok(~on_call, labs, 2n+tmp_base, regs1, mem, Pg.Program.bit(bit),
    Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, rest), Bk.Term.Lab{Pg.Program.name.unit()}},
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs1, 2n+tmp_base), fs1, hfs1_1) :
      LP.LP.ValRel(labs, mem, _, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bit(bit), Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, rest), Bk.Term.Lab{Pg.Program.name.unit()}}}); r_fs1))
  +e5 = {(%Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 8)), Sm.Sem.reg_get(regs1, 2n+tmp_base), fs1, hfs1_1) :
    BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{7n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, regs1, mem,
      Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, 7n+tmp_base, _), mem});
    BSp.exec_to_set(~on_call, 7n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}, regs1, mem)) :
    BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{7n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, regs1, mem, Sm.Bir.Step.cont{regs2, mem})}
  +hbv_2 = Bp.BirP.reg_get_set_same(regs1, 7n+tmp_base, bv)
  +e6 = BSp.exec_check_tup_ok(~on_call, labs, 7n+tmp_base, regs2, mem, BSp.bit_lab(bit), Bk.Term.Lab{Pg.Program.name.unit()},
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs2, 7n+tmp_base), bv, hbv_2) :
      LP.LP.ValRel(labs, mem, _, Bk.Term.Tup{Bk.Quan.Q1{}, BSp.bit_lab(bit), Bk.Term.Lab{Pg.Program.name.unit()}}); r_bit_tup))
  +hbu = BSp.val_rel_lab_eq(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(bv, 16)), Pg.Program.name.unit(), Lo.Lower.lab.unit(), hl_unit, r_bit_u)
  +hbu2 = Equal.trans(Word(64n), Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 16)),
    Sm.Sem.load64(mem, Sm.Sem.addr32(bv, 16)), Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.unit()), Vl.Val.tag.lab()),
    Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 16)), Sm.Sem.reg_get(regs2, 7n+tmp_base), bv, hbv_2), hbu)
  +e7 = BSp.exec_expect_eq_ok(~on_call, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), regs2, mem, hbu2)
  +e8 = {(%Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 8)), Sm.Sem.reg_get(regs2, 7n+tmp_base), bv, hbv_2) :
    BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 8}}, regs2, mem,
      Sm.Bir.Step.cont{Sm.Sem.reg_set(regs2, 1n+tmp_base, _), mem});
    BSp.exec_to_set(~on_call, 1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 8}, regs2, mem)) :
    BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 8}}, regs2, mem, Sm.Bir.Step.cont{regs3, mem})}
  +htv_3 = Bp.BirP.reg_get_set_same(regs2, 1n+tmp_base, tv)
  +r_tag3 = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs3, 1n+tmp_base), tv, htv_3) : LP.LP.ValRel(labs, mem, _, BSp.bit_lab(bit)); r_tag) :
    LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs3, 1n+tmp_base), BSp.bit_lab(bit))}
  +hbyte3 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, 4n+tmp_base), Sm.Sem.reg_get(regs2, 4n+tmp_base), cur_byte,
    Bp.BirP.reg_get_set_other(regs2, 1n+tmp_base, 4n+tmp_base, tv)(BSp.nat_ne_sym(4n+tmp_base, 1n+tmp_base, Bp.BirP.lt_ne(1n+tmp_base, 4n+tmp_base, BSp.nat_lt_plus(2n, 1n+tmp_base)))),
    Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 4n+tmp_base), Sm.Sem.reg_get(regs1, 4n+tmp_base), cur_byte,
      Bp.BirP.reg_get_set_other(regs1, 7n+tmp_base, 4n+tmp_base, bv)(Bp.BirP.lt_ne(4n+tmp_base, 7n+tmp_base, BSp.nat_lt_plus(2n, 4n+tmp_base))),
      Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, 4n+tmp_base), Sm.Sem.reg_get(regs, 4n+tmp_base), cur_byte,
        Bp.BirP.reg_get_set_other(regs, 2n+tmp_base, 4n+tmp_base, fs1)(BSp.nat_ne_sym(4n+tmp_base, 2n+tmp_base, Bp.BirP.lt_ne(2n+tmp_base, 4n+tmp_base, BSp.nat_lt_plus(1n, 2n+tmp_base)))),
        hbyte)))
  +hk3 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, 5n+tmp_base), Sm.Sem.reg_get(regs2, 5n+tmp_base), k_w,
    Bp.BirP.reg_get_set_other(regs2, 1n+tmp_base, 5n+tmp_base, tv)(BSp.nat_ne_sym(5n+tmp_base, 1n+tmp_base, Bp.BirP.lt_ne(1n+tmp_base, 5n+tmp_base, BSp.nat_lt_plus(3n, 1n+tmp_base)))),
    Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 5n+tmp_base), Sm.Sem.reg_get(regs1, 5n+tmp_base), k_w,
      Bp.BirP.reg_get_set_other(regs1, 7n+tmp_base, 5n+tmp_base, bv)(Bp.BirP.lt_ne(5n+tmp_base, 7n+tmp_base, BSp.nat_lt_plus(1n, 5n+tmp_base))),
      Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, 5n+tmp_base), Sm.Sem.reg_get(regs, 5n+tmp_base), k_w,
        Bp.BirP.reg_get_set_other(regs, 2n+tmp_base, 5n+tmp_base, fs1)(BSp.nat_ne_sym(5n+tmp_base, 2n+tmp_base, Bp.BirP.lt_ne(2n+tmp_base, 5n+tmp_base, BSp.nat_lt_plus(2n, 2n+tmp_base)))),
        hk)))
  BSp.encode_decode_bit_step.on_br(~on_call, labs, hl_unit, tmp_base, p, bit, rest, regs, mem, fs1, bv, tv,
    cur_byte, k_w, k_next, next_byte, hadd_k, hnb_eq, e1, e2, e3, e4, e5, e6, e7, e8, hk3, r_fs2,
    BSp.encode_decode_bit_branch(~on_call, labs, hl_false, hl_true, tmp_base, regs3, mem, cur_byte, k_w, bit, hbyte3, hk3, r_tag3))

def BSp.encode_decode_bit_step.unpack(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +hl_false: {Lo.Lower.lookup_name(labs, Pg.Program.name.false()) == Some{Lo.Lower.lab.false()} : Maybe<&2, U32>},
  +hl_true: {Lo.Lower.lookup_name(labs, Pg.Program.name.true()) == Some{Lo.Lower.lab.true()} : Maybe<&2, U32>},
  +hl_wcon: {Lo.Lower.lookup_name(labs, Pg.Program.name.wcon()) == Some{Lo.Lower.lab.wcon()} : Maybe<&2, U32>},
  +tmp_base: Nat, +p: Nat, +bit: Bool, +rest: Word(p),
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +cur_byte: Word(64n), +k_w: Word(64n), +k_next: Word(64n), +next_byte: Word(64n),
  +hbyte: {Sm.Sem.reg_get(regs, 4n+tmp_base) == cur_byte : Word(64n)},
  +hk: {Sm.Sem.reg_get(regs, 5n+tmp_base) == k_w : Word(64n)},
  +hadd_k: {Word.add(64n, k_w, Lo.Lower.w64(1)) == k_next : Word(64n)},
  +hnb_eq: {BSp.if_w64(bit, Word.or(64n, cur_byte, Sm.Sem.shl_n(Sm.Sem.shift_amt(k_w), Lo.Lower.w64(1))), cur_byte) == next_byte : Word(64n)},
  +hrel: LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs, 3n+tmp_base), Pg.Program.word(1n+p, WCon{bit, rest})),
  +r_wcon: LP.LP.ValRel(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, 3n+tmp_base), 8)), Bk.Term.Lab{Pg.Program.name.wcon()}),
  +r_fs1: LP.LP.ValRel(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, 3n+tmp_base), 16)),
            Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bit(bit), Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, rest), Bk.Term.Lab{Pg.Program.name.unit()}}})
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.ExecTo(~on_call, BSp.encode_decode_bit_body_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 4n+tmp_base) == next_byte : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 5n+tmp_base) == k_next : Word(64n)},
               LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, 3n+tmp_base), Pg.Program.word(p, rest)))))))):
  (_, (_, (_, (_, (_, (r_bit_raw, r_fs2)))))) = r_fs1
  BSp.encode_decode_bit_step.go(~on_call, labs, hl_unit, hl_false, hl_true, hl_wcon, tmp_base, p, bit, rest,
    regs, mem, cur_byte, k_w, k_next, next_byte, hbyte, hk, hadd_k, hnb_eq, hrel, r_wcon, r_fs1, r_fs2,
    BSp.bit_rel_to_tup(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, 3n+tmp_base), 16)), 8)), bit, r_bit_raw))

def BSp.encode_decode_bit_step(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +hl_false: {Lo.Lower.lookup_name(labs, Pg.Program.name.false()) == Some{Lo.Lower.lab.false()} : Maybe<&2, U32>},
  +hl_true: {Lo.Lower.lookup_name(labs, Pg.Program.name.true()) == Some{Lo.Lower.lab.true()} : Maybe<&2, U32>},
  +hl_wcon: {Lo.Lower.lookup_name(labs, Pg.Program.name.wcon()) == Some{Lo.Lower.lab.wcon()} : Maybe<&2, U32>},
  +tmp_base: Nat, +p: Nat, +bit: Bool, +rest: Word(p),
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +cur_byte: Word(64n), +k_w: Word(64n), +k_next: Word(64n), +next_byte: Word(64n),
  +hbyte: {Sm.Sem.reg_get(regs, 4n+tmp_base) == cur_byte : Word(64n)},
  +hk: {Sm.Sem.reg_get(regs, 5n+tmp_base) == k_w : Word(64n)},
  +hadd_k: {Word.add(64n, k_w, Lo.Lower.w64(1)) == k_next : Word(64n)},
  +hnb_eq: {BSp.if_w64(bit, Word.or(64n, cur_byte, Sm.Sem.shl_n(Sm.Sem.shift_amt(k_w), Lo.Lower.w64(1))), cur_byte) == next_byte : Word(64n)},
  +hrel: LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs, 3n+tmp_base), Pg.Program.word(1n+p, WCon{bit, rest}))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.ExecTo(~on_call, BSp.encode_decode_bit_body_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 4n+tmp_base) == next_byte : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 5n+tmp_base) == k_next : Word(64n)},
               LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, 3n+tmp_base), Pg.Program.word(p, rest)))))))):
  (_, (_, (_, (_, (_, (r_wcon, r_fs1)))))) = hrel
  BSp.encode_decode_bit_step.unpack(~on_call, labs, hl_unit, hl_false, hl_true, hl_wcon, tmp_base, p, bit, rest,
    regs, mem, cur_byte, k_w, k_next, next_byte, hbyte, hk, hadd_k, hnb_eq, hrel, r_wcon, r_fs1)

# `while (bit_k_r <u 8)` induction over `BSp.EncodeBitPlan`!
def BSp.encode_decode_word_while.join(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +tmp_base: Nat, +b_final: Word(8n),
  +regs: List<&2, Word(64n)>, +regs1: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hcond: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}}, regs, mem)) == True{} : Bool},
  +e_body: BSp.ExecTo(~on_call, BSp.encode_decode_bit_body_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs1, mem}),
  +hrag1: BSp.RegsAgreeBelow(regs1, regs, 1n+tmp_base),
  +h6_1: {Sm.Sem.reg_get(regs1, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
  r_rest: LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
        BSp.encode_decode_bit_body_stmt(tmp_base)}, regs1, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs_f, regs1, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs1, 6n+tmp_base) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 4n+tmp_base) == Sd.Word.cat(8n, 56n, b_final, Word.zero(56n)) : Word(64n)},
               LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, 3n+tmp_base), Pg.Program.word(0n, WNil{})))))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
        BSp.encode_decode_bit_body_stmt(tmp_base)}, regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 4n+tmp_base) == Sd.Word.cat(8n, 56n, b_final, Word.zero(56n)) : Word(64n)},
               LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, 3n+tmp_base), Pg.Program.word(0n, WNil{}))))))):
  (+regs_f, (e_wh1, (hrag_f, (h6_f, (h4_f, r_wf))))) = r_rest
  (regs_f, (BSp.exec_to_while_step(~on_call,
    Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
    BSp.encode_decode_bit_body_stmt(tmp_base), regs, mem, regs1, mem, Sm.Bir.Step.cont{regs_f, mem},
    hcond, {==}, e_body, e_wh1),
    (BSp.regs_agree_below_trans(regs_f, regs1, regs, 1n+tmp_base, hrag_f, hrag1),
    (Equal.trans(Word(64n), Sm.Sem.reg_get(regs_f, 6n+tmp_base), Sm.Sem.reg_get(regs1, 6n+tmp_base), Sm.Sem.reg_get(regs, 6n+tmp_base), h6_f, h6_1),
    (h4_f, r_wf)))))

def BSp.encode_decode_word_while.on_step(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +tmp_base: Nat, +p: Nat, +rest: Word(p), +b_final: Word(8n),
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hcond: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}}, regs, mem)) == True{} : Bool},
  +next_byte: Word(64n), +k_next: Word(64n),
  r_step: LP.LP.Exists2(List<&2, Word(64n)>, regs1 =>
    LP.LP.And2(BSp.ExecTo(~on_call, BSp.encode_decode_bit_body_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs1, mem}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs1, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs1, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs1, 4n+tmp_base) == next_byte : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs1, 5n+tmp_base) == k_next : Word(64n)},
               LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs1, 3n+tmp_base), Pg.Program.word(p, rest)))))))),
  k_rest: @+regs1: List<&2, Word(64n)> ->
    {Sm.Sem.reg_get(regs1, 4n+tmp_base) == next_byte : Word(64n)} ->
    {Sm.Sem.reg_get(regs1, 5n+tmp_base) == k_next : Word(64n)} ->
    LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs1, 3n+tmp_base), Pg.Program.word(p, rest)) ->
    LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
      LP.LP.And2(BSp.ExecTo(~on_call,
        Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
          BSp.encode_decode_bit_body_stmt(tmp_base)}, regs1, mem, Sm.Bir.Step.cont{regs_f, mem}),
      LP.LP.And2(BSp.RegsAgreeBelow(regs_f, regs1, 1n+tmp_base),
      LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs1, 6n+tmp_base) : Word(64n)},
      LP.LP.And2({Sm.Sem.reg_get(regs_f, 4n+tmp_base) == Sd.Word.cat(8n, 56n, b_final, Word.zero(56n)) : Word(64n)},
                 LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, 3n+tmp_base), Pg.Program.word(0n, WNil{})))))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
        BSp.encode_decode_bit_body_stmt(tmp_base)}, regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 4n+tmp_base) == Sd.Word.cat(8n, 56n, b_final, Word.zero(56n)) : Word(64n)},
               LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, 3n+tmp_base), Pg.Program.word(0n, WNil{}))))))):
  (+regs1, (e_body, (hrag1, (h6_1, (h4_1, (h5_1, r_w1)))))) = r_step
  BSp.encode_decode_word_while.join(~on_call, labs, tmp_base, b_final, regs, regs1, mem, hcond, e_body, hrag1, h6_1,
    k_rest(regs1, h4_1, h5_1, r_w1))

def BSp.encode_decode_word_while(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +hl_false: {Lo.Lower.lookup_name(labs, Pg.Program.name.false()) == Some{Lo.Lower.lab.false()} : Maybe<&2, U32>},
  +hl_true: {Lo.Lower.lookup_name(labs, Pg.Program.name.true()) == Some{Lo.Lower.lab.true()} : Maybe<&2, U32>},
  +hl_wcon: {Lo.Lower.lookup_name(labs, Pg.Program.name.wcon()) == Some{Lo.Lower.lab.wcon()} : Maybe<&2, U32>},
  +tmp_base: Nat, rem: Nat, w: Word(rem), +b_final: Word(8n),
  +k_w: Word(64n), +cur_byte: Word(64n),
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hbyte: {Sm.Sem.reg_get(regs, 4n+tmp_base) == cur_byte : Word(64n)},
  +hk: {Sm.Sem.reg_get(regs, 5n+tmp_base) == k_w : Word(64n)},
  hrel: LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs, 3n+tmp_base), Pg.Program.word(rem, w)),
  plan: BSp.EncodeBitPlan(rem, k_w, cur_byte, w, b_final)
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
        BSp.encode_decode_bit_body_stmt(tmp_base)}, regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 4n+tmp_base) == Sd.Word.cat(8n, 56n, b_final, Word.zero(56n)) : Word(64n)},
               LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, 3n+tmp_base), Pg.Program.word(0n, WNil{}))))))):
  match rem w:
    case 0n WNil{}:
      (hlt_f, hbyte_eq) = plan
      +hcond = Equal.trans(Bool, Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, Sm.Sem.reg_get(regs, 5n+tmp_base), Lo.Lower.w64(8))))),
        Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, k_w, Lo.Lower.w64(8))))), False{},
        Equal.cong(Word(64n), Bool, u => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, u, Lo.Lower.w64(8))))),
          Sm.Sem.reg_get(regs, 5n+tmp_base), k_w, hk),
        Equal.cong(Bool, Bool, c => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(c)), Cmp.is_lt(Word.cmp(64n, k_w, Lo.Lower.w64(8))), False{}, hlt_f))
      (regs, (BSp.exec_to_while_done(~on_call,
        Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
        BSp.encode_decode_bit_body_stmt(tmp_base), regs, mem, hcond),
        (BSp.regs_agree_below_refl(regs, 1n+tmp_base),
        ({==}, (Equal.trans(Word(64n), Sm.Sem.reg_get(regs, 4n+tmp_base), cur_byte, Sd.Word.cat(8n, 56n, b_final, Word.zero(56n)), hbyte, hbyte_eq),
                hrel)))))
    case 1n+(+p) WCon{+bit, +rest}:
      (+k_next, (+next_byte, (hlt_t, (hadd_k, (hnb_eq, plan_rest))))) = plan
      +hcond = Equal.trans(Bool, Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, Sm.Sem.reg_get(regs, 5n+tmp_base), Lo.Lower.w64(8))))),
        Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, k_w, Lo.Lower.w64(8))))), True{},
        Equal.cong(Word(64n), Bool, u => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, u, Lo.Lower.w64(8))))),
          Sm.Sem.reg_get(regs, 5n+tmp_base), k_w, hk),
        Equal.cong(Bool, Bool, c => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(c)), Cmp.is_lt(Word.cmp(64n, k_w, Lo.Lower.w64(8))), True{}, hlt_t))
      BSp.encode_decode_word_while.on_step(~on_call, labs, tmp_base, p, rest, b_final, regs, mem, hcond, next_byte, k_next,
        BSp.encode_decode_bit_step(~on_call, labs, hl_unit, hl_false, hl_true, hl_wcon, tmp_base, p, bit, rest,
          regs, mem, cur_byte, k_w, k_next, next_byte, hbyte, hk, hadd_k, hnb_eq, hrel),
        +regs1 => hb1 => hk1 => hr1 =>
          BSp.encode_decode_word_while(~on_call, labs, hl_unit, hl_false, hl_true, hl_wcon, tmp_base, p, rest, b_final,
            k_next, next_byte, regs1, mem, hb1, hk1, hr1, plan_rest))

# Full `decode_word` soundness!
def BSp.encode_decode_word_sound.fin2(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +hl_wnil: {Lo.Lower.lookup_name(labs, Pg.Program.name.wnil()) == Some{Lo.Lower.lab.wnil()} : Maybe<&2, U32>},
  +tmp_base: Nat, +b: Word(8n),
  +regs: List<&2, Word(64n)>, +regs_f: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  e_init1: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}, regs, mem,
    Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 4n+tmp_base, Word.zero(64n)), mem}),
  e_init2: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}},
    Sm.Sem.reg_set(regs, 4n+tmp_base, Word.zero(64n)), mem,
    Sm.Bir.Step.cont{Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 4n+tmp_base, Word.zero(64n)), 5n+tmp_base, Word.zero(64n)), mem}),
  e_wh: BSp.ExecTo(~on_call,
    Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
      BSp.encode_decode_bit_body_stmt(tmp_base)},
    Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 4n+tmp_base, Word.zero(64n)), 5n+tmp_base, Word.zero(64n)), mem, Sm.Bir.Step.cont{regs_f, mem}),
  hrag_f: BSp.RegsAgreeBelow(regs_f, Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 4n+tmp_base, Word.zero(64n)), 5n+tmp_base, Word.zero(64n)), 1n+tmp_base),
  h6_f: {Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 4n+tmp_base, Word.zero(64n)), 5n+tmp_base, Word.zero(64n)), 6n+tmp_base) : Word(64n)},
  h4_f: {Sm.Sem.reg_get(regs_f, 4n+tmp_base) == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)},
  +r_wnil: LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, 3n+tmp_base), Pg.Program.word(0n, WNil{}))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_out =>
    LP.LP.And2(BSp.ExecTo(~on_call, BSp.encode_decode_word_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs_out, mem}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs_out, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_out, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
               {Sm.Sem.reg_get(regs_out, 4n+tmp_base) == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)})))):
  (_, (_, (_, (_, (_, (r_wn_tag, r_wn_u)))))) = r_wnil
  +regs1 = Sm.Sem.reg_set(regs, 4n+tmp_base, Word.zero(64n))
  +regs2 = Sm.Sem.reg_set(regs1, 5n+tmp_base, Word.zero(64n))
  +e_chk = BSp.exec_check_tup_ok(~on_call, labs, 3n+tmp_base, regs_f, mem, Bk.Term.Lab{Pg.Program.name.wnil()}, Bk.Term.Lab{Pg.Program.name.unit()}, r_wnil)
  +hwn = BSp.val_rel_lab_eq(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs_f, 3n+tmp_base), 8)), Pg.Program.name.wnil(), Lo.Lower.lab.wnil(), hl_wnil, r_wn_tag)
  +hwu = BSp.val_rel_lab_eq(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs_f, 3n+tmp_base), 16)), Pg.Program.name.unit(), Lo.Lower.lab.unit(), hl_unit, r_wn_u)
  +e_exp1 = BSp.exec_expect_eq_ok(~on_call, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 8}, Lo.Lower.imm_lab(Lo.Lower.lab.wnil()), regs_f, mem, hwn)
  +e_exp2 = BSp.exec_expect_eq_ok(~on_call, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), regs_f, mem, hwu)
  +s_wh = {Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}}, BSp.encode_decode_bit_body_stmt(tmp_base)} : Ir.Bir.Stmt}
  +s_end = Ir.Bir.do([
    Lo.Lower.emit_check_tup(3n+tmp_base),
    Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 8}, Lo.Lower.imm_lab(Lo.Lower.lab.wnil())),
    Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()))
  ])
  +e_end = BSp.exec_to_seq(~on_call, Lo.Lower.emit_check_tup(3n+tmp_base),
    Ir.Bir.Stmt.seq{Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 8}, Lo.Lower.imm_lab(Lo.Lower.lab.wnil())),
      Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()))},
    regs_f, mem, regs_f, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e_chk,
    BSp.exec_to_seq(~on_call, Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 8}, Lo.Lower.imm_lab(Lo.Lower.lab.wnil())),
      Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
      regs_f, mem, regs_f, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e_exp1, e_exp2))
  +e_all = BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}},
    Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}, Ir.Bir.Stmt.seq{s_wh, s_end}},
    regs, mem, regs1, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e_init1,
    BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}, Ir.Bir.Stmt.seq{s_wh, s_end},
      regs1, mem, regs2, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e_init2,
      BSp.exec_to_seq(~on_call, s_wh, s_end, regs2, mem, regs_f, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e_wh, e_end)))
  +hrag = BSp.regs_agree_below_trans(regs_f, regs2, regs, 1n+tmp_base, hrag_f,
    BSp.regs_agree_below_trans(regs2, regs1, regs, 1n+tmp_base,
      BSp.regs_agree_below_set_above(regs1, 5n+tmp_base, Word.zero(64n), 1n+tmp_base, BSp.nat_lt_plus(4n, 1n+tmp_base)),
      BSp.regs_agree_below_set_above(regs, 4n+tmp_base, Word.zero(64n), 1n+tmp_base, BSp.nat_lt_plus(3n, 1n+tmp_base))))
  +h6 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs_f, 6n+tmp_base), Sm.Sem.reg_get(regs2, 6n+tmp_base), Sm.Sem.reg_get(regs, 6n+tmp_base), h6_f,
    Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 6n+tmp_base), Sm.Sem.reg_get(regs1, 6n+tmp_base), Sm.Sem.reg_get(regs, 6n+tmp_base),
      Bp.BirP.reg_get_set_other(regs1, 5n+tmp_base, 6n+tmp_base, Word.zero(64n))(BSp.nat_ne_sym(6n+tmp_base, 5n+tmp_base, Bp.BirP.lt_ne(5n+tmp_base, 6n+tmp_base, Bp.BirP.lt_succ_self(5n+tmp_base)))),
      Bp.BirP.reg_get_set_other(regs, 4n+tmp_base, 6n+tmp_base, Word.zero(64n))(BSp.nat_ne_sym(6n+tmp_base, 4n+tmp_base, Bp.BirP.lt_ne(4n+tmp_base, 6n+tmp_base, BSp.nat_lt_plus(1n, 4n+tmp_base))))))
  (regs_f, (e_all, (hrag, (h6, h4_f))))

def BSp.encode_decode_word_sound.fin(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +hl_wnil: {Lo.Lower.lookup_name(labs, Pg.Program.name.wnil()) == Some{Lo.Lower.lab.wnil()} : Maybe<&2, U32>},
  +tmp_base: Nat, +b: Word(8n),
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  e_init1: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}, regs, mem,
    Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 4n+tmp_base, Word.zero(64n)), mem}),
  e_init2: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}},
    Sm.Sem.reg_set(regs, 4n+tmp_base, Word.zero(64n)), mem,
    Sm.Bir.Step.cont{Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 4n+tmp_base, Word.zero(64n)), 5n+tmp_base, Word.zero(64n)), mem}),
  r_wh: LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
        BSp.encode_decode_bit_body_stmt(tmp_base)},
      Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 4n+tmp_base, Word.zero(64n)), 5n+tmp_base, Word.zero(64n)), mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs_f, Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 4n+tmp_base, Word.zero(64n)), 5n+tmp_base, Word.zero(64n)), 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 4n+tmp_base, Word.zero(64n)), 5n+tmp_base, Word.zero(64n)), 6n+tmp_base) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 4n+tmp_base) == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)},
               LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, 3n+tmp_base), Pg.Program.word(0n, WNil{})))))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.ExecTo(~on_call, BSp.encode_decode_word_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
               {Sm.Sem.reg_get(regs_f, 4n+tmp_base) == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)})))):
  (+regs_f, (e_wh, (hrag_f, (h6_f, (h4_f, r_wnil))))) = r_wh
  BSp.encode_decode_word_sound.fin2(~on_call, labs, hl_unit, hl_wnil, tmp_base, b, regs, regs_f, mem,
    e_init1, e_init2, e_wh, hrag_f, h6_f, h4_f, r_wnil)

def BSp.encode_decode_word_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +hl_false: {Lo.Lower.lookup_name(labs, Pg.Program.name.false()) == Some{Lo.Lower.lab.false()} : Maybe<&2, U32>},
  +hl_true: {Lo.Lower.lookup_name(labs, Pg.Program.name.true()) == Some{Lo.Lower.lab.true()} : Maybe<&2, U32>},
  +hl_wnil: {Lo.Lower.lookup_name(labs, Pg.Program.name.wnil()) == Some{Lo.Lower.lab.wnil()} : Maybe<&2, U32>},
  +hl_wcon: {Lo.Lower.lookup_name(labs, Pg.Program.name.wcon()) == Some{Lo.Lower.lab.wcon()} : Maybe<&2, U32>},
  +tmp_base: Nat, +b: Word(8n),
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  hrel: LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs, 3n+tmp_base), Pg.Program.word(8n, b))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.ExecTo(~on_call, BSp.encode_decode_word_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
               {Sm.Sem.reg_get(regs_f, 4n+tmp_base) == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)})))):
  +regs1 = Sm.Sem.reg_set(regs, 4n+tmp_base, Word.zero(64n))
  +regs2 = Sm.Sem.reg_set(regs1, 5n+tmp_base, Word.zero(64n))
  +e1 = BSp.exec_to_set(~on_call, 4n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}, regs, mem)
  +e2 = BSp.exec_to_set(~on_call, 5n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}, regs1, mem)
  +hbyte2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 4n+tmp_base), Sm.Sem.reg_get(regs1, 4n+tmp_base), Word.zero(64n),
    Bp.BirP.reg_get_set_other(regs1, 5n+tmp_base, 4n+tmp_base, Word.zero(64n))(Bp.BirP.lt_ne(4n+tmp_base, 5n+tmp_base, Bp.BirP.lt_succ_self(4n+tmp_base))),
    Bp.BirP.reg_get_set_same(regs, 4n+tmp_base, Word.zero(64n)))
  +hk2 = Bp.BirP.reg_get_set_same(regs1, 5n+tmp_base, Word.zero(64n))
  +h3_2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 3n+tmp_base), Sm.Sem.reg_get(regs1, 3n+tmp_base), Sm.Sem.reg_get(regs, 3n+tmp_base),
    Bp.BirP.reg_get_set_other(regs1, 5n+tmp_base, 3n+tmp_base, Word.zero(64n))(Bp.BirP.lt_ne(3n+tmp_base, 5n+tmp_base, BSp.nat_lt_plus(1n, 3n+tmp_base))),
    Bp.BirP.reg_get_set_other(regs, 4n+tmp_base, 3n+tmp_base, Word.zero(64n))(Bp.BirP.lt_ne(3n+tmp_base, 4n+tmp_base, Bp.BirP.lt_succ_self(3n+tmp_base))))
  +r_w2 = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs2, 3n+tmp_base), Sm.Sem.reg_get(regs, 3n+tmp_base), h3_2) :
    LP.LP.ValRel(labs, mem, _, Pg.Program.word(8n, b)); hrel) :
    LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs2, 3n+tmp_base), Pg.Program.word(8n, b))}
  BSp.encode_decode_word_sound.fin(~on_call, labs, hl_unit, hl_wnil, tmp_base, b, regs, mem, e1, e2,
    BSp.encode_decode_word_while(~on_call, labs, hl_unit, hl_false, hl_true, hl_wcon, tmp_base, 8n, b, b,
      Word.zero(64n), Word.zero(64n), regs2, mem, hbyte2, hk2, r_w2, BSp.encode_bit_plan_8(b)))


# --- 3.4c `store_byte`, `write_pass`, and `Lower.emit_encode_bytes` Soundness ---

def BSp.word_or_zero_l(n: Nat, w: Word(n)) -> {Word.or(n, Word.zero(n), w) == w : Word(n)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+p WCon{b, r}:
      Equal.cong(Word(p), Word(1n+p), x => WCon{b, x}, Word.or(p, Word.zero(p), r), r, BSp.word_or_zero_l(p, r))

def BSp.word_or_zero_r(n: Nat, w: Word(n)) -> {Word.or(n, w, Word.zero(n)) == w : Word(n)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+p WCon{+b, +r}:
      %Equal.sym(Bool, Bool.or(b, False{}), b, BSp.bool_or_false_r(b)) :
        {WCon{_, Word.or(p, r, Word.zero(p))} == WCon{b, r} : Word(1n+p)}
      Equal.cong(Word(p), Word(1n+p), x => WCon{b, x}, Word.or(p, r, Word.zero(p)), r, BSp.word_or_zero_r(p, r))

def BSp.low_word_or(n: Nat, +m: Nat, a: Word(Nat.add(n, m)), b: Word(Nat.add(n, m))) ->
  {Sd.Word.low(n, m, Word.or(Nat.add(n, m), a, b))
    == Word.or(n, Sd.Word.low(n, m, a), Sd.Word.low(n, m, b)) : Word(n)}:
  match n a b:
    case 0n _ _: {==}
    case 1n+p WCon{x1, r1} WCon{x2, r2}:
      Equal.cong(Word(p), Word(1n+p), t => WCon{Bool.or(x1, x2), t},
        Sd.Word.low(p, m, Word.or(Nat.add(p, m), r1, r2)),
        Word.or(p, Sd.Word.low(p, m, r1), Sd.Word.low(p, m, r2)),
        BSp.low_word_or(p, m, r1, r2))

def BSp.shl_n_add(a: Nat, +b: Nat, +w: Word(64n)) ->
  {Sm.Sem.shl_n(Nat.add(a, b), w) == Sm.Sem.shl_n(b, Sm.Sem.shl_n(a, w)) : Word(64n)}:
  match a:
    case 0n: {==}
    case 1n+p: BSp.shl_n_add(p, b, Word.shl(64n, w))

def BSp.low32_cat8_56(b: Word(8n)) ->
  {Sd.Word.low(32n, 32n, Sd.Word.cat(8n, 56n, b, Word.zero(56n)))
    == Sd.Word.cat(8n, 24n, b, Sd.Word.cat(8n, 16n, Word.zero(8n), Sd.Word.cat(8n, 8n, Word.zero(8n), Word.zero(8n)))) : Word(32n)}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def BSp.shl8_cat8_56(b: Word(8n)) ->
  {Sm.Sem.shl_n(8n, Sd.Word.cat(8n, 56n, b, Word.zero(56n)))
    == Sd.Word.cat(8n, 56n, Word.zero(8n), Sd.Word.cat(8n, 48n, b, Word.zero(48n))) : Word(64n)}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def BSp.shl8_cat16_48(b: Word(8n)) ->
  {Sm.Sem.shl_n(8n, Sd.Word.cat(8n, 56n, Word.zero(8n), Sd.Word.cat(8n, 48n, b, Word.zero(48n))))
    == Sd.Word.cat(8n, 56n, Word.zero(8n), Sd.Word.cat(8n, 48n, Word.zero(8n), Sd.Word.cat(8n, 40n, b, Word.zero(40n)))) : Word(64n)}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def BSp.shl8_cat24_40(b: Word(8n)) ->
  {Sm.Sem.shl_n(8n, Sd.Word.cat(8n, 56n, Word.zero(8n), Sd.Word.cat(8n, 48n, Word.zero(8n), Sd.Word.cat(8n, 40n, b, Word.zero(40n)))))
    == Sd.Word.cat(8n, 56n, Word.zero(8n), Sd.Word.cat(8n, 48n, Word.zero(8n), Sd.Word.cat(8n, 40n, Word.zero(8n), Sd.Word.cat(8n, 32n, b, Word.zero(32n))))) : Word(64n)}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def BSp.low32_shl8_byte(b: Word(8n)) ->
  {Sd.Word.low(32n, 32n, Sm.Sem.shl_n(8n, Sd.Word.cat(8n, 56n, b, Word.zero(56n))))
    == Sd.Word.cat(8n, 24n, Word.zero(8n), Sd.Word.cat(8n, 16n, b, Sd.Word.cat(8n, 8n, Word.zero(8n), Word.zero(8n)))) : Word(32n)}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def BSp.cat8_assoc_48(b: Word(8n)) ->
  {Sd.Word.cat(8n, 40n, b, Word.zero(40n))
    == Sd.Word.cat(16n, 32n, Sd.Word.cat(8n, 8n, b, Word.zero(8n)), Word.zero(32n)) : Word(48n)}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def BSp.low32_shl16_byte(+b: Word(8n)) ->
  {Sd.Word.low(32n, 32n, Sm.Sem.shl_n(16n, Sd.Word.cat(8n, 56n, b, Word.zero(56n))))
    == Sd.Word.cat(8n, 24n, Word.zero(8n), Sd.Word.cat(8n, 16n, Word.zero(8n), Sd.Word.cat(8n, 8n, b, Word.zero(8n)))) : Word(32n)}:
  +h1 = Equal.trans(Word(64n), Sm.Sem.shl_n(16n, Sd.Word.cat(8n, 56n, b, Word.zero(56n))),
    Sm.Sem.shl_n(8n, Sm.Sem.shl_n(8n, Sd.Word.cat(8n, 56n, b, Word.zero(56n)))),
    Sd.Word.cat(8n, 56n, Word.zero(8n), Sd.Word.cat(8n, 48n, Word.zero(8n), Sd.Word.cat(8n, 40n, b, Word.zero(40n)))),
    BSp.shl_n_add(8n, 8n, Sd.Word.cat(8n, 56n, b, Word.zero(56n))),
    Equal.trans(Word(64n), Sm.Sem.shl_n(8n, Sm.Sem.shl_n(8n, Sd.Word.cat(8n, 56n, b, Word.zero(56n)))),
      Sm.Sem.shl_n(8n, Sd.Word.cat(8n, 56n, Word.zero(8n), Sd.Word.cat(8n, 48n, b, Word.zero(48n)))),
      Sd.Word.cat(8n, 56n, Word.zero(8n), Sd.Word.cat(8n, 48n, Word.zero(8n), Sd.Word.cat(8n, 40n, b, Word.zero(40n)))),
      Equal.cong(Word(64n), Word(64n), x => Sm.Sem.shl_n(8n, x),
        Sm.Sem.shl_n(8n, Sd.Word.cat(8n, 56n, b, Word.zero(56n))),
        Sd.Word.cat(8n, 56n, Word.zero(8n), Sd.Word.cat(8n, 48n, b, Word.zero(48n))), BSp.shl8_cat8_56(b)),
      BSp.shl8_cat16_48(b)))
  Equal.trans(Word(32n), Sd.Word.low(32n, 32n, Sm.Sem.shl_n(16n, Sd.Word.cat(8n, 56n, b, Word.zero(56n)))),
    Sd.Word.low(32n, 32n, Sd.Word.cat(8n, 56n, Word.zero(8n), Sd.Word.cat(8n, 48n, Word.zero(8n), Sd.Word.cat(8n, 40n, b, Word.zero(40n))))),
    Sd.Word.cat(8n, 24n, Word.zero(8n), Sd.Word.cat(8n, 16n, Word.zero(8n), Sd.Word.cat(8n, 8n, b, Word.zero(8n)))),
    Equal.cong(Word(64n), Word(32n), x => Sd.Word.low(32n, 32n, x), Sm.Sem.shl_n(16n, Sd.Word.cat(8n, 56n, b, Word.zero(56n))),
      Sd.Word.cat(8n, 56n, Word.zero(8n), Sd.Word.cat(8n, 48n, Word.zero(8n), Sd.Word.cat(8n, 40n, b, Word.zero(40n)))), h1),
    Equal.cong(Word(16n), Word(32n), x => Sd.Word.cat(8n, 24n, Word.zero(8n), Sd.Word.cat(8n, 16n, Word.zero(8n), x)),
      Sd.Word.low(16n, 32n, Sd.Word.cat(8n, 40n, b, Word.zero(40n))),
      Sd.Word.cat(8n, 8n, b, Word.zero(8n)),
      Equal.trans(Word(16n), Sd.Word.low(16n, 32n, Sd.Word.cat(8n, 40n, b, Word.zero(40n))),
        Sd.Word.low(16n, 32n, Sd.Word.cat(16n, 32n, Sd.Word.cat(8n, 8n, b, Word.zero(8n)), Word.zero(32n))),
        Sd.Word.cat(8n, 8n, b, Word.zero(8n)),
        Equal.cong(Word(48n), Word(16n), x => Sd.Word.low(16n, 32n, x),
          Sd.Word.cat(8n, 40n, b, Word.zero(40n)),
          Sd.Word.cat(16n, 32n, Sd.Word.cat(8n, 8n, b, Word.zero(8n)), Word.zero(32n)),
          BSp.cat8_assoc_48(b)),
        LP.LP.low_cat(16n, 32n, Sd.Word.cat(8n, 8n, b, Word.zero(8n)), Word.zero(32n)))))

def BSp.low32_shl24_byte(+b: Word(8n)) ->
  {Sd.Word.low(32n, 32n, Sm.Sem.shl_n(24n, Sd.Word.cat(8n, 56n, b, Word.zero(56n))))
    == Sd.Word.cat(8n, 24n, Word.zero(8n), Sd.Word.cat(8n, 16n, Word.zero(8n), Sd.Word.cat(8n, 8n, Word.zero(8n), b))) : Word(32n)}:
  +h1 = Equal.trans(Word(64n), Sm.Sem.shl_n(16n, Sd.Word.cat(8n, 56n, b, Word.zero(56n))),
    Sm.Sem.shl_n(8n, Sm.Sem.shl_n(8n, Sd.Word.cat(8n, 56n, b, Word.zero(56n)))),
    Sd.Word.cat(8n, 56n, Word.zero(8n), Sd.Word.cat(8n, 48n, Word.zero(8n), Sd.Word.cat(8n, 40n, b, Word.zero(40n)))),
    BSp.shl_n_add(8n, 8n, Sd.Word.cat(8n, 56n, b, Word.zero(56n))),
    Equal.trans(Word(64n), Sm.Sem.shl_n(8n, Sm.Sem.shl_n(8n, Sd.Word.cat(8n, 56n, b, Word.zero(56n)))),
      Sm.Sem.shl_n(8n, Sd.Word.cat(8n, 56n, Word.zero(8n), Sd.Word.cat(8n, 48n, b, Word.zero(48n)))),
      Sd.Word.cat(8n, 56n, Word.zero(8n), Sd.Word.cat(8n, 48n, Word.zero(8n), Sd.Word.cat(8n, 40n, b, Word.zero(40n)))),
      Equal.cong(Word(64n), Word(64n), x => Sm.Sem.shl_n(8n, x),
        Sm.Sem.shl_n(8n, Sd.Word.cat(8n, 56n, b, Word.zero(56n))),
        Sd.Word.cat(8n, 56n, Word.zero(8n), Sd.Word.cat(8n, 48n, b, Word.zero(48n))), BSp.shl8_cat8_56(b)),
      BSp.shl8_cat16_48(b)))
  +h2 = Equal.trans(Word(64n), Sm.Sem.shl_n(24n, Sd.Word.cat(8n, 56n, b, Word.zero(56n))),
    Sm.Sem.shl_n(8n, Sm.Sem.shl_n(16n, Sd.Word.cat(8n, 56n, b, Word.zero(56n)))),
    Sd.Word.cat(8n, 56n, Word.zero(8n), Sd.Word.cat(8n, 48n, Word.zero(8n), Sd.Word.cat(8n, 40n, Word.zero(8n), Sd.Word.cat(8n, 32n, b, Word.zero(32n))))),
    BSp.shl_n_add(16n, 8n, Sd.Word.cat(8n, 56n, b, Word.zero(56n))),
    Equal.trans(Word(64n), Sm.Sem.shl_n(8n, Sm.Sem.shl_n(16n, Sd.Word.cat(8n, 56n, b, Word.zero(56n)))),
      Sm.Sem.shl_n(8n, Sd.Word.cat(8n, 56n, Word.zero(8n), Sd.Word.cat(8n, 48n, Word.zero(8n), Sd.Word.cat(8n, 40n, b, Word.zero(40n))))),
      Sd.Word.cat(8n, 56n, Word.zero(8n), Sd.Word.cat(8n, 48n, Word.zero(8n), Sd.Word.cat(8n, 40n, Word.zero(8n), Sd.Word.cat(8n, 32n, b, Word.zero(32n))))),
      Equal.cong(Word(64n), Word(64n), x => Sm.Sem.shl_n(8n, x),
        Sm.Sem.shl_n(16n, Sd.Word.cat(8n, 56n, b, Word.zero(56n))),
        Sd.Word.cat(8n, 56n, Word.zero(8n), Sd.Word.cat(8n, 48n, Word.zero(8n), Sd.Word.cat(8n, 40n, b, Word.zero(40n)))), h1),
      BSp.shl8_cat24_40(b)))
  Equal.trans(Word(32n), Sd.Word.low(32n, 32n, Sm.Sem.shl_n(24n, Sd.Word.cat(8n, 56n, b, Word.zero(56n)))),
    Sd.Word.low(32n, 32n, Sd.Word.cat(8n, 56n, Word.zero(8n), Sd.Word.cat(8n, 48n, Word.zero(8n), Sd.Word.cat(8n, 40n, Word.zero(8n), Sd.Word.cat(8n, 32n, b, Word.zero(32n)))))),
    Sd.Word.cat(8n, 24n, Word.zero(8n), Sd.Word.cat(8n, 16n, Word.zero(8n), Sd.Word.cat(8n, 8n, Word.zero(8n), b))),
    Equal.cong(Word(64n), Word(32n), x => Sd.Word.low(32n, 32n, x),
      Sm.Sem.shl_n(24n, Sd.Word.cat(8n, 56n, b, Word.zero(56n))),
      Sd.Word.cat(8n, 56n, Word.zero(8n), Sd.Word.cat(8n, 48n, Word.zero(8n), Sd.Word.cat(8n, 40n, Word.zero(8n), Sd.Word.cat(8n, 32n, b, Word.zero(32n))))), h2),
    Equal.cong(Word(8n), Word(32n), x => Sd.Word.cat(8n, 24n, Word.zero(8n), Sd.Word.cat(8n, 16n, Word.zero(8n), Sd.Word.cat(8n, 8n, Word.zero(8n), x))),
      Sd.Word.low(8n, 32n, Sd.Word.cat(8n, 32n, b, Word.zero(32n))), b,
      LP.LP.low_cat(8n, 32n, b, Word.zero(32n))))

def BSp.pack4(d0: Word(8n), d1: Word(8n), d2: Word(8n), d3: Word(8n)) -> Word(32n):
  Sd.Word.cat(8n, 24n, d0, Sd.Word.cat(8n, 16n, d1, Sd.Word.cat(8n, 8n, d2, d3)))

def BSp.word_or_pack4(+a0: Word(8n), +a1: Word(8n), +a2: Word(8n), +a3: Word(8n),
  +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n)) ->
  {Word.or(32n, BSp.pack4(a0, a1, a2, a3), BSp.pack4(b0, b1, b2, b3))
    == BSp.pack4(Word.or(8n, a0, b0), Word.or(8n, a1, b1), Word.or(8n, a2, b2), Word.or(8n, a3, b3)) : Word(32n)}:
  Equal.trans(Word(32n), Word.or(32n, BSp.pack4(a0, a1, a2, a3), BSp.pack4(b0, b1, b2, b3)),
    Sd.Word.cat(8n, 24n, Word.or(8n, a0, b0), Word.or(24n, Sd.Word.cat(8n, 16n, a1, Sd.Word.cat(8n, 8n, a2, a3)), Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)))),
    BSp.pack4(Word.or(8n, a0, b0), Word.or(8n, a1, b1), Word.or(8n, a2, b2), Word.or(8n, a3, b3)),
    BSp.word_or_cat(8n, 24n, a0, Sd.Word.cat(8n, 16n, a1, Sd.Word.cat(8n, 8n, a2, a3)), b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3))),
    Equal.cong(Word(24n), Word(32n), x => Sd.Word.cat(8n, 24n, Word.or(8n, a0, b0), x),
      Word.or(24n, Sd.Word.cat(8n, 16n, a1, Sd.Word.cat(8n, 8n, a2, a3)), Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3))),
      Sd.Word.cat(8n, 16n, Word.or(8n, a1, b1), Sd.Word.cat(8n, 8n, Word.or(8n, a2, b2), Word.or(8n, a3, b3))),
      Equal.trans(Word(24n), Word.or(24n, Sd.Word.cat(8n, 16n, a1, Sd.Word.cat(8n, 8n, a2, a3)), Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3))),
        Sd.Word.cat(8n, 16n, Word.or(8n, a1, b1), Word.or(16n, Sd.Word.cat(8n, 8n, a2, a3), Sd.Word.cat(8n, 8n, b2, b3))),
        Sd.Word.cat(8n, 16n, Word.or(8n, a1, b1), Sd.Word.cat(8n, 8n, Word.or(8n, a2, b2), Word.or(8n, a3, b3))),
        BSp.word_or_cat(8n, 16n, a1, Sd.Word.cat(8n, 8n, a2, a3), b1, Sd.Word.cat(8n, 8n, b2, b3)),
        Equal.cong(Word(16n), Word(24n), y => Sd.Word.cat(8n, 16n, Word.or(8n, a1, b1), y),
          Word.or(16n, Sd.Word.cat(8n, 8n, a2, a3), Sd.Word.cat(8n, 8n, b2, b3)),
          Sd.Word.cat(8n, 8n, Word.or(8n, a2, b2), Word.or(8n, a3, b3)),
          BSp.word_or_cat(8n, 8n, a2, a3, b2, b3)))))

def BSp.low8_0(b: Word(8n)) -> {Sd.Word.low(8n, 0n, b) == b : Word(8n)}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def BSp.high_cat(n: Nat, +m: Nat, a: Word(n), +b: Word(m)) ->
  {Sd.Word.high(n, m, Sd.Word.cat(n, m, a, b)) == b : Word(m)}:
  match n a:
    case 0n WNil{}: {==}
    case 1n+p WCon{_, r}: BSp.high_cat(p, m, r, b)

def BSp.low_pad(n: Nat, +m: Nat, w: Word(n)) ->
  {Sd.Word.low(n, m, Sd.Word.pad(n, m, w)) == w : Word(n)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+p WCon{x, r}:
      Equal.cong(Word(p), Word(1n+p), t => WCon{x, t}, Sd.Word.low(p, m, Sd.Word.pad(p, m, r)), r, BSp.low_pad(p, m, r))

def BSp.store_le4_pack4(+mem: List<&2, Word(8n)>, +base: Nat,
  +d0: Word(8n), +d1: Word(8n), +d2: Word(8n), +d3: Word(8n)) ->
  {Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3))
    == Sm.Sem.byte_set(Sm.Sem.byte_set(Sm.Sem.byte_set(Sm.Sem.byte_set(mem, base, d0), 1n+base, d1), 2n+base, d2), 3n+base, d3) : List<&2, Word(8n)>}:
  +w3 = BSp.pack4(d0, d1, d2, d3)
  +w2 = Sd.Word.cat(8n, 16n, d1, Sd.Word.cat(8n, 8n, d2, d3))
  +w1 = Sd.Word.cat(8n, 8n, d2, d3)
  +hlo0 = LP.LP.low_cat(8n, 24n, d0, w2)
  +hhi0 = BSp.high_cat(8n, 24n, d0, w2)
  +hlo1 = LP.LP.low_cat(8n, 16n, d1, w1)
  +hhi1 = BSp.high_cat(8n, 16n, d1, w1)
  +hlo2 = LP.LP.low_cat(8n, 8n, d2, d3)
  +hhi2 = BSp.high_cat(8n, 8n, d2, d3)
  +hlo3 = BSp.low8_0(d3)
  %Equal.sym(Word(8n), Sd.Word.low(8n, 24n, w3), d0, hlo0) :
    {Sm.Sem.store_le(3n, Sm.Sem.byte_set(mem, base, _), 1n+base, Sd.Word.high(8n, 24n, w3))
      == Sm.Sem.byte_set(Sm.Sem.byte_set(Sm.Sem.byte_set(Sm.Sem.byte_set(mem, base, d0), 1n+base, d1), 2n+base, d2), 3n+base, d3) : List<&2, Word(8n)>}
  %Equal.sym(Word(24n), Sd.Word.high(8n, 24n, w3), w2, hhi0) :
    {Sm.Sem.store_le(3n, Sm.Sem.byte_set(mem, base, d0), 1n+base, _)
      == Sm.Sem.byte_set(Sm.Sem.byte_set(Sm.Sem.byte_set(Sm.Sem.byte_set(mem, base, d0), 1n+base, d1), 2n+base, d2), 3n+base, d3) : List<&2, Word(8n)>}
  %Equal.sym(Word(8n), Sd.Word.low(8n, 16n, w2), d1, hlo1) :
    {Sm.Sem.store_le(2n, Sm.Sem.byte_set(Sm.Sem.byte_set(mem, base, d0), 1n+base, _), 2n+base, Sd.Word.high(8n, 16n, w2))
      == Sm.Sem.byte_set(Sm.Sem.byte_set(Sm.Sem.byte_set(Sm.Sem.byte_set(mem, base, d0), 1n+base, d1), 2n+base, d2), 3n+base, d3) : List<&2, Word(8n)>}
  %Equal.sym(Word(16n), Sd.Word.high(8n, 16n, w2), w1, hhi1) :
    {Sm.Sem.store_le(2n, Sm.Sem.byte_set(Sm.Sem.byte_set(mem, base, d0), 1n+base, d1), 2n+base, _)
      == Sm.Sem.byte_set(Sm.Sem.byte_set(Sm.Sem.byte_set(Sm.Sem.byte_set(mem, base, d0), 1n+base, d1), 2n+base, d2), 3n+base, d3) : List<&2, Word(8n)>}
  %Equal.sym(Word(8n), Sd.Word.low(8n, 8n, w1), d2, hlo2) :
    {Sm.Sem.store_le(1n, Sm.Sem.byte_set(Sm.Sem.byte_set(Sm.Sem.byte_set(mem, base, d0), 1n+base, d1), 2n+base, _), 3n+base, Sd.Word.high(8n, 8n, w1))
      == Sm.Sem.byte_set(Sm.Sem.byte_set(Sm.Sem.byte_set(Sm.Sem.byte_set(mem, base, d0), 1n+base, d1), 2n+base, d2), 3n+base, d3) : List<&2, Word(8n)>}
  %Equal.sym(Word(8n), Sd.Word.high(8n, 8n, w1), d3, hhi2) :
    {Sm.Sem.store_le(1n, Sm.Sem.byte_set(Sm.Sem.byte_set(Sm.Sem.byte_set(mem, base, d0), 1n+base, d1), 2n+base, d2), 3n+base, _)
      == Sm.Sem.byte_set(Sm.Sem.byte_set(Sm.Sem.byte_set(Sm.Sem.byte_set(mem, base, d0), 1n+base, d1), 2n+base, d2), 3n+base, d3) : List<&2, Word(8n)>}
  Equal.cong(Word(8n), List<&2, Word(8n)>, x => Sm.Sem.byte_set(Sm.Sem.byte_set(Sm.Sem.byte_set(Sm.Sem.byte_set(mem, base, d0), 1n+base, d1), 2n+base, d2), 3n+base, x),
    Sd.Word.low(8n, 0n, d3), d3, hlo3)

def BSp.store32_4bytes(
  +mem: List<&2, Word(8n)>, +base: Nat,
  +d0: Word(8n), +d1: Word(8n), +d2: Word(8n), +d3: Word(8n)
) ->
  LP.LP.And2({Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), base) == d0 : Word(8n)},
  LP.LP.And2({Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), 1n+base) == d1 : Word(8n)},
  LP.LP.And2({Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), 2n+base) == d2 : Word(8n)},
  LP.LP.And2({Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), 3n+base) == d3 : Word(8n)},
             BSp.MemAgreeBelow(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), mem, base))))):
  +m0 = Sm.Sem.byte_set(mem, base, d0)
  +m1 = Sm.Sem.byte_set(m0, 1n+base, d1)
  +m2 = Sm.Sem.byte_set(m1, 2n+base, d2)
  +m3 = Sm.Sem.byte_set(m2, 3n+base, d3)
  +hm = BSp.store_le4_pack4(mem, base, d0, d1, d2, d3)
  +g0 = Equal.trans(Word(8n), Sm.Sem.byte_get(m3, base), Sm.Sem.byte_get(m2, base), d0,
    Bp.BirP.byte_get_set_other(m2, 3n+base, base, d3)(Bp.BirP.lt_ne(base, 3n+base, BSp.nat_lt_plus(2n, base))),
    Equal.trans(Word(8n), Sm.Sem.byte_get(m2, base), Sm.Sem.byte_get(m1, base), d0,
      Bp.BirP.byte_get_set_other(m1, 2n+base, base, d2)(Bp.BirP.lt_ne(base, 2n+base, BSp.nat_lt_plus(1n, base))),
      Equal.trans(Word(8n), Sm.Sem.byte_get(m1, base), Sm.Sem.byte_get(m0, base), d0,
        Bp.BirP.byte_get_set_other(m0, 1n+base, base, d1)(Bp.BirP.lt_ne(base, 1n+base, Bp.BirP.lt_succ_self(base))),
        Bp.BirP.byte_get_set_same(mem, base, d0))))
  +g1 = Equal.trans(Word(8n), Sm.Sem.byte_get(m3, 1n+base), Sm.Sem.byte_get(m2, 1n+base), d1,
    Bp.BirP.byte_get_set_other(m2, 3n+base, 1n+base, d3)(Bp.BirP.lt_ne(1n+base, 3n+base, BSp.nat_lt_plus(1n, 1n+base))),
    Equal.trans(Word(8n), Sm.Sem.byte_get(m2, 1n+base), Sm.Sem.byte_get(m1, 1n+base), d1,
      Bp.BirP.byte_get_set_other(m1, 2n+base, 1n+base, d2)(Bp.BirP.lt_ne(1n+base, 2n+base, Bp.BirP.lt_succ_self(1n+base))),
      Bp.BirP.byte_get_set_same(m0, 1n+base, d1)))
  +g2 = Equal.trans(Word(8n), Sm.Sem.byte_get(m3, 2n+base), Sm.Sem.byte_get(m2, 2n+base), d2,
    Bp.BirP.byte_get_set_other(m2, 3n+base, 2n+base, d3)(Bp.BirP.lt_ne(2n+base, 3n+base, Bp.BirP.lt_succ_self(2n+base))),
    Bp.BirP.byte_get_set_same(m1, 2n+base, d2))
  +g3 = Bp.BirP.byte_get_set_same(m2, 3n+base, d3)
  (Equal.trans(Word(8n), Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), base), Sm.Sem.byte_get(m3, base), d0,
    Equal.cong(List<&2, Word(8n)>, Word(8n), m => Sm.Sem.byte_get(m, base), Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), m3, hm), g0),
  (Equal.trans(Word(8n), Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), 1n+base), Sm.Sem.byte_get(m3, 1n+base), d1,
    Equal.cong(List<&2, Word(8n)>, Word(8n), m => Sm.Sem.byte_get(m, 1n+base), Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), m3, hm), g1),
  (Equal.trans(Word(8n), Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), 2n+base), Sm.Sem.byte_get(m3, 2n+base), d2,
    Equal.cong(List<&2, Word(8n)>, Word(8n), m => Sm.Sem.byte_get(m, 2n+base), Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), m3, hm), g2),
  (Equal.trans(Word(8n), Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), 3n+base), Sm.Sem.byte_get(m3, 3n+base), d3,
    Equal.cong(List<&2, Word(8n)>, Word(8n), m => Sm.Sem.byte_get(m, 3n+base), Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), m3, hm), g3),
   BSp.store_le_agree_below.go(4n, mem, base, BSp.pack4(d0, d1, d2, d3), base, Bp.BirP.lt_succ_self(base))))))

def BSp.use_store32_4.of(
  +mem: List<&2, Word(8n)>, +base: Nat, +d0: Word(8n), +d1: Word(8n), +d2: Word(8n), +d3: Word(8n),
  R: Data,
  s: LP.LP.And2({Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), base) == d0 : Word(8n)},
     LP.LP.And2({Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), 1n+base) == d1 : Word(8n)},
     LP.LP.And2({Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), 2n+base) == d2 : Word(8n)},
     LP.LP.And2({Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), 3n+base) == d3 : Word(8n)},
                BSp.MemAgreeBelow(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), mem, base))))),
  k: {Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), base) == d0 : Word(8n)} ->
     {Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), 1n+base) == d1 : Word(8n)} ->
     {Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), 2n+base) == d2 : Word(8n)} ->
     {Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), 3n+base) == d3 : Word(8n)} ->
     BSp.MemAgreeBelow(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), mem, base) -> R
) -> R:
  (g0, (g1, (g2, (g3, hag)))) = s
  k(g0, g1, g2, g3, hag)

def BSp.use_store32_4(
  +mem: List<&2, Word(8n)>, +base: Nat, +d0: Word(8n), +d1: Word(8n), +d2: Word(8n), +d3: Word(8n),
  R: Data,
  k: {Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), base) == d0 : Word(8n)} ->
     {Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), 1n+base) == d1 : Word(8n)} ->
     {Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), 2n+base) == d2 : Word(8n)} ->
     {Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), 3n+base) == d3 : Word(8n)} ->
     BSp.MemAgreeBelow(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), mem, base) -> R
) -> R:
  BSp.use_store32_4.of(mem, base, d0, d1, d2, d3, R, BSp.store32_4bytes(mem, base, d0, d1, d2, d3), k)

def BSp.w2_head(w: Word(2n)) -> Bool:
  match w:
    case WCon{b, _}: b

def BSp.w2_snd(w: Word(2n)) -> Bool:
  match w:
    case WCon{_, WCon{b, _}}: b

def BSp.word_low2_of_low3(w: Word(64n),
  h3: {Sd.Word.low(3n, 61n, w) == Word.zero(3n) : Word(3n)}
) -> {Sd.Word.low(2n, 62n, w) == Word.zero(2n) : Word(2n)}:
  match w:
    case WCon{False{}, WCon{False{}, _}}: {==}
    case WCon{True{}, WCon{b1, _}}:
      LP.LP.tf({WCon{True{}, WCon{b1, WNil{}}} == Word.zero(2n) : Word(2n)},
        Equal.cong(Word(3n), Bool, x => BSp.w2_head(Sd.Word.low(2n, 1n, x)), Sd.Word.low(3n, 61n, w), Word.zero(3n), h3))
    case WCon{False{}, WCon{True{}, _}}:
      LP.LP.tf({WCon{False{}, WCon{True{}, WNil{}}} == Word.zero(2n) : Word(2n)},
        Equal.cong(Word(3n), Bool, x => BSp.w2_snd(Sd.Word.low(2n, 1n, x)), Sd.Word.low(3n, 61n, w), Word.zero(3n), h3))

def BSp.word_add_low2_zero(a: Word(64n), b: Word(64n),
  ha: {Sd.Word.low(2n, 62n, a) == Word.zero(2n) : Word(2n)}
) -> {Sd.Word.low(2n, 62n, Word.add(64n, a, b)) == Sd.Word.low(2n, 62n, b) : Word(2n)}:
  match a b:
    case WCon{False{}, WCon{False{}, _}} WCon{False{}, WCon{False{}, _}}: {==}
    case WCon{False{}, WCon{False{}, _}} WCon{True{}, WCon{False{}, _}}: {==}
    case WCon{False{}, WCon{False{}, _}} WCon{False{}, WCon{True{}, _}}: {==}
    case WCon{False{}, WCon{False{}, _}} WCon{True{}, WCon{True{}, _}}: {==}
    case WCon{True{}, WCon{_, _}} _:
      LP.LP.tf({Sd.Word.low(2n, 62n, Word.add(64n, a, b)) == Sd.Word.low(2n, 62n, b) : Word(2n)},
        Equal.cong(Word(2n), Bool, x => BSp.w2_head(x), Sd.Word.low(2n, 62n, a), Word.zero(2n), ha))
    case WCon{False{}, WCon{True{}, _}} _:
      LP.LP.tf({Sd.Word.low(2n, 62n, Word.add(64n, a, b)) == Sd.Word.low(2n, 62n, b) : Word(2n)},
        Equal.cong(Word(2n), Bool, x => BSp.w2_snd(x), Sd.Word.low(2n, 62n, a), Word.zero(2n), ha))

# Zero-tail invariant for 4-byte-aligned read-modify-write `store_byte`
def BSp.TailZero4.bits(+mem: List<&2, Word(8n)>, b0: Bool, b1: Bool, +rest30: Word(30n)) -> Data:
  match b0 b1:
    case False{} False{}: Unit
    case True{} False{}:
      +base = Word.to_nat(32n, WCon{False{}, WCon{False{}, rest30}})
      LP.LP.And2({Sm.Sem.byte_get(mem, 1n+base) == Word.zero(8n) : Word(8n)},
      LP.LP.And2({Sm.Sem.byte_get(mem, 2n+base) == Word.zero(8n) : Word(8n)},
                 {Sm.Sem.byte_get(mem, 3n+base) == Word.zero(8n) : Word(8n)}))
    case False{} True{}:
      +base = Word.to_nat(32n, WCon{False{}, WCon{False{}, rest30}})
      LP.LP.And2({Sm.Sem.byte_get(mem, 2n+base) == Word.zero(8n) : Word(8n)},
                 {Sm.Sem.byte_get(mem, 3n+base) == Word.zero(8n) : Word(8n)})
    case True{} True{}:
      +base = Word.to_nat(32n, WCon{False{}, WCon{False{}, rest30}})
      {Sm.Sem.byte_get(mem, 3n+base) == Word.zero(8n) : Word(8n)}

def BSp.TailZero4.w32(+mem: List<&2, Word(8n)>, lo: Word(32n)) -> Data:
  match lo:
    case WCon{b0, WCon{b1, rest30}}:
      BSp.TailZero4.bits(mem, b0, b1, rest30)

def BSp.TailZero4(+mem: List<&2, Word(8n)>, +addr_w: Word(64n)) -> Data:
  BSp.TailZero4.w32(mem, Sd.Word.low(32n, 32n, addr_w))

def BSp.tail_zero4_of_low2_zero(+mem: List<&2, Word(8n)>, w: Word(64n),
  hz: {Sd.Word.low(2n, 62n, w) == Word.zero(2n) : Word(2n)}
) -> BSp.TailZero4(mem, w):
  match w:
    case WCon{False{}, WCon{False{}, _}}: Unit{}
    case WCon{True{}, WCon{_, _}}:
      LP.LP.tf(BSp.TailZero4(mem, w), Equal.cong(Word(2n), Bool, x => BSp.w2_head(x), Sd.Word.low(2n, 62n, w), Word.zero(2n), hz))
    case WCon{False{}, WCon{True{}, _}}:
      LP.LP.tf(BSp.TailZero4(mem, w), Equal.cong(Word(2n), Bool, x => BSp.w2_snd(x), Sd.Word.low(2n, 62n, w), Word.zero(2n), hz))

def BSp.low_inc_word(n: Nat, +m: Nat, w: Word(Nat.add(n, m))) ->
  {Sd.Word.low(n, m, Word.inc(Nat.add(n, m), w)) == Word.inc(n, Sd.Word.low(n, m, w)) : Word(n)}:
  match n w:
    case 0n _: {==}
    case 1n+p WCon{False{}, _}: {==}
    case 1n+p WCon{True{}, r}:
      Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x},
        Sd.Word.low(p, m, Word.inc(Nat.add(p, m), r)), Word.inc(p, Sd.Word.low(p, m, r)),
        BSp.low_inc_word(p, m, r))

def BSp.low32_inc_word64(w: Word(64n)) ->
  {Sd.Word.low(32n, 32n, Word.inc(64n, w)) == Word.inc(32n, Sd.Word.low(32n, 32n, w)) : Word(32n)}:
  BSp.low_inc_word(32n, 32n, w)

# Single-byte aligned/unaligned store lemma over the 4 mod-4 lanes!
def BSp.encode_store_byte_cases.go(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +tmp_base: Nat, +regs2: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  b0: Bool, b1: Bool, +rest30: Word(30n), +b: Word(8n),
  +ht2_addr: {Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0) == Word.to_nat(32n, WCon{False{}, WCon{False{}, rest30}}) : Nat},
  +hld_base: {Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0))
    == Sd.Word.pad(32n, 32n, BSp.pack4(
         Sm.Sem.byte_get(mem, Word.to_nat(32n, WCon{False{}, WCon{False{}, rest30}})),
         Sm.Sem.byte_get(mem, 1n+Word.to_nat(32n, WCon{False{}, WCon{False{}, rest30}})),
         Sm.Sem.byte_get(mem, 2n+Word.to_nat(32n, WCon{False{}, WCon{False{}, rest30}})),
         Sm.Sem.byte_get(mem, 3n+Word.to_nat(32n, WCon{False{}, WCon{False{}, rest30}})))) : Word(64n)},
  +htag_r: {Sm.Sem.reg_get(regs2, 1n+tmp_base) == WCon{b0, WCon{b1, Word.zero(62n)}} : Word(64n)},
  +hbyte_r: {Sm.Sem.reg_get(regs2, 4n+tmp_base) == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)},
  htz: BSp.TailZero4.bits(mem, b0, b1, rest30)
) ->
  LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.And2(BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{1n+tmp_base}},
        Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{7n+tmp_base}, 0, Ir.Bir.Expr.get{4n+tmp_base}},
        Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{7n+tmp_base}, 0,
          Ir.Bir.Expr.op{Ir.Bir.Op.or{},
            Ir.Bir.Expr.load32{Ir.Bir.Expr.get{7n+tmp_base}, 0},
            Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
              Ir.Bir.Expr.get{4n+tmp_base},
              Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}}}}},
      regs2, mem, Sm.Bir.Step.cont{regs2, mem2}),
    LP.LP.And2({Sm.Sem.byte_get(mem2, Word.to_nat(32n, WCon{b0, WCon{b1, rest30}})) == b : Word(8n)},
    LP.LP.And2(BSp.MemAgreeBelow(mem2, mem, Word.to_nat(32n, WCon{b0, WCon{b1, rest30}})),
               BSp.TailZero4.w32(mem2, Word.inc(32n, WCon{b0, WCon{b1, rest30}})))))):
  match b0 b1:
    case False{} False{}:
      +base = Word.to_nat(32n, WCon{False{}, WCon{False{}, rest30}})
      +hcond = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
        Sm.Sem.reg_get(regs2, 1n+tmp_base), Word.zero(64n), htag_r)
      +mem2 = Sm.Sem.store_le(4n, mem, base, BSp.pack4(b, Word.zero(8n), Word.zero(8n), Word.zero(8n)))
      +hlo = Equal.trans(Word(32n), Sd.Word.low(32n, 32n, Sm.Sem.reg_get(regs2, 4n+tmp_base)),
        Sd.Word.low(32n, 32n, Sd.Word.cat(8n, 56n, b, Word.zero(56n))),
        BSp.pack4(b, Word.zero(8n), Word.zero(8n), Word.zero(8n)),
        Equal.cong(Word(64n), Word(32n), x => Sd.Word.low(32n, 32n, x), Sm.Sem.reg_get(regs2, 4n+tmp_base), Sd.Word.cat(8n, 56n, b, Word.zero(56n)), hbyte_r),
        BSp.low32_cat8_56(b))
      +hm2 = {(%Equal.sym(Nat, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0), base, ht2_addr) :
        {Sm.Sem.store_le(4n, mem, _, Sd.Word.low(32n, 32n, Sm.Sem.reg_get(regs2, 4n+tmp_base))) == mem2 : List<&2, Word(8n)>};
        Equal.cong(Word(32n), List<&2, Word(8n)>, x => Sm.Sem.store_le(4n, mem, base, x),
          Sd.Word.low(32n, 32n, Sm.Sem.reg_get(regs2, 4n+tmp_base)), BSp.pack4(b, Word.zero(8n), Word.zero(8n), Word.zero(8n)), hlo)) :
        {Sm.Sem.store32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0), Sm.Sem.reg_get(regs2, 4n+tmp_base)) == mem2 : List<&2, Word(8n)>}}
      +e_st = {(%hm2 : BSp.ExecTo(~on_call, Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{7n+tmp_base}, 0, Ir.Bir.Expr.get{4n+tmp_base}}, regs2, mem, Sm.Bir.Step.cont{regs2, _});
        BSp.exec_to_store32(~on_call, Ir.Bir.Expr.get{7n+tmp_base}, 0, Ir.Bir.Expr.get{4n+tmp_base}, regs2, mem)) :
        BSp.ExecTo(~on_call, Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{7n+tmp_base}, 0, Ir.Bir.Expr.get{4n+tmp_base}}, regs2, mem, Sm.Bir.Step.cont{regs2, mem2})}
      BSp.use_store32_4(mem, base, b, Word.zero(8n), Word.zero(8n), Word.zero(8n),
        LP.LP.Exists2(List<&2, Word(8n)>, m =>
          LP.LP.And2(BSp.ExecTo(~on_call,
            Ir.Bir.Stmt.if{
              Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{1n+tmp_base}},
              Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{7n+tmp_base}, 0, Ir.Bir.Expr.get{4n+tmp_base}},
              Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{7n+tmp_base}, 0,
                Ir.Bir.Expr.op{Ir.Bir.Op.or{},
                  Ir.Bir.Expr.load32{Ir.Bir.Expr.get{7n+tmp_base}, 0},
                  Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
                    Ir.Bir.Expr.get{4n+tmp_base},
                    Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}}}}},
            regs2, mem, Sm.Bir.Step.cont{regs2, m}),
          LP.LP.And2({Sm.Sem.byte_get(m, base) == b : Word(8n)},
          LP.LP.And2(BSp.MemAgreeBelow(m, mem, base),
                     BSp.TailZero4.w32(m, WCon{True{}, WCon{False{}, rest30}}))))),
        g0 => g1 => g2 => g3 => hag =>
          (mem2, (BSp.exec_to_if_true(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{1n+tmp_base}},
            Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{7n+tmp_base}, 0, Ir.Bir.Expr.get{4n+tmp_base}},
            Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{7n+tmp_base}, 0, Ir.Bir.Expr.op{Ir.Bir.Op.or{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{7n+tmp_base}, 0},
              Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}}}},
            regs2, mem, Sm.Bir.Step.cont{regs2, mem2}, hcond, e_st),
            (g0, (hag, (g1, (g2, g3)))))))
    case True{} False{}:
      (hc1, (hc2, hc3)) = htz
      +base = Word.to_nat(32n, WCon{False{}, WCon{False{}, rest30}})
      +c0 = Sm.Sem.byte_get(mem, base)
      +c1 = Sm.Sem.byte_get(mem, 1n+base)
      +c2 = Sm.Sem.byte_get(mem, 2n+base)
      +c3 = Sm.Sem.byte_get(mem, 3n+base)
      +hcond = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
        Sm.Sem.reg_get(regs2, 1n+tmp_base), WCon{True{}, WCon{False{}, Word.zero(62n)}}, htag_r)
      +w_tgt = BSp.pack4(c0, b, Word.zero(8n), Word.zero(8n))
      +mem2 = Sm.Sem.store_le(4n, mem, base, w_tgt)
      +hsh = Equal.cong(Word(64n), Nat, w => Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, w)),
        Sm.Sem.reg_get(regs2, 1n+tmp_base), WCon{True{}, WCon{False{}, Word.zero(62n)}}, htag_r)
      +hld_z = Equal.trans(Word(64n), Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0)),
        Sd.Word.pad(32n, 32n, BSp.pack4(c0, c1, c2, c3)),
        Sd.Word.pad(32n, 32n, BSp.pack4(c0, Word.zero(8n), Word.zero(8n), Word.zero(8n))),
        hld_base,
        (%Equal.sym(Word(8n), c1, Word.zero(8n), hc1) : {Sd.Word.pad(32n, 32n, BSp.pack4(c0, _, c2, c3)) == Sd.Word.pad(32n, 32n, BSp.pack4(c0, Word.zero(8n), Word.zero(8n), Word.zero(8n))) : Word(64n)};
         %Equal.sym(Word(8n), c2, Word.zero(8n), hc2) : {Sd.Word.pad(32n, 32n, BSp.pack4(c0, Word.zero(8n), _, c3)) == Sd.Word.pad(32n, 32n, BSp.pack4(c0, Word.zero(8n), Word.zero(8n), Word.zero(8n))) : Word(64n)};
         Equal.cong(Word(8n), Word(64n), x => Sd.Word.pad(32n, 32n, BSp.pack4(c0, Word.zero(8n), Word.zero(8n), x)), c3, Word.zero(8n), hc3)))
      +hsh_b = {(%Equal.sym(Nat, Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), 8n, hsh) :
        {Sd.Word.low(32n, 32n, Sm.Sem.shl_n(_, Sm.Sem.reg_get(regs2, 4n+tmp_base))) == BSp.pack4(Word.zero(8n), b, Word.zero(8n), Word.zero(8n)) : Word(32n)};
        %Equal.sym(Word(64n), Sm.Sem.reg_get(regs2, 4n+tmp_base), Sd.Word.cat(8n, 56n, b, Word.zero(56n)), hbyte_r) :
        {Sd.Word.low(32n, 32n, Sm.Sem.shl_n(8n, _)) == BSp.pack4(Word.zero(8n), b, Word.zero(8n), Word.zero(8n)) : Word(32n)};
        BSp.low32_shl8_byte(b)) :
        {Sd.Word.low(32n, 32n, Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base)))
          == BSp.pack4(Word.zero(8n), b, Word.zero(8n), Word.zero(8n)) : Word(32n)}}
      +hlo_ld = Equal.trans(Word(32n), Sd.Word.low(32n, 32n, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0))),
        Sd.Word.low(32n, 32n, Sd.Word.pad(32n, 32n, BSp.pack4(c0, Word.zero(8n), Word.zero(8n), Word.zero(8n)))),
        BSp.pack4(c0, Word.zero(8n), Word.zero(8n), Word.zero(8n)),
        Equal.cong(Word(64n), Word(32n), x => Sd.Word.low(32n, 32n, x), Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0)),
          Sd.Word.pad(32n, 32n, BSp.pack4(c0, Word.zero(8n), Word.zero(8n), Word.zero(8n))), hld_z),
        BSp.low_pad(32n, 32n, BSp.pack4(c0, Word.zero(8n), Word.zero(8n), Word.zero(8n))))
      +hval_lo = Equal.trans(Word(32n),
        Sd.Word.low(32n, 32n, Word.or(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0)),
          Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base)))),
        Word.or(32n, BSp.pack4(c0, Word.zero(8n), Word.zero(8n), Word.zero(8n)), BSp.pack4(Word.zero(8n), b, Word.zero(8n), Word.zero(8n))),
        w_tgt,
        Equal.trans(Word(32n),
          Sd.Word.low(32n, 32n, Word.or(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0)),
            Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base)))),
          Word.or(32n, Sd.Word.low(32n, 32n, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0))),
            Sd.Word.low(32n, 32n, Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base)))),
          Word.or(32n, BSp.pack4(c0, Word.zero(8n), Word.zero(8n), Word.zero(8n)), BSp.pack4(Word.zero(8n), b, Word.zero(8n), Word.zero(8n))),
          BSp.low_word_or(32n, 32n, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0)),
            Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base))),
          (%Equal.sym(Word(32n), Sd.Word.low(32n, 32n, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0))), BSp.pack4(c0, Word.zero(8n), Word.zero(8n), Word.zero(8n)), hlo_ld) :
            {Word.or(32n, _, Sd.Word.low(32n, 32n, Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base))))
              == Word.or(32n, BSp.pack4(c0, Word.zero(8n), Word.zero(8n), Word.zero(8n)), BSp.pack4(Word.zero(8n), b, Word.zero(8n), Word.zero(8n))) : Word(32n)};
           Equal.cong(Word(32n), Word(32n), x => Word.or(32n, BSp.pack4(c0, Word.zero(8n), Word.zero(8n), Word.zero(8n)), x),
             Sd.Word.low(32n, 32n, Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base))),
             BSp.pack4(Word.zero(8n), b, Word.zero(8n), Word.zero(8n)), hsh_b))),
        Equal.trans(Word(32n), Word.or(32n, BSp.pack4(c0, Word.zero(8n), Word.zero(8n), Word.zero(8n)), BSp.pack4(Word.zero(8n), b, Word.zero(8n), Word.zero(8n))),
          BSp.pack4(Word.or(8n, c0, Word.zero(8n)), Word.or(8n, Word.zero(8n), b), Word.zero(8n), Word.zero(8n)), w_tgt,
          BSp.word_or_pack4(c0, Word.zero(8n), Word.zero(8n), Word.zero(8n), Word.zero(8n), b, Word.zero(8n), Word.zero(8n)),
          (%Equal.sym(Word(8n), Word.or(8n, c0, Word.zero(8n)), c0, BSp.word_or_zero_r(8n, c0)) :
            {BSp.pack4(_, Word.or(8n, Word.zero(8n), b), Word.zero(8n), Word.zero(8n)) == w_tgt : Word(32n)};
           Equal.cong(Word(8n), Word(32n), x => BSp.pack4(c0, x, Word.zero(8n), Word.zero(8n)),
             Word.or(8n, Word.zero(8n), b), b, BSp.word_or_zero_l(8n, b)))))
      +s_else = {Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{7n+tmp_base}, 0, Ir.Bir.Expr.op{Ir.Bir.Op.or{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{7n+tmp_base}, 0},
        Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}}}} : Ir.Bir.Stmt}
      +hm2 = {(%Equal.sym(Nat, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0), base, ht2_addr) :
        {Sm.Sem.store_le(4n, mem, _, Sd.Word.low(32n, 32n, Word.or(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0)),
          Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base))))) == mem2 : List<&2, Word(8n)>};
        Equal.cong(Word(32n), List<&2, Word(8n)>, x => Sm.Sem.store_le(4n, mem, base, x),
          Sd.Word.low(32n, 32n, Word.or(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0)),
            Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base)))),
          w_tgt, hval_lo)) :
        {Sm.Sem.store32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0),
          Word.or(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0)),
            Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base)))) == mem2 : List<&2, Word(8n)>}}
      +e_st = {(%hm2 : BSp.ExecTo(~on_call, s_else, regs2, mem, Sm.Bir.Step.cont{regs2, _});
        BSp.exec_to_store32(~on_call, Ir.Bir.Expr.get{7n+tmp_base}, 0, Ir.Bir.Expr.op{Ir.Bir.Op.or{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{7n+tmp_base}, 0},
          Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}}}, regs2, mem)) :
        BSp.ExecTo(~on_call, s_else, regs2, mem, Sm.Bir.Step.cont{regs2, mem2})}
      BSp.use_store32_4(mem, base, c0, b, Word.zero(8n), Word.zero(8n),
        LP.LP.Exists2(List<&2, Word(8n)>, m =>
          LP.LP.And2(BSp.ExecTo(~on_call,
            Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{1n+tmp_base}},
              Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{7n+tmp_base}, 0, Ir.Bir.Expr.get{4n+tmp_base}}, s_else},
            regs2, mem, Sm.Bir.Step.cont{regs2, m}),
          LP.LP.And2({Sm.Sem.byte_get(m, 1n+base) == b : Word(8n)},
          LP.LP.And2(BSp.MemAgreeBelow(m, mem, 1n+base),
                     BSp.TailZero4.w32(m, WCon{False{}, WCon{True{}, rest30}}))))),
        g0 => g1 => g2 => g3 => hag =>
          (mem2, (BSp.exec_to_if_false(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{1n+tmp_base}},
            Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{7n+tmp_base}, 0, Ir.Bir.Expr.get{4n+tmp_base}}, s_else,
            regs2, mem, Sm.Bir.Step.cont{regs2, mem2}, hcond, e_st),
            (g1, ((g0, hag), (g2, g3))))))
    case False{} True{}:
      (hc2, hc3) = htz
      +base = Word.to_nat(32n, WCon{False{}, WCon{False{}, rest30}})
      +c0 = Sm.Sem.byte_get(mem, base)
      +c1 = Sm.Sem.byte_get(mem, 1n+base)
      +c2 = Sm.Sem.byte_get(mem, 2n+base)
      +c3 = Sm.Sem.byte_get(mem, 3n+base)
      +hcond = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
        Sm.Sem.reg_get(regs2, 1n+tmp_base), WCon{False{}, WCon{True{}, Word.zero(62n)}}, htag_r)
      +w_tgt = BSp.pack4(c0, c1, b, Word.zero(8n))
      +mem2 = Sm.Sem.store_le(4n, mem, base, w_tgt)
      +hsh = Equal.cong(Word(64n), Nat, w => Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, w)),
        Sm.Sem.reg_get(regs2, 1n+tmp_base), WCon{False{}, WCon{True{}, Word.zero(62n)}}, htag_r)
      +hld_z = Equal.trans(Word(64n), Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0)),
        Sd.Word.pad(32n, 32n, BSp.pack4(c0, c1, c2, c3)),
        Sd.Word.pad(32n, 32n, BSp.pack4(c0, c1, Word.zero(8n), Word.zero(8n))),
        hld_base,
        (%Equal.sym(Word(8n), c2, Word.zero(8n), hc2) : {Sd.Word.pad(32n, 32n, BSp.pack4(c0, c1, _, c3)) == Sd.Word.pad(32n, 32n, BSp.pack4(c0, c1, Word.zero(8n), Word.zero(8n))) : Word(64n)};
         Equal.cong(Word(8n), Word(64n), x => Sd.Word.pad(32n, 32n, BSp.pack4(c0, c1, Word.zero(8n), x)), c3, Word.zero(8n), hc3)))
      +hsh_b = {(%Equal.sym(Nat, Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), 16n, hsh) :
        {Sd.Word.low(32n, 32n, Sm.Sem.shl_n(_, Sm.Sem.reg_get(regs2, 4n+tmp_base))) == BSp.pack4(Word.zero(8n), Word.zero(8n), b, Word.zero(8n)) : Word(32n)};
        %Equal.sym(Word(64n), Sm.Sem.reg_get(regs2, 4n+tmp_base), Sd.Word.cat(8n, 56n, b, Word.zero(56n)), hbyte_r) :
        {Sd.Word.low(32n, 32n, Sm.Sem.shl_n(16n, _)) == BSp.pack4(Word.zero(8n), Word.zero(8n), b, Word.zero(8n)) : Word(32n)};
        BSp.low32_shl16_byte(b)) :
        {Sd.Word.low(32n, 32n, Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base)))
          == BSp.pack4(Word.zero(8n), Word.zero(8n), b, Word.zero(8n)) : Word(32n)}}
      +hlo_ld = Equal.trans(Word(32n), Sd.Word.low(32n, 32n, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0))),
        Sd.Word.low(32n, 32n, Sd.Word.pad(32n, 32n, BSp.pack4(c0, c1, Word.zero(8n), Word.zero(8n)))),
        BSp.pack4(c0, c1, Word.zero(8n), Word.zero(8n)),
        Equal.cong(Word(64n), Word(32n), x => Sd.Word.low(32n, 32n, x), Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0)),
          Sd.Word.pad(32n, 32n, BSp.pack4(c0, c1, Word.zero(8n), Word.zero(8n))), hld_z),
        BSp.low_pad(32n, 32n, BSp.pack4(c0, c1, Word.zero(8n), Word.zero(8n))))
      +hval_lo = Equal.trans(Word(32n),
        Sd.Word.low(32n, 32n, Word.or(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0)),
          Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base)))),
        Word.or(32n, BSp.pack4(c0, c1, Word.zero(8n), Word.zero(8n)), BSp.pack4(Word.zero(8n), Word.zero(8n), b, Word.zero(8n))),
        w_tgt,
        Equal.trans(Word(32n),
          Sd.Word.low(32n, 32n, Word.or(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0)),
            Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base)))),
          Word.or(32n, Sd.Word.low(32n, 32n, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0))),
            Sd.Word.low(32n, 32n, Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base)))),
          Word.or(32n, BSp.pack4(c0, c1, Word.zero(8n), Word.zero(8n)), BSp.pack4(Word.zero(8n), Word.zero(8n), b, Word.zero(8n))),
          BSp.low_word_or(32n, 32n, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0)),
            Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base))),
          (%Equal.sym(Word(32n), Sd.Word.low(32n, 32n, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0))), BSp.pack4(c0, c1, Word.zero(8n), Word.zero(8n)), hlo_ld) :
            {Word.or(32n, _, Sd.Word.low(32n, 32n, Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base))))
              == Word.or(32n, BSp.pack4(c0, c1, Word.zero(8n), Word.zero(8n)), BSp.pack4(Word.zero(8n), Word.zero(8n), b, Word.zero(8n))) : Word(32n)};
           Equal.cong(Word(32n), Word(32n), x => Word.or(32n, BSp.pack4(c0, c1, Word.zero(8n), Word.zero(8n)), x),
             Sd.Word.low(32n, 32n, Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base))),
             BSp.pack4(Word.zero(8n), Word.zero(8n), b, Word.zero(8n)), hsh_b))),
        Equal.trans(Word(32n), Word.or(32n, BSp.pack4(c0, c1, Word.zero(8n), Word.zero(8n)), BSp.pack4(Word.zero(8n), Word.zero(8n), b, Word.zero(8n))),
          BSp.pack4(Word.or(8n, c0, Word.zero(8n)), Word.or(8n, c1, Word.zero(8n)), Word.or(8n, Word.zero(8n), b), Word.zero(8n)), w_tgt,
          BSp.word_or_pack4(c0, c1, Word.zero(8n), Word.zero(8n), Word.zero(8n), Word.zero(8n), b, Word.zero(8n)),
          (%Equal.sym(Word(8n), Word.or(8n, c0, Word.zero(8n)), c0, BSp.word_or_zero_r(8n, c0)) :
            {BSp.pack4(_, Word.or(8n, c1, Word.zero(8n)), Word.or(8n, Word.zero(8n), b), Word.zero(8n)) == w_tgt : Word(32n)};
           %Equal.sym(Word(8n), Word.or(8n, c1, Word.zero(8n)), c1, BSp.word_or_zero_r(8n, c1)) :
            {BSp.pack4(c0, _, Word.or(8n, Word.zero(8n), b), Word.zero(8n)) == w_tgt : Word(32n)};
           Equal.cong(Word(8n), Word(32n), x => BSp.pack4(c0, c1, x, Word.zero(8n)),
             Word.or(8n, Word.zero(8n), b), b, BSp.word_or_zero_l(8n, b)))))
      +s_else = {Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{7n+tmp_base}, 0, Ir.Bir.Expr.op{Ir.Bir.Op.or{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{7n+tmp_base}, 0},
        Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}}}} : Ir.Bir.Stmt}
      +hm2 = {(%Equal.sym(Nat, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0), base, ht2_addr) :
        {Sm.Sem.store_le(4n, mem, _, Sd.Word.low(32n, 32n, Word.or(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0)),
          Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base))))) == mem2 : List<&2, Word(8n)>};
        Equal.cong(Word(32n), List<&2, Word(8n)>, x => Sm.Sem.store_le(4n, mem, base, x),
          Sd.Word.low(32n, 32n, Word.or(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0)),
            Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base)))),
          w_tgt, hval_lo)) :
        {Sm.Sem.store32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0),
          Word.or(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0)),
            Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base)))) == mem2 : List<&2, Word(8n)>}}
      +e_st = {(%hm2 : BSp.ExecTo(~on_call, s_else, regs2, mem, Sm.Bir.Step.cont{regs2, _});
        BSp.exec_to_store32(~on_call, Ir.Bir.Expr.get{7n+tmp_base}, 0, Ir.Bir.Expr.op{Ir.Bir.Op.or{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{7n+tmp_base}, 0},
          Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}}}, regs2, mem)) :
        BSp.ExecTo(~on_call, s_else, regs2, mem, Sm.Bir.Step.cont{regs2, mem2})}
      BSp.use_store32_4(mem, base, c0, c1, b, Word.zero(8n),
        LP.LP.Exists2(List<&2, Word(8n)>, m =>
          LP.LP.And2(BSp.ExecTo(~on_call,
            Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{1n+tmp_base}},
              Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{7n+tmp_base}, 0, Ir.Bir.Expr.get{4n+tmp_base}}, s_else},
            regs2, mem, Sm.Bir.Step.cont{regs2, m}),
          LP.LP.And2({Sm.Sem.byte_get(m, 2n+base) == b : Word(8n)},
          LP.LP.And2(BSp.MemAgreeBelow(m, mem, 2n+base),
                     BSp.TailZero4.w32(m, WCon{True{}, WCon{True{}, rest30}}))))),
        g0 => g1 => g2 => g3 => hag =>
          (mem2, (BSp.exec_to_if_false(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{1n+tmp_base}},
            Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{7n+tmp_base}, 0, Ir.Bir.Expr.get{4n+tmp_base}}, s_else,
            regs2, mem, Sm.Bir.Step.cont{regs2, mem2}, hcond, e_st),
            (g2, ((g1, (g0, hag)), g3)))))
    case True{} True{}:
      +base = Word.to_nat(32n, WCon{False{}, WCon{False{}, rest30}})
      +c0 = Sm.Sem.byte_get(mem, base)
      +c1 = Sm.Sem.byte_get(mem, 1n+base)
      +c2 = Sm.Sem.byte_get(mem, 2n+base)
      +c3 = Sm.Sem.byte_get(mem, 3n+base)
      +hc3 = htz
      +hcond = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
        Sm.Sem.reg_get(regs2, 1n+tmp_base), WCon{True{}, WCon{True{}, Word.zero(62n)}}, htag_r)
      +w_tgt = BSp.pack4(c0, c1, c2, b)
      +mem2 = Sm.Sem.store_le(4n, mem, base, w_tgt)
      +hsh = Equal.cong(Word(64n), Nat, w => Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, w)),
        Sm.Sem.reg_get(regs2, 1n+tmp_base), WCon{True{}, WCon{True{}, Word.zero(62n)}}, htag_r)
      +hld_z = Equal.trans(Word(64n), Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0)),
        Sd.Word.pad(32n, 32n, BSp.pack4(c0, c1, c2, c3)),
        Sd.Word.pad(32n, 32n, BSp.pack4(c0, c1, c2, Word.zero(8n))),
        hld_base,
        Equal.cong(Word(8n), Word(64n), x => Sd.Word.pad(32n, 32n, BSp.pack4(c0, c1, c2, x)), c3, Word.zero(8n), hc3))
      +hsh_b = {(%Equal.sym(Nat, Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), 24n, hsh) :
        {Sd.Word.low(32n, 32n, Sm.Sem.shl_n(_, Sm.Sem.reg_get(regs2, 4n+tmp_base))) == BSp.pack4(Word.zero(8n), Word.zero(8n), Word.zero(8n), b) : Word(32n)};
        %Equal.sym(Word(64n), Sm.Sem.reg_get(regs2, 4n+tmp_base), Sd.Word.cat(8n, 56n, b, Word.zero(56n)), hbyte_r) :
        {Sd.Word.low(32n, 32n, Sm.Sem.shl_n(24n, _)) == BSp.pack4(Word.zero(8n), Word.zero(8n), Word.zero(8n), b) : Word(32n)};
        BSp.low32_shl24_byte(b)) :
        {Sd.Word.low(32n, 32n, Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base)))
          == BSp.pack4(Word.zero(8n), Word.zero(8n), Word.zero(8n), b) : Word(32n)}}
      +hlo_ld = Equal.trans(Word(32n), Sd.Word.low(32n, 32n, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0))),
        Sd.Word.low(32n, 32n, Sd.Word.pad(32n, 32n, BSp.pack4(c0, c1, c2, Word.zero(8n)))),
        BSp.pack4(c0, c1, c2, Word.zero(8n)),
        Equal.cong(Word(64n), Word(32n), x => Sd.Word.low(32n, 32n, x), Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0)),
          Sd.Word.pad(32n, 32n, BSp.pack4(c0, c1, c2, Word.zero(8n))), hld_z),
        BSp.low_pad(32n, 32n, BSp.pack4(c0, c1, c2, Word.zero(8n))))
      +hval_lo = Equal.trans(Word(32n),
        Sd.Word.low(32n, 32n, Word.or(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0)),
          Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base)))),
        Word.or(32n, BSp.pack4(c0, c1, c2, Word.zero(8n)), BSp.pack4(Word.zero(8n), Word.zero(8n), Word.zero(8n), b)),
        w_tgt,
        Equal.trans(Word(32n),
          Sd.Word.low(32n, 32n, Word.or(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0)),
            Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base)))),
          Word.or(32n, Sd.Word.low(32n, 32n, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0))),
            Sd.Word.low(32n, 32n, Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base)))),
          Word.or(32n, BSp.pack4(c0, c1, c2, Word.zero(8n)), BSp.pack4(Word.zero(8n), Word.zero(8n), Word.zero(8n), b)),
          BSp.low_word_or(32n, 32n, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0)),
            Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base))),
          (%Equal.sym(Word(32n), Sd.Word.low(32n, 32n, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0))), BSp.pack4(c0, c1, c2, Word.zero(8n)), hlo_ld) :
            {Word.or(32n, _, Sd.Word.low(32n, 32n, Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base))))
              == Word.or(32n, BSp.pack4(c0, c1, c2, Word.zero(8n)), BSp.pack4(Word.zero(8n), Word.zero(8n), Word.zero(8n), b)) : Word(32n)};
           Equal.cong(Word(32n), Word(32n), x => Word.or(32n, BSp.pack4(c0, c1, c2, Word.zero(8n)), x),
             Sd.Word.low(32n, 32n, Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base))),
             BSp.pack4(Word.zero(8n), Word.zero(8n), Word.zero(8n), b), hsh_b))),
        Equal.trans(Word(32n), Word.or(32n, BSp.pack4(c0, c1, c2, Word.zero(8n)), BSp.pack4(Word.zero(8n), Word.zero(8n), Word.zero(8n), b)),
          BSp.pack4(Word.or(8n, c0, Word.zero(8n)), Word.or(8n, c1, Word.zero(8n)), Word.or(8n, c2, Word.zero(8n)), Word.or(8n, Word.zero(8n), b)), w_tgt,
          BSp.word_or_pack4(c0, c1, c2, Word.zero(8n), Word.zero(8n), Word.zero(8n), Word.zero(8n), b),
          (%Equal.sym(Word(8n), Word.or(8n, c0, Word.zero(8n)), c0, BSp.word_or_zero_r(8n, c0)) :
            {BSp.pack4(_, Word.or(8n, c1, Word.zero(8n)), Word.or(8n, c2, Word.zero(8n)), Word.or(8n, Word.zero(8n), b)) == w_tgt : Word(32n)};
           %Equal.sym(Word(8n), Word.or(8n, c1, Word.zero(8n)), c1, BSp.word_or_zero_r(8n, c1)) :
            {BSp.pack4(c0, _, Word.or(8n, c2, Word.zero(8n)), Word.or(8n, Word.zero(8n), b)) == w_tgt : Word(32n)};
           %Equal.sym(Word(8n), Word.or(8n, c2, Word.zero(8n)), c2, BSp.word_or_zero_r(8n, c2)) :
            {BSp.pack4(c0, c1, _, Word.or(8n, Word.zero(8n), b)) == w_tgt : Word(32n)};
           Equal.cong(Word(8n), Word(32n), x => BSp.pack4(c0, c1, c2, x),
             Word.or(8n, Word.zero(8n), b), b, BSp.word_or_zero_l(8n, b)))))
      +s_else = {Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{7n+tmp_base}, 0, Ir.Bir.Expr.op{Ir.Bir.Op.or{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{7n+tmp_base}, 0},
        Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}}}} : Ir.Bir.Stmt}
      +hm2 = {(%Equal.sym(Nat, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0), base, ht2_addr) :
        {Sm.Sem.store_le(4n, mem, _, Sd.Word.low(32n, 32n, Word.or(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0)),
          Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base))))) == mem2 : List<&2, Word(8n)>};
        Equal.cong(Word(32n), List<&2, Word(8n)>, x => Sm.Sem.store_le(4n, mem, base, x),
          Sd.Word.low(32n, 32n, Word.or(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0)),
            Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base)))),
          w_tgt, hval_lo)) :
        {Sm.Sem.store32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0),
          Word.or(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0)),
            Sm.Sem.shl_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Sm.Sem.reg_get(regs2, 1n+tmp_base))), Sm.Sem.reg_get(regs2, 4n+tmp_base)))) == mem2 : List<&2, Word(8n)>}}
      +e_st = {(%hm2 : BSp.ExecTo(~on_call, s_else, regs2, mem, Sm.Bir.Step.cont{regs2, _});
        BSp.exec_to_store32(~on_call, Ir.Bir.Expr.get{7n+tmp_base}, 0, Ir.Bir.Expr.op{Ir.Bir.Op.or{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{7n+tmp_base}, 0},
          Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}}}, regs2, mem)) :
        BSp.ExecTo(~on_call, s_else, regs2, mem, Sm.Bir.Step.cont{regs2, mem2})}
      BSp.use_store32_4(mem, base, c0, c1, c2, b,
        LP.LP.Exists2(List<&2, Word(8n)>, m =>
          LP.LP.And2(BSp.ExecTo(~on_call,
            Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{1n+tmp_base}},
              Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{7n+tmp_base}, 0, Ir.Bir.Expr.get{4n+tmp_base}}, s_else},
            regs2, mem, Sm.Bir.Step.cont{regs2, m}),
          LP.LP.And2({Sm.Sem.byte_get(m, 3n+base) == b : Word(8n)},
          LP.LP.And2(BSp.MemAgreeBelow(m, mem, 3n+base),
                     BSp.TailZero4.w32(m, WCon{False{}, WCon{False{}, Word.inc(30n, rest30)}}))))),
        g0 => g1 => g2 => g3 => hag =>
          (mem2, (BSp.exec_to_if_false(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{1n+tmp_base}},
            Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{7n+tmp_base}, 0, Ir.Bir.Expr.get{4n+tmp_base}}, s_else,
            regs2, mem, Sm.Bir.Step.cont{regs2, mem2}, hcond, e_st),
            (g3, ((g2, (g1, (g0, hag))), Unit{})))))

def BSp.encode_store_byte_cases(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +tmp_base: Nat, +regs2: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +b0: Bool, +b1: Bool, +rest30: Word(30n), +b: Word(8n),
  +hbit_r: {Sm.Sem.reg_get(regs2, 7n+tmp_base) == WCon{False{}, WCon{False{}, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}} : Word(64n)},
  +htag_r: {Sm.Sem.reg_get(regs2, 1n+tmp_base) == WCon{b0, WCon{b1, Word.zero(62n)}} : Word(64n)},
  +hbyte_r: {Sm.Sem.reg_get(regs2, 4n+tmp_base) == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)},
  htz: BSp.TailZero4.bits(mem, b0, b1, rest30)
) ->
  LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.And2(BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{1n+tmp_base}},
        Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{7n+tmp_base}, 0, Ir.Bir.Expr.get{4n+tmp_base}},
        Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{7n+tmp_base}, 0,
          Ir.Bir.Expr.op{Ir.Bir.Op.or{},
            Ir.Bir.Expr.load32{Ir.Bir.Expr.get{7n+tmp_base}, 0},
            Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
              Ir.Bir.Expr.get{4n+tmp_base},
              Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}}}}},
      regs2, mem, Sm.Bir.Step.cont{regs2, mem2}),
    LP.LP.And2({Sm.Sem.byte_get(mem2, Word.to_nat(32n, WCon{b0, WCon{b1, rest30}})) == b : Word(8n)},
    LP.LP.And2(BSp.MemAgreeBelow(mem2, mem, Word.to_nat(32n, WCon{b0, WCon{b1, rest30}})),
               BSp.TailZero4.w32(mem2, Word.inc(32n, WCon{b0, WCon{b1, rest30}})))))):
  +base = Word.to_nat(32n, WCon{False{}, WCon{False{}, rest30}})
  +t2_ex = {WCon{False{}, WCon{False{}, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}} : Word(64n)}
  +ht2_addr = Equal.trans(Nat, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0), Sm.Sem.addr32(t2_ex, 0), base,
    Equal.cong(Word(64n), Nat, w => Sm.Sem.addr32(w, 0), Sm.Sem.reg_get(regs2, 7n+tmp_base), t2_ex, hbit_r),
    Equal.trans(Nat, Sm.Sem.addr32(t2_ex, 0), Word.to_nat(32n, Sd.Word.low(32n, 32n, t2_ex)), base,
      LP.LP.addr32_zero(t2_ex),
      Equal.cong(Word(30n), Nat, w => Word.to_nat(32n, WCon{False{}, WCon{False{}, w}}),
        Sd.Word.low(30n, 32n, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))), rest30,
        LP.LP.low_cat(30n, 32n, rest30, Word.zero(32n)))))
  +c0 = Sm.Sem.byte_get(mem, base)
  +c1 = Sm.Sem.byte_get(mem, 1n+base)
  +c2 = Sm.Sem.byte_get(mem, 2n+base)
  +c3 = Sm.Sem.byte_get(mem, 3n+base)
  +hld_base = Equal.trans(Word(64n), Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0)),
    Sm.Sem.load32(mem, base), Sd.Word.pad(32n, 32n, BSp.pack4(c0, c1, c2, c3)),
    Equal.cong(Nat, Word(64n), a => Sm.Sem.load32(mem, a), Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 0), base, ht2_addr),
    Equal.cong(Word(8n), Word(64n), r => Sd.Word.pad(32n, 32n, Sd.Word.cat(8n, 24n, c0, Sd.Word.cat(8n, 16n, c1, Sd.Word.cat(8n, 8n, c2, r)))),
      Sd.Word.cat(8n, 0n, c3, WNil{}), c3, BSp.cat_zero_0(c3)))
  BSp.encode_store_byte_cases.go(~on_call, tmp_base, regs2, mem, b0, b1, rest30, b, ht2_addr, hld_base, htag_r, hbyte_r, htz)

def BSp.word_and_3_low2(w: Word(64n)) ->
  {Word.and(64n, w, Lo.Lower.w64(3)) == Sd.Word.cat(2n, 62n, Sd.Word.low(2n, 62n, w), Word.zero(62n)) : Word(64n)}:
  match w:
    case WCon{b0, WCon{b1, rest}}:
      BSp.word_and_3(b0, b1, rest)

def BSp.low2_of_low32(w: Word(64n)) ->
  {Sd.Word.low(2n, 30n, Sd.Word.low(32n, 32n, w)) == Sd.Word.low(2n, 62n, w) : Word(2n)}:
  match w:
    case WCon{_, WCon{_, _}}: {==}

def BSp.encode_store_byte_sound.join(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +out_ptr_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +regs1: List<&2, Word(64n)>, +regs2: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +b0: Bool, +b1: Bool, +rest30: Word(30n), +addr_w: Word(64n), +b: Word(8n),
  +haddr_lo: {Sd.Word.low(32n, 32n, addr_w) == WCon{b0, WCon{b1, rest30}} : Word(32n)},
  +e1: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{7n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
         Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_ptr_r}, Ir.Bir.Expr.get{6n+tmp_base}}, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
         Ir.Bir.Expr.const64{Lo.Lower.w64(2)}}}, regs, mem, Sm.Bir.Step.cont{regs1, mem}),
  +e2: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}},
         regs1, mem, Sm.Bir.Step.cont{regs2, mem}),
  +hrag2: BSp.RegsAgreeBelow(regs2, regs, 1n+tmp_base),
  +h6_2: {Sm.Sem.reg_get(regs2, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
  r_st: LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.And2(BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{1n+tmp_base}},
        Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{7n+tmp_base}, 0, Ir.Bir.Expr.get{4n+tmp_base}},
        Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{7n+tmp_base}, 0,
          Ir.Bir.Expr.op{Ir.Bir.Op.or{},
            Ir.Bir.Expr.load32{Ir.Bir.Expr.get{7n+tmp_base}, 0},
            Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
              Ir.Bir.Expr.get{4n+tmp_base},
              Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}}}}},
      regs2, mem, Sm.Bir.Step.cont{regs2, mem2}),
    LP.LP.And2({Sm.Sem.byte_get(mem2, Word.to_nat(32n, WCon{b0, WCon{b1, rest30}})) == b : Word(8n)},
    LP.LP.And2(BSp.MemAgreeBelow(mem2, mem, Word.to_nat(32n, WCon{b0, WCon{b1, rest30}})),
               BSp.TailZero4.w32(mem2, Word.inc(32n, WCon{b0, WCon{b1, rest30}}))))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
  LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.And2(BSp.ExecTo(~on_call, BSp.encode_store_byte_stmt(out_ptr_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem2}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
    LP.LP.And2({Sm.Sem.byte_get(mem2, Sm.Sem.addr32(addr_w, 0)) == b : Word(8n)},
    LP.LP.And2(BSp.MemAgreeBelow(mem2, mem, Sm.Sem.addr32(addr_w, 0)),
               BSp.TailZero4(mem2, Word.inc(64n, addr_w))))))))):
  (+mem2, (e3, (hbyte, (hag, htz_next)))) = r_st
  +s1 = {Ir.Bir.Stmt.set{7n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
    Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_ptr_r}, Ir.Bir.Expr.get{6n+tmp_base}}, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
    Ir.Bir.Expr.const64{Lo.Lower.w64(2)}}} : Ir.Bir.Stmt}
  +s2 = {Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}} : Ir.Bir.Stmt}
  +s3 = {Ir.Bir.Stmt.if{
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{1n+tmp_base}},
    Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{7n+tmp_base}, 0, Ir.Bir.Expr.get{4n+tmp_base}},
    Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{7n+tmp_base}, 0,
      Ir.Bir.Expr.op{Ir.Bir.Op.or{},
        Ir.Bir.Expr.load32{Ir.Bir.Expr.get{7n+tmp_base}, 0},
        Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
          Ir.Bir.Expr.get{4n+tmp_base},
          Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}}}}} : Ir.Bir.Stmt}
  +haddr_nat = Equal.trans(Nat, Sm.Sem.addr32(addr_w, 0), Word.to_nat(32n, Sd.Word.low(32n, 32n, addr_w)),
    Word.to_nat(32n, WCon{b0, WCon{b1, rest30}}), LP.LP.addr32_zero(addr_w),
    Equal.cong(Word(32n), Nat, w => Word.to_nat(32n, w), Sd.Word.low(32n, 32n, addr_w), WCon{b0, WCon{b1, rest30}}, haddr_lo))
  +hinc_lo = Equal.trans(Word(32n), Sd.Word.low(32n, 32n, Word.inc(64n, addr_w)),
    Word.inc(32n, Sd.Word.low(32n, 32n, addr_w)), Word.inc(32n, WCon{b0, WCon{b1, rest30}}),
    BSp.low32_inc_word64(addr_w),
    Equal.cong(Word(32n), Word(32n), w => Word.inc(32n, w), Sd.Word.low(32n, 32n, addr_w), WCon{b0, WCon{b1, rest30}}, haddr_lo))
  +hbyte_f = {(%Equal.sym(Nat, Sm.Sem.addr32(addr_w, 0), Word.to_nat(32n, WCon{b0, WCon{b1, rest30}}), haddr_nat) :
    {Sm.Sem.byte_get(mem2, _) == b : Word(8n)}; hbyte) : {Sm.Sem.byte_get(mem2, Sm.Sem.addr32(addr_w, 0)) == b : Word(8n)}}
  +hag_f = {(%Equal.sym(Nat, Sm.Sem.addr32(addr_w, 0), Word.to_nat(32n, WCon{b0, WCon{b1, rest30}}), haddr_nat) :
    BSp.MemAgreeBelow(mem2, mem, _); hag) : BSp.MemAgreeBelow(mem2, mem, Sm.Sem.addr32(addr_w, 0))}
  +htz_f = {(%Equal.sym(Word(32n), Sd.Word.low(32n, 32n, Word.inc(64n, addr_w)), Word.inc(32n, WCon{b0, WCon{b1, rest30}}), hinc_lo) :
    BSp.TailZero4.w32(mem2, _); htz_next) : BSp.TailZero4(mem2, Word.inc(64n, addr_w))}
  (regs2, (mem2, (BSp.exec_to_seq(~on_call, s1, Ir.Bir.Stmt.seq{s2, s3}, regs, mem, regs1, mem, Sm.Bir.Step.cont{regs2, mem2}, {==}, e1,
    BSp.exec_to_seq(~on_call, s2, s3, regs1, mem, regs2, mem, Sm.Bir.Step.cont{regs2, mem2}, {==}, e2, e3)),
    (hrag2, (h6_2, (hbyte_f, (hag_f, htz_f)))))))

def BSp.encode_store_byte_sound.w32(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +out_ptr_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +out_ptr_w: Word(64n), +idx_w: Word(64n), +b: Word(8n),
  +hptr_lt: {Nat.is_lt(out_ptr_r, tmp_base) == True{} : Bool},
  +hptr: {Sm.Sem.reg_get(regs, out_ptr_r) == out_ptr_w : Word(64n)},
  +hidx: {Sm.Sem.reg_get(regs, 6n+tmp_base) == idx_w : Word(64n)},
  +hbyte: {Sm.Sem.reg_get(regs, 4n+tmp_base) == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)},
  +hlow2: {Sd.Word.low(2n, 62n, out_ptr_w) == Word.zero(2n) : Word(2n)},
  +hhi: {Sd.Word.high(32n, 32n, Word.add(64n, out_ptr_w, idx_w)) == Word.zero(32n) : Word(32n)},
  lo: Word(32n), +hlo: {Sd.Word.low(32n, 32n, Word.add(64n, out_ptr_w, idx_w)) == lo : Word(32n)},
  htz: BSp.TailZero4.w32(mem, lo)
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
  LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.And2(BSp.ExecTo(~on_call, BSp.encode_store_byte_stmt(out_ptr_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem2}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
    LP.LP.And2({Sm.Sem.byte_get(mem2, Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0)) == b : Word(8n)},
    LP.LP.And2(BSp.MemAgreeBelow(mem2, mem, Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0)),
               BSp.TailZero4(mem2, Word.inc(64n, Word.add(64n, out_ptr_w, idx_w)))))))))):
  match lo:
    case WCon{+b0, WCon{+b1, +rest30}}:
      +addr_w = Word.add(64n, out_ptr_w, idx_w)
      +haddr_cat = Equal.trans(Word(64n), addr_w, Sd.Word.cat(32n, 32n, Sd.Word.low(32n, 32n, addr_w), Sd.Word.high(32n, 32n, addr_w)),
        WCon{b0, WCon{b1, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}},
        Equal.sym(Word(64n), Sd.Word.cat(32n, 32n, Sd.Word.low(32n, 32n, addr_w), Sd.Word.high(32n, 32n, addr_w)), addr_w, Bp.BirP.word_cat_low_high(32n, 32n, addr_w)),
        (%Equal.sym(Word(32n), Sd.Word.low(32n, 32n, addr_w), WCon{b0, WCon{b1, rest30}}, hlo) :
          {Sd.Word.cat(32n, 32n, _, Sd.Word.high(32n, 32n, addr_w)) == WCon{b0, WCon{b1, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}} : Word(64n)};
         Equal.cong(Word(32n), Word(64n), h => Sd.Word.cat(32n, 32n, WCon{b0, WCon{b1, rest30}}, h), Sd.Word.high(32n, 32n, addr_w), Word.zero(32n), hhi)))
      +t2_ex = {WCon{False{}, WCon{False{}, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}} : Word(64n)}
      +hadd_e = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs, out_ptr_r), out_ptr_w, hptr) :
        {Word.add(64n, _, Sm.Sem.reg_get(regs, 6n+tmp_base)) == addr_w : Word(64n)};
        Equal.cong(Word(64n), Word(64n), w => Word.add(64n, out_ptr_w, w), Sm.Sem.reg_get(regs, 6n+tmp_base), idx_w, hidx)) :
        {Word.add(64n, Sm.Sem.reg_get(regs, out_ptr_r), Sm.Sem.reg_get(regs, 6n+tmp_base)) == addr_w : Word(64n)}}
      +hbit_val = Equal.trans(Word(64n), Sm.Sem.shl_n(2n, Sm.Sem.shr_n(2n, Word.add(64n, Sm.Sem.reg_get(regs, out_ptr_r), Sm.Sem.reg_get(regs, 6n+tmp_base)))),
        Sm.Sem.shl_n(2n, Sm.Sem.shr_n(2n, WCon{b0, WCon{b1, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}})), t2_ex,
        Equal.cong(Word(64n), Word(64n), w => Sm.Sem.shl_n(2n, Sm.Sem.shr_n(2n, w)),
          Word.add(64n, Sm.Sem.reg_get(regs, out_ptr_r), Sm.Sem.reg_get(regs, 6n+tmp_base)),
          WCon{b0, WCon{b1, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}},
          Equal.trans(Word(64n), Word.add(64n, Sm.Sem.reg_get(regs, out_ptr_r), Sm.Sem.reg_get(regs, 6n+tmp_base)), addr_w,
            WCon{b0, WCon{b1, Sd.Word.cat(30n, 32n, rest30, Word.zero(32n))}}, hadd_e, haddr_cat)),
        BSp.align4_addr(b0, b1, rest30))
      +regs1 = Sm.Sem.reg_set(regs, 7n+tmp_base, t2_ex)
      +tag_ex = {WCon{b0, WCon{b1, Word.zero(62n)}} : Word(64n)}
      +regs2 = Sm.Sem.reg_set(regs1, 1n+tmp_base, tag_ex)
      +e1 = {(%hbit_val : BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{7n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
          Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_ptr_r}, Ir.Bir.Expr.get{6n+tmp_base}}, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
          Ir.Bir.Expr.const64{Lo.Lower.w64(2)}}}, regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 7n+tmp_base, _), mem});
        BSp.exec_to_set(~on_call, 7n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
          Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_ptr_r}, Ir.Bir.Expr.get{6n+tmp_base}}, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
          Ir.Bir.Expr.const64{Lo.Lower.w64(2)}}, regs, mem)) :
        BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{7n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
          Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_ptr_r}, Ir.Bir.Expr.get{6n+tmp_base}}, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
          Ir.Bir.Expr.const64{Lo.Lower.w64(2)}}}, regs, mem, Sm.Bir.Step.cont{regs1, mem})}
      +hidx1 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, 6n+tmp_base), Sm.Sem.reg_get(regs, 6n+tmp_base), idx_w,
        Bp.BirP.reg_get_set_other(regs, 7n+tmp_base, 6n+tmp_base, t2_ex)(Bp.BirP.lt_ne(6n+tmp_base, 7n+tmp_base, Bp.BirP.lt_succ_self(6n+tmp_base))), hidx)
      +hidx_lo2 = Equal.trans(Word(2n), Sd.Word.low(2n, 62n, idx_w), Sd.Word.low(2n, 62n, addr_w), WCon{b0, WCon{b1, WNil{}}},
        Equal.sym(Word(2n), Sd.Word.low(2n, 62n, addr_w), Sd.Word.low(2n, 62n, idx_w), BSp.word_add_low2_zero(out_ptr_w, idx_w, hlow2)),
        Equal.trans(Word(2n), Sd.Word.low(2n, 62n, addr_w), Sd.Word.low(2n, 30n, Sd.Word.low(32n, 32n, addr_w)), WCon{b0, WCon{b1, WNil{}}},
          Equal.sym(Word(2n), Sd.Word.low(2n, 30n, Sd.Word.low(32n, 32n, addr_w)), Sd.Word.low(2n, 62n, addr_w), BSp.low2_of_low32(addr_w)),
          Equal.cong(Word(32n), Word(2n), x => Sd.Word.low(2n, 30n, x), Sd.Word.low(32n, 32n, addr_w), WCon{b0, WCon{b1, rest30}}, hlo)))
      +htag_val = Equal.trans(Word(64n), Word.and(64n, Sm.Sem.reg_get(regs1, 6n+tmp_base), Lo.Lower.w64(3)),
        Word.and(64n, idx_w, Lo.Lower.w64(3)), tag_ex,
        Equal.cong(Word(64n), Word(64n), w => Word.and(64n, w, Lo.Lower.w64(3)), Sm.Sem.reg_get(regs1, 6n+tmp_base), idx_w, hidx1),
        Equal.trans(Word(64n), Word.and(64n, idx_w, Lo.Lower.w64(3)), Sd.Word.cat(2n, 62n, Sd.Word.low(2n, 62n, idx_w), Word.zero(62n)), tag_ex,
          BSp.word_and_3_low2(idx_w),
          Equal.cong(Word(2n), Word(64n), x => Sd.Word.cat(2n, 62n, x, Word.zero(62n)), Sd.Word.low(2n, 62n, idx_w), WCon{b0, WCon{b1, WNil{}}}, hidx_lo2)))
      +e2 = {(%htag_val : BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}},
          regs1, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, 1n+tmp_base, _), mem});
        BSp.exec_to_set(~on_call, 1n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}, regs1, mem)) :
        BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}},
          regs1, mem, Sm.Bir.Step.cont{regs2, mem})}
      +hbit2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 7n+tmp_base), Sm.Sem.reg_get(regs1, 7n+tmp_base), t2_ex,
        Bp.BirP.reg_get_set_other(regs1, 1n+tmp_base, 7n+tmp_base, tag_ex)(BSp.nat_ne_sym(7n+tmp_base, 1n+tmp_base, Bp.BirP.lt_ne(1n+tmp_base, 7n+tmp_base, BSp.nat_lt_plus(5n, 1n+tmp_base)))),
        Bp.BirP.reg_get_set_same(regs, 7n+tmp_base, t2_ex))
      +htag2 = Bp.BirP.reg_get_set_same(regs1, 1n+tmp_base, tag_ex)
      +hbyte2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 4n+tmp_base), Sm.Sem.reg_get(regs1, 4n+tmp_base), Sd.Word.cat(8n, 56n, b, Word.zero(56n)),
        Bp.BirP.reg_get_set_other(regs1, 1n+tmp_base, 4n+tmp_base, tag_ex)(BSp.nat_ne_sym(4n+tmp_base, 1n+tmp_base, Bp.BirP.lt_ne(1n+tmp_base, 4n+tmp_base, BSp.nat_lt_plus(2n, 1n+tmp_base)))),
        Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, 4n+tmp_base), Sm.Sem.reg_get(regs, 4n+tmp_base), Sd.Word.cat(8n, 56n, b, Word.zero(56n)),
          Bp.BirP.reg_get_set_other(regs, 7n+tmp_base, 4n+tmp_base, t2_ex)(Bp.BirP.lt_ne(4n+tmp_base, 7n+tmp_base, BSp.nat_lt_plus(2n, 4n+tmp_base))), hbyte))
      +hrag2 = BSp.regs_agree_below_trans(regs2, regs1, regs, 1n+tmp_base,
        BSp.regs_agree_below_set_above(regs1, 1n+tmp_base, tag_ex, 1n+tmp_base, Bp.BirP.lt_succ_self(1n+tmp_base)),
        BSp.regs_agree_below_set_above(regs, 7n+tmp_base, t2_ex, 1n+tmp_base, BSp.nat_lt_plus(6n, 1n+tmp_base)))
      +h6_2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 6n+tmp_base), Sm.Sem.reg_get(regs1, 6n+tmp_base), Sm.Sem.reg_get(regs, 6n+tmp_base),
        Bp.BirP.reg_get_set_other(regs1, 1n+tmp_base, 6n+tmp_base, tag_ex)(BSp.nat_ne_sym(6n+tmp_base, 1n+tmp_base, Bp.BirP.lt_ne(1n+tmp_base, 6n+tmp_base, BSp.nat_lt_plus(4n, 1n+tmp_base)))),
        Bp.BirP.reg_get_set_other(regs, 7n+tmp_base, 6n+tmp_base, t2_ex)(Bp.BirP.lt_ne(6n+tmp_base, 7n+tmp_base, Bp.BirP.lt_succ_self(6n+tmp_base))))
      BSp.encode_store_byte_sound.join(~on_call, out_ptr_r, tmp_base, regs, regs1, regs2, mem, b0, b1, rest30, addr_w, b,
        hlo, e1, e2, hrag2, h6_2,
        BSp.encode_store_byte_cases(~on_call, tmp_base, regs2, mem, b0, b1, rest30, b, hbit2, htag2, hbyte2, htz))

def BSp.encode_store_byte_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +out_ptr_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +out_ptr_w: Word(64n), +idx_w: Word(64n), +b: Word(8n),
  +hptr_lt: {Nat.is_lt(out_ptr_r, tmp_base) == True{} : Bool},
  +hptr: {Sm.Sem.reg_get(regs, out_ptr_r) == out_ptr_w : Word(64n)},
  +hidx: {Sm.Sem.reg_get(regs, 6n+tmp_base) == idx_w : Word(64n)},
  +hbyte: {Sm.Sem.reg_get(regs, 4n+tmp_base) == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)},
  +hlow2: {Sd.Word.low(2n, 62n, out_ptr_w) == Word.zero(2n) : Word(2n)},
  +hhi: {Sd.Word.high(32n, 32n, Word.add(64n, out_ptr_w, idx_w)) == Word.zero(32n) : Word(32n)},
  htz: BSp.TailZero4(mem, Word.add(64n, out_ptr_w, idx_w))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
  LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.And2(BSp.ExecTo(~on_call, BSp.encode_store_byte_stmt(out_ptr_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem2}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
    LP.LP.And2({Sm.Sem.byte_get(mem2, Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0)) == b : Word(8n)},
    LP.LP.And2(BSp.MemAgreeBelow(mem2, mem, Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0)),
               BSp.TailZero4(mem2, Word.inc(64n, Word.add(64n, out_ptr_w, idx_w)))))))))):
  BSp.encode_store_byte_sound.w32(~on_call, out_ptr_r, tmp_base, regs, mem, out_ptr_w, idx_w, b,
    hptr_lt, hptr, hidx, hbyte, hlow2, hhi, Sd.Word.low(32n, 32n, Word.add(64n, out_ptr_w, idx_w)), {==}, htz)

# Non-overflowing 32-bit write range `[out_ptr_w + idx_w .. out_ptr_w + len_w)`
def BSp.WriteRangeOk(rem: Nat, +out_ptr_w: Word(64n), +idx_w: Word(64n), +len_w: Word(64n)) -> Data:
  match rem:
    case 0n:
      {Cmp.is_lt(Word.cmp(64n, idx_w, len_w)) == False{} : Bool}
    case 1n+m:
      LP.LP.And2({Cmp.is_lt(Word.cmp(64n, idx_w, len_w)) == True{} : Bool},
      LP.LP.And2({Sd.Word.high(32n, 32n, Word.add(64n, out_ptr_w, idx_w)) == Word.zero(32n) : Word(32n)},
      LP.LP.And2({Word.add(64n, out_ptr_w, Word.inc(64n, idx_w)) == Word.inc(64n, Word.add(64n, out_ptr_w, idx_w)) : Word(64n)},
      LP.LP.And2({Sm.Sem.addr32(Word.inc(64n, Word.add(64n, out_ptr_w, idx_w)), 0) == 1n+Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0) : Nat},
                 BSp.WriteRangeOk(m, out_ptr_w, Word.inc(64n, idx_w), len_w)))))

def BSp.word_add_zero_r(n: Nat, a: Word(n)) -> {Word.add(n, a, Word.zero(n)) == a : Word(n)}:
  BSp.word_adc_zero_f(n, a)

# `write_pass` loop soundness by induction on `rem: List<&2, Word(8n)>`!
def BSp.encode_write_while_sound.join_rec(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat,
  +b: Word(8n), +rest: List<&2, Word(8n)>,
  +regs: List<&2, Word(64n)>, +regs_i: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +mem1: List<&2, Word(8n)>,
  +addr_w: Word(64n), +addr_next: Word(64n),
  +hcond: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}}, regs, mem)) == True{} : Bool},
  +haddr_step: {Sm.Sem.addr32(addr_next, 0) == 1n+Sm.Sem.addr32(addr_w, 0) : Nat},
  +e_body: BSp.ExecTo(~on_call, BSp.encode_write_body_stmt(out_ptr_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs_i, mem1}),
  +hrag_i: BSp.RegsAgreeBelow(regs_i, regs, tmp_base),
  +hbyte1: {Sm.Sem.byte_get(mem1, Sm.Sem.addr32(addr_w, 0)) == b : Word(8n)},
  +hag1: BSp.MemAgreeBelow(mem1, mem, Sm.Sem.addr32(addr_w, 0)),
  rec: LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
       LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
         LP.LP.And2(BSp.ExecTo(~on_call,
           Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
             BSp.encode_write_body_stmt(out_ptr_r, tmp_base)}, regs_i, mem1, Sm.Bir.Step.cont{regs_f, mem_f}),
         LP.LP.And2(BSp.RegsAgreeBelow(regs_f, regs_i, tmp_base),
         LP.LP.And2(BSp.MemAgreeBelow(mem_f, mem1, Sm.Sem.addr32(addr_next, 0)),
                    {BSp.slice_bytes(List.length(&2, Word(8n), rest), mem_f, Sm.Sem.addr32(addr_next, 0)) == rest : List<&2, Word(8n)>})))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
        BSp.encode_write_body_stmt(out_ptr_r, tmp_base)}, regs, mem, Sm.Bir.Step.cont{regs_f, mem_f}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs_f, regs, tmp_base),
    LP.LP.And2(BSp.MemAgreeBelow(mem_f, mem, Sm.Sem.addr32(addr_w, 0)),
               {BSp.slice_bytes(1n+List.length(&2, Word(8n), rest), mem_f, Sm.Sem.addr32(addr_w, 0)) == Con{b, rest} : List<&2, Word(8n)>}))))):
  (+regs_f, (+mem_f, (e_rec, (hrag_f, (hag_f_raw, hslice_rest_raw))))) = rec
  +hag_f1 = {(%haddr_step : BSp.MemAgreeBelow(mem_f, mem1, _); hag_f_raw) : BSp.MemAgreeBelow(mem_f, mem1, 1n+Sm.Sem.addr32(addr_w, 0))}
  +hbyte_f1 = BSp.mem_agree_below_get(mem_f, mem1, 1n+Sm.Sem.addr32(addr_w, 0), Sm.Sem.addr32(addr_w, 0), hag_f1, Bp.BirP.lt_succ_self(Sm.Sem.addr32(addr_w, 0)))
  +hag_f0 = BSp.mem_agree_below_weaken(mem_f, mem1, Sm.Sem.addr32(addr_w, 0), 1n+Sm.Sem.addr32(addr_w, 0), BSp.nat_lt_plus(1n, Sm.Sem.addr32(addr_w, 0)), hag_f1)
  +hbyte_f = Equal.trans(Word(8n), Sm.Sem.byte_get(mem_f, Sm.Sem.addr32(addr_w, 0)),
    Sm.Sem.byte_get(mem1, Sm.Sem.addr32(addr_w, 0)), b, hbyte_f1, hbyte1)
  +hslice_rest = {(%haddr_step : {BSp.slice_bytes(List.length(&2, Word(8n), rest), mem_f, _) == rest : List<&2, Word(8n)>}; hslice_rest_raw) :
    {BSp.slice_bytes(List.length(&2, Word(8n), rest), mem_f, 1n+Sm.Sem.addr32(addr_w, 0)) == rest : List<&2, Word(8n)>}}
  +hslice_all = {(%Equal.sym(Word(8n), Sm.Sem.byte_get(mem_f, Sm.Sem.addr32(addr_w, 0)), b, hbyte_f) :
    {Con{_, BSp.slice_bytes(List.length(&2, Word(8n), rest), mem_f, 1n+Sm.Sem.addr32(addr_w, 0))} == Con{b, rest} : List<&2, Word(8n)>};
    Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, xs => Con{b, xs},
      BSp.slice_bytes(List.length(&2, Word(8n), rest), mem_f, 1n+Sm.Sem.addr32(addr_w, 0)), rest, hslice_rest)) :
    {BSp.slice_bytes(1n+List.length(&2, Word(8n), rest), mem_f, Sm.Sem.addr32(addr_w, 0)) == Con{b, rest} : List<&2, Word(8n)>}}
  (regs_f, (mem_f,
    (BSp.exec_to_while_step(~on_call, Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
      BSp.encode_write_body_stmt(out_ptr_r, tmp_base), regs, mem, regs_i, mem1, Sm.Bir.Step.cont{regs_f, mem_f},
      hcond, {==}, e_body, e_rec),
    (BSp.regs_agree_below_trans(regs_f, regs_i, regs, tmp_base, hrag_f, hrag_i),
    (BSp.mem_agree_below_trans(mem_f, mem1, mem, Sm.Sem.addr32(addr_w, 0), hag_f0, hag1), hslice_all)))))

def BSp.encode_write_while_sound.on_store(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat,
  +b: Word(8n), +rest: List<&2, Word(8n)>, +lo: Nat, +hp: Nat,
  +regs: List<&2, Word(64n)>, +regs1: List<&2, Word(64n)>, +regs2: List<&2, Word(64n)>,
  +regs3: List<&2, Word(64n)>, +regs4: List<&2, Word(64n)>, +regs_d: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +out_ptr_w: Word(64n), +idx_w: Word(64n), +len_w: Word(64n), +nxt: Word(64n),
  +hptr_lt: {Nat.is_lt(out_ptr_r, tmp_base) == True{} : Bool},
  +hlen_lt: {Nat.is_lt(out_len_r, tmp_base) == True{} : Bool},
  +hcond: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}}, regs, mem)) == True{} : Bool},
  +hptr: {Sm.Sem.reg_get(regs, out_ptr_r) == out_ptr_w : Word(64n)},
  +hlen: {Sm.Sem.reg_get(regs, out_len_r) == len_w : Word(64n)},
  +hidx: {Sm.Sem.reg_get(regs, 6n+tmp_base) == idx_w : Word(64n)},
  +hidx_d: {Sm.Sem.reg_get(regs_d, 6n+tmp_base) == idx_w : Word(64n)},
  +hcur_d: {Sm.Sem.reg_get(regs_d, tmp_base) == nxt : Word(64n)},
  +hrag_d_0: BSp.RegsAgreeBelow(regs_d, regs, tmp_base),
  +hadd_inc: {Word.add(64n, out_ptr_w, Word.inc(64n, idx_w)) == Word.inc(64n, Word.add(64n, out_ptr_w, idx_w)) : Word(64n)},
  +haddr_inc: {Sm.Sem.addr32(Word.inc(64n, Word.add(64n, out_ptr_w, idx_w)), 0) == 1n+Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0) : Nat},
  +hhp_le: {Nat.is_lt(hp, 1n+Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0)) == True{} : Bool},
  +r_nxt: BSp.ValRelBound(labs, mem, nxt, Pg.Program.bytes(rest), lo, hp),
  +e1: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}}, regs, mem, Sm.Bir.Step.cont{regs1, mem}),
  +e2: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, regs1, mem, Sm.Bir.Step.cont{regs2, mem}),
  +e3: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}}, regs2, mem, Sm.Bir.Step.cont{regs3, mem}),
  +e4: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, regs3, mem, Sm.Bir.Step.cont{regs4, mem}),
  +e_dw: BSp.ExecTo(~on_call, BSp.encode_decode_word_stmt(tmp_base), regs4, mem, Sm.Bir.Step.cont{regs_d, mem}),
  r_sb: LP.LP.Exists2(List<&2, Word(64n)>, regs_s =>
        LP.LP.Exists2(List<&2, Word(8n)>, mem1 =>
          LP.LP.And2(BSp.ExecTo(~on_call, BSp.encode_store_byte_stmt(out_ptr_r, tmp_base), regs_d, mem, Sm.Bir.Step.cont{regs_s, mem1}),
          LP.LP.And2(BSp.RegsAgreeBelow(regs_s, regs_d, 1n+tmp_base),
          LP.LP.And2({Sm.Sem.reg_get(regs_s, 6n+tmp_base) == Sm.Sem.reg_get(regs_d, 6n+tmp_base) : Word(64n)},
          LP.LP.And2({Sm.Sem.byte_get(mem1, Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0)) == b : Word(8n)},
          LP.LP.And2(BSp.MemAgreeBelow(mem1, mem, Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0)),
                     BSp.TailZero4(mem1, Word.inc(64n, Word.add(64n, out_ptr_w, idx_w)))))))))),
  k_rest: @+regs_i: List<&2, Word(64n)> -> @+mem1: List<&2, Word(8n)> ->
    BSp.ValRelBound(labs, mem1, Sm.Sem.reg_get(regs_i, tmp_base), Pg.Program.bytes(rest), lo, hp) ->
    {Sm.Sem.reg_get(regs_i, out_ptr_r) == out_ptr_w : Word(64n)} ->
    {Sm.Sem.reg_get(regs_i, out_len_r) == len_w : Word(64n)} ->
    {Sm.Sem.reg_get(regs_i, 6n+tmp_base) == Word.inc(64n, idx_w) : Word(64n)} ->
    {Nat.is_lt(hp, 1n+Sm.Sem.addr32(Word.add(64n, out_ptr_w, Word.inc(64n, idx_w)), 0)) == True{} : Bool} ->
    BSp.TailZero4(mem1, Word.add(64n, out_ptr_w, Word.inc(64n, idx_w))) ->
    LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
      LP.LP.And2(BSp.ExecTo(~on_call,
        Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
          BSp.encode_write_body_stmt(out_ptr_r, tmp_base)}, regs_i, mem1, Sm.Bir.Step.cont{regs_f, mem_f}),
      LP.LP.And2(BSp.RegsAgreeBelow(regs_f, regs_i, tmp_base),
      LP.LP.And2(BSp.MemAgreeBelow(mem_f, mem1, Sm.Sem.addr32(Word.add(64n, out_ptr_w, Word.inc(64n, idx_w)), 0)),
                 {BSp.slice_bytes(List.length(&2, Word(8n), rest), mem_f, Sm.Sem.addr32(Word.add(64n, out_ptr_w, Word.inc(64n, idx_w)), 0)) == rest : List<&2, Word(8n)>})))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
        BSp.encode_write_body_stmt(out_ptr_r, tmp_base)}, regs, mem, Sm.Bir.Step.cont{regs_f, mem_f}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs_f, regs, tmp_base),
    LP.LP.And2(BSp.MemAgreeBelow(mem_f, mem, Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0)),
               {BSp.slice_bytes(1n+List.length(&2, Word(8n), rest), mem_f, Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0)) == Con{b, rest} : List<&2, Word(8n)>}))))):
  (+regs_s, (+mem1, (e_sb, (+hrag_s, (h6_s, (hbyte1, (+hag1, htz1))))))) = r_sb
  +addr_w = Word.add(64n, out_ptr_w, idx_w)
  +addr_next = Word.add(64n, out_ptr_w, Word.inc(64n, idx_w))
  +idx_next = Word.inc(64n, idx_w)
  +regs_i = Sm.Sem.reg_set(regs_s, 6n+tmp_base, idx_next)
  +hidx_s = Equal.trans(Word(64n), Sm.Sem.reg_get(regs_s, 6n+tmp_base), Sm.Sem.reg_get(regs_d, 6n+tmp_base), idx_w, h6_s, hidx_d)
  +hinc_val = Equal.trans(Word(64n), Word.add(64n, Sm.Sem.reg_get(regs_s, 6n+tmp_base), Lo.Lower.w64(1)),
    Word.add(64n, idx_w, Lo.Lower.w64(1)), idx_next,
    Equal.cong(Word(64n), Word(64n), w => Word.add(64n, w, Lo.Lower.w64(1)), Sm.Sem.reg_get(regs_s, 6n+tmp_base), idx_w, hidx_s),
    BSp.word_add_one_eq_inc(idx_w))
  +s_inc = {Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}} : Ir.Bir.Stmt}
  +e_inc = {(%hinc_val : BSp.ExecTo(~on_call, s_inc, regs_s, mem1, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs_s, 6n+tmp_base, _), mem1});
    BSp.exec_to_set(~on_call, 6n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}, regs_s, mem1)) :
    BSp.ExecTo(~on_call, s_inc, regs_s, mem1, Sm.Bir.Step.cont{regs_i, mem1})}
  +s_sb_inc = {Ir.Bir.Stmt.seq{BSp.encode_store_byte_stmt(out_ptr_r, tmp_base), s_inc} : Ir.Bir.Stmt}
  +s_dw_t = {Ir.Bir.Stmt.seq{BSp.encode_decode_word_stmt(tmp_base), s_sb_inc} : Ir.Bir.Stmt}
  +s_4t = {Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, s_dw_t} : Ir.Bir.Stmt}
  +s_3t = {Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}}, s_4t} : Ir.Bir.Stmt}
  +s_2t = {Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, s_3t} : Ir.Bir.Stmt}
  +e_body = BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}}, s_2t,
    regs, mem, regs1, mem, Sm.Bir.Step.cont{regs_i, mem1}, {==}, e1,
    BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, s_3t,
      regs1, mem, regs2, mem, Sm.Bir.Step.cont{regs_i, mem1}, {==}, e2,
      BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}}, s_4t,
        regs2, mem, regs3, mem, Sm.Bir.Step.cont{regs_i, mem1}, {==}, e3,
        BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, s_dw_t,
          regs3, mem, regs4, mem, Sm.Bir.Step.cont{regs_i, mem1}, {==}, e4,
          BSp.exec_to_seq(~on_call, BSp.encode_decode_word_stmt(tmp_base), s_sb_inc,
            regs4, mem, regs_d, mem, Sm.Bir.Step.cont{regs_i, mem1}, {==}, e_dw,
            BSp.exec_to_seq(~on_call, BSp.encode_store_byte_stmt(out_ptr_r, tmp_base), s_inc,
              regs_d, mem, regs_s, mem1, Sm.Bir.Step.cont{regs_i, mem1}, {==}, e_sb, e_inc))))))
  +hrag_s_0 = BSp.regs_agree_below_weaken(regs_s, regs_d, tmp_base, 1n+tmp_base, BSp.nat_lt_plus(1n, tmp_base), hrag_s)
  +hrag_i_d = BSp.regs_agree_below_trans(regs_i, regs_s, regs_d, tmp_base,
    BSp.regs_agree_below_set_above(regs_s, 6n+tmp_base, idx_next, tmp_base, BSp.nat_lt_plus(6n, tmp_base)), hrag_s_0)
  +hrag_i = BSp.regs_agree_below_trans(regs_i, regs_d, regs, tmp_base, hrag_i_d, hrag_d_0)
  +hcur_i = Equal.trans(Word(64n), Sm.Sem.reg_get(regs_i, tmp_base), Sm.Sem.reg_get(regs_s, tmp_base), nxt,
    Bp.BirP.reg_get_set_other(regs_s, 6n+tmp_base, tmp_base, idx_next)(Bp.BirP.lt_ne(tmp_base, 6n+tmp_base, BSp.nat_lt_plus(5n, tmp_base))),
    Equal.trans(Word(64n), Sm.Sem.reg_get(regs_s, tmp_base), Sm.Sem.reg_get(regs_d, tmp_base), nxt,
      BSp.regs_agree_below_get(regs_s, regs_d, 1n+tmp_base, tmp_base, hrag_s, Bp.BirP.lt_succ_self(tmp_base)), hcur_d))
  +hptr_i = Equal.trans(Word(64n), Sm.Sem.reg_get(regs_i, out_ptr_r), Sm.Sem.reg_get(regs, out_ptr_r), out_ptr_w,
    BSp.regs_agree_below_get(regs_i, regs, tmp_base, out_ptr_r, hrag_i, hptr_lt), hptr)
  +hlen_i = Equal.trans(Word(64n), Sm.Sem.reg_get(regs_i, out_len_r), Sm.Sem.reg_get(regs, out_len_r), len_w,
    BSp.regs_agree_below_get(regs_i, regs, tmp_base, out_len_r, hrag_i, hlen_lt), hlen)
  +hidx_i = Bp.BirP.reg_get_set_same(regs_s, 6n+tmp_base, idx_next)
  +hag_hp = BSp.mem_agree_below_weaken(mem1, mem, hp, Sm.Sem.addr32(addr_w, 0), hhp_le, hag1)
  +r_nxt1 = BSp.val_rel_bound_frame_below(labs, mem, mem1, Pg.Program.bytes(rest), nxt, lo, hp, hag_hp, r_nxt)
  +r_cur1 = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs_i, tmp_base), nxt, hcur_i) :
    BSp.ValRelBound(labs, mem1, _, Pg.Program.bytes(rest), lo, hp); r_nxt1) :
    BSp.ValRelBound(labs, mem1, Sm.Sem.reg_get(regs_i, tmp_base), Pg.Program.bytes(rest), lo, hp)}
  +haddr_step = Equal.trans(Nat, Sm.Sem.addr32(addr_next, 0), Sm.Sem.addr32(Word.inc(64n, addr_w), 0), 1n+Sm.Sem.addr32(addr_w, 0),
    Equal.cong(Word(64n), Nat, w => Sm.Sem.addr32(w, 0), addr_next, Word.inc(64n, addr_w), hadd_inc), haddr_inc)
  +hhp_next = {(%Equal.sym(Nat, Sm.Sem.addr32(addr_next, 0), 1n+Sm.Sem.addr32(addr_w, 0), haddr_step) :
    {Nat.is_lt(hp, 1n+_) == True{} : Bool};
    Bp.BirP.lt_step(hp, 1n+Sm.Sem.addr32(addr_w, 0), hhp_le)) :
    {Nat.is_lt(hp, 1n+Sm.Sem.addr32(addr_next, 0)) == True{} : Bool}}
  +htz_next = {(%Equal.sym(Word(64n), addr_next, Word.inc(64n, addr_w), hadd_inc) : BSp.TailZero4(mem1, _); htz1) :
    BSp.TailZero4(mem1, addr_next)}
  BSp.encode_write_while_sound.join_rec(~on_call, out_ptr_r, out_len_r, tmp_base, b, rest,
    regs, regs_i, mem, mem1, addr_w, addr_next, hcond, haddr_step, e_body, hrag_i, hbyte1, hag1,
    k_rest(regs_i, mem1, r_cur1, hptr_i, hlen_i, hidx_i, hhp_next, htz_next))

def BSp.encode_write_while_sound.on_dw(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat,
  +b: Word(8n), +rest: List<&2, Word(8n)>, +lo: Nat, +hp: Nat,
  +regs: List<&2, Word(64n)>, +regs1: List<&2, Word(64n)>, +regs2: List<&2, Word(64n)>,
  +regs3: List<&2, Word(64n)>, +regs4: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +out_ptr_w: Word(64n), +idx_w: Word(64n), +len_w: Word(64n), +nxt: Word(64n),
  +hptr_lt: {Nat.is_lt(out_ptr_r, tmp_base) == True{} : Bool},
  +hlen_lt: {Nat.is_lt(out_len_r, tmp_base) == True{} : Bool},
  +hcond: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}}, regs, mem)) == True{} : Bool},
  +hptr: {Sm.Sem.reg_get(regs, out_ptr_r) == out_ptr_w : Word(64n)},
  +hlen: {Sm.Sem.reg_get(regs, out_len_r) == len_w : Word(64n)},
  +hidx: {Sm.Sem.reg_get(regs, 6n+tmp_base) == idx_w : Word(64n)},
  +hlow2: {Sd.Word.low(2n, 62n, out_ptr_w) == Word.zero(2n) : Word(2n)},
  +hhi: {Sd.Word.high(32n, 32n, Word.add(64n, out_ptr_w, idx_w)) == Word.zero(32n) : Word(32n)},
  +hadd_inc: {Word.add(64n, out_ptr_w, Word.inc(64n, idx_w)) == Word.inc(64n, Word.add(64n, out_ptr_w, idx_w)) : Word(64n)},
  +haddr_inc: {Sm.Sem.addr32(Word.inc(64n, Word.add(64n, out_ptr_w, idx_w)), 0) == 1n+Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0) : Nat},
  +hhp_le: {Nat.is_lt(hp, 1n+Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0)) == True{} : Bool},
  +htz: BSp.TailZero4(mem, Word.add(64n, out_ptr_w, idx_w)),
  +r_nxt: BSp.ValRelBound(labs, mem, nxt, Pg.Program.bytes(rest), lo, hp),
  +hrag4: BSp.RegsAgreeBelow(regs4, regs, tmp_base),
  +hcur4: {Sm.Sem.reg_get(regs4, tmp_base) == nxt : Word(64n)},
  +hidx4: {Sm.Sem.reg_get(regs4, 6n+tmp_base) == idx_w : Word(64n)},
  +e1: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}}, regs, mem, Sm.Bir.Step.cont{regs1, mem}),
  +e2: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, regs1, mem, Sm.Bir.Step.cont{regs2, mem}),
  +e3: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}}, regs2, mem, Sm.Bir.Step.cont{regs3, mem}),
  +e4: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, regs3, mem, Sm.Bir.Step.cont{regs4, mem}),
  r_dw: LP.LP.Exists2(List<&2, Word(64n)>, regs_d =>
          LP.LP.And2(BSp.ExecTo(~on_call, BSp.encode_decode_word_stmt(tmp_base), regs4, mem, Sm.Bir.Step.cont{regs_d, mem}),
          LP.LP.And2(BSp.RegsAgreeBelow(regs_d, regs4, 1n+tmp_base),
          LP.LP.And2({Sm.Sem.reg_get(regs_d, 6n+tmp_base) == Sm.Sem.reg_get(regs4, 6n+tmp_base) : Word(64n)},
                     {Sm.Sem.reg_get(regs_d, 4n+tmp_base) == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)})))),
  k_rest: @+regs_i: List<&2, Word(64n)> -> @+mem1: List<&2, Word(8n)> ->
    BSp.ValRelBound(labs, mem1, Sm.Sem.reg_get(regs_i, tmp_base), Pg.Program.bytes(rest), lo, hp) ->
    {Sm.Sem.reg_get(regs_i, out_ptr_r) == out_ptr_w : Word(64n)} ->
    {Sm.Sem.reg_get(regs_i, out_len_r) == len_w : Word(64n)} ->
    {Sm.Sem.reg_get(regs_i, 6n+tmp_base) == Word.inc(64n, idx_w) : Word(64n)} ->
    {Nat.is_lt(hp, 1n+Sm.Sem.addr32(Word.add(64n, out_ptr_w, Word.inc(64n, idx_w)), 0)) == True{} : Bool} ->
    BSp.TailZero4(mem1, Word.add(64n, out_ptr_w, Word.inc(64n, idx_w))) ->
    LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
      LP.LP.And2(BSp.ExecTo(~on_call,
        Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
          BSp.encode_write_body_stmt(out_ptr_r, tmp_base)}, regs_i, mem1, Sm.Bir.Step.cont{regs_f, mem_f}),
      LP.LP.And2(BSp.RegsAgreeBelow(regs_f, regs_i, tmp_base),
      LP.LP.And2(BSp.MemAgreeBelow(mem_f, mem1, Sm.Sem.addr32(Word.add(64n, out_ptr_w, Word.inc(64n, idx_w)), 0)),
                 {BSp.slice_bytes(List.length(&2, Word(8n), rest), mem_f, Sm.Sem.addr32(Word.add(64n, out_ptr_w, Word.inc(64n, idx_w)), 0)) == rest : List<&2, Word(8n)>})))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
        BSp.encode_write_body_stmt(out_ptr_r, tmp_base)}, regs, mem, Sm.Bir.Step.cont{regs_f, mem_f}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs_f, regs, tmp_base),
    LP.LP.And2(BSp.MemAgreeBelow(mem_f, mem, Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0)),
               {BSp.slice_bytes(1n+List.length(&2, Word(8n), rest), mem_f, Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0)) == Con{b, rest} : List<&2, Word(8n)>}))))):
  (+regs_d, (e_dw, (+hrag_d, (h6_d, hbyte_d)))) = r_dw
  +hrag_d_0 = BSp.regs_agree_below_trans(regs_d, regs4, regs, tmp_base,
    BSp.regs_agree_below_weaken(regs_d, regs4, tmp_base, 1n+tmp_base, BSp.nat_lt_plus(1n, tmp_base), hrag_d), hrag4)
  +hptr_d = Equal.trans(Word(64n), Sm.Sem.reg_get(regs_d, out_ptr_r), Sm.Sem.reg_get(regs, out_ptr_r), out_ptr_w,
    BSp.regs_agree_below_get(regs_d, regs, tmp_base, out_ptr_r, hrag_d_0, hptr_lt), hptr)
  +hidx_d = Equal.trans(Word(64n), Sm.Sem.reg_get(regs_d, 6n+tmp_base), Sm.Sem.reg_get(regs4, 6n+tmp_base), idx_w, h6_d, hidx4)
  +hcur_d = Equal.trans(Word(64n), Sm.Sem.reg_get(regs_d, tmp_base), Sm.Sem.reg_get(regs4, tmp_base), nxt,
    BSp.regs_agree_below_get(regs_d, regs4, 1n+tmp_base, tmp_base, hrag_d, Bp.BirP.lt_succ_self(tmp_base)), hcur4)
  BSp.encode_write_while_sound.on_store(~on_call, labs, out_ptr_r, out_len_r, tmp_base, b, rest, lo, hp,
    regs, regs1, regs2, regs3, regs4, regs_d, mem, out_ptr_w, idx_w, len_w, nxt,
    hptr_lt, hlen_lt, hcond, hptr, hlen, hidx, hidx_d, hcur_d, hrag_d_0, hadd_inc, haddr_inc, hhp_le, r_nxt,
    e1, e2, e3, e4, e_dw,
    BSp.encode_store_byte_sound(~on_call, out_ptr_r, tmp_base, regs_d, mem, out_ptr_w, idx_w, b,
      hptr_lt, hptr_d, hidx_d, hbyte_d, hlow2, hhi, htz),
    k_rest)

def BSp.encode_write_while_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.LabsHasCodec(labs),
  +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat,
  rem: List<&2, Word(8n)>, +lo: Nat, +hp: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +out_ptr_w: Word(64n), +idx_w: Word(64n), +len_w: Word(64n),
  +hptr_lt: {Nat.is_lt(out_ptr_r, tmp_base) == True{} : Bool},
  +hlen_lt: {Nat.is_lt(out_len_r, tmp_base) == True{} : Bool},
  +hlow2: {Sd.Word.low(2n, 62n, out_ptr_w) == Word.zero(2n) : Word(2n)},
  hrel: BSp.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, tmp_base), Pg.Program.bytes(rem), lo, hp),
  +hptr: {Sm.Sem.reg_get(regs, out_ptr_r) == out_ptr_w : Word(64n)},
  +hlen: {Sm.Sem.reg_get(regs, out_len_r) == len_w : Word(64n)},
  +hidx: {Sm.Sem.reg_get(regs, 6n+tmp_base) == idx_w : Word(64n)},
  +hhp_le: {Nat.is_lt(hp, 1n+Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0)) == True{} : Bool},
  htz: BSp.TailZero4(mem, Word.add(64n, out_ptr_w, idx_w)),
  hrange: BSp.WriteRangeOk(List.length(&2, Word(8n), rem), out_ptr_w, idx_w, len_w)
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
        BSp.encode_write_body_stmt(out_ptr_r, tmp_base)}, regs, mem, Sm.Bir.Step.cont{regs_f, mem_f}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs_f, regs, tmp_base),
    LP.LP.And2(BSp.MemAgreeBelow(mem_f, mem, Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0)),
               {BSp.slice_bytes(List.length(&2, Word(8n), rem), mem_f, Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0)) == rem : List<&2, Word(8n)>}))))):
  (hl_unit, (hl_false, (hl_true, (_, (_, (hl_wnil, hl_wcon)))))) = hlabs
  match rem:
    case Nil{}:
      +hcond = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs, 6n+tmp_base), idx_w, hidx) :
        {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, _, Sm.Sem.reg_get(regs, out_len_r))))) == False{} : Bool};
        %Equal.sym(Word(64n), Sm.Sem.reg_get(regs, out_len_r), len_w, hlen) :
        {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, idx_w, _)))) == False{} : Bool};
        Equal.cong(Bool, Bool, c => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(c)), Cmp.is_lt(Word.cmp(64n, idx_w, len_w)), False{}, hrange)) :
        {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}}, regs, mem)) == False{} : Bool}}
      (regs, (mem, (BSp.exec_to_while_done(~on_call,
        Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
        BSp.encode_write_body_stmt(out_ptr_r, tmp_base), regs, mem, hcond),
        (BSp.regs_agree_below_refl(regs, tmp_base),
        (BSp.mem_agree_below_refl(mem, Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0)), {==})))))
    case Con{+b, +rest}:
      (_, (_, (_, (_, (_, (_, (_, (_, r_fs1)))))))) = hrel
      (_, (_, (_, (_, (_, (_, (_, (r_wb, r_fs2)))))))) = r_fs1
      (_, (_, (_, (_, (_, (_, (_, (r_nxt, _)))))))) = r_fs2
      (hlt_t, (hhi, (hadd_inc, (haddr_inc, hrange_rest)))) = hrange
      +cur = Sm.Sem.reg_get(regs, tmp_base)
      +fs1 = Sm.Sem.load64(mem, Sm.Sem.addr32(cur, 16))
      +wv = Sm.Sem.load64(mem, Sm.Sem.addr32(fs1, 8))
      +fs2 = Sm.Sem.load64(mem, Sm.Sem.addr32(fs1, 16))
      +nxt = Sm.Sem.load64(mem, Sm.Sem.addr32(fs2, 8))
      +regs1 = Sm.Sem.reg_set(regs, 2n+tmp_base, fs1)
      +regs2 = Sm.Sem.reg_set(regs1, 3n+tmp_base, wv)
      +regs3 = Sm.Sem.reg_set(regs2, 2n+tmp_base, fs2)
      +regs4 = Sm.Sem.reg_set(regs3, tmp_base, nxt)
      +hcond = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs, 6n+tmp_base), idx_w, hidx) :
        {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, _, Sm.Sem.reg_get(regs, out_len_r))))) == True{} : Bool};
        %Equal.sym(Word(64n), Sm.Sem.reg_get(regs, out_len_r), len_w, hlen) :
        {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, idx_w, _)))) == True{} : Bool};
        Equal.cong(Bool, Bool, c => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(c)), Cmp.is_lt(Word.cmp(64n, idx_w, len_w)), True{}, hlt_t)) :
        {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}}, regs, mem)) == True{} : Bool}}
      +e1 = BSp.exec_to_set(~on_call, 2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}, regs, mem)
      +hfs1_1 = Bp.BirP.reg_get_set_same(regs, 2n+tmp_base, fs1)
      +e2 = {(%Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 8)), Sm.Sem.reg_get(regs1, 2n+tmp_base), fs1, hfs1_1) :
        BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, regs1, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, 3n+tmp_base, _), mem});
        BSp.exec_to_set(~on_call, 3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}, regs1, mem)) :
        BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, regs1, mem, Sm.Bir.Step.cont{regs2, mem})}
      +hfs1_2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 2n+tmp_base), Sm.Sem.reg_get(regs1, 2n+tmp_base), fs1,
        Bp.BirP.reg_get_set_other(regs1, 3n+tmp_base, 2n+tmp_base, wv)(Bp.BirP.lt_ne(2n+tmp_base, 3n+tmp_base, Bp.BirP.lt_succ_self(2n+tmp_base))), hfs1_1)
      +e3 = {(%Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 16)), Sm.Sem.reg_get(regs2, 2n+tmp_base), fs1, hfs1_2) :
        BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}}, regs2, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs2, 2n+tmp_base, _), mem});
        BSp.exec_to_set(~on_call, 2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, regs2, mem)) :
        BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}}, regs2, mem, Sm.Bir.Step.cont{regs3, mem})}
      +hfs2_3 = Bp.BirP.reg_get_set_same(regs2, 2n+tmp_base, fs2)
      +e4 = {(%Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 8)), Sm.Sem.reg_get(regs3, 2n+tmp_base), fs2, hfs2_3) :
        BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, regs3, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs3, tmp_base, _), mem});
        BSp.exec_to_set(~on_call, tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}, regs3, mem)) :
        BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, regs3, mem, Sm.Bir.Step.cont{regs4, mem})}
      +hrag4 = BSp.regs_agree_below_trans(regs4, regs3, regs, tmp_base,
        BSp.regs_agree_below_set_above(regs3, tmp_base, nxt, tmp_base, Bp.BirP.lt_succ_self(tmp_base)),
        BSp.regs_agree_below_trans(regs3, regs2, regs, tmp_base,
          BSp.regs_agree_below_set_above(regs2, 2n+tmp_base, fs2, tmp_base, BSp.nat_lt_plus(2n, tmp_base)),
          BSp.regs_agree_below_trans(regs2, regs1, regs, tmp_base,
            BSp.regs_agree_below_set_above(regs1, 3n+tmp_base, wv, tmp_base, BSp.nat_lt_plus(3n, tmp_base)),
            BSp.regs_agree_below_set_above(regs, 2n+tmp_base, fs1, tmp_base, BSp.nat_lt_plus(2n, tmp_base)))))
      +hcur4 = Bp.BirP.reg_get_set_same(regs3, tmp_base, nxt)
      +hidx4 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs4, 6n+tmp_base), Sm.Sem.reg_get(regs3, 6n+tmp_base), idx_w,
        Bp.BirP.reg_get_set_other(regs3, tmp_base, 6n+tmp_base, nxt)(BSp.nat_ne_sym(6n+tmp_base, tmp_base, Bp.BirP.lt_ne(tmp_base, 6n+tmp_base, BSp.nat_lt_plus(5n, tmp_base)))),
        Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, 6n+tmp_base), Sm.Sem.reg_get(regs2, 6n+tmp_base), idx_w,
          Bp.BirP.reg_get_set_other(regs2, 2n+tmp_base, 6n+tmp_base, fs2)(BSp.nat_ne_sym(6n+tmp_base, 2n+tmp_base, Bp.BirP.lt_ne(2n+tmp_base, 6n+tmp_base, BSp.nat_lt_plus(3n, 2n+tmp_base)))),
          Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 6n+tmp_base), Sm.Sem.reg_get(regs1, 6n+tmp_base), idx_w,
            Bp.BirP.reg_get_set_other(regs1, 3n+tmp_base, 6n+tmp_base, wv)(BSp.nat_ne_sym(6n+tmp_base, 3n+tmp_base, Bp.BirP.lt_ne(3n+tmp_base, 6n+tmp_base, BSp.nat_lt_plus(2n, 3n+tmp_base)))),
            Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, 6n+tmp_base), Sm.Sem.reg_get(regs, 6n+tmp_base), idx_w,
              Bp.BirP.reg_get_set_other(regs, 2n+tmp_base, 6n+tmp_base, fs1)(BSp.nat_ne_sym(6n+tmp_base, 2n+tmp_base, Bp.BirP.lt_ne(2n+tmp_base, 6n+tmp_base, BSp.nat_lt_plus(3n, 2n+tmp_base)))),
              hidx))))
      +hw4 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs4, 3n+tmp_base), Sm.Sem.reg_get(regs3, 3n+tmp_base), wv,
        Bp.BirP.reg_get_set_other(regs3, tmp_base, 3n+tmp_base, nxt)(BSp.nat_ne_sym(3n+tmp_base, tmp_base, Bp.BirP.lt_ne(tmp_base, 3n+tmp_base, BSp.nat_lt_plus(2n, tmp_base)))),
        Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, 3n+tmp_base), Sm.Sem.reg_get(regs2, 3n+tmp_base), wv,
          Bp.BirP.reg_get_set_other(regs2, 2n+tmp_base, 3n+tmp_base, fs2)(BSp.nat_ne_sym(3n+tmp_base, 2n+tmp_base, Bp.BirP.lt_ne(2n+tmp_base, 3n+tmp_base, Bp.BirP.lt_succ_self(2n+tmp_base)))),
          Bp.BirP.reg_get_set_same(regs1, 3n+tmp_base, wv)))
      +r_w4 = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs4, 3n+tmp_base), wv, hw4) : LP.LP.ValRel(labs, mem, _, Pg.Program.word(8n, b));
        BSp.val_rel_bound_to_lp(labs, mem, Pg.Program.word(8n, b), wv, lo, hp, r_wb)) :
        LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs4, 3n+tmp_base), Pg.Program.word(8n, b))}
      BSp.encode_write_while_sound.on_dw(~on_call, labs, out_ptr_r, out_len_r, tmp_base, b, rest, lo, hp,
        regs, regs1, regs2, regs3, regs4, mem, out_ptr_w, idx_w, len_w, nxt,
        hptr_lt, hlen_lt, hcond, hptr, hlen, hidx, hlow2, hhi, hadd_inc, haddr_inc, hhp_le, htz, r_nxt,
        hrag4, hcur4, hidx4, e1, e2, e3, e4,
        BSp.encode_decode_word_sound(~on_call, labs, hl_unit, hl_false, hl_true, hl_wnil, hl_wcon, tmp_base, b, regs4, mem, r_w4),
        +regs_i => +mem1 => hr1 => hp1 => hl1 => hi1 => hhp1 => htz1 =>
          BSp.encode_write_while_sound(~on_call, labs, hlabs, out_ptr_r, out_len_r, tmp_base, rest, lo, hp,
            regs_i, mem1, out_ptr_w, Word.inc(64n, idx_w), len_w, hptr_lt, hlen_lt, hlow2,
            hr1, hp1, hl1, hi1, hhp1, htz1, hrange_rest))

# Full `write_pass` soundness!
def BSp.encode_write_pass_sound.join(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +val_r: Nat, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat,
  +out: List<&2, Word(8n)>, +out_ptr_w: Word(64n),
  +regs: List<&2, Word(64n)>, +regs1: List<&2, Word(64n)>, +regs2: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +e1: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{val_r}}, regs, mem, Sm.Bir.Step.cont{regs1, mem}),
  +e2: BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}, regs1, mem, Sm.Bir.Step.cont{regs2, mem}),
  +hrag2: BSp.RegsAgreeBelow(regs2, regs, tmp_base),
  r_wh: LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
        LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
          LP.LP.And2(BSp.ExecTo(~on_call,
            Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
              BSp.encode_write_body_stmt(out_ptr_r, tmp_base)}, regs2, mem, Sm.Bir.Step.cont{regs_f, mem_f}),
          LP.LP.And2(BSp.RegsAgreeBelow(regs_f, regs2, tmp_base),
          LP.LP.And2(BSp.MemAgreeBelow(mem_f, mem, Sm.Sem.addr32(Word.add(64n, out_ptr_w, Word.zero(64n)), 0)),
                     {BSp.slice_bytes(List.length(&2, Word(8n), out), mem_f, Sm.Sem.addr32(Word.add(64n, out_ptr_w, Word.zero(64n)), 0)) == out : List<&2, Word(8n)>})))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.ExecTo(~on_call, BSp.encode_write_pass_stmt(val_r, out_ptr_r, out_len_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem_f}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs_f, regs, tmp_base),
    LP.LP.And2(BSp.MemAgreeBelow(mem_f, mem, Sm.Sem.addr32(out_ptr_w, 0)),
               {BSp.slice_bytes(List.length(&2, Word(8n), out), mem_f, Sm.Sem.addr32(out_ptr_w, 0)) == out : List<&2, Word(8n)>}))))):
  (+regs_f, (+mem_f, (e_wh, (hrag_f, (hag_raw, hslice_raw))))) = r_wh
  +hadd0 = BSp.word_add_zero_r(64n, out_ptr_w)
  +haddr0 = Equal.cong(Word(64n), Nat, w => Sm.Sem.addr32(w, 0), Word.add(64n, out_ptr_w, Word.zero(64n)), out_ptr_w, hadd0)
  +hag_f = {(%haddr0 : BSp.MemAgreeBelow(mem_f, mem, _); hag_raw) : BSp.MemAgreeBelow(mem_f, mem, Sm.Sem.addr32(out_ptr_w, 0))}
  +hslice_f = {(%haddr0 : {BSp.slice_bytes(List.length(&2, Word(8n), out), mem_f, _) == out : List<&2, Word(8n)>}; hslice_raw) :
    {BSp.slice_bytes(List.length(&2, Word(8n), out), mem_f, Sm.Sem.addr32(out_ptr_w, 0)) == out : List<&2, Word(8n)>}}
  +s_wh = {Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
    BSp.encode_write_body_stmt(out_ptr_r, tmp_base)} : Ir.Bir.Stmt}
  (regs_f, (mem_f,
    (BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{val_r}},
      Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}, s_wh},
      regs, mem, regs1, mem, Sm.Bir.Step.cont{regs_f, mem_f}, {==}, e1,
      BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}, s_wh,
        regs1, mem, regs2, mem, Sm.Bir.Step.cont{regs_f, mem_f}, {==}, e2, e_wh)),
    (BSp.regs_agree_below_trans(regs_f, regs2, regs, tmp_base, hrag_f, hrag2), (hag_f, hslice_f)))))

def BSp.encode_write_pass_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.LabsHasCodec(labs),
  +val_r: Nat, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat,
  +out: List<&2, Word(8n)>, +lo: Nat, +hp: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +out_ptr_w: Word(64n), +len_w: Word(64n),
  +hptr_lt: {Nat.is_lt(out_ptr_r, tmp_base) == True{} : Bool},
  +hlen_lt: {Nat.is_lt(out_len_r, tmp_base) == True{} : Bool},
  +hlow2: {Sd.Word.low(2n, 62n, out_ptr_w) == Word.zero(2n) : Word(2n)},
  +hrel: BSp.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, val_r), Pg.Program.bytes(out), lo, hp),
  +hptr: {Sm.Sem.reg_get(regs, out_ptr_r) == out_ptr_w : Word(64n)},
  +hlen: {Sm.Sem.reg_get(regs, out_len_r) == len_w : Word(64n)},
  +hhp_le: {Nat.is_lt(hp, 1n+Sm.Sem.addr32(out_ptr_w, 0)) == True{} : Bool},
  hrange: BSp.WriteRangeOk(List.length(&2, Word(8n), out), out_ptr_w, Word.zero(64n), len_w)
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.ExecTo(~on_call, BSp.encode_write_pass_stmt(val_r, out_ptr_r, out_len_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem_f}),
    LP.LP.And2(BSp.RegsAgreeBelow(regs_f, regs, tmp_base),
    LP.LP.And2(BSp.MemAgreeBelow(mem_f, mem, Sm.Sem.addr32(out_ptr_w, 0)),
               {BSp.slice_bytes(List.length(&2, Word(8n), out), mem_f, Sm.Sem.addr32(out_ptr_w, 0)) == out : List<&2, Word(8n)>}))))):
  +v = Sm.Sem.reg_get(regs, val_r)
  +regs1 = Sm.Sem.reg_set(regs, tmp_base, v)
  +regs2 = Sm.Sem.reg_set(regs1, 6n+tmp_base, Word.zero(64n))
  +e1 = BSp.exec_to_set(~on_call, tmp_base, Ir.Bir.Expr.get{val_r}, regs, mem)
  +e2 = BSp.exec_to_set(~on_call, 6n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}, regs1, mem)
  +hrag2 = BSp.regs_agree_below_trans(regs2, regs1, regs, tmp_base,
    BSp.regs_agree_below_set_above(regs1, 6n+tmp_base, Word.zero(64n), tmp_base, BSp.nat_lt_plus(6n, tmp_base)),
    BSp.regs_agree_below_set_above(regs, tmp_base, v, tmp_base, Bp.BirP.lt_succ_self(tmp_base)))
  +hcur2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, tmp_base), Sm.Sem.reg_get(regs1, tmp_base), v,
    Bp.BirP.reg_get_set_other(regs1, 6n+tmp_base, tmp_base, Word.zero(64n))(Bp.BirP.lt_ne(tmp_base, 6n+tmp_base, BSp.nat_lt_plus(5n, tmp_base))),
    Bp.BirP.reg_get_set_same(regs, tmp_base, v))
  +hrel2 = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs2, tmp_base), v, hcur2) : BSp.ValRelBound(labs, mem, _, Pg.Program.bytes(out), lo, hp); hrel) :
    BSp.ValRelBound(labs, mem, Sm.Sem.reg_get(regs2, tmp_base), Pg.Program.bytes(out), lo, hp)}
  +hptr2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, out_ptr_r), Sm.Sem.reg_get(regs, out_ptr_r), out_ptr_w,
    BSp.regs_agree_below_get(regs2, regs, tmp_base, out_ptr_r, hrag2, hptr_lt), hptr)
  +hlen2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, out_len_r), Sm.Sem.reg_get(regs, out_len_r), len_w,
    BSp.regs_agree_below_get(regs2, regs, tmp_base, out_len_r, hrag2, hlen_lt), hlen)
  +hadd0 = BSp.word_add_zero_r(64n, out_ptr_w)
  +haddr0 = Equal.cong(Word(64n), Nat, w => Sm.Sem.addr32(w, 0), Word.add(64n, out_ptr_w, Word.zero(64n)), out_ptr_w, hadd0)
  +hhp0 = {(%Equal.sym(Nat, Sm.Sem.addr32(Word.add(64n, out_ptr_w, Word.zero(64n)), 0), Sm.Sem.addr32(out_ptr_w, 0), haddr0) :
    {Nat.is_lt(hp, 1n+_) == True{} : Bool}; hhp_le) :
    {Nat.is_lt(hp, 1n+Sm.Sem.addr32(Word.add(64n, out_ptr_w, Word.zero(64n)), 0)) == True{} : Bool}}
  +htz0 = {(%Equal.sym(Word(64n), Word.add(64n, out_ptr_w, Word.zero(64n)), out_ptr_w, hadd0) : BSp.TailZero4(mem, _);
    BSp.tail_zero4_of_low2_zero(mem, out_ptr_w, hlow2)) : BSp.TailZero4(mem, Word.add(64n, out_ptr_w, Word.zero(64n)))}
  BSp.encode_write_pass_sound.join(~on_call, val_r, out_ptr_r, out_len_r, tmp_base, out, out_ptr_w, regs, regs1, regs2, mem, e1, e2, hrag2,
    BSp.encode_write_while_sound(~on_call, labs, hlabs, out_ptr_r, out_len_r, tmp_base, out, lo, hp,
      regs2, mem, out_ptr_w, Word.zero(64n), len_w, hptr_lt, hlen_lt, hlow2, hrel2, hptr2, hlen2,
      Bp.BirP.reg_get_set_same(regs1, 6n+tmp_base, Word.zero(64n)), hhp0, htz0, hrange))

# Header write: `store32(0, 0, out_ptr_r); store32(0, 4, out_len_r)` writes `(out_ptr, out_len)` to `mem[0..8]`
# and preserves all bytes at addresses `>= 8`!
def BSp.word32_pack4(+w: Word(32n)) ->
  {w == BSp.pack4(
    Sd.Word.low(8n, 24n, w),
    Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, w)),
    Sd.Word.low(8n, 8n, Sd.Word.high(8n, 16n, Sd.Word.high(8n, 24n, w))),
    Sd.Word.high(8n, 8n, Sd.Word.high(8n, 16n, Sd.Word.high(8n, 24n, w)))) : Word(32n)}:
  +w2 = Sd.Word.high(8n, 24n, w)
  +w1 = Sd.Word.high(8n, 16n, w2)
  +e1 = Bp.BirP.word_cat_low_high(8n, 8n, w1)
  +e2 = Equal.trans(Word(24n),
    Sd.Word.cat(8n, 16n, Sd.Word.low(8n, 16n, w2), Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, w1), Sd.Word.high(8n, 8n, w1))),
    Sd.Word.cat(8n, 16n, Sd.Word.low(8n, 16n, w2), w1), w2,
    Equal.cong(Word(16n), Word(24n), x => Sd.Word.cat(8n, 16n, Sd.Word.low(8n, 16n, w2), x),
      Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, w1), Sd.Word.high(8n, 8n, w1)), w1, e1),
    Bp.BirP.word_cat_low_high(8n, 16n, w2))
  Equal.sym(Word(32n), BSp.pack4(Sd.Word.low(8n, 24n, w), Sd.Word.low(8n, 16n, w2), Sd.Word.low(8n, 8n, w1), Sd.Word.high(8n, 8n, w1)), w,
    Equal.trans(Word(32n),
      Sd.Word.cat(8n, 24n, Sd.Word.low(8n, 24n, w), Sd.Word.cat(8n, 16n, Sd.Word.low(8n, 16n, w2), Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, w1), Sd.Word.high(8n, 8n, w1)))),
      Sd.Word.cat(8n, 24n, Sd.Word.low(8n, 24n, w), w2), w,
      Equal.cong(Word(24n), Word(32n), x => Sd.Word.cat(8n, 24n, Sd.Word.low(8n, 24n, w), x),
        Sd.Word.cat(8n, 16n, Sd.Word.low(8n, 16n, w2), Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, w1), Sd.Word.high(8n, 8n, w1))), w2, e2),
      Bp.BirP.word_cat_low_high(8n, 24n, w)))

def BSp.load_le4_store_le4_same(+mem: List<&2, Word(8n)>, +base: Nat, +w: Word(32n)) ->
  {Sm.Sem.load_le(4n, Sm.Sem.store_le(4n, mem, base, w), base) == w : Word(32n)}:
  +d0 = Sd.Word.low(8n, 24n, w)
  +d1 = Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, w))
  +d2 = Sd.Word.low(8n, 8n, Sd.Word.high(8n, 16n, Sd.Word.high(8n, 24n, w)))
  +d3 = Sd.Word.high(8n, 8n, Sd.Word.high(8n, 16n, Sd.Word.high(8n, 24n, w)))
  +hp = BSp.word32_pack4(w)
  %Equal.sym(Word(32n), w, BSp.pack4(d0, d1, d2, d3), hp) :
    {Sm.Sem.load_le(4n, Sm.Sem.store_le(4n, mem, base, _), base) == _ : Word(32n)}
  BSp.use_store32_4(mem, base, d0, d1, d2, d3,
    {Sm.Sem.load_le(4n, Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), base) == BSp.pack4(d0, d1, d2, d3) : Word(32n)},
    g0 => g1 => g2 => g3 => _ =>
      %Equal.sym(Word(8n), Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), base), d0, g0) :
        {Sd.Word.cat(8n, 24n, _, Sd.Word.cat(8n, 16n, Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), 1n+base),
          Sd.Word.cat(8n, 8n, Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), 2n+base),
            Sd.Word.cat(8n, 0n, Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), 3n+base), WNil{})))) == BSp.pack4(d0, d1, d2, d3) : Word(32n)}
      %Equal.sym(Word(8n), Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), 1n+base), d1, g1) :
        {Sd.Word.cat(8n, 24n, d0, Sd.Word.cat(8n, 16n, _,
          Sd.Word.cat(8n, 8n, Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), 2n+base),
            Sd.Word.cat(8n, 0n, Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), 3n+base), WNil{})))) == BSp.pack4(d0, d1, d2, d3) : Word(32n)}
      %Equal.sym(Word(8n), Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), 2n+base), d2, g2) :
        {Sd.Word.cat(8n, 24n, d0, Sd.Word.cat(8n, 16n, d1,
          Sd.Word.cat(8n, 8n, _, Sd.Word.cat(8n, 0n, Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), 3n+base), WNil{})))) == BSp.pack4(d0, d1, d2, d3) : Word(32n)}
      %Equal.sym(Word(8n), Sm.Sem.byte_get(Sm.Sem.store_le(4n, mem, base, BSp.pack4(d0, d1, d2, d3)), 3n+base), d3, g3) :
        {Sd.Word.cat(8n, 24n, d0, Sd.Word.cat(8n, 16n, d1, Sd.Word.cat(8n, 8n, d2, Sd.Word.cat(8n, 0n, _, WNil{})))) == BSp.pack4(d0, d1, d2, d3) : Word(32n)}
      Equal.cong(Word(8n), Word(32n), x => BSp.pack4(d0, d1, d2, x), Sd.Word.cat(8n, 0n, d3, WNil{}), d3, BSp.cat_zero_0(d3)))

def BSp.load32_agree_below4(+m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>,
  h: BSp.MemAgreeBelow(m1, m2, 4n)
) -> {Sm.Sem.load32(m1, 0n) == Sm.Sem.load32(m2, 0n) : Word(64n)}:
  (b3, (b2, (b1, (b0, _)))) = h
  %Equal.sym(Word(8n), Sm.Sem.byte_get(m1, 0n), Sm.Sem.byte_get(m2, 0n), b0) :
    {Sd.Word.pad(32n, 32n, Sd.Word.cat(8n, 24n, _, Sd.Word.cat(8n, 16n, Sm.Sem.byte_get(m1, 1n),
      Sd.Word.cat(8n, 8n, Sm.Sem.byte_get(m1, 2n), Sd.Word.cat(8n, 0n, Sm.Sem.byte_get(m1, 3n), WNil{}))))) == Sm.Sem.load32(m2, 0n) : Word(64n)}
  %Equal.sym(Word(8n), Sm.Sem.byte_get(m1, 1n), Sm.Sem.byte_get(m2, 1n), b1) :
    {Sd.Word.pad(32n, 32n, Sd.Word.cat(8n, 24n, Sm.Sem.byte_get(m2, 0n), Sd.Word.cat(8n, 16n, _,
      Sd.Word.cat(8n, 8n, Sm.Sem.byte_get(m1, 2n), Sd.Word.cat(8n, 0n, Sm.Sem.byte_get(m1, 3n), WNil{}))))) == Sm.Sem.load32(m2, 0n) : Word(64n)}
  %Equal.sym(Word(8n), Sm.Sem.byte_get(m1, 2n), Sm.Sem.byte_get(m2, 2n), b2) :
    {Sd.Word.pad(32n, 32n, Sd.Word.cat(8n, 24n, Sm.Sem.byte_get(m2, 0n), Sd.Word.cat(8n, 16n, Sm.Sem.byte_get(m2, 1n),
      Sd.Word.cat(8n, 8n, _, Sd.Word.cat(8n, 0n, Sm.Sem.byte_get(m1, 3n), WNil{}))))) == Sm.Sem.load32(m2, 0n) : Word(64n)}
  Equal.cong(Word(8n), Word(64n), x => Sd.Word.pad(32n, 32n, Sd.Word.cat(8n, 24n, Sm.Sem.byte_get(m2, 0n), Sd.Word.cat(8n, 16n, Sm.Sem.byte_get(m2, 1n),
    Sd.Word.cat(8n, 8n, Sm.Sem.byte_get(m2, 2n), Sd.Word.cat(8n, 0n, x, WNil{}))))),
    Sm.Sem.byte_get(m1, 3n), Sm.Sem.byte_get(m2, 3n), b3)

def BSp.slice_bytes_store32_hdr(n: Nat, +mem: List<&2, Word(8n)>, +v0: Word(64n), +v4: Word(64n),
  +start: Nat, +hge: {Nat.is_lt(7n, start) == True{} : Bool}
) -> {BSp.slice_bytes(n, Sm.Sem.store32(Sm.Sem.store32(mem, 0n, v0), 4n, v4), start) == BSp.slice_bytes(n, mem, start) : List<&2, Word(8n)>}:
  match n:
    case 0n: {==}
    case 1n+p:
      +m1 = Sm.Sem.store32(mem, 0n, v0)
      +m2 = Sm.Sem.store32(m1, 4n, v4)
      +hb = Equal.trans(Word(8n), Sm.Sem.byte_get(m2, start), Sm.Sem.byte_get(m1, start), Sm.Sem.byte_get(mem, start),
        BSp.byte_get_store_ge(4n, m1, 4n, start, Sd.Word.low(32n, 32n, v4))(hge),
        BSp.byte_get_store_ge(4n, mem, 0n, start, Sd.Word.low(32n, 32n, v0))(BSp.nat_lt_trans(4n, 8n, 1n+start, {==}, hge)))
      %Equal.sym(Word(8n), Sm.Sem.byte_get(m2, start), Sm.Sem.byte_get(mem, start), hb) :
        {Con{_, BSp.slice_bytes(p, m2, 1n+start)} == Con{Sm.Sem.byte_get(mem, start), BSp.slice_bytes(p, mem, 1n+start)} : List<&2, Word(8n)>}
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, xs => Con{Sm.Sem.byte_get(mem, start), xs},
        BSp.slice_bytes(p, m2, 1n+start), BSp.slice_bytes(p, mem, 1n+start),
        BSp.slice_bytes_store32_hdr(p, mem, v0, v4, 1n+start, Bp.BirP.lt_step(7n, start, hge)))

def BSp.encode_write_header_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +out_ptr_r: Nat, +out_len_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +out_ptr_w: Word(64n), +len_w: Word(64n),
  +hptr: {Sm.Sem.reg_get(regs, out_ptr_r) == out_ptr_w : Word(64n)},
  +hlen: {Sm.Sem.reg_get(regs, out_len_r) == len_w : Word(64n)}
) ->
  LP.LP.And2(
    BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.seq{
        Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 0, Ir.Bir.Expr.get{out_ptr_r}},
        Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 4, Ir.Bir.Expr.get{out_len_r}}
      }, regs, mem, Sm.Bir.Step.cont{regs, Sm.Sem.store32(Sm.Sem.store32(mem, 0n, out_ptr_w), 4n, len_w)}),
  LP.LP.And2(
    {Sm.Sem.load32(Sm.Sem.store32(Sm.Sem.store32(mem, 0n, out_ptr_w), 4n, len_w), 0n)
      == Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, out_ptr_w)) : Word(64n)},
    {Sm.Sem.load32(Sm.Sem.store32(Sm.Sem.store32(mem, 0n, out_ptr_w), 4n, len_w), 4n)
      == Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, len_w)) : Word(64n)})):
  +m1 = Sm.Sem.store32(mem, 0n, out_ptr_w)
  +m2 = Sm.Sem.store32(m1, 4n, len_w)
  +e1 = {(%Equal.cong(Word(64n), List<&2, Word(8n)>, w => Sm.Sem.store32(mem, 0n, w), Sm.Sem.reg_get(regs, out_ptr_r), out_ptr_w, hptr) :
    BSp.ExecTo(~on_call, Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 0, Ir.Bir.Expr.get{out_ptr_r}}, regs, mem, Sm.Bir.Step.cont{regs, _});
    BSp.exec_to_store32(~on_call, Ir.Bir.Expr.const64{Word.zero(64n)}, 0, Ir.Bir.Expr.get{out_ptr_r}, regs, mem)) :
    BSp.ExecTo(~on_call, Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 0, Ir.Bir.Expr.get{out_ptr_r}}, regs, mem, Sm.Bir.Step.cont{regs, m1})}
  +e2 = {(%Equal.cong(Word(64n), List<&2, Word(8n)>, w => Sm.Sem.store32(m1, 4n, w), Sm.Sem.reg_get(regs, out_len_r), len_w, hlen) :
    BSp.ExecTo(~on_call, Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 4, Ir.Bir.Expr.get{out_len_r}}, regs, m1, Sm.Bir.Step.cont{regs, _});
    BSp.exec_to_store32(~on_call, Ir.Bir.Expr.const64{Word.zero(64n)}, 4, Ir.Bir.Expr.get{out_len_r}, regs, m1)) :
    BSp.ExecTo(~on_call, Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 4, Ir.Bir.Expr.get{out_len_r}}, regs, m1, Sm.Bir.Step.cont{regs, m2})}
  +hld0 = Equal.trans(Word(64n), Sm.Sem.load32(m2, 0n), Sm.Sem.load32(m1, 0n), Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, out_ptr_w)),
    BSp.load32_agree_below4(m2, m1, BSp.store_le_agree_below.go(4n, m1, 4n, Sd.Word.low(32n, 32n, len_w), 4n, Bp.BirP.lt_succ_self(4n))),
    Equal.cong(Word(32n), Word(64n), x => Sd.Word.pad(32n, 32n, x), Sm.Sem.load_le(4n, m1, 0n), Sd.Word.low(32n, 32n, out_ptr_w),
      BSp.load_le4_store_le4_same(mem, 0n, Sd.Word.low(32n, 32n, out_ptr_w))))
  +hld4 = Equal.cong(Word(32n), Word(64n), x => Sd.Word.pad(32n, 32n, x), Sm.Sem.load_le(4n, m2, 4n), Sd.Word.low(32n, 32n, len_w),
    BSp.load_le4_store_le4_same(m1, 4n, Sd.Word.low(32n, 32n, len_w)))
  (BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 0, Ir.Bir.Expr.get{out_ptr_r}},
    Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 4, Ir.Bir.Expr.get{out_len_r}},
    regs, mem, regs, m1, Sm.Bir.Step.cont{regs, m2}, {==}, e1, e2),
   (hld0, hld4))

# Full `Lower.emit_encode_bytes` Soundness (public theorem)!
# ---------------------------------------------------------
# Given `BSp.ValRelBound(labs, mem, reg[val_r], Pg.Program.bytes(out), lo, hp)`,
# `Lower.emit_encode_bytes` either:
#   - succeeds with `(out_ptr_w, regs_f, mem_f)` such that:
#       * `load32(mem_f, 0) == low32(out_ptr_w)`
#       * `load32(mem_f, 4) == low32(word64_of_nat(len(out)))`
#       * `slice_bytes(len(out), mem_f, addr32(out_ptr_w, 0)) == out`
#   - or halts cleanly with status 1 on `rt_alloc` OOM!
def BSp.EncodeOutcome(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +val_r: Nat, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +out: List<&2, Word(8n)>
) -> Data:
  BSp.Or2<
    LP.LP.Exists2(Word(64n), out_ptr_w =>
    LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
      LP.LP.And2(BSp.ExecTo(~on_call, Lo.Lower.emit_encode_bytes(val_r, out_ptr_r, out_len_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem_f}),
      LP.LP.And2({Sm.Sem.reg_get(regs_f, out_ptr_r) == out_ptr_w : Word(64n)},
      LP.LP.And2({Sm.Sem.reg_get(regs_f, out_len_r) == BSp.word64_of_nat(List.length(&2, Word(8n), out)) : Word(64n)},
      LP.LP.And2({Sm.Sem.load32(mem_f, 0n) == Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, out_ptr_w)) : Word(64n)},
      LP.LP.And2({Sm.Sem.load32(mem_f, 4n) == Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, BSp.word64_of_nat(List.length(&2, Word(8n), out)))) : Word(64n)},
                 {BSp.slice_bytes(List.length(&2, Word(8n), out), mem_f, Sm.Sem.addr32(out_ptr_w, 0)) == out : List<&2, Word(8n)>})))))))),
    LP.LP.Exists2(List<&2, Word(8n)>, mem_h =>
      BSp.ExecTo(~on_call, Lo.Lower.emit_encode_bytes(val_r, out_ptr_r, out_len_r, tmp_base), regs, mem, Sm.Bir.Step.halt{1, mem_h}))>

def BSp.EncodeFit(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +mem: List<&2, Word(8n)>, +hp: Nat, out: List<&2, Word(8n)>
) -> Data:
  match out:
    case Nil{}: Unit
    case Con{_, rest}:
      LP.LP.Exists2(U32, words =>
        LP.LP.And2({Sd.Word.is_zero(64n, BSp.word64_of_nat(1n+List.length(&2, Word(8n), rest))) == False{} : Bool},
        LP.LP.And2({Sm.Sem.shr_n(3n, Word.add(64n, BSp.word64_of_nat(1n+List.length(&2, Word(8n), rest)), Lo.Lower.w64(7))) == Lo.Lower.w64(words) : Word(64n)},
                   BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(words)], mem), mem, words, hp))))

def BSp.emit_encode_bytes_sound.slice_hdr(
  +out: List<&2, Word(8n)>, +mem_w: List<&2, Word(8n)>, +out_ptr_w: Word(64n), +len_w: Word(64n),
  +hslice_w: {BSp.slice_bytes(List.length(&2, Word(8n), out), mem_w, Sm.Sem.addr32(out_ptr_w, 0)) == out : List<&2, Word(8n)>},
  h: BSp.Or2<{out == [] : List<&2, Word(8n)>}, {Nat.is_lt(7n, Sm.Sem.addr32(out_ptr_w, 0)) == True{} : Bool}>
) -> {BSp.slice_bytes(List.length(&2, Word(8n), out), Sm.Sem.store32(Sm.Sem.store32(mem_w, 0n, out_ptr_w), 4n, len_w), Sm.Sem.addr32(out_ptr_w, 0)) == out : List<&2, Word(8n)>}:
  match h:
    case BSp.Or2.inl{hnil}:
      %Equal.sym(List<&2, Word(8n)>, out, [], hnil) :
        {BSp.slice_bytes(List.length(&2, Word(8n), _), Sm.Sem.store32(Sm.Sem.store32(mem_w, 0n, out_ptr_w), 4n, len_w), Sm.Sem.addr32(out_ptr_w, 0)) == _ : List<&2, Word(8n)>}
      {==}
    case BSp.Or2.inr{hge8}:
      Equal.trans(List<&2, Word(8n)>,
        BSp.slice_bytes(List.length(&2, Word(8n), out), Sm.Sem.store32(Sm.Sem.store32(mem_w, 0n, out_ptr_w), 4n, len_w), Sm.Sem.addr32(out_ptr_w, 0)),
        BSp.slice_bytes(List.length(&2, Word(8n), out), mem_w, Sm.Sem.addr32(out_ptr_w, 0)), out,
        BSp.slice_bytes_store32_hdr(List.length(&2, Word(8n), out), mem_w, out_ptr_w, len_w, Sm.Sem.addr32(out_ptr_w, 0), hge8),
        hslice_w)

def BSp.emit_encode_bytes_sound.hdr_pack(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +val_r: Nat, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +regs1: List<&2, Word(64n)>, +regs2: List<&2, Word(64n)>, +regs_w: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>, +mem1: List<&2, Word(8n)>, +mem_w: List<&2, Word(8n)>,
  +out: List<&2, Word(8n)>, +out_ptr_w: Word(64n), +len_w: Word(64n),
  +hptr_w: {Sm.Sem.reg_get(regs_w, out_ptr_r) == out_ptr_w : Word(64n)},
  +hlen_w: {Sm.Sem.reg_get(regs_w, out_len_r) == BSp.word64_of_nat(List.length(&2, Word(8n), out)) : Word(64n)},
  +e_cp: BSp.ExecTo(~on_call, BSp.encode_count_pass_stmt(val_r, out_len_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs1, mem}),
  +e_ab: BSp.ExecTo(~on_call, BSp.encode_alloc_buf_stmt(out_ptr_r, out_len_r, tmp_base), regs1, mem, Sm.Bir.Step.cont{regs2, mem1}),
  +e_wp: BSp.ExecTo(~on_call, BSp.encode_write_pass_stmt(val_r, out_ptr_r, out_len_r, tmp_base), regs2, mem1, Sm.Bir.Step.cont{regs_w, mem_w}),
  +hslice_f: {BSp.slice_bytes(List.length(&2, Word(8n), out), Sm.Sem.store32(Sm.Sem.store32(mem_w, 0n, out_ptr_w), 4n, len_w), Sm.Sem.addr32(out_ptr_w, 0)) == out : List<&2, Word(8n)>},
  rh: LP.LP.And2(
    BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.seq{
        Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 0, Ir.Bir.Expr.get{out_ptr_r}},
        Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 4, Ir.Bir.Expr.get{out_len_r}}
      }, regs_w, mem_w, Sm.Bir.Step.cont{regs_w, Sm.Sem.store32(Sm.Sem.store32(mem_w, 0n, out_ptr_w), 4n, len_w)}),
    LP.LP.And2(
      {Sm.Sem.load32(Sm.Sem.store32(Sm.Sem.store32(mem_w, 0n, out_ptr_w), 4n, len_w), 0n)
        == Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, out_ptr_w)) : Word(64n)},
      {Sm.Sem.load32(Sm.Sem.store32(Sm.Sem.store32(mem_w, 0n, out_ptr_w), 4n, len_w), 4n)
        == Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, BSp.word64_of_nat(List.length(&2, Word(8n), out)))) : Word(64n)}))
) -> BSp.EncodeOutcome(~on_call, val_r, out_ptr_r, out_len_r, tmp_base, regs, mem, out):
  (e_hdr, (hld0, hld4)) = rh
  +mem_f = Sm.Sem.store32(Sm.Sem.store32(mem_w, 0n, out_ptr_w), 4n, len_w)
  +s_hdr = {Ir.Bir.Stmt.seq{
    Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 0, Ir.Bir.Expr.get{out_ptr_r}},
    Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 4, Ir.Bir.Expr.get{out_len_r}}} : Ir.Bir.Stmt}
  +s_whdr = {Ir.Bir.Stmt.seq{BSp.encode_write_pass_stmt(val_r, out_ptr_r, out_len_r, tmp_base), s_hdr} : Ir.Bir.Stmt}
  +s_abwh = {Ir.Bir.Stmt.seq{BSp.encode_alloc_buf_stmt(out_ptr_r, out_len_r, tmp_base), s_whdr} : Ir.Bir.Stmt}
  +e_all = BSp.exec_to_seq(~on_call, BSp.encode_count_pass_stmt(val_r, out_len_r, tmp_base), s_abwh,
    regs, mem, regs1, mem, Sm.Bir.Step.cont{regs_w, mem_f}, {==}, e_cp,
    BSp.exec_to_seq(~on_call, BSp.encode_alloc_buf_stmt(out_ptr_r, out_len_r, tmp_base), s_whdr,
      regs1, mem, regs2, mem1, Sm.Bir.Step.cont{regs_w, mem_f}, {==}, e_ab,
      BSp.exec_to_seq(~on_call, BSp.encode_write_pass_stmt(val_r, out_ptr_r, out_len_r, tmp_base), s_hdr,
        regs2, mem1, regs_w, mem_w, Sm.Bir.Step.cont{regs_w, mem_f}, {==}, e_wp, e_hdr)))
  BSp.Or2.inl{(out_ptr_w, (regs_w, (mem_f, (e_all, (hptr_w, (hlen_w, (hld0, (hld4, hslice_f))))))))}

def BSp.emit_encode_bytes_sound.join_wp(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +val_r: Nat, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +regs1: List<&2, Word(64n)>, +regs2: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>, +mem1: List<&2, Word(8n)>,
  +out: List<&2, Word(8n)>, +out_ptr_w: Word(64n),
  +hptr_lt: {Nat.is_lt(out_ptr_r, tmp_base) == True{} : Bool},
  +hlen_lt: {Nat.is_lt(out_len_r, tmp_base) == True{} : Bool},
  +hptr2: {Sm.Sem.reg_get(regs2, out_ptr_r) == out_ptr_w : Word(64n)},
  +hlen2: {Sm.Sem.reg_get(regs2, out_len_r) == BSp.word64_of_nat(List.length(&2, Word(8n), out)) : Word(64n)},
  +e_cp: BSp.ExecTo(~on_call, BSp.encode_count_pass_stmt(val_r, out_len_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs1, mem}),
  +e_ab: BSp.ExecTo(~on_call, BSp.encode_alloc_buf_stmt(out_ptr_r, out_len_r, tmp_base), regs1, mem, Sm.Bir.Step.cont{regs2, mem1}),
  +hge8_or_nil: BSp.Or2<{out == [] : List<&2, Word(8n)>}, {Nat.is_lt(7n, Sm.Sem.addr32(out_ptr_w, 0)) == True{} : Bool}>,
  r_wp: LP.LP.Exists2(List<&2, Word(64n)>, regs_w =>
        LP.LP.Exists2(List<&2, Word(8n)>, mem_w =>
          LP.LP.And2(BSp.ExecTo(~on_call, BSp.encode_write_pass_stmt(val_r, out_ptr_r, out_len_r, tmp_base), regs2, mem1, Sm.Bir.Step.cont{regs_w, mem_w}),
          LP.LP.And2(BSp.RegsAgreeBelow(regs_w, regs2, tmp_base),
          LP.LP.And2(BSp.MemAgreeBelow(mem_w, mem1, Sm.Sem.addr32(out_ptr_w, 0)),
                     {BSp.slice_bytes(List.length(&2, Word(8n), out), mem_w, Sm.Sem.addr32(out_ptr_w, 0)) == out : List<&2, Word(8n)>})))))
) -> BSp.EncodeOutcome(~on_call, val_r, out_ptr_r, out_len_r, tmp_base, regs, mem, out):
  (+regs_w, (+mem_w, (e_wp, (+hrag_w, (_, hslice_w))))) = r_wp
  +len_w = BSp.word64_of_nat(List.length(&2, Word(8n), out))
  +hptr_w = Equal.trans(Word(64n), Sm.Sem.reg_get(regs_w, out_ptr_r), Sm.Sem.reg_get(regs2, out_ptr_r), out_ptr_w,
    BSp.regs_agree_below_get(regs_w, regs2, tmp_base, out_ptr_r, hrag_w, hptr_lt), hptr2)
  +hlen_w = Equal.trans(Word(64n), Sm.Sem.reg_get(regs_w, out_len_r), Sm.Sem.reg_get(regs2, out_len_r), len_w,
    BSp.regs_agree_below_get(regs_w, regs2, tmp_base, out_len_r, hrag_w, hlen_lt), hlen2)
  +mem_f = Sm.Sem.store32(Sm.Sem.store32(mem_w, 0n, out_ptr_w), 4n, len_w)
  +hslice_f = BSp.emit_encode_bytes_sound.slice_hdr(out, mem_w, out_ptr_w, len_w, hslice_w, hge8_or_nil)
  BSp.emit_encode_bytes_sound.hdr_pack(~on_call, val_r, out_ptr_r, out_len_r, tmp_base, regs, regs1, regs2, regs_w,
    mem, mem1, mem_w, out, out_ptr_w, len_w, hptr_w, hlen_w, e_cp, e_ab, e_wp, hslice_f,
    BSp.encode_write_header_sound(~on_call, out_ptr_r, out_len_r, regs_w, mem_w, out_ptr_w, len_w, hptr_w, hlen_w))

def BSp.emit_encode_bytes_sound.on_range(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.LabsHasCodec(labs),
  +val_r: Nat, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat,
  +b0: Word(8n), +rest: List<&2, Word(8n)>, +lo: Nat, +hp: Nat,
  +regs: List<&2, Word(64n)>, +regs1: List<&2, Word(64n)>, +regs2: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>, +mem1: List<&2, Word(8n)>, +p8: Word(64n),
  +hptr_lt: {Nat.is_lt(out_ptr_r, tmp_base) == True{} : Bool},
  +hlen_lt: {Nat.is_lt(out_len_r, tmp_base) == True{} : Bool},
  +hptr2: {Sm.Sem.reg_get(regs2, out_ptr_r) == p8 : Word(64n)},
  +hlen2: {Sm.Sem.reg_get(regs2, out_len_r) == BSp.word64_of_nat(1n+List.length(&2, Word(8n), rest)) : Word(64n)},
  +hlow2: {Sd.Word.low(2n, 62n, p8) == Word.zero(2n) : Word(2n)},
  +hrel1: BSp.ValRelBound(labs, mem1, Sm.Sem.reg_get(regs2, val_r), Pg.Program.bytes(Con{b0, rest}), lo, hp),
  +e_cp: BSp.ExecTo(~on_call, BSp.encode_count_pass_stmt(val_r, out_len_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs1, mem}),
  +e_ab: BSp.ExecTo(~on_call, BSp.encode_alloc_buf_stmt(out_ptr_r, out_len_r, tmp_base), regs1, mem, Sm.Bir.Step.cont{regs2, mem1}),
  hr: LP.LP.And2({Nat.is_lt(hp, 1n+Sm.Sem.addr32(p8, 0)) == True{} : Bool},
      LP.LP.And2({Nat.is_lt(7n, Sm.Sem.addr32(p8, 0)) == True{} : Bool},
                 BSp.WriteRangeOk(1n+List.length(&2, Word(8n), rest), p8, Word.zero(64n), BSp.word64_of_nat(1n+List.length(&2, Word(8n), rest)))))
) -> BSp.EncodeOutcome(~on_call, val_r, out_ptr_r, out_len_r, tmp_base, regs, mem, Con{b0, rest}):
  (hhp_p8, (hge8, hrange)) = hr
  +len_w = BSp.word64_of_nat(1n+List.length(&2, Word(8n), rest))
  BSp.emit_encode_bytes_sound.join_wp(~on_call, val_r, out_ptr_r, out_len_r, tmp_base,
    regs, regs1, regs2, mem, mem1, Con{b0, rest}, p8, hptr_lt, hlen_lt, hptr2, hlen2, e_cp, e_ab, BSp.Or2.inr{hge8},
    BSp.encode_write_pass_sound(~on_call, labs, hlabs, val_r, out_ptr_r, out_len_r, tmp_base, Con{b0, rest}, lo, hp,
      regs2, mem1, p8, len_w, hptr_lt, hlen_lt, hlow2, hrel1, hptr2, hlen2, hhp_p8, hrange))

def BSp.emit_encode_bytes_sound.on_ab(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.LabsHasCodec(labs),
  +val_r: Nat, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat,
  +b0: Word(8n), +rest: List<&2, Word(8n)>, +lo: Nat, +hp: Nat,
  +regs: List<&2, Word(64n)>, +regs1: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +words: U32,
  +hval_lt: {Nat.is_lt(val_r, tmp_base) == True{} : Bool},
  +hptr_lt: {Nat.is_lt(out_ptr_r, tmp_base) == True{} : Bool},
  +hlen_lt: {Nat.is_lt(out_len_r, tmp_base) == True{} : Bool},
  +hne_val_ptr: {Nat.is_eq(out_ptr_r, val_r) == False{} : Bool},
  +hne_len_ptr: {Nat.is_eq(out_ptr_r, out_len_r) == False{} : Bool},
  +hval1: {Sm.Sem.reg_get(regs1, val_r) == Sm.Sem.reg_get(regs, val_r) : Word(64n)},
  +hlen1: {Sm.Sem.reg_get(regs1, out_len_r) == BSp.word64_of_nat(1n+List.length(&2, Word(8n), rest)) : Word(64n)},
  +hrel: BSp.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, val_r), Pg.Program.bytes(Con{b0, rest}), lo, hp),
  +e_cp: BSp.ExecTo(~on_call, BSp.encode_count_pass_stmt(val_r, out_len_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs1, mem}),
  hrange_of: @+p: Word(64n) ->
    {Nat.is_lt(hp, 1n+Sm.Sem.addr32(p, 0)) == True{} : Bool} ->
    LP.LP.And2({Nat.is_lt(hp, 1n+Sm.Sem.addr32(Word.add(64n, p, Lo.Lower.w64(8)), 0)) == True{} : Bool},
    LP.LP.And2({Nat.is_lt(7n, Sm.Sem.addr32(Word.add(64n, p, Lo.Lower.w64(8)), 0)) == True{} : Bool},
               BSp.WriteRangeOk(1n+List.length(&2, Word(8n), rest), Word.add(64n, p, Lo.Lower.w64(8)), Word.zero(64n), BSp.word64_of_nat(1n+List.length(&2, Word(8n), rest))))),
  r_ab: BSp.EncodeAllocNonzeroOutcome(~on_call, out_ptr_r, out_len_r, tmp_base, regs1, mem, words, hp)
) -> BSp.EncodeOutcome(~on_call, val_r, out_ptr_r, out_len_r, tmp_base, regs, mem, Con{b0, rest}):
  match r_ab:
    case BSp.Or2.inr{(+mh, eh)}:
      +s_hdr = {Ir.Bir.Stmt.seq{
        Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 0, Ir.Bir.Expr.get{out_ptr_r}},
        Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 4, Ir.Bir.Expr.get{out_len_r}}} : Ir.Bir.Stmt}
      +s_whdr = {Ir.Bir.Stmt.seq{BSp.encode_write_pass_stmt(val_r, out_ptr_r, out_len_r, tmp_base), s_hdr} : Ir.Bir.Stmt}
      +s_abwh = {Ir.Bir.Stmt.seq{BSp.encode_alloc_buf_stmt(out_ptr_r, out_len_r, tmp_base), s_whdr} : Ir.Bir.Stmt}
      BSp.Or2.inr{(mh, BSp.exec_to_seq(~on_call, BSp.encode_count_pass_stmt(val_r, out_len_r, tmp_base), s_abwh,
        regs, mem, regs1, mem, Sm.Bir.Step.halt{1, mh}, {==}, e_cp,
        BSp.exec_to_seq_halt(~on_call, BSp.encode_alloc_buf_stmt(out_ptr_r, out_len_r, tmp_base), s_whdr, regs1, mem, 1, mh, eh)))}
    case BSp.Or2.inl{ok}:
      (+p, r1) = ok
      (+regs2, r2) = r1
      (+mem1, r3) = r2
      (+hp2, r4) = r3
      (e_ab, r5) = r4
      (hptr2, r6) = r5
      (+hrag2, r7) = r6
      (_, r8) = r7
      (hlow3_p8, r9) = r8
      (hp_le_p, r10) = r9
      (_, hag1) = r10
      +p8 = Word.add(64n, p, Lo.Lower.w64(8))
      +len_w = BSp.word64_of_nat(1n+List.length(&2, Word(8n), rest))
      +hval2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, val_r), Sm.Sem.reg_get(Sm.Sem.reg_set(regs1, out_ptr_r, p8), val_r), Sm.Sem.reg_get(regs, val_r),
        BSp.regs_agree_below_get(regs2, Sm.Sem.reg_set(regs1, out_ptr_r, p8), tmp_base, val_r, hrag2, hval_lt),
        Equal.trans(Word(64n), Sm.Sem.reg_get(Sm.Sem.reg_set(regs1, out_ptr_r, p8), val_r), Sm.Sem.reg_get(regs1, val_r), Sm.Sem.reg_get(regs, val_r),
          Bp.BirP.reg_get_set_other(regs1, out_ptr_r, val_r, p8)(hne_val_ptr), hval1))
      +hlen2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, out_len_r), Sm.Sem.reg_get(Sm.Sem.reg_set(regs1, out_ptr_r, p8), out_len_r), len_w,
        BSp.regs_agree_below_get(regs2, Sm.Sem.reg_set(regs1, out_ptr_r, p8), tmp_base, out_len_r, hrag2, hlen_lt),
        Equal.trans(Word(64n), Sm.Sem.reg_get(Sm.Sem.reg_set(regs1, out_ptr_r, p8), out_len_r), Sm.Sem.reg_get(regs1, out_len_r), len_w,
          Bp.BirP.reg_get_set_other(regs1, out_ptr_r, out_len_r, p8)(hne_len_ptr), hlen1))
      +hrel1 = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs2, val_r), Sm.Sem.reg_get(regs, val_r), hval2) :
        BSp.ValRelBound(labs, mem1, _, Pg.Program.bytes(Con{b0, rest}), lo, hp);
        BSp.val_rel_bound_frame_below(labs, mem, mem1, Pg.Program.bytes(Con{b0, rest}), Sm.Sem.reg_get(regs, val_r), lo, hp, hag1, hrel)) :
        BSp.ValRelBound(labs, mem1, Sm.Sem.reg_get(regs2, val_r), Pg.Program.bytes(Con{b0, rest}), lo, hp)}
      BSp.emit_encode_bytes_sound.on_range(~on_call, labs, hlabs, val_r, out_ptr_r, out_len_r, tmp_base, b0, rest, lo, hp,
        regs, regs1, regs2, mem, mem1, p8, hptr_lt, hlen_lt, hptr2, hlen2,
        BSp.word_low2_of_low3(p8, hlow3_p8), hrel1, e_cp, e_ab, hrange_of(p, hp_le_p))

def BSp.EncodeRange(+hp: Nat, out: List<&2, Word(8n)>) -> Type:
  match out:
    case Nil{}: Unit
    case Con{_, rest}:
      @+p: Word(64n) ->
      {Nat.is_lt(hp, 1n+Sm.Sem.addr32(p, 0)) == True{} : Bool} ->
      LP.LP.And2({Nat.is_lt(hp, 1n+Sm.Sem.addr32(Word.add(64n, p, Lo.Lower.w64(8)), 0)) == True{} : Bool},
      LP.LP.And2({Nat.is_lt(7n, Sm.Sem.addr32(Word.add(64n, p, Lo.Lower.w64(8)), 0)) == True{} : Bool},
                 BSp.WriteRangeOk(1n+List.length(&2, Word(8n), rest), Word.add(64n, p, Lo.Lower.w64(8)), Word.zero(64n), BSp.word64_of_nat(1n+List.length(&2, Word(8n), rest)))))

def BSp.emit_encode_bytes_sound.on_cp(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.LabsHasCodec(labs),
  +val_r: Nat, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat,
  out: List<&2, Word(8n)>, +lo: Nat, +hp: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hval_lt: {Nat.is_lt(val_r, tmp_base) == True{} : Bool},
  +hptr_lt: {Nat.is_lt(out_ptr_r, tmp_base) == True{} : Bool},
  +hlen_lt: {Nat.is_lt(out_len_r, tmp_base) == True{} : Bool},
  +hne_val_len: {Nat.is_eq(out_len_r, val_r) == False{} : Bool},
  +hne_val_ptr: {Nat.is_eq(out_ptr_r, val_r) == False{} : Bool},
  +hne_len_ptr: {Nat.is_eq(out_ptr_r, out_len_r) == False{} : Bool},
  +hrel: BSp.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, val_r), Pg.Program.bytes(out), lo, hp),
  hfit: BSp.EncodeFit(~on_call, mem, hp, out),
  hrange_of: BSp.EncodeRange(hp, out),
  r_cp: LP.LP.Exists2(List<&2, Word(64n)>, regs1 =>
          LP.LP.And2(BSp.ExecTo(~on_call, BSp.encode_count_pass_stmt(val_r, out_len_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs1, mem}),
          LP.LP.And2({Sm.Sem.reg_get(regs1, out_len_r) == BSp.word64_of_nat(List.length(&2, Word(8n), out)) : Word(64n)},
                     BSp.RegsAgreeBelow(regs1, Sm.Sem.reg_set(regs, out_len_r, BSp.word64_of_nat(List.length(&2, Word(8n), out))), tmp_base))))
) -> BSp.EncodeOutcome(~on_call, val_r, out_ptr_r, out_len_r, tmp_base, regs, mem, out):
  match out:
    case Nil{}:
      (+regs1, (e_cp, (+hlen1, hrag1))) = r_cp
      +regs2 = Sm.Sem.reg_set(regs1, out_ptr_r, Word.zero(64n))
      +e_ab = BSp.encode_alloc_buf_zero(~on_call, out_ptr_r, out_len_r, tmp_base, regs1, mem, hlen1)
      +hval1 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, val_r), Sm.Sem.reg_get(Sm.Sem.reg_set(regs, out_len_r, Word.zero(64n)), val_r), Sm.Sem.reg_get(regs, val_r),
        BSp.regs_agree_below_get(regs1, Sm.Sem.reg_set(regs, out_len_r, Word.zero(64n)), tmp_base, val_r, hrag1, hval_lt),
        Bp.BirP.reg_get_set_other(regs, out_len_r, val_r, Word.zero(64n))(hne_val_len))
      +hval2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, val_r), Sm.Sem.reg_get(regs1, val_r), Sm.Sem.reg_get(regs, val_r),
        Bp.BirP.reg_get_set_other(regs1, out_ptr_r, val_r, Word.zero(64n))(hne_val_ptr), hval1)
      +hlen2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, out_len_r), Sm.Sem.reg_get(regs1, out_len_r), Word.zero(64n),
        Bp.BirP.reg_get_set_other(regs1, out_ptr_r, out_len_r, Word.zero(64n))(hne_len_ptr), hlen1)
      +hptr2 = Bp.BirP.reg_get_set_same(regs1, out_ptr_r, Word.zero(64n))
      +hrel2 = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs2, val_r), Sm.Sem.reg_get(regs, val_r), hval2) :
        BSp.ValRelBound(labs, mem, _, Pg.Program.bytes([]), lo, hp); hrel) :
        BSp.ValRelBound(labs, mem, Sm.Sem.reg_get(regs2, val_r), Pg.Program.bytes([]), lo, hp)}
      +regs_w1 = Sm.Sem.reg_set(regs2, tmp_base, Sm.Sem.reg_get(regs2, val_r))
      +regs_w2 = Sm.Sem.reg_set(regs_w1, 6n+tmp_base, Word.zero(64n))
      +e_w1 = BSp.exec_to_set(~on_call, tmp_base, Ir.Bir.Expr.get{val_r}, regs2, mem)
      +e_w2 = BSp.exec_to_set(~on_call, 6n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}, regs_w1, mem)
      +hrag_w2 = BSp.regs_agree_below_trans(regs_w2, regs_w1, regs2, tmp_base,
        BSp.regs_agree_below_set_above(regs_w1, 6n+tmp_base, Word.zero(64n), tmp_base, BSp.nat_lt_plus(6n, tmp_base)),
        BSp.regs_agree_below_set_above(regs2, tmp_base, Sm.Sem.reg_get(regs2, val_r), tmp_base, Bp.BirP.lt_succ_self(tmp_base)))
      +hlen_w2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs_w2, out_len_r), Sm.Sem.reg_get(regs2, out_len_r), Word.zero(64n),
        BSp.regs_agree_below_get(regs_w2, regs2, tmp_base, out_len_r, hrag_w2, hlen_lt), hlen2)
      +hidx_w2 = Bp.BirP.reg_get_set_same(regs_w1, 6n+tmp_base, Word.zero(64n))
      +hcond_nil = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs_w2, 6n+tmp_base), Word.zero(64n), hidx_w2) :
        {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, _, Sm.Sem.reg_get(regs_w2, out_len_r))))) == False{} : Bool};
        Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, Word.zero(64n), w)))),
          Sm.Sem.reg_get(regs_w2, out_len_r), Word.zero(64n), hlen_w2)) :
        {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}}, regs_w2, mem)) == False{} : Bool}}
      +s_wh = {Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
        BSp.encode_write_body_stmt(out_ptr_r, tmp_base)} : Ir.Bir.Stmt}
      +e_wp_nil = BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{val_r}},
        Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}, s_wh},
        regs2, mem, regs_w1, mem, Sm.Bir.Step.cont{regs_w2, mem}, {==}, e_w1,
        BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}, s_wh,
          regs_w1, mem, regs_w2, mem, Sm.Bir.Step.cont{regs_w2, mem}, {==}, e_w2,
          BSp.exec_to_while_done(~on_call, Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
            BSp.encode_write_body_stmt(out_ptr_r, tmp_base), regs_w2, mem, hcond_nil)))
      BSp.emit_encode_bytes_sound.join_wp(~on_call, val_r, out_ptr_r, out_len_r, tmp_base,
        regs, regs1, regs2, mem, mem, [], Word.zero(64n), hptr_lt, hlen_lt, hptr2, hlen2, e_cp, e_ab, BSp.Or2.inl{{==}},
        (regs_w2, (mem, (e_wp_nil, (hrag_w2, (BSp.mem_agree_below_refl(mem, 0n), {==}))))))
    case Con{+b0, +rest}:
      (+words, (hlen_nz, (hwords, halloc))) = hfit
      (+regs1, (e_cp, (+hlen1, hrag1))) = r_cp
      +len_w = BSp.word64_of_nat(1n+List.length(&2, Word(8n), rest))
      +hval1 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, val_r), Sm.Sem.reg_get(Sm.Sem.reg_set(regs, out_len_r, len_w), val_r), Sm.Sem.reg_get(regs, val_r),
        BSp.regs_agree_below_get(regs1, Sm.Sem.reg_set(regs, out_len_r, len_w), tmp_base, val_r, hrag1, hval_lt),
        Bp.BirP.reg_get_set_other(regs, out_len_r, val_r, len_w)(hne_val_len))
      +r_ab = BSp.encode_alloc_buf_nonzero(~on_call, out_ptr_r, out_len_r, tmp_base, regs1, mem, len_w, words, hp,
        hlen1, hlen_nz, hwords, halloc)
      BSp.emit_encode_bytes_sound.on_ab(~on_call, labs, hlabs, val_r, out_ptr_r, out_len_r, tmp_base, b0, rest, lo, hp,
        regs, regs1, mem, words, hval_lt, hptr_lt, hlen_lt, hne_val_ptr, hne_len_ptr, hval1, hlen1, hrel, e_cp, hrange_of, r_ab)

def BSp.emit_encode_bytes_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.LabsHasCodec(labs),
  +val_r: Nat, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat,
  +out: List<&2, Word(8n)>, +lo: Nat, +hp: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hval_lt: {Nat.is_lt(val_r, tmp_base) == True{} : Bool},
  +hptr_lt: {Nat.is_lt(out_ptr_r, tmp_base) == True{} : Bool},
  +hlen_lt: {Nat.is_lt(out_len_r, tmp_base) == True{} : Bool},
  +hne_val_len: {Nat.is_eq(out_len_r, val_r) == False{} : Bool},
  +hne_val_ptr: {Nat.is_eq(out_ptr_r, val_r) == False{} : Bool},
  +hne_len_ptr: {Nat.is_eq(out_ptr_r, out_len_r) == False{} : Bool},
  +hrel: BSp.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, val_r), Pg.Program.bytes(out), lo, hp),
  hfit: BSp.EncodeFit(~on_call, mem, hp, out),
  hrange_of: BSp.EncodeRange(hp, out)
) -> BSp.EncodeOutcome(~on_call, val_r, out_ptr_r, out_len_r, tmp_base, regs, mem, out):
  +hrel_lp = BSp.val_rel_bound_to_lp(labs, mem, Pg.Program.bytes(out), Sm.Sem.reg_get(regs, val_r), lo, hp, hrel)
  BSp.emit_encode_bytes_sound.on_cp(~on_call, labs, hlabs, val_r, out_ptr_r, out_len_r, tmp_base, out, lo, hp,
    regs, mem, hval_lt, hptr_lt, hlen_lt, hne_val_len, hne_val_ptr, hne_len_ptr, hrel, hfit, hrange_of,
    BSp.encode_count_pass_sound(~on_call, labs, hlabs, val_r, out_len_r, tmp_base, out, regs, mem, hlen_lt, hne_val_len, hrel_lp))

# --- 3.5 `Lower.entry_wrapper` End-to-End Composition (`decode -> main -> encode`) ---

def BSp.entry_wrapper_body_stmt(+fn_idx: U32) -> Ir.Bir.Stmt:
  Ir.Bir.do([
    Lo.Lower.emit_decode_bytes(0n, 1n, 2n, 6n),
    Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
      Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
      Lo.Lower.emit_encode_bytes(3n, 4n, 5n, 6n)
    },
    Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
  ])

# Bad `main` signature (arity != 1 or erased param 0) emits a unit halting with status 2!
def BSp.entry_wrapper_bad_sig_halt(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +k: List<&2, Word(8n)>, +fn_idx: U32, +ar: Nat, +qm: U32,
  +labs: List<&2, Lo.NameEntry>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  hbad: {Nat.is_eq(ar, 1n) && U32.is_eq(U32.and(qm, 1), 1) == False{} : Bool}
) ->
  LP.LP.And2(
    {Lo.Lower.entry_wrapper(Lo.DefSig{k, fn_idx, ar, qm}, labs)
      == Em.Emit.unit(0, Word.zero(64n), [fn_idx], Ir.Bir.Func{2n, 0n, Ir.Bir.Stmt.halt{2}, 0}) : BkEnd.CompiledUnit},
    BSp.ExecTo(~on_call, Ir.Bir.Stmt.halt{2}, regs, mem, Sm.Bir.Step.halt{2, mem})):
  (Equal.cong(Bool, BkEnd.CompiledUnit, b => Lo.Lower.entry_wrapper.body(b, fn_idx),
    Nat.is_eq(ar, 1n) && U32.is_eq(U32.and(qm, 1), 1), False{}, hbad),
   BSp.exec_to_halt(~on_call, 2, regs, mem))

# Valid `main` signature (arity == 1 and live param 0) emits `decode -> main -> encode -> ret 0`!
def BSp.entry_wrapper_shape(
  +k: List<&2, Word(8n)>, +fn_idx: U32, +ar: Nat, +qm: U32,
  +labs: List<&2, Lo.NameEntry>,
  hok: {Nat.is_eq(ar, 1n) && U32.is_eq(U32.and(qm, 1), 1) == True{} : Bool}
) ->
  {Lo.Lower.entry_wrapper(Lo.DefSig{k, fn_idx, ar, qm}, labs)
    == Em.Emit.unit(0, Word.zero(64n), [fn_idx], Ir.Bir.Func{2n, 13n, BSp.entry_wrapper_body_stmt(fn_idx), 0}) : BkEnd.CompiledUnit}:
  +body_raw = Ir.Bir.do([
    Lo.Lower.emit_decode_bytes(0n, 1n, 2n, 6n),
    Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
      Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
      Lo.Lower.emit_encode_bytes(3n, 4n, 5n, 6n)
    },
    Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
  ])
  Equal.trans(BkEnd.CompiledUnit,
    Lo.Lower.entry_wrapper(Lo.DefSig{k, fn_idx, ar, qm}, labs),
    Lo.Lower.entry_wrapper.body(True{}, fn_idx),
    Em.Emit.unit(0, Word.zero(64n), [fn_idx], Ir.Bir.Func{2n, 13n, BSp.entry_wrapper_body_stmt(fn_idx), 0}),
    Equal.cong(Bool, BkEnd.CompiledUnit, b => Lo.Lower.entry_wrapper.body(b, fn_idx),
      Nat.is_eq(ar, 1n) && U32.is_eq(U32.and(qm, 1), 1), True{}, hok),
    Equal.cong(Ir.Bir.Stmt, BkEnd.CompiledUnit, s => Em.Emit.unit(0, Word.zero(64n), [fn_idx], Ir.Bir.Func{2n, 13n, s, 0}),
      body_raw, BSp.entry_wrapper_body_stmt(fn_idx), {==}))

# Specification of a host `main` call on a decoded byte-list value
def BSp.MainCallOutcome(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +fn_idx: U32,
  +arg_v: Word(64n), +mem1: List<&2, Word(8n)>, +out: List<&2, Word(8n)>
) -> Data:
  BSp.Or2<
    LP.LP.Exists2(Word(64n), res_v =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.Exists2(Nat, lo2 =>
    LP.LP.Exists2(Nat, hp2 =>
      LP.LP.And2({on_call(fn_idx, [arg_v], mem1) == Sm.Bir.Step.ret{res_v, mem2} : Sm.Bir.Step},
      LP.LP.And2(BSp.ValRelBound(labs, mem2, res_v, Pg.Program.bytes(out), lo2, hp2),
                 BSp.EncodeFit(~on_call, mem2, hp2, out))))))),
    LP.LP.Exists2(U32, st =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem_h =>
      {on_call(fn_idx, [arg_v], mem1) == Sm.Bir.Step.halt{st, mem_h} : Sm.Bir.Step}))>

def BSp.EntryWrapperOutcome(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fn_idx: U32, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +out: List<&2, Word(8n)>
) -> Data:
  BSp.Or2<
    LP.LP.Exists2(Word(64n), out_ptr_w =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
      LP.LP.And2(BSp.ExecTo(~on_call, BSp.entry_wrapper_body_stmt(fn_idx), regs, mem, Sm.Bir.Step.ret{Word.zero(64n), mem_f}),
      LP.LP.And2({Sm.Sem.load32(mem_f, 0n) == Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, out_ptr_w)) : Word(64n)},
      LP.LP.And2({Sm.Sem.load32(mem_f, 4n) == Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, BSp.word64_of_nat(List.length(&2, Word(8n), out)))) : Word(64n)},
                 {BSp.slice_bytes(List.length(&2, Word(8n), out), mem_f, Sm.Sem.addr32(out_ptr_w, 0)) == out : List<&2, Word(8n)>}))))),
    LP.LP.Exists2(U32, st =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem_h =>
      BSp.ExecTo(~on_call, BSp.entry_wrapper_body_stmt(fn_idx), regs, mem, Sm.Bir.Step.halt{st, mem_h})))>

def BSp.entry_wrapper_sound.on_enc(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fn_idx: U32, +regs: List<&2, Word(64n)>, +regs1: List<&2, Word(64n)>, +regs2: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>, +mem1: List<&2, Word(8n)>, +mem2: List<&2, Word(8n)>,
  +out: List<&2, Word(8n)>,
  +e_dec: BSp.ExecTo(~on_call, Lo.Lower.emit_decode_bytes(0n, 1n, 2n, 6n), regs, mem, Sm.Bir.Step.cont{regs1, mem1}),
  +e_call: BSp.ExecTo(~on_call, Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n}, regs1, mem1, Sm.Bir.Step.cont{regs2, mem2}),
  +hcond_nz: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}}, regs2, mem2)) == False{} : Bool},
  r_enc: BSp.EncodeOutcome(~on_call, 3n, 4n, 5n, 6n, regs2, mem2, out)
) -> BSp.EntryWrapperOutcome(~on_call, fn_idx, regs, mem, out):
  match r_enc:
    case BSp.Or2.inr{(+mh, eh)}:
      +s_if = {Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
        Lo.Lower.emit_encode_bytes(3n, 4n, 5n, 6n)} : Ir.Bir.Stmt}
      +s_ret = {Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}} : Ir.Bir.Stmt}
      +s_if_r = {Ir.Bir.Stmt.seq{s_if, s_ret} : Ir.Bir.Stmt}
      +s_call_t = {Ir.Bir.Stmt.seq{Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n}, s_if_r} : Ir.Bir.Stmt}
      +e_if = BSp.exec_to_if_false(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}}, s_ret,
        Lo.Lower.emit_encode_bytes(3n, 4n, 5n, 6n), regs2, mem2, Sm.Bir.Step.halt{1, mh}, hcond_nz, eh)
      BSp.Or2.inr{(1, (mh, BSp.exec_to_seq(~on_call, Lo.Lower.emit_decode_bytes(0n, 1n, 2n, 6n), s_call_t,
        regs, mem, regs1, mem1, Sm.Bir.Step.halt{1, mh}, {==}, e_dec,
        BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n}, s_if_r,
          regs1, mem1, regs2, mem2, Sm.Bir.Step.halt{1, mh}, {==}, e_call,
          BSp.exec_to_seq_halt(~on_call, s_if, s_ret, regs2, mem2, 1, mh, e_if)))))}
    case BSp.Or2.inl{oke}:
      (+out_ptr_w, (+regs_f, (+mem_f, (e_enc, (_, (_, (hld0, (hld4, hslice)))))))) = oke
      +s_if = {Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
        Lo.Lower.emit_encode_bytes(3n, 4n, 5n, 6n)} : Ir.Bir.Stmt}
      +s_ret = {Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}} : Ir.Bir.Stmt}
      +s_if_r = {Ir.Bir.Stmt.seq{s_if, s_ret} : Ir.Bir.Stmt}
      +s_call_t = {Ir.Bir.Stmt.seq{Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n}, s_if_r} : Ir.Bir.Stmt}
      +e_if = BSp.exec_to_if_false(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}}, s_ret,
        Lo.Lower.emit_encode_bytes(3n, 4n, 5n, 6n), regs2, mem2, Sm.Bir.Step.cont{regs_f, mem_f}, hcond_nz, e_enc)
      +e_ret = BSp.exec_to_ret(~on_call, Ir.Bir.Expr.const64{Word.zero(64n)}, regs_f, mem_f)
      +e_all = BSp.exec_to_seq(~on_call, Lo.Lower.emit_decode_bytes(0n, 1n, 2n, 6n), s_call_t,
        regs, mem, regs1, mem1, Sm.Bir.Step.ret{Word.zero(64n), mem_f}, {==}, e_dec,
        BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n}, s_if_r,
          regs1, mem1, regs2, mem2, Sm.Bir.Step.ret{Word.zero(64n), mem_f}, {==}, e_call,
          BSp.exec_to_seq(~on_call, s_if, s_ret, regs2, mem2, regs_f, mem_f, Sm.Bir.Step.ret{Word.zero(64n), mem_f}, {==},
            e_if, e_ret)))
      BSp.Or2.inl{(out_ptr_w, (mem_f, (e_all, (hld0, (hld4, hslice)))))}

def BSp.entry_wrapper_sound.on_main(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.LabsHasCodec(labs),
  +fn_idx: U32, +regs: List<&2, Word(64n)>, +regs1: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>, +mem1: List<&2, Word(8n)>,
  +p_arg: Word(64n), +out: List<&2, Word(8n)>,
  +harg: {Sm.Sem.reg_get(regs1, 2n) == p_arg : Word(64n)},
  +e_dec: BSp.ExecTo(~on_call, Lo.Lower.emit_decode_bytes(0n, 1n, 2n, 6n), regs, mem, Sm.Bir.Step.cont{regs1, mem1}),
  hrange_of: @+hp2: Nat -> BSp.EncodeRange(hp2, out),
  r_main: BSp.MainCallOutcome(~on_call, labs, fn_idx, p_arg, mem1, out)
) -> BSp.EntryWrapperOutcome(~on_call, fn_idx, regs, mem, out):
  match r_main:
    case BSp.Or2.inr{(+st, (+mh, hhalt))}:
      +s_if = {Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
        Lo.Lower.emit_encode_bytes(3n, 4n, 5n, 6n)} : Ir.Bir.Stmt}
      +s_ret = {Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}} : Ir.Bir.Stmt}
      +s_if_r = {Ir.Bir.Stmt.seq{s_if, s_ret} : Ir.Bir.Stmt}
      +s_call_t = {Ir.Bir.Stmt.seq{Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n}, s_if_r} : Ir.Bir.Stmt}
      +hc = Equal.trans(Sm.Bir.Step, on_call(fn_idx, [Sm.Sem.reg_get(regs1, 2n)], mem1),
        on_call(fn_idx, [p_arg], mem1), Sm.Bir.Step.halt{st, mh},
        Equal.cong(Word(64n), Sm.Bir.Step, w => on_call(fn_idx, [w], mem1), Sm.Sem.reg_get(regs1, 2n), p_arg, harg), hhalt)
      +e_ch = BSp.exec_to_call_halt(~on_call, fn_idx, [Ir.Bir.Expr.get{2n}], 3n, regs1, mem1, st, mh, hc)
      BSp.Or2.inr{(st, (mh, BSp.exec_to_seq(~on_call, Lo.Lower.emit_decode_bytes(0n, 1n, 2n, 6n), s_call_t,
        regs, mem, regs1, mem1, Sm.Bir.Step.halt{st, mh}, {==}, e_dec,
        BSp.exec_to_seq_halt(~on_call, Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n}, s_if_r, regs1, mem1, st, mh, e_ch))))}
    case BSp.Or2.inl{okm}:
      (+res_v, (+mem2, (+lo2, (+hp2, (hret, (+hrel2, hfit2)))))) = okm
      +regs2 = Sm.Sem.reg_set(regs1, 3n, res_v)
      +hc = Equal.trans(Sm.Bir.Step, on_call(fn_idx, [Sm.Sem.reg_get(regs1, 2n)], mem1),
        on_call(fn_idx, [p_arg], mem1), Sm.Bir.Step.ret{res_v, mem2},
        Equal.cong(Word(64n), Sm.Bir.Step, w => on_call(fn_idx, [w], mem1), Sm.Sem.reg_get(regs1, 2n), p_arg, harg), hret)
      +e_call = BSp.exec_to_call_ret(~on_call, fn_idx, [Ir.Bir.Expr.get{2n}], 3n, regs1, mem1, res_v, mem2, hc)
      +hr3 = Bp.BirP.reg_get_set_same(regs1, 3n, res_v)
      +hrel2_r = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs2, 3n), res_v, hr3) :
        BSp.ValRelBound(labs, mem2, _, Pg.Program.bytes(out), lo2, hp2); hrel2) :
        BSp.ValRelBound(labs, mem2, Sm.Sem.reg_get(regs2, 3n), Pg.Program.bytes(out), lo2, hp2)}
      +hnz = BSp.val_rel_nonzero(labs, mem2, Pg.Program.bytes(out), res_v,
        BSp.val_rel_bound_to_lp(labs, mem2, Pg.Program.bytes(out), res_v, lo2, hp2, hrel2))
      +hcond_nz = Equal.trans(Bool, Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs2, 3n)))),
        Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, res_v))), False{},
        Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))), Sm.Sem.reg_get(regs2, 3n), res_v, hr3),
        Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(b)), Sd.Word.is_zero(64n, res_v), False{}, hnz))
      BSp.entry_wrapper_sound.on_enc(~on_call, fn_idx, regs, regs1, regs2, mem, mem1, mem2, out,
        e_dec, e_call, hcond_nz,
        BSp.emit_encode_bytes_sound(~on_call, labs, hlabs, 3n, 4n, 5n, 6n, out, lo2, hp2, regs2, mem2,
          {==}, {==}, {==}, {==}, {==}, {==}, hrel2_r, hfit2, hrange_of(hp2)))

def BSp.entry_wrapper_sound.on_dec(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.LabsHasCodec(labs),
  +fn_idx: U32, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +in_bs: List<&2, Word(8n)>, +out: List<&2, Word(8n)>, +lo: Nat, +hp: Nat,
  hmain: @+arg_v: Word(64n) -> @+m1: List<&2, Word(8n)> -> @+hp1: Nat ->
    BSp.ValRelBound(labs, m1, arg_v, Pg.Program.bytes(in_bs), lo, hp1) ->
    BSp.MainCallOutcome(~on_call, labs, fn_idx, arg_v, m1, out),
  hrange_of: @+hp2: Nat -> BSp.EncodeRange(hp2, out),
  r_dec: BSp.DecodeOutcome(~on_call, labs, Lo.Lower.emit_decode_bytes(0n, 1n, 2n, 6n), 2n, 6n, regs, mem, in_bs, lo, hp)
) -> BSp.EntryWrapperOutcome(~on_call, fn_idx, regs, mem, out):
  match r_dec:
    case BSp.Or2.inr{(+mh, eh)}:
      +s_if = {Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
        Lo.Lower.emit_encode_bytes(3n, 4n, 5n, 6n)} : Ir.Bir.Stmt}
      +s_ret = {Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}} : Ir.Bir.Stmt}
      +s_call_t = {Ir.Bir.Stmt.seq{Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n}, Ir.Bir.Stmt.seq{s_if, s_ret}} : Ir.Bir.Stmt}
      BSp.Or2.inr{(1, (mh, BSp.exec_to_seq_halt(~on_call, Lo.Lower.emit_decode_bytes(0n, 1n, 2n, 6n), s_call_t, regs, mem, 1, mh, eh)))}
    case BSp.Or2.inl{okd}:
      (+p_arg, (+regs1, (+mem1, (+hp1, (e_dec, (harg, (_, (_, (_, hrel1))))))))) = okd
      BSp.entry_wrapper_sound.on_main(~on_call, labs, hlabs, fn_idx, regs, regs1, mem, mem1, p_arg, out,
        harg, e_dec, hrange_of, hmain(p_arg, mem1, hp1, hrel1))

# End-to-End `Lower.entry_wrapper` Host Codec Composition Theorem (public)!
# -------------------------------------------------------------------------
# Composes:
#   1. `Lower.emit_decode_bytes` (mem[ptr..ptr+len) -> Pg.Program.bytes(in_bs))
#   2. `main(arg)` matching `El.Eval.steps(steps, ds, Pg.Program.start(in_bs)) == Some{Pg.Program.bytes(out)}`
#   3. `Lower.emit_encode_bytes` (Pg.Program.bytes(out) -> mem_f[out_ptr..out_ptr+len(out)) & mem_f[0..8] = (out_ptr, len(out)))
#   4. `ret 0` (or clean `halt{st}` on OOM / `main` halt).
def BSp.entry_wrapper_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~alloc: @+m: List<&2, Word(8n)> -> @+w: U32 -> @+hp: Nat -> BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(w)], m), m, w, hp),
  +ds: List<&2, Bk.Def>, +steps: Nat,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.LabsHasCodec(labs),
  +fn_idx: U32,
  +len: Nat, +ptr_w: Word(64n), +len_w: Word(64n),
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +out: List<&2, Word(8n)>, +lo: Nat, +hp: Nat,
  +hptr: {Sm.Sem.reg_get(regs, 0n) == ptr_w : Word(64n)},
  +hlen: {Sm.Sem.reg_get(regs, 1n) == len_w : Word(64n)},
  +hlo_hp: {Nat.is_lt(lo, 1n+hp) == True{} : Bool},
  +hslice_lo: {Nat.is_lt(Nat.add(Sm.Sem.addr32(ptr_w, 0), len), 1n+lo) == True{} : Bool},
  hrange_in: BSp.AddrRangeOk(len, ptr_w, len_w),
  _heval: {El.Eval.steps(steps, ds, Pg.Program.start(BSp.slice_bytes(len, mem, Sm.Sem.addr32(ptr_w, 0)))) == Some{Pg.Program.bytes(out)} : Maybe<&1, Bk.Term>},
  hmain: @+arg_v: Word(64n) -> @+m1: List<&2, Word(8n)> -> @+hp1: Nat ->
    BSp.ValRelBound(labs, m1, arg_v, Pg.Program.bytes(BSp.slice_bytes(len, mem, Sm.Sem.addr32(ptr_w, 0))), lo, hp1) ->
    BSp.MainCallOutcome(~on_call, labs, fn_idx, arg_v, m1, out),
  hrange_out: @+hp2: Nat -> BSp.EncodeRange(hp2, out)
) -> BSp.EntryWrapperOutcome(~on_call, fn_idx, regs, mem, out):
  BSp.entry_wrapper_sound.on_dec(~on_call, labs, hlabs, fn_idx, regs, mem,
    BSp.slice_bytes(len, mem, Sm.Sem.addr32(ptr_w, 0)), out, lo, hp, hmain, hrange_out,
    BSp.emit_decode_bytes_sound(~on_call, ~alloc, labs, hlabs, 0n, 1n, 2n, 6n, len, regs, mem,
      ptr_w, len_w, lo, hp, {==}, {==}, {==}, {==}, hlo_hp, hslice_lo, hptr, hlen, hrange_in))

# Concrete `~alloc` instantiation witness for BendTT model synthesis (ensures 0 `out of scope` warnings!)
def BSp.entry_wrapper_oom_witness(
  +ds: List<&2, Bk.Def>, +steps: Nat, +fn_idx: U32,
  +heval: {El.Eval.steps(steps, ds, Pg.Program.start([])) == Some{Pg.Program.bytes([])} : Maybe<&1, Bk.Term>},
  hmain: @+arg_v: Word(64n) -> @+m1: List<&2, Word(8n)> -> @+hp1: Nat ->
    BSp.ValRelBound(Lo.Lower.seed_labs(), m1, arg_v, Pg.Program.bytes([]), 0n, hp1) ->
    BSp.MainCallOutcome(~BSp.oom_on_call, Lo.Lower.seed_labs(), fn_idx, arg_v, m1, [])
) -> BSp.EntryWrapperOutcome(~BSp.oom_on_call, fn_idx, [Word.zero(64n), Word.zero(64n)], [], []):
  BSp.entry_wrapper_sound(~BSp.oom_on_call, ~BSp.oom_alloc, ds, steps, Lo.Lower.seed_labs(), BSp.seed_labs_has_codec(),
    fn_idx, 0n, Word.zero(64n), Word.zero(64n), [Word.zero(64n), Word.zero(64n)], [], [], 0n, 0n,
    {==}, {==}, {==}, {==}, {==}, heval, hmain, +_ => Unit{})
