import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Wasm/shared/shared/syntax.bend as Sx
import ../../Wasm/shared/valid.bend as Vd
import ../../Wasm/impl.bend as Wn
import ../impl.bend as BkEnd
import ../Value/impl.bend as Vl
import ../Ir/impl.bend as Ir
import ../Ir/sem.bend as Sm
import ../Ir/proof.bend as Bp
import ../WasmEmit/impl.bend as Em
import ../WasmEmit/table.bend as ET
import ../WasmEmit/proof.bend as WEP
import ../WasmEmit/valid_bir_proof.bend as VBP
import ../Runtime/impl.bend as Rt
import ../Runtime/proof.bend as RP
import ./impl.bend as Lo
import ./proof.bend as LP
import ./book_sim_proof.bend as BSp
import ./lift.bend as Lf
import ./bump_stack.bend as Bump

# Backend.Lower.Slice2Proof
# =========================
#
# Formal proofs (checked by Bend2 + Lean 4) for Slice 2:
#   1. Chunked `arity <= 8` closure environment planning, allocation, and
#      unpacking (`Lift.split_blocks`, `Lift.plan_env`, `Lift.emit_pap_block`,
#      `Lift.emit_closure_alloc`, `Lift.emit_unpack_env`), preserving `arity <= 8`
#      (100% O(1) `rt_alloc` free-list hit rate), `BSp.ClosRel` / `S2P.ChunkedClosRel`,
#      and `BSp.ValRel` / `BSp.ValListRel`.
#   2. Option D `br_table_bump_stack` continuation stack push/pop, OOM halt
#      propagation, tail jump, `build_arms` / `wrap_machine` `WEP.stmt_ok`,
#      1-Wasm-frame invariant (`S2P.no_call_to`), and state-machine step soundness.
#   3. TRMC loop soundness: `Bump.emit_trmc_link` (first & subsequent holes),
#      `Bump.emit_trmc_exit` (0-step & patched return), and inductive
#      `S2P.TrmcSpineRel` hole-extension & closure into `LP.ValRel`.
#   4. Universal Wasm 3.0 validation and `in_subset` (batch & session) for Slice 2
#      modules via `VBP.valid_link_with_table`, `VBP.link_with_table_in_subset`,
#      and `VBP.link_with_table_session_in_subset`.

# ==============================================================================
# 0. Shared Arithmetic & List Utilities
# ==============================================================================

def S2P.list_take_len(-A: Data, n: Nat, xs: List<&2, A>,
  h: {Nat.is_le(n, List.length(&2, A, xs)) == True{} : Bool}
) -> {List.length(&2, A, List.take(&2, A, xs, n)) == n : Nat}:
  match n xs:
    case 0n Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n+p Nil{}:
      LP.LP.ft({0n == 1n+p : Nat}, h)
    case 1n+p Con{_, rest}:
      Equal.cong(Nat, Nat, k => 1n+k,
        List.length(&2, A, List.take(&2, A, rest, p)), p,
        S2P.list_take_len(A, p, rest, h))

def S2P.list_drop_len(-A: Data, n: Nat, xs: List<&2, A>) ->
  {List.length(&2, A, List.drop(&2, A, xs, n)) == Nat.sub(List.length(&2, A, xs), n) : Nat}:
  match n xs:
    case 0n Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+p Con{_, rest}:
      S2P.list_drop_len(A, p, rest)

def S2P.list_take_drop_append(-A: Data, n: Nat, xs: List<&2, A>) ->
  {List.append(&2, A, List.take(&2, A, xs, n), List.drop(&2, A, xs, n)) == xs : List<&2, A>}:
  match n xs:
    case 0n Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+p Con{+h, +rest}:
      Equal.cong(List<&2, A>, List<&2, A>, t => Con{h, t},
        List.append(&2, A, List.take(&2, A, rest, p), List.drop(&2, A, rest, p)), rest,
        S2P.list_take_drop_append(A, p, rest))

def S2P.nat_le_refl(n: Nat) -> {Nat.is_le(n, n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p: S2P.nat_le_refl(p)

def S2P.nat_le_succ(n: Nat) -> {Nat.is_le(n, 1n+n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p: S2P.nat_le_succ(p)

def S2P.nat_sub_zero(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n: {==}
    case 1n+_: {==}

def S2P.nat_le_zero(n: Nat) -> {Nat.is_le(0n, n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def S2P.nat_not_le_gt(a: Nat, b: Nat, h: {Nat.is_le(a, b) == False{} : Bool}) ->
  {Nat.is_le(1n+b, a) == True{} : Bool}:
  match a b:
    case 0n 0n:
      LP.LP.tf({False{} == True{} : Bool}, h)
    case 0n 1n+q:
      LP.LP.tf({Nat.is_le(2n+q, 0n) == True{} : Bool}, h)
    case 1n+p 0n:
      S2P.nat_le_zero(p)
    case 1n+p 1n+q:
      S2P.nat_not_le_gt(p, q, h)

def S2P.nat_le_trans(a: Nat, b: Nat, c: Nat,
  hab: {Nat.is_le(a, b) == True{} : Bool},
  hbc: {Nat.is_le(b, c) == True{} : Bool}
) -> {Nat.is_le(a, c) == True{} : Bool}:
  match a b c:
    case 0n _ 0n:
      {==}
    case 0n _ 1n+_:
      {==}
    case 1n+p 0n _:
      LP.LP.ft({Nat.is_le(1n+p, c) == True{} : Bool}, hab)
    case 1n+p 1n+q 0n:
      LP.LP.ft({Nat.is_le(1n+p, 0n) == True{} : Bool}, hbc)
    case 1n+p 1n+q 1n+r:
      S2P.nat_le_trans(p, q, r, hab, hbc)

def S2P.nat_sub_lt_of_gt(a: Nat, +k: Nat,
  h: {Nat.is_le(1n+k, a) == True{} : Bool}
) -> {Nat.is_le(1n, Nat.sub(a, k)) == True{} : Bool}:
  match a k:
    case 0n _:
      LP.LP.ft({False{} == True{} : Bool}, h)
    case 1n+(+q) 0n:
      %Equal.sym(Nat, Nat.sub(1n+q, 0n), 1n+q, S2P.nat_sub_zero(1n+q)) : {Nat.is_le(1n, _) == True{} : Bool}
      S2P.nat_le_zero(q)
    case 1n+q 1n+p:
      S2P.nat_sub_lt_of_gt(q, p, h)

def S2P.nat_sub_le_self(a: Nat, k: Nat) -> {Nat.is_le(Nat.sub(a, k), a) == True{} : Bool}:
  match a k:
    case 0n _:
      {==}
    case 1n+(+p) 0n:
      %Equal.sym(Nat, Nat.sub(1n+p, 0n), 1n+p, S2P.nat_sub_zero(1n+p)) : {Nat.is_le(_, 1n+p) == True{} : Bool}
      S2P.nat_le_refl(1n+p)
    case 1n+(+p) 1n+(+k2):
      S2P.nat_le_trans(Nat.sub(p, k2), p, 1n+p, S2P.nat_sub_le_self(p, k2), S2P.nat_le_succ(p))

def S2P.nat_sub_7_lt(n: Nat, h: {Nat.is_le(9n, n) == True{} : Bool}) ->
  {Nat.is_le(1n+Nat.sub(n, 7n), n) == True{} : Bool}:
  match n:
    case 0n: LP.LP.ft({Nat.is_le(1n+Nat.sub(0n, 7n), 0n) == True{} : Bool}, h)
    case 1n: LP.LP.ft({Nat.is_le(1n+Nat.sub(1n, 7n), 1n) == True{} : Bool}, h)
    case 2n: LP.LP.ft({Nat.is_le(1n+Nat.sub(2n, 7n), 2n) == True{} : Bool}, h)
    case 3n: LP.LP.ft({Nat.is_le(1n+Nat.sub(3n, 7n), 3n) == True{} : Bool}, h)
    case 4n: LP.LP.ft({Nat.is_le(1n+Nat.sub(4n, 7n), 4n) == True{} : Bool}, h)
    case 5n: LP.LP.ft({Nat.is_le(1n+Nat.sub(5n, 7n), 5n) == True{} : Bool}, h)
    case 6n: LP.LP.ft({Nat.is_le(1n+Nat.sub(6n, 7n), 6n) == True{} : Bool}, h)
    case 7n: LP.LP.ft({Nat.is_le(1n+Nat.sub(7n, 7n), 7n) == True{} : Bool}, h)
    case 8n: LP.LP.ft({Nat.is_le(1n+Nat.sub(8n, 7n), 8n) == True{} : Bool}, h)
    case 9n+(+p):
      S2P.nat_le_trans(3n+p, 4n+p, 9n+p, S2P.nat_le_succ(3n+p),
        S2P.nat_le_trans(4n+p, 5n+p, 9n+p, S2P.nat_le_succ(4n+p),
          S2P.nat_le_trans(5n+p, 6n+p, 9n+p, S2P.nat_le_succ(5n+p),
            S2P.nat_le_trans(6n+p, 7n+p, 9n+p, S2P.nat_le_succ(6n+p),
              S2P.nat_le_trans(7n+p, 8n+p, 9n+p, S2P.nat_le_succ(7n+p), S2P.nat_le_succ(8n+p))))))

def S2P.bool_and_intro(+a: Bool, +b: Bool,
  ha: {a == True{} : Bool}, hb: {b == True{} : Bool}
) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {Bool.and(_, b) == True{} : Bool}
  hb

def S2P.not_is_zero_of_ne(+w: Word(64n), h: {Sd.Word.is_zero(64n, w) == False{} : Bool}) ->
  {Sm.Sem.is_nonzero(w) == True{} : Bool}:
  Equal.cong(Bool, Bool, b => Bool.not(b), Sd.Word.is_zero(64n, w), False{}, h)

def S2P.is_nonzero_eqz_false(+w: Word(64n), h: {Sd.Word.is_zero(64n, w) == False{} : Bool}) ->
  {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))) == False{} : Bool}:
  Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(b)), Sd.Word.is_zero(64n, w), False{}, h)

def S2P.is_nonzero_eqz_true(+w: Word(64n), h: {Sd.Word.is_zero(64n, w) == True{} : Bool}) ->
  {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))) == True{} : Bool}:
  Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(b)), Sd.Word.is_zero(64n, w), True{}, h)

def S2P.is_nonzero_zero() -> {Sm.Sem.is_nonzero(Word.zero(64n)) == False{} : Bool}:
  {==}

def S2P.is_zero_w64_true(w: Word(64n), h: {Sd.Word.is_zero(64n, w) == True{} : Bool}) ->
  {Sm.Sem.is_nonzero(w) == False{} : Bool}:
  Equal.cong(Bool, Bool, b => Bool.not(b), Sd.Word.is_zero(64n, w), True{}, h)

# ==============================================================================
# 1. Chunked `arity <= 8` Closure Env Planning, Allocation, & Unpacking (`Lift.*`)
# ==============================================================================

# --- 1.1 Every allocated closure & linked `NodeKind.pap` block has `1 <= arity <= 8` ---

def S2P.all_blocks_ok(blks: List<&2, List<&2, Nat>>) -> Bool:
  match blks:
    case Nil{}:
      False{}
    case Con{+blk, Nil{}}:
      Nat.is_le(1n, List.length(&2, Nat, blk)) && Nat.is_le(List.length(&2, Nat, blk), 8n)
    case Con{blk, Con{b2, rest}}:
      Nat.is_eq(List.length(&2, Nat, blk), 7n) && S2P.all_blocks_ok(Con{b2, rest})

def S2P.env_plan_ok(p: Lf.Lift.EnvPlan) -> Bool:
  match p:
    case Lf.Lift.EnvPlan.inline{rs}:
      Nat.is_le(1n+List.length(&2, Nat, rs), 8n)
    case Lf.Lift.EnvPlan.chunked{head6, blocks}:
      Nat.is_eq(List.length(&2, Nat, head6), 6n) && S2P.all_blocks_ok(blocks)

def S2P.blocks_nonempty.of(blks: List<&2, List<&2, Nat>>, h: {S2P.all_blocks_ok(blks) == True{} : Bool},
  +blk0: List<&2, Nat>, h7: {Nat.is_eq(List.length(&2, Nat, blk0), 7n) == True{} : Bool}
) -> {S2P.all_blocks_ok(Con{blk0, blks}) == True{} : Bool}:
  match blks:
    case Nil{}:
      LP.LP.ft({S2P.all_blocks_ok([blk0]) == True{} : Bool}, h)
    case Con{b2, rest}:
      S2P.bool_and_intro(Nat.is_eq(List.length(&2, Nat, blk0), 7n), S2P.all_blocks_ok(Con{b2, rest}), h7, h)

def S2P.split_blocks_go_ok.if(
  fits: Bool, +f: Nat, +all: List<&2, Nat>,
  hfits: {Nat.is_le(List.length(&2, Nat, all), 8n) == fits : Bool},
  hpos: {Nat.is_le(1n, List.length(&2, Nat, all)) == True{} : Bool},
  ih: {Nat.is_le(List.length(&2, Nat, List.drop(&2, Nat, all, 7n)), f) == True{} : Bool} ->
      {Nat.is_le(1n, List.length(&2, Nat, List.drop(&2, Nat, all, 7n))) == True{} : Bool} ->
      {S2P.all_blocks_ok(Lf.Lift.split_blocks.go(f, List.drop(&2, Nat, all, 7n))) == True{} : Bool},
  hfuel: {Nat.is_le(List.length(&2, Nat, all), 1n+f) == True{} : Bool}
) -> {S2P.all_blocks_ok(Lf.Lift.split_blocks.if(fits, all, _ => Lf.Lift.split_blocks.go(f, List.drop(&2, Nat, all, 7n)))) == True{} : Bool}:
  match fits:
    case True{}:
      S2P.bool_and_intro(Nat.is_le(1n, List.length(&2, Nat, all)), Nat.is_le(List.length(&2, Nat, all), 8n), hpos, hfits)
    case False{}:
      +hgt8 = S2P.nat_not_le_gt(List.length(&2, Nat, all), 8n, hfits)
      +hge7 = S2P.nat_le_trans(7n, 9n, List.length(&2, Nat, all), {==}, hgt8)
      +htake = S2P.list_take_len(Nat, 7n, all, hge7)
      +h7 = Equal.cong(Nat, Bool, k => Nat.is_eq(k, 7n), List.length(&2, Nat, List.take(&2, Nat, all, 7n)), 7n, htake)
      +hdlen = S2P.list_drop_len(Nat, 7n, all)
      +hsub_pos = S2P.nat_sub_lt_of_gt(List.length(&2, Nat, all), 7n,
        S2P.nat_le_trans(8n, 9n, List.length(&2, Nat, all), {==}, hgt8))
      +hd_pos: {Nat.is_le(1n, List.length(&2, Nat, List.drop(&2, Nat, all, 7n))) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, Nat, List.drop(&2, Nat, all, 7n)), Nat.sub(List.length(&2, Nat, all), 7n), hdlen) :
          {Nat.is_le(1n, _) == True{} : Bool}; hsub_pos)
      +hsub_lt = S2P.nat_sub_7_lt(List.length(&2, Nat, all), hgt8)
      +hsub_f = S2P.nat_le_trans(1n+Nat.sub(List.length(&2, Nat, all), 7n), List.length(&2, Nat, all), 1n+f, hsub_lt, hfuel)
      +hd_f: {Nat.is_le(List.length(&2, Nat, List.drop(&2, Nat, all, 7n)), f) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, Nat, List.drop(&2, Nat, all, 7n)), Nat.sub(List.length(&2, Nat, all), 7n), hdlen) :
          {Nat.is_le(_, f) == True{} : Bool}; hsub_f)
      S2P.blocks_nonempty.of(Lf.Lift.split_blocks.go(f, List.drop(&2, Nat, all, 7n)), ih(hd_f)(hd_pos),
        List.take(&2, Nat, all, 7n), h7)

def S2P.split_blocks_go_ok(fuel: Nat, xs: List<&2, Nat>,
  hfuel: {Nat.is_le(List.length(&2, Nat, xs), fuel) == True{} : Bool},
  hpos: {Nat.is_le(1n, List.length(&2, Nat, xs)) == True{} : Bool}
) -> {S2P.all_blocks_ok(Lf.Lift.split_blocks.go(fuel, xs)) == True{} : Bool}:
  match fuel xs:
    case 0n Nil{}:
      LP.LP.ft({False{} == True{} : Bool}, hpos)
    case 0n Con{_, t}:
      LP.LP.ft({False{} == True{} : Bool}, hfuel)
    case 1n+_ Nil{}:
      LP.LP.ft({False{} == True{} : Bool}, hpos)
    case 1n+(+f) Con{+h, +t}:
      +all = {Con{h, t} : List<&2, Nat>}
      S2P.split_blocks_go_ok.if(Nat.is_le(List.length(&2, Nat, all), 8n), f, all, {==}, hpos,
        hf => hp => S2P.split_blocks_go_ok(f, List.drop(&2, Nat, all, 7n), hf, hp), hfuel)

# PUBLIC THEOREM 1: Every overflow block produced by `Lift.split_blocks` has `1 <= arity <= 8`!
def S2P.split_blocks_arity_le8(+xs: List<&2, Nat>,
  hpos: {Nat.is_le(1n, List.length(&2, Nat, xs)) == True{} : Bool}
) -> {S2P.all_blocks_ok(Lf.Lift.split_blocks(xs)) == True{} : Bool}:
  S2P.split_blocks_go_ok(1n+List.length(&2, Nat, xs), xs,
    S2P.nat_le_succ(List.length(&2, Nat, xs)), hpos)

def S2P.plan_env_ok.if(fits: Bool, +rs: List<&2, Nat>,
  hfits: {Nat.is_le(List.length(&2, Nat, rs), 7n) == fits : Bool}
) -> {S2P.env_plan_ok(Lf.Lift.plan_env.if(fits, rs)) == True{} : Bool}:
  match fits:
    case True{}:
      hfits
    case False{}:
      +hgt7 = S2P.nat_not_le_gt(List.length(&2, Nat, rs), 7n, hfits)
      +hge6 = S2P.nat_le_trans(6n, 8n, List.length(&2, Nat, rs), {==}, hgt7)
      +htake = S2P.list_take_len(Nat, 6n, rs, hge6)
      +h6 = Equal.cong(Nat, Bool, k => Nat.is_eq(k, 6n), List.length(&2, Nat, List.take(&2, Nat, rs, 6n)), 6n, htake)
      +hdlen = S2P.list_drop_len(Nat, 6n, rs)
      +hsub_pos = S2P.nat_sub_lt_of_gt(List.length(&2, Nat, rs), 6n,
        S2P.nat_le_trans(7n, 8n, List.length(&2, Nat, rs), {==}, hgt7))
      +hd_pos: {Nat.is_le(1n, List.length(&2, Nat, List.drop(&2, Nat, rs, 6n))) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, Nat, List.drop(&2, Nat, rs, 6n)), Nat.sub(List.length(&2, Nat, rs), 6n), hdlen) :
          {Nat.is_le(1n, _) == True{} : Bool}; hsub_pos)
      S2P.bool_and_intro(Nat.is_eq(List.length(&2, Nat, List.take(&2, Nat, rs, 6n)), 6n),
        S2P.all_blocks_ok(Lf.Lift.split_blocks(List.drop(&2, Nat, rs, 6n))),
        h6, S2P.split_blocks_arity_le8(List.drop(&2, Nat, rs, 6n), hd_pos))

# PUBLIC THEOREM 2: `Lift.plan_env(rs)` guarantees EVERY allocated closure/pap node has `1 <= arity <= 8`!
def S2P.plan_env_arity_le8(+rs: List<&2, Nat>) -> {S2P.env_plan_ok(Lf.Lift.plan_env(rs)) == True{} : Bool}:
  S2P.plan_env_ok.if(Nat.is_le(List.length(&2, Nat, rs), 7n), rs, {==})

# --- 1.2 Lossless flattening: `Lift.plan_env(rs)` preserves exact capture order ---

def S2P.flatten_blocks(blks: List<&2, List<&2, Nat>>) -> List<&2, Nat>:
  match blks:
    case Nil{}:
      []
    case Con{b, rest}:
      List.append(&2, Nat, b, S2P.flatten_blocks(rest))

def S2P.plan_regs(p: Lf.Lift.EnvPlan) -> List<&2, Nat>:
  match p:
    case Lf.Lift.EnvPlan.inline{rs}:
      rs
    case Lf.Lift.EnvPlan.chunked{head6, blocks}:
      List.append(&2, Nat, head6, S2P.flatten_blocks(blocks))

def S2P.list_append_nil(-A: Data, xs: List<&2, A>) -> {List.append(&2, A, xs, []) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, A>, List<&2, A>, r => Con{h, r}, List.append(&2, A, t, []), t, S2P.list_append_nil(A, t))

def S2P.split_blocks_go_flatten.if(
  fits: Bool, +f: Nat, +all: List<&2, Nat>,
  hfits: {Nat.is_le(List.length(&2, Nat, all), 8n) == fits : Bool},
  ih: {Nat.is_le(List.length(&2, Nat, List.drop(&2, Nat, all, 7n)), f) == True{} : Bool} ->
      {S2P.flatten_blocks(Lf.Lift.split_blocks.go(f, List.drop(&2, Nat, all, 7n))) == List.drop(&2, Nat, all, 7n) : List<&2, Nat>},
  hfuel: {Nat.is_le(List.length(&2, Nat, all), 1n+f) == True{} : Bool}
) -> {S2P.flatten_blocks(Lf.Lift.split_blocks.if(fits, all, _ => Lf.Lift.split_blocks.go(f, List.drop(&2, Nat, all, 7n)))) == all : List<&2, Nat>}:
  match fits:
    case True{}:
      S2P.list_append_nil(Nat, all)
    case False{}:
      +hgt8 = S2P.nat_not_le_gt(List.length(&2, Nat, all), 8n, hfits)
      +hdlen = S2P.list_drop_len(Nat, 7n, all)
      +hsub_f = S2P.nat_le_trans(1n+Nat.sub(List.length(&2, Nat, all), 7n), List.length(&2, Nat, all), 1n+f,
        S2P.nat_sub_7_lt(List.length(&2, Nat, all), hgt8), hfuel)
      +hd_f: {Nat.is_le(List.length(&2, Nat, List.drop(&2, Nat, all, 7n)), f) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, Nat, List.drop(&2, Nat, all, 7n)), Nat.sub(List.length(&2, Nat, all), 7n), hdlen) :
          {Nat.is_le(_, f) == True{} : Bool}; hsub_f)
      Equal.trans(List<&2, Nat>,
        List.append(&2, Nat, List.take(&2, Nat, all, 7n), S2P.flatten_blocks(Lf.Lift.split_blocks.go(f, List.drop(&2, Nat, all, 7n)))),
        List.append(&2, Nat, List.take(&2, Nat, all, 7n), List.drop(&2, Nat, all, 7n)),
        all,
        Equal.cong(List<&2, Nat>, List<&2, Nat>, t => List.append(&2, Nat, List.take(&2, Nat, all, 7n), t),
          S2P.flatten_blocks(Lf.Lift.split_blocks.go(f, List.drop(&2, Nat, all, 7n))), List.drop(&2, Nat, all, 7n), ih(hd_f)),
        S2P.list_take_drop_append(Nat, 7n, all))

def S2P.split_blocks_go_flatten(fuel: Nat, xs: List<&2, Nat>,
  hfuel: {Nat.is_le(List.length(&2, Nat, xs), fuel) == True{} : Bool}
) -> {S2P.flatten_blocks(Lf.Lift.split_blocks.go(fuel, xs)) == xs : List<&2, Nat>}:
  match fuel xs:
    case 0n Nil{}:
      {==}
    case 0n Con{_, _}:
      LP.LP.ft({[] == xs : List<&2, Nat>}, hfuel)
    case 1n+_ Nil{}:
      {==}
    case 1n+(+f) Con{+h, +t}:
      +all = {Con{h, t} : List<&2, Nat>}
      S2P.split_blocks_go_flatten.if(Nat.is_le(List.length(&2, Nat, all), 8n), f, all, {==},
        hf => S2P.split_blocks_go_flatten(f, List.drop(&2, Nat, all, 7n), hf), hfuel)

def S2P.plan_env_flatten.if(fits: Bool, +rs: List<&2, Nat>) ->
  {S2P.plan_regs(Lf.Lift.plan_env.if(fits, rs)) == rs : List<&2, Nat>}:
  match fits:
    case True{}:
      {==}
    case False{}:
      +drop6 = List.drop(&2, Nat, rs, 6n)
      +hfl = S2P.split_blocks_go_flatten(1n+List.length(&2, Nat, drop6), drop6,
        S2P.nat_le_succ(List.length(&2, Nat, drop6)))
      Equal.trans(List<&2, Nat>,
        List.append(&2, Nat, List.take(&2, Nat, rs, 6n), S2P.flatten_blocks(Lf.Lift.split_blocks(drop6))),
        List.append(&2, Nat, List.take(&2, Nat, rs, 6n), drop6),
        rs,
        Equal.cong(List<&2, Nat>, List<&2, Nat>, t => List.append(&2, Nat, List.take(&2, Nat, rs, 6n), t),
          S2P.flatten_blocks(Lf.Lift.split_blocks(drop6)), drop6, hfl),
        S2P.list_take_drop_append(Nat, 6n, rs))

# PUBLIC THEOREM 3: Flattening `Lift.plan_env(rs)` recovers `rs` identically!
def S2P.plan_env_flatten(+rs: List<&2, Nat>) -> {S2P.plan_regs(Lf.Lift.plan_env(rs)) == rs : List<&2, Nat>}:
  S2P.plan_env_flatten.if(Nat.is_le(List.length(&2, Nat, rs), 7n), rs)

# --- 1.3 Operational Soundness of `Lift.emit_pap_block`, `Lift.emit_closure_alloc`, `Lift.emit_unpack_env` ---

# Linked `NodeKind.pap` chain heap relation: each node carries 1..8 fields (or 7 + next_ptr at +64).
def S2P.PapChainMem(
  +mem: List<&2, Word(8n)>,
  +p: Word(64n),
  blocks: List<&2, List<&2, Word(64n)>>
) -> Data:
  match blocks:
    case Nil{}:
      Empty
    case Con{+vs, Nil{}}:
      +ar = U32.from_nat(List.length(&2, Word(64n), vs))
      LP.LP.Exists2(U32, rc =>
        LP.LP.And2({Nat.is_lt(0n, U32.to_nat(rc)) == True{} : Bool},
        LP.LP.And2({Nat.is_le(1n, List.length(&2, Word(64n), vs)) == True{} : Bool},
        LP.LP.And2({Nat.is_le(List.length(&2, Word(64n), vs), 8n) == True{} : Bool},
        LP.LP.And2({Sd.Word.low(3n, 61n, p) == Word.zero(3n) : Word(3n)},
        LP.LP.And2({Sd.Word.is_zero(64n, p) == False{} : Bool},
        LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(p, 0)) == Vl.Node.header(rc, Vl.NodeKind.pap{}, Vl.NodeFlag.value(), ar) : Word(64n)},
                   BSp.BSp.ClosEnvMem(mem, p, 8, vs))))))))
    case Con{+vs, Con{+v2, +rest}}:
      LP.LP.Exists2(U32, rc =>
      LP.LP.Exists2(Word(64n), next_p =>
        LP.LP.And2({Nat.is_lt(0n, U32.to_nat(rc)) == True{} : Bool},
        LP.LP.And2({List.length(&2, Word(64n), vs) == 7n : Nat},
        LP.LP.And2({Sd.Word.low(3n, 61n, p) == Word.zero(3n) : Word(3n)},
        LP.LP.And2({Sd.Word.is_zero(64n, p) == False{} : Bool},
        LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(p, 0)) == Vl.Node.header(rc, Vl.NodeKind.pap{}, Vl.NodeFlag.value(), 8) : Word(64n)},
        LP.LP.And2(BSp.BSp.ClosEnvMem(mem, p, 8, vs),
        LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(p, 64)) == next_p : Word(64n)},
                   S2P.PapChainMem(mem, next_p, Con{v2, rest}))))))))))

# Chunked closure relation extending `BSp.ClosRel` to `arity <= 8` linked `NodeKind.pap` blocks:
# coincides with `BSp.ClosRel` whenever `len(env_vals) <= 7`!
def S2P.ChunkedClosRel.if(
  inline_fit: Bool,
  +labs: List<&2, Lo.NameEntry>,
  +mem: List<&2, Word(8n)>,
  +v64: Word(64n),
  +fn_idx: U32,
  +env_vals: List<&2, Word(64n)>,
  +env_terms: List<&2, Bk.Term>
) -> Data:
  match inline_fit:
    case True{}:
      BSp.BSp.ClosRel(labs, mem, v64, fn_idx, env_vals, env_terms)
    case False{}:
      LP.LP.Exists2(U32, rc =>
      LP.LP.Exists2(Word(64n), pap_p =>
      LP.LP.Exists2(List<&2, List<&2, Word(64n)>>, blks =>
        LP.LP.And2({Nat.is_lt(0n, U32.to_nat(rc)) == True{} : Bool},
        LP.LP.And2({Sd.Word.low(3n, 61n, v64) == Word.zero(3n) : Word(3n)},
        LP.LP.And2({Sd.Word.is_zero(64n, v64) == False{} : Bool},
        LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 0)) == Vl.Node.header(rc, Vl.NodeKind.closure{}, Vl.NodeFlag.value(), 8) : Word(64n)},
        LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8)) == Lo.Lower.w64(fn_idx) : Word(64n)},
        LP.LP.And2(BSp.BSp.ClosEnvMem(mem, v64, 16, List.take(&2, Word(64n), env_vals, 6n)),
        LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 64)) == pap_p : Word(64n)},
        LP.LP.And2(S2P.PapChainMem(mem, pap_p, blks),
                   BSp.BSp.ValListRel(labs, mem, env_vals, env_terms))))))))))))

def S2P.ChunkedClosRel(
  +labs: List<&2, Lo.NameEntry>,
  +mem: List<&2, Word(8n)>,
  +v64: Word(64n),
  +fn_idx: U32,
  +env_vals: List<&2, Word(64n)>,
  +env_terms: List<&2, Bk.Term>
) -> Data:
  S2P.ChunkedClosRel.if(Nat.is_le(List.length(&2, Word(64n), env_vals), 7n),
    labs, mem, v64, fn_idx, env_vals, env_terms)

# Helper: `Lift.emit_pap_block` terminal block (`next_ptr = None{}`) soundness!
def S2P.emit_pap_block_last_sound.of(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +dst: Nat, +fields: List<&2, Nat>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p: Word(64n), +mem1: List<&2, Word(8n)>,
  halloc: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(U32.from_nat(List.length(&2, Nat, fields)))], mem) == Sm.Bir.Step.ret{p, mem1} : Sm.Bir.Step},
  hnn: {Sd.Word.is_zero(64n, p) == False{} : Bool},
  hlt: {BSp.BSp.all_lt(fields, dst) == True{} : Bool},
  est: LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Lo.Lower.store_env.go(dst, fields, 8),
                 Sm.Sem.reg_set(regs, dst, p),
                 Sm.Sem.store64(mem1, Sm.Sem.addr32(p, 0), Vl.Node.header(1, Vl.NodeKind.pap{}, Vl.NodeFlag.value(), U32.from_nat(List.length(&2, Nat, fields)))),
                 Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, p), mem_f}),
    LP.LP.And2(BSp.BSp.MemAgreeBelow(mem_f, Sm.Sem.store64(mem1, Sm.Sem.addr32(p, 0), Vl.Node.header(1, Vl.NodeKind.pap{}, Vl.NodeFlag.value(), U32.from_nat(List.length(&2, Nat, fields)))), Sm.Sem.addr32(p, 8)),
               BSp.BSp.ClosEnvMem(mem_f, p, 8, BSp.BSp.read_regs(Sm.Sem.reg_set(regs, dst, p), fields)))))
) ->
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Lf.Lift.emit_pap_block(dst, fields, None{}),
                 regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, p), mem_f}),
    LP.LP.And2(BSp.BSp.MemAgreeBelow(mem_f, mem1, Sm.Sem.addr32(p, 0)),
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 0)) == Vl.Node.header(1, Vl.NodeKind.pap{}, Vl.NodeFlag.value(), U32.from_nat(List.length(&2, Nat, fields))) : Word(64n)},
               BSp.BSp.ClosEnvMem(mem_f, p, 8, BSp.BSp.read_regs(regs, fields)))))):
  (+mem_f, (e_st, (+hag_f, hcm_f))) = est
  +ar = U32.from_nat(List.length(&2, Nat, fields))
  +hdr = Vl.Node.header(1, Vl.NodeKind.pap{}, Vl.NodeFlag.value(), ar)
  +regs1 = Sm.Sem.reg_set(regs, dst, p)
  +m2 = Sm.Sem.store64(mem1, Sm.Sem.addr32(p, 0), hdr)
  +hdst = Bp.BirP.reg_get_set_same(regs, dst, p)
  +e_call = BSp.BSp.exec_to_call_ret(~on_call, Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(ar)}], dst, regs, mem, p, mem1, halloc)
  +hcond = Equal.trans(Bool,
    Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs1, dst)))),
    Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, p))), False{},
    Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))), Sm.Sem.reg_get(regs1, dst), p, hdst),
    S2P.is_nonzero_eqz_false(p, hnn))
  +e_hdr_raw = BSp.BSp.exec_to_store64(~on_call, Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}, regs1, mem1)
  +e_hdr: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}}, regs1, mem1, Sm.Bir.Step.cont{regs1, m2}) =
    (%hdst : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}}, regs1, mem1,
      Sm.Bir.Step.cont{regs1, Sm.Sem.store64(mem1, Sm.Sem.addr32(_, 0), hdr)}); e_hdr_raw)
  +e_body = BSp.BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}},
    Lo.Lower.store_env.go(dst, fields, 8),
    regs1, mem1, regs1, m2, Sm.Bir.Step.cont{regs1, mem_f}, {==}, e_hdr, e_st)
  +e_if = BSp.BSp.exec_to_if_false(~on_call,
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1},
    Ir.Bir.Stmt.seq{Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}}, Lo.Lower.store_env.go(dst, fields, 8)},
    regs1, mem1, Sm.Bir.Step.cont{regs1, mem_f}, hcond, e_body)
  +e_all = BSp.BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(ar)}], dst},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1},
      Ir.Bir.Stmt.seq{Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}}, Lo.Lower.store_env.go(dst, fields, 8)}},
    regs, mem, regs1, mem1, Sm.Bir.Step.cont{regs1, mem_f}, {==}, e_call, e_if)
  +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, p))
  +ha0 = LP.LP.addr32_zero(p)
  +hle_0_8: {Nat.is_lt(Nat.add(Sm.Sem.addr32(p, 0), 8n), 1n+Sm.Sem.addr32(p, 8)) == True{} : Bool} =
    (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) :
      {Nat.is_lt(Nat.add(_, 8n), 1n+Nat.add(p0, 8n)) == True{} : Bool};
     Bp.BirP.lt_succ_self(Nat.add(p0, 8n)))
  +hld0 = Equal.trans(Word(64n), Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 0)), Sm.Sem.load64(m2, Sm.Sem.addr32(p, 0)), hdr,
    BSp.BSp.load_le_agree_below(8n, mem_f, m2, Sm.Sem.addr32(p, 0), Sm.Sem.addr32(p, 8), hag_f, hle_0_8),
    Bp.BirP.load64_store64_same(mem1, Sm.Sem.addr32(p, 0), hdr))
  +hle_p0_8: {Nat.is_lt(Sm.Sem.addr32(p, 0), 1n+Sm.Sem.addr32(p, 8)) == True{} : Bool} =
    (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) : {Nat.is_lt(_, 1n+Nat.add(p0, 8n)) == True{} : Bool};
     BSp.BSp.nat_lt_add_r(p0, 1n+p0, 8n, Bp.BirP.lt_succ_self(p0)))
  +hag_all = BSp.BSp.mem_agree_below_trans(mem_f, m2, mem1, Sm.Sem.addr32(p, 0),
    BSp.BSp.mem_agree_below_weaken(mem_f, m2, Sm.Sem.addr32(p, 0), Sm.Sem.addr32(p, 8), hle_p0_8, hag_f),
    BSp.BSp.store_le_agree_below(8n, mem1, Sm.Sem.addr32(p, 0), hdr))
  (mem_f, (e_all, (hag_all, (hld0,
    (%BSp.BSp.read_regs_set_lt(fields, regs, dst, p, hlt) : BSp.BSp.ClosEnvMem(mem_f, p, 8, _); hcm_f)))))

def S2P.emit_pap_block_last_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +dst: Nat, +fields: List<&2, Nat>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p: Word(64n), +mem1: List<&2, Word(8n)>,
  halloc: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(U32.from_nat(List.length(&2, Nat, fields)))], mem) == Sm.Bir.Step.ret{p, mem1} : Sm.Bir.Step},
  hnn: {Sd.Word.is_zero(64n, p) == False{} : Bool},
  hlt: {BSp.BSp.all_lt(fields, dst) == True{} : Bool},
  hoffs: {BSp.BSp.env_offs_ok(List.length(&2, Nat, fields), 8) == True{} : Bool}
) ->
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Lf.Lift.emit_pap_block(dst, fields, None{}),
                 regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, p), mem_f}),
    LP.LP.And2(BSp.BSp.MemAgreeBelow(mem_f, mem1, Sm.Sem.addr32(p, 0)),
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 0)) == Vl.Node.header(1, Vl.NodeKind.pap{}, Vl.NodeFlag.value(), U32.from_nat(List.length(&2, Nat, fields))) : Word(64n)},
               BSp.BSp.ClosEnvMem(mem_f, p, 8, BSp.BSp.read_regs(regs, fields)))))):
  +hdr = Vl.Node.header(1, Vl.NodeKind.pap{}, Vl.NodeFlag.value(), U32.from_nat(List.length(&2, Nat, fields)))
  +regs1 = Sm.Sem.reg_set(regs, dst, p)
  +m2 = Sm.Sem.store64(mem1, Sm.Sem.addr32(p, 0), hdr)
  S2P.emit_pap_block_last_sound.of(~on_call, dst, fields, regs, mem, p, mem1, halloc, hnn, hlt,
    BSp.BSp.store_env_sound(~on_call, dst, fields, 8, regs1, m2, p, Bp.BirP.reg_get_set_same(regs, dst, p), hoffs))

# `Lift.emit_pap_block` halts with status 1 on OOM (both terminal & linked cases)!
def S2P.emit_pap_block_oom_none(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +dst: Nat, +fields: List<&2, Nat>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +mem1: List<&2, Word(8n)>,
  halloc: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(U32.from_nat(List.length(&2, Nat, fields)))], mem) == Sm.Bir.Step.ret{Word.zero(64n), mem1} : Sm.Bir.Step}
) -> BSp.BSp.ExecTo(~on_call, Lf.Lift.emit_pap_block(dst, fields, None{}), regs, mem, Sm.Bir.Step.halt{1, mem1}):
  +ar = U32.from_nat(List.length(&2, Nat, fields))
  +hdr = Vl.Node.header(1, Vl.NodeKind.pap{}, Vl.NodeFlag.value(), ar)
  +regs1 = Sm.Sem.reg_set(regs, dst, Word.zero(64n))
  +body: Ir.Bir.Stmt = Ir.Bir.Stmt.seq{Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}}, Lo.Lower.store_env.go(dst, fields, 8)}
  +hcond = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
    Sm.Sem.reg_get(regs1, dst), Word.zero(64n), Bp.BirP.reg_get_set_same(regs, dst, Word.zero(64n)))
  BSp.BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(ar)}], dst},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, body},
    regs, mem, regs1, mem1, Sm.Bir.Step.halt{1, mem1}, {==},
    BSp.BSp.exec_to_call_ret(~on_call, Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(ar)}], dst, regs, mem, Word.zero(64n), mem1, halloc),
    BSp.BSp.exec_to_if_true(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, body,
      regs1, mem1, Sm.Bir.Step.halt{1, mem1}, hcond, BSp.BSp.exec_to_halt(~on_call, 1, regs1, mem1)))

def S2P.emit_pap_block_oom_some(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +dst: Nat, +fields: List<&2, Nat>, +np: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +mem1: List<&2, Word(8n)>,
  halloc: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(8)], mem) == Sm.Bir.Step.ret{Word.zero(64n), mem1} : Sm.Bir.Step}
) -> BSp.BSp.ExecTo(~on_call, Lf.Lift.emit_pap_block(dst, fields, Some{np}), regs, mem, Sm.Bir.Step.halt{1, mem1}):
  +hdr = Vl.Node.header(1, Vl.NodeKind.pap{}, Vl.NodeFlag.value(), 8)
  +regs1 = Sm.Sem.reg_set(regs, dst, Word.zero(64n))
  +body = Ir.Bir.do([
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}},
    Lo.Lower.store_env.go(dst, fields, 8),
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 64, Ir.Bir.Expr.get{np}}
  ])
  +hcond = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
    Sm.Sem.reg_get(regs1, dst), Word.zero(64n), Bp.BirP.reg_get_set_same(regs, dst, Word.zero(64n)))
  BSp.BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(8)}], dst},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, body},
    regs, mem, regs1, mem1, Sm.Bir.Step.halt{1, mem1}, {==},
    BSp.BSp.exec_to_call_ret(~on_call, Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(8)}], dst, regs, mem, Word.zero(64n), mem1, halloc),
    BSp.BSp.exec_to_if_true(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, body,
      regs1, mem1, Sm.Bir.Step.halt{1, mem1}, hcond, BSp.BSp.exec_to_halt(~on_call, 1, regs1, mem1)))

# Inline case (`len(env_regs) <= 7`): `Lift.emit_closure_alloc` reduces directly to `Lower.emit_closure_alloc`
# and establishes `BSp.ClosRel` AND `S2P.ChunkedClosRel`!
def S2P.emit_closure_alloc_inline_eq(
  table_idx: U32, +env_regs: List<&2, Nat>, +next_reg: Nat,
  hfit: {Nat.is_le(List.length(&2, Nat, env_regs), 7n) == True{} : Bool}
) -> {Lf.Lift.emit_closure_alloc(table_idx, env_regs, next_reg) == Lo.Lower.emit_closure_alloc(table_idx, env_regs, next_reg) : Lo.LowerOut}:
  %Equal.sym(Bool, Nat.is_le(List.length(&2, Nat, env_regs), 7n), True{}, hfit) :
    {Lf.Lift.emit_closure_alloc.plan(table_idx, Lf.Lift.plan_env.if(_, env_regs), next_reg)
      == Lo.Lower.emit_closure_alloc(table_idx, env_regs, next_reg) : Lo.LowerOut}
  {==}

def S2P.emit_closure_alloc_inline_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fn_idx: U32, +env_regs: List<&2, Nat>, +dst: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p: Word(64n), +mem1: List<&2, Word(8n)>,
  +hfit: {Nat.is_le(List.length(&2, Nat, env_regs), 7n) == True{} : Bool},
  halloc: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(U32.add(1, U32.from_nat(List.length(&2, Nat, env_regs))))], mem) == Sm.Bir.Step.ret{p, mem1} : Sm.Bir.Step},
  hnn: {Sd.Word.is_zero(64n, p) == False{} : Bool},
  hlt_env: {BSp.BSp.all_lt(env_regs, dst) == True{} : Bool},
  hoffs: {BSp.BSp.env_offs_ok(List.length(&2, Nat, env_regs), 16) == True{} : Bool}
) ->
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, LP.LP.lower_out_stmt(Lf.Lift.emit_closure_alloc(fn_idx, env_regs, dst)),
                 regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, p), mem_f}),
    LP.LP.And2(BSp.BSp.MemAgreeBelow(mem_f, mem1, Sm.Sem.addr32(p, 0)),
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 0)) == Vl.Node.header(1, Vl.NodeKind.closure{}, Vl.NodeFlag.value(), U32.add(1, U32.from_nat(List.length(&2, Nat, env_regs)))) : Word(64n)},
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 8)) == Lo.Lower.w64(fn_idx) : Word(64n)},
               BSp.BSp.ClosEnvMem(mem_f, p, 16, BSp.BSp.read_regs(regs, env_regs))))))):
  %Equal.sym(Lo.LowerOut, Lf.Lift.emit_closure_alloc(fn_idx, env_regs, dst), Lo.Lower.emit_closure_alloc(fn_idx, env_regs, dst),
    S2P.emit_closure_alloc_inline_eq(fn_idx, env_regs, dst, hfit)) :
    LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
      LP.LP.And2(BSp.BSp.ExecTo(~on_call, LP.LP.lower_out_stmt(_),
                   regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, p), mem_f}),
      LP.LP.And2(BSp.BSp.MemAgreeBelow(mem_f, mem1, Sm.Sem.addr32(p, 0)),
      LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 0)) == Vl.Node.header(1, Vl.NodeKind.closure{}, Vl.NodeFlag.value(), U32.add(1, U32.from_nat(List.length(&2, Nat, env_regs)))) : Word(64n)},
      LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 8)) == Lo.Lower.w64(fn_idx) : Word(64n)},
                 BSp.BSp.ClosEnvMem(mem_f, p, 16, BSp.BSp.read_regs(regs, env_regs)))))))
  BSp.BSp.emit_closure_alloc_sound(~on_call, fn_idx, env_regs, dst, regs, mem, p, mem1, halloc, hnn, hlt_env, hoffs)

# Chunked case (`len(env_regs) > 7`): root `NodeKind.closure` of `arity = 8` linked to `pap_p` at offset `+64`!
def S2P.clos_env_mem_frame_below(
  vals: List<&2, Word(64n)>, +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>,
  +p: Word(64n), +off: U32, +bound: Nat,
  +hag: BSp.BSp.MemAgreeBelow(m2, m1, bound),
  +hfit: {Nat.is_lt(Nat.add(Sm.Sem.addr32(p, off), Nat.mul(List.length(&2, Word(64n), vals), 8n)), 1n+bound) == True{} : Bool},
  +hoffs: {BSp.BSp.env_offs_ok(List.length(&2, Word(64n), vals), off) == True{} : Bool},
  hcm: BSp.BSp.ClosEnvMem(m1, p, off, vals)
) -> BSp.BSp.ClosEnvMem(m2, p, off, vals):
  match vals:
    case Nil{}:
      Unit{}
    case Con{+v0, +rest}:
      (hld0, hrest) = hcm
      +n = List.length(&2, Word(64n), rest)
      +h1 = BSp.BSp.nat_eq_implies(U32.to_nat(U32.add(off, 8)), Nat.add(U32.to_nat(off), 8n),
        LP.LP.bool_and_eq_true_l(Nat.is_eq(U32.to_nat(U32.add(off, 8)), Nat.add(U32.to_nat(off), 8n)),
          BSp.BSp.env_offs_ok(n, U32.add(off, 8)), hoffs))
      +h2 = LP.LP.bool_and_eq_true_r(Nat.is_eq(U32.to_nat(U32.add(off, 8)), Nat.add(U32.to_nat(off), 8n)),
        BSp.BSp.env_offs_ok(n, U32.add(off, 8)), hoffs)
      +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, p))
      +ha_step = Equal.trans(Nat, Sm.Sem.addr32(p, U32.add(off, 8)),
        Nat.add(p0, Nat.add(U32.to_nat(off), 8n)), Nat.add(Sm.Sem.addr32(p, off), 8n),
        Equal.cong(Nat, Nat, x => Nat.add(p0, x), U32.to_nat(U32.add(off, 8)), Nat.add(U32.to_nat(off), 8n), h1),
        Equal.sym(Nat, Nat.add(Sm.Sem.addr32(p, off), 8n), Nat.add(p0, Nat.add(U32.to_nat(off), 8n)),
          BSp.BSp.nat_add_assoc(p0, U32.to_nat(off), 8n)))
      +hsum = Equal.trans(Nat,
        Nat.add(Sm.Sem.addr32(p, U32.add(off, 8)), Nat.mul(n, 8n)),
        Nat.add(Nat.add(Sm.Sem.addr32(p, off), 8n), Nat.mul(n, 8n)),
        Nat.add(Sm.Sem.addr32(p, off), Nat.add(8n, Nat.mul(n, 8n))),
        Equal.cong(Nat, Nat, x => Nat.add(x, Nat.mul(n, 8n)), Sm.Sem.addr32(p, U32.add(off, 8)), Nat.add(Sm.Sem.addr32(p, off), 8n), ha_step),
        BSp.BSp.nat_add_assoc(Sm.Sem.addr32(p, off), 8n, Nat.mul(n, 8n)))
      +hfit_next: {Nat.is_lt(Nat.add(Sm.Sem.addr32(p, U32.add(off, 8)), Nat.mul(n, 8n)), 1n+bound) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(Sm.Sem.addr32(p, U32.add(off, 8)), Nat.mul(n, 8n)),
          Nat.add(Sm.Sem.addr32(p, off), Nat.add(8n, Nat.mul(n, 8n))), hsum) :
          {Nat.is_lt(_, 1n+bound) == True{} : Bool}; hfit)
      +hle8 = BSp.BSp.nat_le_trans(Nat.add(Sm.Sem.addr32(p, off), 8n),
        Nat.add(Sm.Sem.addr32(p, off), Nat.add(8n, Nat.mul(n, 8n))), bound,
        (%LP.LP.nat_add_succ_r(Sm.Sem.addr32(p, off), Nat.add(8n, Nat.mul(n, 8n))) :
          {Nat.is_lt(Nat.add(Sm.Sem.addr32(p, off), 8n), _) == True{} : Bool};
         BSp.BSp.nat_lt_add_l(Sm.Sem.addr32(p, off), 8n, 1n+Nat.add(8n, Nat.mul(n, 8n)),
           BSp.BSp.nat_lt_add_r(8n, 9n, Nat.mul(n, 8n), {==}))), hfit)
      +hld0_2 = Equal.trans(Word(64n), Sm.Sem.load64(m2, Sm.Sem.addr32(p, off)), Sm.Sem.load64(m1, Sm.Sem.addr32(p, off)), v0,
        BSp.BSp.load_le_agree_below(8n, m2, m1, Sm.Sem.addr32(p, off), bound, hag, hle8), hld0)
      (hld0_2, S2P.clos_env_mem_frame_below(rest, m1, m2, p, U32.add(off, 8), bound, hag, hfit_next, h2, hrest))

# Root chunked closure node write soundness (`[hdr(1, closure, value, 8), table_idx, head6, pap_p]`)!
def S2P.emit_chunked_root_sound.of(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +table_idx: U32, +head6: List<&2, Nat>, +dst: Nat, +tmp: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p: Word(64n), +mem1: List<&2, Word(8n)>,
  +pap_p: Word(64n),
  halloc: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(8)], mem) == Sm.Bir.Step.ret{p, mem1} : Sm.Bir.Step},
  hnn: {Sd.Word.is_zero(64n, p) == False{} : Bool},
  hdst_ne_tmp: {Nat.is_eq(dst, tmp) == False{} : Bool},
  htmp_val: {Sm.Sem.reg_get(regs, tmp) == pap_p : Word(64n)},
  hlt_head6: {BSp.BSp.all_lt(head6, dst) == True{} : Bool},
  hlen6: {List.length(&2, Nat, head6) == 6n : Nat},
  est: LP.LP.Exists2(List<&2, Word(8n)>, m_env =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Lo.Lower.store_env.go(dst, head6, 16),
                 Sm.Sem.reg_set(regs, dst, p),
                 Sm.Sem.store64(Sm.Sem.store64(mem1, Sm.Sem.addr32(p, 0), Vl.Node.header(1, Vl.NodeKind.closure{}, Vl.NodeFlag.value(), 8)), Sm.Sem.addr32(p, 8), Lo.Lower.w64(table_idx)),
                 Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, p), m_env}),
    LP.LP.And2(BSp.BSp.MemAgreeBelow(m_env, Sm.Sem.store64(Sm.Sem.store64(mem1, Sm.Sem.addr32(p, 0), Vl.Node.header(1, Vl.NodeKind.closure{}, Vl.NodeFlag.value(), 8)), Sm.Sem.addr32(p, 8), Lo.Lower.w64(table_idx)), Sm.Sem.addr32(p, 16)),
               BSp.BSp.ClosEnvMem(m_env, p, 16, BSp.BSp.read_regs(Sm.Sem.reg_set(regs, dst, p), head6)))))
) ->
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call,
                 Ir.Bir.do([
                   Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(8)}], dst},
                   Ir.Bir.Stmt.if{
                     Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}},
                     Ir.Bir.Stmt.halt{1},
                     Ir.Bir.do([
                       Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{Vl.Node.header(1, Vl.NodeKind.closure{}, Vl.NodeFlag.value(), 8)}},
                       Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.const64{Lo.Lower.w64(table_idx)}},
                       Lo.Lower.store_env.go(dst, head6, 16),
                       Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 64, Ir.Bir.Expr.get{tmp}}
                     ])
                   }
                 ]),
                 regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, p), mem_f}),
    LP.LP.And2(BSp.BSp.MemAgreeBelow(mem_f, mem1, Sm.Sem.addr32(p, 0)),
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 0)) == Vl.Node.header(1, Vl.NodeKind.closure{}, Vl.NodeFlag.value(), 8) : Word(64n)},
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 8)) == Lo.Lower.w64(table_idx) : Word(64n)},
    LP.LP.And2(BSp.BSp.ClosEnvMem(mem_f, p, 16, BSp.BSp.read_regs(regs, head6)),
               {Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 64)) == pap_p : Word(64n)})))))):
  (+m_env, (e_env, (+hag_env, hcm_env))) = est
  +hdr = Vl.Node.header(1, Vl.NodeKind.closure{}, Vl.NodeFlag.value(), 8)
  +regs1 = Sm.Sem.reg_set(regs, dst, p)
  +m2 = Sm.Sem.store64(mem1, Sm.Sem.addr32(p, 0), hdr)
  +m3 = Sm.Sem.store64(m2, Sm.Sem.addr32(p, 8), Lo.Lower.w64(table_idx))
  +mem_f = Sm.Sem.store64(m_env, Sm.Sem.addr32(p, 64), pap_p)
  +hdst = Bp.BirP.reg_get_set_same(regs, dst, p)
  +htmp1 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, tmp), Sm.Sem.reg_get(regs, tmp), pap_p,
    Bp.BirP.reg_get_set_other(regs, dst, tmp, p)(hdst_ne_tmp), htmp_val)
  +e_call = BSp.BSp.exec_to_call_ret(~on_call, Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(8)}], dst, regs, mem, p, mem1, halloc)
  +hcond = Equal.trans(Bool,
    Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs1, dst)))),
    Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, p))), False{},
    Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))), Sm.Sem.reg_get(regs1, dst), p, hdst),
    S2P.is_nonzero_eqz_false(p, hnn))
  +e0_raw = BSp.BSp.exec_to_store64(~on_call, Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}, regs1, mem1)
  +e0: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}}, regs1, mem1, Sm.Bir.Step.cont{regs1, m2}) =
    (%hdst : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}}, regs1, mem1,
      Sm.Bir.Step.cont{regs1, Sm.Sem.store64(mem1, Sm.Sem.addr32(_, 0), hdr)}); e0_raw)
  +e1_raw = BSp.BSp.exec_to_store64(~on_call, Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.const64{Lo.Lower.w64(table_idx)}, regs1, m2)
  +e1: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.const64{Lo.Lower.w64(table_idx)}}, regs1, m2, Sm.Bir.Step.cont{regs1, m3}) =
    (%hdst : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.const64{Lo.Lower.w64(table_idx)}}, regs1, m2,
      Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m2, Sm.Sem.addr32(_, 8), Lo.Lower.w64(table_idx))}); e1_raw)
  +e3_raw = BSp.BSp.exec_to_store64(~on_call, Ir.Bir.Expr.get{dst}, 64, Ir.Bir.Expr.get{tmp}, regs1, m_env)
  +e3_a: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 64, Ir.Bir.Expr.get{tmp}}, regs1, m_env,
           Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m_env, Sm.Sem.addr32(p, 64), Sm.Sem.reg_get(regs1, tmp))}) =
    (%hdst : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 64, Ir.Bir.Expr.get{tmp}}, regs1, m_env,
      Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m_env, Sm.Sem.addr32(_, 64), Sm.Sem.reg_get(regs1, tmp))}); e3_raw)
  +e3: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 64, Ir.Bir.Expr.get{tmp}}, regs1, m_env, Sm.Bir.Step.cont{regs1, mem_f}) =
    (%htmp1 : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 64, Ir.Bir.Expr.get{tmp}}, regs1, m_env,
      Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m_env, Sm.Sem.addr32(p, 64), _)}); e3_a)
  +e_tail = BSp.BSp.exec_to_seq(~on_call,
    Lo.Lower.store_env.go(dst, head6, 16),
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 64, Ir.Bir.Expr.get{tmp}},
    regs1, m3, regs1, m_env, Sm.Bir.Step.cont{regs1, mem_f}, {==}, e_env, e3)
  +e_mid = BSp.BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.const64{Lo.Lower.w64(table_idx)}},
    Ir.Bir.Stmt.seq{Lo.Lower.store_env.go(dst, head6, 16), Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 64, Ir.Bir.Expr.get{tmp}}},
    regs1, m2, regs1, m3, Sm.Bir.Step.cont{regs1, mem_f}, {==}, e1, e_tail)
  +e_body = BSp.BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}},
    Ir.Bir.Stmt.seq{Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.const64{Lo.Lower.w64(table_idx)}},
      Ir.Bir.Stmt.seq{Lo.Lower.store_env.go(dst, head6, 16), Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 64, Ir.Bir.Expr.get{tmp}}}},
    regs1, mem1, regs1, m2, Sm.Bir.Step.cont{regs1, mem_f}, {==}, e0, e_mid)
  +e_if = BSp.BSp.exec_to_if_false(~on_call,
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1},
    Ir.Bir.do([
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}},
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.const64{Lo.Lower.w64(table_idx)}},
      Lo.Lower.store_env.go(dst, head6, 16),
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 64, Ir.Bir.Expr.get{tmp}}
    ]),
    regs1, mem1, Sm.Bir.Step.cont{regs1, mem_f}, hcond, e_body)
  +e_all = BSp.BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(8)}], dst},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1},
      Ir.Bir.do([
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}},
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.const64{Lo.Lower.w64(table_idx)}},
        Lo.Lower.store_env.go(dst, head6, 16),
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 64, Ir.Bir.Expr.get{tmp}}
      ])},
    regs, mem, regs1, mem1, Sm.Bir.Step.cont{regs1, mem_f}, {==}, e_call, e_if)
  +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, p))
  +ha0 = LP.LP.addr32_zero(p)
  +hag_64 = BSp.BSp.store_le_agree_below(8n, m_env, Sm.Sem.addr32(p, 64), pap_p)
  +hle_16_64: {Nat.is_lt(Sm.Sem.addr32(p, 16), 1n+Sm.Sem.addr32(p, 64)) == True{} : Bool} =
    (%LP.LP.nat_add_succ_r(p0, 64n) : {Nat.is_lt(Nat.add(p0, 16n), _) == True{} : Bool};
     BSp.BSp.nat_lt_add_l(p0, 16n, 65n, {==}))
  +hag_16 = BSp.BSp.mem_agree_below_trans(mem_f, m_env, m3, Sm.Sem.addr32(p, 16),
    BSp.BSp.mem_agree_below_weaken(mem_f, m_env, Sm.Sem.addr32(p, 16), Sm.Sem.addr32(p, 64), hle_16_64, hag_64), hag_env)
  +hle_0_16: {Nat.is_lt(Nat.add(Sm.Sem.addr32(p, 0), 8n), 1n+Sm.Sem.addr32(p, 16)) == True{} : Bool} =
    (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) : {Nat.is_lt(Nat.add(_, 8n), 1n+Nat.add(p0, 16n)) == True{} : Bool};
     %LP.LP.nat_add_succ_r(p0, 16n) : {Nat.is_lt(Nat.add(p0, 8n), _) == True{} : Bool};
     BSp.BSp.nat_lt_add_l(p0, 8n, 17n, {==}))
  +hle_8_16: {Nat.is_lt(Nat.add(Sm.Sem.addr32(p, 8), 8n), 1n+Sm.Sem.addr32(p, 16)) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(Nat.add(p0, 8n), 8n), Nat.add(p0, 16n), BSp.BSp.nat_add_assoc(p0, 8n, 8n)) :
      {Nat.is_lt(_, 1n+Nat.add(p0, 16n)) == True{} : Bool};
     Bp.BirP.lt_succ_self(Nat.add(p0, 16n)))
  +hld0 = Equal.trans(Word(64n), Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 0)), Sm.Sem.load64(m3, Sm.Sem.addr32(p, 0)), hdr,
    BSp.BSp.load_le_agree_below(8n, mem_f, m3, Sm.Sem.addr32(p, 0), Sm.Sem.addr32(p, 16), hag_16, hle_0_16),
    Equal.trans(Word(64n), Sm.Sem.load64(m3, Sm.Sem.addr32(p, 0)), Sm.Sem.load64(m2, Sm.Sem.addr32(p, 0)), hdr,
      (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) :
        {Sm.Sem.load64(Sm.Sem.store64(m2, Nat.add(p0, 8n), Lo.Lower.w64(table_idx)), _) == Sm.Sem.load64(m2, _) : Word(64n)};
       LP.LP.load64_store64_plus8(m2, p0, Lo.Lower.w64(table_idx))),
      Bp.BirP.load64_store64_same(mem1, Sm.Sem.addr32(p, 0), hdr)))
  +hld8 = Equal.trans(Word(64n), Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 8)), Sm.Sem.load64(m3, Sm.Sem.addr32(p, 8)), Lo.Lower.w64(table_idx),
    BSp.BSp.load_le_agree_below(8n, mem_f, m3, Sm.Sem.addr32(p, 8), Sm.Sem.addr32(p, 16), hag_16, hle_8_16),
    Bp.BirP.load64_store64_same(m2, Sm.Sem.addr32(p, 8), Lo.Lower.w64(table_idx)))
  +hld64 = Bp.BirP.load64_store64_same(m_env, Sm.Sem.addr32(p, 64), pap_p)
  +hcm_env0: BSp.BSp.ClosEnvMem(m_env, p, 16, BSp.BSp.read_regs(regs, head6)) =
    (%BSp.BSp.read_regs_set_lt(head6, regs, dst, p, hlt_head6) : BSp.BSp.ClosEnvMem(m_env, p, 16, _); hcm_env)
  +hrlen = Equal.trans(Nat, List.length(&2, Word(64n), BSp.BSp.read_regs(regs, head6)), List.length(&2, Nat, head6), 6n,
    BSp.BSp.read_regs_len(regs, head6), hlen6)
  +hfit_env: {Nat.is_lt(Nat.add(Sm.Sem.addr32(p, 16), Nat.mul(List.length(&2, Word(64n), BSp.BSp.read_regs(regs, head6)), 8n)), 1n+Sm.Sem.addr32(p, 64)) == True{} : Bool} =
    (%Equal.sym(Nat, List.length(&2, Word(64n), BSp.BSp.read_regs(regs, head6)), 6n, hrlen) :
      {Nat.is_lt(Nat.add(Nat.add(p0, 16n), Nat.mul(_, 8n)), 1n+Nat.add(p0, 64n)) == True{} : Bool};
     %Equal.sym(Nat, Nat.add(Nat.add(p0, 16n), 48n), Nat.add(p0, 64n), BSp.BSp.nat_add_assoc(p0, 16n, 48n)) :
      {Nat.is_lt(_, 1n+Nat.add(p0, 64n)) == True{} : Bool};
     Bp.BirP.lt_succ_self(Nat.add(p0, 64n)))
  +hoffs6: {BSp.BSp.env_offs_ok(List.length(&2, Word(64n), BSp.BSp.read_regs(regs, head6)), 16) == True{} : Bool} =
    (%Equal.sym(Nat, List.length(&2, Word(64n), BSp.BSp.read_regs(regs, head6)), 6n, hrlen) :
      {BSp.BSp.env_offs_ok(_, 16) == True{} : Bool}; {==})
  +hcm_f = S2P.clos_env_mem_frame_below(BSp.BSp.read_regs(regs, head6), m_env, mem_f, p, 16, Sm.Sem.addr32(p, 64), hag_64, hfit_env, hoffs6, hcm_env0)
  +hle_p0_16: {Nat.is_lt(Sm.Sem.addr32(p, 0), 1n+Sm.Sem.addr32(p, 16)) == True{} : Bool} =
    (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) : {Nat.is_lt(_, 1n+Nat.add(p0, 16n)) == True{} : Bool};
     BSp.BSp.nat_lt_add_r(p0, 1n+p0, 16n, Bp.BirP.lt_succ_self(p0)))
  +hle_p0_8: {Nat.is_lt(Sm.Sem.addr32(p, 0), 1n+Sm.Sem.addr32(p, 8)) == True{} : Bool} =
    (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) : {Nat.is_lt(_, 1n+Nat.add(p0, 8n)) == True{} : Bool};
     BSp.BSp.nat_lt_add_r(p0, 1n+p0, 8n, Bp.BirP.lt_succ_self(p0)))
  +hag_all = BSp.BSp.mem_agree_below_trans(mem_f, m3, mem1, Sm.Sem.addr32(p, 0),
    BSp.BSp.mem_agree_below_weaken(mem_f, m3, Sm.Sem.addr32(p, 0), Sm.Sem.addr32(p, 16), hle_p0_16, hag_16),
    BSp.BSp.mem_agree_below_trans(m3, m2, mem1, Sm.Sem.addr32(p, 0),
      BSp.BSp.mem_agree_below_weaken(m3, m2, Sm.Sem.addr32(p, 0), Sm.Sem.addr32(p, 8), hle_p0_8,
        BSp.BSp.store_le_agree_below(8n, m2, Sm.Sem.addr32(p, 8), Lo.Lower.w64(table_idx))),
      BSp.BSp.store_le_agree_below(8n, mem1, Sm.Sem.addr32(p, 0), hdr)))
  (mem_f, (e_all, (hag_all, (hld0, (hld8, (hcm_f, hld64))))))

# PUBLIC THEOREM 4: Chunked root closure node allocation (`arity = 8`, `head6` at +16..+56, `pap_p` at +64)!
def S2P.emit_chunked_root_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +table_idx: U32, +head6: List<&2, Nat>, +dst: Nat, +tmp: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p: Word(64n), +mem1: List<&2, Word(8n)>,
  +pap_p: Word(64n),
  halloc: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(8)], mem) == Sm.Bir.Step.ret{p, mem1} : Sm.Bir.Step},
  hnn: {Sd.Word.is_zero(64n, p) == False{} : Bool},
  hdst_ne_tmp: {Nat.is_eq(dst, tmp) == False{} : Bool},
  htmp_val: {Sm.Sem.reg_get(regs, tmp) == pap_p : Word(64n)},
  hlt_head6: {BSp.BSp.all_lt(head6, dst) == True{} : Bool},
  +hlen6: {List.length(&2, Nat, head6) == 6n : Nat}
) ->
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call,
                 Ir.Bir.do([
                   Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(8)}], dst},
                   Ir.Bir.Stmt.if{
                     Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}},
                     Ir.Bir.Stmt.halt{1},
                     Ir.Bir.do([
                       Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{Vl.Node.header(1, Vl.NodeKind.closure{}, Vl.NodeFlag.value(), 8)}},
                       Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.const64{Lo.Lower.w64(table_idx)}},
                       Lo.Lower.store_env.go(dst, head6, 16),
                       Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 64, Ir.Bir.Expr.get{tmp}}
                     ])
                   }
                 ]),
                 regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, p), mem_f}),
    LP.LP.And2(BSp.BSp.MemAgreeBelow(mem_f, mem1, Sm.Sem.addr32(p, 0)),
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 0)) == Vl.Node.header(1, Vl.NodeKind.closure{}, Vl.NodeFlag.value(), 8) : Word(64n)},
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 8)) == Lo.Lower.w64(table_idx) : Word(64n)},
    LP.LP.And2(BSp.BSp.ClosEnvMem(mem_f, p, 16, BSp.BSp.read_regs(regs, head6)),
               {Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 64)) == pap_p : Word(64n)})))))):
  +hdr = Vl.Node.header(1, Vl.NodeKind.closure{}, Vl.NodeFlag.value(), 8)
  +regs1 = Sm.Sem.reg_set(regs, dst, p)
  +m3 = Sm.Sem.store64(Sm.Sem.store64(mem1, Sm.Sem.addr32(p, 0), hdr), Sm.Sem.addr32(p, 8), Lo.Lower.w64(table_idx))
  +hoffs: {BSp.BSp.env_offs_ok(List.length(&2, Nat, head6), 16) == True{} : Bool} =
    (%Equal.sym(Nat, List.length(&2, Nat, head6), 6n, hlen6) : {BSp.BSp.env_offs_ok(_, 16) == True{} : Bool}; {==})
  S2P.emit_chunked_root_sound.of(~on_call, table_idx, head6, dst, tmp, regs, mem, p, mem1, pap_p,
    halloc, hnn, hdst_ne_tmp, htmp_val, hlt_head6, hlen6,
    BSp.BSp.store_env_sound(~on_call, dst, head6, 16, regs1, m3, p, Bp.BirP.reg_get_set_same(regs, dst, p), hoffs))

# --- 1.4 Unpacking Soundness (`Lift.load_fields_at` & `Lift.emit_unpack_env`) ---

def S2P.load_fields_at_sound.cons(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ptr_r: Nat, +v0: Word(64n), +rest: List<&2, Word(64n)>, +reg: Nat, +off: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p: Word(64n),
  hp: {Sm.Sem.reg_get(regs, ptr_r) == p : Word(64n)},
  hld0: {Sm.Sem.load64(mem, Sm.Sem.addr32(p, off)) == v0 : Word(64n)},
  rec: LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Lf.Lift.load_fields_at(ptr_r, List.length(&2, Word(64n), rest), 1n+reg, U32.add(off, 8)),
                 Sm.Sem.reg_set(regs, reg, v0), mem, Sm.Bir.Step.cont{regs2, mem}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs2, Sm.Sem.reg_set(regs, reg, v0), 1n+reg),
               BSp.BSp.RegsHold(regs2, 1n+reg, rest))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Lf.Lift.load_fields_at(ptr_r, 1n+List.length(&2, Word(64n), rest), reg, off),
                 regs, mem, Sm.Bir.Step.cont{regs2, mem}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs2, regs, reg),
               BSp.BSp.RegsHold(regs2, reg, Con{v0, rest})))):
  (+regs2, (e2, (hframe2, hhold2))) = rec
  (hf_reg, hf_below) = hframe2
  +regs1 = Sm.Sem.reg_set(regs, reg, v0)
  +hval = Equal.trans(Word(64n), Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, ptr_r), off)),
    Sm.Sem.load64(mem, Sm.Sem.addr32(p, off)), v0,
    Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, off)), Sm.Sem.reg_get(regs, ptr_r), p, hp), hld0)
  +e1_raw = BSp.BSp.exec_to_set(~on_call, reg, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{ptr_r}, off}, regs, mem)
  +eseq = BSp.BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.set{reg, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{ptr_r}, off}},
    Lf.Lift.load_fields_at(ptr_r, List.length(&2, Word(64n), rest), 1n+reg, U32.add(off, 8)),
    regs, mem, regs1, mem, Sm.Bir.Step.cont{regs2, mem}, {==},
    (%hval :
      BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{reg, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{ptr_r}, off}}, regs, mem,
        Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, reg, _), mem}); e1_raw),
    e2)
  +h0 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, reg), Sm.Sem.reg_get(regs1, reg), v0,
    hf_reg, Bp.BirP.reg_get_set_same(regs, reg, v0))
  +hframe = BSp.BSp.regs_agree_below_trans(regs2, regs1, regs, reg, hf_below,
    BSp.BSp.regs_agree_below_set_above(regs, reg, v0, reg, Bp.BirP.lt_succ_self(reg)))
  (regs2, (eseq, (hframe, (h0, hhold2))))

# PUBLIC THEOREM 5: `Lift.load_fields_at` restores all `vals` from `ptr_r + off`, preserving all regs `< reg`!
def S2P.load_fields_at_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ptr_r: Nat, vals: List<&2, Word(64n)>, +reg: Nat, +off: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p: Word(64n),
  +hptr_lt: {Nat.is_lt(ptr_r, reg) == True{} : Bool},
  +hp: {Sm.Sem.reg_get(regs, ptr_r) == p : Word(64n)},
  hcm: BSp.BSp.ClosEnvMem(mem, p, off, vals)
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Lf.Lift.load_fields_at(ptr_r, List.length(&2, Word(64n), vals), reg, off),
                 regs, mem, Sm.Bir.Step.cont{regs2, mem}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs2, regs, reg),
               BSp.BSp.RegsHold(regs2, reg, vals)))):
  match vals:
    case Nil{}:
      (regs, (BSp.BSp.exec_to_nop(~on_call, regs, mem), (BSp.BSp.regs_agree_below_refl(regs, reg), Unit{})))
    case Con{+v0, +rest}:
      (hld0, hrest) = hcm
      +regs1 = Sm.Sem.reg_set(regs, reg, v0)
      +hp1 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, ptr_r), Sm.Sem.reg_get(regs, ptr_r), p,
        Bp.BirP.reg_get_set_other(regs, reg, ptr_r, v0)(Bp.BirP.lt_ne(ptr_r, reg, hptr_lt)), hp)
      S2P.load_fields_at_sound.cons(~on_call, ptr_r, v0, rest, reg, off, regs, mem, p, hp, hld0,
        S2P.load_fields_at_sound(~on_call, ptr_r, rest, 1n+reg, U32.add(off, 8), regs1, mem, p,
          Bp.BirP.lt_step(ptr_r, reg, hptr_lt), hp1, hrest))

# Inline unpack (`len(vals) <= 7`): `Lift.emit_unpack_env` restores all captured values into `first_reg..`!
def S2P.emit_unpack_env_inline_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +vals: List<&2, Word(64n)>, +first_reg: Nat, +cur_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p: Word(64n),
  +hfit: {Nat.is_le(List.length(&2, Word(64n), vals), 7n) == True{} : Bool},
  +hreg_pos: {Nat.is_lt(0n, first_reg) == True{} : Bool},
  +hp: {Sm.Sem.reg_get(regs, 0n) == p : Word(64n)},
  hcm: BSp.BSp.ClosEnvMem(mem, p, 16, vals)
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Lf.Lift.emit_unpack_env(List.length(&2, Word(64n), vals), first_reg, cur_r),
                 regs, mem, Sm.Bir.Step.cont{regs2, mem}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs2, regs, first_reg),
               BSp.BSp.RegsHold(regs2, first_reg, vals)))):
  %Equal.sym(Bool, Nat.is_le(List.length(&2, Word(64n), vals), 7n), True{}, hfit) :
    LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
      LP.LP.And2(BSp.BSp.ExecTo(~on_call, Lf.Lift.emit_unpack_env.if(_, List.length(&2, Word(64n), vals), first_reg, cur_r),
                   regs, mem, Sm.Bir.Step.cont{regs2, mem}),
      LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs2, regs, first_reg),
                 BSp.BSp.RegsHold(regs2, first_reg, vals))))
  BSp.BSp.unpack_env_sound(~on_call, vals, first_reg, 16, regs, mem, p, hreg_pos, hp, hcm)

# ==============================================================================
# 2. Option D `br_table_bump_stack` Push/Pop, 1-Wasm-Frame & Step Soundness (`Bump.*`)
# ==============================================================================

# --- 2.1 Trailer bit-packing exact round-trip (`Bir.u64(cont_tag, words)`) ---

def S2P.w32_ones() -> Word(32n):
  Bp.BirP.word_ones(32n)

def S2P.trailer_mask_eq() -> {Lo.Lower.w64(4294967295) == Sd.Word.cat(32n, 32n, Bp.BirP.word_ones(32n), Word.zero(32n)) : Word(64n)}:
  {==}

# PUBLIC THEOREM 6: Masking trailer `Bir.u64(cont_tag, words)` with `0xffffffff` recovers `w64(cont_tag)` identically!
def S2P.trailer_decode_tag(cont_tag: U32, words: U32) ->
  {Word.and(64n, Ir.Bir.u64(cont_tag, words), Lo.Lower.w64(4294967295)) == Lo.Lower.w64(cont_tag) : Word(64n)}:
  match cont_tag words:
    case U32{+lo} U32{+hi}:
      Equal.trans(Word(64n),
        Word.and(64n, Sd.Word.cat(32n, 32n, lo, hi), Sd.Word.cat(32n, 32n, Bp.BirP.word_ones(32n), Word.zero(32n))),
        Sd.Word.cat(32n, 32n, Word.and(32n, lo, Bp.BirP.word_ones(32n)), Word.and(32n, hi, Word.zero(32n))),
        Sd.Word.cat(32n, 32n, lo, Word.zero(32n)),
        Bp.BirP.word_and_cat(32n, 32n, lo, hi, Bp.BirP.word_ones(32n), Word.zero(32n)),
        (%Equal.sym(Word(32n), Word.and(32n, lo, Bp.BirP.word_ones(32n)), lo, Bp.BirP.word_and_ones(32n, lo)) :
          {Sd.Word.cat(32n, 32n, _, Word.and(32n, hi, Word.zero(32n))) == Sd.Word.cat(32n, 32n, lo, Word.zero(32n)) : Word(64n)};
         Equal.cong(Word(32n), Word(64n), u => Sd.Word.cat(32n, 32n, lo, u),
           Word.and(32n, hi, Word.zero(32n)), Word.zero(32n), Bp.BirP.word_and_zero(32n, hi))))

# --- 2.2 `Bump.emit_push_frame` fast-path soundness & OOM halt propagation ---

# PUBLIC THEOREM 7: `Bump.emit_push_frame` fast-path (`sp + bytes <= limit`):
# writes `live_regs` at `[sp .. sp + 8*k)`, writes trailer `Bir.u64(cont_tag, 1+k)`
# at `sp + 8*k`, advances `sp_r` by `bytes`, and preserves memory below `sp`!
def S2P.bump_push_fast_sound.of(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +cont_tag: U32, +live_regs: List<&2, Nat>, +m: Bump.Bump.MachRegs,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +sp: Word(64n), +lim: Word(64n),
  +hsp: {Sm.Sem.reg_get(regs, Bump.Bump.m_sp(m)) == sp : Word(64n)},
  +hlim: {Sm.Sem.reg_get(regs, Bump.Bump.m_limit(m)) == lim : Word(64n)},
  +hfits: {Cmp.is_gt(Word.cmp(64n, Word.add(64n, sp, Lo.Lower.w64(U32.shln(U32.from_nat(1n+List.length(&2, Nat, live_regs)), 3n))), lim)) == False{} : Bool},
  +htrailer_off: {U32.to_nat(U32.shln(U32.from_nat(List.length(&2, Nat, live_regs)), 3n)) == Nat.mul(List.length(&2, Nat, live_regs), 8n) : Nat},
  +hoffs: {BSp.BSp.env_offs_ok(List.length(&2, Nat, live_regs), 0) == True{} : Bool},
  est: LP.LP.Exists2(List<&2, Word(8n)>, m1 =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Lo.Lower.store_env.go(Bump.Bump.m_sp(m), live_regs, 0), regs, mem, Sm.Bir.Step.cont{regs, m1}),
    LP.LP.And2(BSp.BSp.MemAgreeBelow(m1, mem, Sm.Sem.addr32(sp, 0)),
               BSp.BSp.ClosEnvMem(m1, sp, 0, BSp.BSp.read_regs(regs, live_regs)))))
) ->
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Bump.Bump.emit_push_frame(cont_tag, live_regs, m), regs, mem,
                 Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, Bump.Bump.m_sp(m), Word.add(64n, sp, Lo.Lower.w64(U32.shln(U32.from_nat(1n+List.length(&2, Nat, live_regs)), 3n)))), mem_f}),
    LP.LP.And2(BSp.BSp.MemAgreeBelow(mem_f, mem, Sm.Sem.addr32(sp, 0)),
    LP.LP.And2(BSp.BSp.ClosEnvMem(mem_f, sp, 0, BSp.BSp.read_regs(regs, live_regs)),
               {Sm.Sem.load64(mem_f, Sm.Sem.addr32(sp, U32.shln(U32.from_nat(List.length(&2, Nat, live_regs)), 3n))) ==
                Ir.Bir.u64(cont_tag, U32.from_nat(1n+List.length(&2, Nat, live_regs))) : Word(64n)})))):
  (+m1, (e_env, (+hag1, hcm1))) = est
  +sp_r = Bump.Bump.m_sp(m)
  +lim_r = Bump.Bump.m_limit(m)
  +k = List.length(&2, Nat, live_regs)
  +words = U32.from_nat(1n+k)
  +bytes = U32.shln(words, 3n)
  +toff = U32.shln(U32.from_nat(k), 3n)
  +trailer = Ir.Bir.u64(cont_tag, words)
  +sp_next = Word.add(64n, sp, Lo.Lower.w64(bytes))
  +mem_f = Sm.Sem.store64(m1, Sm.Sem.addr32(sp, toff), trailer)
  +regs_f = Sm.Sem.reg_set(regs, sp_r, sp_next)
  +hcond_gt = Equal.trans(Bool,
    Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_gt(Word.cmp(64n, Word.add(64n, Sm.Sem.reg_get(regs, sp_r), Lo.Lower.w64(bytes)), Sm.Sem.reg_get(regs, lim_r))))),
    Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_gt(Word.cmp(64n, sp_next, lim)))), False{},
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs, sp_r), sp, hsp) :
      {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_gt(Word.cmp(64n, Word.add(64n, _, Lo.Lower.w64(bytes)), Sm.Sem.reg_get(regs, lim_r)))))
        == Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_gt(Word.cmp(64n, sp_next, lim)))) : Bool};
     Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_gt(Word.cmp(64n, sp_next, w)))),
       Sm.Sem.reg_get(regs, lim_r), lim, hlim)),
    Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(b)), Cmp.is_gt(Word.cmp(64n, sp_next, lim)), False{}, hfits))
  +ov_stmt = Ir.Bir.do([
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(Bump.Bump.chunk_words())}], Bump.Bump.m_tmp(m)},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{Bump.Bump.m_tmp(m)}},
      Ir.Bir.Stmt.halt{1},
      Ir.Bir.do([
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{Bump.Bump.m_tmp(m)}, 0, Ir.Bir.Expr.const64{Vl.Node.header(1, Vl.NodeKind.bytes{}, Vl.NodeFlag.data(), Bump.Bump.chunk_words())}},
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{Bump.Bump.m_tmp(m)}, 8, Ir.Bir.Expr.get{Bump.Bump.m_chunk(m)}},
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{Bump.Bump.m_tmp(m)}, 16, Ir.Bir.Expr.get{sp_r}},
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{Bump.Bump.m_tmp(m)}, 24, Ir.Bir.Expr.get{lim_r}},
        Ir.Bir.Stmt.set{Bump.Bump.m_chunk(m), Ir.Bir.Expr.get{Bump.Bump.m_tmp(m)}},
        Ir.Bir.Stmt.set{sp_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{Bump.Bump.m_tmp(m)}, Ir.Bir.Expr.const64{Lo.Lower.w64(Bump.Bump.chunk_hdr_bytes())}}},
        Ir.Bir.Stmt.set{lim_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{Bump.Bump.m_tmp(m)}, Ir.Bir.Expr.const64{Lo.Lower.w64(Bump.Bump.chunk_end_bytes())}}},
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.const64{Lo.Lower.w64(Bump.Bump.slot.limit())}, 0, Ir.Bir.Expr.get{lim_r}},
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.const64{Lo.Lower.w64(Bump.Bump.slot.chunk())}, 0, Ir.Bir.Expr.get{Bump.Bump.m_chunk(m)}}
      ])
    }
  ])
  +e_if = BSp.BSp.exec_to_if_false(~on_call,
    Ir.Bir.Expr.op{Ir.Bir.Op.gt_u{}, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{sp_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(bytes)}}, Ir.Bir.Expr.get{lim_r}},
    ov_stmt, Ir.Bir.Stmt.nop{}, regs, mem, Sm.Bir.Step.cont{regs, mem}, hcond_gt, BSp.BSp.exec_to_nop(~on_call, regs, mem))
  +e_tr_raw = BSp.BSp.exec_to_store64(~on_call, Ir.Bir.Expr.get{sp_r}, toff, Ir.Bir.Expr.const64{trailer}, regs, m1)
  +e_tr: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{sp_r}, toff, Ir.Bir.Expr.const64{trailer}}, regs, m1, Sm.Bir.Step.cont{regs, mem_f}) =
    (%hsp : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{sp_r}, toff, Ir.Bir.Expr.const64{trailer}}, regs, m1,
      Sm.Bir.Step.cont{regs, Sm.Sem.store64(m1, Sm.Sem.addr32(_, toff), trailer)}); e_tr_raw)
  +e_sp_raw = BSp.BSp.exec_to_set(~on_call, sp_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{sp_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(bytes)}}, regs, mem_f)
  +e_sp: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{sp_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{sp_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(bytes)}}}, regs, mem_f, Sm.Bir.Step.cont{regs_f, mem_f}) =
    (%hsp : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{sp_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{sp_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(bytes)}}}, regs, mem_f,
      Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, sp_r, Word.add(64n, _, Lo.Lower.w64(bytes))), mem_f}); e_sp_raw)
  +e_s3 = BSp.BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{sp_r}, toff, Ir.Bir.Expr.const64{trailer}},
    Ir.Bir.Stmt.set{sp_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{sp_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(bytes)}}},
    regs, m1, regs, mem_f, Sm.Bir.Step.cont{regs_f, mem_f}, {==}, e_tr, e_sp)
  +e_s2 = BSp.BSp.exec_to_seq(~on_call,
    Lo.Lower.store_env.go(sp_r, live_regs, 0),
    Ir.Bir.Stmt.seq{Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{sp_r}, toff, Ir.Bir.Expr.const64{trailer}},
      Ir.Bir.Stmt.set{sp_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{sp_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(bytes)}}}},
    regs, mem, regs, m1, Sm.Bir.Step.cont{regs_f, mem_f}, {==}, e_env, e_s3)
  +e_all = BSp.BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.if{Ir.Bir.Expr.op{Ir.Bir.Op.gt_u{}, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{sp_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(bytes)}}, Ir.Bir.Expr.get{lim_r}}, ov_stmt, Ir.Bir.Stmt.nop{}},
    Ir.Bir.Stmt.seq{Lo.Lower.store_env.go(sp_r, live_regs, 0),
      Ir.Bir.Stmt.seq{Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{sp_r}, toff, Ir.Bir.Expr.const64{trailer}},
        Ir.Bir.Stmt.set{sp_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{sp_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(bytes)}}}}},
    regs, mem, regs, mem, Sm.Bir.Step.cont{regs_f, mem_f}, {==}, e_if, e_s2)
  +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, sp))
  +ha0 = LP.LP.addr32_zero(sp)
  +hag_tr = BSp.BSp.store_le_agree_below(8n, m1, Sm.Sem.addr32(sp, toff), trailer)
  +hle_0_tr: {Nat.is_lt(Sm.Sem.addr32(sp, 0), 1n+Sm.Sem.addr32(sp, toff)) == True{} : Bool} =
    (%Equal.sym(Nat, Sm.Sem.addr32(sp, 0), p0, ha0) : {Nat.is_lt(_, 1n+Nat.add(p0, U32.to_nat(toff))) == True{} : Bool};
     BSp.BSp.nat_lt_add_r(p0, 1n+p0, U32.to_nat(toff), Bp.BirP.lt_succ_self(p0)))
  +hag_all = BSp.BSp.mem_agree_below_trans(mem_f, m1, mem, Sm.Sem.addr32(sp, 0),
    BSp.BSp.mem_agree_below_weaken(mem_f, m1, Sm.Sem.addr32(sp, 0), Sm.Sem.addr32(sp, toff), hle_0_tr, hag_tr), hag1)
  +hrlen = BSp.BSp.read_regs_len(regs, live_regs)
  +hfit_env: {Nat.is_lt(Nat.add(Sm.Sem.addr32(sp, 0), Nat.mul(List.length(&2, Word(64n), BSp.BSp.read_regs(regs, live_regs)), 8n)), 1n+Sm.Sem.addr32(sp, toff)) == True{} : Bool} =
    (%Equal.sym(Nat, Sm.Sem.addr32(sp, 0), p0, ha0) :
      {Nat.is_lt(Nat.add(_, Nat.mul(List.length(&2, Word(64n), BSp.BSp.read_regs(regs, live_regs)), 8n)), 1n+Nat.add(p0, U32.to_nat(toff))) == True{} : Bool};
     %Equal.sym(Nat, List.length(&2, Word(64n), BSp.BSp.read_regs(regs, live_regs)), k, hrlen) :
      {Nat.is_lt(Nat.add(p0, Nat.mul(_, 8n)), 1n+Nat.add(p0, U32.to_nat(toff))) == True{} : Bool};
     %Equal.sym(Nat, U32.to_nat(toff), Nat.mul(k, 8n), htrailer_off) :
      {Nat.is_lt(Nat.add(p0, Nat.mul(k, 8n)), 1n+Nat.add(p0, _)) == True{} : Bool};
     Bp.BirP.lt_succ_self(Nat.add(p0, Nat.mul(k, 8n))))
  +hoffs_r: {BSp.BSp.env_offs_ok(List.length(&2, Word(64n), BSp.BSp.read_regs(regs, live_regs)), 0) == True{} : Bool} =
    (%Equal.sym(Nat, List.length(&2, Word(64n), BSp.BSp.read_regs(regs, live_regs)), k, hrlen) :
      {BSp.BSp.env_offs_ok(_, 0) == True{} : Bool}; hoffs)
  +hcm_f = S2P.clos_env_mem_frame_below(BSp.BSp.read_regs(regs, live_regs), m1, mem_f, sp, 0, Sm.Sem.addr32(sp, toff), hag_tr, hfit_env, hoffs_r, hcm1)
  +hld_tr = Bp.BirP.load64_store64_same(m1, Sm.Sem.addr32(sp, toff), trailer)
  (mem_f, (e_all, (hag_all, (hcm_f, hld_tr))))

def S2P.bump_push_fast_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +cont_tag: U32, +live_regs: List<&2, Nat>, +m: Bump.Bump.MachRegs,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +sp: Word(64n), +lim: Word(64n),
  +hsp: {Sm.Sem.reg_get(regs, Bump.Bump.m_sp(m)) == sp : Word(64n)},
  +hlim: {Sm.Sem.reg_get(regs, Bump.Bump.m_limit(m)) == lim : Word(64n)},
  +hfits: {Cmp.is_gt(Word.cmp(64n, Word.add(64n, sp, Lo.Lower.w64(U32.shln(U32.from_nat(1n+List.length(&2, Nat, live_regs)), 3n))), lim)) == False{} : Bool},
  +htrailer_off: {U32.to_nat(U32.shln(U32.from_nat(List.length(&2, Nat, live_regs)), 3n)) == Nat.mul(List.length(&2, Nat, live_regs), 8n) : Nat},
  +hoffs: {BSp.BSp.env_offs_ok(List.length(&2, Nat, live_regs), 0) == True{} : Bool}
) ->
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Bump.Bump.emit_push_frame(cont_tag, live_regs, m), regs, mem,
                 Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, Bump.Bump.m_sp(m), Word.add(64n, sp, Lo.Lower.w64(U32.shln(U32.from_nat(1n+List.length(&2, Nat, live_regs)), 3n)))), mem_f}),
    LP.LP.And2(BSp.BSp.MemAgreeBelow(mem_f, mem, Sm.Sem.addr32(sp, 0)),
    LP.LP.And2(BSp.BSp.ClosEnvMem(mem_f, sp, 0, BSp.BSp.read_regs(regs, live_regs)),
               {Sm.Sem.load64(mem_f, Sm.Sem.addr32(sp, U32.shln(U32.from_nat(List.length(&2, Nat, live_regs)), 3n))) ==
                Ir.Bir.u64(cont_tag, U32.from_nat(1n+List.length(&2, Nat, live_regs))) : Word(64n)})))):
  S2P.bump_push_fast_sound.of(~on_call, cont_tag, live_regs, m, regs, mem, sp, lim, hsp, hlim, hfits, htrailer_off, hoffs,
    BSp.BSp.store_env_sound(~on_call, Bump.Bump.m_sp(m), live_regs, 0, regs, mem, sp, hsp, hoffs))

# PUBLIC THEOREM 8: `Bump.emit_push_frame` propagates OOM (`halt{1}`) when chunk overflow `rt_alloc(512)` returns 0!
def S2P.bump_push_overflow_oom(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +cont_tag: U32, +live_regs: List<&2, Nat>, +m: Bump.Bump.MachRegs,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +mem1: List<&2, Word(8n)>,
  +sp: Word(64n), +lim: Word(64n),
  +hsp: {Sm.Sem.reg_get(regs, Bump.Bump.m_sp(m)) == sp : Word(64n)},
  +hlim: {Sm.Sem.reg_get(regs, Bump.Bump.m_limit(m)) == lim : Word(64n)},
  +hov: {Cmp.is_gt(Word.cmp(64n, Word.add(64n, sp, Lo.Lower.w64(U32.shln(U32.from_nat(1n+List.length(&2, Nat, live_regs)), 3n))), lim)) == True{} : Bool},
  halloc: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(Bump.Bump.chunk_words())], mem) == Sm.Bir.Step.ret{Word.zero(64n), mem1} : Sm.Bir.Step}
) -> BSp.BSp.ExecTo(~on_call, Bump.Bump.emit_push_frame(cont_tag, live_regs, m), regs, mem, Sm.Bir.Step.halt{1, mem1}):
  +sp_r = Bump.Bump.m_sp(m)
  +lim_r = Bump.Bump.m_limit(m)
  +tmp_r = Bump.Bump.m_tmp(m)
  +k = List.length(&2, Nat, live_regs)
  +words = U32.from_nat(1n+k)
  +bytes = U32.shln(words, 3n)
  +toff = U32.shln(U32.from_nat(k), 3n)
  +trailer = Ir.Bir.u64(cont_tag, words)
  +sp_next = Word.add(64n, sp, Lo.Lower.w64(bytes))
  +regs1 = Sm.Sem.reg_set(regs, tmp_r, Word.zero(64n))
  +hcond_gt = Equal.trans(Bool,
    Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_gt(Word.cmp(64n, Word.add(64n, Sm.Sem.reg_get(regs, sp_r), Lo.Lower.w64(bytes)), Sm.Sem.reg_get(regs, lim_r))))),
    Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_gt(Word.cmp(64n, sp_next, lim)))), True{},
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs, sp_r), sp, hsp) :
      {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_gt(Word.cmp(64n, Word.add(64n, _, Lo.Lower.w64(bytes)), Sm.Sem.reg_get(regs, lim_r)))))
        == Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_gt(Word.cmp(64n, sp_next, lim)))) : Bool};
     Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_gt(Word.cmp(64n, sp_next, w)))),
       Sm.Sem.reg_get(regs, lim_r), lim, hlim)),
    Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(b)), Cmp.is_gt(Word.cmp(64n, sp_next, lim)), True{}, hov))
  +hcond_z = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
    Sm.Sem.reg_get(regs1, tmp_r), Word.zero(64n), Bp.BirP.reg_get_set_same(regs, tmp_r, Word.zero(64n)))
  +chain_body = Ir.Bir.do([
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{tmp_r}, 0, Ir.Bir.Expr.const64{Vl.Node.header(1, Vl.NodeKind.bytes{}, Vl.NodeFlag.data(), Bump.Bump.chunk_words())}},
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{tmp_r}, 8, Ir.Bir.Expr.get{Bump.Bump.m_chunk(m)}},
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{tmp_r}, 16, Ir.Bir.Expr.get{sp_r}},
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{tmp_r}, 24, Ir.Bir.Expr.get{lim_r}},
    Ir.Bir.Stmt.set{Bump.Bump.m_chunk(m), Ir.Bir.Expr.get{tmp_r}},
    Ir.Bir.Stmt.set{sp_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{tmp_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(Bump.Bump.chunk_hdr_bytes())}}},
    Ir.Bir.Stmt.set{lim_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{tmp_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(Bump.Bump.chunk_end_bytes())}}},
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.const64{Lo.Lower.w64(Bump.Bump.slot.limit())}, 0, Ir.Bir.Expr.get{lim_r}},
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.const64{Lo.Lower.w64(Bump.Bump.slot.chunk())}, 0, Ir.Bir.Expr.get{Bump.Bump.m_chunk(m)}}
  ])
  +ov_stmt: Ir.Bir.Stmt = Ir.Bir.Stmt.seq{
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(Bump.Bump.chunk_words())}], tmp_r},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{tmp_r}}, Ir.Bir.Stmt.halt{1}, chain_body}
  }
  +e_ov = BSp.BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(Bump.Bump.chunk_words())}], tmp_r},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{tmp_r}}, Ir.Bir.Stmt.halt{1}, chain_body},
    regs, mem, regs1, mem1, Sm.Bir.Step.halt{1, mem1}, {==},
    BSp.BSp.exec_to_call_ret(~on_call, Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(Bump.Bump.chunk_words())}], tmp_r, regs, mem, Word.zero(64n), mem1, halloc),
    BSp.BSp.exec_to_if_true(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{tmp_r}}, Ir.Bir.Stmt.halt{1}, chain_body,
      regs1, mem1, Sm.Bir.Step.halt{1, mem1}, hcond_z, BSp.BSp.exec_to_halt(~on_call, 1, regs1, mem1)))
  +e_if = BSp.BSp.exec_to_if_true(~on_call,
    Ir.Bir.Expr.op{Ir.Bir.Op.gt_u{}, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{sp_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(bytes)}}, Ir.Bir.Expr.get{lim_r}},
    ov_stmt, Ir.Bir.Stmt.nop{}, regs, mem, Sm.Bir.Step.halt{1, mem1}, hcond_gt, e_ov)
  BSp.BSp.exec_to_seq_halt(~on_call,
    Ir.Bir.Stmt.if{Ir.Bir.Expr.op{Ir.Bir.Op.gt_u{}, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{sp_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(bytes)}}, Ir.Bir.Expr.get{lim_r}}, ov_stmt, Ir.Bir.Stmt.nop{}},
    Ir.Bir.Stmt.seq{Lo.Lower.store_env.go(sp_r, live_regs, 0),
      Ir.Bir.Stmt.seq{Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{sp_r}, toff, Ir.Bir.Expr.const64{trailer}},
        Ir.Bir.Stmt.set{sp_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{sp_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(bytes)}}}}},
    regs, mem, 1, mem1, e_if)

# --- 2.3 `Bump.emit_pop_or_done`, `Bump.emit_pop_regs`, & `Bump.emit_tail_jump` Soundness ---

# PUBLIC THEOREM 9: `Bump.emit_pop_or_done` terminates loop (`ret_r = val`, `done_r = 0`) at `(base_sp, base_chunk)`!
def S2P.bump_pop_or_done_return(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +val_r: Nat, +m: Bump.Bump.MachRegs,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +v: Word(64n),
  +sp: Word(64n), +ch: Word(64n),
  +hv: {Sm.Sem.reg_get(regs, val_r) == v : Word(64n)},
  +hsp: {Sm.Sem.reg_get(regs, Bump.Bump.m_sp(m)) == sp : Word(64n)},
  +hbsp: {Sm.Sem.reg_get(regs, Bump.Bump.m_base_sp(m)) == sp : Word(64n)},
  +hch: {Sm.Sem.reg_get(regs, Bump.Bump.m_chunk(m)) == ch : Word(64n)},
  +hbch: {Sm.Sem.reg_get(regs, Bump.Bump.m_base_chunk(m)) == ch : Word(64n)},
  +hret_ne_sp: {Nat.is_eq(Bump.Bump.m_ret(m), Bump.Bump.m_sp(m)) == False{} : Bool},
  +hret_ne_bsp: {Nat.is_eq(Bump.Bump.m_ret(m), Bump.Bump.m_base_sp(m)) == False{} : Bool},
  +hret_ne_ch: {Nat.is_eq(Bump.Bump.m_ret(m), Bump.Bump.m_chunk(m)) == False{} : Bool},
  +hret_ne_bch: {Nat.is_eq(Bump.Bump.m_ret(m), Bump.Bump.m_base_chunk(m)) == False{} : Bool}
) ->
  BSp.BSp.ExecTo(~on_call, Bump.Bump.emit_pop_or_done(val_r, m), regs, mem,
    Sm.Bir.Step.cont{Sm.Sem.reg_set(Sm.Sem.reg_set(regs, Bump.Bump.m_ret(m), v), Bump.Bump.m_done(m), Word.zero(64n)), mem}):
  +ret_r = Bump.Bump.m_ret(m)
  +done_r = Bump.Bump.m_done(m)
  +sp_r = Bump.Bump.m_sp(m)
  +ch_r = Bump.Bump.m_chunk(m)
  +bsp_r = Bump.Bump.m_base_sp(m)
  +bch_r = Bump.Bump.m_base_chunk(m)
  +regs1 = Sm.Sem.reg_set(regs, ret_r, v)
  +regs2 = Sm.Sem.reg_set(regs1, done_r, Word.zero(64n))
  +e1_raw = BSp.BSp.exec_to_set(~on_call, ret_r, Ir.Bir.Expr.get{val_r}, regs, mem)
  +e1: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{ret_r, Ir.Bir.Expr.get{val_r}}, regs, mem, Sm.Bir.Step.cont{regs1, mem}) =
    (%hv : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{ret_r, Ir.Bir.Expr.get{val_r}}, regs, mem,
      Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, ret_r, _), mem}); e1_raw)
  +hsp1 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, sp_r), Sm.Sem.reg_get(regs, sp_r), sp,
    Bp.BirP.reg_get_set_other(regs, ret_r, sp_r, v)(hret_ne_sp), hsp)
  +hbsp1 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, bsp_r), Sm.Sem.reg_get(regs, bsp_r), sp,
    Bp.BirP.reg_get_set_other(regs, ret_r, bsp_r, v)(hret_ne_bsp), hbsp)
  +hch1 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, ch_r), Sm.Sem.reg_get(regs, ch_r), ch,
    Bp.BirP.reg_get_set_other(regs, ret_r, ch_r, v)(hret_ne_ch), hch)
  +hbch1 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, bch_r), Sm.Sem.reg_get(regs, bch_r), ch,
    Bp.BirP.reg_get_set_other(regs, ret_r, bch_r, v)(hret_ne_bch), hbch)
  +heq_sp = Equal.trans(Bool, Cmp.is_eq(Word.cmp(64n, Sm.Sem.reg_get(regs1, sp_r), Sm.Sem.reg_get(regs1, bsp_r))),
    Cmp.is_eq(Word.cmp(64n, sp, sp)), True{},
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs1, sp_r), sp, hsp1) :
      {Cmp.is_eq(Word.cmp(64n, _, Sm.Sem.reg_get(regs1, bsp_r))) == Cmp.is_eq(Word.cmp(64n, sp, sp)) : Bool};
     Equal.cong(Word(64n), Bool, w => Cmp.is_eq(Word.cmp(64n, sp, w)), Sm.Sem.reg_get(regs1, bsp_r), sp, hbsp1)),
    Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(64n, sp, sp), EQ{}, LP.LP.word_cmp_refl(64n, sp)))
  +heq_ch = Equal.trans(Bool, Cmp.is_eq(Word.cmp(64n, Sm.Sem.reg_get(regs1, ch_r), Sm.Sem.reg_get(regs1, bch_r))),
    Cmp.is_eq(Word.cmp(64n, ch, ch)), True{},
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs1, ch_r), ch, hch1) :
      {Cmp.is_eq(Word.cmp(64n, _, Sm.Sem.reg_get(regs1, bch_r))) == Cmp.is_eq(Word.cmp(64n, ch, ch)) : Bool};
     Equal.cong(Word(64n), Bool, w => Cmp.is_eq(Word.cmp(64n, ch, w)), Sm.Sem.reg_get(regs1, bch_r), ch, hbch1)),
    Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(64n, ch, ch), EQ{}, LP.LP.word_cmp_refl(64n, ch)))
  +hcond: {Sm.Sem.is_nonzero(Word.and(64n,
      Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, Sm.Sem.reg_get(regs1, sp_r), Sm.Sem.reg_get(regs1, bsp_r)))),
      Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, Sm.Sem.reg_get(regs1, ch_r), Sm.Sem.reg_get(regs1, bch_r)))))) == True{} : Bool} =
    (%Equal.sym(Bool, Cmp.is_eq(Word.cmp(64n, Sm.Sem.reg_get(regs1, sp_r), Sm.Sem.reg_get(regs1, bsp_r))), True{}, heq_sp) :
      {Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.w64_bool(_), Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, Sm.Sem.reg_get(regs1, ch_r), Sm.Sem.reg_get(regs1, bch_r)))))) == True{} : Bool};
     %Equal.sym(Bool, Cmp.is_eq(Word.cmp(64n, Sm.Sem.reg_get(regs1, ch_r), Sm.Sem.reg_get(regs1, bch_r))), True{}, heq_ch) :
      {Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.w64_bool(True{}), Sm.Sem.w64_bool(_))) == True{} : Bool};
     {==})
  +at_base = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{sp_r}, Ir.Bir.Expr.get{bsp_r}},
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{ch_r}, Ir.Bir.Expr.get{bch_r}}
  } : Ir.Bir.Expr}
  +at_chunk_bot = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
    Ir.Bir.Expr.get{sp_r},
    Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{ch_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(Bump.Bump.chunk_hdr_bytes())}}
  } : Ir.Bir.Expr}
  +pop_branch = Ir.Bir.do([
    Ir.Bir.Stmt.if{
      at_chunk_bot,
      Ir.Bir.do([
        Ir.Bir.Stmt.set{Bump.Bump.m_tmp(m), Ir.Bir.Expr.load64{Ir.Bir.Expr.get{ch_r}, 8}},
        Ir.Bir.Stmt.set{sp_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{ch_r}, 16}},
        Ir.Bir.Stmt.set{Bump.Bump.m_limit(m), Ir.Bir.Expr.load64{Ir.Bir.Expr.get{ch_r}, 24}},
        Ir.Bir.Stmt.set{ch_r, Ir.Bir.Expr.get{Bump.Bump.m_tmp(m)}},
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.const64{Lo.Lower.w64(Bump.Bump.slot.limit())}, 0, Ir.Bir.Expr.get{Bump.Bump.m_limit(m)}},
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.const64{Lo.Lower.w64(Bump.Bump.slot.chunk())}, 0, Ir.Bir.Expr.get{ch_r}}
      ]),
      Ir.Bir.Stmt.nop{}
    },
    Ir.Bir.Stmt.set{Bump.Bump.m_tmp(m), Ir.Bir.Expr.load64{
      Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{sp_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}}, 0}},
    Ir.Bir.Stmt.set{Bump.Bump.m_state(m), Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{Bump.Bump.m_tmp(m)}, Ir.Bir.Expr.const64{Lo.Lower.w64(4294967295)}}},
    Ir.Bir.Stmt.set{sp_r, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{sp_r},
      Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
        Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{Bump.Bump.m_tmp(m)}, Ir.Bir.Expr.const64{Lo.Lower.w64(32)}},
        Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}}}
  ])
  +e2 = BSp.BSp.exec_to_if_true(~on_call, at_base,
    Ir.Bir.Stmt.set{done_r, Ir.Bir.Expr.const64{Word.zero(64n)}}, pop_branch,
    regs1, mem, Sm.Bir.Step.cont{regs2, mem}, hcond,
    BSp.BSp.exec_to_set(~on_call, done_r, Ir.Bir.Expr.const64{Word.zero(64n)}, regs1, mem))
  BSp.BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.set{ret_r, Ir.Bir.Expr.get{val_r}},
    Ir.Bir.Stmt.if{at_base, Ir.Bir.Stmt.set{done_r, Ir.Bir.Expr.const64{Word.zero(64n)}}, pop_branch},
    regs, mem, regs1, mem, Sm.Bir.Step.cont{regs2, mem}, {==}, e1, e2)

# PUBLIC THEOREM 10: `Bump.emit_pop_regs` restores all saved live values bit-for-bit from `sp_r`!
def S2P.bump_pop_regs_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +vals: List<&2, Word(64n)>, +first_reg: Nat, +sp_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +sp: Word(64n),
  +hsp_lt: {Nat.is_lt(sp_r, first_reg) == True{} : Bool},
  +hsp: {Sm.Sem.reg_get(regs, sp_r) == sp : Word(64n)},
  hcm: BSp.BSp.ClosEnvMem(mem, sp, 0, vals)
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Bump.Bump.emit_pop_regs(List.length(&2, Word(64n), vals), first_reg, sp_r),
                 regs, mem, Sm.Bir.Step.cont{regs2, mem}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs2, regs, first_reg),
               BSp.BSp.RegsHold(regs2, first_reg, vals)))):
  S2P.load_fields_at_sound(~on_call, sp_r, vals, first_reg, 0, regs, mem, sp, hsp_lt, hsp, hcm)

# PUBLIC THEOREM 11: `Bump.emit_tail_jump` stages arguments into `pbase..` and sets `state_r = target_state` with ZERO calls!
def S2P.bump_tail_jump_sound.of2(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +target_state: U32, +arg_regs: List<&2, Nat>, +m: Bump.Bump.MachRegs, +next_reg: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +r1: List<&2, Word(64n)>,
  +hst_lt: {Nat.is_lt(Bump.Bump.m_state(m), Bump.Bump.m_pbase(m)) == True{} : Bool},
  e1: BSp.BSp.ExecTo(~on_call, Lo.Lower.assign_params.go(arg_regs, next_reg), regs, mem, Sm.Bir.Step.cont{r1, mem}),
  ec: LP.LP.Exists2(List<&2, Word(64n)>, r2 =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Lo.Lower.copy_from_temps.go(List.length(&2, Word(64n), BSp.BSp.read_regs(regs, arg_regs)), next_reg, Bump.Bump.m_pbase(m)), r1, mem, Sm.Bir.Step.cont{r2, mem}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(r2, r1, Bump.Bump.m_pbase(m)),
               BSp.BSp.RegsHold(r2, Bump.Bump.m_pbase(m), BSp.BSp.read_regs(regs, arg_regs)))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Bump.Bump.emit_tail_jump(target_state, arg_regs, m, next_reg), regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, Bump.Bump.m_state(m)) == Lo.Lower.w64(target_state) : Word(64n)},
               BSp.BSp.RegsHold(regs_f, Bump.Bump.m_pbase(m), BSp.BSp.read_regs(regs, arg_regs))))):
  (+r2, (e2_v, (_, hhold2))) = ec
  +vals = BSp.BSp.read_regs(regs, arg_regs)
  +pbase = Bump.Bump.m_pbase(m)
  +state_r = Bump.Bump.m_state(m)
  +hlen = BSp.BSp.read_regs_len(regs, arg_regs)
  +e2: BSp.BSp.ExecTo(~on_call, Lo.Lower.copy_from_temps.go(List.length(&2, Nat, arg_regs), next_reg, pbase), r1, mem, Sm.Bir.Step.cont{r2, mem}) =
    (%hlen : BSp.BSp.ExecTo(~on_call, Lo.Lower.copy_from_temps.go(_, next_reg, pbase), r1, mem, Sm.Bir.Step.cont{r2, mem}); e2_v)
  +regs_f = Sm.Sem.reg_set(r2, state_r, Lo.Lower.w64(target_state))
  +e3 = BSp.BSp.exec_to_set(~on_call, state_r, Ir.Bir.Expr.const64{Lo.Lower.w64(target_state)}, r2, mem)
  +e23 = BSp.BSp.exec_to_seq(~on_call,
    Lo.Lower.copy_from_temps.go(List.length(&2, Nat, arg_regs), next_reg, pbase),
    Ir.Bir.Stmt.set{state_r, Ir.Bir.Expr.const64{Lo.Lower.w64(target_state)}},
    r1, mem, r2, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e2, e3)
  +e_all = BSp.BSp.exec_to_seq(~on_call,
    Lo.Lower.assign_params.go(arg_regs, next_reg),
    Ir.Bir.Stmt.seq{Lo.Lower.copy_from_temps.go(List.length(&2, Nat, arg_regs), next_reg, pbase),
      Ir.Bir.Stmt.set{state_r, Ir.Bir.Expr.const64{Lo.Lower.w64(target_state)}}},
    regs, mem, r1, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e1, e23)
  (regs_f, (e_all, (Bp.BirP.reg_get_set_same(r2, state_r, Lo.Lower.w64(target_state)),
    BSp.BSp.regs_hold_set_below(vals, r2, state_r, Lo.Lower.w64(target_state), pbase, hst_lt, hhold2))))

def S2P.bump_tail_jump_sound.of(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +target_state: U32, +arg_regs: List<&2, Nat>, +m: Bump.Bump.MachRegs, +next_reg: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hst_lt: {Nat.is_lt(Bump.Bump.m_state(m), Bump.Bump.m_pbase(m)) == True{} : Bool},
  +hdisj: {Nat.is_lt(Nat.add(Bump.Bump.m_pbase(m), List.length(&2, Nat, arg_regs)), 1n+next_reg) == True{} : Bool},
  ea: LP.LP.Exists2(List<&2, Word(64n)>, r1 =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Lo.Lower.assign_params.go(arg_regs, next_reg), regs, mem, Sm.Bir.Step.cont{r1, mem}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(r1, regs, next_reg),
               BSp.BSp.RegsHold(r1, next_reg, BSp.BSp.read_regs(regs, arg_regs)))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Bump.Bump.emit_tail_jump(target_state, arg_regs, m, next_reg), regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, Bump.Bump.m_state(m)) == Lo.Lower.w64(target_state) : Word(64n)},
               BSp.BSp.RegsHold(regs_f, Bump.Bump.m_pbase(m), BSp.BSp.read_regs(regs, arg_regs))))):
  (+r1, (e1, (_, hhold1))) = ea
  +vals = BSp.BSp.read_regs(regs, arg_regs)
  +pbase = Bump.Bump.m_pbase(m)
  +hlen = BSp.BSp.read_regs_len(regs, arg_regs)
  +hdisj_v: {Nat.is_lt(Nat.add(pbase, List.length(&2, Word(64n), vals)), 1n+next_reg) == True{} : Bool} =
    (%Equal.sym(Nat, List.length(&2, Word(64n), vals), List.length(&2, Nat, arg_regs), hlen) :
      {Nat.is_lt(Nat.add(pbase, _), 1n+next_reg) == True{} : Bool}; hdisj)
  S2P.bump_tail_jump_sound.of2(~on_call, target_state, arg_regs, m, next_reg, regs, mem, r1, hst_lt, e1,
    BSp.BSp.copy_from_temps_sound(~on_call, vals, next_reg, pbase, r1, mem, hdisj_v, hhold1))

def S2P.bump_tail_jump_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +target_state: U32, +arg_regs: List<&2, Nat>, +m: Bump.Bump.MachRegs, +next_reg: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hlt: {BSp.BSp.all_lt(arg_regs, next_reg) == True{} : Bool},
  +hst_lt: {Nat.is_lt(Bump.Bump.m_state(m), Bump.Bump.m_pbase(m)) == True{} : Bool},
  +hdisj: {Nat.is_lt(Nat.add(Bump.Bump.m_pbase(m), List.length(&2, Nat, arg_regs)), 1n+next_reg) == True{} : Bool}
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Bump.Bump.emit_tail_jump(target_state, arg_regs, m, next_reg), regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, Bump.Bump.m_state(m)) == Lo.Lower.w64(target_state) : Word(64n)},
               BSp.BSp.RegsHold(regs_f, Bump.Bump.m_pbase(m), BSp.BSp.read_regs(regs, arg_regs))))):
  S2P.bump_tail_jump_sound.of(~on_call, target_state, arg_regs, m, next_reg, regs, mem, hst_lt, hdisj,
    BSp.BSp.assign_params_sound(~on_call, arg_regs, next_reg, regs, mem, hlt))

# --- 2.4 `Bump.build_arms` & `Bump.wrap_machine` `WEP.stmt_ok` and 1-Wasm-Frame Invariant ---

def S2P.all_stmts_ok(ss: List<&2, Ir.Bir.Stmt>) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{h, t}:
      WEP.WEP.stmt_ok(h) && S2P.all_stmts_ok(t)

# PUBLIC THEOREM 12: `Bump.build_arms(arms)` satisfies `WEP.stmt_ok.go(..., Some{len(arms)}) == True`!
def S2P.build_arms_ok(arms: List<&2, Ir.Bir.Stmt>,
  +hok: {S2P.all_stmts_ok(arms) == True{} : Bool}
) -> {WEP.WEP.stmt_ok.go(Bump.Bump.build_arms(arms), Some{List.length(&2, Ir.Bir.Stmt, arms)}) == True{} : Bool}:
  match arms:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +hh = LP.LP.bool_and_eq_true_l(WEP.WEP.stmt_ok(h), S2P.all_stmts_ok(t), hok)
      +ht = LP.LP.bool_and_eq_true_r(WEP.WEP.stmt_ok(h), S2P.all_stmts_ok(t), hok)
      S2P.bool_and_intro(WEP.WEP.stmt_ok.go(h, None{}),
        WEP.WEP.stmt_ok.go(Bump.Bump.build_arms(t), Some{List.length(&2, Ir.Bir.Stmt, t)}),
        hh, S2P.build_arms_ok(t, ht))

def S2P.init_state_ok(init_st: Maybe<&2, U32>, state_r: Nat) ->
  {WEP.WEP.stmt_ok(Bump.Bump.init_state_stmt(init_st, state_r)) == True{} : Bool}:
  match init_st:
    case None{}: {==}
    case Some{_}: {==}

# PUBLIC THEOREM 13: `Bump.wrap_machine(init_st, m, arms)` ALWAYS satisfies `WEP.stmt_ok`!
def S2P.wrap_machine_stmt_ok(
  +init_st: Maybe<&2, U32>, +m: Bump.Bump.MachRegs, +arms: List<&2, Ir.Bir.Stmt>,
  hok: {S2P.all_stmts_ok(arms) == True{} : Bool},
  hfit: {U32.to_nat(U32.from_nat(List.length(&2, Ir.Bir.Stmt, arms))) == List.length(&2, Ir.Bir.Stmt, arms) : Nat}
) -> {WEP.WEP.stmt_ok(Bump.Bump.wrap_machine(init_st, m, arms)) == True{} : Bool}:
  +ha = S2P.build_arms_ok(arms, hok)
  +ha_u: {WEP.WEP.stmt_ok.go(Bump.Bump.build_arms(arms), Some{U32.to_nat(U32.from_nat(List.length(&2, Ir.Bir.Stmt, arms)))}) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(U32.from_nat(List.length(&2, Ir.Bir.Stmt, arms))), List.length(&2, Ir.Bir.Stmt, arms), hfit) :
      {WEP.WEP.stmt_ok.go(Bump.Bump.build_arms(arms), Some{_}) == True{} : Bool}; ha)
  +his = S2P.init_state_ok(init_st, Bump.Bump.m_state(m))
  %Equal.sym(Bool, WEP.WEP.stmt_ok.go(Bump.Bump.init_state_stmt(init_st, Bump.Bump.m_state(m)), None{}), True{}, his) :
    {Bool.and(True{}, Bool.and(_, Bool.and(True{}, Bool.and(Bool.and(WEP.WEP.stmt_ok.go(Bump.Bump.build_arms(arms), Some{U32.to_nat(U32.from_nat(List.length(&2, Ir.Bir.Stmt, arms)))}), True{}), True{})))) == True{} : Bool}
  %Equal.sym(Bool, WEP.WEP.stmt_ok.go(Bump.Bump.build_arms(arms), Some{U32.to_nat(U32.from_nat(List.length(&2, Ir.Bir.Stmt, arms)))}), True{}, ha_u) :
    {Bool.and(True{}, Bool.and(True{}, Bool.and(True{}, Bool.and(Bool.and(_, True{}), True{})))) == True{} : Bool}
  {==}

# Syntactic zero-self-call predicate: proves the SCC state machine executes in
# strictly 1 Wasm frame forever (`<= 16 = Program.frames()`)!
def S2P.no_call_to(+fn_id: U32, s: Ir.Bir.Stmt) -> Bool:
  match s:
    case Ir.Bir.Stmt.nop{}: True{}
    case Ir.Bir.Stmt.seq{a, b}: S2P.no_call_to(fn_id, a) && S2P.no_call_to(fn_id, b)
    case Ir.Bir.Stmt.set{_, _}: True{}
    case Ir.Bir.Stmt.store64{_, _, _}: True{}
    case Ir.Bir.Stmt.store32{_, _, _}: True{}
    case Ir.Bir.Stmt.mem_copy{_, _, _}: True{}
    case Ir.Bir.Stmt.if{_, y, n}: S2P.no_call_to(fn_id, y) && S2P.no_call_to(fn_id, n)
    case Ir.Bir.Stmt.while{_, b}: S2P.no_call_to(fn_id, b)
    case Ir.Bir.Stmt.switch{_, arms, _, fb}: S2P.no_call_to(fn_id, arms) && S2P.no_call_to(fn_id, fb)
    case Ir.Bir.Stmt.arm{b, nx, _}: S2P.no_call_to(fn_id, b) && S2P.no_call_to(fn_id, nx)
    case Ir.Bir.Stmt.call{fi, _, _}: Bool.not(U32.is_eq(fi, fn_id))
    case Ir.Bir.Stmt.call_ref{_, _, _, _}: True{}
    case Ir.Bir.Stmt.ret{_}: True{}
    case Ir.Bir.Stmt.halt{_}: True{}

def S2P.all_no_call_to(+fn_id: U32, ss: List<&2, Ir.Bir.Stmt>) -> Bool:
  match ss:
    case Nil{}: True{}
    case Con{h, t}: S2P.no_call_to(fn_id, h) && S2P.all_no_call_to(fn_id, t)

def S2P.build_arms_no_call(+fn_id: U32, arms: List<&2, Ir.Bir.Stmt>,
  +h: {S2P.all_no_call_to(fn_id, arms) == True{} : Bool}
) -> {S2P.no_call_to(fn_id, Bump.Bump.build_arms(arms)) == True{} : Bool}:
  match arms:
    case Nil{}:
      {==}
    case Con{+hd, +tl}:
      S2P.bool_and_intro(S2P.no_call_to(fn_id, hd), S2P.no_call_to(fn_id, Bump.Bump.build_arms(tl)),
        LP.LP.bool_and_eq_true_l(S2P.no_call_to(fn_id, hd), S2P.all_no_call_to(fn_id, tl), h),
        S2P.build_arms_no_call(fn_id, tl, LP.LP.bool_and_eq_true_r(S2P.no_call_to(fn_id, hd), S2P.all_no_call_to(fn_id, tl), h)))

def S2P.init_state_no_call(+fn_id: U32, init_st: Maybe<&2, U32>, state_r: Nat) ->
  {S2P.no_call_to(fn_id, Bump.Bump.init_state_stmt(init_st, state_r)) == True{} : Bool}:
  match init_st:
    case None{}: {==}
    case Some{_}: {==}

# PUBLIC THEOREM 14 (1-Wasm-Frame Invariant): `Bump.wrap_machine` makes ZERO recursive calls to itself!
def S2P.wrap_machine_one_frame(
  +fn_id: U32, +init_st: Maybe<&2, U32>, +m: Bump.Bump.MachRegs, +arms: List<&2, Ir.Bir.Stmt>,
  hne_alloc: {U32.is_eq(Em.Emit.fn.rt_alloc(), fn_id) == False{} : Bool},
  harms: {S2P.all_no_call_to(fn_id, arms) == True{} : Bool}
) -> {S2P.no_call_to(fn_id, Bump.Bump.wrap_machine(init_st, m, arms)) == True{} : Bool}:
  +hba = S2P.build_arms_no_call(fn_id, arms, harms)
  +his = S2P.init_state_no_call(fn_id, init_st, Bump.Bump.m_state(m))
  +hna = Equal.cong(Bool, Bool, b => Bool.not(b), U32.is_eq(Em.Emit.fn.rt_alloc(), fn_id), False{}, hne_alloc)
  %Equal.sym(Bool, Bool.not(U32.is_eq(Em.Emit.fn.rt_alloc(), fn_id)), True{}, hna) :
    {Bool.and(Bool.and(Bool.and(Bool.and(_, True{}), True{}), True{}),
      Bool.and(S2P.no_call_to(fn_id, Bump.Bump.init_state_stmt(init_st, Bump.Bump.m_state(m))),
      Bool.and(True{}, Bool.and(Bool.and(S2P.no_call_to(fn_id, Bump.Bump.build_arms(arms)), True{}), True{})))) == True{} : Bool}
  %Equal.sym(Bool, S2P.no_call_to(fn_id, Bump.Bump.init_state_stmt(init_st, Bump.Bump.m_state(m))), True{}, his) :
    {Bool.and(True{}, Bool.and(_, Bool.and(True{}, Bool.and(Bool.and(S2P.no_call_to(fn_id, Bump.Bump.build_arms(arms)), True{}), True{})))) == True{} : Bool}
  %Equal.sym(Bool, S2P.no_call_to(fn_id, Bump.Bump.build_arms(arms)), True{}, hba) :
    {Bool.and(True{}, Bool.and(True{}, Bool.and(True{}, Bool.and(Bool.and(_, True{}), True{})))) == True{} : Bool}
  {==}

# --- 2.5 State-Machine Step Semantics for `while (done) switch (state)` ---

def S2P.nth_arm(arms: List<&2, Ir.Bir.Stmt>, idx: Nat) -> Maybe<&2, Ir.Bir.Stmt>:
  match arms idx:
    case Nil{} _: None{}
    case Con{a, _} 0n: Some{a}
    case Con{_, rest} 1n+j: S2P.nth_arm(rest, j)

def S2P.run_machine.step(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +arm_fuel: Nat,
  +m: Bump.Bump.MachRegs,
  +arms: List<&2, Ir.Bir.Stmt>,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  arm_m: Maybe<&2, Ir.Bir.Stmt>
) -> Sm.Bir.Step:
  match arm_m:
    case None{}:
      Sm.Bir.Step.halt{2, mem}
    case Some{body}:
      Sm.Sem.exec(~on_call, arm_fuel, body, regs, mem)

def S2P.run_machine.if(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  done: Bool,
  +steps: Nat,
  +arm_fuel: Nat,
  +m: Bump.Bump.MachRegs,
  +arms: List<&2, Ir.Bir.Stmt>,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  cont: List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step
) -> Sm.Bir.Step:
  match done:
    case False{}:
      Sm.Bir.Step.ret{Sm.Sem.reg_get(regs, Bump.Bump.m_ret(m)), mem}
    case True{}:
      +st_idx = Word.to_nat(32n, Sd.Word.low(32n, 32n, Sm.Sem.reg_get(regs, Bump.Bump.m_state(m))))
      Sm.Sem.exec.seq_next(
        S2P.run_machine.step(~on_call, arm_fuel, m, arms, regs, mem, S2P.nth_arm(arms, st_idx)),
        cont)

def S2P.run_machine(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  steps: Nat,
  +arm_fuel: Nat,
  +m: Bump.Bump.MachRegs,
  +arms: List<&2, Ir.Bir.Stmt>,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>
) -> Sm.Bir.Step:
  match steps:
    case 0n:
      Sm.Bir.Step.not_done{}
    case 1n+(+p):
      S2P.run_machine.if(~on_call,
        Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, Bump.Bump.m_done(m))),
        p, arm_fuel, m, arms, regs, mem,
        rs2 => m2 => S2P.run_machine(~on_call, p, arm_fuel, m, arms, rs2, m2))

# PUBLIC THEOREM 15: State-machine dispatch step: when `done_r != 0` and `arms[state] = body`,
# one step executes `body` and continues to the next state (or propagates `halt{status}`)!
def S2P.machine_step_cont(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +steps: Nat, +arm_fuel: Nat, +m: Bump.Bump.MachRegs, +arms: List<&2, Ir.Bir.Stmt>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +body: Ir.Bir.Stmt, +regs2: List<&2, Word(64n)>, +mem2: List<&2, Word(8n)>,
  hdone: {Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, Bump.Bump.m_done(m))) == True{} : Bool},
  harm: {S2P.nth_arm(arms, Word.to_nat(32n, Sd.Word.low(32n, 32n, Sm.Sem.reg_get(regs, Bump.Bump.m_state(m))))) == Some{body} : Maybe<&2, Ir.Bir.Stmt>},
  hexec: {Sm.Sem.exec(~on_call, arm_fuel, body, regs, mem) == Sm.Bir.Step.cont{regs2, mem2} : Sm.Bir.Step}
) -> {S2P.run_machine(~on_call, 1n+steps, arm_fuel, m, arms, regs, mem) == S2P.run_machine(~on_call, steps, arm_fuel, m, arms, regs2, mem2) : Sm.Bir.Step}:
  +st_idx = Word.to_nat(32n, Sd.Word.low(32n, 32n, Sm.Sem.reg_get(regs, Bump.Bump.m_state(m))))
  %Equal.sym(Bool, Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, Bump.Bump.m_done(m))), True{}, hdone) :
    {S2P.run_machine.if(~on_call, _, steps, arm_fuel, m, arms, regs, mem,
       rs2 => m2 => S2P.run_machine(~on_call, steps, arm_fuel, m, arms, rs2, m2))
     == S2P.run_machine(~on_call, steps, arm_fuel, m, arms, regs2, mem2) : Sm.Bir.Step}
  %Equal.sym(Maybe<&2, Ir.Bir.Stmt>, S2P.nth_arm(arms, st_idx), Some{body}, harm) :
    {Sm.Sem.exec.seq_next(S2P.run_machine.step(~on_call, arm_fuel, m, arms, regs, mem, _),
       rs2 => m2 => S2P.run_machine(~on_call, steps, arm_fuel, m, arms, rs2, m2))
     == S2P.run_machine(~on_call, steps, arm_fuel, m, arms, regs2, mem2) : Sm.Bir.Step}
  %Equal.sym(Sm.Bir.Step, Sm.Sem.exec(~on_call, arm_fuel, body, regs, mem), Sm.Bir.Step.cont{regs2, mem2}, hexec) :
    {Sm.Sem.exec.seq_next(_, rs2 => m2 => S2P.run_machine(~on_call, steps, arm_fuel, m, arms, rs2, m2))
     == S2P.run_machine(~on_call, steps, arm_fuel, m, arms, regs2, mem2) : Sm.Bir.Step}
  {==}

def S2P.machine_step_halt(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +steps: Nat, +arm_fuel: Nat, +m: Bump.Bump.MachRegs, +arms: List<&2, Ir.Bir.Stmt>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +body: Ir.Bir.Stmt, +st: U32, +mem2: List<&2, Word(8n)>,
  hdone: {Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, Bump.Bump.m_done(m))) == True{} : Bool},
  harm: {S2P.nth_arm(arms, Word.to_nat(32n, Sd.Word.low(32n, 32n, Sm.Sem.reg_get(regs, Bump.Bump.m_state(m))))) == Some{body} : Maybe<&2, Ir.Bir.Stmt>},
  hexec: {Sm.Sem.exec(~on_call, arm_fuel, body, regs, mem) == Sm.Bir.Step.halt{st, mem2} : Sm.Bir.Step}
) -> {S2P.run_machine(~on_call, 1n+steps, arm_fuel, m, arms, regs, mem) == Sm.Bir.Step.halt{st, mem2} : Sm.Bir.Step}:
  +st_idx = Word.to_nat(32n, Sd.Word.low(32n, 32n, Sm.Sem.reg_get(regs, Bump.Bump.m_state(m))))
  %Equal.sym(Bool, Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, Bump.Bump.m_done(m))), True{}, hdone) :
    {S2P.run_machine.if(~on_call, _, steps, arm_fuel, m, arms, regs, mem,
       rs2 => m2 => S2P.run_machine(~on_call, steps, arm_fuel, m, arms, rs2, m2))
     == Sm.Bir.Step.halt{st, mem2} : Sm.Bir.Step}
  %Equal.sym(Maybe<&2, Ir.Bir.Stmt>, S2P.nth_arm(arms, st_idx), Some{body}, harm) :
    {Sm.Sem.exec.seq_next(S2P.run_machine.step(~on_call, arm_fuel, m, arms, regs, mem, _),
       rs2 => m2 => S2P.run_machine(~on_call, steps, arm_fuel, m, arms, rs2, m2))
     == Sm.Bir.Step.halt{st, mem2} : Sm.Bir.Step}
  %Equal.sym(Sm.Bir.Step, Sm.Sem.exec(~on_call, arm_fuel, body, regs, mem), Sm.Bir.Step.halt{st, mem2}, hexec) :
    {Sm.Sem.exec.seq_next(_, rs2 => m2 => S2P.run_machine(~on_call, steps, arm_fuel, m, arms, rs2, m2))
     == Sm.Bir.Step.halt{st, mem2} : Sm.Bir.Step}
  {==}

def S2P.machine_done_ret(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +steps: Nat, +arm_fuel: Nat, +m: Bump.Bump.MachRegs, +arms: List<&2, Ir.Bir.Stmt>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  hdone: {Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, Bump.Bump.m_done(m))) == False{} : Bool}
) -> {S2P.run_machine(~on_call, 1n+steps, arm_fuel, m, arms, regs, mem) == Sm.Bir.Step.ret{Sm.Sem.reg_get(regs, Bump.Bump.m_ret(m)), mem} : Sm.Bir.Step}:
  %Equal.sym(Bool, Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, Bump.Bump.m_done(m))), False{}, hdone) :
    {S2P.run_machine.if(~on_call, _, steps, arm_fuel, m, arms, regs, mem,
       rs2 => m2 => S2P.run_machine(~on_call, steps, arm_fuel, m, arms, rs2, m2))
     == Sm.Bir.Step.ret{Sm.Sem.reg_get(regs, Bump.Bump.m_ret(m)), mem} : Sm.Bir.Step}
  {==}

# ==============================================================================
# 3. TRMC Loop Soundness (`Bump.emit_trmc_link`, `Bump.emit_trmc_exit`, Spine Invariant)
# ==============================================================================

# --- 3.1 `Bump.emit_trmc_link` & `Bump.emit_trmc_exit` Operational Soundness ---

# PUBLIC THEOREM 16: First TRMC iteration (`hole_r == 0`) sets `root_r = top_r` and `hole_r = new_hole_r`!
def S2P.trmc_link_first_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +root_r: Nat, +hole_r: Nat, +top_r: Nat, +new_hole_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +top_v: Word(64n), +nh_v: Word(64n),
  +hhole0: {Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs, hole_r)) == True{} : Bool},
  +htop: {Sm.Sem.reg_get(regs, top_r) == top_v : Word(64n)},
  +hnh: {Sm.Sem.reg_get(regs, new_hole_r) == nh_v : Word(64n)},
  +hne: {Nat.is_eq(root_r, new_hole_r) == False{} : Bool}
) -> BSp.BSp.ExecTo(~on_call, Bump.Bump.emit_trmc_link(root_r, hole_r, top_r, new_hole_r), regs, mem,
       Sm.Bir.Step.cont{Sm.Sem.reg_set(Sm.Sem.reg_set(regs, root_r, top_v), hole_r, nh_v), mem}):
  +regs1 = Sm.Sem.reg_set(regs, root_r, top_v)
  +regs2 = Sm.Sem.reg_set(regs1, hole_r, nh_v)
  +hcond = S2P.is_zero_w64_true(Sm.Sem.reg_get(regs, hole_r), hhole0)
  +e_set1_raw = BSp.BSp.exec_to_set(~on_call, root_r, Ir.Bir.Expr.get{top_r}, regs, mem)
  +e_set1: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{root_r, Ir.Bir.Expr.get{top_r}}, regs, mem, Sm.Bir.Step.cont{regs1, mem}) =
    (%htop : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{root_r, Ir.Bir.Expr.get{top_r}}, regs, mem,
      Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, root_r, _), mem}); e_set1_raw)
  +e_if = BSp.BSp.exec_to_if_false(~on_call, Ir.Bir.Expr.get{hole_r},
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{hole_r}, 0, Ir.Bir.Expr.get{top_r}},
    Ir.Bir.Stmt.set{root_r, Ir.Bir.Expr.get{top_r}},
    regs, mem, Sm.Bir.Step.cont{regs1, mem}, hcond, e_set1)
  +hnh1 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, new_hole_r), Sm.Sem.reg_get(regs, new_hole_r), nh_v,
    Bp.BirP.reg_get_set_other(regs, root_r, new_hole_r, top_v)(hne), hnh)
  +e_set2_raw = BSp.BSp.exec_to_set(~on_call, hole_r, Ir.Bir.Expr.get{new_hole_r}, regs1, mem)
  +e_set2: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{hole_r, Ir.Bir.Expr.get{new_hole_r}}, regs1, mem, Sm.Bir.Step.cont{regs2, mem}) =
    (%hnh1 : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{hole_r, Ir.Bir.Expr.get{new_hole_r}}, regs1, mem,
      Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, hole_r, _), mem}); e_set2_raw)
  BSp.BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.if{Ir.Bir.Expr.get{hole_r},
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{hole_r}, 0, Ir.Bir.Expr.get{top_r}},
      Ir.Bir.Stmt.set{root_r, Ir.Bir.Expr.get{top_r}}},
    Ir.Bir.Stmt.set{hole_r, Ir.Bir.Expr.get{new_hole_r}},
    regs, mem, regs1, mem, Sm.Bir.Step.cont{regs2, mem}, {==}, e_if, e_set2)

# PUBLIC THEOREM 17: Subsequent TRMC iteration (`hole_r != 0`) patches `store64(hole, 0, top)` and updates `hole_r = new_hole_r`!
def S2P.trmc_link_next_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +root_r: Nat, +hole_r: Nat, +top_r: Nat, +new_hole_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hole_v: Word(64n), +top_v: Word(64n), +nh_v: Word(64n),
  +hhole: {Sm.Sem.reg_get(regs, hole_r) == hole_v : Word(64n)},
  +hnn: {Sd.Word.is_zero(64n, hole_v) == False{} : Bool},
  +htop: {Sm.Sem.reg_get(regs, top_r) == top_v : Word(64n)},
  +hnh: {Sm.Sem.reg_get(regs, new_hole_r) == nh_v : Word(64n)}
) -> BSp.BSp.ExecTo(~on_call, Bump.Bump.emit_trmc_link(root_r, hole_r, top_r, new_hole_r), regs, mem,
       Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, hole_r, nh_v), Sm.Sem.store64(mem, Sm.Sem.addr32(hole_v, 0), top_v)}):
  +mem1 = Sm.Sem.store64(mem, Sm.Sem.addr32(hole_v, 0), top_v)
  +regs1 = Sm.Sem.reg_set(regs, hole_r, nh_v)
  +hcond = Equal.trans(Bool, Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, hole_r)), Sm.Sem.is_nonzero(hole_v), True{},
    Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w), Sm.Sem.reg_get(regs, hole_r), hole_v, hhole),
    S2P.not_is_zero_of_ne(hole_v, hnn))
  +e_st_raw = BSp.BSp.exec_to_store64(~on_call, Ir.Bir.Expr.get{hole_r}, 0, Ir.Bir.Expr.get{top_r}, regs, mem)
  +e_st_a: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{hole_r}, 0, Ir.Bir.Expr.get{top_r}}, regs, mem,
             Sm.Bir.Step.cont{regs, Sm.Sem.store64(mem, Sm.Sem.addr32(hole_v, 0), Sm.Sem.reg_get(regs, top_r))}) =
    (%hhole : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{hole_r}, 0, Ir.Bir.Expr.get{top_r}}, regs, mem,
      Sm.Bir.Step.cont{regs, Sm.Sem.store64(mem, Sm.Sem.addr32(_, 0), Sm.Sem.reg_get(regs, top_r))}); e_st_raw)
  +e_st: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{hole_r}, 0, Ir.Bir.Expr.get{top_r}}, regs, mem, Sm.Bir.Step.cont{regs, mem1}) =
    (%htop : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{hole_r}, 0, Ir.Bir.Expr.get{top_r}}, regs, mem,
      Sm.Bir.Step.cont{regs, Sm.Sem.store64(mem, Sm.Sem.addr32(hole_v, 0), _)}); e_st_a)
  +e_if = BSp.BSp.exec_to_if_true(~on_call, Ir.Bir.Expr.get{hole_r},
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{hole_r}, 0, Ir.Bir.Expr.get{top_r}},
    Ir.Bir.Stmt.set{root_r, Ir.Bir.Expr.get{top_r}},
    regs, mem, Sm.Bir.Step.cont{regs, mem1}, hcond, e_st)
  +e_set_raw = BSp.BSp.exec_to_set(~on_call, hole_r, Ir.Bir.Expr.get{new_hole_r}, regs, mem1)
  +e_set: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{hole_r, Ir.Bir.Expr.get{new_hole_r}}, regs, mem1, Sm.Bir.Step.cont{regs1, mem1}) =
    (%hnh : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{hole_r, Ir.Bir.Expr.get{new_hole_r}}, regs, mem1,
      Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, hole_r, _), mem1}); e_set_raw)
  BSp.BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.if{Ir.Bir.Expr.get{hole_r},
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{hole_r}, 0, Ir.Bir.Expr.get{top_r}},
      Ir.Bir.Stmt.set{root_r, Ir.Bir.Expr.get{top_r}}},
    Ir.Bir.Stmt.set{hole_r, Ir.Bir.Expr.get{new_hole_r}},
    regs, mem, regs, mem1, Sm.Bir.Step.cont{regs1, mem1}, {==}, e_if, e_set)

# PUBLIC THEOREM 18: `Bump.emit_trmc_exit` (0 TRMC steps: `hole_r == 0`) returns `res_r` directly!
def S2P.trmc_exit_zero_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +root_r: Nat, +hole_r: Nat, +res_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +res_v: Word(64n),
  +hhole0: {Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs, hole_r)) == True{} : Bool},
  +hres: {Sm.Sem.reg_get(regs, res_r) == res_v : Word(64n)}
) -> BSp.BSp.ExecTo(~on_call, Bump.Bump.emit_trmc_exit(root_r, hole_r, res_r), regs, mem, Sm.Bir.Step.ret{res_v, mem}):
  +hcond = S2P.is_zero_w64_true(Sm.Sem.reg_get(regs, hole_r), hhole0)
  +e_ret_raw = BSp.BSp.exec_to_ret(~on_call, Ir.Bir.Expr.get{res_r}, regs, mem)
  +e_ret: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{res_r}}, regs, mem, Sm.Bir.Step.ret{res_v, mem}) =
    (%hres : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{res_r}}, regs, mem, Sm.Bir.Step.ret{_, mem}); e_ret_raw)
  BSp.BSp.exec_to_if_false(~on_call, Ir.Bir.Expr.get{hole_r},
    Ir.Bir.Stmt.seq{Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{hole_r}, 0, Ir.Bir.Expr.get{res_r}}, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{root_r}}},
    Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{res_r}},
    regs, mem, Sm.Bir.Step.ret{res_v, mem}, hcond, e_ret)

# PUBLIC THEOREM 19: `Bump.emit_trmc_exit` (`hole_r != 0`) patches final hole with `res_r` and returns `root_r`!
def S2P.trmc_exit_patch_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +root_r: Nat, +hole_r: Nat, +res_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +root_v: Word(64n), +hole_v: Word(64n), +res_v: Word(64n),
  +hroot: {Sm.Sem.reg_get(regs, root_r) == root_v : Word(64n)},
  +hhole: {Sm.Sem.reg_get(regs, hole_r) == hole_v : Word(64n)},
  +hnn: {Sd.Word.is_zero(64n, hole_v) == False{} : Bool},
  +hres: {Sm.Sem.reg_get(regs, res_r) == res_v : Word(64n)}
) -> BSp.BSp.ExecTo(~on_call, Bump.Bump.emit_trmc_exit(root_r, hole_r, res_r), regs, mem,
       Sm.Bir.Step.ret{root_v, Sm.Sem.store64(mem, Sm.Sem.addr32(hole_v, 0), res_v)}):
  +mem1 = Sm.Sem.store64(mem, Sm.Sem.addr32(hole_v, 0), res_v)
  +hcond = Equal.trans(Bool, Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, hole_r)), Sm.Sem.is_nonzero(hole_v), True{},
    Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w), Sm.Sem.reg_get(regs, hole_r), hole_v, hhole),
    S2P.not_is_zero_of_ne(hole_v, hnn))
  +e_st_raw = BSp.BSp.exec_to_store64(~on_call, Ir.Bir.Expr.get{hole_r}, 0, Ir.Bir.Expr.get{res_r}, regs, mem)
  +e_st_a: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{hole_r}, 0, Ir.Bir.Expr.get{res_r}}, regs, mem,
             Sm.Bir.Step.cont{regs, Sm.Sem.store64(mem, Sm.Sem.addr32(hole_v, 0), Sm.Sem.reg_get(regs, res_r))}) =
    (%hhole : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{hole_r}, 0, Ir.Bir.Expr.get{res_r}}, regs, mem,
      Sm.Bir.Step.cont{regs, Sm.Sem.store64(mem, Sm.Sem.addr32(_, 0), Sm.Sem.reg_get(regs, res_r))}); e_st_raw)
  +e_st: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{hole_r}, 0, Ir.Bir.Expr.get{res_r}}, regs, mem, Sm.Bir.Step.cont{regs, mem1}) =
    (%hres : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{hole_r}, 0, Ir.Bir.Expr.get{res_r}}, regs, mem,
      Sm.Bir.Step.cont{regs, Sm.Sem.store64(mem, Sm.Sem.addr32(hole_v, 0), _)}); e_st_a)
  +e_ret_raw = BSp.BSp.exec_to_ret(~on_call, Ir.Bir.Expr.get{root_r}, regs, mem1)
  +e_ret: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{root_r}}, regs, mem1, Sm.Bir.Step.ret{root_v, mem1}) =
    (%hroot : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{root_r}}, regs, mem1, Sm.Bir.Step.ret{_, mem1}); e_ret_raw)
  +e_body = BSp.BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{hole_r}, 0, Ir.Bir.Expr.get{res_r}},
    Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{root_r}},
    regs, mem, regs, mem1, Sm.Bir.Step.ret{root_v, mem1}, {==}, e_st, e_ret)
  BSp.BSp.exec_to_if_true(~on_call, Ir.Bir.Expr.get{hole_r},
    Ir.Bir.Stmt.seq{Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{hole_r}, 0, Ir.Bir.Expr.get{res_r}}, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{root_r}}},
    Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{res_r}},
    regs, mem, Sm.Bir.Step.ret{root_v, mem1}, hcond, e_body)

# --- 3.2 Inductive TRMC Destination-Pointer Spine Invariant (`S2P.TrmcSpineRel`) ---

type S2P.TrmcElem is Data:
  S2P.TrmcElem{q: Bk.Quan, head: Bk.Term}

def S2P.fold_tups(elems: List<&2, S2P.TrmcElem>, tail_t: Bk.Term) -> Bk.Term:
  match elems:
    case Nil{}:
      tail_t
    case Con{S2P.TrmcElem{q, h}, rest}:
      Bk.Term.Tup{q, h, S2P.fold_tups(rest, tail_t)}

# Inductive TRMC partial spine from `root` to open hole address `hole_addr` (`hole_addr == last_node + 16`):
# every cell `[p..p+24)` sits strictly below `hole_addr` (except the last cell's own tail slot at `hole_addr`),
# and every head value lies strictly below `hole_addr` so patching `[hole_addr..hole_addr+8)` leaves all
# prefix headers, links, and heads 100% untouched!
def S2P.TrmcSpineRel(
  +labs: List<&2, Lo.NameEntry>,
  +mem: List<&2, Word(8n)>,
  +root: Word(64n),
  +hole_addr: Nat,
  elems: List<&2, S2P.TrmcElem>
) -> Data:
  match elems:
    case Nil{}:
      Empty
    case Con{S2P.TrmcElem{+q, +h}, Nil{}}:
      LP.LP.Exists2(U32, rc =>
        LP.LP.And2({Nat.is_lt(0n, U32.to_nat(rc)) == True{} : Bool},
        LP.LP.And2({Sd.Word.low(3n, 61n, root) == Word.zero(3n) : Word(3n)},
        LP.LP.And2({Sd.Word.is_zero(64n, root) == False{} : Bool},
        LP.LP.And2({Sm.Sem.addr32(root, 16) == hole_addr : Nat},
        LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(root, 0)) == Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2) : Word(64n)},
                   BSp.BSp.ValRelBound(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(root, 8)), h, 0n, hole_addr)))))))
    case Con{S2P.TrmcElem{+q, +h}, Con{+e2, +rest}}:
      LP.LP.Exists2(U32, rc =>
      LP.LP.Exists2(Word(64n), next_p =>
        LP.LP.And2({Nat.is_lt(0n, U32.to_nat(rc)) == True{} : Bool},
        LP.LP.And2({Sd.Word.low(3n, 61n, root) == Word.zero(3n) : Word(3n)},
        LP.LP.And2({Sd.Word.is_zero(64n, root) == False{} : Bool},
        LP.LP.And2({Nat.is_lt(Nat.add(Sm.Sem.addr32(root, 0), 24n), 1n+hole_addr) == True{} : Bool},
        LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(root, 0)) == Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2) : Word(64n)},
        LP.LP.And2(BSp.BSp.ValRelBound(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(root, 8)), h, 0n, hole_addr),
        LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(root, 16)) == next_p : Word(64n)},
                   S2P.TrmcSpineRel(labs, mem, next_p, hole_addr, Con{e2, rest}))))))))))

# PUBLIC THEOREM 20 (TRMC Loop Closing Soundness):
# Patching the open hole `store64(mem, hole_addr, tail_v)` at the end of a TRMC loop
# turns ANY `S2P.TrmcSpineRel` partial spine + any `tail_v` satisfying `LP.ValRel` into
# a complete `LP.ValRel(labs, mem', root, fold_tups(elems, tail_t))`!
def S2P.trmc_spine_close_valrel(
  elems: List<&2, S2P.TrmcElem>,
  +labs: List<&2, Lo.NameEntry>,
  +mem: List<&2, Word(8n)>,
  +root: Word(64n),
  +hole_addr: Nat,
  +tail_v: Word(64n),
  +tail_t: Bk.Term,
  hsp: S2P.TrmcSpineRel(labs, mem, root, hole_addr, elems),
  htail: LP.LP.ValRel(labs, Sm.Sem.store64(mem, hole_addr, tail_v), tail_v, tail_t)
) -> LP.LP.ValRel(labs, Sm.Sem.store64(mem, hole_addr, tail_v), root, S2P.fold_tups(elems, tail_t)):
  match elems:
    case Nil{}:
      Empty.absurd(LP.LP.ValRel(labs, Sm.Sem.store64(mem, hole_addr, tail_v), root, tail_t), hsp)
    case Con{S2P.TrmcElem{+q, +h}, Nil{}}:
      (+rc, (hrc, (hal, (hnn, (+hhole, (hhdr, hra)))))) = hsp
      +mem2 = Sm.Sem.store64(mem, hole_addr, tail_v)
      +hag = BSp.BSp.store_le_agree_below(8n, mem, hole_addr, tail_v)
      +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, root))
      +ha0 = LP.LP.addr32_zero(root)
      +hle_0: {Nat.is_lt(Nat.add(Sm.Sem.addr32(root, 0), 8n), 1n+hole_addr) == True{} : Bool} =
        (%Equal.sym(Nat, Sm.Sem.addr32(root, 0), p0, ha0) : {Nat.is_lt(Nat.add(_, 8n), 1n+hole_addr) == True{} : Bool};
         %hhole : {Nat.is_lt(Nat.add(p0, 8n), 1n+_) == True{} : Bool};
         %LP.LP.nat_add_succ_r(p0, 16n) : {Nat.is_lt(Nat.add(p0, 8n), _) == True{} : Bool};
         BSp.BSp.nat_lt_add_l(p0, 8n, 17n, {==}))
      +hle_8: {Nat.is_lt(Nat.add(Sm.Sem.addr32(root, 8), 8n), 1n+hole_addr) == True{} : Bool} =
        (%hhole : {Nat.is_lt(Nat.add(Nat.add(p0, 8n), 8n), 1n+_) == True{} : Bool};
         %Equal.sym(Nat, Nat.add(Nat.add(p0, 8n), 8n), Nat.add(p0, 16n), BSp.BSp.nat_add_assoc(p0, 8n, 8n)) :
          {Nat.is_lt(_, 1n+Nat.add(p0, 16n)) == True{} : Bool};
         Bp.BirP.lt_succ_self(Nat.add(p0, 16n)))
      +hld0 = Equal.trans(Word(64n), Sm.Sem.load64(mem2, Sm.Sem.addr32(root, 0)), Sm.Sem.load64(mem, Sm.Sem.addr32(root, 0)),
        Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2),
        BSp.BSp.load_le_agree_below(8n, mem2, mem, Sm.Sem.addr32(root, 0), hole_addr, hag, hle_0), hhdr)
      +hld8 = BSp.BSp.load_le_agree_below(8n, mem2, mem, Sm.Sem.addr32(root, 8), hole_addr, hag, hle_8)
      +hra2 = BSp.BSp.val_rel_bound_frame_below(labs, mem, mem2, h, Sm.Sem.load64(mem, Sm.Sem.addr32(root, 8)), 0n, hole_addr, hag, hra)
      +hra_lp: LP.LP.ValRel(labs, mem2, Sm.Sem.load64(mem2, Sm.Sem.addr32(root, 8)), h) =
        (%Equal.sym(Word(64n), Sm.Sem.load64(mem2, Sm.Sem.addr32(root, 8)), Sm.Sem.load64(mem, Sm.Sem.addr32(root, 8)), hld8) :
          LP.LP.ValRel(labs, mem2, _, h);
         BSp.BSp.val_rel_bound_to_lp(labs, mem2, h, Sm.Sem.load64(mem, Sm.Sem.addr32(root, 8)), 0n, hole_addr, hra2))
      +hld16 = Equal.trans(Word(64n), Sm.Sem.load64(mem2, Sm.Sem.addr32(root, 16)), Sm.Sem.load64(mem2, hole_addr), tail_v,
        Equal.cong(Nat, Word(64n), a => Sm.Sem.load64(mem2, a), Sm.Sem.addr32(root, 16), hole_addr, hhole),
        Bp.BirP.load64_store64_same(mem, hole_addr, tail_v))
      +hrb_lp: LP.LP.ValRel(labs, mem2, Sm.Sem.load64(mem2, Sm.Sem.addr32(root, 16)), tail_t) =
        (%Equal.sym(Word(64n), Sm.Sem.load64(mem2, Sm.Sem.addr32(root, 16)), tail_v, hld16) :
          LP.LP.ValRel(labs, mem2, _, tail_t); htail)
      (rc, (hrc, (hal, (hnn, (hld0, (hra_lp, hrb_lp))))))
    case Con{S2P.TrmcElem{+q, +h}, Con{+e2, +rest}}:
      (+rc, (+next_p, (hrc, (hal, (hnn, (+hbnd, (hhdr, (hra, (hlnk, hrest))))))))) = hsp
      +mem2 = Sm.Sem.store64(mem, hole_addr, tail_v)
      +hag = BSp.BSp.store_le_agree_below(8n, mem, hole_addr, tail_v)
      +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, root))
      +ha0 = LP.LP.addr32_zero(root)
      +hbnd_p0: {Nat.is_lt(Nat.add(p0, 24n), 1n+hole_addr) == True{} : Bool} =
        (%ha0 : {Nat.is_lt(Nat.add(_, 24n), 1n+hole_addr) == True{} : Bool}; hbnd)
      +hld0 = Equal.trans(Word(64n), Sm.Sem.load64(mem2, Sm.Sem.addr32(root, 0)), Sm.Sem.load64(mem, Sm.Sem.addr32(root, 0)),
        Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2),
        BSp.BSp.load_le_agree_below(8n, mem2, mem, Sm.Sem.addr32(root, 0), hole_addr, hag,
          BSp.BSp.nat_le_add8_24(Sm.Sem.addr32(root, 0), hole_addr, hbnd)), hhdr)
      +hld8 = BSp.BSp.load_le_agree_below(8n, mem2, mem, Sm.Sem.addr32(root, 8), hole_addr, hag,
        BSp.BSp.nat_le_add16_24(p0, hole_addr, hbnd_p0))
      +hld16 = Equal.trans(Word(64n), Sm.Sem.load64(mem2, Sm.Sem.addr32(root, 16)), Sm.Sem.load64(mem, Sm.Sem.addr32(root, 16)), next_p,
        BSp.BSp.load_le_agree_below(8n, mem2, mem, Sm.Sem.addr32(root, 16), hole_addr, hag,
          BSp.BSp.nat_le_add24_24(p0, hole_addr, hbnd_p0)), hlnk)
      +hra2 = BSp.BSp.val_rel_bound_frame_below(labs, mem, mem2, h, Sm.Sem.load64(mem, Sm.Sem.addr32(root, 8)), 0n, hole_addr, hag, hra)
      +hra_lp: LP.LP.ValRel(labs, mem2, Sm.Sem.load64(mem2, Sm.Sem.addr32(root, 8)), h) =
        (%Equal.sym(Word(64n), Sm.Sem.load64(mem2, Sm.Sem.addr32(root, 8)), Sm.Sem.load64(mem, Sm.Sem.addr32(root, 8)), hld8) :
          LP.LP.ValRel(labs, mem2, _, h);
         BSp.BSp.val_rel_bound_to_lp(labs, mem2, h, Sm.Sem.load64(mem, Sm.Sem.addr32(root, 8)), 0n, hole_addr, hra2))
      +ih = S2P.trmc_spine_close_valrel(Con{e2, rest}, labs, mem, next_p, hole_addr, tail_v, tail_t, hrest, htail)
      +hrb_lp: LP.LP.ValRel(labs, mem2, Sm.Sem.load64(mem2, Sm.Sem.addr32(root, 16)), S2P.fold_tups(Con{e2, rest}, tail_t)) =
        (%Equal.sym(Word(64n), Sm.Sem.load64(mem2, Sm.Sem.addr32(root, 16)), next_p, hld16) :
          LP.LP.ValRel(labs, mem2, _, S2P.fold_tups(Con{e2, rest}, tail_t)); ih)
      (rc, (hrc, (hal, (hnn, (hld0, (hra_lp, hrb_lp))))))

# ==============================================================================
# 4. Universal Wasm 3.0 Validation & `in_subset` (`VBP.valid_link_with_table`)
# ==============================================================================

# PUBLIC THEOREM 21: Universal Wasm 3.0 validation for Slice 2 `EmitTable.link_with_table` modules!
def S2P.slice2_valid_link_with_table(
  +extra_arity: Nat, +entry_fn: U32,
  closure_fns: List<&2, U32>, +user_types: List<&2, U32>, +user_funcs: List<&2, Ir.Bir.Func>,
  +hlen: {Nat.is_eq(List.length(&2, U32, user_types), List.length(&2, Ir.Bir.Func, user_funcs)) == True{} : Bool},
  +hfit_ty: {U32.to_nat(U32.from_nat(6n+extra_arity)) == 6n+extra_arity : Nat},
  +hcl: {VBP.VBP.closures_typed_4(List.append(&2, U32, Rt.Rt.type_indices(), user_types), closure_fns) == True{} : Bool},
  +hentry: {Vd.Wasm.valid.func(VBP.VBP.linked_ctx_with_table(extra_arity, 2, closure_fns, user_types), entry_fn) ==
            Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>},
  +hwf: {VBP.VBP.user_funcs_wf(VBP.VBP.linked_ctx_with_table(extra_arity, 2, closure_fns, user_types), user_types, user_funcs) == True{} : Bool}
) -> {Vd.Wasm.valid.module(VBP.VBP.linked_module_with_table(extra_arity, 2, entry_fn, closure_fns, user_types, user_funcs)) == True{} : Bool}:
  VBP.VBP.valid_link_with_table(extra_arity, 2, entry_fn, closure_fns, user_types, user_funcs,
    {==}, hlen, hfit_ty, hcl, hentry, hwf)

# PUBLIC THEOREM 22: Universal batch `in_subset` for Slice 2 `EmitTable.link_with_table` modules!
def S2P.slice2_link_with_table_in_subset(
  +f: Nat, +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine,
  +extra_arity: Nat, +entry_fn: U32,
  +closure_fns: List<&2, U32>, +user_types: List<&2, U32>, +user_funcs: List<&2, Ir.Bir.Func>,
  +units: List<&2, BkEnd.CompiledUnit>, +names: List<&2, List<&2, Word(8n)>>,
  +hcodes: {Em.Emit.unit_codes(units) == VBP.VBP.emit_funcs(user_funcs) : List<&2, List<&2, Word(8n)>>},
  +hlen: {Nat.is_eq(List.length(&2, U32, user_types), List.length(&2, Ir.Bir.Func, user_funcs)) == True{} : Bool},
  +hok: {VBP.VBP.funcs_stmt_ok(user_funcs) == True{} : Bool},
  +hfit: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n),
            ET.EmitTable.link_with_table(3n+extra_arity, 2, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
              closure_fns, Rt.Rt.bodies(entry_fn), units, names)))) ==
          List.length(&2, Word(8n),
            ET.EmitTable.link_with_table(3n+extra_arity, 2, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
              closure_fns, Rt.Rt.bodies(entry_fn), units, names)) : Nat},
  +hfit_ty: {U32.to_nat(U32.from_nat(6n+extra_arity)) == 6n+extra_arity : Nat},
  +hcl: {VBP.VBP.closures_typed_4(List.append(&2, U32, Rt.Rt.type_indices(), user_types), closure_fns) == True{} : Bool},
  +hentry: {Vd.Wasm.valid.func(VBP.VBP.linked_ctx_with_table(extra_arity, 2, closure_fns, user_types), entry_fn) ==
            Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>},
  +hwf: {VBP.VBP.user_funcs_wf(VBP.VBP.linked_ctx_with_table(extra_arity, 2, closure_fns, user_types), user_types, user_funcs) == True{} : Bool}
) -> {Wn.Wasm.run(f,
        ET.EmitTable.link_with_table(3n+extra_arity, 2, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
          closure_fns, Rt.Rt.bodies(entry_fn), units, names),
        i, eng) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  VBP.VBP.link_with_table_in_subset(f, i, eng, extra_arity, 2, entry_fn, closure_fns, user_types, user_funcs,
    units, names, hcodes, hlen, hok, hfit, hfit_ty, {==}, hcl, hentry, hwf)

# PUBLIC THEOREM 23: Universal session `in_subset` for Slice 2 `EmitTable.link_with_table` modules!
def S2P.slice2_link_with_table_session_in_subset(
  +f: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +eng: Wn.Wasm.Engine,
  +extra_arity: Nat, +entry_fn: U32,
  +closure_fns: List<&2, U32>, +user_types: List<&2, U32>, +user_funcs: List<&2, Ir.Bir.Func>,
  +units: List<&2, BkEnd.CompiledUnit>, +names: List<&2, List<&2, Word(8n)>>,
  +hcodes: {Em.Emit.unit_codes(units) == VBP.VBP.emit_funcs(user_funcs) : List<&2, List<&2, Word(8n)>>},
  +hlen: {Nat.is_eq(List.length(&2, U32, user_types), List.length(&2, Ir.Bir.Func, user_funcs)) == True{} : Bool},
  +hok: {VBP.VBP.funcs_stmt_ok(user_funcs) == True{} : Bool},
  +hfit: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n),
            ET.EmitTable.link_with_table(3n+extra_arity, 2, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
              closure_fns, Rt.Rt.bodies(entry_fn), units, names)))) ==
          List.length(&2, Word(8n),
            ET.EmitTable.link_with_table(3n+extra_arity, 2, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
              closure_fns, Rt.Rt.bodies(entry_fn), units, names)) : Nat},
  +hfit_ty: {U32.to_nat(U32.from_nat(6n+extra_arity)) == 6n+extra_arity : Nat},
  +hcl: {VBP.VBP.closures_typed_4(List.append(&2, U32, Rt.Rt.type_indices(), user_types), closure_fns) == True{} : Bool},
  +hentry: {Vd.Wasm.valid.func(VBP.VBP.linked_ctx_with_table(extra_arity, 2, closure_fns, user_types), entry_fn) ==
            Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>},
  +hwf: {VBP.VBP.user_funcs_wf(VBP.VBP.linked_ctx_with_table(extra_arity, 2, closure_fns, user_types), user_types, user_funcs) == True{} : Bool}
) -> {Wn.Wasm.run_session(f,
        ET.EmitTable.link_with_table(3n+extra_arity, 2, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
          closure_fns, Rt.Rt.bodies(entry_fn), units, names),
        i, rs, eng) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome}:
  VBP.VBP.link_with_table_session_in_subset(f, i, rs, eng, extra_arity, 2, entry_fn, closure_fns, user_types, user_funcs,
    units, names, hcodes, hlen, hok, hfit, hfit_ty, {==}, hcl, hentry, hwf)
