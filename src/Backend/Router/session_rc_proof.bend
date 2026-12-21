import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../../Session/impl.bend as Sn
import ../../Session/proof.bend as SPr
import ../../Wasm/shared/shared/syntax.bend as Sx
import ../../Wasm/shared/decode.bend as Dc
import ../../Wasm/shared/valid.bend as Vd
import ../../Wasm/shared/exec.bend as Ex
import ../../Wasm/impl.bend as Wn
import ../impl.bend as BkEnd
import ../Value/impl.bend as Vl
import ../Ir/impl.bend as Ir
import ../Ir/sem.bend as Sm
import ../Ir/proof.bend as Bp
import ../Runtime/impl.bend as Rt
import ../Runtime/proof.bend as RP
import ../WasmEmit/impl.bend as Em
import ../WasmEmit/table.bend as ET
import ../WasmEmit/proof.bend as WEP
import ../WasmEmit/sim_proof.bend as Sim
import ../WasmEmit/valid_bir_proof.bend as VBP
import ../WasmEmit/call_sim_proof.bend as CSim
import ../Lower/impl.bend as Lw
import ../Lower/rc.bend as Rc
import ../Lower/session_rc.bend as SRc

# Backend.Router.session_rc_proof
# ===============================
#
# Lean-4-checked soundness, operational semantics, and Wasm 3.0 validation
# proofs for the Option 1C unified batch-and-session Perceus-RC entry wrapper
# (`SRc.unified_entry_wrapper` and `SRc.link_unified` in
# `src/Backend/Lower/session_rc.bend`):
#
#   1. Structural well-formedness, binary decode round-trip, and AST equivalence
#      (`SRcP.unified_entry_stmt_ok`, `SRcP.unified_entry_ast_ok`,
#       `SRcP.unified_entry_decodes`, `SRcP.unified_entry_func_decodes`).
#   2. Universal Wasm 3.0 validation & `in_subset` for both batch (`Wasm.run`)
#      and session (`Wasm.run_session`) runs (`SRcP.unified_entry_wf`,
#      `SRcP.unified_entry_valid_func`, `SRcP.link_unified_valid`,
#      `SRcP.link_unified_batch_in_subset`, `SRcP.link_unified_session_in_subset`).
#   3. `CSim.exec` fuel monotonicity, `ExecTo` algebra, and page-0 slot-520
#      (`session_k`) read-after-write & heap/output frame laws.
#   4. Bir operational semantics (`CSim.exec`) of `SRc.unified_entry_body` on
#      all 3 paths:
#        - Error / OOM propagation (`res == 0` / callee `halt{1|2}`)
#        - Batch / final turn (plain byte-list `Nil`/`Con` -> `ret 0`,
#          `status = 0`, `mem[0..8]` = encoded output, `mem[520] == 0`)
#        - Interactive `Do{req, k}` turn (`mem[520] = k`, `mem[0..8]` =
#          encoded `req`, `halt{3}`, heap + `k` live for next turn)
#        - Resume turn `t >= 1` (`k(next_arg)` via `call_ref` -> `Do` or halt)
#   5. Multi-turn `k(next_arg)` session execution matching `Session.unstep` &
#      `Session.gives.turn`, Option 1C unification with `SPr.*`
#      (`Session/proof.bend`), and Wasm 3.0 multi-frame `CSim.call_sim` lift.

# ==============================================================================
# 0. Core Logic & Arithmetic Helpers
# ==============================================================================

def SRcP.ft(-G: Type, h: {False{} == True{} : Bool}) -> G:
  VBP.VBP.ft(G, h)

def SRcP.tf(-G: Type, h: {True{} == False{} : Bool}) -> G:
  VBP.VBP.ft(G, Equal.sym(Bool, True{}, False{}, h))

def SRcP.and_l(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  VBP.VBP.and_l(a, b, h)

def SRcP.and_r(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  VBP.VBP.and_r(a, b, h)

def SRcP.and_intro(a: Bool, b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) ->
  {Bool.and(a, b) == True{} : Bool}:
  VBP.VBP.and_intro(a, b, ha, hb)

def SRcP.nat_le_refl(n: Nat) -> {Nat.is_le(n, n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p: SRcP.nat_le_refl(p)

def SRcP.nat_le_zero(x: Nat) -> {Nat.is_le(0n, x) == True{} : Bool}:
  match x:
    case 0n: {==}
    case 1n+_: {==}

def SRcP.nat_le_max_l(a: Nat, b: Nat) -> {Nat.is_le(a, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n _: SRcP.nat_le_zero(Nat.max(0n, b))
    case 1n+p 0n: SRcP.nat_le_refl(p)
    case 1n+p 1n+q: SRcP.nat_le_max_l(p, q)

def SRcP.nat_le_max_r(a: Nat, b: Nat) -> {Nat.is_le(b, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case _ 0n: {==}
    case 0n 1n+q: SRcP.nat_le_refl(q)
    case 1n+p 1n+q: SRcP.nat_le_max_r(p, q)

def SRcP.nat_sub_zero(k: Nat) -> {Nat.sub(k, 0n) == k : Nat}:
  match k:
    case 0n: {==}
    case 1n+_: {==}

def SRcP.nat_max_3(ma: Nat) -> {Nat.max(3n, ma) == Nat.add(3n, Nat.sub(ma, 3n)) : Nat}:
  match ma:
    case 0n: {==}
    case 1n+0n: {==}
    case 1n+(1n+0n): {==}
    case 1n+(1n+(1n+(+k))):
      Equal.cong(Nat, Nat, x => 3n+x, k, Nat.sub(k, 0n), Equal.sym(Nat, Nat.sub(k, 0n), k, SRcP.nat_sub_zero(k)))

# ==============================================================================
# 1. Structural Well-Formedness, Decode Round-Trip & Wasm AST Equivalence
# ==============================================================================

def SRcP.unified_entry_stmt_ok(+main_fn: U32) ->
  {WEP.WEP.stmt_ok(SRc.SRc.unified_entry_body(main_fn)) == True{} : Bool}:
  {==}

def SRcP.unified_entry_ast_ok(+main_fn: U32) ->
  {CSim.CSim.ast_ok(SRc.SRc.unified_entry_body(main_fn)) == True{} : Bool}:
  {==}

# Theorem 1a: Exact Wasm 3.0 binary decode round-trip of `SRc.unified_entry_body`
# directly into `CSim.ast_stmt`.
def SRcP.unified_entry_decodes(+main_fn: U32, +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.expr(1n+List.length(&2, Word(8n), Em.Emit.stmt(SRc.SRc.unified_entry_body(main_fn))),
     List.append(&2, Word(8n), Em.Emit.stmt(SRc.SRc.unified_entry_body(main_fn)), Con{Em.Emit.b(11), rest})) ==
   Some{Dc.Wasm.Decoded{CSim.CSim.ast_stmt(SRc.SRc.unified_entry_body(main_fn)), rest}}
     : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  CSim.CSim.emit_stmt_round(SRc.SRc.unified_entry_body(main_fn), rest,
    SRcP.unified_entry_ast_ok(main_fn), SRcP.unified_entry_stmt_ok(main_fn))

def SRcP.unified_entry_func_eq(+main_fn: U32) ->
  {SRc.SRc.unified_entry_func(main_fn) == Ir.Bir.Func{2n, 18n, SRc.SRc.unified_entry_body(main_fn), 0} : Ir.Bir.Func}:
  {==}

def SRcP.unified_entry_func_decodes.of(
  +s: Ir.Bir.Stmt, +rest: List<&2, Word(8n)>,
  +hast: {CSim.CSim.ast_ok(s) == True{} : Bool},
  +hok: {WEP.WEP.stmt_ok(s) == True{} : Bool},
  +hfit: {U32.to_nat(Em.Emit.len(Word(8n), WEP.WEP.func_inner_bytes(18n, s))) ==
          List.length(&2, Word(8n), WEP.WEP.func_inner_bytes(18n, s)) : Nat}
) -> {Dc.Wasm.decode.code(2n+List.length(&2, Word(8n), Em.Emit.stmt(s)),
        List.append(&2, Word(8n), Em.Emit.func_body(Ir.Bir.Func{2n, 18n, s, 0}), rest)) ==
      Some{Dc.Wasm.Decoded{
        Dc.Wasm.Code{WEP.WEP.spec_locals(18n),
          Sim.Sim.cat(Sx.Wasm.Instr, CSim.CSim.ast_stmt(s),
            [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}])},
        rest}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  CSim.CSim.emit_func_body_round(2n, 18n, s, 0, rest, hast, hok, hfit)

# Theorem 1b: Exact Wasm 3.0 function-body decode round-trip of `SRc.unified_entry_func`.
def SRcP.unified_entry_func_decodes(
  +main_fn: U32, +rest: List<&2, Word(8n)>,
  +hfit: {U32.to_nat(Em.Emit.len(Word(8n), WEP.WEP.func_inner_bytes(18n, SRc.SRc.unified_entry_body(main_fn)))) ==
          List.length(&2, Word(8n), WEP.WEP.func_inner_bytes(18n, SRc.SRc.unified_entry_body(main_fn))) : Nat}
) -> {Dc.Wasm.decode.code(2n+List.length(&2, Word(8n), Em.Emit.stmt(SRc.SRc.unified_entry_body(main_fn))),
        List.append(&2, Word(8n), Em.Emit.func_body(SRc.SRc.unified_entry_func(main_fn)), rest)) ==
      Some{Dc.Wasm.Decoded{
        Dc.Wasm.Code{WEP.WEP.spec_locals(18n),
          Sim.Sim.cat(Sx.Wasm.Instr, CSim.CSim.ast_stmt(SRc.SRc.unified_entry_body(main_fn)),
            [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}])},
        rest}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  %Equal.sym(Ir.Bir.Func, SRc.SRc.unified_entry_func(main_fn), Ir.Bir.Func{2n, 18n, SRc.SRc.unified_entry_body(main_fn), 0},
    SRcP.unified_entry_func_eq(main_fn)) :
    {Dc.Wasm.decode.code(2n+List.length(&2, Word(8n), Em.Emit.stmt(SRc.SRc.unified_entry_body(main_fn))),
       List.append(&2, Word(8n), Em.Emit.func_body(_), rest)) ==
     Some{Dc.Wasm.Decoded{
       Dc.Wasm.Code{WEP.WEP.spec_locals(18n),
         Sim.Sim.cat(Sx.Wasm.Instr, CSim.CSim.ast_stmt(SRc.SRc.unified_entry_body(main_fn)),
           [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}])},
       rest}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
  SRcP.unified_entry_func_decodes.of(SRc.SRc.unified_entry_body(main_fn), rest,
    SRcP.unified_entry_ast_ok(main_fn), SRcP.unified_entry_stmt_ok(main_fn), hfit)

# ==============================================================================
# 2. Universal Wasm 3.0 Validation & `in_subset` (Batch & Session)
# ==============================================================================

def SRcP.valid_func_ctx_func.of(c: Vd.Wasm.Ctx, rt: List<&2, Sx.Wasm.Valtype>, m: Maybe<&2, U32>) ->
  {Vd.Wasm.valid.func.of(Vd.Wasm.Ctx.func(c, rt), m) == Vd.Wasm.valid.func.of(c, m) : Maybe<&2, Sx.Wasm.Functype>}:
  match c m:
    case Vd.Wasm.Ctx{_, _, _, _, _, _, _, _, _, _, _, _} None{}: {==}
    case Vd.Wasm.Ctx{_, _, _, _, _, _, _, _, _, _, _, _} Some{_}: {==}

def SRcP.valid_func_ctx_func(c: Vd.Wasm.Ctx, +rt: List<&2, Sx.Wasm.Valtype>, +x: U32) ->
  {Vd.Wasm.valid.func(Vd.Wasm.Ctx.func(c, rt), x) == Vd.Wasm.valid.func(c, x) : Maybe<&2, Sx.Wasm.Functype>}:
  match c:
    case Vd.Wasm.Ctx{+t, +cn, +fs, +tb, +ms, +gs, +tg, +el, +dt, +rf, +lb, +r0}:
      SRcP.valid_func_ctx_func.of(Vd.Wasm.Ctx{t, cn, fs, tb, ms, gs, tg, el, dt, rf, lb, r0}, rt, Vd.Wasm.at(U32, fs, x))

def SRcP.entry_locs() -> List<&2, Vd.Wasm.Local>:
  VBP.VBP.func_locs(Ir.Bir.Func{2n, 18n, Ir.Bir.Stmt.nop{}, 0})

def SRcP.entry_locs_eq(+main_fn: U32) ->
  {VBP.VBP.func_locs(SRc.SRc.unified_entry_func(main_fn)) == SRcP.entry_locs() : List<&2, Vd.Wasm.Local>}:
  {==}

def SRcP.stmt_wf_seq(
  +a: Ir.Bir.Stmt, +b: Ir.Bir.Stmt, +c: Vd.Wasm.Ctx, +locs: List<&2, Vd.Wasm.Local>,
  +ha: {VBP.VBP.stmt_wf.go(a, None{}, c, locs) == True{} : Bool},
  +hb: {VBP.VBP.stmt_wf.go(b, None{}, c, locs) == True{} : Bool}
) -> {VBP.VBP.stmt_wf.go(Ir.Bir.Stmt.seq{a, b}, None{}, c, locs) == True{} : Bool}:
  SRcP.and_intro(VBP.VBP.stmt_wf.go(a, None{}, c, locs), VBP.VBP.stmt_wf.go(b, None{}, c, locs), ha, hb)

def SRcP.stmt_wf_if(
  +cond: Ir.Bir.Expr, +yes: Ir.Bir.Stmt, +no: Ir.Bir.Stmt, +c: Vd.Wasm.Ctx, +locs: List<&2, Vd.Wasm.Local>,
  +hc: {VBP.VBP.expr_wf(locs, cond) == True{} : Bool},
  +hy: {VBP.VBP.stmt_wf.go(yes, None{}, Vd.Wasm.Ctx.label(c, []), locs) == True{} : Bool},
  +hn: {VBP.VBP.stmt_wf.go(no, None{}, Vd.Wasm.Ctx.label(c, []), locs) == True{} : Bool}
) -> {VBP.VBP.stmt_wf.go(Ir.Bir.Stmt.if{cond, yes, no}, None{}, c, locs) == True{} : Bool}:
  SRcP.and_intro(VBP.VBP.expr_wf(locs, cond),
    VBP.VBP.stmt_wf.go(yes, None{}, Vd.Wasm.Ctx.label(c, []), locs) &&
    VBP.VBP.stmt_wf.go(no, None{}, Vd.Wasm.Ctx.label(c, []), locs),
    hc,
    SRcP.and_intro(
      VBP.VBP.stmt_wf.go(yes, None{}, Vd.Wasm.Ctx.label(c, []), locs),
      VBP.VBP.stmt_wf.go(no, None{}, Vd.Wasm.Ctx.label(c, []), locs), hy, hn))

def SRcP.linked_ctx_rt_alloc_ok(+ea: Nat, +mp: U32, +ch: U32, +ct: List<&2, U32>, +ts: List<&2, U32>) ->
  {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(VBP.VBP.linked_ctx_with_table(ea, mp, Con{ch, ct}, ts), Em.Emit.fn.rt_alloc()), 1n) == True{} : Bool}:
  {==}

def SRcP.linked_ctx_rt_dec_ok(+ea: Nat, +mp: U32, +ch: U32, +ct: List<&2, U32>, +ts: List<&2, U32>) ->
  {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(VBP.VBP.linked_ctx_with_table(ea, mp, Con{ch, ct}, ts), Em.Emit.fn.rt_dec()), 1n) == True{} : Bool}:
  {==}

def SRcP.fn_ty_lift_label(+c: Vd.Wasm.Ctx, +f: U32, +ar: Nat,
  h: {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(c, f), ar) == True{} : Bool}
) -> {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(Vd.Wasm.Ctx.label(c, []), f), ar) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.valid.func(Vd.Wasm.Ctx.label(c, []), f), Vd.Wasm.valid.func(c, f),
    VBP.VBP.valid_func_ctx_label(c, [], f)) :
    {VBP.VBP.is_ft_i64(_, ar) == True{} : Bool}
  h

def SRcP.fn_ty_lift_func(+c: Vd.Wasm.Ctx, +f: U32, +ar: Nat,
  h: {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(c, f), ar) == True{} : Bool}
) -> {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(Vd.Wasm.Ctx.func(c, [VBP.VBP.i64()]), f), ar) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.valid.func(Vd.Wasm.Ctx.func(c, [VBP.VBP.i64()]), f), Vd.Wasm.valid.func(c, f),
    SRcP.valid_func_ctx_func(c, [VBP.VBP.i64()], f)) :
    {VBP.VBP.is_ft_i64(_, ar) == True{} : Bool}
  h

# Compositional per-substatement `VBP.stmt_wf.go` lemmas (opaque `c`, low Lean 4 fuel each)
def SRcP.wf_init_word_dag(+c: Vd.Wasm.Ctx) ->
  {VBP.VBP.stmt_wf.go(Rc.Rc.emit_init_word_dag(11n), None{}, c, SRcP.entry_locs()) == True{} : Bool}:
  {==}

def SRcP.decode_bytes_fast_loop() -> Ir.Bir.Stmt:
  Ir.Bir.do([
    Ir.Bir.Stmt.set{2n, Ir.Bir.Expr.const64{Lw.Lower.w64(328)}},
    Ir.Bir.Stmt.set{11n, Ir.Bir.Expr.get{1n}},
    Ir.Bir.Stmt.while{
      Ir.Bir.Expr.get{11n},
      Ir.Bir.do([
        Ir.Bir.Stmt.set{11n, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{11n}, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}}},
        Ir.Bir.do([
          Ir.Bir.Stmt.set{14n, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{0n}, Ir.Bir.Expr.get{11n}}},
          Ir.Bir.Stmt.set{15n, Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
            Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{14n}, Ir.Bir.Expr.const64{Lw.Lower.w64(2)}},
            Ir.Bir.Expr.const64{Lw.Lower.w64(2)}}},
          Ir.Bir.Stmt.set{12n, Ir.Bir.Expr.op{Ir.Bir.Op.and{},
            Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{},
              Ir.Bir.Expr.load32{Ir.Bir.Expr.get{15n}, 0},
              Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
                Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{14n}, Ir.Bir.Expr.const64{Lw.Lower.w64(3)}},
                Ir.Bir.Expr.const64{Lw.Lower.w64(3)}}},
            Ir.Bir.Expr.const64{Lw.Lower.w64(255)}}}
        ]),
        Ir.Bir.Stmt.set{13n, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
          Ir.Bir.Expr.const64{Lw.Lower.w64(32768)},
          Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{12n}, Ir.Bir.Expr.const64{Lw.Lower.w64(7)}}}},
        Lw.Lower.emit_alloc_tup(Ir.Bir.Expr.get{2n}, Lw.Lower.imm_lab(Lw.Lower.lab.unit()), 14n),
        Lw.Lower.emit_alloc_tup(Ir.Bir.Expr.get{13n}, Ir.Bir.Expr.get{14n}, 15n),
        Lw.Lower.emit_alloc_tup(Lw.Lower.imm_lab(Lw.Lower.lab.con()), Ir.Bir.Expr.get{15n}, 2n)
      ])
    }
  ])

def SRcP.decode_bytes_fast_eq() ->
  {Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 11n) ==
   Ir.Bir.Stmt.seq{Rc.Rc.emit_init_word_dag(11n), SRcP.decode_bytes_fast_loop()} : Ir.Bir.Stmt}:
  {==}

def SRcP.wf_decode_bytes_fast_loop(
  +c: Vd.Wasm.Ctx,
  +halloc: {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(Vd.Wasm.Ctx.label(Vd.Wasm.Ctx.label(c, []), []), Em.Emit.fn.rt_alloc()), 1n) == True{} : Bool}
) -> {VBP.VBP.stmt_wf.go(SRcP.decode_bytes_fast_loop(), None{}, c, SRcP.entry_locs()) == True{} : Bool}:
  +cl2 = Vd.Wasm.Ctx.label(Vd.Wasm.Ctx.label(c, []), [])
  %Equal.sym(Bool, VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(cl2, Em.Emit.fn.rt_alloc()), 1n), True{}, halloc) :
    {True{} && (True{} && (True{} && (True{} && (True{} && (True{} &&
      (((_ && True{}) && True{}) && (((_ && True{}) && True{}) && ((_ && True{}) && True{})))))))) == True{} : Bool}
  {==}

def SRcP.wf_decode_bytes_fast(
  +c: Vd.Wasm.Ctx,
  +halloc: {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(Vd.Wasm.Ctx.label(Vd.Wasm.Ctx.label(c, []), []), Em.Emit.fn.rt_alloc()), 1n) == True{} : Bool}
) -> {VBP.VBP.stmt_wf.go(Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 11n), None{}, c, SRcP.entry_locs()) == True{} : Bool}:
  %Equal.sym(Ir.Bir.Stmt, Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 11n),
    Ir.Bir.Stmt.seq{Rc.Rc.emit_init_word_dag(11n), SRcP.decode_bytes_fast_loop()},
    SRcP.decode_bytes_fast_eq()) :
    {VBP.VBP.stmt_wf.go(_, None{}, c, SRcP.entry_locs()) == True{} : Bool}
  SRcP.stmt_wf_seq(
    Rc.Rc.emit_init_word_dag(11n), SRcP.decode_bytes_fast_loop(),
    c, SRcP.entry_locs(), SRcP.wf_init_word_dag(c), SRcP.wf_decode_bytes_fast_loop(c, halloc))

def SRcP.wf_encode_bytes_4(
  +c: Vd.Wasm.Ctx,
  +halloc: {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(Vd.Wasm.Ctx.label(c, []), Em.Emit.fn.rt_alloc()), 1n) == True{} : Bool}
) -> {VBP.VBP.stmt_wf.go(Rc.Rc.emit_encode_bytes_fast(4n, 9n, 10n, 11n), None{}, c, SRcP.entry_locs()) == True{} : Bool}:
  %Equal.sym(Bool, VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(Vd.Wasm.Ctx.label(c, []), Em.Emit.fn.rt_alloc()), 1n), True{}, halloc) :
    {True{} && ((True{} && (True{} && (True{} && ((True{} && (_ && True{})) && True{})))) && True{}) == True{} : Bool}
  {==}

def SRcP.wf_encode_bytes_7(
  +c: Vd.Wasm.Ctx,
  +halloc: {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(Vd.Wasm.Ctx.label(c, []), Em.Emit.fn.rt_alloc()), 1n) == True{} : Bool}
) -> {VBP.VBP.stmt_wf.go(Rc.Rc.emit_encode_bytes_fast(7n, 9n, 10n, 11n), None{}, c, SRcP.entry_locs()) == True{} : Bool}:
  %Equal.sym(Bool, VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(Vd.Wasm.Ctx.label(c, []), Em.Emit.fn.rt_alloc()), 1n), True{}, halloc) :
    {True{} && ((True{} && (True{} && (True{} && ((True{} && (_ && True{})) && True{})))) && True{}) == True{} : Bool}
  {==}

def SRcP.wf_handle_bytes(
  +c: Vd.Wasm.Ctx,
  +halloc: {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(Vd.Wasm.Ctx.label(c, []), Em.Emit.fn.rt_alloc()), 1n) == True{} : Bool},
  +hdec: {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(c, Em.Emit.fn.rt_dec()), 1n) == True{} : Bool}
) -> {VBP.VBP.stmt_wf.go(SRc.SRc.handle_bytes_stmt(), None{}, c, SRcP.entry_locs()) == True{} : Bool}:
  +hd: {VBP.VBP.stmt_wf.go(Rc.Rc.emit_dec(4n, 11n), None{}, c, SRcP.entry_locs()) == True{} : Bool} =
    (%Equal.sym(Bool, VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(c, Em.Emit.fn.rt_dec()), 1n), True{}, hdec) :
       {True{} && (_ && True{}) == True{} : Bool}; {==})
  SRcP.stmt_wf_seq(
    Ir.Bir.Stmt.store64{SRc.SRc.slot_addr(), SRc.SRc.slot_off(), Ir.Bir.Expr.const64{Word.zero(64n)}},
    Ir.Bir.do([Rc.Rc.emit_encode_bytes_fast(4n, 9n, 10n, 11n), Rc.Rc.emit_dec(4n, 11n), Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}]),
    c, SRcP.entry_locs(), {==},
    SRcP.stmt_wf_seq(
      Rc.Rc.emit_encode_bytes_fast(4n, 9n, 10n, 11n),
      Ir.Bir.do([Rc.Rc.emit_dec(4n, 11n), Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}]),
      c, SRcP.entry_locs(), SRcP.wf_encode_bytes_4(c, halloc),
      SRcP.stmt_wf_seq(Rc.Rc.emit_dec(4n, 11n), Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
        c, SRcP.entry_locs(), hd, {==})))

def SRcP.wf_handle_do.prefix(
  +c: Vd.Wasm.Ctx, +s_tail: Ir.Bir.Stmt,
  +htail: {VBP.VBP.stmt_wf.go(s_tail, None{}, c, SRcP.entry_locs()) == True{} : Bool}
) -> {VBP.VBP.stmt_wf.go(
        Ir.Bir.do([
          Ir.Bir.Stmt.set{6n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{4n}, 16}},
          Lw.Lower.emit_check_tup(6n),
          Ir.Bir.Stmt.set{7n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 8}},
          Ir.Bir.Stmt.set{6n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 16}},
          Lw.Lower.emit_check_tup(6n),
          Ir.Bir.Stmt.set{8n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 8}},
          Lw.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 16}, Lw.Lower.imm_lab(Lw.Lower.lab.unit())),
          SRc.SRc.emit_check_closure(8n),
          Ir.Bir.Stmt.store64{SRc.SRc.slot_addr(), SRc.SRc.slot_off(), Ir.Bir.Expr.get{8n}},
          s_tail
        ]), None{}, c, SRcP.entry_locs()) == True{} : Bool}:
  %Equal.sym(Bool, VBP.VBP.stmt_wf.go(s_tail, None{}, c, SRcP.entry_locs()), True{}, htail) :
    {True{} && (True{} && (True{} && (True{} && (True{} && (True{} && (True{} && (True{} && (True{} && _)))))))) == True{} : Bool}
  {==}

def SRcP.wf_handle_do(
  +c: Vd.Wasm.Ctx,
  +halloc: {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(Vd.Wasm.Ctx.label(c, []), Em.Emit.fn.rt_alloc()), 1n) == True{} : Bool},
  +hdec: {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(c, Em.Emit.fn.rt_dec()), 1n) == True{} : Bool}
) -> {VBP.VBP.stmt_wf.go(SRc.SRc.handle_do_stmt(), None{}, c, SRcP.entry_locs()) == True{} : Bool}:
  +hd: {VBP.VBP.stmt_wf.go(Rc.Rc.emit_dec(7n, 11n), None{}, c, SRcP.entry_locs()) == True{} : Bool} =
    (%Equal.sym(Bool, VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(c, Em.Emit.fn.rt_dec()), 1n), True{}, hdec) :
       {True{} && (_ && True{}) == True{} : Bool}; {==})
  +htail = SRcP.stmt_wf_seq(
    Rc.Rc.emit_encode_bytes_fast(7n, 9n, 10n, 11n),
    Ir.Bir.do([Rc.Rc.emit_dec(7n, 11n), Ir.Bir.Stmt.halt{3}]),
    c, SRcP.entry_locs(), SRcP.wf_encode_bytes_7(c, halloc),
    SRcP.stmt_wf_seq(Rc.Rc.emit_dec(7n, 11n), Ir.Bir.Stmt.halt{3}, c, SRcP.entry_locs(), hd, {==}))
  SRcP.wf_handle_do.prefix(c,
    Ir.Bir.do([Rc.Rc.emit_encode_bytes_fast(7n, 9n, 10n, 11n), Rc.Rc.emit_dec(7n, 11n), Ir.Bir.Stmt.halt{3}]),
    htail)

def SRcP.wf_inspect_res(
  +c: Vd.Wasm.Ctx,
  +halloc: {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(Vd.Wasm.Ctx.label(Vd.Wasm.Ctx.label(c, []), []), Em.Emit.fn.rt_alloc()), 1n) == True{} : Bool},
  +hdec: {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(Vd.Wasm.Ctx.label(c, []), Em.Emit.fn.rt_dec()), 1n) == True{} : Bool}
) -> {VBP.VBP.stmt_wf.go(SRc.SRc.inspect_res_stmt(), None{}, c, SRcP.entry_locs()) == True{} : Bool}:
  +cl = Vd.Wasm.Ctx.label(c, [])
  SRcP.stmt_wf_seq(
    Lw.Lower.emit_check_tup(4n),
    Ir.Bir.do([
      Ir.Bir.Stmt.set{5n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{4n}, 8}},
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{5n}, Lw.Lower.imm_lab(Lw.Lower.lab.do())},
        SRc.SRc.handle_do_stmt(), SRc.SRc.handle_bytes_stmt()}
    ]), c, SRcP.entry_locs(), {==},
    SRcP.stmt_wf_seq(
      Ir.Bir.Stmt.set{5n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{4n}, 8}},
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{5n}, Lw.Lower.imm_lab(Lw.Lower.lab.do())},
        SRc.SRc.handle_do_stmt(), SRc.SRc.handle_bytes_stmt()},
      c, SRcP.entry_locs(), {==},
      SRcP.stmt_wf_if(
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{5n}, Lw.Lower.imm_lab(Lw.Lower.lab.do())},
        SRc.SRc.handle_do_stmt(), SRc.SRc.handle_bytes_stmt(), c, SRcP.entry_locs(), {==},
        SRcP.wf_handle_do(cl, halloc, hdec), SRcP.wf_handle_bytes(cl, halloc, hdec))))

def SRcP.wf_dispatch(
  +extra_arity: Nat, +min_pages: U32, +ch: U32, +ct: List<&2, U32>,
  +user_types: List<&2, U32>, +main_fn: U32,
  +hmain_ty: {VBP.VBP.is_ft_i64(
    Vd.Wasm.valid.func(VBP.VBP.linked_ctx_with_table(extra_arity, min_pages, Con{ch, ct}, user_types), main_fn), 1n) == True{} : Bool}
) -> {VBP.VBP.stmt_wf.go(
        SRc.SRc.dispatch_stmt(main_fn), None{},
        Vd.Wasm.Ctx.func(VBP.VBP.linked_ctx_with_table(extra_arity, min_pages, Con{ch, ct}, user_types), [VBP.VBP.i64()]),
        SRcP.entry_locs()) == True{} : Bool}:
  +c0 = VBP.VBP.linked_ctx_with_table(extra_arity, min_pages, Con{ch, ct}, user_types)
  +cf = Vd.Wasm.Ctx.func(c0, [VBP.VBP.i64()])
  +c1 = Vd.Wasm.Ctx.label(cf, [])
  +hm1 = SRcP.fn_ty_lift_label(cf, main_fn, 1n, SRcP.fn_ty_lift_func(c0, main_fn, 1n, hmain_ty))
  +hsame = VBP.VBP.is_same_4_4(extra_arity)
  %Equal.sym(Bool, VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(c1, main_fn), 1n), True{}, hm1) :
    {True{} && ((True{} && (_ && True{})) && (True{} && (True{} && (True{} && (True{} && (True{} &&
      (True{} && (True{} && (True{} && (Vd.Wasm.valid.is_same(Vd.Wasm.valid.canon(VBP.VBP.linked_types(extra_arity), VBP.VBP.linked_types(extra_arity), [], 0), 4, 4) &&
      (True{} && True{})))) && True{})) && True{})) && (True{} && True{})))) == True{} : Bool}
  %Equal.sym(Bool, Vd.Wasm.valid.is_same(Vd.Wasm.valid.canon(VBP.VBP.linked_types(extra_arity), VBP.VBP.linked_types(extra_arity), [], 0), 4, 4), True{}, hsame) :
    {True{} && ((True{} && (True{} && True{})) && (True{} && (True{} && (True{} && (True{} && (True{} &&
      (True{} && (True{} && (True{} && (_ && (True{} && True{})))) && True{})) && True{})) && (True{} && True{})))) == True{} : Bool}
  {==}

def SRcP.unified_entry_body_eq(+main_fn: U32) ->
  {SRc.SRc.unified_entry_body(main_fn) ==
   Ir.Bir.do([
     Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 11n),
     Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.load64{SRc.SRc.slot_addr(), SRc.SRc.slot_off()}},
     SRc.SRc.dispatch_stmt(main_fn),
     Ir.Bir.Stmt.if{
       Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{4n}},
       Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
       SRc.SRc.inspect_res_stmt()},
     Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
   ]) : Ir.Bir.Stmt}:
  {==}

def SRcP.unified_entry_wf.body(
  +cf: Vd.Wasm.Ctx, +s_dec: Ir.Bir.Stmt, +s_disp: Ir.Bir.Stmt, +s_insp: Ir.Bir.Stmt,
  +hdec: {VBP.VBP.stmt_wf.go(s_dec, None{}, cf, SRcP.entry_locs()) == True{} : Bool},
  +hdisp: {VBP.VBP.stmt_wf.go(s_disp, None{}, cf, SRcP.entry_locs()) == True{} : Bool},
  +hinsp: {VBP.VBP.stmt_wf.go(s_insp, None{}, Vd.Wasm.Ctx.label(cf, []), SRcP.entry_locs()) == True{} : Bool}
) -> {VBP.VBP.stmt_wf(cf, SRcP.entry_locs(),
        Ir.Bir.do([
          s_dec,
          Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.load64{SRc.SRc.slot_addr(), SRc.SRc.slot_off()}},
          s_disp,
          Ir.Bir.Stmt.if{
            Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{4n}},
            Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
            s_insp},
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
        ])) == True{} : Bool}:
  %Equal.sym(Bool, VBP.VBP.stmt_wf.go(s_dec, None{}, cf, SRcP.entry_locs()), True{}, hdec) :
    {_ && (True{} && (VBP.VBP.stmt_wf.go(s_disp, None{}, cf, SRcP.entry_locs()) &&
      ((True{} && (True{} && VBP.VBP.stmt_wf.go(s_insp, None{}, Vd.Wasm.Ctx.label(cf, []), SRcP.entry_locs()))) &&
       True{}))) == True{} : Bool}
  %Equal.sym(Bool, VBP.VBP.stmt_wf.go(s_disp, None{}, cf, SRcP.entry_locs()), True{}, hdisp) :
    {True{} && (True{} && (_ &&
      ((True{} && (True{} && VBP.VBP.stmt_wf.go(s_insp, None{}, Vd.Wasm.Ctx.label(cf, []), SRcP.entry_locs()))) &&
       True{}))) == True{} : Bool}
  %Equal.sym(Bool, VBP.VBP.stmt_wf.go(s_insp, None{}, Vd.Wasm.Ctx.label(cf, []), SRcP.entry_locs()), True{}, hinsp) :
    {True{} && (True{} && (True{} && ((True{} && (True{} && _)) && True{}))) == True{} : Bool}
  {==}

# Helper proving `VBP.stmt_wf` for `SRc.unified_entry_body(main_fn)` in any
# linked context with table 0 `(ref null 4)` (purely compositional).
def SRcP.unified_entry_wf.cons(
  +extra_arity: Nat, +min_pages: U32, +ch: U32, +ct: List<&2, U32>,
  +user_types: List<&2, U32>, +main_fn: U32,
  +hmain_ty: {VBP.VBP.is_ft_i64(
    Vd.Wasm.valid.func(VBP.VBP.linked_ctx_with_table(extra_arity, min_pages, Con{ch, ct}, user_types), main_fn), 1n) == True{} : Bool}
) -> {VBP.VBP.stmt_wf(
        Vd.Wasm.Ctx.func(VBP.VBP.linked_ctx_with_table(extra_arity, min_pages, Con{ch, ct}, user_types), [VBP.VBP.i64()]),
        VBP.VBP.func_locs(SRc.SRc.unified_entry_func(main_fn)),
        SRc.SRc.unified_entry_body(main_fn)) == True{} : Bool}:
  +c0 = VBP.VBP.linked_ctx_with_table(extra_arity, min_pages, Con{ch, ct}, user_types)
  +cf = Vd.Wasm.Ctx.func(c0, [VBP.VBP.i64()])
  +c1 = Vd.Wasm.Ctx.label(cf, [])
  +c2 = Vd.Wasm.Ctx.label(c1, [])
  +ha0 = SRcP.fn_ty_lift_func(c0, Em.Emit.fn.rt_alloc(), 1n, SRcP.linked_ctx_rt_alloc_ok(extra_arity, min_pages, ch, ct, user_types))
  +ha1 = SRcP.fn_ty_lift_label(cf, Em.Emit.fn.rt_alloc(), 1n, ha0)
  +ha2 = SRcP.fn_ty_lift_label(c1, Em.Emit.fn.rt_alloc(), 1n, ha1)
  +ha3 = SRcP.fn_ty_lift_label(c2, Em.Emit.fn.rt_alloc(), 1n, ha2)
  +hd0 = SRcP.fn_ty_lift_func(c0, Em.Emit.fn.rt_dec(), 1n, SRcP.linked_ctx_rt_dec_ok(extra_arity, min_pages, ch, ct, user_types))
  +hd1 = SRcP.fn_ty_lift_label(cf, Em.Emit.fn.rt_dec(), 1n, hd0)
  +hd2 = SRcP.fn_ty_lift_label(c1, Em.Emit.fn.rt_dec(), 1n, hd1)
  %Equal.sym(List<&2, Vd.Wasm.Local>, VBP.VBP.func_locs(SRc.SRc.unified_entry_func(main_fn)), SRcP.entry_locs(), SRcP.entry_locs_eq(main_fn)) :
    {VBP.VBP.stmt_wf(cf, _, SRc.SRc.unified_entry_body(main_fn)) == True{} : Bool}
  %Equal.sym(Ir.Bir.Stmt, SRc.SRc.unified_entry_body(main_fn),
    Ir.Bir.do([
      Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 11n),
      Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.load64{SRc.SRc.slot_addr(), SRc.SRc.slot_off()}},
      SRc.SRc.dispatch_stmt(main_fn),
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{4n}},
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
        SRc.SRc.inspect_res_stmt()},
      Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
    ]), SRcP.unified_entry_body_eq(main_fn)) :
    {VBP.VBP.stmt_wf(cf, SRcP.entry_locs(), _) == True{} : Bool}
  SRcP.unified_entry_wf.body(cf,
    Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 11n),
    SRc.SRc.dispatch_stmt(main_fn),
    SRc.SRc.inspect_res_stmt(),
    SRcP.wf_decode_bytes_fast(cf, ha2),
    SRcP.wf_dispatch(extra_arity, min_pages, ch, ct, user_types, main_fn, hmain_ty),
    SRcP.wf_inspect_res(c1, ha3, hd2))

def SRcP.ensure_table_cons(table_fns: List<&2, U32>) ->
  Sigma<U32, ch => Sigma<List<&2, U32>, ct => {SRc.SRc.ensure_table(table_fns) == Con{ch, ct} : List<&2, U32>}>>:
  match table_fns:
    case Nil{}: Tuple{Em.Emit.fn.rt_hash64(), Tuple{[], {==}}}
    case Con{ch, ct}: Tuple{ch, Tuple{ct, {==}}}

def SRcP.unified_entry_wf.of(
  +extra_arity: Nat, +min_pages: U32, +table_fns: List<&2, U32>,
  +user_types: List<&2, U32>, +main_fn: U32,
  +hmain_ty: {VBP.VBP.is_ft_i64(
    Vd.Wasm.valid.func(VBP.VBP.linked_ctx_with_table(extra_arity, min_pages, SRc.SRc.ensure_table(table_fns), user_types), main_fn), 1n) == True{} : Bool},
  hc: Sigma<U32, ch => Sigma<List<&2, U32>, ct => {SRc.SRc.ensure_table(table_fns) == Con{ch, ct} : List<&2, U32>}>>
) -> {VBP.VBP.stmt_wf(
        Vd.Wasm.Ctx.func(VBP.VBP.linked_ctx_with_table(extra_arity, min_pages, SRc.SRc.ensure_table(table_fns), user_types), [VBP.VBP.i64()]),
        VBP.VBP.func_locs(SRc.SRc.unified_entry_func(main_fn)),
        SRc.SRc.unified_entry_body(main_fn)) == True{} : Bool}:
  match hc:
    case Tuple{+ch, Tuple{+ct, +eq}}:
      +hm2: {VBP.VBP.is_ft_i64(
               Vd.Wasm.valid.func(VBP.VBP.linked_ctx_with_table(extra_arity, min_pages, Con{ch, ct}, user_types), main_fn), 1n) == True{} : Bool} =
        (%eq : {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(VBP.VBP.linked_ctx_with_table(extra_arity, min_pages, _, user_types), main_fn), 1n) == True{} : Bool};
         hmain_ty)
      %Equal.sym(List<&2, U32>, SRc.SRc.ensure_table(table_fns), Con{ch, ct}, eq) :
        {VBP.VBP.stmt_wf(
           Vd.Wasm.Ctx.func(VBP.VBP.linked_ctx_with_table(extra_arity, min_pages, _, user_types), [VBP.VBP.i64()]),
           VBP.VBP.func_locs(SRc.SRc.unified_entry_func(main_fn)),
           SRc.SRc.unified_entry_body(main_fn)) == True{} : Bool}
      SRcP.unified_entry_wf.cons(extra_arity, min_pages, ch, ct, user_types, main_fn, hm2)

# Theorem 2a: Universal `VBP.stmt_wf` for `SRc.unified_entry_body(main_fn)` under
# `SRc.ensure_table(table_fns)` (works for BOTH empty batch & non-empty session tables!).
def SRcP.unified_entry_wf(
  +extra_arity: Nat, +min_pages: U32, +table_fns: List<&2, U32>,
  +user_types: List<&2, U32>, +main_fn: U32,
  +hmain_ty: {VBP.VBP.is_ft_i64(
    Vd.Wasm.valid.func(VBP.VBP.linked_ctx_with_table(extra_arity, min_pages, SRc.SRc.ensure_table(table_fns), user_types), main_fn), 1n) == True{} : Bool}
) -> {VBP.VBP.stmt_wf(
        Vd.Wasm.Ctx.func(VBP.VBP.linked_ctx_with_table(extra_arity, min_pages, SRc.SRc.ensure_table(table_fns), user_types), [VBP.VBP.i64()]),
        VBP.VBP.func_locs(SRc.SRc.unified_entry_func(main_fn)),
        SRc.SRc.unified_entry_body(main_fn)) == True{} : Bool}:
  SRcP.unified_entry_wf.of(extra_arity, min_pages, table_fns, user_types, main_fn, hmain_ty, SRcP.ensure_table_cons(table_fns))

def SRcP.linked_ctx_bir_ctx(+extra_arity: Nat, +min_pages: U32, table_fns: List<&2, U32>, +user_types: List<&2, U32>) ->
  {VBP.VBP.is_bir_ctx(Vd.Wasm.Ctx.func(VBP.VBP.linked_ctx_with_table(extra_arity, min_pages, SRc.SRc.ensure_table(table_fns), user_types), [VBP.VBP.i64()])) == True{} : Bool}:
  match table_fns:
    case Nil{}: {==}
    case Con{_, _}: {==}

def SRcP.linked_ctx_ft4(+extra_arity: Nat, +min_pages: U32, table_fns: List<&2, U32>, +user_types: List<&2, U32>) ->
  {Vd.Wasm.valid.functype(VBP.VBP.linked_ctx_with_table(extra_arity, min_pages, SRc.SRc.ensure_table(table_fns), user_types), 4) ==
   Some{Sx.Wasm.Functype{[VBP.VBP.i64(), VBP.VBP.i64()], [VBP.VBP.i64()]}} : Maybe<&2, Sx.Wasm.Functype>}:
  match table_fns:
    case Nil{}: {==}
    case Con{_, _}: {==}

def SRcP.linked_ctx_is_ft4(+extra_arity: Nat, +min_pages: U32, table_fns: List<&2, U32>, +user_types: List<&2, U32>) ->
  {VBP.VBP.is_ft_i64(Vd.Wasm.valid.functype(VBP.VBP.linked_ctx_with_table(extra_arity, min_pages, SRc.SRc.ensure_table(table_fns), user_types), 4), 2n) == True{} : Bool}:
  match table_fns:
    case Nil{}: {==}
    case Con{_, _}: {==}

# Theorem 2b: Universal `VBP.valid_func` for `SRc.unified_entry_func(main_fn)`!
def SRcP.unified_entry_valid_func(
  +extra_arity: Nat, +min_pages: U32, +table_fns: List<&2, U32>,
  +user_types: List<&2, U32>, +main_fn: U32,
  +hmain_ty: {VBP.VBP.is_ft_i64(
    Vd.Wasm.valid.func(VBP.VBP.linked_ctx_with_table(extra_arity, min_pages, SRc.SRc.ensure_table(table_fns), user_types), main_fn), 1n) == True{} : Bool}
) -> {Vd.Wasm.valid.is_func.of(
        VBP.VBP.linked_ctx_with_table(extra_arity, min_pages, SRc.SRc.ensure_table(table_fns), user_types),
        Vd.Wasm.valid.functype(VBP.VBP.linked_ctx_with_table(extra_arity, min_pages, SRc.SRc.ensure_table(table_fns), user_types), 4),
        WEP.WEP.spec_locals(18n),
        WEP.WEP.ic(WEP.WEP.spec_stmt(SRc.SRc.unified_entry_body(main_fn)),
          [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}])) == True{} : Bool}:
  +c = VBP.VBP.linked_ctx_with_table(extra_arity, min_pages, SRc.SRc.ensure_table(table_fns), user_types)
  VBP.VBP.valid_func(c, 4, SRc.SRc.unified_entry_func(main_fn),
    SRcP.linked_ctx_bir_ctx(extra_arity, min_pages, table_fns, user_types),
    SRcP.linked_ctx_ft4(extra_arity, min_pages, table_fns, user_types),
    SRcP.unified_entry_wf(extra_arity, min_pages, table_fns, user_types, main_fn, hmain_ty))

# `SRc.ensure_table(table_fns)` always satisfies `VBP.closures_typed_4` whenever `table_fns` does
# (including `table_fns = Nil{}` where slot 0 is `fn 7 = rt_hash64` of type 4).
def SRcP.ensure_table_typed_4(
  +user_types: List<&2, U32>, table_fns: List<&2, U32>,
  hcl: {VBP.VBP.closures_typed_4(List.append(&2, U32, Rt.Rt.type_indices(), user_types), table_fns) == True{} : Bool}
) -> {VBP.VBP.closures_typed_4(List.append(&2, U32, Rt.Rt.type_indices(), user_types), SRc.SRc.ensure_table(table_fns)) == True{} : Bool}:
  match table_fns:
    case Nil{}: {==}
    case Con{_, _}: hcl

# Opaque-entry append helpers (never unfold `SRc.unified_entry_func` or `Em.Emit.func_body`)
def SRcP.user_funcs_wf_one(
  +c: Vd.Wasm.Ctx, +ty: U32, +f: Ir.Bir.Func,
  +h1: {VBP.VBP.is_ft_i64(Vd.Wasm.valid.functype(c, ty), VBP.VBP.func_params(f)) == True{} : Bool},
  +h2: {VBP.VBP.stmt_wf(Vd.Wasm.Ctx.func(c, [VBP.VBP.i64()]), VBP.VBP.func_locs(f), VBP.VBP.func_body(f)) == True{} : Bool}
) -> {VBP.VBP.user_funcs_wf(c, [ty], [f]) == True{} : Bool}:
  SRcP.and_intro(
    VBP.VBP.is_ft_i64(Vd.Wasm.valid.functype(c, ty), VBP.VBP.func_params(f)),
    VBP.VBP.stmt_wf(Vd.Wasm.Ctx.func(c, [VBP.VBP.i64()]), VBP.VBP.func_locs(f), VBP.VBP.func_body(f)) && True{},
    h1,
    SRcP.and_intro(
      VBP.VBP.stmt_wf(Vd.Wasm.Ctx.func(c, [VBP.VBP.i64()]), VBP.VBP.func_locs(f), VBP.VBP.func_body(f)),
      True{}, h2, {==}))

def SRcP.funcs_stmt_ok_one(
  f: Ir.Bir.Func,
  +h: {WEP.WEP.stmt_ok(VBP.VBP.func_body(f)) == True{} : Bool}
) -> {VBP.VBP.funcs_stmt_ok([f]) == True{} : Bool}:
  match f:
    case Ir.Bir.Func{_, _, +body, _}:
      SRcP.and_intro(WEP.WEP.stmt_ok(body), True{}, h, {==})

def SRcP.unit_codes_emit_unit(+id: U32, +h: Word(64n), +deps: List<&2, U32>, f: Ir.Bir.Func) ->
  {Em.Emit.unit_codes([Em.Emit.unit(id, h, deps, f)]) == VBP.VBP.emit_funcs([f]) : List<&2, List<&2, Word(8n)>>}:
  match f:
    case Ir.Bir.Func{_, _, _, _}: {==}

def SRcP.wrapper_body_true_eq(+main_fn: U32) ->
  {SRc.SRc.unified_entry_wrapper.body(True{}, main_fn) ==
   Em.Emit.unit(0, Word.zero(64n), [main_fn], Ir.Bir.Func{2n, 18n, SRc.SRc.unified_entry_body(main_fn), 0}) : BkEnd.CompiledUnit}:
  Equal.cong(Ir.Bir.Func, BkEnd.CompiledUnit,
    f => Em.Emit.unit(0, Word.zero(64n), [main_fn], f),
    SRc.SRc.unified_entry_func(main_fn),
    Ir.Bir.Func{2n, 18n, SRc.SRc.unified_entry_body(main_fn), 0},
    SRcP.unified_entry_func_eq(main_fn))

def SRcP.wrapper_unit_codes_eq(+main_fn: U32) ->
  {Em.Emit.unit_codes([SRc.SRc.unified_entry_wrapper.body(True{}, main_fn)]) ==
   VBP.VBP.emit_funcs([Ir.Bir.Func{2n, 18n, SRc.SRc.unified_entry_body(main_fn), 0}]) : List<&2, List<&2, Word(8n)>>}:
  Equal.trans(List<&2, List<&2, Word(8n)>>,
    Em.Emit.unit_codes([SRc.SRc.unified_entry_wrapper.body(True{}, main_fn)]),
    Em.Emit.unit_codes([Em.Emit.unit(0, Word.zero(64n), [main_fn], Ir.Bir.Func{2n, 18n, SRc.SRc.unified_entry_body(main_fn), 0})]),
    VBP.VBP.emit_funcs([Ir.Bir.Func{2n, 18n, SRc.SRc.unified_entry_body(main_fn), 0}]),
    Equal.cong(BkEnd.CompiledUnit, List<&2, List<&2, Word(8n)>>,
      u => Em.Emit.unit_codes([u]),
      SRc.SRc.unified_entry_wrapper.body(True{}, main_fn),
      Em.Emit.unit(0, Word.zero(64n), [main_fn], Ir.Bir.Func{2n, 18n, SRc.SRc.unified_entry_body(main_fn), 0}),
      SRcP.wrapper_body_true_eq(main_fn)),
    SRcP.unit_codes_emit_unit(0, Word.zero(64n), [main_fn], Ir.Bir.Func{2n, 18n, SRc.SRc.unified_entry_body(main_fn), 0}))

def SRcP.user_funcs_wf_append(
  +c: Vd.Wasm.Ctx, ts1: List<&2, U32>, fs1: List<&2, Ir.Bir.Func>,
  +ts2: List<&2, U32>, +fs2: List<&2, Ir.Bir.Func>,
  +h1: {VBP.VBP.user_funcs_wf(c, ts1, fs1) == True{} : Bool},
  h2: {VBP.VBP.user_funcs_wf(c, ts2, fs2) == True{} : Bool}
) -> {VBP.VBP.user_funcs_wf(c, List.append(&2, U32, ts1, ts2), List.append(&2, Ir.Bir.Func, fs1, fs2)) == True{} : Bool}:
  match ts1 fs1:
    case Nil{} Nil{}: h2
    case Nil{} Con{_, _}:
      SRcP.ft({VBP.VBP.user_funcs_wf(c, ts2, List.append(&2, Ir.Bir.Func, fs1, fs2)) == True{} : Bool}, h1)
    case Con{_, _} Nil{}:
      SRcP.ft({VBP.VBP.user_funcs_wf(c, List.append(&2, U32, ts1, ts2), fs2) == True{} : Bool}, h1)
    case Con{+ty, +tr} Con{+f, +fr}:
      +ha = SRcP.and_l(VBP.VBP.is_ft_i64(Vd.Wasm.valid.functype(c, ty), VBP.VBP.func_params(f)),
        VBP.VBP.stmt_wf(Vd.Wasm.Ctx.func(c, [VBP.VBP.i64()]), VBP.VBP.func_locs(f), VBP.VBP.func_body(f)) &&
        VBP.VBP.user_funcs_wf(c, tr, fr), h1)
      +hbc = SRcP.and_r(VBP.VBP.is_ft_i64(Vd.Wasm.valid.functype(c, ty), VBP.VBP.func_params(f)),
        VBP.VBP.stmt_wf(Vd.Wasm.Ctx.func(c, [VBP.VBP.i64()]), VBP.VBP.func_locs(f), VBP.VBP.func_body(f)) &&
        VBP.VBP.user_funcs_wf(c, tr, fr), h1)
      +hb = SRcP.and_l(VBP.VBP.stmt_wf(Vd.Wasm.Ctx.func(c, [VBP.VBP.i64()]), VBP.VBP.func_locs(f), VBP.VBP.func_body(f)),
        VBP.VBP.user_funcs_wf(c, tr, fr), hbc)
      +hc = SRcP.and_r(VBP.VBP.stmt_wf(Vd.Wasm.Ctx.func(c, [VBP.VBP.i64()]), VBP.VBP.func_locs(f), VBP.VBP.func_body(f)),
        VBP.VBP.user_funcs_wf(c, tr, fr), hbc)
      SRcP.and_intro(
        VBP.VBP.is_ft_i64(Vd.Wasm.valid.functype(c, ty), VBP.VBP.func_params(f)),
        VBP.VBP.stmt_wf(Vd.Wasm.Ctx.func(c, [VBP.VBP.i64()]), VBP.VBP.func_locs(f), VBP.VBP.func_body(f)) &&
          VBP.VBP.user_funcs_wf(c, List.append(&2, U32, tr, ts2), List.append(&2, Ir.Bir.Func, fr, fs2)),
        ha,
        SRcP.and_intro(
          VBP.VBP.stmt_wf(Vd.Wasm.Ctx.func(c, [VBP.VBP.i64()]), VBP.VBP.func_locs(f), VBP.VBP.func_body(f)),
          VBP.VBP.user_funcs_wf(c, List.append(&2, U32, tr, ts2), List.append(&2, Ir.Bir.Func, fr, fs2)),
          hb, SRcP.user_funcs_wf_append(c, tr, fr, ts2, fs2, hc, h2)))

def SRcP.funcs_stmt_ok_append(fs1: List<&2, Ir.Bir.Func>, +fs2: List<&2, Ir.Bir.Func>,
  +h1: {VBP.VBP.funcs_stmt_ok(fs1) == True{} : Bool},
  h2: {VBP.VBP.funcs_stmt_ok(fs2) == True{} : Bool}
) -> {VBP.VBP.funcs_stmt_ok(List.append(&2, Ir.Bir.Func, fs1, fs2)) == True{} : Bool}:
  match fs1:
    case Nil{}: h2
    case Con{Ir.Bir.Func{_, _, +body, _}, +fr}:
      +hb = SRcP.and_l(WEP.WEP.stmt_ok(body), VBP.VBP.funcs_stmt_ok(fr), h1)
      +hr = SRcP.and_r(WEP.WEP.stmt_ok(body), VBP.VBP.funcs_stmt_ok(fr), h1)
      SRcP.and_intro(WEP.WEP.stmt_ok(body), VBP.VBP.funcs_stmt_ok(List.append(&2, Ir.Bir.Func, fr, fs2)),
        hb, SRcP.funcs_stmt_ok_append(fr, fs2, hr, h2))

def SRcP.unit_codes_append(us1: List<&2, BkEnd.CompiledUnit>, +us2: List<&2, BkEnd.CompiledUnit>) ->
  {Em.Emit.unit_codes(List.append(&2, BkEnd.CompiledUnit, us1, us2)) ==
   List.append(&2, List<&2, Word(8n)>, Em.Emit.unit_codes(us1), Em.Emit.unit_codes(us2)) : List<&2, List<&2, Word(8n)>>}:
  match us1:
    case Nil{}: {==}
    case Con{BkEnd.CompiledUnit{_, _, _, +code, _}, rest}:
      Equal.cong(List<&2, List<&2, Word(8n)>>, List<&2, List<&2, Word(8n)>>, xs => Con{code, xs},
        Em.Emit.unit_codes(List.append(&2, BkEnd.CompiledUnit, rest, us2)),
        List.append(&2, List<&2, Word(8n)>, Em.Emit.unit_codes(rest), Em.Emit.unit_codes(us2)),
        SRcP.unit_codes_append(rest, us2))

def SRcP.emit_funcs_append(fs1: List<&2, Ir.Bir.Func>, +fs2: List<&2, Ir.Bir.Func>) ->
  {VBP.VBP.emit_funcs(List.append(&2, Ir.Bir.Func, fs1, fs2)) ==
   List.append(&2, List<&2, Word(8n)>, VBP.VBP.emit_funcs(fs1), VBP.VBP.emit_funcs(fs2)) : List<&2, List<&2, Word(8n)>>}:
  match fs1:
    case Nil{}: {==}
    case Con{+f, rest}:
      Equal.cong(List<&2, List<&2, Word(8n)>>, List<&2, List<&2, Word(8n)>>, xs => Con{Em.Emit.func_body(f), xs},
        VBP.VBP.emit_funcs(List.append(&2, Ir.Bir.Func, rest, fs2)),
        List.append(&2, List<&2, Word(8n)>, VBP.VBP.emit_funcs(rest), VBP.VBP.emit_funcs(fs2)),
        SRcP.emit_funcs_append(rest, fs2))

def SRcP.len_append_one(-A: Data, xs: List<&2, A>, +x: A) ->
  {List.length(&2, A, List.append(&2, A, xs, [x])) == 1n+List.length(&2, A, xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, k => 1n+k,
        List.length(&2, A, List.append(&2, A, rest, [x])), 1n+List.length(&2, A, rest),
        SRcP.len_append_one(A, rest, x))

def SRcP.link_unified_valid.of(
  +ma: Nat, +us: List<&2, BkEnd.CompiledUnit>, +ts: List<&2, U32>, +fs: List<&2, Ir.Bir.Func>,
  +table_fns: List<&2, U32>, +ebody: Ir.Bir.Stmt,
  +hlen: {Nat.is_eq(List.length(&2, U32, ts), List.length(&2, Ir.Bir.Func, fs)) == True{} : Bool},
  +hfit_ty: {U32.to_nat(U32.from_nat(6n+Nat.sub(ma, 3n))) == 6n+Nat.sub(ma, 3n) : Nat},
  +hcl: {VBP.VBP.closures_typed_4(List.append(&2, U32, Rt.Rt.type_indices(), List.append(&2, U32, ts, [4])), table_fns) == True{} : Bool},
  +hentry: {Vd.Wasm.valid.func(
              VBP.VBP.linked_ctx_with_table(Nat.sub(ma, 3n), 2, SRc.SRc.ensure_table(table_fns), List.append(&2, U32, ts, [4])),
              U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))) ==
            Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>},
  +hwf_entry_stmt: {VBP.VBP.stmt_wf(
                      Vd.Wasm.Ctx.func(VBP.VBP.linked_ctx_with_table(Nat.sub(ma, 3n), 2, SRc.SRc.ensure_table(table_fns), List.append(&2, U32, ts, [4])), [VBP.VBP.i64()]),
                      SRcP.entry_locs(), ebody) == True{} : Bool},
  +hwf_user: {VBP.VBP.user_funcs_wf(
                VBP.VBP.linked_ctx_with_table(Nat.sub(ma, 3n), 2, SRc.SRc.ensure_table(table_fns), List.append(&2, U32, ts, [4])),
                ts, fs) == True{} : Bool}
) -> {Vd.Wasm.valid.module(
        VBP.VBP.linked_module_with_table(
          Nat.sub(ma, 3n), 2,
          U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us))),
          SRc.SRc.ensure_table(table_fns),
          List.append(&2, U32, ts, [4]),
          List.append(&2, Ir.Bir.Func, fs, [Ir.Bir.Func{2n, 18n, ebody, 0}]))) == True{} : Bool}:
  +ea = Nat.sub(ma, 3n)
  +entry: Ir.Bir.Func = Ir.Bir.Func{2n, 18n, ebody, 0}
  +ts2 = List.append(&2, U32, ts, [4])
  +fs2 = List.append(&2, Ir.Bir.Func, fs, [entry])
  +tf = SRc.SRc.ensure_table(table_fns)
  +entry_fn = U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))
  +c = VBP.VBP.linked_ctx_with_table(ea, 2, tf, ts2)
  +hlen2: {Nat.is_eq(List.length(&2, U32, ts2), List.length(&2, Ir.Bir.Func, fs2)) == True{} : Bool} =
    (%Equal.sym(Nat, List.length(&2, U32, ts2), 1n+List.length(&2, U32, ts), SRcP.len_append_one(U32, ts, 4)) :
       {Nat.is_eq(_, List.length(&2, Ir.Bir.Func, fs2)) == True{} : Bool};
     %Equal.sym(Nat, List.length(&2, Ir.Bir.Func, fs2), 1n+List.length(&2, Ir.Bir.Func, fs),
       SRcP.len_append_one(Ir.Bir.Func, fs, entry)) :
       {Nat.is_eq(1n+List.length(&2, U32, ts), _) == True{} : Bool}; hlen)
  +hwf_entry = SRcP.user_funcs_wf_one(c, 4, entry, SRcP.linked_ctx_is_ft4(ea, 2, table_fns, ts2), hwf_entry_stmt)
  VBP.VBP.valid_link_with_table(ea, 2, entry_fn, tf, ts2, fs2, {==}, hlen2, hfit_ty,
    SRcP.ensure_table_typed_4(ts2, table_fns, hcl),
    hentry,
    SRcP.user_funcs_wf_append(c, ts, fs, [4], [entry], hwf_user, hwf_entry))

# Theorem 2c: Universal Wasm 3.0 module validation for ANY `SRc.link_unified`
# module (handles BOTH `table_fns = Nil{}` batch and `table_fns = Con{...}` session!).
def SRcP.link_unified_valid(
  +ma: Nat, +us: List<&2, BkEnd.CompiledUnit>, +ts: List<&2, U32>, +fs: List<&2, Ir.Bir.Func>,
  +table_fns: List<&2, U32>, +main_fn: U32,
  +hlen: {Nat.is_eq(List.length(&2, U32, ts), List.length(&2, Ir.Bir.Func, fs)) == True{} : Bool},
  +hfit_ty: {U32.to_nat(U32.from_nat(6n+Nat.sub(ma, 3n))) == 6n+Nat.sub(ma, 3n) : Nat},
  +hcl: {VBP.VBP.closures_typed_4(List.append(&2, U32, Rt.Rt.type_indices(), List.append(&2, U32, ts, [4])), table_fns) == True{} : Bool},
  +hentry: {Vd.Wasm.valid.func(
              VBP.VBP.linked_ctx_with_table(Nat.sub(ma, 3n), 2, SRc.SRc.ensure_table(table_fns), List.append(&2, U32, ts, [4])),
              U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))) ==
            Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>},
  +hmain_ty: {VBP.VBP.is_ft_i64(
                Vd.Wasm.valid.func(
                  VBP.VBP.linked_ctx_with_table(Nat.sub(ma, 3n), 2, SRc.SRc.ensure_table(table_fns), List.append(&2, U32, ts, [4])),
                  main_fn), 1n) == True{} : Bool},
  +hwf_user: {VBP.VBP.user_funcs_wf(
                VBP.VBP.linked_ctx_with_table(Nat.sub(ma, 3n), 2, SRc.SRc.ensure_table(table_fns), List.append(&2, U32, ts, [4])),
                ts, fs) == True{} : Bool}
) -> {Vd.Wasm.valid.module(
        VBP.VBP.linked_module_with_table(
          Nat.sub(ma, 3n), 2,
          U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us))),
          SRc.SRc.ensure_table(table_fns),
          List.append(&2, U32, ts, [4]),
          List.append(&2, Ir.Bir.Func, fs, [SRc.SRc.unified_entry_func(main_fn)]))) == True{} : Bool}:
  +hwf_e: {VBP.VBP.stmt_wf(
             Vd.Wasm.Ctx.func(VBP.VBP.linked_ctx_with_table(Nat.sub(ma, 3n), 2, SRc.SRc.ensure_table(table_fns), List.append(&2, U32, ts, [4])), [VBP.VBP.i64()]),
             SRcP.entry_locs(), SRc.SRc.unified_entry_body(main_fn)) == True{} : Bool} =
    (%SRcP.entry_locs_eq(main_fn) :
       {VBP.VBP.stmt_wf(
          Vd.Wasm.Ctx.func(VBP.VBP.linked_ctx_with_table(Nat.sub(ma, 3n), 2, SRc.SRc.ensure_table(table_fns), List.append(&2, U32, ts, [4])), [VBP.VBP.i64()]),
          _, SRc.SRc.unified_entry_body(main_fn)) == True{} : Bool};
     SRcP.unified_entry_wf(Nat.sub(ma, 3n), 2, table_fns, List.append(&2, U32, ts, [4]), main_fn, hmain_ty))
  %Equal.sym(Ir.Bir.Func, SRc.SRc.unified_entry_func(main_fn), Ir.Bir.Func{2n, 18n, SRc.SRc.unified_entry_body(main_fn), 0},
    SRcP.unified_entry_func_eq(main_fn)) :
    {Vd.Wasm.valid.module(
       VBP.VBP.linked_module_with_table(
         Nat.sub(ma, 3n), 2,
         U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us))),
         SRc.SRc.ensure_table(table_fns),
         List.append(&2, U32, ts, [4]),
         List.append(&2, Ir.Bir.Func, fs, [_]))) == True{} : Bool}
  SRcP.link_unified_valid.of(ma, us, ts, fs, table_fns, SRc.SRc.unified_entry_body(main_fn),
    hlen, hfit_ty, hcl, hentry, hwf_e, hwf_user)

# Unified module byte builder matching `SRc.link_unified` on `all_ok = True` and valid `main_sig`
def SRcP.unified_bytes(
  ma: Nat, +us: List<&2, BkEnd.CompiledUnit>, ts: List<&2, U32>, nms: List<&2, List<&2, Word(8n)>>,
  table_fns: List<&2, U32>, +u_entry: BkEnd.CompiledUnit
) -> List<&2, Word(8n)>:
  +entry_fn = U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))
  +us2 = List.append(&2, BkEnd.CompiledUnit, us, [u_entry])
  +ts2 = List.append(&2, U32, ts, [4])
  +nms2 = List.append(&2, List<&2, Word(8n)>, nms, [Pg.Program.name.main()])
  ET.EmitTable.link_with_table(
    Nat.max(3n, ma), 2,
    List.append(&2, U32, Rt.Rt.type_indices(), ts2),
    SRc.SRc.ensure_table(table_fns),
    Rt.Rt.bodies(entry_fn),
    us2,
    List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(), nms2))

def SRcP.link_unified_some(
  +us: List<&2, BkEnd.CompiledUnit>, +ts: List<&2, U32>, +nms: List<&2, List<&2, Word(8n)>>, +ma: Nat,
  +main_nm: List<&2, Word(8n)>, +main_fn: U32, +qm: U32, +table_fns: List<&2, U32>,
  +hqm: {U32.is_eq(U32.and(qm, 1), 1) == True{} : Bool}
) -> {SRc.SRc.link_unified(Lw.LowerBookOut{us, ts, nms, ma, True{}}, Some{Lw.DefSig{main_nm, main_fn, 1n, qm}}, table_fns) ==
      Some{SRcP.unified_bytes(ma, us, ts, nms, table_fns, SRc.SRc.unified_entry_wrapper.body(True{}, main_fn))} : Maybe<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Bool, U32.is_eq(U32.and(qm, 1), 1), True{}, hqm) :
    {Some{SRcP.unified_bytes(ma, us, ts, nms, table_fns, SRc.SRc.unified_entry_wrapper.body(_, main_fn))} ==
     Some{SRcP.unified_bytes(ma, us, ts, nms, table_fns, SRc.SRc.unified_entry_wrapper.body(True{}, main_fn))} : Maybe<&2, List<&2, Word(8n)>>}
  {==}

def SRcP.link_unified_batch_in_subset.of(
  +f: Nat, +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine,
  +ma: Nat, +us: List<&2, BkEnd.CompiledUnit>, +ts: List<&2, U32>, +nms: List<&2, List<&2, Word(8n)>>,
  +fs: List<&2, Ir.Bir.Func>, +table_fns: List<&2, U32>, +u_entry: BkEnd.CompiledUnit, +ebody: Ir.Bir.Stmt,
  +hcodes: {Em.Emit.unit_codes(us) == VBP.VBP.emit_funcs(fs) : List<&2, List<&2, Word(8n)>>},
  +hu: {Em.Emit.unit_codes([u_entry]) == VBP.VBP.emit_funcs([Ir.Bir.Func{2n, 18n, ebody, 0}]) : List<&2, List<&2, Word(8n)>>},
  +hlen: {Nat.is_eq(List.length(&2, U32, ts), List.length(&2, Ir.Bir.Func, fs)) == True{} : Bool},
  +hok: {VBP.VBP.funcs_stmt_ok(fs) == True{} : Bool},
  +hok_e: {WEP.WEP.stmt_ok(ebody) == True{} : Bool},
  +hfit: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), SRcP.unified_bytes(ma, us, ts, nms, table_fns, u_entry)))) ==
          List.length(&2, Word(8n), SRcP.unified_bytes(ma, us, ts, nms, table_fns, u_entry)) : Nat},
  +hfit_ty: {U32.to_nat(U32.from_nat(6n+Nat.sub(ma, 3n))) == 6n+Nat.sub(ma, 3n) : Nat},
  +hcl: {VBP.VBP.closures_typed_4(List.append(&2, U32, Rt.Rt.type_indices(), List.append(&2, U32, ts, [4])), table_fns) == True{} : Bool},
  +hentry: {Vd.Wasm.valid.func(
              VBP.VBP.linked_ctx_with_table(Nat.sub(ma, 3n), 2, SRc.SRc.ensure_table(table_fns), List.append(&2, U32, ts, [4])),
              U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))) ==
            Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>},
  +hwf_entry_stmt: {VBP.VBP.stmt_wf(
                      Vd.Wasm.Ctx.func(VBP.VBP.linked_ctx_with_table(Nat.sub(ma, 3n), 2, SRc.SRc.ensure_table(table_fns), List.append(&2, U32, ts, [4])), [VBP.VBP.i64()]),
                      SRcP.entry_locs(), ebody) == True{} : Bool},
  +hwf_user: {VBP.VBP.user_funcs_wf(
                VBP.VBP.linked_ctx_with_table(Nat.sub(ma, 3n), 2, SRc.SRc.ensure_table(table_fns), List.append(&2, U32, ts, [4])),
                ts, fs) == True{} : Bool}
) -> {Wn.Wasm.run(f, SRcP.unified_bytes(ma, us, ts, nms, table_fns, u_entry), i, eng) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  +ea = Nat.sub(ma, 3n)
  +emax = SRcP.nat_max_3(ma)
  +entry_fn = U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))
  +entry: Ir.Bir.Func = Ir.Bir.Func{2n, 18n, ebody, 0}
  +us2 = List.append(&2, BkEnd.CompiledUnit, us, [u_entry])
  +ts2 = List.append(&2, U32, ts, [4])
  +fs2 = List.append(&2, Ir.Bir.Func, fs, [entry])
  +tf = SRc.SRc.ensure_table(table_fns)
  +nms2 = List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(), List.append(&2, List<&2, Word(8n)>, nms, [Pg.Program.name.main()]))
  +c = VBP.VBP.linked_ctx_with_table(ea, 2, tf, ts2)
  +hcodes2: {Em.Emit.unit_codes(us2) == VBP.VBP.emit_funcs(fs2) : List<&2, List<&2, Word(8n)>>} =
    Equal.trans(List<&2, List<&2, Word(8n)>>,
      Em.Emit.unit_codes(us2),
      List.append(&2, List<&2, Word(8n)>, Em.Emit.unit_codes(us), Em.Emit.unit_codes([u_entry])),
      VBP.VBP.emit_funcs(fs2),
      SRcP.unit_codes_append(us, [u_entry]),
      Equal.trans(List<&2, List<&2, Word(8n)>>,
        List.append(&2, List<&2, Word(8n)>, Em.Emit.unit_codes(us), Em.Emit.unit_codes([u_entry])),
        List.append(&2, List<&2, Word(8n)>, VBP.VBP.emit_funcs(fs), VBP.VBP.emit_funcs([entry])),
        VBP.VBP.emit_funcs(fs2),
        Equal.trans(List<&2, List<&2, Word(8n)>>,
          List.append(&2, List<&2, Word(8n)>, Em.Emit.unit_codes(us), Em.Emit.unit_codes([u_entry])),
          List.append(&2, List<&2, Word(8n)>, VBP.VBP.emit_funcs(fs), Em.Emit.unit_codes([u_entry])),
          List.append(&2, List<&2, Word(8n)>, VBP.VBP.emit_funcs(fs), VBP.VBP.emit_funcs([entry])),
          Equal.cong(List<&2, List<&2, Word(8n)>>, List<&2, List<&2, Word(8n)>>,
            xs => List.append(&2, List<&2, Word(8n)>, xs, Em.Emit.unit_codes([u_entry])),
            Em.Emit.unit_codes(us), VBP.VBP.emit_funcs(fs), hcodes),
          Equal.cong(List<&2, List<&2, Word(8n)>>, List<&2, List<&2, Word(8n)>>,
            ys => List.append(&2, List<&2, Word(8n)>, VBP.VBP.emit_funcs(fs), ys),
            Em.Emit.unit_codes([u_entry]), VBP.VBP.emit_funcs([entry]), hu)),
        Equal.sym(List<&2, List<&2, Word(8n)>>, VBP.VBP.emit_funcs(fs2),
          List.append(&2, List<&2, Word(8n)>, VBP.VBP.emit_funcs(fs), VBP.VBP.emit_funcs([entry])),
          SRcP.emit_funcs_append(fs, [entry]))))
  +hlen2: {Nat.is_eq(List.length(&2, U32, ts2), List.length(&2, Ir.Bir.Func, fs2)) == True{} : Bool} =
    (%Equal.sym(Nat, List.length(&2, U32, ts2), 1n+List.length(&2, U32, ts), SRcP.len_append_one(U32, ts, 4)) :
       {Nat.is_eq(_, List.length(&2, Ir.Bir.Func, fs2)) == True{} : Bool};
     %Equal.sym(Nat, List.length(&2, Ir.Bir.Func, fs2), 1n+List.length(&2, Ir.Bir.Func, fs),
       SRcP.len_append_one(Ir.Bir.Func, fs, entry)) :
       {Nat.is_eq(1n+List.length(&2, U32, ts), _) == True{} : Bool}; hlen)
  +hok2 = SRcP.funcs_stmt_ok_append(fs, [entry], hok, SRcP.funcs_stmt_ok_one(entry, hok_e))
  +hwf2 = SRcP.user_funcs_wf_append(c, ts, fs, [4], [entry], hwf_user,
    SRcP.user_funcs_wf_one(c, 4, entry, SRcP.linked_ctx_is_ft4(ea, 2, table_fns, ts2), hwf_entry_stmt))
  +hfit2: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n),
             ET.EmitTable.link_with_table(3n+ea, 2, List.append(&2, U32, Rt.Rt.type_indices(), ts2),
               tf, Rt.Rt.bodies(entry_fn), us2, nms2)))) ==
           List.length(&2, Word(8n),
             ET.EmitTable.link_with_table(3n+ea, 2, List.append(&2, U32, Rt.Rt.type_indices(), ts2),
               tf, Rt.Rt.bodies(entry_fn), us2, nms2)) : Nat} =
    (%emax : {U32.to_nat(U32.from_nat(List.length(&2, Word(8n),
                ET.EmitTable.link_with_table(_, 2, List.append(&2, U32, Rt.Rt.type_indices(), ts2),
                  tf, Rt.Rt.bodies(entry_fn), us2, nms2)))) ==
              List.length(&2, Word(8n),
                ET.EmitTable.link_with_table(_, 2, List.append(&2, U32, Rt.Rt.type_indices(), ts2),
                  tf, Rt.Rt.bodies(entry_fn), us2, nms2)) : Nat}; hfit)
  %Equal.sym(Nat, Nat.max(3n, ma), 3n+ea, emax) :
    {Wn.Wasm.run(f,
      ET.EmitTable.link_with_table(_, 2, List.append(&2, U32, Rt.Rt.type_indices(), ts2),
        tf, Rt.Rt.bodies(entry_fn), us2, nms2),
      i, eng) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}
  VBP.VBP.link_with_table_in_subset(f, i, eng, ea, 2, entry_fn, tf, ts2, fs2, us2, nms2,
    hcodes2, hlen2, hok2, hfit2, hfit_ty, {==},
    SRcP.ensure_table_typed_4(ts2, table_fns, hcl), hentry, hwf2)

# Theorem 2d: Universal BATCH `in_subset` (`Wasm.run != unsupported`) for ANY
# `SRc.link_unified` module via `VBP.link_with_table_in_subset`!
def SRcP.link_unified_batch_in_subset(
  +f: Nat, +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine,
  +ma: Nat, +us: List<&2, BkEnd.CompiledUnit>, +ts: List<&2, U32>, +nms: List<&2, List<&2, Word(8n)>>,
  +fs: List<&2, Ir.Bir.Func>, +table_fns: List<&2, U32>, +main_fn: U32,
  +hcodes: {Em.Emit.unit_codes(us) == VBP.VBP.emit_funcs(fs) : List<&2, List<&2, Word(8n)>>},
  +hlen: {Nat.is_eq(List.length(&2, U32, ts), List.length(&2, Ir.Bir.Func, fs)) == True{} : Bool},
  +hok: {VBP.VBP.funcs_stmt_ok(fs) == True{} : Bool},
  +hfit: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), SRcP.unified_bytes(ma, us, ts, nms, table_fns, SRc.SRc.unified_entry_wrapper.body(True{}, main_fn))))) ==
          List.length(&2, Word(8n), SRcP.unified_bytes(ma, us, ts, nms, table_fns, SRc.SRc.unified_entry_wrapper.body(True{}, main_fn))) : Nat},
  +hfit_ty: {U32.to_nat(U32.from_nat(6n+Nat.sub(ma, 3n))) == 6n+Nat.sub(ma, 3n) : Nat},
  +hcl: {VBP.VBP.closures_typed_4(List.append(&2, U32, Rt.Rt.type_indices(), List.append(&2, U32, ts, [4])), table_fns) == True{} : Bool},
  +hentry: {Vd.Wasm.valid.func(
              VBP.VBP.linked_ctx_with_table(Nat.sub(ma, 3n), 2, SRc.SRc.ensure_table(table_fns), List.append(&2, U32, ts, [4])),
              U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))) ==
            Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>},
  +hmain_ty: {VBP.VBP.is_ft_i64(
                Vd.Wasm.valid.func(
                  VBP.VBP.linked_ctx_with_table(Nat.sub(ma, 3n), 2, SRc.SRc.ensure_table(table_fns), List.append(&2, U32, ts, [4])),
                  main_fn), 1n) == True{} : Bool},
  +hwf_user: {VBP.VBP.user_funcs_wf(
                VBP.VBP.linked_ctx_with_table(Nat.sub(ma, 3n), 2, SRc.SRc.ensure_table(table_fns), List.append(&2, U32, ts, [4])),
                ts, fs) == True{} : Bool}
) -> {Wn.Wasm.run(f, SRcP.unified_bytes(ma, us, ts, nms, table_fns, SRc.SRc.unified_entry_wrapper.body(True{}, main_fn)), i, eng) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  +hwf_e: {VBP.VBP.stmt_wf(
             Vd.Wasm.Ctx.func(VBP.VBP.linked_ctx_with_table(Nat.sub(ma, 3n), 2, SRc.SRc.ensure_table(table_fns), List.append(&2, U32, ts, [4])), [VBP.VBP.i64()]),
             SRcP.entry_locs(), SRc.SRc.unified_entry_body(main_fn)) == True{} : Bool} =
    (%SRcP.entry_locs_eq(main_fn) :
       {VBP.VBP.stmt_wf(
          Vd.Wasm.Ctx.func(VBP.VBP.linked_ctx_with_table(Nat.sub(ma, 3n), 2, SRc.SRc.ensure_table(table_fns), List.append(&2, U32, ts, [4])), [VBP.VBP.i64()]),
          _, SRc.SRc.unified_entry_body(main_fn)) == True{} : Bool};
     SRcP.unified_entry_wf(Nat.sub(ma, 3n), 2, table_fns, List.append(&2, U32, ts, [4]), main_fn, hmain_ty))
  SRcP.link_unified_batch_in_subset.of(f, i, eng, ma, us, ts, nms, fs, table_fns,
    SRc.SRc.unified_entry_wrapper.body(True{}, main_fn), SRc.SRc.unified_entry_body(main_fn),
    hcodes, SRcP.wrapper_unit_codes_eq(main_fn), hlen, hok, SRcP.unified_entry_stmt_ok(main_fn),
    hfit, hfit_ty, hcl, hentry, hwf_e, hwf_user)

def SRcP.link_unified_session_in_subset.of(
  +f: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +eng: Wn.Wasm.Engine,
  +ma: Nat, +us: List<&2, BkEnd.CompiledUnit>, +ts: List<&2, U32>, +nms: List<&2, List<&2, Word(8n)>>,
  +fs: List<&2, Ir.Bir.Func>, +table_fns: List<&2, U32>, +u_entry: BkEnd.CompiledUnit, +ebody: Ir.Bir.Stmt,
  +hcodes: {Em.Emit.unit_codes(us) == VBP.VBP.emit_funcs(fs) : List<&2, List<&2, Word(8n)>>},
  +hu: {Em.Emit.unit_codes([u_entry]) == VBP.VBP.emit_funcs([Ir.Bir.Func{2n, 18n, ebody, 0}]) : List<&2, List<&2, Word(8n)>>},
  +hlen: {Nat.is_eq(List.length(&2, U32, ts), List.length(&2, Ir.Bir.Func, fs)) == True{} : Bool},
  +hok: {VBP.VBP.funcs_stmt_ok(fs) == True{} : Bool},
  +hok_e: {WEP.WEP.stmt_ok(ebody) == True{} : Bool},
  +hfit: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), SRcP.unified_bytes(ma, us, ts, nms, table_fns, u_entry)))) ==
          List.length(&2, Word(8n), SRcP.unified_bytes(ma, us, ts, nms, table_fns, u_entry)) : Nat},
  +hfit_ty: {U32.to_nat(U32.from_nat(6n+Nat.sub(ma, 3n))) == 6n+Nat.sub(ma, 3n) : Nat},
  +hcl: {VBP.VBP.closures_typed_4(List.append(&2, U32, Rt.Rt.type_indices(), List.append(&2, U32, ts, [4])), table_fns) == True{} : Bool},
  +hentry: {Vd.Wasm.valid.func(
              VBP.VBP.linked_ctx_with_table(Nat.sub(ma, 3n), 2, SRc.SRc.ensure_table(table_fns), List.append(&2, U32, ts, [4])),
              U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))) ==
            Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>},
  +hwf_entry_stmt: {VBP.VBP.stmt_wf(
                      Vd.Wasm.Ctx.func(VBP.VBP.linked_ctx_with_table(Nat.sub(ma, 3n), 2, SRc.SRc.ensure_table(table_fns), List.append(&2, U32, ts, [4])), [VBP.VBP.i64()]),
                      SRcP.entry_locs(), ebody) == True{} : Bool},
  +hwf_user: {VBP.VBP.user_funcs_wf(
                VBP.VBP.linked_ctx_with_table(Nat.sub(ma, 3n), 2, SRc.SRc.ensure_table(table_fns), List.append(&2, U32, ts, [4])),
                ts, fs) == True{} : Bool}
) -> {Wn.Wasm.run_session(f, SRcP.unified_bytes(ma, us, ts, nms, table_fns, u_entry), i, rs, eng) !=
      Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome}:
  +ea = Nat.sub(ma, 3n)
  +emax = SRcP.nat_max_3(ma)
  +entry_fn = U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))
  +entry: Ir.Bir.Func = Ir.Bir.Func{2n, 18n, ebody, 0}
  +us2 = List.append(&2, BkEnd.CompiledUnit, us, [u_entry])
  +ts2 = List.append(&2, U32, ts, [4])
  +fs2 = List.append(&2, Ir.Bir.Func, fs, [entry])
  +tf = SRc.SRc.ensure_table(table_fns)
  +nms2 = List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(), List.append(&2, List<&2, Word(8n)>, nms, [Pg.Program.name.main()]))
  +c = VBP.VBP.linked_ctx_with_table(ea, 2, tf, ts2)
  +hcodes2: {Em.Emit.unit_codes(us2) == VBP.VBP.emit_funcs(fs2) : List<&2, List<&2, Word(8n)>>} =
    Equal.trans(List<&2, List<&2, Word(8n)>>,
      Em.Emit.unit_codes(us2),
      List.append(&2, List<&2, Word(8n)>, Em.Emit.unit_codes(us), Em.Emit.unit_codes([u_entry])),
      VBP.VBP.emit_funcs(fs2),
      SRcP.unit_codes_append(us, [u_entry]),
      Equal.trans(List<&2, List<&2, Word(8n)>>,
        List.append(&2, List<&2, Word(8n)>, Em.Emit.unit_codes(us), Em.Emit.unit_codes([u_entry])),
        List.append(&2, List<&2, Word(8n)>, VBP.VBP.emit_funcs(fs), VBP.VBP.emit_funcs([entry])),
        VBP.VBP.emit_funcs(fs2),
        Equal.trans(List<&2, List<&2, Word(8n)>>,
          List.append(&2, List<&2, Word(8n)>, Em.Emit.unit_codes(us), Em.Emit.unit_codes([u_entry])),
          List.append(&2, List<&2, Word(8n)>, VBP.VBP.emit_funcs(fs), Em.Emit.unit_codes([u_entry])),
          List.append(&2, List<&2, Word(8n)>, VBP.VBP.emit_funcs(fs), VBP.VBP.emit_funcs([entry])),
          Equal.cong(List<&2, List<&2, Word(8n)>>, List<&2, List<&2, Word(8n)>>,
            xs => List.append(&2, List<&2, Word(8n)>, xs, Em.Emit.unit_codes([u_entry])),
            Em.Emit.unit_codes(us), VBP.VBP.emit_funcs(fs), hcodes),
          Equal.cong(List<&2, List<&2, Word(8n)>>, List<&2, List<&2, Word(8n)>>,
            ys => List.append(&2, List<&2, Word(8n)>, VBP.VBP.emit_funcs(fs), ys),
            Em.Emit.unit_codes([u_entry]), VBP.VBP.emit_funcs([entry]), hu)),
        Equal.sym(List<&2, List<&2, Word(8n)>>, VBP.VBP.emit_funcs(fs2),
          List.append(&2, List<&2, Word(8n)>, VBP.VBP.emit_funcs(fs), VBP.VBP.emit_funcs([entry])),
          SRcP.emit_funcs_append(fs, [entry]))))
  +hlen2: {Nat.is_eq(List.length(&2, U32, ts2), List.length(&2, Ir.Bir.Func, fs2)) == True{} : Bool} =
    (%Equal.sym(Nat, List.length(&2, U32, ts2), 1n+List.length(&2, U32, ts), SRcP.len_append_one(U32, ts, 4)) :
       {Nat.is_eq(_, List.length(&2, Ir.Bir.Func, fs2)) == True{} : Bool};
     %Equal.sym(Nat, List.length(&2, Ir.Bir.Func, fs2), 1n+List.length(&2, Ir.Bir.Func, fs),
       SRcP.len_append_one(Ir.Bir.Func, fs, entry)) :
       {Nat.is_eq(1n+List.length(&2, U32, ts), _) == True{} : Bool}; hlen)
  +hok2 = SRcP.funcs_stmt_ok_append(fs, [entry], hok, SRcP.funcs_stmt_ok_one(entry, hok_e))
  +hwf2 = SRcP.user_funcs_wf_append(c, ts, fs, [4], [entry], hwf_user,
    SRcP.user_funcs_wf_one(c, 4, entry, SRcP.linked_ctx_is_ft4(ea, 2, table_fns, ts2), hwf_entry_stmt))
  +hfit2: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n),
             ET.EmitTable.link_with_table(3n+ea, 2, List.append(&2, U32, Rt.Rt.type_indices(), ts2),
               tf, Rt.Rt.bodies(entry_fn), us2, nms2)))) ==
           List.length(&2, Word(8n),
             ET.EmitTable.link_with_table(3n+ea, 2, List.append(&2, U32, Rt.Rt.type_indices(), ts2),
               tf, Rt.Rt.bodies(entry_fn), us2, nms2)) : Nat} =
    (%emax : {U32.to_nat(U32.from_nat(List.length(&2, Word(8n),
                ET.EmitTable.link_with_table(_, 2, List.append(&2, U32, Rt.Rt.type_indices(), ts2),
                  tf, Rt.Rt.bodies(entry_fn), us2, nms2)))) ==
              List.length(&2, Word(8n),
                ET.EmitTable.link_with_table(_, 2, List.append(&2, U32, Rt.Rt.type_indices(), ts2),
                  tf, Rt.Rt.bodies(entry_fn), us2, nms2)) : Nat}; hfit)
  %Equal.sym(Nat, Nat.max(3n, ma), 3n+ea, emax) :
    {Wn.Wasm.run_session(f,
      ET.EmitTable.link_with_table(_, 2, List.append(&2, U32, Rt.Rt.type_indices(), ts2),
        tf, Rt.Rt.bodies(entry_fn), us2, nms2),
      i, rs, eng) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome}
  VBP.VBP.link_with_table_session_in_subset(f, i, rs, eng, ea, 2, entry_fn, tf, ts2, fs2, us2, nms2,
    hcodes2, hlen2, hok2, hfit2, hfit_ty, {==},
    SRcP.ensure_table_typed_4(ts2, table_fns, hcl), hentry, hwf2)

# Theorem 2e: Universal SESSION `in_subset` (`Wasm.run_session != unsupported`) for
# ANY `SRc.link_unified` module via `VBP.link_with_table_session_in_subset`!
def SRcP.link_unified_session_in_subset(
  +f: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +eng: Wn.Wasm.Engine,
  +ma: Nat, +us: List<&2, BkEnd.CompiledUnit>, +ts: List<&2, U32>, +nms: List<&2, List<&2, Word(8n)>>,
  +fs: List<&2, Ir.Bir.Func>, +table_fns: List<&2, U32>, +main_fn: U32,
  +hcodes: {Em.Emit.unit_codes(us) == VBP.VBP.emit_funcs(fs) : List<&2, List<&2, Word(8n)>>},
  +hlen: {Nat.is_eq(List.length(&2, U32, ts), List.length(&2, Ir.Bir.Func, fs)) == True{} : Bool},
  +hok: {VBP.VBP.funcs_stmt_ok(fs) == True{} : Bool},
  +hfit: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), SRcP.unified_bytes(ma, us, ts, nms, table_fns, SRc.SRc.unified_entry_wrapper.body(True{}, main_fn))))) ==
          List.length(&2, Word(8n), SRcP.unified_bytes(ma, us, ts, nms, table_fns, SRc.SRc.unified_entry_wrapper.body(True{}, main_fn))) : Nat},
  +hfit_ty: {U32.to_nat(U32.from_nat(6n+Nat.sub(ma, 3n))) == 6n+Nat.sub(ma, 3n) : Nat},
  +hcl: {VBP.VBP.closures_typed_4(List.append(&2, U32, Rt.Rt.type_indices(), List.append(&2, U32, ts, [4])), table_fns) == True{} : Bool},
  +hentry: {Vd.Wasm.valid.func(
              VBP.VBP.linked_ctx_with_table(Nat.sub(ma, 3n), 2, SRc.SRc.ensure_table(table_fns), List.append(&2, U32, ts, [4])),
              U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))) ==
            Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>},
  +hmain_ty: {VBP.VBP.is_ft_i64(
                Vd.Wasm.valid.func(
                  VBP.VBP.linked_ctx_with_table(Nat.sub(ma, 3n), 2, SRc.SRc.ensure_table(table_fns), List.append(&2, U32, ts, [4])),
                  main_fn), 1n) == True{} : Bool},
  +hwf_user: {VBP.VBP.user_funcs_wf(
                VBP.VBP.linked_ctx_with_table(Nat.sub(ma, 3n), 2, SRc.SRc.ensure_table(table_fns), List.append(&2, U32, ts, [4])),
                ts, fs) == True{} : Bool}
) -> {Wn.Wasm.run_session(f, SRcP.unified_bytes(ma, us, ts, nms, table_fns, SRc.SRc.unified_entry_wrapper.body(True{}, main_fn)), i, rs, eng) !=
      Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome}:
  +hwf_e: {VBP.VBP.stmt_wf(
             Vd.Wasm.Ctx.func(VBP.VBP.linked_ctx_with_table(Nat.sub(ma, 3n), 2, SRc.SRc.ensure_table(table_fns), List.append(&2, U32, ts, [4])), [VBP.VBP.i64()]),
             SRcP.entry_locs(), SRc.SRc.unified_entry_body(main_fn)) == True{} : Bool} =
    (%SRcP.entry_locs_eq(main_fn) :
       {VBP.VBP.stmt_wf(
          Vd.Wasm.Ctx.func(VBP.VBP.linked_ctx_with_table(Nat.sub(ma, 3n), 2, SRc.SRc.ensure_table(table_fns), List.append(&2, U32, ts, [4])), [VBP.VBP.i64()]),
          _, SRc.SRc.unified_entry_body(main_fn)) == True{} : Bool};
     SRcP.unified_entry_wf(Nat.sub(ma, 3n), 2, table_fns, List.append(&2, U32, ts, [4]), main_fn, hmain_ty))
  SRcP.link_unified_session_in_subset.of(f, i, rs, eng, ma, us, ts, nms, fs, table_fns,
    SRc.SRc.unified_entry_wrapper.body(True{}, main_fn), SRc.SRc.unified_entry_body(main_fn),
    hcodes, SRcP.wrapper_unit_codes_eq(main_fn), hlen, hok, SRcP.unified_entry_stmt_ok(main_fn),
    hfit, hfit_ty, hcl, hentry, hwf_e, hwf_user)

# ==============================================================================
# 3. `CSim.exec` Fuel Monotonicity, `ExecTo` Algebra & Slot-520 Frame Laws
# ==============================================================================

def SRcP.step_done(st: Sm.Bir.Step) -> Bool:
  match st:
    case Sm.Bir.Step.not_done{}: False{}
    case _: True{}

def SRcP.exec_mono.seq_case(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +f1: Nat, +f2: Nat, +a: Ir.Bir.Stmt, +b: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +res: Sm.Bir.Step,
  r1: Sm.Bir.Step,
  er1: {CSim.CSim.exec(~on_call, ~on_call_ref, f1, a, regs, mem) == r1 : Sm.Bir.Step},
  h: {Sm.Sem.exec.seq_next(r1, rs2 => m2 => CSim.CSim.exec(~on_call, ~on_call_ref, f1, b, rs2, m2)) == res : Sm.Bir.Step},
  +hd: {SRcP.step_done(res) == True{} : Bool},
  iha: @+r:Sm.Bir.Step -> {CSim.CSim.exec(~on_call, ~on_call_ref, f1, a, regs, mem) == r : Sm.Bir.Step} ->
       {SRcP.step_done(r) == True{} : Bool} ->
       {CSim.CSim.exec(~on_call, ~on_call_ref, f2, a, regs, mem) == r : Sm.Bir.Step},
  ihb: @+rs2:List<&2, Word(64n)> -> @+m2:List<&2, Word(8n)> ->
       {CSim.CSim.exec(~on_call, ~on_call_ref, f1, b, rs2, m2) == res : Sm.Bir.Step} ->
       {SRcP.step_done(res) == True{} : Bool} ->
       {CSim.CSim.exec(~on_call, ~on_call_ref, f2, b, rs2, m2) == res : Sm.Bir.Step}
) -> {Sm.Sem.exec.seq_next(CSim.CSim.exec(~on_call, ~on_call_ref, f2, a, regs, mem),
        rs2 => m2 => CSim.CSim.exec(~on_call, ~on_call_ref, f2, b, rs2, m2)) == res : Sm.Bir.Step}:
  match r1:
    case Sm.Bir.Step.cont{+rs2, +m2}:
      +ha2 = iha(Sm.Bir.Step.cont{rs2, m2}, er1, {==})
      %Equal.sym(Sm.Bir.Step, CSim.CSim.exec(~on_call, ~on_call_ref, f2, a, regs, mem), Sm.Bir.Step.cont{rs2, m2}, ha2) :
        {Sm.Sem.exec.seq_next(_, rs3 => m3 => CSim.CSim.exec(~on_call, ~on_call_ref, f2, b, rs3, m3)) == res : Sm.Bir.Step}
      ihb(rs2, m2, h, hd)
    case Sm.Bir.Step.ret{+v, +m2}:
      +ha2 = iha(Sm.Bir.Step.ret{v, m2}, er1, {==})
      %Equal.sym(Sm.Bir.Step, CSim.CSim.exec(~on_call, ~on_call_ref, f2, a, regs, mem), Sm.Bir.Step.ret{v, m2}, ha2) :
        {Sm.Sem.exec.seq_next(_, rs3 => m3 => CSim.CSim.exec(~on_call, ~on_call_ref, f2, b, rs3, m3)) == res : Sm.Bir.Step}
      h
    case Sm.Bir.Step.halt{+st, +m2}:
      +ha2 = iha(Sm.Bir.Step.halt{st, m2}, er1, {==})
      %Equal.sym(Sm.Bir.Step, CSim.CSim.exec(~on_call, ~on_call_ref, f2, a, regs, mem), Sm.Bir.Step.halt{st, m2}, ha2) :
        {Sm.Sem.exec.seq_next(_, rs3 => m3 => CSim.CSim.exec(~on_call, ~on_call_ref, f2, b, rs3, m3)) == res : Sm.Bir.Step}
      h
    case Sm.Bir.Step.trap{}:
      +ha2 = iha(Sm.Bir.Step.trap{}, er1, {==})
      %Equal.sym(Sm.Bir.Step, CSim.CSim.exec(~on_call, ~on_call_ref, f2, a, regs, mem), Sm.Bir.Step.trap{}, ha2) :
        {Sm.Sem.exec.seq_next(_, rs3 => m3 => CSim.CSim.exec(~on_call, ~on_call_ref, f2, b, rs3, m3)) == res : Sm.Bir.Step}
      h
    case Sm.Bir.Step.not_done{}:
      SRcP.ft({Sm.Sem.exec.seq_next(CSim.CSim.exec(~on_call, ~on_call_ref, f2, a, regs, mem),
        rs2 => m2 => CSim.CSim.exec(~on_call, ~on_call_ref, f2, b, rs2, m2)) == res : Sm.Bir.Step},
        Equal.trans(Bool, False{}, SRcP.step_done(res), True{},
          Equal.cong(Sm.Bir.Step, Bool, x => SRcP.step_done(x), Sm.Bir.Step.not_done{}, res, h), hd))

def SRcP.exec_mono(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  f1: Nat, f2: Nat, +s: Ir.Bir.Stmt, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +res: Sm.Bir.Step,
  +hle: {Nat.is_le(f1, f2) == True{} : Bool},
  heq: {CSim.CSim.exec(~on_call, ~on_call_ref, f1, s, regs, mem) == res : Sm.Bir.Step},
  +hd: {SRcP.step_done(res) == True{} : Bool}
) -> {CSim.CSim.exec(~on_call, ~on_call_ref, f2, s, regs, mem) == res : Sm.Bir.Step}:
  match f1 f2:
    case 0n _:
      SRcP.ft({CSim.CSim.exec(~on_call, ~on_call_ref, f2, s, regs, mem) == res : Sm.Bir.Step},
        Equal.trans(Bool, False{}, SRcP.step_done(res), True{},
          Equal.cong(Sm.Bir.Step, Bool, x => SRcP.step_done(x), Sm.Bir.Step.not_done{}, res, heq), hd))
    case 1n+_ 0n:
      SRcP.ft({Sm.Bir.Step.not_done{} == res : Sm.Bir.Step}, hle)
    case 1n+(+p1) 1n+(+p2):
      match s:
        case Ir.Bir.Stmt.nop{}: heq
        case Ir.Bir.Stmt.seq{+a, +b}:
          SRcP.exec_mono.seq_case(~on_call, ~on_call_ref, p1, p2, a, b, regs, mem, res,
            CSim.CSim.exec(~on_call, ~on_call_ref, p1, a, regs, mem), {==}, heq, hd,
            r => hr => hdr => SRcP.exec_mono(~on_call, ~on_call_ref, p1, p2, a, regs, mem, r, hle, hr, hdr),
            rs2 => m2 => hb => hdb => SRcP.exec_mono(~on_call, ~on_call_ref, p1, p2, b, rs2, m2, res, hle, hb, hdb))
        case Ir.Bir.Stmt.set{_, _}: heq
        case Ir.Bir.Stmt.store64{_, _, _}: heq
        case Ir.Bir.Stmt.store32{_, _, _}: heq
        case Ir.Bir.Stmt.mem_copy{_, _, _}: heq
        case Ir.Bir.Stmt.if{+cond, +yes, +no}:
          SRcP.exec_mono(~on_call, ~on_call_ref, p1, p2,
            Sm.Sem.exec.if(Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)), yes, no),
            regs, mem, res, hle, heq, hd)
        case Ir.Bir.Stmt.while{+cond, +body}:
          SRcP.exec_mono(~on_call, ~on_call_ref, p1, p2,
            Sm.Sem.exec.if(Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)),
              Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, Ir.Bir.Stmt.nop{}),
            regs, mem, res, hle, heq, hd)
        case Ir.Bir.Stmt.call{_, _, _}: heq
        case Ir.Bir.Stmt.call_ref{_, _, _, _}: heq
        case Ir.Bir.Stmt.ret{_}: heq
        case Ir.Bir.Stmt.halt{_}: heq
        case Ir.Bir.Stmt.switch{_, _, _, _}: heq
        case Ir.Bir.Stmt.arm{_, _, _}: heq

# Existential-fuel execution witness for `CSim.exec`
def SRcP.ExecTo(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  s: Ir.Bir.Stmt,
  regs: List<&2, Word(64n)>,
  mem: List<&2, Word(8n)>,
  res: Sm.Bir.Step
) -> Type:
  Sigma<Nat, f => {CSim.CSim.exec(~on_call, ~on_call_ref, f, s, regs, mem) == res : Sm.Bir.Step}>

def SRcP.exec_seq(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +a: Ir.Bir.Stmt, +b: Ir.Bir.Stmt, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +regs1: List<&2, Word(64n)>, +mem1: List<&2, Word(8n)>, +out: Sm.Bir.Step,
  ea: SRcP.ExecTo(~on_call, ~on_call_ref, a, regs, mem, Sm.Bir.Step.cont{regs1, mem1}),
  eb: SRcP.ExecTo(~on_call, ~on_call_ref, b, regs1, mem1, out),
  +hd: {SRcP.step_done(out) == True{} : Bool}
) -> SRcP.ExecTo(~on_call, ~on_call_ref, Ir.Bir.Stmt.seq{a, b}, regs, mem, out):
  match ea eb:
    case Tuple{+fa, ha} Tuple{+fb, hb}:
      +fm = Nat.max(fa, fb)
      +ha2 = SRcP.exec_mono(~on_call, ~on_call_ref, fa, fm, a, regs, mem, Sm.Bir.Step.cont{regs1, mem1},
        SRcP.nat_le_max_l(fa, fb), ha, {==})
      +hb2 = SRcP.exec_mono(~on_call, ~on_call_ref, fb, fm, b, regs1, mem1, out,
        SRcP.nat_le_max_r(fa, fb), hb, hd)
      Tuple{1n+fm,
        (%Equal.sym(Sm.Bir.Step, CSim.CSim.exec(~on_call, ~on_call_ref, fm, a, regs, mem), Sm.Bir.Step.cont{regs1, mem1}, ha2) :
           {Sm.Sem.exec.seq_next(_, rs2 => m2 => CSim.CSim.exec(~on_call, ~on_call_ref, fm, b, rs2, m2)) == out : Sm.Bir.Step};
         hb2)}

def SRcP.exec_seq_ret(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +a: Ir.Bir.Stmt, +b: Ir.Bir.Stmt, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +v: Word(64n), +mem1: List<&2, Word(8n)>,
  ea: SRcP.ExecTo(~on_call, ~on_call_ref, a, regs, mem, Sm.Bir.Step.ret{v, mem1})
) -> SRcP.ExecTo(~on_call, ~on_call_ref, Ir.Bir.Stmt.seq{a, b}, regs, mem, Sm.Bir.Step.ret{v, mem1}):
  match ea:
    case Tuple{+fa, ha}:
      Tuple{1n+fa,
        (%Equal.sym(Sm.Bir.Step, CSim.CSim.exec(~on_call, ~on_call_ref, fa, a, regs, mem), Sm.Bir.Step.ret{v, mem1}, ha) :
           {Sm.Sem.exec.seq_next(_, rs2 => m2 => CSim.CSim.exec(~on_call, ~on_call_ref, fa, b, rs2, m2)) == Sm.Bir.Step.ret{v, mem1} : Sm.Bir.Step};
         {==})}

def SRcP.exec_seq_halt(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +a: Ir.Bir.Stmt, +b: Ir.Bir.Stmt, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +st: U32, +mem1: List<&2, Word(8n)>,
  ea: SRcP.ExecTo(~on_call, ~on_call_ref, a, regs, mem, Sm.Bir.Step.halt{st, mem1})
) -> SRcP.ExecTo(~on_call, ~on_call_ref, Ir.Bir.Stmt.seq{a, b}, regs, mem, Sm.Bir.Step.halt{st, mem1}):
  match ea:
    case Tuple{+fa, ha}:
      Tuple{1n+fa,
        (%Equal.sym(Sm.Bir.Step, CSim.CSim.exec(~on_call, ~on_call_ref, fa, a, regs, mem), Sm.Bir.Step.halt{st, mem1}, ha) :
           {Sm.Sem.exec.seq_next(_, rs2 => m2 => CSim.CSim.exec(~on_call, ~on_call_ref, fa, b, rs2, m2)) == Sm.Bir.Step.halt{st, mem1} : Sm.Bir.Step};
         {==})}

def SRcP.exec_if_true(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +cond: Ir.Bir.Expr, +yes: Ir.Bir.Stmt, +no: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +out: Sm.Bir.Step,
  hc: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)) == True{} : Bool},
  ey: SRcP.ExecTo(~on_call, ~on_call_ref, yes, regs, mem, out)
) -> SRcP.ExecTo(~on_call, ~on_call_ref, Ir.Bir.Stmt.if{cond, yes, no}, regs, mem, out):
  match ey:
    case Tuple{+fy, hy}:
      Tuple{1n+fy,
        (%Equal.sym(Bool, Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)), True{}, hc) :
           {CSim.CSim.exec(~on_call, ~on_call_ref, fy, Sm.Sem.exec.if(_, yes, no), regs, mem) == out : Sm.Bir.Step};
         hy)}

def SRcP.exec_if_false(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +cond: Ir.Bir.Expr, +yes: Ir.Bir.Stmt, +no: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +out: Sm.Bir.Step,
  hc: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)) == False{} : Bool},
  en: SRcP.ExecTo(~on_call, ~on_call_ref, no, regs, mem, out)
) -> SRcP.ExecTo(~on_call, ~on_call_ref, Ir.Bir.Stmt.if{cond, yes, no}, regs, mem, out):
  match en:
    case Tuple{+fn, hn}:
      Tuple{1n+fn,
        (%Equal.sym(Bool, Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)), False{}, hc) :
           {CSim.CSim.exec(~on_call, ~on_call_ref, fn, Sm.Sem.exec.if(_, yes, no), regs, mem) == out : Sm.Bir.Step};
         hn)}

# Slot-520 (`session_k`) address & memory frame laws
def SRcP.addr32_520() -> {Sm.Sem.addr32(Lw.Lower.w64(520), 0) == 520n : Nat}:
  {==}

def SRcP.load64_store64_520(+mem: List<&2, Word(8n)>, +v: Word(64n)) ->
  {Sm.Sem.load64(Sm.Sem.store64(mem, 520n, v), 520n) == v : Word(64n)}:
  Bp.BirP.load64_store64_same(mem, 520n, v)

def SRcP.byte_get_store_gt(n: Nat, +mem: List<&2, Word(8n)>, +start: Nat, +c: Nat, +w: Word(Nat.mul(n, 8n)),
  +hge: {Nat.is_le(Nat.add(start, n), c) == True{} : Bool}
) -> {Sm.Sem.byte_get(Sm.Sem.store_le(n, mem, start, w), c) == Sm.Sem.byte_get(mem, c) : Word(8n)}:
  match n w:
    case 0n _: {==}
    case 1n+(+p) w0:
      +lo = Sd.Word.low(8n, Nat.mul(p, 8n), w0)
      +hi = Sd.Word.high(8n, Nat.mul(p, 8n), w0)
      +hge_next: {Nat.is_le(Nat.add(1n+start, p), c) == True{} : Bool} =
        (%Sim.Sim.nat_add_succ_r(start, p) : {Nat.is_le(_, c) == True{} : Bool}; hge)
      +hlt: {Nat.is_lt(start, c) == True{} : Bool} =
        CSim.CSim.nat_lt_of_lt_le(start, Nat.add(start, 1n+p), c, CSim.CSim.nat_lt_add_succ(start, p), hge)
      Equal.trans(Word(8n),
        Sm.Sem.byte_get(Sm.Sem.store_le(p, Sm.Sem.byte_set(mem, start, lo), 1n+start, hi), c),
        Sm.Sem.byte_get(Sm.Sem.byte_set(mem, start, lo), c),
        Sm.Sem.byte_get(mem, c),
        SRcP.byte_get_store_gt(p, Sm.Sem.byte_set(mem, start, lo), 1n+start, c, hi, hge_next),
        Bp.BirP.byte_get_set_other(mem, start, c, lo)(CSim.CSim.nat_ne_of_lt(start, c, hlt)))

# Storing `session_k` at `mem[520..528]` never touches output header `mem[0..8]`
def SRcP.store64_520_preserves_below(+mem: List<&2, Word(8n)>, +v: Word(64n), +c: Nat,
  hlt: {Nat.is_lt(c, 520n) == True{} : Bool}
) -> {Sm.Sem.byte_get(Sm.Sem.store64(mem, 520n, v), c) == Sm.Sem.byte_get(mem, c) : Word(8n)}:
  Bp.BirP.byte_get_store_lt(8n, mem, 520n, c, v)(hlt)

# Storing `session_k` at `mem[520..528]` never touches heap bytes `addr >= 528` (all heap >= 65536)
def SRcP.store64_520_preserves_above(+mem: List<&2, Word(8n)>, +v: Word(64n), +c: Nat,
  hge: {Nat.is_le(528n, c) == True{} : Bool}
) -> {Sm.Sem.byte_get(Sm.Sem.store64(mem, 520n, v), c) == Sm.Sem.byte_get(mem, c) : Word(8n)}:
  SRcP.byte_get_store_gt(8n, mem, 520n, c, v, hge)

# Storing `session_k` at `mem[520..528]` preserves any `load_le` at `addr >= 528`
def SRcP.load_le_store64_520_above(k: Nat, +mem: List<&2, Word(8n)>, +v: Word(64n), +addr: Nat,
  +hge: {Nat.is_le(528n, addr) == True{} : Bool}
) -> {Sm.Sem.load_le(k, Sm.Sem.store64(mem, 520n, v), addr) == Sm.Sem.load_le(k, mem, addr) : Word(Nat.mul(k, 8n))}:
  match k:
    case 0n: {==}
    case 1n+(+p):
      +h1 = SRcP.store64_520_preserves_above(mem, v, addr, hge)
      +h2 = SRcP.load_le_store64_520_above(p, mem, v, 1n+addr, CSim.CSim.nat_le_succ_r(528n, addr, hge))
      %Equal.sym(Word(8n), Sm.Sem.byte_get(Sm.Sem.store64(mem, 520n, v), addr), Sm.Sem.byte_get(mem, addr), h1) :
        {Sd.Word.cat(8n, Nat.mul(p, 8n), _, Sm.Sem.load_le(p, Sm.Sem.store64(mem, 520n, v), 1n+addr)) ==
         Sd.Word.cat(8n, Nat.mul(p, 8n), Sm.Sem.byte_get(mem, addr), Sm.Sem.load_le(p, mem, 1n+addr)) : Word(Nat.add(8n, Nat.mul(p, 8n)))}
      Equal.cong(Word(Nat.mul(p, 8n)), Word(Nat.add(8n, Nat.mul(p, 8n))),
        r => Sd.Word.cat(8n, Nat.mul(p, 8n), Sm.Sem.byte_get(mem, addr), r),
        Sm.Sem.load_le(p, Sm.Sem.store64(mem, 520n, v), 1n+addr), Sm.Sem.load_le(p, mem, 1n+addr), h2)

def SRcP.load32_store64_520_above(+mem: List<&2, Word(8n)>, +v: Word(64n), +addr: Nat,
  hge: {Nat.is_le(528n, addr) == True{} : Bool}
) -> {Sm.Sem.load32(Sm.Sem.store64(mem, 520n, v), addr) == Sm.Sem.load32(mem, addr) : Word(64n)}:
  Equal.cong(Word(32n), Word(64n), w => Sd.Word.pad(32n, 32n, w),
    Sm.Sem.load_le(4n, Sm.Sem.store64(mem, 520n, v), addr), Sm.Sem.load_le(4n, mem, addr),
    SRcP.load_le_store64_520_above(4n, mem, v, addr, hge))

def SRcP.load64_store64_520_above(+mem: List<&2, Word(8n)>, +v: Word(64n), +addr: Nat,
  hge: {Nat.is_le(528n, addr) == True{} : Bool}
) -> {Sm.Sem.load64(Sm.Sem.store64(mem, 520n, v), addr) == Sm.Sem.load64(mem, addr) : Word(64n)}:
  SRcP.load_le_store64_520_above(8n, mem, v, addr, hge)

# ==============================================================================
# 4. Bir Operational Semantics (`CSim.exec`) of `SRc.unified_entry_body`
# ==============================================================================

def SRcP.w64_bool_nonzero(b: Bool) -> {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(b)) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def SRcP.w64_and_bool(a: Bool, b: Bool) ->
  {Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.w64_bool(a), Sm.Sem.w64_bool(b))) == Bool.and(a, b) : Bool}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

# Heap node predicates matching `Lower.emit_check_tup` & `SRc.emit_check_closure`
def SRcP.is_heap_ptr(+v: Word(64n)) -> Bool:
  Sd.Word.is_zero(64n, Word.and(64n, v, Lw.Lower.w64(7))) && Bool.not(Sd.Word.is_zero(64n, v))

def SRcP.is_q1_tup(+mem: List<&2, Word(8n)>, +v: Word(64n)) -> Bool:
  SRcP.is_heap_ptr(v) &&
    Cmp.is_eq(Word.cmp(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0)), Lw.Lower.w64(Lw.Lower.tup_q1_lo())))

def SRcP.is_closure(+mem: List<&2, Word(8n)>, +v: Word(64n)) -> Bool:
  SRcP.is_heap_ptr(v) &&
    Cmp.is_eq(Word.cmp(64n, Sm.Sem.shr_n(24n, Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0))),
      Lw.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{}))))

def SRcP.eval_is_ptr_eq(+v: Word(64n)) ->
  {Sm.Sem.is_nonzero(Word.and(64n,
     Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Word.and(64n, v, Lw.Lower.w64(7)))),
     Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, v, Word.zero(64n))))))) ==
   SRcP.is_heap_ptr(v) : Bool}:
  SRcP.w64_and_bool(Sd.Word.is_zero(64n, Word.and(64n, v, Lw.Lower.w64(7))),
    Bool.not(Sd.Word.is_zero(64n, v)))

# Guard operational lemmas
def SRcP.check_tup_ok(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +r: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +htup: {SRcP.is_q1_tup(mem, Sm.Sem.reg_get(regs, r)) == True{} : Bool}
) -> SRcP.ExecTo(~on_call, ~on_call_ref, Lw.Lower.emit_check_tup(r), regs, mem, Sm.Bir.Step.cont{regs, mem}):
  +v = Sm.Sem.reg_get(regs, r)
  +hptr = SRcP.and_l(SRcP.is_heap_ptr(v),
    Cmp.is_eq(Word.cmp(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0)), Lw.Lower.w64(Lw.Lower.tup_q1_lo()))), htup)
  +hhdr = SRcP.and_r(SRcP.is_heap_ptr(v),
    Cmp.is_eq(Word.cmp(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0)), Lw.Lower.w64(Lw.Lower.tup_q1_lo()))), htup)
  +hc1 = Equal.trans(Bool,
    Sm.Sem.is_nonzero(Word.and(64n,
      Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Word.and(64n, v, Lw.Lower.w64(7)))),
      Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, v, Word.zero(64n))))))),
    SRcP.is_heap_ptr(v), True{}, SRcP.eval_is_ptr_eq(v), hptr)
  +hc2 = Equal.trans(Bool,
    Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0)), Lw.Lower.w64(Lw.Lower.tup_q1_lo()))))),
    Cmp.is_eq(Word.cmp(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0)), Lw.Lower.w64(Lw.Lower.tup_q1_lo()))),
    True{},
    SRcP.w64_bool_nonzero(Cmp.is_eq(Word.cmp(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0)), Lw.Lower.w64(Lw.Lower.tup_q1_lo())))),
    hhdr)
  SRcP.exec_if_true(~on_call, ~on_call_ref,
    Ir.Bir.Expr.op{Ir.Bir.Op.and{},
      Ir.Bir.Expr.eqz{Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{r}, Ir.Bir.Expr.const64{Lw.Lower.w64(7)}}},
      Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{r}, Ir.Bir.Expr.const64{Word.zero(64n)}}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{r}, 0}, Ir.Bir.Expr.const64{Lw.Lower.w64(Lw.Lower.tup_q1_lo())}},
      Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.halt{2}},
    Ir.Bir.Stmt.halt{2}, regs, mem, Sm.Bir.Step.cont{regs, mem}, hc1,
    SRcP.exec_if_true(~on_call, ~on_call_ref,
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{r}, 0}, Ir.Bir.Expr.const64{Lw.Lower.w64(Lw.Lower.tup_q1_lo())}},
      Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.halt{2}, regs, mem, Sm.Bir.Step.cont{regs, mem}, hc2,
      Tuple{1n, {==}}))

def SRcP.expect_eq_ok(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +lhs: Ir.Bir.Expr, +rhs: Ir.Bir.Expr, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +heq: {Sm.Sem.eval_expr(lhs, regs, mem) == Sm.Sem.eval_expr(rhs, regs, mem) : Word(64n)}
) -> SRcP.ExecTo(~on_call, ~on_call_ref, Lw.Lower.emit_expect_eq(lhs, rhs), regs, mem, Sm.Bir.Step.cont{regs, mem}):
  +lv = Sm.Sem.eval_expr(lhs, regs, mem)
  +rv = Sm.Sem.eval_expr(rhs, regs, mem)
  +hcmp: {Cmp.is_eq(Word.cmp(64n, lv, rv)) == True{} : Bool} =
    (%Equal.sym(Word(64n), lv, rv, heq) : {Cmp.is_eq(Word.cmp(64n, _, rv)) == True{} : Bool};
     Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(64n, rv, rv), EQ{}, VBP.VBP.word_cmp_refl(64n, rv)))
  +hc = Equal.trans(Bool, Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, lv, rv)))),
    Cmp.is_eq(Word.cmp(64n, lv, rv)), True{}, SRcP.w64_bool_nonzero(Cmp.is_eq(Word.cmp(64n, lv, rv))), hcmp)
  SRcP.exec_if_true(~on_call, ~on_call_ref, Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lhs, rhs},
    Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.halt{2}, regs, mem, Sm.Bir.Step.cont{regs, mem}, hc, Tuple{1n, {==}})

def SRcP.check_closure_ok(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +r: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hclos: {SRcP.is_closure(mem, Sm.Sem.reg_get(regs, r)) == True{} : Bool}
) -> SRcP.ExecTo(~on_call, ~on_call_ref, SRc.SRc.emit_check_closure(r), regs, mem, Sm.Bir.Step.cont{regs, mem}):
  +v = Sm.Sem.reg_get(regs, r)
  +hptr = SRcP.and_l(SRcP.is_heap_ptr(v),
    Cmp.is_eq(Word.cmp(64n, Sm.Sem.shr_n(24n, Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0))),
      Lw.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{})))), hclos)
  +hkind = SRcP.and_r(SRcP.is_heap_ptr(v),
    Cmp.is_eq(Word.cmp(64n, Sm.Sem.shr_n(24n, Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0))),
      Lw.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{})))), hclos)
  +hc1 = Equal.trans(Bool,
    Sm.Sem.is_nonzero(Word.and(64n,
      Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Word.and(64n, v, Lw.Lower.w64(7)))),
      Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, v, Word.zero(64n))))))),
    SRcP.is_heap_ptr(v), True{}, SRcP.eval_is_ptr_eq(v), hptr)
  +hc2 = Equal.trans(Bool,
    Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n,
      Sm.Sem.shr_n(24n, Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0))),
      Lw.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{})))))),
    Cmp.is_eq(Word.cmp(64n, Sm.Sem.shr_n(24n, Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0))),
      Lw.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{})))),
    True{},
    SRcP.w64_bool_nonzero(Cmp.is_eq(Word.cmp(64n, Sm.Sem.shr_n(24n, Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0))),
      Lw.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{}))))),
    hkind)
  SRcP.exec_if_true(~on_call, ~on_call_ref,
    Ir.Bir.Expr.op{Ir.Bir.Op.and{},
      Ir.Bir.Expr.eqz{Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{r}, Ir.Bir.Expr.const64{Lw.Lower.w64(7)}}},
      Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{r}, Ir.Bir.Expr.const64{Word.zero(64n)}}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
        Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{r}, 0}, Ir.Bir.Expr.const64{Lw.Lower.w64(24)}},
        Ir.Bir.Expr.const64{Lw.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{}))}},
      Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.halt{2}},
    Ir.Bir.Stmt.halt{2}, regs, mem, Sm.Bir.Step.cont{regs, mem}, hc1,
    SRcP.exec_if_true(~on_call, ~on_call_ref,
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
        Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{r}, 0}, Ir.Bir.Expr.const64{Lw.Lower.w64(24)}},
        Ir.Bir.Expr.const64{Lw.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{}))}},
      Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.halt{2}, regs, mem, Sm.Bir.Step.cont{regs, mem}, hc2,
      Tuple{1n, {==}}))

def SRcP.out_stmt(lo: Lw.LowerOut) -> Ir.Bir.Stmt:
  match lo:
    case Lw.LowerOut{_, s, _, _, _}: s

# `SRc.open_app_stmt(3n, 2n, 4n, 11n)` operational lemma: validates closure in reg 3,
# loads `table_idx = load64(k, 8)`, and invokes `on_call_ref(low32(table_idx), 4, [k, arg], mem)`!
def SRcP.open_app_ret(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +res: Word(64n), +mem2: List<&2, Word(8n)>,
  +hclos: {SRcP.is_closure(mem, Sm.Sem.reg_get(regs, 3n)) == True{} : Bool},
  +hcall: {on_call_ref(
             U32{Sd.Word.low(32n, 32n, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, 3n), 8)))},
             4, [Sm.Sem.reg_get(regs, 3n), Sm.Sem.reg_get(regs, 2n)], mem) ==
           Sm.Bir.Step.ret{res, mem2} : Sm.Bir.Step}
) -> Sigma<List<&2, Word(64n)>, regs2 =>
       SRcP.ExecTo(~on_call, ~on_call_ref, SRc.SRc.open_app_stmt(3n, 2n, 4n, 11n), regs, mem, Sm.Bir.Step.cont{regs2, mem2}) &
       {Sm.Sem.reg_get(regs2, 4n) == res : Word(64n)}>:
  +k = Sm.Sem.reg_get(regs, 3n)
  +arg = Sm.Sem.reg_get(regs, 2n)
  +tidx = Sm.Sem.load64(mem, Sm.Sem.addr32(k, 8))
  +r1 = Sm.Sem.reg_set(regs, 11n, tidx)
  +r2 = Sm.Sem.reg_set(r1, 12n, res)
  +r3 = Sm.Sem.reg_set(r2, 4n, res)
  +eg11 = Bp.BirP.reg_get_set_same(regs, 11n, tidx)
  +eg3 = Bp.BirP.reg_get_set_other(regs, 11n, 3n, tidx)({==})
  +eg2 = Bp.BirP.reg_get_set_other(regs, 11n, 2n, tidx)({==})
  +eg12 = Bp.BirP.reg_get_set_same(r1, 12n, res)
  +eg4 = Bp.BirP.reg_get_set_same(r2, 4n, res)
  +hptr = SRcP.and_l(SRcP.is_heap_ptr(k),
    Cmp.is_eq(Word.cmp(64n, Sm.Sem.shr_n(24n, Sm.Sem.load32(mem, Sm.Sem.addr32(k, 0))),
      Lw.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{})))), hclos)
  +hkind = SRcP.and_r(SRcP.is_heap_ptr(k),
    Cmp.is_eq(Word.cmp(64n, Sm.Sem.shr_n(24n, Sm.Sem.load32(mem, Sm.Sem.addr32(k, 0))),
      Lw.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{})))), hclos)
  +hc1 = Equal.trans(Bool,
    Sm.Sem.is_nonzero(Word.and(64n,
      Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Word.and(64n, k, Lw.Lower.w64(7)))),
      Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, k, Word.zero(64n))))))),
    SRcP.is_heap_ptr(k), True{}, SRcP.eval_is_ptr_eq(k), hptr)
  +hc2 = Equal.trans(Bool,
    Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n,
      Sm.Sem.shr_n(24n, Sm.Sem.load32(mem, Sm.Sem.addr32(k, 0))),
      Lw.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{})))))),
    Cmp.is_eq(Word.cmp(64n, Sm.Sem.shr_n(24n, Sm.Sem.load32(mem, Sm.Sem.addr32(k, 0))),
      Lw.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{})))),
    True{},
    SRcP.w64_bool_nonzero(Cmp.is_eq(Word.cmp(64n, Sm.Sem.shr_n(24n, Sm.Sem.load32(mem, Sm.Sem.addr32(k, 0))),
      Lw.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{}))))),
    hkind)
  +ecref: {CSim.CSim.exec(~on_call, ~on_call_ref, 1n,
             Ir.Bir.Stmt.call_ref{Ir.Bir.Expr.get{11n}, 4, [Ir.Bir.Expr.get{3n}, Ir.Bir.Expr.get{2n}], 12n}, r1, mem) ==
           Sm.Bir.Step.cont{r2, mem2} : Sm.Bir.Step} =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(r1, 11n), tidx, eg11) :
       {Sm.Sem.exec.call_done(12n, r1, on_call_ref(U32{Sd.Word.low(32n, 32n, _)}, 4, [Sm.Sem.reg_get(r1, 3n), Sm.Sem.reg_get(r1, 2n)], mem)) ==
        Sm.Bir.Step.cont{r2, mem2} : Sm.Bir.Step};
     %Equal.sym(Word(64n), Sm.Sem.reg_get(r1, 3n), k, eg3) :
       {Sm.Sem.exec.call_done(12n, r1, on_call_ref(U32{Sd.Word.low(32n, 32n, tidx)}, 4, [_, Sm.Sem.reg_get(r1, 2n)], mem)) ==
        Sm.Bir.Step.cont{r2, mem2} : Sm.Bir.Step};
     %Equal.sym(Word(64n), Sm.Sem.reg_get(r1, 2n), arg, eg2) :
       {Sm.Sem.exec.call_done(12n, r1, on_call_ref(U32{Sd.Word.low(32n, 32n, tidx)}, 4, [k, _], mem)) ==
        Sm.Bir.Step.cont{r2, mem2} : Sm.Bir.Step};
     %Equal.sym(Sm.Bir.Step, on_call_ref(U32{Sd.Word.low(32n, 32n, tidx)}, 4, [k, arg], mem), Sm.Bir.Step.ret{res, mem2}, hcall) :
       {Sm.Sem.exec.call_done(12n, r1, _) == Sm.Bir.Step.cont{r2, mem2} : Sm.Bir.Step};
     {==})
  edocal = SRcP.exec_seq(~on_call, ~on_call_ref,
    Ir.Bir.Stmt.set{11n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n}, 8}},
    Ir.Bir.Stmt.call_ref{Ir.Bir.Expr.get{11n}, 4, [Ir.Bir.Expr.get{3n}, Ir.Bir.Expr.get{2n}], 12n},
    regs, mem, r1, mem, Sm.Bir.Step.cont{r2, mem2},
    Tuple{1n, {==}}, Tuple{1n, ecref}, {==})
  eopen = SRcP.exec_if_true(~on_call, ~on_call_ref,
    Ir.Bir.Expr.op{Ir.Bir.Op.and{},
      Ir.Bir.Expr.eqz{Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{3n}, Ir.Bir.Expr.const64{Lw.Lower.w64(7)}}},
      Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{3n}, Ir.Bir.Expr.const64{Word.zero(64n)}}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
        Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{3n}, 0}, Ir.Bir.Expr.const64{Lw.Lower.w64(24)}},
        Ir.Bir.Expr.const64{Lw.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{}))}},
      Ir.Bir.do([
        Ir.Bir.Stmt.set{11n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n}, 8}},
        Ir.Bir.Stmt.call_ref{Ir.Bir.Expr.get{11n}, 4, [Ir.Bir.Expr.get{3n}, Ir.Bir.Expr.get{2n}], 12n}
      ]),
      Ir.Bir.Stmt.halt{2}},
    Ir.Bir.Stmt.halt{2}, regs, mem, Sm.Bir.Step.cont{r2, mem2}, hc1,
    SRcP.exec_if_true(~on_call, ~on_call_ref,
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
        Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{3n}, 0}, Ir.Bir.Expr.const64{Lw.Lower.w64(24)}},
        Ir.Bir.Expr.const64{Lw.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{}))}},
      Ir.Bir.do([
        Ir.Bir.Stmt.set{11n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n}, 8}},
        Ir.Bir.Stmt.call_ref{Ir.Bir.Expr.get{11n}, 4, [Ir.Bir.Expr.get{3n}, Ir.Bir.Expr.get{2n}], 12n}
      ]),
      Ir.Bir.Stmt.halt{2}, regs, mem, Sm.Bir.Step.cont{r2, mem2}, hc2, edocal))
  +eset4: {CSim.CSim.exec(~on_call, ~on_call_ref, 1n, Ir.Bir.Stmt.set{4n, Ir.Bir.Expr.get{12n}}, r2, mem2) ==
           Sm.Bir.Step.cont{r3, mem2} : Sm.Bir.Step} =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(r2, 12n), res, eg12) :
       {Sm.Bir.Step.cont{Sm.Sem.reg_set(r2, 4n, _), mem2} == Sm.Bir.Step.cont{r3, mem2} : Sm.Bir.Step}; {==})
  Tuple{r3,
    (SRcP.exec_seq(~on_call, ~on_call_ref,
       SRcP.out_stmt(Lw.Lower.emit_open_app(3n, 2n, 11n)),
       Ir.Bir.Stmt.set{4n, Ir.Bir.Expr.get{12n}},
       regs, mem, r2, mem2, Sm.Bir.Step.cont{r3, mem2},
       eopen, Tuple{1n, eset4}, {==}),
     eg4)}

# Structured heap-value witnesses for `Do{req, k}` and plain byte-list roots
type SRcP.DoNode<mem: List<&2, Word(8n)>, res: Word(64n), req: Word(64n), k: Word(64n)> is Data:
  SRcP.DoNode.mk{
    fs1: Word(64n),
    fs2: Word(64n),
    hres_nz: {Sd.Word.is_zero(64n, res) == False{} : Bool},
    hres_tup: {SRcP.is_q1_tup(mem, res) == True{} : Bool},
    htag_do: {Sm.Sem.load64(mem, Sm.Sem.addr32(res, 8)) ==
              Vl.Val.pack_imm(Lw.Lower.w64(Lw.Lower.lab.do()), Vl.Val.tag.lab()) : Word(64n)},
    hfs1_eq: {Sm.Sem.load64(mem, Sm.Sem.addr32(res, 16)) == fs1 : Word(64n)},
    hfs1_tup: {SRcP.is_q1_tup(mem, fs1) == True{} : Bool},
    hreq_eq: {Sm.Sem.load64(mem, Sm.Sem.addr32(fs1, 8)) == req : Word(64n)},
    hfs2_eq: {Sm.Sem.load64(mem, Sm.Sem.addr32(fs1, 16)) == fs2 : Word(64n)},
    hfs2_tup: {SRcP.is_q1_tup(mem, fs2) == True{} : Bool},
    hk_eq: {Sm.Sem.load64(mem, Sm.Sem.addr32(fs2, 8)) == k : Word(64n)},
    hunit_eq: {Sm.Sem.load64(mem, Sm.Sem.addr32(fs2, 16)) ==
               Vl.Val.pack_imm(Lw.Lower.w64(Lw.Lower.lab.unit()), Vl.Val.tag.lab()) : Word(64n)},
    hk_clos: {SRcP.is_closure(mem, k) == True{} : Bool}
  }

type SRcP.PlainBytesRoot<mem: List<&2, Word(8n)>, res: Word(64n)> is Data:
  SRcP.PlainBytesRoot.mk{
    hres_nz: {Sd.Word.is_zero(64n, res) == False{} : Bool},
    hres_tup: {SRcP.is_q1_tup(mem, res) == True{} : Bool},
    htag_ne_do: {Cmp.is_eq(Word.cmp(64n,
                   Sm.Sem.load64(mem, Sm.Sem.addr32(res, 8)),
                   Vl.Val.pack_imm(Lw.Lower.w64(Lw.Lower.lab.do()), Vl.Val.tag.lab()))) == False{} : Bool}
  }

# Concrete disjointness: `Nil` (id 3) and `Con` (id 4) are both strictly != `Do` (id 8)!
def SRcP.nil_tag_ne_do() ->
  {Cmp.is_eq(Word.cmp(64n,
     Vl.Val.pack_imm(Lw.Lower.w64(Lw.Lower.lab.nil()), Vl.Val.tag.lab()),
     Vl.Val.pack_imm(Lw.Lower.w64(Lw.Lower.lab.do()), Vl.Val.tag.lab()))) == False{} : Bool}:
  {==}

def SRcP.con_tag_ne_do() ->
  {Cmp.is_eq(Word.cmp(64n,
     Vl.Val.pack_imm(Lw.Lower.w64(Lw.Lower.lab.con()), Vl.Val.tag.lab()),
     Vl.Val.pack_imm(Lw.Lower.w64(Lw.Lower.lab.do()), Vl.Val.tag.lab()))) == False{} : Bool}:
  {==}

# Helper: `SRc.handle_bytes_stmt()` executes to `Bir.Step.ret{0, mem_fin}` with `mem[520] == 0`!
def SRcP.handle_bytes_exec(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +regs_enc: List<&2, Word(64n)>, +mem_enc: List<&2, Word(8n)>, +mem_fin: List<&2, Word(8n)>,
  henc: SRcP.ExecTo(~on_call, ~on_call_ref,
          Rc.Rc.emit_encode_bytes_fast(4n, 9n, 10n, 11n),
          regs, Sm.Sem.store64(mem, 520n, Word.zero(64n)),
          Sm.Bir.Step.cont{regs_enc, mem_enc}),
  +hreg4_pres: {Sm.Sem.reg_get(regs_enc, 4n) == Sm.Sem.reg_get(regs, 4n) : Word(64n)},
  +hdec: {on_call(Em.Emit.fn.rt_dec(), [Sm.Sem.reg_get(regs, 4n)], mem_enc) ==
          Sm.Bir.Step.ret{Word.zero(64n), mem_fin} : Sm.Bir.Step}
) -> SRcP.ExecTo(~on_call, ~on_call_ref, SRc.SRc.handle_bytes_stmt(), regs, mem,
       Sm.Bir.Step.ret{Word.zero(64n), mem_fin}):
  +mem_clr = Sm.Sem.store64(mem, 520n, Word.zero(64n))
  +r_dec = Sm.Sem.reg_set(regs_enc, 11n, Word.zero(64n))
  +e_clr: {CSim.CSim.exec(~on_call, ~on_call_ref, 1n,
             Ir.Bir.Stmt.store64{SRc.SRc.slot_addr(), SRc.SRc.slot_off(), Ir.Bir.Expr.const64{Word.zero(64n)}},
             regs, mem) == Sm.Bir.Step.cont{regs, mem_clr} : Sm.Bir.Step} = {==}
  +e_dec: {CSim.CSim.exec(~on_call, ~on_call_ref, 1n, Rc.Rc.emit_dec(4n, 11n), regs_enc, mem_enc) ==
           Sm.Bir.Step.cont{r_dec, mem_fin} : Sm.Bir.Step} =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs_enc, 4n), Sm.Sem.reg_get(regs, 4n), hreg4_pres) :
       {Sm.Sem.exec.call_done(11n, regs_enc, on_call(Em.Emit.fn.rt_dec(), [_], mem_enc)) == Sm.Bir.Step.cont{r_dec, mem_fin} : Sm.Bir.Step};
     %Equal.sym(Sm.Bir.Step, on_call(Em.Emit.fn.rt_dec(), [Sm.Sem.reg_get(regs, 4n)], mem_enc),
       Sm.Bir.Step.ret{Word.zero(64n), mem_fin}, hdec) :
       {Sm.Sem.exec.call_done(11n, regs_enc, _) == Sm.Bir.Step.cont{r_dec, mem_fin} : Sm.Bir.Step};
     {==})
  SRcP.exec_seq(~on_call, ~on_call_ref,
    Ir.Bir.Stmt.store64{SRc.SRc.slot_addr(), SRc.SRc.slot_off(), Ir.Bir.Expr.const64{Word.zero(64n)}},
    Ir.Bir.do([Rc.Rc.emit_encode_bytes_fast(4n, 9n, 10n, 11n), Rc.Rc.emit_dec(4n, 11n), Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}]),
    regs, mem, regs, mem_clr, Sm.Bir.Step.ret{Word.zero(64n), mem_fin},
    Tuple{1n, e_clr},
    SRcP.exec_seq(~on_call, ~on_call_ref,
      Rc.Rc.emit_encode_bytes_fast(4n, 9n, 10n, 11n),
      Ir.Bir.do([Rc.Rc.emit_dec(4n, 11n), Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}]),
      regs, mem_clr, regs_enc, mem_enc, Sm.Bir.Step.ret{Word.zero(64n), mem_fin},
      henc,
      SRcP.exec_seq(~on_call, ~on_call_ref,
        Rc.Rc.emit_dec(4n, 11n),
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
        regs_enc, mem_enc, r_dec, mem_fin, Sm.Bir.Step.ret{Word.zero(64n), mem_fin},
        Tuple{1n, e_dec}, Tuple{1n, {==}}, {==}),
      {==}),
    {==})

# Helper: `SRc.handle_do_stmt()` extracts `(req, k)`, validates `k` is a closure,
# stores `k` at `mem[520]`, encodes `req`, frees `req`, and halts with status 3!
def SRcP.handle_do_exec(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +req: Word(64n), +k: Word(64n),
  +hdo: SRcP.DoNode<mem, Sm.Sem.reg_get(regs, 4n), req, k>,
  +regs_enc: List<&2, Word(64n)>, +mem_enc: List<&2, Word(8n)>, +mem_fin: List<&2, Word(8n)>,
  henc: @+r_pre:List<&2, Word(64n)> ->
          {Sm.Sem.reg_get(r_pre, 7n) == req : Word(64n)} ->
          {Sm.Sem.reg_get(r_pre, 8n) == k : Word(64n)} ->
          SRcP.ExecTo(~on_call, ~on_call_ref,
            Rc.Rc.emit_encode_bytes_fast(7n, 9n, 10n, 11n),
            r_pre, Sm.Sem.store64(mem, 520n, k),
            Sm.Bir.Step.cont{regs_enc, mem_enc}),
  +hreg7_pres: {Sm.Sem.reg_get(regs_enc, 7n) == req : Word(64n)},
  +hdec: {on_call(Em.Emit.fn.rt_dec(), [req], mem_enc) == Sm.Bir.Step.ret{Word.zero(64n), mem_fin} : Sm.Bir.Step}
) -> SRcP.ExecTo(~on_call, ~on_call_ref, SRc.SRc.handle_do_stmt(), regs, mem,
       Sm.Bir.Step.halt{3, mem_fin}):
  match hdo:
    case SRcP.DoNode.mk{+fs1, +fs2, _, _, _, +hfs1_eq, +hfs1_tup, +hreq_eq, +hfs2_eq, +hfs2_tup, +hk_eq, +hunit_eq, +hk_clos}:
      +r1 = Sm.Sem.reg_set(regs, 6n, fs1)
      +e_s1: {CSim.CSim.exec(~on_call, ~on_call_ref, 1n,
                Ir.Bir.Stmt.set{6n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{4n}, 16}}, regs, mem) ==
              Sm.Bir.Step.cont{r1, mem} : Sm.Bir.Step} =
        (%Equal.sym(Word(64n), Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, 4n), 16)), fs1, hfs1_eq) :
           {Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 6n, _), mem} == Sm.Bir.Step.cont{r1, mem} : Sm.Bir.Step}; {==})
      +eg6_1 = Bp.BirP.reg_get_set_same(regs, 6n, fs1)
      +htup1: {SRcP.is_q1_tup(mem, Sm.Sem.reg_get(r1, 6n)) == True{} : Bool} =
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(r1, 6n), fs1, eg6_1) : {SRcP.is_q1_tup(mem, _) == True{} : Bool}; hfs1_tup)
      e_ct1 = SRcP.check_tup_ok(~on_call, ~on_call_ref, 6n, r1, mem, htup1)
      +r2 = Sm.Sem.reg_set(r1, 7n, req)
      +e_s2: {CSim.CSim.exec(~on_call, ~on_call_ref, 1n,
                Ir.Bir.Stmt.set{7n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 8}}, r1, mem) ==
              Sm.Bir.Step.cont{r2, mem} : Sm.Bir.Step} =
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(r1, 6n), fs1, eg6_1) :
           {Sm.Bir.Step.cont{Sm.Sem.reg_set(r1, 7n, Sm.Sem.load64(mem, Sm.Sem.addr32(_, 8))), mem} == Sm.Bir.Step.cont{r2, mem} : Sm.Bir.Step};
         %Equal.sym(Word(64n), Sm.Sem.load64(mem, Sm.Sem.addr32(fs1, 8)), req, hreq_eq) :
           {Sm.Bir.Step.cont{Sm.Sem.reg_set(r1, 7n, _), mem} == Sm.Bir.Step.cont{r2, mem} : Sm.Bir.Step}; {==})
      +eg6_2 = Equal.trans(Word(64n), Sm.Sem.reg_get(r2, 6n), Sm.Sem.reg_get(r1, 6n), fs1,
        Bp.BirP.reg_get_set_other(r1, 7n, 6n, req)({==}), eg6_1)
      +r3 = Sm.Sem.reg_set(r2, 6n, fs2)
      +e_s3: {CSim.CSim.exec(~on_call, ~on_call_ref, 1n,
                Ir.Bir.Stmt.set{6n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 16}}, r2, mem) ==
              Sm.Bir.Step.cont{r3, mem} : Sm.Bir.Step} =
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(r2, 6n), fs1, eg6_2) :
           {Sm.Bir.Step.cont{Sm.Sem.reg_set(r2, 6n, Sm.Sem.load64(mem, Sm.Sem.addr32(_, 16))), mem} == Sm.Bir.Step.cont{r3, mem} : Sm.Bir.Step};
         %Equal.sym(Word(64n), Sm.Sem.load64(mem, Sm.Sem.addr32(fs1, 16)), fs2, hfs2_eq) :
           {Sm.Bir.Step.cont{Sm.Sem.reg_set(r2, 6n, _), mem} == Sm.Bir.Step.cont{r3, mem} : Sm.Bir.Step}; {==})
      +eg6_3 = Bp.BirP.reg_get_set_same(r2, 6n, fs2)
      +htup2: {SRcP.is_q1_tup(mem, Sm.Sem.reg_get(r3, 6n)) == True{} : Bool} =
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(r3, 6n), fs2, eg6_3) : {SRcP.is_q1_tup(mem, _) == True{} : Bool}; hfs2_tup)
      e_ct2 = SRcP.check_tup_ok(~on_call, ~on_call_ref, 6n, r3, mem, htup2)
      +r4 = Sm.Sem.reg_set(r3, 8n, k)
      +e_s4: {CSim.CSim.exec(~on_call, ~on_call_ref, 1n,
                Ir.Bir.Stmt.set{8n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 8}}, r3, mem) ==
              Sm.Bir.Step.cont{r4, mem} : Sm.Bir.Step} =
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(r3, 6n), fs2, eg6_3) :
           {Sm.Bir.Step.cont{Sm.Sem.reg_set(r3, 8n, Sm.Sem.load64(mem, Sm.Sem.addr32(_, 8))), mem} == Sm.Bir.Step.cont{r4, mem} : Sm.Bir.Step};
         %Equal.sym(Word(64n), Sm.Sem.load64(mem, Sm.Sem.addr32(fs2, 8)), k, hk_eq) :
           {Sm.Bir.Step.cont{Sm.Sem.reg_set(r3, 8n, _), mem} == Sm.Bir.Step.cont{r4, mem} : Sm.Bir.Step}; {==})
      +eg6_4 = Equal.trans(Word(64n), Sm.Sem.reg_get(r4, 6n), Sm.Sem.reg_get(r3, 6n), fs2,
        Bp.BirP.reg_get_set_other(r3, 8n, 6n, k)({==}), eg6_3)
      +eg8_4 = Bp.BirP.reg_get_set_same(r3, 8n, k)
      +eg7_4 = Equal.trans(Word(64n), Sm.Sem.reg_get(r4, 7n), Sm.Sem.reg_get(r3, 7n), req,
        Bp.BirP.reg_get_set_other(r3, 8n, 7n, k)({==}),
        Equal.trans(Word(64n), Sm.Sem.reg_get(r3, 7n), Sm.Sem.reg_get(r2, 7n), req,
          Bp.BirP.reg_get_set_other(r2, 6n, 7n, fs2)({==}),
          Bp.BirP.reg_get_set_same(r1, 7n, req)))
      +hu_eq: {Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(r4, 6n), 16)) ==
               Vl.Val.pack_imm(Lw.Lower.w64(Lw.Lower.lab.unit()), Vl.Val.tag.lab()) : Word(64n)} =
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(r4, 6n), fs2, eg6_4) :
           {Sm.Sem.load64(mem, Sm.Sem.addr32(_, 16)) == Vl.Val.pack_imm(Lw.Lower.w64(Lw.Lower.lab.unit()), Vl.Val.tag.lab()) : Word(64n)};
         hunit_eq)
      e_exp = SRcP.expect_eq_ok(~on_call, ~on_call_ref,
        Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 16}, Lw.Lower.imm_lab(Lw.Lower.lab.unit()), r4, mem, hu_eq)
      +hclos4: {SRcP.is_closure(mem, Sm.Sem.reg_get(r4, 8n)) == True{} : Bool} =
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(r4, 8n), k, eg8_4) : {SRcP.is_closure(mem, _) == True{} : Bool}; hk_clos)
      e_cc = SRcP.check_closure_ok(~on_call, ~on_call_ref, 8n, r4, mem, hclos4)
      +mem_k = Sm.Sem.store64(mem, 520n, k)
      +e_st: {CSim.CSim.exec(~on_call, ~on_call_ref, 1n,
                Ir.Bir.Stmt.store64{SRc.SRc.slot_addr(), SRc.SRc.slot_off(), Ir.Bir.Expr.get{8n}}, r4, mem) ==
              Sm.Bir.Step.cont{r4, mem_k} : Sm.Bir.Step} =
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(r4, 8n), k, eg8_4) :
           {Sm.Bir.Step.cont{r4, Sm.Sem.store64(mem, 520n, _)} == Sm.Bir.Step.cont{r4, mem_k} : Sm.Bir.Step}; {==})
      e_enc = henc(r4, eg7_4, eg8_4)
      +r_dec = Sm.Sem.reg_set(regs_enc, 11n, Word.zero(64n))
      +e_dec: {CSim.CSim.exec(~on_call, ~on_call_ref, 1n, Rc.Rc.emit_dec(7n, 11n), regs_enc, mem_enc) ==
               Sm.Bir.Step.cont{r_dec, mem_fin} : Sm.Bir.Step} =
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs_enc, 7n), req, hreg7_pres) :
           {Sm.Sem.exec.call_done(11n, regs_enc, on_call(Em.Emit.fn.rt_dec(), [_], mem_enc)) == Sm.Bir.Step.cont{r_dec, mem_fin} : Sm.Bir.Step};
         %Equal.sym(Sm.Bir.Step, on_call(Em.Emit.fn.rt_dec(), [req], mem_enc), Sm.Bir.Step.ret{Word.zero(64n), mem_fin}, hdec) :
           {Sm.Sem.exec.call_done(11n, regs_enc, _) == Sm.Bir.Step.cont{r_dec, mem_fin} : Sm.Bir.Step};
         {==})
      e_tail = SRcP.exec_seq(~on_call, ~on_call_ref,
        Rc.Rc.emit_dec(7n, 11n), Ir.Bir.Stmt.halt{3},
        regs_enc, mem_enc, r_dec, mem_fin, Sm.Bir.Step.halt{3, mem_fin},
        Tuple{1n, e_dec}, Tuple{1n, {==}}, {==})
      SRcP.exec_seq(~on_call, ~on_call_ref,
        Ir.Bir.Stmt.set{6n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{4n}, 16}},
        Ir.Bir.do([
          Lw.Lower.emit_check_tup(6n),
          Ir.Bir.Stmt.set{7n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 8}},
          Ir.Bir.Stmt.set{6n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 16}},
          Lw.Lower.emit_check_tup(6n),
          Ir.Bir.Stmt.set{8n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 8}},
          Lw.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 16}, Lw.Lower.imm_lab(Lw.Lower.lab.unit())),
          SRc.SRc.emit_check_closure(8n),
          Ir.Bir.Stmt.store64{SRc.SRc.slot_addr(), SRc.SRc.slot_off(), Ir.Bir.Expr.get{8n}},
          Rc.Rc.emit_encode_bytes_fast(7n, 9n, 10n, 11n),
          Rc.Rc.emit_dec(7n, 11n),
          Ir.Bir.Stmt.halt{3}
        ]),
        regs, mem, r1, mem, Sm.Bir.Step.halt{3, mem_fin}, Tuple{1n, e_s1},
        SRcP.exec_seq(~on_call, ~on_call_ref,
          Lw.Lower.emit_check_tup(6n),
          Ir.Bir.do([
            Ir.Bir.Stmt.set{7n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 8}},
            Ir.Bir.Stmt.set{6n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 16}},
            Lw.Lower.emit_check_tup(6n),
            Ir.Bir.Stmt.set{8n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 8}},
            Lw.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 16}, Lw.Lower.imm_lab(Lw.Lower.lab.unit())),
            SRc.SRc.emit_check_closure(8n),
            Ir.Bir.Stmt.store64{SRc.SRc.slot_addr(), SRc.SRc.slot_off(), Ir.Bir.Expr.get{8n}},
            Rc.Rc.emit_encode_bytes_fast(7n, 9n, 10n, 11n),
            Rc.Rc.emit_dec(7n, 11n),
            Ir.Bir.Stmt.halt{3}
          ]),
          r1, mem, r1, mem, Sm.Bir.Step.halt{3, mem_fin}, e_ct1,
          SRcP.exec_seq(~on_call, ~on_call_ref,
            Ir.Bir.Stmt.set{7n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 8}},
            Ir.Bir.do([
              Ir.Bir.Stmt.set{6n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 16}},
              Lw.Lower.emit_check_tup(6n),
              Ir.Bir.Stmt.set{8n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 8}},
              Lw.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 16}, Lw.Lower.imm_lab(Lw.Lower.lab.unit())),
              SRc.SRc.emit_check_closure(8n),
              Ir.Bir.Stmt.store64{SRc.SRc.slot_addr(), SRc.SRc.slot_off(), Ir.Bir.Expr.get{8n}},
              Rc.Rc.emit_encode_bytes_fast(7n, 9n, 10n, 11n),
              Rc.Rc.emit_dec(7n, 11n),
              Ir.Bir.Stmt.halt{3}
            ]),
            r1, mem, r2, mem, Sm.Bir.Step.halt{3, mem_fin}, Tuple{1n, e_s2},
            SRcP.exec_seq(~on_call, ~on_call_ref,
              Ir.Bir.Stmt.set{6n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 16}},
              Ir.Bir.do([
                Lw.Lower.emit_check_tup(6n),
                Ir.Bir.Stmt.set{8n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 8}},
                Lw.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 16}, Lw.Lower.imm_lab(Lw.Lower.lab.unit())),
                SRc.SRc.emit_check_closure(8n),
                Ir.Bir.Stmt.store64{SRc.SRc.slot_addr(), SRc.SRc.slot_off(), Ir.Bir.Expr.get{8n}},
                Rc.Rc.emit_encode_bytes_fast(7n, 9n, 10n, 11n),
                Rc.Rc.emit_dec(7n, 11n),
                Ir.Bir.Stmt.halt{3}
              ]),
              r2, mem, r3, mem, Sm.Bir.Step.halt{3, mem_fin}, Tuple{1n, e_s3},
              SRcP.exec_seq(~on_call, ~on_call_ref,
                Lw.Lower.emit_check_tup(6n),
                Ir.Bir.do([
                  Ir.Bir.Stmt.set{8n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 8}},
                  Lw.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 16}, Lw.Lower.imm_lab(Lw.Lower.lab.unit())),
                  SRc.SRc.emit_check_closure(8n),
                  Ir.Bir.Stmt.store64{SRc.SRc.slot_addr(), SRc.SRc.slot_off(), Ir.Bir.Expr.get{8n}},
                  Rc.Rc.emit_encode_bytes_fast(7n, 9n, 10n, 11n),
                  Rc.Rc.emit_dec(7n, 11n),
                  Ir.Bir.Stmt.halt{3}
                ]),
                r3, mem, r3, mem, Sm.Bir.Step.halt{3, mem_fin}, e_ct2,
                SRcP.exec_seq(~on_call, ~on_call_ref,
                  Ir.Bir.Stmt.set{8n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 8}},
                  Ir.Bir.do([
                    Lw.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 16}, Lw.Lower.imm_lab(Lw.Lower.lab.unit())),
                    SRc.SRc.emit_check_closure(8n),
                    Ir.Bir.Stmt.store64{SRc.SRc.slot_addr(), SRc.SRc.slot_off(), Ir.Bir.Expr.get{8n}},
                    Rc.Rc.emit_encode_bytes_fast(7n, 9n, 10n, 11n),
                    Rc.Rc.emit_dec(7n, 11n),
                    Ir.Bir.Stmt.halt{3}
                  ]),
                  r3, mem, r4, mem, Sm.Bir.Step.halt{3, mem_fin}, Tuple{1n, e_s4},
                  SRcP.exec_seq(~on_call, ~on_call_ref,
                    Lw.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 16}, Lw.Lower.imm_lab(Lw.Lower.lab.unit())),
                    Ir.Bir.do([
                      SRc.SRc.emit_check_closure(8n),
                      Ir.Bir.Stmt.store64{SRc.SRc.slot_addr(), SRc.SRc.slot_off(), Ir.Bir.Expr.get{8n}},
                      Rc.Rc.emit_encode_bytes_fast(7n, 9n, 10n, 11n),
                      Rc.Rc.emit_dec(7n, 11n),
                      Ir.Bir.Stmt.halt{3}
                    ]),
                    r4, mem, r4, mem, Sm.Bir.Step.halt{3, mem_fin}, e_exp,
                    SRcP.exec_seq(~on_call, ~on_call_ref,
                      SRc.SRc.emit_check_closure(8n),
                      Ir.Bir.do([
                        Ir.Bir.Stmt.store64{SRc.SRc.slot_addr(), SRc.SRc.slot_off(), Ir.Bir.Expr.get{8n}},
                        Rc.Rc.emit_encode_bytes_fast(7n, 9n, 10n, 11n),
                        Rc.Rc.emit_dec(7n, 11n),
                        Ir.Bir.Stmt.halt{3}
                      ]),
                      r4, mem, r4, mem, Sm.Bir.Step.halt{3, mem_fin}, e_cc,
                      SRcP.exec_seq(~on_call, ~on_call_ref,
                        Ir.Bir.Stmt.store64{SRc.SRc.slot_addr(), SRc.SRc.slot_off(), Ir.Bir.Expr.get{8n}},
                        Ir.Bir.do([Rc.Rc.emit_encode_bytes_fast(7n, 9n, 10n, 11n), Rc.Rc.emit_dec(7n, 11n), Ir.Bir.Stmt.halt{3}]),
                        r4, mem, r4, mem_k, Sm.Bir.Step.halt{3, mem_fin}, Tuple{1n, e_st},
                        SRcP.exec_seq(~on_call, ~on_call_ref,
                          Rc.Rc.emit_encode_bytes_fast(7n, 9n, 10n, 11n),
                          Ir.Bir.do([Rc.Rc.emit_dec(7n, 11n), Ir.Bir.Stmt.halt{3}]),
                          r4, mem_k, regs_enc, mem_enc, Sm.Bir.Step.halt{3, mem_fin}, e_enc, e_tail, {==}),
                        {==}),
                      {==}),
                    {==}),
                  {==}),
                {==}),
              {==}),
            {==}),
          {==}),
        {==})

# Unified Turn-0 dispatch lemma: when `load64(mem_dec, 520) == 0`, calls `main_fn(arg)`!
def SRcP.dispatch_turn0_ret(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +main_fn: U32, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +res: Word(64n), +mem_res: List<&2, Word(8n)>,
  +hslot0: {Sm.Sem.load64(mem, 520n) == Word.zero(64n) : Word(64n)},
  +hmain: {on_call(main_fn, [Sm.Sem.reg_get(regs, 2n)], mem) == Sm.Bir.Step.ret{res, mem_res} : Sm.Bir.Step}
) -> Sigma<List<&2, Word(64n)>, regs_d =>
       SRcP.ExecTo(~on_call, ~on_call_ref,
         Ir.Bir.Stmt.seq{
           Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.load64{SRc.SRc.slot_addr(), SRc.SRc.slot_off()}},
           SRc.SRc.dispatch_stmt(main_fn)},
         regs, mem, Sm.Bir.Step.cont{regs_d, mem_res}) &
       {Sm.Sem.reg_get(regs_d, 4n) == res : Word(64n)}>:
  +r1 = Sm.Sem.reg_set(regs, 3n, Word.zero(64n))
  +r2 = Sm.Sem.reg_set(r1, 4n, res)
  +e_load: {CSim.CSim.exec(~on_call, ~on_call_ref, 1n,
              Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.load64{SRc.SRc.slot_addr(), SRc.SRc.slot_off()}}, regs, mem) ==
            Sm.Bir.Step.cont{r1, mem} : Sm.Bir.Step} =
    (%Equal.sym(Word(64n), Sm.Sem.load64(mem, 520n), Word.zero(64n), hslot0) :
       {Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 3n, _), mem} == Sm.Bir.Step.cont{r1, mem} : Sm.Bir.Step}; {==})
  +eg3 = Bp.BirP.reg_get_set_same(regs, 3n, Word.zero(64n))
  +eg2 = Bp.BirP.reg_get_set_other(regs, 3n, 2n, Word.zero(64n))({==})
  +hc: {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(r1, 3n)))) == True{} : Bool} =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(r1, 3n), Word.zero(64n), eg3) :
       {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, _))) == True{} : Bool}; {==})
  +ecall: {CSim.CSim.exec(~on_call, ~on_call_ref, 1n,
             Ir.Bir.Stmt.call{main_fn, [Ir.Bir.Expr.get{2n}], 4n}, r1, mem) ==
           Sm.Bir.Step.cont{r2, mem_res} : Sm.Bir.Step} =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(r1, 2n), Sm.Sem.reg_get(regs, 2n), eg2) :
       {Sm.Sem.exec.call_done(4n, r1, on_call(main_fn, [_], mem)) == Sm.Bir.Step.cont{r2, mem_res} : Sm.Bir.Step};
     %Equal.sym(Sm.Bir.Step, on_call(main_fn, [Sm.Sem.reg_get(regs, 2n)], mem), Sm.Bir.Step.ret{res, mem_res}, hmain) :
       {Sm.Sem.exec.call_done(4n, r1, _) == Sm.Bir.Step.cont{r2, mem_res} : Sm.Bir.Step};
     {==})
  Tuple{r2,
    (SRcP.exec_seq(~on_call, ~on_call_ref,
       Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.load64{SRc.SRc.slot_addr(), SRc.SRc.slot_off()}},
       SRc.SRc.dispatch_stmt(main_fn), regs, mem, r1, mem, Sm.Bir.Step.cont{r2, mem_res},
       Tuple{1n, e_load},
       SRcP.exec_if_true(~on_call, ~on_call_ref,
         Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
         Ir.Bir.Stmt.call{main_fn, [Ir.Bir.Expr.get{2n}], 4n},
         Ir.Bir.do([
           Ir.Bir.Stmt.store64{SRc.SRc.slot_addr(), SRc.SRc.slot_off(), Ir.Bir.Expr.const64{Word.zero(64n)}},
           SRc.SRc.open_app_stmt(3n, 2n, 4n, 11n)
         ]),
         r1, mem, Sm.Bir.Step.cont{r2, mem_res}, hc, Tuple{1n, ecall}),
       {==}),
     Bp.BirP.reg_get_set_same(r1, 4n, res))}

def SRcP.dispatch_resume_ret.of(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +main_fn: U32, +regs: List<&2, Word(64n)>, +r1: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +res: Word(64n), +mem_res: List<&2, Word(8n)>,
  e_load: {CSim.CSim.exec(~on_call, ~on_call_ref, 1n,
             Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.load64{SRc.SRc.slot_addr(), SRc.SRc.slot_off()}}, regs, mem) ==
           Sm.Bir.Step.cont{r1, mem} : Sm.Bir.Step},
  hc: {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(r1, 3n)))) == False{} : Bool},
  ro: Sigma<List<&2, Word(64n)>, regs_d =>
        SRcP.ExecTo(~on_call, ~on_call_ref, SRc.SRc.open_app_stmt(3n, 2n, 4n, 11n),
          r1, Sm.Sem.store64(mem, 520n, Word.zero(64n)), Sm.Bir.Step.cont{regs_d, mem_res}) &
        {Sm.Sem.reg_get(regs_d, 4n) == res : Word(64n)}>
) -> Sigma<List<&2, Word(64n)>, regs_d =>
       SRcP.ExecTo(~on_call, ~on_call_ref,
         Ir.Bir.Stmt.seq{
           Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.load64{SRc.SRc.slot_addr(), SRc.SRc.slot_off()}},
           SRc.SRc.dispatch_stmt(main_fn)},
         regs, mem, Sm.Bir.Step.cont{regs_d, mem_res}) &
       {Sm.Sem.reg_get(regs_d, 4n) == res : Word(64n)}>:
  match ro:
    case Tuple{+regs_d, (e_open, hg4)}:
      +mem_clr = Sm.Sem.store64(mem, 520n, Word.zero(64n))
      e_else = SRcP.exec_seq(~on_call, ~on_call_ref,
        Ir.Bir.Stmt.store64{SRc.SRc.slot_addr(), SRc.SRc.slot_off(), Ir.Bir.Expr.const64{Word.zero(64n)}},
        SRc.SRc.open_app_stmt(3n, 2n, 4n, 11n),
        r1, mem, r1, mem_clr, Sm.Bir.Step.cont{regs_d, mem_res},
        Tuple{1n, {==}}, e_open, {==})
      Tuple{regs_d,
        (SRcP.exec_seq(~on_call, ~on_call_ref,
           Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.load64{SRc.SRc.slot_addr(), SRc.SRc.slot_off()}},
           SRc.SRc.dispatch_stmt(main_fn), regs, mem, r1, mem, Sm.Bir.Step.cont{regs_d, mem_res},
           Tuple{1n, e_load},
           SRcP.exec_if_false(~on_call, ~on_call_ref,
             Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
             Ir.Bir.Stmt.call{main_fn, [Ir.Bir.Expr.get{2n}], 4n},
             Ir.Bir.do([
               Ir.Bir.Stmt.store64{SRc.SRc.slot_addr(), SRc.SRc.slot_off(), Ir.Bir.Expr.const64{Word.zero(64n)}},
               SRc.SRc.open_app_stmt(3n, 2n, 4n, 11n)
             ]),
             r1, mem, Sm.Bir.Step.cont{regs_d, mem_res}, hc, e_else),
           {==}),
         hg4)}

# Unified Resume Turn (t >= 1) dispatch lemma: when `load64(mem_dec, 520) == k != 0`,
# clears `mem[520] := 0` and dispatches `k(next_arg)` via `Bir.Stmt.call_ref`!
def SRcP.dispatch_resume_ret(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +main_fn: U32, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +k: Word(64n), +res: Word(64n), +mem_res: List<&2, Word(8n)>,
  +hslotk: {Sm.Sem.load64(mem, 520n) == k : Word(64n)},
  +hknz: {Sd.Word.is_zero(64n, k) == False{} : Bool},
  +hclos: {SRcP.is_closure(Sm.Sem.store64(mem, 520n, Word.zero(64n)), k) == True{} : Bool},
  +hcall_ref: {on_call_ref(
                 U32{Sd.Word.low(32n, 32n, Sm.Sem.load64(Sm.Sem.store64(mem, 520n, Word.zero(64n)), Sm.Sem.addr32(k, 8)))},
                 4, [k, Sm.Sem.reg_get(regs, 2n)], Sm.Sem.store64(mem, 520n, Word.zero(64n))) ==
               Sm.Bir.Step.ret{res, mem_res} : Sm.Bir.Step}
) -> Sigma<List<&2, Word(64n)>, regs_d =>
       SRcP.ExecTo(~on_call, ~on_call_ref,
         Ir.Bir.Stmt.seq{
           Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.load64{SRc.SRc.slot_addr(), SRc.SRc.slot_off()}},
           SRc.SRc.dispatch_stmt(main_fn)},
         regs, mem, Sm.Bir.Step.cont{regs_d, mem_res}) &
       {Sm.Sem.reg_get(regs_d, 4n) == res : Word(64n)}>:
  +r1 = Sm.Sem.reg_set(regs, 3n, k)
  +mem_clr = Sm.Sem.store64(mem, 520n, Word.zero(64n))
  +e_load: {CSim.CSim.exec(~on_call, ~on_call_ref, 1n,
              Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.load64{SRc.SRc.slot_addr(), SRc.SRc.slot_off()}}, regs, mem) ==
            Sm.Bir.Step.cont{r1, mem} : Sm.Bir.Step} =
    (%Equal.sym(Word(64n), Sm.Sem.load64(mem, 520n), k, hslotk) :
       {Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 3n, _), mem} == Sm.Bir.Step.cont{r1, mem} : Sm.Bir.Step}; {==})
  +eg3 = Bp.BirP.reg_get_set_same(regs, 3n, k)
  +eg2 = Bp.BirP.reg_get_set_other(regs, 3n, 2n, k)({==})
  +hc: {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(r1, 3n)))) == False{} : Bool} =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(r1, 3n), k, eg3) :
       {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, _))) == False{} : Bool};
     %Equal.sym(Bool, Sd.Word.is_zero(64n, k), False{}, hknz) :
       {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(_)) == False{} : Bool}; {==})
  +hclos1: {SRcP.is_closure(mem_clr, Sm.Sem.reg_get(r1, 3n)) == True{} : Bool} =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(r1, 3n), k, eg3) : {SRcP.is_closure(mem_clr, _) == True{} : Bool}; hclos)
  +hcr1: {on_call_ref(
            U32{Sd.Word.low(32n, 32n, Sm.Sem.load64(mem_clr, Sm.Sem.addr32(Sm.Sem.reg_get(r1, 3n), 8)))},
            4, [Sm.Sem.reg_get(r1, 3n), Sm.Sem.reg_get(r1, 2n)], mem_clr) ==
          Sm.Bir.Step.ret{res, mem_res} : Sm.Bir.Step} =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(r1, 3n), k, eg3) :
       {on_call_ref(U32{Sd.Word.low(32n, 32n, Sm.Sem.load64(mem_clr, Sm.Sem.addr32(_, 8)))}, 4, [_, Sm.Sem.reg_get(r1, 2n)], mem_clr) ==
        Sm.Bir.Step.ret{res, mem_res} : Sm.Bir.Step};
     %Equal.sym(Word(64n), Sm.Sem.reg_get(r1, 2n), Sm.Sem.reg_get(regs, 2n), eg2) :
       {on_call_ref(U32{Sd.Word.low(32n, 32n, Sm.Sem.load64(mem_clr, Sm.Sem.addr32(k, 8)))}, 4, [k, _], mem_clr) ==
        Sm.Bir.Step.ret{res, mem_res} : Sm.Bir.Step};
     hcall_ref)
  SRcP.dispatch_resume_ret.of(~on_call, ~on_call_ref, main_fn, regs, r1, mem, res, mem_res, e_load, hc,
    SRcP.open_app_ret(~on_call, ~on_call_ref, r1, mem_clr, res, mem_res, hclos1, hcr1))

# Shared post-dispatch inspection for all 3 paths (`res == 0`, plain byte-list, `Do{req, k}`)
def SRcP.inspect_plain_bytes(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +res: Word(64n),
  +hg4: {Sm.Sem.reg_get(regs, 4n) == res : Word(64n)},
  +hplain: SRcP.PlainBytesRoot<mem, res>,
  +regs_enc: List<&2, Word(64n)>, +mem_enc: List<&2, Word(8n)>, +mem_fin: List<&2, Word(8n)>,
  henc: @+r_pre:List<&2, Word(64n)> ->
          {Sm.Sem.reg_get(r_pre, 4n) == res : Word(64n)} ->
          SRcP.ExecTo(~on_call, ~on_call_ref,
            Rc.Rc.emit_encode_bytes_fast(4n, 9n, 10n, 11n),
            r_pre, Sm.Sem.store64(mem, 520n, Word.zero(64n)),
            Sm.Bir.Step.cont{regs_enc, mem_enc}),
  +hreg4_pres: {Sm.Sem.reg_get(regs_enc, 4n) == res : Word(64n)},
  +hdec: {on_call(Em.Emit.fn.rt_dec(), [res], mem_enc) == Sm.Bir.Step.ret{Word.zero(64n), mem_fin} : Sm.Bir.Step}
) -> SRcP.ExecTo(~on_call, ~on_call_ref,
       Ir.Bir.Stmt.if{
         Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{4n}},
         Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
         SRc.SRc.inspect_res_stmt()
       }, regs, mem, Sm.Bir.Step.ret{Word.zero(64n), mem_fin}):
  match hplain:
    case SRcP.PlainBytesRoot.mk{+hres_nz, +hres_tup, +htag_ne}:
      +hc0: {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs, 4n)))) == False{} : Bool} =
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs, 4n), res, hg4) :
           {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, _))) == False{} : Bool};
         %Equal.sym(Bool, Sd.Word.is_zero(64n, res), False{}, hres_nz) :
           {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(_)) == False{} : Bool}; {==})
      +htup4: {SRcP.is_q1_tup(mem, Sm.Sem.reg_get(regs, 4n)) == True{} : Bool} =
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs, 4n), res, hg4) : {SRcP.is_q1_tup(mem, _) == True{} : Bool}; hres_tup)
      +tag = Sm.Sem.load64(mem, Sm.Sem.addr32(res, 8))
      +r5 = Sm.Sem.reg_set(regs, 5n, tag)
      +e_s5: {CSim.CSim.exec(~on_call, ~on_call_ref, 1n,
                Ir.Bir.Stmt.set{5n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{4n}, 8}}, regs, mem) ==
              Sm.Bir.Step.cont{r5, mem} : Sm.Bir.Step} =
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs, 4n), res, hg4) :
           {Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 5n, Sm.Sem.load64(mem, Sm.Sem.addr32(_, 8))), mem} == Sm.Bir.Step.cont{r5, mem} : Sm.Bir.Step}; {==})
      +eg5 = Bp.BirP.reg_get_set_same(regs, 5n, tag)
      +eg4_5 = Equal.trans(Word(64n), Sm.Sem.reg_get(r5, 4n), Sm.Sem.reg_get(regs, 4n), res,
        Bp.BirP.reg_get_set_other(regs, 5n, 4n, tag)({==}), hg4)
      +hc_do: {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n,
                 Sm.Sem.reg_get(r5, 5n),
                 Vl.Val.pack_imm(Lw.Lower.w64(Lw.Lower.lab.do()), Vl.Val.tag.lab()))))) == False{} : Bool} =
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(r5, 5n), tag, eg5) :
           {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, _, Vl.Val.pack_imm(Lw.Lower.w64(Lw.Lower.lab.do()), Vl.Val.tag.lab()))))) == False{} : Bool};
         Equal.trans(Bool,
           Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, tag, Vl.Val.pack_imm(Lw.Lower.w64(Lw.Lower.lab.do()), Vl.Val.tag.lab()))))),
           Cmp.is_eq(Word.cmp(64n, tag, Vl.Val.pack_imm(Lw.Lower.w64(Lw.Lower.lab.do()), Vl.Val.tag.lab()))),
           False{},
           SRcP.w64_bool_nonzero(Cmp.is_eq(Word.cmp(64n, tag, Vl.Val.pack_imm(Lw.Lower.w64(Lw.Lower.lab.do()), Vl.Val.tag.lab())))),
           htag_ne))
      +hreg4_p5: {Sm.Sem.reg_get(regs_enc, 4n) == Sm.Sem.reg_get(r5, 4n) : Word(64n)} =
        Equal.trans(Word(64n), Sm.Sem.reg_get(regs_enc, 4n), res, Sm.Sem.reg_get(r5, 4n),
          hreg4_pres, Equal.sym(Word(64n), Sm.Sem.reg_get(r5, 4n), res, eg4_5))
      +hdec5: {on_call(Em.Emit.fn.rt_dec(), [Sm.Sem.reg_get(r5, 4n)], mem_enc) == Sm.Bir.Step.ret{Word.zero(64n), mem_fin} : Sm.Bir.Step} =
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(r5, 4n), res, eg4_5) :
           {on_call(Em.Emit.fn.rt_dec(), [_], mem_enc) == Sm.Bir.Step.ret{Word.zero(64n), mem_fin} : Sm.Bir.Step}; hdec)
      e_hb = SRcP.handle_bytes_exec(~on_call, ~on_call_ref, r5, mem, regs_enc, mem_enc, mem_fin,
        henc(r5, eg4_5), hreg4_p5, hdec5)
      e_if_do = SRcP.exec_if_false(~on_call, ~on_call_ref,
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{5n}, Lw.Lower.imm_lab(Lw.Lower.lab.do())},
        SRc.SRc.handle_do_stmt(), SRc.SRc.handle_bytes_stmt(),
        r5, mem, Sm.Bir.Step.ret{Word.zero(64n), mem_fin}, hc_do, e_hb)
      e_insp = SRcP.exec_seq(~on_call, ~on_call_ref,
        Lw.Lower.emit_check_tup(4n),
        Ir.Bir.do([
          Ir.Bir.Stmt.set{5n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{4n}, 8}},
          Ir.Bir.Stmt.if{
            Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{5n}, Lw.Lower.imm_lab(Lw.Lower.lab.do())},
            SRc.SRc.handle_do_stmt(), SRc.SRc.handle_bytes_stmt()}
        ]),
        regs, mem, regs, mem, Sm.Bir.Step.ret{Word.zero(64n), mem_fin},
        SRcP.check_tup_ok(~on_call, ~on_call_ref, 4n, regs, mem, htup4),
        SRcP.exec_seq(~on_call, ~on_call_ref,
          Ir.Bir.Stmt.set{5n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{4n}, 8}},
          Ir.Bir.Stmt.if{
            Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{5n}, Lw.Lower.imm_lab(Lw.Lower.lab.do())},
            SRc.SRc.handle_do_stmt(), SRc.SRc.handle_bytes_stmt()},
          regs, mem, r5, mem, Sm.Bir.Step.ret{Word.zero(64n), mem_fin},
          Tuple{1n, e_s5}, e_if_do, {==}),
        {==})
      SRcP.exec_if_false(~on_call, ~on_call_ref,
        Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{4n}},
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
        SRc.SRc.inspect_res_stmt(), regs, mem, Sm.Bir.Step.ret{Word.zero(64n), mem_fin}, hc0, e_insp)

def SRcP.inspect_do(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +res: Word(64n), +req: Word(64n), +k: Word(64n),
  +hg4: {Sm.Sem.reg_get(regs, 4n) == res : Word(64n)},
  +hdo: SRcP.DoNode<mem, res, req, k>,
  +regs_enc: List<&2, Word(64n)>, +mem_enc: List<&2, Word(8n)>, +mem_fin: List<&2, Word(8n)>,
  henc: @+r_pre:List<&2, Word(64n)> ->
          {Sm.Sem.reg_get(r_pre, 7n) == req : Word(64n)} ->
          {Sm.Sem.reg_get(r_pre, 8n) == k : Word(64n)} ->
          SRcP.ExecTo(~on_call, ~on_call_ref,
            Rc.Rc.emit_encode_bytes_fast(7n, 9n, 10n, 11n),
            r_pre, Sm.Sem.store64(mem, 520n, k),
            Sm.Bir.Step.cont{regs_enc, mem_enc}),
  +hreg7_pres: {Sm.Sem.reg_get(regs_enc, 7n) == req : Word(64n)},
  +hdec: {on_call(Em.Emit.fn.rt_dec(), [req], mem_enc) == Sm.Bir.Step.ret{Word.zero(64n), mem_fin} : Sm.Bir.Step}
) -> SRcP.ExecTo(~on_call, ~on_call_ref,
       Ir.Bir.Stmt.if{
         Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{4n}},
         Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
         SRc.SRc.inspect_res_stmt()
       }, regs, mem, Sm.Bir.Step.halt{3, mem_fin}):
  match hdo:
    case SRcP.DoNode.mk{+fs1, +fs2, +hres_nz, +hres_tup, +htag_do, +hfs1_eq, +hfs1_tup, +hreq_eq, +hfs2_eq, +hfs2_tup, +hk_eq, +hunit_eq, +hk_clos}:
      +hc0: {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs, 4n)))) == False{} : Bool} =
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs, 4n), res, hg4) :
           {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, _))) == False{} : Bool};
         %Equal.sym(Bool, Sd.Word.is_zero(64n, res), False{}, hres_nz) :
           {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(_)) == False{} : Bool}; {==})
      +htup4: {SRcP.is_q1_tup(mem, Sm.Sem.reg_get(regs, 4n)) == True{} : Bool} =
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs, 4n), res, hg4) : {SRcP.is_q1_tup(mem, _) == True{} : Bool}; hres_tup)
      +do_imm = Vl.Val.pack_imm(Lw.Lower.w64(Lw.Lower.lab.do()), Vl.Val.tag.lab())
      +r5 = Sm.Sem.reg_set(regs, 5n, do_imm)
      +e_s5: {CSim.CSim.exec(~on_call, ~on_call_ref, 1n,
                Ir.Bir.Stmt.set{5n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{4n}, 8}}, regs, mem) ==
              Sm.Bir.Step.cont{r5, mem} : Sm.Bir.Step} =
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs, 4n), res, hg4) :
           {Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 5n, Sm.Sem.load64(mem, Sm.Sem.addr32(_, 8))), mem} == Sm.Bir.Step.cont{r5, mem} : Sm.Bir.Step};
         %Equal.sym(Word(64n), Sm.Sem.load64(mem, Sm.Sem.addr32(res, 8)), do_imm, htag_do) :
           {Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 5n, _), mem} == Sm.Bir.Step.cont{r5, mem} : Sm.Bir.Step}; {==})
      +eg5 = Bp.BirP.reg_get_set_same(regs, 5n, do_imm)
      +eg4_5 = Equal.trans(Word(64n), Sm.Sem.reg_get(r5, 4n), Sm.Sem.reg_get(regs, 4n), res,
        Bp.BirP.reg_get_set_other(regs, 5n, 4n, do_imm)({==}), hg4)
      +hc_do: {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, Sm.Sem.reg_get(r5, 5n), do_imm)))) == True{} : Bool} =
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(r5, 5n), do_imm, eg5) :
           {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, _, do_imm)))) == True{} : Bool}; {==})
      +hdo5: SRcP.DoNode<mem, Sm.Sem.reg_get(r5, 4n), req, k> =
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(r5, 4n), res, eg4_5) : SRcP.DoNode<mem, _, req, k>;
         SRcP.DoNode.mk{fs1, fs2, hres_nz, hres_tup, htag_do, hfs1_eq, hfs1_tup, hreq_eq, hfs2_eq, hfs2_tup, hk_eq, hunit_eq, hk_clos})
      e_hd = SRcP.handle_do_exec(~on_call, ~on_call_ref, r5, mem, req, k, hdo5,
        regs_enc, mem_enc, mem_fin, henc, hreg7_pres, hdec)
      e_if_do = SRcP.exec_if_true(~on_call, ~on_call_ref,
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{5n}, Lw.Lower.imm_lab(Lw.Lower.lab.do())},
        SRc.SRc.handle_do_stmt(), SRc.SRc.handle_bytes_stmt(),
        r5, mem, Sm.Bir.Step.halt{3, mem_fin}, hc_do, e_hd)
      e_insp = SRcP.exec_seq(~on_call, ~on_call_ref,
        Lw.Lower.emit_check_tup(4n),
        Ir.Bir.do([
          Ir.Bir.Stmt.set{5n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{4n}, 8}},
          Ir.Bir.Stmt.if{
            Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{5n}, Lw.Lower.imm_lab(Lw.Lower.lab.do())},
            SRc.SRc.handle_do_stmt(), SRc.SRc.handle_bytes_stmt()}
        ]),
        regs, mem, regs, mem, Sm.Bir.Step.halt{3, mem_fin},
        SRcP.check_tup_ok(~on_call, ~on_call_ref, 4n, regs, mem, htup4),
        SRcP.exec_seq(~on_call, ~on_call_ref,
          Ir.Bir.Stmt.set{5n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{4n}, 8}},
          Ir.Bir.Stmt.if{
            Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{5n}, Lw.Lower.imm_lab(Lw.Lower.lab.do())},
            SRc.SRc.handle_do_stmt(), SRc.SRc.handle_bytes_stmt()},
          regs, mem, r5, mem, Sm.Bir.Step.halt{3, mem_fin},
          Tuple{1n, e_s5}, e_if_do, {==}),
        {==})
      SRcP.exec_if_false(~on_call, ~on_call_ref,
        Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{4n}},
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
        SRc.SRc.inspect_res_stmt(), regs, mem, Sm.Bir.Step.halt{3, mem_fin}, hc0, e_insp)

# Reusable right-nested composer for `SRc.unified_entry_body(main_fn)` given
# decode + set-3/dispatch + inspect proofs!
def SRcP.unified_compose_turn0(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +main_fn: U32, +regs0: List<&2, Word(64n)>, +mem0: List<&2, Word(8n)>,
  +regs_dec: List<&2, Word(64n)>, +mem_dec: List<&2, Word(8n)>,
  +res: Word(64n), +mem_res: List<&2, Word(8n)>, +out: Sm.Bir.Step,
  hdec_in: SRcP.ExecTo(~on_call, ~on_call_ref, Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 11n),
             regs0, mem0, Sm.Bir.Step.cont{regs_dec, mem_dec}),
  +hslot0: {Sm.Sem.load64(mem_dec, 520n) == Word.zero(64n) : Word(64n)},
  +hmain: {on_call(main_fn, [Sm.Sem.reg_get(regs_dec, 2n)], mem_dec) == Sm.Bir.Step.ret{res, mem_res} : Sm.Bir.Step},
  +hd_out: {SRcP.step_done(out) == True{} : Bool},
  hpost: @+rd:List<&2, Word(64n)> ->
           {Sm.Sem.reg_get(rd, 4n) == res : Word(64n)} ->
           SRcP.ExecTo(~on_call, ~on_call_ref,
             Ir.Bir.do([
               Ir.Bir.Stmt.if{
                 Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{4n}},
                 Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
                 SRc.SRc.inspect_res_stmt()},
               Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
             ]),
             rd, mem_res, out)
) -> SRcP.ExecTo(~on_call, ~on_call_ref, SRc.SRc.unified_entry_body(main_fn), regs0, mem0, out):
  +r1 = Sm.Sem.reg_set(regs_dec, 3n, Word.zero(64n))
  +r2 = Sm.Sem.reg_set(r1, 4n, res)
  +e_load: {CSim.CSim.exec(~on_call, ~on_call_ref, 1n,
              Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.load64{SRc.SRc.slot_addr(), SRc.SRc.slot_off()}}, regs_dec, mem_dec) ==
            Sm.Bir.Step.cont{r1, mem_dec} : Sm.Bir.Step} =
    (%Equal.sym(Word(64n), Sm.Sem.load64(mem_dec, 520n), Word.zero(64n), hslot0) :
       {Sm.Bir.Step.cont{Sm.Sem.reg_set(regs_dec, 3n, _), mem_dec} == Sm.Bir.Step.cont{r1, mem_dec} : Sm.Bir.Step}; {==})
  +eg3 = Bp.BirP.reg_get_set_same(regs_dec, 3n, Word.zero(64n))
  +eg2 = Bp.BirP.reg_get_set_other(regs_dec, 3n, 2n, Word.zero(64n))({==})
  +hc_d: {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(r1, 3n)))) == True{} : Bool} =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(r1, 3n), Word.zero(64n), eg3) :
       {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, _))) == True{} : Bool}; {==})
  +ecall: {CSim.CSim.exec(~on_call, ~on_call_ref, 1n,
             Ir.Bir.Stmt.call{main_fn, [Ir.Bir.Expr.get{2n}], 4n}, r1, mem_dec) ==
           Sm.Bir.Step.cont{r2, mem_res} : Sm.Bir.Step} =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(r1, 2n), Sm.Sem.reg_get(regs_dec, 2n), eg2) :
       {Sm.Sem.exec.call_done(4n, r1, on_call(main_fn, [_], mem_dec)) == Sm.Bir.Step.cont{r2, mem_res} : Sm.Bir.Step};
     %Equal.sym(Sm.Bir.Step, on_call(main_fn, [Sm.Sem.reg_get(regs_dec, 2n)], mem_dec), Sm.Bir.Step.ret{res, mem_res}, hmain) :
       {Sm.Sem.exec.call_done(4n, r1, _) == Sm.Bir.Step.cont{r2, mem_res} : Sm.Bir.Step};
     {==})
  e_disp = SRcP.exec_if_true(~on_call, ~on_call_ref,
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
    Ir.Bir.Stmt.call{main_fn, [Ir.Bir.Expr.get{2n}], 4n},
    Ir.Bir.do([
      Ir.Bir.Stmt.store64{SRc.SRc.slot_addr(), SRc.SRc.slot_off(), Ir.Bir.Expr.const64{Word.zero(64n)}},
      SRc.SRc.open_app_stmt(3n, 2n, 4n, 11n)
    ]),
    r1, mem_dec, Sm.Bir.Step.cont{r2, mem_res}, hc_d, Tuple{1n, ecall})
  SRcP.exec_seq(~on_call, ~on_call_ref,
    Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 11n),
    Ir.Bir.do([
      Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.load64{SRc.SRc.slot_addr(), SRc.SRc.slot_off()}},
      SRc.SRc.dispatch_stmt(main_fn),
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{4n}},
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
        SRc.SRc.inspect_res_stmt()},
      Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
    ]),
    regs0, mem0, regs_dec, mem_dec, out, hdec_in,
    SRcP.exec_seq(~on_call, ~on_call_ref,
      Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.load64{SRc.SRc.slot_addr(), SRc.SRc.slot_off()}},
      Ir.Bir.do([
        SRc.SRc.dispatch_stmt(main_fn),
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{4n}},
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
          SRc.SRc.inspect_res_stmt()},
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
      ]),
      regs_dec, mem_dec, r1, mem_dec, out, Tuple{1n, e_load},
      SRcP.exec_seq(~on_call, ~on_call_ref,
        SRc.SRc.dispatch_stmt(main_fn),
        Ir.Bir.do([
          Ir.Bir.Stmt.if{
            Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{4n}},
            Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
            SRc.SRc.inspect_res_stmt()},
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
        ]),
        r1, mem_dec, r2, mem_res, out, e_disp,
        hpost(r2, Bp.BirP.reg_get_set_same(r1, 4n, res)), hd_out),
      hd_out),
    hd_out)

def SRcP.unified_compose_resume.of(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +main_fn: U32, +regs0: List<&2, Word(64n)>, +mem0: List<&2, Word(8n)>,
  +regs_dec: List<&2, Word(64n)>, +r1: List<&2, Word(64n)>, +mem_dec: List<&2, Word(8n)>,
  +res: Word(64n), +mem_res: List<&2, Word(8n)>, +out: Sm.Bir.Step,
  hdec_in: SRcP.ExecTo(~on_call, ~on_call_ref, Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 11n),
             regs0, mem0, Sm.Bir.Step.cont{regs_dec, mem_dec}),
  +e_load: {CSim.CSim.exec(~on_call, ~on_call_ref, 1n,
              Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.load64{SRc.SRc.slot_addr(), SRc.SRc.slot_off()}}, regs_dec, mem_dec) ==
            Sm.Bir.Step.cont{r1, mem_dec} : Sm.Bir.Step},
  +hc_d: {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(r1, 3n)))) == False{} : Bool},
  +hd_out: {SRcP.step_done(out) == True{} : Bool},
  hpost: @+rd:List<&2, Word(64n)> ->
           {Sm.Sem.reg_get(rd, 4n) == res : Word(64n)} ->
           SRcP.ExecTo(~on_call, ~on_call_ref,
             Ir.Bir.do([
               Ir.Bir.Stmt.if{
                 Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{4n}},
                 Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
                 SRc.SRc.inspect_res_stmt()},
               Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
             ]),
             rd, mem_res, out),
  ro: Sigma<List<&2, Word(64n)>, regs_d =>
        SRcP.ExecTo(~on_call, ~on_call_ref, SRc.SRc.open_app_stmt(3n, 2n, 4n, 11n),
          r1, Sm.Sem.store64(mem_dec, 520n, Word.zero(64n)), Sm.Bir.Step.cont{regs_d, mem_res}) &
        {Sm.Sem.reg_get(regs_d, 4n) == res : Word(64n)}>
) -> SRcP.ExecTo(~on_call, ~on_call_ref, SRc.SRc.unified_entry_body(main_fn), regs0, mem0, out):
  match ro:
    case Tuple{+regs_d, (e_open, hg4)}:
      +mem_clr = Sm.Sem.store64(mem_dec, 520n, Word.zero(64n))
      e_else = SRcP.exec_seq(~on_call, ~on_call_ref,
        Ir.Bir.Stmt.store64{SRc.SRc.slot_addr(), SRc.SRc.slot_off(), Ir.Bir.Expr.const64{Word.zero(64n)}},
        SRc.SRc.open_app_stmt(3n, 2n, 4n, 11n),
        r1, mem_dec, r1, mem_clr, Sm.Bir.Step.cont{regs_d, mem_res},
        Tuple{1n, {==}}, e_open, {==})
      e_disp = SRcP.exec_if_false(~on_call, ~on_call_ref,
        Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
        Ir.Bir.Stmt.call{main_fn, [Ir.Bir.Expr.get{2n}], 4n},
        Ir.Bir.do([
          Ir.Bir.Stmt.store64{SRc.SRc.slot_addr(), SRc.SRc.slot_off(), Ir.Bir.Expr.const64{Word.zero(64n)}},
          SRc.SRc.open_app_stmt(3n, 2n, 4n, 11n)
        ]),
        r1, mem_dec, Sm.Bir.Step.cont{regs_d, mem_res}, hc_d, e_else)
      SRcP.exec_seq(~on_call, ~on_call_ref,
        Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 11n),
        Ir.Bir.do([
          Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.load64{SRc.SRc.slot_addr(), SRc.SRc.slot_off()}},
          SRc.SRc.dispatch_stmt(main_fn),
          Ir.Bir.Stmt.if{
            Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{4n}},
            Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
            SRc.SRc.inspect_res_stmt()},
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
        ]),
        regs0, mem0, regs_dec, mem_dec, out, hdec_in,
        SRcP.exec_seq(~on_call, ~on_call_ref,
          Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.load64{SRc.SRc.slot_addr(), SRc.SRc.slot_off()}},
          Ir.Bir.do([
            SRc.SRc.dispatch_stmt(main_fn),
            Ir.Bir.Stmt.if{
              Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{4n}},
              Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
              SRc.SRc.inspect_res_stmt()},
            Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
          ]),
          regs_dec, mem_dec, r1, mem_dec, out, Tuple{1n, e_load},
          SRcP.exec_seq(~on_call, ~on_call_ref,
            SRc.SRc.dispatch_stmt(main_fn),
            Ir.Bir.do([
              Ir.Bir.Stmt.if{
                Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{4n}},
                Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
                SRc.SRc.inspect_res_stmt()},
              Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
            ]),
            r1, mem_dec, regs_d, mem_res, out, e_disp,
            hpost(regs_d, hg4), hd_out),
          hd_out),
        hd_out)

def SRcP.unified_compose_resume(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +main_fn: U32, +regs0: List<&2, Word(64n)>, +mem0: List<&2, Word(8n)>,
  +regs_dec: List<&2, Word(64n)>, +mem_dec: List<&2, Word(8n)>,
  +k: Word(64n), +res: Word(64n), +mem_res: List<&2, Word(8n)>, +out: Sm.Bir.Step,
  hdec_in: SRcP.ExecTo(~on_call, ~on_call_ref, Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 11n),
             regs0, mem0, Sm.Bir.Step.cont{regs_dec, mem_dec}),
  +hslotk: {Sm.Sem.load64(mem_dec, 520n) == k : Word(64n)},
  +hknz: {Sd.Word.is_zero(64n, k) == False{} : Bool},
  +hclos: {SRcP.is_closure(Sm.Sem.store64(mem_dec, 520n, Word.zero(64n)), k) == True{} : Bool},
  +hcall_ref: {on_call_ref(
                 U32{Sd.Word.low(32n, 32n, Sm.Sem.load64(Sm.Sem.store64(mem_dec, 520n, Word.zero(64n)), Sm.Sem.addr32(k, 8)))},
                 4, [k, Sm.Sem.reg_get(regs_dec, 2n)], Sm.Sem.store64(mem_dec, 520n, Word.zero(64n))) ==
               Sm.Bir.Step.ret{res, mem_res} : Sm.Bir.Step},
  +hd_out: {SRcP.step_done(out) == True{} : Bool},
  hpost: @+rd:List<&2, Word(64n)> ->
           {Sm.Sem.reg_get(rd, 4n) == res : Word(64n)} ->
           SRcP.ExecTo(~on_call, ~on_call_ref,
             Ir.Bir.do([
               Ir.Bir.Stmt.if{
                 Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{4n}},
                 Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
                 SRc.SRc.inspect_res_stmt()},
               Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
             ]),
             rd, mem_res, out)
) -> SRcP.ExecTo(~on_call, ~on_call_ref, SRc.SRc.unified_entry_body(main_fn), regs0, mem0, out):
  +r1 = Sm.Sem.reg_set(regs_dec, 3n, k)
  +mem_clr = Sm.Sem.store64(mem_dec, 520n, Word.zero(64n))
  +e_load: {CSim.CSim.exec(~on_call, ~on_call_ref, 1n,
              Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.load64{SRc.SRc.slot_addr(), SRc.SRc.slot_off()}}, regs_dec, mem_dec) ==
            Sm.Bir.Step.cont{r1, mem_dec} : Sm.Bir.Step} =
    (%Equal.sym(Word(64n), Sm.Sem.load64(mem_dec, 520n), k, hslotk) :
       {Sm.Bir.Step.cont{Sm.Sem.reg_set(regs_dec, 3n, _), mem_dec} == Sm.Bir.Step.cont{r1, mem_dec} : Sm.Bir.Step}; {==})
  +eg3 = Bp.BirP.reg_get_set_same(regs_dec, 3n, k)
  +eg2 = Bp.BirP.reg_get_set_other(regs_dec, 3n, 2n, k)({==})
  +hc_d: {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(r1, 3n)))) == False{} : Bool} =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(r1, 3n), k, eg3) :
       {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, _))) == False{} : Bool};
     %Equal.sym(Bool, Sd.Word.is_zero(64n, k), False{}, hknz) :
       {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(_)) == False{} : Bool}; {==})
  +hclos1: {SRcP.is_closure(mem_clr, Sm.Sem.reg_get(r1, 3n)) == True{} : Bool} =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(r1, 3n), k, eg3) : {SRcP.is_closure(mem_clr, _) == True{} : Bool}; hclos)
  +hcr1: {on_call_ref(
            U32{Sd.Word.low(32n, 32n, Sm.Sem.load64(mem_clr, Sm.Sem.addr32(Sm.Sem.reg_get(r1, 3n), 8)))},
            4, [Sm.Sem.reg_get(r1, 3n), Sm.Sem.reg_get(r1, 2n)], mem_clr) ==
          Sm.Bir.Step.ret{res, mem_res} : Sm.Bir.Step} =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(r1, 3n), k, eg3) :
       {on_call_ref(U32{Sd.Word.low(32n, 32n, Sm.Sem.load64(mem_clr, Sm.Sem.addr32(_, 8)))}, 4, [_, Sm.Sem.reg_get(r1, 2n)], mem_clr) ==
        Sm.Bir.Step.ret{res, mem_res} : Sm.Bir.Step};
     %Equal.sym(Word(64n), Sm.Sem.reg_get(r1, 2n), Sm.Sem.reg_get(regs_dec, 2n), eg2) :
       {on_call_ref(U32{Sd.Word.low(32n, 32n, Sm.Sem.load64(mem_clr, Sm.Sem.addr32(k, 8)))}, 4, [k, _], mem_clr) ==
        Sm.Bir.Step.ret{res, mem_res} : Sm.Bir.Step};
     hcall_ref)
  SRcP.unified_compose_resume.of(~on_call, ~on_call_ref, main_fn, regs0, mem0, regs_dec, r1, mem_dec,
    res, mem_res, out, hdec_in, e_load, hc_d, hd_out, hpost,
    SRcP.open_app_ret(~on_call, ~on_call_ref, r1, mem_clr, res, mem_res, hclos1, hcr1))

# --- PATH 0: Error / OOM Propagation (`res == 0` / callee `halt{st}`) ---

def SRcP.unified_entry_res_zero(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +main_fn: U32, +regs0: List<&2, Word(64n)>, +mem0: List<&2, Word(8n)>,
  +regs_dec: List<&2, Word(64n)>, +mem_dec: List<&2, Word(8n)>, +mem_res: List<&2, Word(8n)>,
  hdec_in: SRcP.ExecTo(~on_call, ~on_call_ref, Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 11n),
             regs0, mem0, Sm.Bir.Step.cont{regs_dec, mem_dec}),
  +hslot0: {Sm.Sem.load64(mem_dec, 520n) == Word.zero(64n) : Word(64n)},
  +hmain: {on_call(main_fn, [Sm.Sem.reg_get(regs_dec, 2n)], mem_dec) ==
           Sm.Bir.Step.ret{Word.zero(64n), mem_res} : Sm.Bir.Step}
) -> SRcP.ExecTo(~on_call, ~on_call_ref, SRc.SRc.unified_entry_body(main_fn), regs0, mem0,
       Sm.Bir.Step.ret{Word.zero(64n), mem_res}):
  SRcP.unified_compose_turn0(~on_call, ~on_call_ref, main_fn, regs0, mem0, regs_dec, mem_dec,
    Word.zero(64n), mem_res, Sm.Bir.Step.ret{Word.zero(64n), mem_res}, hdec_in, hslot0, hmain, {==},
    rd => hg4 =>
      +hc: {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(rd, 4n)))) == True{} : Bool} =
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(rd, 4n), Word.zero(64n), hg4) :
           {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, _))) == True{} : Bool}; {==})
      SRcP.exec_seq_ret(~on_call, ~on_call_ref,
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{4n}},
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
          SRc.SRc.inspect_res_stmt()},
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
        rd, mem_res, Word.zero(64n), mem_res,
        SRcP.exec_if_true(~on_call, ~on_call_ref,
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{4n}},
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
          SRc.SRc.inspect_res_stmt(), rd, mem_res, Sm.Bir.Step.ret{Word.zero(64n), mem_res},
          hc, Tuple{1n, {==}})))

def SRcP.unified_entry_callee_halt(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +main_fn: U32, +regs0: List<&2, Word(64n)>, +mem0: List<&2, Word(8n)>,
  +regs_dec: List<&2, Word(64n)>, +mem_dec: List<&2, Word(8n)>, +st: U32, +mem_res: List<&2, Word(8n)>,
  hdec_in: SRcP.ExecTo(~on_call, ~on_call_ref, Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 11n),
             regs0, mem0, Sm.Bir.Step.cont{regs_dec, mem_dec}),
  +hslot0: {Sm.Sem.load64(mem_dec, 520n) == Word.zero(64n) : Word(64n)},
  +hmain: {on_call(main_fn, [Sm.Sem.reg_get(regs_dec, 2n)], mem_dec) ==
           Sm.Bir.Step.halt{st, mem_res} : Sm.Bir.Step}
) -> SRcP.ExecTo(~on_call, ~on_call_ref, SRc.SRc.unified_entry_body(main_fn), regs0, mem0,
       Sm.Bir.Step.halt{st, mem_res}):
  +r1 = Sm.Sem.reg_set(regs_dec, 3n, Word.zero(64n))
  +e_load: {CSim.CSim.exec(~on_call, ~on_call_ref, 1n,
              Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.load64{SRc.SRc.slot_addr(), SRc.SRc.slot_off()}}, regs_dec, mem_dec) ==
            Sm.Bir.Step.cont{r1, mem_dec} : Sm.Bir.Step} =
    (%Equal.sym(Word(64n), Sm.Sem.load64(mem_dec, 520n), Word.zero(64n), hslot0) :
       {Sm.Bir.Step.cont{Sm.Sem.reg_set(regs_dec, 3n, _), mem_dec} == Sm.Bir.Step.cont{r1, mem_dec} : Sm.Bir.Step}; {==})
  +eg3 = Bp.BirP.reg_get_set_same(regs_dec, 3n, Word.zero(64n))
  +eg2 = Bp.BirP.reg_get_set_other(regs_dec, 3n, 2n, Word.zero(64n))({==})
  +hc_d: {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(r1, 3n)))) == True{} : Bool} =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(r1, 3n), Word.zero(64n), eg3) :
       {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, _))) == True{} : Bool}; {==})
  +ecall: {CSim.CSim.exec(~on_call, ~on_call_ref, 1n,
             Ir.Bir.Stmt.call{main_fn, [Ir.Bir.Expr.get{2n}], 4n}, r1, mem_dec) ==
           Sm.Bir.Step.halt{st, mem_res} : Sm.Bir.Step} =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(r1, 2n), Sm.Sem.reg_get(regs_dec, 2n), eg2) :
       {Sm.Sem.exec.call_done(4n, r1, on_call(main_fn, [_], mem_dec)) == Sm.Bir.Step.halt{st, mem_res} : Sm.Bir.Step};
     %Equal.sym(Sm.Bir.Step, on_call(main_fn, [Sm.Sem.reg_get(regs_dec, 2n)], mem_dec), Sm.Bir.Step.halt{st, mem_res}, hmain) :
       {Sm.Sem.exec.call_done(4n, r1, _) == Sm.Bir.Step.halt{st, mem_res} : Sm.Bir.Step};
     {==})
  e_disp = SRcP.exec_if_true(~on_call, ~on_call_ref,
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
    Ir.Bir.Stmt.call{main_fn, [Ir.Bir.Expr.get{2n}], 4n},
    Ir.Bir.do([
      Ir.Bir.Stmt.store64{SRc.SRc.slot_addr(), SRc.SRc.slot_off(), Ir.Bir.Expr.const64{Word.zero(64n)}},
      SRc.SRc.open_app_stmt(3n, 2n, 4n, 11n)
    ]),
    r1, mem_dec, Sm.Bir.Step.halt{st, mem_res}, hc_d, Tuple{1n, ecall})
  SRcP.exec_seq(~on_call, ~on_call_ref,
    Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 11n),
    Ir.Bir.do([
      Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.load64{SRc.SRc.slot_addr(), SRc.SRc.slot_off()}},
      SRc.SRc.dispatch_stmt(main_fn),
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{4n}},
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
        SRc.SRc.inspect_res_stmt()},
      Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
    ]),
    regs0, mem0, regs_dec, mem_dec, Sm.Bir.Step.halt{st, mem_res}, hdec_in,
    SRcP.exec_seq(~on_call, ~on_call_ref,
      Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.load64{SRc.SRc.slot_addr(), SRc.SRc.slot_off()}},
      Ir.Bir.do([
        SRc.SRc.dispatch_stmt(main_fn),
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{4n}},
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
          SRc.SRc.inspect_res_stmt()},
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
      ]),
      regs_dec, mem_dec, r1, mem_dec, Sm.Bir.Step.halt{st, mem_res}, Tuple{1n, e_load},
      SRcP.exec_seq_halt(~on_call, ~on_call_ref,
        SRc.SRc.dispatch_stmt(main_fn),
        Ir.Bir.do([
          Ir.Bir.Stmt.if{
            Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{4n}},
            Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
            SRc.SRc.inspect_res_stmt()},
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
        ]),
        r1, mem_dec, st, mem_res, e_disp),
      {==}),
    {==})

# --- PATH 1A: Batch Turn 0 (plain byte-list -> `ret 0`, status 0, `mem[520] == 0`) ---

def SRcP.unified_entry_batch_turn0(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +main_fn: U32, +regs0: List<&2, Word(64n)>, +mem0: List<&2, Word(8n)>,
  +regs_dec: List<&2, Word(64n)>, +mem_dec: List<&2, Word(8n)>,
  +res: Word(64n), +mem_res: List<&2, Word(8n)>,
  +regs_enc: List<&2, Word(64n)>, +mem_enc: List<&2, Word(8n)>, +mem_fin: List<&2, Word(8n)>,
  hdec_in: SRcP.ExecTo(~on_call, ~on_call_ref, Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 11n),
             regs0, mem0, Sm.Bir.Step.cont{regs_dec, mem_dec}),
  +hslot0: {Sm.Sem.load64(mem_dec, 520n) == Word.zero(64n) : Word(64n)},
  +hmain: {on_call(main_fn, [Sm.Sem.reg_get(regs_dec, 2n)], mem_dec) == Sm.Bir.Step.ret{res, mem_res} : Sm.Bir.Step},
  +hplain: SRcP.PlainBytesRoot<mem_res, res>,
  henc: @+r_pre:List<&2, Word(64n)> ->
          {Sm.Sem.reg_get(r_pre, 4n) == res : Word(64n)} ->
          SRcP.ExecTo(~on_call, ~on_call_ref,
            Rc.Rc.emit_encode_bytes_fast(4n, 9n, 10n, 11n),
            r_pre, Sm.Sem.store64(mem_res, 520n, Word.zero(64n)),
            Sm.Bir.Step.cont{regs_enc, mem_enc}),
  +hreg4_pres: {Sm.Sem.reg_get(regs_enc, 4n) == res : Word(64n)},
  +hdec: {on_call(Em.Emit.fn.rt_dec(), [res], mem_enc) == Sm.Bir.Step.ret{Word.zero(64n), mem_fin} : Sm.Bir.Step}
) -> SRcP.ExecTo(~on_call, ~on_call_ref, SRc.SRc.unified_entry_body(main_fn), regs0, mem0,
       Sm.Bir.Step.ret{Word.zero(64n), mem_fin}):
  SRcP.unified_compose_turn0(~on_call, ~on_call_ref, main_fn, regs0, mem0, regs_dec, mem_dec,
    res, mem_res, Sm.Bir.Step.ret{Word.zero(64n), mem_fin}, hdec_in, hslot0, hmain, {==},
    rd => hg4 =>
      SRcP.exec_seq_ret(~on_call, ~on_call_ref,
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{4n}},
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
          SRc.SRc.inspect_res_stmt()},
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
        rd, mem_res, Word.zero(64n), mem_fin,
        SRcP.inspect_plain_bytes(~on_call, ~on_call_ref, rd, mem_res, res, hg4, hplain,
          regs_enc, mem_enc, mem_fin, henc, hreg4_pres, hdec)))

# --- PATH 1B: Final Session Turn (t >= 1, `k(next_arg)` returns plain byte-list -> `ret 0`, status 0) ---

def SRcP.unified_entry_final_turn_resume(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +main_fn: U32, +regs0: List<&2, Word(64n)>, +mem0: List<&2, Word(8n)>,
  +regs_dec: List<&2, Word(64n)>, +mem_dec: List<&2, Word(8n)>,
  +k: Word(64n), +res: Word(64n), +mem_res: List<&2, Word(8n)>,
  +regs_enc: List<&2, Word(64n)>, +mem_enc: List<&2, Word(8n)>, +mem_fin: List<&2, Word(8n)>,
  hdec_in: SRcP.ExecTo(~on_call, ~on_call_ref, Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 11n),
             regs0, mem0, Sm.Bir.Step.cont{regs_dec, mem_dec}),
  +hslotk: {Sm.Sem.load64(mem_dec, 520n) == k : Word(64n)},
  +hknz: {Sd.Word.is_zero(64n, k) == False{} : Bool},
  +hclos: {SRcP.is_closure(Sm.Sem.store64(mem_dec, 520n, Word.zero(64n)), k) == True{} : Bool},
  +hcall_ref: {on_call_ref(
                 U32{Sd.Word.low(32n, 32n, Sm.Sem.load64(Sm.Sem.store64(mem_dec, 520n, Word.zero(64n)), Sm.Sem.addr32(k, 8)))},
                 4, [k, Sm.Sem.reg_get(regs_dec, 2n)], Sm.Sem.store64(mem_dec, 520n, Word.zero(64n))) ==
               Sm.Bir.Step.ret{res, mem_res} : Sm.Bir.Step},
  +hplain: SRcP.PlainBytesRoot<mem_res, res>,
  henc: @+r_pre:List<&2, Word(64n)> ->
          {Sm.Sem.reg_get(r_pre, 4n) == res : Word(64n)} ->
          SRcP.ExecTo(~on_call, ~on_call_ref,
            Rc.Rc.emit_encode_bytes_fast(4n, 9n, 10n, 11n),
            r_pre, Sm.Sem.store64(mem_res, 520n, Word.zero(64n)),
            Sm.Bir.Step.cont{regs_enc, mem_enc}),
  +hreg4_pres: {Sm.Sem.reg_get(regs_enc, 4n) == res : Word(64n)},
  +hdec: {on_call(Em.Emit.fn.rt_dec(), [res], mem_enc) == Sm.Bir.Step.ret{Word.zero(64n), mem_fin} : Sm.Bir.Step}
) -> SRcP.ExecTo(~on_call, ~on_call_ref, SRc.SRc.unified_entry_body(main_fn), regs0, mem0,
       Sm.Bir.Step.ret{Word.zero(64n), mem_fin}):
  SRcP.unified_compose_resume(~on_call, ~on_call_ref, main_fn, regs0, mem0, regs_dec, mem_dec,
    k, res, mem_res, Sm.Bir.Step.ret{Word.zero(64n), mem_fin}, hdec_in, hslotk, hknz, hclos, hcall_ref, {==},
    rd => hg4 =>
      SRcP.exec_seq_ret(~on_call, ~on_call_ref,
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{4n}},
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
          SRc.SRc.inspect_res_stmt()},
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
        rd, mem_res, Word.zero(64n), mem_fin,
        SRcP.inspect_plain_bytes(~on_call, ~on_call_ref, rd, mem_res, res, hg4, hplain,
          regs_enc, mem_enc, mem_fin, henc, hreg4_pres, hdec)))

# --- PATH 2A: Interactive `Do{req, k}` on Turn 0 (`halt{3}`, `mem[520] = k`, heap preserved) ---

def SRcP.unified_entry_do_turn0(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +main_fn: U32, +regs0: List<&2, Word(64n)>, +mem0: List<&2, Word(8n)>,
  +regs_dec: List<&2, Word(64n)>, +mem_dec: List<&2, Word(8n)>,
  +res: Word(64n), +req: Word(64n), +k: Word(64n), +mem_res: List<&2, Word(8n)>,
  +regs_enc: List<&2, Word(64n)>, +mem_enc: List<&2, Word(8n)>, +mem_fin: List<&2, Word(8n)>,
  hdec_in: SRcP.ExecTo(~on_call, ~on_call_ref, Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 11n),
             regs0, mem0, Sm.Bir.Step.cont{regs_dec, mem_dec}),
  +hslot0: {Sm.Sem.load64(mem_dec, 520n) == Word.zero(64n) : Word(64n)},
  +hmain: {on_call(main_fn, [Sm.Sem.reg_get(regs_dec, 2n)], mem_dec) == Sm.Bir.Step.ret{res, mem_res} : Sm.Bir.Step},
  +hdo: SRcP.DoNode<mem_res, res, req, k>,
  henc: @+r_pre:List<&2, Word(64n)> ->
          {Sm.Sem.reg_get(r_pre, 7n) == req : Word(64n)} ->
          {Sm.Sem.reg_get(r_pre, 8n) == k : Word(64n)} ->
          SRcP.ExecTo(~on_call, ~on_call_ref,
            Rc.Rc.emit_encode_bytes_fast(7n, 9n, 10n, 11n),
            r_pre, Sm.Sem.store64(mem_res, 520n, k),
            Sm.Bir.Step.cont{regs_enc, mem_enc}),
  +hreg7_pres: {Sm.Sem.reg_get(regs_enc, 7n) == req : Word(64n)},
  +hdec: {on_call(Em.Emit.fn.rt_dec(), [req], mem_enc) == Sm.Bir.Step.ret{Word.zero(64n), mem_fin} : Sm.Bir.Step}
) -> SRcP.ExecTo(~on_call, ~on_call_ref, SRc.SRc.unified_entry_body(main_fn), regs0, mem0,
       Sm.Bir.Step.halt{3, mem_fin}):
  SRcP.unified_compose_turn0(~on_call, ~on_call_ref, main_fn, regs0, mem0, regs_dec, mem_dec,
    res, mem_res, Sm.Bir.Step.halt{3, mem_fin}, hdec_in, hslot0, hmain, {==},
    rd => hg4 =>
      SRcP.exec_seq_halt(~on_call, ~on_call_ref,
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{4n}},
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
          SRc.SRc.inspect_res_stmt()},
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
        rd, mem_res, 3, mem_fin,
        SRcP.inspect_do(~on_call, ~on_call_ref, rd, mem_res, res, req, k, hg4, hdo,
          regs_enc, mem_enc, mem_fin, henc, hreg7_pres, hdec)))

# --- PATH 2B: Interactive `Do{req', k'}` on Resume Turn t >= 1 (`call_ref` -> `halt{3}`, `mem[520] = k'`) ---

def SRcP.unified_entry_do_turn_resume(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +main_fn: U32, +regs0: List<&2, Word(64n)>, +mem0: List<&2, Word(8n)>,
  +regs_dec: List<&2, Word(64n)>, +mem_dec: List<&2, Word(8n)>,
  +k: Word(64n), +res: Word(64n), +req2: Word(64n), +k2: Word(64n), +mem_res: List<&2, Word(8n)>,
  +regs_enc: List<&2, Word(64n)>, +mem_enc: List<&2, Word(8n)>, +mem_fin: List<&2, Word(8n)>,
  hdec_in: SRcP.ExecTo(~on_call, ~on_call_ref, Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 11n),
             regs0, mem0, Sm.Bir.Step.cont{regs_dec, mem_dec}),
  +hslotk: {Sm.Sem.load64(mem_dec, 520n) == k : Word(64n)},
  +hknz: {Sd.Word.is_zero(64n, k) == False{} : Bool},
  +hclos: {SRcP.is_closure(Sm.Sem.store64(mem_dec, 520n, Word.zero(64n)), k) == True{} : Bool},
  +hcall_ref: {on_call_ref(
                 U32{Sd.Word.low(32n, 32n, Sm.Sem.load64(Sm.Sem.store64(mem_dec, 520n, Word.zero(64n)), Sm.Sem.addr32(k, 8)))},
                 4, [k, Sm.Sem.reg_get(regs_dec, 2n)], Sm.Sem.store64(mem_dec, 520n, Word.zero(64n))) ==
               Sm.Bir.Step.ret{res, mem_res} : Sm.Bir.Step},
  +hdo: SRcP.DoNode<mem_res, res, req2, k2>,
  henc: @+r_pre:List<&2, Word(64n)> ->
          {Sm.Sem.reg_get(r_pre, 7n) == req2 : Word(64n)} ->
          {Sm.Sem.reg_get(r_pre, 8n) == k2 : Word(64n)} ->
          SRcP.ExecTo(~on_call, ~on_call_ref,
            Rc.Rc.emit_encode_bytes_fast(7n, 9n, 10n, 11n),
            r_pre, Sm.Sem.store64(mem_res, 520n, k2),
            Sm.Bir.Step.cont{regs_enc, mem_enc}),
  +hreg7_pres: {Sm.Sem.reg_get(regs_enc, 7n) == req2 : Word(64n)},
  +hdec: {on_call(Em.Emit.fn.rt_dec(), [req2], mem_enc) == Sm.Bir.Step.ret{Word.zero(64n), mem_fin} : Sm.Bir.Step}
) -> SRcP.ExecTo(~on_call, ~on_call_ref, SRc.SRc.unified_entry_body(main_fn), regs0, mem0,
       Sm.Bir.Step.halt{3, mem_fin}):
  SRcP.unified_compose_resume(~on_call, ~on_call_ref, main_fn, regs0, mem0, regs_dec, mem_dec,
    k, res, mem_res, Sm.Bir.Step.halt{3, mem_fin}, hdec_in, hslotk, hknz, hclos, hcall_ref, {==},
    rd => hg4 =>
      SRcP.exec_seq_halt(~on_call, ~on_call_ref,
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{4n}},
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
          SRc.SRc.inspect_res_stmt()},
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
        rd, mem_res, 3, mem_fin,
        SRcP.inspect_do(~on_call, ~on_call_ref, rd, mem_res, res, req2, k2, hg4, hdo,
          regs_enc, mem_enc, mem_fin, henc, hreg7_pres, hdec)))

# ==============================================================================
# 5. `Session.unstep` Agreement, Multi-Turn `call_ref` Session Induction,
#    Option 1C Unification (`Session/proof.bend`), & Wasm 3.0 `CSim.call_sim` Lift
# ==============================================================================

# Exact `Program.unword` / `Program.unbytes` round-trips
def SRcP.unword_word(n: Nat, w: Word(n)) ->
  {Pg.Program.unword(n, Pg.Program.word(n, w)) == Some{w} : Maybe<&2, Word(n)>}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{True{}, +t}:
      %Equal.sym(Maybe<&2, Word(p)>, Pg.Program.unword(p, Pg.Program.word(p, t)), Some{t}, SRcP.unword_word(p, t)) :
        {Pg.Program.unword.con(p, True{}, Some{True{}}, _) == Some{WCon{True{}, t}} : Maybe<&2, Word(1n+p)>}
      {==}
    case 1n+p WCon{False{}, +t}:
      %Equal.sym(Maybe<&2, Word(p)>, Pg.Program.unword(p, Pg.Program.word(p, t)), Some{t}, SRcP.unword_word(p, t)) :
        {Pg.Program.unword.con(p, True{}, Some{False{}}, _) == Some{WCon{False{}, t}} : Maybe<&2, Word(1n+p)>}
      {==}

def SRcP.unbytes_bytes(bs: List<&2, Word(8n)>) ->
  {Pg.Program.unbytes(Pg.Program.bytes(bs)) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %Equal.sym(Maybe<&2, Word(8n)>, Pg.Program.unword(8n, Pg.Program.word(8n, b)), Some{b}, SRcP.unword_word(8n, b)) :
        {Pg.Program.unbytes.con(True{}, _, Pg.Program.unbytes(Pg.Program.bytes(rest))) == Some{Con{b, rest}} : Maybe<&2, List<&2, Word(8n)>>}
      %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.unbytes(Pg.Program.bytes(rest)), Some{rest}, SRcP.unbytes_bytes(rest)) :
        {Pg.Program.unbytes.con(True{}, Some{b}, _) == Some{Con{b, rest}} : Maybe<&2, List<&2, Word(8n)>>}
      {==}

# Bend2 `Do{req, k}` constructor term matching `Session.unstep`
def SRcP.do_term(req: List<&2, Word(8n)>, k: Bk.Term) -> Bk.Term:
  Pg.Program.ctor(Sn.Session.name.do(), [Pg.Program.bytes(req), k])

# Theorem 5a: `Session.unstep` decodes every plain byte-list to `Session.Step.halt{out}`!
def SRcP.unstep_bytes(+out: List<&2, Word(8n)>) ->
  {Sn.Session.unstep(Pg.Program.bytes(out)) == Some{Sn.Session.Step.halt{out}} : Maybe<&2, Sn.Session.Step>}:
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.unbytes(Pg.Program.bytes(out)), Some{out}, SRcP.unbytes_bytes(out)) :
    {Sn.Session.unstep.or_do(_, Pg.Program.bytes(out)) == Some{Sn.Session.Step.halt{out}} : Maybe<&2, Sn.Session.Step>}
  {==}

# Theorem 5b: `Session.unstep` decodes every `Do{req, k}` term to `Session.Step.do{req, k}`!
def SRcP.unstep_do(+req: List<&2, Word(8n)>, +k: Bk.Term) ->
  {Sn.Session.unstep(SRcP.do_term(req, k)) == Some{Sn.Session.Step.do{req, k}} : Maybe<&2, Sn.Session.Step>}:
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.unbytes(Pg.Program.bytes(req)), Some{req}, SRcP.unbytes_bytes(req)) :
    {Sn.Session.unstep.from_do(Sn.Session.unstep.do(True{}, _, k)) == Some{Sn.Session.Step.do{req, k}} : Maybe<&2, Sn.Session.Step>}
  {==}

# Multi-turn trace produced by iterating `SRc.unified_entry_body(main_fn)` in `CSim.exec`:
# captures both Turn 0 (`mem[520] == 0`, calling `main_fn`) and Turn t >= 1
# (`mem[520] == k != 0`, calling `k(r)` via `call_ref`) across arbitrary reply lists `rs`.
type SRcP.TurnOutcome is Data:
  SRcP.TurnOutcome.halt{out: List<&2, Word(8n)>, mem_fin: List<&2, Word(8n)>}
  SRcP.TurnOutcome.do{req: List<&2, Word(8n)>, k_ptr: Word(64n), mem_next: List<&2, Word(8n)>}

# One-turn Bir simulation step matching a `Session.Step` (`halt{out}` -> `ret 0` with
# `mem[520] == 0`; `do{req, k}` -> `halt{3}` with `mem[520] == k_ptr != 0`).
def SRcP.BirTurnSim(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  main_fn: U32, regs: List<&2, Word(64n)>, mem: List<&2, Word(8n)>,
  st: Sn.Session.Step, out: SRcP.TurnOutcome
) -> Type:
  match st out:
    case Sn.Session.Step.halt{out_bs} SRcP.TurnOutcome.halt{out_bs2, mem_fin}:
      {out_bs == out_bs2 : List<&2, Word(8n)>} &
      SRcP.ExecTo(~on_call, ~on_call_ref, SRc.SRc.unified_entry_body(main_fn), regs, mem,
        Sm.Bir.Step.ret{Word.zero(64n), mem_fin}) &
      {Sm.Sem.load64(mem_fin, 520n) == Word.zero(64n) : Word(64n)}
    case Sn.Session.Step.do{req_bs, _} SRcP.TurnOutcome.do{req_bs2, k_ptr, mem_next}:
      {req_bs == req_bs2 : List<&2, Word(8n)>} &
      SRcP.ExecTo(~on_call, ~on_call_ref, SRc.SRc.unified_entry_body(main_fn), regs, mem,
        Sm.Bir.Step.halt{3, mem_next}) &
      {Sm.Sem.load64(mem_next, 520n) == k_ptr : Word(64n)} &
      {Sd.Word.is_zero(64n, k_ptr) == False{} : Bool}
    case _ _:
      Empty

# Multi-turn trace execution chain witness matching `Session.gives.turn`
def SRcP.MultiTurnRun.halt_chain(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  main_fn: U32, reqs: List<&2, List<&2, Word(8n)>>, rs: List<&2, List<&2, Word(8n)>>
) -> Type:
  match reqs:
    case Nil{}:
      Sigma<List<&2, Word(64n)>, regs =>
        Sigma<List<&2, Word(8n)>, mem =>
          Sigma<List<&2, Word(8n)>, mem_fin =>
            SRcP.ExecTo(~on_call, ~on_call_ref, SRc.SRc.unified_entry_body(main_fn), regs, mem,
              Sm.Bir.Step.ret{Word.zero(64n), mem_fin}) &
            {Sm.Sem.load64(mem_fin, 520n) == Word.zero(64n) : Word(64n)}>>>
    case Con{_, reqs2}:
      match rs:
        case Nil{}: Empty
        case Con{_, rs2}:
          Sigma<List<&2, Word(64n)>, regs =>
            Sigma<List<&2, Word(8n)>, mem =>
              Sigma<Word(64n), k_ptr =>
                Sigma<List<&2, Word(8n)>, mem_next =>
                  SRcP.ExecTo(~on_call, ~on_call_ref, SRc.SRc.unified_entry_body(main_fn), regs, mem,
                    Sm.Bir.Step.halt{3, mem_next}) &
                  {Sm.Sem.load64(mem_next, 520n) == k_ptr : Word(64n)} &
                  {Sd.Word.is_zero(64n, k_ptr) == False{} : Bool} &
                  SRcP.MultiTurnRun.halt_chain(~on_call, ~on_call_ref, main_fn, reqs2, rs2)>>>>

def SRcP.MultiTurnRun.yield_chain(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  main_fn: U32, reqs: List<&2, List<&2, Word(8n)>>, rs: List<&2, List<&2, Word(8n)>>
) -> Type:
  match reqs:
    case Nil{}: Empty
    case Con{_, reqs2}:
      match reqs2 rs:
        case Nil{} Nil{}:
          Sigma<List<&2, Word(64n)>, regs =>
            Sigma<List<&2, Word(8n)>, mem =>
              Sigma<Word(64n), k_ptr =>
                Sigma<List<&2, Word(8n)>, mem_next =>
                  SRcP.ExecTo(~on_call, ~on_call_ref, SRc.SRc.unified_entry_body(main_fn), regs, mem,
                    Sm.Bir.Step.halt{3, mem_next}) &
                  {Sm.Sem.load64(mem_next, 520n) == k_ptr : Word(64n)} &
                  {Sd.Word.is_zero(64n, k_ptr) == False{} : Bool}>>>>
        case Con{r1, reqs3} Con{_, rs2}:
          Sigma<List<&2, Word(64n)>, regs =>
            Sigma<List<&2, Word(8n)>, mem =>
              Sigma<Word(64n), k_ptr =>
                Sigma<List<&2, Word(8n)>, mem_next =>
                  SRcP.ExecTo(~on_call, ~on_call_ref, SRc.SRc.unified_entry_body(main_fn), regs, mem,
                    Sm.Bir.Step.halt{3, mem_next}) &
                  {Sm.Sem.load64(mem_next, 520n) == k_ptr : Word(64n)} &
                  {Sd.Word.is_zero(64n, k_ptr) == False{} : Bool} &
                  SRcP.MultiTurnRun.yield_chain(~on_call, ~on_call_ref, main_fn, Con{r1, reqs3}, rs2)>>>>
        case _ _: Empty

def SRcP.MultiTurnRun(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  main_fn: U32, rs: List<&2, List<&2, Word(8n)>>, tr: Sn.Session.Trace
) -> Type:
  match tr:
    case Sn.Session.Trace.halt{reqs, _}:
      SRcP.MultiTurnRun.halt_chain(~on_call, ~on_call_ref, main_fn, reqs, rs)
    case Sn.Session.Trace.yield{reqs}:
      SRcP.MultiTurnRun.yield_chain(~on_call, ~on_call_ref, main_fn, reqs, rs)

def SRcP.gives_turn_halt_any_rs(
  +ds: List<&2, Bk.Def>, rs: List<&2, List<&2, Word(8n)>>, +out_bs: List<&2, Word(8n)>, +ns: List<&2, Nat>
) -> {Sn.Session.gives.turn(ds, rs, Some{Sn.Session.Step.halt{out_bs}}, ns) ==
      Some{Sn.Session.Trace.halt{[], out_bs}} : Maybe<&2, Sn.Session.Trace>}:
  match rs:
    case Nil{}: {==}
    case Con{_, _}: {==}

# Theorem 5c: Multi-turn `SRc.unified_entry_body` session induction matching
# `Session.gives.turn` across arbitrary host response lists `rs`!
def SRcP.multi_turn_step_halt(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +main_fn: U32, +ds: List<&2, Bk.Def>, +rs: List<&2, List<&2, Word(8n)>>, +ns: List<&2, Nat>,
  +out_bs: List<&2, Word(8n)>, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +mem_fin: List<&2, Word(8n)>,
  hexec: SRcP.ExecTo(~on_call, ~on_call_ref, SRc.SRc.unified_entry_body(main_fn), regs, mem,
           Sm.Bir.Step.ret{Word.zero(64n), mem_fin}),
  hslot0: {Sm.Sem.load64(mem_fin, 520n) == Word.zero(64n) : Word(64n)}
) -> {Sn.Session.gives.turn(ds, rs, Some{Sn.Session.Step.halt{out_bs}}, ns) ==
      Some{Sn.Session.Trace.halt{[], out_bs}} : Maybe<&2, Sn.Session.Trace>} &
     SRcP.MultiTurnRun(~on_call, ~on_call_ref, main_fn, rs, Sn.Session.Trace.halt{[], out_bs}):
  (SRcP.gives_turn_halt_any_rs(ds, rs, out_bs, ns),
   Tuple{regs, Tuple{mem, Tuple{mem_fin, (hexec, hslot0)}}})

def SRcP.multi_turn_step_do_yield(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +main_fn: U32, +ds: List<&2, Bk.Def>, +ns: List<&2, Nat>,
  +req_bs: List<&2, Word(8n)>, +k_term: Bk.Term, +k_ptr: Word(64n),
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +mem_next: List<&2, Word(8n)>,
  hexec: SRcP.ExecTo(~on_call, ~on_call_ref, SRc.SRc.unified_entry_body(main_fn), regs, mem,
           Sm.Bir.Step.halt{3, mem_next}),
  hslotk: {Sm.Sem.load64(mem_next, 520n) == k_ptr : Word(64n)},
  hknz: {Sd.Word.is_zero(64n, k_ptr) == False{} : Bool}
) -> {Sn.Session.gives.turn(ds, Nil{}, Some{Sn.Session.Step.do{req_bs, k_term}}, ns) ==
      Some{Sn.Session.Trace.yield{[req_bs]}} : Maybe<&2, Sn.Session.Trace>} &
     SRcP.MultiTurnRun(~on_call, ~on_call_ref, main_fn, Nil{}, Sn.Session.Trace.yield{[req_bs]}):
  ({==}, Tuple{regs, Tuple{mem, Tuple{k_ptr, Tuple{mem_next, (hexec, (hslotk, hknz))}}}})

def SRcP.multi_turn_step_do_cons(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +main_fn: U32, +ds: List<&2, Bk.Def>,
  +r0: List<&2, Word(8n)>, +rs2: List<&2, List<&2, Word(8n)>>,
  +n0: Nat, +ns2: List<&2, Nat>,
  +req_bs: List<&2, Word(8n)>, +k_term: Bk.Term, +k_ptr: Word(64n),
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +mem_next: List<&2, Word(8n)>,
  tr2: Sn.Session.Trace,
  hexec: SRcP.ExecTo(~on_call, ~on_call_ref, SRc.SRc.unified_entry_body(main_fn), regs, mem,
           Sm.Bir.Step.halt{3, mem_next}),
  hslotk: {Sm.Sem.load64(mem_next, 520n) == k_ptr : Word(64n)},
  hknz: {Sd.Word.is_zero(64n, k_ptr) == False{} : Bool},
  hnext_gives: {Sn.Session.gives.turn(ds, rs2,
                  Sn.Session.step_of(ds, El.Eval.steps(n0, ds, Sn.Session.resume(k_term, r0))), ns2) ==
                Some{tr2} : Maybe<&2, Sn.Session.Trace>},
  hrest: SRcP.MultiTurnRun(~on_call, ~on_call_ref, main_fn, rs2, tr2)
) -> Sigma<Sn.Session.Trace, tr =>
       {Sn.Session.gives.turn(ds, Con{r0, rs2}, Some{Sn.Session.Step.do{req_bs, k_term}}, Con{n0, ns2}) ==
        Some{tr} : Maybe<&2, Sn.Session.Trace>} &
       SRcP.MultiTurnRun(~on_call, ~on_call_ref, main_fn, Con{r0, rs2}, tr)>:
  match tr2:
    case Sn.Session.Trace.halt{+reqs2, +out_bs}:
      +hg = Equal.cong(Maybe<&2, Sn.Session.Trace>, Maybe<&2, Sn.Session.Trace>,
        m => Sn.Session.trace.cons(req_bs, m),
        Sn.Session.gives.turn(ds, rs2, Sn.Session.step_of(ds, El.Eval.steps(n0, ds, Sn.Session.resume(k_term, r0))), ns2),
        Some{Sn.Session.Trace.halt{reqs2, out_bs}}, hnext_gives)
      Tuple{Sn.Session.Trace.halt{Con{req_bs, reqs2}, out_bs},
        (hg, Tuple{regs, Tuple{mem, Tuple{k_ptr, Tuple{mem_next, (hexec, (hslotk, (hknz, hrest)))}}}})}
    case Sn.Session.Trace.yield{reqs2}:
      match reqs2:
        case Nil{}:
          Empty.absurd(
            Sigma<Sn.Session.Trace, tr =>
              {Sn.Session.gives.turn(ds, Con{r0, rs2}, Some{Sn.Session.Step.do{req_bs, k_term}}, Con{n0, ns2}) ==
               Some{tr} : Maybe<&2, Sn.Session.Trace>} &
              SRcP.MultiTurnRun(~on_call, ~on_call_ref, main_fn, Con{r0, rs2}, tr)>,
            hrest)
        case Con{+r1, +reqs3}:
          +hg = Equal.cong(Maybe<&2, Sn.Session.Trace>, Maybe<&2, Sn.Session.Trace>,
            m => Sn.Session.trace.cons(req_bs, m),
            Sn.Session.gives.turn(ds, rs2, Sn.Session.step_of(ds, El.Eval.steps(n0, ds, Sn.Session.resume(k_term, r0))), ns2),
            Some{Sn.Session.Trace.yield{Con{r1, reqs3}}}, hnext_gives)
          Tuple{Sn.Session.Trace.yield{Con{req_bs, Con{r1, reqs3}}},
            (hg, Tuple{regs, Tuple{mem, Tuple{k_ptr, Tuple{mem_next, (hexec, (hslotk, (hknz, hrest)))}}}})}

# Theorem 5d: Option 1C Batch <-> Session Semantic Unification (bridging `Session/proof.bend`)
# Connects `Program.gives` <-> `Session.gives` (halt{[], o}), `Program.need` == `Session.need`,
# and `Wasm.run` -> `Wasm.run_session` for ONE unified compiled module `SRc.link_unified`!
def SRcP.option1c_batch_to_session(
  +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +n: Nat, +rs: List<&2, List<&2, Word(8n)>>, +o: List<&2, Word(8n)>,
  +f: Nat, +w: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine,
  hgives: {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  hrun: {Wn.Wasm.run(f, w, i, eng) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome}
) -> {Sn.Session.gives(p, i, rs, [n]) == Some{Sn.Session.Trace.halt{[], o}} : Maybe<&2, Sn.Session.Trace>} &
     {Sn.Session.need(p, i, [], [n]) == Pg.Program.need(p, i, n) : Nat} &
     {Wn.Wasm.run_session(f, w, i, rs, eng) == Wn.Wasm.SessionOutcome.halt{[], o} : Wn.Wasm.SessionOutcome}:
  (SPr.SPr.program_gives_to_session_halt(p, i, n, rs, o, hgives),
   (SPr.SPr.session_need_eq_program_need(p, i, n),
    SPr.SPr.batch_result_is_halt(f, w, i, rs, eng, o, hrun)))

def SRcP.option1c_session_halt_to_batch(
  +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +ns: List<&2, Nat>, +o: List<&2, Word(8n)>,
  h: {Sn.Session.gives(p, i, rs, ns) == Some{Sn.Session.Trace.halt{[], o}} : Maybe<&2, Sn.Session.Trace>}
) -> Sigma<Nat, n => {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>:
  SPr.SPr.session_halt_to_program_gives(p, i, rs, ns, o, h)

# Theorem 5e: Full Wasm 3.0 Multi-Frame Simulation Lift (`CSim.call_sim`) for
# `SRc.unified_entry_body(main_fn)` (including `call_ref` table-0 continuation dispatch)!
def SRcP.unified_entry_wasm_call_sim(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~CCtx: Data,
  ~TCtx: Data,
  ~callee_spec: CCtx -> @+fx:Ex.Wasm.Fixed -> @+tables:List<&2, Ex.Wasm.Tab> ->
    @+min_pages:Word(64n) -> @+max:Maybe<&2, Word(64n)> ->
    @+fn_idx:U32 -> @+args:List<&2, Word(64n)> -> @+mem:List<&2, Word(8n)> -> @+s0:Ex.Wasm.Store ->
    CSim.CSim.StoreOk<s0, mem, min_pages, max, tables> ->
    {CSim.CSim.is_ret_or_halt(on_call(fn_idx, args, mem)) == True{} : Bool} ->
    CSim.CSim.FuncCallOk<fx, tables, min_pages, max, fn_idx, args, s0, on_call(fn_idx, args, mem)>,
  ~table_spec: TCtx -> @+fx:Ex.Wasm.Fixed -> @+tables:List<&2, Ex.Wasm.Tab> ->
    @+min_pages:Word(64n) -> @+max:Maybe<&2, Word(64n)> ->
    @+idx:U32 -> @+ty_idx:U32 -> @+args:List<&2, Word(64n)> -> @+mem:List<&2, Word(8n)> -> @+s0:Ex.Wasm.Store ->
    CSim.CSim.StoreOk<s0, mem, min_pages, max, tables> ->
    {CSim.CSim.is_ret_or_halt(on_call_ref(idx, ty_idx, args, mem)) == True{} : Bool} ->
    CSim.CSim.TableCallOk<fx, tables, min_pages, max, idx, ty_idx, args, s0, on_call_ref(idx, ty_idx, args, mem)>,
  +fuel: Nat, +main_fn: U32, +cctx: CCtx, +tctx: TCtx,
  +fx: Ex.Wasm.Fixed, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +hs0: CSim.CSim.StoreOk<st, mem, min_pages, max, tables>,
  +hok: {CSim.CSim.stmt_ok(~on_call, ~on_call_ref, fuel, SRc.SRc.unified_entry_body(main_fn), regs, mem, min_pages) == True{} : Bool}
) -> CSim.CSim.CallOut(fx, min_pages, max, tables,
       Ex.Wasm.Frame{CSim.CSim.ast_stmt(SRc.SRc.unified_entry_body(main_fn)), Nil{}, 1n, Nil{}, Sim.Sim.locals_of(regs)},
       st, cs0,
       CSim.CSim.exec(~on_call, ~on_call_ref, fuel, SRc.SRc.unified_entry_body(main_fn), regs, mem)):
  CSim.CSim.call_sim(~on_call, ~on_call_ref, ~CCtx, ~TCtx, ~callee_spec, ~table_spec,
    fuel, SRc.SRc.unified_entry_body(main_fn), cctx, tctx, fx, regs, mem, st, cs0, min_pages, max, tables, hs0, hok)

# Closed leaf-oracle instantiation of `SRcP.unified_entry_wasm_call_sim` (also witnesses
# BendTT template models for `~callee_spec` and `~table_spec`).
def SRcP.unified_entry_wasm_call_sim.pure(
  +fuel: Nat, +main_fn: U32, +fx: Ex.Wasm.Fixed,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +hs0: CSim.CSim.StoreOk<st, mem, min_pages, max, tables>,
  +hok: {CSim.CSim.stmt_ok(~CSim.CSim.no_call_oracle, ~CSim.CSim.no_ref_oracle, fuel,
           SRc.SRc.unified_entry_body(main_fn), regs, mem, min_pages) == True{} : Bool}
) -> CSim.CSim.CallOut(fx, min_pages, max, tables,
       Ex.Wasm.Frame{CSim.CSim.ast_stmt(SRc.SRc.unified_entry_body(main_fn)), Nil{}, 1n, Nil{}, Sim.Sim.locals_of(regs)},
       st, cs0,
       CSim.CSim.exec(~CSim.CSim.no_call_oracle, ~CSim.CSim.no_ref_oracle, fuel, SRc.SRc.unified_entry_body(main_fn), regs, mem)):
  SRcP.unified_entry_wasm_call_sim(~CSim.CSim.no_call_oracle, ~CSim.CSim.no_ref_oracle,
    ~Unit, ~Unit, ~CSim.CSim.no_callee_spec, ~CSim.CSim.no_table_spec,
    fuel, main_fn, Unit{}, Unit{}, fx, regs, mem, st, cs0, min_pages, max, tables, hs0, hok)
