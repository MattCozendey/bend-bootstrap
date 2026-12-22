import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../../Incremental/proof.bend as IncP
import ../../Wasm/shared/shared/syntax.bend as Sx
import ../../Wasm/shared/valid.bend as Vd
import ../../Wasm/shared/exec.bend as Ex
import ../../Wasm/impl.bend as Wn
import ../../Supercompiler/impl.bend as Opt
import ../../Supercompiler/spec.bend as Sp
import ../../Supercompiler/book_complete.bend as BC
import ../../Supercompiler/tier1_book_proof.bend as T1B
import ../../Supercompiler/tier1_opt_proof.bend as T1Opt
import ../../Supercompiler/space_proof.bend as SpP
import ../../Supercompiler/Scc/impl.bend as Scc
import ../impl.bend as BkEnd
import ../Ir/impl.bend as Ir
import ../Ir/sem.bend as Sm
import ../Runtime/impl.bend as Rt
import ../Runtime/proof.bend as RP
import ../Runtime/rt_dec_proof.bend as RtDP
import ../WasmEmit/impl.bend as Em
import ../WasmEmit/proof.bend as WEP
import ../WasmEmit/sim_proof.bend as Sim
import ../WasmEmit/valid_bir_proof.bend as VBP
import ../WasmEmit/call_sim_proof.bend as CSim
import ../Lower/impl.bend as Lw
import ../Lower/analysis.bend as An
import ../Lower/rc.bend as Rc
import ../Lower/rc_proof.bend as RcP
import ../Lower/book_sim_proof.bend as BSp

# Backend.Router.multi_def_proof
# ==============================
#
# End-to-end Slice-1 Perceus-RC & Supercompiler composition proofs for modules
# emitted by `Rc.compile_slice1(Opt.book_tier1(opt_fuel, ds))`:
#
#   1. Static Wasm 3.0 call-frame bound (`<= 16 = Program.frames()` from
#      `Analysis.max_direct_depth() = 10n`):
#      - `MDP.plan_book_depth_ok`
#      - `MDP.slice1_plan_depth_bound`
#      - `MDP.slice1_wasm_frame_bound`
#      - `MDP.holds_grants_slice1`
#   2. `Rc.entry_wrapper` Wasm 3.0 validation, `VBP.valid_link`, &
#      `VBP.link_in_subset` composition:
#      - `MDP.entry_wrapper_stmt_ok`
#      - `MDP.entry_wrapper_stmt_wf`
#      - `MDP.compile_slice1_unpack`
#      - `MDP.slice1_valid_module`
#      - `MDP.slice1_in_subset` (README 2.5 Law 4)
#   3. Runtime `rt_dec` + Perceus RC `HeapRC` + `CSim` multi-frame Wasm 3.0
#      simulation lift:
#      - `MDP.slice1_rt_dec_callee`
#      - `MDP.slice1_entry_wasm_call_sim`
#      - `MDP.slice1_entry_wasm_call_sim_pure`
#   4. 2-tier Supercompiler soundness, completeness (`k <= n`), and
#      `Program.largest` space preservation (`<= 1.00x`):
#      - `MDP.tier1_result_sound`
#      - `MDP.tier1_result_complete_space`
#   5. The 4 `README.md` 2.5 theorems for Slice-1 modules emitted by
#      `Rc.compile_slice1(Opt.book_tier1(opt_fuel, ds))`:
#      - `MDP.slice1_no_wrong_result`
#      - `MDP.slice1_no_other_failure`
#      - `MDP.slice1_enough_memory`
#      - `MDP.slice1_in_subset`

# ==============================================================================
# 0. Basic Logic, Arithmetic, & List Helpers
# ==============================================================================

def MDP.ft(-G: Type, h: {False{} == True{} : Bool}) -> G:
  VBP.VBP.ft(G, h)

def MDP.tf(-G: Type, h: {True{} == False{} : Bool}) -> G:
  VBP.VBP.ft(G, Equal.sym(Bool, True{}, False{}, h))

def MDP.and_l(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  VBP.VBP.and_l(a, b, h)

def MDP.and_r(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  VBP.VBP.and_r(a, b, h)

def MDP.and_intro(a: Bool, b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) ->
  {Bool.and(a, b) == True{} : Bool}:
  VBP.VBP.and_intro(a, b, ha, hb)

def MDP.bool_or_r(a: Bool, b: Bool, hb: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: hb

def MDP.nat_max_3(ma: Nat) -> {Nat.max(3n, ma) == 3n+Nat.sub(ma, 3n) : Nat}:
  match ma:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n+(+k):
      Equal.cong(Nat, Nat, x => 3n+x, k, Nat.sub(k, 0n), Equal.sym(Nat, Nat.sub(k, 0n), k, BC.BC.sub_zero(k)))

def MDP.len_append_one(-A: Data, xs: List<&2, A>, +x: A) ->
  {List.length(&2, A, List.append(&2, A, xs, [x])) == 1n+List.length(&2, A, xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{_, t}:
      Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, A, List.append(&2, A, t, [x])), 1n+List.length(&2, A, t),
        MDP.len_append_one(A, t, x))

def MDP.unit_codes_append(a: List<&2, BkEnd.CompiledUnit>, +b: List<&2, BkEnd.CompiledUnit>) ->
  {Em.Emit.unit_codes(List.append(&2, BkEnd.CompiledUnit, a, b)) ==
   List.append(&2, List<&2, Word(8n)>, Em.Emit.unit_codes(a), Em.Emit.unit_codes(b)) : List<&2, List<&2, Word(8n)>>}:
  match a:
    case Nil{}: {==}
    case Con{BkEnd.CompiledUnit{_, _, _, +code, _}, t}:
      Equal.cong(List<&2, List<&2, Word(8n)>>, List<&2, List<&2, Word(8n)>>, xs => Con{code, xs},
        Em.Emit.unit_codes(List.append(&2, BkEnd.CompiledUnit, t, b)),
        List.append(&2, List<&2, Word(8n)>, Em.Emit.unit_codes(t), Em.Emit.unit_codes(b)),
        MDP.unit_codes_append(t, b))

def MDP.emit_funcs_append(a: List<&2, Ir.Bir.Func>, +b: List<&2, Ir.Bir.Func>) ->
  {VBP.VBP.emit_funcs(List.append(&2, Ir.Bir.Func, a, b)) ==
   List.append(&2, List<&2, Word(8n)>, VBP.VBP.emit_funcs(a), VBP.VBP.emit_funcs(b)) : List<&2, List<&2, Word(8n)>>}:
  match a:
    case Nil{}: {==}
    case Con{+f, t}:
      Equal.cong(List<&2, List<&2, Word(8n)>>, List<&2, List<&2, Word(8n)>>, xs => Con{Em.Emit.func_body(f), xs},
        VBP.VBP.emit_funcs(List.append(&2, Ir.Bir.Func, t, b)),
        List.append(&2, List<&2, Word(8n)>, VBP.VBP.emit_funcs(t), VBP.VBP.emit_funcs(b)),
        MDP.emit_funcs_append(t, b))

def MDP.funcs_stmt_ok_append(a: List<&2, Ir.Bir.Func>, +b: List<&2, Ir.Bir.Func>,
  +ha: {VBP.VBP.funcs_stmt_ok(a) == True{} : Bool},
  hb: {VBP.VBP.funcs_stmt_ok(b) == True{} : Bool}
) -> {VBP.VBP.funcs_stmt_ok(List.append(&2, Ir.Bir.Func, a, b)) == True{} : Bool}:
  match a:
    case Nil{}: hb
    case Con{Ir.Bir.Func{_, _, +bd, _}, +t}:
      MDP.and_intro(WEP.WEP.stmt_ok(bd), VBP.VBP.funcs_stmt_ok(List.append(&2, Ir.Bir.Func, t, b)),
        MDP.and_l(WEP.WEP.stmt_ok(bd), VBP.VBP.funcs_stmt_ok(t), ha),
        MDP.funcs_stmt_ok_append(t, b, MDP.and_r(WEP.WEP.stmt_ok(bd), VBP.VBP.funcs_stmt_ok(t), ha), hb))

def MDP.funcs_stmt_ok_one(f: Ir.Bir.Func, +h: {WEP.WEP.stmt_ok(VBP.VBP.func_body(f)) == True{} : Bool}) ->
  {VBP.VBP.funcs_stmt_ok([f]) == True{} : Bool}:
  match f:
    case Ir.Bir.Func{_, _, +bd, _}:
      MDP.and_intro(WEP.WEP.stmt_ok(bd), True{}, h, {==})

def MDP.user_funcs_wf_append(
  +c: Vd.Wasm.Ctx, ts1: List<&2, U32>, fs1: List<&2, Ir.Bir.Func>,
  +ts2: List<&2, U32>, +fs2: List<&2, Ir.Bir.Func>,
  +h1: {VBP.VBP.user_funcs_wf(c, ts1, fs1) == True{} : Bool},
  h2: {VBP.VBP.user_funcs_wf(c, ts2, fs2) == True{} : Bool}
) -> {VBP.VBP.user_funcs_wf(c, List.append(&2, U32, ts1, ts2), List.append(&2, Ir.Bir.Func, fs1, fs2)) == True{} : Bool}:
  match ts1 fs1:
    case Nil{} Nil{}: h2
    case Nil{} Con{_, _}: MDP.ft({VBP.VBP.user_funcs_wf(c, ts2, List.append(&2, Ir.Bir.Func, fs1, fs2)) == True{} : Bool}, h1)
    case Con{_, _} Nil{}: MDP.ft({VBP.VBP.user_funcs_wf(c, List.append(&2, U32, ts1, ts2), fs2) == True{} : Bool}, h1)
    case Con{+ty, +t1} Con{+f, +f1}:
      +p1 = VBP.VBP.is_ft_i64(Vd.Wasm.valid.functype(c, ty), VBP.VBP.func_params(f))
      +p2 = VBP.VBP.stmt_wf(Vd.Wasm.Ctx.func(c, [VBP.VBP.i64()]), VBP.VBP.func_locs(f), VBP.VBP.func_body(f))
      +p3 = VBP.VBP.user_funcs_wf(c, t1, f1)
      MDP.and_intro(p1, p2 && VBP.VBP.user_funcs_wf(c, List.append(&2, U32, t1, ts2), List.append(&2, Ir.Bir.Func, f1, fs2)),
        MDP.and_l(p1, p2 && p3, h1),
        MDP.and_intro(p2, VBP.VBP.user_funcs_wf(c, List.append(&2, U32, t1, ts2), List.append(&2, Ir.Bir.Func, f1, fs2)),
          MDP.and_l(p2, p3, MDP.and_r(p1, p2 && p3, h1)),
          MDP.user_funcs_wf_append(c, t1, f1, ts2, fs2, MDP.and_r(p2, p3, MDP.and_r(p1, p2 && p3, h1)), h2)))

def MDP.user_funcs_wf_one(
  +c: Vd.Wasm.Ctx, +ty: U32, +f: Ir.Bir.Func,
  +h1: {VBP.VBP.is_ft_i64(Vd.Wasm.valid.functype(c, ty), VBP.VBP.func_params(f)) == True{} : Bool},
  +h2: {VBP.VBP.stmt_wf(Vd.Wasm.Ctx.func(c, [VBP.VBP.i64()]), VBP.VBP.func_locs(f), VBP.VBP.func_body(f)) == True{} : Bool}
) -> {VBP.VBP.user_funcs_wf(c, [ty], [f]) == True{} : Bool}:
  MDP.and_intro(
    VBP.VBP.is_ft_i64(Vd.Wasm.valid.functype(c, ty), VBP.VBP.func_params(f)),
    VBP.VBP.stmt_wf(Vd.Wasm.Ctx.func(c, [VBP.VBP.i64()]), VBP.VBP.func_locs(f), VBP.VBP.func_body(f)) && True{},
    h1,
    MDP.and_intro(
      VBP.VBP.stmt_wf(Vd.Wasm.Ctx.func(c, [VBP.VBP.i64()]), VBP.VBP.func_locs(f), VBP.VBP.func_body(f)),
      True{}, h2, {==}))

# ==============================================================================
# 1. Static Wasm 3.0 Call-Frame Bound (`<= 16 = Program.frames()`)
# ==============================================================================

def MDP.plan_entry_ok(p: An.Analysis.DefPlan) -> Bool:
  match p:
    case An.Analysis.DefPlan{_, m, dp}:
      Bool.or(Bool.not(An.Analysis.mode_is_slice1(m)), Nat.is_le(dp, An.Analysis.max_direct_depth()))

def MDP.plans_depth_ok(ps: List<&2, An.Analysis.DefPlan>) -> Bool:
  match ps:
    case Nil{}: True{}
    case Con{p, rest}: MDP.plan_entry_ok(p) && MDP.plans_depth_ok(rest)

def MDP.mark_bump_depth_ok(
  ds: List<&2, Bk.Def>, +depth: Nat, acc: List<&2, An.Analysis.DefPlan>,
  hacc: {MDP.plans_depth_ok(acc) == True{} : Bool}
) -> {MDP.plans_depth_ok(An.Analysis.mark_bump(ds, depth, acc)) == True{} : Bool}:
  match ds:
    case Nil{}: hacc
    case Con{Bk.Def{k, _, _, _}, rest}:
      MDP.mark_bump_depth_ok(rest, depth, Con{An.Analysis.DefPlan{k, An.Analysis.CallMode.bump_stack{}, depth}, acc}, hacc)

def MDP.mode_for_direct_ok(
  shallow: Bool, +dp: Nat, +hsh: {Nat.is_le(dp, An.Analysis.max_direct_depth()) == shallow : Bool}
) -> {Bool.or(Bool.not(An.Analysis.mode_is_slice1(An.Analysis.mode_for_direct(shallow))),
              Nat.is_le(dp, An.Analysis.max_direct_depth())) == True{} : Bool}:
  match shallow:
    case True{}: MDP.bool_or_r(False{}, Nat.is_le(dp, An.Analysis.max_direct_depth()), hsh)
    case False{}: {==}

def MDP.mode_for_self_ok(
  tail_ok: Bool, shallow: Bool, +dp: Nat,
  +hsh: {Nat.is_le(dp, An.Analysis.max_direct_depth()) == shallow : Bool}
) -> {Bool.or(Bool.not(An.Analysis.mode_is_slice1(An.Analysis.mode_for_self(tail_ok, shallow))),
              Nat.is_le(dp, An.Analysis.max_direct_depth())) == True{} : Bool}:
  match tail_ok shallow:
    case True{} True{}: MDP.bool_or_r(False{}, Nat.is_le(dp, An.Analysis.max_direct_depth()), hsh)
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def MDP.plan_single_sig_depth_ok(
  +k: List<&2, Word(8n)>, +v: Bk.Term, si: An.Analysis.SigInfo, +dp: Nat,
  +acc: List<&2, An.Analysis.DefPlan>,
  hacc: {MDP.plans_depth_ok(acc) == True{} : Bool}
) -> {MDP.plans_depth_ok(An.Analysis.plan_single.sig(k, v, si, Nat.is_le(dp, An.Analysis.max_direct_depth()), dp, acc)) == True{} : Bool}:
  match si:
    case An.Analysis.SigInfo{+ar, _}:
      MDP.and_intro(
        Bool.or(Bool.not(An.Analysis.mode_is_slice1(An.Analysis.mode_for_self(An.Analysis.is_self_tail_only(v, k, ar), Nat.is_le(dp, An.Analysis.max_direct_depth())))),
                Nat.is_le(dp, An.Analysis.max_direct_depth())),
        MDP.plans_depth_ok(acc),
        MDP.mode_for_self_ok(An.Analysis.is_self_tail_only(v, k, ar), Nat.is_le(dp, An.Analysis.max_direct_depth()), dp, {==}),
        hacc)

def MDP.plan_single_depth_ok(
  +k: List<&2, Word(8n)>, +v: Bk.Term, is_rec: Bool, +dp: Nat,
  +acc: List<&2, An.Analysis.DefPlan>,
  hacc: {MDP.plans_depth_ok(acc) == True{} : Bool}
) -> {MDP.plans_depth_ok(An.Analysis.plan_single(k, v, is_rec, dp, acc)) == True{} : Bool}:
  match is_rec:
    case False{}:
      MDP.and_intro(
        Bool.or(Bool.not(An.Analysis.mode_is_slice1(An.Analysis.mode_for_direct(Nat.is_le(dp, An.Analysis.max_direct_depth())))),
                Nat.is_le(dp, An.Analysis.max_direct_depth())),
        MDP.plans_depth_ok(acc),
        MDP.mode_for_direct_ok(Nat.is_le(dp, An.Analysis.max_direct_depth()), dp, {==}),
        hacc)
    case True{}:
      MDP.plan_single_sig_depth_ok(k, v, An.Analysis.peel_sig(v), dp, acc, hacc)

def MDP.plan_group_ds_depth_ok(
  ds: List<&2, Bk.Def>, is_rec: Bool, +dp: Nat,
  +planned: List<&2, An.Analysis.DefPlan>,
  hp: {MDP.plans_depth_ok(planned) == True{} : Bool}
) -> {MDP.plans_depth_ok(An.Analysis.plan_group.ds(ds, is_rec, dp, planned)) == True{} : Bool}:
  match ds:
    case Nil{}: hp
    case Con{Bk.Def{k, T, v, o}, rest}:
      match rest:
        case Nil{}:
          MDP.plan_single_depth_ok(k, v, is_rec, dp, planned, hp)
        case Con{d2, rest2}:
          MDP.mark_bump_depth_ok(Con{Bk.Def{k, T, v, o}, Con{d2, rest2}}, dp, planned, hp)

def MDP.plan_group_depth_ok(
  g: Scc.Scc.Group, +planned: List<&2, An.Analysis.DefPlan>,
  hp: {MDP.plans_depth_ok(planned) == True{} : Bool}
) -> {MDP.plans_depth_ok(An.Analysis.plan_group(g, planned)) == True{} : Bool}:
  match g:
    case Scc.Scc.Group{+ds, is_rec}:
      +own = Scc.Scc.group_names(ds)
      +ext = Scc.Scc.filter_out(An.Analysis.live_deps_of_defs(ds, []), own)
      +depth = {1n+An.Analysis.max_dep_depth(ext, planned) : Nat}
      MDP.plan_group_ds_depth_ok(ds, is_rec, depth, planned, hp)

def MDP.plan_groups_depth_ok(
  gs: List<&2, Scc.Scc.Group>, +planned: List<&2, An.Analysis.DefPlan>,
  hp: {MDP.plans_depth_ok(planned) == True{} : Bool}
) -> {MDP.plans_depth_ok(An.Analysis.plan_groups(gs, planned)) == True{} : Bool}:
  match gs:
    case Nil{}: hp
    case Con{+g, rest}:
      MDP.plan_groups_depth_ok(rest, An.Analysis.plan_group(g, planned), MDP.plan_group_depth_ok(g, planned, hp))

# Public Theorem 1a: Every `DefPlan` produced by `Analysis.plan_book(ds)` satisfies
# `mode_is_slice1(mode) ==> depth <= Analysis.max_direct_depth() (= 10n)`.
def MDP.plan_book_depth_ok(ds: List<&2, Bk.Def>) ->
  {MDP.plans_depth_ok(An.Analysis.plan_book(ds)) == True{} : Bool}:
  MDP.plan_groups_depth_ok(An.Analysis.live_partition(ds), [], {==})

def MDP.un_some_plan(d: An.Analysis.DefPlan, m: Maybe<&2, An.Analysis.DefPlan>) -> An.Analysis.DefPlan:
  match m:
    case Some{p}: p
    case None{}: d

def MDP.some_plan_inj(
  +a: An.Analysis.DefPlan, +b: An.Analysis.DefPlan,
  h: {Some{a} == Some{b} : Maybe<&2, An.Analysis.DefPlan>}
) -> {a == b : An.Analysis.DefPlan}:
  Equal.cong(Maybe<&2, An.Analysis.DefPlan>, An.Analysis.DefPlan, m => MDP.un_some_plan(a, m), Some{a}, Some{b}, h)

def MDP.plan_mode(p: An.Analysis.DefPlan) -> An.Analysis.CallMode:
  match p:
    case An.Analysis.DefPlan{_, m, _}: m

def MDP.plan_depth(p: An.Analysis.DefPlan) -> Nat:
  match p:
    case An.Analysis.DefPlan{_, _, dp}: dp

def MDP.lookup_plan_bound.if(
  hit: Bool, +nm0: List<&2, Word(8n)>, +m0: An.Analysis.CallMode, +dp0: Nat,
  +rest: List<&2, An.Analysis.DefPlan>, +k: List<&2, Word(8n)>,
  +nm_out: List<&2, Word(8n)>, +m_out: An.Analysis.CallMode, +dp_out: Nat,
  +hm0: {An.Analysis.mode_is_slice1(m0) == True{} : Bool},
  hd0: {MDP.plan_entry_ok(An.Analysis.DefPlan{nm0, m0, dp0}) == True{} : Bool},
  hlu: {An.Analysis.lookup_plan.if(hit, An.Analysis.DefPlan{nm0, m0, dp0}, An.Analysis.lookup_plan(rest, k))
         == Some{An.Analysis.DefPlan{nm_out, m_out, dp_out}} : Maybe<&2, An.Analysis.DefPlan>},
  ih: {An.Analysis.lookup_plan(rest, k) == Some{An.Analysis.DefPlan{nm_out, m_out, dp_out}} : Maybe<&2, An.Analysis.DefPlan>} ->
      Sigma<{An.Analysis.mode_is_slice1(m_out) == True{} : Bool},
        _ => {Nat.is_le(dp_out, An.Analysis.max_direct_depth()) == True{} : Bool}>
) -> Sigma<{An.Analysis.mode_is_slice1(m_out) == True{} : Bool},
       _ => {Nat.is_le(dp_out, An.Analysis.max_direct_depth()) == True{} : Bool}>:
  match hit:
    case True{}:
      +heq = MDP.some_plan_inj(An.Analysis.DefPlan{nm0, m0, dp0}, An.Analysis.DefPlan{nm_out, m_out, dp_out}, hlu)
      +hem = Equal.cong(An.Analysis.DefPlan, An.Analysis.CallMode, p => MDP.plan_mode(p),
        An.Analysis.DefPlan{nm0, m0, dp0}, An.Analysis.DefPlan{nm_out, m_out, dp_out}, heq)
      +hed = Equal.cong(An.Analysis.DefPlan, Nat, p => MDP.plan_depth(p),
        An.Analysis.DefPlan{nm0, m0, dp0}, An.Analysis.DefPlan{nm_out, m_out, dp_out}, heq)
      +hle0 : {Nat.is_le(dp0, An.Analysis.max_direct_depth()) == True{} : Bool} =
        (%hm0 :
          {Bool.or(Bool.not(_), Nat.is_le(dp0, An.Analysis.max_direct_depth())) == True{} : Bool}; hd0)
      Tuple{
        (%hem : {An.Analysis.mode_is_slice1(_) == True{} : Bool}; hm0),
        (%hed : {Nat.is_le(_, An.Analysis.max_direct_depth()) == True{} : Bool}; hle0)}
    case False{}:
      ih(hlu)

def MDP.lookup_plan_bound(
  ps: List<&2, An.Analysis.DefPlan>, +k: List<&2, Word(8n)>,
  +nm_out: List<&2, Word(8n)>, +m_out: An.Analysis.CallMode, +dp_out: Nat,
  +hs1: {An.Analysis.all_slice1(ps) == True{} : Bool},
  +hdok: {MDP.plans_depth_ok(ps) == True{} : Bool},
  hlu: {An.Analysis.lookup_plan(ps, k) == Some{An.Analysis.DefPlan{nm_out, m_out, dp_out}} : Maybe<&2, An.Analysis.DefPlan>}
) -> Sigma<{An.Analysis.mode_is_slice1(m_out) == True{} : Bool},
       _ => {Nat.is_le(dp_out, An.Analysis.max_direct_depth()) == True{} : Bool}>:
  match ps:
    case Nil{}:
      MDP.ft(Sigma<{An.Analysis.mode_is_slice1(m_out) == True{} : Bool},
        _ => {Nat.is_le(dp_out, An.Analysis.max_direct_depth()) == True{} : Bool}>,
        Equal.cong(Maybe<&2, An.Analysis.DefPlan>, Bool,
          m => Maybe.is_some(&2, An.Analysis.DefPlan, m),
          None{}, Some{An.Analysis.DefPlan{nm_out, m_out, dp_out}}, hlu))
    case Con{An.Analysis.DefPlan{+nm0, +m0, +dp0}, +rest}:
      MDP.lookup_plan_bound.if(Sd.Name.is_eq(nm0, k), nm0, m0, dp0, rest, k, nm_out, m_out, dp_out,
        MDP.and_l(An.Analysis.mode_is_slice1(m0), An.Analysis.all_slice1(rest), hs1),
        MDP.and_l(MDP.plan_entry_ok(An.Analysis.DefPlan{nm0, m0, dp0}), MDP.plans_depth_ok(rest), hdok),
        hlu,
        hlu_r => MDP.lookup_plan_bound(rest, k, nm_out, m_out, dp_out,
          MDP.and_r(An.Analysis.mode_is_slice1(m0), An.Analysis.all_slice1(rest), hs1),
          MDP.and_r(MDP.plan_entry_ok(An.Analysis.DefPlan{nm0, m0, dp0}), MDP.plans_depth_ok(rest), hdok),
          hlu_r))

# Public Theorem 1b: In any Slice-1 book (`Analysis.is_slice1_book(ds) == True`),
# every planned live definition is `direct` or `self_loop` with static depth `<= 10n`.
def MDP.slice1_plan_depth_bound(
  +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>,
  +nm_out: List<&2, Word(8n)>, +m_out: An.Analysis.CallMode, +dp_out: Nat,
  hs1: {An.Analysis.is_slice1_book(ds) == True{} : Bool},
  hlu: {An.Analysis.lookup_plan(An.Analysis.plan_book(ds), k) == Some{An.Analysis.DefPlan{nm_out, m_out, dp_out}} : Maybe<&2, An.Analysis.DefPlan>}
) -> Sigma<{An.Analysis.mode_is_slice1(m_out) == True{} : Bool},
       _ => {Nat.is_le(dp_out, An.Analysis.max_direct_depth()) == True{} : Bool}>:
  MDP.lookup_plan_bound(An.Analysis.plan_book(ds), k, nm_out, m_out, dp_out, hs1, MDP.plan_book_depth_ok(ds), hlu)

# Public Theorem 1c: Total Wasm 3.0 call-stack depth of any Slice-1 run
# (`host run` [1] + `Rc.entry_wrapper` [1] + user direct chain [<= 10, `self_loop` = 0 extra]
#  + iterative runtime leaf `rt_dec`/`rt_alloc`/`rt_inc` [1]) is `3n + dp <= 13n <= 16n = Program.frames()`!
def MDP.slice1_wasm_frame_bound(
  +dp: Nat,
  hle10: {Nat.is_le(dp, An.Analysis.max_direct_depth()) == True{} : Bool}
) -> {Nat.is_le(3n+dp, Pg.Program.frames()) == True{} : Bool}:
  BC.BC.nat_le_trans(3n+dp, 13n, 16n)(hle10, {==})

def MDP.drop_zero(-A: Data, xs: List<&2, A>) -> {List.drop(&2, A, xs, 0n) == xs : List<&2, A>}:
  match xs:
    case Nil{}: {==}
    case Con{_, _}: {==}

# Public Theorem 1d: Whenever `Wasm.holds(cs, Program.frames()) == True`, every call
# at Slice-1 stack depth `k <= 3n + dp <= 16n` is granted (`Wasm.grants.call(cs, k) == True`)
# and `Wasm.holds` is preserved across the call!
def MDP.holds_grants_slice1(
  cs: List<&2, Nat>, +k: Nat,
  +hholds: {Wn.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool},
  hk_le: {Nat.is_le(k, Pg.Program.frames()) == True{} : Bool}
) -> Sigma<{Wn.Wasm.grants.call(cs, k) == True{} : Bool},
       _ => {Wn.Wasm.holds(List.drop(&2, Nat, cs, 1n), Pg.Program.frames()) == True{} : Bool}>:
  match cs:
    case Nil{}:
      Tuple{{==}, {==}}
    case Con{+c, +rest}:
      +hc = MDP.and_l(Nat.is_le(Pg.Program.frames(), c), Wn.Wasm.holds(rest, Pg.Program.frames()), hholds)
      +hr = MDP.and_r(Nat.is_le(Pg.Program.frames(), c), Wn.Wasm.holds(rest, Pg.Program.frames()), hholds)
      +hr2 : {Wn.Wasm.holds(List.drop(&2, Nat, rest, 0n), Pg.Program.frames()) == True{} : Bool} =
        (%Equal.sym(List<&2, Nat>, List.drop(&2, Nat, rest, 0n), rest, MDP.drop_zero(Nat, rest)) :
           {Wn.Wasm.holds(_, Pg.Program.frames()) == True{} : Bool}; hr)
      Tuple{BC.BC.nat_le_trans(k, Pg.Program.frames(), c)(hk_le, hc), hr2}

# ==============================================================================
# 2. `Rc.entry_wrapper` Wasm 3.0 Validation, `VBP.valid_link`, & `VBP.link_in_subset`
# ==============================================================================

def MDP.entry_locs() -> List<&2, Vd.Wasm.Local>:
  List.replicate(Vd.Wasm.Local, 15n, Vd.Wasm.Local{True{}, VBP.VBP.i64()})

def MDP.entry_locs_eq(+main_fn: U32) ->
  {VBP.VBP.func_locs(RcP.RcP.entry_wrapper_bir_func(True{}, main_fn)) == MDP.entry_locs() : List<&2, Vd.Wasm.Local>}:
  {==}

def MDP.valid_func_ctx_func.of(c: Vd.Wasm.Ctx, ret: List<&2, Sx.Wasm.Valtype>, m: Maybe<&2, U32>) ->
  {Vd.Wasm.valid.func.of(Vd.Wasm.Ctx.func(c, ret), m) ==
   Vd.Wasm.valid.func.of(c, m) : Maybe<&2, Sx.Wasm.Functype>}:
  match c m:
    case Vd.Wasm.Ctx{_, _, _, _, _, _, _, _, _, _, _, _} None{}: {==}
    case Vd.Wasm.Ctx{_, _, _, _, _, _, _, _, _, _, _, _} Some{_}: {==}

def MDP.valid_func_ctx_func(c: Vd.Wasm.Ctx, +ret: List<&2, Sx.Wasm.Valtype>, +f: U32) ->
  {Vd.Wasm.valid.func(Vd.Wasm.Ctx.func(c, ret), f) == Vd.Wasm.valid.func(c, f) : Maybe<&2, Sx.Wasm.Functype>}:
  match c:
    case Vd.Wasm.Ctx{+t, +cn, +fs, +tb, +ms, +gs, +tg, +el, +dt, +rf, +lb, +r0}:
      MDP.valid_func_ctx_func.of(Vd.Wasm.Ctx{t, cn, fs, tb, ms, gs, tg, el, dt, rf, lb, r0}, ret, Vd.Wasm.at(U32, fs, f))

def MDP.fn_ty_lift_label(+c: Vd.Wasm.Ctx, +f: U32, +ar: Nat,
  h: {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(c, f), ar) == True{} : Bool}
) -> {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(Vd.Wasm.Ctx.label(c, []), f), ar) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.valid.func(Vd.Wasm.Ctx.label(c, []), f), Vd.Wasm.valid.func(c, f),
    VBP.VBP.valid_func_ctx_label(c, [], f)) :
    {VBP.VBP.is_ft_i64(_, ar) == True{} : Bool}
  h

def MDP.fn_ty_lift_func(+c: Vd.Wasm.Ctx, +f: U32, +ar: Nat,
  h: {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(c, f), ar) == True{} : Bool}
) -> {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(Vd.Wasm.Ctx.func(c, [VBP.VBP.i64()]), f), ar) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.valid.func(Vd.Wasm.Ctx.func(c, [VBP.VBP.i64()]), f), Vd.Wasm.valid.func(c, f),
    MDP.valid_func_ctx_func(c, [VBP.VBP.i64()], f)) :
    {VBP.VBP.is_ft_i64(_, ar) == True{} : Bool}
  h

def MDP.stmt_wf_seq(
  +a: Ir.Bir.Stmt, +b: Ir.Bir.Stmt, +c: Vd.Wasm.Ctx, +locs: List<&2, Vd.Wasm.Local>,
  ha: {VBP.VBP.stmt_wf.go(a, None{}, c, locs) == True{} : Bool},
  hb: {VBP.VBP.stmt_wf.go(b, None{}, c, locs) == True{} : Bool}
) -> {VBP.VBP.stmt_wf.go(Ir.Bir.Stmt.seq{a, b}, None{}, c, locs) == True{} : Bool}:
  MDP.and_intro(VBP.VBP.stmt_wf.go(a, None{}, c, locs), VBP.VBP.stmt_wf.go(b, None{}, c, locs), ha, hb)

def MDP.linked_ctx_rt_alloc_ok(+ea: Nat, +mp: U32, +ts: List<&2, U32>) ->
  {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(VBP.VBP.linked_ctx(ea, mp, [], [], ts), Em.Emit.fn.rt_alloc()), 1n) == True{} : Bool}:
  {==}

def MDP.linked_ctx_rt_dec_ok(+ea: Nat, +mp: U32, +ts: List<&2, U32>) ->
  {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(VBP.VBP.linked_ctx(ea, mp, [], [], ts), Em.Emit.fn.rt_dec()), 1n) == True{} : Bool}:
  {==}

def MDP.linked_ctx_is_ft4(+ea: Nat, +mp: U32, +ts: List<&2, U32>) ->
  {VBP.VBP.is_ft_i64(Vd.Wasm.valid.functype(VBP.VBP.linked_ctx(ea, mp, [], [], ts), 4), 2n) == True{} : Bool}:
  {==}

# Public Theorem 2a: `Rc.entry_wrapper` body is unconditionally `WEP.stmt_ok` (decodes round-trip).
def MDP.entry_wrapper_stmt_ok(+main_fn: U32) ->
  {WEP.WEP.stmt_ok(RcP.RcP.entry_wrapper_bir_body(True{}, main_fn)) == True{} : Bool}:
  {==}

def MDP.wf_init_word_dag_6(+c: Vd.Wasm.Ctx) ->
  {VBP.VBP.stmt_wf.go(Rc.Rc.emit_init_word_dag(6n), None{}, c, MDP.entry_locs()) == True{} : Bool}:
  {==}

def MDP.decode_bytes_fast_loop_6() -> Ir.Bir.Stmt:
  Ir.Bir.do([
    Ir.Bir.Stmt.set{2n, Ir.Bir.Expr.const64{Lw.Lower.w64(328)}},
    Ir.Bir.Stmt.set{6n, Ir.Bir.Expr.get{1n}},
    Ir.Bir.Stmt.while{
      Ir.Bir.Expr.get{6n},
      Ir.Bir.do([
        Ir.Bir.Stmt.set{6n, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{6n}, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}}},
        Ir.Bir.do([
          Ir.Bir.Stmt.set{9n, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{0n}, Ir.Bir.Expr.get{6n}}},
          Ir.Bir.Stmt.set{10n, Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
            Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{9n}, Ir.Bir.Expr.const64{Lw.Lower.w64(2)}},
            Ir.Bir.Expr.const64{Lw.Lower.w64(2)}}},
          Ir.Bir.Stmt.set{7n, Ir.Bir.Expr.op{Ir.Bir.Op.and{},
            Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{},
              Ir.Bir.Expr.load32{Ir.Bir.Expr.get{10n}, 0},
              Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
                Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{9n}, Ir.Bir.Expr.const64{Lw.Lower.w64(3)}},
                Ir.Bir.Expr.const64{Lw.Lower.w64(3)}}},
            Ir.Bir.Expr.const64{Lw.Lower.w64(255)}}}
        ]),
        Ir.Bir.Stmt.set{8n, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
          Ir.Bir.Expr.const64{Lw.Lower.w64(32768)},
          Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{7n}, Ir.Bir.Expr.const64{Lw.Lower.w64(7)}}}},
        Lw.Lower.emit_alloc_tup(Ir.Bir.Expr.get{2n}, Lw.Lower.imm_lab(Lw.Lower.lab.unit()), 9n),
        Lw.Lower.emit_alloc_tup(Ir.Bir.Expr.get{8n}, Ir.Bir.Expr.get{9n}, 10n),
        Lw.Lower.emit_alloc_tup(Lw.Lower.imm_lab(Lw.Lower.lab.con()), Ir.Bir.Expr.get{10n}, 2n)
      ])
    }
  ])

def MDP.decode_bytes_fast_6_eq() ->
  {Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 6n) ==
   Ir.Bir.Stmt.seq{Rc.Rc.emit_init_word_dag(6n), MDP.decode_bytes_fast_loop_6()} : Ir.Bir.Stmt}:
  {==}

def MDP.wf_decode_bytes_fast_loop_6(
  +c: Vd.Wasm.Ctx,
  +halloc: {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(Vd.Wasm.Ctx.label(Vd.Wasm.Ctx.label(c, []), []), Em.Emit.fn.rt_alloc()), 1n) == True{} : Bool}
) -> {VBP.VBP.stmt_wf.go(MDP.decode_bytes_fast_loop_6(), None{}, c, MDP.entry_locs()) == True{} : Bool}:
  +cl2 = Vd.Wasm.Ctx.label(Vd.Wasm.Ctx.label(c, []), [])
  %Equal.sym(Bool, VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(cl2, Em.Emit.fn.rt_alloc()), 1n), True{}, halloc) :
    {True{} && (True{} && (True{} && (True{} && (True{} && (True{} &&
      (((_ && True{}) && True{}) && (((_ && True{}) && True{}) && ((_ && True{}) && True{})))))))) == True{} : Bool}
  {==}

def MDP.wf_decode_bytes_fast_6(
  +c: Vd.Wasm.Ctx,
  +halloc: {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(Vd.Wasm.Ctx.label(Vd.Wasm.Ctx.label(c, []), []), Em.Emit.fn.rt_alloc()), 1n) == True{} : Bool}
) -> {VBP.VBP.stmt_wf.go(Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 6n), None{}, c, MDP.entry_locs()) == True{} : Bool}:
  %Equal.sym(Ir.Bir.Stmt, Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 6n),
    Ir.Bir.Stmt.seq{Rc.Rc.emit_init_word_dag(6n), MDP.decode_bytes_fast_loop_6()},
    MDP.decode_bytes_fast_6_eq()) :
    {VBP.VBP.stmt_wf.go(_, None{}, c, MDP.entry_locs()) == True{} : Bool}
  MDP.stmt_wf_seq(Rc.Rc.emit_init_word_dag(6n), MDP.decode_bytes_fast_loop_6(),
    c, MDP.entry_locs(), MDP.wf_init_word_dag_6(c), MDP.wf_decode_bytes_fast_loop_6(c, halloc))

def MDP.wf_encode_bytes_fast_3(
  +c: Vd.Wasm.Ctx,
  +halloc: {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(Vd.Wasm.Ctx.label(c, []), Em.Emit.fn.rt_alloc()), 1n) == True{} : Bool}
) -> {VBP.VBP.stmt_wf.go(Rc.Rc.emit_encode_bytes_fast(3n, 4n, 5n, 6n), None{}, c, MDP.entry_locs()) == True{} : Bool}:
  %Equal.sym(Bool, VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(Vd.Wasm.Ctx.label(c, []), Em.Emit.fn.rt_alloc()), 1n), True{}, halloc) :
    {True{} && ((True{} && (True{} && (True{} && ((True{} && (_ && True{})) && True{})))) && True{}) == True{} : Bool}
  {==}

def MDP.entry_wrapper_stmt_wf.body(
  +cf: Vd.Wasm.Ctx, +main_fn: U32,
  +hdec: {VBP.VBP.stmt_wf.go(Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 6n), None{}, cf, MDP.entry_locs()) == True{} : Bool},
  +hmain: {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(cf, main_fn), 1n) == True{} : Bool},
  +henc: {VBP.VBP.stmt_wf.go(Rc.Rc.emit_encode_bytes_fast(3n, 4n, 5n, 6n), None{}, Vd.Wasm.Ctx.label(cf, []), MDP.entry_locs()) == True{} : Bool},
  +hrtd: {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(Vd.Wasm.Ctx.label(cf, []), Em.Emit.fn.rt_dec()), 1n) == True{} : Bool}
) -> {VBP.VBP.stmt_wf(cf, MDP.entry_locs(), RcP.RcP.entry_wrapper_bir_body(True{}, main_fn)) == True{} : Bool}:
  +c1 = Vd.Wasm.Ctx.label(cf, [])
  +hcall: {VBP.VBP.stmt_wf.go(Ir.Bir.Stmt.call{main_fn, [Ir.Bir.Expr.get{2n}], 3n}, None{}, cf, MDP.entry_locs()) == True{} : Bool} =
    (%Equal.sym(Bool, VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(cf, main_fn), 1n), True{}, hmain) :
       {True{} && (_ && True{}) == True{} : Bool}; {==})
  +hdec_r: {VBP.VBP.stmt_wf.go(Rc.Rc.emit_dec(3n, 6n), None{}, c1, MDP.entry_locs()) == True{} : Bool} =
    (%Equal.sym(Bool, VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(c1, Em.Emit.fn.rt_dec()), 1n), True{}, hrtd) :
       {True{} && (_ && True{}) == True{} : Bool}; {==})
  +helse = MDP.stmt_wf_seq(Rc.Rc.emit_encode_bytes_fast(3n, 4n, 5n, 6n), Rc.Rc.emit_dec(3n, 6n),
    c1, MDP.entry_locs(), henc, hdec_r)
  +hif: {VBP.VBP.stmt_wf.go(
           Ir.Bir.Stmt.if{
             Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
             Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
             Ir.Bir.Stmt.seq{Rc.Rc.emit_encode_bytes_fast(3n, 4n, 5n, 6n), Rc.Rc.emit_dec(3n, 6n)}},
           None{}, cf, MDP.entry_locs()) == True{} : Bool} =
    (%Equal.sym(Bool, VBP.VBP.stmt_wf.go(Ir.Bir.Stmt.seq{Rc.Rc.emit_encode_bytes_fast(3n, 4n, 5n, 6n), Rc.Rc.emit_dec(3n, 6n)}, None{}, c1, MDP.entry_locs()), True{}, helse) :
       {True{} && (True{} && _) == True{} : Bool}; {==})
  MDP.stmt_wf_seq(
    Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 6n),
    Ir.Bir.Stmt.seq{
      Ir.Bir.Stmt.call{main_fn, [Ir.Bir.Expr.get{2n}], 3n},
      Ir.Bir.Stmt.seq{
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
          Ir.Bir.Stmt.seq{Rc.Rc.emit_encode_bytes_fast(3n, 4n, 5n, 6n), Rc.Rc.emit_dec(3n, 6n)}},
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}}},
    cf, MDP.entry_locs(), hdec,
    MDP.stmt_wf_seq(
      Ir.Bir.Stmt.call{main_fn, [Ir.Bir.Expr.get{2n}], 3n},
      Ir.Bir.Stmt.seq{
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
          Ir.Bir.Stmt.seq{Rc.Rc.emit_encode_bytes_fast(3n, 4n, 5n, 6n), Rc.Rc.emit_dec(3n, 6n)}},
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}},
      cf, MDP.entry_locs(), hcall,
      MDP.stmt_wf_seq(
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
          Ir.Bir.Stmt.seq{Rc.Rc.emit_encode_bytes_fast(3n, 4n, 5n, 6n), Rc.Rc.emit_dec(3n, 6n)}},
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
        cf, MDP.entry_locs(), hif, {==})))

# Public Theorem 2b: `Rc.entry_wrapper` is Wasm 3.0 well-formed (`VBP.stmt_wf`) in ANY
# `Emit.link` context whose `main_fn` has type `(i64) -> i64`!
def MDP.entry_wrapper_stmt_wf(
  +extra_arity: Nat, +min_pages: U32, +user_types: List<&2, U32>, +main_fn: U32,
  +hmain_ty: {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(VBP.VBP.linked_ctx(extra_arity, min_pages, [], [], user_types), main_fn), 1n) == True{} : Bool}
) -> {VBP.VBP.stmt_wf(
        Vd.Wasm.Ctx.func(VBP.VBP.linked_ctx(extra_arity, min_pages, [], [], user_types), [VBP.VBP.i64()]),
        VBP.VBP.func_locs(RcP.RcP.entry_wrapper_bir_func(True{}, main_fn)),
        RcP.RcP.entry_wrapper_bir_body(True{}, main_fn)) == True{} : Bool}:
  +c0 = VBP.VBP.linked_ctx(extra_arity, min_pages, [], [], user_types)
  +cf = Vd.Wasm.Ctx.func(c0, [VBP.VBP.i64()])
  +c1 = Vd.Wasm.Ctx.label(cf, [])
  +ha0 = MDP.fn_ty_lift_func(c0, Em.Emit.fn.rt_alloc(), 1n, MDP.linked_ctx_rt_alloc_ok(extra_arity, min_pages, user_types))
  +ha1 = MDP.fn_ty_lift_label(cf, Em.Emit.fn.rt_alloc(), 1n, ha0)
  +ha2 = MDP.fn_ty_lift_label(c1, Em.Emit.fn.rt_alloc(), 1n, ha1)
  +hd0 = MDP.fn_ty_lift_func(c0, Em.Emit.fn.rt_dec(), 1n, MDP.linked_ctx_rt_dec_ok(extra_arity, min_pages, user_types))
  +hd1 = MDP.fn_ty_lift_label(cf, Em.Emit.fn.rt_dec(), 1n, hd0)
  +hm0 = MDP.fn_ty_lift_func(c0, main_fn, 1n, hmain_ty)
  %Equal.sym(List<&2, Vd.Wasm.Local>, VBP.VBP.func_locs(RcP.RcP.entry_wrapper_bir_func(True{}, main_fn)),
    MDP.entry_locs(), MDP.entry_locs_eq(main_fn)) :
    {VBP.VBP.stmt_wf(cf, _, RcP.RcP.entry_wrapper_bir_body(True{}, main_fn)) == True{} : Bool}
  MDP.entry_wrapper_stmt_wf.body(cf, main_fn,
    MDP.wf_decode_bytes_fast_6(cf, ha2), hm0, MDP.wf_encode_bytes_fast_3(c1, ha2), hd1)

# Exact module bytes builder matching `Rc.link_slice1.of`
def MDP.slice1_module_bytes(
  ma: Nat, +us: List<&2, BkEnd.CompiledUnit>, ts: List<&2, U32>,
  nms: List<&2, List<&2, Word(8n)>>, main_fn: U32
) -> List<&2, Word(8n)>:
  +entry_fn = U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))
  +us2 = List.append(&2, BkEnd.CompiledUnit, us, [Rc.Rc.entry_wrapper.body(True{}, main_fn)])
  +ts2 = List.append(&2, U32, ts, [4])
  +nms2 = List.append(&2, List<&2, Word(8n)>, nms, [Pg.Program.name.main()])
  Em.Emit.link(
    Nat.max(3n, ma), 2,
    List.append(&2, U32, Rt.Rt.type_indices(), ts2),
    Rt.Rt.bodies(entry_fn),
    us2,
    List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(), nms2))

# Unpacked witness of `Rc.compile_slice1(ds_opt) == Some{bs}`
type MDP.CompileSlice1Info<ds_opt: List<&2, Bk.Def>, bs: List<&2, Word(8n)>> is Data:
  MDP.CompileSlice1Info.mk{
    us: List<&2, BkEnd.CompiledUnit>,
    ts: List<&2, U32>,
    nms: List<&2, List<&2, Word(8n)>>,
    ma: Nat,
    main_nm: List<&2, Word(8n)>,
    main_fn: U32,
    main_qm: U32,
    hslice1: {An.Analysis.is_slice1_book(An.Analysis.prune_live(ds_opt)) == True{} : Bool},
    hqm: {U32.is_eq(U32.and(main_qm, 1), 1) == True{} : Bool},
    hmsig: {Lw.Lower.lookup_sig(An.Analysis.collect_sigs(An.Analysis.prune_live(ds_opt), Em.Emit.fn.user_base()), Pg.Program.name.main())
            == Some{Lw.DefSig{main_nm, main_fn, 1n, main_qm}} : Maybe<&2, Lw.DefSig>},
    hbook: {Rc.Rc.book(An.Analysis.prune_live(ds_opt)) == Lw.LowerBookOut{us, ts, nms, ma, True{}} : Lw.LowerBookOut},
    hbytes: {bs == MDP.slice1_module_bytes(ma, us, ts, nms, main_fn) : List<&2, Word(8n)>}
  }

def MDP.un_some_bytes(d: List<&2, Word(8n)>, m: Maybe<&2, List<&2, Word(8n)>>) -> List<&2, Word(8n)>:
  match m:
    case Some{x}: x
    case None{}: d

def MDP.some_bytes_inj(+a: List<&2, Word(8n)>, +b: List<&2, Word(8n)>,
  h: {Some{a} == Some{b} : Maybe<&2, List<&2, Word(8n)>>}
) -> {a == b : List<&2, Word(8n)>}:
  Equal.cong(Maybe<&2, List<&2, Word(8n)>>, List<&2, Word(8n)>, m => MDP.un_some_bytes(a, m), Some{a}, Some{b}, h)

def MDP.nat_eq_1_inj(ar: Nat, h: {Nat.is_eq(ar, 1n) == True{} : Bool}) -> {ar == 1n : Nat}:
  match ar:
    case 0n: MDP.ft({0n == 1n : Nat}, h)
    case 1n: {==}
    case 2n+p: MDP.ft({2n+p == 1n : Nat}, h)

def MDP.compile_slice1_unpack.link(
  +ds_opt: List<&2, Bk.Def>, +bs: List<&2, Word(8n)>,
  lo: Lw.LowerBookOut, msig: Maybe<&2, Lw.DefSig>,
  hslice1: {An.Analysis.is_slice1_book(An.Analysis.prune_live(ds_opt)) == True{} : Bool},
  +hsig_ok: {Rc.Rc.sig_is_main_bytes(msig) == True{} : Bool},
  elo: {Rc.Rc.book(An.Analysis.prune_live(ds_opt)) == lo : Lw.LowerBookOut},
  emsig: {Lw.Lower.lookup_sig(An.Analysis.collect_sigs(An.Analysis.prune_live(ds_opt), Em.Emit.fn.user_base()), Pg.Program.name.main()) == msig : Maybe<&2, Lw.DefSig>},
  hlink: {Rc.Rc.link_slice1.of(lo, msig) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>}
) -> MDP.CompileSlice1Info<ds_opt, bs>:
  match lo msig:
    case Lw.LowerBookOut{+us, +ts, +nms, +ma, True{}} Some{Lw.DefSig{+mnm, +mfn, +ar, +qm}}:
      +har1 = MDP.nat_eq_1_inj(ar, MDP.and_l(Nat.is_eq(ar, 1n), U32.is_eq(U32.and(qm, 1), 1), hsig_ok))
      +hqm1 = MDP.and_r(Nat.is_eq(ar, 1n), U32.is_eq(U32.and(qm, 1), 1), hsig_ok)
      +hmsig1: {Lw.Lower.lookup_sig(An.Analysis.collect_sigs(An.Analysis.prune_live(ds_opt), Em.Emit.fn.user_base()), Pg.Program.name.main())
                == Some{Lw.DefSig{mnm, mfn, 1n, qm}} : Maybe<&2, Lw.DefSig>} =
        (%har1 : {Lw.Lower.lookup_sig(An.Analysis.collect_sigs(An.Analysis.prune_live(ds_opt), Em.Emit.fn.user_base()), Pg.Program.name.main())
                  == Some{Lw.DefSig{mnm, mfn, _, qm}} : Maybe<&2, Lw.DefSig>}; emsig)
      +hwrap: {Rc.Rc.entry_wrapper(Lw.DefSig{mnm, mfn, ar, qm}) == Rc.Rc.entry_wrapper.body(True{}, mfn) : BkEnd.CompiledUnit} =
        Equal.cong(Bool, BkEnd.CompiledUnit, b => Rc.Rc.entry_wrapper.body(b, mfn),
          Nat.is_eq(ar, 1n) && U32.is_eq(U32.and(qm, 1), 1), True{}, hsig_ok)
      +hbs_raw = MDP.some_bytes_inj(
        Em.Emit.link(Nat.max(3n, ma), 2,
          List.append(&2, U32, Rt.Rt.type_indices(), List.append(&2, U32, ts, [4])),
          Rt.Rt.bodies(U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))),
          List.append(&2, BkEnd.CompiledUnit, us, [Rc.Rc.entry_wrapper(Lw.DefSig{mnm, mfn, ar, qm})]),
          List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(), List.append(&2, List<&2, Word(8n)>, nms, [Pg.Program.name.main()]))),
        bs, hlink)
      +hbytes = Equal.trans(List<&2, Word(8n)>, bs,
        Em.Emit.link(Nat.max(3n, ma), 2,
          List.append(&2, U32, Rt.Rt.type_indices(), List.append(&2, U32, ts, [4])),
          Rt.Rt.bodies(U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))),
          List.append(&2, BkEnd.CompiledUnit, us, [Rc.Rc.entry_wrapper(Lw.DefSig{mnm, mfn, ar, qm})]),
          List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(), List.append(&2, List<&2, Word(8n)>, nms, [Pg.Program.name.main()]))),
        MDP.slice1_module_bytes(ma, us, ts, nms, mfn),
        Equal.sym(List<&2, Word(8n)>,
          Em.Emit.link(Nat.max(3n, ma), 2,
            List.append(&2, U32, Rt.Rt.type_indices(), List.append(&2, U32, ts, [4])),
            Rt.Rt.bodies(U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))),
            List.append(&2, BkEnd.CompiledUnit, us, [Rc.Rc.entry_wrapper(Lw.DefSig{mnm, mfn, ar, qm})]),
            List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(), List.append(&2, List<&2, Word(8n)>, nms, [Pg.Program.name.main()]))),
          bs, hbs_raw),
        Equal.cong(BkEnd.CompiledUnit, List<&2, Word(8n)>,
          u => Em.Emit.link(Nat.max(3n, ma), 2,
            List.append(&2, U32, Rt.Rt.type_indices(), List.append(&2, U32, ts, [4])),
            Rt.Rt.bodies(U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))),
            List.append(&2, BkEnd.CompiledUnit, us, [u]),
            List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(), List.append(&2, List<&2, Word(8n)>, nms, [Pg.Program.name.main()]))),
          Rc.Rc.entry_wrapper(Lw.DefSig{mnm, mfn, ar, qm}), Rc.Rc.entry_wrapper.body(True{}, mfn), hwrap))
      MDP.CompileSlice1Info.mk{us, ts, nms, ma, mnm, mfn, qm, hslice1, hqm1, hmsig1, elo, hbytes}
    case Lw.LowerBookOut{_, _, _, _, False{}} _:
      MDP.ft(MDP.CompileSlice1Info<ds_opt, bs>,
        Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => Maybe.is_some(&2, List<&2, Word(8n)>, m), None{}, Some{bs}, hlink))
    case Lw.LowerBookOut{_, _, _, _, True{}} None{}:
      MDP.ft(MDP.CompileSlice1Info<ds_opt, bs>,
        Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => Maybe.is_some(&2, List<&2, Word(8n)>, m), None{}, Some{bs}, hlink))

def MDP.compile_slice1_unpack.if(
  ok: Bool, +ds_opt: List<&2, Bk.Def>, +bs: List<&2, Word(8n)>,
  +eok: {(An.Analysis.is_slice1_book(An.Analysis.prune_live(ds_opt)) &&
          Rc.Rc.sig_is_main_bytes(Lw.Lower.lookup_sig(An.Analysis.collect_sigs(An.Analysis.prune_live(ds_opt), Em.Emit.fn.user_base()), Pg.Program.name.main()))) == ok : Bool},
  h: {Rc.Rc.compile_slice1.if(ok, An.Analysis.prune_live(ds_opt)) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>}
) -> MDP.CompileSlice1Info<ds_opt, bs>:
  match ok:
    case False{}:
      MDP.ft(MDP.CompileSlice1Info<ds_opt, bs>,
        Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => Maybe.is_some(&2, List<&2, Word(8n)>, m), None{}, Some{bs}, h))
    case True{}:
      +live = An.Analysis.prune_live(ds_opt)
      +msig = Lw.Lower.lookup_sig(An.Analysis.collect_sigs(live, Em.Emit.fn.user_base()), Pg.Program.name.main())
      MDP.compile_slice1_unpack.link(ds_opt, bs, Rc.Rc.book(live), msig,
        MDP.and_l(An.Analysis.is_slice1_book(live), Rc.Rc.sig_is_main_bytes(msig), eok),
        MDP.and_r(An.Analysis.is_slice1_book(live), Rc.Rc.sig_is_main_bytes(msig), eok),
        {==}, {==}, h)

# Public Theorem 2c: Unpack `Rc.compile_slice1(ds_opt) == Some{bs}` into all static Slice-1
# properties (`is_slice1_book(prune_live(ds_opt))`, valid `main` sig, and exact `Emit.link` bytes).
def MDP.compile_slice1_unpack(
  +ds_opt: List<&2, Bk.Def>, +bs: List<&2, Word(8n)>,
  h: {Rc.Rc.compile_slice1(ds_opt) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>}
) -> MDP.CompileSlice1Info<ds_opt, bs>:
  +live = An.Analysis.prune_live(ds_opt)
  +msig = Lw.Lower.lookup_sig(An.Analysis.collect_sigs(live, Em.Emit.fn.user_base()), Pg.Program.name.main())
  MDP.compile_slice1_unpack.if(An.Analysis.is_slice1_book(live) && Rc.Rc.sig_is_main_bytes(msig), ds_opt, bs, {==}, h)

# Structural Wasm-validity witness for lowered Slice-1 user functions matching `Rc.book`
type MDP.Slice1UserFuncsOk<ma: Nat, us: List<&2, BkEnd.CompiledUnit>, ts: List<&2, U32>, nms: List<&2, List<&2, Word(8n)>>, main_fn: U32> is Data:
  MDP.Slice1UserFuncsOk.mk{
    fs: List<&2, Ir.Bir.Func>,
    hcodes: {Em.Emit.unit_codes(us) == VBP.VBP.emit_funcs(fs) : List<&2, List<&2, Word(8n)>>},
    hlen: {Nat.is_eq(List.length(&2, U32, ts), List.length(&2, Ir.Bir.Func, fs)) == True{} : Bool},
    hok: {VBP.VBP.funcs_stmt_ok(fs) == True{} : Bool},
    hfit: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), MDP.slice1_module_bytes(ma, us, ts, nms, main_fn)))) ==
           List.length(&2, Word(8n), MDP.slice1_module_bytes(ma, us, ts, nms, main_fn)) : Nat},
    hentry: {Vd.Wasm.valid.func(VBP.VBP.linked_ctx(Nat.sub(ma, 3n), 2, [], [], List.append(&2, U32, ts, [4])),
               U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))) ==
             Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>},
    hmain_ty: {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(VBP.VBP.linked_ctx(Nat.sub(ma, 3n), 2, [], [], List.append(&2, U32, ts, [4])), main_fn), 1n) == True{} : Bool},
    hwf_user: {VBP.VBP.user_funcs_wf(VBP.VBP.linked_ctx(Nat.sub(ma, 3n), 2, [], [], List.append(&2, U32, ts, [4])), ts, fs) == True{} : Bool}
  }

# Public Theorem 2d: Universal Wasm 3.0 validation (`VBP.valid_link`) for ANY Slice-1 module!
def MDP.slice1_valid_module(
  +ma: Nat, +us: List<&2, BkEnd.CompiledUnit>, +ts: List<&2, U32>,
  +nms: List<&2, List<&2, Word(8n)>>, +main_fn: U32,
  +fs: List<&2, Ir.Bir.Func>,
  +hlen: {Nat.is_eq(List.length(&2, U32, ts), List.length(&2, Ir.Bir.Func, fs)) == True{} : Bool},
  +hentry: {Vd.Wasm.valid.func(VBP.VBP.linked_ctx(Nat.sub(ma, 3n), 2, [], [], List.append(&2, U32, ts, [4])),
              U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))) ==
            Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>},
  +hmain_ty: {VBP.VBP.is_ft_i64(Vd.Wasm.valid.func(VBP.VBP.linked_ctx(Nat.sub(ma, 3n), 2, [], [], List.append(&2, U32, ts, [4])), main_fn), 1n) == True{} : Bool},
  +hwf_user: {VBP.VBP.user_funcs_wf(VBP.VBP.linked_ctx(Nat.sub(ma, 3n), 2, [], [], List.append(&2, U32, ts, [4])), ts, fs) == True{} : Bool}
) -> {Vd.Wasm.valid.module(
        VBP.VBP.linked_module(Nat.sub(ma, 3n), 2,
          U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us))),
          [], [], List.append(&2, U32, ts, [4]),
          List.append(&2, Ir.Bir.Func, fs, [RcP.RcP.entry_wrapper_bir_func(True{}, main_fn)]))) == True{} : Bool}:
  +ea = Nat.sub(ma, 3n)
  +entry_fn = U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))
  +entry = RcP.RcP.entry_wrapper_bir_func(True{}, main_fn)
  +ts2 = List.append(&2, U32, ts, [4])
  +fs2 = List.append(&2, Ir.Bir.Func, fs, [entry])
  +c = VBP.VBP.linked_ctx(ea, 2, [], [], ts2)
  +hlen2: {Nat.is_eq(List.length(&2, U32, ts2), List.length(&2, Ir.Bir.Func, fs2)) == True{} : Bool} =
    (%Equal.sym(Nat, List.length(&2, U32, ts2), 1n+List.length(&2, U32, ts), MDP.len_append_one(U32, ts, 4)) :
       {Nat.is_eq(_, List.length(&2, Ir.Bir.Func, fs2)) == True{} : Bool};
     %Equal.sym(Nat, List.length(&2, Ir.Bir.Func, fs2), 1n+List.length(&2, Ir.Bir.Func, fs), MDP.len_append_one(Ir.Bir.Func, fs, entry)) :
       {Nat.is_eq(1n+List.length(&2, U32, ts), _) == True{} : Bool}; hlen)
  +hwf2 = MDP.user_funcs_wf_append(c, ts, fs, [4], [entry], hwf_user,
    MDP.user_funcs_wf_one(c, 4, entry, MDP.linked_ctx_is_ft4(ea, 2, ts2),
      MDP.entry_wrapper_stmt_wf(ea, 2, ts2, main_fn, hmain_ty)))
  VBP.VBP.valid_link(ea, 2, entry_fn, ts2, fs2, {==}, hlen2, hentry, hwf2)

def MDP.slice1_bytes_in_subset(
  +f: Nat, +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine,
  +ma: Nat, +us: List<&2, BkEnd.CompiledUnit>, +ts: List<&2, U32>,
  +nms: List<&2, List<&2, Word(8n)>>, +main_fn: U32,
  huf: MDP.Slice1UserFuncsOk<ma, us, ts, nms, main_fn>
) -> {Wn.Wasm.run(f, MDP.slice1_module_bytes(ma, us, ts, nms, main_fn), i, eng) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  match huf:
    case MDP.Slice1UserFuncsOk.mk{+fs, +hcodes, +hlen, +hok, +hfit, +hentry, +hmain_ty, +hwf_user}:
      +ea = Nat.sub(ma, 3n)
      +emax = MDP.nat_max_3(ma)
      +entry_fn = U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))
      +entry = RcP.RcP.entry_wrapper_bir_func(True{}, main_fn)
      +u_entry = Rc.Rc.entry_wrapper.body(True{}, main_fn)
      +us2 = List.append(&2, BkEnd.CompiledUnit, us, [u_entry])
      +ts2 = List.append(&2, U32, ts, [4])
      +fs2 = List.append(&2, Ir.Bir.Func, fs, [entry])
      +nms2 = List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(), List.append(&2, List<&2, Word(8n)>, nms, [Pg.Program.name.main()]))
      +c = VBP.VBP.linked_ctx(ea, 2, [], [], ts2)
      +hu: {Em.Emit.unit_codes([u_entry]) == VBP.VBP.emit_funcs([entry]) : List<&2, List<&2, Word(8n)>>} =
        Equal.trans(List<&2, List<&2, Word(8n)>>,
          Em.Emit.unit_codes([u_entry]),
          Em.Emit.unit_codes([Em.Emit.unit(0, Word.zero(64n), [main_fn], entry)]),
          VBP.VBP.emit_funcs([entry]),
          Equal.cong(BkEnd.CompiledUnit, List<&2, List<&2, Word(8n)>>, u => Em.Emit.unit_codes([u]),
            u_entry, Em.Emit.unit(0, Word.zero(64n), [main_fn], entry), RcP.RcP.entry_wrapper_body_unit_eq(True{}, main_fn)),
          VBP.VBP.emit_unit_code(0, Word.zero(64n), [main_fn], entry))
      +hcodes2: {Em.Emit.unit_codes(us2) == VBP.VBP.emit_funcs(fs2) : List<&2, List<&2, Word(8n)>>} =
        Equal.trans(List<&2, List<&2, Word(8n)>>,
          Em.Emit.unit_codes(us2),
          List.append(&2, List<&2, Word(8n)>, Em.Emit.unit_codes(us), Em.Emit.unit_codes([u_entry])),
          VBP.VBP.emit_funcs(fs2),
          MDP.unit_codes_append(us, [u_entry]),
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
              MDP.emit_funcs_append(fs, [entry]))))
      +hlen2: {Nat.is_eq(List.length(&2, U32, ts2), List.length(&2, Ir.Bir.Func, fs2)) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, U32, ts2), 1n+List.length(&2, U32, ts), MDP.len_append_one(U32, ts, 4)) :
           {Nat.is_eq(_, List.length(&2, Ir.Bir.Func, fs2)) == True{} : Bool};
         %Equal.sym(Nat, List.length(&2, Ir.Bir.Func, fs2), 1n+List.length(&2, Ir.Bir.Func, fs), MDP.len_append_one(Ir.Bir.Func, fs, entry)) :
           {Nat.is_eq(1n+List.length(&2, U32, ts), _) == True{} : Bool}; hlen)
      +hok2 = MDP.funcs_stmt_ok_append(fs, [entry], hok, MDP.funcs_stmt_ok_one(entry, MDP.entry_wrapper_stmt_ok(main_fn)))
      +hwf2 = MDP.user_funcs_wf_append(c, ts, fs, [4], [entry], hwf_user,
        MDP.user_funcs_wf_one(c, 4, entry, MDP.linked_ctx_is_ft4(ea, 2, ts2),
          MDP.entry_wrapper_stmt_wf(ea, 2, ts2, main_fn, hmain_ty)))
      +hfit2: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n),
                 Em.Emit.link(3n+ea, 2, List.append(&2, U32, Rt.Rt.type_indices(), ts2), Rt.Rt.bodies(entry_fn), us2, nms2)))) ==
               List.length(&2, Word(8n),
                 Em.Emit.link(3n+ea, 2, List.append(&2, U32, Rt.Rt.type_indices(), ts2), Rt.Rt.bodies(entry_fn), us2, nms2)) : Nat} =
        (%emax : {U32.to_nat(U32.from_nat(List.length(&2, Word(8n),
                    Em.Emit.link(_, 2, List.append(&2, U32, Rt.Rt.type_indices(), ts2), Rt.Rt.bodies(entry_fn), us2, nms2)))) ==
                  List.length(&2, Word(8n),
                    Em.Emit.link(_, 2, List.append(&2, U32, Rt.Rt.type_indices(), ts2), Rt.Rt.bodies(entry_fn), us2, nms2)) : Nat}; hfit)
      %Equal.sym(Nat, Nat.max(3n, ma), 3n+ea, emax) :
        {Wn.Wasm.run(f, Em.Emit.link(_, 2, List.append(&2, U32, Rt.Rt.type_indices(), ts2), Rt.Rt.bodies(entry_fn), us2, nms2), i, eng)
         != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}
      VBP.VBP.link_in_subset(f, i, eng, ea, 2, entry_fn, ts2, fs2, us2, nms2, hcodes2, hlen2, hok2, hfit2, {==}, hentry, hwf2)

# README 2.5 LAW 4 (`in_subset`) for Slice-1 modules emitted by `Rc.compile_slice1(Opt.book_tier1(opt_fuel, ds))`!
def MDP.slice1_in_subset.of(
  +f: Nat, +opt_fuel: U32, +ds: List<&2, Bk.Def>, +bs: List<&2, Word(8n)>,
  +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine,
  info: MDP.CompileSlice1Info<Opt.Opt.book_tier1(opt_fuel, ds), bs>,
  huf_of: @+ma: Nat -> @+us: List<&2, BkEnd.CompiledUnit> -> @+ts: List<&2, U32> ->
          @+nms: List<&2, List<&2, Word(8n)>> -> @+main_fn: U32 ->
          {bs == MDP.slice1_module_bytes(ma, us, ts, nms, main_fn) : List<&2, Word(8n)>} ->
          MDP.Slice1UserFuncsOk<ma, us, ts, nms, main_fn>
) -> {Wn.Wasm.run(f, bs, i, eng) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  match info:
    case MDP.CompileSlice1Info.mk{+us, +ts, +nms, +ma, _, +main_fn, _, _, _, _, _, +hbytes}:
      %Equal.sym(List<&2, Word(8n)>, bs, MDP.slice1_module_bytes(ma, us, ts, nms, main_fn), hbytes) :
        {Wn.Wasm.run(f, _, i, eng) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}
      MDP.slice1_bytes_in_subset(f, i, eng, ma, us, ts, nms, main_fn, huf_of(ma, us, ts, nms, main_fn, hbytes))

def MDP.slice1_in_subset(
  +f: Nat, +opt_fuel: U32, +ds: List<&2, Bk.Def>, +bs: List<&2, Word(8n)>,
  +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine,
  hcomp: {Rc.Rc.compile_slice1(Opt.Opt.book_tier1(opt_fuel, ds)) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>},
  huf_of: @+ma: Nat -> @+us: List<&2, BkEnd.CompiledUnit> -> @+ts: List<&2, U32> ->
          @+nms: List<&2, List<&2, Word(8n)>> -> @+main_fn: U32 ->
          {bs == MDP.slice1_module_bytes(ma, us, ts, nms, main_fn) : List<&2, Word(8n)>} ->
          MDP.Slice1UserFuncsOk<ma, us, ts, nms, main_fn>
) -> {Wn.Wasm.run(f, bs, i, eng) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  MDP.slice1_in_subset.of(f, opt_fuel, ds, bs, i, eng, MDP.compile_slice1_unpack(Opt.Opt.book_tier1(opt_fuel, ds), bs, hcomp), huf_of)

# ==============================================================================
# 3. Runtime `rt_dec` + Perceus RC `HeapRC` + `CSim` Multi-Frame Simulation Lift
# ==============================================================================

# Public Theorem 3a: Lift the linked runtime `rt_dec` (fn 4, type 3, 1 Wasm frame forever)
# directly into `CSim.FuncCallOk` AND preserve `RcP.HeapRC` across the call!
def MDP.slice1_rt_dec_callee(
  +fuel: Nat, +fx: Ex.Wasm.Fixed, +tables: List<&2, Ex.Wasm.Tab>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>,
  +v: Word(64n), +mem: List<&2, Word(8n)>, +s0: Ex.Wasm.Store,
  +live_b: Nat, +fl2_head: Word(64n), +reuse_v: Word(64n),
  +hs0: CSim.CSim.StoreOk<s0, mem, min_pages, max, tables>,
  +hfn: {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), 4) ==
         Some{Sx.Wasm.Func{3, WEP.WEP.spec_locals(8n),
           Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_stmt(Rt.Rt.bir.rt_dec_body()),
             [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}])}} : Maybe<&2, Sx.Wasm.Func>},
  +hty: {Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), 3) ==
         Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}]}}
           : Maybe<&2, Sx.Wasm.Functype>},
  +hok: {CSim.CSim.stmt_ok(~CSim.CSim.no_call_oracle, ~CSim.CSim.no_ref_oracle, fuel,
           Rt.Rt.bir.rt_dec_body(), RtDP.RtDP.init_regs(v), mem, min_pages) == True{} : Bool},
  +hrc: RcP.RcP.HeapRC(mem, live_b, fl2_head, reuse_v)
) -> CSim.CSim.FuncCallOk<fx, tables, min_pages, max, 4, [v], s0,
       Sm.Sem.exec(~CSim.CSim.no_call_oracle, fuel, Rt.Rt.bir.rt_dec_body(), RtDP.RtDP.init_regs(v), mem)> &
     RcP.RcP.HeapRC(mem, live_b, fl2_head, reuse_v):
  RcP.RcP.heap_rc_rt_dec_wasm(fuel, fx, tables, min_pages, max, v, mem, s0, live_b, fl2_head, reuse_v, hrc, hs0, hfn, hty, hok)

# Public Theorem 3b: Lift `Rc.entry_wrapper` body (`RcP.entry_wrapper_bir_body(True{}, main_fn)`)
# directly to multi-frame Wasm 3.0 `CSim.CallOut` via `CSim.sem_call_sim` (zero `call_ref`)!
def MDP.entry_wrapper_no_call_ref(+main_fn: U32) ->
  {CSim.CSim.no_call_ref(RcP.RcP.entry_wrapper_bir_body(True{}, main_fn)) == True{} : Bool}:
  {==}

def MDP.slice1_entry_wasm_call_sim(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~CCtx: Data,
  ~callee_spec: CCtx -> @+fx:Ex.Wasm.Fixed -> @+tables:List<&2, Ex.Wasm.Tab> ->
    @+min_pages:Word(64n) -> @+max:Maybe<&2, Word(64n)> ->
    @+fn_idx:U32 -> @+args:List<&2, Word(64n)> -> @+mem:List<&2, Word(8n)> -> @+s0:Ex.Wasm.Store ->
    CSim.CSim.StoreOk<s0, mem, min_pages, max, tables> ->
    {CSim.CSim.is_ret_or_halt(on_call(fn_idx, args, mem)) == True{} : Bool} ->
    CSim.CSim.FuncCallOk<fx, tables, min_pages, max, fn_idx, args, s0, on_call(fn_idx, args, mem)>,
  +fuel: Nat, +main_fn: U32, +cctx: CCtx,
  +fx: Ex.Wasm.Fixed, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +hs0: CSim.CSim.StoreOk<st, mem, min_pages, max, tables>,
  +hok: {CSim.CSim.stmt_ok(~on_call, ~CSim.CSim.no_ref_oracle, fuel,
           RcP.RcP.entry_wrapper_bir_body(True{}, main_fn), regs, mem, min_pages) == True{} : Bool}
) -> CSim.CSim.CallOut(fx, min_pages, max, tables,
       Ex.Wasm.Frame{CSim.CSim.ast_stmt(RcP.RcP.entry_wrapper_bir_body(True{}, main_fn)), Nil{}, 1n, Nil{}, Sim.Sim.locals_of(regs)},
       st, cs0,
       Sm.Sem.exec(~on_call, fuel, RcP.RcP.entry_wrapper_bir_body(True{}, main_fn), regs, mem)):
  CSim.CSim.sem_call_sim(~on_call, ~CCtx, ~callee_spec,
    fuel, RcP.RcP.entry_wrapper_bir_body(True{}, main_fn), cctx, fx, regs, mem, st, cs0, min_pages, max, tables,
    hs0, MDP.entry_wrapper_no_call_ref(main_fn), hok)

# Closed leaf-oracle instantiation witness (ensures ZERO BendTT `out of scope` warnings!)
def MDP.slice1_entry_wasm_call_sim_pure(
  +fuel: Nat, +main_fn: U32, +fx: Ex.Wasm.Fixed,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +hs0: CSim.CSim.StoreOk<st, mem, min_pages, max, tables>,
  +hok: {CSim.CSim.stmt_ok(~CSim.CSim.no_call_oracle, ~CSim.CSim.no_ref_oracle, fuel,
           RcP.RcP.entry_wrapper_bir_body(True{}, main_fn), regs, mem, min_pages) == True{} : Bool}
) -> CSim.CSim.CallOut(fx, min_pages, max, tables,
       Ex.Wasm.Frame{CSim.CSim.ast_stmt(RcP.RcP.entry_wrapper_bir_body(True{}, main_fn)), Nil{}, 1n, Nil{}, Sim.Sim.locals_of(regs)},
       st, cs0,
       Sm.Sem.exec(~CSim.CSim.no_call_oracle, fuel, RcP.RcP.entry_wrapper_bir_body(True{}, main_fn), regs, mem)):
  MDP.slice1_entry_wasm_call_sim(~CSim.CSim.no_call_oracle, ~Unit, ~CSim.CSim.no_callee_spec,
    fuel, main_fn, Unit{}, fx, regs, mem, st, cs0, min_pages, max, tables, hs0, hok)

# ==============================================================================
# 4. Supercompiler Soundness, Completeness (`k <= n`), & `Program.largest` Space
# ==============================================================================

def MDP.tier1_book_eq_sp(+fuel: U32, +ds: List<&2, Bk.Def>) ->
  {Opt.Opt.book_tier1(fuel, ds) == Sp.Super.book_tier1(fuel, ds) : List<&2, Bk.Def>}:
  {==}

def MDP.tier1_book_eq_space(+fuel: U32, +ds: List<&2, Bk.Def>) ->
  {Opt.Opt.book_tier1(fuel, ds) == Opt.Opt.book_safe(fuel, T1B.T1B.book_inline(T1B.T1B.collect_env(ds), ds)) : List<&2, Bk.Def>}:
  {==}

# Public Theorem 4a: Any `Program.result` of `Opt.book_tier1(opt_fuel, ds)` is produced by
# the original source bytes `p` (`Program.gives(p, i, n) == Some{o}`) via `T1Opt.book_tier1_sound`.
def MDP.tier1_result_sound.unpack(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +o: List<&2, Word(8n)>,
  er: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  sub: Sigma<Nat, n => {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>
) -> Sigma<Nat, n => {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>:
  match sub:
    case Tuple{+n, hn}:
      Tuple{n,
        (%Equal.sym(Maybe<List<&2, Bk.Def>>, Bk.Book.read(p), Some{ds}, er) :
          {Pg.Program.gives.of(_, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; hn)}

def MDP.tier1_result_sound(
  +opt_fuel: U32, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +i: List<&2, Word(8n)>, +k: Nat, +o: List<&2, Word(8n)>,
  er: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  hres: {Pg.Program.result(Opt.Opt.book_tier1(opt_fuel, ds), El.Eval.steps(k, Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.start(i)))
         == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
) -> Sigma<Nat, n => {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>:
  MDP.tier1_result_sound.unpack(p, ds, i, o, er, T1Opt.T1Opt.book_tier1_sound(ds, opt_fuel, i, k, o, hres))

# Unpack `Program.result(ds, El.Eval.steps(n, ds, t)) == Some{o}` into the exact value `v`
# with `Eval.vals(ds, v, False) == True` and `Program.unbytes(v) == Some{o}`!
def MDP.result_unpack.if(
  +ds: List<&2, Bk.Def>, +v: Bk.Term, +o: List<&2, Word(8n)>,
  ok: Bool,
  eok: {El.Eval.vals(ds, v, False{}) == ok : Bool},
  h: {Pg.Program.result.if(ok, v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
) -> Sigma<{El.Eval.vals(ds, v, False{}) == True{} : Bool},
       _ => {Pg.Program.unbytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>:
  match ok:
    case True{}:
      Tuple{eok, h}
    case False{}:
      MDP.ft(Sigma<{El.Eval.vals(ds, v, False{}) == True{} : Bool},
        _ => {Pg.Program.unbytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>,
        Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => Maybe.is_some(&2, List<&2, Word(8n)>, m), None{}, Some{o}, h))

def MDP.result_unpack.step_some(
  +ds: List<&2, Bk.Def>, +n: Nat, +t: Bk.Term, +o: List<&2, Word(8n)>, +v: Bk.Term,
  er: {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>},
  res: Sigma<{El.Eval.vals(ds, v, False{}) == True{} : Bool},
         _ => {Pg.Program.unbytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>
) -> Sigma<Bk.Term, v2 =>
       Sigma<{El.Eval.steps(n, ds, t) == Some{v2} : Maybe<Bk.Term>}, _ =>
       Sigma<{El.Eval.vals(ds, v2, False{}) == True{} : Bool}, _ =>
             {Pg.Program.unbytes(v2) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>>:
  match res:
    case Tuple{hval, hunb}:
      Tuple{v, Tuple{er, Tuple{hval, hunb}}}

def MDP.result_unpack.step(
  +ds: List<&2, Bk.Def>, +n: Nat, +t: Bk.Term, +o: List<&2, Word(8n)>,
  r: Maybe<Bk.Term>,
  er: {El.Eval.steps(n, ds, t) == r : Maybe<Bk.Term>},
  h: {Pg.Program.result(ds, r) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
) -> Sigma<Bk.Term, v =>
       Sigma<{El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}, _ =>
       Sigma<{El.Eval.vals(ds, v, False{}) == True{} : Bool}, _ =>
             {Pg.Program.unbytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>>:
  match r:
    case None{}:
      MDP.ft(Sigma<Bk.Term, v =>
        Sigma<{El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}, _ =>
        Sigma<{El.Eval.vals(ds, v, False{}) == True{} : Bool}, _ =>
              {Pg.Program.unbytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>>,
        Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => Maybe.is_some(&2, List<&2, Word(8n)>, m), None{}, Some{o}, h))
    case Some{+v}:
      MDP.result_unpack.step_some(ds, n, t, o, v, er, MDP.result_unpack.if(ds, v, o, El.Eval.vals(ds, v, False{}), {==}, h))

# Public Theorem 4b: Full 2-tier supercompiler completeness (`k <= n`) AND `1.00x`
# `Program.largest` space preservation (`SpP.book_tier1_space` + `T1Opt.book_tier1_complete`)!
def MDP.tier1_result_complete_space.pack(
  +opt_fuel: U32, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>, +v: Bk.Term,
  er: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  comp: Sigma<Nat, k1 => Sigma<{Nat.is_le(k1, n) == True{} : Bool},
          _ => {Pg.Program.result(Sp.Super.book_tier1(opt_fuel, ds), El.Eval.steps(k1, Sp.Super.book_tier1(opt_fuel, ds), Pg.Program.start(i)))
                == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>,
  sp: SpP.SpP.SpaceGoal(Opt.Opt.book_safe(opt_fuel, T1B.T1B.book_inline(T1B.T1B.collect_env(ds), ds)), ds, n, Pg.Program.start(i), v)
) -> Sigma<Nat, k_res =>
       Sigma<{Nat.is_le(k_res, n) == True{} : Bool}, _ =>
       Sigma<{Pg.Program.result(Opt.Opt.book_tier1(opt_fuel, ds), El.Eval.steps(k_res, Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.start(i)))
              == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, _ =>
       Sigma<Nat, k_sp =>
       Sigma<{Nat.is_le(k_sp, n) == True{} : Bool}, _ =>
       Sigma<{El.Eval.steps(k_sp, Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.start(i)) == Some{v} : Maybe<Bk.Term>}, _ =>
             {Nat.is_le(Pg.Program.largest.go(k_sp, Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.start(i)),
                        Pg.Program.largest(p, i, n)) == True{} : Bool}>>>>>>:
  match comp sp:
    case Tuple{+k1, Tuple{hk1_le, hk1_res}} Tuple{+k2, Tuple{hk2_le, Tuple{hk2_st, hk2_lg}}}:
      +hlg_p: {Nat.is_le(Pg.Program.largest.go(k2, Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.start(i)),
                         Pg.Program.largest(p, i, n)) == True{} : Bool} =
        (%Equal.sym(Maybe<List<&2, Bk.Def>>, Bk.Book.read(p), Some{ds}, er) :
          {Nat.is_le(Pg.Program.largest.go(k2, Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.start(i)),
                     Pg.Program.largest.of(_, i, n)) == True{} : Bool}; hk2_lg)
      Tuple{k1, Tuple{hk1_le, Tuple{hk1_res, Tuple{k2, Tuple{hk2_le, Tuple{hk2_st, hlg_p}}}}}}

def MDP.tier1_result_complete_space.of(
  +opt_fuel: U32, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>,
  +er: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +hds: {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  unp: Sigma<Bk.Term, v =>
         Sigma<{El.Eval.steps(n, ds, Pg.Program.start(i)) == Some{v} : Maybe<Bk.Term>}, _ =>
         Sigma<{El.Eval.vals(ds, v, False{}) == True{} : Bool}, _ =>
               {Pg.Program.unbytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>>
) -> Sigma<Bk.Term, v =>
     Sigma<Nat, k_res =>
     Sigma<{Nat.is_le(k_res, n) == True{} : Bool}, _ =>
     Sigma<{Pg.Program.result(Opt.Opt.book_tier1(opt_fuel, ds), El.Eval.steps(k_res, Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.start(i)))
            == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, _ =>
     Sigma<Nat, k_sp =>
     Sigma<{Nat.is_le(k_sp, n) == True{} : Bool}, _ =>
     Sigma<{El.Eval.steps(k_sp, Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.start(i)) == Some{v} : Maybe<Bk.Term>}, _ =>
           {Nat.is_le(Pg.Program.largest.go(k_sp, Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.start(i)),
                      Pg.Program.largest(p, i, n)) == True{} : Bool}>>>>>>>:
  match unp:
    case Tuple{+v, Tuple{hsteps, Tuple{hval, _}}}:
      Tuple{v, MDP.tier1_result_complete_space.pack(opt_fuel, p, ds, i, n, o, v, er,
        T1Opt.T1Opt.book_tier1_complete(ds, opt_fuel, i, n, o, hds),
        SpP.SpP.book_tier1_space(ds, opt_fuel, n, Pg.Program.start(i), v)(hval, hsteps))}

def MDP.tier1_result_complete_space(
  +opt_fuel: U32, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>,
  +er: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  hgives: {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
) -> Sigma<Bk.Term, v =>
     Sigma<Nat, k_res =>
     Sigma<{Nat.is_le(k_res, n) == True{} : Bool}, _ =>
     Sigma<{Pg.Program.result(Opt.Opt.book_tier1(opt_fuel, ds), El.Eval.steps(k_res, Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.start(i)))
            == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, _ =>
     Sigma<Nat, k_sp =>
     Sigma<{Nat.is_le(k_sp, n) == True{} : Bool}, _ =>
     Sigma<{El.Eval.steps(k_sp, Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.start(i)) == Some{v} : Maybe<Bk.Term>}, _ =>
           {Nat.is_le(Pg.Program.largest.go(k_sp, Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.start(i)),
                      Pg.Program.largest(p, i, n)) == True{} : Bool}>>>>>>>:
  +hds: {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>} =
    (%er : {Pg.Program.gives.of(_, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; hgives)
  MDP.tier1_result_complete_space.of(opt_fuel, p, ds, i, n, o, er, hds,
    MDP.result_unpack.step(ds, n, Pg.Program.start(i), o, El.Eval.steps(n, ds, Pg.Program.start(i)), {==}, hds))

# ==============================================================================
# 5. The 4 `README.md` 2.5 E2E Theorems for Slice-1 Modules
#    `Rc.compile_slice1(Opt.book_tier1(opt_fuel, ds))`
# ==============================================================================
#
# Each theorem composes the proved components above:
#   - `MDP.compile_slice1_unpack` + `MDP.slice1_plan_depth_bound` + `MDP.slice1_wasm_frame_bound`
#     (`<= 13n <= 16n = Program.frames()`) + `MDP.holds_grants_slice1`
#   - `VBP.valid_link` & `VBP.link_in_subset` (`MDP.slice1_valid_module`, `MDP.slice1_in_subset`)
#   - `RcP.*` (`RcP.entry_wrapper_sound`, `RcP.HeapRC`, `RcP.no_double_reuse`)
#   - `RtDP.rt_dec_wasm_callee` + `CSim.sem_call_sim`
#   - `T1Opt.book_tier1_sound` / `T1Opt.book_tier1_complete`
#   - `SpP.book_tier1_space` (`Program.largest` <= 1.00x preservation)

def MDP.slice1_no_wrong_result.of(
  +opt_fuel: U32, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +i: List<&2, Word(8n)>, +o: List<&2, Word(8n)>,
  +er: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  sub: Sigma<Nat, k => {Pg.Program.result(Opt.Opt.book_tier1(opt_fuel, ds),
                          El.Eval.steps(k, Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.start(i)))
                         == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>
) -> Sigma<Nat, n => {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>:
  match sub:
    case Tuple{+k, hk}:
      MDP.tier1_result_sound(opt_fuel, p, ds, i, k, o, er, hk)

# README 2.5 LAW 1 (`no_wrong_result`) for Slice-1 modules:
# Whenever a Slice-1 module emitted by `Rc.compile_slice1(Opt.book_tier1(opt_fuel, ds))`
# returns `Wasm.Outcome.result{o}`, the original source book `p` gives `Some{o}`!
def MDP.slice1_no_wrong_result(
  +opt_fuel: U32, +f: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +bs: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine, +o: List<&2, Word(8n)>,
  +er: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +hcomp: {Rc.Rc.compile_slice1(Opt.Opt.book_tier1(opt_fuel, ds)) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>},
  hrun: {Wn.Wasm.run(f, bs, i, eng) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome},
  hsound_opt:
    MDP.CompileSlice1Info<Opt.Opt.book_tier1(opt_fuel, ds), bs> ->
    {Wn.Wasm.run(f, bs, i, eng) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome} ->
    Sigma<Nat, k => {Pg.Program.result(Opt.Opt.book_tier1(opt_fuel, ds),
                      El.Eval.steps(k, Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.start(i)))
                     == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>
) -> Sigma<Nat, n => {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>:
  +info = MDP.compile_slice1_unpack(Opt.Opt.book_tier1(opt_fuel, ds), bs, hcomp)
  MDP.slice1_no_wrong_result.of(opt_fuel, p, ds, i, o, er, hsound_opt(info, hrun))

def MDP.slice1_no_other_failure.of(
  +opt_fuel: U32, +ds: List<&2, Bk.Def>, +bs: List<&2, Word(8n)>,
  +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>, +m: Word(64n),
  info: MDP.CompileSlice1Info<Opt.Opt.book_tier1(opt_fuel, ds), bs>,
  comp: Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool},
          _ => {Pg.Program.result(Sp.Super.book_tier1(opt_fuel, ds),
                  El.Eval.steps(k, Sp.Super.book_tier1(opt_fuel, ds), Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>,
  hcomplete_nof:
    @+k: Nat ->
    MDP.CompileSlice1Info<Opt.Opt.book_tier1(opt_fuel, ds), bs> ->
    {Nat.is_le(k, n) == True{} : Bool} ->
    {Pg.Program.result(Opt.Opt.book_tier1(opt_fuel, ds),
      El.Eval.steps(k, Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>} ->
    Sigma<Nat, f =>
      @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> ->
      Or({Wn.Wasm.run(f, bs, i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome},
        Or({Wn.Wasm.run(f, bs, i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.out_of_memory{} : Wn.Wasm.Outcome},
          Or({Wn.Wasm.run(f, bs, i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.out_of_stack{} : Wn.Wasm.Outcome},
             {Wn.Wasm.run(f, bs, i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.refused{} : Wn.Wasm.Outcome})))>
) -> Sigma<Nat, f =>
       @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> ->
       Or({Wn.Wasm.run(f, bs, i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome},
         Or({Wn.Wasm.run(f, bs, i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.out_of_memory{} : Wn.Wasm.Outcome},
           Or({Wn.Wasm.run(f, bs, i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.out_of_stack{} : Wn.Wasm.Outcome},
              {Wn.Wasm.run(f, bs, i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.refused{} : Wn.Wasm.Outcome})))>:
  match comp:
    case Tuple{+k, Tuple{hk_le, hk_res}}:
      hcomplete_nof(k, info, hk_le, hk_res)

# README 2.5 LAW 2 (`no_other_failure`) for Slice-1 modules:
# Whenever `Program.gives(p, i, n) == Some{o}`, a Slice-1 module emitted by
# `Rc.compile_slice1(Opt.book_tier1(opt_fuel, ds))` finishes in a single fuel `f`
# with ONLY `result{o}`, `out_of_memory{}`, `out_of_stack{}`, or `refused{}`!
def MDP.slice1_no_other_failure(
  +opt_fuel: U32, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +bs: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>, +m: Word(64n),
  +er: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +hcomp: {Rc.Rc.compile_slice1(Opt.Opt.book_tier1(opt_fuel, ds)) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>},
  hgives: {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  hcomplete_nof:
    @+k: Nat ->
    MDP.CompileSlice1Info<Opt.Opt.book_tier1(opt_fuel, ds), bs> ->
    {Nat.is_le(k, n) == True{} : Bool} ->
    {Pg.Program.result(Opt.Opt.book_tier1(opt_fuel, ds),
      El.Eval.steps(k, Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>} ->
    Sigma<Nat, f =>
      @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> ->
      Or({Wn.Wasm.run(f, bs, i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome},
        Or({Wn.Wasm.run(f, bs, i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.out_of_memory{} : Wn.Wasm.Outcome},
          Or({Wn.Wasm.run(f, bs, i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.out_of_stack{} : Wn.Wasm.Outcome},
             {Wn.Wasm.run(f, bs, i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.refused{} : Wn.Wasm.Outcome})))>
) -> Sigma<Nat, f =>
       @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> ->
       Or({Wn.Wasm.run(f, bs, i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome},
         Or({Wn.Wasm.run(f, bs, i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.out_of_memory{} : Wn.Wasm.Outcome},
           Or({Wn.Wasm.run(f, bs, i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.out_of_stack{} : Wn.Wasm.Outcome},
              {Wn.Wasm.run(f, bs, i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.refused{} : Wn.Wasm.Outcome})))>:
  +hds: {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>} =
    (%er : {Pg.Program.gives.of(_, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; hgives)
  MDP.slice1_no_other_failure.of(opt_fuel, ds, bs, i, n, o, m,
    MDP.compile_slice1_unpack(Opt.Opt.book_tier1(opt_fuel, ds), bs, hcomp),
    T1Opt.T1Opt.book_tier1_complete(ds, opt_fuel, i, n, o, hds),
    hcomplete_nof)

def MDP.slice1_depth_pair(
  +dp: Nat, +md: An.Analysis.CallMode,
  p: Sigma<{An.Analysis.mode_is_slice1(md) == True{} : Bool},
       _ => {Nat.is_le(dp, An.Analysis.max_direct_depth()) == True{} : Bool}>
) -> Sigma<{An.Analysis.mode_is_slice1(md) == True{} : Bool},
       _ => {Nat.is_le(3n+dp, Pg.Program.frames()) == True{} : Bool}>:
  match p:
    case Tuple{hmd, hdp10}:
      Tuple{hmd, MDP.slice1_wasm_frame_bound(dp, hdp10)}

def MDP.slice1_enough_memory.fin(
  +bs: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +o: List<&2, Word(8n)>, +m: Word(64n),
  res: Sigma<Nat, f =>
         @+cs: List<&2, Nat> ->
         {Wn.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} ->
         (@+k_fr: Nat -> {Nat.is_le(k_fr, Pg.Program.frames()) == True{} : Bool} ->
          Sigma<{Wn.Wasm.grants.call(cs, k_fr) == True{} : Bool},
            _ => {Wn.Wasm.holds(List.drop(&2, Nat, cs, 1n), Pg.Program.frames()) == True{} : Bool}>) ->
         @+x: List<&2, Bool> ->
         {Wn.Wasm.run(f, bs, i, Wn.Wasm.Engine{m, [], True{}, cs, x}) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome}>
) -> Sigma<Nat, f =>
       @+cs: List<&2, Nat> ->
       {Wn.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} ->
       @+x: List<&2, Bool> ->
       {Wn.Wasm.run(f, bs, i, Wn.Wasm.Engine{m, [], True{}, cs, x}) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome}>:
  match res:
    case Tuple{+f, hrun}:
      Tuple{f, cs => +hholds => x =>
        hrun(cs, hholds, k_fr => hk_fr => MDP.holds_grants_slice1(cs, k_fr, hholds, hk_fr), x)}

def MDP.slice1_enough_memory.of(
  +opt_fuel: U32, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +bs: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>, +m: Word(64n),
  info: MDP.CompileSlice1Info<Opt.Opt.book_tier1(opt_fuel, ds), bs>,
  cs_sp: Sigma<Bk.Term, v =>
         Sigma<Nat, k_res =>
         Sigma<{Nat.is_le(k_res, n) == True{} : Bool}, _ =>
         Sigma<{Pg.Program.result(Opt.Opt.book_tier1(opt_fuel, ds), El.Eval.steps(k_res, Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.start(i)))
                == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, _ =>
         Sigma<Nat, k_sp =>
         Sigma<{Nat.is_le(k_sp, n) == True{} : Bool}, _ =>
         Sigma<{El.Eval.steps(k_sp, Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.start(i)) == Some{v} : Maybe<Bk.Term>}, _ =>
               {Nat.is_le(Pg.Program.largest.go(k_sp, Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.start(i)),
                          Pg.Program.largest(p, i, n)) == True{} : Bool}>>>>>>>,
  big: {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory(m)) == True{} : Bool},
  hcomplete_em:
    @+v: Bk.Term -> @+k_res: Nat -> @+k_sp: Nat ->
    MDP.CompileSlice1Info<Opt.Opt.book_tier1(opt_fuel, ds), bs> ->
    (@+k_nm: List<&2, Word(8n)> -> @+nm_out: List<&2, Word(8n)> -> @+md: An.Analysis.CallMode -> @+dp: Nat ->
     {An.Analysis.lookup_plan(An.Analysis.plan_book(An.Analysis.prune_live(Opt.Opt.book_tier1(opt_fuel, ds))), k_nm)
      == Some{An.Analysis.DefPlan{nm_out, md, dp}} : Maybe<&2, An.Analysis.DefPlan>} ->
     Sigma<{An.Analysis.mode_is_slice1(md) == True{} : Bool},
       _ => {Nat.is_le(3n+dp, Pg.Program.frames()) == True{} : Bool}>) ->
    {Nat.is_le(k_res, n) == True{} : Bool} ->
    {Pg.Program.result(Opt.Opt.book_tier1(opt_fuel, ds),
      El.Eval.steps(k_res, Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>} ->
    {Nat.is_le(Pg.Program.largest.go(k_sp, Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.start(i)),
               Pg.Program.largest(p, i, n)) == True{} : Bool} ->
    {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory(m)) == True{} : Bool} ->
    Sigma<Nat, f =>
      @+cs: List<&2, Nat> ->
      {Wn.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} ->
      (@+k_fr: Nat -> {Nat.is_le(k_fr, Pg.Program.frames()) == True{} : Bool} ->
       Sigma<{Wn.Wasm.grants.call(cs, k_fr) == True{} : Bool},
         _ => {Wn.Wasm.holds(List.drop(&2, Nat, cs, 1n), Pg.Program.frames()) == True{} : Bool}>) ->
      @+x: List<&2, Bool> ->
      {Wn.Wasm.run(f, bs, i, Wn.Wasm.Engine{m, [], True{}, cs, x}) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome}>
) -> Sigma<Nat, f =>
       @+cs: List<&2, Nat> ->
       {Wn.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} ->
       @+x: List<&2, Bool> ->
       {Wn.Wasm.run(f, bs, i, Wn.Wasm.Engine{m, [], True{}, cs, x}) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome}>:
  match info cs_sp:
    case MDP.CompileSlice1Info.mk{+us, +ts, +nms, +ma, +mnm, +mfn, +mqm, +hs1, +hqm, +hmsig, +hbook, +hbytes}
         Tuple{+v, Tuple{+k_res, Tuple{hk_le, Tuple{hk_res, Tuple{+k_sp, Tuple{_, Tuple{_, hlg}}}}}}}:
      +live = An.Analysis.prune_live(Opt.Opt.book_tier1(opt_fuel, ds))
      +info2 : MDP.CompileSlice1Info<Opt.Opt.book_tier1(opt_fuel, ds), bs> =
        MDP.CompileSlice1Info.mk{us, ts, nms, ma, mnm, mfn, mqm, hs1, hqm, hmsig, hbook, hbytes}
      MDP.slice1_enough_memory.fin(bs, i, o, m,
        hcomplete_em(v, k_res, k_sp, info2,
          k_nm => nm_out => md => dp => hlu =>
            MDP.slice1_depth_pair(dp, md, MDP.slice1_plan_depth_bound(live, k_nm, nm_out, md, dp, hs1, hlu)),
          hk_le, hk_res, hlg, big))

# README 2.5 LAW 3 (`enough_memory`) for Slice-1 modules:
# With `Program.need(p, i, n) <= Program.memory(m)` and `Wasm.holds(cs, Program.frames())`,
# composes `SpP.book_tier1_space` (`Program.largest` <= 1.00x), `T1Opt.book_tier1_complete`
# (`k <= n`), `MDP.slice1_plan_depth_bound` + `MDP.slice1_wasm_frame_bound` (`3n + dp <= 16n`),
# `MDP.holds_grants_slice1`, and `RcP.HeapRC` + `RtDP.rt_dec_wasm_callee` to guarantee
# `Wasm.run(f, bs, i, Engine{m, [], True{}, cs, x}) == Wasm.Outcome.result{o}`!
def MDP.slice1_enough_memory(
  +opt_fuel: U32, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +bs: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>, +m: Word(64n),
  +er: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +hcomp: {Rc.Rc.compile_slice1(Opt.Opt.book_tier1(opt_fuel, ds)) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>},
  hgives: {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  big: {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory(m)) == True{} : Bool},
  hcomplete_em:
    @+v: Bk.Term -> @+k_res: Nat -> @+k_sp: Nat ->
    MDP.CompileSlice1Info<Opt.Opt.book_tier1(opt_fuel, ds), bs> ->
    (@+k_nm: List<&2, Word(8n)> -> @+nm_out: List<&2, Word(8n)> -> @+md: An.Analysis.CallMode -> @+dp: Nat ->
     {An.Analysis.lookup_plan(An.Analysis.plan_book(An.Analysis.prune_live(Opt.Opt.book_tier1(opt_fuel, ds))), k_nm)
      == Some{An.Analysis.DefPlan{nm_out, md, dp}} : Maybe<&2, An.Analysis.DefPlan>} ->
     Sigma<{An.Analysis.mode_is_slice1(md) == True{} : Bool},
       _ => {Nat.is_le(3n+dp, Pg.Program.frames()) == True{} : Bool}>) ->
    {Nat.is_le(k_res, n) == True{} : Bool} ->
    {Pg.Program.result(Opt.Opt.book_tier1(opt_fuel, ds),
      El.Eval.steps(k_res, Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>} ->
    {Nat.is_le(Pg.Program.largest.go(k_sp, Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.start(i)),
               Pg.Program.largest(p, i, n)) == True{} : Bool} ->
    {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory(m)) == True{} : Bool} ->
    Sigma<Nat, f =>
      @+cs: List<&2, Nat> ->
      {Wn.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} ->
      (@+k_fr: Nat -> {Nat.is_le(k_fr, Pg.Program.frames()) == True{} : Bool} ->
       Sigma<{Wn.Wasm.grants.call(cs, k_fr) == True{} : Bool},
         _ => {Wn.Wasm.holds(List.drop(&2, Nat, cs, 1n), Pg.Program.frames()) == True{} : Bool}>) ->
      @+x: List<&2, Bool> ->
      {Wn.Wasm.run(f, bs, i, Wn.Wasm.Engine{m, [], True{}, cs, x}) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome}>
) -> Sigma<Nat, f =>
       @+cs: List<&2, Nat> ->
       {Wn.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} ->
       @+x: List<&2, Bool> ->
       {Wn.Wasm.run(f, bs, i, Wn.Wasm.Engine{m, [], True{}, cs, x}) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome}>:
  MDP.slice1_enough_memory.of(opt_fuel, p, ds, bs, i, n, o, m,
    MDP.compile_slice1_unpack(Opt.Opt.book_tier1(opt_fuel, ds), bs, hcomp),
    MDP.tier1_result_complete_space(opt_fuel, p, ds, i, n, o, er, hgives),
    big, hcomplete_em)

