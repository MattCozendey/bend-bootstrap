import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../../Supercompiler/Scc/impl.bend as Scc
import ./impl.bend as Lw

# Backend.Lower.Analysis
# ======================
#
# Pure static analyses over Bend2 Core books for the 64-bit native backend:
#   1. Live-reachable book pruning (`Analysis.prune_live`) dropping erased
#      type-level definitions never referenced in live (`Q1`/`Q2`) positions.
#   2. Exact function arity & quantity-mask analysis (`Analysis.peel_sig`)
#      through `Lam` AND eta-contracted `Prj`/`Mat` pattern-matching trees
#      emitted by `bend -o`.
#   3. Perceus live-use counting (`Analysis.uses`) for zero-overhead linear Q1
#      reference counting and safe `drop_reuse` at `Prj`.
#   4. Option D call-stack strategy planning (`Analysis.plan_book`) via
#      `Scc.partition(ds)` (`direct`, `self_loop`, `bump_stack`).

type Analysis.CallMode is Data:
  Analysis.CallMode.direct{}
  Analysis.CallMode.self_loop{}
  Analysis.CallMode.bump_stack{}

type Analysis.DefPlan is Data:
  Analysis.DefPlan{name: List<&2, Word(8n)>, mode: Analysis.CallMode, depth: Nat}

type Analysis.SigInfo is Data:
  Analysis.SigInfo{arity: Nat, qmask: U32}

# Maximum static direct-call chain depth permitted under `Program.frames() = 16`
# (reserving frames for host `run`, `entry_wrapper`, and runtime helpers).
def Analysis.max_direct_depth() -> Nat:
  10n

# 1. Live-Reachable Def Pruning (ignoring Q0/type-level refs)
# -----------------------------------------------------------

def Analysis.live_refs_of(t: Bk.Term, acc: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match t:
    case Bk.Term.Ref{k}:
      Scc.Scc.add_name(k, acc)
    case Bk.Term.Ann{x, _}:
      Analysis.live_refs_of(x, acc)
    case Bk.Term.Let{Bk.Quan.Q0{}, _, f}:
      Analysis.live_refs_of(f, acc)
    case Bk.Term.Let{_, v, f}:
      Analysis.live_refs_of(f, Analysis.live_refs_of(v, acc))
    case Bk.Term.Lam{_, f}:
      Analysis.live_refs_of(f, acc)
    case Bk.Term.App{Bk.Quan.Q0{}, f, _}:
      Analysis.live_refs_of(f, acc)
    case Bk.Term.App{_, f, x}:
      Analysis.live_refs_of(x, Analysis.live_refs_of(f, acc))
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, b}:
      Analysis.live_refs_of(b, acc)
    case Bk.Term.Tup{_, a, b}:
      Analysis.live_refs_of(b, Analysis.live_refs_of(a, acc))
    case Bk.Term.Prj{h}:
      Analysis.live_refs_of(h, acc)
    case Bk.Term.Mat{_, h, m}:
      Analysis.live_refs_of(m, Analysis.live_refs_of(h, acc))
    case Bk.Term.Rwt{e, _, f}:
      Analysis.live_refs_of(f, Analysis.live_refs_of(e, acc))
    case Bk.Term.Min{a, b}:
      Analysis.live_refs_of(b, Analysis.live_refs_of(a, acc))
    case _:
      acc

def Analysis.live_nodes(ds: List<&2, Bk.Def>) -> List<&2, Scc.Scc.Node>:
  match ds:
    case Nil{}:
      []
    case Con{Bk.Def{+k, T, +v, o}, rest}:
      Con{Scc.Scc.Node{Bk.Def{k, T, v, o}, k, Analysis.live_refs_of(v, [])}, Analysis.live_nodes(rest)}

def Analysis.filter_defs.if(keep: Bool, d: Bk.Def, rest: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match keep:
    case True{}:
      Con{d, rest}
    case False{}:
      rest

def Analysis.filter_defs(ds: List<&2, Bk.Def>, +live: List<&2, List<&2, Word(8n)>>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      []
    case Con{Bk.Def{+k, T, v, o}, rest}:
      Analysis.filter_defs.if(Scc.Scc.has_name(live, k), Bk.Def{k, T, v, o}, Analysis.filter_defs(rest, live))

# Keep only defs live-reachable from `"main"` (pruning erased type-level defs).
def Analysis.prune_live(+ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  +nodes = Analysis.live_nodes(ds)
  +n = List.length(&2, Scc.Scc.Node, nodes)
  +live = Scc.Scc.reach.go(n, nodes, [Pg.Program.name.main()])
  Analysis.filter_defs(ds, live)

# 2. Exact Arity & Qmask Through Lam / Prj / Mat
# ----------------------------------------------

def Analysis.sig_min.if(le: Bool, a: Analysis.SigInfo, b: Analysis.SigInfo) -> Analysis.SigInfo:
  match le:
    case True{}:
      a
    case False{}:
      b

def Analysis.sig_min(a: Analysis.SigInfo, b: Analysis.SigInfo) -> Analysis.SigInfo:
  match a b:
    case Analysis.SigInfo{+ar1, qm1} Analysis.SigInfo{+ar2, qm2}:
      Analysis.sig_min.if(Nat.is_le(ar1, ar2), Analysis.SigInfo{ar1, qm1}, Analysis.SigInfo{ar2, qm2})

def Analysis.sig_opt_min(a: Maybe<&2, Analysis.SigInfo>, b: Maybe<&2, Analysis.SigInfo>) -> Maybe<&2, Analysis.SigInfo>:
  match a b:
    case None{} x:
      x
    case x None{}:
      x
    case Some{sa} Some{sb}:
      Some{Analysis.sig_min(sa, sb)}

def Analysis.sig_cons(bit: U32, m: Maybe<&2, Analysis.SigInfo>) -> Maybe<&2, Analysis.SigInfo>:
  match m:
    case None{}:
      Some{Analysis.SigInfo{1n, bit}}
    case Some{Analysis.SigInfo{ar, qm}}:
      Some{Analysis.SigInfo{1n+ar, U32.or(bit, U32.shln(qm, 1n))}}

def Analysis.sig_prj.if(ge2: Bool, ar: Nat, qm: U32) -> Analysis.SigInfo:
  match ge2:
    case True{}:
      Analysis.SigInfo{1n+Nat.sub(ar, 2n), U32.or(1, U32.shln(U32.shrn(qm, 2n), 1n))}
    case False{}:
      Analysis.SigInfo{1n, 1}

def Analysis.sig_prj(m: Maybe<&2, Analysis.SigInfo>) -> Maybe<&2, Analysis.SigInfo>:
  match m:
    case None{}:
      Some{Analysis.SigInfo{1n, 1}}
    case Some{Analysis.SigInfo{+ar, qm}}:
      Some{Analysis.sig_prj.if(Nat.is_le(2n, ar), ar, qm)}

def Analysis.peel_sig.go(t: Bk.Term, in_mat: Bool) -> Maybe<&2, Analysis.SigInfo>:
  match t:
    case Bk.Term.Mat{_, h, m}:
      match in_mat:
        case True{}:
          Analysis.sig_opt_min(Analysis.peel_sig.go(h, False{}), Analysis.peel_sig.go(m, True{}))
        case False{}:
          Analysis.sig_cons(1, Analysis.sig_opt_min(Analysis.peel_sig.go(h, False{}), Analysis.peel_sig.go(m, True{})))
    case Bk.Term.Efq{}:
      match in_mat:
        case True{}:
          None{}
        case False{}:
          Some{Analysis.SigInfo{0n, 0}}
    case Bk.Term.Lam{q, body}:
      match in_mat:
        case True{}:
          Some{Analysis.SigInfo{0n, 0}}
        case False{}:
          Analysis.sig_cons(Lw.Lower.qbit(q), Analysis.peel_sig.go(body, False{}))
    case Bk.Term.Prj{h}:
      match in_mat:
        case True{}:
          Some{Analysis.SigInfo{0n, 0}}
        case False{}:
          Analysis.sig_prj(Analysis.peel_sig.go(h, False{}))
    case Bk.Term.Ann{x, _}:
      match in_mat:
        case True{}:
          Some{Analysis.SigInfo{0n, 0}}
        case False{}:
          Analysis.peel_sig.go(x, False{})
    case Bk.Term.Let{_, _, f}:
      match in_mat:
        case True{}:
          Some{Analysis.SigInfo{0n, 0}}
        case False{}:
          Analysis.peel_sig.go(f, False{})
    case Bk.Term.Rwt{_, _, f}:
      match in_mat:
        case True{}:
          Some{Analysis.SigInfo{0n, 0}}
        case False{}:
          Analysis.peel_sig.go(f, False{})
    case _:
      Some{Analysis.SigInfo{0n, 0}}

def Analysis.peel_sig.unwrap(m: Maybe<&2, Analysis.SigInfo>) -> Analysis.SigInfo:
  match m:
    case None{}:
      Analysis.SigInfo{0n, 0}
    case Some{si}:
      si

# Compute exact (arity, qmask) of a Bend2 term, peeling through Lam, Prj, Mat,
# Ann, Let, and Rwt so eta-contracted `bend -o` pattern matches get flat args.
def Analysis.peel_sig(t: Bk.Term) -> Analysis.SigInfo:
  Analysis.peel_sig.unwrap(Analysis.peel_sig.go(t, False{}))

def Analysis.collect_sigs.one(
  k: List<&2, Word(8n)>, idx: U32, si: Analysis.SigInfo, rest: List<&2, Lw.DefSig>
) -> List<&2, Lw.DefSig>:
  match si:
    case Analysis.SigInfo{ar, qm}:
      Con{Lw.DefSig{k, idx, ar, qm}, rest}

def Analysis.collect_sigs.go(ds: List<&2, Bk.Def>, +idx: U32) -> List<&2, Lw.DefSig>:
  match ds:
    case Nil{}:
      []
    case Con{Bk.Def{k, _, v, _}, rest}:
      Analysis.collect_sigs.one(k, idx, Analysis.peel_sig(v), Analysis.collect_sigs.go(rest, U32.add(idx, 1)))

def Analysis.collect_sigs(ds: List<&2, Bk.Def>, base_idx: U32) -> List<&2, Lw.DefSig>:
  Analysis.collect_sigs.go(ds, base_idx)

# 3. Perceus Live-Use Count Analysis
# ----------------------------------

def Analysis.uses.q(q: Bk.Quan, u: Nat) -> Nat:
  match q:
    case Bk.Quan.Q0{}:
      0n
    case Bk.Quan.Q1{}:
      u
    case Bk.Quan.Q2{}:
      u

def Analysis.uses.var(hit: Bool) -> Nat:
  match hit:
    case True{}:
      1n
    case False{}:
      0n

# Count live runtime uses of de Bruijn variable `idx` in `t`.
# Takes `Nat.max` across `Mat` branches and ignores erased `Q0` subterms/types.
def Analysis.uses(t: Bk.Term, +idx: Nat) -> Nat:
  match t:
    case Bk.Term.Var{i}:
      Analysis.uses.var(Nat.is_eq(i, idx))
    case Bk.Term.Ref{_}:
      0n
    case Bk.Term.Ann{x, _}:
      Analysis.uses(x, idx)
    case Bk.Term.Let{q, v, f}:
      Nat.add(Analysis.uses.q(q, Analysis.uses(v, idx)), Analysis.uses(f, 1n+idx))
    case Bk.Term.Typ{_}:
      0n
    case Bk.Term.Min{a, b}:
      Nat.add(Analysis.uses(a, idx), Analysis.uses(b, idx))
    case Bk.Term.All{_, _, _}:
      0n
    case Bk.Term.Lam{_, f}:
      Analysis.uses(f, 1n+idx)
    case Bk.Term.App{q, f, x}:
      Nat.add(Analysis.uses(f, idx), Analysis.uses.q(q, Analysis.uses(x, idx)))
    case Bk.Term.Sig{_, _, _}:
      0n
    case Bk.Term.Tup{q, a, b}:
      Nat.add(Analysis.uses.q(q, Analysis.uses(a, idx)), Analysis.uses(b, idx))
    case Bk.Term.Prj{h}:
      Analysis.uses(h, idx)
    case Bk.Term.Enu{_}:
      0n
    case Bk.Term.Lab{_}:
      0n
    case Bk.Term.Mat{_, h, m}:
      Nat.max(Analysis.uses(h, idx), Analysis.uses(m, idx))
    case Bk.Term.Efq{}:
      0n
    case Bk.Term.Eql{_, _, _}:
      0n
    case Bk.Term.Rfl{}:
      0n
    case Bk.Term.Rwt{e, _, f}:
      Nat.add(Analysis.uses(e, idx), Analysis.uses(f, idx))

# 4. Self-Tail-Only Check (including eta-contracted Lam / Prj / Mat)
# ------------------------------------------------------------------

def Analysis.no_ref(+k: List<&2, Word(8n)>, t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Ref{r}:
      Bool.not(Sd.Name.is_eq(r, k))
    case Bk.Term.Ann{x, _}:
      Analysis.no_ref(k, x)
    case Bk.Term.Let{Bk.Quan.Q0{}, _, f}:
      Analysis.no_ref(k, f)
    case Bk.Term.Let{_, v, f}:
      Analysis.no_ref(k, v) && Analysis.no_ref(k, f)
    case Bk.Term.Min{a, b}:
      Analysis.no_ref(k, a) && Analysis.no_ref(k, b)
    case Bk.Term.Lam{_, f}:
      Analysis.no_ref(k, f)
    case Bk.Term.App{Bk.Quan.Q0{}, f, _}:
      Analysis.no_ref(k, f)
    case Bk.Term.App{_, f, x}:
      Analysis.no_ref(k, f) && Analysis.no_ref(k, x)
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, b}:
      Analysis.no_ref(k, b)
    case Bk.Term.Tup{_, a, b}:
      Analysis.no_ref(k, a) && Analysis.no_ref(k, b)
    case Bk.Term.Prj{h}:
      Analysis.no_ref(k, h)
    case Bk.Term.Mat{_, h, m}:
      Analysis.no_ref(k, h) && Analysis.no_ref(k, m)
    case Bk.Term.Rwt{e, _, f}:
      Analysis.no_ref(k, e) && Analysis.no_ref(k, f)
    case _:
      True{}

def Analysis.args_no_ref(+k: List<&2, Word(8n)>, args: List<&2, Lw.SpineArg>) -> Bool:
  match args:
    case Nil{}:
      True{}
    case Con{Lw.SpineArg{Bk.Quan.Q0{}, _}, rest}:
      Analysis.args_no_ref(k, rest)
    case Con{Lw.SpineArg{_, a}, rest}:
      Analysis.no_ref(k, a) && Analysis.args_no_ref(k, rest)

def Analysis.is_self_tail_spine(+k: List<&2, Word(8n)>, +ar: Nat, sp: Lw.Spine) -> Bool:
  match sp:
    case Lw.Spine{Bk.Term.Ref{r}, +args}:
      Sd.Name.is_eq(r, k) && Nat.is_eq(ar, List.length(&2, Lw.SpineArg, args)) && Analysis.args_no_ref(k, args)
    case _:
      False{}

# True iff every live reference to `k` in `t` occurs ONLY as a saturated tail
# call of arity `ar`, descending through Lam, Prj, Mat, Let, Ann, and Rwt.
def Analysis.is_self_tail_only(t: Bk.Term, +k: List<&2, Word(8n)>, +ar: Nat) -> Bool:
  match t:
    case Bk.Term.Lam{_, body}:
      Analysis.is_self_tail_only(body, k, ar)
    case Bk.Term.Prj{h}:
      Analysis.is_self_tail_only(h, k, ar)
    case Bk.Term.Mat{_, h, m}:
      Analysis.is_self_tail_only(h, k, ar) && Analysis.is_self_tail_only(m, k, ar)
    case Bk.Term.Efq{}:
      True{}
    case Bk.Term.Ref{r}:
      Bool.not(Sd.Name.is_eq(r, k)) || Nat.is_eq(ar, 0n)
    case Bk.Term.Ann{x, _}:
      Analysis.is_self_tail_only(x, k, ar)
    case Bk.Term.Let{Bk.Quan.Q0{}, _, f}:
      Analysis.is_self_tail_only(f, k, ar)
    case Bk.Term.Let{_, v, f}:
      Analysis.no_ref(k, v) && Analysis.is_self_tail_only(f, k, ar)
    case Bk.Term.Rwt{e, _, f}:
      Analysis.no_ref(k, e) && Analysis.is_self_tail_only(f, k, ar)
    case Bk.Term.App{q, +f, +x}:
      Analysis.is_self_tail_spine(k, ar, Lw.Lower.spine(Bk.Term.App{q, f, x})) ||
        (Analysis.no_ref(k, f) && Analysis.no_ref(k, x))
    case other:
      Analysis.no_ref(k, other)

# 5. Option D Stack Strategy Planning via Live SCC Partition
# ----------------------------------------------------------

def Analysis.lookup_plan.if(hit: Bool, p: Analysis.DefPlan, rest: Maybe<&2, Analysis.DefPlan>) -> Maybe<&2, Analysis.DefPlan>:
  match hit:
    case True{}:
      Some{p}
    case False{}:
      rest

def Analysis.lookup_plan(ps: List<&2, Analysis.DefPlan>, +k: List<&2, Word(8n)>) -> Maybe<&2, Analysis.DefPlan>:
  match ps:
    case Nil{}:
      None{}
    case Con{Analysis.DefPlan{+nm, md, dp}, rest}:
      Analysis.lookup_plan.if(Sd.Name.is_eq(nm, k), Analysis.DefPlan{nm, md, dp}, Analysis.lookup_plan(rest, k))

def Analysis.plan_depth_of(m: Maybe<&2, Analysis.DefPlan>) -> Nat:
  match m:
    case None{}:
      0n
    case Some{Analysis.DefPlan{_, _, dp}}:
      dp

def Analysis.max_dep_depth(deps: List<&2, List<&2, Word(8n)>>, +planned: List<&2, Analysis.DefPlan>) -> Nat:
  match deps:
    case Nil{}:
      0n
    case Con{d, rest}:
      Nat.max(Analysis.plan_depth_of(Analysis.lookup_plan(planned, d)), Analysis.max_dep_depth(rest, planned))

def Analysis.mark_bump(ds: List<&2, Bk.Def>, +depth: Nat, acc: List<&2, Analysis.DefPlan>) -> List<&2, Analysis.DefPlan>:
  match ds:
    case Nil{}:
      acc
    case Con{Bk.Def{k, _, _, _}, rest}:
      Analysis.mark_bump(rest, depth, Con{Analysis.DefPlan{k, Analysis.CallMode.bump_stack{}, depth}, acc})

def Analysis.mode_for_direct(shallow: Bool) -> Analysis.CallMode:
  match shallow:
    case True{}:
      Analysis.CallMode.direct{}
    case False{}:
      Analysis.CallMode.bump_stack{}

def Analysis.mode_for_self(tail_ok: Bool, shallow: Bool) -> Analysis.CallMode:
  match tail_ok shallow:
    case True{} True{}:
      Analysis.CallMode.self_loop{}
    case _ _:
      Analysis.CallMode.bump_stack{}

def Analysis.plan_single.sig(
  +k: List<&2, Word(8n)>,
  v: Bk.Term,
  si: Analysis.SigInfo,
  shallow: Bool,
  depth: Nat,
  acc: List<&2, Analysis.DefPlan>
) -> List<&2, Analysis.DefPlan>:
  match si:
    case Analysis.SigInfo{ar, _}:
      Con{Analysis.DefPlan{k, Analysis.mode_for_self(Analysis.is_self_tail_only(v, k, ar), shallow), depth}, acc}

def Analysis.plan_single(
  +k: List<&2, Word(8n)>,
  +v: Bk.Term,
  is_rec: Bool,
  +depth: Nat,
  acc: List<&2, Analysis.DefPlan>
) -> List<&2, Analysis.DefPlan>:
  match is_rec:
    case False{}:
      Con{Analysis.DefPlan{k, Analysis.mode_for_direct(Nat.is_le(depth, Analysis.max_direct_depth())), depth}, acc}
    case True{}:
      Analysis.plan_single.sig(k, v, Analysis.peel_sig(v), Nat.is_le(depth, Analysis.max_direct_depth()), depth, acc)

def Analysis.plan_group.ds(
  ds: List<&2, Bk.Def>,
  is_rec: Bool,
  depth: Nat,
  planned: List<&2, Analysis.DefPlan>
) -> List<&2, Analysis.DefPlan>:
  match ds:
    case Con{Bk.Def{k, _, v, _}, Nil{}}:
      Analysis.plan_single(k, v, is_rec, depth, planned)
    case other:
      Analysis.mark_bump(other, depth, planned)

def Analysis.live_deps_of_defs(ds: List<&2, Bk.Def>, acc: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match ds:
    case Nil{}:
      acc
    case Con{Bk.Def{_, _, v, _}, rest}:
      Analysis.live_deps_of_defs(rest, Analysis.live_refs_of(v, acc))

def Analysis.plan_group(g: Scc.Scc.Group, +planned: List<&2, Analysis.DefPlan>) -> List<&2, Analysis.DefPlan>:
  match g:
    case Scc.Scc.Group{+ds, is_rec}:
      +own = Scc.Scc.group_names(ds)
      +ext = Scc.Scc.filter_out(Analysis.live_deps_of_defs(ds, []), own)
      +depth = {1n+Analysis.max_dep_depth(ext, planned) : Nat}
      Analysis.plan_group.ds(ds, is_rec, depth, planned)

def Analysis.plan_groups(gs: List<&2, Scc.Scc.Group>, planned: List<&2, Analysis.DefPlan>) -> List<&2, Analysis.DefPlan>:
  match gs:
    case Nil{}:
      planned
    case Con{g, rest}:
      Analysis.plan_groups(rest, Analysis.plan_group(g, planned))

# Partition using live-only call edges (ignoring Q0/type-level refs)
def Analysis.live_partition(ds: List<&2, Bk.Def>) -> List<&2, Scc.Scc.Group>:
  +nodes = Analysis.live_nodes(ds)
  +n = List.length(&2, Scc.Scc.Node, nodes)
  +raw = Scc.Scc.partition.go(n, nodes, nodes)
  Scc.Scc.topo.go(List.length(&2, Scc.Scc.Group, raw), raw)

# Compute Option D call-stack plans for every def in `ds` (callees-first).
def Analysis.plan_book(ds: List<&2, Bk.Def>) -> List<&2, Analysis.DefPlan>:
  Analysis.plan_groups(Analysis.live_partition(ds), [])

def Analysis.mode_is_slice1(m: Analysis.CallMode) -> Bool:
  match m:
    case Analysis.CallMode.direct{}:
      True{}
    case Analysis.CallMode.self_loop{}:
      True{}
    case Analysis.CallMode.bump_stack{}:
      False{}

def Analysis.all_slice1(ps: List<&2, Analysis.DefPlan>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{Analysis.DefPlan{_, m, _}, rest}:
      Analysis.mode_is_slice1(m) && Analysis.all_slice1(rest)

# True iff every live-reachable def executes in <= 10 static Wasm call frames.
def Analysis.is_slice1_book(ds: List<&2, Bk.Def>) -> Bool:
  Analysis.all_slice1(Analysis.plan_book(ds))
