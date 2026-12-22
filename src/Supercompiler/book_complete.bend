import Base
import ../Shared/shared.bend as Sd
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as El
import ../Program/impl.bend as Pg
import ../Incremental/proof.bend as IncP
import ./impl.bend as Opt
import ./proof.bend as OPr
import ./book_proof.bend as BP

# Whole-Book Supercompiler Completeness Proof
# ===========================================
#
# Proves that optimizing EVERY def in ANY book ds (typed or untyped, stuck or
# looping) with Opt.book_safe(fuel, ds) is COMPLETE (and never adds steps):
#   1. BC.step_ds_sim: Every Eval.step in ds is matched by 1 step in ds' = Opt.book_safe(fuel, ds)
#      such that ds reaches the ds' target in m >= 0 extra steps.
#   2. BC.steps_skip: Deterministic skip — if ds reaches a value v in n steps and u in k steps,
#      then k <= n and ds reaches v from u in n - k steps.
#   3. BC.book_safe_complete: If ds reaches a value v in n steps, then ds' reaches v in k <= n steps.
#   4. BC.book_safe_result_complete: If Program.result(ds, Eval.steps(n, ds, start(i))) == Some{o},
#      then exists k <= n with Program.result(ds', Eval.steps(k, ds', start(i))) == Some{o}.

# 0. Basic Nat & Eval.vals helpers
# --------------------------------

def BC.sub_zero(n: Nat) -> {Nat.sub(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def BC.sub_le(a: Nat, b: Nat) -> {Nat.is_le(Nat.sub(a, b), a) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n+ap 0n:
      IncP.Fuel.nat_le_refl(ap)
    case 1n+(+ap) 1n+(+bp):
      IncP.Fuel.nat_le_succ(Nat.sub(ap, bp), ap, BC.sub_le(ap, bp))

def BC.nat_le_trans(a: Nat, b: Nat, c: Nat) ->
  {Nat.is_le(a, b) == True{} : Bool} ->
  {Nat.is_le(b, c) == True{} : Bool} ->
  {Nat.is_le(a, c) == True{} : Bool}:
  match a b c:
    case 0n _ c0:
      _ => _ => IncP.Fuel.nat_le_0(c0)
    case 1n+ap 0n _:
      hab => _ => Empty.absurd({Nat.is_le(1n+ap, c) == True{} : Bool}, BP.BP.false_ne_true(hab))
    case 1n+ap 1n+bp 0n:
      _ => hbc => Empty.absurd({Nat.is_le(1n+ap, 0n) == True{} : Bool}, BP.BP.false_ne_true(hbc))
    case 1n+ap 1n+bp 1n+cp:
      hab => hbc => BC.nat_le_trans(ap, bp, cp)(hab, hbc)

def BC.vals_ds_to_opt(
  +fuel: U32, +ds: List<&2, Bk.Def>, +t: Bk.Term, +as_args: Bool,
  h: {El.Eval.vals(ds, t, as_args) == True{} : Bool}
) -> {El.Eval.vals(Opt.Opt.book_safe(fuel, ds), t, as_args) == True{} : Bool}:
  Equal.trans(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), t, as_args), El.Eval.vals(ds, t, as_args), True{},
    BP.BP.vals_opt_eq(fuel, ds, t, as_args), h)

# 1. Reverse Single-Step Simulation (ds -> Opt.book_safe(fuel, ds))
# -----------------------------------------------------------------

def BC.CallSim(+ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term, +u: Bk.Term) -> Type:
  Sigma<Bk.Term, u2 => Sigma<Nat, m =>
    Sigma<{El.Eval.call(Opt.Opt.book_safe(fuel, ds), t) == Some{u2} : Maybe<Bk.Term>},
      _ => {El.Eval.steps(m, ds, u) == Some{u2} : Maybe<Bk.Term>}>>>

def BC.StepSim(+ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term, +u: Bk.Term) -> Type:
  Sigma<Bk.Term, u2 => Sigma<Nat, m =>
    Sigma<{El.Eval.step(Opt.Opt.book_safe(fuel, ds), t) == Some{u2} : Maybe<Bk.Term>},
      _ => {El.Eval.steps(m, ds, u) == Some{u2} : Maybe<Bk.Term>}>>>

def BC.call_ds.rw_false(
  +fuel: U32, +v: Bk.Term, +xs: List<&2, El.Arg>, +u: Bk.Term,
  hp: {Opt.Opt.is_plain_leaf(v) == False{} : Bool},
  hcw_ds: {El.Eval.walk(v, [], xs) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
) -> {El.Eval.walk(Opt.Opt.reduce_leaf(fuel, v), [], xs) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}:
  %Equal.sym(Bool, Opt.Opt.is_plain_leaf(v), False{}, hp) :
    {El.Eval.walk(Opt.Opt.reduce_leaf.if(_, fuel, v), [], xs) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
  hcw_ds

def BC.call_ds.pack(
  +ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term, +xs: List<&2, El.Arg>, +v: Bk.Term, +v2: Bk.Term, +u: Bk.Term,
  hcall_opt: {El.Eval.call(Opt.Opt.book_safe(fuel, ds), t) == Some{El.Term.spine(xs, v2)} : Maybe<Bk.Term>},
  eq_sp_u: {El.Term.spine(xs, v) == u : Bk.Term},
  sub: Sigma<Nat, m => {El.Eval.steps(m, ds, v) == Some{v2} : Maybe<Bk.Term>}>
) -> BC.CallSim(ds, fuel, t, u):
  match sub:
    case Tuple{+m, hm}:
      +hs = BP.BP.steps_ctx(m, ds, BP.BP.Ctx.spine{xs}, Unit{}, v, v2)(hm)
      Tuple{El.Term.spine(xs, v2), Tuple{m, Tuple{hcall_opt,
        (%eq_sp_u : {El.Eval.steps(m, ds, _) == Some{El.Term.spine(xs, v2)} : Maybe<Bk.Term>}; hs)}}}

def BC.call_ds.plain(
  +ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term, +v: Bk.Term, +xs: List<&2, El.Arg>, +u: Bk.Term,
  plain: Bool, hp: {Opt.Opt.is_plain_leaf(v) == plain : Bool},
  hv_opt: {El.Eval.vals(Opt.Opt.book_safe(fuel, ds), t, True{}) == True{} : Bool},
  hcw_opt_eq: {El.Eval.callWalk(Opt.Opt.book_safe(fuel, ds), t) == El.Eval.walk(Opt.Opt.reduce_leaf(fuel, v), [], xs) : Maybe<Maybe<Bk.Term>>},
  hcw_ds: {El.Eval.walk(v, [], xs) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
) -> BC.CallSim(ds, fuel, t, u):
  match plain:
    case False{}:
      Tuple{u, Tuple{0n, Tuple{
        BP.BP.call_opt.mk_call(Opt.Opt.book_safe(fuel, ds), t, u, hv_opt,
          Equal.trans(Maybe<Maybe<Bk.Term>>,
            El.Eval.callWalk(Opt.Opt.book_safe(fuel, ds), t),
            El.Eval.walk(Opt.Opt.reduce_leaf(fuel, v), [], xs),
            Some{Some{u}},
            hcw_opt_eq, BC.call_ds.rw_false(fuel, v, xs, u, hp, hcw_ds))),
        {==}}}}
    case True{}:
      BP.BP.dup_eq(Bool, Opt.Opt.is_plain_leaf(v), True{}, hp, BC.CallSim(ds, fuel, t, u))(
        hp1 => hp2 =>
          +v2 = Opt.Opt.reduce_leaf(fuel, v)
          +hwalk_v = BP.BP.walk_plain_leaf(v, xs)(hp1)
          +hwalk_v2 = BP.BP.walk_plain_leaf(v2, xs)(BP.BP.leaf_plain_pres(fuel, v, hp2))
          BC.call_ds.pack(ds, fuel, t, xs, v, v2, u,
            BP.BP.call_opt.mk_call(Opt.Opt.book_safe(fuel, ds), t, El.Term.spine(xs, v2), hv_opt,
              Equal.trans(Maybe<Maybe<Bk.Term>>,
                El.Eval.callWalk(Opt.Opt.book_safe(fuel, ds), t),
                El.Eval.walk(v2, [], xs),
                Some{Some{El.Term.spine(xs, v2)}},
                hcw_opt_eq, hwalk_v2)),
            BP.BP.some_mm_inj(El.Term.spine(xs, v), u,
              Equal.trans(Maybe<Maybe<Bk.Term>>,
                Some{Some{El.Term.spine(xs, v)}},
                El.Eval.walk(v, [], xs),
                Some{Some{u}},
                Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(v, [], xs), Some{Some{El.Term.spine(xs, v)}}, hwalk_v),
                hcw_ds)),
            OPr.SP.opt_reduce_leaf_is_eval_steps(ds, fuel, v)))

def BC.call_ds.def(
  +ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term, +xs: List<&2, El.Arg>, +u: Bk.Term,
  m: Maybe<Bk.Def>,
  hv_opt: {El.Eval.vals(Opt.Opt.book_safe(fuel, ds), t, True{}) == True{} : Bool},
  hcw_opt_eq: {El.Eval.callWalk(Opt.Opt.book_safe(fuel, ds), t) == El.Eval.callWalk.def(BP.BP.map_def_opt(fuel, m), xs) : Maybe<Maybe<Bk.Term>>},
  hcw_ds: {El.Eval.callWalk.def(m, xs) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
) -> BC.CallSim(ds, fuel, t, u):
  match m:
    case None{}:
      Empty.absurd(BC.CallSim(ds, fuel, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Some{Bk.Def{_, _, +v, _}}:
      BC.call_ds.plain(ds, fuel, t, v, xs, u, Opt.Opt.is_plain_leaf(v), {==}, hv_opt, hcw_opt_eq, hcw_ds)

def BC.call_ds.head(
  +ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term, h: Bk.Term, +xs: List<&2, El.Arg>, +u: Bk.Term,
  hv_opt: {El.Eval.vals(Opt.Opt.book_safe(fuel, ds), t, True{}) == True{} : Bool},
  hh: {El.Term.head(t) == h : Bk.Term},
  hxs: {El.Term.args(t, []) == xs : List<&2, El.Arg>},
  hcw_ds: {El.Eval.callWalk.head(ds, h, xs) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
) -> BC.CallSim(ds, fuel, t, u):
  match h:
    case Bk.Term.Ref{+k}:
      BC.call_ds.def(ds, fuel, t, xs, u, El.Book.get(ds, k), hv_opt,
        Equal.trans(Maybe<Maybe<Bk.Term>>,
          El.Eval.callWalk(Opt.Opt.book_safe(fuel, ds), t),
          El.Eval.callWalk.def(El.Book.get(Opt.Opt.book_safe(fuel, ds), k), xs),
          El.Eval.callWalk.def(BP.BP.map_def_opt(fuel, El.Book.get(ds, k)), xs),
          BP.BP.call_opt.mk_cw_eq(Opt.Opt.book_safe(fuel, ds), t, Bk.Term.Ref{k}, xs, hh, hxs),
          Equal.cong(Maybe<Bk.Def>, Maybe<Maybe<Bk.Term>>, dm => El.Eval.callWalk.def(dm, xs),
            El.Book.get(Opt.Opt.book_safe(fuel, ds), k), BP.BP.map_def_opt(fuel, El.Book.get(ds, k)),
            BP.BP.book_get_opt(fuel, ds, k))),
        hcw_ds)
    case Bk.Term.Var{_}: Empty.absurd(BC.CallSim(ds, fuel, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Ann{_, _}: Empty.absurd(BC.CallSim(ds, fuel, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Let{_, _, _}: Empty.absurd(BC.CallSim(ds, fuel, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Typ{_}: Empty.absurd(BC.CallSim(ds, fuel, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Min{_, _}: Empty.absurd(BC.CallSim(ds, fuel, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.All{_, _, _}: Empty.absurd(BC.CallSim(ds, fuel, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Lam{_, _}: Empty.absurd(BC.CallSim(ds, fuel, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.App{_, _, _}: Empty.absurd(BC.CallSim(ds, fuel, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Sig{_, _, _}: Empty.absurd(BC.CallSim(ds, fuel, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Tup{_, _, _}: Empty.absurd(BC.CallSim(ds, fuel, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Prj{_}: Empty.absurd(BC.CallSim(ds, fuel, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Enu{_}: Empty.absurd(BC.CallSim(ds, fuel, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Lab{_}: Empty.absurd(BC.CallSim(ds, fuel, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Mat{_, _, _}: Empty.absurd(BC.CallSim(ds, fuel, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Efq{}: Empty.absurd(BC.CallSim(ds, fuel, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Eql{_, _, _}: Empty.absurd(BC.CallSim(ds, fuel, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Rfl{}: Empty.absurd(BC.CallSim(ds, fuel, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Rwt{_, _, _}: Empty.absurd(BC.CallSim(ds, fuel, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))

def BC.call_ds_sim.of(
  +ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term, +u: Bk.Term,
  pr: Sigma<{El.Eval.vals(ds, t, True{}) == True{} : Bool},
           _ => {El.Eval.callWalk(ds, t) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}>
) -> BC.CallSim(ds, fuel, t, u):
  match pr:
    case Tuple{hv_ds, hcw_ds}:
      BC.call_ds.head(ds, fuel, t, El.Term.head(t), El.Term.args(t, []), u,
        BC.vals_ds_to_opt(fuel, ds, t, True{}, hv_ds), {==}, {==}, hcw_ds)

def BC.call_ds_sim(+ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term, +u: Bk.Term,
  h: {El.Eval.call(ds, t) == Some{u} : Maybe<Bk.Term>}) ->
  BC.CallSim(ds, fuel, t, u):
  BC.call_ds_sim.of(ds, fuel, t, u,
    BP.BP.call_if_some(El.Eval.vals(ds, t, True{}), El.Eval.callWalk(ds, t), u, h))

def BC.lift_step_sim(
  +ds: List<&2, Bk.Def>, +fuel: U32, +c: BP.BP.Ctx,
  ok_opt: BP.BP.ctx_ok(Opt.Opt.book_safe(fuel, ds), c),
  ok_ds: BP.BP.ctx_ok(ds, c),
  +a: Bk.Term, +a1: Bk.Term, +u: Bk.Term,
  eq: {BP.BP.ctx_plug(c, a1) == u : Bk.Term},
  sub: BC.StepSim(ds, fuel, a, a1)
) -> BC.StepSim(ds, fuel, BP.BP.ctx_plug(c, a), u):
  match sub:
    case Tuple{+a2, Tuple{+m, Tuple{hstep_opt, hm}}}:
      Tuple{BP.BP.ctx_plug(c, a2), Tuple{m, Tuple{
        BP.BP.step_ctx(Opt.Opt.book_safe(fuel, ds), c, ok_opt, a, a2, hstep_opt),
        (%eq : {El.Eval.steps(m, ds, _) == Some{BP.BP.ctx_plug(c, a2)} : Maybe<Bk.Term>};
          BP.BP.steps_ctx(m, ds, c, ok_ds, a1, a2)(hm))}}}

def BC.call_to_step_sim(
  +ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term, +u: Bk.Term,
  h_eq: @+u2: Bk.Term -> {El.Eval.call(Opt.Opt.book_safe(fuel, ds), t) == Some{u2} : Maybe<Bk.Term>} ->
    {El.Eval.step(Opt.Opt.book_safe(fuel, ds), t) == Some{u2} : Maybe<Bk.Term>},
  cs: BC.CallSim(ds, fuel, t, u)
) -> BC.StepSim(ds, fuel, t, u):
  match cs:
    case Tuple{+u2, Tuple{+m, Tuple{hc, hs}}}:
      Tuple{u2, Tuple{m, Tuple{h_eq(u2, hc), hs}}}

def BC.call_sim_at(
  +ds: List<&2, Bk.Def>, +fuel: U32, +app_t: Bk.Term, +u: Bk.Term,
  hstep: @+u2: Bk.Term -> {El.Eval.call(Opt.Opt.book_safe(fuel, ds), app_t) == Some{u2} : Maybe<Bk.Term>} ->
    {El.Eval.step(Opt.Opt.book_safe(fuel, ds), app_t) == Some{u2} : Maybe<Bk.Term>},
  hr: {El.Eval.call(ds, app_t) == Some{u} : Maybe<Bk.Term>}
) -> BC.StepSim(ds, fuel, app_t, u):
  BC.call_to_step_sim(ds, fuel, app_t, u, hstep, BC.call_ds_sim(ds, fuel, app_t, u, hr))

def BC.redex_prj(
  +ds: List<&2, Bk.Def>, +fuel: U32, +q: Bk.Quan, +h: Bk.Term, x: Bk.Term, +u: Bk.Term,
  hstep_redex: @+u2: Bk.Term -> {El.Eval.redex(Opt.Opt.book_safe(fuel, ds), q, Bk.Term.Prj{h}, x) == Some{u2} : Maybe<Bk.Term>} ->
    {El.Eval.step(Opt.Opt.book_safe(fuel, ds), Bk.Term.App{q, Bk.Term.Prj{h}, x}) == Some{u2} : Maybe<Bk.Term>},
  hr: {El.Eval.redex(ds, q, Bk.Term.Prj{h}, x) == Some{u} : Maybe<Bk.Term>}
) -> BC.StepSim(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, x}, u):
  match x:
    case Bk.Term.Tup{_, _, _}:
      Tuple{u, Tuple{0n, Tuple{hstep_redex(u, hr), {==}}}}
    case Bk.Term.Var{i}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Var{i}}, u, hstep_redex, hr)
    case Bk.Term.Ref{k}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Ref{k}}, u, hstep_redex, hr)
    case Bk.Term.Ann{a, T}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Ann{a, T}}, u, hstep_redex, hr)
    case Bk.Term.Let{ql, v, g}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Let{ql, v, g}}, u, hstep_redex, hr)
    case Bk.Term.Typ{qt}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Typ{qt}}, u, hstep_redex, hr)
    case Bk.Term.Min{a, b}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Min{a, b}}, u, hstep_redex, hr)
    case Bk.Term.All{qa, A, B}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.All{qa, A, B}}, u, hstep_redex, hr)
    case Bk.Term.Lam{ql, g}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Lam{ql, g}}, u, hstep_redex, hr)
    case Bk.Term.App{qa, g, y}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.App{qa, g, y}}, u, hstep_redex, hr)
    case Bk.Term.Sig{qs, A, B}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Sig{qs, A, B}}, u, hstep_redex, hr)
    case Bk.Term.Prj{g}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Prj{g}}, u, hstep_redex, hr)
    case Bk.Term.Enu{ks}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Enu{ks}}, u, hstep_redex, hr)
    case Bk.Term.Lab{k}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Lab{k}}, u, hstep_redex, hr)
    case Bk.Term.Mat{k, g, m}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Mat{k, g, m}}, u, hstep_redex, hr)
    case Bk.Term.Efq{}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Efq{}}, u, hstep_redex, hr)
    case Bk.Term.Eql{a, b, T}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Eql{a, b, T}}, u, hstep_redex, hr)
    case Bk.Term.Rfl{}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Rfl{}}, u, hstep_redex, hr)
    case Bk.Term.Rwt{e, P, g}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Rwt{e, P, g}}, u, hstep_redex, hr)

def BC.redex_mat(
  +ds: List<&2, Bk.Def>, +fuel: U32, +q: Bk.Quan, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, x: Bk.Term, +u: Bk.Term,
  hstep_redex: @+u2: Bk.Term -> {El.Eval.redex(Opt.Opt.book_safe(fuel, ds), q, Bk.Term.Mat{k, h, m}, x) == Some{u2} : Maybe<Bk.Term>} ->
    {El.Eval.step(Opt.Opt.book_safe(fuel, ds), Bk.Term.App{q, Bk.Term.Mat{k, h, m}, x}) == Some{u2} : Maybe<Bk.Term>},
  hr: {El.Eval.redex(ds, q, Bk.Term.Mat{k, h, m}, x) == Some{u} : Maybe<Bk.Term>}
) -> BC.StepSim(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, x}, u):
  match x:
    case Bk.Term.Lab{_}:
      Tuple{u, Tuple{0n, Tuple{hstep_redex(u, hr), {==}}}}
    case Bk.Term.Var{i}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Var{i}}, u, hstep_redex, hr)
    case Bk.Term.Ref{r}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Ref{r}}, u, hstep_redex, hr)
    case Bk.Term.Ann{a, T}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Ann{a, T}}, u, hstep_redex, hr)
    case Bk.Term.Let{ql, v, g}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Let{ql, v, g}}, u, hstep_redex, hr)
    case Bk.Term.Typ{qt}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Typ{qt}}, u, hstep_redex, hr)
    case Bk.Term.Min{a, b}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Min{a, b}}, u, hstep_redex, hr)
    case Bk.Term.All{qa, A, B}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.All{qa, A, B}}, u, hstep_redex, hr)
    case Bk.Term.Lam{ql, g}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lam{ql, g}}, u, hstep_redex, hr)
    case Bk.Term.App{qa, g, y}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.App{qa, g, y}}, u, hstep_redex, hr)
    case Bk.Term.Sig{qs, A, B}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Sig{qs, A, B}}, u, hstep_redex, hr)
    case Bk.Term.Tup{qt, a, b}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Tup{qt, a, b}}, u, hstep_redex, hr)
    case Bk.Term.Prj{g}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Prj{g}}, u, hstep_redex, hr)
    case Bk.Term.Enu{ks}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Enu{ks}}, u, hstep_redex, hr)
    case Bk.Term.Mat{k2, g, m2}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Mat{k2, g, m2}}, u, hstep_redex, hr)
    case Bk.Term.Efq{}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Efq{}}, u, hstep_redex, hr)
    case Bk.Term.Eql{a, b, T}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Eql{a, b, T}}, u, hstep_redex, hr)
    case Bk.Term.Rfl{}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Rfl{}}, u, hstep_redex, hr)
    case Bk.Term.Rwt{e, P, g}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Rwt{e, P, g}}, u, hstep_redex, hr)

def BC.redex_ds_sim(
  +ds: List<&2, Bk.Def>, +fuel: U32, +q: Bk.Quan, f: Bk.Term, +x: Bk.Term, +u: Bk.Term,
  hstep_redex: @+u2: Bk.Term -> {El.Eval.redex(Opt.Opt.book_safe(fuel, ds), q, f, x) == Some{u2} : Maybe<Bk.Term>} ->
    {El.Eval.step(Opt.Opt.book_safe(fuel, ds), Bk.Term.App{q, f, x}) == Some{u2} : Maybe<Bk.Term>},
  hr: {El.Eval.redex(ds, q, f, x) == Some{u} : Maybe<Bk.Term>}
) -> BC.StepSim(ds, fuel, Bk.Term.App{q, f, x}, u):
  match f:
    case Bk.Term.Lam{_, _}:
      Tuple{u, Tuple{0n, Tuple{hstep_redex(u, hr), {==}}}}
    case Bk.Term.Prj{h}:
      BC.redex_prj(ds, fuel, q, h, x, u, hstep_redex, hr)
    case Bk.Term.Mat{k, h, m}:
      BC.redex_mat(ds, fuel, q, k, h, m, x, u, hstep_redex, hr)
    case Bk.Term.Ref{k}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Ref{k}, x}, u, hstep_redex, hr)
    case Bk.Term.App{q0, f0, x0}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.App{q0, f0, x0}, x}, u, hstep_redex, hr)
    case Bk.Term.Var{i}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Var{i}, x}, u, hstep_redex, hr)
    case Bk.Term.Ann{a, T}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Ann{a, T}, x}, u, hstep_redex, hr)
    case Bk.Term.Let{ql, v, g}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Let{ql, v, g}, x}, u, hstep_redex, hr)
    case Bk.Term.Typ{qt}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Typ{qt}, x}, u, hstep_redex, hr)
    case Bk.Term.Min{a, b}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Min{a, b}, x}, u, hstep_redex, hr)
    case Bk.Term.All{qa, A, B}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.All{qa, A, B}, x}, u, hstep_redex, hr)
    case Bk.Term.Sig{qs, A, B}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Sig{qs, A, B}, x}, u, hstep_redex, hr)
    case Bk.Term.Tup{qt, a, b}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Tup{qt, a, b}, x}, u, hstep_redex, hr)
    case Bk.Term.Enu{ks}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Enu{ks}, x}, u, hstep_redex, hr)
    case Bk.Term.Lab{k}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Lab{k}, x}, u, hstep_redex, hr)
    case Bk.Term.Efq{}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Efq{}, x}, u, hstep_redex, hr)
    case Bk.Term.Eql{a, b, T}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Eql{a, b, T}, x}, u, hstep_redex, hr)
    case Bk.Term.Rfl{}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Rfl{}, x}, u, hstep_redex, hr)
    case Bk.Term.Rwt{e, P, g}: BC.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Rwt{e, P, g}, x}, u, hstep_redex, hr)

def BC.step_ds.app(
  +ds: List<&2, Bk.Def>, +fuel: U32, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +u: Bk.Term,
  sf: Maybe<Bk.Term>, vf: Bool, live: Bool, sx: Maybe<Bk.Term>, vx: Bool,
  hsf: {El.Eval.step(ds, f) == sf : Maybe<Bk.Term>},
  hvf: {El.Eval.vals(ds, f, False{}) == vf : Bool},
  hlq: {El.Quan.live(q) == live : Bool},
  hsx: {El.Eval.step(ds, x) == sx : Maybe<Bk.Term>},
  hvx: {El.Eval.vals(ds, x, False{}) == vx : Bool},
  ihf: @+f1: Bk.Term -> {El.Eval.step(ds, f) == Some{f1} : Maybe<Bk.Term>} -> BC.StepSim(ds, fuel, f, f1),
  ihx: @+x1: Bk.Term -> {El.Eval.step(ds, x) == Some{x1} : Maybe<Bk.Term>} -> BC.StepSim(ds, fuel, x, x1),
  h: {El.Eval.step.app(q, f, x, sf, vf, live, sx, vx, El.Eval.redex(ds, q, f, x)) == Some{u} : Maybe<Bk.Term>}
) -> BC.StepSim(ds, fuel, Bk.Term.App{q, f, x}, u):
  match sf vf live sx vx:
    case Some{+f1} _ _ _ _:
      BC.lift_step_sim(ds, fuel, BP.BP.Ctx.spine{[El.Arg{q, x}]}, Unit{}, Unit{}, f, f1, u,
        BP.BP.some1_inj(Bk.Term, Bk.Term.App{q, f1, x}, u, h), ihf(f1, hsf))
    case None{} False{} _ _ _:
      Empty.absurd(BC.StepSim(ds, fuel, Bk.Term.App{q, f, x}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case None{} True{} False{} _ _:
      +hvf_opt = BC.vals_ds_to_opt(fuel, ds, f, False{}, hvf)
      BC.redex_ds_sim(ds, fuel, q, f, x, u,
        +u2 => hr => BP.BP.step_app_redex_dead(Opt.Opt.book_safe(fuel, ds), q, f, x, u2, hvf_opt, hlq, hr), h)
    case None{} True{} True{} Some{+x1} _:
      BP.BP.dup_eq(Bool, El.Eval.vals(ds, f, False{}), True{}, hvf, BC.StepSim(ds, fuel, Bk.Term.App{q, f, x}, u))(
        hvf1 => hvf2 =>
          BP.BP.dup_eq(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), f, False{}), True{},
            BC.vals_ds_to_opt(fuel, ds, f, False{}, hvf2),
            BC.StepSim(ds, fuel, Bk.Term.App{q, f, x}, u))(
            hvf_opt1 => hvf_opt2 =>
              BP.BP.dup_eq(Bool, El.Quan.live(q), True{}, hlq, BC.StepSim(ds, fuel, Bk.Term.App{q, f, x}, u))(
                hlq1 => hlq2 =>
                  BC.lift_step_sim(ds, fuel, BP.BP.Ctx.app_x{q, f},
                    Tuple{BP.BP.val_no_step(Opt.Opt.book_safe(fuel, ds), f)(hvf_opt1), Tuple{hvf_opt2, hlq1}},
                    Tuple{hsf, Tuple{hvf1, hlq2}},
                    x, x1, u,
                    BP.BP.some1_inj(Bk.Term, Bk.Term.App{q, f, x1}, u, h), ihx(x1, hsx)))))
    case None{} True{} True{} None{} True{}:
      +hvf_opt = BC.vals_ds_to_opt(fuel, ds, f, False{}, hvf)
      +hvx_opt = BC.vals_ds_to_opt(fuel, ds, x, False{}, hvx)
      BC.redex_ds_sim(ds, fuel, q, f, x, u,
        +u2 => hr => BP.BP.step_app_redex_live(Opt.Opt.book_safe(fuel, ds), q, f, x, u2, hvf_opt, hlq, hvx_opt, hr), h)
    case None{} True{} True{} None{} False{}:
      Empty.absurd(BC.StepSim(ds, fuel, Bk.Term.App{q, f, x}, u), (%h : OPr.SP.is_none_1(_); Unit{}))

def BC.step_ds.let(
  +ds: List<&2, Bk.Def>, +fuel: U32, +q: Bk.Quan, +v: Bk.Term, +f: Bk.Term, +u: Bk.Term,
  live: Bool, sv: Maybe<Bk.Term>, vv: Bool,
  hlq: {El.Quan.live(q) == live : Bool},
  hsv: {El.Eval.step(ds, v) == sv : Maybe<Bk.Term>},
  hvv: {El.Eval.vals(ds, v, False{}) == vv : Bool},
  ihv: @+v1: Bk.Term -> {El.Eval.step(ds, v) == Some{v1} : Maybe<Bk.Term>} -> BC.StepSim(ds, fuel, v, v1),
  h: {El.Eval.step.let(q, v, f, live, sv, vv, El.Quan.fits(q, v)) == Some{u} : Maybe<Bk.Term>}
) -> BC.StepSim(ds, fuel, Bk.Term.Let{q, v, f}, u):
  match live sv vv:
    case False{} _ _:
      Tuple{u, Tuple{0n, Tuple{
        (%Equal.sym(Bool, El.Quan.live(q), False{}, hlq) :
          {El.Eval.step.let(q, v, f, _, El.Eval.step(Opt.Opt.book_safe(fuel, ds), v), El.Eval.vals(Opt.Opt.book_safe(fuel, ds), v, False{}), El.Quan.fits(q, v)) == Some{u} : Maybe<Bk.Term>};
          h),
        {==}}}}
    case True{} Some{+v1} _:
      BP.BP.dup_eq(Bool, El.Quan.live(q), True{}, hlq, BC.StepSim(ds, fuel, Bk.Term.Let{q, v, f}, u))(
        hlq1 => hlq2 =>
          BC.lift_step_sim(ds, fuel, BP.BP.Ctx.let_v{q, f}, hlq1, hlq2, v, v1, u,
            BP.BP.some1_inj(Bk.Term, Bk.Term.Let{q, v1, f}, u, h), ihv(v1, hsv)))
    case True{} None{} True{}:
      BP.BP.dup_eq(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), v, False{}), True{},
        BC.vals_ds_to_opt(fuel, ds, v, False{}, hvv),
        BC.StepSim(ds, fuel, Bk.Term.Let{q, v, f}, u))(
        hvv1 => hvv2 =>
          Tuple{u, Tuple{0n, Tuple{
            (%Equal.sym(Bool, El.Quan.live(q), True{}, hlq) :
              {El.Eval.step.let(q, v, f, _, El.Eval.step(Opt.Opt.book_safe(fuel, ds), v), El.Eval.vals(Opt.Opt.book_safe(fuel, ds), v, False{}), El.Quan.fits(q, v)) == Some{u} : Maybe<Bk.Term>};
              %Equal.sym(Maybe<Bk.Term>, El.Eval.step(Opt.Opt.book_safe(fuel, ds), v), None{}, BP.BP.val_no_step(Opt.Opt.book_safe(fuel, ds), v)(hvv1)) :
                {El.Eval.step.let(q, v, f, True{}, _, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), v, False{}), El.Quan.fits(q, v)) == Some{u} : Maybe<Bk.Term>};
              %Equal.sym(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), v, False{}), True{}, hvv2) :
                {El.Eval.step.let(q, v, f, True{}, None{}, _, El.Quan.fits(q, v)) == Some{u} : Maybe<Bk.Term>};
              h),
            {==}}}})
    case True{} None{} False{}:
      Empty.absurd(BC.StepSim(ds, fuel, Bk.Term.Let{q, v, f}, u), (%h : OPr.SP.is_none_1(_); Unit{}))

def BC.step_ds.tup(
  +ds: List<&2, Bk.Def>, +fuel: U32, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +u: Bk.Term,
  live: Bool, sa: Maybe<Bk.Term>, va: Bool, sb: Maybe<Bk.Term>,
  hlq: {El.Quan.live(q) == live : Bool},
  hsa: {El.Eval.step(ds, a) == sa : Maybe<Bk.Term>},
  hva: {El.Eval.vals(ds, a, False{}) == va : Bool},
  hsb: {El.Eval.step(ds, b) == sb : Maybe<Bk.Term>},
  iha: @+a1: Bk.Term -> {El.Eval.step(ds, a) == Some{a1} : Maybe<Bk.Term>} -> BC.StepSim(ds, fuel, a, a1),
  ihb: @+b1: Bk.Term -> {El.Eval.step(ds, b) == Some{b1} : Maybe<Bk.Term>} -> BC.StepSim(ds, fuel, b, b1),
  h: {El.Eval.step.tup(q, a, b, live, sa, va, sb) == Some{u} : Maybe<Bk.Term>}
) -> BC.StepSim(ds, fuel, Bk.Term.Tup{q, a, b}, u):
  match live sa va sb:
    case False{} _ _ Some{+b1}:
      BP.BP.dup_eq(Bool, El.Quan.live(q), False{}, hlq, BC.StepSim(ds, fuel, Bk.Term.Tup{q, a, b}, u))(
        hlq1 => hlq2 =>
          BC.lift_step_sim(ds, fuel, BP.BP.Ctx.tup_b{q, a}, Inl{hlq1}, Inl{hlq2}, b, b1, u,
            BP.BP.some1_inj(Bk.Term, Bk.Term.Tup{q, a, b1}, u, h), ihb(b1, hsb)))
    case False{} _ _ None{}:
      Empty.absurd(BC.StepSim(ds, fuel, Bk.Term.Tup{q, a, b}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case True{} Some{+a1} _ _:
      BP.BP.dup_eq(Bool, El.Quan.live(q), True{}, hlq, BC.StepSim(ds, fuel, Bk.Term.Tup{q, a, b}, u))(
        hlq1 => hlq2 =>
          BC.lift_step_sim(ds, fuel, BP.BP.Ctx.tup_a{q, b}, hlq1, hlq2, a, a1, u,
            BP.BP.some1_inj(Bk.Term, Bk.Term.Tup{q, a1, b}, u, h), iha(a1, hsa)))
    case True{} None{} True{} Some{+b1}:
      BP.BP.dup_eq(Bool, El.Eval.vals(ds, a, False{}), True{}, hva, BC.StepSim(ds, fuel, Bk.Term.Tup{q, a, b}, u))(
        hva1 => hva2 =>
          BP.BP.dup_eq(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), a, False{}), True{},
            BC.vals_ds_to_opt(fuel, ds, a, False{}, hva2),
            BC.StepSim(ds, fuel, Bk.Term.Tup{q, a, b}, u))(
            hva_opt1 => hva_opt2 =>
              BC.lift_step_sim(ds, fuel, BP.BP.Ctx.tup_b{q, a},
                Inr{Tuple{BP.BP.val_no_step(Opt.Opt.book_safe(fuel, ds), a)(hva_opt1), hva_opt2}},
                Inr{Tuple{hsa, hva1}},
                b, b1, u,
                BP.BP.some1_inj(Bk.Term, Bk.Term.Tup{q, a, b1}, u, h), ihb(b1, hsb))))
    case True{} None{} True{} None{}:
      Empty.absurd(BC.StepSim(ds, fuel, Bk.Term.Tup{q, a, b}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case True{} None{} False{} _:
      Empty.absurd(BC.StepSim(ds, fuel, Bk.Term.Tup{q, a, b}, u), (%h : OPr.SP.is_none_1(_); Unit{}))

def BC.step_ds.rwt(
  +ds: List<&2, Bk.Def>, +fuel: U32, +e: Bk.Term, +P: Bk.Term, +f: Bk.Term, +u: Bk.Term,
  se: Maybe<Bk.Term>, ve: Bool,
  hse: {El.Eval.step(ds, e) == se : Maybe<Bk.Term>},
  hve: {El.Eval.vals(ds, e, False{}) == ve : Bool},
  ihe: @+e1: Bk.Term -> {El.Eval.step(ds, e) == Some{e1} : Maybe<Bk.Term>} -> BC.StepSim(ds, fuel, e, e1),
  h: {El.Eval.step.rwt(e, P, f, se, ve) == Some{u} : Maybe<Bk.Term>}
) -> BC.StepSim(ds, fuel, Bk.Term.Rwt{e, P, f}, u):
  match se ve:
    case Some{+e1} _:
      BC.lift_step_sim(ds, fuel, BP.BP.Ctx.rwt_e{P, f}, Unit{}, Unit{}, e, e1, u,
        BP.BP.some1_inj(Bk.Term, Bk.Term.Rwt{e1, P, f}, u, h), ihe(e1, hse))
    case None{} True{}:
      BP.BP.dup_eq(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), e, False{}), True{},
        BC.vals_ds_to_opt(fuel, ds, e, False{}, hve),
        BC.StepSim(ds, fuel, Bk.Term.Rwt{e, P, f}, u))(
        hve1 => hve2 =>
          Tuple{u, Tuple{0n, Tuple{
            (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(Opt.Opt.book_safe(fuel, ds), e), None{}, BP.BP.val_no_step(Opt.Opt.book_safe(fuel, ds), e)(hve1)) :
              {El.Eval.step.rwt(e, P, f, _, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), e, False{})) == Some{u} : Maybe<Bk.Term>};
              %Equal.sym(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), e, False{}), True{}, hve2) :
                {El.Eval.step.rwt(e, P, f, None{}, _) == Some{u} : Maybe<Bk.Term>};
              h),
            {==}}}})
    case None{} False{}:
      Empty.absurd(BC.StepSim(ds, fuel, Bk.Term.Rwt{e, P, f}, u), (%h : OPr.SP.is_none_1(_); Unit{}))

def BC.step_ds.min(
  +ds: List<&2, Bk.Def>, +fuel: U32, +a: Bk.Term, +b: Bk.Term, +u: Bk.Term,
  sa: Maybe<Bk.Term>, va: Bool, sb: Maybe<Bk.Term>, vb: Bool,
  hsa: {El.Eval.step(ds, a) == sa : Maybe<Bk.Term>},
  hva: {El.Eval.vals(ds, a, False{}) == va : Bool},
  hsb: {El.Eval.step(ds, b) == sb : Maybe<Bk.Term>},
  hvb: {El.Eval.vals(ds, b, False{}) == vb : Bool},
  iha: @+a1: Bk.Term -> {El.Eval.step(ds, a) == Some{a1} : Maybe<Bk.Term>} -> BC.StepSim(ds, fuel, a, a1),
  ihb: @+b1: Bk.Term -> {El.Eval.step(ds, b) == Some{b1} : Maybe<Bk.Term>} -> BC.StepSim(ds, fuel, b, b1),
  h: {El.Eval.step.min(a, b, sa, va, sb, vb, El.Eval.meet(a, b)) == Some{u} : Maybe<Bk.Term>}
) -> BC.StepSim(ds, fuel, Bk.Term.Min{a, b}, u):
  match sa va sb vb:
    case Some{+a1} _ _ _:
      BC.lift_step_sim(ds, fuel, BP.BP.Ctx.min_a{b}, Unit{}, Unit{}, a, a1, u,
        BP.BP.some1_inj(Bk.Term, Bk.Term.Min{a1, b}, u, h), iha(a1, hsa))
    case None{} False{} _ _:
      Empty.absurd(BC.StepSim(ds, fuel, Bk.Term.Min{a, b}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case None{} True{} Some{+b1} _:
      BP.BP.dup_eq(Bool, El.Eval.vals(ds, a, False{}), True{}, hva, BC.StepSim(ds, fuel, Bk.Term.Min{a, b}, u))(
        hva1 => hva2 =>
          BP.BP.dup_eq(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), a, False{}), True{},
            BC.vals_ds_to_opt(fuel, ds, a, False{}, hva2),
            BC.StepSim(ds, fuel, Bk.Term.Min{a, b}, u))(
            hva_opt1 => hva_opt2 =>
              BC.lift_step_sim(ds, fuel, BP.BP.Ctx.min_b{a},
                Tuple{BP.BP.val_no_step(Opt.Opt.book_safe(fuel, ds), a)(hva_opt1), hva_opt2},
                Tuple{hsa, hva1},
                b, b1, u,
                BP.BP.some1_inj(Bk.Term, Bk.Term.Min{a, b1}, u, h), ihb(b1, hsb))))
    case None{} True{} None{} True{}:
      BP.BP.dup_eq(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), a, False{}), True{},
        BC.vals_ds_to_opt(fuel, ds, a, False{}, hva),
        BC.StepSim(ds, fuel, Bk.Term.Min{a, b}, u))(
        hva1 => hva2 =>
          BP.BP.dup_eq(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), b, False{}), True{},
            BC.vals_ds_to_opt(fuel, ds, b, False{}, hvb),
            BC.StepSim(ds, fuel, Bk.Term.Min{a, b}, u))(
            hvb1 => hvb2 =>
              Tuple{u, Tuple{0n, Tuple{
                (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(Opt.Opt.book_safe(fuel, ds), a), None{}, BP.BP.val_no_step(Opt.Opt.book_safe(fuel, ds), a)(hva1)) :
                  {El.Eval.step.min(a, b, _, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), a, False{}), El.Eval.step(Opt.Opt.book_safe(fuel, ds), b), El.Eval.vals(Opt.Opt.book_safe(fuel, ds), b, False{}), El.Eval.meet(a, b)) == Some{u} : Maybe<Bk.Term>};
                  %Equal.sym(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), a, False{}), True{}, hva2) :
                    {El.Eval.step.min(a, b, None{}, _, El.Eval.step(Opt.Opt.book_safe(fuel, ds), b), El.Eval.vals(Opt.Opt.book_safe(fuel, ds), b, False{}), El.Eval.meet(a, b)) == Some{u} : Maybe<Bk.Term>};
                  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(Opt.Opt.book_safe(fuel, ds), b), None{}, BP.BP.val_no_step(Opt.Opt.book_safe(fuel, ds), b)(hvb1)) :
                    {El.Eval.step.min(a, b, None{}, True{}, _, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), b, False{}), El.Eval.meet(a, b)) == Some{u} : Maybe<Bk.Term>};
                  %Equal.sym(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), b, False{}), True{}, hvb2) :
                    {El.Eval.step.min(a, b, None{}, True{}, None{}, _, El.Eval.meet(a, b)) == Some{u} : Maybe<Bk.Term>};
                  h),
                {==}}}}))
    case None{} True{} None{} False{}:
      Empty.absurd(BC.StepSim(ds, fuel, Bk.Term.Min{a, b}, u), (%h : OPr.SP.is_none_1(_); Unit{}))

# THEOREM 1: Reverse single-step simulation from ds to Opt.book_safe(fuel, ds)
def BC.step_ds_sim(+ds: List<&2, Bk.Def>, +fuel: U32, t: Bk.Term, +u: Bk.Term) ->
  {El.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>} ->
  Sigma<Bk.Term, u2 => Sigma<Nat, m =>
    Sigma<{El.Eval.step(Opt.Opt.book_safe(fuel, ds), t) == Some{u2} : Maybe<Bk.Term>},
      _ => {El.Eval.steps(m, ds, u) == Some{u2} : Maybe<Bk.Term>}>>>:
  match t:
    case Bk.Term.Ann{x, _}:
      h => Tuple{u, Tuple{0n, Tuple{h, {==}}}}
    case Bk.Term.Ref{+k}:
      h => BC.call_to_step_sim(ds, fuel, Bk.Term.Ref{k}, u, +u2 => hc => hc,
        BC.call_ds_sim(ds, fuel, Bk.Term.Ref{k}, u, h))
    case Bk.Term.App{+q, +f, +x}:
      h => BC.step_ds.app(ds, fuel, q, f, x, u,
        El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q),
        El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}),
        {==}, {==}, {==}, {==}, {==},
        +f1 => hf => BC.step_ds_sim(ds, fuel, f, f1)(hf),
        +x1 => hx => BC.step_ds_sim(ds, fuel, x, x1)(hx),
        h)
    case Bk.Term.Let{+q, +v, +f}:
      h => BC.step_ds.let(ds, fuel, q, v, f, u,
        El.Quan.live(q), El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}),
        {==}, {==}, {==},
        +v1 => hv => BC.step_ds_sim(ds, fuel, v, v1)(hv),
        h)
    case Bk.Term.Tup{+q, +a, +b}:
      h => BC.step_ds.tup(ds, fuel, q, a, b, u,
        El.Quan.live(q), El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b),
        {==}, {==}, {==}, {==},
        +a1 => ha => BC.step_ds_sim(ds, fuel, a, a1)(ha),
        +b1 => hb => BC.step_ds_sim(ds, fuel, b, b1)(hb),
        h)
    case Bk.Term.Rwt{+e, +P, +f}:
      h => BC.step_ds.rwt(ds, fuel, e, P, f, u,
        El.Eval.step(ds, e), El.Eval.vals(ds, e, False{}),
        {==}, {==},
        +e1 => he => BC.step_ds_sim(ds, fuel, e, e1)(he),
        h)
    case Bk.Term.Min{+a, +b}:
      h => BC.step_ds.min(ds, fuel, a, b, u,
        El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}),
        El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}),
        {==}, {==}, {==}, {==},
        +a1 => ha => BC.step_ds_sim(ds, fuel, a, a1)(ha),
        +b1 => hb => BC.step_ds_sim(ds, fuel, b, b1)(hb),
        h)
    case Bk.Term.Var{i}: h => Empty.absurd(BC.StepSim(ds, fuel, Bk.Term.Var{i}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Typ{q}: h => Empty.absurd(BC.StepSim(ds, fuel, Bk.Term.Typ{q}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.All{q, A, B}: h => Empty.absurd(BC.StepSim(ds, fuel, Bk.Term.All{q, A, B}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Lam{q, f}: h => Empty.absurd(BC.StepSim(ds, fuel, Bk.Term.Lam{q, f}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Sig{q, A, B}: h => Empty.absurd(BC.StepSim(ds, fuel, Bk.Term.Sig{q, A, B}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Prj{g}: h => Empty.absurd(BC.StepSim(ds, fuel, Bk.Term.Prj{g}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Enu{ks}: h => Empty.absurd(BC.StepSim(ds, fuel, Bk.Term.Enu{ks}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Lab{k}: h => Empty.absurd(BC.StepSim(ds, fuel, Bk.Term.Lab{k}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Mat{k, g, mm}: h => Empty.absurd(BC.StepSim(ds, fuel, Bk.Term.Mat{k, g, mm}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Efq{}: h => Empty.absurd(BC.StepSim(ds, fuel, Bk.Term.Efq{}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Eql{a, b, T}: h => Empty.absurd(BC.StepSim(ds, fuel, Bk.Term.Eql{a, b, T}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Rfl{}: h => Empty.absurd(BC.StepSim(ds, fuel, Bk.Term.Rfl{}, u), (%h : OPr.SP.is_none_1(_); Unit{}))

# 2. Deterministic-Skip Lemma
# ---------------------------

def BC.steps_skip.succ(
  +kp: Nat, +np: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, +v: Bk.Term,
  st: Maybe<Bk.Term>, hst: {El.Eval.step(ds, t) == st : Maybe<Bk.Term>},
  ih: @+t1: Bk.Term ->
    {El.Eval.vals(ds, v, False{}) == True{} : Bool} ->
    {El.Eval.steps(np, ds, t1) == Some{v} : Maybe<Bk.Term>} ->
    {El.Eval.steps(kp, ds, t1) == Some{u} : Maybe<Bk.Term>} ->
    Sigma<{Nat.is_le(kp, np) == True{} : Bool},
      _ => {El.Eval.steps(Nat.sub(np, kp), ds, u) == Some{v} : Maybe<Bk.Term>}>
) ->
  {El.Eval.vals(ds, v, False{}) == True{} : Bool} ->
  {El.Eval.run(np, ds, El.Eval.step(ds, t)) == Some{v} : Maybe<Bk.Term>} ->
  {El.Eval.run(kp, ds, El.Eval.step(ds, t)) == Some{u} : Maybe<Bk.Term>} ->
  Sigma<{Nat.is_le(kp, np) == True{} : Bool},
    _ => {El.Eval.steps(Nat.sub(np, kp), ds, u) == Some{v} : Maybe<Bk.Term>}>:
  match st:
    case None{}:
      _ => hn => _ =>
        Empty.absurd(
          Sigma<{Nat.is_le(kp, np) == True{} : Bool},
            _ => {El.Eval.steps(Nat.sub(np, kp), ds, u) == Some{v} : Maybe<Bk.Term>}>,
          (%BP.BP.run_none(np, ds, v,
            Equal.trans(Maybe<Bk.Term>, El.Eval.run(np, ds, None{}), El.Eval.run(np, ds, El.Eval.step(ds, t)), Some{v},
              Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(np, ds, r), None{}, El.Eval.step(ds, t),
                Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), None{}, hst)), hn)) : OPr.SP.is_none_1(_); Unit{}))
    case Some{+t1}:
      hval => hn => hk =>
        BP.BP.dup_eq(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{t1}, hst,
          Sigma<{Nat.is_le(kp, np) == True{} : Bool},
            _ => {El.Eval.steps(Nat.sub(np, kp), ds, u) == Some{v} : Maybe<Bk.Term>}>)(
          hst1 => hst2 =>
            ih(t1, hval,
              Equal.trans(Maybe<Bk.Term>, El.Eval.run(np, ds, Some{t1}), El.Eval.run(np, ds, El.Eval.step(ds, t)), Some{v},
                Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(np, ds, r), Some{t1}, El.Eval.step(ds, t),
                  Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{t1}, hst1)), hn),
              Equal.trans(Maybe<Bk.Term>, El.Eval.run(kp, ds, Some{t1}), El.Eval.run(kp, ds, El.Eval.step(ds, t)), Some{u},
                Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(kp, ds, r), Some{t1}, El.Eval.step(ds, t),
                  Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{t1}, hst2)), hk)))

# THEOREM 2: Deterministic skip for Eval.steps to a value v
def BC.steps_skip(
  k: Nat, n: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, +v: Bk.Term
) ->
  {El.Eval.vals(ds, v, False{}) == True{} : Bool} ->
  {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>} ->
  {El.Eval.steps(k, ds, t) == Some{u} : Maybe<Bk.Term>} ->
  Sigma<{Nat.is_le(k, n) == True{} : Bool},
    _ => {El.Eval.steps(Nat.sub(n, k), ds, u) == Some{v} : Maybe<Bk.Term>}>:
  match k n:
    case 0n +n0:
      _ => hn => hk =>
        +eq_tu = BP.BP.some1_inj(Bk.Term, t, u, hk)
        Tuple{IncP.Fuel.nat_le_0(n0),
          (%Equal.sym(Nat, Nat.sub(n0, 0n), n0, BC.sub_zero(n0)) :
            {El.Eval.steps(_, ds, u) == Some{v} : Maybe<Bk.Term>};
            %eq_tu : {El.Eval.steps(n0, ds, _) == Some{v} : Maybe<Bk.Term>};
            hn)}
    case 1n+(+kp) 0n:
      hval => hn => hk =>
        +eq_tv = BP.BP.some1_inj(Bk.Term, t, v, hn)
        +hst_none =
          Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, t), El.Eval.step(ds, v), None{},
            Equal.cong(Bk.Term, Maybe<Bk.Term>, w => El.Eval.step(ds, w), t, v, eq_tv),
            BP.BP.val_no_step(ds, v)(hval))
        Empty.absurd(
          Sigma<{Nat.is_le(1n+kp, 0n) == True{} : Bool},
            _ => {El.Eval.steps(Nat.sub(0n, 1n+kp), ds, u) == Some{v} : Maybe<Bk.Term>}>,
          (%BP.BP.run_none(kp, ds, u,
            Equal.trans(Maybe<Bk.Term>, El.Eval.run(kp, ds, None{}), El.Eval.run(kp, ds, El.Eval.step(ds, t)), Some{u},
              Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(kp, ds, r), None{}, El.Eval.step(ds, t),
                Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), None{}, hst_none)), hk)) : OPr.SP.is_none_1(_); Unit{}))
    case 1n+(+kp) 1n+(+np):
      BC.steps_skip.succ(kp, np, ds, t, u, v, El.Eval.step(ds, t), {==},
        +t1 => hval1 => hn1 => hk1 => BC.steps_skip(kp, np, ds, t1, u, v)(hval1, hn1, hk1))

# 3. Strong-Induction Completeness (ds -> Opt.book_safe(fuel, ds) in k <= n steps)
# --------------------------------------------------------------------------------

def BC.complete.after_ih(
  +np: Nat, +m: Nat, +ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term, +u2: Bk.Term, +v: Bk.Term,
  hstep_opt: {El.Eval.step(Opt.Opt.book_safe(fuel, ds), t) == Some{u2} : Maybe<Bk.Term>},
  res: Sigma<Nat, k => Sigma<{Nat.is_le(k, Nat.sub(np, m)) == True{} : Bool},
    _ => {El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), u2) == Some{v} : Maybe<Bk.Term>}>>
) -> Sigma<Nat, k => Sigma<{Nat.is_le(k, 1n+np) == True{} : Bool},
  _ => {El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t) == Some{v} : Maybe<Bk.Term>}>>:
  match res:
    case Tuple{+k1, Tuple{hk1_le, hk1_steps}}:
      Tuple{1n+k1, Tuple{
        BC.nat_le_trans(k1, Nat.sub(np, m), np)(hk1_le, BC.sub_le(np, m)),
        (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(Opt.Opt.book_safe(fuel, ds), t), Some{u2}, hstep_opt) :
          {El.Eval.run(k1, Opt.Opt.book_safe(fuel, ds), _) == Some{v} : Maybe<Bk.Term>};
          hk1_steps)}}

def BC.complete.after_skip(
  +bp: Nat, +np: Nat, +m: Nat, +ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term, +u2: Bk.Term, +v: Bk.Term,
  hle: {Nat.is_le(np, bp) == True{} : Bool},
  hval: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  hstep_opt: {El.Eval.step(Opt.Opt.book_safe(fuel, ds), t) == Some{u2} : Maybe<Bk.Term>},
  sk: Sigma<{Nat.is_le(m, np) == True{} : Bool},
    _ => {El.Eval.steps(Nat.sub(np, m), ds, u2) == Some{v} : Maybe<Bk.Term>}>,
  ih: @+n2: Nat -> @+t2: Bk.Term ->
    {Nat.is_le(n2, bp) == True{} : Bool} ->
    {El.Eval.vals(ds, v, False{}) == True{} : Bool} ->
    {El.Eval.steps(n2, ds, t2) == Some{v} : Maybe<Bk.Term>} ->
    Sigma<Nat, k => Sigma<{Nat.is_le(k, n2) == True{} : Bool},
      _ => {El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t2) == Some{v} : Maybe<Bk.Term>}>>
) -> Sigma<Nat, k => Sigma<{Nat.is_le(k, 1n+np) == True{} : Bool},
  _ => {El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t) == Some{v} : Maybe<Bk.Term>}>>:
  match sk:
    case Tuple{_, hrem}:
      +h_sub_le_bp = BC.nat_le_trans(Nat.sub(np, m), np, bp)(BC.sub_le(np, m), hle)
      BC.complete.after_ih(np, m, ds, fuel, t, u2, v, hstep_opt,
        ih(Nat.sub(np, m), u2, h_sub_le_bp, hval, hrem))

def BC.complete.unpack(
  +bp: Nat, +np: Nat, +ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term, +u: Bk.Term, +v: Bk.Term,
  hle: {Nat.is_le(np, bp) == True{} : Bool},
  hval: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  hnp: {El.Eval.steps(np, ds, u) == Some{v} : Maybe<Bk.Term>},
  sim: BC.StepSim(ds, fuel, t, u),
  ih: @+n2: Nat -> @+t2: Bk.Term ->
    {Nat.is_le(n2, bp) == True{} : Bool} ->
    {El.Eval.vals(ds, v, False{}) == True{} : Bool} ->
    {El.Eval.steps(n2, ds, t2) == Some{v} : Maybe<Bk.Term>} ->
    Sigma<Nat, k => Sigma<{Nat.is_le(k, n2) == True{} : Bool},
      _ => {El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t2) == Some{v} : Maybe<Bk.Term>}>>
) -> Sigma<Nat, k => Sigma<{Nat.is_le(k, 1n+np) == True{} : Bool},
  _ => {El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t) == Some{v} : Maybe<Bk.Term>}>>:
  match sim:
    case Tuple{+u2, Tuple{+m, Tuple{hstep_opt, hm}}}:
      BP.BP.dup_eq(Bool, El.Eval.vals(ds, v, False{}), True{}, hval,
        Sigma<Nat, k => Sigma<{Nat.is_le(k, 1n+np) == True{} : Bool},
          _ => {El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t) == Some{v} : Maybe<Bk.Term>}>>)(
        hval1 => hval2 =>
          BC.complete.after_skip(bp, np, m, ds, fuel, t, u2, v, hle, hval2, hstep_opt,
            BC.steps_skip(m, np, ds, u, u2, v)(hval1, hnp, hm), ih))

def BC.complete.step(
  +bp: Nat, +np: Nat, +ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term, +v: Bk.Term,
  st: Maybe<Bk.Term>, hst: {El.Eval.step(ds, t) == st : Maybe<Bk.Term>},
  hle: {Nat.is_le(np, bp) == True{} : Bool},
  hval: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  hn: {El.Eval.run(np, ds, El.Eval.step(ds, t)) == Some{v} : Maybe<Bk.Term>},
  ih: @+n2: Nat -> @+t2: Bk.Term ->
    {Nat.is_le(n2, bp) == True{} : Bool} ->
    {El.Eval.vals(ds, v, False{}) == True{} : Bool} ->
    {El.Eval.steps(n2, ds, t2) == Some{v} : Maybe<Bk.Term>} ->
    Sigma<Nat, k => Sigma<{Nat.is_le(k, n2) == True{} : Bool},
      _ => {El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t2) == Some{v} : Maybe<Bk.Term>}>>
) -> Sigma<Nat, k => Sigma<{Nat.is_le(k, 1n+np) == True{} : Bool},
  _ => {El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t) == Some{v} : Maybe<Bk.Term>}>>:
  match st:
    case None{}:
      Empty.absurd(
        Sigma<Nat, k => Sigma<{Nat.is_le(k, 1n+np) == True{} : Bool},
          _ => {El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t) == Some{v} : Maybe<Bk.Term>}>>,
        (%BP.BP.run_none(np, ds, v,
          Equal.trans(Maybe<Bk.Term>, El.Eval.run(np, ds, None{}), El.Eval.run(np, ds, El.Eval.step(ds, t)), Some{v},
            Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(np, ds, r), None{}, El.Eval.step(ds, t),
              Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), None{}, hst)), hn)) : OPr.SP.is_none_1(_); Unit{}))
    case Some{+u}:
      BP.BP.dup_eq(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, hst,
        Sigma<Nat, k => Sigma<{Nat.is_le(k, 1n+np) == True{} : Bool},
          _ => {El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t) == Some{v} : Maybe<Bk.Term>}>>)(
        hst1 => hst2 =>
          BC.complete.unpack(bp, np, ds, fuel, t, u, v, hle, hval,
            Equal.trans(Maybe<Bk.Term>, El.Eval.run(np, ds, Some{u}), El.Eval.run(np, ds, El.Eval.step(ds, t)), Some{v},
              Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(np, ds, r), Some{u}, El.Eval.step(ds, t),
                Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, hst1)), hn),
            BC.step_ds_sim(ds, fuel, t, u)(hst2),
            ih))

def BC.book_safe_complete.go(
  bound: Nat, n: Nat, +ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term, +v: Bk.Term
) ->
  {Nat.is_le(n, bound) == True{} : Bool} ->
  {El.Eval.vals(ds, v, False{}) == True{} : Bool} ->
  {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>} ->
  Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool},
    _ => {El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t) == Some{v} : Maybe<Bk.Term>}>>:
  match bound n:
    case 0n 0n:
      _ => _ => hn => Tuple{0n, Tuple{{==}, hn}}
    case 0n 1n+np:
      hle => _ => _ =>
        Empty.absurd(
          Sigma<Nat, k => Sigma<{Nat.is_le(k, 1n+np) == True{} : Bool},
            _ => {El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t) == Some{v} : Maybe<Bk.Term>}>>,
          BP.BP.false_ne_true(hle))
    case 1n+_ 0n:
      _ => _ => hn => Tuple{0n, Tuple{{==}, hn}}
    case 1n+(+bp) 1n+(+np):
      hle => hval => hn =>
        BC.complete.step(bp, np, ds, fuel, t, v, El.Eval.step(ds, t), {==}, hle, hval, hn,
          +n2 => +t2 => hle2 => hval2 => hn2 => BC.book_safe_complete.go(bp, n2, ds, fuel, t2, v)(hle2, hval2, hn2))

# THEOREM 3: Whole-book Opt.book_safe(fuel, ds) completeness with k <= n steps
def BC.book_safe_complete(
  +ds: List<&2, Bk.Def>, +fuel: U32, +n: Nat, +t: Bk.Term, +v: Bk.Term
) ->
  {El.Eval.vals(ds, v, False{}) == True{} : Bool} ->
  {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>} ->
  Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool},
    _ => {El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t) == Some{v} : Maybe<Bk.Term>}>>:
  hval => hn =>
    BC.book_safe_complete.go(n, n, ds, fuel, t, v)(IncP.Fuel.nat_le_refl(n), hval, hn)

# 4. Top-Level Program.result Completeness Corollary
# --------------------------------------------------

def BC.result_complete.pack(
  +ds: List<&2, Bk.Def>, +fuel: U32, +n: Nat, +t: Bk.Term, +v: Bk.Term, +o: List<&2, Word(8n)>,
  hval: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  hres: {Pg.Program.unbytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  sub: Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool},
    _ => {El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t) == Some{v} : Maybe<Bk.Term>}>>
) -> Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool},
  _ => {Pg.Program.result(Opt.Opt.book_safe(fuel, ds), El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>:
  match sub:
    case Tuple{+k, Tuple{hle, hk}}:
      Tuple{k, Tuple{hle,
        (%Equal.sym(Maybe<Bk.Term>, El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t), Some{v}, hk) :
          {Pg.Program.result(Opt.Opt.book_safe(fuel, ds), _) == Some{o} : Maybe<&2, List<&2, Word(8n)>>};
          %Equal.sym(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), v, False{}), True{}, BC.vals_ds_to_opt(fuel, ds, v, False{}, hval)) :
            {Pg.Program.result.if(_, v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>};
          hres)}}

def BC.result_complete.val(
  +ds: List<&2, Bk.Def>, +fuel: U32, +n: Nat, +t: Bk.Term, +v: Bk.Term, +o: List<&2, Word(8n)>,
  b: Bool, hb: {El.Eval.vals(ds, v, False{}) == b : Bool},
  hr: {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>},
  hres: {Pg.Program.result.if(b, v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
) -> Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool},
  _ => {Pg.Program.result(Opt.Opt.book_safe(fuel, ds), El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>:
  match b:
    case False{}:
      Empty.absurd(
        Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool},
          _ => {Pg.Program.result(Opt.Opt.book_safe(fuel, ds), El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>,
        (%hres : BP.BP.is_none_2(_); Unit{}))
    case True{}:
      BP.BP.dup_eq(Bool, El.Eval.vals(ds, v, False{}), True{}, hb,
        Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool},
          _ => {Pg.Program.result(Opt.Opt.book_safe(fuel, ds), El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>)(
        hb1 => hb2 =>
          BC.result_complete.pack(ds, fuel, n, t, v, o, hb1, hres,
            BC.book_safe_complete(ds, fuel, n, t, v)(hb2, hr)))

def BC.result_complete.of(
  +ds: List<&2, Bk.Def>, +fuel: U32, +n: Nat, +t: Bk.Term, +o: List<&2, Word(8n)>,
  r: Maybe<Bk.Term>, hr: {El.Eval.steps(n, ds, t) == r : Maybe<Bk.Term>},
  hres: {Pg.Program.result(ds, r) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
) -> Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool},
  _ => {Pg.Program.result(Opt.Opt.book_safe(fuel, ds), El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>:
  match r:
    case None{}:
      Empty.absurd(
        Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool},
          _ => {Pg.Program.result(Opt.Opt.book_safe(fuel, ds), El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>,
        (%hres : BP.BP.is_none_2(_); Unit{}))
    case Some{+v}:
      BC.result_complete.val(ds, fuel, n, t, v, o, El.Eval.vals(ds, v, False{}), {==}, hr, hres)

# THEOREM 4: Whole-book Opt.book_safe(fuel, ds) preserves Program.result completeness
# with at most as many Eval steps (k <= n) for EVERY book ds, input i, and fuel!
def BC.book_safe_result_complete(
  +ds: List<&2, Bk.Def>, +fuel: U32, +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>,
  hres: {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
) -> Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool},
  _ => {Pg.Program.result(Opt.Opt.book_safe(fuel, ds), El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>:
  BC.result_complete.of(ds, fuel, n, Pg.Program.start(i), o,
    El.Eval.steps(n, ds, Pg.Program.start(i)), {==}, hres)
