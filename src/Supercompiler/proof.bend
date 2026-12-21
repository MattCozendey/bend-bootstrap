import Base
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as El
import ../Program/impl.bend as Pg
import ../Incremental/proof.bend as IncP
import ./Rules/impl.bend as Rl
import ./Rules/spec.bend as RSp
import ./Rules/proof.bend as RPr
import ./impl.bend as Opt

# Internal Tier-0 Supercompiler Proofs + Eval composition lemmas
# ==============================================================

def SP.drop_fuel_le(+ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term, +u: Bk.Term,
  sub: Sigma<Nat, k => Sigma<{Nat.is_le(k, U32.to_nat(fuel)) == True{} : Bool},
    _ => {El.Eval.steps(k, ds, t) == Some{u} : Maybe<Bk.Term>}>>) ->
  Sigma<Nat, k => {El.Eval.steps(k, ds, t) == Some{u} : Maybe<Bk.Term>}>:
  match sub:
    case Tuple{+k, Tuple{_, hk}}:
      Tuple{k, hk}

def SP.pick_steps(+ds: List<&2, Bk.Def>, +t: Bk.Term, +cand: Bk.Term, ok: Bool,
  sub: Sigma<Nat, k => {El.Eval.steps(k, ds, t) == Some{cand} : Maybe<Bk.Term>}>) ->
  Sigma<Nat, k => {El.Eval.steps(k, ds, t) == Some{Opt.Opt.pick_smaller(ok, t, cand)} : Maybe<Bk.Term>}>:
  match ok:
    case True{}:
      sub
    case False{}:
      Tuple{0n, {==}}

def SP.opt_reduce_guarded_is_eval_steps(+ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term) ->
  Sigma<Nat, k => {El.Eval.steps(k, ds, t) == Some{Opt.Opt.reduce_guarded(fuel, t)} : Maybe<Bk.Term>}>:
  +cand = Rl.Rule.state(Rl.Rule.reduce(fuel, t))
  SP.pick_steps(ds, t, cand, Nat.is_le(Pg.Term.size(cand), Pg.Term.size(t)),
    SP.drop_fuel_le(ds, fuel, t, cand, RPr.RP.rule_reduce_is_eval_steps(ds, fuel, t)))

def SP.pick_size(+t: Bk.Term, +cand: Bk.Term, ok: Bool, hok: {Nat.is_le(Pg.Term.size(cand), Pg.Term.size(t)) == ok : Bool}) ->
  {Nat.is_le(Pg.Term.size(Opt.Opt.pick_smaller(ok, t, cand)), Pg.Term.size(t)) == True{} : Bool}:
  match ok:
    case True{}:
      hok
    case False{}:
      IncP.Fuel.nat_le_refl(Pg.Term.size(t))

def SP.opt_reduce_guarded_size_bound(+fuel: U32, +t: Bk.Term) ->
  {Nat.is_le(Pg.Term.size(Opt.Opt.reduce_guarded(fuel, t)), Pg.Term.size(t)) == True{} : Bool}:
  +cand = Rl.Rule.state(Rl.Rule.reduce(fuel, t))
  SP.pick_size(t, cand, Nat.is_le(Pg.Term.size(cand), Pg.Term.size(t)), {==})

def SP.is_none_1(m: Maybe<Bk.Term>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{_}:
      Empty

# Eval.run additivity: k1 steps from r to Some{u}, then k2 steps from u to v,
# equals k1 + k2 steps from r to v.
def SP.eval_run_add(k1: Nat, +k2: Nat, +ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>, +u: Bk.Term, -v: Maybe<Bk.Term>) ->
  {El.Eval.run(k1, ds, r) == Some{u} : Maybe<Bk.Term>} ->
  {El.Eval.run(k2, ds, Some{u}) == v : Maybe<Bk.Term>} ->
  {El.Eval.run(Nat.add(k1, k2), ds, r) == v : Maybe<Bk.Term>}:
  match k1 r:
    case 0n r0:
      h1 => h2 =>
        %Equal.sym(Maybe<Bk.Term>, r0, Some{u}, h1) : {El.Eval.run(k2, ds, _) == v : Maybe<Bk.Term>}
        h2
    case 1n+m None{}:
      h1 => _ => Empty.absurd({El.Eval.run(1n+Nat.add(m, k2), ds, None{}) == v : Maybe<Bk.Term>},
        (%h1 : SP.is_none_1(_); Unit{}))
    case 1n+m Some{t}:
      h1 => h2 => SP.eval_run_add(m, k2, ds, El.Eval.step(ds, t), u, v)(h1, h2)

# Soundness composition: any Eval outcome reached from Opt.reduce_guarded(fuel, t)
# is reached from t in exact Eval.steps (k1 + k2).
def SP.opt_reduce_guarded_sound_unpack(
  +ds: List<&2, Bk.Def>,
  +t: Bk.Term,
  +u: Bk.Term,
  +k2: Nat,
  -v: Maybe<Bk.Term>,
  h2: {El.Eval.steps(k2, ds, u) == v : Maybe<Bk.Term>},
  h1: Sigma<Nat, k1 => {El.Eval.steps(k1, ds, t) == Some{u} : Maybe<Bk.Term>}>
) -> Sigma<Nat, k => {El.Eval.steps(k, ds, t) == v : Maybe<Bk.Term>}>:
  match h1:
    case Tuple{+k1, eq1}:
      Tuple{Nat.add(k1, k2), SP.eval_run_add(k1, k2, ds, Some{t}, u, v)(eq1, h2)}

def SP.opt_reduce_guarded_sound(
  +ds: List<&2, Bk.Def>,
  +fuel: U32,
  +t: Bk.Term,
  +k2: Nat,
  -v: Maybe<Bk.Term>,
  h2: {El.Eval.steps(k2, ds, Opt.Opt.reduce_guarded(fuel, t)) == v : Maybe<Bk.Term>}
) -> Sigma<Nat, k => {El.Eval.steps(k, ds, t) == v : Maybe<Bk.Term>}>:
  SP.opt_reduce_guarded_sound_unpack(ds, t, Opt.Opt.reduce_guarded(fuel, t), k2, v, h2,
    SP.opt_reduce_guarded_is_eval_steps(ds, fuel, t))

def SP.opt_reduce_leaf_if_steps(
  +ds: List<&2, Bk.Def>,
  +fuel: U32,
  +t: Bk.Term,
  plain: Bool
) -> Sigma<Nat, k => {El.Eval.steps(k, ds, t) == Some{Opt.Opt.reduce_leaf.if(plain, fuel, t)} : Maybe<Bk.Term>}>:
  match plain:
    case False{}:
      Tuple{0n, {==}}
    case True{}:
      +cand = Opt.Opt.reduce_guarded(fuel, t)
      SP.pick_steps(ds, t, cand, Opt.Opt.is_plain_leaf(cand),
        SP.opt_reduce_guarded_is_eval_steps(ds, fuel, t))

# Opt.reduce_leaf preserves both Eval.steps and plain-leaf classification
def SP.opt_reduce_leaf_is_eval_steps(
  +ds: List<&2, Bk.Def>,
  +fuel: U32,
  +t: Bk.Term
) -> Sigma<Nat, k => {El.Eval.steps(k, ds, t) == Some{Opt.Opt.reduce_leaf(fuel, t)} : Maybe<Bk.Term>}>:
  SP.opt_reduce_leaf_if_steps(ds, fuel, t, Opt.Opt.is_plain_leaf(t))
