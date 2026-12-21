import Base
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as El
import ../Program/impl.bend as Pg
import ../Incremental/proof.bend as IncP
import ./Rules/impl.bend as Rl
import ./Rules/spec.bend as RSp
import ./Rules/proof.bend as RPr
import ./impl.bend as Opt
import ./spec.bend as Sp

# Proof of Supercompiler/spec.bend
# ================================

def SP.pick_steps(+ds: List<&2, Bk.Def>, +t: Bk.Term, +cand: Bk.Term, ok: Bool,
  sub: Sigma<Nat, k => {El.Eval.steps(k, ds, t) == Some{cand} : Maybe<Bk.Term>}>) ->
  Sigma<Nat, k => {El.Eval.steps(k, ds, t) == Some{Opt.Opt.pick_smaller(ok, t, cand)} : Maybe<Bk.Term>}>:
  match ok:
    case True{}:
      sub
    case False{}:
      Tuple{0n, {==}}

def Sp.opt_reduce_guarded_is_eval_steps(ds, fuel, t):
  +ds = ds
  +fuel = fuel
  +t = t
  +cand = Rl.Rule.state(Rl.Rule.reduce(fuel, t))
  SP.pick_steps(ds, t, cand, Nat.is_le(Pg.Term.size(cand), Pg.Term.size(t)),
    RSp.rule_reduce_is_eval_steps(ds, fuel, t))

def SP.pick_size(+t: Bk.Term, +cand: Bk.Term, ok: Bool, hok: {Nat.is_le(Pg.Term.size(cand), Pg.Term.size(t)) == ok : Bool}) ->
  {Nat.is_le(Pg.Term.size(Opt.Opt.pick_smaller(ok, t, cand)), Pg.Term.size(t)) == True{} : Bool}:
  match ok:
    case True{}:
      hok
    case False{}:
      IncP.Fuel.nat_le_refl(Pg.Term.size(t))

def Sp.opt_reduce_guarded_size_bound(fuel, t):
  +fuel = fuel
  +t = t
  +cand = Rl.Rule.state(Rl.Rule.reduce(fuel, t))
  SP.pick_size(t, cand, Nat.is_le(Pg.Term.size(cand), Pg.Term.size(t)), {==})
