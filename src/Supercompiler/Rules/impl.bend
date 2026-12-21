import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Incremental/impl.bend as Inc

# Supercompiler.Rules
# ===================
#
# Tiny proven-sound strict-CBV atomic rewrite calculus over Core terms
# (Bk.Term). Every step of Rule.step(t) is proven to equal one exact step of
# Eval.step(ds, t) for EVERY book ds (typed or untyped, stuck or looping).
#
# Rules covered:
#   - Ann elimination, Rwt Rfl elimination, Min constant folding
#   - Q0 erasure (Let Q0, App Q0 Lam Q0)
#   - Beta-value (Let val, App Lam val), known Prj on Tup, known Mat on Lab
#   - Leftmost-outermost strict evaluation-context descent
#
# Fuel-bounded reduction uses our proven resumable Inc.Fuel.advance engine.

# Conservative book-independent syntactic value predicate
def Rule.is_val(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Tup{q, a, b}:
      (Bool.not(El.Quan.live(q)) || Rule.is_val(a)) && Rule.is_val(b)
    case Bk.Term.App{_, _, _}:
      False{}
    case Bk.Term.Ref{_}:
      False{}
    case u:
      El.Term.is_former(u)

def Rule.maybe1_to_2(-A: Data, m: Maybe<A>) -> Maybe<&2, A>:
  match m:
    case None{}:
      None{}
    case Some{v}:
      Some{v}

def Rule.redex(+q: Bk.Quan, f: Bk.Term, +x: Bk.Term) -> Maybe<&2, Bk.Term>:
  match f:
    case Bk.Term.Lam{p, b}:
      Rule.maybe1_to_2(Bk.Term, El.Eval.redex.if(El.Quan.binds(p, q, x), El.Term.inst(b, x)))
    case Bk.Term.Prj{h}:
      match x:
        case Bk.Term.Tup{r, a, b}:
          Rule.maybe1_to_2(Bk.Term, El.Eval.redex.if(El.Quan.live(q), Bk.Term.App{q, Bk.Term.App{El.Quan.fld(r, q), h, a}, b}))
        case _:
          None{}
    case Bk.Term.Mat{k, h, m}:
      match x:
        case Bk.Term.Lab{+j}:
          Rule.maybe1_to_2(Bk.Term, El.Eval.redex.if(El.Quan.live(q), El.Eval.redex.pick(Sd.Name.is_eq(j, k), h, Bk.Term.App{q, m, Bk.Term.Lab{j}})))
        case _:
          None{}
    case _:
      None{}

def Rule.step.app_x(q: Bk.Quan, f: Bk.Term, x: Bk.Term, sx: Maybe<&2, Bk.Term>, vx: Bool) -> Maybe<&2, Bk.Term>:
  match sx:
    case Some{x2}:
      Some{Bk.Term.App{q, f, x2}}
    case None{}:
      match vx:
        case True{}:
          Rule.redex(q, f, x)
        case False{}:
          None{}

def Rule.step.app_f(q: Bk.Quan, f: Bk.Term, x: Bk.Term, sf: Maybe<&2, Bk.Term>, vf: Bool, live: Bool, sx: Maybe<&2, Bk.Term>, vx: Bool) -> Maybe<&2, Bk.Term>:
  match sf:
    case Some{f2}:
      Some{Bk.Term.App{q, f2, x}}
    case None{}:
      match vf live:
        case False{} _:
          None{}
        case True{} False{}:
          Rule.redex(q, f, x)
        case True{} True{}:
          Rule.step.app_x(q, f, x, sx, vx)

def Rule.step.let_v(q: Bk.Quan, v: Bk.Term, f: Bk.Term, live: Bool, sv: Maybe<&2, Bk.Term>, vv: Bool, fits: Bool) -> Maybe<&2, Bk.Term>:
  match live:
    case False{}:
      match fits:
        case True{}:
          Some{El.Term.inst(f, v)}
        case False{}:
          None{}
    case True{}:
      match sv:
        case Some{v2}:
          Some{Bk.Term.Let{q, v2, f}}
        case None{}:
          match vv fits:
            case True{} True{}:
              Some{El.Term.inst(f, v)}
            case _ _:
              None{}

def Rule.step.tup_b(q: Bk.Quan, a: Bk.Term, sb: Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>:
  match sb:
    case Some{b2}:
      Some{Bk.Term.Tup{q, a, b2}}
    case None{}:
      None{}

def Rule.step.tup_a(q: Bk.Quan, a: Bk.Term, b: Bk.Term, live: Bool, sa: Maybe<&2, Bk.Term>, va: Bool, sb: Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>:
  match live:
    case False{}:
      Rule.step.tup_b(q, a, sb)
    case True{}:
      match sa:
        case Some{a2}:
          Some{Bk.Term.Tup{q, a2, b}}
        case None{}:
          match va:
            case True{}:
              Rule.step.tup_b(q, a, sb)
            case False{}:
              None{}

def Rule.step.rwt_e(se: Maybe<&2, Bk.Term>, ve: Bool, e: Bk.Term, P: Bk.Term, f: Bk.Term) -> Maybe<&2, Bk.Term>:
  match se ve:
    case Some{e2} _:
      Some{Bk.Term.Rwt{e2, P, f}}
    case None{} True{}:
      Rule.maybe1_to_2(Bk.Term, El.Eval.step.cast(e, f))
    case None{} False{}:
      None{}

def Rule.step.min_of(a: Bk.Term, b: Bk.Term, sa: Maybe<&2, Bk.Term>, va: Bool, sb: Maybe<&2, Bk.Term>, vb: Bool) -> Maybe<&2, Bk.Term>:
  match sa:
    case Some{a2}:
      Some{Bk.Term.Min{a2, b}}
    case None{}:
      match va:
        case False{}:
          None{}
        case True{}:
          match sb:
            case Some{b2}:
              Some{Bk.Term.Min{a, b2}}
            case None{}:
              match vb:
                case True{}:
                  Rule.maybe1_to_2(Bk.Term, El.Eval.meet(a, b))
                case False{}:
                  None{}

# One atomic strict-CBV rewrite step (book-independent, proven == Eval.step)
def Rule.step(t: Bk.Term) -> Maybe<&2, Bk.Term>:
  match t:
    case Bk.Term.Ann{x, _}:
      Some{x}
    case Bk.Term.App{+q, +f, +x}:
      Rule.step.app_f(q, f, x, Rule.step(f), Rule.is_val(f), El.Quan.live(q), Rule.step(x), Rule.is_val(x))
    case Bk.Term.Let{+q, +v, f}:
      Rule.step.let_v(q, v, f, El.Quan.live(q), Rule.step(v), Rule.is_val(v), El.Quan.fits(q, v))
    case Bk.Term.Tup{+q, +a, +b}:
      Rule.step.tup_a(q, a, b, El.Quan.live(q), Rule.step(a), Rule.is_val(a), Rule.step(b))
    case Bk.Term.Rwt{+e, P, f}:
      Rule.step.rwt_e(Rule.step(e), Rule.is_val(e), e, P, f)
    case Bk.Term.Min{+a, +b}:
      Rule.step.min_of(a, b, Rule.step(a), Rule.is_val(a), Rule.step(b), Rule.is_val(b))
    case _:
      None{}

# Fuel-bounded resumable reduction to fixpoint using proven Inc.Fuel.advance
def Rule.reduce(fuel: U32, t: Bk.Term) -> Inc.FuelResult<Bk.Term>:
  Inc.Fuel.advance(~Bk.Term, ~Rule.step, fuel, t)

def Rule.state(r: Inc.FuelResult<Bk.Term>) -> Bk.Term:
  match r:
    case Inc.FuelResult{s, _, _}:
      s
