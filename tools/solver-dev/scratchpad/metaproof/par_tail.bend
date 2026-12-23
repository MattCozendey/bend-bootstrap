# each term of e steps to itself
def Steps.refl(-ds: List<&2, Bk.Def>, e: List<&2, Bk.Term>) -> Steps<ds, e, e>:
  match e:
    case Nil{}:
      Steps.nil{{==}, {==}}
    case Con{+x, +r}:
      Steps.con{x, x, r, r, Step.of(ds, x, x, P.refl(ds, x)), Steps.refl(ds, r), {==}, {==}}

def Steps.one(-ds: List<&2, Bk.Def>, +v: Bk.Term, +v2: Bk.Term, pv: Th.Par<ds, v, v2>) -> Steps<ds, Con{v, Nil{}}, Con{v2, Nil{}}>:
  Steps.con{v, v2, Nil{}, Nil{}, Step.of(ds, v, v2, pv), Steps.nil{{==}, {==}}, {==}, {==}}

# a step of two bodies and a step of two values is a step of the instances (Lean: par_inst)
def par_inst(+ds: List<&2, Bk.Def>, -f: Bk.Term, -f2: Bk.Term, +v: Bk.Term, +v2: Bk.Term, pf: Th.Par<ds, f, f2>, pv: Th.Par<ds, v, v2>) -> Th.Par<ds, Ev.Term.inst(f, v), Ev.Term.inst(f2, v2)>:
  par_subst(ds, f, f2, pf, Con{v, Nil{}}, Con{v2, Nil{}}, Steps.one(ds, v, v2, pv), 0n)

# Runs of steps
# -------------

# a run of steps of two terms is a run of steps of their shifts
def pars_shift(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, ps: Th.Pars<ds, t, u>, +d: Nat, +c: Nat) -> Th.Pars<ds, Ev.Term.shift(t, d, c), Ev.Term.shift(u, d, c)>:
  match ps:
    case Th.Pars.refl{e}:
      Th.Pars.refl{Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, u, e)}
    case Th.Pars.step{+m, p, rest}:
      Th.Pars.step{Ev.Term.shift(m, d, c), par_shift(ds, t, m, p, d, c), pars_shift(ds, m, u, rest, d, c)}

# a run of steps of two terms is a run of steps of their substitutions (Lean: conv_sub's use of
# pars_map and par_sub)
def pars_subst(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, ps: Th.Pars<ds, t, u>, +e: List<&2, Bk.Term>, +d: Nat) -> Th.Pars<ds, Ev.Term.subst(t, e, d), Ev.Term.subst(u, e, d)>:
  match ps:
    case Th.Pars.refl{eq}:
      Th.Pars.refl{Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, e, d), t, u, eq)}
    case Th.Pars.step{+m, p, rest}:
      Th.Pars.step{Ev.Term.subst(m, e, d), par_subst(ds, t, m, p, e, e, Steps.refl(ds, e), d), pars_subst(ds, m, u, rest, e, d)}
