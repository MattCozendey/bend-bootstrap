# Substitution
# ------------

# a step from each term of e to its term of e2
type Steps<-ds: List<&2, Bk.Def>, -e: List<&2, Bk.Term>, -e2: List<&2, Bk.Term>> is Data:
  Steps.nil{ee: {e == Nil{} : List<&2, Bk.Term>}, ee2: {e2 == Nil{} : List<&2, Bk.Term>}}
  Steps.con{x: Bk.Term, x2: Bk.Term, r: List<&2, Bk.Term>, r2: List<&2, Bk.Term>, px: Step<ds, x, x2>, pr: Steps<ds, r, r2>, ee: {e == Con{x, r} : List<&2, Bk.Term>}, ee2: {e2 == Con{x2, r2} : List<&2, Bk.Term>}}

def Steps.get(-ds: List<&2, Bk.Def>, -e: List<&2, Bk.Term>, -e2: List<&2, Bk.Term>, pe: Steps<ds, e, e2>, i: Nat) -> Th.Par<ds, Ev.Env.sub(e, i), Ev.Env.sub(e2, i)>:
  match pe i:
    case Steps.nil{ee, ee2} j:
      %Equal.sym(List<&2, Bk.Term>, e, Nil{}, ee) : Th.Par<ds, Ev.Env.sub(_, j), Ev.Env.sub(e2, j)>
      %Equal.sym(List<&2, Bk.Term>, e2, Nil{}, ee2) : Th.Par<ds, Ev.Env.sub(Nil{}, j), Ev.Env.sub(_, j)>
      Th.Par.var{j, {==}, {==}}
    case Steps.con{x, x2, r, r2, px, pr, ee, ee2} 0n:
      %Equal.sym(List<&2, Bk.Term>, e, Con{x, r}, ee) : Th.Par<ds, Ev.Env.sub(_, 0n), Ev.Env.sub(e2, 0n)>
      %Equal.sym(List<&2, Bk.Term>, e2, Con{x2, r2}, ee2) : Th.Par<ds, Ev.Env.sub(Con{x, r}, 0n), Ev.Env.sub(_, 0n)>
      Step.par(ds, x, x2, px)
    case Steps.con{x, x2, r, r2, px, pr, ee, ee2} 1n+j:
      %Equal.sym(List<&2, Bk.Term>, e, Con{x, r}, ee) : Th.Par<ds, Ev.Env.sub(_, 1n+j), Ev.Env.sub(e2, 1n+j)>
      %Equal.sym(List<&2, Bk.Term>, e2, Con{x2, r2}, ee2) : Th.Par<ds, Ev.Env.sub(Con{x, r}, 1n+j), Ev.Env.sub(_, 1n+j)>
      Steps.get(ds, r, r2, pr, j)

def Steps.lift.at(lt: Bool, +ds: List<&2, Bk.Def>, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, pe: Steps<ds, e, e2>, +p: Nat, +i: Nat) -> Th.Par<ds, Ev.Term.lift.at(lt, i, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, 1n+p)), 1n+p, 0n)), Ev.Term.lift.at(lt, i, Ev.Term.shift(Ev.Env.sub(e2, Nat.sub(i, 1n+p)), 1n+p, 0n))>:
  match lt:
    case True{}:
      Th.Par.var{i, {==}, {==}}
    case False{}:
      par_shift(ds, Ev.Env.sub(e, Nat.sub(i, 1n+p)), Ev.Env.sub(e2, Nat.sub(i, 1n+p)), Steps.get(ds, e, e2, pe, Nat.sub(i, 1n+p)), 1n+p, 0n)

def Steps.lift(+ds: List<&2, Bk.Def>, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, pe: Steps<ds, e, e2>, d: Nat, +i: Nat) -> Th.Par<ds, Ev.Term.lift(e, d, i), Ev.Term.lift(e2, d, i)>:
  match d:
    case 0n:
      Steps.get(ds, e, e2, pe, i)
    case 1n++p:
      Steps.lift.at(Nat.is_lt(i, 1n+p), ds, e, e2, pe, p, i)
