import Base
import ../../../Book/impl.bend as Bk
import ../../spec.bend as S
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ../search.bend as F
import ./proposer.bend as Ops
import ./edit_law.bend as El
import ../solver.bend as V
import ../../../Shared/proofs/bools.bend as Bo
import ./ctx.bend as Ctx

# Law.Edit
# ========

# the part of no names is closed
def none_within(ds: Ctx.Defs()) -> Bo.True(Sl.Defs.within(S.Defs.keep(ds, Nil{}), Nil{})):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, _, _, _}, r}:
      none_within(r)

# with no core that stays, no part of the book is kept
def none_part(i: S.Instance) -> Sp.Stay.Part<V.Stay.none{}, i>:
  Sp.Stay.Part{Nil{}, none_within(Sp.Stay.book(i)), Unit{}, Unit{}}

def edited(~K: Type, ~edit: K -> Sl.Change -> Ctx.Defs() -> K, kept: F.Kept<K>, +i: S.Instance, +change: Sl.Change, r: Sp.Kept.Represents(K, kept, i)) -> Sp.Kept.Represents(K, F.Solver.edit(~K, ~edit, kept, change), Sl.Instance.change(i, change)):
  match kept r:
    case F.Kept{c, held, _} Tuple{r, _}:
      Tuple{El.edited(c, i, change, r), none_part(Sl.Instance.change(i, change))}

def law_edit(~X: Type, ~ops: Ops.Proposer<X>) -> Sl.Law.Edit(Ops.solver(~X, ~ops), c => change => F.Solver.edit(~X, ~Ops.edit(X, ops), c, change)):
  c => +i => +change => r => edited(~X, ~Ops.edit(X, ops), c, i, change, r)
