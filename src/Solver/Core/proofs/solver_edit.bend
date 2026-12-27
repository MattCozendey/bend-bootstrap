import Base
import ../../../Book/impl.bend as Bk
import ../../spec.bend as S
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ../proposal.bend as Pr
import ../search.bend as F
import ./edit_law.bend as El
import ../solver.bend as V

# Law.Edit
# ========

def keep_none(ds: List<&2, Bk.Def>) -> {S.Defs.keep(ds, Nil{}) == Nil{} : List<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, _, _, _}, r}:
      keep_none(r)

# with no core that stays, no part of the book is kept
def none_part(i: S.Instance) -> Sp.Stay.Part<V.Stay.none{}, i>:
  Sp.Stay.Part{Nil{}, (%Equal.sym(List<&2, Bk.Def>, S.Defs.keep(Sp.Stay.book(i), Nil{}), Nil{}, keep_none(Sp.Stay.book(i))) : {Sl.Defs.within(_, Nil{}) == True{} : Bool}; {==}), Unit{}}

def edited(~K: Type, ~edit: K -> Sl.Change -> List<&2, Bk.Def> -> K, kept: F.Kept<K>, +i: S.Instance, +change: Sl.Change, r: Sp.Kept.Represents(K, kept, i)) -> Sp.Kept.Represents(K, F.Solver.edit(~K, ~edit, kept, change), Sl.Instance.change(i, change)):
  match kept r:
    case F.Kept{c, held, _} Tuple{r, _}:
      Tuple{El.edited(c, i, change, r), none_part(Sl.Instance.change(i, change))}

def law_edit(~K: Type, ~make: List<&2, Bk.Def> -> K, ~edit: K -> Sl.Change -> List<&2, Bk.Def> -> K, ~propose: K -> List<&2, List<&2, Word(8n)>> -> U32 -> K & List<&2, Pr.Proposal>, ~steps: U32 -> U32) -> Sl.Law.Edit(Sp.solver(~K, ~make, ~edit, ~propose, ~steps), c => change => F.Solver.edit(~K, ~edit, c, change)):
  c => +i => +change => r => edited(~K, ~edit, c, i, change, r)
