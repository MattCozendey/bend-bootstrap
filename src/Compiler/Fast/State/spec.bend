import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ./impl.bend as S

# Every snapshot, including any sequence of edits, resolves names as Eval does.
law get_as_book:
  for +s: S.State
  for +key: List<&2, Word(8n)>
  {S.State.get(s, key) == El.Book.get(S.State.book(s), key) : Maybe<Bk.Def>}

# The ordered Book after an edit. At the first hit retain the original suffix.
def Book.select(hit: Bool, yes: List<&2, Bk.Def>, no: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match hit:
    case True{}:
      yes
    case False{}:
      no

def Book.patch(ds: List<&2, Bk.Def>, +key: List<&2, Word(8n)>, +items: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, T, v, o}, +rest}:
      Book.select(Sd.Name.is_eq(k, key), List.append(&2, Bk.Def, items, rest),
        Con{Bk.Def{k, T, v, o}, Book.patch(rest, key, items)})

def Book.apply(ds: List<&2, Bk.Def>, edit: S.Edit) -> List<&2, Bk.Def>:
  match edit:
    case S.Edit.insert{d}:
      Con{d, ds}
    case S.Edit.replace{Bk.Def{+k, T, v, o}}:
      Book.patch(ds, k, [Bk.Def{k, T, v, o}])
    case S.Edit.delete{key}:
      Book.patch(ds, key, [])

# Preserve every definition and its position except the binding the edit targets.
law apply_as_book:
  for +s: S.State
  for +edit: S.Edit
  {S.State.book(S.State.apply(s, edit)) == Book.apply(S.State.book(s), edit) : List<&2, Bk.Def>}
