import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ./impl.bend as S
import ./spec.bend as L

def find_if(+hit: Bool, +d: Bk.Def, +rest: List<&2, Bk.Def>, +key: List<&2, Word(8n)>) ->
  {S.State.find(rest, key) == El.Book.get(rest, key) : Maybe<Bk.Def>} ->
  {S.State.find.if(hit, d, u => S.State.find(rest, key)) == El.Book.get.if(hit, d, El.Book.get(rest, key)) : Maybe<Bk.Def>}:
  match hit:
    case False{}:
      x => x
    case True{}:
      x => {==}

def find_as_book(+ds: List<&2, Bk.Def>, +key: List<&2, Word(8n)>) ->
  {S.State.find(ds, key) == El.Book.get(ds, key) : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      find_if(Sd.Name.is_eq(k, key), Bk.Def{k, T, v, o}, rest, key, find_as_book(rest, key))

def L.get_as_book(s, key):
  find_as_book(S.State.book(s), key)

def items(change: Maybe<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match change:
    case None{}:
      []
    case Some{d}:
      [d]

def edit_if(+hit: Bool, +d: Bk.Def, +rest: List<&2, Bk.Def>, +key: List<&2, Word(8n)>, +change: Maybe<&2, Bk.Def>) ->
  {S.State.edit(rest, key, change) == L.Book.patch(rest, key, items(change)) : List<&2, Bk.Def>} ->
  {S.State.edit.if(hit, d, rest, change, c => S.State.edit(rest, key, c)) ==
    L.Book.select(hit, List.append(&2, Bk.Def, items(change), rest),
      Con{d, L.Book.patch(rest, key, items(change))}) : List<&2, Bk.Def>}:
  match hit:
    case False{}:
      x => (%x : {d <> S.State.edit(rest, key, change) == d <> _ : List<&2, Bk.Def>}; {==})
    case True{}:
      match change:
        case None{}:
          x => {==}
        case Some{value}:
          x => {==}

def edit_as_patch(+ds: List<&2, Bk.Def>, +key: List<&2, Word(8n)>, +change: Maybe<&2, Bk.Def>) ->
  {S.State.edit(ds, key, change) == L.Book.patch(ds, key, items(change)) : List<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      edit_if(Sd.Name.is_eq(k, key), Bk.Def{k, T, v, o}, rest, key, change,
        edit_as_patch(rest, key, change))

def L.apply_as_book(s, edit):
  match edit:
    case S.Edit.insert{d}:
      {==}
    case S.Edit.replace{Bk.Def{+k, +T, +v, +o}}:
      edit_as_patch(S.State.book(s), k, Some{Bk.Def{k, T, v, o}})
    case S.Edit.delete{+key}:
      edit_as_patch(S.State.book(s), key, None{})
