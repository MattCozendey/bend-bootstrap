import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/shared.bend as Sd

# The ordered snapshot is the reference model for later indexes. Duplicate
# names are legal. Only the first binding of a name is visible to Eval.
type State is Data:
  State{defs: List<&2, Bk.Def>}

def State.empty() -> State:
  State{Nil{}}

def State.book(s: State) -> List<&2, Bk.Def>:
  match s:
    case State{ds}:
      ds

# Insertion shadows a previous binding.
def State.insert(s: State, d: Bk.Def) -> State:
  State{Con{d, State.book(s)}}

# Replace or delete the first match. A missing name leaves the Book unchanged.
def State.edit.if(hit: Bool, d: Bk.Def, rest: List<&2, Bk.Def>, change: Maybe<&2, Bk.Def>,
  more: Maybe<&2, Bk.Def> -> List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match hit:
    case False{}:
      Con{d, more(change)}
    case True{}:
      match change:
        case None{}:
          rest
        case Some{x}:
          Con{x, rest}

def State.edit(ds: List<&2, Bk.Def>, +key: List<&2, Word(8n)>, change: Maybe<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, T, v, o}, +rest}:
      State.edit.if(Sd.Name.is_eq(k, key), Bk.Def{k, T, v, o}, rest, change,
        c => State.edit(rest, key, c))

def State.replace(s: State, d: Bk.Def) -> State:
  match d:
    case Bk.Def{+k, T, v, o}:
      State{State.edit(State.book(s), k, Some{Bk.Def{k, T, v, o}})}

def State.delete(s: State, key: List<&2, Word(8n)>) -> State:
  State{State.edit(State.book(s), key, None{})}

# Stop on the first hit. Book.get computes the recursive argument eagerly.
def State.find.if(hit: Bool, d: Bk.Def, more: Unit -> Maybe<Bk.Def>) -> Maybe<Bk.Def>:
  match hit:
    case True{}:
      Some{d}
    case False{}:
      more(Unit{})

def State.find(ds: List<&2, Bk.Def>, +key: List<&2, Word(8n)>) -> Maybe<Bk.Def>:
  match ds:
    case Nil{}:
      None{}
    case Con{Bk.Def{+k, T, v, o}, rest}:
      State.find.if(Sd.Name.is_eq(k, key), Bk.Def{k, T, v, o}, u => State.find(rest, key))

def State.get(s: State, key: List<&2, Word(8n)>) -> Maybe<Bk.Def>:
  State.find(State.book(s), key)

type Edit is Data:
  Edit.insert{d: Bk.Def}
  Edit.replace{d: Bk.Def}
  Edit.delete{key: List<&2, Word(8n)>}

def State.apply(s: State, edit: Edit) -> State:
  match edit:
    case Edit.insert{d}:
      State.insert(s, d)
    case Edit.replace{d}:
      State.replace(s, d)
    case Edit.delete{key}:
      State.delete(s, key)
