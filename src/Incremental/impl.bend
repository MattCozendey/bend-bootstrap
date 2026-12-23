import Base
import ../Shared/shared.bend as Sd
import ../Book/impl.bend as Bk

# Incremental
# ===========
#
# Target-independent contracts for incremental compilation and fueled
# optimization: Core book deltas (DefDelta), resumable fuel-to-fixpoint
# state machines (Fuel.advance), and origin side-table entries (Origin).

# Core Def Deltas
# ---------------

# an edit to a Core book: replace/insert a def by name, or remove a def by name
type DefDelta is Data:
  DefDelta.upsert{d: Bk.Def}
  DefDelta.remove{k: List<&2, Word(8n)>}

def Def.name(d: Bk.Def) -> List<&2, Word(8n)>:
  match d:
    case Bk.Def{k, _, _, _}:
      k

def Book.remove.if(hit: Bool, d: Bk.Def, rest: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match hit:
    case True{}:
      rest
    case False{}:
      Con{d, rest}

# ds with every def named k removed
def Book.remove(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{+d, rest}:
      Book.remove.if(Sd.Name.is_eq(Def.name(d), k), d, Book.remove(rest, k))

# ds with d replacing any existing def of the same name (or prepended)
def Book.upsert(ds: List<&2, Bk.Def>, +d: Bk.Def) -> List<&2, Bk.Def>:
  Con{d, Book.remove(ds, Def.name(d))}

def Book.apply_delta(ds: List<&2, Bk.Def>, delta: DefDelta) -> List<&2, Bk.Def>:
  match delta:
    case DefDelta.upsert{d}:
      Book.upsert(ds, d)
    case DefDelta.remove{k}:
      Book.remove(ds, k)

def Book.apply_deltas.go(deltas: List<&2, DefDelta>, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match deltas:
    case Nil{}:
      ds
    case Con{delta, rest}:
      Book.apply_deltas.go(rest, Book.apply_delta(ds, delta))

# reference semantics of applying a sequence of deltas in order
def Book.apply_deltas(ds: List<&2, Bk.Def>, deltas: List<&2, DefDelta>) -> List<&2, Bk.Def>:
  Book.apply_deltas.go(deltas, ds)
