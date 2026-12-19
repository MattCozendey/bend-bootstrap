import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as B
import ../../../Program/impl.bend as Pg
import ../State/impl.bend as S

# Pending edits are newest first. A replacement shares the base and
# never reads it, even if the replaced binding used to be the first.
type Journal is Data:
  Journal{base: List<&2, B.Def>, pending: List<&2, S.Edit>, leads: Bool}

def main(d: B.Def) -> Bool:
  match d:
    case B.Def{k, _, _, _}: Sd.Name.is_eq(k, Pg.Program.name.main())

def head(ds: List<&2, B.Def>) -> Bool:
  match ds:
    case Nil{}: False{}
    case Con{d, _}: main(d)

def from(+ds: List<&2, B.Def>) -> Journal:
  Journal{ds, [], head(ds)}

def leads(j: Journal) -> Bool:
  match j:
    case Journal{_, _, b}: b

# Replay in source order. The per-edit search stops at the first
# occurrence, preserving the untouched suffix and any shadowed bindings.
def replay(es: List<&2, S.Edit>, ds: List<&2, B.Def>) -> List<&2, B.Def>:
  match es:
    case Nil{}: ds
    case Con{e, tail}: replay(tail, S.State.book(S.State.apply(S.State{ds}, e)))

def flush(j: Journal) -> List<&2, B.Def>:
  match j:
    case Journal{ds, es, _}: replay(List.reverse(&2, S.Edit, es), ds)

def differs(b: Bool, t: Bool) -> Bool:
  match b:
    case True{}: Bool.not(t)
    case False{}: t

# Only a deletion with the same main/non-main classification as the
# first name can expose a different head. Otherwise keep deferring.
def erase(skip: Bool, j: Journal) -> Journal:
  match skip:
    case True{}: j
    case False{}: from(flush(j))

def push(e: S.Edit, j: Journal) -> Journal:
  match e j:
    case S.Edit.insert{+d} Journal{ds, es, _}:
      Journal{ds, S.Edit.insert{d} <> es, main(d)}
    case S.Edit.replace{d} Journal{ds, es, b}:
      Journal{ds, S.Edit.replace{d} <> es, b}
    case S.Edit.delete{+k} Journal{ds, es, +b}:
      erase(differs(b, Sd.Name.is_eq(k, Pg.Program.name.main())), Journal{ds, S.Edit.delete{k} <> es, b})

def advance(es: List<&2, S.Edit>, j: Journal) -> Journal:
  match es:
    case Nil{}: j
    case Con{e, rest}: advance(rest, push(e, j))
