import Base
import ../../../Book/impl.bend as Bk
import ../Index/impl.bend as I
import ../Names/impl.bend as P
import ../State/impl.bend as S

# MSB first so consecutive IDs share the high spine. Compile a handle once
# per distinct reference, then reuse it in every descendant of this root.
def digits(n: Nat, w: Word(n), acc: List<&2, Bool>) -> List<&2, Bool>:
  match n:
    case 0n:
      acc
    case 1n+k:
      match w:
        case WCon{b, tail}:
          digits(k, tail, b <> acc)

def path(id: U32) -> List<&2, Bool>:
  match id:
    case U32{w}:
      digits(32n, w, [])

# The empty route can never be issued to a caller.
def route(r: Maybe<&2, U32>) -> List<&2, Bool>:
  match r:
    case None{}:
      []
    case Some{id}:
      path(id)

# Leave unknown names to the ordered Book. A dictionary for a small
# working set need not retain the rest of the definitions or their edits.
def change(r: Maybe<&2, U32>, t: I.Tree, e: S.Edit) -> I.Tree:
  match r:
    case None{}:
      t
    case Some{id}:
      I.update(path(id), t, e)

def drain(ds: List<&2, Bk.Def>, +pool: P.Pool, tree: I.Tree) -> I.Tree:
  match ds:
    case Nil{}:
      tree
    case Con{+d, rest}:
      drain(rest, pool, change(P.Pool.id(pool, I.name(d)), tree, S.Edit.insert{d}))

type Snapshot is Data:
  Snapshot{pool: P.Pool, tree: I.Tree}

def Snapshot.from(+pool: P.Pool, ds: List<&2, Bk.Def>) -> Snapshot:
  Snapshot{pool, drain(List.reverse(&2, Bk.Def, ds), pool, I.Tree.empty{})}

def Snapshot.apply(s: Snapshot, +e: S.Edit) -> Snapshot:
  match s:
    case Snapshot{+p, tree}:
      Snapshot{p, change(P.Pool.id(p, I.target(e)), tree, e)}

def Snapshot.batch(es: List<&2, S.Edit>, s: Snapshot) -> Snapshot:
  match es:
    case Nil{}:
      s
    case Con{e, more}:
      Snapshot.batch(more, Snapshot.apply(s, e))

def top(ds: List<&2, Bk.Def>) -> Maybe<Bk.Def>:
  match ds:
    case Nil{}:
      None{}
    case Con{d, _}:
      Some{d}

type Handle is Data:
  Handle{bits: List<&2, Bool>}

def Handle.from(id: U32) -> Handle:
  Handle{path(id)}

def Snapshot.read(s: Snapshot, h: Handle) -> Maybe<Bk.Def>:
  match s h:
    case Snapshot{_, t} Handle{bits}:
      top(I.at(bits, t))
