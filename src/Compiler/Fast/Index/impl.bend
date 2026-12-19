import Base
import ../../../Book/impl.bend as Bk
import ../State/impl.bend as S
import ./directory.bend as D

# Values remain typed until the backend can own a packed table of handles.
# A write path-copies one spine. The other subtrees remain shared.
type Tree is Data:
  Tree.empty{}
  Tree.node{bucket: List<&2, Bk.Def>, lo: Tree, hi: Tree}

def bucket(t: Tree) -> List<&2, Bk.Def>:
  match t:
    case Tree.empty{}:
      []
    case Tree.node{ds, _, _}:
      ds

def child(bit: Bool, t: Tree) -> Tree:
  match bit t:
    case _ Tree.empty{}:
      Tree.empty{}
    case False{} Tree.node{_, lo, _}:
      lo
    case True{} Tree.node{_, _, hi}:
      hi

def at(path: List<&2, Bool>, t: Tree) -> List<&2, Bk.Def>:
  match path:
    case Nil{}:
      bucket(t)
    case Con{b, bs}:
      at(bs, child(b, t))

def put(path: List<&2, Bool>, +t: Tree, ds: List<&2, Bk.Def>) -> Tree:
  match path:
    case Nil{}:
      Tree.node{ds, child(False{}, t), child(True{}, t)}
    case Con{False{}, bs}:
      Tree.node{bucket(t), put(bs, child(False{}, t), ds), child(True{}, t)}
    case Con{True{}, bs}:
      Tree.node{bucket(t), child(False{}, t), put(bs, child(True{}, t), ds)}

def name(d: Bk.Def) -> List<&2, Word(8n)>:
  match d:
    case Bk.Def{k, _, _, _}:
      k

def target(e: S.Edit) -> List<&2, Word(8n)>:
  match e:
    case S.Edit.insert{d}:
      name(d)
    case S.Edit.replace{d}:
      name(d)
    case S.Edit.delete{k}:
      k

def update(+path: List<&2, Bool>, +t: Tree, e: S.Edit) -> Tree:
  put(path, t, S.State.book(S.State.apply(S.State{at(path, t)}, e)))

# Build tail first so insertion shadows rather than reversing duplicate names.
def fill(ds: List<&2, Bk.Def>, +dir: D.Directory) -> Tree:
  match ds:
    case Nil{}:
      Tree.empty{}
    case Con{+d, rest}:
      update(D.route(dir, name(d)), fill(rest, dir), S.Edit.insert{d})

type Index is Data:
  Index{directory: D.Directory, tree: Tree}

def Index.from(+ds: List<&2, Bk.Def>) -> Index:
  +dir = D.build(ds)
  Index{dir, fill(ds, dir)}

def Index.get(index: Index, +key: List<&2, Word(8n)>) -> Maybe<Bk.Def>:
  match index:
    case Index{dir, tree}:
      S.State.find(at(D.route(dir, key), tree), key)

def Index.apply(index: Index, +e: S.Edit) -> Index:
  match index:
    case Index{+dir, tree}:
      Index{dir, update(D.route(dir, target(e)), tree, e)}

def Index.batch(edits: List<&2, S.Edit>, index: Index) -> Index:
  match edits:
    case Nil{}:
      index
    case Con{e, rest}:
      Index.batch(rest, Index.apply(index, e))
