import Base
import ../Text/impl.bend as X
import ../../Compiler/Names/impl.bend as Nm
import ../Term/impl.bend as T
import ./impl.bend as L
import ./reach.bend as R

# What a session keeps: its law
# =============================
#
# A state is good when the steps that it keeps, if any, are the ones that the walk of the index gives for its files, and
# what it keeps of the reach is what the reach finds for them. A first state keeps none.

# a kept edge list is the one that a walk finds
def Edge.Good(m: Maybe<&2, List<&2, U32>>, es: List<&2, U32>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{e}:
      {e == es : List<&2, U32>}

# a kept memo of the reach is the one of the steps ss, but for the edges that it has met, and each of these is the one
# that a walk finds
def Memo.Good(me: Maybe<&2, R.Memo>, ss: List<&2, L.Step>, texts: Nm.Trie<X.Pack>) -> Type:
  match me:
    case None{}:
      Unit
    case Some{R.Memo{b, files, fs, edges}}:
      {R.Memo.ok(R.Memo{b, files, fs, T.Tip{}}) == True{} : Bool} &
        ({R.Memo{b, files, fs, T.Tip{}} == R.Memo.of(L.Steps.scans(ss)) : R.Memo} &
          (@+i: U32 -> Edge.Good(T.Tab.get(List<&2, U32>, edges, i), R.Edges.of(R.Memo.of(L.Steps.scans(ss)), texts, i))))

def Kept.Good(k: L.Kept) -> Type:
  match k:
    case L.Kept{_, None{}, _}:
      Unit
    case L.Kept{f, Some{ss}, me}:
      {L.Files.scans(f) == Some{ss} : Maybe<&2, List<&2, L.Step>>} & Memo.Good(me, ss, L.Files.all(f))

# LAW, a parse with kept files gives what a fresh one gives: for a good state k, a request for the names roots gives the
# declarations that a fresh front gives for the files of k, and the state after it is good
law kept_asks_as_fresh:
  for k: L.Kept
  for +roots: List<&2, X.Bytes>
  for g: Kept.Good(k)
  {L.Asked.r(L.Front.ask(k, roots)) == L.Fresh(L.Kept.f(k), roots) : L.Res} & Kept.Good(L.Asked.k(L.Front.ask(k, roots)))

# LAW, an edit keeps a state good
law an_edit_is_good:
  for k: L.Kept
  for g: Kept.Good(k)
  for +path: X.Bytes
  for +bs: X.Bytes
  Kept.Good(L.Kept.edit(k, path, bs))

# LAW, a first request gives what a fresh front gives for the bundle: for the files of the bundle bs, the declarations that
# the names roots need
law a_first_ask_is_fresh:
  for +bs: X.Bytes
  for +roots: List<&2, X.Bytes>
  {L.Asked.r(L.Front.ask(L.Kept.first(bs), roots)) == L.Load.bundle.reach(bs, roots) : L.Res}
