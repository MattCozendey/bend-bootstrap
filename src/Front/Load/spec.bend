import Base
import ../Text/impl.bend as X
import ./impl.bend as L

# What a session keeps: its law
# =============================
#
# A state is good when the steps that it keeps, if any, are the ones that the walk of the index gives for its files. A
# first state keeps none. A retained answer must be the fresh answer to exactly its stored roots.

def Kept.Good(k: L.Kept) -> Type:
  match k:
    case L.Kept{_, None{}}:
      Unit
    case L.Kept{f, Some{ss}}:
      {L.Files.scans(f) == Some{ss} : Maybe<&2, List<&2, L.Step>>}
    case L.Kept.last{f, ss, roots, r}:
      {L.Files.scans(f) == Some{ss} : Maybe<&2, List<&2, L.Step>>} & {r == L.Fresh(f, roots) : L.Res}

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
