import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../State/impl.bend as S
import ../State/spec.bend as B
import ./impl.bend as I

def edited(es: List<&2, S.Edit>, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match es:
    case Nil{}:
      ds
    case Con{e, more}:
      edited(more, B.Book.apply(ds, e))

# Every lookup after an arbitrary edit sequence agrees with the ordered Book,
# including absent names, shadowed definitions and collisions in the directory.
law lookup_after_edits:
  for +ds: List<&2, Bk.Def>
  for +es: List<&2, S.Edit>
  for +key: List<&2, Word(8n)>
  {I.Index.get(I.Index.batch(es, I.Index.from(ds)), key) == El.Book.get(edited(es, ds), key) : Maybe<Bk.Def>}
