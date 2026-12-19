import Base
import ../../Book/impl.bend as Bk

# None leaves the whole decoded Book to the reference backend.
def Fast.compile(ds: List<&2, Bk.Def>) -> Maybe<&2, List<&2, Word(8n)>>:
  None{}
