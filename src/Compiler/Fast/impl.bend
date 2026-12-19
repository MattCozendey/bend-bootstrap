import Base
import ../../Book/impl.bend as Bk
import ./Nil/impl.bend as NilResult
import ./Nil/emit.bend as Emit

# Keep emission in the hit branch. A miss must not construct any bytes.
def Fast.select(hit: Bool) -> Maybe<&2, List<&2, Word(8n)>>:
  match hit:
    case True{}:
      Some{Emit.bytes()}
    case False{}:
      None{}

def Fast.compile(+ds: List<&2, Bk.Def>) -> Maybe<&2, List<&2, Word(8n)>>:
  Fast.select(NilResult.accepts(ds))

def Fast.probe(fuel: Nat, +ds: List<&2, Bk.Def>) -> Maybe<&2, List<&2, Word(8n)>>:
  Fast.select(NilResult.probe(fuel, ds))
