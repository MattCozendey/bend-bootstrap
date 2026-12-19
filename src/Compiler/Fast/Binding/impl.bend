import Base
import ../../../Book/impl.bend as Bk
import ../Index/impl.bend as I
import ../Names/impl.bend as P

# One binding per demanded name in a snapshot. An invalid ID and an
# interned name with no visible definition have different representations.
type Binding is Data:
  Binding.absent{token: P.Cached}
  Binding.present{token: P.Cached, defn: Bk.Def}

def save(token: P.Cached, hit: Maybe<Bk.Def>) -> Binding:
  match hit:
    case None{}:
      Binding.absent{token}
    case Some{d}:
      Binding.present{token, d}

def resolve(r: Maybe<P.Cached>, ix: I.Index) -> Maybe<&2, Binding>:
  match r:
    case None{}:
      None{}
    case Some{+token}:
      Some{save(token, P.lookup(Some{token}, ix))}

def Binding.prepare(p: P.Pool, id: U32, ix: I.Index) -> Maybe<&2, Binding>:
  resolve(P.Pool.resolve(p, id), ix)

def Binding.read(r: Maybe<&2, Binding>) -> Maybe<Bk.Def>:
  match r:
    case Some{Binding.present{_, d}}:
      Some{d}
    case _:
      None{}

# Refresh against the new root before sharing the result with its readers.
def Binding.refresh(r: Maybe<&2, Binding>, ix: I.Index) -> Maybe<&2, Binding>:
  match r:
    case None{}:
      None{}
    case Some{Binding.absent{token}}:
      resolve(Some{token}, ix)
    case Some{Binding.present{token, _}}:
      resolve(Some{token}, ix)
