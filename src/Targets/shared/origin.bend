# Each linked function belongs to a source definition or the compiler.
# ===================================================================

import Base
import ../../Book/impl.bend as Bk
import ./target.bend as T

type Tried is Data:
  Tried.book{}
  Tried.plain{}
  Tried.none{}

# Include every slot of the actual build in the origin witness.
def Origin(~Part: Data, ~build: Nat -> List<&2, Bk.Def> -> T.Bytes(),
  ~made: Tried -> Nat -> List<&2, Bk.Def> -> List<&2, Part> -> Type,
  ~unique: Tried -> Nat -> List<&2, Bk.Def> -> List<&2, Part> -> Type,
  ~placed: Tried -> Nat -> List<&2, Bk.Def> -> List<&2, Part> -> Type,
  ~matches: Tried -> Nat -> List<&2, Bk.Def> -> List<&2, Part> -> T.Bytes() -> Type) -> Type:
  @+n: Nat -> @+ds: List<&2, Bk.Def> ->
  Sigma<Tried, c => Sigma<List<&2, Part>, ps =>
    made(c, n, ds, ps) & unique(c, n, ds, ps) & placed(c, n, ds, ps) & matches(c, n, ds, ps, build(n, ds))>>
