# A use of the step of a pair, so that the book has its templates. The proof that a pair is a role takes its place
# ==============================================================================================================

import Base
import ../../../shared/target.bend as T
import ../../../shared/reach.bend as Rc
import ../../Model/host.bend as H
import ./pair_law.bend as Pl

# a machine that does nothing
def read(-x: Unit) -> Nat -> Nat -> Maybe<&2, T.Bytes()>:
  _ => _ => None{}

def drive(-v: H.Live) -> Bool -> Nat -> Unit -> T.Bytes() -> Maybe<&2, H.Pulse<Unit>>:
  _ => _ => _ => _ => None{}

def use() -> Type:
  Pl.Law(~Unit, ~Unit, ~read, ~read, ~drive, ~drive, ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~Rc.Reach.never{})
