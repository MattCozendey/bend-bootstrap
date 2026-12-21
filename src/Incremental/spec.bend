# incremental: resumable fuel-to-fixpoint laws
# ============================================
#
# Laws for Incremental/impl.bend: advancing a deterministic step machine by f1
# then resuming with f2 matches advancing by f1 + f2 from scratch, and
# remaining fuel never exceeds the budget given.

import Base
import ./impl.bend as Inc

# advancing by f1 then resuming by f2 gives the exact same state, status and
# remaining fuel as advancing by f1 + f2 from scratch (when f1 + f2 fits in U32)
law fuel_advance_resumable:
  for ~S: Data
  for ~step: S -> Maybe<&2, S>
  for +f1: U32
  for +f2: U32
  for +s: S
  for fit: {Nat.is_le(Nat.add(U32.to_nat(f1), U32.to_nat(f2)), 4294967295n) == True{} : Bool}
  {Inc.Fuel.resume(~S, ~step, f2, Inc.Fuel.advance(~S, ~step, f1, s)) ==
    Inc.Fuel.advance(~S, ~step, U32.add(f1, f2), s) : Inc.FuelResult<S>}

# remaining fuel returned by Fuel.advance never exceeds the given fuel budget
law fuel_advance_bounds_left:
  for ~S: Data
  for ~step: S -> Maybe<&2, S>
  for +f: U32
  for +s: S
  {U32.is_le(Inc.Fuel.left(S, Inc.Fuel.advance(~S, ~step, f, s)), f) == True{} : Bool}
