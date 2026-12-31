# The storage of the pair has its duties with the real machines
# =============================================================

import Base
import ./owed.bend as Ow
import ./reads.bend as Rd
import ../instances.bend as I

def Any(x: I.X) -> Data:
  Unit

# table.keeps, table.back and private.stays of owed.bend for WASM and SPIR-V. The front end takes the terms for their template
# parameters from these calls
def duties() -> Unit:
  keeps = Ow.table.keeps(~I.X, ~I.read, ~I.drive, ~I.restore, Any)
  back = Ow.table.back(~I.X, ~I.read, ~Rd.closed, ~I.drive, ~I.restore, Any)
  stays = Ow.private.stays(~I.X, ~I.read, ~I.drive, ~I.restore, Any)
  Unit{}
