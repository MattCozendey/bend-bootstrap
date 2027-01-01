# Link: operations on addresses and numbers
# =========================================
#
# For each such operation: when Native gives a result, the code leaves its word (Go.Good).

import Base
import ../../../Native/impl.bend as Nt
import ./sim_op.bend as Op

# Addresses and numbers
# ---------------------

def place.adr(p: Nt.Place) -> {Nt.Place.adr(p) == Nt.Wd.adr{Op.Place.word(p)} : Nt.Wd}:
  match p:
    case Nt.Place{_, _}:
      {==}
