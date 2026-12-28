# The order of numbers of 32 bits
# ===============================

import Base

# Orders
# ------

def Cmp.or(c: Cmp, d: Unit -> Cmp) -> Cmp:
  match c:
    case EQ{}:
      d(Unit{})
    case LT{}:
      LT{}
    case GT{}:
      GT{}

# no page: larger than all of them
def Page.never() -> U32:
  4294967295
