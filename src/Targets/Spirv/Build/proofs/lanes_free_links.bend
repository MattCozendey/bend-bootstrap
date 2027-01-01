# The links that the state names while there are no pieces
# =======================================================
#
# As Told.links of ./lanes_rest.bend without 54 and 55, the base and the number of the pieces: in the mode none no clause reads them, and the first lane writes them when it gets ready for pieces.
#
#   Links.miss   the lane writes none of these links

import Base
import ./lanes_rest.bend as Re

def Told.links() -> List<&2, U32>:
  [47, 48, 49, 50, 51, 52, 53, 56, 57, 58, 59, 60, 61, 62, 63, 80, 81, 82, 83, 84, 85, 90, 91, 92, 93, 94, 95, 100, 101, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127]

def Links.miss(+ls: List<&2, U32>) -> Data:
  Re.Links.apart(ls, Told.links())
