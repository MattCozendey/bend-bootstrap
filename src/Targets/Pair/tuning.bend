import Base
import ../shared/roles/pays.bend as Py

# how many calls and how many blocks a role has room for: the numbers of both are below this one. Main
# needs one for each offer that waits (roles/main.bend, open.fits), and there are a few more for the blocks
# that nobody needs, until the role hears of it
def slots() -> U32:
  1024

def pays() -> Py.Pays:
  Py.Pays{0n, 16384n, 16777216n, 32n, 12n, 4n}
