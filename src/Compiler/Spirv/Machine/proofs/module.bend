import Base
import ../../../../Spirv/shared/valid.bend as Va
import ../impl.bend as Ma

# The module of the machine is a valid one
def valid() -> {Va.Module.is_valid(Ma.Machine.words(), [1852399981, 0]) == True{} : Bool}:
  {==}
