# The program of lanes_shown.bend ends its turn with a value, so it is right
# ===========================================================================

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ./lanes_jump_tasks.bend as J
import ./lanes_shown.bend as Sh
import ./lanes_ends.bend as En

def right() -> J.Right(Sh.Bs(), Sh.Start()):
  En.ends.right()(Sh.Bs())(Sh.Start())(5n)(Sh.Seven())({==})
