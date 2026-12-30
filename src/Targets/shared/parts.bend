# The homes of a program with their objects
# ========================================

import Base
import ../../Compiler/Native/impl.bend as Nt

# a home of a program, with its object
type Part<-O: Data> is Data:
  Part{h: Nt.Home, o: O}
