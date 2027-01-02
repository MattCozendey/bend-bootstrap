# names for the terms that the proofs of this area write again and again

import Base
import ../../../Book/impl.bend as Im
import ../Build/impl.bend as Im2
import ../../Runtime/impl.bend as Im3
import ../../Build/impl.bend as Im4

def bytes.of(+ds: List<&2, Im.Def>) -> Maybe<&2, List<&2, Word(8n)>>:
  Im2.Bodies.bytes(Im2.Book.bodies.of(Im3.Runtime.funs(), Im4.Defs.of(ds), Im4.Known.of(0n, ds)), Im2.Locals.most())

