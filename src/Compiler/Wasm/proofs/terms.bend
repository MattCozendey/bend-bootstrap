# names for the terms that the proofs of this area write again and again

import Base
import ../../../Book/impl.bend as Im
import ../Build/impl.bend as Im2
import ../Object/impl.bend as Im3
import ../../Runtime/impl.bend as Im4
import ../../Build/impl.bend as Im5

def module.of(+ds: List<&2, Im.Def>) -> Maybe<&2, List<&2, Word(8n)>>:
  Im2.Book.module(Im3.Obj.of(Im4.Runtime.funs()), Im5.Defs.of(ds), Im5.Known.of(0n, ds))

