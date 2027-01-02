# names for the terms that the proofs of this area write again and again

import Base
import ../impl.bend as Im
import ../../../Shared/shared.bend as Sh

def if.is_eq(k: List<&2, Word(8n)>) -> Im.Special:
  Im.Special.if(Sh.Name.is_eq(k, Im.Name.u32()), Im.Special.u32{}, u => Im.Special.none{})

