# Link: calls
# ===========
#
# call: Ins.call does what Native says, when the code after it does (ih).

import Base
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../shared/proofs/memstep.bend as Ms
import ./nums.bend as Nu
import ./place.bend as Pc
import ./state.bend as Sa
import ./world.bend as Wl
import ./does.bend as Do
import ./live.bend as Li
import ./ends.bend as En
import ../../../../Program/impl.bend as Pg
import ./ins_call.bend as Ic
import ./ins_fn.bend as Fn
import ./ins_after.bend as Af

# Ins.call. d: the code after it
