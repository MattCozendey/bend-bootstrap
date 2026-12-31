# The turns of a scan on a right heap
# ===================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/lookup.bend as Lk
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gs
import ../../../../Compiler/Runtime/proofs/gc_fit.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_inv.bend as In
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as S
import ../../../../Compiler/Runtime/proofs/scan_code.bend as Co
import ../../../../Compiler/Runtime/proofs/scan_heap.bend as Sh
import ./turn_row.bend as Tw
