# The raw host with low, in the world of small.bend
# =================================================
# The kernel only sees a statement about each machine when a machine stands in it.

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/tree_nat.bend as Tp
import ../../../Shared/proofs/tree_nat_all.bend as Ta
import ../../../Shared/proofs/tree_nat_got.bend as Tg
import ../../../Shared/proofs/tree_nat_map.bend as Tm
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../shared/reach.bend as R
import ../Model/host.bend as H
import ../Model/raw.bend as Raw
import ../Model/bind.bend as Bi
import ../Model/raw_loop.bend as Rl
import ../control.bend as Ct
import ../storage.bend as M
import ../low.bend as Lo
import ./low_ops.bend as Op
import ./low_core.bend as Co
import ../Model/proofs/small.bend as S
import ./low_host.bend as Ho

def small.is_loop() -> S.raw_statement():
  Ho.low.is_loop(~Unit, ~S.read, ~S.guarded, ~S.free, ~S.restore, ~Unit, ~S.next)
