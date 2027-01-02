# Build: what an object depends on
# ================================
#
# An object of a def depends on the signatures of the names in its term, and on the
# Iface of the names in its scope and of the def itself.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../Names/impl.bend as Nm
import ../../../Code/impl.bend as Cd
import ../../../Naive/impl.bend as Nv
import ../../../Native/impl.bend as Nt
import ../../../Prims/impl.bend as Pm
import ../../../Face/impl.bend as Fc
import ../../../Flat/impl.bend as Fa
import ../../../Select/impl.bend as Sl
import ../../../Runtime/impl.bend as Rt
import ../../../Build/impl.bend as Bd
import ../../../Build/proofs/kit.bend as K
import ../../../Build/proofs/code.bend as Co
import ../../../Build/proofs/scope.bend as Sc
import ../impl.bend as Bui
import ../../../Build/proofs/scope_run.bend as Sco

# FACT: the Iface of a def comes from the signatures of the names in its term, and
# from what Prims says of it

# FACT: the same for an object. a, b: two maps with the Iface of the defs. q: our solver
# found the same (fd, gd), on which the code depends (Bd.Def.code)
