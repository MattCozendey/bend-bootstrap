# The numbers of a program's names
# ================================
#
# What a law of a pair reads names with: for ~names of Role.is_right (role.bend) and of the law of a nest (nest.bend). A role has the same
# numbers (../shared/roles/names.bend). No code uses this. Facts: ../shared/roles/proofs/names_law.bend

import Base
import ../../Compiler/Flow/spec.bend as Fs
import ../shared/roles/names.bend as Nm
import ../shared/roles/proofs/names_spec.bend as Ns
import ./body.bend as B

def Prog.names(p: Fs.Prog) -> B.Names:
  Ns.Names.law(Nm.Prog.names(p))
