import Base
import ../../Book/impl.bend as Bk
import ./solver_laws.bend as Sl

# Proposal
# ========
#
# What a search tells the solver. Nothing of it is trusted: the core judges each one.

type Proposal is Data:
  # Bodies for some holes, all in one world. goals: new defs that these bodies name and that are still to find, as
  # heads. Each one stands right before the first def that names it, and its type is all that its body must have. With
  # no goals the bodies are whole
  Proposal.fill{choices: List<&2, Sl.Choice>, goals: List<&2, Bk.Def>}
  # with these bodies the core refuses the def k, whatever the other holes get
  Proposal.cut{choices: List<&2, Sl.Choice>, k: List<&2, Word(8n)>}
