# Prims: a Ren on names
# =====================
#
# A Ren whose names are apart is a swap: it tells names apart as they were, it
# undoes itself, and it keeps each label of Ren.kept.

import Base
import ../../../Shared/shared.bend as Sd
import ../impl.bend as Pm

def Ok(-r: Pm.Ren) -> Data:
  {Pm.Ren.ok(r) == True{} : Bool}

# FACT: r tells two names apart as they were
def inj(+r: Pm.Ren, +h: Ok(r), +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>) -> {Sd.Name.is_eq(Pm.Ren.name(r, j), Pm.Ren.name(r, k)) == Sd.Name.is_eq(j, k) : Bool}:
  ?TODO

# FACT: r undoes itself
def inv(+r: Pm.Ren, +h: Ok(r), +k: List<&2, Word(8n)>) -> {Pm.Ren.name(r, Pm.Ren.name(r, k)) == k : List<&2, Word(8n)>}:
  ?TODO

# FACT: r keeps each label of Ren.kept
def kept(+r: Pm.Ren, +h: Ok(r), +k: List<&2, Word(8n)>, hk: {Pm.Names.has(Pm.Ren.kept(), k) == True{} : Bool}) -> {Pm.Ren.name(r, k) == k : List<&2, Word(8n)>}:
  ?TODO
