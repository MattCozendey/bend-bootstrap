# Drive: the calls of primitives in the whole code
# ================================================
#
# When our solver finds a book, Build compiles it with Cd.Def.whole on each def (Build/proofs/whole.bend). A run of the
# whole code is the whole of the run of the code (W.step.whole, on fine states). The arguments and results of the
# primitives are data of pairs of Q1 (D.K.ctor), which the whole leaves as they are; so K gives for a primitive's call in
# the whole code what it gives in the code (./call_prim.bend's Calls).

import Base
import ../../Code/impl.bend as Cd
import ../../Code/proofs/whole.bend as W

# Values that are whole
# ---------------------

# v has no pair of Q2, also in the code that it holds
def Whole(v: Cd.Val) -> Data:
  {W.Val.all(v) == v : Cd.Val}

def con.whole(+a: Cd.Val, +b: Cd.Val, ha: Whole(a), hb: Whole(b)) -> Whole(Cd.Val.con{a, b}):
  %Equal.sym(Cd.Val, W.Val.all(a), a, ha) : {Cd.Val.con{_, W.Val.all(b)} == Cd.Val.con{a, b} : Cd.Val}
  %Equal.sym(Cd.Val, W.Val.all(b), b, hb) : {Cd.Val.con{a, _} == Cd.Val.con{a, b} : Cd.Val}
  {==}

# The whole code
# --------------

# Calls of primitives
# -------------------
