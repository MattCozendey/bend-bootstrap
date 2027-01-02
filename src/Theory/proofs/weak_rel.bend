import Base
import ../../Book/impl.bend as Bk
import ../../Solver/spec.bend as D
import ../../Shared/proofs/kit.bend as K

# A term, and the term in which the names outside a part are unfolded
# ===================================================================
#
# U<ds, ks, n, t, w>: w is t, where each name k outside ks (a new name) has its body in ds in its place,
# again unfolded; or the inert Efq, when k can not unfold, or when it is n names deep or deeper. So n steps
# of t in ds can be made by w in the part D.Defs.keep(ds, ks), which has no def of a new name
# (weak_step.bend). A new name can be in w too, where t has Efq: in the part it is as inert as Efq.
# The cases are made by a script.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def and3(+a: Bool, +b: Bool, +c: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}, hc: {c == True{} : Bool}) -> {Bool.and(Bool.and(a, b), c) == True{} : Bool}:
  K.and.i(Bool.and(a, b), c, K.and.i(a, b, ha, hb), hc)

# Shifts and substitutions
# ------------------------
