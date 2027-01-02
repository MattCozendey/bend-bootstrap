import Base
import ../../Book/impl.bend as Bk

# The kernel's substitution: a list of terms under one more binder
# ================================================================
#
# What a substitution of terms that were moved up is (shift_subst). The cases of the term forms
# are made by a script from a table of the forms.

# Lists of terms
# --------------

def Env.len(es: List<&2, Bk.Term>) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+Env.len(rest)

# Variables
# ---------

# Laws
# ----
