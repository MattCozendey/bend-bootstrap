# The free indexes of a term, as bits
# ===================================
#
# Statements for the row field FV (one per stored term): Term.fv is what FV must hold (L1, beside Rowed.cl), and a clear
# bit says that the index is not in the term (L2). Bit k is the index k for k < 31; bit 31 says that an index of 31 or more
# may be there. Under d binders a part's bits go down by d, and bit 31 also fills the d bits below it, which it may now
# stand for: past 31 binders the bits only say "may be", never a wrong "not there".

import Base

# Proof of L2
# -----------
