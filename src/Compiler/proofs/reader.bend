# compiler: the bytes of a book and its size
# ==========================================
#
# Laws book.size and book.nodes. The bytes of a book are exactly the ones that the reader
# took for its defs (reader_took.bend). So a book has two bytes for each token of its defs:
# the data form has a node or more for each byte, and Book.nodes counts one for a token.

import Base
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../Build/program.bend as Pr
import ../Flat/proofs/plain.bend as Pl
import ../Naive/proofs/kit.bend as K
import ../Naive/proofs/lin.bend as Li
import ./reader_spec.bend as Rd
import ./reader_took.bend as T

# The data form is large
# ----------------------

def idx.size(i: Nat, +a: Nat) -> Li.Le(T.Idx.bytes(i, a), Nat.add(Pg.Form.size.nat(i), a)):
  ?TODO

def name.size(k: List<&2, Word(8n)>, +a: Nat) -> Li.Le(T.Name.bytes(k, a), Nat.add(Pg.Form.size.name(k), a)):
  ?TODO

# There are few nodes
# -------------------

def idx.nodes(i: Nat, +a: Nat) -> Li.Le(2n+Nat.add(Nat.mul(2n, i), a), T.Idx.bytes(i, a)):
  ?TODO

def name.low(k: List<&2, Word(8n)>, +a: Nat) -> Li.Le(a, T.Name.bytes(k, a)):
  ?TODO

def names.low(ks: List<&2, List<&2, Word(8n)>>, +a: Nat) -> Li.Le(a, T.Names.bytes(ks, a)):
  ?TODO
