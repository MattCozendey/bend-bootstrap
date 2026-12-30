import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm

# Book data used by the solver proofs
# ===================================

def Name() -> Data: List<&2, Word(8n)>
def Names() -> Data: List<&2, Name()>
def Defs() -> Data: List<&2, Bk.Def>
def Terms() -> Data: List<&2, Bk.Term>
def World() -> Data: Terms()
def Marks() -> Data: Nm.Trie<Bool>
