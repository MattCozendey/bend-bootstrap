import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Shared/proofs/kit.bend as K

# Solver Core proof context: zero-cycle shared aliases and Bool lemmas
# ====================================================================

def Name() -> Data: List<&2, Word(8n)>
def Names() -> Data: List<&2, Name()>
def Defs() -> Data: List<&2, Bk.Def>
def Terms() -> Data: List<&2, Bk.Term>
def World() -> Data: List<&2, Bk.Term>
def Marks() -> Data: Nm.Trie<Bool>
def Is(b: Bool) -> Data: {b == True{} : Bool}
def No(b: Bool) -> Data: {b == False{} : Bool}
def not_true(b: Bool, h: Is(Bool.not(b))) -> No(b):
  match b:
    case True{}: K.ff(No(True{}), h)
    case False{}: {==}
def not_false(b: Bool, h: No(Bool.not(b))) -> Is(b):
  match b:
    case True{}: {==}
    case False{}: K.ft(Is(False{}), h)
def or_left(a: Bool, -b: Bool, h: Is(a)) -> Is(Bool.or(a, b)):
  match a:
    case True{}: {==}
    case False{}: K.ff(Is(b), h)
def or_right(a: Bool, -b: Bool, h: Is(b)) -> Is(Bool.or(a, b)):
  match a:
    case True{}: {==}
    case False{}: h
def or_no(a: Bool, -b: Bool, ha: No(a), hb: No(b)) -> No(Bool.or(a, b)):
  match a:
    case True{}: ha
    case False{}: hb
def or_no_l(a: Bool, -b: Bool, h: No(Bool.or(a, b))) -> No(a):
  match a:
    case True{}: h
    case False{}: {==}
def or_no_r(a: Bool, -b: Bool, h: No(Bool.or(a, b))) -> No(b):
  match a:
    case True{}: K.ft(No(b), h)
    case False{}: h
