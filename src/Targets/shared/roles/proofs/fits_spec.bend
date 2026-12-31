# roles: the values that a row can have
# =====================================

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./block_spec.bend as S

# a constructor that fits no test ends no list. The writer gives none for it; as the last field of a row it is no term
def Tail.fits(b: Fl.Val) -> Bool:
  match b:
    case Fl.Val.con{_, c}: Tail.fits(c)
    case Fl.Val.odd{_}: False{}
    case _: True{}

def Val.fits(x: Fl.Val) -> Bool:
  match x:
    case Fl.Val.con{_, b}: Tail.fits(b)
    case _: True{}

def Entries.fit(es: List<&2, S.Entry>) -> Data:
  match es:
    case Nil{}: Unit
    case Con{S.Entry.val{x}, rest}: Gc.And({Val.fits(x) == True{} : Bool}, Entries.fit(rest))
    case Con{_, rest}: Entries.fit(rest)
