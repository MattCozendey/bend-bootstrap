# A supply hands out a number that nobody uses
# ============================================
#
# used: the numbers that somebody has. In the link these are always the keys of a tree.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../link.bend as L
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/order_inc.bend as Oi
import ./tables.bend as Tb

def Has(~V: Data, -d: L.Dict(V), -k: U32) -> Data:
  {L.Dict.has(~V, d, k) == True{} : Bool}

def No(~V: Data, -d: L.Dict(V), -k: U32) -> Data:
  {L.Dict.has(~V, d, k) == False{} : Bool}

def Apart(-n: U32, ns: L.Us()) -> Data:
  match ns:
    case Nil{}:
      Unit
    case Con{k, rest}:
      Sigma<&2, &2, {U32.is_eq(n, k) == False{} : Bool}, _ => Apart(n, rest)>

# a spare number was used once, is not used now, and is spare only once
def Spare(~V: Data, spare: L.Us(), -top: U32, -d: L.Dict(V)) -> Data:
  match spare:
    case Nil{}:
      Unit
    case Con{+n, +rest}:
      Sigma<&2, &2, {U32.is_lt(n, top) == True{} : Bool}, _ => Sigma<&2, &2, No(~V, d, n), _ => Sigma<&2, &2, Apart(n, rest), _ => Spare(~V, rest, top, d)>>>

def Below(~V: Data, -top: U32, -d: L.Dict(V)) -> Type:
  @+k: U32 -> Has(~V, d, k) -> {U32.is_lt(k, top) == True{} : Bool}

# what a supply is right for
def Free(~V: Data, s: L.Supply, -d: L.Dict(V)) -> Type:
  match s:
    case L.Supply{+top, +spare}:
      Below(~V, top, d) & Spare(~V, spare, top, d)
