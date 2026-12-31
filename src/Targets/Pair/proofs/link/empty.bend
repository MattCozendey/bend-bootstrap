# A side that has nothing
# =======================

import Base
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W

def Bare.at(-l: L.Link, -w: L.Who, y: I.Spots) -> Data:
  match y:
    case I.Spots{_, +c, +k, _}:
      {Bool.not(I.s.cell(l, w, c, k)) && (Bool.not(I.s.key(l, w, c, k)) && (Bool.not(I.c.open(l, c) && I.c.from(l, c, w)) && (Bool.not(I.s.work(l, w, c)) && Bool.not(I.s.runs(l, w))))) == True{} : Bool}

# no cell, no key, no open call, no work, and it does not run
def Bare(-l: L.Link, -w: L.Who) -> Data:
  W.Spots(y => Bare.at(l, w, y))
