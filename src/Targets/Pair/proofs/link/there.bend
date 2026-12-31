# A body is in the heap, with its size
# ====================================
#
# The words of there_tally.bend and there_row.bend. sizes.bend only says that a body is not longer than its size.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../shared/target.bend as T
import ../../link.bend as L
import ../../nest.bend as Ne
import ../top_test.bend as Te
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev

def Body.there(-h: Ne.Heap<T.Bytes()>, b: L.Body) -> Data:
  match b:
    case L.Body{+n, +size}:
      {Te.reads(Ne.Heap.get(~T.Bytes(), h, n), size) == True{} : Bool}

def Shape.there(-h: Ne.Heap<T.Bytes()>, +n: U32, x: Maybe<&2, L.Shape>) -> Data:
  match x:
    case Some{y}:
      Body.there(h, L.Body{n, W.Shape.size(y)})
    case None{}:
      Unit

def Shapes.there(-h: Ne.Heap<T.Bytes()>, -l: L.Link) -> Data:
  Ev.Every(n => Shape.there(h, n, I.shape(l, n)))
