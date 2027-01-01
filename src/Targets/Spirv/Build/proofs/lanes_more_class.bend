# The pages of the nursery of a lane that shows
# =============================================
#
# The first lane has the class of its pieces, which is less than 4. Each other lane has 4 pages.

import Base
import ./lanes_shows_asked.bend as Ak
import ../../Machine/group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_more_due.bend as Mdu
import ../../Model/shared/memory.bend as Mm
import ./lanes_make_numbers.bend as Mn
import ./lanes_show_room.bend as Rm
import ./lanes_shows_tight.bend as Ti

def Np(+two: Nat, +vs: List<&2, U32>, +v: Mm.Buffers) -> Nat:
  Rm.Pages(Mdu.M(vs), Ak.Link(two, v, G.At.class()))

# a lane from 1 on, or a class
def Some(+two: Nat, +vs: List<&2, U32>, +v: Mm.Buffers) -> Data:
  Gc.Alt({U32.is_ne(Mdu.M(vs), 0) == True{} : Bool}, {U32.is_lt(Ak.Link(two, v, G.At.class()), 4) == True{} : Bool})

def nursery.far(+b: Bool, +np: Nat, +nb: U32, e: {b == True{} : Bool}) -> Rm.Nursery(Bool.pick(U32, b, U32.shln(G.Helper.nursery(), 3n), nb), Bool.pick(Nat, b, 4n, np)):
  %Equal.sym(Bool, b, True{}, e) : Rm.Nursery(Bool.pick(U32, _, U32.shln(G.Helper.nursery(), 3n), nb), Bool.pick(Nat, _, 4n, np))
  Rm.nursery.of(U32.shln(G.Helper.nursery(), 3n), 4n, {==}, {==}, {==}, {==}, {==})

def quarter.far(+b: Bool, +np: Nat, +nb: U32, e: {b == True{} : Bool}) -> Ti.Quarter(Bool.pick(U32, b, U32.shln(G.Helper.nursery(), 3n), nb), Bool.pick(Nat, b, 4n, np)):
  %Equal.sym(Bool, b, True{}, e) : Ti.Quarter(Bool.pick(U32, _, U32.shln(G.Helper.nursery(), 3n), nb), Bool.pick(Nat, _, 4n, np))
  Ti.quarter.of(U32.shln(G.Helper.nursery(), 3n), 4n, {==}, {==}, {==})

# LEMMA
def nursery(+two: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, h: Some(two, vs, v)) -> Rm.Nursery(Mdu.Nb(two, vs, v), Np(two, vs, v)):
  match h:
    case Inl{e}:
      nursery.far(U32.is_ne(Mdu.M(vs), 0), Mn.Nursery.pages(Ak.Link(two, v, G.At.class())), Ak.Part(two, v), e)
    case Inr{e}:
      Rm.nursery(Mdu.M(vs), Ak.Link(two, v, G.At.class()), Mn.class(Ak.Link(two, v, G.At.class()), e))

# LEMMA
def quarter(+two: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, h: Some(two, vs, v)) -> Ti.Quarter(Mdu.Nb(two, vs, v), Np(two, vs, v)):
  match h:
    case Inl{e}:
      quarter.far(U32.is_ne(Mdu.M(vs), 0), Mn.Nursery.pages(Ak.Link(two, v, G.At.class())), Ak.Part(two, v), e)
    case Inr{e}:
      Ti.quarter(Mdu.M(vs), Ak.Link(two, v, G.At.class()), Mn.class(Ak.Link(two, v, G.At.class()), e))
