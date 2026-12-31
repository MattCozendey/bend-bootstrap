# The end of a pass, and what the lane saves, do not see the words that Pieces.want writes
# =======================================================================================
#
# Pieces.want of ../../Machine/group.bend writes how many pieces there may be, where they start and the mode, and it may ask the host. No step of the rest of the pass, and none of the save, touches one of these words. So the pass
# ends as without it (../../Machine/proofs/blind.bend, goes and words).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/marks.bend as Mx
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_then.bend as At
import ../../Machine/proofs/touched.bend as Td
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/blind.bend as Bl
import ../../Machine/proofs/blind_text.bend as Bt
import ./lanes_lane.bend as L

# The code
# --------

def Clear.code() -> Sh.Code:
  Ma.Let(G.Goes(), G.K(0), Ma.End())

def Late.code() -> Sh.Code:
  G.Top.late()

# the value of the operation goes to its place
def Give.code() -> Sh.Code:
  Sh.Code.if{Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(6)), Sh.Code.if{Ma.Eq(Ma.V(Ma.Ok()), Ma.Shr(Ma.V(Ma.Code()), 7)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PD())), Ma.End()), Ma.End(), Ma.End()},
    Sh.Code.if{Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given()}, Ma.End()}

def Last.code() -> Sh.Code:
  Ma.Let(Ma.Pc(), G.V(Ma.Next()), Sh.Code.if{G.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(G.V(Ma.Left()), G.K(1)), Ma.End()), Ma.Let(Ma.Run(), G.K(0), Ma.End()), Ma.End()})

# which words
# -----------

type Spot is Data:
  Spot{r: Nat, w: U32}

def Spots() -> List<&2, Spot>:
  [Spot{0n, 0}, Spot{0n, 3}, Spot{0n, 4}, Spot{1n, G.At.mode()}, Spot{1n, G.At.base()}, Spot{1n, G.At.many()}]

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Clean(+c: Sh.Code, +ks: Bt.Facts(), +links: Nat, +r: Nat, +w: U32) -> Bool:
  Td.Code.leaves(G.Group.slice(c), Con{G.Base(), Con{G.Rel(), Bt.Vars(ks)}}) && Bt.Clear(Td.Code.sites(c, Nil{}), ks, links, r, w)

# for all values under n of the variable i
def Under(n: Nat, +i: U32, +c: Sh.Code, +links: Nat, +r: Nat, +w: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n++p:
      Clean(c, [Bt.Fact{i, Gr.U(p)}], links, r, w) && Under(p, i, c, links, r, w)

def Skips.code() -> Sh.Code:
  Ma.Let(G.T(), Ma.Eq(G.Entry.rec(G.V(G.Fc())), G.K(0)), Ma.End())

def Good.at(+links: Nat, +r: Nat, +w: U32) -> Bool:
  Clean(Clear.code(), Nil{}, links, r, w) && (Under(25n, G.Ent(), Late.code(), links, r, w) && (Clean(Ma.Floats(), Nil{}, links, r, w) && (Clean(Last.code(), Nil{}, links, r, w) && (Clean(Ma.Machine.save(), Nil{}, links, r, w) && (Under(8n, G.Fc(), Skips.code(), links, r, w) && Clean(L.Kept.code(), Nil{}, links, r, w))))))

def Good(ws: List<&2, Spot>, +links: Nat) -> Bool:
  match ws:
    case Nil{}:
      True{}
    case Con{Spot{+r, +w}, rest}:
      Good.at(links, r, w) && Good(rest, links)

def good(+links: Nat) -> Yes(Good(Spots(), links)):
  {==}
