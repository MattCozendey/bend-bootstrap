# A turn that may not write the words of the checkpoint leaves them
# =================================================================
#
# Touches of ../../Machine/proofs/turn_touches.bend says which words a turn may write. LEMMA marks: when none of its zones may write the words Marks of lanes_ground_turn.bend in the slice of the first lane, these are as before, which
# is what within and called of lanes_goes.bend ask of the control.

import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_state.bend as S
import ./lanes_ground.bend as E
import ./lanes_ground_turn.bend as Tu

# no zone may write the links js of the first lane
def Spared(js: List<&2, U32>, +zs: Zo.Zones(), +two: Nat) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+i, rest}:
      Gc.And({Tt.Writes(zs, 0, U32.add(Gr.U(Sl.Slice.links(two)), i)) == False{} : Bool}, Spared(rest, zs, two))

def link(+v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +i: U32, h: Sp.Same(v, w, 0, U32.add(Gr.U(Sl.Slice.links(two)), i))) -> {S.Link(w, two, i) == S.Link(v, two, i) : Maybe<&2, U32>}:
  (a, _) = h
  a

def links(js: List<&2, U32>, +n: U32, +x: Me.St, +y: Me.St, +zs: Zo.Zones(), +two: Nat, +run: {Me.Code.run(Pa.Pass(), n, 0, 0, C.St.vs(x), C.St.bs(x)) == Some{y} : Maybe<&2, Me.St>}, +t: Tt.Touches(n, x, zs), h: Spared(js, zs, two)) -> E.Links.same(js, C.St.bs(x), C.St.bs(y), two):
  match js h:
    case Nil{} _:
      Unit{}
    case Con{+i, rest} Tuple{o, g}:
      (link(C.St.bs(x), C.St.bs(y), two, i, Tt.stays(n, x, y, zs, 0, U32.add(Gr.U(Sl.Slice.links(two)), i), run, t, o)), links(rest, n, x, y, zs, two, run, t, g))

# LEMMA
def marks(+n: U32, +x: Me.St, +y: Me.St, +zs: Zo.Zones(), +two: Nat, +run: {Me.Code.run(Pa.Pass(), n, 0, 0, C.St.vs(x), C.St.bs(x)) == Some{y} : Maybe<&2, Me.St>}, +t: Tt.Touches(n, x, zs), h: Spared(Tu.Marks(), zs, two)) -> E.Links.same(Tu.Marks(), C.St.bs(x), C.St.bs(y), two):
  links(Tu.Marks(), n, x, y, zs, two, run, t, h)
