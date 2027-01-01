# From a call to the state behind it
# ==================================
#
# Came of lanes_boots.bend says that the first lane was at a call some steps ago. In the first module each step of a way is one turn, and the way ends at the call, so no step is left, or only an answer of the host, which no turn reads (Mute). LEMMA came:
# the turn goes on behind the call (Stands), or it is over there (Over).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Sx
import ../../Model/shared/memory.bend as Mm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ./lanes_main.bend as Mn
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as A
import ./lanes_track.bend as Tk
import ./lanes_unasked.bend as Qu
import ./lanes_rides.bend as Ri
import ./lanes_solo_call.bend as Ca

# the steps move no machine
def still(r: Tk.Acts(), +ho: Bool, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +f: {B.Acts.fine(r, True{}, ho) == True{} : Bool}, h: Qu.Track(r, two, z, v, y, w, hs)) -> {y == z : S.Cpu}:
  match r h:
    case Nil{} Tuple{e, _}:
      e
    case Con{Tk.Act.turn{}, _} _:
      K.ff({y == z : S.Cpu}, f)
    case Con{Tk.Act.bulk{_, _}, _} _:
      K.ff({y == z : S.Cpu}, f)
    case Con{Tk.Act.host{+u}, +rest} Tuple{+z1, Tuple{+v1, Tuple{+gs, Tuple{+ks, Tuple{Tuple{Tuple{Tuple{+e, _}, _}, _}, Tuple{_, t}}}}}}:
      Equal.trans(S.Cpu, y, z1, z, still(rest, True{}, two, z1, v1, y, w, ks, K.and.r(Bool.not(ho), B.Acts.fine(rest, True{}, True{}), f), t), e)

def went(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, co: Ca.Home(g, fx, v), h: Gc.Alt(Ca.Fresh.walk(g, fx, s, z, v), Ca.Over.walk(g, fx, s, z, v))) -> Gc.Alt(Ca.Stands(g, fx, s, z, v), Ca.Over(g, fx, s, z, v)):
  match h:
    case Inl{h}:
      Inl{(co, Ca.fresh.walk(g, fx, s, z, v, h))}
    case Inr{+h}:
      Inr{(co, (Ca.over.zero(g, fx, s, z, v, h), h))}

# LEMMA
def came(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), co: B.Code.there(g, fx, v), +m: Ca.Sized(N.Prog.two(g), v), h: B.Came(True{}, g, fx, s, z, v)) -> Gc.Alt(Ca.Stands(g, fx, s, z, v), Ca.Over(g, fx, s, z, v)):
  (_, (+z0, (+v0, ((pl, (+r, (+hs, ((+f, +rd), t)))), a)))) = h
  %Equal.sym(S.Cpu, z, z0, still(r, False{}, N.Prog.two(g), z0, v0, z, v, hs, f, t)) : Gc.Alt(Ca.Stands(g, fx, s, _, v), Ca.Over(g, fx, s, _, v))
  went(g, fx, s, z0, v, (co, m), Ca.over.on(g, fx, s, z0, v0, v, fw, rd, Ca.entered(g, fx, s, z0, v0, pl, Ca.rides.size(N.Prog.two(g), v0, v, rd, K.p2.fst({W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(N.Prog.two(g)))} : Maybe<&2, U32>}, Gc.And(B.Memory(v), Mn.Whole(v, 2)), m)), a)))
