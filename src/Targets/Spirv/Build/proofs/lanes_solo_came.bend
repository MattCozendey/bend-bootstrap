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
import ./lanes_done_fives.bend as Fv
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

# the word 5 is 0 at a call
def five(g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, a: B.Arrives(g, fx, s, z, v)) -> S.Control.is(v, 5, 0) & B.Arrives(g, fx, s, z, v):
  match g z a:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+c, Tuple{co, Tuple{he, Tuple{su, Tuple{st, Tuple{sc, Tuple{+m, Tuple{+x, Tuple{+w, Tuple{Tuple{+bank, Tuple{+at, Tuple{+ws, Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, Tuple{a6, Tuple{a7, Tuple{a8, Tuple{a9, Tuple{b1, Tuple{b2, Tuple{Tuple{b3, +b5}, b6}}}}}}}}}}}}}}}, rest}}}}}}}}}}:
      (b5, (c, (co, (he, (su, (st, (sc, (m, (x, (w, ((bank, (at, (ws, (a1, (a2, (a3, (a4, (a5, (a6, (a7, (a8, (a9, (b1, (b2, ((b3, b5), b6))))))))))))))), rest)))))))))))

# the way ends at the lane itself, for in the first module the word 5 stays 0
def rides(+two: Nat, +v0: Mm.Buffers, +e: Mm.Buffers, +v: Mm.Buffers, +f: A.Fits(two), +h: Qu.Rides(two, v0, e), x: B.Fives(two, e, v), a0: S.Control.is(v0, 5, 0), av: S.Control.is(v, 5, 0)) -> Qu.Rides(two, v0, v):
  Ri.then(two, v0, e, v, f, h, Fv.back(two, e, v, f, x, Ri.low(two, v0, e, 5n, 0, {==}, {==}, h, a0), av))

def came.at(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), co: B.Code.there(g, fx, v), +m: Ca.Sized(N.Prog.two(g), v), +v0: Mm.Buffers, pl: S.Placed(z), +rd: Qu.Rides(N.Prog.two(g), v0, v), a: B.Arrives(g, fx, s, z, v0)) -> Gc.Alt(Ca.Stands(g, fx, s, z, v), Ca.Over(g, fx, s, z, v)):
  went(g, fx, s, z, v, (co, m), Ca.over.on(g, fx, s, z, v0, v, fw, rd, Ca.entered(g, fx, s, z, v0, pl, Ca.rides.size(N.Prog.two(g), v0, v, rd, K.p2.fst({W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(N.Prog.two(g)))} : Maybe<&2, U32>}, Gc.And(B.Memory(v), Mn.Whole(v, 2)), m)), a)))

def came.on(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), co: B.Code.there(g, fx, v), +m: Ca.Sized(N.Prog.two(g), v), av: S.Control.is(v, 5, 0), +v0: Mm.Buffers, +e: Mm.Buffers, pl: S.Placed(z), x: B.Fives(N.Prog.two(g), e, v), +rd: Qu.Rides(N.Prog.two(g), v0, e), a: S.Control.is(v0, 5, 0) & B.Arrives(g, fx, s, z, v0)) -> Gc.Alt(Ca.Stands(g, fx, s, z, v), Ca.Over(g, fx, s, z, v)):
  (a0, r) = a
  came.at(g, fx, s, z, v, fw, co, m, v0, pl, rides(N.Prog.two(g), v0, e, v, fw, rd, x, a0, av), r)

# LEMMA
def came(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), co: B.Code.there(g, fx, v), +m: Ca.Sized(N.Prog.two(g), v), av: S.Control.is(v, 5, 0), h: B.Came(True{}, g, fx, s, z, v)) -> Gc.Alt(Ca.Stands(g, fx, s, z, v), Ca.Over(g, fx, s, z, v)):
  (_, (+z0, (+v0, ((pl, (+e, (x, (+r, (+hs, ((+f, +rd), t)))))), a)))) = h
  +q = {Equal.sym(S.Cpu, z, z0, still(r, False{}, N.Prog.two(g), z0, v0, z, e, hs, f, t)) : {z0 == z : S.Cpu}}
  came.on(g, fx, s, z, v, fw, co, m, av, v0, e, (%q : S.Placed(_); pl), x, rd, five(g, fx, s, z, v0, (%q : B.Arrives(g, fx, s, _, v0); a)))
