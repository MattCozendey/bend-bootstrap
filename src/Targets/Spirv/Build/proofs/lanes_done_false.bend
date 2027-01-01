# Done.law: the state at the last call says too little of the status
# ===================================================================
#
# UNFINISHED: why the text of Done.law (lanes_x2_laws.bend) is false. N.Works.now says nothing of the word 0 of control when the walk since the call has no open question (N.Status.now), so this word may be 7 there.
# LEMMA seven: Root.now of lanes_boots.bend, which Boots says behind the last call, has no such state, for no number of steps, driver, value and input.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_host.bend as H

def not.seven(m: Maybe<&2, U32>) -> Bool:
  match m:
    case Some{x}:
      Bool.not(U32.is_eq(x, 7))
    case None{}:
      False{}

def at.seven(-P: B.Later(), +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, y: Fs.Turn, h: B.Road.at(P, d, g, fx, s, xs, z, u, 7n, B.Says.gives{y})) -> Empty:
  match y:
    case Fs.Turn.halt{_}:
      h
    case Fs.Turn.ask{_, _}:
      h
    case Fs.Turn.none{}:
      h
    case Fs.Turn.wrong{}:
      h
    case Fs.Turn.more{}:
      h

def road.seven(k: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +keep: Bool, +y: Fs.Turn, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +e: {Sv.Spirv.control(v, 0) == 7 : U32}, +kept: B.Kept(keep, v), h: B.Road(k, d, g, fx, s, keep, B.Says.gives{y}, xs, z, v)) -> Empty:
  match k h:
    case 0n h0:
      h0
    case 1n++p Tuple{_, goes}:
      at.seven(keep2 => o2 => ys => y2 => w => B.Road(p, d, g, fx, s, keep2, o2, ys, y2, w), d, g, fx, s, xs, z, v, y,
        (%e : B.Road.at(keep2 => o2 => ys => y2 => w => B.Road(p, d, g, fx, s, keep2, o2, ys, y2, w), d, g, fx, s, xs, z, v, U32.to_nat(_), B.Says.gives{y}); goes(v)(H.near.refl(keep, N.Prog.two(g), v, kept))))

def own.seven(+two: Nat, +v: Mm.Buffers, +c: S.Control.is(v, 0, 7), h: S.Control.is(v, 0, 4)) -> Empty:
  K.ft(Empty, Equal.cong(Maybe<&2, U32>, Bool, m => not.seven(m), Some{4}, Some{7}, (%h : {_ == Some{7} : Maybe<&2, U32>}; c)))

def kept.of(+v: Mm.Buffers, +q: U32, +c: S.Control.is(v, 0, 7), +cq: S.Control.is(v, 0, q), k: B.Kept(Bool.not(U32.is_eq(q, 0)), v)) -> B.Kept(Bool.not(U32.is_eq(Sv.Spirv.control(v, 0), 0)), v):
  %Equal.sym(U32, Sv.Spirv.control(v, 0), q, H.control(v, 0, q, cq)) : B.Kept(Bool.not(U32.is_eq(_, 0)), v)
  k

# LEMMA
def seven(+k: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +y: Fs.Turn, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +c: S.Control.is(v, 0, 7), h: B.Root.now(False{}, k, d, g, fx, s, B.Says.gives{y}, xs, z, v)) -> Empty:
  match h:
    case Inl{Tuple{Tuple{_, Tuple{+q, Tuple{+cq, Tuple{+kept, _}}}}, road}}:
      road.seven(k, d, g, fx, s, Bool.not(U32.is_eq(Sv.Spirv.control(v, 0), 0)), y, xs, z, v, H.control(v, 0, 7, c), kept.of(v, q, c, cq, kept), road)
    case Inr{Tuple{Tuple{Tuple{_, Tuple{+c4, _}}, _}, _}}:
      own.seven(N.Prog.two(g), v, c, c4)
