# Next.law of lanes_solo_call.bend is false at an instruction with a mark
# =======================================================================
#
# The base says that a turn of a walk is at no mark (N.Unmarked), so Next.law says it of each state Stands. But the turns of the first module are Ma.Turn, which goes over a mark as over any other instruction, and the program has marks:
# at the start of each function that has a form for many lanes (Words.left of ../group.bend, the number 3), so at a call itself, and at the start of Rt.scan and Rt.slide (Bulk.words there), so in each collection. LEMMA broken: where the lane is
# at a mark behind a call, Next.law gives Empty.
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_live.bend as V
import ./lanes_boots.bend as B
import ./lanes_walk_more.bend as Wm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import Base
import ./lanes_solo_call.bend as Ca

# the code word where the machine is has the mark
def Noted(z: S.Cpu, +v: Mm.Buffers) -> Data:
  match z:
    case S.Cpu{+pc, _, _, _, _}:
      Sigma<&2, &2, U32, k => K.P2({Me.Read(v, 3, pc) == Some{k} : Maybe<&2, U32>}, {U32.and(k, 255) == 189 : U32})>

def or(a: Maybe<&2, U32>, +d: U32) -> U32:
  match a:
    case None{}:
      d
    case Some{+x}:
      x

def noted(z: S.Cpu, +v: Mm.Buffers, p: Wm.Plain(z, v), h: Noted(z, v)) -> Empty:
  match z p h:
    case S.Cpu{+pc, _, _, _, _} Tuple{+k, Tuple{+r, +n}} Tuple{+j, Tuple{+q, +m}}:
      +e : {k == j : U32} = Equal.cong(Maybe<&2, U32>, U32, x => or(x, 0), Some{k}, Some{j}, Equal.trans(Maybe<&2, U32>, Some{k}, Me.Read(v, 3, pc), Some{j}, Equal.sym(Maybe<&2, U32>, Me.Read(v, 3, pc), Some{k}, r), q))
      K.ft(Empty, Equal.trans(Bool, True{}, U32.is_eq(U32.and(k, 255), 189), False{}, (%Equal.sym(U32, k, j, e) : {True{} == U32.is_eq(U32.and(_, 255), 189) : Bool}; (%Equal.sym(U32, U32.and(j, 255), 189, m) : {True{} == U32.is_eq(_, 189) : Bool}; {==})), n))

def alone(+z: S.Cpu, +vs: B.Vars(), +v: Mm.Buffers, h: Ca.Alone(z, vs, v)) -> Wm.Plain(z, v):
  (_, p) = h
  p

def broken.of(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +m: Ca.Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers, +vs: B.Vars(), +i: U32, +h: Noted(z, v),
  t: Sigma<B.Vars(), ws => Sigma<S.Cpu, y => Sigma<Mm.Buffers, w => Sigma<U32, q => Gc.And(Ca.Turns(N.Prog.two(g), i, vs, v, ws, y, w, q), Ca.Alone(z, vs, v)) & Either<Ca.Stays(g, m, x, hs, ws, y, w), B.Arrives(g, fx, s, y, w)>>>>>) -> Empty:
  (+ws, (+y, (+w, (+q, ((_, a), _))))) = t
  noted(z, v, alone(z, vs, v, a), h)

# LEMMA
def broken(n: Ca.Next.law(), +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers, +vs: B.Vars(), +i: U32, never: V.Never(N.Prog.blocks(g), s), st: Ca.Stand(g, fx, s, c, m, x, hs, z, v), o: S.Control.is(v, 0, 0), r: B.Runs(vs, N.Prog.two(g), z, i), +h: Noted(z, v)) -> Empty:
  broken.of(g, fx, s, m, x, hs, z, v, vs, i, h, n(g)(fx)(s)(c)(m)(x)(hs)(z)(v)(vs)(i)(never)(st)(o)(r))
