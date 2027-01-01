# A turn that is a jump that is sure aims
# =======================================
#
# Aimed of ./lanes_aims.bend has two cases: the last turn of an arrival is no sure jump, or it aims. LEMMA sure: when it is one, only the second is left, since a turn from a machine is a sure jump or not, whatever its other variables are.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/run.bend as R
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_aims.bend as Ai
import ./lanes_behind_sure.bend as Su
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr

def Mu() -> Data:
  Maybe<&2, U32>

def value.not(-X: Type, +ws: Tr.Vs(), +u: Mm.Buffers, +x: U32, +a: R.Is(N.Sure(), ws, u, x), +n: {U32.is_ne(x, 0) == False{} : Bool}, h: Su.Leaps(ws, u)) -> X:
  match h:
    case Tuple{+y, Tuple{+b, +m}}:
      K.ff(X, Equal.trans(Bool, False{}, U32.is_ne(x, 0), True{}, Equal.sym(Bool, U32.is_ne(x, 0), False{}, n), (%Equal.sym(U32, x, y, K.some.inj(U32, x, y, Equal.trans(Mu(), Some{x}, Me.Exp.eval(N.Sure(), 0, ws, u), Some{y}, Equal.sym(Mu(), Me.Exp.eval(N.Sure(), 0, ws, u), Some{x}, a), b))) : {U32.is_ne(_, 0) == True{} : Bool}; m)))

def jumps.not(-X: Type, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, h: Tr.Jumps(True{}, two, d, v), k: Tr.Jumps(False{}, two, d, v)) -> X:
  match h k:
    case Tuple{+vs, Tuple{+ws, Tuple{+u, Tuple{+x, Tuple{+f, Tuple{Tuple{_, +r}, Tuple{+a, +n}}}}}}} Tuple{+us, Tuple{+xs, Tuple{+w, Tuple{+y, Tuple{+f2, Tuple{Tuple{_, +r2}, Tuple{+b, +m}}}}}}}:
      value.not(X, xs, w, y, b, m, Su.leaps(two, d, vs, us, v, ws, u, xs, w, f, f2, r, r2, (x, (a, n))))

# LEMMA
def sure(+g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +k: Tr.Jumps(True{}, N.Prog.two(g), d, v), h: Ai.Aimed(g, d, v)) -> Ai.Aims(Ai.Top(g), d, v):
  match h:
    case Inl{f}:
      jumps.not(Ai.Aims(Ai.Top(g), d, v), N.Prog.two(g), d, v, k, f)
    case Inr{+a}:
      a
