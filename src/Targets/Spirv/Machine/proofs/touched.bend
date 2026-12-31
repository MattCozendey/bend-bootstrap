import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./together.bend as T

# Which words a code touches
# ==========================
#
# Touches of ./together.bend says it for one run. This says it for all runs, by the text of the code alone: a site is a place in the text that reads or writes a word, with
# the expression for the number of the word. The solver can compute the sites of a whole shader, and check each of them.

# w: whether it writes
type Site is Data:
  Site{w: Bool, b: U32, i: Sh.Exp}

def Sites() -> Data:
  List<&2, Site>

def Exp.sites(e: Sh.Exp, rest: Sites()) -> Sites():
  match e:
    case Sh.Exp.at{b, +i}:
      Con{Site{False{}, b, i}, Exp.sites(i, rest)}
    case Sh.Exp.op{_, x, y}:
      Exp.sites(x, Exp.sites(y, rest))
    case Sh.Exp.ones{x}:
      Exp.sites(x, rest)
    case Sh.Exp.pick{c, x, y}:
      Exp.sites(c, Exp.sites(x, Exp.sites(y, rest)))
    case _:
      rest

def Code.sites(c: Sh.Code, rest: Sites()) -> Sites():
  match c:
    case Sh.Code.end{}:
      rest
    case Sh.Code.set{_, e, d}:
      Exp.sites(e, Code.sites(d, rest))
    case Sh.Code.put{b, +i, e, d}:
      Con{Site{True{}, b, i}, Exp.sites(i, Exp.sites(e, Code.sites(d, rest)))}
    case Sh.Code.if{t, a, b, d}:
      Exp.sites(t, Code.sites(a, Code.sites(b, Code.sites(d, rest))))
    case Sh.Code.switch{e, cs, d}:
      Exp.sites(e, Code.sites(cs, Code.sites(d, rest)))
    case Sh.Code.case{a, cs}:
      Code.sites(a, Code.sites(cs, rest))

# whether the code never sets the variable v
def Code.leaves(c: Sh.Code, +v: U32) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{u, _, d}:
      Bool.not(U32.is_eq(u, v)) && Code.leaves(d, v)
    case Sh.Code.put{_, _, _, d}:
      Code.leaves(d, v)
    case Sh.Code.if{_, a, b, d}:
      Code.leaves(a, v) && (Code.leaves(b, v) && Code.leaves(d, v))
    case Sh.Code.switch{_, cs, d}:
      Code.leaves(cs, v) && Code.leaves(d, v)
    case Sh.Code.case{a, cs}:
      Code.leaves(a, v) && Code.leaves(cs, v)

def All.leaves(fs: List<&2, U32>, +c: Sh.Code) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{v, rest}:
      Code.leaves(c, v) && All.leaves(rest, c)

# the variables fs are the same in vs and ws
def Kept(fs: List<&2, U32>, +vs: List<&2, U32>, +ws: List<&2, U32>) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{+v, rest}:
      K.P2({Me.At(U32, vs, v, 0) == Me.At(U32, ws, v, 0) : Maybe<&2, U32>}, Kept(rest, vs, ws))

# at some time, when the variables are ws and the buffers ds, the site s is the touch t
def Is(t: T.Touch, s: Site, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers) -> Data:
  match t s:
    case T.Touch{w, b, j} Site{v, c, i}:
      K.P2(K.P2({w == v : Bool}, {b == c : U32}), {Me.Exp.eval(i, n, ws, ds) == Some{j} : Maybe<&2, U32>})

def One.of(ss: Sites(), +t: T.Touch, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers) -> Data:
  match ss:
    case Nil{}:
      Empty
    case Con{s, rest}:
      Either<&2, &2, Is(t, s, n, ws, ds), One.of(rest, t, n, ws, ds)>

# the touch t of the lane n is a site of ss, at a time when the variables fs are what they were in vs
def Reached(+t: T.Touch, +ss: Sites(), +fs: List<&2, U32>, +n: U32, +vs: List<&2, U32>) -> Data:
  Sigma<&2, &2, List<&2, U32>, +ws => Sigma<&2, &2, Mm.Buffers, +ds => K.P2(Kept(fs, vs, ws), One.of(ss, t, n, ws, ds))>>

def All.reached(ts: T.Touches(), +ss: Sites(), +fs: List<&2, U32>, +n: U32, +vs: List<&2, U32>) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{t, rest}:
      K.P2(Reached(t, ss, fs, n, vs), All.reached(rest, ss, fs, n, vs))

# TO PROVE: each touch of a code is one of its sites, and the variables that it never sets are what they were
def Sites.goal(+c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +fs: List<&2, U32>) -> Data:
  All.reached(T.Code.touches(c, n, k, i, vs, m), Code.sites(c, Nil{}), fs, n, vs)
