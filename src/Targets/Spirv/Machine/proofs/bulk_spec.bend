# The collector in bulk: what a turn of it does
# =============================================
#
# ../group.bend does the work of Rt.scan and Rt.slide (Compiler/Runtime/lanes.bend) some words in a turn. Here is Rt.slide
# as steps on the cells, one word in a step, and what a turn of Slide.bulk is in these steps. For Rt.scan see ../../Link/proofs/turn_spec.bend.
# An address counts bytes; the cells are the buffer 1, with two words of 32 bits for a word of the runtime.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../../shared/word.bend as Wo
import ../impl.bend as Ma
import ../group.bend as Gr
import ./run.bend as R
import ./tail.bend as T
import ./operand.bend as O

# Words
# -----

type Two is Data:
  Two{l: U32, h: U32}

def Two.of(l: Maybe<&2, U32>, h: Maybe<&2, U32>) -> Maybe<&2, Two>:
  match l h:
    case Some{x} Some{y}:
      Some{Two{x, y}}
    case _ _:
      None{}

# the word at the address a
def Cell.get(+m: Mm.Buffers, +a: U32) -> Maybe<&2, Two>:
  Two.of(Me.Read(m, 1, O.Right(a, 2n)), Me.Read(m, 1, U32.add(O.Right(a, 2n), 1)))

def Cell.set(+m: Mm.Buffers, +a: U32, w: Two) -> Maybe<&2, Mm.Buffers>:
  match w:
    case Two{l, +h}:
      T.Puts(m, 1, O.Right(a, 2n), l, h)

# whether w points to a cell from lo on and before hi
def Two.within(w: Two, +lo: U32, +hi: U32) -> Bool:
  match w:
    case Two{+l, h}:
      Bool.and(U32.is_ne(U32.and(h, 32), 0), Bool.and(U32.is_ge(l, lo), U32.is_lt(l, hi)))

def Two.with(w: Two, l: U32) -> Two:
  match w:
    case Two{_, h}:
      Two{l, h}

def Two.low(w: Two) -> U32:
  match w:
    case Two{l, _}:
      l

# Rt.slide
# --------

# the word w, when the words from x on go down to y: a pointer to them goes down as much
def Slide.moved(+w: Two, +to: U32, +top: U32, x: U32, y: U32) -> Two:
  Bool.pick(Two, Two.within(w, to, top), Two.with(w, U32.sub(Two.low(w), U32.sub(x, y))), w)

# the cells, and the two locals
type Slide is Data:
  Slide{m: Mm.Buffers, x: U32, y: U32}

def Slide.step(s: Slide, +to: U32, +top: U32) -> Maybe<&2, Slide>:
  match s:
    case Slide{+m, +x, +y}:
      Maybe.bind(&2, Two, Slide, Cell.get(m, x), +w => Maybe.map(&2, Mm.Buffers, Slide, n => Slide{n, U32.add(x, 8), U32.add(y, 8)}, Cell.set(m, y, Slide.moved(w, to, top, x, y))))

def Slide.more(s: Slide, top: U32) -> Bool:
  match s:
    case Slide{_, x, _}:
      U32.is_lt(x, top)

# at most n steps: none after the end of the old space
def Slide.steps(n: Nat, +s: Slide, +to: U32, +top: U32) -> Maybe<&2, Slide>:
  match n:
    case 0n:
      Some{s}
    case 1n+p:
      Bool.pick(Maybe<&2, Slide>, Slide.more(s, top), Maybe.bind(&2, Slide, Slide, Slide.step(s, to, top), +r => Slide.steps(p, r, to, top)), Some{s})

# Variables
# ---------

def V(vs: List<&2, U32>, +i: U32, +x: U32) -> Data:
  {Me.At(U32, vs, i, 0) == Some{x} : Maybe<&2, U32>}

def Zero(vs: List<&2, U32>, +i: U32) -> List<&2, U32>:
  Me.With(U32, vs, i, 0, 0)

# the variables but those that a turn of Slide.bulk uses for itself, and the place of the next instruction
def Slide.rest(vs: List<&2, U32>) -> List<&2, U32>:
  Zero(Zero(Zero(Zero(Zero(vs, Gr.KL()), Gr.KF()), Gr.GL()), Gr.GH()), Ma.Next())

# the address of the local i of the frame fp, in control
def Local(+fp: U32, i: U32) -> U32:
  O.Left(U32.add(fp, i), 1n)

# the local i of the frame fp is not a register that the collector uses: no write to it changes one
def Local.is_free(+fp: U32, +i: U32) -> Bool:
  +w = Local(fp, i)
  Bool.not(Bool.or(U32.is_eq(w, 20), Bool.or(U32.is_eq(w, 22), U32.is_eq(w, 24))))

# control says so: the locals x and y, Reg.to and Reg.top
def Slide.has(+m: Mm.Buffers, +fp: U32, +x: U32, +y: U32, +to: U32, +top: U32) -> Data:
  K.P2(K.P2({Me.Read(m, 0, Local(fp, 0)) == Some{x} : Maybe<&2, U32>}, {Me.Read(m, 0, Local(fp, 1)) == Some{y} : Maybe<&2, U32>}),
    K.P2({Me.Read(m, 0, 22) == Some{to} : Maybe<&2, U32>}, {Me.Read(m, 0, 24) == Some{top} : Maybe<&2, U32>}))

# m with the locals x and y
def Slide.locals(m: Mm.Buffers, +fp: U32, +x: U32, +y: U32) -> Maybe<&2, Mm.Buffers>:
  Maybe.bind(&2, Mm.Buffers, Mm.Buffers, Me.Write(m, 0, Local(fp, 0), x), +n => Me.Write(n, 0, Local(fp, 1), y))

# A turn of Slide.bulk is 8 steps of Rt.slide, or fewer at the end of the old space, for each number of words, 0 too. It comes back to
# itself as long as there are more, and else goes on with the code of the function, which then finds the end. vs: the variables before; next: the
# instruction after this one; s: the state of the function after the steps, which the cells must have room for
def Slide.turn() -> Type:
  @+vs: List<&2, U32> -> @+m: Mm.Buffers -> @+m2: Mm.Buffers -> @+s: Mm.Buffers -> @+fp: U32 -> @+pc: U32 -> @+next: U32 -> @+x: U32 -> @+y: U32 -> @+x2: U32 -> @+y2: U32 -> @+to: U32 -> @+top: U32 ->
  @free: {Bool.and(Local.is_free(fp, 0), Local.is_free(fp, 1)) == True{} : Bool} -> @has: Slide.has(m, fp, x, y, to, top) -> @vars: K.P2(V(vs, Ma.Fp(), fp), K.P2(V(vs, Ma.Pc(), pc), V(vs, Ma.Next(), next))) -> @size: {Nat.is_lt(U32.to_nat(Gr.Vars()), List.length(&2, U32, vs)) == True{} : Bool} ->
  @steps: {Slide.steps(8n, Slide{m, x, y}, to, top) == Some{Slide{s, x2, y2}} : Maybe<&2, Slide>} -> @locals: {Slide.locals(s, fp, x2, y2) == Some{m2} : Maybe<&2, Mm.Buffers>} ->
    Sigma<&2, &2, List<&2, U32>, +ws => K.P2({R.Run(Gr.Slide.bulk(), 0, 0, vs, m) == Some{Me.St{ws, m2}} : R.End()}, K.P2({Slide.rest(ws) == Slide.rest(vs) : List<&2, U32>}, V(ws, Ma.Next(), Bool.pick(U32, U32.is_lt(x2, top), pc, next))))>

# Rt.scan
# -------

# the size of the cell with the first word f that w points to, in words
def Two.size(w: Two, f: Two) -> U32:
  match w f:
    case Two{_, +h} Two{_, g}:
      Me.Pick(U32.and(h, 15), U32.and(h, 15), O.Right(g, 13n))

def Two.is_fwd(f: Two) -> Bool:
  match f:
    case Two{_, h}:
      U32.is_eq(O.Right(h, 7n), Wo.Kind.fwd())

def Both(-A: Type, -B: Type) -> Type:
  Sigma<&1, &1, A, _ => B>

# the variables but those that a turn of Scan.bulk uses for itself, and the place of the next instruction
def Scan.rest(vs: List<&2, U32>) -> List<&2, U32>:
  Zero(Zero(Zero(Zero(Zero(Slide.rest(vs), Gr.CH()), Gr.T()), Gr.T2()), Gr.U0()), Gr.CL())
