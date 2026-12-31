# The collector in bulk: what a turn of it does
# =============================================
#
# ../group.bend does the work of Rt.scan and Rt.slide (Compiler/Runtime/lanes.bend) some words in a turn. Here are the two functions
# as steps on the cells, one word in a step, and what a turn of Slide.bulk and of Scan.bulk is in these steps. An address counts
# bytes; the cells are the buffer 1, with two words of 32 bits for a word of the runtime. The functions end when there is no step more.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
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

# the cells, the end of the old space, the local, and whether the last word of the old space comes first, as the
# step before made it longer
type Scan is Data:
  Scan{m: Mm.Buffers, top: U32, x: U32, last: Bool}

# the size of the cell with the first word f that w points to, in words
def Two.size(w: Two, f: Two) -> U32:
  match w f:
    case Two{_, +h} Two{_, g}:
      Me.Pick(U32.and(h, 15), U32.and(h, 15), O.Right(g, 13n))

def Two.is_fwd(f: Two) -> Bool:
  match f:
    case Two{_, h}:
      U32.is_eq(O.Right(h, 7n), Wo.Kind.fwd())

# copy n words from a to b
def Copy(n: Nat, +m: Mm.Buffers, +a: U32, +b: U32) -> Maybe<&2, Mm.Buffers>:
  match n:
    case 0n:
      Some{m}
    case 1n+p:
      Maybe.bind(&2, Two, Mm.Buffers, Cell.get(m, a), w => Maybe.bind(&2, Mm.Buffers, Mm.Buffers, Cell.set(m, b, w), +r => Copy(p, r, U32.add(a, 8), U32.add(b, 8))))

# the word w at a points to a cell whose first word is f: move this cell to top, or find where it is. x: the local after this
def Scan.move(+m: Mm.Buffers, +a: U32, +w: Two, +f: Two, +top: U32, +x: U32) -> Maybe<&2, Scan>:
  +n = Two.size(w, f)
  Bool.pick(Maybe<&2, Scan>, Two.is_fwd(f), Maybe.map(&2, Mm.Buffers, Scan, r => Scan{r, top, x, False{}}, Cell.set(m, a, Two.with(w, Two.low(f)))),
    Maybe.bind(&2, Mm.Buffers, Scan, Copy(U32.to_nat(n), m, Two.low(w), top), +c => Maybe.bind(&2, Mm.Buffers, Scan, Cell.set(c, Two.low(w), Two{top, Wo.High(Wo.Kind.fwd(), 0)}),
      +d => Maybe.map(&2, Mm.Buffers, Scan, r => Scan{r, U32.add(top, O.Left(n, 3n)), x, True{}}, Cell.set(d, a, Two.with(w, top))))))

# look at the word at a
def Scan.see(+m: Mm.Buffers, +a: U32, +from: U32, +to: U32, +top: U32, +x: U32) -> Maybe<&2, Scan>:
  Maybe.bind(&2, Two, Scan, Cell.get(m, a), +w => Bool.pick(Maybe<&2, Scan>, Two.within(w, from, to), Maybe.bind(&2, Two, Scan, Cell.get(m, Two.low(w)), +f => Scan.move(m, a, w, f, top, x)), Some{Scan{m, top, x, False{}}}))

# a step of the function: the last word of the old space when it just got longer (Rt.follow), else the word at the local
def Scan.step(s: Scan, +from: U32, +to: U32) -> Maybe<&2, Scan>:
  match s:
    case Scan{+m, +top, +x, last}:
      Bool.pick(Maybe<&2, Scan>, last, Scan.see(m, U32.sub(top, 8), from, to, top, x), Scan.see(m, x, from, to, top, U32.add(x, 8)))

def Scan.more(s: Scan) -> Bool:
  match s:
    case Scan{_, top, x, last}:
      Bool.or(last, U32.is_lt(x, top))

def Scan.steps(n: Nat, +s: Scan, +from: U32, +to: U32) -> Maybe<&2, Scan>:
  match n:
    case 0n:
      Some{s}
    case 1n+p:
      Bool.pick(Maybe<&2, Scan>, Scan.more(s), Maybe.bind(&2, Scan, Scan, Scan.step(s, from, to), +r => Scan.steps(p, r, from, to)), Some{s})

# What a turn of Scan.bulk keeps in the slice between turns: how many words are still to copy, from where, to where, and
# whether the last word comes next. With words still to copy, the state of the function is the one after they are copied
type Scan.kept is Data:
  Scan.kept{many: U32, a: U32, b: U32, last: U32}

def Scan.after(k: Scan.kept, +m: Mm.Buffers, +top: U32, +x: U32) -> Maybe<&2, Scan>:
  match k:
    case Scan.kept{n, +a, +b, l}:
      Maybe.map(&2, Mm.Buffers, Scan, r => Scan{r, top, x, U32.is_ne(l, 0)}, Copy(U32.to_nat(n), m, a, b))

def Both(-A: Type, -B: Type) -> Type:
  Sigma<&1, &1, A, _ => B>

# the same words in the buffer 1
def Cells.same(+m: Mm.Buffers, +n: Mm.Buffers) -> Type:
  @+i: U32 -> {Me.Read(m, 1, i) == Me.Read(n, 1, i) : Maybe<&2, U32>}

def Scan.like(a: Scan, b: Scan) -> Type:
  match a b:
    case Scan{+m, top, x, last} Scan{+n, top2, x2, last2}:
      Both({[top, x] == [top2, x2] : List<&2, U32>}, Both({last == last2 : Bool}, Cells.same(m, n)))

# control says so: the local, Reg.from, Reg.to and Reg.top, and the four words of the slice, which starts at rel
def Scan.has(+m: Mm.Buffers, +fp: U32, +rel: U32, +from: U32, +to: U32, +top: U32, +x: U32, k: Scan.kept) -> Data:
  match k:
    case Scan.kept{+n, +a, +b, +l}:
      K.P2(K.P2({Me.Read(m, 0, Local(fp, 0)) == Some{x} : Maybe<&2, U32>}, K.P2({Me.Read(m, 0, 20) == Some{from} : Maybe<&2, U32>}, K.P2({Me.Read(m, 0, 22) == Some{to} : Maybe<&2, U32>}, {Me.Read(m, 0, 24) == Some{top} : Maybe<&2, U32>}))),
        K.P2({Me.Read(m, 0, U32.add(rel, Gr.At.follow())) == Some{l} : Maybe<&2, U32>}, K.P2({Me.Read(m, 0, U32.add(rel, Gr.At.copy())) == Some{n} : Maybe<&2, U32>},
          K.P2({Me.Read(m, 0, U32.add(rel, U32.add(Gr.At.copy(), 1))) == Some{a} : Maybe<&2, U32>}, {Me.Read(m, 0, U32.add(rel, U32.add(Gr.At.copy(), 2))) == Some{b} : Maybe<&2, U32>}))))

# the word i of control is one that a turn of Scan.bulk may write
def Scan.writes(+fp: U32, +rel: U32, +i: U32) -> Bool:
  Bool.or(U32.is_eq(i, Local(fp, 0)), Bool.or(U32.is_eq(i, 24), Bool.and(U32.is_ge(i, U32.add(rel, Gr.At.follow())), U32.is_lt(i, U32.add(rel, U32.add(Gr.At.copy(), 3))))))

def Kept.many(k: Scan.kept) -> U32:
  match k:
    case Scan.kept{n, _, _, _}:
      n

# whether a turn of Scan.bulk is the last one: nothing is left to copy, and the function has no step more
def Scan.ends(k: Scan.kept, s: Scan) -> Bool:
  Bool.and(U32.is_eq(Kept.many(k), 0), Bool.not(Scan.more(s)))

# What the turn needs of the memory: the range from .. to and the old space are apart, and
# the old space has room up to the address end, for the words that are still to copy too
def Scan.fits(+from: U32, +to: U32, +old: U32, +top: U32, +end: U32, k: Scan.kept) -> Data:
  match k:
    case Scan.kept{+n, +a, +b, _}:
      K.P2(K.P2({Bool.or(U32.is_le(to, old), U32.is_le(end, from)) == True{} : Bool}, {Nat.is_le(Nat.add(U32.to_nat(top), Nat.mul(8n, U32.to_nat(64))), U32.to_nat(end)) == True{} : Bool}),
        {Bool.or(U32.is_eq(n, 0), Bool.and(U32.is_ge(a, from), Bool.and(Nat.is_le(Nat.add(U32.to_nat(a), Nat.mul(8n, U32.to_nat(n))), U32.to_nat(to)), Nat.is_eq(Nat.add(U32.to_nat(b), Nat.mul(8n, U32.to_nat(n))), U32.to_nat(top))))) == True{} : Bool})

# the next instruction: this one again, or the first one of the function when it has no step more. A turn that sees the end only
# with its last step comes back once more
def Scan.goes(ws: List<&2, U32>, +pc: U32, k: Scan.kept, s: Scan) -> Data:
  Either<&2, &2, V(ws, Ma.Next(), pc), K.P2(V(ws, Ma.Next(), U32.add(pc, 4)), {Scan.ends(k, s) == True{} : Bool})>

# each cell in from .. to that a word points to ends there, and has 1 to 64 words
def Scan.sized(+m: Mm.Buffers, +from: U32, +to: U32) -> Type:
  @+a: U32 -> @+w: Two -> @+f: Two -> @g: {Cell.get(m, a) == Some{w} : Maybe<&2, Two>} -> @i: {Two.within(w, from, to) == True{} : Bool} -> @c: {Cell.get(m, Two.low(w)) == Some{f} : Maybe<&2, Two>} -> @o: {Two.is_fwd(f) == False{} : Bool} ->
    {Bool.and(Nat.is_lt(0n, U32.to_nat(Two.size(w, f))), Bool.and(U32.is_le(Two.size(w, f), 64), Nat.is_le(Nat.add(U32.to_nat(Two.low(w)), Nat.mul(8n, U32.to_nat(Two.size(w, f)))), U32.to_nat(to)))) == True{} : Bool}

# the variables but those that a turn of Scan.bulk uses for itself, and the place of the next instruction
def Scan.rest(vs: List<&2, U32>) -> List<&2, U32>:
  Zero(Zero(Zero(Zero(Zero(Slide.rest(vs), Gr.CH()), Gr.T()), Gr.T2()), Gr.U0()), Gr.CL())

# where a turn of Scan.bulk ends: the variables ws and the buffers m2, with top2, x2 and k2 in control. s: where the function is after
# some of its steps from s0
def Scan.end(+vs: List<&2, U32>, +ws: List<&2, U32>, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: U32, +rel: U32, +pc: U32, +from: U32, +to: U32, +s0: Scan) -> Type:
  Sigma<&1, &1, Nat, +n => Sigma<&1, &1, Scan, +s => Sigma<&1, &1, Scan, +s2 => Sigma<&1, &1, U32, +top2 => Sigma<&1, &1, U32, +x2 => Sigma<&1, &1, Scan.kept, +k2 =>
    Both({Scan.steps(n, s0, from, to) == Some{s} : Maybe<&2, Scan>}, Both({Scan.after(k2, m2, top2, x2) == Some{s2} : Maybe<&2, Scan>}, Both(Scan.like(s, s2),
      Both(Scan.has(m2, fp, rel, from, to, top2, x2, k2), Both(Both(Scan.goes(ws, pc, k2, s2), {Scan.rest(ws) == Scan.rest(vs) : List<&2, U32>}),
        @+i: U32 -> @o: {Scan.writes(fp, rel, i) == False{} : Bool} -> {Me.Read(m2, 0, i) == Me.Read(m, 0, i) : Maybe<&2, U32>})))))>>>>>>

# A turn of Scan.bulk goes some steps of Rt.scan, with Rt.follow and Rt.move in it, but for the words of a large cell that it copies in later
# turns. When it comes to the end, it goes on with the code of the function, at a place where no word is left. The first turn of a scan has to
# find 0 in the words of the slice: k is Scan.kept{0, a, b, 0} then
def Scan.turn() -> Type:
  @+vs: List<&2, U32> -> @+m: Mm.Buffers -> @+fp: U32 -> @+rel: U32 -> @+pc: U32 -> @+from: U32 -> @+to: U32 -> @+old: U32 -> @+top: U32 -> @+end: U32 -> @+x: U32 -> @+k: Scan.kept -> @+s0: Scan ->
  @free: {Bool.and(Local.is_free(fp, 0), Bool.and(U32.is_lt(24, U32.add(rel, Gr.At.follow())), Bool.and(U32.is_lt(rel, U32.add(rel, 128)), Bool.not(Bool.and(U32.is_ge(Local(fp, 0), rel), U32.is_lt(Local(fp, 0), U32.add(rel, 128))))))) == True{} : Bool} ->
  @has: Scan.has(m, fp, rel, from, to, top, x, k) -> @fits: Scan.fits(from, to, old, top, end, k) -> @sized: Scan.sized(m, from, to) ->
  @vars: K.P2(V(vs, Ma.Fp(), fp), K.P2(V(vs, Gr.Rel(), rel), V(vs, Ma.Pc(), pc))) -> @size: {Nat.is_lt(U32.to_nat(Gr.Vars()), List.length(&2, U32, vs)) == True{} : Bool} ->
  @start: {Scan.after(k, m, top, x) == Some{s0} : Maybe<&2, Scan>} -> @run: {Maybe.is_some(&2, Me.St, R.Run(Gr.Scan.bulk(), 0, 0, vs, m)) == True{} : Bool} ->
    Sigma<&1, &1, List<&2, U32>, +ws => Sigma<&1, &1, Mm.Buffers, +m2 => Both({R.Run(Gr.Scan.bulk(), 0, 0, vs, m) == Some{Me.St{ws, m2}} : R.End()}, Scan.end(vs, ws, m, m2, fp, rel, pc, from, to, s0))>>
