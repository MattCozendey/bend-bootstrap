import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../Model/impl.bend as Sv
import ../../../../../Shared/shared.bend as Sd
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../checks.bend as Ck
import ../together.bend as T
import ../may_loose.bend as Ls
import ../may_answer.bend as An
import ../may_pages.bend as Pg
import ./model.bend as M

# Steps that touch only the words of control that they may touch
# ==============================================================
#
# As Step and Steps of ./model.bend, but a turn that touches another word (../may.bend) has no next state, and the host may give pages that the program did not ask for (Gift, below). What is shown of these
# steps holds for those with a plain host (free), and each turn of theirs is fine (may).

# When a turn may read the answer of the host, the words 4 and 5: as the first one of its dispatch, where Next is still 0; or while the program has said no request yet. The code of the start reads the answer more than
# once. So behind a request each such read comes right after a dispatch began: in a run with many lanes other words stand there later (Owner.end of ../../group.bend)
def is.none(qs: M.Bytes()) -> Bool:
  match qs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def First(+vs: List<&2, U32>) -> Bool:
  U32.is_eq(Maybe.default(&2, U32, Me.At(U32, vs, Ma.Next(), 0), 1), 0)

def Early(+vs: List<&2, U32>, r: M.Rest) -> Bool:
  First(vs) || is.none(M.Rest.reqs(r))

# Pages that the program did not ask for
# --------------------------------------
#
# The first of many lanes asks the host for more pages by itself, at the end of a dispatch in which the program asked for nothing. The answer goes to the word 34, where the program has how many pages the memory has
# (At.short of ../../group.bend: Owner.end and Owner.start). So between two turns the memory may get longer, and this word greater. The program sees nothing of it before a turn that looks: one that reads this word, or that
# asks for pages of the memory. So here the pages come right before such a turn, when it is the first one of its dispatch. How many: the number of groups in the next round, of which these steps have no other use. Only the host
# M.Unasked gives them. A plain host, that of a program with one lane, does not, and with it these steps are those of the model.

def Rounds() -> Data:
  List<&2, Sv.Spirv.Round>

def Gift(ts: Rounds()) -> Nat:
  match ts:
    case Nil{}:
      0n
    case Con{Sv.Spirv.Round{_, k, _}, _}:
      U32.to_nat(U32{Sd.Word.pad(16n, 16n, k)})

def Rest.rounds(r: M.Rest) -> Rounds():
  match r:
    case M.Rest{ts, _, _, _}:
      ts

# the memory with p pages, and p in the words 34 and 35, a number of 64 bits
def Paged(+m: Mm.Buffers, b: Mm.Buffer, +p: U32) -> Mm.Buffers:
  match b:
    case Mm.Buffer{_, ws, cs}:
      Sv.Spirv.with_control(Sv.Spirv.with_control(Mm.Buffers.with(m, 1, Mm.Buffer{U32.mul(p, 16384), ws, cs}), 34, p), 35, 0)

def Given.at(b: Maybe<&2, Mm.Buffer>, +m: Mm.Buffers, +g: Nat, +most: U32) -> Mm.Buffers:
  match b:
    case None{}:
      m
    case Some{+d}:
      Paged(m, d, Sv.Spirv.grown(Some{g}, Sv.Spirv.pages(d), 0, M.Cap(most)))

def Given.if(ok: Bool, +m: Mm.Buffers, +g: Nat, +most: U32) -> Mm.Buffers:
  match ok:
    case True{}:
      Given.at(Mm.Buffers.at(m, 1), m, g, most)
    case False{}:
      m

# g pages more, as far as the most pages allow
def Given(+m: Mm.Buffers, +g: Nat, +most: U32) -> Mm.Buffers:
  Given.if(Bool.not(Nat.is_eq(g, 0n)), m, g, most)

# A turn
# ------

def Turn.touches(+vs: List<&2, U32>, +m: Mm.Buffers) -> T.Touches():
  T.Code.touches(Ma.Turn(), 0, 0, 0, vs, m)

def Turn.two(+vs: List<&2, U32>) -> U32:
  Maybe.default(&2, U32, Me.At(U32, vs, Ma.Two(), 0), 0)

# the turn from the variables vs on
def Turn.may(+vs: List<&2, U32>, +m: Mm.Buffers, +r: M.Rest) -> Bool:
  Pg.Touches.may(Turn.two(vs), Turn.touches(vs, m)) || (An.Touches.may(Turn.two(vs), Turn.touches(vs, m)) && Early(vs, r))

# the question for pages of the memory: the status 4, with the buffer 1
def Question.of(s: U32, a: U32) -> Bool:
  U32.is_eq(s, 4) && U32.is_eq(a, 1)

def Question(+m: Mm.Buffers) -> Bool:
  Question.of(Sv.Spirv.control(m, 0), Sv.Spirv.control(m, 3))

# whether the turn from vs on ended with this question: the machine stopped, although it had turns left
def Var(+vs: List<&2, U32>, +i: U32) -> U32:
  Maybe.default(&2, U32, Me.At(U32, vs, i, 0), 0)

def Asks.on(+vs: List<&2, U32>, +us: List<&2, U32>, +m: Mm.Buffers) -> Bool:
  U32.is_ne(Var(vs, Ma.Left()), 0) && (U32.is_eq(Var(us, Ma.Run()), 0) && Question(m))

def Asks(+vs: List<&2, U32>, s: Maybe<&2, Me.St>) -> Bool:
  match s:
    case Some{Me.St{+us, +m}}:
      Asks.on(vs, us, m)
    case None{}:
      False{}

# a turn that looks how many pages there are
def Looks(+vs: List<&2, U32>, +m: Mm.Buffers) -> Bool:
  Ls.Touches.pages(Turn.touches(vs, m)) || Asks(vs, Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m))

# the words 34 and 35 say how many pages the memory has
def Told.at(b: Maybe<&2, Mm.Buffer>, x: U32, y: U32) -> Bool:
  match b:
    case None{}:
      False{}
    case Some{d}:
      U32.is_eq(Mm.Buffer.size(d), U32.mul(x, 16384)) && U32.is_eq(y, 0)

def Told(+m: Mm.Buffers) -> Bool:
  Told.at(Mm.Buffers.at(m, 1), Sv.Spirv.control(m, 34), Sv.Spirv.control(m, 35))

# a turn that looks finds the right number there, and it does not read the answer of the host too. u: the buffers of the turn
def Turn.fits(+vs: List<&2, U32>, +m: Mm.Buffers, +u: Mm.Buffers, +most: U32) -> Bool:
  Bool.not(Looks(vs, m) && M.Gives(most)) || (Told(m) && Pg.Touches.may(Turn.two(vs), Turn.touches(vs, u)))

# the buffers of the turn
def Turn.sees(+vs: List<&2, U32>, +m: Mm.Buffers, +r: M.Rest, +most: U32) -> Mm.Buffers:
  Bool.pick(Mm.Buffers, (Looks(vs, m) && M.Gives(most)) && First(vs), Given(m, Gift(Rest.rounds(r)), most), m)

# each turn of theirs
def touches.or(+ts: T.Touches(), +two: U32, +y: Bool, a: Bool, +e: {Pg.Touches.may(two, ts) == a : Bool}, h: {(a || (An.Touches.may(two, ts) && y)) == True{} : Bool}) -> {Ls.Touches.may(two, ts) == True{} : Bool}:
  match a:
    case True{}:
      Pg.loose(ts, two, e)
    case False{}:
      An.loose(ts, two, K.and.l(An.Touches.may(two, ts), y, h))

def touches(+vs: List<&2, U32>, +m: Mm.Buffers, +r: M.Rest, h: {Turn.may(vs, m, r) == True{} : Bool}) -> {Ls.Touches.may(Turn.two(vs), Turn.touches(vs, m)) == True{} : Bool}:
  touches.or(Turn.touches(vs, m), Turn.two(vs), Early(vs, r), Pg.Touches.may(Turn.two(vs), Turn.touches(vs, m)), {==}, h)

def Turn.if(ok: Bool, c: M.Cfg) -> M.Cfg:
  match ok:
    case True{}:
      c
    case False{}:
      M.Cfg.bad{}

# m: the buffers before the pages come, and u: with them
def Turn.on(+vs: List<&2, U32>, +m: Mm.Buffers, +u: Mm.Buffers, b: Nat, +r: M.Rest, +most: U32) -> M.Cfg:
  Turn.if(Turn.fits(vs, m, u, most) && Turn.may(vs, u, r), M.Turn(b, vs, u, r))

def Step.on(run: Maybe<&2, U32>, +vs: List<&2, U32>, +m: Mm.Buffers, b: Nat, +r: M.Rest, +most: U32) -> M.Cfg:
  match run:
    case Some{0}:
      M.Over(Me.Code.run(Ck.Z(Ma.Machine.shader()), 0, 0, 0, vs, m), r, most)
    case Some{_}:
      Turn.on(vs, m, Turn.sees(vs, m, r, most), b, r, most)
    case None{}:
      M.Cfg.bad{}

def Step(c: M.Cfg, +most: U32) -> M.Cfg:
  match c:
    case M.Cfg.on{+vs, +m, b, r}:
      Step.on(Me.At(U32, vs, 0, 0), vs, m, b, r, most)
    case c0:
      c0

def Steps(k: Nat, c: M.Cfg, +most: U32) -> M.Cfg:
  match k:
    case 0n:
      c
    case 1n+p:
      Steps(p, Step(c, most), most)
