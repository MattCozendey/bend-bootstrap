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
import ../may_arrays.bend as Ar
import ../may_start.bend as Bo
import ../may_wide.bend as Wd
import ./model.bend as M

# Steps that touch only the words of control that they may touch
# ==============================================================
#
# As Step and Steps of ./model.bend, but a turn that touches another word (../may.bend) has no next state, and the host may give pages that the program did not ask for (Gift, below). What is shown of these
# steps holds for those with a plain host (free), and each turn of theirs is fine (may).

# When a turn may read the answer of the host, the words 4 and 5: as the first one after a question, where Next is still 0; or while the program has said no request yet. The code of the start reads the answer more than
# once. So behind a request each such read comes right after the question: in a run with many lanes other words stand there later (Owner.end of ../../group.bend). When a dispatch ended and the machine asked nothing, Next is 1
# at the start of the next one (After, below), with the host of many lanes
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
# asks for pages of the memory. So here the pages come right before such a turn. How many the memory has then: the number of groups in the next round, of which these steps have no other use, and behind the last round the number of
# the inputs behind the first two, for a turn that reads the word, and the length of the second one for a turn that asks: the word may say less than there is. A lane takes no input, and the first one may be too long to be taken. Only the host M.Unasked gives them. A plain host, that of a program with one lane, does not, and with it these steps are those of the model.

def Rounds() -> Data:
  List<&2, Sv.Spirv.Round>

def Goal.in(asks: Bool, xs: M.Bytes()) -> Nat:
  match asks xs:
    case False{} Con{_, Con{_, rest}}:
      List.length(&2, List<&2, Word(8n)>, rest)
    case True{} Con{_, Con{x, _}}:
      List.length(&2, Word(8n), x)
    case _ _:
      0n

def Goal(asks: Bool, r: M.Rest) -> Nat:
  match asks r:
    case _ M.Rest{Con{Sv.Spirv.Round{_, k, _}, _}, _, _, _}:
      U32.to_nat(U32{Sd.Word.pad(16n, 16n, k)})
    case ask0 M.Rest{Nil{}, _, xs, _}:
      Goal.in(ask0, xs)

def Pages.of(b: Maybe<&2, Mm.Buffer>) -> Nat:
  match b:
    case None{}:
      0n
    case Some{d}:
      U32.to_nat(Sv.Spirv.pages(d))

# how many pages come
def Gift(+m: Mm.Buffers, asks: Bool, r: M.Rest) -> Nat:
  Nat.sub(Goal(asks, r), Pages.of(Mm.Buffers.at(m, 1)))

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
  Pg.Touches.may(Turn.two(vs), Turn.touches(vs, m)) || (Ar.Touches.may(Turn.two(vs), Turn.touches(vs, m)) || ((An.Touches.may(Turn.two(vs), Turn.touches(vs, m)) && Early(vs, r)) || Bo.Touches.may(Turn.two(vs), Turn.touches(vs, m))))

# the question for pages of the memory: the status 4, with the buffer 1
def Question.of(s: U32, a: U32) -> Bool:
  U32.is_eq(s, 4) && U32.is_eq(a, 1)

def Question(+m: Mm.Buffers) -> Bool:
  Question.of(Sv.Spirv.control(m, 0), Sv.Spirv.control(m, 3))

def Var(+vs: List<&2, U32>, +i: U32) -> U32:
  Maybe.default(&2, U32, Me.At(U32, vs, i, 0), 0)

# whether the turn from vs on ends with this question: the machine stopped, although it had turns left (Full)
def Asks.of(s: Maybe<&2, Me.St>) -> Bool:
  match s:
    case Some{Me.St{+us, +m}}:
      U32.is_eq(Var(us, Ma.Run()), 0) && Question(m)
    case None{}:
      False{}

def Asks(+vs: List<&2, U32>, +m: Mm.Buffers) -> Bool:
  Asks.of(Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m))

# It asks, and does not read how many pages there are. A turn that reads the number m has there may ask, and the same turn does not when it finds the right one (Turn.dry): so for a turn that reads it, the number is that for a reader
def Blind(+vs: List<&2, U32>, +m: Mm.Buffers) -> Bool:
  Asks(vs, m) && Bool.not(Ls.Touches.pages(Turn.touches(vs, m)))

# a turn that looks how many pages there are
def Looks(+vs: List<&2, U32>, +m: Mm.Buffers) -> Bool:
  Ls.Touches.pages(Turn.touches(vs, m)) || Asks(vs, m)

# the words 34 and 35 say how many pages the memory has, a number below 65536: else two numbers give one size
def Told.at(b: Maybe<&2, Mm.Buffer>, +x: U32, y: U32) -> Bool:
  match b:
    case None{}:
      False{}
    case Some{d}:
      U32.is_lt(x, 65536) && (U32.is_eq(Mm.Buffer.size(d), U32.mul(x, 16384)) && U32.is_eq(y, 0))

def Told(+m: Mm.Buffers) -> Bool:
  Told.at(Mm.Buffers.at(m, 1), Sv.Spirv.control(m, 34), Sv.Spirv.control(m, 35))

# a turn that asks for pages does not read how many there are: when others got pages for the memory since the program wrote its number, the lane has more than this number says
def Turn.dry(+vs: List<&2, U32>, +u: Mm.Buffers, +most: U32) -> Bool:
  Bool.not((Asks(vs, u) && M.Gives(most)) && Ls.Touches.pages(Turn.touches(vs, u)))

# a turn that looks finds the right number there, and it does not read the answer of the host too. u: the buffers of the turn
def Turn.told(+vs: List<&2, U32>, +m: Mm.Buffers, +u: Mm.Buffers, +most: U32) -> Bool:
  Bool.not(Looks(vs, m) && M.Gives(most)) || (Told(m) && (Pg.Touches.may(Turn.two(vs), Turn.touches(vs, u)) && Turn.dry(vs, u, most)))

# A turn that reads how many pages the arrays have finds the right number too, with the host of many lanes: after a question for arrays the lane has the answer in the word 38 before the program put it there (Owner.start of
# ../../group.bend)
def Counted(b: Maybe<&2, Mm.Buffer>, +x: U32) -> Bool:
  match b:
    case None{}:
      False{}
    case Some{d}:
      U32.is_lt(x, 65536) && U32.is_eq(Mm.Buffer.size(d), U32.mul(x, 16384))

def Turn.counts(+vs: List<&2, U32>, +u: Mm.Buffers, +most: U32) -> Bool:
  Bool.not(Ls.Touches.arrays(Turn.touches(vs, u)) && M.Gives(most)) || Counted(Mm.Buffers.at(u, 2), Sv.Spirv.control(u, 38))

def Turn.fits(+vs: List<&2, U32>, +m: Mm.Buffers, +u: Mm.Buffers, +most: U32) -> Bool:
  Turn.told(vs, m, u, most) && Turn.counts(vs, u, most)

# the buffers of the turn
def Turn.sees(+vs: List<&2, U32>, +m: Mm.Buffers, +r: M.Rest, +most: U32) -> Mm.Buffers:
  Bool.pick(Mm.Buffers, Looks(vs, m) && M.Gives(most), Given(m, Gift(m, Blind(vs, m), r), most), m)

# each turn of theirs
def touches.or(+ts: T.Touches(), +two: U32, +y: Bool, a: Bool, b: Bool, c: Bool, +e: {Pg.Touches.may(two, ts) == a : Bool}, +f: {Ar.Touches.may(two, ts) == b : Bool}, +g: {(An.Touches.may(two, ts) && y) == c : Bool}, h: {(a || (b || (c || Bo.Touches.may(two, ts)))) == True{} : Bool}) -> {Wd.Touches.may(two, ts) == True{} : Bool}:
  match a b c:
    case True{} _ _:
      Wd.wide(ts, two, Pg.loose(ts, two, e))
    case False{} True{} _:
      Wd.wide(ts, two, Ar.loose(ts, two, f))
    case False{} False{} True{}:
      Wd.wide(ts, two, An.loose(ts, two, K.and.l(An.Touches.may(two, ts), y, g)))
    case False{} False{} False{}:
      Bo.loose(ts, two, h)

def touches(+vs: List<&2, U32>, +m: Mm.Buffers, +r: M.Rest, h: {Turn.may(vs, m, r) == True{} : Bool}) -> {Wd.Touches.may(Turn.two(vs), Turn.touches(vs, m)) == True{} : Bool}:
  touches.or(Turn.touches(vs, m), Turn.two(vs), Early(vs, r), Pg.Touches.may(Turn.two(vs), Turn.touches(vs, m)), Ar.Touches.may(Turn.two(vs), Turn.touches(vs, m)), An.Touches.may(Turn.two(vs), Turn.touches(vs, m)) && Early(vs, r), {==}, {==}, {==}, h)

def Turn.if(ok: Bool, c: M.Cfg) -> M.Cfg:
  match ok:
    case True{}:
      c
    case False{}:
      M.Cfg.bad{}

# m: the buffers before the pages come, and u: with them
def Turn.on(+vs: List<&2, U32>, +m: Mm.Buffers, +u: Mm.Buffers, b: Nat, +r: M.Rest, +most: U32) -> M.Cfg:
  Turn.if(Turn.fits(vs, m, u, most) && Turn.may(vs, u, r), M.Turn(b, vs, u, r))

# The end of a dispatch
# ---------------------

# the next dispatch, in which no turn may read an answer
def Late(c: M.Cfg) -> M.Cfg:
  match c:
    case M.Cfg.on{vs, m, b, r}:
      M.Cfg.on{Me.With(U32, vs, Ma.Next(), 0, 1), m, b, r}
    case c0:
      c0

def Idle(gives: Bool, c: M.Cfg) -> M.Cfg:
  match gives:
    case True{}:
      Late(c)
    case False{}:
      c

# the word that counts the pages of the buffer a: 34 for the memory, 38 for the arrays
def Count(+a: U32) -> U32:
  Bool.pick(U32, U32.is_eq(a, 1), 34, 38)

# Behind a question for pages nobody knows the word that counts them, until the program writes it: in the first module it is the old number, and with many lanes Owner.start of ../../group.bend puts the new one there. So here it is
# a number that no buffer has, and no turn may read it (Told, Counted). Only with the host of many lanes
def Stale.in(+m: Mm.Buffers, +i: U32) -> Mm.Buffers:
  Sv.Spirv.with_control(Sv.Spirv.with_control(m, i, 65536), U32.add(i, 1), Sv.Spirv.control(m, U32.add(i, 1)))

def Stale(gives: Bool, +a: U32, c: M.Cfg) -> M.Cfg:
  match gives c:
    case True{} M.Cfg.on{vs, +m, b, r}:
      M.Cfg.on{vs, Stale.in(m, Count(a)), b, r}
    case _ c0:
      c0

# st, a: what the machine asked, and for which buffer. c: what the host did
def After(st: U32, +a: U32, c: M.Cfg, +most: U32) -> M.Cfg:
  match st:
    case 0:
      Idle(M.Shared(most), c)
    case 4:
      Stale(M.Gives(most), a, c)
    case _:
      c

def Over(s: Maybe<&2, Me.St>, r: M.Rest, +most: U32) -> M.Cfg:
  match s:
    case Some{Me.St{_, +m}}:
      After(Sv.Spirv.control(m, 0), Sv.Spirv.control(m, 3), M.Serve(Sv.Spirv.control(m, 0), m, Sv.Spirv.control(m, 3), Sv.Spirv.control(m, 4), r, most), most)
    case None{}:
      M.Cfg.bad{}

# The last turn of a dispatch
# ---------------------------
#
# The machine stops after the last turn that a dispatch has, and also when it asks. To tell the one from the other, a last turn is taken here as if one more could come (Full), and then the machine stops (Shut). What the machine
# keeps is the same. Only for a lane among others, with the host or without: there it matters which turn asks, and where it jumps
def Short(+vs: List<&2, U32>, +most: U32) -> Bool:
  M.Shared(most) && U32.is_eq(Var(vs, Ma.Left()), 0)

def Full(short: Bool, +vs: List<&2, U32>) -> List<&2, U32>:
  match short:
    case True{}:
      Me.With(U32, vs, Ma.Left(), 0, 1)
    case False{}:
      vs

def Stop(c: M.Cfg) -> M.Cfg:
  match c:
    case M.Cfg.on{vs, m, b, r}:
      M.Cfg.on{Me.With(U32, vs, Ma.Run(), 0, 0), m, b, r}
    case c0:
      c0

def Shut(short: Bool, c: M.Cfg) -> M.Cfg:
  match short:
    case True{}:
      Stop(c)
    case False{}:
      c

# the turn from vs on, whose variables are us
def Turns.on(short: Bool, +us: List<&2, U32>, +m: Mm.Buffers, b: Nat, +r: M.Rest, +most: U32) -> M.Cfg:
  Shut(short, Turn.on(us, m, Turn.sees(us, m, r, most), b, r, most))

def Step.on(run: Maybe<&2, U32>, +vs: List<&2, U32>, +m: Mm.Buffers, b: Nat, +r: M.Rest, +most: U32) -> M.Cfg:
  match run:
    case Some{0}:
      Over(Me.Code.run(Ck.Z(Ma.Machine.shader()), 0, 0, 0, vs, m), r, most)
    case Some{_}:
      Turns.on(Short(vs, most), Full(Short(vs, most), vs), m, b, r, most)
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

# The same step, when no turn goes bad
# ------------------------------------

def Free.on(run: Maybe<&2, U32>, +vs: List<&2, U32>, +m: Mm.Buffers, b: Nat, +r: M.Rest, +most: U32) -> M.Cfg:
  match run:
    case Some{0}:
      Over(Me.Code.run(Ck.Z(Ma.Machine.shader()), 0, 0, 0, vs, m), r, most)
    case Some{_}:
      Shut(Short(vs, most), M.Turn(b, Full(Short(vs, most), vs), m, r))
    case None{}:
      M.Cfg.bad{}

def Free(c: M.Cfg, +most: U32) -> M.Cfg:
  match c:
    case M.Cfg.on{+vs, +m, b, r}:
      Free.on(Me.At(U32, vs, 0, 0), vs, m, b, r, most)
    case c0:
      c0
