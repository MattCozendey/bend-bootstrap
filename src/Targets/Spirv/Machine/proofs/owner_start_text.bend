import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R

import ./areas_then.bend as T
# The first lane at the start of a dispatch
# =========================================
#
# It reads what the host said of the pages that were asked for, and what the lanes said of the last dispatch (../group.bend, Owner.start). The areas: 0 the machine; 1 the links.

# the buffer for which the program asked for pages: none, the memory, or the flat arrays
type Ask is Data:
  Ask.none{}
  Ask.memory{}
  Ask.flat{}

def Ask.num(k: Ask) -> U32:
  match k:
    case Ask.none{}:
      0
    case Ask.memory{}:
      1
    case Ask.flat{}:
      2

# r4: what the host said last. all, two: the pages of the memory and of the flat arrays. many: the pieces. us, fu: the pages that the lanes used, and those of full pieces. fr: the free lanes. aw: whether
# each lane has a piece of its own from now on. sh: whether the lane needs more memory to show cells: 2 when
# the host was asked for it (../group.bend, At.short)
def Words(k: Ask, +r4: U32, +all: U32, +two: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32) -> V.Cells():
  [V.Cell{0n, 4, A.Num{r4}}, V.Cell{0n, 34, A.Num{all}}, V.Cell{0n, 38, A.Num{two}}, V.Cell{1n, G.At.asks(), A.Num{Ask.num(k)}}, V.Cell{1n, G.At.many(), A.Num{many}}, V.Cell{1n, G.At.used(), A.Num{us}}, V.Cell{1n, U32.inc(G.At.used()), A.Num{fu}}, V.Cell{1n, G.At.free(), A.Num{fr}},
    V.Cell{1n, G.At.away.now(), A.Num{aw}}, V.Cell{1n, G.At.short(), A.Num{sh}}]

def Areas(+links: Nat) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}]

# m: the mode. t2, u0: what the lanes said of their pages (./boards). fl, fh: a bit for each free lane. w: the lanes of the dispatch
def Facts(+m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{0}}, V.Fact{G.Mode(), A.Num{m}}, V.Fact{G.T2(), A.Num{t2}}, V.Fact{G.U0(), A.Num{u0}}, V.Fact{G.FL(), A.Num{fl}}, V.Fact{G.FH(), A.Num{fh}}, V.Fact{G.Vars(), A.Num{w}}]

# the pages that the memory has after the answer
def All(k: Ask, +r4: U32, +all: U32) -> U32:
  match k:
    case Ask.none{}:
      all
    case Ask.memory{}:
      r4
    case Ask.flat{}:
      all

def Two(k: Ask, +r4: U32, +two: U32) -> U32:
  match k:
    case Ask.none{}:
      two
    case Ask.memory{}:
      two
    case Ask.flat{}:
      r4

# the answer is in the place of its buffer, and nothing is asked for now
def Asked(+k: Ask, +r4: U32, +all: U32, +two: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32) -> V.Cells():
  Words(Ask.none{}, r4, All(k, r4, all), Two(k, r4, two), many, us, fu, fr, aw, sh)

# b: the lanes have pieces. g: as many as there are lanes. Then what they said is kept
def Heard(b: Bool, g: Bool, +k: Ask, +r4: U32, +all: U32, +two: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> V.Cells():
  match b:
    case True{}:
      Asked(k, r4, all, two, many, t2, u0, U32.add(Me.Ones(fl), Me.Ones(fh)), Bool.pick(U32, g, 1, aw), sh)
    case False{}:
      Asked(k, r4, all, two, many, us, fu, fr, aw, sh)

# q: the host was asked for more memory to show cells. l: the answer is more than the memory has. Then that is its size; else the host refused. The program asks for nothing in such a dispatch (../group.bend,
# Report), so then k is Ask.none
def Known(q: Bool, +l: Bool, b: Bool, g: Bool, +k: Ask, +r4: U32, +all: U32, +two: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> V.Cells():
  match q:
    case True{}:
      Heard(b, g, k, r4, Bool.pick(U32, l, r4, all), two, many, us, fu, fr, aw, Bool.pick(U32, l, 0, 3), m, t2, u0, fl, fh, w)
    case False{}:
      Heard(b, g, k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)

# The parts of the code
# ---------------------

def Asks() -> Sh.Code:
  G.When(G.M(G.K(G.At.asks())), Ma.Put(0, Ma.Add(G.K(30), Ma.Shl(G.M(G.K(G.At.asks())), 2)), Sh.Exp.at{0, G.K(4)}, G.Hold(G.K(G.At.asks()), G.K(0), Ma.End())))

def Hears() -> Sh.Code:
  G.When(Ma.Eq(G.V(G.Mode()), G.K(G.Mode.many())), G.Hold(G.K(G.At.used()), G.V(G.T2()), G.Hold(G.K(U32.add(G.At.used(), 1)), G.V(G.U0()), G.Hold(G.K(G.At.free()), G.Bits.count(G.V(G.FL()), G.V(G.FH())), G.When(Ma.Ge(G.M(G.K(G.At.many())), G.Width()), G.Hold(G.K(G.At.away.now()), G.K(1), Ma.End()))))))

def Answers() -> Sh.Code:
  G.When(Ma.Eq(G.V(G.Mode()), G.K(G.Mode.asked())), G.Pieces.answer())

def Shorts() -> Sh.Code:
  G.When(Ma.Eq(G.M(G.K(G.At.short())), G.K(2)), Sh.Code.if{Ma.Lt(G.Reg(G.Pages.all()), Sh.Exp.at{0, G.K(4)}), Ma.Put(0, G.K(G.Pages.all()), Sh.Exp.at{0, G.K(4)}, G.Hold(G.K(G.At.short()), G.K(0), Ma.End())), G.Hold(G.K(G.At.short()), G.K(3), Ma.End()), Ma.End()})

# whether it wants a stop now. Without pieces nothing is offered
def Last() -> Sh.Code:
  Sh.Code.if{Ma.Eq(G.V(G.Mode()), G.K(G.Mode.many())), G.Wishes(), Ma.Let(G.Allowed(), G.K(0), Ma.End()), Ma.End()}

# STATEMENTS. i and j: any other word
# -----------------------------------

def Premises(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +k: Ask, +r4: U32, +all: U32, +two: U32, +many: U32, +us: U32, +fu: U32, +fr: U32, +aw: U32, +sh: U32, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +i: U32, +j: U32) -> Data:
  Gc.And(A.Areas.fine(Areas(links)), Gc.And(L.Room(vs), Gc.And(L.Has.all(V.Un(Facts(m, t2, u0, fl, fh, w), Areas(links)), vs), Gc.And(V.All(Words(k, r4, all, two, many, us, fu, fr, aw, sh), Areas(links), 0, bs), R.Miss(Words(k, r4, all, two, many, us, fu, fr, aw, sh), Areas(links), 0, i, j)))))

# up to the answer for the pieces, in each mode
def Begins() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+n: U32 -> @+k: Ask -> @+r4: U32 -> @+all: U32 -> @+two: U32 -> @+many: U32 -> @+us: U32 -> @+fu: U32 -> @+fr: U32 -> @+aw: U32 -> @+sh: U32 -> @+m: U32 -> @+t2: U32 -> @+u0: U32 -> @+fl: U32 -> @+fh: U32 -> @+w: U32 -> @+i: U32 -> @+j: U32 -> Premises(vs, bs, links, k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w, i, j) ->
    T.Until(Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs), G.Seq(Answers(), G.Seq(Shorts(), Last())), R.State{Nil{}, Heard(U32.is_eq(m, G.Mode.many()), U32.is_ge(many, w), k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)}, n, vs, Facts(m, t2, u0, fl, fh, w), bs, Areas(links), 0, i, j)

# up to the wish, when no pieces were asked for
def Starts() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+n: U32 -> @+k: Ask -> @+r4: U32 -> @+all: U32 -> @+two: U32 -> @+many: U32 -> @+us: U32 -> @+fu: U32 -> @+fr: U32 -> @+aw: U32 -> @+sh: U32 -> @+m: U32 -> @+t2: U32 -> @+u0: U32 -> @+fl: U32 -> @+fh: U32 -> @+w: U32 -> @+i: U32 -> @+j: U32 -> L.Yes(Bool.not(U32.is_eq(m, G.Mode.asked()))) -> Premises(vs, bs, links, k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w, i, j) ->
    T.Until(Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs), Last(), R.State{Nil{}, Known(U32.is_eq(sh, 2), U32.is_lt(All(k, r4, all), r4), U32.is_eq(m, G.Mode.many()), U32.is_ge(many, w), k, r4, all, two, many, us, fu, fr, aw, sh, m, t2, u0, fl, fh, w)}, n, vs, Facts(m, t2, u0, fl, fh, w), bs, Areas(links), 0, i, j)
