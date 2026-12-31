import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R

# How much memory a stop needs
# ============================
#
# Early, in the first lane, while there are pieces. It writes how many pages the next stop needs (At.need). When the memory has not more than that, the lane asks the host for more (At.short is 1), and when the
# host has refused (3), it wishes a stop at once, while a copy still has room. The areas: 0 the machine; 1 the links.

# x in pages of 2^16 bytes, and x pages in bytes, as the machine shifts
def Down(+x: U32) -> U32:
  Maybe.default(&2, U32, Me.Bin.eval(Sh.Bin.shr{}, x, 16), 0)

def Up(+x: U32) -> U32:
  Maybe.default(&2, U32, Me.Bin.eval(Sh.Bin.shl{}, x, 16), 0)

# the bytes behind the pieces, up to the end of the old space. many: the pieces, of `piece` pages; base: the page where they start
def Behind(+top: U32, +base: U32, +many: U32, +piece: U32) -> U32:
  U32.sub(top, Up(U32.add(base, U32.mul(many, piece))))

# the free bytes of the nursery. When its end is not the usual one, it is filled from both sides: the free part starts at `start`
def Rest(+hp: U32, +end: U32, +start: U32, +lim: U32) -> U32:
  +a = Me.Pick(Me.Bit(U32.is_eq(end, lim)), hp, start)
  Me.Pick(Me.Bit(U32.is_lt(a, lim)), U32.sub(lim, a), 0)

# all pages up to the end of the old space (top), those that the lanes filled (used), some spare ones, and a copy of what is in use before and behind the pieces, without the checkpoint, its hole and the free
# part of the nursery
def Need(+top: U32, +hp: U32, +end: U32, +start: U32, +lim: U32, +all: U32, +used: U32, +base: U32, +many: U32, +ground: U32, +hole: U32, +piece: U32) -> U32:
  U32.add(Down(top), U32.add(used, U32.add(G.Margin.pages(), Down(U32.sub(U32.add(Behind(top, base, many, piece), Up(base)), U32.add(U32.add(ground, hole), Rest(hp, end, start, lim)))))))

# need: how many pages a stop needs; short: what the lane knows of the host, 0 nothing, 1 it is to ask, 2 it has asked, 3 the host refused; full: a word that Early does not write here
def Words(+top: U32, +hp: U32, +end: U32, +start: U32, +lim: U32, +all: U32, +used: U32, +base: U32, +many: U32, +ground: U32, +hole: U32, +piece: U32, +need: U32, +short: U32, +full: U32) -> V.Cells():
  [V.Cell{0n, 24, A.Num{top}}, V.Cell{0n, 16, A.Num{hp}}, V.Cell{0n, 18, A.Num{end}}, V.Cell{0n, G.Reg.start(), A.Num{start}}, V.Cell{0n, G.Reg.lim(), A.Num{lim}}, V.Cell{0n, G.Pages.all(), A.Num{all}}, V.Cell{1n, G.At.used(), A.Num{used}}, V.Cell{1n, G.At.base(), A.Num{base}},
    V.Cell{1n, G.At.many(), A.Num{many}}, V.Cell{1n, G.At.ground(), A.Num{ground}}, V.Cell{1n, G.At.hole(), A.Num{hole}}, V.Cell{1n, G.At.need(), A.Num{need}}, V.Cell{1n, G.At.short(), A.Num{short}}, V.Cell{1n, G.At.full(), A.Num{full}}]

def Areas(+links: Nat) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}]

def Facts(+s: U32, +piece: U32) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Me(), A.Num{0}}, V.Fact{G.Piece(), A.Num{piece}}]

# little: the memory has no more than a stop needs; no: the host refused; new: it was not asked yet
def After.of(little: Bool, no: Bool, new: Bool, +top: U32, +hp: U32, +end: U32, +start: U32, +lim: U32, +all: U32, +used: U32, +base: U32, +many: U32, +ground: U32, +hole: U32, +piece: U32, +need: U32, +short: U32, +full: U32) -> R.State:
  match little no new:
    case False{} _ _:
      R.State{Nil{}, Words(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, need, short, full)}
    case True{} True{} _:
      R.State{[V.Fact{G.Wish(), A.Num{1}}], Words(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, need, short, full)}
    case True{} False{} True{}:
      R.State{Nil{}, Words(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, need, 1, full)}
    case True{} False{} False{}:
      R.State{Nil{}, Words(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, need, short, full)}

def After(+top: U32, +hp: U32, +end: U32, +start: U32, +lim: U32, +all: U32, +used: U32, +base: U32, +many: U32, +ground: U32, +hole: U32, +piece: U32, +short: U32, +full: U32) -> R.State:
  +need = Need(top, hp, end, start, lim, all, used, base, many, ground, hole, piece)
  After.of(U32.is_ge(need, all), U32.is_eq(short, 3), U32.is_eq(short, 0), top, hp, end, start, lim, all, used, base, many, ground, hole, piece, need, short, full)

# STATEMENT. old: what At.need had. i and j: any other word
def Earlies() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+s: U32 -> @+l: U32 -> @+top: U32 -> @+hp: U32 -> @+end: U32 -> @+start: U32 -> @+lim: U32 -> @+all: U32 -> @+used: U32 -> @+base: U32 -> @+many: U32 -> @+ground: U32 -> @+hole: U32 -> @+piece: U32 -> @+old: U32 -> @+short: U32 -> @+full: U32 -> @+i: U32 -> @+j: U32 ->
    A.Areas.fine(Areas(links)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, piece), Areas(links)), vs) -> V.All(Words(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, old, short, full), Areas(links), s, bs) -> R.Miss(Words(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, old, short, full), Areas(links), s, i, j) ->
      R.Ends(Me.Code.run(G.Group.slice(G.Early()), l, 0, 0, vs, bs), After(top, hp, end, start, lim, all, used, base, many, ground, hole, piece, short, full), vs, Facts(s, piece), bs, Areas(links), s, i, j)
