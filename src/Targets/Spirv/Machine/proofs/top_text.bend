import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./operand.bend as O
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R

import ./areas_then.bend as T
# What the last entry is
# ======================
#
# Top of ../group.bend: the collector reads how many entries there are and how many words it may keep, all that is said of entries that are gone is cut, and the last entry is the one that the turn looks at.
# The areas: 0 the machine; 1 the links; 2 the watched frames, from the word that says how many there are on (Compiler/Runtime/lanes.bend).

# w, ph: the frame of the last entry, and its phase
def Lasts(n: Nat, +w: A.Val, +ph: A.Val) -> V.Cells():
  match n:
    case 0n:
      Nil{}
    case 1n+(+k):
      [V.Cell{2n, U32.add(2, U32.shln(U32.from_nat(k), 1n)), w}, V.Cell{1n, U32.add(65, U32.shln(U32.from_nat(k), 1n)), ph}]

# o0, o1: how many entries there were, and how many words the collector could keep
def Words(+n: Nat, +o0: U32, +o1: U32, +w: A.Val, +ph: A.Val) -> V.Cells():
  Con{V.Cell{0n, G.Reg.base(), A.Ptr{2n, 1920}}, Con{V.Cell{2n, 0, A.Num{o0}}, Con{V.Cell{2n, 1918, A.Num{o1}}, Lasts(n, w, ph)}}}

def Areas(+links: Nat, +a: Nat) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}, A.Area{False{}, a, 1920}]

# n: the entries. me: the lane. md: the mode of the first lane. ag, fc, rp, sp: how many entries there were at the start, are offered, may be offered, and are up to the one that this lane runs itself. rd: a bit for each one with a result
def Facts(+s: U32, +n: Nat, +me: U32, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Ent(), A.Num{U32.from_nat(n)}}, V.Fact{G.Me(), A.Num{me}}, V.Fact{G.Mode(), A.Num{md}}, V.Fact{G.Aged(), A.Num{ag}}, V.Fact{G.Fc(), A.Num{fc}}, V.Fact{G.Ripe(), A.Num{rp}}, V.Fact{G.Spec(), A.Num{sp}}, V.Fact{G.Ready(), A.Num{rd}}]

# no more than there are entries
def Less(+n: Nat, +x: U32) -> U32:
  Me.Pick(Me.Bit(U32.is_lt(U32.from_nat(n), x)), U32.from_nat(n), x)

# a bit for each entry
def Mask(+n: Nat) -> U32:
  U32.sub(U32.shln(1, n), 1)

# the first lane keeps 24 words at the end of its own space when no helper has cells of it
def Keeps(+me: U32, +md: U32) -> U32:
  Me.Pick(U32.or(me, U32.or(Me.Bit(U32.is_eq(md, G.Mode.many())), U32.or(Me.Bit(U32.is_eq(md, G.Mode.stop())), Me.Bit(U32.is_eq(md, G.Mode.new()))))), 0, 24)

# what is said of the entries, cut
def Cut(+n: Nat, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32) -> V.Facts():
  Con{V.Fact{G.Phase(), A.Num{0}}, Con{V.Fact{G.Watch(), A.Num{4294967295}}, Con{V.Fact{G.Ready(), A.Num{U32.and(rd, Mask(n))}}, Con{V.Fact{G.Spec(), A.Num{Me.Pick(Me.Bit(U32.is_ge(U32.from_nat(n), sp)), sp, 0)}}, Con{V.Fact{G.Ripe(), A.Num{Less(n, rp)}}, Con{V.Fact{G.Fc(), A.Num{Less(n, fc)}}, Con{V.Fact{G.Aged(), A.Num{Less(n, ag)}}, Nil{}}}}}}}}

# q: all entries are offered; then the last one has a phase of its own
def Watched(n: Nat, q: Bool, +w: A.Val, +ph: A.Val, us: V.Facts()) -> V.Facts():
  match n q:
    case 0n _:
      us
    case 1n+k True{}:
      Con{V.Fact{G.Phase(), ph}, Con{V.Fact{G.Watch(), w}, us}}
    case 1n+k False{}:
      Con{V.Fact{G.Watch(), w}, us}

def Topped(+n: Nat, +me: U32, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +w: A.Val, +ph: A.Val) -> R.State:
  R.State{Watched(n, U32.is_eq(U32.from_nat(n), Less(n, fc)), w, ph, Cut(n, ag, fc, rp, sp, rd)), Words(n, U32.from_nat(n), Keeps(me, md), w, ph)}

# STATEMENT. i and j: any other word
def Tops() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+a: Nat -> @+t: U32 -> @+s: U32 -> @+n: Nat -> @+me: U32 -> @+md: U32 -> @+ag: U32 -> @+fc: U32 -> @+rp: U32 -> @+sp: U32 -> @+rd: U32 -> @+o0: U32 -> @+o1: U32 -> @+w: A.Val -> @+ph: A.Val -> @+i: U32 -> @+j: U32 -> {Nat.is_lt(n, 9n) == True{} : Bool} -> A.Areas.fine(Areas(links, a)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, n, me, md, ag, fc, rp, sp, rd), Areas(links, a)), vs) ->
    V.All(Words(n, o0, o1, w, ph), Areas(links, a), s, bs) -> R.Miss(Words(n, o0, o1, w, ph), Areas(links, a), s, i, j) -> R.Ends(Me.Code.run(G.Group.slice(G.Top()), t, 0, 0, vs, bs), Topped(n, me, md, ag, fc, rp, sp, rd, w, ph), vs, Facts(s, n, me, md, ag, fc, rp, sp, rd), bs, Areas(links, a), s, i, j)
