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
# A new epoch
# ===========
#
# The first lane begins one when it stops the others (../group.bend, Epoch.next), and each other lane then forgets what it did (Epoch.see). The areas: 0 the machine; 1 the links.

def Areas(+links: Nat) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}]

def Facts(+s: U32) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}]

# The first lane
# --------------

# ep: the epoch. st: the stops that the host counts
def Next.words(+ep: U32, +st: U32) -> V.Cells():
  [V.Cell{0n, G.Host.stops(), A.Num{st}}, V.Cell{1n, G.At.epoch(), A.Num{ep}}]

# STATEMENT. The epoch is the next one, and this lane is done with this dispatch; it goes on in the code c. i and j: any other word
def Begins() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+s: U32 -> @+n: U32 -> @+c: Sh.Code -> @+ep: U32 -> @+st: U32 -> @+i: U32 -> @+j: U32 -> A.Areas.fine(Areas(links)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s), Areas(links)), vs) -> V.All(Next.words(ep, st), Areas(links), s, bs) -> R.Miss(Next.words(ep, st), Areas(links), s, i, j) ->
    T.Until(Me.Code.run(G.Group.slice(G.Epoch.next(c)), n, 0, 0, vs, bs), c, R.State{[V.Fact{Ma.Run(), A.Num{0}}], Next.words(U32.add(ep, 1), U32.add(st, 1))}, n, vs, Facts(s), bs, Areas(links), s, i, j)

# The other lanes
# ---------------

# work: what the lane does. ep: its epoch. us, fu, aw: what the first lane keeps of the others. ec: what is to say in the other bank too. fo, co: where a collection reads and writes. fl: whether its piece is full
def Words(+work: U32, +ep: U32, +us: U32, +fu: U32, +aw: U32, +ec: U32, +fo: U32, +co: U32, +fl: U32) -> V.Cells():
  [V.Cell{1n, 17, A.Num{work}}, V.Cell{1n, G.At.epoch(), A.Num{ep}}, V.Cell{1n, G.At.used(), A.Num{us}}, V.Cell{1n, U32.inc(G.At.used()), A.Num{fu}}, V.Cell{1n, G.At.away.now(), A.Num{aw}}, V.Cell{1n, G.At.echo(), A.Num{ec}}, V.Cell{1n, G.At.follow(), A.Num{fo}},
    V.Cell{1n, G.At.copy(), A.Num{co}}, V.Cell{1n, G.At.full(), A.Num{fl}}]

# no entries, no offers, no result to wait for
def Nothing() -> V.Facts():
  [V.Fact{G.Ready(), A.Num{0}}, V.Fact{G.Join(), A.Num{0}}, V.Fact{G.Late.var(), A.Num{0}}, V.Fact{G.Spec(), A.Num{0}}, V.Fact{G.Aged(), A.Num{0}}, V.Fact{G.Ripe(), A.Num{0}}, V.Fact{G.Fc(), A.Num{0}}, V.Fact{G.Ent(), A.Num{0}}]

# e: the epoch that the first lane said. q: it is another one than that of the lane
def After(q: Bool, +e: U32, +work: U32, +ep: U32, +us: U32, +fu: U32, +aw: U32, +ec: U32, +fo: U32, +co: U32, +fl: U32) -> R.State:
  match q:
    case True{}:
      R.State{List.append(&2, V.Fact, Nothing(), [V.Fact{G.T(), A.Num{e}}]), Words(0, e, 0, 0, 0, 0, 0, 0, 0)}
    case False{}:
      R.State{[V.Fact{G.T(), A.Num{e}}], Words(work, ep, us, fu, aw, ec, fo, co, fl)}

# the word of the first lane, in the bank of this dispatch
def Said() -> Sh.Exp:
  G.First(Ma.Add(G.K(G.At.epochs()), G.V(G.Bank())))

# STATEMENT. In the same epoch nothing changes. In another one the lane has no work, no entries and no offers, and is in that epoch
def Sees() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+s: U32 -> @+n: U32 -> @+e: U32 -> @+work: U32 -> @+ep: U32 -> @+us: U32 -> @+fu: U32 -> @+aw: U32 -> @+ec: U32 -> @+fo: U32 -> @+co: U32 -> @+fl: U32 -> @+i: U32 -> @+j: U32 -> {V.Num(Said(), n, vs, bs) == Some{e} : Maybe<&2, U32>} ->
    A.Areas.fine(Areas(links)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s), Areas(links)), vs) -> V.All(Words(work, ep, us, fu, aw, ec, fo, co, fl), Areas(links), s, bs) -> R.Miss(Words(work, ep, us, fu, aw, ec, fo, co, fl), Areas(links), s, i, j) ->
      R.Ends(Me.Code.run(G.Group.slice(G.Epoch.see()), n, 0, 0, vs, bs), After(U32.is_ne(e, ep), e, work, ep, us, fu, aw, ec, fo, co, fl), vs, Facts(s), bs, Areas(links), s, i, j)
