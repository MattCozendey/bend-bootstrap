# What stays of the state: the first lane
# =======================================
#
# UNFINISHED: statements, no proofs. See ./lanes_rest.bend: u and cs are before the turn of the lane l, w and cs2 after it.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_pieces.bend as P
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re

# each place has a word
def Some.words(ps: Re.Spots()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{_, +n}, rest}:
      Gc.And(Gc.Le(1n, n), Some.words(rest))

# For the first lane: the spaces keep their pages, and it keeps its limits. For another one: only a lane with a checkpoint has others, and its new space is in the old one or in what it takes
def Grows.lane(l: Nat, +g: N.Prog, +q: Ss.Fix, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +ck: Maybe<&2, Ss.Call>) -> Data:
  match l:
    case 0n:
      Unit
    case 1n++i:
      Gc.And(Hp.Ex(Ss.Call, c => {ck == Some{c} : Maybe<&2, Ss.Call>}), Gc.And(P.Cover(Re.Own.spans(N.Cells.lanes(cs2), 1n+i, N.Prog.layout(g)), List.append(&2, Gc.Spot, Re.Own.spans(N.Cells.lanes(cs), 1n+i, N.Prog.layout(g)), gone)),
        Gc.And(P.Cover(Re.Own.room(N.Cells.lanes(cs2), 1n+i, N.Prog.layout(g)), Re.New.places(N.Cells.lanes(cs), 1n+i, N.Prog.layout(g), gone)), Some.words(gone))))

# the cells are the same, or this
def Grows(+l: Nat, +g: N.Prog, +q: Ss.Fix, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +ck: Maybe<&2, Ss.Call>) -> Data:
  Gc.Alt({cs == cs2 : S.Cells}, Gc.And(Gc.And(N.Spaces.pages(N.Cells.lanes(cs2), N.Prog.layout(g)), N.Root.limits(N.Cells.lanes(cs2), N.Prog.layout(g), q, ck)), Grows.lane(l, g, q, gone, cs, cs2, ck)))

# the checkpoint stands in the space of the first lane: when this lane has the turn, its owner says the clause again
def Check.right(l: Nat, +g: N.Prog, +q: Ss.Fix, +cs2: S.Cells, +w: Mm.Buffers, +m: U32, +ck: Maybe<&2, Ss.Call>) -> Data:
  match l:
    case 0n:
      N.Check.now(g, q, cs2, w, m, ck)
    case 1n+_:
      Unit

# LAW, open. The checkpoint, the pages and the limits. Grows: what the turn does to the spaces, from its owner
def Memory.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Re.Links.miss(ls) ->
    @+q: Ss.Fix -> @+m: U32 -> @+ck: Maybe<&2, Ss.Call> -> N.Cells.real(N.Prog.layout(g), u, cs) -> Grows(l, g, q, gone, cs, cs2, ck) -> Check.right(l, g, q, cs2, w, m, ck) -> N.Memory.now(g, q, cs, u, m, ck) -> N.Memory.now(g, q, cs2, w, m, ck)

# LAW, open. What the first lane waits for, and how large a piece is
def Root.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Re.Links.miss(ls) ->
    N.Root.now(u, N.Prog.two(g)) -> N.Root.now(w, N.Prog.two(g))

# LAW, open. Where the pieces are
def Pieces.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Re.Links.miss(ls) ->
    @+m: U32 -> @+p: U32 -> @+k: U32 -> @+c: U32 -> N.Pieces.are(u, N.Prog.two(g), m, p, k, c) -> N.Pieces.are(w, N.Prog.two(g), m, p, k, c)

# LAW, open. The first lane without a task, when another lane has the turn
def Idle.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Re.Links.miss(ls) ->
    @+ts: Re.Tasks() -> {Nat.is_eq(l, 0n) == False{} : Bool} -> N.Root.idle(g, ts, cs, u) -> N.Root.idle(g, ts, cs2, w)

# LAW, open. One word of the first lane that the state names, as the epoch and the mode
def Word.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Re.Links.miss(ls) ->
    @+i: U32 -> @+x: U32 -> S.Yes(Re.Told.has(Re.Told.links(), i)) -> S.Link.is(u, N.Prog.two(g), i, x) -> S.Link.is(w, N.Prog.two(g), i, x)
