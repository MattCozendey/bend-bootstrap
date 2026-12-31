# What stays of the state: the first lane
# =======================================
#
# UNFINISHED: statements, no proofs. See ./lanes_rest.bend: u and cs are before the turn of the lane l, w and cs2 after it.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re

# the cells are the same, or the spaces of the lanes keep their pages and the first lane its limits (Spaces.pages, Root.limits)
def Grows(+g: N.Prog, +q: Ss.Fix, +cs: S.Cells, +cs2: S.Cells, +ck: Maybe<&2, Ss.Call>) -> Data:
  Gc.Alt({cs == cs2 : S.Cells}, Gc.And(N.Spaces.pages(N.Cells.lanes(cs2), N.Prog.layout(g)), N.Root.limits(N.Cells.lanes(cs2), N.Prog.layout(g), q, ck)))

# the checkpoint stands in the space of the first lane: when this lane has the turn, its owner says the clause again
def Check.right(l: Nat, +g: N.Prog, +q: Ss.Fix, +cs2: S.Cells, +w: Mm.Buffers, +m: U32, +ck: Maybe<&2, Ss.Call>) -> Data:
  match l:
    case 0n:
      N.Check.now(g, q, cs2, w, m, ck)
    case 1n+_:
      Unit

# LAW, open. The checkpoint, the pages and the limits. Grows: what the turn does to the spaces, from its owner. Nothing for a turn that keeps the cells
def Memory.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) ->
    @+q: Ss.Fix -> @+m: U32 -> @+ck: Maybe<&2, Ss.Call> -> N.Cells.real(N.Prog.layout(g), u, cs) -> Grows(g, q, cs, cs2, ck) -> Check.right(l, g, q, cs2, w, m, ck) -> N.Memory.now(g, q, cs, u, m, ck) -> N.Memory.now(g, q, cs2, w, m, ck)

# LAW, open. What the first lane waits for, and how large a piece is
def Root.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) ->
    N.Root.now(u, N.Prog.two(g)) -> N.Root.now(w, N.Prog.two(g))

# LAW, open. Where the pieces are
def Pieces.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) ->
    @+m: U32 -> @+p: U32 -> @+k: U32 -> @+c: U32 -> N.Pieces.are(u, N.Prog.two(g), m, p, k, c) -> N.Pieces.are(w, N.Prog.two(g), m, p, k, c)

# LAW, open. The first lane without a task, when another lane has the turn
def Idle.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) ->
    @+ts: Re.Tasks() -> {Nat.is_eq(l, 0n) == False{} : Bool} -> N.Root.idle(g, ts, cs, u) -> N.Root.idle(g, ts, cs2, w)

# LAW, open. One word of the first lane that the state names, as the epoch and the mode
def Word.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) ->
    @+i: U32 -> @+x: U32 -> S.Yes(Re.Told.has(Re.Told.links(), i)) -> S.Link.is(u, N.Prog.two(g), i, x) -> S.Link.is(w, N.Prog.two(g), i, x)
