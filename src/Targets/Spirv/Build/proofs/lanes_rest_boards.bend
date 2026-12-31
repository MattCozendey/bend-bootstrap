# What stays of the state: the boards, the banks and the numbers in control
# =========================================================================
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

# These clauses read only control, and of the cells only what the lanes have there. The turn writes no word of a board, a bank, an epoch or a width (Re.Links.miss).

# LAW, open. The boards of the lanes before l, which had their turn
def Boards.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Re.Links.miss(ls) ->
    @+k: Nat -> @+b: U32 -> @+e: U32 -> @+ts: Re.Tasks() -> Gc.Le(k, 64n) -> S.Yes(U32.is_lt(b, 2)) -> N.Boards.now(k, u, N.Prog.two(g), b, e, ts) -> N.Boards.now(k, w, N.Prog.two(g), b, e, ts)

# LAW, open. What the boards say of the pages, for the lanes from 1 to k: all before l, as l itself may get its space in this turn. p, n and c are the pieces that the first lane has
def Pages.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Re.Links.miss(ls) ->
    @+k: Nat -> @+b: U32 -> @+e: U32 -> @+p: U32 -> @+n: U32 -> @+c: U32 -> @+m: U32 -> N.Pieces.are(u, N.Prog.two(g), m, p, n, c) -> N.Class.now(u, N.Prog.two(g)) -> Gc.Alt({k == 0n : Nat}, Gc.Le(1n+k, l)) -> S.Yes(U32.is_lt(b, 2)) -> N.Boards.pages(k, u, N.Prog.two(g), b, e, cs, p, n, c) -> N.Boards.pages(k, w, N.Prog.two(g), b, e, cs2, p, n, c)

# LAW, open. What the lanes read
def Read.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+wd: Nat -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Re.Links.miss(ls) ->
    @+o: Nat -> @+w0: Nat -> @+ts: Re.Tasks() -> Gc.Le(1n+l, o) -> Gc.Le(w0, 64n) -> S.Yes(U32.is_lt(r, 2)) -> N.Read.now(N.Turn{g, q, s, r, e, wd}, o, w0, ts, u) -> N.Read.now(N.Turn{g, q, s, r, e, wd}, o, w0, ts, w)

# LAW, open. Who takes what. The records of the tasks that are due say the same (Recs.harmless)
def Deal.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+wd: Nat -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Re.Links.miss(ls) ->
    @+o: Nat -> @+w0: Nat -> @+ts: Re.Tasks() -> Gc.Le(1n+l, o) -> Gc.Le(w0, 64n) -> Gc.Le(wd, 64n) -> S.Yes(U32.is_lt(r, 2)) -> Re.Recs.harmless(rs, S.Tasks.owns(Re.Tasks.but(ts, l)), u) -> N.Deal.now(N.Turn{g, q, s, r, e, wd}, o, w0, ts, cs, u) -> N.Deal.now(N.Turn{g, q, s, r, e, wd}, o, w0, ts, cs2, w)

# LAW, open. The words that the first lane says to all
def Firsts.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Re.Links.miss(ls) ->
    @+b: U32 -> @+e: U32 -> @+n: Nat -> @+m: U32 -> @+p: U32 -> @+k: U32 -> @+c: U32 -> S.Yes(U32.is_lt(b, 2)) -> N.Firsts(u, N.Prog.two(g), b, e, n, m, p, k, c) -> N.Firsts(w, N.Prog.two(g), b, e, n, m, p, k, c)

# LAW, open. The banks
def Banks.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Re.Links.miss(ls) ->
    @+r: U32 -> @+o: Nat -> @+n: Nat -> N.Banks.now(u, N.Prog.two(g), r, o, n) -> N.Banks.now(w, N.Prog.two(g), r, o, n)

# LAW, open. The mode
def Mode.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Re.Links.miss(ls) ->
    @+r: U32 -> @+e: U32 -> @+ts: Re.Tasks() -> @+o: Nat -> @+m: U32 -> Gc.Le(o, 64n) -> S.Yes(U32.is_lt(r, 2)) -> N.Mode.now(u, N.Prog.two(g), r, e, ts, o, m) -> N.Mode.now(w, N.Prog.two(g), r, e, ts, o, m)
