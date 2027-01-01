# What stays of the state: the other lanes, with a task or without
# ================================================================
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
import ./lanes_rest_records.bend as Rr

# the first lane has nothing to say a second time, or another lane has the turn
def Other(+l: Nat) -> Data:
  {Nat.is_eq(l, 0n) == False{} : Bool}

# LAW, open. What the first lane says a second time, when another lane has the turn
def Echo.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+wd: Nat -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) ->
    @+ts: Re.Tasks() -> @+said: Re.Nats() -> @+o: Nat -> Other(l) -> Gc.Le(1n+l, o) -> Gc.Le(wd, 64n) -> S.Yes(U32.is_lt(r, 2)) -> Re.Links.boards(ls) -> N.Cells.real(N.Prog.layout(g), u, cs) -> Rr.Works(rs, S.Tasks.owns(ts)) -> N.Echo.now(N.Turn{g, q, s, r, e, wd}, o, N.Prog.two(g), u, u, N.Cells.notes(cs), ts, said) -> N.Echo.now(N.Turn{g, q, s, r, e, wd}, o, N.Prog.two(g), w, w, N.Cells.notes(cs2), ts, said)

# LAW, open. All other lanes from 1 to k. Re.Lanes.but leaves the lane l out: its owner gives Re.Own.lane. A lane that left a task (N.Lane.gone) still speaks of a record that nobody works for or wants and that has no value: the turn writes no value there (Recs.known)
def Lanes.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+wd: Nat -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) ->
    @+k: Nat -> @+ts: Re.Tasks() -> @+said: Re.Nats() -> @+o: Nat -> @+p: U32 -> @+n: U32 -> @+c: U32 -> @+m: U32 -> N.Pieces.are(u, N.Prog.two(g), m, p, n, c, cs) -> N.Class.now(u, N.Prog.two(g)) -> Gc.Le(1n+k, 64n) -> Gc.Le(1n+l, o) -> Gc.Le(wd, 64n) -> N.Cells.real(N.Prog.layout(g), u, cs) -> Re.Recs.known(rs, List.append(&2, Nat, S.Tasks.owns(ts), List.append(&2, Nat, S.Tasks.wants(ts), said))) -> Rr.Works(rs, S.Tasks.owns(ts)) -> Re.Echo.over(g, l, rs, ls, u, w) -> S.Yes(U32.is_lt(r, 2)) -> Re.Links.boards(ls) ->
      N.Lanes.now(k, N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs, u, p, n, c) -> Re.Lanes.but(k, l, N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs2, w, p, n, c)

# LAW. The same, when nothing is known of the lane l before it
def Buts.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+wd: Nat -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) ->
    @+k: Nat -> @+ts: Re.Tasks() -> @+said: Re.Nats() -> @+o: Nat -> @+p: U32 -> @+n: U32 -> @+c: U32 -> @+m: U32 -> N.Pieces.are(u, N.Prog.two(g), m, p, n, c, cs) -> N.Class.now(u, N.Prog.two(g)) -> Gc.Le(1n+k, 64n) -> Gc.Le(1n+l, o) -> Gc.Le(wd, 64n) -> N.Cells.real(N.Prog.layout(g), u, cs) -> Re.Recs.known(rs, List.append(&2, Nat, S.Tasks.owns(ts), List.append(&2, Nat, S.Tasks.wants(ts), said))) -> Rr.Works(rs, S.Tasks.owns(ts)) -> Re.Echo.over(g, l, rs, ls, u, w) -> S.Yes(U32.is_lt(r, 2)) -> Re.Links.boards(ls) ->
      Re.Lanes.but(k, l, N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs, u, p, n, c) -> Re.Lanes.but(k, l, N.Turn{g, q, s, r, e, wd}, g, e, o, ts, said, cs2, w, p, n, c)

# LAW, open. With the clause of the lane l it is whole again
def Fill.law() -> Type:
  @+t: N.Turn -> @+g: N.Prog -> @+e: U32 -> @+k: Nat -> @+l: Nat -> @+ts: Re.Tasks() -> @+said: Re.Nats() -> @+o: Nat -> @+cs: S.Cells -> @+w: Mm.Buffers -> @+p: U32 -> @+n: U32 -> @+c: U32 -> Re.Lanes.but(k, 1n+l, t, g, e, o, ts, said, cs, w, p, n, c) ->
    Re.Own.lane(t, g, e, o, ts, said, cs, w, p, n, c, l) -> N.Lanes.now(k, t, g, e, o, ts, said, cs, w, p, n, c)
