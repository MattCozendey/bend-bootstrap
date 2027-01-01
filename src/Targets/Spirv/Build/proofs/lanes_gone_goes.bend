# The room of a lane that is about to give its work up
# =====================================================
#
# A lane that left is at rest: its space is that of the state, and the memory counts it. LEMMA goes: what ./lanes_quits_turn.bend asks of the room of a lane that fails. v: its slice. Task.leaves of ./lanes_now.bend says all of it.

import Base
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ./lanes_apart.bend as Ap
import ./lanes_first_step.bend as Fz
import ./lanes_holds.bend as H
import ./lanes_left_watch.bend as Lw
import ./lanes_now.bend as N
import ./lanes_quits_goes.bend as Qg
import ./lanes_quits_on.bend as Qon
import ./lanes_quits_turn.bend as Qu
import ./lanes_room.bend as Ro2
import ./lanes_state.bend as S

def Es() -> Data:
  List<&2, S.Entry>

# The last word of its space is in the memory
# -------------------------------------------

def up(+y: Rl.Layout, s: S.Space, +hi: Nat, h: Ap.Within(S.Space.spans(y, s), 0n, hi)) -> Gc.Le(N.Space.last(s), hi):
  match s h:
    case S.Space{+start, +lim, +base, +old, +r, _} Tuple{_, Tuple{_, Tuple{Tuple{_, +x}, _}}}:
      K.le.trans(Gc.Regs.end(r), Nat.add(Nat.sub(Gc.Regs.end(r), old), old), hi, Ap.end.up(old, Gc.Regs.end(r)), x)

def holds.at(+y: Rl.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +u: Mm.Buffers, +v: Mm.Buffers, +z: {W.Size(v, 1) == W.Size(u, 1) : Maybe<&2, U32>}, +of: Ap.Of(ss, l, s), h: N.Cells.real(y, u, S.Cells{m, shown, notes, ss})) -> Ro2.Holds(v, N.Space.last(s)):
  match h:
    case Tuple{_, Tuple{+n, Tuple{+e, +w}}}:
      (n, (Equal.trans(Maybe<&2, U32>, W.Size(v, 1), W.Size(u, 1), Some{n}, z, e), up(y, s, U32.to_nat(U32.shrn(n, 1n)), Lw.within.of(ss, y, l, s, U32.to_nat(U32.shrn(n, 1n)), of, Fz.last(notes, S.Spaces.spans(ss, y), U32.to_nat(U32.shrn(n, 1n)), Fz.last(shown, List.append(&2, Gc.Spot, notes, S.Spaces.spans(ss, y)), U32.to_nat(U32.shrn(n, 1n)), w))))))

def holds(+y: Rl.Layout, +cs: S.Cells, +l: Nat, +s: S.Space, +u: Mm.Buffers, +v: Mm.Buffers, +z: {W.Size(v, 1) == W.Size(u, 1) : Maybe<&2, U32>}, +of: Ap.Of(N.Cells.lanes(cs), l, s), h: N.Cells.real(y, u, cs)) -> Ro2.Holds(v, N.Space.last(s)):
  match cs of h:
    case S.Cells{+m, +shown, +notes, +ss} of h:
      holds.at(y, m, shown, notes, ss, l, s, u, v, z, of, h)

# The words that the space counts
# -------------------------------

def nx(s: S.Space) -> Nt.Wd:
  match s:
    case S.Space{_, _, _, _, Gc.Regs{_, _, _, _, _, _, _, +next}, _}:
      next

def grown(s: S.Space) -> {s == Ro2.Grown(s, N.Space.last(s), nx(s)) : S.Space}:
  match s:
    case S.Space{_, _, _, _, Gc.Regs{_, _, _, _, _, _, _, _}, _}:
      {==}

def rests(+n: Lr.Nums, cs: S.Cells, +v: Mm.Buffers, +s: S.Space, h: N.Room.rests(n, cs, v, s)) -> Gc.And(N.Space.idle(n, v, s), Ro2.Counts(n, v, s)):
  match cs h:
    case S.Cells{_, _, _, _} Tuple{+a, Tuple{_, +b}}:
      (a, b)

def moved(+g: N.Prog, +j: Nat, +s: S.Space, +v: Mm.Buffers, ho: Ro2.Holds(v, N.Space.last(s)), h: Gc.And(N.Space.idle(N.Prog.nums(g), v, s), Ro2.Counts(N.Prog.nums(g), v, s))) -> Ro2.Moved(g, 1n+j, s, v):
  match h:
    case Tuple{a, +b}:
      (N.Space.last(s), (nx(s), ((Inl{{==}}, (Unit{}, ho)), ((%grown(s) : N.Space.idle(N.Prog.nums(g), v, _); a), b))))

# All of the lane
# ---------------

def Room(+g: N.Prog, +l: Nat, +cs: S.Cells, +v: Mm.Buffers, +u: Mm.Buffers, +e: U32) -> Data:
  Hp.Ex(S.Space, s => Hp.Ex(Nat, en => Hp.Ex(Nt.Wd, x => Qu.Goes(g, l, N.Cells.lanes(cs), s, en, x, v, u, e))))

def put(+g: N.Prog, +j: Nat, +cs: S.Cells, +v: Mm.Buffers, +u: Mm.Buffers, +e: U32, +s: S.Space, +of: Ap.Of(N.Cells.lanes(cs), 1n+j, s), vw: S.View.of(u, 1n+j, N.Prog.two(g), v), ec: S.Link.is(v, N.Prog.two(g), G.At.echo(), 0), en: S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), +ps: N.Spaces.pages(N.Cells.lanes(cs), N.Prog.layout(g)), h: Ro2.Moved(g, 1n+j, s, v)) -> Room(g, 1n+j, cs, v, u, e):
  match h:
    case Tuple{+en2, Tuple{+x, Tuple{Tuple{+a, Tuple{p, b}}, c}}}:
      (s, (en2, (x, ((of, (a, (Qg.pages(1n+j, N.Cells.lanes(cs), N.Prog.layout(g), s, en2, x, of, a, ps, p), b))), (c, (vw, (ec, en)))))))

# u: the memory. v: the slice of the lane
def Goes(+g: N.Prog, +j: Nat, +wn: S.Own, +es: Es(), +id: Nat, +cs: S.Cells, +u: Mm.Buffers, +e: U32) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(Room(g, 1n+j, cs, v, u, e), Gc.And(S.View.of(u, 1n+j, N.Prog.two(g), v), Gc.And(S.Own.at(Some{wn}, v, N.Prog.two(g)), N.Waits.at(v, N.Prog.two(g), Some{wn}, es, id)))))

def own(+v: Mm.Buffers, +two: Nat, +wn: S.Own, +es: Es(), +id: Nat, h: N.Waits.at(v, two, Some{wn}, es, id)) -> S.Own.at(Some{wn}, v, two):
  match h:
    case Tuple{_, Tuple{+a, _}}:
      a

def lane(+g: N.Prog, +j: Nat, +wn: S.Own, +es: Es(), +id: Nat, +r: Nc.Beside, +fs: S.Frames(), +cs: S.Cells, +u: Mm.Buffers, +v: Mm.Buffers, +e: U32, +s: S.Space, +re: N.Cells.real(N.Prog.layout(g), u, cs), +ps: N.Spaces.pages(N.Cells.lanes(cs), N.Prog.layout(g)), +vw: S.View.of(u, 1n+j, N.Prog.two(g), v), +ep: S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), +of: Ap.Of(N.Cells.lanes(cs), 1n+j, s), h: N.Lane.leaves(g, 1n+j, Some{wn}, es, r, fs, id, cs, s, v)) -> Goes(g, j, wn, es, id, cs, u, e):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, +ec}}, Tuple{_, Tuple{_, Tuple{+wt, Tuple{_, +rr}}}}}}}}}}}}}:
      (v, (put(g, j, cs, v, u, e, s, of, vw, ec, ep, ps, moved(g, j, s, v, holds(N.Prog.layout(g), cs, 1n+j, s, u, v, Qon.size.view(1n+j, N.Prog.two(g), v, u, vw), of, re), rests(N.Prog.nums(g), cs, v, s, rr))), (vw, (own(v, N.Prog.two(g), wn, es, id, wt), wt))))

# LEMMA
def goes(+g: N.Prog, +b: U32, +e: U32, +said: List<&2, Nat>, +cs: S.Cells, +u: Mm.Buffers, +j: Nat, +wn: S.Own, +es: Es(), +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +re: N.Cells.real(N.Prog.layout(g), u, cs), +ps: N.Spaces.pages(N.Cells.lanes(cs), N.Prog.layout(g)), h: N.Task.leaves(g, b, e, said, cs, u, S.Task{Some{wn}, S.Hand.leaves{1n+j}, S.Point.waits{id, o, r, fs}, es})) -> Goes(g, j, wn, es, id, cs, u, e):
  match h:
    case Tuple{_, Tuple{_, Tuple{+v, Tuple{+vw, Tuple{Tuple{+ep, _}, Tuple{_, Tuple{+s, Tuple{+of, +la}}}}}}}}:
      lane(g, j, wn, es, id, r, fs, cs, u, v, e, s, re, ps, vw, ep, of, la)
