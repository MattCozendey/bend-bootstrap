# One more lane had its turn: the statement
# =========================================
#
# N.Others.now, N.Read.now and N.Deal.now of ./lanes_now.bend say what is so after the first l lanes. The lane l decides, and with no word of the memory changed they say it after 1 + l lanes, for all but what the lane l has itself:
#
#   the offers of the lane that others take in this dispatch are given now: Gv.All.give of ./lanes_give.bend. How many: As.Gives, by the boards xs
#   the tasks of the lane itself are left out (Less). Who proves one kind of pass says them anew, for the words that this pass writes
#
# This holds for each lane, and for each way that a lane decides. ./lanes_give.bend has that the tasks still mean what the program does (means), and the clauses on the first task and on the mode (alone, done).
# Two clauses are not in ./lanes_now.bend yet, and are premises here:
#
#   Reached   who is said to take an offer takes it by boards of the last dispatch. No lane reads more of them (Board.begin of ../../Machine/group.bend)
#   Noted     the record of each offer that somebody has or wants, or that has a value, is one of the notes. So two of them have not the same address in bytes

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_taken.bend as T
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_give.bend as Gv
import ./lanes_lists.bend as Ls

# the tasks that the lane l has not
def Less(+l: Nat, ts: T.Tasks()) -> T.Tasks():
  match ts:
    case Nil{}:
      Nil{}
    case Con{+u, rest}:
      +more = {Less(l, rest) : T.Tasks()}
      Bool.pick(T.Tasks(), S.Nats.has(S.Tasks.lanes([u]), l), more, Con{u, more})

# the numbers of all offers that count
def Numbers(+a: S.All) -> T.Nats():
  List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), List.append(&2, Nat, S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a))))

def Noted(ids: T.Nats(), +notes: List<&2, Gc.Spot>) -> Data:
  match ids:
    case Nil{}:
      Unit
    case Con{+id, rest}:
      Gc.And(Gc.Spots.has(notes, id, S.Record.words()), Noted(rest, notes))

# the lane owes no word in the bank r, which the next dispatch reads. As Echoed of ./lanes_lane.bend
def Quits(+bs: Mm.Buffers, +two: Nat, +l: Nat, +r: U32) -> Data:
  Gc.Alt(N.Lane.link(bs, two, l, G.At.echo(), 0), Hp.Ex(Nat, id => N.Lane.link(bs, two, l, G.At.echo(), U32.add(S.Bytes(id), U32.shln(U32.add(2, N.Other(r)), 2n)))))

# the boards of the lanes that are in this dispatch and were in the last one
def Boards(+xs: Ls.Words(), +g: N.Prog, +r: U32, +e: U32, +w: Nat, +w0: Nat, +bs: Mm.Buffers) -> Data:
  Gc.And(N.Shows(xs, bs, N.Prog.two(g), N.Other(r), e), {Ls.Len(xs) == Nat.min(w, w0) : Nat})

def Now(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Nat, +w0: Nat, +a: S.All, +us: T.Tasks(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32) -> Data:
  Gc.And(N.Others.now(N.Turn{g, q, s, r, e, w}, o, a, us, cs, bs, p, k, c), Gc.And(N.Read.now(N.Turn{g, q, s, r, e, w}, o, w0, N.All.tasks(a), bs), N.Deal.now(N.Turn{g, q, s, r, e, w}, o, w0, N.All.tasks(a), cs, bs)))

# STATEMENT. us: the tasks that the state speaks of, all or all but the first one, as in N.Others.now
def Law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+w: Nat -> @+l: Nat -> @+w0: Nat -> @+a: S.All -> @+us: T.Tasks() -> @+cs: S.Cells -> @+bs: Mm.Buffers -> @+p: U32 -> @+k: U32 -> @+c: U32 -> @+xs: Ls.Words() ->
    Gc.And(Gc.And(Gc.Le(1n+l, w), Gc.Le(w, N.Lanes.most())), Gc.And(S.Yes(U32.is_lt(r, 2)), Gc.And(M.Whole(bs, 1), Sw.Small(N.Prog.two(g))))) -> Noted(Numbers(a), N.Cells.notes(cs)) -> Quits(bs, N.Prog.two(g), l, r) -> Boards(xs, g, r, e, w, w0, bs) ->
      Now(g, q, s, r, e, w, l, w0, a, us, cs, bs, p, k, c) -> Now(g, q, s, r, e, w, 1n+l, w0, Gv.All.give(l, As.Gives(xs, l), a), Less(l, us), cs, bs, p, k, c)
