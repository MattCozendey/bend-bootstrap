# The engine: the facts on all turns
# ==================================
#
# Five of the laws the_turns_* (laws.bend, F): the count, the labels, the pages and the
# numbers of the program after any turns. The other five are in turn_homes.bend and
# all_homes.bend.

import Base
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/Wasm/Link/proofs/num_first.bend as Fi
import ../../../Shared/proofs/num.bend as N
import ./turns.bend as Tn
import ./laws.bend as La
import ./link_laws.bend as Li
import ./turn_homes.bend as Th
import ./all_way.bend as Wa
import ./all_labels.bend as Al
import ./all_facts.bend as Fa
import ../../../Shared/proofs/nums.bend as Nu
import ../../../Targets/shared/proofs/turns.bend as Tu
import ../../../Targets/shared/backend.bend as Be

def Li.the_turns_count(t, ts, comes):
  +c = comes
  Fa.turn.count(t, ts, c, Fa.turns.count(ts, Th.comes.right(t, ts, c)))

def few.is(+l: Lk.Linked, h: Li.Few(l)) -> {N.fits(Nu.n27(), Lk.Linked.count(l)) == True{} : Bool}:
  h

def Li.the_turns_pages(t, ts, comes, few):
  +c = comes
  Fa.turn.paged(t, ts, c, Fa.turns.paged(ts, Th.comes.right(t, ts, c)), few.is(Tn.Turns.linked(Con{t, ts}), few))

def Li.the_turns_numbers(t, ts, comes, few, h, side, u, low, b):
  +c = comes
  +d = side
  +i = low
  +w = few.is(Tn.Turns.linked(Con{t, ts}), few)
  Fa.number.is(Tn.Turns.linked(Con{t, ts}), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), h, u, b, d, Fa.turn.paged(t, ts, c, Fa.turns.paged(ts, Th.comes.right(t, ts, c)), w), Fa.turn.num(t, ts, c, h, u, b, d, i, Fa.turns.few(ts, Th.comes.right(t, ts, c)), Fa.turns.num(ts, h, u, b, d, i, Th.comes.right(t, ts, c)), w))

# Labels
# ------

def turn.fine(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +c: Li.Comes(t, ts), h: Al.Fine(Tn.Turns.homes(Ob.Obj, Ob.Obj, ts), Tn.Turns.linked(ts))) -> Al.Fine(Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Tn.Turns.linked(Con{t, ts})):
  %Fa.homes.is(t, ts) : Al.Fine(_, Tn.Turns.linked(Con{t, ts}))
  Al.way.fine(Lk.Pages.depth(), Tn.Turns.linked(ts), Tn.Turns.homes(Ob.Obj, Ob.Obj, ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Tn.Turns.linked(Con{t, ts}), Wa.way(t, ts, c), Th.turns.is(ts), Th.comes.fair(t, ts, c), h)

def fine.nil(+g: G.Reg(Ob.Obj), +l: Lk.Linked, eg: {Nil{} == g : G.Reg(Ob.Obj)}, el: {Lk.Linked.empty() == l : Lk.Linked}) -> Al.Fine(g, l):
  %eg : Al.Fine(_, l)
  %el : Al.Fine(Nil{}, _)
  Al.empty.fine()

# FACT: after any turns the labels are those of the homes and the runtime
def turns.fine(ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(ts)) -> Al.Fine(Tn.Turns.homes(Ob.Obj, Ob.Obj, ts), Tn.Turns.linked(ts)):
  match ts:
    case Nil{}:
      fine.nil(Tn.Turns.homes(Ob.Obj, Ob.Obj, Nil{}), Tn.Turns.linked(Nil{}), {==}, {==})
    case Con{+t, +rest}:
      turn.fine(t, rest, Th.right.comes(t, rest, r), turns.fine(rest, Th.right.rest(t, rest, r)))

def Li.the_turns_labels(t, ts, comes, c):
  +k = comes
  Al.at.same(Tn.Turns.linked(Con{t, ts}), Li.Alone(t, ts), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), c, turn.fine(t, ts, k, turns.fine(ts, Th.comes.right(t, ts, k))), Li.the_turns_runtime(t, ts), Fi.first.labels(Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts})))

def Li.the_turns_others(t, ts, comes):
  +k = comes
  Al.others.same(Tn.Turns.linked(Con{t, ts}), Li.Alone(t, ts), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), turn.fine(t, ts, k, turns.fine(ts, Th.comes.right(t, ts, k))), Li.the_turns_runtime(t, ts), Fi.first.labels(Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts})))
