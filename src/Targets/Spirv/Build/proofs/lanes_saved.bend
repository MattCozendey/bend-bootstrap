# Saved holds again after a turn of a lane that stays in its call: the statement
# ==============================================================================
#
# UNFINISHED: a statement, no proof. For each kind of turn of ./lanes_lane.bend after which the same lanes do the same tasks: the walk of the lane is longer, and nothing else of the state is new. A turn that changes the
# tasks, what is shown or the notes is not of this kind. Three things come from the owner of the kind:
#   Goes.on     the clause of the lane's own task holds on the buffers after the turn. For the turn in bulk: turned of ./lanes_bulk.bend
#   Keeps       what the turn may write is of the lane: from Touches of ../../Machine/proofs/turn_touches.bend, by its lemma `stays`, and from Save.code
#   the variables of the lane after the turn, and that it can save them
# The rest of the state is the work of this lemma: all other clauses speak of words that are the same.
#
# It speaks only of names of ./lanes_now.bend. On the text of 3fad10b31 it asks too much of the other lanes: N.Lane.goes of another lane has its whole memory in it (S.View.same), and so has N.Halts.at of the first lane, which began a stop in this dispatch while the others go on (N.Mid.off). It is meant for the text with
# handover/lane-sees.patch of wip/simflow, where a lane speaks only of what it sees, and for the same change in N.Halts.at, which that patch does not have.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_lane.bend as L

# What a lane may write in its call
# ---------------------------------

# one word of 32 bits of control
def One.word(+a: Nat) -> Zo.Zone:
  Zo.Zone{True{}, 0, a, 1n}

# its slice, from the word a of control on: the place of the machine, the registers and the frames; then behind the machine what the lane keeps for itself over a dispatch, and what is left of a scan.
# Not its words 0 to 5, which are what the host is asked, and not the words that other lanes read
def Control(+a: Nat, +two: Nat) -> Zo.Zones():
  +k = Nat.add(a, Sl.Slice.links(two))
  [Zo.Zone{True{}, 0, Nat.add(a, 6n), Nat.sub(Sl.Slice.links(two), 6n)}, One.word(Nat.add(k, 20n)), One.word(Nat.add(k, 21n)), One.word(Nat.add(k, 22n)), One.word(Nat.add(k, 44n)), One.word(Nat.add(k, 45n)), One.word(Nat.add(k, U32.to_nat(G.At.ready()))), Zo.Zone{True{}, 0, Nat.add(k, 96n), 4n}]

# places of the memory, in words of 32 bits
def Spots(ps: List<&2, Gc.Spot>) -> Zo.Zones():
  match ps:
    case Nil{}:
      Nil{}
    case Con{Gc.Spot{+a, +n}, rest}:
      Con{Zo.Zone{True{}, 1, Nat.double(a), Nat.double(n)}, Spots(rest)}

# the arrays are of the first lane
def Arrays(l: Nat) -> Zo.Zones():
  match l:
    case 0n:
      [Zo.Zone{True{}, 2, 0n, 1073741824n}]
    case 1n+_:
      Nil{}

# s: the memory of the lane
def Mine(+l: Nat, +y: Rt.Layout, +two: Nat, +s: S.Space) -> Zo.Zones():
  List.append(&2, Zo.Zone, Control(Nat.mul(l, Sl.Slice.size(two)), two), List.append(&2, Zo.Zone, Arrays(l), Spots(S.Space.spans(y, s))))

# From u to w only words of the lane are new. In control that is so in each state, also in a stop, where the state has no cells; for the memory the cells say which places the lane has
def Keeps(+h: L.Here, +g: N.Prog, +u: Mm.Buffers, +w: Mm.Buffers) -> Type:
  (@+j: U32 -> {Tt.Writes(Control(Nat.mul(L.Here.l(h), Sl.Slice.size(N.Prog.two(g))), N.Prog.two(g)), 0, j) == False{} : Bool} -> Sp.Same(u, w, 0, j)) &
    (@+cs: S.Cells -> S.Cells.fine(N.Prog.layout(g), cs) -> @+s: S.Space -> {S.Spaces.of(N.Cells.lanes(cs), L.Here.l(h)) == Some{s} : Maybe<&2, S.Space>} ->
      @+b: U32 -> @+j: U32 -> {Tt.Writes(Mine(L.Here.l(h), N.Prog.layout(g), N.Prog.two(g), s), b, j) == False{} : Bool} -> Sp.Same(u, w, b, j))

# a lane other than the first one that works has a task in its slice: so the state is no stop that began in a dispatch before, where only the first lane works
def Busy(+h: L.Here, +u: Mm.Buffers) -> Data:
  Gc.Alt({L.Here.l(h) == 0n : Nat}, Hp.Ex(U32, d => Gc.And(N.Lane.link(u, L.Here.two(h), L.Here.l(h), 17, d), {U32.is_eq(d, 0) == False{} : Bool})))

# What the lane does goes on
# --------------------------

# the lane that has the task in hand, if there is one
def Hand.of(u: S.Task, +l: Nat) -> Data:
  match u:
    case S.Task{_, S.Hand.runs{k}, _, _}:
      {k == l : Nat}
    case S.Task{_, S.Hand.leaves{k}, _, _}:
      {k == l : Nat}
    case S.Task{_, S.Hand.parks{}, _, _}:
      {l == 0n : Nat}
    case S.Task{_, S.Hand.left{}, _, _}:
      Empty

def Prog.of(t: N.Turn) -> N.Prog:
  match t:
    case N.Turn{g, _, _, _, _, _}:
      g

# the first lane in a stop
def Halts(+h: L.Here, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +bs: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, 0n, L.Here.two(h), v), N.Halts.at(Prog.of(L.Here.t(h)), q, c, ck, v)))

# What the state says of the task of this lane before the turn, it says after it. o: how many lanes are done, cs and said: as the state has them. The first lane may be in a stop, where it collects for the call c
def Goes.on(+h: L.Here, +u: Mm.Buffers, +w: Mm.Buffers) -> Type:
  (@+o: Nat -> @+said: List<&2, Nat> -> @+cs: S.Cells -> @+x: S.Task -> Hand.of(x, L.Here.l(h)) -> N.Task.now(L.Here.t(h), o, said, cs, u, x) -> N.Task.now(L.Here.t(h), o, said, cs, w, x)) &
    (@+e: U32 -> @+cs: S.Cells -> @+x: S.Task -> Hand.of(x, L.Here.l(h)) -> N.Task.goes(Prog.of(L.Here.t(h)), e, Nil{}, cs, u, x) -> N.Task.goes(Prog.of(L.Here.t(h)), e, Nil{}, cs, w, x)) &
      ({L.Here.l(h) == 0n : Nat} -> @+q: Ss.Fix -> @+c: Ss.Call -> @+ck: Maybe<&2, Ss.Call> -> Halts(h, q, c, ck, u) -> Halts(h, q, c, ck, w))

# x saves u, and y saves w
def Saves(+h: L.Here, +x: Me.St, +u: Me.St) -> Data:
  {L.Does(L.Save.code(), L.Here.n(h), x) == Some{u} : Maybe<&2, Me.St>}

# LAW, open. x: before the turn, y: after it
def Saved.law() -> Type:
  @+h: L.Here -> @+x: Me.St -> @+y: Me.St -> @+u: Me.St -> @+w: Me.St -> M.Right(L.Here.t(h)) -> Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))) -> Saves(h, x, u) -> Saves(h, y, w) ->
    Gc.And(L.Known(h, y), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), y)) -> Keeps(h, Prog.of(L.Here.t(h)), C.St.bs(u), C.St.bs(w)) -> Busy(h, C.St.bs(u)) -> Goes.on(h, C.St.bs(u), C.St.bs(w)) -> L.Saved(False{}, h, x) -> L.Saved(False{}, h, y)
