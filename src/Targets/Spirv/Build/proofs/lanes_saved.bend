# Saved holds again after a turn of a lane that stays in its call: the statement
# ==============================================================================
#
# UNFINISHED: a statement, no proof. For each kind of turn of ./lanes_lane.bend after which the same lanes do the same tasks: the walk of the lane is longer, and nothing else of the state is new. A turn that changes the
# tasks, what is shown or the notes is not of this kind. Three things come from the owner of the kind:
#   Goes.on     the clause of the lane's own task holds on the buffers after the turn. For the turn in bulk: turned of ./lanes_bulk.bend
#   Keeps       the turn writes only in the zones zs: those of Touches of ../../Machine/proofs/turn_touches.bend, with what Save.code writes. Mine.low, Mine.all: these zones are of the lane
#   the variables of the lane after the turn, and that it can save them
# The rest of the state is the work of this lemma: all other clauses speak of words that are the same.
#
# The state says of each lane only what it sees (Se.Lane.held in N.Lane.goes): held.keeps of ./lanes_sees.bend is the half on the other lanes. OPEN in the text: N.Halts.at still has the whole memory in it (S.View.same), and
# in N.Mid.off the first lane is in a stop while the others write their cells. Until that clause says less, this law cannot be proven for a lane other than the first one in that state.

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
import ../../Machine/proofs/note_code.bend as Nc
import ../../Machine/proofs/writes.bend as W
import ./lanes_own_view.bend as O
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

# each write of ps is in one of the zones
def Puts.in(ps: O.Ps(), +zs: Zo.Zones()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Nc.Note{+b, +i, _}, rest}:
      Gc.And({Tt.Writes(zs, b, i) == True{} : Bool}, Puts.in(rest, zs))

# u is z after some writes in the zones zs
def From(+zs: Zo.Zones(), +z: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Hp.Ex(O.Ps(), ps => Gc.And({O.Puts(ps, z) == Some{u} : O.Ms()}, Puts.in(ps, zs)))

# one of the zones is in the buffer b
def Zones.on(zs: Zo.Zones(), +b: U32) -> Bool:
  match zs:
    case Nil{}:
      False{}
    case Con{Zo.Zone{_, c, _, _}, rest}:
      U32.is_eq(b, c) || Zones.on(rest, b)

# how many words the buffer b has
def Long(+z: Mm.Buffers, +b: U32) -> Nat:
  U32.to_nat(Maybe.default(&2, U32, W.Size(z, b), 0))

# the first n words of the buffer b are the same, but for those that a write in the zones can reach
def Words.but(n: Nat, +zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, +b: U32) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+(+p):
      Gc.And(Gc.Alt({Tt.Writes(zs, b, Gr.U(p)) == True{} : Bool}, {Me.Read(z, b, Gr.U(p)) == Me.Read(y, b, Gr.U(p)) : Maybe<&2, U32>}), Words.but(p, zs, z, y, b))

# the buffer b is the same, or a zone is in it: then it has the same size, and the same words outside of the zones
def Like.at(+zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, +b: U32) -> Data:
  Gc.Alt({Mm.Buffers.at(z, b) == Mm.Buffers.at(y, b) : Maybe<&2, Mm.Buffer>}, Gc.And({Zones.on(zs, b) == True{} : Bool}, Gc.And({W.Size(z, b) == W.Size(y, b) : Maybe<&2, U32>}, Words.but(Long(z, b), zs, z, y, b))))

def Like(+zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers) -> Data:
  Gc.And(Like.at(zs, z, y, 0), Gc.And(Like.at(zs, z, y, 1), Gc.And(Like.at(zs, z, y, 2), Like.at(zs, z, y, 3))))

# Only words of the zones zs are different in u and w: they come by writes there from z and y, which are alike. For a turn these are the buffers before and after it: u has what the lane saves before, w what it saves after it.
# What a turn did is known word by word, on the view of the lane, so y need not be z after some writes. It is Data, as a proof uses it for each word
def Keeps(+zs: Zo.Zones(), +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, z => Hp.Ex(Mm.Buffers, y => Gc.And(Like(zs, z, y), Gc.And(From(zs, z, u), From(zs, y, w)))))

# The zones are of the lane. In a stop the state has no cells: then only those of control count, and the memory is of the first lane alone
def Mine.all(+h: L.Here, +g: N.Prog, +zs: Zo.Zones()) -> Type:
  @+cs: S.Cells -> S.Cells.fine(N.Prog.layout(g), cs) -> @+s: S.Space -> {S.Spaces.of(N.Cells.lanes(cs), L.Here.l(h)) == Some{s} : Maybe<&2, S.Space>} -> {Tt.Zones.within(zs, Mine(L.Here.l(h), N.Prog.layout(g), N.Prog.two(g), s)) == True{} : Bool}

# those that are in control
def Low(zs: Zo.Zones()) -> Zo.Zones():
  match zs:
    case Nil{}:
      Nil{}
    case Con{Zo.Zone{w, +b, a, n}, rest}:
      +r = Low(rest)
      Bool.pick(Zo.Zones(), U32.is_eq(b, 0), Con{Zo.Zone{w, b, a, n}, r}, r)

def Mine.low(+h: L.Here, +g: N.Prog, +zs: Zo.Zones()) -> Data:
  {Tt.Zones.within(Low(zs), Control(Nat.mul(L.Here.l(h), Sl.Slice.size(N.Prog.two(g))), N.Prog.two(g))) == True{} : Bool}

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
  @+h: L.Here -> @+x: Me.St -> @+y: Me.St -> @+u: Me.St -> @+w: Me.St -> @+zs: Zo.Zones() -> M.Right(L.Here.t(h)) -> Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))) -> Saves(h, x, u) -> Saves(h, y, w) ->
    Gc.And(L.Known(h, y), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), y)) -> Keeps(zs, C.St.bs(u), C.St.bs(w)) -> Mine.low(h, Prog.of(L.Here.t(h)), zs) -> Mine.all(h, Prog.of(L.Here.t(h)), zs) -> Busy(h, C.St.bs(u)) -> Goes.on(h, C.St.bs(u), C.St.bs(w)) -> L.Saved(False{}, h, x) -> L.Saved(False{}, h, y)
