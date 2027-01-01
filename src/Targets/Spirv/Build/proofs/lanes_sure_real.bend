# A call whose walk has a jump that is sure
# =========================================
#
# N.Since asks of each turn before a fork: it does not come to the start of a function of the program or of the runtime (N.Fns), or its jump is not sure (N.Sure) and goes back from no collection (N.Back). Here is a state that is
# written down: the state of ./lanes_real_offer.bend, with other code. The first lane is at the start of A. Its first turn is a jump that is sure, into the collector, which is none of these functions: so the lane is 1 turn behind the
# start of its call. FACT back: the second turn goes back to the start of A with its argument, as the end of a collection does (the high half of the word is 1920). That jump is not sure, and still no walk goes over it: there a new walk begins.
#
# The code is made for this. FACT ends: when the first jump gives its value to the bottom frame, it is sure and comes to a start. No walk goes over it: there the next call begins. FACT goes: N.Lane.goes holds of the first lane with this walk, with the number 1.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_state.bend as S
import ./lanes_shown.bend as Sn
import ./lanes_jumps_real.bend as Jr
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ./lanes_real_offer.bend as Ro
import ../../Machine/proofs/slice_view.bend as Vw
import ./lanes_control.bend as Lc
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as Wr
import ./lanes_words.bend as Lw
import ./lanes_real_code.bend as Rc

# goto_one, with the word that it goes to in the code. The word of the value is there too, or it is a local
def Goes(+value: U32) -> U32:
  U32.or(Ma.Op.number(Ma.Op.goto_one{}), U32.or(256, value))

# the code of A is from the word 5 on, that of the bottom frame from the word 205 on, and that of the collector from the word 305 on: first how many words it takes, and then the instructions. at: where the first jump goes
def Code(+at: U32) -> Mm.Buffer:
  Mm.Buffer{1024, Jr.Words([Jr.Spot{4, 8}, Jr.Spot{5, 1}, Jr.Spot{6, Goes(1024)}, Jr.Spot{7, 6}, Jr.Spot{8, 8}, Jr.Spot{9, 1}, Jr.Spot{12, at}, Jr.Spot{13, Ro.Hi(Ro.Done())}, Jr.Spot{14, 0}, Jr.Spot{15, 0},
    Jr.Spot{205, 1}, Jr.Spot{305, 1}, Jr.Spot{306, Goes(0)}, Jr.Spot{307, 6}, Jr.Spot{308, 4294967292}, Jr.Spot{309, 1}, Jr.Spot{312, 5}, Jr.Spot{313, 1920}]), Tr.Tree.none{}}

# control says that the lane is behind its first turn
def Control() -> Mm.Buffer:
  Mm.Buffer{Ro.Size(), Jr.Words(List.append(&2, Jr.Spot, [Jr.Spot{6, 306}, Jr.Spot{7, 76}, Jr.Spot{8, 72}], Ro.Spots())), Tr.Tree.none{}}

def Bs(+at: U32) -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 3, Code(at)), 1, Ro.Cells()), 2, Mm.Buffer{16384, Tr.Tree.none{}, Tr.Tree.none{}}), 0, Control())

def V(+at: U32) -> Mm.Buffers:
  Vw.Of(Bs(at), 0, 512n)

# The turns
# ---------

def Vs() -> Data:
  List<&2, U32>

def Vars(m: Maybe<&2, Me.St>) -> Vs():
  match m:
    case Some{Me.St{ws, _}}:
      ws
    case None{}:
      Nil{}

def Next(+vs: Vs(), +at: U32) -> Vs():
  Vars(Me.Code.run(Ma.Turn(), 0, 0, 0, vs, V(at)))

def W0() -> Vs():
  S.Cpu.vars(Ro.Cpu(6), Gr.U(8n))

def W1() -> Vs():
  Next(W0(), 305)

def W2() -> Vs():
  Next(W1(), 305)

# the machine behind the first turn
def Mid() -> S.Cpu:
  S.Cpu{306, 76, 72, 1, 4294967295}

def first() -> N.Turned(N.Prog.two(Ro.Prog()), W0(), V(305), W1(), V(305)):
  (({==}, Inl{(6, (Goes(1024), ({==}, ({==}, {==}))))}), {==})

def second() -> N.Turned(N.Prog.two(Ro.Prog()), W1(), V(305), W2(), V(305)):
  (({==}, Inl{(306, (Goes(0), ({==}, ({==}, {==}))))}), {==})

# FACT: the first jump is sure, and comes to no function of the program. The second one comes to one, is not sure, and goes back from a collection
def sure() -> {Me.Exp.eval(N.Sure(), 0, W1(), V(305)) == Some{1} : Maybe<&2, U32>}:
  {==}

def inside() -> N.Inside(0n, Ro.Prog(), W1(), V(305)):
  (Unit{}, (Mid(), (({==}, ({==}, ({==}, ({==}, {==})))), ({==}, Inl{{==}}))))

def enters() -> {N.Enters(Ro.Prog(), Ro.Cpu(6)) == True{} : Bool}:
  {==}

def back() -> Gc.And({Me.Exp.eval(N.Sure(), 0, W2(), V(305)) == Some{0} : Maybe<&2, U32>}, {Me.Exp.eval(N.Back(), 0, W2(), V(305)) == Some{1} : Maybe<&2, U32>}):
  ({==}, {==})

# THE WALK
def since() -> N.Since(1n, 0n, Ro.Prog(), Ro.Cpu(6), V(305), Mid(), V(305), False{}, Nil{}):
  Inr{Inl{(W1(), (V(305), ((first(), ({==}, Inl{inside()})), ({==}, ({==}, (({==}, ({==}, ({==}, ({==}, {==})))), {==}))))))}}

# FACT: a value for the bottom frame
def Last() -> Vs():
  Next(W0(), 205)

def last() -> N.Turned(N.Prog.two(Ro.Prog()), W0(), V(205), Last(), V(205)):
  (({==}, Inl{(6, (Goes(1024), ({==}, ({==}, {==}))))}), {==})

def ends() -> Gc.And(S.Vars.cpu(Last(), S.Cpu{206, 76, 72, 1, 4294967295}), Gc.And({N.Enters(Ro.Prog(), S.Cpu{206, 76, 72, 1, 4294967295}) == True{} : Bool}, {Me.Exp.eval(N.Sure(), 0, Last(), V(205)) == Some{1} : Maybe<&2, U32>})):
  (({==}, ({==}, ({==}, ({==}, {==})))), ({==}, {==}))

# THE LANE: N.Lane.goes with this walk. What it says of the memory and of the slice is as in ./lanes_real_offer.bend, since only the code is another one
def same() -> Lc.Same1(Ro.V(0n), V(305)):
  {==}

def memory() -> Lw.Words(Ro.Mem(), Ro.Nums(), Ro.Marks(), V(305), 1, 0n):
  Lc.cells(Ro.Mem(), Ro.V(0n), V(305), same(), Ro.Nums(), Ro.Marks(), Ro.memory(0n))

def call.of(+w: Lw.Words(Ro.Mem(), Ro.Nums(), Ro.Marks(), V(305), 1, 0n)) -> N.Call.at(Ro.Nums(), Ro.Marks(), 4n, 0n, Sn.Call.a(), Ro.Frame(), Ro.Cpu(6), V(305), Ro.Cs(), Ro.Root()):
  (False{}, (5, (Ro.Root.args(), (({==}, ({==}, {==})), ({==}, ({==}, (Ro.root.args(), (({==}, Ro.root.holds()), (w, (Ro.root.space(), ((({==}, {==}), (Ro.root(0n, 57, 0, {==}, {==}, {==}), Ro.adr(0n, {==}, 28n, U32.to_nat(140288), 1122304, Rc.low(140288, U32.to_nat(140288), {==}, {==}), {==}, {==}, {==}, {==}, {==}))), (Ro.arrays(), (Ro.flats(), ({==}, ((Ro.root(0n, 0, 0, {==}, {==}, {==}), (Ro.root(0n, 1, 0, {==}, {==}, {==}), Ro.root(0n, 5, 0, {==}, {==}, {==}))), ((305, (True{}, ({==}, (Ro.root(0n, 64, 338, {==}, {==}, {==}), Ro.root(0n, 65, 68, {==}, {==}, {==}))))), Unit{}))))))))))))))))

def words() -> N.Task.words(None{}, Sn.Call.a(), Ro.Frame(), Ro.Entries(), Nil{}, Nil{}, V(305), 8n, Ro.Cs(), Ro.Root()):
  Ro.root.words()

def saved() -> S.Cpu.saved(Mid(), V(305)):
  ({==}, ({==}, ({==}, ({==}, {==}))))

def of(+v: Mm.Buffers, a: N.Call.at(Ro.Nums(), Ro.Marks(), 4n, 0n, Sn.Call.a(), Ro.Frame(), Ro.Cpu(6), v, Ro.Cs(), Ro.Root()), s: N.Since(1n, 0n, Ro.Prog(), Ro.Cpu(6), v, Mid(), v, False{}, Nil{}), d: S.Cpu.stands(Mid(), v), +d0: S.Control.is(v, 0, 0), e: {Wr.Size(v, 1) == Some{294912} : Maybe<&2, U32>},
  q: N.Calls.in(v, 8n), cp: Se.Cap.now(0n, Ro.Root(), v, 8n), w: N.Task.words(None{}, Sn.Call.a(), Ro.Frame(), Ro.Entries(), Nil{}, Nil{}, v, 8n, Ro.Cs(), Ro.Root())) -> N.Lane.goes.far(Some{N.Far.on{1n, False{}}}, Ro.Prog(), 0n, None{}, Sn.Call.a(), Ro.Entries(), Ro.Cs(), Ro.Root(), v):
  (Ro.Cpu(6), (Mid(), (v, (v, (Ro.Mem(), (Ro.Shown(), (1n, (Nil{}, (Ro.Frame(), (False{}, ({==}, (((q, Unit{}), a), (s, ((d, ((Inl{(d0, Inl{d0})}, Inl{{==}}), Unit{})), (Nil{}, (Nil{}, (v, (Unit{}, ((Nil{}, {==}), ({==}, ((Se.held.refl(0n, Ro.Layout(), Ro.Cs(), Ro.Root(), v, 8n, 294912, e, cp), Ro.both.self(4n, v, 0, Nat.add(Sl.Slice.links(8n), 96n))), w)))))))))))))))))))))

def goes() -> N.Lane.goes.far(Some{N.Far.on{1n, False{}}}, Ro.Prog(), 0n, None{}, Sn.Call.a(), Ro.Entries(), Ro.Cs(), Ro.Root(), V(305)):
  of(V(305), call.of(memory()), since(), (saved(), {==}), {==}, {==}, (({==}, {==}), {==}), (4, ({==}, {==})), words())
