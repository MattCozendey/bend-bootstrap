# a real lane has a heap for a block
# ==================================
#
# No lemma: a guard against premises that no lane can meet. The state is the one of four lanes of lanes_real_offer.bend, and the lane is the lane 1, which sees the shown frame at 2000, the notes, and the memory of the first lane.
# The memory has 5 pages, and the piece of the lane ends with the page 1.
import Base
import ../../tuning.bend as Tune
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_alive.bend as Al
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as Lr
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_heap.bend as Lh
import ../../../../Compiler/Runtime/proofs/lane_alive.bend as La
import ./lanes_real_offer.bend as Ro
import ./lanes_state.bend as S
import ./lanes_now.bend as N

def Spots() -> Data:
  List<&2, Gc.Spot>

# where the lane never writes, but for the bottom frame, which each block keeps
def Rest(ks: Spots()) -> Spots():
  match ks:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def Shown() -> Spots():
  Rest(N.Lane.others(1n, Tune.layout(), Ro.Cs()))

def Regs(s: S.Space) -> Gc.Regs:
  match s:
    case S.Space{_, _, _, _, r, _}:
      r

def Places() -> Lr.Places:
  Lr.Places{9216n, 12000n, 13000n}

def Eng() -> Hp.Eng:
  Hp.Eng{5n, 5n, Nil{}}

# the shown words are below the places of the lane, or past its end
def apart() -> Lh.Apart(Tune.layout(), Places(), Shown(), 16384n):
  ({==}, ({==}, (Unit{}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inr{{==}}, (Inr{({==}, ({==}, {==}))}, (Inr{{==}}, (Inr{({==}, ({==}, {==}))}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inr{{==}}, (Inr{({==}, ({==}, {==}))}, Unit{})))))))))))))))))

def inside() -> Al.Inside(Shown(), 32n, Al.Top(Eng())):
  (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))

def fits() -> Lc.Fits(Tune.layout(), Places(), Regs(Ro.Help()), Nil{}, Nil{}):
  Inl{({==}, ({==}, ({==}, (({==}, ({==}, ({==}, {==}))), {==}))))}

def heap() -> Al.Alive(La.Lane.of(Tune.layout(), 12000n), Gc.Lim.none{}, 5n, Regs(Ro.Help()), Eng(), Nil{}, Shown()):
  La.lane(Tune.layout(), {==}, Places(), {==}, Shown(), 16384n, apart(), Regs(Ro.Help()), {==}, Eng(), Nil{}, Nil{}, fits(), ({==}, {==}), {==}, inside())

# and the layout is fine for a block
def fine() -> Al.Fine(La.Lane.of(Tune.layout(), 12000n)):
  La.lane.fine(Tune.layout(), 12000n, {==})
