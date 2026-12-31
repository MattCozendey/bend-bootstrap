import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../tuning.bend as Tune
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/turn_touches.bend as Tt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_note_real.bend as R
import ./lanes_rest.bend as Re

# A turn may take the record of an offer that somebody wants: Step of ./lanes_rest.bend is too weak
# ==================================================================================================
#
# The state is that of ./lanes_note_real.bend: the record of an offer is at the word 8 of the memory. The lane takes this note for its own memory (gone), and the state after it has no notes. Step allows this, and then the lane
# may write any word of the record: a 2 in its half 2 says that there is a value. So N.Records.quiet and N.Flags.now may be false after the turn.

def After() -> S.Cells:
  S.Cells{R.Mem.of(True{}), Nil{}, Nil{}, [S.Lane{0n, R.Space()}]}

# LEMMA: the cells go from the one state to the other
def takes() -> Re.Cells.step(Tune.layout(), 0n, Nil{}, [Gc.Spot{8n, 6n}], R.Cells.of(True{}), After()):
  ((((({==}, Inl{({==}, (({==}, ({==}, {==})), ({==}, (({==}, ({==}, ({==}, {==}))), {==}))))}), Unit{}), (({==}, (Unit{}, (({==}, Unit{}), Unit{}))), {==})),
    ((({==}, Inl{({==}, (({==}, ({==}, {==})), ({==}, (({==}, ({==}, ({==}, {==}))), {==}))))}), Unit{}), (({==}, (Unit{}, (Unit{}, Unit{}))), {==}))), (((Nil{}, {==}), {==}), ((Unit{}, (Inl{({==}, {==})}, Unit{})), (((({==}, {==}), Unit{}), ({==}, Unit{})), (Nil{}, ({==}, Unit{}))))))

# LEMMA: the first lane may write the half 2 of the record then
def writes(+g: N.Prog) -> {Tt.Writes(Re.Zones(g, 1n, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, Nil{}, Nil{}, [Gc.Spot{8n, 6n}]), 1, 18) == True{} : Bool}:
  {==}
