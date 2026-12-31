import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_real_offer.bend as R
import ./lanes_bridge.bend as Br
import ./lanes_boards.bend as Bo

# The laws on boards and on lanes that take no part, on the state of ./lanes_real_offer.bend
# ========================================================================================

def small() -> Sw.Small(8n):
  ({==}, {==})

# the four boards: two lanes work, one is free, and there is no piece for the last one
def boards() -> Hp.Ex(List<&2, U32>, xs => Gc.And({List.length(&2, U32, xs) == 4n : Nat}, Gc.And(N.Shows(xs, R.Bs(), 8n, 0, 1), Bo.All.seen(xs, 0n, 1, R.Tasks(), R.Bs(), 8n, False{})))):
  Bo.boards()(R.Bs())(8n)(0)(1)(R.Tasks())(4n)(small())({==})(R.boards())

def words(h: Hp.Ex(List<&2, U32>, xs => Gc.And({List.length(&2, U32, xs) == 4n : Nat}, Gc.And(N.Shows(xs, R.Bs(), 8n, 0, 1), Bo.All.seen(xs, 0n, 1, R.Tasks(), R.Bs(), 8n, False{}))))) -> List<&2, U32>:
  match h:
    case (xs, _):
      xs

def are() -> {words(boards()) == [65536, 65568, 65537, 65536] : List<&2, U32>}:
  {==}

# the host starts 5 lanes: the last one takes no part
def Five() -> M.Disp:
  M.Disp{5n, R.Size(), U32.to_nat(1032)}

def fits() -> M.Fits(Five(), 8n, 4n, R.Bs()):
  ({==}, (({==}, ({==}, {==})), (({==}, {==}), ({==}, ({==}, ((1000, (R.reads(2, 1000, {==}), {==})), ((294912, ({==}, ({==}, {==}))), (16384, ({==}, ({==}, {==}))))))))))

def rest() -> Sigma<&2, &2, Me.St, x => K.P2({M.Run(Five(), 4n, R.Bs()) == Some{x} : Maybe<&2, Me.St>}, {T.St.buffers(x) == R.Bs() : Mm.Buffers})>:
  Br.rest()(R.Turn())(Five())(4n)(R.Bs())({==})({==})(fits())
