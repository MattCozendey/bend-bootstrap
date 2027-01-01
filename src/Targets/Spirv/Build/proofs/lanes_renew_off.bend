# The start of a lane behind the epoch: no other task is in the hand of the first lane
# ====================================================================================
#
# In the state "off" the tasks but the first one have the epoch e, and the slice of the first lane has the next one. So none of them goes on in the first lane, and what is said of them for each number of the first lane is the same.
# LEMMA others: so they stay when the first lane ends, whatever it writes in the words 3 to 5 of its slice.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_links.bend as Li
import ./lanes_close.bend as Cl
import ./lanes_far_plain.bend as Pl
import ./lanes_renew.bend as Q
import ./lanes_renew_task.bend as T
import ./lanes_renew_state.bend as A

# two epochs
def nofresh(+i: Nat, ix: Maybe<&2, N.Far>, h: T.Fresh(ix, 1n+i)) -> Empty:
  match ix h:
    case None{} h:
      h
    case Some{_} h:
      h

# LEMMA. When the lane 1 + i ends
def others(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +i: Nat, +r: Bool, +a: S.All, +us: List<&2, S.Task>, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +n: A.Ended(1n+i, r, N.Prog.two(g), bs, cs), +nw: Q.New(1n+i, N.Prog.two(g), bs, cs, e), an: A.Answer(ix, 1n+i, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), +cl: A.Clears(us, 1n+i),
  h: N.Others.now(N.Turn{g, q, s, Me.Bit(r), e, w}, o, a, us, ks, bs, p, k, c)) -> N.Others.now(N.Turn{g, q, s, Me.Bit(r), e, w}, o, a, us, ks, cs, p, k, c):
  match an:
    case Tuple{Inl{+t}, _}:
      A.others(None{}, g, q, s, e, w, o, 1n+i, r, a, us, ks, bs, cs, p, k, c, n, nw, (Inl{t}, Unit{}), hw, cl, h)
    case Tuple{Inr{t}, _}:
      Empty.absurd(N.Others.now(N.Turn{g, q, s, Me.Bit(r), e, w}, o, a, us, ks, cs, p, k, c), nofresh(i, ix, t))
