# A jump with a wrong number of words
# ===================================
#
# The machine stops with the status 6 (Stop of ../../Machine/impl.bend), and only goto_one counts the words. What becomes of it is for the lane to say:
#   it works for an offer   Wrong of ../../Machine/group.bend puts the status back to 0 and the work fails, as for a lane that gives up: Falls.law, for any kind of turn
#   it does not             only the first lane with the task of the program itself: the status stays, and the program is stuck (LEMMA means of ./lanes_stuck.bend)

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_steps.bend as Lsp
import ./lanes_inside_law.bend as I
import ./lanes_stay_kind.bend as Sk
import ./lanes_saved.bend as Sa
import ./lanes_fails_law.bend as Fa
import ./lanes_quits_pair.bend as Qpr
import ./lanes_quits_wide.bend as Wi
import ./lanes_fail_writes.bend as Fw
import ../../Machine/proofs/passes.bend as Pa
import ./lanes_main.bend as M

def Mu() -> Data:
  Maybe<&2, U32>

def Vs() -> Data:
  List<&2, U32>

# the word of the slice that has the status
def Spot(+vs: Vs()) -> U32:
  Lsp.D(vs, G.Base())

# The machine wrote 6 over the 0 of the status, and nothing else since ds. So ds is what the lane has again when Wrong has put the 0 back
def Six(+j: U32, +ds: Mm.Buffers, +ds6: Mm.Buffers) -> Data:
  Gc.And({Me.Read(ds, 0, j) == Some{0} : Mu()}, {Me.Write(ds, 0, j, 6) == Some{ds6} : Maybe<&2, Mm.Buffers>})

# WHAT THE PASS DID, from x to y, but for the status: the variables that Wi.Kept names stay, Fc gets no greater, and it wrote no more than the links 87 and 88 and the cells ps (as Turned of ./lanes_quits_done.bend, where Fail is 1).
# For a pass that is a turn of the machine ps is Nil and ds is C.St.bs(x)
def Fell(+ps: Wi.Ps(), +x: Me.St, +y: Me.St) -> Data:
  Hp.Ex(Mm.Buffers, ds => Gc.And(Six(Spot(C.St.vs(x)), ds, C.St.bs(y)), Gc.And(Gc.And(Fw.Stay(Wi.Kept(), C.St.vs(x), C.St.vs(y)), Wi.Less(C.St.vs(x), C.St.vs(y))),
    Gc.And(Sa.From(Wi.Words(Spot(C.St.vs(x)), Lsp.D(C.St.vs(x), G.Rel()), ps), C.St.bs(x), ds), Fw.Bits(Fw.Spot(Spot(C.St.vs(x)), Lsp.D(C.St.vs(x), G.Rel())), C.St.bs(x), ds)))))

# LAW, open, for any kind of turn: a lane that works for an offer comes to a jump with a wrong number of words. The turn stops it, and its offer goes back
def Falls.law() -> Type:
  @+ps: Wi.Ps() -> @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+y: Me.St -> M.Right(L.Here.t(h)) -> N.Means(L.Here.t(h), a) -> I.Wide(h) -> L.Bounds(h) -> I.Works(h, x) -> I.Saves(h, x, u) -> I.Old(h, a, i, C.St.bs(u)) ->
    Sk.With(Some{cs}, h, i, a, C.St.bs(u)) -> {L.Run(Pa.Pass(), L.Here.n(h), x) == Some{y} : Maybe<&2, Me.St>} -> L.Stopped(L.Here.n(h), y) -> Fell(ps, x, y) -> Qpr.Pr(L.Here.l(h), ps, L.Here.two(h), C.St.bs(x)) -> Fa.Lent(C.St.vs(x)) -> Sk.Goes(h, x, u, a, Some{cs})
