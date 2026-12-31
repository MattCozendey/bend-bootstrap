import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/finish_text.bend as F
import ../../Machine/proofs/leave_text.bend as Y
import ../../Machine/proofs/adopt_text.bend as X
import ../../tuning.bend as Tune
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_links.bend as Ln
import ./lanes_areas.bend as A
import ./lanes_real_offer.bend as Re

# The areas on the real state with an offer
# =========================================
#
# The memory of ./lanes_real_offer.bend: the first lane has shown an offer, and the lane 1 works for it.

# the addresses: a number of 29 bits, times 8
def eight(+n: Nat, +h: {Nu.fits(Nm.n29(), n) == True{} : Bool}) -> A.Fits(n):
  %Equal.sym(Nat, Nat.mul(8n, n), Nat.double(Nat.double(Nat.double(n))), Ar.eight(n)) : {Nu.fits(Nm.n32(), _) == True{} : Bool}
  No.fits.double(Nat.double(Nat.double(n)), Nm.n31(), No.fits.double(Nat.double(n), Nm.n30(), No.fits.double(n, Nm.n29(), h)))

# all that ./lanes_areas.bend asks of the state
def stands() -> A.Stands(Tune.layout(), Re.Mem(), Re.Shown(), Re.Notes(), [S.Lane{0n, Re.Root()}, S.Lane{1n, Re.Help()}]):
  A.stands(Tune.layout(), Re.Mem(), Re.Shown(), Re.Notes(), [S.Lane{0n, Re.Root()}, S.Lane{1n, Re.Help()}], Re.Bs(), Re.cells(), Re.places(), (({==}, {==}), (({==}, {==}), Unit{})), eight(U32.to_nat(139264), {==}))

# the lane 1 finishes, with its value in the frame at 72
def finish() -> Ar.Areas.fine(F.Areas(Ln.Halves(8n), Re.Id(), 72n)):
  A.finish.fine(Tune.layout(), Re.Mem(), Re.Shown(), Re.Notes(), [S.Lane{0n, Re.Root()}, S.Lane{1n, Re.Help()}], stands(), 8n, ({==}, {==}), Re.Id(), 72n, Inl{({==}, {==})}, ({==}, {==}))

# or it leaves, and its free memory is at the start of its nursery
def leave() -> Ar.Areas.fine(Y.Areas(Ln.Halves(8n), Re.Id(), 9216n, 8256n)):
  A.leave.fine(Tune.layout(), Re.Mem(), Re.Shown(), Re.Notes(), [S.Lane{0n, Re.Root()}, S.Lane{1n, Re.Help()}], stands(), 8n, ({==}, {==}), 1n, Re.Help(), {==}, Re.Id(), 9216n, Inl{({==}, {==})}, ({==}, {==}))

# a place that a lane left is a note too
def Notes.left() -> List<&2, Gc.Spot>:
  Con{Gc.Spot{2010n, 24n}, Re.Notes()}

def left() -> A.Stands(Tune.layout(), Re.Mem(), Re.Shown(), Notes.left(), [S.Lane{0n, Re.Root()}, S.Lane{1n, Re.Help()}]):
  (((({==}, Inl{({==}, ({==}, ({==}, (({==}, ({==}, ({==}, {==}))), {==}))))}), (({==}, Inl{({==}, ({==}, ({==}, (({==}, ({==}, ({==}, {==}))), {==}))))}), Unit{})),
    (({==}, (({==}, Unit{}), (({==}, ({==}, ({==}, Unit{}))), ({==}, ({==}, ({==}, Unit{})))))), {==})),
    ((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))), ((({==}, {==}), (({==}, {==}), Unit{})), eight(U32.to_nat(139264), {==}))))

# the lane 1 goes on in that place, with two entries. The frame that gets the value is the shown one
def adopt() -> Ar.Areas.fine(X.Areas(Ln.Halves(8n), Re.Id(), 2010n, 8256n, 64n, 2000n, [X.Ent{Ar.Num{1}, Ar.Num{2}, Ar.Num{3}, Ar.Num{4}}, X.Ent{Ar.Num{1}, Ar.Num{2}, Ar.Num{3}, Ar.Num{4}}])):
  A.adopt.fine(Tune.layout(), Re.Mem(), Re.Shown(), Notes.left(), [S.Lane{0n, Re.Root()}, S.Lane{1n, Re.Help()}], left(), 8n, ({==}, {==}), 1n, Re.Help(), {==}, Re.Id(), 2010n, 64n, 2000n, [X.Ent{Ar.Num{1}, Ar.Num{2}, Ar.Num{3}, Ar.Num{4}}, X.Ent{Ar.Num{1}, Ar.Num{2}, Ar.Num{3}, Ar.Num{4}}], {==}, Inr{Inl{({==}, {==})}}, Inl{({==}, {==})}, ({==}, {==}), Inl{({==}, {==})})
