# The premises of Block.law hold for a lane
# =========================================
#
# A guard against premises that no lane can meet. The lane 1 of ./lanes_real_offer.bend: its memory, its nursery and its watched frame, with the layout of the product and a program that Flow runs (./lane_named_real.bend, whose first block
# pushes a frame and calls itself). Its piece has 33 pages, as many as this layout starts with, in a memory of 40 pages. FACT holds: so lane_law.bend speaks of this call, for each number of steps.

import Base
import ../../tuning.bend as Tune
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_gather.bend as Lg
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Mk
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_block.bend as Bl
import ./lane_named.bend as Nm
import ./lane_named_real.bend as Ne
import ./lanes_shown.bend as Sn
import ./lanes_real_offer.bend as Ro
import ./lane_law.bend as Law

def Pages() -> Nat:
  33n

def End() -> Nat:
  Nat.mul(Pages(), Nt.Page.words())

def Fix() -> Ss.Fix:
  Ss.Fix{Tune.layout(), Gc.Lim.none{}, Pages(), Ne.Start(), Ne.Both()}

def Places() -> R.Places:
  R.Places{9216n, 12000n, 13000n}

# the registers of a lane behind the first eight
def Hands() -> List<&2, Nt.Wd>:
  +n = {Nt.Wd.num{0n} : Nt.Wd}
  [n, n, n, n, Nt.Wd.adr{9216n}, Nt.Wd.adr{13000n}, n, n, n, Nt.Wd.adr{12000n}, n, Nt.Wd.adr{9216n}, Nt.Wd.adr{13000n}]

# the shown frame, the record of an offer, and words of another lane behind the piece
def Shut() -> List<&2, Gc.Spot>:
  [Gc.Spot{2000n, 2n}, Gc.Spot{12100n, 6n}, Gc.Spot{End(), 64n}]

def Lane() -> Bl.Where:
  Bl.Where{Places(), Hands(), Shut(), 8256n, 24n, Some{40n}}

def Eng() -> Hp.Eng:
  Hp.Eng{Pages(), Pages(), Nil{}}

def Regs() -> Gc.Regs:
  Gc.Regs{9216n, 12000n, Nt.Wd.adr{13000n}, Nt.Wd.adr{13064n}, 13000n, 0n, End(), Nt.Wd.num{0n}}

def Here() -> Ss.Here:
  Ss.Here{Ro.Mem(), Regs(), Eng(), Nil{}, Nil{}}

# the frame F waits, and the lane watches it
def Watched() -> Gc.Tree:
  Gc.Tree.con{Re.Frames.tree([Sn.Fr()]), Gc.Tree.nil{}}

def Call() -> Ss.Call:
  Ss.Call.block{Ne.F(0n), Fl.Way.run{}, Fl.Val.con{Fl.Val.nat{5n}, Fl.Val.nil{}}, [Sn.Fr()]}

def Args() -> List<&2, Nt.Wd>:
  [Nt.Wd.nat{5n}, Ro.Frame()]

def fine() -> Nm.Fix.fine(Fix()):
  Ne.fine()

def lanes() -> Bl.Fix.lanes(Fix()):
  ({==}, ({==}, ({==}, {==})))

def watch() -> Bl.Where.fine(Lane(), Watched()):
  ({==}, ({==}, ({==}, (({==}, Unit{}), (({==}, (({==}, ({==}, Unit{})), Unit{})), Unit{})))))

def place() -> Lc.Place(Tune.layout(), Places(), Gc.Lim.none{}, Shut(), Hands(), 8256n, Lg.Most(Eng())):
  ((({==}, ({==}, {==})), ({==}, ({==}, {==}))), (Unit{}, (({==}, ({==}, ({==}, {==}))), ((Unit{}, ({==}, ({==}, ({==}, Unit{})))), ((Inr{{==}}, (Inl{{==}}, (Inl{{==}}, Unit{}))),
    (Inl{{==}}, (Inl{{==}}, (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, (Inr{({==}, ({==}, {==}))}, Unit{})))))))))))

def fits() -> Lc.Fits(Tune.layout(), Places(), Regs(), Nil{}, Nil{}):
  Inl{({==}, ({==}, ({==}, (({==}, ({==}, ({==}, {==}))), {==}))))}

def marks() -> Mk.Marks(Ro.Mem(), 8256n, 1n, 24n):
  ({==}, {==})

# what the lane watches is the frame F
def watched.of(+u: Nt.Wd, +e: {Nt.Mem.get(Ro.Mem(), 8257n) == u : Nt.Wd}, h: Sh.Sees.at(Re.Frames.tree([Sn.Fr()]), Ro.Mem(), Nil{}, Nil{}, Shut(), Gc.At.word{u})) -> Sh.Sees.list(Watched(), Ro.Mem(), Nil{}, Nil{}, Shut(), 8257n):
  ((%Equal.sym(Nt.Wd, Nt.Mem.get(Ro.Mem(), 8257n), u, e) : Sh.Sees.at(Re.Frames.tree([Sn.Fr()]), Ro.Mem(), Nil{}, Nil{}, Shut(), Gc.At.word{_}); h), Unit{})

def frame() -> Sh.Sees.at(Re.Frames.tree([Sn.Fr()]), Ro.Mem(), Nil{}, Nil{}, Shut(), Gc.At.word{Ro.Frame()}):
  ({==}, ({==}, ({==}, ({==}, Inr{Inr{Inl{(Inl{({==}, {==})}, ({==}, (({==}, {==}), (({==}, ({==}, ({==}, ({==}, Inr{Inr{Inr{({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))}}})))), Unit{}))))}}}))))

def space() -> Lc.Space(Tune.layout(), Places(), Gc.Lim.none{}, Shut(), 8256n, 24n, Ro.Mem(), Regs(), Eng(), Nil{}, Nil{}, Nil{}, Gc.Tree.nil{}, Watched()):
  (fits(), ({==}, (({==}, {==}), ({==}, ((Unit{}, Unit{}), (marks(), (watched.of(Ro.Frame(), {==}, frame()), Unit{})))))))

def flats() -> Ah.Flats(Ro.Mem(), Pages()):
  (Nil{}, (Unit{}, ((Inl{({==}, {==})}, (Inl{({==}, {==})}, ((0n, ({==}, {==})), ((Inl{{==}}, (Unit{}, {==})), (0n, ({==}, {==})))))), (Inl{({==}, {==})}, ({==}, ({==}, {==}))))))

def tight() -> Bl.Lane.tight(Fix(), Lane(), Here(), Watched()):
  (place(), ((Watched(), (Inl{{==}}, space())), (({==}, ({==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))), ({==}, (flats(), {==})))))

def sees() -> Bl.Lane.all(Lane(), Here(), Ss.Call.trees(Call()), Args()):
  (Inl{({==}, {==})}, (Inl{({==}, ({==}, ({==}, ({==}, Inr{Inr{Inl{(Inl{({==}, {==})}, ({==}, (({==}, {==}), (({==}, ({==}, ({==}, ({==}, Inr{Inr{Inr{({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))}}})))), Unit{}))))}}}))))}, Unit{}))

def Steps() -> Nat:
  Nat.add(3n, Gc.Steps(Pages()))

# FACT: all premises at once, and what Block.law says of them
def holds(+n: Nat) -> Law.Goal(Fix(), Lane(), Here(), Watched(), Call(), Args(), Ss.Go.jump{Ne.F(0n)}, n, Steps()):
  Law.block()(Fix())(Lane())(Here())(Watched())(Call())(Args())(Ss.Go.jump{Ne.F(0n)})(n)(Steps())(fine())(lanes())(watch())({==})({==})(tight())(sees())({==})({==})({==})
