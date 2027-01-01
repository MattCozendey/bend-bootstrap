# lanes: three more laws that speak of states that there are
# ==========================================================
#
# lanes_show.bend, show.room; lanes_fresh.bend, next.last; and lanes_again.bend, later. The states are those of lanes_real.bend and lanes_real_code.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../tuning.bend as Tune
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/shader.bend as Sd
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_pieces.bend as P
import ./lanes_show.bend as Sh
import ./lanes_fresh.bend as Fr
import ./lanes_begin.bend as Be
import ./lanes_clean_code.bend as Cc
import ./lanes_fresh_code.bend as Fc
import ./lanes_again.bend as Ag
import ./lanes_real.bend as R
import ./lanes_real_code.bend as Rc

# The first lane takes a nursery of 8192 words at the end of its old space, and its memory gets longer for that
# -------------------------------------------------------------------------------------------------------------

def Old() -> Nat:
  U32.to_nat(264168)

def next.last() -> S.Cells.fine(Tune.layout(), S.Cells{Nil{}, R.Shown(), Nil{},
  P.Lanes.put([S.Lane{0n, R.Alone()}], 0n, Sh.Space.empty(R.Slack(), Old(), Nat.sub(Nat.add(R.Page(), Old()), Rt.Layout.spare(Tune.layout())), U32.to_nat(1024), Nat.add(R.Page(), Old()), U32.to_nat(786432), Nt.Wd.num{0n}))}):
  Fr.next.last(Tune.layout(), R.Slack(), Nil{}, R.Shown(), Nil{}, [S.Lane{0n, R.Alone()}], 0n, U32.to_nat(1024), U32.to_nat(263104), U32.to_nat(1024), Old(), U32.to_nat(270336), Nt.Wd.num{0n}, R.Page(), U32.to_nat(786432),
    {==}, R.alone.fine(), (({==}, Unit{}), (Unit{}, Unit{})), ({==}, Unit{}), {==}, {==}, ({==}, (({==}, Unit{}), (Unit{}, Unit{}))))

# The first lane shows what it has in a room at the end of its old space: a cell of 4 words, and a record of 6 words behind it
# ----------------------------------------------------------------------------------------------------------------------------

def Olds() -> List<&2, Gc.Spot>:
  [Gc.Spot{Old(), 4n}]

def Rec() -> List<&2, Gc.Spot>:
  [Gc.Spot{Nat.add(4n, Old()), 6n}]

def Full() -> S.Space:
  S.Space{U32.to_nat(1024), U32.to_nat(263104), U32.to_nat(1024), Old(), Gc.Regs{Nat.add(4n, Old()), U32.to_nat(266240), Nt.Wd.adr{Old()}, Nt.Wd.adr{U32.to_nat(270336)}, Old(), U32.to_nat(270336), U32.to_nat(270336), Nt.Wd.num{0n}}, S.Lay{Nil{}, Olds()}}

def full.fine() -> S.Cells.fine(Tune.layout(), S.Cells{Nil{}, R.Shown(), Nil{}, [S.Lane{0n, Full()}]}):
  ((({==}, Inr{({==}, ({==}, ({==}, ({==}, (({==}, ({==}, ({==}, ({==}, {==})))), ({==}, {==}))))))}), Unit{}), (({==}, (({==}, Unit{}), (Unit{}, Unit{}))), {==}))

def show.room() -> S.Cells.fine(Tune.layout(), S.Cells{Nil{}, H.Show.of(S.Lay{Nil{}, Olds()}, R.Shown()), Rec(),
  P.Lanes.put([S.Lane{0n, Full()}], 0n, Sh.Space.empty(R.Slack(), U32.to_nat(1024), U32.to_nat(263104), U32.to_nat(1024), Nat.add(10n, Old()), U32.to_nat(270336), Nt.Wd.num{0n}))}):
  Sh.show.room(Tune.layout(), R.Slack(), Nil{}, R.Shown(), Nil{}, [S.Lane{0n, Full()}], 0n, U32.to_nat(1024), U32.to_nat(263104), U32.to_nat(1024), Old(), Nat.add(4n, Old()), U32.to_nat(266240), Nt.Wd.adr{Old()}, Nt.Wd.adr{U32.to_nat(270336)}, Old(), U32.to_nat(270336), U32.to_nat(270336), Nt.Wd.num{0n},
    Olds(), Nat.add(10n, Old()), Rec(), {==}, full.fine(), {==}, {==}, ({==}, ({==}, {==})), ({==}, ({==}, {==})), {==}, ({==}, (({==}, ({==}, Unit{})), (({==}, Unit{}), Unit{}))), ((Inl{{==}}, (Inl{{==}}, Unit{})), ((Inl{{==}}, Unit{}), (Unit{}, Unit{}))))

# The lane 1 begins another work in the epoch 1, on what its first one left
# --------------------------------------------------------------------------

# control after the first work: where the places are, and that the piece is made for this epoch
def Control() -> Mm.Buffers:
  St.After(Rc.Fresh.stores(), Rc.Buffers())

def Lo() -> U32:
  Cd.Low8(Rc.Base())

def End() -> Nat:
  Nat.add(R.Piece(), Rc.Base())

def size() -> {W.Size(Control(), 0) == Some{4096} : Maybe<&2, U32>}:
  Rc.size(Rc.Fresh.stores(), Rc.places())

def ends() -> St.There(Ag.Ended(Lo(), 8), Control()):
  (Rc.there(Control(), 28, size(), {==}), Unit{})

def size.ended() -> {W.Size(St.After(Ag.Ended(Lo(), 8), Control()), 0) == Some{4096} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, W.Size(St.After(Ag.Ended(Lo(), 8), Control()), 0), W.Size(Control(), 0), Some{4096}, St.after.size(Ag.Ended(Lo(), 8), Control(), 0, ends()), size())

def idle() -> Cc.Idle(Rc.Names(), Control(), Rc.Start(), Rc.Lim(), Rc.Start(), Rc.Old(), End(), Nt.Wd.num{0n}):
  Fc.fresh.idle(Rc.Names(), Rc.Buffers(), 8, Rc.Rel(), 1, Rc.Base(), Rt.Layout.start(Tune.layout()), Nat.add(R.Words(), Rt.Layout.start(Tune.layout())), Rc.Room(), R.Piece(), Nt.Wd.num{0n}, Rc.places(), {==}, ({==}, ({==}, ({==}, {==}))), Rc.blank())

def Run() -> Data:
  {Me.Code.run(G.Seq(G.Fresh(), G.Clean()), 1, 0, 0, Le.Puts(Fc.Known(Lo(), 8, Rc.Rel()), Sd.Zeros(U32.to_nat(G.Vars()))), Control()) ==
    Some{Me.St{Le.Puts(Cc.Frozen.vars(Cd.Low8(Rc.Old()), Cc.Known(Rc.Rel())), Le.Puts(Fc.Known(Lo(), 8, Rc.Rel()), Sd.Zeros(U32.to_nat(G.Vars())))), Ag.Begun(Lo(), 8, Rc.Rel(), Rc.Start(), Rc.Lim(), Rc.Old(), Control())}} : Maybe<&2, Me.St>}

# the registers of the lane 1 are again those of a lane with no cell
def again() -> S.Space.at(Rc.Names(), Ag.Begun(Lo(), 8, Rc.Rel(), Rc.Start(), Rc.Lim(), Rc.Old(), Control()), Sh.Space.empty(R.Slack(), Rc.Start(), Rc.Lim(), Rc.Start(), Rc.Old(), End(), Nt.Wd.num{0n})):
  K.p2.snd(Run(), S.Space.at(Rc.Names(), Ag.Begun(Lo(), 8, Rc.Rel(), Rc.Start(), Rc.Lim(), Rc.Old(), Control()), Sh.Space.empty(R.Slack(), Rc.Start(), Rc.Lim(), Rc.Start(), Rc.Old(), End(), Nt.Wd.num{0n})),
    Ag.later(Rc.Names(), 1, Sd.Zeros(U32.to_nat(G.Vars())), Control(), Lo(), 8, Rc.Rel(), 2, 1, R.Slack(), Rc.Start(), Rc.Lim(), Rc.Start(), Rc.Old(), End(), Nt.Wd.num{0n}, {==}, ends(),
      Rc.cleans(St.After(Ag.Ended(Lo(), 8), Control()), Cd.Low8(Rc.Start()), Cd.Low8(Rc.Lim()), Cd.Low8(Rc.Old()), size.ended()), {==}, {==}, {==}, {==}, {==}, {==}, {==}, Rc.lows(), idle()))
