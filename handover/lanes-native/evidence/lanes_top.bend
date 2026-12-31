# a fork whose first jump is not in a call beside: the frame on top is then not one of the frame that waits
import Base
import ../../Native/impl.bend as Nt
import ../../Native/calls.bend as Nc
import ../../Flow/impl.bend as Fl
import ./sim_spec.bend as Ss
import ./lanes_spec.bend as L
import ./lanes_case.bend as X

# the frame 7 waits for x and has a number c. When c is a Nat it pushes the frame 6 and calls 4; else it calls 8 with x
def Code() -> Fl.Code:
  Fl.Code.num{Nt.Num.nat{}, Fl.Atom.loc{1n}, Fl.Code.push{X.F(6n), [Fl.Atom.loc{0n}], Fl.Code.jump{X.F(4n), Nil{}}}, Fl.Code.jump{X.F(8n), [Fl.Atom.loc{0n}]}}

def Blocks() -> List<&2, Fl.Block>:
  Con{Fl.Block{X.F(7n), Fl.Way.frame{}, 2n, Code()}, Con{Fl.Block{X.F(8n), Fl.Way.run{}, 1n, Fl.Code.ret{Fl.Atom.loc{0n}}}, X.Blocks()}}

# the compiler lists the frame 6 for it, so the frame 7 has the flag of a fork
def flagged() -> {Nc.Block.waits(Fl.Block{X.F(7n), Fl.Way.frame{}, 2n, Code()}, [0n]) == [Nc.Rejoin{X.F(6n), [0n, 1n]}] : List<&2, Nc.Rejoin>}:
  {==}

# with a label for c there is no call beside, however long one looks
def Frame() -> Fl.Frame:
  Fl.Frame{X.F(7n), Fl.Val.con{Fl.Val.rfl{}, Fl.Val.nil{}}}

def none.beside() -> {Nc.Frame.beside(9n, Blocks(), [0n], Frame(), X.Hole()) == None{} : Maybe<&2, Nc.Beside>}:
  {==}

# and the first call has the hole for its argument, on the frames below the frame 7: on top is the frame G of an outer fork
def goes(+g: Fl.Frame, +fs: L.Frames()) ->
  {Fl.State.run(2n, Blocks(), Fl.Step.ret(Blocks(), X.Hole(), Con{Frame(), Con{g, fs}})) == Ss.Call.step(Blocks(), Ss.Call.block{X.F(8n), Fl.Way.run{}, Fl.Val.con{X.Hole(), Fl.Val.nil{}}, Con{g, fs}}) : Fl.Step}:
  {==}
