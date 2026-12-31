# which frames of a block may have the mark of a frame that waits for the call beside
import Base
import ../../Native/impl.bend as Nt
import ../../Native/calls.bend as Nc
import ../../Flow/impl.bend as Fl
import ./lanes_case.bend as X

# the frames that c pushes, all of them
def Code.pushes(c: Fl.Code, ws: List<&2, Nt.Fn>) -> List<&2, Nt.Fn>:
  match c:
    case Fl.Code.push{g, _, d}:
      Con{g, Code.pushes(d, ws)}
    case Fl.Code.op{_, d}:
      Code.pushes(d, ws)
    case Fl.Code.open{_, d}:
      Code.pushes(d, ws)
    case Fl.Code.split{_, _, d}:
      Code.pushes(d, ws)
    case Fl.Code.unpair{_, d}:
      Code.pushes(d, ws)
    case Fl.Code.pair{_, _, d}:
      Code.pushes(d, ws)
    case Fl.Code.data{_, d}:
      Code.pushes(d, ws)
    case Fl.Code.rfl{_, d}:
      Code.pushes(d, ws)
    case Fl.Code.norm{_, d}:
      Code.pushes(d, ws)
    case Fl.Code.mat{_, _, h, m}:
      Code.pushes(h, Code.pushes(m, ws))
    case Fl.Code.more{_, h, m}:
      Code.pushes(h, Code.pushes(m, ws))
    case Fl.Code.num{_, _, h, m}:
      Code.pushes(h, Code.pushes(m, ws))
    case Fl.Code.test{_, _, _, h, m}:
      Code.pushes(h, Code.pushes(m, ws))
    case Fl.Code.len{_, h, m}:
      Code.pushes(h, Code.pushes(m, ws))
    case Fl.Code.at{_, _, _, h, m}:
      Code.pushes(h, Code.pushes(m, ws))
    case Fl.Code.put{_, _, _, _, h, m}:
      Code.pushes(h, Code.pushes(m, ws))
    case Fl.Code.arm{_, _, _, h, o, m}:
      Code.pushes(h, Code.pushes(o, Code.pushes(m, ws)))
    case _:
      ws

# the frame 7 waits for x and has c: with a Nat it pushes 6 and calls 4; else it pushes 6 too, and calls 8 with x
def Code() -> Fl.Code:
  Fl.Code.num{Nt.Num.nat{}, Fl.Atom.loc{1n}, Fl.Code.push{X.F(6n), [Fl.Atom.loc{0n}], Fl.Code.jump{X.F(4n), Nil{}}},
    Fl.Code.push{X.F(6n), [Fl.Atom.loc{0n}], Fl.Code.jump{X.F(8n), [Fl.Atom.loc{0n}]}}}

# Block.waits lists the frame 6 once: it does not refuse the block, and it does not say which push it means
def once() -> {Nc.Block.waits(Fl.Block{X.F(7n), Fl.Way.frame{}, 2n, Code()}, [0n]) == [Nc.Rejoin{X.F(6n), [0n, 1n]}] : List<&2, Nc.Rejoin>}:
  {==}

def twice() -> {Code.pushes(Code(), Nil{}) == [X.F(6n), X.F(6n)] : List<&2, Nt.Fn>}:
  {==}

# the push of the second branch is not before a call beside
def second() -> {Nc.Reads.is_beside(Nc.Code.scan(Fl.Code.jump{X.F(8n), [Fl.Atom.loc{0n}]}, 2n, [0n], Nil{})) == False{} : Bool}:
  {==}
