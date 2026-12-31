# Done.law and a turn that is stuck at its start
# ==============================================
#
# COUNTEREXAMPLE to Done.law of lanes_boots.bend as its text stands. A turn may end with the request Do{req, k} for a value k that is no function: V.Right and Call.is_good allow it, as only the type of the program forbids it. The
# smallest one is Do{[], 0}. Then Flow asks (asks), and with any answer the next turn is stuck at its first step (stuck). The run of Rt.turn gives none there (law opens of Compiler/Select/proofs/run_open.bend, its first case), the
# code of the turn says 6 to the host, and no function of a call was entered. But the program has the input then, and for the status 6 with it Road.at has nothing (text): so there is no road.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Book/impl.bend as Bk
import ../../../../Session/impl.bend as Sn
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B

def Q1() -> Bk.Quan:
  Bk.Quan.Q1{}

# Do{[], 0}
def Value() -> Fl.Val:
  Fl.Val.tup{Q1(), Fl.Val.lab{Sn.Session.name.do()}, Fl.Val.tup{Q1(), Fl.Val.ctor{Pg.Program.name.nil(), Fl.Val.nil{}}, Fl.Val.tup{Q1(), Fl.Val.nat{0n}, Fl.Val.lab{Pg.Program.name.unit()}}}}

def asks() -> {Fs.Step.turn(Fl.Step.done{Value()}) == Fs.Turn.ask{Nil{}, Fl.Val.nat{0n}} : Fs.Turn}:
  {==}

def good() -> {Ss.Call.is_good(Ss.Call.done{Value()}) == True{} : Bool}:
  {==}

def stuck(+bs: List<&2, Fl.Block>, +i: List<&2, Word(8n)>, +xs: Md.Bytes(), +s: Fl.Step) -> {Fl.State.run(1n, bs, B.Start.next(Fs.Step.turn(Fl.Step.done{Value()}), Con{i, xs}, s)) == Fl.Step.stuck{} : Fl.Step}:
  {==}

def text(-P: B.Later(), +d: B.Driver, +g: N.Prog, +s: Fl.Step, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, h: B.Road.at(P, d, g, s, xs, z, u, 6n, B.Says.has{})) -> Empty:
  h
