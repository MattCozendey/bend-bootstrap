# J.Right does not hold for a program that only gets stuck, and is never wrong. Of.Waits asks that Flow comes to the step of a point p. When this step is stuck, p can be any call that
# is stuck, with any frames below it. So each frame of the blocks waits "in the run", also one that the program never pushes.
# The program below is stuck in its first step. The block F is there, and no run comes to it; its call beside is wrong.
import Base
import ../src/Shared/proofs/kit.bend as K
import ../src/Compiler/Native/impl.bend as Nt
import ../src/Compiler/Native/calls.bend as Nc
import ../src/Compiler/Flow/impl.bend as Fl
import ../src/Compiler/Select/proofs/sim_spec.bend as Ss
import ../src/Targets/Spirv/Build/proofs/lanes_state.bend as T
import ../src/Targets/Spirv/Build/proofs/lanes_offer_real.bend as Of
import ../src/Targets/Spirv/Build/proofs/lanes_jump_tasks.bend as J

def F() -> Nt.Fn:
  Nt.Fn.rt{101n}

def G() -> Nt.Fn:
  Nt.Fn.rt{103n}

# no block has this name
def M() -> Nt.Fn:
  Nt.Fn.rt{104n}

def Bs() -> T.Blocks():
  [Fl.Block{F(), Fl.Way.frame{}, 1n, Fl.Code.push{G(), [Fl.Atom.loc{0n}], Fl.Code.jump{M(), Nil{}}}}, Fl.Block{G(), Fl.Way.frame{}, 2n, Fl.Code.ret{Fl.Atom.loc{0n}}}]

def Start() -> Fl.Step:
  Fl.Step.next{Fl.State{Fl.Code.stuck{}, Fl.Val.nil{}, Nil{}}}

def Fr() -> Fl.Frame:
  Fl.Frame{F(), Fl.Val.nil{}}

def One() -> Fl.Val:
  Fl.Val.con{Fl.Val.opq{}, Fl.Val.nil{}}

def Off() -> T.Offer:
  T.Offer{Fr(), Nc.Beside{Fl.Code.jump{M(), Nil{}}, One(), [0n], Fl.Frame{G(), One()}, [0n, 1n], Nil{}}}

def is_wrong(t: Fl.Step) -> Bool:
  match t:
    case Fl.Step.wrong{}:
      True{}
    case _:
      False{}

def stuck.not(m: Nat, e: {Fl.State.run(m, Bs(), Fl.Step.stuck{}) == Fl.Step.wrong{} : Fl.Step}) -> Empty:
  match m:
    case 0n:
      K.ff(Empty, Equal.cong(Fl.Step, Bool, z => is_wrong(z), Fl.Step.stuck{}, Fl.Step.wrong{}, e))
    case 1n+_:
      K.ff(Empty, Equal.cong(Fl.Step, Bool, z => is_wrong(z), Fl.Step.stuck{}, Fl.Step.wrong{}, e))

# the program is never wrong
def never(n: Nat, e: {Fl.State.run(n, Bs(), Start()) == Fl.Step.wrong{} : Fl.Step}) -> Empty:
  match n:
    case 0n:
      K.ff(Empty, Equal.cong(Fl.Step, Bool, z => is_wrong(z), Start(), Fl.Step.wrong{}, e))
    case 1n+(+m):
      stuck.not(m, e)

def real() -> Of.Real(Bs(), Start(), Off()):
  (0n, ((1n, {==}), (T.Point.call{Ss.Call.call{False{}, Nil{}, Fl.Val.rfl{}, Fl.Val.rfl{}, [Fr()]}}, (Nil{}, ((1n, {==}), ((Nil{}, {==}), (Nil{}, {==})))))))

# and it is not Right
def not(r: J.Right(Bs(), Start())) -> Empty:
  (_, (b, _)) = r
  b(Off())(real())(+f => +fs => (1n, {==}))
