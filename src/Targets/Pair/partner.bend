# Which calls a program offers
# ============================

import Base
import ../shared/target.bend as T
import ../../Compiler/Flow/impl.bend as Fl
import ../../Compiler/Flow/spec.bend as Fs
import ../../Compiler/Native/calls.bend as Nc
import ../../Book/impl.bend as Bk

type Path is Data:
  Path.turn{fuel: Nat, turn: Nat, steps: Nat}
  Path.child{parent: Path, right: Bool, steps: Nat}

def Step.fork(s: Fl.Step) -> Maybe<&2, Nc.Fork>:
  match s:
    case Fl.Step.next{Fl.State{Fl.Code.eval{atom}, env, _}}:
      Maybe.bind(&2, Fl.Val, Nc.Fork, Fl.Atom.val(env, atom), v => Nc.Fork.of(v))
    case _:
      None{}

def Turn.after(turn: Fs.Turn, resume: Fl.Val -> Maybe<&2, Nc.Fork>) -> Maybe<&2, Nc.Fork>:
  match turn:
    case Fs.Turn.ask{_, next}:
      resume(next)
    case _:
      None{}

def Turn.fork(+bs: List<&2, Fl.Block>, +fuel: Nat, turn: Nat, steps: Nat, k: Maybe<&2, Fl.Val>, i: T.Bytes(), rs: List<&2, T.Bytes()>) -> Maybe<&2, Nc.Fork>:
  match turn rs:
    case 0n _:
      Step.fork(Fl.State.run(steps, bs, Fl.Step.next{Fs.Turn.start(k, i)}))
    case 1n+t Con{r, rest}:
      Turn.after(Fs.Flow.turn(fuel, bs, k, i), next => Turn.fork(bs, fuel, t, steps, Some{next}, r, rest))
    case _ _:
      None{}

def Child.fork(+bs: List<&2, Fl.Block>, x: Maybe<&2, Nc.Fork>, right: Bool, steps: Nat) -> Maybe<&2, Nc.Fork>:
  match x:
    case Some{Nc.Fork{_, a, b}}:
      Step.fork(Fl.State.run(steps, bs, Fl.Step.eval(bs, Nc.Call.thunk(Bool.pick(Nc.Call, right, b, a)), Nil{})))
    case None{}:
      None{}

def Path.fork(+bs: List<&2, Fl.Block>, x: Path, i: T.Bytes(), rs: List<&2, T.Bytes()>) -> Maybe<&2, Nc.Fork>:
  match x:
    case Path.turn{fuel, turn, steps}:
      Turn.fork(bs, fuel, turn, steps, None{}, i, rs)
    case Path.child{parent, right, steps}:
      Child.fork(bs, Path.fork(bs, parent, i, rs), right, steps)

def Fork.at(+p: Fs.Prog, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, path: Path, b: Nc.Call) -> Type:
  {Fs.Prog.is_ok(p) == True{} : Bool} & Fs.Safe(p, i, rs) &
  Sigma<Bk.Quan, q => Sigma<Nc.Call, a =>
    {Path.fork(Fs.Prog.blocks(p), path, i, rs) == Some{Nc.Fork{q, a, b}} : Maybe<&2, Nc.Fork>}>>
