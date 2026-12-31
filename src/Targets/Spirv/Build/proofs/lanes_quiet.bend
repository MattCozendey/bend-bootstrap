# A helper in a quiet frame finds the call beside, or does what the owner does until its block ends
# ==================================================================================================
#
# The frame F has the flag 1 when its block is quiet: Block.is_quiet of Select/forks.bend. Its owner enters it with the value x that came, a helper with a hole. As long as no
# call beside is found, each state of the owner in this block has one of the helper, with the same code and the same number of steps. Its next
# step is not wrong or stuck unless that of the owner is.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/lanes_flag.bend as Fg
import ./lanes_tasks_ways.bend as W
import ./lanes_tasks_above.bend as B
import ../../../../Compiler/Select/forks.bend as Fk

# the frames fs and gs have the same names and as many values
def Frames.are_like(fs: P.Fs(), gs: P.Fs()) -> Bool:
  match fs gs:
    case Nil{} Nil{}:
      True{}
    case Con{Fl.Frame{f, vs}, r} Con{Fl.Frame{g, ws}, s}:
      Nt.Fn.is_eq(f, g) && Nat.is_eq(Fl.Val.length(vs), Fl.Val.length(ws)) && Frames.are_like(r, s)
    case _ _:
      False{}

# the step s of the helper is wrong only when the step r of the owner is, and stuck only when r is stuck or wrong
def Step.is_as_good(s: Fl.Step, r: Fl.Step) -> Bool:
  match s r:
    case Fl.Step.wrong{} Fl.Step.wrong{}:
      True{}
    case Fl.Step.wrong{} Fl.Step.stuck{}:
      False{}
    case Fl.Step.wrong{} Fl.Step.next{_}:
      False{}
    case Fl.Step.wrong{} Fl.Step.done{_}:
      False{}
    case Fl.Step.stuck{} Fl.Step.wrong{}:
      True{}
    case Fl.Step.stuck{} Fl.Step.stuck{}:
      True{}
    case Fl.Step.stuck{} Fl.Step.next{_}:
      False{}
    case Fl.Step.stuck{} Fl.Step.done{_}:
      False{}
    case Fl.Step.next{_} _:
      True{}
    case Fl.Step.done{_} _:
      True{}

def Next.if(eval: Bool, bs: P.Bls(), +t: Fl.State, +v: Fl.State) -> Bool:
  match eval:
    case True{}:
      Bool.or(Bool.not(Fl.State.is_fine(t)), Fl.State.is_fine(v))
    case False{}:
      +bs2 = bs
      Step.is_as_good(Fl.State.step(bs2, v), Fl.State.step(bs2, t))

def Code.is_eval(c: Fl.Code) -> Bool:
  match c:
    case Fl.Code.eval{_}:
      True{}
    case _:
      False{}

# the next step of the helper in the state v, against that of the owner in t. A hole that is evaluated is at the end of the block: there the helper gives up,
# so its step says nothing.
# At the end of the block it makes a call when the owner makes one
def Next.fine(+bs: P.Bls(), +t: Fl.State, +v: Fl.State) -> Data:
  Gc.And(A.T(Next.if(Code.is_eval(W.Code.of(t)), bs, t, v)), {Maybe.is_some(&2, Ss.Call, Ss.Tail.call(v)) == Maybe.is_some(&2, Ss.Call, Ss.Tail.call(t)) : Bool})

# STATEMENT: j steps of the owner inside the block a of the frame f after it got x, down to the state t
def Quiet.fine() -> Type:
  @+bs: P.Bls() -> @+f: Nt.Fn -> @+vs: Fl.Val -> @+x: Fl.Val -> @+a: Fl.Block -> @+js: P.Fs() -> @+j: Nat -> @+t: Fl.State ->
    {Fl.Block.find(bs, f) == Some{a} : Maybe<&2, Fl.Block>} -> A.T(Fk.Block.is_quiet(a)) -> Fg.Goes(j, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, js}), t) ->
      Gc.Alt(Hp.Ex(Nc.Beside, r => {Nc.Frame.beside(j, bs, [0n], Fl.Frame{f, vs}, Fl.Val.opq{}) == Some{r} : W.MB()}),
        Hp.Ex(Fl.State, v => Gc.And(Fg.Goes(j, bs, Fl.Step.ret(bs, Fl.Val.opq{}, Con{Fl.Frame{f, vs}, js}), v),
          Gc.And({W.Code.of(v) == W.Code.of(t) : Fl.Code}, Gc.And(A.T(Frames.are_like(B.frames.of(t), B.frames.of(v))), Next.fine(bs, t, v))))))
