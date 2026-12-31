# The frame with the other arguments of a call waits before a block ends with it
# ==============================================================================
#
# Rt.apply with two arguments calls the function with the first one, on a frame Rt.apply with the other one. No block ends there: Rt.apply does the same as this call. When the
# function gives a value, its block ends with this frame below it (waits). But a function that is stuck comes to no end of a block, so no block of the run ends with this frame
# (waits.not). So Held of lanes_offer_real.bend asks of such a frame only that it calls (Frame.calls). It stands for no offer, as no call is beside it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ./lanes_state.bend as T
import ./lanes_live.bend as V
import ./lanes_offer_real.bend as Of

# The program: A applies the function K to 5 and 7. The block of K has the code c
# --------------------------------------------------------------------------------

def A() -> Nt.Fn:
  Nt.Fn.rt{100n}

def K1() -> Nt.Fn:
  Nt.Fn.rt{101n}

def K2() -> Nt.Fn:
  Nt.Fn.rt{102n}

def Arg(n: Nat, rest: Fl.Val) -> Fl.Val:
  Fl.Val.con{Fl.Val.lab{Cd.Name.quan(False{})}, Fl.Val.con{Fl.Val.nat{n}, rest}}

def Fun() -> Fl.Val:
  Fl.Val.fun{K1(), Fl.Val.nil{}}

def Bs(+c: Fl.Code) -> T.Blocks():
  [Fl.Block{A(), Fl.Way.run{}, 0n, Fl.Code.apply{False{}, Fl.Atom.imm{Fun()}, Fl.Atom.imm{Arg(5n, Arg(7n, Fl.Val.nil{}))}}}, Fl.Block{K1(), Fl.Way.fun{False{}}, 1n, c},
    Fl.Block{K2(), Fl.Way.fun{False{}}, 1n, Fl.Code.ret{Fl.Atom.loc{0n}}}, Fl.Block.apply(False{})]

def Start(+c: Fl.Code) -> Fl.Step:
  Ss.Call.step(Bs(c), Ss.Call.block{A(), Fl.Way.run{}, Fl.Val.nil{}, Nil{}})

# the function that gives a function, which takes 7
def Good() -> Fl.Code:
  Fl.Code.ret{Fl.Atom.imm{Fl.Val.fun{K2(), Fl.Val.nil{}}}}

# The calls
# ---------

def Rest() -> Fl.Frame:
  Fl.Frame{Fl.Rt.apply(False{}), Fl.Val.con{Arg(7n, Fl.Val.nil{}), Fl.Val.nil{}}}

def Call.all() -> Ss.Call:
  Ss.Call.apply{False{}, Fun(), Arg(5n, Arg(7n, Fl.Val.nil{})), Nil{}}

def Call.one() -> Ss.Call:
  Ss.Call.call{False{}, Cd.Name.quan(False{}), Fun(), Fl.Val.nat{5n}, [Rest()]}

# the block of A ends with the call of all, which goes over into the call of one, with the frame Rest
def ends(+c: Fl.Code) -> {Fl.State.step(Bs(c), Fl.State{Fl.Code.apply{False{}, Fl.Atom.imm{Fun()}, Fl.Atom.imm{Arg(5n, Arg(7n, Fl.Val.nil{}))}}, Fl.Val.nil{}, Nil{}}) == Ss.Call.step(Bs(c), Call.one()) : Fl.Step}:
  {==}

def over() -> Th.Goes.over(Call.all(), Call.one()):
  Inl{{==}}

# K gives a function: then Rest waits where its block ends
def waits() -> V.Waits(Bs(Good()), Start(Good()), Rest()):
  (1n, (Fl.State{Good(), Fl.Val.con{Fl.Val.nat{5n}, Fl.Val.nil{}}, [Rest()]}, (Ss.Give.call(Fl.Val.fun{K2(), Fl.Val.nil{}}, [Rest()]), (Nil{}, (Nil{}, ({==}, ({==}, {==})))))))

# K is stuck: Rest waits where no block ends
def Full(fs: P.Fs()) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def Call.waits(m: Maybe<&2, Ss.Call>) -> Bool:
  match m:
    case Some{+c}:
      Full(T.Call.frames(c))
    case None{}:
      False{}

def Step.waits(t: Fl.Step) -> Bool:
  match t:
    case Fl.Step.next{+u}:
      Call.waits(Ss.Tail.call(u))
    case _:
      False{}

def full(js: P.Fs(), +f: Fl.Frame, +gs: P.Fs()) -> {Full(P.On(js, Con{f, gs})) == True{} : Bool}:
  match js:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def over.none(n: Nat, h: {Step.waits(Fl.State.run(n, Bs(Fl.Code.stuck{}), Fl.Step.stuck{})) == True{} : Bool}) -> Empty:
  match n:
    case 0n:
      K.ff(Empty, h)
    case 1n+_:
      K.ff(Empty, h)

def none(n: Nat, h: {Step.waits(Fl.State.run(n, Bs(Fl.Code.stuck{}), Start(Fl.Code.stuck{}))) == True{} : Bool}) -> Empty:
  match n:
    case 0n:
      K.ff(Empty, h)
    case 1n:
      K.ff(Empty, h)
    case 2n+(+m):
      over.none(m, h)

def waits.not(h: V.Waits(Bs(Fl.Code.stuck{}), Start(Fl.Code.stuck{}), Rest())) -> Empty:
  (+n, (+u, (+d, (+js, (+gs, (+q, (+t, +e))))))) = h
  none(n, (%Equal.sym(Fl.Step, Fl.State.run(n, Bs(Fl.Code.stuck{}), Start(Fl.Code.stuck{})), Fl.Step.next{u}, q) : {Step.waits(_) == True{} : Bool};
    %Equal.sym(Maybe<&2, Ss.Call>, Ss.Tail.call(u), Some{d}, t) : {Call.waits(_) == True{} : Bool};
    %Equal.sym(P.Fs(), T.Call.frames(d), P.On(js, Con{Rest(), gs}), e) : {Full(_) == True{} : Bool};
    full(js, Rest(), gs)))

# So Held holds at the call of one, whatever K does
def held(+c: Fl.Code) -> Of.Held(T.Call.frames(Call.one()), None{}, Bs(c), Start(c)):
  (Inr{Inl{(False{}, {==})}}, Unit{})
