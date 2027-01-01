# The premises of the lemmas on the two flags hold together in one program
# ========================================================================
#
# The program of lanes_flags.bend with Back. With True the frame F pushes G and calls H, with False it gives back what came.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/lanes_flag.bend as Fg
import ../../../../Compiler/Native/proofs/alike.bend as A
import ./lanes_tasks_ways.bend as W
import ./lanes_tasks_above.bend as B
import ./lanes_flags.bend as Lf
import ./lanes_walk.bend as Lw
import ./lanes_quiet.bend as S
import ./lanes_quiet_proof.bend as Qp
import ./lanes_quiet_choice.bend as Qc
import ./lanes_quiet_only.bend as Qo
import ./lanes_names.bend as Na
import ./lanes_marks.bend as Mk
import ../group.bend as Gb
import ../../../../Shared/bittree.bend as Bt
import ../../../../Compiler/Select/forks.bend as Fk
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt

def Seven() -> Fl.Val:
  Fl.Val.u32{7}

def Held(c: Bool) -> Fl.Val:
  Fl.Val.con{Fl.Val.lab{Nt.Name.bool(c)}, Fl.Val.nil{}}

def Block() -> Fl.Block:
  Fl.Block{Lf.F(), Fl.Way.frame{}, 2n, Fl.Code.mat{Fl.Atom.loc{1n}, Nt.Name.bool(True{}), Fl.Code.push{Lf.G(), [Fl.Atom.loc{0n}], Fl.Code.jump{Lf.H(), Nil{}}}, Lf.Back()}}

# The owner got 7 and is at the end of the block of F. A helper with a hole is there too
def End() -> Fl.State:
  Fl.State{Lf.Back(), Fl.Val.con{Seven(), Held(False{})}, Nil{}}

def quiet() -> Gc.Alt(Hp.Ex(Nc.Beside, r => {Nc.Frame.beside(1n, Lf.Both(Lf.Back()), [0n], Fl.Frame{Lf.F(), Held(False{})}, Fl.Val.opq{}) == Some{r} : W.MB()}),
  Hp.Ex(Fl.State, v => Gc.And(Fg.Goes(1n, Lf.Both(Lf.Back()), Fl.Step.ret(Lf.Both(Lf.Back()), Fl.Val.opq{}, [Fl.Frame{Lf.F(), Held(False{})}]), v),
    Gc.And({W.Code.of(v) == Lf.Back() : Fl.Code}, Gc.And(A.T(S.Frames.are_like(Nil{}, B.frames.of(v))), S.Next.fine(Lf.Both(Lf.Back()), End(), v)))))):
  Qp.quiet()(Lf.Both(Lf.Back()), Lf.F(), Held(False{}), Seven(), Block(), Nil{}, 1n, End(), {==}, {==}, {==})

# The owner got 7, pushed G and is at the call beside. The walk from the top frame down ends with G
def G7() -> P.Fs():
  [Fl.Frame{Lf.G(), Fl.Val.con{Seven(), Fl.Val.nil{}}}]

def Call() -> Fl.State:
  Fl.State{Fl.Code.jump{Lf.H(), Nil{}}, Fl.Val.con{Seven(), Held(True{})}, G7()}

def last() -> {Lw.Walk.last(G7(), Lw.Marks(Block())) == Some{G7()} : Maybe<&2, P.Fs()>}:
  {==}

def walk() -> Sigma<P.Fs(), us => {G7() == P.On(us, Nil{}) : P.Fs()} & (@+gs: P.Fs() -> {Lw.Walk.last(us, Lw.Marks(Block())) == Some{gs} : Maybe<&2, P.Fs()>} ->
  Sigma<Nc.Beside, r => {Nc.Frame.beside(2n, Lf.Both(Lf.Back()), [0n], Fl.Frame{Lf.F(), Held(True{})}, Seven()) == Some{r} : W.MB()} & {Nc.Beside.frames(r, Nil{}) == P.On(gs, Nil{}) : P.Fs()}>)>:
  Lw.walk()(Lf.Both(Lf.Back()), Lf.F(), Held(True{}), Seven(), Block(), Nil{}, 2n, Call(), {==}, {==})

# With False the offer of F is given up at the end of the block
def gives.up() -> Hp.Ex(Fl.State, v => Hp.Ex(Ss.Call, e => Gc.And(Fg.Goes(1n, Lf.Both(Lf.Back()), Fl.Step.ret(Lf.Both(Lf.Back()), Fl.Val.opq{}, [Fl.Frame{Lf.F(), Held(False{})}]), v), {Ss.Tail.call(v) == Some{e} : Maybe<&2, Ss.Call>}))):
  Qc.gives.up()(Lf.Both(Lf.Back()), Lf.F(), Held(False{}), Block(), {==}, {==}, {==}, Seven(), Nil{}, 1n, End(), Ss.Call.done{Seven()}, {==}, {==})

# With False the block of F gets stuck, for the helper and for the owner
def Halts() -> Fl.Block:
  Fl.Block{Lf.F(), Fl.Way.frame{}, 2n, Fl.Code.mat{Fl.Atom.loc{1n}, Nt.Name.bool(True{}), Fl.Code.push{Lf.G(), [Fl.Atom.loc{0n}], Fl.Code.jump{Lf.H(), Nil{}}}, Fl.Code.stuck{}}}

def only() -> Qo.Bad(Lf.Both(Fl.Code.stuck{}), Fl.Step.ret(Lf.Both(Fl.Code.stuck{}), Seven(), [Fl.Frame{Lf.F(), Held(False{})}])):
  Qo.only()(Lf.Both(Fl.Code.stuck{}), Lf.F(), Held(False{}), Halts(), {==}, {==}, {==}, Seven(), Nil{}, 1n, Fl.State{Fl.Code.stuck{}, Fl.Val.con{Fl.Val.opq{}, Held(False{})}, Nil{}}, {==}, {==}, {==})

# A block before the one of F pushes F and calls H. Then F has the flag 1 as the compiler sets it, and Flow finds its block
def Pushes() -> Na.Bs():
  Con{Fl.Block{Nt.Fn.rt{100n}, Fl.Way.run{}, 0n, Fl.Code.push{Lf.F(), [Fl.Atom.imm{Fl.Val.lab{Nt.Name.bool(True{})}}], Fl.Code.jump{Lf.H(), Nil{}}}}, Lf.Both(Lf.Back())}

def Loud() -> Gb.Loud():
  Gb.Blocks.loud(Pushes(), Bt.BitTree.none{})

def finds() -> Hp.Ex(Nat, n => Hp.Ex(Fl.Code, c => Gc.And({Fl.Block.find(Pushes(), Lf.F()) == Some{Fl.Block{Lf.F(), Fl.Way.frame{}, n, c}} : Maybe<&2, Fl.Block>}, Na.Yes(Fk.Block.is_quiet(Fl.Block{Lf.F(), Fl.Way.frame{}, n, c}))))):
  Na.flag.finds()(Nt.Home.rt{}, 100n, Pushes(), {==}, Loud(), Lf.F(), {==})

# A program that gives back its input
def Same() -> Fl.Block:
  Fl.Block{Nt.Fn.rt{127n}, Fl.Way.run{}, 1n, Fl.Code.ret{Fl.Atom.loc{0n}}}

def Echo() -> Fs.Prog:
  Fs.Prog{[Same()], Nil{}}

def names() -> {Fl.Block.find(Fs.Prog.blocks(Echo()), Nt.Fn.rt{127n}) == Some{Same()} : Maybe<&2, Fl.Block>}:
  Na.prog.once()(Echo(), {==}, Na.On(Fl.Rt.blocks(), Na.On(Fl.Rt.lists(), [Fl.Rt.thunk()])), Same(), Nil{}, {==})
