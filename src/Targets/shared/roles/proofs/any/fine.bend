# The functions of the runtime that the blocks of a program use
# ===========================================================
#
# A role has other functions than the program it comes from. What the proofs of Select say of a block holds in each list of
# functions that has these.

import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Flow/spec.bend as Fs
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/arr_node.bend as An
import ../../../../../Compiler/Runtime/proofs/arr_new.bend as Aw
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/find.bend as F
import ../../../../Wasm/tuning.bend as Tw
import ../../../../../Program/impl.bend as Pg
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/done_slot.bend as Dz
import ../../../../../Compiler/Select/proofs/done_loop.bend as Do
import ../closed.bend as Cl

# the numbers of the helpers: labels, pairs, lists and flat arrays. None starts a collection
def Runs() -> Cl.Us():
  [1n, 2n, 3n, 18n, 20n, 40n, 41n, 69n, 70n, 71n, 72n, 73n, 74n, 75n, 76n, 77n, 78n, 79n, 80n, 81n, 82n, 83n, 84n, 85n, 86n, 87n, 88n, 89n, 90n, 91n, 96n, 99n, 100n, 102n, 104n, 105n, 106n, 107n, 108n, 109n, 110n]

# and of the function that Rt.norm goes on with
def Us() -> Cl.Us():
  Con{19n, Runs()}

def runs.in(+u: Nat, h: Cl.T(Cl.has(Runs(), u))) -> Cl.T(Cl.has(Us(), u)):
  %Equal.sym(Bool, Cl.has(Runs(), u), True{}, h) : {Bool.or(Nat.is_eq(19n, u), _) == True{} : Bool}
  K.or.t(Nat.is_eq(19n, u))

# a list that has them
def Some.funs() -> Cl.Funs():
  Rt.Runtime.funs.of(Tw.layout())

def Same(+gs: Cl.Funs()) -> Data:
  Cl.Agree(Us(), Us(), Some.funs(), gs)

# The end with no memory jumps to Rt.output with the empty list. c: what this does with a list that has a byte; d: with
# another one. The main of a pair looks first whether the status is that of a request
def Tail(+d: Nt.Ins) -> Data:
  Gc.Alt({d == Do.Last.code() : Nt.Ins},
    Hp.Ex(Nt.Ins, q => {d == Rt.If.ctor(Pg.Program.name.nil(), 0n, Rt.L(4n), Rt.Eq(Rt.L(3n), Rt.W(Nt.Status.more()), q, Dz.Nil.code()), Sl.Ins.stuck()) : Nt.Ins}))

def Read(+c: Nt.Ins, +d: Nt.Ins) -> Nt.Ins:
  Rt.If.ctor(Pg.Program.name.con(), 2n, Rt.L(4n), c, d)

def Output(+gs: Cl.Funs()) -> Data:
  Hp.Ex(Nt.Ins, c => Hp.Ex(Nt.Ins, d => Gc.And({Nt.Fun.find(gs, Nt.Fn.rt{Rt.Rt.output()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.output()}, 4n, Rt.Ctor(Rt.L(0n), Read(c, d))}} : Maybe<&2, Nt.Fun>}, Tail(d))))

def Fine(+gs: Cl.Funs()) -> Data:
  K.P2(Same(gs), Output(gs))

def same(+gs: Cl.Funs(), ag: Fine(gs)) -> Same(gs):
  (a, _) = ag
  a

def output(+gs: Cl.Funs(), ag: Fine(gs)) -> Output(gs):
  (_, b) = ag
  b

def prog(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> Fine(F.Prog.funs(y, st, ps)):
  ((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))))))))))))))))))))))))))), (Do.Con.code(), (Do.Last.code(), ({==}, Inl{{==}}))))

def fix(x: Ss.Fix) -> Fine(Ss.Fix.fs(x)):
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      prog(y, st, ps)

# FACT: a helper runs in gs as in the program
def helper(+gs: Cl.Funs(), +ag: Fine(gs), +x: Ss.Fix, +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, +h: Ss.Here, +i: Cl.T(Cl.has(Us(), u))) -> {Ss.Helper.run(x, n, u, ws, h) == Gc.Fn.run(n, Nt.Fn.rt{u}, ws, Ss.Here.state(h), gs) : Nt.Res}:
  Equal.trans(Nt.Res, Ss.Helper.run(x, n, u, ws, h), Gc.Fn.run(n, Nt.Fn.rt{u}, ws, Ss.Here.state(h), Some.funs()), Gc.Fn.run(n, Nt.Fn.rt{u}, ws, Ss.Here.state(h), gs),
    Equal.sym(Nt.Res, Gc.Fn.run(n, Nt.Fn.rt{u}, ws, Ss.Here.state(h), Some.funs()), Ss.Helper.run(x, n, u, ws, h), Cl.helper(n, u, Us(), Some.funs(), Ss.Fix.fs(x), same(Ss.Fix.fs(x), fix(x)), ws, Ss.Here.state(h), i)),
    Cl.helper(n, u, Us(), Some.funs(), gs, same(gs, ag), ws, Ss.Here.state(h), i))

# Finding them
# ------------

def At(+gs: Cl.Funs(), +u: Nat) -> Data:
  {Nt.Fun.find(gs, Nt.Fn.rt{u}) == Nt.Fun.find(Some.funs(), Nt.Fn.rt{u}) : Maybe<&2, Nt.Fun>}

def one.at(+u: Nat, +gs: Cl.Funs(), o: Cl.One(u, Us(), Some.funs(), gs)) -> At(gs, u):
  (e, _) = o
  Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(Some.funs(), Nt.Fn.rt{u}), Nt.Fun.find(gs, Nt.Fn.rt{u}), e)

def at(+gs: Cl.Funs(), +ag: Fine(gs), +u: Nat, i: Cl.T(Cl.has(Us(), u))) -> At(gs, u):
  one.at(u, gs, Cl.agree.at(Us(), u, Us(), Some.funs(), gs, same(gs, ag), i))
