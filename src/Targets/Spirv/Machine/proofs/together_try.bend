import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/decode.bend as De
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/proofs/alone.bend as Al
import ../../Model/shared/proofs/order.bend as Od
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/steps.bend as Sp
import ../../Shader/proofs/facts.bend as F
import ../../Shader/proofs/env.bend as E
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/shader.bend as S
import ./host/settle.bend as Se
import ./dispatch_tree.bend as Dt
import ./together.bend as T
import ./together_goal.bend as G
import ./together_marks.bend as Ma
import ./together_step.bend as St
import ./together_order.bend as Or
import ./together_exp.bend as Xt
import ./together_whole.bend as Wt
import ./together_start.bend as Sa
import ./together_law.bend as Lw

# The premises of the law of ./together_law.bend hold together
# ============================================================
#
# For a small shader on four lanes, with the words that Dispatch.words gives it, the decoder of the model, and the lanes that the model starts. Each lane writes in its own word of
# control how many lanes there are and the size of control. So this is also a use of dispatch of ./together_start.bend.

def Code() -> Sh.Code:
  Sh.Code.set{0, Sh.Exp.lane{}, Sh.Code.put{0, Sh.Exp.var{0}, Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{1}, Sh.Exp.var{2}}, Sh.Code.end{}}}

def Small() -> Sh.Shader:
  Sh.Shader{1, Code(), Sh.Exp.k{0}, Sh.Code.end{}, Sh.Code.end{}}

# the module of the shader. decoded says that the decoder gives it for the words: here alone, since below a variable the kernel would write
# all of the decoding out, again for each fact
def Module() -> Sx.Module:
  Dt.Module(List.length(&2, U32, Sh.Dispatch.words(Small())), 1, Code(), Sh.Exp.k{0}, Sh.Code.end{}, Sh.Code.end{}, [0, 1], 23)

def Groups() -> Sx.Three:
  Sx.Three{4, 1, 1}

def Ids() -> Sh.Ids:
  Sh.Ids{[0, 1], 20}

# the variable with the number of groups, and the label of the first block
def Wide() -> U32:
  23

def Label() -> U32:
  24

def First() -> U32:
  1073741824

def Input(n: U32) -> F.Vals():
  Tr.Tree.set(Sx.Val, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, Wide(), Sx.Val.parts{[Sp.Lit(4), Sp.Lit(1), Sp.Lit(1)]}), 12, Sx.Val.parts{[Sp.Lit(n), Sp.Lit(0), Sp.Lit(0)]})

def Fix(+n: U32, +t: Mm.Buffers) -> F.Fix:
  F.Fix{Ds.Code.of(Module()), n, 0n, Mm.Clock.new(), Ids(), Label(), S.Made.ss(3n, First()), S.Made.nx(3n, First()), n, [Sp.Lit(0), Sp.Lit(0)], t}

def Lane(+n: U32) -> Ln.Lane:
  Sa.Start(Fix(n, Mm.Buffers{Tr.Tree.none{}}), 1n, 1, Code(), Label(), 20, 18, Wide(), First(), Input(n), Nat.add(20n, 20n))

def Lanes() -> Od.Lanes():
  [Lane(Gr.U(0n)), Lane(Gr.U(1n)), Lane(Gr.U(2n)), Lane(Gr.U(3n))]

# control with 8 words, and the others with none
def Start() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{8, Tr.Tree.none{}, Tr.Tree.none{}}), 1, Mm.Buffer{0, Tr.Tree.none{}, Tr.Tree.none{}}),
    2, Mm.Buffer{0, Tr.Tree.none{}, Tr.Tree.none{}}), 3, Mm.Buffer{0, Tr.Tree.none{}, Tr.Tree.none{}})}

# the module is the one that the decoder gives
def decoded() -> {De.Module.decode(Sh.Dispatch.words(Small()), [1852399981, 0]) == Some{Module()} : Maybe<&2, Sx.Module>}:
  {==}

# these are the lanes that the model starts
def started() -> {Ds.Lanes.new(4n, 0, Module(), Ds.Code.of(Module()), Groups(), 49n) == Some{Lanes()} : Maybe<&2, Od.Lanes()>}:
  {==}

# The premises, for the lane n in any buffers of these sizes
# -----------------------------------------------------------

def Begin() -> List<&2, U32>:
  T.Vars(Small(), 4, 8)

def Bound() -> Nat:
  Nat.add(3n, Nat.add(1n, 5n+S.Shader.cost(Code(), Sh.Exp.k{0}, Sh.Code.end{}, Sh.Code.end{}, 0n)))

# the size of control
def long(+u: Mm.Buffers, +z: {Ma.Sizes(Mm.Buffers.settle(Start())) == Ma.Sizes(u) : Tr.Tree<U32>}) -> {Ln.Pointer.length(Sa.Control(), Mm.Buffers.settle(u)) == Some{8} : Maybe<&2, U32>}:
  K.trans3(Maybe<&2, U32>, Ln.Pointer.length(Sa.Control(), Mm.Buffers.settle(u)), St.Long(Sa.Control(), Ma.Sizes(Mm.Buffers.settle(u))), St.Long(Sa.Control(), Ma.Sizes(Mm.Buffers.settle(Start()))), Some{8},
    St.long(Sa.Control(), Mm.Buffers.settle(u)),
    Equal.cong(Tr.Tree<U32>, Maybe<&2, U32>, y => St.Long(Sa.Control(), y), Ma.Sizes(Mm.Buffers.settle(u)), Ma.Sizes(Mm.Buffers.settle(Start())),
      Equal.trans(Tr.Tree<U32>, Ma.Sizes(Mm.Buffers.settle(u)), Ma.Sizes(u), Ma.Sizes(Mm.Buffers.settle(Start())), Lw.sizes(u), Equal.sym(Tr.Tree<U32>, Ma.Sizes(Mm.Buffers.settle(Start())), Ma.Sizes(u), z))),
    {==})

def lane(+n: U32, +u: Mm.Buffers, +t: Mm.Buffers, +y: Me.St, +z: {Ma.Sizes(Mm.Buffers.settle(Start())) == Ma.Sizes(u) : Tr.Tree<U32>},
  +h: {T.Run(Small(), Begin(), 0n, n, Mm.Buffers.settle(u)) == Some{y} : Maybe<&2, Me.St>}, +e: {C.St.bs(y) == t : Mm.Buffers}) ->
  Or.Goes(Bound(), Ds.Code.of(Module()), Lw.Who(n), T.Touched(Small(), Begin(), 0n, n, Mm.Buffers.settle(u)), t, Lane(n), Mm.Buffers.settle(u)):
  +f = Fix(n, t)
  +g : Sx.Val = Sp.Lit(1)
  Sa.dispatch(T.Touched(Small(), Begin(), 0n, n, Mm.Buffers.settle(u)), 1, Code(), Sh.Exp.k{0}, Sh.Code.end{}, Sh.Code.end{}, Begin(), 1n, f, Label(), 20, 18, Wide(), Wide(), First(), Input(n),
    1073741826, 1073741825, 8, 4, [g, g], Ln.Ty.blank(Tt.Ty.to_var()), Ln.Ty.blank(Tt.Ty.to_var()), 0n, Mm.Buffers.settle(u), y, Nat.add(20n, 20n), Mm.Buffers.settle(u),
    {==}, ({==}, ({==}, ({==}, ({==}, Unit{})))), {==}, ({==}, ({==}, Unit{})), {==}, {==}, long(u, z), {==}, {==}, {==}, {==}, {==}, {==},
    (((({==}, {==}), (({==}, {==}), Unit{})), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))), ((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))), ({==}, {==}))),
    (({==}, ({==}, ({==}, Unit{}))), {==}), h, e, (Al.settled(u, n), Se.twice(u)), {==}, Lw.subs.all(T.Touched(Small(), Begin(), 0n, n, Mm.Buffers.settle(u))))

def end.same(y: Me.St) -> {C.St.bs(y) == T.St.buffers(y) : Mm.Buffers}:
  match y:
    case Me.St{_, _}:
      {==}

def alone(+n: U32) -> G.Alone(Small(), Begin(), 0n, Ds.Code.of(Module()), Bound(), n, Lane(n), Mm.Buffers.settle(Start())):
  u => z => _ => x => h => Wt.plain(Bound(), Ds.Code.of(Module()), Lw.Who(n), T.Touched(Small(), Begin(), 0n, n, Mm.Buffers.settle(u)), T.St.buffers(x), Lane(n), Mm.Buffers.settle(u),
    lane(n, u, T.St.buffers(x), x, K.p2.fst({Ma.Sizes(Mm.Buffers.settle(Start())) == Ma.Sizes(u) : Tr.Tree<U32>}, Ma.All(T.Touched(Small(), Begin(), 0n, n, Mm.Buffers.settle(Start())), n, Mm.Buffers.settle(Start()), u), z), h, end.same(x)))

# what the lane n leaves is written out here, as in Lw.Stands: a name for it would make the kernel run the dispatch to see that the two are the same
def stands(+n: U32, +ws: List<&2, U32>, +h: {T.Run(Small(), Begin(), 0n, n, Mm.Buffers.settle(Start())) == Some{Me.St{ws, Lw.Alone.gives(T.Run(Small(), Begin(), 0n, n, Mm.Buffers.settle(Start())), Mm.Buffers.settle(Start()))}} : Maybe<&2, Me.St>}) ->
  Lw.Stands(Small(), Begin(), 0n, Ds.Code.of(Module()), Bound(), n, Lane(n), Mm.Buffers.settle(Start())):
  (Equal.cong(Maybe<&2, Me.St>, Bool, x => Maybe.is_some(&2, Me.St, x), T.Run(Small(), Begin(), 0n, n, Mm.Buffers.settle(Start())), Some{Me.St{ws, Lw.Alone.gives(T.Run(Small(), Begin(), 0n, n, Mm.Buffers.settle(Start())), Mm.Buffers.settle(Start()))}}, h),
    lane(n, Start(), Lw.Alone.gives(T.Run(Small(), Begin(), 0n, n, Mm.Buffers.settle(Start())), Mm.Buffers.settle(Start())), Me.St{ws, Lw.Alone.gives(T.Run(Small(), Begin(), 0n, n, Mm.Buffers.settle(Start())), Mm.Buffers.settle(Start()))}, Equal.sym(Tr.Tree<U32>, Ma.Sizes(Start()), Ma.Sizes(Mm.Buffers.settle(Start())), {==}), h, {==}))

# LAW: this dispatch does what the four lanes do one after the other, in each order
def holds(+order: List<&2, Nat>) -> G.Goal(Small(), Begin(), 0n, Ds.Code.of(Module()), Bound(), 4n, Lanes(), Start(), order):
  Lw.any_order(Small(), Begin(), 0n, Ds.Code.of(Module()), Bound(), 4n, Lanes(), Start(), order,
    (stands(Gr.U(0n), [0, 4, 8], {==}), (stands(Gr.U(1n), [1, 4, 8], {==}), (stands(Gr.U(2n), [2, 4, 8], {==}), (stands(Gr.U(3n), [3, 4, 8], {==}), Unit{})))),
    (alone(Gr.U(0n)), (alone(Gr.U(1n)), (alone(Gr.U(2n)), (alone(Gr.U(3n)), Unit{})))),
    (((({==}, Unit{}), Unit{}), (((({==}, Unit{}), Unit{})), (((({==}, Unit{}), Unit{})), Unit{}))), (((({==}, Unit{}), Unit{}), (((({==}, Unit{}), Unit{})), Unit{})), (((({==}, Unit{}), Unit{}), Unit{}), (Unit{}, Unit{})))))
