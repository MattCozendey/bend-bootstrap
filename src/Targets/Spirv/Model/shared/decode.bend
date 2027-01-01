import Base
import ../../../../Shared/shared.bend as Sd
import ./shared/syntax.bend as Sx
import ./shared/tree.bend as Tr
import ./value.bend as Vl

# Decoding
# ========
#
# Module.decode reads the words of a module (spec 2.3) into its syntax. None: it is malformed, or holds what the model does not
# cover. What a lane needs no rule for is dropped: names, lines, sources.

# Instructions
# ------------

# an instruction and its operands
type Raw is Data:
  Raw{o: Sx.Opc, xs: List<&2, U32>}

def U32.shr16(n: U32) -> U32:
  match n:
    case U32{w}:
      U32{Sd.Word.shr_by(32n, 16n, w)}

# whether n has a bit of m
def U32.has(n: U32, m: U32) -> Bool:
  Bool.not(U32.is_eq(U32.and(n, m), 0))

def Raw.con(o: Maybe<&2, Sx.Opc>, xs: List<&2, U32>, rs: Maybe<&2, List<&2, Raw>>) -> Maybe<&2, List<&2, Raw>>:
  match o rs:
    case Some{x} Some{ys}:
      Some{Con{Raw{x, List.reverse(&2, U32, xs)}, ys}}
    case _ _:
      None{}

# the instructions of the words: left: how many operands the instruction with the number n still gets, xs: those it has, the
# last first
def Raws.go(ws: List<&2, U32>, left: Nat, +n: U32, xs: List<&2, U32>) -> Maybe<&2, List<&2, Raw>>:
  match ws left:
    case Nil{} 0n:
      Raw.con(Sx.Opc.of(n), xs, Some{Nil{}})
    case Nil{} 1n+_:
      None{}
    case Con{+w, rest} 0n:
      Bool.pick(Maybe<&2, List<&2, Raw>>, U32.is_eq(U32.shr16(w), 0), None{},
        Raw.con(Sx.Opc.of(n), xs, Raws.go(rest, U32.to_nat(U32.sub(U32.shr16(w), 1)), U32.and(w, 65535), Nil{})))
    case Con{w, rest} 1n+p:
      Raws.go(rest, p, n, Con{w, xs})

# What comes before the functions
# -------------------------------

# a decoration of an id, or of a member of it
type Deco is Data:
  Deco{member: Maybe<&2, U32>, kind: U32, xs: List<&2, U32>}

# an entry point: whether it is a compute shader, its function, the words of its name, and the ids of its interface
type Entry is Data:
  Entry{compute: Bool, fn: U32, name: List<&2, U32>, ids: List<&2, U32>}

# an execution mode of an entry point
type Mode is Data:
  Mode{fn: U32, kind: U32, xs: List<&2, U32>}

# vulkan: whether the module declares the memory model of Vulkan
type Env is Data:
  Env{vulkan: Bool, decos: Tr.Tree<List<&2, Deco>>, types: Tr.Tree<Sx.Ty>, consts: Tr.Tree<Sx.Const>, globals: List<&2, Sx.Global>,
    entries: List<&2, Entry>, modes: List<&2, Mode>}

def Env.new() -> Env:
  Env{False{}, Tr.Tree.none{}, Tr.Tree.none{}, Tr.Tree.none{}, Nil{}, Nil{}, Nil{}}

def Env.vulkan(e: Env) -> Bool:
  match e:
    case Env{v, _, _, _, _, _, _}:
      v

def Env.consts(e: Env) -> Tr.Tree<Sx.Const>:
  match e:
    case Env{_, _, _, cs, _, _, _}:
      cs

def Env.globals(e: Env) -> List<&2, Sx.Global>:
  match e:
    case Env{_, _, _, _, gs, _, _}:
      gs

def Env.entries(e: Env) -> List<&2, Entry>:
  match e:
    case Env{_, _, _, _, _, es, _}:
      es

def Env.modes(e: Env) -> List<&2, Mode>:
  match e:
    case Env{_, _, _, _, _, _, ms}:
      ms

def Env.type(e: Env, id: U32) -> Maybe<&2, Sx.Ty>:
  match e:
    case Env{_, _, ts, _, _, _, _}:
      Tr.Tree.get(Sx.Ty, ts, id)

def Env.const(e: Env, id: U32) -> Maybe<&2, Sx.Const>:
  Tr.Tree.get(Sx.Const, Env.consts(e), id)

def Env.decos(e: Env, id: U32) -> List<&2, Deco>:
  match e:
    case Env{_, ds, _, _, _, _, _}:
      Maybe.default(&2, List<&2, Deco>, Tr.Tree.get(List<&2, Deco>, ds, id), Nil{})

def Member.is_eq(a: Maybe<&2, U32>, b: Maybe<&2, U32>) -> Bool:
  match a b:
    case None{} None{}:
      True{}
    case Some{x} Some{y}:
      U32.is_eq(x, y)
    case _ _:
      False{}

def Decos.find(ds: List<&2, Deco>, +m: Maybe<&2, U32>, +kind: U32) -> Maybe<&2, List<&2, U32>>:
  match ds:
    case Nil{}:
      None{}
    case Con{Deco{n, k, xs}, rest}:
      Bool.pick(Maybe<&2, List<&2, U32>>, U32.is_eq(k, kind) && Member.is_eq(n, m), Some{xs}, Decos.find(rest, m, kind))

def Env.has(e: Env, id: U32, kind: U32) -> Bool:
  Maybe.is_some(&2, List<&2, U32>, Decos.find(Env.decos(e, id), None{}, kind))

# the number that a decoration gives
def Env.number(e: Env, id: U32, m: Maybe<&2, U32>, kind: U32) -> Maybe<&2, U32>:
  Maybe.bind(&2, List<&2, U32>, U32, Decos.find(Env.decos(e, id), m, kind), xs => List.head(&2, U32, xs))

def Env.with_deco(e: Env, +id: U32, d: Deco) -> Env:
  match e:
    case Env{v, +ds, ts, cs, gs, es, ms}:
      Env{v, Tr.Tree.set(List<&2, Deco>, ds, id, Con{d, Maybe.default(&2, List<&2, Deco>, Tr.Tree.get(List<&2, Deco>, ds, id), Nil{})}),
        ts, cs, gs, es, ms}

def Env.with_type(e: Env, +id: U32, k: Maybe<&2, Sx.Shape>) -> Maybe<&2, Env>:
  match e k:
    case Env{v, ds, ts, cs, gs, es, ms} Some{x}:
      Maybe.map(&2, Tr.Tree<Sx.Ty>, Env, t => Env{v, ds, t, cs, gs, es, ms}, Tr.Tree.add(Sx.Ty, ts, id, Sx.Ty{id, x}))
    case _ None{}:
      None{}

def Env.with_const(e: Env, id: U32, t: Maybe<&2, Sx.Ty>, x: Maybe<&2, Sx.Val>) -> Maybe<&2, Env>:
  match e t x:
    case Env{v, ds, ts, cs, gs, es, ms} Some{ty} Some{y}:
      Maybe.map(&2, Tr.Tree<Sx.Const>, Env, c => Env{v, ds, ts, c, gs, es, ms}, Tr.Tree.add(Sx.Const, cs, id, Sx.Const{ty, y}))
    case _ _ _:
      None{}

def Env.with_global(e: Env, g: Sx.Global) -> Env:
  match e:
    case Env{v, ds, ts, cs, gs, es, ms}:
      Env{v, ds, ts, cs, Con{g, gs}, es, ms}

def Env.with_entry(e: Env, x: Entry) -> Env:
  match e:
    case Env{v, ds, ts, cs, gs, es, ms}:
      Env{v, ds, ts, cs, gs, Con{x, es}, ms}

def Env.with_mode(e: Env, x: Mode) -> Env:
  match e:
    case Env{v, ds, ts, cs, gs, es, ms}:
      Env{v, ds, ts, cs, gs, es, Con{x, ms}}

def Env.with_vulkan(e: Env) -> Env:
  match e:
    case Env{_, ds, ts, cs, gs, es, ms}:
      Env{True{}, ds, ts, cs, gs, es, ms}

# Types
# -----

def Storage.of(n: U32) -> Maybe<&2, Sx.Storage>:
  match n:
    case 1:
      Some{Sx.Storage.input{}}
    case 2:
      Some{Sx.Storage.buffer{}}
    case 6:
      Some{Sx.Storage.private{}}
    case 7:
      Some{Sx.Storage.function{}}
    case 12:
      Some{Sx.Storage.buffer{}}
    case _:
      None{}

def Env.types_of(ids: List<&2, U32>, +e: Env) -> Maybe<&2, List<&2, Sx.Ty>>:
  match ids:
    case Nil{}:
      Some{Nil{}}
    case Con{t, rest}:
      Maybe.bind(&2, Sx.Ty, List<&2, Sx.Ty>, Env.type(e, t),
        x => Maybe.map(&2, List<&2, Sx.Ty>, List<&2, Sx.Ty>, xs => Con{x, xs}, Env.types_of(rest, e)))

# the members of the struct s, from the number m on
def Env.members(ts: List<&2, Sx.Ty>, +m: U32, +s: U32, +e: Env) -> List<&2, Sx.Member>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{t, rest}:
      Con{Sx.Member{t, Env.number(e, s, Some{m}, 35)}, Env.members(rest, U32.inc(m), s, e)}

# a constant that is a whole number of 32 bits
def Const.number(c: Sx.Const) -> Maybe<&2, U32>:
  match c:
    case Sx.Const{_, Sx.Val.w32{w}}:
      Some{U32{w}}
    case _:
      None{}

def Env.number_of(e: Env, id: U32) -> Maybe<&2, U32>:
  Maybe.bind(&2, Sx.Const, U32, Env.const(e, id), c => Const.number(c))

def Shape.of_parts(t: Maybe<&2, Sx.Ty>, g: Maybe<&2, Sx.Group>) -> Maybe<&2, Sx.Shape>:
  match t g:
    case Some{x} Some{y}:
      Some{Sx.Shape.group{y, [Sx.Member{x, None{}}]}}
    case _ _:
      None{}

def Shape.of_pointer(s: Maybe<&2, Sx.Storage>, t: Maybe<&2, Sx.Ty>) -> Maybe<&2, Sx.Shape>:
  match s t:
    case Some{x} Some{y}:
      Some{Sx.Shape.pointer{x, y}}
    case _ _:
      None{}

def Env.step.type(o: Sx.Opc, xs: List<&2, U32>, +e: Env) -> Maybe<&2, Env>:
  match o xs:
    case Sx.Opc.TypeVoid{} Con{r, Nil{}}:
      Env.with_type(e, r, Some{Sx.Shape.void{}})
    case Sx.Opc.TypeBool{} Con{r, Nil{}}:
      Env.with_type(e, r, Some{Sx.Shape.bool{}})
    case Sx.Opc.TypeInt{} Con{r, Con{32, Con{s, Nil{}}}}:
      Env.with_type(e, r, Some{Sx.Shape.int{False{}, U32.is_eq(s, 1)}})
    case Sx.Opc.TypeInt{} Con{r, Con{64, Con{s, Nil{}}}}:
      Env.with_type(e, r, Some{Sx.Shape.int{True{}, U32.is_eq(s, 1)}})
    case Sx.Opc.TypeFloat{} Con{r, Con{32, Nil{}}}:
      Env.with_type(e, r, Some{Sx.Shape.float{}})
    case Sx.Opc.TypeVector{} Con{r, Con{t, Con{n, Nil{}}}}:
      Env.with_type(e, r, Shape.of_parts(Env.type(e, t), Some{Sx.Group.vector{n}}))
    case Sx.Opc.TypeArray{} Con{+r, Con{t, Con{n, Nil{}}}}:
      Env.with_type(e, r, Shape.of_parts(Env.type(e, t), Maybe.map(&2, U32, Sx.Group, k => Sx.Group.array{k, Env.number(e, r, None{}, 6)},
        Env.number_of(e, n))))
    case Sx.Opc.TypeRuntimeArray{} Con{+r, Con{t, Nil{}}}:
      Env.with_type(e, r, Shape.of_parts(Env.type(e, t), Some{Sx.Group.runtime{Env.number(e, r, None{}, 6)}}))
    case Sx.Opc.TypeStruct{} Con{+r, ts}:
      Env.with_type(e, r, Maybe.map(&2, List<&2, Sx.Ty>, Sx.Shape, ys => Sx.Shape.group{Sx.Group.struct{}, Env.members(ys, 0, r, e)},
        Env.types_of(ts, e)))
    case Sx.Opc.TypePointer{} Con{r, Con{s, Con{t, Nil{}}}}:
      Env.with_type(e, r, Shape.of_pointer(Storage.of(s), Env.type(e, t)))
    case Sx.Opc.TypeFunction{} Con{r, Con{t, ts}}:
      Env.with_type(e, r, Maybe.bind(&2, Sx.Ty, Sx.Shape, Env.type(e, t),
        x => Maybe.map(&2, List<&2, Sx.Ty>, Sx.Shape, ys => Sx.Shape.function{x, ys}, Env.types_of(ts, e))))
    case _ _:
      None{}

# Constants
# ---------

def Val.literal(k: Sx.Shape, xs: List<&2, U32>) -> Maybe<&2, Sx.Val>:
  match k xs:
    case Sx.Shape.int{False{}, _} Con{U32{w}, Nil{}}:
      Some{Sx.Val.w32{w}}
    case Sx.Shape.int{True{}, _} Con{U32{lo}, Con{U32{hi}, Nil{}}}:
      Some{Sx.Val.w64{Sd.Word.cat(32n, 32n, lo, hi)}}
    case Sx.Shape.float{} Con{U32{w}, Nil{}}:
      Some{Sx.Val.f32{w}}
    case _ _:
      None{}

def Env.values(ids: List<&2, U32>, +e: Env) -> Maybe<&2, List<&2, Sx.Val>>:
  match ids:
    case Nil{}:
      Some{Nil{}}
    case Con{x, rest}:
      Vl.Val.cons(Maybe.map(&2, Sx.Const, Sx.Val, c => Sx.Const.val(c), Env.const(e, x)), Env.values(rest, e))

# the operands of an instruction that depends on them alone: the ids, then the numbers
type Operands is Data:
  Operands{ids: List<&2, U32>, ns: List<&2, U32>}

def Operands.of(o: Sx.Opc, xs: List<&2, U32>) -> Operands:
  match o xs:
    case Sx.Opc.CompositeExtract{} Con{x, ns}:
      Operands{[x], ns}
    case Sx.Opc.CompositeInsert{} Con{x, Con{y, ns}}:
      Operands{[x, y], ns}
    case Sx.Opc.VectorShuffle{} Con{x, Con{y, ns}}:
      Operands{[x, y], ns}
    case _ xs:
      Operands{xs, Nil{}}

def Env.apply(e: Env, o: Sx.Opc, xs: Operands, t: Maybe<&2, Sx.Ty>) -> Maybe<&2, Sx.Val>:
  match xs t:
    case Operands{ids, ns} Some{ty}:
      Maybe.bind(&2, List<&2, Sx.Val>, Sx.Val, Env.values(ids, e), vs => Vl.Val.apply(o, vs, ns, ty, False{}))
    case _ _:
      None{}

# the constant r of the type ty, by its instruction and the operands after r
def Env.step.const.of(ys: List<&2, U32>, o: Sx.Opc, r: U32, +ty: Maybe<&2, Sx.Ty>, +e: Env) -> Maybe<&2, Env>:
  match ys o:
    case Nil{} Sx.Opc.ConstantTrue{}:
      Env.with_const(e, r, ty, Some{Sx.Val.bool{True{}}})
    case Nil{} Sx.Opc.ConstantFalse{}:
      Env.with_const(e, r, ty, Some{Sx.Val.bool{False{}}})
    case Nil{} Sx.Opc.SpecConstantTrue{}:
      Env.with_const(e, r, ty, Some{Sx.Val.bool{True{}}})
    case Nil{} Sx.Opc.SpecConstantFalse{}:
      Env.with_const(e, r, ty, Some{Sx.Val.bool{False{}}})
    case Nil{} Sx.Opc.ConstantNull{}:
      Env.with_const(e, r, ty, Maybe.map(&2, Sx.Ty, Sx.Val, x => Vl.Val.null_of(x), ty))
    case Nil{} Sx.Opc.Undef{}:
      Env.with_const(e, r, ty, Maybe.map(&2, Sx.Ty, Sx.Val, x => Vl.Val.blank_of(x), ty))
    case ys Sx.Opc.Constant{}:
      Env.with_const(e, r, ty, Maybe.bind(&2, Sx.Ty, Sx.Val, ty, x => Val.literal(Sx.Ty.shape(x), ys)))
    case ys Sx.Opc.SpecConstant{}:
      Env.with_const(e, r, ty, Maybe.bind(&2, Sx.Ty, Sx.Val, ty, x => Val.literal(Sx.Ty.shape(x), ys)))
    case ys Sx.Opc.ConstantComposite{}:
      Env.with_const(e, r, ty, Vl.Val.group(Env.values(ys, e)))
    case ys Sx.Opc.SpecConstantComposite{}:
      Env.with_const(e, r, ty, Vl.Val.group(Env.values(ys, e)))
    case Con{n, zs} Sx.Opc.SpecConstantOp{}:
      Env.with_const(e, r, ty, Maybe.bind(&2, Sx.Opc, Sx.Val, Sx.Opc.of(n), +p => Env.apply(e, p, Operands.of(p, zs), ty)))
    case _ _:
      None{}

def Env.step.const(xs: List<&2, U32>, o: Sx.Opc, +e: Env) -> Maybe<&2, Env>:
  match xs:
    case Con{t, Con{r, ys}}:
      Env.step.const.of(ys, o, r, Env.type(e, t), e)
    case _:
      None{}

# Variables
# ---------

# the variable r, of the pointer type t, in the storage class n: a buffer in Uniform is one only with BufferBlock (3)
def Env.global(e: Env, r: U32, t: Sx.Ty, +n: U32, init: Maybe<&2, Sx.Val>) -> Maybe<&2, Env>:
  match t:
    case Sx.Ty{p, k}:
      match k:
        case Sx.Shape.pointer{+s, +of}:
          +en = e
          +id = r
          Bool.pick(Maybe<&2, Env>, Bool.not(U32.is_eq(n, 2)) || Env.has(en, Sx.Ty.id(of), 3),
            Some{Env.with_global(en, Sx.Global{id, Sx.Ty{p, Sx.Shape.pointer{s, of}}, of, s, init, Env.number(en, id, None{}, 33), Env.number(en, id, None{}, 11)})}, None{})
        case _:
          None{}

def Env.step.variable(xs: List<&2, U32>, +e: Env) -> Maybe<&2, Env>:
  match xs:
    case Con{t, Con{r, Con{n, Nil{}}}}:
      Maybe.bind(&2, Sx.Ty, Env, Env.type(e, t), x => Env.global(e, r, x, n, None{}))
    case Con{t, Con{r, Con{n, Con{i, Nil{}}}}}:
      Maybe.bind(&2, Sx.Ty, Env, Env.type(e, t), x => Maybe.bind(&2, Sx.Const, Env, Env.const(e, i),
        c => Env.global(e, r, x, n, Some{Sx.Const.val(c)})))
    case _:
      None{}

# The rest
# --------

# whether the model covers a decoration (spec 3.20). It is one that says where data lies (Block, BufferBlock, ArrayStride, BuiltIn,
# Binding, DescriptorSet, Offset), names a constant (SpecId), promises something (Restrict, NonWritable, NonReadable), or asks for
# what the model does anyway (Aliased, Volatile, Coherent, NoContraction)
def Deco.is_known(n: U32) -> Bool:
  List.contains(~U32, ~U32.is_eq, [1, 2, 3, 6, 11, 19, 20, 21, 23, 24, 25, 33, 34, 35, 42], n)

# Matrix, Shader, Int64, VulkanMemoryModel, VulkanMemoryModelDeviceScope, DenormPreserve, SignedZeroInfNanPreserve, RoundingModeRTE
def Capability.is_known(n: U32) -> Bool:
  List.contains(~U32, ~U32.is_eq, [0, 1, 11, 5345, 5346, 4464, 4466, 4467], n)

# whether a byte of the word is 0, which ends a string
def U32.ends(+w: U32) -> Bool:
  Bool.not(U32.has(w, 255) && U32.has(w, 65280) && U32.has(w, 16711680) && U32.has(w, 4278190080))

# the words of the string that the words start with
def Words.string(ws: List<&2, U32>) -> List<&2, U32>:
  match ws:
    case Nil{}:
      Nil{}
    case Con{+w, rest}:
      Con{w, Bool.pick(List<&2, U32>, U32.ends(w), Nil{}, Words.string(rest))}

# the words after the string that the words start with
def Words.after(ws: List<&2, U32>) -> List<&2, U32>:
  match ws:
    case Nil{}:
      Nil{}
    case Con{w, +rest}:
      Bool.pick(List<&2, U32>, U32.ends(w), rest, Words.after(rest))

def Env.step.more(o: Sx.Opc, xs: List<&2, U32>, +e: Env) -> Maybe<&2, Env>:
  match o xs:
    case Sx.Opc.Capability{} Con{n, Nil{}}:
      Bool.pick(Maybe<&2, Env>, Capability.is_known(n), Some{e}, None{})
    case Sx.Opc.MemoryModel{} Con{0, Con{1, Nil{}}}:
      Some{e}
    case Sx.Opc.MemoryModel{} Con{0, Con{3, Nil{}}}:
      Some{Env.with_vulkan(e)}
    case Sx.Opc.EntryPoint{} Con{m, Con{f, +ws}}:
      Some{Env.with_entry(e, Entry{U32.is_eq(m, 5), f, Words.string(ws), Words.after(ws)})}
    case Sx.Opc.ExecutionMode{} Con{f, Con{k, ys}}:
      Some{Env.with_mode(e, Mode{f, k, ys})}
    case Sx.Opc.Decorate{} Con{x, Con{+k, ys}}:
      Bool.pick(Maybe<&2, Env>, Deco.is_known(k), Some{Env.with_deco(e, x, Deco{None{}, k, ys})}, None{})
    case Sx.Opc.MemberDecorate{} Con{x, Con{m, Con{+k, ys}}}:
      Bool.pick(Maybe<&2, Env>, Deco.is_known(k), Some{Env.with_deco(e, x, Deco{Some{m}, k, ys})}, None{})
    case Sx.Opc.Extension{} _:
      Some{e}
    case Sx.Opc.ExtInstImport{} _:
      Some{e}
    case Sx.Opc.Variable{} xs:
      Env.step.variable(xs, e)
    case _ _:
      None{}

# whether a lane needs no rule for it
def Opc.is_note(o: Sx.Opc) -> Bool:
  match o:
    case Sx.Opc.Nop{}:
      True{}
    case Sx.Opc.SourceContinued{}:
      True{}
    case Sx.Opc.Source{}:
      True{}
    case Sx.Opc.SourceExtension{}:
      True{}
    case Sx.Opc.Name{}:
      True{}
    case Sx.Opc.MemberName{}:
      True{}
    case Sx.Opc.String{}:
      True{}
    case Sx.Opc.Line{}:
      True{}
    case Sx.Opc.NoLine{}:
      True{}
    case Sx.Opc.ModuleProcessed{}:
      True{}
    case _:
      False{}

def Words.are_eq(xs: List<&2, U32>, ys: List<&2, U32>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case Con{x, xr} Con{y, yr}:
      U32.is_eq(x, y) && Words.are_eq(xr, yr)
    case _ _:
      False{}

def Env.step(+o: Sx.Opc, +xs: List<&2, U32>, +e: Env) -> Maybe<&2, Env>:
  Bool.pick(Maybe<&2, Env>, Opc.is_note(o), Some{e}, Maybe.or(&2, Env, Env.step.type(o, xs, e),
    Maybe.or(&2, Env, Env.step.const(xs, o, e), Env.step.more(o, xs, e))))

# Functions
# ---------

# what an instruction of a function is to the function
type Line is Data:
  Line.start{r: U32, t: Sx.Ty}
  Line.param{p: Sx.Param}
  Line.finish{}
  Line.label{r: U32}
  Line.phi{p: Sx.Phi}
  Line.code{i: Sx.Ins}
  Line.merge{m: Sx.Merge}
  Line.end{t: Sx.Term}

# whether an access with these memory operands (spec 3.26) is non-private; Volatile, Aligned and Nontemporal ask nothing of the
# model. None: other ones
def Memory.shared(xs: List<&2, U32>) -> Maybe<&2, Bool>:
  match xs:
    case Nil{}:
      Some{False{}}
    case Con{+m, rest}:
      match rest:
        case Nil{}:
          Bool.pick(Maybe<&2, Bool>, U32.is_eq(U32.and(m, 4294967258), 0), Some{U32.has(m, 32)}, None{})
        case Con{_, Nil{}}:
          Bool.pick(Maybe<&2, Bool>, U32.is_eq(U32.and(m, 4294967256), 0) && U32.has(m, 2), Some{U32.has(m, 32)}, None{})
        case _:
          None{}

def Line.code_of(i: Maybe<&2, Sx.Ins>) -> Maybe<&2, Line>:
  Maybe.map(&2, Sx.Ins, Line, x => Line.code{x}, i)

def Line.phis(xs: List<&2, U32>) -> Maybe<&2, List<&2, Sx.From>>:
  match xs:
    case Nil{}:
      Some{Nil{}}
    case Con{x, Con{b, rest}}:
      Maybe.map(&2, List<&2, Sx.From>, List<&2, Sx.From>, ys => Con{Sx.From{x, b}, ys}, Line.phis(rest))
    case _:
      None{}

# the cases of a switch on 32 bits, each with 64
def Line.cases(xs: List<&2, U32>) -> Maybe<&2, List<&2, Sx.Case>>:
  match xs:
    case Nil{}:
      Some{Nil{}}
    case Con{U32{n}, Con{b, rest}}:
      Maybe.map(&2, List<&2, Sx.Case>, List<&2, Sx.Case>, ys => Con{Sx.Case{Sd.Word.pad(32n, 32n, n), b}, ys}, Line.cases(rest))
    case _:
      None{}

# whether an atomic has the scope QueueFamily (5) and the semantics AcquireRelease, UniformMemory, MakeAvailable and MakeVisible
def Env.is_strict(+e: Env, scope: U32, sem: U32) -> Bool:
  Env.vulkan(e) && Maybe.default(&2, Bool, Maybe.map(&2, U32, Bool, x => U32.is_eq(x, 5), Env.number_of(e, scope)), False{})
    && Maybe.default(&2, Bool, Maybe.map(&2, U32, Bool, x => U32.is_eq(x, 24648), Env.number_of(e, sem)), False{})

# an atomic with a result, by its operands after the result
def Line.atomic(xs: List<&2, U32>, o: Sx.Opc, r: U32, t: Sx.Ty, +e: Env) -> Maybe<&2, Sx.Ins>:
  match xs o:
    case Con{p, Con{_, Con{_, Nil{}}}} Sx.Opc.AtomicLoad{}:
      Some{Sx.Ins.atomic{r, Some{t}, Sx.Opc.AtomicLoad{}, p, False{}, Nil{}}}
    case Con{p, Con{s, Con{m, Nil{}}}} Sx.Opc.AtomicIIncrement{}:
      Some{Sx.Ins.atomic{r, Some{t}, Sx.Opc.AtomicIIncrement{}, p, Env.is_strict(e, s, m), Nil{}}}
    case Con{p, Con{s, Con{m, Nil{}}}} Sx.Opc.AtomicIDecrement{}:
      Some{Sx.Ins.atomic{r, Some{t}, Sx.Opc.AtomicIDecrement{}, p, Env.is_strict(e, s, m), Nil{}}}
    case Con{p, Con{_, Con{_, Con{_, Con{x, Con{y, Nil{}}}}}}} Sx.Opc.AtomicCompareExchange{}:
      Some{Sx.Ins.atomic{r, Some{t}, Sx.Opc.AtomicCompareExchange{}, p, False{}, [x, y]}}
    case Con{p, Con{s, Con{m, Con{x, Nil{}}}}} o:
      Some{Sx.Ins.atomic{r, Some{t}, o, p, Env.is_strict(e, s, m), [x]}}
    case _ _:
      None{}

def Opc.is_atomic(o: Sx.Opc) -> Bool:
  match o:
    case Sx.Opc.AtomicLoad{}:
      True{}
    case Sx.Opc.AtomicExchange{}:
      True{}
    case Sx.Opc.AtomicCompareExchange{}:
      True{}
    case Sx.Opc.AtomicIIncrement{}:
      True{}
    case Sx.Opc.AtomicIDecrement{}:
      True{}
    case Sx.Opc.AtomicIAdd{}:
      True{}
    case Sx.Opc.AtomicISub{}:
      True{}
    case Sx.Opc.AtomicSMin{}:
      True{}
    case Sx.Opc.AtomicUMin{}:
      True{}
    case Sx.Opc.AtomicSMax{}:
      True{}
    case Sx.Opc.AtomicUMax{}:
      True{}
    case Sx.Opc.AtomicAnd{}:
      True{}
    case Sx.Opc.AtomicOr{}:
      True{}
    case Sx.Opc.AtomicXor{}:
      True{}
    case _:
      False{}

def Line.pure(o: Sx.Opc, xs: Operands, r: U32, t: Sx.Ty) -> Line:
  match xs:
    case Operands{ids, ns}:
      Line.code{Sx.Ins.pure{r, t, o, ids, ns}}

def Line.other(+o: Sx.Opc, +xs: List<&2, U32>, +r: U32, +t: Sx.Ty, +e: Env) -> Maybe<&2, Line>:
  Bool.pick(Maybe<&2, Line>, Opc.is_atomic(o), Line.code_of(Line.atomic(xs, o, r, t, e)), Some{Line.pure(o, Operands.of(o, xs), r, t)})

# an instruction with the result r of the type t, by the operands after r
def Line.result(o: Sx.Opc, xs: List<&2, U32>, r: U32, t: Sx.Ty, +e: Env) -> Maybe<&2, Line>:
  match o xs:
    case Sx.Opc.FunctionParameter{} Nil{}:
      Some{Line.param{Sx.Param{r, t}}}
    case Sx.Opc.Phi{} xs:
      Maybe.map(&2, List<&2, Sx.From>, Line, ys => Line.phi{Sx.Phi{r, t, ys}}, Line.phis(xs))
    case Sx.Opc.Variable{} Con{7, Nil{}}:
      Some{Line.code{Sx.Ins.variable{r, t, None{}}}}
    case Sx.Opc.Variable{} Con{7, Con{x, Nil{}}}:
      Some{Line.code{Sx.Ins.variable{r, t, Some{x}}}}
    case Sx.Opc.Load{} Con{p, ms}:
      Maybe.map(&2, Bool, Line, s => Line.code{Sx.Ins.load{r, t, p, s}}, Memory.shared(ms))
    case Sx.Opc.AccessChain{} Con{p, path}:
      Some{Line.code{Sx.Ins.chain{r, t, p, path}}}
    case Sx.Opc.InBoundsAccessChain{} Con{p, path}:
      Some{Line.code{Sx.Ins.chain{r, t, p, path}}}
    case Sx.Opc.ArrayLength{} Con{p, Con{m, Nil{}}}:
      Some{Line.code{Sx.Ins.length{r, t, p, m}}}
    case Sx.Opc.FunctionCall{} Con{f, ys}:
      Some{Line.code{Sx.Ins.call{r, t, f, ys}}}
    case o xs:
      Line.other(o, xs, r, t, e)

def Line.typed(xs: List<&2, U32>, o: Sx.Opc, +e: Env) -> Maybe<&2, Line>:
  match xs:
    case Con{t, Con{r, ys}}:
      Maybe.bind(&2, Sx.Ty, Line, Env.type(e, t), ty => Line.result(o, ys, r, ty, e))
    case _:
      None{}

def Line.ending(t: Sx.Term) -> Maybe<&2, Line>:
  Some{Line.end{t}}

def Line.of(o: Sx.Opc, xs: List<&2, U32>, +e: Env) -> Maybe<&2, Line>:
  match o xs:
    case Sx.Opc.Function{} Con{_, Con{r, Con{_, Con{t, Nil{}}}}}:
      Maybe.map(&2, Sx.Ty, Line, x => Line.start{r, x}, Env.type(e, t))
    case Sx.Opc.FunctionEnd{} Nil{}:
      Some{Line.finish{}}
    case Sx.Opc.Label{} Con{r, Nil{}}:
      Some{Line.label{r}}
    case Sx.Opc.Store{} Con{p, Con{x, ms}}:
      Maybe.map(&2, Bool, Line, s => Line.code{Sx.Ins.store{p, x, s}}, Memory.shared(ms))
    case Sx.Opc.CopyMemory{} Con{p, Con{q, ms}}:
      Maybe.map(&2, Bool, Line, s => Line.code{Sx.Ins.copy{p, q, s}}, Memory.shared(ms))
    case Sx.Opc.AtomicStore{} Con{p, Con{_, Con{_, Con{x, Nil{}}}}}:
      Some{Line.code{Sx.Ins.atomic{0, None{}, Sx.Opc.AtomicStore{}, p, False{}, [x]}}}
    case Sx.Opc.SelectionMerge{} Con{m, Con{_, Nil{}}}:
      Some{Line.merge{Sx.Merge.selection{m}}}
    case Sx.Opc.LoopMerge{} Con{m, Con{c, Con{_, Nil{}}}}:
      Some{Line.merge{Sx.Merge.loop{m, c}}}
    case Sx.Opc.Branch{} Con{b, Nil{}}:
      Line.ending(Sx.Term.branch{b})
    case Sx.Opc.BranchConditional{} Con{c, Con{a, Con{b, _}}}:
      Line.ending(Sx.Term.cond{c, a, b})
    case Sx.Opc.Switch{} Con{x, Con{d, ys}}:
      Maybe.map(&2, List<&2, Sx.Case>, Line, cs => Line.end{Sx.Term.switch{x, d, cs}}, Line.cases(ys))
    case Sx.Opc.Return{} Nil{}:
      Line.ending(Sx.Term.leave{})
    case Sx.Opc.ReturnValue{} Con{x, Nil{}}:
      Line.ending(Sx.Term.return_value{x})
    case Sx.Opc.Unreachable{} Nil{}:
      Line.ending(Sx.Term.unreachable{})
    case o xs:
      Line.typed(xs, o, e)

# the function being read: its blocks and parameters so far, the last first
type Open is Data:
  Open.none{}
  Open.fun{r: U32, t: Sx.Ty, ps: List<&2, Sx.Param>, bs: List<&2, Sx.Block>}
  Open.block{r: U32, t: Sx.Ty, ps: List<&2, Sx.Param>, bs: List<&2, Sx.Block>, label: U32, phis: List<&2, Sx.Phi>,
    code: List<&2, Sx.Ins>, merge: Sx.Merge}

type Funs is Data:
  Funs{open: Open, funs: List<&2, Sx.Fun>}

def Funs.now(open: Open, funs: List<&2, Sx.Fun>) -> Maybe<&2, Funs>:
  Some{Funs{open, funs}}

# phis come first in a block, and a merge last before its end
def Funs.step(fs: Funs, l: Line) -> Maybe<&2, Funs>:
  match fs:
    case Funs{open, done}:
      match open l:
        case Open.none{} Line.start{r, t}:
          Funs.now(Open.fun{r, t, Nil{}, Nil{}}, done)
        case Open.fun{r, t, ps, Nil{}} Line.param{p}:
          Funs.now(Open.fun{r, t, Con{p, ps}, Nil{}}, done)
        case Open.fun{r, t, ps, Con{b, bs}} Line.finish{}:
          Funs.now(Open.none{}, Con{Sx.Fun{r, t, List.reverse(&2, Sx.Param, ps), List.reverse(&2, Sx.Block, Con{b, bs})}, done})
        case Open.fun{r, t, ps, bs} Line.label{b}:
          Funs.now(Open.block{r, t, ps, bs, b, Nil{}, Nil{}, Sx.Merge.none{}}, done)
        case Open.block{r, t, ps, bs, b, phis, Nil{}, Sx.Merge.none{}} Line.phi{p}:
          Funs.now(Open.block{r, t, ps, bs, b, Con{p, phis}, Nil{}, Sx.Merge.none{}}, done)
        case Open.block{r, t, ps, bs, b, phis, code, Sx.Merge.none{}} Line.code{i}:
          Funs.now(Open.block{r, t, ps, bs, b, phis, Con{i, code}, Sx.Merge.none{}}, done)
        case Open.block{r, t, ps, bs, b, phis, code, Sx.Merge.none{}} Line.merge{m}:
          Funs.now(Open.block{r, t, ps, bs, b, phis, code, m}, done)
        case Open.block{r, t, ps, bs, b, phis, code, m} Line.end{x}:
          Funs.now(Open.fun{r, t, ps, Con{Sx.Block{b, List.reverse(&2, Sx.Phi, phis), List.reverse(&2, Sx.Ins, code), m, x}, bs}}, done)
        case _ _:
          None{}

def Funs.done(fs: Funs) -> Maybe<&2, List<&2, Sx.Fun>>:
  match fs:
    case Funs{Open.none{}, funs}:
      Some{List.reverse(&2, Sx.Fun, funs)}
    case _:
      None{}

def Funs.go(rs: List<&2, Raw>, fs: Maybe<&2, Funs>, +e: Env) -> Maybe<&2, List<&2, Sx.Fun>>:
  match rs fs:
    case Nil{} fs:
      Maybe.bind(&2, Funs, List<&2, Sx.Fun>, fs, x => Funs.done(x))
    case Con{_, _} None{}:
      None{}
    case Con{Raw{+o, xs}, rest} Some{+x}:
      Funs.go(rest, Bool.pick(Maybe<&2, Funs>, Opc.is_note(o), Some{x}, Maybe.bind(&2, Line, Funs, Line.of(o, xs, e), l => Funs.step(x, l))), e)

# Modules
# -------

# the first compute entry point with the name
def Entries.find(es: List<&2, Entry>, +name: List<&2, U32>) -> Maybe<&2, U32>:
  match es:
    case Nil{}:
      None{}
    case Con{Entry{c, f, n, _}, rest}:
      Bool.pick(Maybe<&2, U32>, c && Words.are_eq(n, name), Some{f}, Entries.find(rest, name))

# the operands of the execution mode that the entry point has, of the kind k
def Modes.find(ms: List<&2, Mode>, +f: U32, +k: U32) -> Maybe<&2, List<&2, U32>>:
  match ms:
    case Nil{}:
      None{}
    case Con{Mode{g, j, xs}, rest}:
      Bool.pick(Maybe<&2, List<&2, U32>>, U32.is_eq(g, f) && U32.is_eq(j, k), Some{xs}, Modes.find(rest, f, k))

def Modes.has_32(ms: List<&2, Mode>, f: U32, k: U32) -> Bool:
  Maybe.default(&2, Bool, Maybe.map(&2, List<&2, U32>, Bool, xs => Words.are_eq(xs, [32]), Modes.find(ms, f, k)), False{})

def Three.of(xs: List<&2, U32>) -> Maybe<&2, Sx.Three>:
  match xs:
    case Con{x, Con{y, Con{z, Nil{}}}}:
      Some{Sx.Three{x, y, z}}
    case _:
      None{}

def Three.of_vals(vs: List<&2, Sx.Val>) -> Maybe<&2, Sx.Three>:
  match vs:
    case Con{Sx.Val.w32{x}, Con{Sx.Val.w32{y}, Con{Sx.Val.w32{z}, Nil{}}}}:
      Some{Sx.Three{U32{x}, U32{y}, U32{z}}}
    case _:
      None{}

# the constant with the decoration BuiltIn WorkgroupSize (25), which goes before the execution mode LocalSize (17)
def Consts.size(k: Sx.Const, sized: Bool) -> Maybe<&2, Sx.Three>:
  match k sized:
    case Sx.Const{_, v} True{}:
      Three.of_vals(Vl.Val.parts_of(v))
    case _ False{}:
      None{}

def Env.sized(ids: List<&2, U32>, +e: Env) -> Maybe<&2, Sx.Three>:
  match ids:
    case Nil{}:
      None{}
    case Con{+x, rest}:
      Maybe.or(&2, Sx.Three, Maybe.bind(&2, Sx.Const, Sx.Three, Env.const(e, x),
        c => Consts.size(c, Member.is_eq(Env.number(e, x, None{}, 11), Some{25}))), Env.sized(rest, e))

# the instructions up to the first function, and the ids of what they make that may say the size of a group
type Head is Data:
  Head{e: Env, sizes: List<&2, U32>, rest: List<&2, Raw>}

def Sizes.with(o: Sx.Opc, xs: List<&2, U32>, ids: List<&2, U32>) -> List<&2, U32>:
  match o xs:
    case Sx.Opc.ConstantComposite{} Con{_, Con{r, _}}:
      Con{r, ids}
    case Sx.Opc.SpecConstantComposite{} Con{_, Con{r, _}}:
      Con{r, ids}
    case _ _:
      ids

def Head.go(rs: List<&2, Raw>, e: Maybe<&2, Env>, ids: List<&2, U32>) -> Maybe<&2, Head>:
  match rs e:
    case _ None{}:
      None{}
    case Nil{} Some{x}:
      Some{Head{x, ids, Nil{}}}
    case Con{Raw{Sx.Opc.Function{}, xs}, rest} Some{x}:
      Some{Head{x, ids, Con{Raw{Sx.Opc.Function{}, xs}, rest}}}
    case Con{Raw{+o, +xs}, rest} Some{x}:
      Head.go(rest, Env.step(o, xs, x), Sizes.with(o, xs, ids))

def Module.of(+words: Nat, +e: Env, +f: Maybe<&2, U32>, size: Maybe<&2, Sx.Three>, funs: Maybe<&2, List<&2, Sx.Fun>>) -> Maybe<&2, Sx.Module>:
  match f size funs:
    case Some{+g} Some{s} Some{fs}:
      Some{Sx.Module{words, g, s,
        Modes.has_32(Env.modes(e), g, 4459) && Modes.has_32(Env.modes(e), g, 4461) && Modes.has_32(Env.modes(e), g, 4462),
        Env.consts(e), Env.globals(e), fs}}
    case _ _ _:
      None{}

def Head.module(h: Head, words: Nat, name: List<&2, U32>) -> Maybe<&2, Sx.Module>:
  match h:
    case Head{+e, ids, rs}:
      +f = Entries.find(Env.entries(e), name)
      Module.of(words, e, f, Maybe.or(&2, Sx.Three, Env.sized(ids, e), Maybe.bind(&2, U32, Sx.Three, f,
        g => Maybe.bind(&2, List<&2, U32>, Sx.Three, Modes.find(Env.modes(e), g, 17), xs => Three.of(xs)))),
        Funs.go(rs, Some{Funs{Open.none{}, Nil{}}}, e))

def Version.is_known(+v: U32) -> Bool:
  Bool.not(U32.is_lt(v, 65536)) && U32.is_lt(v, 67328) && U32.is_eq(U32.and(v, 255), 0)

# the instructions of the words after the header
def Module.raws(ws: List<&2, U32>) -> Maybe<&2, List<&2, Raw>>:
  Raws.go(ws, 0n, 0, Nil{})

# the module of the words, with its compute entry point of this name: its words end with the byte 0
def Module.decode(+ws: List<&2, U32>, name: List<&2, U32>) -> Maybe<&2, Sx.Module>:
  match ws:
    case Con{m, Con{v, Con{_, Con{_, Con{z, rest}}}}}:
      Bool.pick(Maybe<&2, Sx.Module>, U32.is_eq(m, 119734787) && U32.is_eq(z, 0) && Version.is_known(v),
        Maybe.bind(&2, List<&2, Raw>, Sx.Module, Module.raws(rest),
          rs => Maybe.bind(&2, Head, Sx.Module, Head.go(rs, Some{Env.new()}, Nil{}), h => Head.module(h, List.length(&2, U32, ws), name))),
        None{})
    case _:
      None{}
