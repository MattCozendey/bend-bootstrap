import Base
import ../../../../../Shared/shared.bend as Sd
import ./tree.bend as Tr

# Syntax
# ======
#
# The part of SPIR-V 1.6 that the model covers, as its decoder gives it: ids that name a type or a constant are replaced by
# what they name, and each function is a set of blocks.

# the instructions that the model knows, by their names in the spec without Op
type Opc is Data:
  Opc.Nop{}
  Opc.Undef{}
  Opc.SourceContinued{}
  Opc.Source{}
  Opc.SourceExtension{}
  Opc.Name{}
  Opc.MemberName{}
  Opc.String{}
  Opc.Line{}
  Opc.Extension{}
  Opc.ExtInstImport{}
  Opc.MemoryModel{}
  Opc.EntryPoint{}
  Opc.ExecutionMode{}
  Opc.Capability{}
  Opc.TypeVoid{}
  Opc.TypeBool{}
  Opc.TypeInt{}
  Opc.TypeFloat{}
  Opc.TypeVector{}
  Opc.TypeArray{}
  Opc.TypeRuntimeArray{}
  Opc.TypeStruct{}
  Opc.TypePointer{}
  Opc.TypeFunction{}
  Opc.ConstantTrue{}
  Opc.ConstantFalse{}
  Opc.Constant{}
  Opc.ConstantComposite{}
  Opc.ConstantNull{}
  Opc.SpecConstantTrue{}
  Opc.SpecConstantFalse{}
  Opc.SpecConstant{}
  Opc.SpecConstantComposite{}
  Opc.SpecConstantOp{}
  Opc.Function{}
  Opc.FunctionParameter{}
  Opc.FunctionEnd{}
  Opc.FunctionCall{}
  Opc.Variable{}
  Opc.Load{}
  Opc.Store{}
  Opc.CopyMemory{}
  Opc.AccessChain{}
  Opc.InBoundsAccessChain{}
  Opc.ArrayLength{}
  Opc.Decorate{}
  Opc.MemberDecorate{}
  Opc.VectorShuffle{}
  Opc.CompositeConstruct{}
  Opc.CompositeExtract{}
  Opc.CompositeInsert{}
  Opc.CopyObject{}
  Opc.ConvertFToU{}
  Opc.ConvertFToS{}
  Opc.ConvertSToF{}
  Opc.ConvertUToF{}
  Opc.UConvert{}
  Opc.SConvert{}
  Opc.Bitcast{}
  Opc.SNegate{}
  Opc.FNegate{}
  Opc.IAdd{}
  Opc.FAdd{}
  Opc.ISub{}
  Opc.FSub{}
  Opc.IMul{}
  Opc.FMul{}
  Opc.UDiv{}
  Opc.SDiv{}
  Opc.UMod{}
  Opc.SRem{}
  Opc.SMod{}
  Opc.LogicalEqual{}
  Opc.LogicalNotEqual{}
  Opc.LogicalOr{}
  Opc.LogicalAnd{}
  Opc.LogicalNot{}
  Opc.Select{}
  Opc.IEqual{}
  Opc.INotEqual{}
  Opc.UGreaterThan{}
  Opc.SGreaterThan{}
  Opc.UGreaterThanEqual{}
  Opc.SGreaterThanEqual{}
  Opc.ULessThan{}
  Opc.SLessThan{}
  Opc.ULessThanEqual{}
  Opc.SLessThanEqual{}
  Opc.FOrdEqual{}
  Opc.FUnordEqual{}
  Opc.FOrdNotEqual{}
  Opc.FUnordNotEqual{}
  Opc.FOrdLessThan{}
  Opc.FUnordLessThan{}
  Opc.FOrdGreaterThan{}
  Opc.FUnordGreaterThan{}
  Opc.FOrdLessThanEqual{}
  Opc.FUnordLessThanEqual{}
  Opc.FOrdGreaterThanEqual{}
  Opc.FUnordGreaterThanEqual{}
  Opc.ShiftRightLogical{}
  Opc.ShiftRightArithmetic{}
  Opc.ShiftLeftLogical{}
  Opc.BitwiseOr{}
  Opc.BitwiseXor{}
  Opc.BitwiseAnd{}
  Opc.Not{}
  Opc.BitCount{}
  Opc.AtomicLoad{}
  Opc.AtomicStore{}
  Opc.AtomicExchange{}
  Opc.AtomicCompareExchange{}
  Opc.AtomicIIncrement{}
  Opc.AtomicIDecrement{}
  Opc.AtomicIAdd{}
  Opc.AtomicISub{}
  Opc.AtomicSMin{}
  Opc.AtomicUMin{}
  Opc.AtomicSMax{}
  Opc.AtomicUMax{}
  Opc.AtomicAnd{}
  Opc.AtomicOr{}
  Opc.AtomicXor{}
  Opc.Phi{}
  Opc.LoopMerge{}
  Opc.SelectionMerge{}
  Opc.Label{}
  Opc.Branch{}
  Opc.BranchConditional{}
  Opc.Switch{}
  Opc.Return{}
  Opc.ReturnValue{}
  Opc.Unreachable{}
  Opc.NoLine{}
  Opc.ModuleProcessed{}

type Coded is Data:
  Coded{n: U32, o: Opc}

# their numbers (spec 3.3), in order
def Opc.table() -> List<&2, Coded>:
  [Coded{0, Opc.Nop{}},
   Coded{1, Opc.Undef{}},
   Coded{2, Opc.SourceContinued{}},
   Coded{3, Opc.Source{}},
   Coded{4, Opc.SourceExtension{}},
   Coded{5, Opc.Name{}},
   Coded{6, Opc.MemberName{}},
   Coded{7, Opc.String{}},
   Coded{8, Opc.Line{}},
   Coded{10, Opc.Extension{}},
   Coded{11, Opc.ExtInstImport{}},
   Coded{14, Opc.MemoryModel{}},
   Coded{15, Opc.EntryPoint{}},
   Coded{16, Opc.ExecutionMode{}},
   Coded{17, Opc.Capability{}},
   Coded{19, Opc.TypeVoid{}},
   Coded{20, Opc.TypeBool{}},
   Coded{21, Opc.TypeInt{}},
   Coded{22, Opc.TypeFloat{}},
   Coded{23, Opc.TypeVector{}},
   Coded{28, Opc.TypeArray{}},
   Coded{29, Opc.TypeRuntimeArray{}},
   Coded{30, Opc.TypeStruct{}},
   Coded{32, Opc.TypePointer{}},
   Coded{33, Opc.TypeFunction{}},
   Coded{41, Opc.ConstantTrue{}},
   Coded{42, Opc.ConstantFalse{}},
   Coded{43, Opc.Constant{}},
   Coded{44, Opc.ConstantComposite{}},
   Coded{46, Opc.ConstantNull{}},
   Coded{48, Opc.SpecConstantTrue{}},
   Coded{49, Opc.SpecConstantFalse{}},
   Coded{50, Opc.SpecConstant{}},
   Coded{51, Opc.SpecConstantComposite{}},
   Coded{52, Opc.SpecConstantOp{}},
   Coded{54, Opc.Function{}},
   Coded{55, Opc.FunctionParameter{}},
   Coded{56, Opc.FunctionEnd{}},
   Coded{57, Opc.FunctionCall{}},
   Coded{59, Opc.Variable{}},
   Coded{61, Opc.Load{}},
   Coded{62, Opc.Store{}},
   Coded{63, Opc.CopyMemory{}},
   Coded{65, Opc.AccessChain{}},
   Coded{66, Opc.InBoundsAccessChain{}},
   Coded{68, Opc.ArrayLength{}},
   Coded{71, Opc.Decorate{}},
   Coded{72, Opc.MemberDecorate{}},
   Coded{79, Opc.VectorShuffle{}},
   Coded{80, Opc.CompositeConstruct{}},
   Coded{81, Opc.CompositeExtract{}},
   Coded{82, Opc.CompositeInsert{}},
   Coded{83, Opc.CopyObject{}},
   Coded{109, Opc.ConvertFToU{}},
   Coded{110, Opc.ConvertFToS{}},
   Coded{111, Opc.ConvertSToF{}},
   Coded{112, Opc.ConvertUToF{}},
   Coded{113, Opc.UConvert{}},
   Coded{114, Opc.SConvert{}},
   Coded{124, Opc.Bitcast{}},
   Coded{126, Opc.SNegate{}},
   Coded{127, Opc.FNegate{}},
   Coded{128, Opc.IAdd{}},
   Coded{129, Opc.FAdd{}},
   Coded{130, Opc.ISub{}},
   Coded{131, Opc.FSub{}},
   Coded{132, Opc.IMul{}},
   Coded{133, Opc.FMul{}},
   Coded{134, Opc.UDiv{}},
   Coded{135, Opc.SDiv{}},
   Coded{137, Opc.UMod{}},
   Coded{138, Opc.SRem{}},
   Coded{139, Opc.SMod{}},
   Coded{164, Opc.LogicalEqual{}},
   Coded{165, Opc.LogicalNotEqual{}},
   Coded{166, Opc.LogicalOr{}},
   Coded{167, Opc.LogicalAnd{}},
   Coded{168, Opc.LogicalNot{}},
   Coded{169, Opc.Select{}},
   Coded{170, Opc.IEqual{}},
   Coded{171, Opc.INotEqual{}},
   Coded{172, Opc.UGreaterThan{}},
   Coded{173, Opc.SGreaterThan{}},
   Coded{174, Opc.UGreaterThanEqual{}},
   Coded{175, Opc.SGreaterThanEqual{}},
   Coded{176, Opc.ULessThan{}},
   Coded{177, Opc.SLessThan{}},
   Coded{178, Opc.ULessThanEqual{}},
   Coded{179, Opc.SLessThanEqual{}},
   Coded{180, Opc.FOrdEqual{}},
   Coded{181, Opc.FUnordEqual{}},
   Coded{182, Opc.FOrdNotEqual{}},
   Coded{183, Opc.FUnordNotEqual{}},
   Coded{184, Opc.FOrdLessThan{}},
   Coded{185, Opc.FUnordLessThan{}},
   Coded{186, Opc.FOrdGreaterThan{}},
   Coded{187, Opc.FUnordGreaterThan{}},
   Coded{188, Opc.FOrdLessThanEqual{}},
   Coded{189, Opc.FUnordLessThanEqual{}},
   Coded{190, Opc.FOrdGreaterThanEqual{}},
   Coded{191, Opc.FUnordGreaterThanEqual{}},
   Coded{194, Opc.ShiftRightLogical{}},
   Coded{195, Opc.ShiftRightArithmetic{}},
   Coded{196, Opc.ShiftLeftLogical{}},
   Coded{197, Opc.BitwiseOr{}},
   Coded{198, Opc.BitwiseXor{}},
   Coded{199, Opc.BitwiseAnd{}},
   Coded{200, Opc.Not{}},
   Coded{205, Opc.BitCount{}},
   Coded{227, Opc.AtomicLoad{}},
   Coded{228, Opc.AtomicStore{}},
   Coded{229, Opc.AtomicExchange{}},
   Coded{230, Opc.AtomicCompareExchange{}},
   Coded{232, Opc.AtomicIIncrement{}},
   Coded{233, Opc.AtomicIDecrement{}},
   Coded{234, Opc.AtomicIAdd{}},
   Coded{235, Opc.AtomicISub{}},
   Coded{236, Opc.AtomicSMin{}},
   Coded{237, Opc.AtomicUMin{}},
   Coded{238, Opc.AtomicSMax{}},
   Coded{239, Opc.AtomicUMax{}},
   Coded{240, Opc.AtomicAnd{}},
   Coded{241, Opc.AtomicOr{}},
   Coded{242, Opc.AtomicXor{}},
   Coded{245, Opc.Phi{}},
   Coded{246, Opc.LoopMerge{}},
   Coded{247, Opc.SelectionMerge{}},
   Coded{248, Opc.Label{}},
   Coded{249, Opc.Branch{}},
   Coded{250, Opc.BranchConditional{}},
   Coded{251, Opc.Switch{}},
   Coded{253, Opc.Return{}},
   Coded{254, Opc.ReturnValue{}},
   Coded{255, Opc.Unreachable{}},
   Coded{317, Opc.NoLine{}},
   Coded{330, Opc.ModuleProcessed{}}]

def Opc.find(xs: List<&2, Coded>, +n: U32) -> Maybe<&2, Opc>:
  match xs:
    case Nil{}:
      None{}
    case Con{Coded{k, x}, rest}:
      Bool.pick(Maybe<&2, Opc>, U32.is_eq(k, n), Some{x}, Opc.find(rest, n))

def Opc.of(n: U32) -> Maybe<&2, Opc>:
  Opc.find(Opc.table(), n)

# Types
# -----

# a storage class (spec 3.7)
type Storage is Data:
  Storage.input{}
  # a storage buffer: StorageBuffer, or Uniform with BufferBlock
  Storage.buffer{}
  Storage.function{}
  Storage.private{}

# a type and its id: two types are the same when their ids are
type Ty is Data:
  Ty{id: U32, k: Shape}

type Shape is Data:
  Shape.void{}
  Shape.bool{}
  # 64 bits when wide, else 32
  Shape.int{wide: Bool, signed: Bool}
  # of 32 bits
  Shape.float{}
  # what has parts: a struct has a member for each, and the others have one member, which is each of their parts
  Shape.group{g: Group, ms: List<&2, Member>}
  Shape.pointer{s: Storage, of: Ty}
  Shape.function{out: Ty, ins: List<&2, Ty>}

type Group is Data:
  Group.vector{n: U32}
  Group.array{n: U32, stride: Maybe<&2, U32>}
  Group.runtime{stride: Maybe<&2, U32>}
  Group.struct{}

# the offset is there when a decoration gives it
type Member is Data:
  Member{t: Ty, offset: Maybe<&2, U32>}

# Values
# ------

# where a pointer points: at bytes of a buffer, or at a part of a variable that only one lane has, by the number of each
# member on the way; and the type of what is there
type Place is Data:
  Place.buffer{binding: U32, at: U32}
  Place.local{var: U32, path: List<&2, U32>}

type Val is Data:
  # a value that the specs do not say, or poison: a program may hold it, but not use it
  Val.undef{}
  Val.bool{b: Bool}
  Val.w32{w: Word(32n)}
  Val.w64{w: Word(64n)}
  Val.f32{w: Word(32n)}
  # a vector, an array or a struct
  Val.parts{xs: List<&2, Val>}
  Val.pointer{p: Place, of: Ty}

# Code
# ----

# shared: whether an access to memory is non-private. strict: whether an atomic reads and writes at once, acquires and releases,
# and makes available and visible, for all lanes of the dispatch
type Ins is Data:
  # an instruction whose result depends on its operands alone: ids, then numbers
  Ins.pure{r: U32, t: Ty, o: Opc, xs: List<&2, U32>, ns: List<&2, U32>}
  Ins.load{r: U32, t: Ty, p: U32, shared: Bool}
  Ins.store{p: U32, x: U32, shared: Bool}
  Ins.copy{to: U32, from: U32, shared: Bool}
  Ins.chain{r: U32, t: Ty, base: U32, path: List<&2, U32>}
  # r is 0 for a store, which has no result; xs: the operands after the memory semantics
  Ins.atomic{r: U32, t: Maybe<&2, Ty>, o: Opc, p: U32, strict: Bool, xs: List<&2, U32>}
  # how many elements the runtime array has that is the member m of the struct at p
  Ins.length{r: U32, t: Ty, p: U32, m: U32}
  Ins.call{r: U32, t: Ty, f: U32, xs: List<&2, U32>}
  Ins.variable{r: U32, t: Ty, init: Maybe<&2, U32>}

# a phi: its result, and the value for each block that control may come from
type Phi is Data:
  Phi{r: U32, t: Ty, xs: List<&2, From>}

type From is Data:
  From{x: U32, block: U32}

type Merge is Data:
  Merge.none{}
  Merge.selection{to: U32}
  Merge.loop{to: U32, next: U32}

type Case is Data:
  Case{n: Word(64n), to: U32}

type Term is Data:
  Term.branch{to: U32}
  Term.cond{c: U32, yes: U32, no: U32}
  # the literals have 64 bits here, whatever the selector has
  Term.switch{x: U32, default: U32, cases: List<&2, Case>}
  Term.leave{}
  Term.return_value{x: U32}
  Term.unreachable{}

type Block is Data:
  Block{label: U32, phis: List<&2, Phi>, code: List<&2, Ins>, merge: Merge, end: Term}

# a parameter of a function
type Param is Data:
  Param{id: U32, t: Ty}

# a function: its id, its type, its parameters, and its blocks in order
type Fun is Data:
  Fun{id: U32, t: Ty, ps: List<&2, Param>, bs: List<&2, Block>}

# a variable outside of the functions
type Global is Data:
  Global{id: U32, pointer: Ty, t: Ty, s: Storage, init: Maybe<&2, Val>, binding: Maybe<&2, U32>, builtin: Maybe<&2, U32>}

type Const is Data:
  Const{t: Ty, v: Val}

# three numbers: in x, in y and in z
type Three is Data:
  Three{x: U32, y: U32, z: U32}

type Module is Data:
  # words: how many the module has; size: the lanes of a group in x, y and z; exact: whether floats keep NaN, infinities, the
  # sign of zeros and small numbers, and round to nearest
  Module{words: Nat, entry: U32, size: Three, exact: Bool, consts: Tr.Tree<Const>, globals: List<&2, Global>,
    funs: List<&2, Fun>}

# On types and values
# -------------------

def Ty.id(t: Ty) -> U32:
  match t:
    case Ty{id, _}:
      id

def Ty.shape(t: Ty) -> Shape:
  match t:
    case Ty{_, k}:
      k

def Ty.is_eq(a: Ty, b: Ty) -> Bool:
  U32.is_eq(Ty.id(a), Ty.id(b))

def Member.type(m: Member) -> Ty:
  match m:
    case Member{t, _}:
      t

def Const.val(c: Const) -> Val:
  match c:
    case Const{_, v}:
      v

def Member.offset(m: Member) -> Maybe<&2, U32>:
  match m:
    case Member{_, o}:
      o

def Module.words(m: Module) -> Nat:
  match m:
    case Module{n, _, _, _, _, _, _}:
      n
