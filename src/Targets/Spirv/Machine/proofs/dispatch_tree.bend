import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/decode.bend as De
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../../Shader/proofs/shader.bend as S
import ./raws.bend as Rw
import ./tree.bend as Td

# The module that the words of Sh.Dispatch.put (../../Shader/impl.bend) decode to
# =============================================================================
#
# It is for any shader, any constants and any ids: only what the head of the module says of the id of the variable with the number of groups
# (Reads, Adds, Facts) is by computation, for one id.

# the instructions of the first block between the variables and the code of the shader. n: how many variables the shader has. g: the variable with the
# number of groups. l: the label of the block; the next three ids are for the values
def Head(+n: U32, +ids: Sh.Ids, +g: U32, +l: U32, rest: List<&2, Sx.Ins>) -> List<&2, Sx.Ins>:
  +i = U32.inc(l)
  +j = U32.inc(i)
  +k = U32.inc(j)
  Con{Sx.Ins.length{i, Tt.Ty.word(), 14, 0}, Con{Sx.Ins.store{Sh.Ids.var(ids, U32.inc(n)), i, False{}}, Con{Sx.Ins.load{j, Tt.Ty.three(), g, False{}},
    Con{Sx.Ins.pure{k, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [j], [0]}, Con{Sx.Ins.store{Sh.Ids.var(ids, n), k, False{}}, rest}}}}}

# the label before the ids that the code of the shader begins with
def Last(l: U32) -> U32:
  U32.inc(U32.inc(U32.inc(l)))

# the first block, that makes k variables, clears m of them, and goes on with t
def First(+k: Nat, +m: Nat, +n: U32, +ids: Sh.Ids, +g: U32, +l: U32, t: Tt.Tail) -> Sx.Block:
  match t:
    case Tt.Tail{code, merge, end}:
      Sx.Block{l, Nil{}, Tt.Vars.make(k, Sh.Ids.var(ids, 0), Tt.Vars.clear(m, Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), Head(n, ids, g, l, code))), merge, end}

def Blocks(+n: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ids: Sh.Ids, +g: U32, +l: U32) -> List<&2, Sx.Block>:
  Con{First(U32.to_nat(U32.add(n, 2)), U32.to_nat(n), n, ids, g, l, S.Shader.first(a, ids, Last(l))), S.Shader.rest(a, t, b, c, ids, Last(l))}

# the variables of the module: those of each shader, and the one with the number of groups
def Inputs(+id: U32) -> List<&2, Sx.Global>:
  Con{Sx.Global{id, Sx.Ty{7, Sx.Shape.pointer{Sx.Storage.input{}, Tt.Ty.three()}}, Tt.Ty.three(), Sx.Storage.input{}, None{}, None{}, Some{24}}, Tt.Globals()}

# words: how many the module has
def Module(words: Nat, +n: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ks: List<&2, U32>, +id: U32) -> Sx.Module:
  Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(ks, 18, Tr.Tree.none{}), Inputs(id), [Sx.Fun{13, Tt.Ty.main(), Nil{}, Blocks(n, a, t, b, c, Tt.Ids.of(ks), id, U32.inc(id))}]}

# What the head says
# ------------------

def Front.raws(+id: U32, rest: List<&2, De.Raw>) -> List<&2, De.Raw>:
  Con{De.Raw{Sx.Opc.Capability{}, [1]},
  Con{De.Raw{Sx.Opc.Capability{}, [5345]},
  Con{De.Raw{Sx.Opc.MemoryModel{}, [0, 3]},
  Con{De.Raw{Sx.Opc.EntryPoint{}, [5, 13, 1852399981, 0, 12, 14, 15, 16, 17, id]},
  Con{De.Raw{Sx.Opc.ExecutionMode{}, [13, 17, 1, 1, 1]},
  Con{De.Raw{Sx.Opc.Decorate{}, [id, 11, 24]},
  Con{De.Raw{Sx.Opc.Decorate{}, [12, 11, 28]},
  Con{De.Raw{Sx.Opc.Decorate{}, [5, 6, 4]},
  Con{De.Raw{Sx.Opc.Decorate{}, [6, 2]},
  Con{De.Raw{Sx.Opc.MemberDecorate{}, [6, 0, 35, 0]},
  Con{De.Raw{Sx.Opc.Decorate{}, [14, 34, 0]},
  Con{De.Raw{Sx.Opc.Decorate{}, [14, 33, 0]},
  Con{De.Raw{Sx.Opc.Decorate{}, [15, 34, 0]},
  Con{De.Raw{Sx.Opc.Decorate{}, [15, 33, 1]},
  Con{De.Raw{Sx.Opc.Decorate{}, [16, 34, 0]},
  Con{De.Raw{Sx.Opc.Decorate{}, [16, 33, 2]},
  Con{De.Raw{Sx.Opc.Decorate{}, [17, 34, 0]},
  Con{De.Raw{Sx.Opc.Decorate{}, [17, 33, 3]},
  Con{De.Raw{Sx.Opc.TypeVoid{}, [1]},
  Con{De.Raw{Sx.Opc.TypeBool{}, [2]},
  Con{De.Raw{Sx.Opc.TypeInt{}, [3, 32, 0]},
  Con{De.Raw{Sx.Opc.TypeVector{}, [4, 3, 3]},
  Con{De.Raw{Sx.Opc.TypeRuntimeArray{}, [5, 3]},
  Con{De.Raw{Sx.Opc.TypeStruct{}, [6, 5]},
  Con{De.Raw{Sx.Opc.TypePointer{}, [7, 1, 4]},
  Con{De.Raw{Sx.Opc.TypePointer{}, [8, 12, 6]},
  Con{De.Raw{Sx.Opc.TypePointer{}, [9, 12, 3]},
  Con{De.Raw{Sx.Opc.TypePointer{}, [10, 7, 3]},
  Con{De.Raw{Sx.Opc.TypeFunction{}, [11, 1]}, rest}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def Inputs.raws(+id: U32, rest: List<&2, De.Raw>) -> List<&2, De.Raw>:
  Rw.Globals.raws(Con{De.Raw{Sx.Opc.Variable{}, [7, id, 1]}, rest})

def Front(+id: U32) -> De.Env:
  Rw.Head.env(De.Head.go(Front.raws(id, Nil{}), Some{De.Env.new()}, Nil{}))

def Reads(+id: U32) -> Type:
  @+rest: List<&2, De.Raw> -> {De.Head.go(Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, Front.raws(id, rest)}, Some{De.Env.new()}, Nil{}) == De.Head.go(rest, Some{Front(id)}, Nil{}) : Maybe<&2, De.Head>}

def Adds(+id: U32) -> Type:
  @+cs: Tr.Tree<Sx.Const> -> @+rest: List<&2, De.Raw> -> {De.Head.go(Inputs.raws(id, rest), Some{Rw.Env.with_consts(Front(id), cs)}, Nil{}) ==
    De.Head.go(rest, Some{Rw.Env.with_globals(Rw.Env.with_consts(Front(id), cs), Inputs(id))}, Nil{}) : Maybe<&2, De.Head>}

def Strict(+e: De.Env) -> Bool:
  De.Modes.has_32(De.Env.modes(e), 13, 4459) && De.Modes.has_32(De.Env.modes(e), 13, 4461) && De.Modes.has_32(De.Env.modes(e), 13, 4462)

def Entry(+e: De.Env) -> Data:
  K.P2({De.Entries.find(De.Env.entries(e), [1852399981, 0]) == Some{13} : Maybe<&2, U32>},
    K.P2({De.Modes.find(De.Env.modes(e), 13, 17) == Some{[1, 1, 1]} : Maybe<&2, List<&2, U32>>}, {Strict(e) == False{} : Bool}))

def Facts(+id: U32) -> Data:
  K.P2(Td.TypesOk(Front(id)), K.P2({De.Env.consts(Front(id)) == Tr.Tree.none{} : Tr.Tree<Sx.Const>}, Entry(Front(id))))

# The words to instructions
# -------------------------

def front.parses(+id: U32, +o: Sh.Out, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>, h: Rw.Out.ok(o, n, out)) ->
  Rw.Out.ok(Sh.Dispatch.head(id, o), n, r => out(Front.raws(id, r))):
  h1 = Rw.out.ins(o, n, out, 17, Sx.Opc.Capability{}, [1], ({==}, ({==}, ({==}, {==}))), h)
  +o1 = Sh.Out.ins(o, 17, [1])
  -r1 : List<&2, De.Raw> -> List<&2, De.Raw> = r => out(Con{De.Raw{Sx.Opc.Capability{}, [1]}, r})
  h2 = Rw.out.ins(o1, n, r1, 17, Sx.Opc.Capability{}, [5345], ({==}, ({==}, ({==}, {==}))), h1)
  +o2 = Sh.Out.ins(o1, 17, [5345])
  -r2 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r1(Con{De.Raw{Sx.Opc.Capability{}, [5345]}, r})
  h3 = Rw.out.ins(o2, n, r2, 14, Sx.Opc.MemoryModel{}, [0, 3], ({==}, ({==}, ({==}, {==}))), h2)
  +o3 = Sh.Out.ins(o2, 14, [0, 3])
  -r3 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r2(Con{De.Raw{Sx.Opc.MemoryModel{}, [0, 3]}, r})
  h4 = Rw.out.ins(o3, n, r3, 15, Sx.Opc.EntryPoint{}, [5, 13, 1852399981, 0, 12, 14, 15, 16, 17, id], ({==}, ({==}, ({==}, {==}))), h3)
  +o4 = Sh.Out.ins(o3, 15, [5, 13, 1852399981, 0, 12, 14, 15, 16, 17, id])
  -r4 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r3(Con{De.Raw{Sx.Opc.EntryPoint{}, [5, 13, 1852399981, 0, 12, 14, 15, 16, 17, id]}, r})
  h5 = Rw.out.ins(o4, n, r4, 16, Sx.Opc.ExecutionMode{}, [13, 17, 1, 1, 1], ({==}, ({==}, ({==}, {==}))), h4)
  +o5 = Sh.Out.ins(o4, 16, [13, 17, 1, 1, 1])
  -r5 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r4(Con{De.Raw{Sx.Opc.ExecutionMode{}, [13, 17, 1, 1, 1]}, r})
  h6 = Rw.out.ins(o5, n, r5, 71, Sx.Opc.Decorate{}, [id, 11, 24], ({==}, ({==}, ({==}, {==}))), h5)
  +o6 = Sh.Out.ins(o5, 71, [id, 11, 24])
  -r6 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r5(Con{De.Raw{Sx.Opc.Decorate{}, [id, 11, 24]}, r})
  h7 = Rw.out.ins(o6, n, r6, 71, Sx.Opc.Decorate{}, [12, 11, 28], ({==}, ({==}, ({==}, {==}))), h6)
  +o7 = Sh.Out.ins(o6, 71, [12, 11, 28])
  -r7 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r6(Con{De.Raw{Sx.Opc.Decorate{}, [12, 11, 28]}, r})
  h8 = Rw.out.ins(o7, n, r7, 71, Sx.Opc.Decorate{}, [5, 6, 4], ({==}, ({==}, ({==}, {==}))), h7)
  +o8 = Sh.Out.ins(o7, 71, [5, 6, 4])
  -r8 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r7(Con{De.Raw{Sx.Opc.Decorate{}, [5, 6, 4]}, r})
  h9 = Rw.out.ins(o8, n, r8, 71, Sx.Opc.Decorate{}, [6, 2], ({==}, ({==}, ({==}, {==}))), h8)
  +o9 = Sh.Out.ins(o8, 71, [6, 2])
  -r9 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r8(Con{De.Raw{Sx.Opc.Decorate{}, [6, 2]}, r})
  h10 = Rw.out.ins(o9, n, r9, 72, Sx.Opc.MemberDecorate{}, [6, 0, 35, 0], ({==}, ({==}, ({==}, {==}))), h9)
  +o10 = Sh.Out.ins(o9, 72, [6, 0, 35, 0])
  -r10 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r9(Con{De.Raw{Sx.Opc.MemberDecorate{}, [6, 0, 35, 0]}, r})
  h11 = Rw.out.ins(o10, n, r10, 71, Sx.Opc.Decorate{}, [14, 34, 0], ({==}, ({==}, ({==}, {==}))), h10)
  +o11 = Sh.Out.ins(o10, 71, [14, 34, 0])
  -r11 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r10(Con{De.Raw{Sx.Opc.Decorate{}, [14, 34, 0]}, r})
  h12 = Rw.out.ins(o11, n, r11, 71, Sx.Opc.Decorate{}, [14, 33, 0], ({==}, ({==}, ({==}, {==}))), h11)
  +o12 = Sh.Out.ins(o11, 71, [14, 33, 0])
  -r12 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r11(Con{De.Raw{Sx.Opc.Decorate{}, [14, 33, 0]}, r})
  h13 = Rw.out.ins(o12, n, r12, 71, Sx.Opc.Decorate{}, [15, 34, 0], ({==}, ({==}, ({==}, {==}))), h12)
  +o13 = Sh.Out.ins(o12, 71, [15, 34, 0])
  -r13 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r12(Con{De.Raw{Sx.Opc.Decorate{}, [15, 34, 0]}, r})
  h14 = Rw.out.ins(o13, n, r13, 71, Sx.Opc.Decorate{}, [15, 33, 1], ({==}, ({==}, ({==}, {==}))), h13)
  +o14 = Sh.Out.ins(o13, 71, [15, 33, 1])
  -r14 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r13(Con{De.Raw{Sx.Opc.Decorate{}, [15, 33, 1]}, r})
  h15 = Rw.out.ins(o14, n, r14, 71, Sx.Opc.Decorate{}, [16, 34, 0], ({==}, ({==}, ({==}, {==}))), h14)
  +o15 = Sh.Out.ins(o14, 71, [16, 34, 0])
  -r15 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r14(Con{De.Raw{Sx.Opc.Decorate{}, [16, 34, 0]}, r})
  h16 = Rw.out.ins(o15, n, r15, 71, Sx.Opc.Decorate{}, [16, 33, 2], ({==}, ({==}, ({==}, {==}))), h15)
  +o16 = Sh.Out.ins(o15, 71, [16, 33, 2])
  -r16 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r15(Con{De.Raw{Sx.Opc.Decorate{}, [16, 33, 2]}, r})
  h17 = Rw.out.ins(o16, n, r16, 71, Sx.Opc.Decorate{}, [17, 34, 0], ({==}, ({==}, ({==}, {==}))), h16)
  +o17 = Sh.Out.ins(o16, 71, [17, 34, 0])
  -r17 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r16(Con{De.Raw{Sx.Opc.Decorate{}, [17, 34, 0]}, r})
  h18 = Rw.out.ins(o17, n, r17, 71, Sx.Opc.Decorate{}, [17, 33, 3], ({==}, ({==}, ({==}, {==}))), h17)
  +o18 = Sh.Out.ins(o17, 71, [17, 33, 3])
  -r18 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r17(Con{De.Raw{Sx.Opc.Decorate{}, [17, 33, 3]}, r})
  h19 = Rw.out.ins(o18, n, r18, 19, Sx.Opc.TypeVoid{}, [1], ({==}, ({==}, ({==}, {==}))), h18)
  +o19 = Sh.Out.ins(o18, 19, [1])
  -r19 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r18(Con{De.Raw{Sx.Opc.TypeVoid{}, [1]}, r})
  h20 = Rw.out.ins(o19, n, r19, 20, Sx.Opc.TypeBool{}, [2], ({==}, ({==}, ({==}, {==}))), h19)
  +o20 = Sh.Out.ins(o19, 20, [2])
  -r20 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r19(Con{De.Raw{Sx.Opc.TypeBool{}, [2]}, r})
  h21 = Rw.out.ins(o20, n, r20, 21, Sx.Opc.TypeInt{}, [3, 32, 0], ({==}, ({==}, ({==}, {==}))), h20)
  +o21 = Sh.Out.ins(o20, 21, [3, 32, 0])
  -r21 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r20(Con{De.Raw{Sx.Opc.TypeInt{}, [3, 32, 0]}, r})
  h22 = Rw.out.ins(o21, n, r21, 23, Sx.Opc.TypeVector{}, [4, 3, 3], ({==}, ({==}, ({==}, {==}))), h21)
  +o22 = Sh.Out.ins(o21, 23, [4, 3, 3])
  -r22 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r21(Con{De.Raw{Sx.Opc.TypeVector{}, [4, 3, 3]}, r})
  h23 = Rw.out.ins(o22, n, r22, 29, Sx.Opc.TypeRuntimeArray{}, [5, 3], ({==}, ({==}, ({==}, {==}))), h22)
  +o23 = Sh.Out.ins(o22, 29, [5, 3])
  -r23 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r22(Con{De.Raw{Sx.Opc.TypeRuntimeArray{}, [5, 3]}, r})
  h24 = Rw.out.ins(o23, n, r23, 30, Sx.Opc.TypeStruct{}, [6, 5], ({==}, ({==}, ({==}, {==}))), h23)
  +o24 = Sh.Out.ins(o23, 30, [6, 5])
  -r24 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r23(Con{De.Raw{Sx.Opc.TypeStruct{}, [6, 5]}, r})
  h25 = Rw.out.ins(o24, n, r24, 32, Sx.Opc.TypePointer{}, [7, 1, 4], ({==}, ({==}, ({==}, {==}))), h24)
  +o25 = Sh.Out.ins(o24, 32, [7, 1, 4])
  -r25 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r24(Con{De.Raw{Sx.Opc.TypePointer{}, [7, 1, 4]}, r})
  h26 = Rw.out.ins(o25, n, r25, 32, Sx.Opc.TypePointer{}, [8, 12, 6], ({==}, ({==}, ({==}, {==}))), h25)
  +o26 = Sh.Out.ins(o25, 32, [8, 12, 6])
  -r26 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r25(Con{De.Raw{Sx.Opc.TypePointer{}, [8, 12, 6]}, r})
  h27 = Rw.out.ins(o26, n, r26, 32, Sx.Opc.TypePointer{}, [9, 12, 3], ({==}, ({==}, ({==}, {==}))), h26)
  +o27 = Sh.Out.ins(o26, 32, [9, 12, 3])
  -r27 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r26(Con{De.Raw{Sx.Opc.TypePointer{}, [9, 12, 3]}, r})
  h28 = Rw.out.ins(o27, n, r27, 32, Sx.Opc.TypePointer{}, [10, 7, 3], ({==}, ({==}, ({==}, {==}))), h27)
  +o28 = Sh.Out.ins(o27, 32, [10, 7, 3])
  -r28 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r27(Con{De.Raw{Sx.Opc.TypePointer{}, [10, 7, 3]}, r})
  Rw.out.ins(o28, n, r28, 33, Sx.Opc.TypeFunction{}, [11, 1], ({==}, ({==}, ({==}, {==}))), h28)

# the label, the variables, and the five steps
def Start.raws(+k: Nat, +m: Nat, +n: U32, +ids: Sh.Ids, +g: U32, +l: U32, rest: List<&2, De.Raw>) -> List<&2, De.Raw>:
  +i = U32.inc(l)
  +j = U32.inc(i)
  +x = U32.inc(j)
  Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]}, Con{De.Raw{Sx.Opc.Label{}, [l]}, Rw.Vars.raws(k, Sh.Ids.var(ids, 0), Rw.Clear.raws(m, Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0),
    Con{De.Raw{Sx.Opc.ArrayLength{}, [3, i, 14, 0]}, Con{De.Raw{Sx.Opc.Store{}, [Sh.Ids.var(ids, U32.inc(n)), i]}, Con{De.Raw{Sx.Opc.Load{}, [4, j, g]},
      Con{De.Raw{Sx.Opc.CompositeExtract{}, [3, x, j, 0]}, Con{De.Raw{Sx.Opc.Store{}, [Sh.Ids.var(ids, n), x]}, rest}}}}}))}}

def value.parses(+o: Sh.Out, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>, +op: U32, +opc: Sx.Opc, +ty: U32, +xs: List<&2, U32>, +p: U32, +gh: Rw.GoodHdr(op, opc, 2n+K.len(U32, xs)), h: Rw.Out.ok(o, n, out)) ->
  Rw.Out.ok(Sh.Val.out(Sh.Out.val(o, op, ty, xs), x => q => Sh.Out.ins(q, 62, [p, x])), U32.inc(n), r => out(Con{De.Raw{opc, Con{ty, Con{n, xs}}}, Con{De.Raw{Sx.Opc.Store{}, [p, n]}, r}})):
  Rw.val.out(Sh.Out.val(o, op, ty, xs), x => q => Sh.Out.ins(q, 62, [p, x]), n, U32.inc(n), r => out(Con{De.Raw{opc, Con{ty, Con{n, xs}}}, r}), U32.inc(n),
    r => out(Con{De.Raw{opc, Con{ty, Con{n, xs}}}, Con{De.Raw{Sx.Opc.Store{}, [p, n]}, r}}), Rw.out.val(o, n, out, op, opc, ty, xs, gh, h),
    +x => +q => +ex => hq =>
      (%ex : Rw.Out.ok(Sh.Out.ins(q, 62, [p, x]), U32.inc(n), r => out(Con{De.Raw{opc, Con{ty, Con{n, xs}}}, Con{De.Raw{Sx.Opc.Store{}, [p, _]}, r}}));
       Rw.out.ins(q, U32.inc(n), r => out(Con{De.Raw{opc, Con{ty, Con{n, xs}}}, r}), 62, Sx.Opc.Store{}, [p, x], ({==}, ({==}, ({==}, {==}))), hq)))

def open.parses(+k: U32, +ids: Sh.Ids, +o: Sh.Out, +l0: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>, ho: Rw.Out.ok(o, l0, out)) ->
  Rw.Out.ok(Sh.Main.start(k, ids, o), U32.inc(l0), r => out(Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]}, Con{De.Raw{Sx.Opc.Label{}, [l0]}, Rw.Vars.raws(U32.to_nat(k), Sh.Ids.var(ids, 0), r)}})):
  +of = Sh.Out.ins(o, 54, [1, 13, 0, 11])
  -r1 : List<&2, De.Raw> -> List<&2, De.Raw> = r => out(Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]}, r})
  hf = Rw.out.ins(o, l0, out, 54, Sx.Opc.Function{}, [1, 13, 0, 11], ({==}, ({==}, ({==}, {==}))), ho)
  Rw.val.out(Sh.Out.new(of), l => o1 => Sh.Vars.put(U32.to_nat(k), Sh.Ids.var(ids, 0), Sh.Label.put(o1, l)), l0, U32.inc(l0), r1, U32.inc(l0),
    r => r1(Con{De.Raw{Sx.Opc.Label{}, [l0]}, Rw.Vars.raws(U32.to_nat(k), Sh.Ids.var(ids, 0), r)}), Rw.out.new(of, l0, r1, hf),
    +l => +o1 => +el => h1 =>
      (%el : Rw.Out.ok(Sh.Vars.put(U32.to_nat(k), Sh.Ids.var(ids, 0), Sh.Label.put(o1, l)), U32.inc(l0), r => r1(Con{De.Raw{Sx.Opc.Label{}, [_]}, Rw.Vars.raws(U32.to_nat(k), Sh.Ids.var(ids, 0), r)}));
       Rw.vars.parses(U32.to_nat(k), Sh.Ids.var(ids, 0), Sh.Label.put(o1, l), U32.inc(l0), r => r1(Con{De.Raw{Sx.Opc.Label{}, [l]}, r}),
         Rw.out.ins(o1, U32.inc(l0), r1, 248, Sx.Opc.Label{}, [l], ({==}, ({==}, ({==}, {==}))), h1))))

def start.parses(+n: U32, +ids: Sh.Ids, +g: U32, +o: Sh.Out, +l: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>, ho: Rw.Out.ok(o, l, out)) ->
  Rw.Out.ok(Sh.Dispatch.start(n, ids, g, o), U32.inc(Last(l)), r => out(Start.raws(U32.to_nat(U32.add(n, 2)), U32.to_nat(n), n, ids, g, l, r))):
  +i = U32.inc(l)
  +j = U32.inc(i)
  +x = U32.inc(j)
  +o1 = Sh.Main.start(U32.add(n, 2), ids, o)
  -r1 : List<&2, De.Raw> -> List<&2, De.Raw> = r => out(Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]}, Con{De.Raw{Sx.Opc.Label{}, [l]}, Rw.Vars.raws(U32.to_nat(U32.add(n, 2)), Sh.Ids.var(ids, 0), r)}})
  h1 = open.parses(U32.add(n, 2), ids, o, l, out, ho)
  +o2 = Sh.Vars.clear(U32.to_nat(n), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), o1)
  -r2 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r1(Rw.Clear.raws(U32.to_nat(n), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), r))
  h2 = Rw.clear.parses(U32.to_nat(n), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), o1, i, r1, h1)
  +o3 = Sh.Val.out(Sh.Out.val(o2, 68, 3, [14, 0]), y => p => Sh.Out.ins(p, 62, [Sh.Ids.var(ids, U32.inc(n)), y]))
  -r3 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r2(Con{De.Raw{Sx.Opc.ArrayLength{}, [3, i, 14, 0]}, Con{De.Raw{Sx.Opc.Store{}, [Sh.Ids.var(ids, U32.inc(n)), i]}, r}})
  h3 = value.parses(o2, i, r2, 68, Sx.Opc.ArrayLength{}, 3, [14, 0], Sh.Ids.var(ids, U32.inc(n)), ({==}, ({==}, ({==}, {==}))), h2)
  Rw.val.out(Sh.Out.val(o3, 61, 4, [g]), v => p => Sh.Val.out(Sh.Out.val(p, 81, 3, [v, 0]), y => q => Sh.Out.ins(q, 62, [Sh.Ids.var(ids, n), y])),
    j, x, r => r3(Con{De.Raw{Sx.Opc.Load{}, [4, j, g]}, r}), U32.inc(x),
    r => r3(Con{De.Raw{Sx.Opc.Load{}, [4, j, g]}, Con{De.Raw{Sx.Opc.CompositeExtract{}, [3, x, j, 0]}, Con{De.Raw{Sx.Opc.Store{}, [Sh.Ids.var(ids, n), x]}, r}}}),
    Rw.out.val(o3, j, r3, 61, Sx.Opc.Load{}, 4, [g], ({==}, ({==}, ({==}, {==}))), h3),
    +v => +p => +ev => hp =>
      (%ev : Rw.Out.ok(Sh.Val.out(Sh.Out.val(p, 81, 3, [v, 0]), y => q => Sh.Out.ins(q, 62, [Sh.Ids.var(ids, n), y])), U32.inc(x),
         r => r3(Con{De.Raw{Sx.Opc.Load{}, [4, j, g]}, Con{De.Raw{Sx.Opc.CompositeExtract{}, [3, x, _, 0]}, Con{De.Raw{Sx.Opc.Store{}, [Sh.Ids.var(ids, n), x]}, r}}}));
       value.parses(p, x, r => r3(Con{De.Raw{Sx.Opc.Load{}, [4, j, g]}, r}), 81, Sx.Opc.CompositeExtract{}, 3, [v, 0], Sh.Ids.var(ids, n), ({==}, ({==}, ({==}, {==}))), hp)))

def body.parses(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ids: Sh.Ids, +o: Sh.Out, +na: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>,
  +wa: {Rw.SwOk(a) == True{} : Bool}, +wb: {Rw.SwOk(b) == True{} : Bool}, +wc: {Rw.SwOk(c) == True{} : Bool}, ho: Rw.Out.ok(o, na, out)) ->
  Rw.Out.ok(Sh.Main.body(a, t, b, c, ids, o), Tt.Code.next(c, Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(Tt.Code.next(a, na), 4))))),
    r => out(Rw.Code.raws(a, ids, na, 0, 0, Rw.Loop.raws(Tt.Code.next(a, na), t, b, c, ids, r)))):
  +h0 = Tt.Code.next(a, na)
  +oa = Sh.Code.out(a, ids, 0, 0, o)
  +end = Tt.Code.next(c, Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(h0, 4)))))
  -ra : List<&2, De.Raw> -> List<&2, De.Raw> = r => out(Rw.Code.raws(a, ids, na, 0, 0, r))
  ha = Rw.code.parses(a, ids, 0, 0, o, na, out, wa, ho)
  Rw.val.out(Sh.Out.new(oa), h => o2 => Sh.Loop.put(h, t, b, c, ids, o2), h0, U32.inc(h0), ra, end, r => ra(Rw.Loop.raws(h0, t, b, c, ids, r)), Rw.out.new(oa, h0, ra, ha),
    +h => +o2 => +eh => ho2 =>
      (%eh : Rw.Out.ok(Sh.Loop.put(h, t, b, c, ids, o2), Tt.Code.next(c, Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(_, 4))))), r => ra(Rw.Loop.raws(_, t, b, c, ids, r)));
       Rw.loop.parses(h, t, b, c, ids, o2, ra, wb, wc, Rw.out.eq(o2, U32.inc(h0), U32.inc(h), ra, Equal.cong(U32, U32, z => U32.inc(z), h0, h, Equal.sym(U32, h, h0, eh)), ho2))))

def Main.raws(+n: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ids: Sh.Ids, +g: U32, +l: U32) -> List<&2, De.Raw>:
  +na = U32.inc(Last(l))
  Start.raws(U32.to_nat(U32.add(n, 2)), U32.to_nat(n), n, ids, g, l, Rw.Code.raws(a, ids, na, 0, 0, Rw.Loop.raws(Tt.Code.next(a, na), t, b, c, ids, Nil{})))

def All.raws(+n: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ks: List<&2, U32>, +id: U32) -> List<&2, De.Raw>:
  Front.raws(id, Rw.Consts.raws(ks, 18, Inputs.raws(id, Main.raws(n, a, t, b, c, Tt.Ids.of(ks), id, U32.inc(id)))))

def Made(+n: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ks: List<&2, U32>, +id: U32) -> Sh.Out:
  Sh.Main.body(a, t, b, c, Tt.Ids.of(ks), Sh.Dispatch.start(n, Tt.Ids.of(ks), id, Sh.Out.ins(Sh.Globals.put(Sh.Consts.put(ks, 18, Sh.Dispatch.head(id, Sh.Out{U32.inc(id), Nil{}}))), 59, [7, id, 1])))

def made.ok(+n: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ks: List<&2, U32>, +id: U32, +wa: {Rw.SwOk(a) == True{} : Bool}, +wb: {Rw.SwOk(b) == True{} : Bool}, +wc: {Rw.SwOk(c) == True{} : Bool}) ->
  Rw.Out.ok(Made(n, a, t, b, c, ks, id), Tt.Code.next(c, Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(Tt.Code.next(a, U32.inc(Last(U32.inc(id)))), 4))))),
    r => Front.raws(id, Rw.Consts.raws(ks, 18, Inputs.raws(id, Start.raws(U32.to_nat(U32.add(n, 2)), U32.to_nat(n), n, Tt.Ids.of(ks), id, U32.inc(id),
      Rw.Code.raws(a, Tt.Ids.of(ks), U32.inc(Last(U32.inc(id))), 0, 0, Rw.Loop.raws(Tt.Code.next(a, U32.inc(Last(U32.inc(id)))), t, b, c, Tt.Ids.of(ks), r))))))):
  +l = U32.inc(id)
  +ids = Tt.Ids.of(ks)
  +o0 : Sh.Out = Sh.Out{l, Nil{}}
  +o1 = Sh.Dispatch.head(id, o0)
  -r1 : List<&2, De.Raw> -> List<&2, De.Raw> = r => Front.raws(id, r)
  h1 = front.parses(id, o0, l, r => r, ({==}, Rw.parses.nil()))
  +o2 = Sh.Consts.put(ks, 18, o1)
  -r2 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r1(Rw.Consts.raws(ks, 18, r))
  h2 = Rw.consts.parses(ks, 18, o1, l, r1, h1)
  +o3 = Sh.Globals.put(o2)
  -r3 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r2(Rw.Globals.raws(r))
  h3 = Rw.globals.parses(o2, l, r2, h2)
  +o4 = Sh.Out.ins(o3, 59, [7, id, 1])
  -r4 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r2(Inputs.raws(id, r))
  h4 = Rw.out.ins(o3, l, r3, 59, Sx.Opc.Variable{}, [7, id, 1], ({==}, ({==}, ({==}, {==}))), h3)
  +o5 = Sh.Dispatch.start(n, ids, id, o4)
  -r5 : List<&2, De.Raw> -> List<&2, De.Raw> = r => r4(Start.raws(U32.to_nat(U32.add(n, 2)), U32.to_nat(n), n, ids, id, l, r))
  h5 = start.parses(n, ids, id, o4, l, r4, h4)
  body.parses(a, t, b, c, ids, o5, U32.inc(Last(l)), r5, wa, wb, wc, h5)

def raws(+o: Sh.Out, +n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>, +rs: List<&2, De.Raw>, +e: {out(Nil{}) == rs : List<&2, De.Raw>}, h: Rw.Out.ok(o, n, out)) ->
  {De.Module.raws(List.reverse(&2, U32, Rw.Out.ws(o))) == Some{Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, rs}} : Maybe<&2, List<&2, De.Raw>>}:
  match h:
    case (_, p):
      Equal.trans(Maybe<&2, List<&2, De.Raw>>,
        De.Raws.go(List.reverse(&2, U32, Rw.Out.ws(o)), 0n, 0, Nil{}), De.Raw.con(Sx.Opc.of(0), Nil{}, Rw.Raws.after(List.reverse(&2, U32, Rw.Out.ws(o)))), Some{Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, rs}},
        Rw.raws.go.zero(List.reverse(&2, U32, Rw.Out.ws(o)), 0, Nil{}),
        Equal.cong(Maybe<&2, List<&2, De.Raw>>, Maybe<&2, List<&2, De.Raw>>, m => De.Raw.con(Some{Sx.Opc.Nop{}}, Nil{}, m), Rw.Raws.after(List.reverse(&2, U32, Rw.Out.ws(o))), Some{rs},
          (%e : {Rw.Raws.after(List.reverse(&2, U32, Rw.Out.ws(o))) == Some{_} : Maybe<&2, List<&2, De.Raw>>}; p(Nil{})(Nil{})({==}))))

# The instructions to the function
# --------------------------------

def start.block(+k: Nat, +m: Nat, +l: U32, +ids: Sh.Ids, +bc: List<&2, Sx.Ins>) ->
  {K.rev(Sx.Ins, K.rev(Sx.Ins, Tt.Vars.clear(m, Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), Nil{}), K.rev(Sx.Ins, Tt.Vars.make(k, Sh.Ids.var(ids, 0), Nil{}), Nil{})), bc) == Tt.Vars.make(k, Sh.Ids.var(ids, 0), Tt.Vars.clear(m, Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), bc)) : List<&2, Sx.Ins>}:
  +vm = Tt.Vars.make(k, Sh.Ids.var(ids, 0), Nil{})
  +vc = Tt.Vars.clear(m, Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), Nil{})
  +cl = Tt.Vars.clear(m, Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), bc)
  Equal.trans(List<&2, Sx.Ins>, K.rev(Sx.Ins, K.rev(Sx.Ins, vc, K.rev(Sx.Ins, vm, Nil{})), bc), K.rev(Sx.Ins, K.rev(Sx.Ins, vm, Nil{}), K.app(Sx.Ins, vc, bc)), Tt.Vars.make(k, Sh.Ids.var(ids, 0), cl),
    K.rev.rev(Sx.Ins, vc, K.rev(Sx.Ins, vm, Nil{}), bc),
    Equal.trans(List<&2, Sx.Ins>, K.rev(Sx.Ins, K.rev(Sx.Ins, vm, Nil{}), K.app(Sx.Ins, vc, bc)), K.app(Sx.Ins, vm, K.app(Sx.Ins, vc, bc)), Tt.Vars.make(k, Sh.Ids.var(ids, 0), cl),
      K.rev.rev(Sx.Ins, vm, Nil{}, K.app(Sx.Ins, vc, bc)),
      Equal.trans(List<&2, Sx.Ins>, K.app(Sx.Ins, vm, K.app(Sx.Ins, vc, bc)), K.app(Sx.Ins, vm, cl), Tt.Vars.make(k, Sh.Ids.var(ids, 0), cl),
        Equal.cong(List<&2, Sx.Ins>, List<&2, Sx.Ins>, xs => K.app(Sx.Ins, vm, xs), K.app(Sx.Ins, vc, bc), cl, Equal.sym(List<&2, Sx.Ins>, cl, K.app(Sx.Ins, vc, bc), Td.vars.clear.app(m, Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), bc))),
        Equal.sym(List<&2, Sx.Ins>, Tt.Vars.make(k, Sh.Ids.var(ids, 0), cl), K.app(Sx.Ins, vm, cl), Td.vars.make.app(k, Sh.Ids.var(ids, 0), cl)))))

# the code of the first block before that of the shader, the last instruction first
def Before(+k: Nat, +m: Nat, +n: U32, +ids: Sh.Ids, +g: U32, +l: U32) -> List<&2, Sx.Ins>:
  K.rev(Sx.Ins, Head(n, ids, g, l, Nil{}), K.rev(Sx.Ins, Tt.Vars.clear(m, Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), Nil{}), K.rev(Sx.Ins, Tt.Vars.make(k, Sh.Ids.var(ids, 0), Nil{}), Nil{})))

def first.block(+k: Nat, +m: Nat, +n: U32, +ids: Sh.Ids, +g: U32, +l: U32, t: Tt.Tail) -> {Td.Block.with(l, Before(k, m, n, ids, g, l), t) == First(k, m, n, ids, g, l, t) : Sx.Block}:
  match t:
    case Tt.Tail{+code, +mg, +end}:
      Equal.cong(List<&2, Sx.Ins>, Sx.Block, xs => Sx.Block{l, Nil{}, xs, mg, end}, K.rev(Sx.Ins, K.rev(Sx.Ins, Tt.Vars.clear(m, Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), Nil{}), K.rev(Sx.Ins, Tt.Vars.make(k, Sh.Ids.var(ids, 0), Nil{}), Nil{})), Head(n, ids, g, l, code)),
        Tt.Vars.make(k, Sh.Ids.var(ids, 0), Tt.Vars.clear(m, Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), Head(n, ids, g, l, code))), start.block(k, m, l, ids, Head(n, ids, g, l, code)))

def funs.start(+k: Nat, +m: Nat, +n: U32, +ids: Sh.Ids, +g: U32, +l: U32, +rest: List<&2, De.Raw>, +e: De.Env, +te: Td.TypesOk(e)) ->
  {De.Funs.go(Start.raws(k, m, n, ids, g, l, rest), Some{De.Funs{De.Open.none{}, Nil{}}}, e) == De.Funs.go(rest, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, Before(k, m, n, ids, g, l), Sx.Merge.none{}}, Nil{}}}, e) : Maybe<&2, List<&2, Sx.Fun>>}:
  +i = U32.inc(l)
  +j = U32.inc(i)
  +x = U32.inc(j)
  +p1 = Sh.Ids.var(ids, U32.inc(n))
  +p2 = Sh.Ids.var(ids, n)
  +s5 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Store{}, [p2, x]}, rest}
  +s4 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.CompositeExtract{}, [3, x, j, 0]}, s5}
  +s3 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Load{}, [4, j, g]}, s4}
  +s2 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Store{}, [p1, i]}, s3}
  +s1 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.ArrayLength{}, [3, i, 14, 0]}, s2}
  +cl = Rw.Clear.raws(m, Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), s1)
  +vr = Rw.Vars.raws(k, Sh.Ids.var(ids, 0), cl)
  +cv = K.rev(Sx.Ins, Tt.Vars.make(k, Sh.Ids.var(ids, 0), Nil{}), Nil{})
  +c0 = K.rev(Sx.Ins, Tt.Vars.clear(m, Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), Nil{}), cv)
  +i1 : Sx.Ins = Sx.Ins.length{i, Tt.Ty.word(), 14, 0}
  +i2 : Sx.Ins = Sx.Ins.store{p1, i, False{}}
  +i3 : Sx.Ins = Sx.Ins.load{j, Tt.Ty.three(), g, False{}}
  +i4 : Sx.Ins = Sx.Ins.pure{x, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [j], [0]}
  +i5 : Sx.Ins = Sx.Ins.store{p2, x, False{}}
  +c1 : List<&2, Sx.Ins> = Con{i1, c0}
  +c2 : List<&2, Sx.Ins> = Con{i2, c1}
  +c3 : List<&2, Sx.Ins> = Con{i3, c2}
  +c4 : List<&2, Sx.Ins> = Con{i4, c3}
  +c5 : List<&2, Sx.Ins> = Con{i5, c4}
  +lab : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Label{}, [l]}, vr}
  +end = De.Funs.go(rest, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, c5, Sx.Merge.none{}}, Nil{}}}, e)
  +a1 : {De.Line.of(Sx.Opc.ArrayLength{}, [3, i, 14, 0], e) == Some{De.Line.code{i1}} : Maybe<&2, De.Line>} =
    (%Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e, 3), Some{Tt.Ty.word()}, Td.types.t3(e, te)) :
      {Maybe.bind(&2, Sx.Ty, De.Line, _, t => De.Line.result(Sx.Opc.ArrayLength{}, [14, 0], i, t, e)) == Some{De.Line.code{i1}} : Maybe<&2, De.Line>}; {==})
  +a3 : {De.Line.of(Sx.Opc.Load{}, [4, j, g], e) == Some{De.Line.code{i3}} : Maybe<&2, De.Line>} =
    (%Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e, 4), Some{Tt.Ty.three()}, Td.types.t4(e, te)) :
      {Maybe.bind(&2, Sx.Ty, De.Line, _, t => De.Line.result(Sx.Opc.Load{}, [g], j, t, e)) == Some{De.Line.code{i3}} : Maybe<&2, De.Line>}; {==})
  +a4 : {De.Line.of(Sx.Opc.CompositeExtract{}, [3, x, j, 0], e) == Some{De.Line.code{i4}} : Maybe<&2, De.Line>} =
    (%Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e, 3), Some{Tt.Ty.word()}, Td.types.t3(e, te)) :
      {Maybe.bind(&2, Sx.Ty, De.Line, _, t => De.Line.result(Sx.Opc.CompositeExtract{}, [j, 0], x, t, e)) == Some{De.Line.code{i4}} : Maybe<&2, De.Line>}; {==})
  +begin : {De.Funs.go(Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]}, lab}, Some{De.Funs{De.Open.none{}, Nil{}}}, e) == De.Funs.go(vr, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, Nil{}, Sx.Merge.none{}}, Nil{}}}, e) : Maybe<&2, List<&2, Sx.Fun>>} =
    (%Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e, 11), Some{Tt.Ty.main()}, Td.types.t11(e, te)) :
      {De.Funs.go(lab, Maybe.bind(&2, De.Line, De.Funs, Maybe.map(&2, Sx.Ty, De.Line, y => De.Line.start{13, y}, _), ln => De.Funs.step(De.Funs{De.Open.none{}, Nil{}}, ln)), e) ==
       De.Funs.go(vr, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, Nil{}, Sx.Merge.none{}}, Nil{}}}, e) : Maybe<&2, List<&2, Sx.Fun>>};
     {==})
  Equal.trans(Maybe<&2, List<&2, Sx.Fun>>, De.Funs.go(Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]}, lab}, Some{De.Funs{De.Open.none{}, Nil{}}}, e), De.Funs.go(vr, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, Nil{}, Sx.Merge.none{}}, Nil{}}}, e), end,
    begin,
    Equal.trans(Maybe<&2, List<&2, Sx.Fun>>, De.Funs.go(vr, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, Nil{}, Sx.Merge.none{}}, Nil{}}}, e), De.Funs.go(cl, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, cv, Sx.Merge.none{}}, Nil{}}}, e), end,
      Td.funs.vars(k, Sh.Ids.var(ids, 0), cl, 13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, Nil{}, e, te),
      Equal.trans(Maybe<&2, List<&2, Sx.Fun>>, De.Funs.go(cl, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, cv, Sx.Merge.none{}}, Nil{}}}, e), De.Funs.go(s1, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, c0, Sx.Merge.none{}}, Nil{}}}, e), end,
        Td.funs.clear(m, Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), s1, 13, Tt.Ty.main(), Nil{}, Nil{}, l, cv, Nil{}, e),
        Equal.trans(Maybe<&2, List<&2, Sx.Fun>>, De.Funs.go(s1, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, c0, Sx.Merge.none{}}, Nil{}}}, e), De.Funs.go(s2, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, c1, Sx.Merge.none{}}, Nil{}}}, e), end,
          Td.funs.go.code(Sx.Opc.ArrayLength{}, [3, i, 14, 0], s2, 13, Tt.Ty.main(), Nil{}, Nil{}, l, c0, Nil{}, e, i1, {==}, a1),
          Equal.trans(Maybe<&2, List<&2, Sx.Fun>>, De.Funs.go(s2, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, c1, Sx.Merge.none{}}, Nil{}}}, e), De.Funs.go(s3, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, c2, Sx.Merge.none{}}, Nil{}}}, e), end,
            Td.funs.go.code(Sx.Opc.Store{}, [p1, i], s3, 13, Tt.Ty.main(), Nil{}, Nil{}, l, c1, Nil{}, e, i2, {==}, {==}),
            Equal.trans(Maybe<&2, List<&2, Sx.Fun>>, De.Funs.go(s3, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, c2, Sx.Merge.none{}}, Nil{}}}, e), De.Funs.go(s4, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, c3, Sx.Merge.none{}}, Nil{}}}, e), end,
              Td.funs.go.code(Sx.Opc.Load{}, [4, j, g], s4, 13, Tt.Ty.main(), Nil{}, Nil{}, l, c2, Nil{}, e, i3, {==}, a3),
              Equal.trans(Maybe<&2, List<&2, Sx.Fun>>, De.Funs.go(s4, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, c3, Sx.Merge.none{}}, Nil{}}}, e), De.Funs.go(s5, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, c4, Sx.Merge.none{}}, Nil{}}}, e), end,
                Td.funs.go.code(Sx.Opc.CompositeExtract{}, [3, x, j, 0], s5, 13, Tt.Ty.main(), Nil{}, Nil{}, l, c3, Nil{}, e, i4, {==}, a4),
                Td.funs.go.code(Sx.Opc.Store{}, [p2, x], rest, 13, Tt.Ty.main(), Nil{}, Nil{}, l, c4, Nil{}, e, i5, {==}, {==}))))))))

def funs.main(+n: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ids: Sh.Ids, +g: U32, +l: U32, +e: De.Env, +te: Td.TypesOk(e),
  +sa: {Td.StructOk(a, False{}) == True{} : Bool}, +sb: {Td.StructOk(b, False{}) == True{} : Bool}, +sc: {Td.StructOk(c, False{}) == True{} : Bool}) ->
  {De.Funs.go(Main.raws(n, a, t, b, c, ids, g, l), Some{De.Funs{De.Open.none{}, Nil{}}}, e) == Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, Blocks(n, a, t, b, c, ids, g, l)}]} : Maybe<&2, List<&2, Sx.Fun>>}:
  +k = U32.to_nat(U32.add(n, 2))
  +m = U32.to_nat(n)
  +na = U32.inc(Last(l))
  +h = Tt.Code.next(a, na)
  +body = Tt.Code.body(a, ids, na, Tt.Tail.goto(h))
  +loop = Td.Loop.body.raws(h, t, b, c, ids, Nil{})
  +ra = Rw.Code.raws(a, ids, na, 0, 0, Con{De.Raw{Sx.Opc.Branch{}, [h]}, loop})
  +cc = Before(k, m, n, ids, g, l)
  +b0 = Td.Block.with(l, cc, body)
  +b1 = First(k, m, n, ids, g, l, body)
  +more = Tt.Code.blocks(a, ids, na, 0, 0, Tt.Tail.goto(h), Nil{})
  +as : List<&2, Sx.Block> = Con{b1, more}
  +bs = K.rev(Sx.Block, as, Nil{})
  +ls = Td.Loop.blocks(h, t, b, c, ids)
  +all = Blocks(n, a, t, b, c, ids, g, l)
  +end : Maybe<&2, List<&2, Sx.Fun>> = Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, all}]}
  +same : {K.rev(Sx.Block, K.rev(Sx.Block, ls, bs), Nil{}) == all : List<&2, Sx.Block>} =
    Equal.trans(List<&2, Sx.Block>, K.rev(Sx.Block, K.rev(Sx.Block, ls, bs), Nil{}), K.rev(Sx.Block, bs, K.app(Sx.Block, ls, Nil{})), all, K.rev.rev(Sx.Block, ls, bs, Nil{}),
      Equal.trans(List<&2, Sx.Block>, K.rev(Sx.Block, bs, K.app(Sx.Block, ls, Nil{})), K.rev(Sx.Block, bs, ls), all,
        Equal.cong(List<&2, Sx.Block>, List<&2, Sx.Block>, xs => K.rev(Sx.Block, bs, xs), K.app(Sx.Block, ls, Nil{}), ls, K.app.nil(Sx.Block, ls)),
        Equal.trans(List<&2, Sx.Block>, K.rev(Sx.Block, K.rev(Sx.Block, as, Nil{}), ls), K.app(Sx.Block, as, ls), all, K.rev.rev(Sx.Block, as, Nil{}, ls),
          Equal.cong(List<&2, Sx.Block>, List<&2, Sx.Block>, xs => Con{b1, xs}, K.app(Sx.Block, more, ls), Tt.Code.blocks(a, ids, na, 0, 0, Tt.Tail.goto(h), ls),
            Equal.sym(List<&2, Sx.Block>, Tt.Code.blocks(a, ids, na, 0, 0, Tt.Tail.goto(h), ls), K.app(Sx.Block, more, ls), Td.code.blocks.app(a, ids, na, 0, 0, Tt.Tail.goto(h), ls))))))
  Equal.trans(Maybe<&2, List<&2, Sx.Fun>>, De.Funs.go(Main.raws(n, a, t, b, c, ids, g, l), Some{De.Funs{De.Open.none{}, Nil{}}}, e), De.Funs.go(ra, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, cc, Sx.Merge.none{}}, Nil{}}}, e), end,
    funs.start(k, m, n, ids, g, l, ra, e, te),
    Equal.trans(Maybe<&2, List<&2, Sx.Fun>>, De.Funs.go(ra, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, cc, Sx.Merge.none{}}, Nil{}}}, e), De.Funs.go(loop, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, K.rev(Sx.Block, Con{b0, more}, Nil{})}, Nil{}}}, e), end,
      Td.funs.code(a, False{}, ids, na, 0, 0, Sx.Opc.Branch{}, [h], Sx.Term.branch{h}, loop, 13, Tt.Ty.main(), Nil{}, Nil{}, l, cc, Nil{}, e, te, {==}, {==}, sa),
      Equal.trans(Maybe<&2, List<&2, Sx.Fun>>, De.Funs.go(loop, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, K.rev(Sx.Block, Con{b0, more}, Nil{})}, Nil{}}}, e), De.Funs.go(loop, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs}, Nil{}}}, e), end,
        Equal.cong(Sx.Block, Maybe<&2, List<&2, Sx.Fun>>, y => De.Funs.go(loop, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, K.rev(Sx.Block, Con{y, more}, Nil{})}, Nil{}}}, e), b0, b1, first.block(k, m, n, ids, g, l, body)),
        Equal.trans(Maybe<&2, List<&2, Sx.Fun>>, De.Funs.go(loop, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs}, Nil{}}}, e), Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, K.rev(Sx.Block, K.rev(Sx.Block, ls, bs), Nil{})}]}, end,
          Td.funs.loop(h, t, b, c, ids, bs, e, te, sb, sc),
          Equal.cong(List<&2, Sx.Block>, Maybe<&2, List<&2, Sx.Fun>>, xs => Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, xs}]}, K.rev(Sx.Block, K.rev(Sx.Block, ls, bs), Nil{}), all, same)))))

# The head to the module
# ----------------------

# the environment after the head, for the constants cs and the variables gs
def Env.of(+e: De.Env, cs: Tr.Tree<Sx.Const>, gs: List<&2, Sx.Global>) -> De.Env:
  Rw.Env.with_globals(Rw.Env.with_consts(e, cs), gs)

def env.types(e: De.Env, +cs: Tr.Tree<Sx.Const>, +gs: List<&2, Sx.Global>, te: Td.TypesOk(e)) -> Td.TypesOk(Env.of(e, cs, gs)):
  match e te:
    case De.Env{_, _, _, _, _, _, _} h:
      h

def module.of(e: De.Env, +cs: Tr.Tree<Sx.Const>, +gs: List<&2, Sx.Global>, +words: Nat, +rs: List<&2, De.Raw>, +fs: List<&2, Sx.Fun>, +h: Entry(e),
  +hf: {De.Funs.go(rs, Some{De.Funs{De.Open.none{}, Nil{}}}, Env.of(e, cs, gs)) == Some{fs} : Maybe<&2, List<&2, Sx.Fun>>}) ->
  {De.Head.module(De.Head{Env.of(e, cs, gs), Nil{}, rs}, words, [1852399981, 0]) == Some{Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, cs, gs, fs}} : Maybe<&2, Sx.Module>}:
  match e h hf:
    case De.Env{+v, +ds, +ts, +cs0, +gs0, +es, +ms} Tuple{h1, Tuple{h2, h3}} hg:
      +e1 : De.Env = De.Env{v, ds, ts, cs, gs, es, ms}
      -size : Maybe<&2, U32> -> Maybe<&2, Sx.Three> = f => Maybe.or(&2, Sx.Three, None{}, Maybe.bind(&2, U32, Sx.Three, f, g => Maybe.bind(&2, List<&2, U32>, Sx.Three, De.Modes.find(ms, g, 17), xs => De.Three.of(xs))))
      +end : Maybe<&2, Sx.Module> = Some{Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, cs, gs, fs}}
      %Equal.sym(Maybe<&2, List<&2, Sx.Fun>>, De.Funs.go(rs, Some{De.Funs{De.Open.none{}, Nil{}}}, e1), Some{fs}, hg) :
        {De.Module.of(words, e1, De.Entries.find(es, [1852399981, 0]), size(De.Entries.find(es, [1852399981, 0])), _) == end : Maybe<&2, Sx.Module>}
      %Equal.sym(Maybe<&2, U32>, De.Entries.find(es, [1852399981, 0]), Some{13}, h1) : {De.Module.of(words, e1, _, size(_), Some{fs}) == end : Maybe<&2, Sx.Module>}
      %Equal.sym(Maybe<&2, List<&2, U32>>, De.Modes.find(ms, 13, 17), Some{[1, 1, 1]}, h2) :
        {De.Module.of(words, e1, Some{13}, Maybe.bind(&2, List<&2, U32>, Sx.Three, _, xs => De.Three.of(xs)), Some{fs}) == end : Maybe<&2, Sx.Module>}
      Equal.cong(Bool, Maybe<&2, Sx.Module>, y => Some{Sx.Module{words, 13, Sx.Three{1, 1, 1}, y, cs, gs, fs}},
        De.Modes.has_32(ms, 13, 4459) && De.Modes.has_32(ms, 13, 4461) && De.Modes.has_32(ms, 13, 4462), False{}, h3)

def head.go(+n: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ks: List<&2, U32>, +id: U32, +fits: {N.fits(32n, Nat.add(18n, K.len(U32, ks))) == True{} : Bool},
  reads: Reads(id), adds: Adds(id), +te: Td.TypesOk(Front(id)), +ec: {De.Env.consts(Front(id)) == Tr.Tree.none{} : Tr.Tree<Sx.Const>}) ->
  {De.Head.go(Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, All.raws(n, a, t, b, c, ks, id)}, Some{De.Env.new()}, Nil{}) ==
   Some{De.Head{Env.of(Front(id), Tt.Consts.of(ks, 18, Tr.Tree.none{}), Inputs(id)), Nil{}, Main.raws(n, a, t, b, c, Tt.Ids.of(ks), id, U32.inc(id))}} : Maybe<&2, De.Head>}:
  +mr = Main.raws(n, a, t, b, c, Tt.Ids.of(ks), id, U32.inc(id))
  +cs = Tt.Consts.of(ks, 18, Tr.Tree.none{})
  +r2 = Inputs.raws(id, mr)
  +r1 = Rw.Consts.raws(ks, 18, r2)
  +end : Maybe<&2, De.Head> = Some{De.Head{Env.of(Front(id), cs, Inputs(id)), Nil{}, mr}}
  Equal.trans(Maybe<&2, De.Head>, De.Head.go(Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, Front.raws(id, r1)}, Some{De.Env.new()}, Nil{}), De.Head.go(r1, Some{Front(id)}, Nil{}), end, reads(r1),
    Equal.trans(Maybe<&2, De.Head>, De.Head.go(r1, Some{Front(id)}, Nil{}), De.Head.go(r2, Some{Rw.Env.with_consts(Front(id), cs)}, Nil{}), end,
      (%Rw.u32.eighteen() : {De.Head.go(Rw.Consts.raws(ks, _, r2), Some{Front(id)}, Nil{}) == De.Head.go(r2, Some{Rw.Env.with_consts(Front(id), Tt.Consts.of(ks, _, Tr.Tree.none{}))}, Nil{}) : Maybe<&2, De.Head>};
       Rw.head.go.consts(ks, 18n, Front(id), Tr.Tree.none{}, Nil{}, r2, fits, ec, Td.types.t3(Front(id), te), Rw.free.none(Sx.Const, K.len(U32, ks), 18n))),
      adds(cs)(mr)))

# LAW: ks: the constants. id: the variable with the number of groups
def tree(+n: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ks: List<&2, U32>, +id: U32,
  +ei: {U32.add(U32.add(U32.add(18, U32.from_nat(List.length(&2, U32, ks))), n), 2) == id : U32}, +fits: {N.fits(32n, Nat.add(18n, K.len(U32, ks))) == True{} : Bool},
  +sa: {Td.StructOk(a, False{}) == True{} : Bool}, +sb: {Td.StructOk(b, False{}) == True{} : Bool}, +sc: {Td.StructOk(c, False{}) == True{} : Bool},
  +wa: {Rw.SwOk(a) == True{} : Bool}, +wb: {Rw.SwOk(b) == True{} : Bool}, +wc: {Rw.SwOk(c) == True{} : Bool},
  reads: Reads(id), adds: Adds(id), +facts: Facts(id)) ->
  {De.Module.decode(Sh.Dispatch.put(n, a, t, b, c, ks), [1852399981, 0]) == Some{Module(List.length(&2, U32, Sh.Dispatch.put(n, a, t, b, c, ks)), n, a, t, b, c, ks, id)} : Maybe<&2, Sx.Module>}:
  match facts:
    case Tuple{+te, Tuple{+ec, +en}}:
      +ids = Tt.Ids.of(ks)
      +l = U32.inc(id)
      +o = Made(n, a, t, b, c, ks, id)
      +rest = List.reverse(&2, U32, Rw.Out.ws(o))
      +ws : List<&2, U32> = Con{119734787, Con{66816, Con{0, Con{Rw.Out.n(o), Con{0, rest}}}}}
      +cs = Tt.Consts.of(ks, 18, Tr.Tree.none{})
      +mr = Main.raws(n, a, t, b, c, ids, id, l)
      +f : Sx.Fun = Sx.Fun{13, Tt.Ty.main(), Nil{}, Blocks(n, a, t, b, c, ids, id, l)}
      +words = List.length(&2, U32, ws)
      +out : Maybe<&2, Sx.Module> = Some{Module(words, n, a, t, b, c, ks, id)}
      +e1 : {Sh.Dispatch.put(n, a, t, b, c, ks) == ws : List<&2, U32>} =
        Equal.trans(List<&2, U32>, Sh.Dispatch.put(n, a, t, b, c, ks), Sh.Out.words(o), ws,
          (%ei : {Sh.Dispatch.put(n, a, t, b, c, ks) == Sh.Out.words(Made(n, a, t, b, c, ks, _)) : List<&2, U32>}; {==}), Td.out.words.eq(o))
      %Equal.sym(List<&2, U32>, Sh.Dispatch.put(n, a, t, b, c, ks), ws, e1) :
        {De.Module.decode(_, [1852399981, 0]) == Some{Module(List.length(&2, U32, _), n, a, t, b, c, ks, id)} : Maybe<&2, Sx.Module>}
      hr = raws(o, Tt.Code.next(c, Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(Tt.Code.next(a, U32.inc(Last(l))), 4))))),
        r => Front.raws(id, Rw.Consts.raws(ks, 18, Inputs.raws(id, Start.raws(U32.to_nat(U32.add(n, 2)), U32.to_nat(n), n, ids, id, l,
          Rw.Code.raws(a, ids, U32.inc(Last(l)), 0, 0, Rw.Loop.raws(Tt.Code.next(a, U32.inc(Last(l))), t, b, c, ids, r)))))), All.raws(n, a, t, b, c, ks, id), {==}, made.ok(n, a, t, b, c, ks, id, wa, wb, wc))
      Equal.trans(Maybe<&2, Sx.Module>, De.Module.decode(ws, [1852399981, 0]),
        Maybe.bind(&2, List<&2, De.Raw>, Sx.Module, De.Module.raws(rest), rs => Maybe.bind(&2, De.Head, Sx.Module, De.Head.go(rs, Some{De.Env.new()}, Nil{}), h => De.Head.module(h, words, [1852399981, 0]))), out,
        Td.decode.header(Rw.Out.n(o), rest, [1852399981, 0]),
        Td.decode.bind.raws(words, De.Module.raws(rest), Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, All.raws(n, a, t, b, c, ks, id)}, De.Head{Env.of(Front(id), cs, Inputs(id)), Nil{}, mr}, out, hr,
          head.go(n, a, t, b, c, ks, id, fits, reads, adds, te, ec),
          module.of(Front(id), cs, Inputs(id), words, mr, [f], en, funs.main(n, a, t, b, c, ids, id, l, Env.of(Front(id), cs, Inputs(id)), env.types(Front(id), cs, Inputs(id), te), sa, sb, sc))))

# The words of a whole shader
def words.of(+s: Sh.Shader, +n: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ks: List<&2, U32>, +es: {s == Sh.Shader{n, a, t, b, c} : Sh.Shader}, +ek: {Tt.Shader.ks(s) == ks : List<&2, U32>}) ->
  {Sh.Dispatch.words(s) == Sh.Dispatch.put(n, a, t, b, c, ks) : List<&2, U32>}:
  %ek : {Sh.Dispatch.words(s) == Sh.Dispatch.put(n, a, t, b, c, _) : List<&2, U32>}
  %Equal.sym(Sh.Shader, s, Sh.Shader{n, a, t, b, c}, es) : {Sh.Dispatch.words(_) == Sh.Dispatch.put(n, a, t, b, c, Tt.Shader.ks(_)) : List<&2, U32>}
  {==}

# LAW: as tree, for the words of the shader s
def shader(+s: Sh.Shader, +n: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ks: List<&2, U32>, +id: U32, +es: {s == Sh.Shader{n, a, t, b, c} : Sh.Shader}, +ek: {Tt.Shader.ks(s) == ks : List<&2, U32>},
  +ei: {U32.add(U32.add(U32.add(18, U32.from_nat(List.length(&2, U32, ks))), n), 2) == id : U32}, +fits: {N.fits(32n, Nat.add(18n, K.len(U32, ks))) == True{} : Bool},
  +sa: {Td.StructOk(a, False{}) == True{} : Bool}, +sb: {Td.StructOk(b, False{}) == True{} : Bool}, +sc: {Td.StructOk(c, False{}) == True{} : Bool},
  +wa: {Rw.SwOk(a) == True{} : Bool}, +wb: {Rw.SwOk(b) == True{} : Bool}, +wc: {Rw.SwOk(c) == True{} : Bool},
  reads: Reads(id), adds: Adds(id), +facts: Facts(id)) ->
  {De.Module.decode(Sh.Dispatch.words(s), [1852399981, 0]) == Some{Module(List.length(&2, U32, Sh.Dispatch.words(s)), n, a, t, b, c, ks, id)} : Maybe<&2, Sx.Module>}:
  %Equal.sym(List<&2, U32>, Sh.Dispatch.words(s), Sh.Dispatch.put(n, a, t, b, c, ks), words.of(s, n, a, t, b, c, ks, es, ek)) :
    {De.Module.decode(_, [1852399981, 0]) == Some{Module(List.length(&2, U32, _), n, a, t, b, c, ks, id)} : Maybe<&2, Sx.Module>}
  tree(n, a, t, b, c, ks, id, ei, fits, sa, sb, sc, wa, wb, wc, reads, adds, facts)

# the premises on the head hold for each id that is computed, such as this one
def reads.one() -> Reads(270):
  +rest => {==}

def adds.one() -> Adds(270):
  +cs => +rest => {==}

def facts.one() -> Facts(270):
  (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), ({==}, ({==}, ({==}, {==}))))
