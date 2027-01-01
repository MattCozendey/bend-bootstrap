# lanes: the way back from a state that is written down
# =====================================================
#
# Goes.law of lanes_home_goes.bend: all that it asks holds for these buffers. The host refused memory, the checkpoint is a call of one word below the word 263232, and the lane goes back to it. The program is that of lanes_real_offer.bend with
# the layout of ../../tuning.bend; its memory has 33 pages. A frame has 4 words of 64 bits.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Code/impl.bend as Cd
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as Fe
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_home.bend as Hm
import ../../Link/proofs/block.bend as Bl
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/group.bend as G
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/group.bend as Sl
import ../../Model/shared/shared/tree.bend as Tr
import ../../Link/proofs/decode.bend as De
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../tuning.bend as Tu
import ./lanes_real_offer.bend as Ro
import ./lanes_jumps_real.bend as Jr
import ./lanes_shown.bend as Sn
import ./lanes_sees.bend as Se
import ./lanes_watch.bend as Wa
import ./lanes_home_proof.bend as Hp2
import ./lanes_loads.bend as Lo
import ./lanes_loads_proof.bend as Lp
import ./lanes_make_real.bend as Mr
import ./lanes_ground.bend as Eg2
import ../../../../Shared/proofs/double.bend as Dou
import ./lanes_boots_act.bend as Boa
import ../../Machine/proofs/lets.bend as Le
import ../../Shader/proofs/shader.bend as Sr
import ../../../../Shared/proofs/lin.bend as Lin
import ./lanes_ground.bend as Egr
import ./lanes_home_kept.bend as Hk
import ./lanes_home_memory.bend as Me2
import ./lanes_home_goes.bend as Go
import ./lanes_home_goes_proof.bend as Gp
import ./lanes_home_turn.bend as H2
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as As
import ./lanes_clean_code.bend as Cc

import ./lanes_make_places.bend as Mp

def Layout() -> Rt.Layout:
  Tu.layout()

# the numbers with the marks of the program
def Nn() -> Lr.Nums:
  Lw.Marked(Ro.Nums(), Ro.Marks())

def Prog() -> N.Prog:
  N.Prog{Sn.Bs(), Nn(), Layout(), 4n, 8n, Ro.Marks()}

def At(+a: U32) -> Nt.Wd:
  Nt.Wd.adr{U32.to_nat(a)}

def Olds() -> H.Spots():
  [Gc.Spot{U32.to_nat(263168), 2n}]

def Raw() -> Nt.Wd:
  Nt.Wd.raw{Nil{}}

def Cell() -> H.Mem():
  [Ro.Done(), Ro.Bottom()]

# the bottom frame, and the cell of the call at the word 263168
def Mem() -> H.Mem():
  Con{Raw(), Con{Raw(), Con{Ro.Done(), Con{Nt.Wd.none{}, Me2.Raws(U32.to_nat(263164), Cell())}}}}

def Here() -> Ss.Here:
  Ss.Here{Mem(), Gc.Regs{U32.to_nat(1024), U32.to_nat(263104), At(263168), At(263232), U32.to_nat(263170), U32.to_nat(263232), U32.to_nat(270336), Nt.Wd.num{0n}}, Hp.Eng{33n, 100n, Nil{}}, Nil{}, Olds()}

# The buffers
# -----------

def Ins.words(i: Cd.Instr) -> List<&2, U32>:
  match i:
    case Cd.Instr{o, x, y, e, d}:
      De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, 0), Cd.Ref.mode(y, 0), Ma.Op.number(o), e, d, Nil{}), Nn(), Nil{})

def Code.words(xs: List<&2, Cd.Instr>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      List.append(&2, U32, Ins.words(x), Code.words(rest))

def Spots(ws: List<&2, U32>, +i: U32) -> List<&2, Jr.Spot>:
  match ws:
    case Nil{}:
      Nil{}
    case Con{w, rest}:
      Con{Jr.Spot{i, w}, Spots(rest, U32.inc(i))}

# the function 5 has one word. The table of the places is at 600, and the place of the function that loads one word is 299
def Code() -> Mm.Buffer:
  Mm.Buffer{1024, Jr.Words(Con{Jr.Spot{1, 600}, Con{Jr.Spot{4, 8}, Con{Jr.Spot{5, 1}, Con{Jr.Spot{643, 299}, Spots(Code.words(Lo.Code(0n, 0n, 1)), 300)}}}}), Tr.Tree.none{}}

def Two(+a: U32, +w: Nt.Wd) -> List<&2, Jr.Spot>:
  [Jr.Spot{U32.shln(a, 1n), Ro.Lo(w)}, Jr.Spot{U32.add(U32.shln(a, 1n), 1), Ro.Hi(w)}]

def Cells() -> Mm.Buffer:
  Mm.Buffer{1638400, Jr.Words(List.append(&2, Jr.Spot, Two(2, Ro.Done()), List.append(&2, Jr.Spot, Two(3, Nt.Wd.none{}), List.append(&2, Jr.Spot, Two(1023, Nt.Wd.num{0n}), List.append(&2, Jr.Spot, Two(263168, Ro.Done()), Two(263169, Ro.Bottom())))))), Tr.Tree.none{}}

# the pages, the arrays, the frame of the turn, and the links: the epoch 1, the class 3, the checkpoint
def Control() -> Mm.Buffer:
  Mm.Buffer{32832, Jr.Words([Jr.Spot{28, 2162688}, Jr.Spot{32, 33}, Jr.Spot{34, 100}, Jr.Spot{36, 1}, Jr.Spot{38, 1}, Jr.Spot{54, 8192}, Jr.Spot{64, 338}, Jr.Spot{65, 64}, Jr.Spot{U32.add(384, G.At.epoch()), 1}, Jr.Spot{U32.add(384, G.At.class()), 3}, Jr.Spot{U32.add(384, G.At.mode()), 5},
    Jr.Spot{442, 2105352}, Jr.Spot{443, 5}, Jr.Spot{444, 2105344}, Jr.Spot{445, 2105856}, Jr.Spot{446, 2105360}, Jr.Spot{447, 2105856}, Jr.Spot{U32.add(384, G.At.ground()), 2105856}]), Tr.Tree.none{}}

def Bs() -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 3, Code()), 1, Cells()), 2, Mm.Buffer{16384, Tr.Tree.none{}, Tr.Tree.none{}}), 0, Control())

# the variables at the operation of the host, with 3 turns to go
def Vs() -> List<&2, U32>:
  Le.Puts([Le.Known{G.Rel(), 384}, Le.Known{Ma.Two(), 8}, Le.Known{Ma.Code(), 70}, Le.Known{Ma.Left(), 3}], Sr.Zeros(90n))

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def reads(+b: U32, +i: U32, +x: U32, h: Yes(Ro.is.one(Me.Read(Bs(), b, i), x))) -> {Me.Read(Bs(), b, i) == Some{x} : Maybe<&2, U32>}:
  Ro.one(Me.Read(Bs(), b, i), x, h)

def adr(+i: Nat, +a: U32, h: Yes(Ro.is.one(Me.Read(Bs(), 0, Ls.At(i)), U32.shln(a, 3n))), g: Yes(Ro.is.one(Me.Read(Bs(), 0, U32.add(Ls.At(i), 1)), 0)), k: Lr.Is(Nn(), At(a), U32.shln(a, 3n), 0)) -> Ls.Has(Nn(), At(a), Bs(), 0, i):
  (U32.shln(a, 3n), (0, (k, (reads(0, Ls.At(i), U32.shln(a, 3n), h), reads(0, U32.add(Ls.At(i), 1), 0, g)))))

# The words of the checkpoint
# ---------------------------

def at(+n: Nat, +a: Nat) -> {Hp.Mem.words(n, Mem(), Nat.add(U32.to_nat(263168), a)) == Hp.Mem.words(n, Cell(), a) : List<&2, Nt.Wd>}:
  +r0 = {Me2.Raws(U32.to_nat(263164), Cell()) : H.Mem()}
  +a3 = {Con{Nt.Wd.none{}, r0} : H.Mem()}
  +a2 = {Con{Ro.Done(), a3} : H.Mem()}
  +a1 = {Con{Raw(), a2} : H.Mem()}
  +i = {Nat.add(U32.to_nat(263164), a) : Nat}
  Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(n, Mem(), 4n+i), Hp.Mem.words(n, a1, 3n+i), Hp.Mem.words(n, Cell(), a), Me2.drop(n, Raw(), a1, 3n+i),
    Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(n, a1, 3n+i), Hp.Mem.words(n, a2, 2n+i), Hp.Mem.words(n, Cell(), a), Me2.drop(n, Raw(), a2, 2n+i),
      Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(n, a2, 2n+i), Hp.Mem.words(n, a3, 1n+i), Hp.Mem.words(n, Cell(), a), Me2.drop(n, Ro.Done(), a3, 1n+i),
        Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(n, a3, 1n+i), Hp.Mem.words(n, r0, i), Hp.Mem.words(n, Cell(), a), Me2.drop(n, Nt.Wd.none{}, r0, i), Me2.drops(U32.to_nat(263164), n, Cell(), a)))))

# The premises
# ------------

def link(+j: U32, +a: Nat, h: {S.Link(Bs(), 8n, j) == Some{Cd.Low8(a)} : Maybe<&2, U32>}) -> S.Link.is(Bs(), 8n, j, S.Bytes(a)):
  %Mp.low8(a) : {S.Link(Bs(), 8n, j) == Some{_} : Maybe<&2, U32>}
  h

def some() -> {U32.is_eq(S.Bytes(U32.to_nat(263232)), 0) == False{} : Bool}:
  %Mp.low8(U32.to_nat(263232)) : {U32.is_eq(_, 0) == False{} : Bool}
  {==}

def flat() -> As.Flat.is(Raw(), Nil{}, 100n):
  (Unit{}, ((Inl{({==}, {==})}, (Inl{({==}, {==})}, ((0n, ({==}, {==})), ((Inl{{==}}, (Unit{}, {==})), (0n, ({==}, {==})))))), (Inl{({==}, {==})}, ({==}, ({==}, {==})))))

def flat.most() -> As.Flat.is(Raw(), Nil{}, N.Pages.most()):
  (Unit{}, ((Inl{({==}, {==})}, (Inl{({==}, {==})}, ((0n, ({==}, {==})), ((Inl{{==}}, (Unit{}, {==})), (0n, ({==}, {==})))))), (Inl{({==}, {==})}, ({==}, ({==}, {==})))))

def tight() -> Ss.Here.tight(Mr.Fix(), Here()):
  (((({==}, (Inl{({==}, ({==}, ({==}, (({==}, ({==}, ({==}, ({==}, {==})))), {==}))))}, ({==}, ({==}, ({==}, {==}))))), ((Unit{}, Unit{}), {==})), (Nil{}, flat())), {==})

def all() -> Ss.Here.all(Here(), Ss.Call.trees(Mr.C()), [Ro.Bottom()]):
  (Inl{({==}, ({==}, ({==}, ({==}, Inr{Inr{({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))}}))))}, Unit{})

def words.call() -> {[Ro.Bottom()] == Hp.Mem.words(1n, Mem(), U32.to_nat(263169)) : List<&2, Nt.Wd>}:
  Equal.sym(List<&2, Nt.Wd>, Hp.Mem.words(1n, Mem(), U32.to_nat(263169)), [Ro.Bottom()], at(1n, 1n))

def regs() -> N.Check.regs(Layout(), 8n, Here(), Bs(), Mem(), U32.to_nat(263232)):
  ({==}, ({==}, ({==}, ({==}, (link(U32.add(G.At.back(), 2), U32.to_nat(263168), {==}), (link(U32.add(G.At.back(), 3), U32.to_nat(263232), {==}), (link(U32.add(G.At.back(), 4), U32.to_nat(263170), {==}), (link(U32.add(G.At.back(), 5), U32.to_nat(263232), {==}), ({==}, (U32.to_nat(270336), ((reads(0, 28, 2162688, {==}), reads(0, 29, 0, {==})), (({==}, {==}), {==}))))))))))))

def kept() -> Egr.Kept(Mr.Fix(), Nn(), Layout(), 8n, Mem(), Bs(), Mr.C(), U32.to_nat(263232), Here(), U32.to_nat(263169), 5, [Ro.Bottom()]):
  ((link(G.At.ground(), U32.to_nat(263232), {==}), some()), (link(G.At.back(), U32.to_nat(263169), {==}), ({==}, ({==}, (words.call(), (tight(), (all(), (Unit{}, regs()))))))))

def sure() -> Egr.Sure(Layout(), Mem(), U32.to_nat(263232), Here(), U32.to_nat(263169), [Ro.Bottom()]):
  (({==}, ({==}, {==})), ({==}, {==}))

def ends() -> Go.Ends(Here(), U32.to_nat(270336)):
  {==}

def step.blanks(+p: Nat, +j: Nat, h: Lw.Words(Hp.Mem.words(p, Cell(), 3n+j), Nn(), Ro.Marks(), Bs(), 1, Nat.add(U32.to_nat(263170), 1n+j))) -> Lw.Words(Hp.Mem.words(p, Cell(), 3n+j), Nn(), Ro.Marks(), Bs(), 1, 1n+Nat.add(U32.to_nat(263170), j)):
  %K.add.succ(U32.to_nat(263170), j) : Lw.Words(Hp.Mem.words(p, Cell(), 3n+j), Nn(), Ro.Marks(), Bs(), 1, _)
  h

def blanks(k: Nat, +j: Nat, +le: Gc.Le(Nat.add(k, Nat.add(U32.to_nat(263170), j)), Q.times2(13n, 100n))) -> Lw.Words(Hp.Mem.words(k, Cell(), 2n+j), Nn(), Ro.Marks(), Bs(), 1, Nat.add(U32.to_nat(263170), j)):
  match k:
    case 0n:
      Unit{}
    case 1n+(+p):
      +i = {Nat.add(U32.to_nat(263170), j) : Nat}
      (Wa.blank(Nn(), Ro.Marks(), Bs(), 100n, i, {==}, {==}, K.le.trans(1n+i, 1n+Nat.add(p, i), Q.times2(13n, 100n), K.le.right(p, i), le)),
        step.blanks(p, j, blanks(p, 1n+j, (%Equal.sym(Nat, Nat.add(U32.to_nat(263170), 1n+j), 1n+i, K.add.succ(U32.to_nat(263170), j)) : Gc.Le(Nat.add(p, _), Q.times2(13n, 100n)); %Equal.sym(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), K.add.succ(p, i)) : Gc.Le(_, Q.times2(13n, 100n)); le))))

def cells.kept() -> Lw.Words(Hp.Mem.words(64n, Mem(), U32.to_nat(263168)), Nn(), Ro.Marks(), Bs(), 1, U32.to_nat(263168)):
  %Equal.sym(List<&2, Nt.Wd>, Hp.Mem.words(64n, Mem(), U32.to_nat(263168)), Hp.Mem.words(64n, Cell(), 0n), at(64n, 0n)) : Lw.Words(_, Nn(), Ro.Marks(), Bs(), 1, U32.to_nat(263168))
  ((Ro.Lo(Ro.Done()), (Ro.Hi(Ro.Done()), ((Nt.Fn.rt{0n}, (({==}, {==}), ({==}, {==}))), (reads(1, Ls.At(U32.to_nat(263168)), Ro.Lo(Ro.Done()), {==}), reads(1, U32.add(Ls.At(U32.to_nat(263168)), 1), Ro.Hi(Ro.Done()), {==}))))), ((Ro.Lo(Ro.Bottom()), (Ro.Hi(Ro.Bottom()), ((({==}, Unit{}), ({==}, {==})), (reads(1, Ls.At(U32.to_nat(263169)), Ro.Lo(Ro.Bottom()), {==}), reads(1, U32.add(Ls.At(U32.to_nat(263169)), 1), Ro.Hi(Ro.Bottom()), {==}))))), blanks(62n, 0n, {==})))

def cells() -> Go.Cells(Nn(), Ro.Marks(), Layout(), U32.to_nat(263232), Mem(), Raw(), Bs()):
  ((Wa.blank(Nn(), Ro.Marks(), Bs(), 100n, 1n, {==}, {==}, {==}), ((Ro.Lo(Ro.Done()), (Ro.Hi(Ro.Done()), ((Nt.Fn.rt{0n}, (({==}, {==}), ({==}, {==}))), (reads(1, Ls.At(2n), Ro.Lo(Ro.Done()), {==}), reads(1, U32.add(Ls.At(2n), 1), Ro.Hi(Ro.Done()), {==}))))), (Ro.Lo(Nt.Wd.none{}), (Ro.Hi(Nt.Wd.none{}), ((({==}, Unit{}), ({==}, {==})), (reads(1, Ls.At(3n), Ro.Lo(Nt.Wd.none{}), {==}), reads(1, U32.add(Ls.At(3n), 1), Ro.Hi(Nt.Wd.none{}), {==}))))))), cells.kept())

def rest() -> Go.Rest(False{}, Nn(), 100n, Layout(), 4n, 8n, U32.to_nat(263232), U32.to_nat(270336), 33n, Nt.Wd.num{0n}, Raw(), Bs()):
  (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))), ((({==}, {==}), ({==}, {==})), ((adr(14n, 270336, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (100n, ({==}, ({==}, ({==}, ((reads(0, 32, 33, {==}), reads(0, 33, 0, {==})), (reads(0, 34, 100, {==}), reads(0, 35, 0, {==})))))))),
<<<<<<< HEAD
    ((0, (0, ((({==}, Unit{}), ({==}, {==})), (reads(0, 30, 0, {==}), reads(0, 31, 0, {==}))))), (((flat(), flat.most()), ((Unit{}, (1n, ({==}, ({==}, ({==}, ((reads(0, 36, 1, {==}), reads(0, 37, 0, {==})), (reads(0, 38, 1, {==}), reads(0, 39, 0, {==})))))))), Unit{})), (({==}, {==}), (({==}, {==}), ((3, ({==}, {==})),
=======
    ((0, (0, ((({==}, Unit{}), ({==}, {==})), (reads(0, 30, 0, {==}), reads(0, 31, 0, {==}))))), (((flat(), flat.most()), ((Unit{}, (1n, ({==}, ({==}, ({==}, ((reads(0, 36, 1, {==}), reads(0, 37, 0, {==})), (reads(0, 38, 1, {==}), reads(0, 39, 0, {==})))))))), Unit{})), (({==}, {==}), ((({==}, {==}), {==}), ((3, ({==}, {==})),
>>>>>>> claude/lucid-cori-bykx9j
      (((U32.to_nat(32832), ({==}, ({==}, {==}))), reads(3, 4, 8, {==})), (305, (False{}, ({==}, (reads(0, 64, 338, {==}), reads(0, 65, 64, {==}))))))))))))))

def loader() -> Go.Loader(Nn(), 4n, 5, 1, 0n, 299, 300, Bs()):
  (reads(3, 5, 1, {==}), ({==}, (({==}, ({==}, {==})), (({==}, ({==}, ({==}, ({==}, Unit{})))), (Unit{}, (({==}, ({==}, ({==}, ({==}, Unit{})))), (Unit{}, Unit{})))))))

def ready() -> Hk.Ready(False{}, Vs(), Bs(), 8n, 0, 600, 1, 299, 3):
  ((reads(3, 1, 600, {==}), (reads(3, 5, 1, {==}), reads(3, 643, 299, {==}))), (Unit{}, ({==}, ((32832, ({==}, ({==}, {==}))), ({==}, (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))), (reads(0, 0, 0, {==}), (reads(0, 54, 8192, {==}), ({==}, {==})))))))))

def p0() -> {N.Prog.layout(Prog()) == Tu.layout() : Rt.Layout}:
  {==}

def p1() -> {Egr.Fix.layout(Mr.Fix()) == N.Prog.layout(Prog()) : Rt.Layout}:
  {==}

def p2() -> Boa.Fits(N.Prog.two(Prog())):
  {==}

def p3() -> {N.Prog.nums(Prog()) == Lw.Marked(N.Prog.nums(Prog()), Hm.Prog.marks(Prog())) : Lr.Nums}:
  {==}

def p4() -> {N.Prog.two(Prog()) == Nat.double(Hm.Prog.top(Prog())) : Nat}:
  {==}

def p5() -> S.Link.is(Bs(), 8n, G.At.epoch(), 1):
  {==}

def p6() -> {List.length(&2, Nt.Wd, [Ro.Bottom()]) == U32.to_nat(1) : Nat}:
  {==}

# GOES.LAW, there: after the turn and the save the first lane is back, in the epoch 2
def goes() -> Hp.Ex(Mm.Buffers, cs => Hp.Ex(Mm.Buffers, ds => Gc.And(Hk.Runs(False{}, Vs(), Bs(), 8n, 0, 600, 1, 299, 3, cs, ds), N.Root.aside.far(None{}, Prog(), Mr.Fix(), U32.add(1, 1), Mr.C(), U32.to_nat(263232), ds)))):
  Gp.goes()(False{})(Vs())(Bs())(0)(600)(1)(299)(3)(Prog())(Mr.Fix())(Mr.C())(U32.to_nat(263232))(Mem())(U32.to_nat(270336))(33n)(Nt.Wd.num{0n})(Raw())(Here())(U32.to_nat(263169))(5)([Ro.Bottom()])(1)(0n)(300)(1)(p0())(p1())(p2())(p3())(p4())(ready())(p5())(kept())(sure())(p6())(ends())(cells())(rest())(loader())
