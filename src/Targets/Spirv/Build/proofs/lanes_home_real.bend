# lanes: the way back on a state that is written down
# ===================================================
#
# Home.law (lanes_home.bend) and Loads.law (lanes_loads.bend) together: all that they ask holds for these buffers, and the state is N.Root.back. The program has the layout of ../../tuning.bend, its memory has 33 pages of 100, and the call has one
# word, which points to the bottom frame. The machine is after Back.go: at the code for one word, with the address of this word and the function of the call in its first two locals. A frame has 4 words of 64 bits.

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

def Layout() -> Rt.Layout:
  Tu.layout()

def Prog() -> N.Prog:
  N.Prog{Sn.Bs(), Ro.Nums(), Layout(), 4n, 8n, Ro.Marks()}

def At(+a: U32) -> Nt.Wd:
  Nt.Wd.adr{U32.to_nat(a)}

def Olds() -> H.Spots():
  [Gc.Spot{U32.to_nat(263168), 2n}]

def Space() -> S.Space:
  Hm.Space(Layout(), At(263168), At(263232), U32.to_nat(263170), U32.to_nat(263232), U32.to_nat(270336), Nt.Wd.num{0n}, Olds())

# The memory
# ----------
#
# The bottom frame, the two words by which the lane watches frames, and the cell of the call at the word 263168

def Cell() -> H.Mem():
  [Ro.Done(), Ro.Bottom()]

# the way back ends in the mode off
def Kept() -> Nt.Wd:
  Nt.Wd.num{24n}

def Rest() -> H.Mem():
  Con{Nt.Wd.num{0n}, Ro.Raws(958n, Con{Kept(), Ro.Raws(U32.to_nat(262144), Cell())})}

def Mem() -> H.Mem():
  Ro.Raws(2n, Con{Ro.Done(), Con{Nt.Wd.none{}, Ro.Raws(60n, Rest())}})

# The buffers
# -----------

# the words of the code for one word, from pc on
def Pc() -> U32:
  300

def Ins.words(i: Cd.Instr) -> List<&2, U32>:
  match i:
    case Cd.Instr{o, x, y, e, d}:
      De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, 0), Cd.Ref.mode(y, 0), Ma.Op.number(o), e, d, Nil{}), Ro.Nums(), Nil{})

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

def Code() -> Mm.Buffer:
  Mm.Buffer{1024, Jr.Words(Con{Jr.Spot{4, 8}, Con{Jr.Spot{5, 1}, Spots(Code.words(Lo.Code(0n, 0n, 1)), Pc())}}), Tr.Tree.none{}}

def Two(+a: U32, +w: Nt.Wd) -> List<&2, Jr.Spot>:
  [Jr.Spot{U32.shln(a, 1n), Ro.Lo(w)}, Jr.Spot{U32.add(U32.shln(a, 1n), 1), Ro.Hi(w)}]

def Cells() -> Mm.Buffer:
  Mm.Buffer{1638400, Jr.Words(List.append(&2, Jr.Spot, Two(2, Ro.Done()), List.append(&2, Jr.Spot, Two(3, Nt.Wd.none{}), List.append(&2, Jr.Spot, Two(1023, Kept()), List.append(&2, Jr.Spot, Two(263168, Ro.Done()), Two(263169, Ro.Bottom())))))), Tr.Tree.none{}}

# the registers, the machine at pc with the frames 72 and 76, one call deep, the two locals, and the epoch 2
def Control() -> Mm.Buffer:
  Mm.Buffer{512, Jr.Words([Jr.Spot{6, 300}, Jr.Spot{7, 72}, Jr.Spot{8, 76}, Jr.Spot{9, 1}, Jr.Spot{10, 4294967295}, Jr.Spot{16, 8192}, Jr.Spot{18, 2104832}, Jr.Spot{20, 2105344}, Jr.Spot{22, 2105856}, Jr.Spot{24, 2105360}, Jr.Spot{26, 2105856}, Jr.Spot{28, 2162688}, Jr.Spot{32, 33}, Jr.Spot{34, 100}, Jr.Spot{36, 1}, Jr.Spot{38, 1},
    Jr.Spot{40, 8192}, Jr.Spot{42, 2105344}, Jr.Spot{50, 2104832}, Jr.Spot{54, 8192}, Jr.Spot{56, 2105344}, Jr.Spot{64, 338}, Jr.Spot{65, 64}, Jr.Spot{144, 2105352}, Jr.Spot{146, 5}, Jr.Spot{147, 1920}, Jr.Spot{U32.add(384, G.At.epoch()), 2}, Jr.Spot{U32.add(384, G.At.class()), 3}, Jr.Spot{U32.add(384, G.At.mode()), G.Mode.off()}]), Tr.Tree.none{}}

def Bs() -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 3, Code()), 1, Cells()), 2, Mm.Buffer{16384, Tr.Tree.none{}, Tr.Tree.none{}}), 0, Control())

# Reading, by a test
# ------------------

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def reads(+b: U32, +i: U32, +x: U32, h: Yes(Ro.is.one(Me.Read(Bs(), b, i), x))) -> {Me.Read(Bs(), b, i) == Some{x} : Maybe<&2, U32>}:
  Ro.one(Me.Read(Bs(), b, i), x, h)

def adr(+i: Nat, +a: U32, h: Yes(Ro.is.one(Me.Read(Bs(), 0, Ls.At(i)), U32.shln(a, 3n))), g: Yes(Ro.is.one(Me.Read(Bs(), 0, U32.add(Ls.At(i), 1)), 0)), k: Lr.Is(Ro.Nums(), At(a), U32.shln(a, 3n), 0)) -> Ls.Has(Ro.Nums(), At(a), Bs(), 0, i):
  (U32.shln(a, 3n), (0, (k, (reads(0, Ls.At(i), U32.shln(a, 3n), h), reads(0, U32.add(Ls.At(i), 1), 0, g)))))

def zero(+i: Nat, h: Yes(Ro.is.one(Me.Read(Bs(), 0, Ls.At(i)), 0)), g: Yes(Ro.is.one(Me.Read(Bs(), 0, U32.add(Ls.At(i), 1)), 0)), k: Lr.Is(Ro.Nums(), Nt.Wd.num{0n}, 0, 0)) -> Ls.Has(Ro.Nums(), Nt.Wd.num{0n}, Bs(), 0, i):
  (0, (0, (k, (reads(0, Ls.At(i), 0, h), reads(0, U32.add(Ls.At(i), 1), 0, g)))))

# the lane 0 sees these buffers
def same(n: Nat) -> Sc.Words.same(n, Bs(), Bs(), 0):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (Equal.cong(U32, Maybe<&2, U32>, x => Me.Read(Bs(), 0, x), Gr.U(p), U32.add(0, Gr.U(p)), Equal.sym(U32, U32.add(0, Gr.U(p)), Gr.U(p), Gr.zero.l(Gr.U(p)))), same(p))

def view() -> S.View.of(Bs(), 0n, 8n, Bs()):
  (same(512n), ({==}, ({==}, ({==}, {==}))))

# The words of the memory
# -----------------------

def words(+ws: H.Mem(), +i: Nat) -> Data:
  Lw.Words(ws, Ro.Nums(), Ro.Marks(), Bs(), 1, i)

def fill(k: Nat, +i: Nat, +rest: H.Mem(), +le: Gc.Le(Nat.add(k, i), Q.times2(13n, 100n)), h: words(rest, Nat.add(k, i))) -> words(Ro.Raws(k, rest), i):
  match k:
    case 0n:
      h
    case 1n++p:
      (Wa.blank(Ro.Nums(), Ro.Marks(), Bs(), 100n, i, {==}, {==}, K.le.trans(1n+i, 1n+Nat.add(p, i), Q.times2(13n, 100n), K.le.right(p, i), le)),
        fill(p, 1n+i, rest, Wa.up(z => Gc.Le(z, Q.times2(13n, 100n)), p, i, le), Wa.up(z => words(rest, z), p, i, h)))

def words.cell() -> words(Cell(), U32.to_nat(263168)):
  ((Ro.Lo(Ro.Done()), (Ro.Hi(Ro.Done()), ((Nt.Fn.rt{0n}, (({==}, {==}), ({==}, {==}))), (reads(1, Ls.At(U32.to_nat(263168)), Ro.Lo(Ro.Done()), {==}), reads(1, U32.add(Ls.At(U32.to_nat(263168)), 1), Ro.Hi(Ro.Done()), {==}))))), ((Ro.Lo(Ro.Bottom()), (Ro.Hi(Ro.Bottom()), ((({==}, Unit{}), ({==}, {==})), (reads(1, Ls.At(U32.to_nat(263169)), Ro.Lo(Ro.Bottom()), {==}), reads(1, U32.add(Ls.At(U32.to_nat(263169)), 1), Ro.Hi(Ro.Bottom()), {==}))))), Unit{}))

def words.rest() -> words(Rest(), 64n):
  ((Ro.Lo(Nt.Wd.num{0n}), (Ro.Hi(Nt.Wd.num{0n}), ((({==}, Unit{}), ({==}, {==})), (reads(1, Ls.At(64n), Ro.Lo(Nt.Wd.num{0n}), {==}), reads(1, U32.add(Ls.At(64n), 1), Ro.Hi(Nt.Wd.num{0n}), {==}))))), fill(958n, 65n, Con{Kept(), Ro.Raws(U32.to_nat(262144), Cell())}, {==}, ((Ro.Lo(Kept()), (Ro.Hi(Kept()), ((({==}, Unit{}), ({==}, {==})), (reads(1, Ls.At(1023n), Ro.Lo(Kept()), {==}), reads(1, U32.add(Ls.At(1023n), 1), Ro.Hi(Kept()), {==}))))), fill(U32.to_nat(262144), 1024n, Cell(), {==}, words.cell()))))

def memory() -> words(Mem(), 0n):
  fill(2n, 0n, Con{Ro.Done(), Con{Nt.Wd.none{}, Ro.Raws(60n, Rest())}}, {==}, ((Ro.Lo(Ro.Done()), (Ro.Hi(Ro.Done()), ((Nt.Fn.rt{0n}, (({==}, {==}), ({==}, {==}))), (reads(1, Ls.At(2n), Ro.Lo(Ro.Done()), {==}), reads(1, U32.add(Ls.At(2n), 1), Ro.Hi(Ro.Done()), {==}))))), ((Ro.Lo(Nt.Wd.none{}), (Ro.Hi(Nt.Wd.none{}), ((({==}, Unit{}), ({==}, {==})), (reads(1, Ls.At(3n), Ro.Lo(Nt.Wd.none{}), {==}), reads(1, U32.add(Ls.At(3n), 1), Ro.Hi(Nt.Wd.none{}), {==}))))), fill(60n, 4n, Rest(), {==}, words.rest()))))

# What the laws ask
# -----------------

def regs() -> S.Space.at(Ro.Nums(), Bs(), Space()):
  ((adr(8n, 1024, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(9n, 263104, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(10n, 263168, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(11n, 263232, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(12n, 263170, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(13n, 263232, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(14n, 270336, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (zero(15n, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), Unit{})))))))),
    (adr(20n, 1024, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(21n, 263168, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (zero(22n, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(25n, 263104, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), adr(27n, 1024, {==}, {==}, (({==}, Unit{}), ({==}, {==}))))))))

def flats() -> Ah.Flats(Mem(), N.Pages.most()):
  (Nil{}, (Unit{}, ((Inl{({==}, {==})}, (Inl{({==}, {==})}, ((0n, ({==}, {==})), ((Inl{{==}}, (Unit{}, {==})), (0n, ({==}, {==})))))), (Inl{({==}, {==})}, ({==}, ({==}, {==}))))))

def flats.lane() -> Ah.Flats(Mem(), 100n):
  (Nil{}, (Unit{}, ((Inl{({==}, {==})}, (Inl{({==}, {==})}, ((0n, ({==}, {==})), ((Inl{{==}}, (Unit{}, {==})), (0n, ({==}, {==})))))), (Inl{({==}, {==})}, ({==}, ({==}, {==}))))))

def arrays() -> S.Arrays.at(0n, Ro.Nums(), Bs(), Mem(), Space()):
  (((Unit{}, (1n, ({==}, ({==}, ({==}, ((reads(0, 36, 1, {==}), reads(0, 37, 0, {==})), (reads(0, 38, 1, {==}), reads(0, 39, 0, {==})))))))), Unit{}), (33n, ({==}, (100n, ({==}, ({==}, ({==}, ((reads(0, 32, 33, {==}), reads(0, 33, 0, {==})), (reads(0, 34, 100, {==}), reads(0, 35, 0, {==}))))))))))

def room() -> Fr.Room(Bs(), 4n):
  ((512n, ({==}, ({==}, {==}))), reads(3, 4, 8, {==}))

def word.call() -> Ls.Words(Lo.Words(Mem(), U32.to_nat(263169), 1), Ro.Nums(), Bs(), 1, U32.to_nat(263169)):
  ((Ro.Lo(Ro.Bottom()), (Ro.Hi(Ro.Bottom()), ((({==}, Unit{}), ({==}, {==})), (reads(1, Ls.At(U32.to_nat(263169)), Ro.Lo(Ro.Bottom()), {==}), reads(1, U32.add(Ls.At(U32.to_nat(263169)), 1), Ro.Hi(Ro.Bottom()), {==}))))), Unit{})

def calm() -> N.Calm(Bs()):
  (reads(0, 0, 0, {==}), (reads(0, 1, 0, {==}), reads(0, 5, 0, {==})))

def high() -> N.Highs.zero(Bs()):
  reads(0, 57, 0, {==})

def old() -> Ls.Has(Ro.Nums(), Nt.Wd.adr{N.Space.old(Space())}, Bs(), 0, 28n):
  adr(28n, 263168, {==}, {==}, (({==}, Unit{}), ({==}, {==})))

def frame() -> N.Ground.frame(0n, Ro.Nums(), 4n, Bs()):
  (305, (False{}, ({==}, (reads(0, 64, 338, {==}), reads(0, 65, 64, {==})))))

def args() -> Fe.At(Bs(), 3, 5, 1):
  reads(3, 5, 1, {==})

def keep() -> Lo.Keep(Ro.Nums(), Ro.Marks(), Mem(), Space(), 4n, U32.to_nat(263169), 5, 1920, 1, Bs()):
<<<<<<< HEAD
  (room(), ((reads(0, 0, 0, {==}), (reads(0, 1, 0, {==}), reads(0, 5, 0, {==}))), (reads(0, 144, 2105352, {==}), ((reads(0, 146, 5, {==}), reads(0, 147, 1920, {==})), (reads(3, 5, 1, {==}), (word.call(), (regs(), ((reads(0, 57, 0, {==}), adr(28n, 263168, {==}, {==}, (({==}, Unit{}), ({==}, {==})))), ((305, (False{}, ({==}, (reads(0, 64, 338, {==}), reads(0, 65, 64, {==}))))), (arrays(), memory()))))))))))
=======
  (room(), (calm(), (reads(0, 144, 2105352, {==}), ((reads(0, 146, 5, {==}), reads(0, 147, 1920, {==})), (args(), (word.call(), (regs(), ((high(), old()), (frame(), (arrays(), memory()))))))))))
>>>>>>> claude/lucid-cori-bykx9j

# the code of the compiler for one word is there
def code() -> Bl.Block(Lo.Code(0n, 0n, 1), Ro.Nums(), Bs(), Pc(), Pc()):
  (({==}, ({==}, ({==}, ({==}, Unit{})))), (Unit{}, (({==}, ({==}, ({==}, ({==}, Unit{})))), (Unit{}, Unit{}))))

def holds() -> S.Holds.all(Mem(), S.Space.lay(Space()), Nil{}, Ss.Call.trees(Mr.C()), Lo.Words(Mem(), U32.to_nat(263169), 1)):
  (Inl{({==}, ({==}, ({==}, ({==}, Inr{Inr{Inr{({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))}}}))))}, Unit{})

def Cpu() -> S.Cpu:
  S.Cpu{Pc(), U32.from_nat(Lo.F(4n)), U32.from_nat(Lo.A(4n)), 1, 4294967295}

def l0() -> {8n == Nat.double(4n) : Nat}:
  {==}

def l1() -> Gc.Le(3n, 4n):
  {==}

def l2() -> Gc.Le(U32.to_nat(1), 4n):
  {==}

def l3() -> Gc.Le(U32.to_nat(1), 41n):
  {==}

def l4() -> {1n == U32.to_nat(1) : Nat}:
  {==}

def l5() -> {Nu.fits(Nms.n32(), Q.times2(3n, U32.to_nat(263169))) == True{} : Bool}:
  Dou.fits.times2(3n, 29n, U32.to_nat(263169), {==})

def l6() -> Lr.Place.at(Ro.Nums(), Ss.Call.fn(Mr.C()), 5):
  {==}

def l7() -> S.Space.is_tight(Space()):
  ({==}, {==})

# LOADS.LAW, there
def comes() -> Hm.Comes(Ro.Nums(), Ro.Marks(), 4n, 8n, Mr.C(), Mem(), Space(), Cpu(), Bs()):
  Lp.loads()(Ro.Nums())(Ro.Marks())(Mem())(Space())(4n)(8n)(U32.to_nat(263169))(5)(1920)(1)(0n)(Pc())(Pc())(Bs())(Mr.C())(l0())(l1())(l2())(l3())(l4())(l5())(keep())(code())(l6())(holds())(l7())(flats())

def heap() -> Ss.Here.tight(Mr.Fix(), Ss.Here{Mem(), Hm.Regs(Layout(), At(263168), At(263232), U32.to_nat(263170), U32.to_nat(263232), U32.to_nat(270336), Nt.Wd.num{0n}), Hp.Eng{33n, 100n, Nil{}}, Nil{}, Olds()}):
  (((({==}, (Inl{({==}, ({==}, ({==}, (({==}, ({==}, ({==}, ({==}, {==})))), {==}))))}, ({==}, ({==}, ({==}, {==}))))), ((Unit{}, Unit{}), {==})), flats.lane()), {==})

def was() -> Hm.Was(Mr.Fix(), Layout(), Mem(), At(263168), At(263232), U32.to_nat(263170), U32.to_nat(263232), U32.to_nat(270336), Nt.Wd.num{0n}, Hp.Eng{33n, 100n, Nil{}}, U32.to_nat(270336), Olds(), Bs()):
  (heap(), ({==}, ((33n, ({==}, ({==}, {==}))), (1638400, ({==}, {==})))))

def leaves() -> Hm.Leaves(Ro.Nums(), 8n, 2, Mem(), Space(), Cpu(), Bs()):
  ((((reads(0, 6, 300, {==}), (reads(0, 7, 72, {==}), (reads(0, 8, 76, {==}), (reads(0, 9, 1, {==}), reads(0, 10, 4294967295, {==}))))), {==}), (reads(0, 0, 0, {==}), ({==}, {==}))), (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))), ({==}, ((3, ({==}, {==})), (({==}, (24n, ({==}, ({==}, {==})))), ({==}, {==}))))))

def told() -> Se.Cells.told(Ro.Nums(), Ro.Marks(), Bs(), Hm.Cells(Mem(), Space())):
  (((Ro.Lo(Ro.Done()), (Ro.Hi(Ro.Done()), ((Nt.Fn.rt{0n}, (({==}, {==}), ({==}, {==}))), (reads(1, Ls.At(2n), Ro.Lo(Ro.Done()), {==}), reads(1, U32.add(Ls.At(2n), 1), Ro.Hi(Ro.Done()), {==}))))), ((Ro.Lo(Nt.Wd.none{}), (Ro.Hi(Nt.Wd.none{}), ((({==}, Unit{}), ({==}, {==})), (reads(1, Ls.At(3n), Ro.Lo(Nt.Wd.none{}), {==}), reads(1, U32.add(Ls.At(3n), 1), Ro.Hi(Nt.Wd.none{}), {==}))))), Unit{})), Unit{})

def h0() -> {N.Prog.layout(Prog()) == Tu.layout() : Rt.Layout}:
  {==}

def h1() -> {Eg2.Fix.layout(Mr.Fix()) == N.Prog.layout(Prog()) : Rt.Layout}:
  {==}

def h2() -> Boa.Fits(N.Prog.two(Prog())):
  {==}

# HOME.LAW, there: the first lane is back
def back() -> N.Root.back(Prog(), Mr.Fix(), 2, Mr.C(), Bs()):
  Hp2.home()(Prog())(Mr.Fix())(Mr.C())(Mem())(At(263168))(At(263232))(U32.to_nat(263170))(U32.to_nat(263232))(U32.to_nat(270336))(Nt.Wd.num{0n})(Hp.Eng{33n, 100n, Nil{}})(U32.to_nat(270336))(Nt.Wd.num{0n})(Olds())(2)(Cpu())(Bs())(Bs())(h0())(h1())(h2())(view())(Unit{})(was())(told())(leaves())(comes())
