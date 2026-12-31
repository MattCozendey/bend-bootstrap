# lanes: states that there are, before Pieces.make
# ===============================================
#
# All that the law of lanes_make.bend asks holds together: Pieces.make is applied here to buffers that are written down. The program has 2 lanes, its memory may have 100 pages, and a piece has 8 of them. In the first state it has 33 pages and no
# checkpoint, as when its first pieces come: the call that goes on has its word in a cell of the old space of one lane. In the second one the first lane has had pieces before: the checkpoint is that call, the memory behind it starts at the page 33,
# and the call that goes on now is in a cell behind that.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as Uw
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Lh
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slice_view.bend as Vw
import ../../Machine/proofs/writes.bend as W
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/proofs/group.bend as Sl2
import ./lanes_state.bend as S
import ./lanes_clean_code.bend as Cc
import ./lanes_words.bend as Lw
import ./lanes_now.bend as N
import ./lanes_jumps_real.bend as Jr
import ./lanes_show.bend as Sh
import ./lanes_shown.bend as Sn
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/areas_eval.bend as V2
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Shader/proofs/shader.bend as Sr
import ../../tuning.bend as Tu
import ./lanes_make.bend as Mk
import ./lanes_checkpoint.bend as Ck
import ./lanes_make_proof.bend as Mp
import ./lanes_make_numbers.bend as Mn
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/operand.bend as Op
import ./lanes_holds.bend as H
import ./lanes_areas.bend as Ae
import ./lanes_links.bend as Ln
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_real_offer.bend as Ro

def Layout() -> Rt.Layout:
  Tu.layout()

def Prog() -> N.Prog:
  N.Prog{Sn.Bs(), Ro.Nums(), Layout(), 4n, 8n, Ro.Marks()}

def C() -> Ss.Call:
  Ss.Call.block{Sn.A(), Fl.Way.run{}, Fl.Val.nil{}, Nil{}}

def Fix() -> Ss.Fix:
  Ss.Fix{Layout(), Gc.Lim.none{}, 100n, Nil{}, Nil{}}

# The memory
# ----------
#
# The word of the call points to the bottom frame, and is the last one of a cell of 2 words

def Two() -> Nt.Wd:
  Nt.Wd.hdr{2n, Sn.F()}

def Cell(ws: H.Mem()) -> H.Mem():
  Con{Two(), Con{Ro.Bottom(), ws}}

# a cell at the word 263168, and k words behind it one more
def Mem(ws: H.Mem()) -> H.Mem():
  Ro.Raws(2n, Con{Ro.Done(), Con{Nt.Wd.none{}, Ro.Raws(U32.to_nat(263164), Cell(ws))}})

# The buffers
# -----------

def Buf(+xs: List<&2, Jr.Spot>) -> Mm.Buffer:
  Mm.Buffer{Ro.Size(), Jr.Words(xs), Tr.Tree.none{}}

# the two words of the first cell
def Cells() -> Mm.Buffer:
  Mm.Buffer{1638400, Jr.Words([Jr.Spot{526336, Ro.Lo(Two())}, Jr.Spot{526337, Ro.Head.high()}, Jr.Spot{526338, Ro.Lo(Ro.Bottom())}, Jr.Spot{526339, Ro.Hi(Ro.Bottom())}]), Tr.Tree.none{}}

def Bs(+xs: List<&2, Jr.Spot>) -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 1, Cells()), 2, Mm.Buffer{16384, Tr.Tree.none{}, Tr.Tree.none{}}), 0, Buf(xs))

def Link(+i: U32, +x: U32) -> Jr.Spot:
  Jr.Spot{U32.add(384, i), x}

# what both have: the arrays, the pages that the host gave, the class 3 of the pieces and the epoch 1
def Same() -> List<&2, Jr.Spot>:
  [Jr.Spot{34, 100}, Jr.Spot{36, 1}, Jr.Spot{38, 1}, Jr.Spot{54, 8192}, Link(47, 1), Link(100, 3)]

def First() -> List<&2, Jr.Spot>:
  List.append(&2, Jr.Spot, Same(), [Jr.Spot{16, 8192}, Jr.Spot{18, 2104832}, Jr.Spot{20, 2105344}, Jr.Spot{22, 2105856}, Jr.Spot{24, 2105360}, Jr.Spot{26, 2105856}, Jr.Spot{28, 2162688}, Jr.Spot{32, 33}, Jr.Spot{40, 8192}, Jr.Spot{42, 2105344}, Jr.Spot{50, 2104832}, Jr.Spot{158, 2105352}])

def Again() -> List<&2, Jr.Spot>:
  List.append(&2, Jr.Spot, Same(), [Jr.Spot{16, 2162688}, Jr.Spot{18, 2424320}, Jr.Spot{20, 2424832}, Jr.Spot{22, 2425344}, Jr.Spot{24, 2424848}, Jr.Spot{26, 2425344}, Jr.Spot{28, 2555904}, Jr.Spot{32, 39}, Jr.Spot{40, 2162688}, Jr.Spot{42, 2424832}, Jr.Spot{50, 2424320}, Jr.Spot{158, 2424840}, Link(58, 2105352), Link(59, 5), Link(60, 2105344), Link(61, 2105856), Link(62, 2105360), Link(63, 2105856), Link(124, 2162688)])

# Reading, by a test
# ------------------

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Is(+xs: List<&2, Jr.Spot>, +i: U32, +x: U32) -> Bool:
  Ro.is.one(Me.Read(Bs(xs), 0, i), x)

def reads(+xs: List<&2, Jr.Spot>, +i: U32, +x: U32, h: Yes(Is(xs, i, x))) -> {Me.Read(Bs(xs), 0, i) == Some{x} : Maybe<&2, U32>}:
  Ro.one(Me.Read(Bs(xs), 0, i), x, h)

# control has the n words from start on
def There(n: Nat, +xs: List<&2, Jr.Spot>, +start: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n++p:
      Bool.and(Me.Has(Buf(xs), U32.add(start, Gr.U(p))), There(p, xs, start))

def Value(+xs: List<&2, Jr.Spot>, +i: U32) -> U32:
  U32{Mm.Buffer.word(Buf(xs), i)}

def some(q: Bool, +xs: List<&2, Jr.Spot>, +i: U32, e: {Me.Has(Buf(xs), i) == q : Bool}, h: Yes(q)) -> {Me.Read(Bs(xs), 0, i) == Some{Value(xs, i)} : Maybe<&2, U32>}:
  %Equal.sym(Bool, Me.Has(Buf(xs), i), True{}, Equal.trans(Bool, Me.Has(Buf(xs), i), q, True{}, e, h)) : {Bool.pick(Maybe<&2, U32>, _, Some{Value(xs, i)}, None{}) == Some{Value(xs, i)} : Maybe<&2, U32>}
  {==}

def there(n: Nat, +xs: List<&2, Jr.Spot>, +start: U32, +h: Yes(There(n, xs, start))) -> Vw.Words.there(n, Bs(xs), start):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +i = U32.add(start, Gr.U(p))
      ((Value(xs, i), some(Me.Has(Buf(xs), i), xs, i, {==}, K.and.l(Me.Has(Buf(xs), i), There(p, xs, start), h))), there(p, xs, start, K.and.r(Me.Has(Buf(xs), i), There(p, xs, start), h)))

def Seen(+xs: List<&2, Jr.Spot>) -> Mm.Buffers:
  Vw.Of(Bs(xs), 0, 512n)

def view(+xs: List<&2, Jr.Spot>, +h: Yes(There(512n, xs, 0))) -> S.View.of(Bs(xs), 0n, 8n, Seen(xs)):
  Vw.view(Bs(xs), 0, 512n, {==}, {==}, there(512n, xs, 0, h))

# a word of the machine that is an address, or 0
def adr(+xs: List<&2, Jr.Spot>, +i: Nat, +a: U32, h: Yes(Is(xs, Ls.At(i), U32.shln(a, 3n))), g: Yes(Is(xs, U32.add(Ls.At(i), 1), 0)), k: Lr.Is(Ro.Nums(), Nt.Wd.adr{U32.to_nat(a)}, U32.shln(a, 3n), 0)) -> Ls.Has(Ro.Nums(), Nt.Wd.adr{U32.to_nat(a)}, Bs(xs), 0, i):
  (U32.shln(a, 3n), (0, (k, (reads(xs, Ls.At(i), U32.shln(a, 3n), h), reads(xs, U32.add(Ls.At(i), 1), 0, g)))))

def zero(+xs: List<&2, Jr.Spot>, +i: Nat, h: Yes(Is(xs, Ls.At(i), 0)), g: Yes(Is(xs, U32.add(Ls.At(i), 1), 0)), k: Lr.Is(Ro.Nums(), Nt.Wd.num{0n}, 0, 0)) -> Ls.Has(Ro.Nums(), Nt.Wd.num{0n}, Bs(xs), 0, i):
  (0, (0, (k, (reads(xs, Ls.At(i), 0, h), reads(xs, U32.add(Ls.At(i), 1), 0, g)))))

# the address a in bytes, on words of 32 bits
def bytes(+a: U32) -> {S.Bytes(U32.to_nat(a)) == Op.Left(a, 3n) : U32}:
  %Equal.sym(U32, S.Bytes(U32.to_nat(a)), Gr.U(Mn.T(3n, U32.to_nat(a))), Mn.bytes(U32.to_nat(a))) : {_ == Op.Left(a, 3n) : U32}
  %Mn.left(3n, U32.to_nat(a)) : {_ == Op.Left(a, 3n) : U32}
  %Equal.sym(U32, Gr.U(U32.to_nat(a)), a, Ar.as.nat(a)) : {Op.Left(_, 3n) == Op.Left(a, 3n) : U32}
  {==}

def points(+xs: List<&2, Jr.Spot>, +i: U32, +a: U32, h: Yes(Is(xs, i, Op.Left(a, 3n)))) -> {Me.Read(Bs(xs), 0, i) == Some{S.Bytes(U32.to_nat(a))} : Maybe<&2, U32>}:
  %Equal.sym(U32, S.Bytes(U32.to_nat(a)), Op.Left(a, 3n), bytes(a)) : {Me.Read(Bs(xs), 0, i) == Some{_} : Maybe<&2, U32>}
  reads(xs, i, Op.Left(a, 3n), h)

# the variables of the machine
def Vars() -> List<&2, U32>:
  Le.Puts([Le.Known{G.Rel(), 384}, Le.Known{Ma.Fp(), 72}, Le.Known{Ma.PD(), 1}, Le.Known{Ma.XL(), 5}, Le.Known{G.Vars(), 2}, Le.Known{G.Piece(), Pt.Piece.of(3)}], Sr.Zeros(90n))

def flats(+ws: H.Mem()) -> Ah.Flats(Mem(ws), 100n):
  (Nil{}, (Unit{}, ((Inl{({==}, {==})}, (Inl{({==}, {==})}, ((0n, ({==}, {==})), ((Inl{{==}}, (Unit{}, {==})), (0n, ({==}, {==})))))), (Inl{({==}, {==})}, ({==}, ({==}, {==}))))))

def none(+ws: H.Mem()) -> H.Flat.none(Mem(ws)):
  {==}

def blocks(+ws: H.Mem()) -> Ah.Dir.of(Mem(ws), Nil{}):
  Ah.dir.in(Mem(ws), Nil{}, 1n, {==}, (Unit{}, ((Inl{({==}, {==})}, (Inl{({==}, {==})}, ((0n, ({==}, {==})), ((Inl{{==}}, (Unit{}, {==})), (0n, ({==}, {==})))))), (Inl{({==}, {==})}, ({==}, ({==}, {==}))))))

def Eng(+p: Nat) -> Hp.Eng:
  Hp.Eng{p, 100n, Nil{}}

# The call, which goes on in the first state and is the checkpoint of the second one
# ----------------------------------------------------------------------------------

def At(+a: U32) -> Nt.Wd:
  Nt.Wd.adr{U32.to_nat(a)}

def First.regs() -> Gc.Regs:
  Gc.Regs{1024n, U32.to_nat(263104), At(263168), At(263232), U32.to_nat(263170), U32.to_nat(263232), U32.to_nat(270336), Nt.Wd.num{0n}}

def First.olds() -> H.Spots():
  [Gc.Spot{U32.to_nat(263168), 2n}]

def First.here(+ws: H.Mem()) -> Ss.Here:
  Ss.Here{Mem(ws), First.regs(), Eng(33n), Nil{}, First.olds()}

def first.tight(+ws: H.Mem()) -> Ss.Here.tight(Fix(), First.here(ws)):
  (((({==}, (Inl{({==}, ({==}, ({==}, (({==}, ({==}, ({==}, ({==}, {==})))), {==}))))}, ({==}, ({==}, ({==}, {==}))))), ((Unit{}, Unit{}), {==})), flats(ws)), {==})

def bottom(+ws: H.Mem(), +r: Gc.Regs, +e: Hp.Eng, +olds: H.Spots()) -> Ss.Here.all(Ss.Here{Mem(ws), r, e, Nil{}, olds}, Ss.Call.trees(C()), [Ro.Bottom()]):
  (Inl{({==}, ({==}, ({==}, ({==}, Inr{Inr{({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))}}))))}, Unit{})

# The one cell at the word a has the head of a frame and a pointer to the bottom frame
def Below.tree() -> Gc.Tree:
  Gc.Tree.con{Gc.Tree.leaf{Two()}, Gc.Tree.con{Gc.Tree.cell{Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Ro.Done()}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.none{}}, Gc.Tree.nil{}}}}, Gc.Tree.nil{}}}

def closed(+ws: H.Mem()) -> Lh.Closed(First.olds(), First.olds(), Mem(ws)):
  ((Below.tree(), ({==}, ({==}, (({==}, {==}), (({==}, ({==}, ({==}, ({==}, Inr{Inr{Inr{({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))}}})))), Unit{}))))), Unit{})

# The first pieces
# ----------------

def first.space() -> S.Space:
  Ck.Before(U32.to_nat(1024), U32.to_nat(263104), 1024n, U32.to_nat(263168), U32.to_nat(1024), At(263168), At(263232), U32.to_nat(263170), U32.to_nat(263232), U32.to_nat(270336), Nt.Wd.num{0n}, First.olds())

def first.cells() -> S.Cells:
  S.Cells{Mem(Nil{}), Nil{}, Nil{}, [S.Lane{0n, first.space()}]}

def first.fine() -> S.Cells.fine(Layout(), first.cells()):
  ((({==}, Inl{({==}, ({==}, ({==}, (({==}, ({==}, ({==}, ({==}, {==})))), {==}))))}), Unit{}), (({==}, (Unit{}, (Unit{}, Unit{}))), {==}))

def first.there() -> N.Cells.real(Layout(), Bs(First()), first.cells()):
  (({==}, ({==}, ({==}, Unit{}))), (1638400, ({==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))

def first.regs() -> S.Space.at(Ro.Nums(), Bs(First()), first.space()):
  ((adr(First(), 8n, 1024, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(First(), 9n, 263104, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(First(), 10n, 263168, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(First(), 11n, 263232, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(First(), 12n, 263170, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(First(), 13n, 263232, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(First(), 14n, 270336, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (zero(First(), 15n, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), Unit{})))))))),
    (adr(First(), 20n, 1024, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(First(), 21n, 263168, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (zero(First(), 22n, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(First(), 25n, 263104, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), adr(First(), 27n, 1024, {==}, {==}, (({==}, Unit{}), ({==}, {==}))))))))

def first.idle() -> N.Space.idle(Ro.Nums(), Bs(First()), first.space()):
  (((reads(First(), 40, 8192, {==}), reads(First(), 41, 0, {==})), ((reads(First(), 50, 2104832, {==}), reads(First(), 51, 0, {==})), ((reads(First(), 54, 8192, {==}), reads(First(), 55, 0, {==})), ((reads(First(), 42, 2105344, {==}), reads(First(), 43, 0, {==})), (reads(First(), 28, 2162688, {==}), reads(First(), 29, 0, {==})))))), (zero(First(), 15n, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (zero(First(), 22n, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (reads(First(), 17, 0, {==}), (reads(First(), 19, 0, {==}), (reads(First(), 21, 0, {==}), (reads(First(), 23, 0, {==}), (reads(First(), 25, 0, {==}), reads(First(), 27, 0, {==})))))))))

def first.arrays() -> S.Arrays.at(0n, Ro.Nums(), Bs(First()), Mem(Nil{}), first.space()):
  ((Unit{}, (1n, ({==}, ({==}, ({==}, ((reads(First(), 36, 1, {==}), reads(First(), 37, 0, {==})), (reads(First(), 38, 1, {==}), reads(First(), 39, 0, {==})))))))),
    (33n, ({==}, (100n, ({==}, ({==}, ({==}, ((reads(First(), 32, 33, {==}), reads(First(), 33, 0, {==})), (reads(First(), 34, 100, {==}), reads(First(), 35, 0, {==}))))))))))

def first.check() -> N.Check.at(Prog(), Fix(), first.cells(), Bs(First()), None{}, 0n):
  reads(First(), 508, 0, {==})

def first.pages() -> N.Spaces.pages([S.Lane{0n, Ck.Before(U32.to_nat(1024), U32.to_nat(263104), 1024n, U32.to_nat(263168), U32.to_nat(1024), At(263168), At(263232), U32.to_nat(263170), U32.to_nat(263232), U32.to_nat(270336), Nt.Wd.num{0n}, First.olds())}], Layout()):
  ((33n, ({==}, ({==}, {==}))), ({==}, Unit{}))

def first.kept() -> N.Check.kept(Layout(), None{}, 0n, G.Mode.off(), S.Cells{Mem(Nil{}), Nil{}, Nil{}, [S.Lane{0n, Ck.Before(U32.to_nat(1024), U32.to_nat(263104), 1024n, U32.to_nat(263168), U32.to_nat(1024), At(263168), At(263232), U32.to_nat(263170), U32.to_nat(263232), U32.to_nat(270336), Nt.Wd.num{0n}, First.olds())}]}):
  ({==}, ({==}, {==}))

# the words of the cell are in the buffer
def told(+xs: List<&2, Jr.Spot>, +ws: H.Mem()) -> Mk.Told(Prog(), Mem(ws), U32.to_nat(263170), Bs(xs)):
  ((Ro.Lo(Two()), (Ro.Head.high(), ((Nt.Fn.rt{0n}, (({==}, {==}), ({==}, {==}))), ({==}, {==})))), ((Ro.Lo(Ro.Bottom()), (Ro.Hi(Ro.Bottom()), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))), Unit{}))

def first.now() -> Mk.Alone.now(Prog(), Fix(), None{}, 0n, 3, 0, 1, S.Cells{Mem(Nil{}), Nil{}, Nil{}, [S.Lane{0n, Ck.Before(U32.to_nat(1024), U32.to_nat(263104), 1024n, U32.to_nat(263168), U32.to_nat(1024), At(263168), At(263232), U32.to_nat(263170), U32.to_nat(263232), U32.to_nat(270336), Nt.Wd.num{0n}, First.olds())}]}, Ck.Before(U32.to_nat(1024), U32.to_nat(263104), 1024n, U32.to_nat(263168), U32.to_nat(1024), At(263168), At(263232), U32.to_nat(263170), U32.to_nat(263232), U32.to_nat(270336), Nt.Wd.num{0n}, First.olds()), Bs(First())):
  ((first.fine(), ((({==}, {==}), Unit{}), first.there())), ((first.regs(), (first.idle(), first.arrays())),
    ((first.check(), (first.kept(), (({==}, ({==}, {==})), Unit{}))), ((({==}, (none(Nil{}), closed(Nil{}))), (first.pages(), {==})), ((reads(First(), 484, 3, {==}), {==}), ((reads(First(), 441, 0, {==}), reads(First(), 431, 1, {==})), reads(First(), 511, 0, {==})))))))

def first.close() -> Ss.Here.tight(Fix(), Ss.Here{Mem(Nil{}), Gc.Regs{U32.to_nat(1024), U32.to_nat(263104), At(263168), At(263232), U32.to_nat(263170), U32.to_nat(263232), U32.to_nat(270336), Nt.Wd.num{0n}}, Eng(33n), Nil{}, First.olds()}):
  first.tight(Nil{})

def first.comes() -> Mk.Comes.if(None{}, Prog(), Fix(), C(), Eng(33n), Mem(Nil{}), Gc.Regs{U32.to_nat(1024), U32.to_nat(263104), At(263168), At(263232), U32.to_nat(263170), U32.to_nat(263232), U32.to_nat(270336), Nt.Wd.num{0n}}, First.olds(), 79n, 5, Bs(First())):
  (U32.to_nat(263169), ([Ro.Bottom()], (adr(First(), 79n, 263169, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), ({==}, ({==}, (first.close(), (bottom(Nil{}, Gc.Regs{U32.to_nat(1024), U32.to_nat(263104), At(263168), At(263232), U32.to_nat(263170), U32.to_nat(263232), U32.to_nat(270336), Nt.Wd.num{0n}}, Eng(33n), First.olds()), (Unit{}, ({==}, ({==}, told(First(), Nil{})))))))))))

# What the law asks

def first.p0() -> {Mk.Fix.layout(Fix()) == N.Prog.layout(Prog()) : Rt.Layout}:
  {==}

def first.p1() -> Sw.Small(N.Prog.two(Prog())):
  ({==}, {==})

def first.p2() -> S.View.of(Bs(First()), 0n, N.Prog.two(Prog()), Seen(First())):
  view(First(), {==})

def first.p3() -> Ae.Framed(N.Prog.two(Prog()), 79n, 1n):
  ({==}, {==})

def first.p4() -> {U32.add(72, U32.add(1, 6)) == Gr.U(79n) : U32}:
  {==}

def first.p5() -> Le.Room(Vars()):
  {==}

def first.p6() -> Le.Has.all(V2.Un(Pt.Facts(0, 72, 1, 5, 2, Pt.Piece.of(3)), Ln.Areas(Ln.Halves(N.Prog.two(Prog())))), Vars()):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))

def first.p7() -> {Me.Read(Bs(First()), 0, G.Pages.all()) == Some{100} : Maybe<&2, U32>}:
  reads(First(), 34, 100, {==})

def first.p8() -> Mk.Alone.now(Prog(), Fix(), None{}, 0n, 3, 0, 1, S.Cells{Mem(Nil{}), Nil{}, Nil{}, [S.Lane{0n, Ck.Before(U32.to_nat(1024), U32.to_nat(263104), 1024n, U32.to_nat(263168), U32.to_nat(1024), At(263168), At(263232), U32.to_nat(263170), U32.to_nat(263232), U32.to_nat(270336), Nt.Wd.num{0n}, First.olds())}]}, Ck.Before(U32.to_nat(1024), U32.to_nat(263104), 1024n, U32.to_nat(263168), U32.to_nat(1024), At(263168), At(263232), U32.to_nat(263170), U32.to_nat(263232), U32.to_nat(270336), Nt.Wd.num{0n}, First.olds()), Bs(First())):
  first.now()

def first.p9() -> Mk.Comes.if(None{}, Prog(), Fix(), C(), Eng(33n), Mem(Nil{}), Gc.Regs{U32.to_nat(1024), U32.to_nat(263104), At(263168), At(263232), U32.to_nat(263170), U32.to_nat(263232), U32.to_nat(270336), Nt.Wd.num{0n}}, First.olds(), 79n, 5, Bs(First())):
  first.comes()

def first.p10() -> Mk.Fits(U32.to_nat(263170), 2, 0, 1, 3, 100):
  ({==}, (%Equal.sym(U32, S.Bytes(U32.to_nat(263170)), Op.Left(263170, 3n), bytes(263170)) : {U32.is_ge(100, Pt.Need(Pt.Up(_), 3, Pt.Most(2, 0, 1), Pt.Piece.of(3))) == True{} : Bool}; {==}))

# THE LAW, there
def first.made() -> Mk.Makes.done(Prog(), Fix(), None{}, C(), 3, 0, 1, 2, Mem(Nil{}), Nil{}, Nil{}, 1024n, U32.to_nat(263170), First.olds(), Nt.Wd.num{0n}, Vars(), Bs(First()), 0):
  Mp.makes()(Prog())(Fix())(None{})(C())(0n)(3)(0)(1)(2)(100)(Mem(Nil{}))(Nil{})(Nil{})(U32.to_nat(263104))(1024n)(U32.to_nat(263168))(U32.to_nat(1024))(At(263168))(At(263232))(U32.to_nat(263170))(U32.to_nat(263232))(U32.to_nat(270336))(Nt.Wd.num{0n})(First.olds())(Eng(33n))(79n)(72)(1)(5)(Vars())(Bs(First()))(0)(Seen(First()))({==})(first.p0())(first.p1())(first.p2())(first.p3())(first.p4())(first.p5())(first.p6())(first.p7())(first.p8())(first.p9())(first.p10())

# Pieces again
# ------------

def Again.mem() -> H.Mem():
  Ro.Raws(U32.to_nat(39934), Cell(Nil{}))

def Again.olds() -> H.Spots():
  [Gc.Spot{U32.to_nat(303104), 2n}]

def again.b508() -> {Me.Read(Bs(Again()), 0, 508) == Some{S.Bytes(U32.to_nat(270336))} : Maybe<&2, U32>}:
  points(Again(), 508, 270336, {==})

def again.b442() -> {Me.Read(Bs(Again()), 0, 442) == Some{S.Bytes(U32.to_nat(263169))} : Maybe<&2, U32>}:
  points(Again(), 442, 263169, {==})

def again.b444() -> {Me.Read(Bs(Again()), 0, 444) == Some{S.Bytes(U32.to_nat(263168))} : Maybe<&2, U32>}:
  points(Again(), 444, 263168, {==})

def again.b445() -> {Me.Read(Bs(Again()), 0, 445) == Some{S.Bytes(U32.to_nat(263232))} : Maybe<&2, U32>}:
  points(Again(), 445, 263232, {==})

def again.b446() -> {Me.Read(Bs(Again()), 0, 446) == Some{S.Bytes(U32.to_nat(263170))} : Maybe<&2, U32>}:
  points(Again(), 446, 263170, {==})

def again.b447() -> {Me.Read(Bs(Again()), 0, 447) == Some{S.Bytes(U32.to_nat(263232))} : Maybe<&2, U32>}:
  points(Again(), 447, 263232, {==})

def again.word() -> {[Ro.Bottom()] == Hp.Mem.words(1n, Mem(Again.mem()), U32.to_nat(263169)) : List<&2, Nt.Wd>}:
  {==}

def again.stays() -> {Hp.Mem.words(Nat.sub(U32.to_nat(263170), Rt.Layout.old(Layout())), Mem(Again.mem()), Rt.Layout.old(Layout())) == Hp.Mem.words(Nat.sub(U32.to_nat(263170), Rt.Layout.old(Layout())), Mem(Again.mem()), Rt.Layout.old(Layout())) : List<&2, Nt.Wd>}:
  {==}

def again.ends() -> N.Check.ends(Bs(Again()), At(263232), U32.to_nat(263232), U32.to_nat(270336)):
  ((U32.to_nat(319488), ((reads(Again(), 28, 2555904, {==}), reads(Again(), 29, 0, {==})), (({==}, {==}), {==}))), (({==}, {==}), ({==}, {==})))

def again.regs0() -> N.Check.regs(Layout(), 8n, First.here(Again.mem()), Bs(Again()), Mem(Again.mem()), U32.to_nat(270336)):
  ({==}, ({==}, ({==}, ({==}, (again.b444(), (again.b445(), (again.b446(), (again.b447(), (again.stays(), again.ends())))))))))

def again.place() -> {U32.is_eq(S.Bytes(U32.to_nat(270336)), 0) == False{} : Bool}:
  %Equal.sym(U32, S.Bytes(U32.to_nat(270336)), Op.Left(270336, 3n), bytes(270336)) : {U32.is_eq(_, 0) == False{} : Bool}
  {==}

def again.space() -> S.Space:
  Ck.Before(U32.to_nat(270336), U32.to_nat(303040), 1024n, U32.to_nat(303104), U32.to_nat(270336), At(303104), At(303168), U32.to_nat(303106), U32.to_nat(303168), U32.to_nat(319488), Nt.Wd.num{0n}, Again.olds())

def again.cells() -> S.Cells:
  S.Cells{Mem(Again.mem()), First.olds(), Nil{}, [S.Lane{0n, again.space()}]}

def again.fine() -> S.Cells.fine(Layout(), again.cells()):
  ((({==}, Inl{({==}, ({==}, ({==}, (({==}, ({==}, ({==}, ({==}, {==})))), {==}))))}), Unit{}), (({==}, (({==}, Unit{}), (Unit{}, Unit{}))), {==}))

def again.there() -> N.Cells.real(Layout(), Bs(Again()), again.cells()):
  (({==}, ({==}, ({==}, ({==}, Unit{})))), (1638400, ({==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))

def again.regs() -> S.Space.at(Ro.Nums(), Bs(Again()), again.space()):
  ((adr(Again(), 8n, 270336, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(Again(), 9n, 303040, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(Again(), 10n, 303104, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(Again(), 11n, 303168, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(Again(), 12n, 303106, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(Again(), 13n, 303168, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(Again(), 14n, 319488, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (zero(Again(), 15n, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), Unit{})))))))),
    (adr(Again(), 20n, 270336, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(Again(), 21n, 303104, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (zero(Again(), 22n, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(Again(), 25n, 303040, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), adr(Again(), 27n, 1024, {==}, {==}, (({==}, Unit{}), ({==}, {==}))))))))

def again.idle() -> N.Space.idle(Ro.Nums(), Bs(Again()), again.space()):
  (((reads(Again(), 40, 2162688, {==}), reads(Again(), 41, 0, {==})), ((reads(Again(), 50, 2424320, {==}), reads(Again(), 51, 0, {==})), ((reads(Again(), 54, 8192, {==}), reads(Again(), 55, 0, {==})), ((reads(Again(), 42, 2424832, {==}), reads(Again(), 43, 0, {==})), (reads(Again(), 28, 2555904, {==}), reads(Again(), 29, 0, {==})))))), (zero(Again(), 15n, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (zero(Again(), 22n, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (reads(Again(), 17, 0, {==}), (reads(Again(), 19, 0, {==}), (reads(Again(), 21, 0, {==}), (reads(Again(), 23, 0, {==}), (reads(Again(), 25, 0, {==}), reads(Again(), 27, 0, {==})))))))))

def again.arrays() -> S.Arrays.at(0n, Ro.Nums(), Bs(Again()), Mem(Again.mem()), again.space()):
  ((Unit{}, (1n, ({==}, ({==}, ({==}, ((reads(Again(), 36, 1, {==}), reads(Again(), 37, 0, {==})), (reads(Again(), 38, 1, {==}), reads(Again(), 39, 0, {==})))))))),
    (39n, ({==}, (100n, ({==}, ({==}, ({==}, ((reads(Again(), 32, 39, {==}), reads(Again(), 33, 0, {==})), (reads(Again(), 34, 100, {==}), reads(Again(), 35, 0, {==}))))))))))

def again.check() -> N.Check.at(Prog(), Fix(), again.cells(), Bs(Again()), Some{C()}, U32.to_nat(270336)):
  (First.here(Again.mem()), (U32.to_nat(263169), (5, ([Ro.Bottom()], ((again.b508(), again.place()), (again.b442(), (reads(Again(), 443, 5, {==}), ({==}, (again.word(), (first.tight(Again.mem()), (bottom(Again.mem(), First.regs(), Eng(33n), First.olds()), (Unit{}, (again.regs0(), (({==}, ({==}, {==})), ({==}, none(Again.mem()))))))))))))))))

def again.pages() -> N.Spaces.pages([S.Lane{0n, Ck.Before(U32.to_nat(270336), U32.to_nat(303040), 1024n, U32.to_nat(303104), U32.to_nat(270336), At(303104), At(303168), U32.to_nat(303106), U32.to_nat(303168), U32.to_nat(319488), Nt.Wd.num{0n}, Again.olds())}], Layout()):
  ((39n, ({==}, ({==}, {==}))), ({==}, Unit{}))

def again.kept() -> N.Check.kept(Layout(), Some{C()}, U32.to_nat(270336), G.Mode.off(), S.Cells{Mem(Again.mem()), First.olds(), Nil{}, [S.Lane{0n, Ck.Before(U32.to_nat(270336), U32.to_nat(303040), 1024n, U32.to_nat(303104), U32.to_nat(270336), At(303104), At(303168), U32.to_nat(303106), U32.to_nat(303168), U32.to_nat(319488), Nt.Wd.num{0n}, Again.olds())}]}):
  (((({==}, {==}), Unit{}), (Inr{{==}}, (Inl{{==}}, (Inl{{==}}, Unit{})))), ((Inl{{==}}, Unit{}), (closed(Again.mem()), ((({==}, {==}), Unit{}), Unit{}))))

def again.now() -> Mk.Alone.now(Prog(), Fix(), Some{C()}, U32.to_nat(270336), 3, 0, 1, S.Cells{Mem(Again.mem()), First.olds(), Nil{}, [S.Lane{0n, Ck.Before(U32.to_nat(270336), U32.to_nat(303040), 1024n, U32.to_nat(303104), U32.to_nat(270336), At(303104), At(303168), U32.to_nat(303106), U32.to_nat(303168), U32.to_nat(319488), Nt.Wd.num{0n}, Again.olds())}]}, Ck.Before(U32.to_nat(270336), U32.to_nat(303040), 1024n, U32.to_nat(303104), U32.to_nat(270336), At(303104), At(303168), U32.to_nat(303106), U32.to_nat(303168), U32.to_nat(319488), Nt.Wd.num{0n}, Again.olds()), Bs(Again())):
  ((again.fine(), ((({==}, {==}), Unit{}), again.there())), ((again.regs(), (again.idle(), again.arrays())),
    ((again.check(), (again.kept(), (({==}, {==}), (U32.to_nat(263170), (points(Again(), 446, 263170, {==}), ({==}, told(Again(), Again.mem()))))))), ((Unit{}, (again.pages(), {==})), ((reads(Again(), 484, 3, {==}), {==}), ((reads(Again(), 441, 0, {==}), reads(Again(), 431, 1, {==})), reads(Again(), 511, 0, {==})))))))

def again.comes() -> Mk.Comes.if(Some{C()}, Prog(), Fix(), C(), Eng(39n), Mem(Again.mem()), Gc.Regs{U32.to_nat(270336), U32.to_nat(303040), At(303104), At(303168), U32.to_nat(303106), U32.to_nat(303168), U32.to_nat(319488), Nt.Wd.num{0n}}, Again.olds(), 79n, 5, Bs(Again())):
  (U32.to_nat(303105), adr(Again(), 79n, 303105, {==}, {==}, (({==}, Unit{}), ({==}, {==}))))

# What the law asks

def again.p0() -> {Mk.Fix.layout(Fix()) == N.Prog.layout(Prog()) : Rt.Layout}:
  {==}

def again.p1() -> Sw.Small(N.Prog.two(Prog())):
  ({==}, {==})

def again.p2() -> S.View.of(Bs(Again()), 0n, N.Prog.two(Prog()), Seen(Again())):
  view(Again(), {==})

def again.p3() -> Ae.Framed(N.Prog.two(Prog()), 79n, 1n):
  ({==}, {==})

def again.p4() -> {U32.add(72, U32.add(1, 6)) == Gr.U(79n) : U32}:
  {==}

def again.p5() -> Le.Room(Vars()):
  {==}

def again.p6() -> Le.Has.all(V2.Un(Pt.Facts(0, 72, 1, 5, 2, Pt.Piece.of(3)), Ln.Areas(Ln.Halves(N.Prog.two(Prog())))), Vars()):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))

def again.p7() -> {Me.Read(Bs(Again()), 0, G.Pages.all()) == Some{100} : Maybe<&2, U32>}:
  reads(Again(), 34, 100, {==})

def again.p8() -> Mk.Alone.now(Prog(), Fix(), Some{C()}, U32.to_nat(270336), 3, 0, 1, S.Cells{Mem(Again.mem()), First.olds(), Nil{}, [S.Lane{0n, Ck.Before(U32.to_nat(270336), U32.to_nat(303040), 1024n, U32.to_nat(303104), U32.to_nat(270336), At(303104), At(303168), U32.to_nat(303106), U32.to_nat(303168), U32.to_nat(319488), Nt.Wd.num{0n}, Again.olds())}]}, Ck.Before(U32.to_nat(270336), U32.to_nat(303040), 1024n, U32.to_nat(303104), U32.to_nat(270336), At(303104), At(303168), U32.to_nat(303106), U32.to_nat(303168), U32.to_nat(319488), Nt.Wd.num{0n}, Again.olds()), Bs(Again())):
  again.now()

def again.p9() -> Mk.Comes.if(Some{C()}, Prog(), Fix(), C(), Eng(39n), Mem(Again.mem()), Gc.Regs{U32.to_nat(270336), U32.to_nat(303040), At(303104), At(303168), U32.to_nat(303106), U32.to_nat(303168), U32.to_nat(319488), Nt.Wd.num{0n}}, Again.olds(), 79n, 5, Bs(Again())):
  again.comes()

def again.p10() -> Mk.Fits(U32.to_nat(303106), 2, 0, 1, 3, 100):
  ({==}, (%Equal.sym(U32, S.Bytes(U32.to_nat(303106)), Op.Left(303106, 3n), bytes(303106)) : {U32.is_ge(100, Pt.Need(Pt.Up(_), 3, Pt.Most(2, 0, 1), Pt.Piece.of(3))) == True{} : Bool}; {==}))

# THE LAW, there
def again.made() -> Mk.Makes.done(Prog(), Fix(), Some{C()}, C(), 3, 0, 1, 2, Mem(Again.mem()), First.olds(), Nil{}, 1024n, U32.to_nat(303106), Again.olds(), Nt.Wd.num{0n}, Vars(), Bs(Again()), 0):
  Mp.makes()(Prog())(Fix())(Some{C()})(C())(U32.to_nat(270336))(3)(0)(1)(2)(100)(Mem(Again.mem()))(First.olds())(Nil{})(U32.to_nat(303040))(1024n)(U32.to_nat(303104))(U32.to_nat(270336))(At(303104))(At(303168))(U32.to_nat(303106))(U32.to_nat(303168))(U32.to_nat(319488))(Nt.Wd.num{0n})(Again.olds())(Eng(39n))(79n)(72)(1)(5)(Vars())(Bs(Again()))(0)(Seen(Again()))({==})(again.p0())(again.p1())(again.p2())(again.p3())(again.p4())(again.p5())(again.p6())(again.p7())(again.p8())(again.p9())(again.p10())

