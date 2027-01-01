# A real way into a stop
# ======================
#
# All that `enter` of lanes_halt_enter.bend asks for holds together in this state, with the layout of the tuning: the first lane is alone at a call, its nursery is behind a checkpoint that ends at the word 270336, one cell of the
# checkpoint is shown, and one old cell is its own. It is the last stop of a turn.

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
import ./lanes_checkpoint.bend as Ck
import ./lanes_make_numbers.bend as Mn
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/operand.bend as Op
import ./lanes_holds.bend as H
import ./lanes_areas.bend as Ae
import ./lanes_links.bend as Ln
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_real_offer.bend as Ro
import ../../../../Compiler/Runtime/proofs/gc_layout.bend as Gl
import ../../Machine/proofs/halt_text.bend as Ht
import ./lanes_halt_run.bend as Hr
import ./lanes_halt_regs.bend as Hr0
import ./lanes_halt_means.bend as Hd
import ./lanes_halt_enter.bend as He
import ./lanes_halt_plan.bend as Hp0
import ./lanes_halt_memory.bend as Hm
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh0

def Layout() -> Rt.Layout:
  Tu.layout()

def Prog() -> N.Prog:
  N.Prog{Sn.Bs(), Ro.Nums(), Layout(), 4n, 8n, Ro.Marks()}

def C() -> Ss.Call:
  Ss.Call.block{Sn.A(), Fl.Way.run{}, Fl.Val.nil{}, Nil{}}

def Fix() -> Ss.Fix:
  Ss.Fix{Layout(), Gc.Lim.none{}, 100n, Nil{}, Nil{}}

def Two() -> Nt.Wd:
  Nt.Wd.hdr{2n, Sn.F()}

def Cell(ws: H.Mem()) -> H.Mem():
  Con{Two(), Con{Ro.Bottom(), ws}}

# the words 64 and 1023 are those of the list of watched frames, which is empty; a cell is at the word 263168, and one at 303104
def Mem() -> H.Mem():
  Ro.Raws(2n, Con{Ro.Done(), Con{Nt.Wd.none{}, Ro.Raws(60n, Con{Nt.Wd.num{0n}, Ro.Raws(958n, Con{Nt.Wd.num{0n}, Ro.Raws(U32.to_nat(262144), Cell(Ro.Raws(U32.to_nat(39934), Cell(Nil{}))))})})}})

def Buf(+xs: List<&2, Jr.Spot>) -> Mm.Buffer:
  Mm.Buffer{Ro.Size(), Jr.Words(xs), Tr.Tree.none{}}

def Bs(+xs: List<&2, Jr.Spot>) -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 1, Mm.Buffer{1638400, Tr.Tree.none{}, Tr.Tree.none{}}), 2, Mm.Buffer{16384, Tr.Tree.none{}, Tr.Tree.none{}}), 0, Buf(xs))

def Link(+i: U32, +x: U32) -> Jr.Spot:
  Jr.Spot{U32.add(384, i), x}

def Same() -> List<&2, Jr.Spot>:
  [Jr.Spot{34, 100}, Jr.Spot{36, 1}, Jr.Spot{38, 1}, Jr.Spot{54, 8192}, Link(47, 1), Link(100, 3)]

def Again() -> List<&2, Jr.Spot>:
  List.append(&2, Jr.Spot, Same(), [Jr.Spot{16, 2162688}, Jr.Spot{18, 2424320}, Jr.Spot{20, 2424832}, Jr.Spot{22, 2425344}, Jr.Spot{24, 2424848}, Jr.Spot{26, 2425344}, Jr.Spot{28, 2555904}, Jr.Spot{32, 39}, Jr.Spot{40, 2162688}, Jr.Spot{42, 2424832}, Jr.Spot{50, 2424320}, Jr.Spot{158, 2424840}, Link(58, 2105352), Link(59, 5), Link(60, 2105344), Link(61, 2105856), Link(62, 2105360), Link(63, 2105856), Link(124, 2162688)])

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Is(+xs: List<&2, Jr.Spot>, +i: U32, +x: U32) -> Bool:
  Ro.is.one(Me.Read(Bs(xs), 0, i), x)

def reads(+xs: List<&2, Jr.Spot>, +i: U32, +x: U32, h: Yes(Is(xs, i, x))) -> {Me.Read(Bs(xs), 0, i) == Some{x} : Maybe<&2, U32>}:
  Ro.one(Me.Read(Bs(xs), 0, i), x, h)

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

def adr(+xs: List<&2, Jr.Spot>, +i: Nat, +a: U32, h: Yes(Is(xs, Ls.At(i), U32.shln(a, 3n))), g: Yes(Is(xs, U32.add(Ls.At(i), 1), 0)), k: Lr.Is(Ro.Nums(), Nt.Wd.adr{U32.to_nat(a)}, U32.shln(a, 3n), 0)) -> Ls.Has(Ro.Nums(), Nt.Wd.adr{U32.to_nat(a)}, Bs(xs), 0, i):
  (U32.shln(a, 3n), (0, (k, (reads(xs, Ls.At(i), U32.shln(a, 3n), h), reads(xs, U32.add(Ls.At(i), 1), 0, g)))))

def zero(+xs: List<&2, Jr.Spot>, +i: Nat, h: Yes(Is(xs, Ls.At(i), 0)), g: Yes(Is(xs, U32.add(Ls.At(i), 1), 0)), k: Lr.Is(Ro.Nums(), Nt.Wd.num{0n}, 0, 0)) -> Ls.Has(Ro.Nums(), Nt.Wd.num{0n}, Bs(xs), 0, i):
  (0, (0, (k, (reads(xs, Ls.At(i), 0, h), reads(xs, U32.add(Ls.At(i), 1), 0, g)))))

def bytes(+a: U32) -> {S.Bytes(U32.to_nat(a)) == Op.Left(a, 3n) : U32}:
  %Equal.sym(U32, S.Bytes(U32.to_nat(a)), Gr.U(Mn.T(3n, U32.to_nat(a))), Mn.bytes(U32.to_nat(a))) : {_ == Op.Left(a, 3n) : U32}
  %Mn.left(3n, U32.to_nat(a)) : {_ == Op.Left(a, 3n) : U32}
  %Equal.sym(U32, Gr.U(U32.to_nat(a)), a, Ar.as.nat(a)) : {Op.Left(_, 3n) == Op.Left(a, 3n) : U32}
  {==}

def points(+xs: List<&2, Jr.Spot>, +i: U32, +a: U32, h: Yes(Is(xs, i, Op.Left(a, 3n)))) -> {Me.Read(Bs(xs), 0, i) == Some{S.Bytes(U32.to_nat(a))} : Maybe<&2, U32>}:
  %Equal.sym(U32, S.Bytes(U32.to_nat(a)), Op.Left(a, 3n), bytes(a)) : {Me.Read(Bs(xs), 0, i) == Some{_} : Maybe<&2, U32>}
  reads(xs, i, Op.Left(a, 3n), h)

def Eng(+p: Nat) -> Hp.Eng:
  Hp.Eng{p, 100n, Nil{}}

def At(+a: U32) -> Nt.Wd:
  Nt.Wd.adr{U32.to_nat(a)}

def First.regs() -> Gc.Regs:
  Gc.Regs{1024n, U32.to_nat(263104), At(263168), At(263232), U32.to_nat(263170), U32.to_nat(263232), U32.to_nat(270336), Nt.Wd.num{0n}}

def First.olds() -> H.Spots():
  [Gc.Spot{U32.to_nat(263168), 2n}]

def Again.olds() -> H.Spots():
  [Gc.Spot{U32.to_nat(303104), 2n}]

def Here() -> Ss.Here:
  Ss.Here{Mem(), First.regs(), Eng(33n), Nil{}, First.olds()}

def flats() -> Ah.Flats(Mem(), 100n):
  (Nil{}, (Unit{}, ((Inl{({==}, {==})}, (Inl{({==}, {==})}, ((0n, ({==}, {==})), ((Inl{{==}}, (Unit{}, {==})), (0n, ({==}, {==})))))), (Inl{({==}, {==})}, ({==}, ({==}, {==}))))))

def flats.most() -> Ah.Flats(Mem(), N.Pages.most()):
  (Nil{}, (Unit{}, ((Inl{({==}, {==})}, (Inl{({==}, {==})}, ((0n, ({==}, {==})), ((Inl{{==}}, (Unit{}, {==})), (0n, ({==}, {==})))))), (Inl{({==}, {==})}, ({==}, ({==}, {==}))))))

def tight() -> Ss.Here.tight(Fix(), Here()):
  (((({==}, (Inl{({==}, ({==}, ({==}, (({==}, ({==}, ({==}, ({==}, {==})))), {==}))))}, ({==}, ({==}, ({==}, {==}))))), ((Unit{}, Unit{}), {==})), flats()), {==})

def bottom() -> Ss.Here.all(Here(), Ss.Call.trees(C()), [Ro.Bottom()]):
  (Inl{({==}, ({==}, ({==}, ({==}, Inr{Inr{({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))}}))))}, Unit{})

def Own() -> S.Space:
  S.Space{U32.to_nat(270336), U32.to_nat(303040), 1024n, U32.to_nat(303104), Gc.Regs{U32.to_nat(270336), U32.to_nat(303040), At(303104), At(303168), U32.to_nat(303106), U32.to_nat(303168), U32.to_nat(319488), Nt.Wd.num{0n}}, S.Lay{Nil{}, Again.olds()}}

def Cells() -> S.Cells:
  S.Cells{Mem(), First.olds(), Nil{}, [S.Lane{0n, Own()}]}

def fine() -> S.Cells.fine(Layout(), Cells()):
  ((({==}, Inl{({==}, ({==}, ({==}, (({==}, ({==}, ({==}, ({==}, {==})))), {==}))))}), Unit{}), (({==}, (({==}, Unit{}), (Unit{}, Unit{}))), {==}))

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

def again.place() -> {U32.is_eq(S.Bytes(U32.to_nat(270336)), 0) == False{} : Bool}:
  %Equal.sym(U32, S.Bytes(U32.to_nat(270336)), Op.Left(270336, 3n), bytes(270336)) : {U32.is_eq(_, 0) == False{} : Bool}
  {==}

def regs0() -> N.Check.regs(Layout(), 8n, Here(), Bs(Again()), Mem(), U32.to_nat(270336)):
  ({==}, ({==}, ({==}, ({==}, (again.b444(), (again.b445(), (again.b446(), (again.b447(), ({==}, (U32.to_nat(319488), ((reads(Again(), 28, 2555904, {==}), reads(Again(), 29, 0, {==})), (({==}, {==}), {==}))))))))))))

def check() -> N.Check.at(Prog(), Fix(), Cells(), Bs(Again()), Some{C()}, U32.to_nat(270336)):
  (Here(), (U32.to_nat(263169), (5, ([Ro.Bottom()], ((again.b508(), again.place()), (again.b442(), (reads(Again(), 443, 5, {==}), ({==}, ({==}, (tight(), (bottom(), (Unit{}, (regs0(), (({==}, ({==}, {==})), ({==}, {==})))))))))))))))

def regs() -> S.Space.at(Ro.Nums(), Bs(Again()), Own()):
  ((adr(Again(), 8n, 270336, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(Again(), 9n, 303040, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(Again(), 10n, 303104, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(Again(), 11n, 303168, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(Again(), 12n, 303106, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(Again(), 13n, 303168, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(Again(), 14n, 319488, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (zero(Again(), 15n, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), Unit{})))))))),
    (adr(Again(), 20n, 270336, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(Again(), 21n, 303104, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (zero(Again(), 22n, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), (adr(Again(), 25n, 303040, {==}, {==}, (({==}, Unit{}), ({==}, {==}))), adr(Again(), 27n, 1024, {==}, {==}, (({==}, Unit{}), ({==}, {==}))))))))

# What the law asks
# -----------------

def Vars() -> List<&2, U32>:
  Le.Puts([Le.Known{G.Rel(), 384}, Le.Known{G.Me(), 0}, Le.Known{G.Mode(), 0}, Le.Known{G.Piece(), Pt.Piece.of(3)}, Le.Known{G.Wish(), 2}], Sr.Zeros(90n))

def Read() -> Hr.Vals:
  Hr.Vals{0, 2162688, 0, 0, 0, 0, 0, 1, 0, 0, 3, 2424848, 100, 2162688, 2424320, 2424832, 2425344, 2425344, 0, 0, 2162688, 2424320, 2424832, 0, 0, 0}

def all() -> V2.All(Hr.Before(Read()), Ln.Areas(Ln.Halves(8n)), 0, Bs(Again())):
  ((reads(Again(), U32.add(384, G.At.last()), 0, {==}), {==}), ((reads(Again(), U32.add(384, G.At.ground()), 2162688, {==}), {==}), ((reads(Again(), U32.add(384, G.At.hole()), 0, {==}), {==}), ((reads(Again(), U32.add(384, G.At.many()), 0, {==}), {==}), ((reads(Again(), U32.add(384, G.At.used()), 0, {==}), {==}), ((reads(Again(), U32.add(384, U32.inc(G.At.used())), 0, {==}), {==}), ((reads(Again(), U32.add(384, G.At.away.now()), 0, {==}), {==}), ((reads(Again(), U32.add(384, G.At.epoch()), 1, {==}), {==}), ((reads(Again(), U32.add(384, G.At.mode()), 0, {==}), {==}), ((reads(Again(), U32.add(384, G.At.echo()), 0, {==}), {==}), ((reads(Again(), U32.add(384, G.At.class()), 3, {==}), {==}), ((reads(Again(), 24, 2424848, {==}), {==}), ((reads(Again(), G.Pages.all(), 100, {==}), {==}), ((reads(Again(), 16, 2162688, {==}), {==}), ((reads(Again(), 18, 2424320, {==}), {==}), ((reads(Again(), 20, 2424832, {==}), {==}), ((reads(Again(), 22, 2425344, {==}), {==}), ((reads(Again(), 26, 2425344, {==}), {==}), ((reads(Again(), 23, 0, {==}), {==}), ((reads(Again(), 27, 0, {==}), {==}), ((reads(Again(), G.Reg.start(), 2162688, {==}), {==}), ((reads(Again(), G.Reg.lim(), 2424320, {==}), {==}), ((reads(Again(), G.Reg.old(), 2424832, {==}), {==}), ((reads(Again(), G.Reg.gaps(), 0, {==}), {==}), ((reads(Again(), G.Reg.slide(), 0, {==}), {==}), ((reads(Again(), G.Host.stops(), 0, {==}), {==}), Unit{}))))))))))))))))))))))))))

def ready() -> Hr.Ready(Read(), Vars(), Bs(Again()), 8n, 0, 0, 0, Pt.Piece.of(3), 2):
  (({==}, {==}), ({==}, (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), all())))

def known() -> He.Reads(Read(), 0, Pt.Piece.of(3), U32.to_nat(270336), 0n, Nil{}, 3):
  ((Equal.sym(U32, S.Bytes(U32.to_nat(270336)), 2162688, bytes(270336)), {==}), ({==}, (({==}, {==}), (Inr{Inr{Inr{{==}}}}, ({==}, {==})))))

def before() -> Hp0.Before(Layout(), Mem(), First.olds(), Nil{}, Nil{}, U32.to_nat(270336), U32.to_nat(303040), 1024n, U32.to_nat(303104), U32.to_nat(270336), U32.to_nat(303040), At(303104), At(303168), U32.to_nat(303106), U32.to_nat(303168), U32.to_nat(319488), Nt.Wd.num{0n}, Nil{}, Again.olds(), U32.to_nat(270336), 0n, Nil{}, 0, 3):
  (fine(), ({==}, ({==}, ({==}, ((({==}, ({==}, Inl{{==}})), Unit{}), ({==}, ((Inr{{==}}, Unit{}), (Unit{}, (Unit{}, (Unit{}, ({==}, ({==}, (Unit{}, ({==}, ({==}, {==})))))))))))))))

def Shown.tree() -> Gc.Tree:
  Gc.Tree.con{Gc.Tree.leaf{Two()}, Gc.Tree.con{Re.Frames.tree(Nil{}), Gc.Tree.nil{}}}

def closed() -> Sh0.Closed(N.Shown.low(First.olds(), U32.to_nat(270336)), N.Shown.low(First.olds(), U32.to_nat(270336)), Mem()):
  ((Shown.tree(), ({==}, ({==}, (({==}, {==}), (({==}, ({==}, ({==}, ({==}, Inr{Inr{Inr{({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))}}})))), Unit{}))))), Unit{})

def held() -> Hm.Held(Mem(), C(), [Ro.Bottom()], Nil{}, First.olds(), U32.to_nat(270336), U32.to_nat(303040), 1024n, U32.to_nat(303104), Gc.Regs{U32.to_nat(270336), U32.to_nat(303040), At(303104), At(303168), U32.to_nat(303106), U32.to_nat(303168), U32.to_nat(319488), Nt.Wd.num{0n}}, Nil{}, Again.olds()):
  ((Inl{({==}, ({==}, ({==}, ({==}, Inr{Inr{Inr{({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))}}}))))}, Unit{}), (Unit{}, ((({==}, (0n, ({==}, ({==}, {==})))), {==}), Unit{})))

def memory() -> He.Memory(Layout(), Mem(), First.olds(), Nil{}, Nil{}, U32.to_nat(270336), U32.to_nat(303040), 1024n, U32.to_nat(303104), U32.to_nat(270336), U32.to_nat(303040), At(303104), At(303168), U32.to_nat(303106), U32.to_nat(303168), U32.to_nat(319488), Nt.Wd.num{0n}, Nil{}, Again.olds(), U32.to_nat(270336), 0n, Nil{}, 0, 3, C(), [Ro.Bottom()], Nil{}):
  (held(), (closed(), (flats.most(), (39n, ({==}, ({==}, {==}))))))

def arrays() -> Gc.And(Gc.And(Ls.Arrays(Nt.Mem.get(Mem(), Nt.Flat.at()), Ro.Nums(), Bs(Again())), S.Arrays.zero(Bs(Again()), Nt.Mem.get(Mem(), Nt.Flat.at()))), Hp.Ex(Nat, j => Gc.And({U32.to_nat(319488) == Nat.mul(j, Nt.Page.words()) : Nat}, Ls.Counts(True{}, Bs(Again()), 1, 16n, j)))):
  (((Unit{}, (1n, ({==}, ({==}, ({==}, ((reads(Again(), 36, 1, {==}), reads(Again(), 37, 0, {==})), (reads(Again(), 38, 1, {==}), reads(Again(), 39, 0, {==})))))))), Unit{}),
    (39n, ({==}, (100n, ({==}, ({==}, ({==}, ((reads(Again(), 32, 39, {==}), reads(Again(), 33, 0, {==})), (reads(Again(), 34, 100, {==}), reads(Again(), 35, 0, {==}))))))))))

def machine() -> He.Machine(Layout(), Mem(), First.olds(), Nil{}, Nil{}, U32.to_nat(270336), U32.to_nat(303040), 1024n, U32.to_nat(303104), U32.to_nat(270336), U32.to_nat(303040), At(303104), At(303168), U32.to_nat(303106), U32.to_nat(303168), U32.to_nat(319488), Nt.Wd.num{0n}, Nil{}, Again.olds(), U32.to_nat(270336), 0n, Nil{}, 0, 3, Sn.Bs(), Ro.Nums(), 4n, Ro.Marks(), Fix(), C(), C(), [Ro.Bottom()], Nil{}, 8n, Bs(Again())):
  ((regs(), (reads(Again(), 21, 0, {==}), reads(Again(), 57, 0, {==}))), (arrays(), check()))

# LEMMA: so the first lane comes into the last stop of the turn
def enters() -> He.Enters(Read(), Vars(), Bs(Again()), 8n, 0, 0, Pt.Piece.of(3), 2, Layout(), Mem(), First.olds(), Nil{}, Nil{}, U32.to_nat(270336), U32.to_nat(303040), 1024n, U32.to_nat(303104), U32.to_nat(270336), U32.to_nat(303040), At(303104), At(303168), U32.to_nat(303106), U32.to_nat(303168), U32.to_nat(319488), Nt.Wd.num{0n}, Nil{}, Again.olds(), U32.to_nat(270336), 0n, Nil{}, 0, 3, Sn.Bs(), Ro.Nums(), 4n, Ro.Marks(), Fix(), C(), C(), [Ro.Bottom()], Nil{}):
  He.enter(Read(), Vars(), Bs(Again()), 8n, 0, 0, Pt.Piece.of(3), 2, Layout(), Mem(), First.olds(), Nil{}, Nil{}, U32.to_nat(270336), U32.to_nat(303040), 1024n, U32.to_nat(303104), U32.to_nat(270336), U32.to_nat(303040), At(303104), At(303168), U32.to_nat(303106), U32.to_nat(303168), U32.to_nat(319488), Nt.Wd.num{0n}, Nil{}, Again.olds(), U32.to_nat(270336), 0n, Nil{}, 0, 3, Sn.Bs(), Ro.Nums(), 4n, Ro.Marks(), Fix(), C(), C(), [Ro.Bottom()], Nil{}, Gl.fine(Layout(), {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}), Hd.lays(), {==}, ready(), known(), before(), memory(), machine())

# and into one that is not the last: only this wish is another one. So a state with a checkpoint that a collection leaves (lanes_halt_join.bend) is there
def Vars.more() -> List<&2, U32>:
  Le.Puts([Le.Known{G.Rel(), 384}, Le.Known{G.Me(), 0}, Le.Known{G.Mode(), 0}, Le.Known{G.Piece(), Pt.Piece.of(3)}, Le.Known{G.Wish(), 1}], Sr.Zeros(90n))

def ready.more() -> Hr.Ready(Read(), Vars.more(), Bs(Again()), 8n, 0, 0, 0, Pt.Piece.of(3), 1):
  (({==}, {==}), ({==}, (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), all())))

def enters.more() -> He.Enters(Read(), Vars.more(), Bs(Again()), 8n, 0, 0, Pt.Piece.of(3), 1, Layout(), Mem(), First.olds(), Nil{}, Nil{}, U32.to_nat(270336), U32.to_nat(303040), 1024n, U32.to_nat(303104), U32.to_nat(270336), U32.to_nat(303040), At(303104), At(303168), U32.to_nat(303106), U32.to_nat(303168), U32.to_nat(319488), Nt.Wd.num{0n}, Nil{}, Again.olds(), U32.to_nat(270336), 0n, Nil{}, 0, 3, Sn.Bs(), Ro.Nums(), 4n, Ro.Marks(), Fix(), C(), C(), [Ro.Bottom()], Nil{}):
  He.enter(Read(), Vars.more(), Bs(Again()), 8n, 0, 0, Pt.Piece.of(3), 1, Layout(), Mem(), First.olds(), Nil{}, Nil{}, U32.to_nat(270336), U32.to_nat(303040), 1024n, U32.to_nat(303104), U32.to_nat(270336), U32.to_nat(303040), At(303104), At(303168), U32.to_nat(303106), U32.to_nat(303168), U32.to_nat(319488), Nt.Wd.num{0n}, Nil{}, Again.olds(), U32.to_nat(270336), 0n, Nil{}, 0, 3, Sn.Bs(), Ro.Nums(), 4n, Ro.Marks(), Fix(), C(), C(), [Ro.Bottom()], Nil{}, Gl.fine(Layout(), {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}), Hd.lays(), {==}, ready.more(), known(), before(), memory(), machine())

def more.way() -> {Hr0.Way(Read(), 0, 0, Pt.Piece.of(3), 1) == 0 : U32}:
  {==}
