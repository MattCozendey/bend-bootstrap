# Adopt on a real state: a lane goes on in the place that another one left
# ========================================================================
#
# The premises of Trees.law of ./lanes_adopt_trees.bend and of Law of ./lanes_adopt_watched.bend hold together, in one memory. It is that of ./lanes_real_offer.bend, with one place more: from the word 2010 on a lane left
# its own work, with the record at 12100, and one offer, with the record at 2040. Both watch F, and F gets the value. The lane 1 goes on there.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as Uw
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/rel.bend as Rl
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slice_view.bend as Vw
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_jumps_real.bend as Jr
import ./lanes_show.bend as Sh
import ./lanes_shown.bend as Sn
import ../../Shader/proofs/shader.bend as Sr
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/lets.bend as L
import ./lanes_leave.bend as Lv
import ./lanes_areas_real.bend as Az
import ./lanes_adopt_trees.bend as At
import ./lanes_adopt_watched.bend as Aw
import ./lanes_real_offer.bend as Re
import ./lanes_adopt.bend as La
import ./lanes_links.bend as Ln
import ../../../../Compiler/Native/calls.bend as Nc
import ../../Machine/proofs/areas_eval.bend as V2
import ../../Machine/proofs/adopt_text.bend as X

# The place that was left
# -----------------------

def Place() -> Nat:
  2010n

def Other() -> Nat:
  2040n

def Left.s1() -> List<&2, Nt.Wd>:
  Con{Re.Frame(), Re.Raws(98n, Re.Tail.s12())}

# its words from 2012 on: the two frames, with the words of a record after each
def Left.s0() -> List<&2, Nt.Wd>:
  Con{Re.Frame(), Re.Raws(1n, Left.s1())}

def Mid.s0() -> List<&2, Nt.Wd>:
  Con{Re.Head(), Con{Re.Bottom(), Con{Re.Frame(), Re.Raws(9n, Left.s0())}}}

def Mid.s1() -> List<&2, Nt.Wd>:
  Re.Raws(511n, Con{Re.Frame(), Mid.s0()})

def Mid.s2() -> List<&2, Nt.Wd>:
  Re.Raws(47n, Con{Re.Kept(), Re.Raws(464n, Mid.s1())})

def Mid.s3() -> List<&2, Nt.Wd>:
  Re.Raws(512n, Mid.s2())

def Low() -> List<&2, Nt.Wd>:
  Con{Re.Count(), Con{Re.Frame(), Re.Raws(398n, Mid.s3())}}

def Mem() -> List<&2, Nt.Wd>:
  Re.Raws(2n, Con{Re.Done(), Con{Nt.Wd.none{}, Re.Raws(60n, Low())}})

def Cells() -> Mm.Buffer:
  Mm.Buffer{294912, Jr.Words([Jr.Spot{4, Re.Lo(Re.Done())}, Jr.Spot{5, Re.Hi(Re.Done())}, Jr.Spot{6, Re.Lo(Nt.Wd.none{})}, Jr.Spot{7, Re.Hi(Nt.Wd.none{})}, Jr.Spot{128, Re.Lo(Re.Count())}, Jr.Spot{129, Re.Hi(Re.Count())}, Jr.Spot{2046, Re.Lo(Re.Kept())}, Jr.Spot{2047, Re.Hi(Re.Kept())}, Jr.Spot{130, Re.Lo(Re.Frame())}, Jr.Spot{131, Re.Hi(Re.Frame())}, Jr.Spot{4000, Re.Lo(Re.Head())}, Jr.Spot{4001, Re.Head.high()},
    Jr.Spot{3998, Re.Lo(Re.Frame())}, Jr.Spot{3999, Re.Hi(Re.Frame())}, Jr.Spot{4002, Re.Lo(Re.Bottom())}, Jr.Spot{4003, Re.Hi(Re.Bottom())}, Jr.Spot{4004, Re.Lo(Re.Frame())}, Jr.Spot{4005, Re.Hi(Re.Frame())}, Jr.Spot{16514, Re.Lo(Re.Frame())}, Jr.Spot{16515, Re.Hi(Re.Frame())}, Jr.Spot{16512, Re.Lo(Re.Count())}, Jr.Spot{16513, Re.Hi(Re.Count())}, Jr.Spot{18430, Re.Lo(Re.Kept())}, Jr.Spot{18431, Re.Hi(Re.Kept())},
    Jr.Spot{24200, Re.Lo(Re.Frame())}, Jr.Spot{24201, Re.Hi(Re.Frame())}, Jr.Spot{24208, S.Bytes(Place())}, Jr.Spot{4020, 2}, Jr.Spot{4022, Re.Lo(Re.Frame())}, Jr.Spot{4023, Re.Hi(Re.Frame())}, Jr.Spot{4024, Re.Lo(Re.Frame())}, Jr.Spot{4025, Re.Hi(Re.Frame())}, Jr.Spot{4026, S.Bytes(Re.Id())}, Jr.Spot{4027, 3},
    Jr.Spot{4028, Re.Lo(Re.Frame())}, Jr.Spot{4029, Re.Hi(Re.Frame())}, Jr.Spot{4030, S.Bytes(Other())}, Jr.Spot{4031, 1}]), Tr.Tree.none{}}

def Bs() -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 3, Mm.Buffer{1024, Jr.Words([Jr.Spot{4, 8}]), Tr.Tree.none{}}), 1, Cells()), 2, Mm.Buffer{16384, Tr.Tree.none{}, Tr.Tree.none{}}), 0, Re.Control())

# The words of control
# --------------------

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def is.one(m: Maybe<&2, U32>, +x: U32) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{y}:
      U32.is_eq(y, x)

def Is(+i: U32, +x: U32) -> Bool:
  is.one(Me.Read(Bs(), 0, i), x)

def one(m: Maybe<&2, U32>, +x: U32, h: Yes(is.one(m, x))) -> {m == Some{x} : Maybe<&2, U32>}:
  match m h:
    case None{} z:
      Empty.absurd({None{} == Some{x} : Maybe<&2, U32>}, (%z : Bool.pick(Data, _, Empty, Unit); Unit{}))
    case Some{+y} e:
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, y, x, Uw.u32.eq(y, x, e))

def reads(+i: U32, +x: U32, h: Yes(Is(i, x))) -> {Me.Read(Bs(), 0, i) == Some{x} : Maybe<&2, U32>}:
  one(Me.Read(Bs(), 0, i), x, h)

def There(n: Nat, +start: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n++p:
      Bool.and(Me.Has(Re.Control(), U32.add(start, Gr.U(p))), There(p, start))

def Value(+i: U32) -> U32:
  U32{Mm.Buffer.word(Re.Control(), i)}

def some(q: Bool, +i: U32, e: {Me.Has(Re.Control(), i) == q : Bool}, h: Yes(q)) -> {Me.Read(Bs(), 0, i) == Some{Value(i)} : Maybe<&2, U32>}:
  %Equal.sym(Bool, Me.Has(Re.Control(), i), True{}, Equal.trans(Bool, Me.Has(Re.Control(), i), q, True{}, e, h)) : {Bool.pick(Maybe<&2, U32>, _, Some{Value(i)}, None{}) == Some{Value(i)} : Maybe<&2, U32>}
  {==}

def there(n: Nat, +start: U32, +h: Yes(There(n, start))) -> Vw.Words.there(n, Bs(), start):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +i = U32.add(start, Gr.U(p))
      ((Value(i), some(Me.Has(Re.Control(), i), i, {==}, K.and.l(Me.Has(Re.Control(), i), There(p, start), h))), there(p, start, K.and.r(Me.Has(Re.Control(), i), There(p, start), h)))

def V(+l: Nat) -> Mm.Buffers:
  Vw.Of(Bs(), Re.Start(l), 512n)

def Slice(+l: Nat) -> Bool:
  There(512n, Re.Start(l))

def view(+l: Nat, +h: Yes(Slice(l))) -> S.View.of(Bs(), l, 8n, V(l)):
  Vw.view(Bs(), Re.Start(l), 512n, {==}, {==}, there(512n, Re.Start(l), h))

def at(+l: Nat, +i: U32, +x: U32, +h: Yes(Slice(l)), lt: Yes(U32.is_lt(i, 512)), e: Yes(Is(U32.add(Re.Start(l), i), x))) -> {Me.Read(V(l), 0, i) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(V(l), 0, i), Me.Read(Bs(), 0, U32.add(Re.Start(l), i)), Some{x},
    Sc.word.at(V(l), Bs(), Re.Start(l), 512n, i, {==}, lt, K.p2.fst(Sc.Words.same(512n, V(l), Bs(), Re.Start(l)), K.P2({W.Size(V(l), 0) == Some{Gr.U(512n)} : Maybe<&2, U32>}, Sc.Shared.same(V(l), Bs())), view(l, h))), reads(U32.add(Re.Start(l), i), x, e))

# The words of the cells
# ----------------------

def Mems(n: Nat, +i: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n++p:
      Bool.and(Bool.and(Me.Has(Cells(), Ls.At(i)), Me.Has(Cells(), U32.add(Ls.At(i), 1))), Mems(p, 1n+i))

def Cell.value(+i: U32) -> U32:
  U32{Mm.Buffer.word(Cells(), i)}

def cell.some(q: Bool, +i: U32, e: {Me.Has(Cells(), i) == q : Bool}, h: Yes(q)) -> {Me.Read(Bs(), 1, i) == Some{Cell.value(i)} : Maybe<&2, U32>}:
  %Equal.sym(Bool, Me.Has(Cells(), i), True{}, Equal.trans(Bool, Me.Has(Cells(), i), q, True{}, e, h)) : {Bool.pick(Maybe<&2, U32>, _, Some{Cell.value(i)}, None{}) == Some{Cell.value(i)} : Maybe<&2, U32>}
  {==}

def Words(+ws: List<&2, Nt.Wd>, +i: Nat) -> Data:
  Lw.Words(ws, Re.Nums(), Re.Marks(), Bs(), 1, i)

def raws(n: Nat, +i: Nat, +ws: List<&2, Nt.Wd>, +h: Yes(Mems(n, i)), k: Words(ws, Re.Up(n, i))) -> Words(Re.Raws(n, ws), i):
  match n:
    case 0n:
      k
    case 1n++p:
      +a = Me.Has(Cells(), Ls.At(i))
      +b = Me.Has(Cells(), U32.add(Ls.At(i), 1))
      +c = K.and.l(Bool.and(a, b), Mems(p, 1n+i), h)
      ((Cell.value(Ls.At(i)), (Cell.value(U32.add(Ls.At(i), 1)), (Unit{}, (cell.some(a, Ls.At(i), {==}, K.and.l(a, b, c)), cell.some(b, U32.add(Ls.At(i), 1), {==}, K.and.r(a, b, c)))))),
        raws(p, 1n+i, ws, K.and.r(Bool.and(a, b), Mems(p, 1n+i), h), k))

def mem.done() -> Lw.Has(Re.Nums(), Re.Marks(), Re.Done(), Bs(), 1, 2n):
  (Re.Lo(Re.Done()), (Re.Hi(Re.Done()), ((Nt.Fn.rt{0n}, (({==}, {==}), ({==}, {==}))), ({==}, {==}))))

def mem.none() -> Lw.Has(Re.Nums(), Re.Marks(), Nt.Wd.none{}, Bs(), 1, 3n):
  (Re.Lo(Nt.Wd.none{}), (Re.Hi(Nt.Wd.none{}), ((({==}, Unit{}), ({==}, {==})), ({==}, {==}))))

def mem.ptr(+i: Nat, h: W.Holds(Bs(), 1, Ls.At(i), Re.Lo(Re.Frame()), Re.Hi(Re.Frame()))) -> Lw.Has(Re.Nums(), Re.Marks(), Re.Frame(), Bs(), 1, i):
  (Re.Lo(Re.Frame()), (Re.Hi(Re.Frame()), ((({==}, Unit{}), ({==}, {==})), h)))

def mem.bottom() -> Lw.Has(Re.Nums(), Re.Marks(), Re.Bottom(), Bs(), 1, 2001n):
  (Re.Lo(Re.Bottom()), (Re.Hi(Re.Bottom()), ((({==}, Unit{}), ({==}, {==})), ({==}, {==}))))

def mem.head() -> Lw.Has(Re.Nums(), Re.Marks(), Re.Head(), Bs(), 1, 2000n):
  (Re.Lo(Re.Head()), (Re.Head.high(), ((Nt.Fn.rt{0n}, (({==}, {==}), ({==}, {==}))), ({==}, {==}))))

def mem.count(+i: Nat, h: W.Holds(Bs(), 1, Ls.At(i), Re.Lo(Re.Count()), Re.Hi(Re.Count()))) -> Lw.Has(Re.Nums(), Re.Marks(), Re.Count(), Bs(), 1, i):
  (Re.Lo(Re.Count()), (Re.Hi(Re.Count()), ((({==}, Unit{}), ({==}, {==})), h)))

def mem.kept(+i: Nat, h: W.Holds(Bs(), 1, Ls.At(i), Re.Lo(Re.Kept()), Re.Hi(Re.Kept()))) -> Lw.Has(Re.Nums(), Re.Marks(), Re.Kept(), Bs(), 1, i):
  (Re.Lo(Re.Kept()), (Re.Hi(Re.Kept()), ((({==}, Unit{}), ({==}, {==})), h)))

def words.f0() -> Words(Re.Far.s0(), 12100n):
  (mem.ptr(12100n, ({==}, {==})), Unit{})

def words.f1() -> Words(Re.Far.s1(), 11776n):
  raws(324n, 11776n, Re.Far.s0(), {==}, words.f0())

def words.f2() -> Words(Re.Far.s2(), 11264n):
  raws(512n, 11264n, Re.Far.s1(), {==}, words.f1())

def words.f3() -> Words(Re.Far.s3(), 10752n):
  raws(512n, 10752n, Re.Far.s2(), {==}, words.f2())

def words.f4() -> Words(Re.Far.s4(), 10240n):
  raws(512n, 10240n, Re.Far.s3(), {==}, words.f3())

def words.f5() -> Words(Re.Far.s5(), 9728n):
  raws(512n, 9728n, Re.Far.s4(), {==}, words.f4())

def words.f6() -> Words(Re.Far.s6(), 9216n):
  raws(512n, 9216n, Re.Far.s5(), {==}, words.f5())

def words.e0() -> Words(Re.End.s0(), 9215n):
  (mem.kept(9215n, ({==}, {==})), words.f6())

def words.e1() -> Words(Re.End.s1(), 8703n):
  raws(512n, 8703n, Re.End.s0(), {==}, words.e0())

def words.t0() -> Words(Re.Tail.s0(), 8256n):
  (mem.count(8256n, ({==}, {==})), (mem.ptr(8257n, ({==}, {==})), raws(445n, 8258n, Re.End.s1(), {==}, words.e1())))

def words.t1() -> Words(Re.Tail.s1(), 7745n):
  raws(511n, 7745n, Re.Tail.s0(), {==}, words.t0())

def words.t2() -> Words(Re.Tail.s2(), 7233n):
  raws(512n, 7233n, Re.Tail.s1(), {==}, words.t1())

def words.t3() -> Words(Re.Tail.s3(), 6721n):
  raws(512n, 6721n, Re.Tail.s2(), {==}, words.t2())

def words.t4() -> Words(Re.Tail.s4(), 6209n):
  raws(512n, 6209n, Re.Tail.s3(), {==}, words.t3())

def words.t5() -> Words(Re.Tail.s5(), 5697n):
  raws(512n, 5697n, Re.Tail.s4(), {==}, words.t4())

def words.t6() -> Words(Re.Tail.s6(), 5185n):
  raws(512n, 5185n, Re.Tail.s5(), {==}, words.t5())

def words.t7() -> Words(Re.Tail.s7(), 4673n):
  raws(512n, 4673n, Re.Tail.s6(), {==}, words.t6())

def words.t8() -> Words(Re.Tail.s8(), 4161n):
  raws(512n, 4161n, Re.Tail.s7(), {==}, words.t7())

def words.t9() -> Words(Re.Tail.s9(), 3649n):
  raws(512n, 3649n, Re.Tail.s8(), {==}, words.t8())

def words.t10() -> Words(Re.Tail.s10(), 3137n):
  raws(512n, 3137n, Re.Tail.s9(), {==}, words.t9())

def words.t11() -> Words(Re.Tail.s11(), 2625n):
  raws(512n, 2625n, Re.Tail.s10(), {==}, words.t10())

def words.t12() -> Words(Re.Tail.s12(), 2113n):
  raws(512n, 2113n, Re.Tail.s11(), {==}, words.t11())

def words.left() -> Words(Left.s0(), 2012n):
  (mem.ptr(2012n, ({==}, {==})), raws(1n, 2013n, Left.s1(), {==}, (mem.ptr(2014n, ({==}, {==})), raws(98n, 2015n, Re.Tail.s12(), {==}, words.t12()))))

def words.m0() -> Words(Mid.s0(), 2000n):
  (mem.head(), (mem.bottom(), (mem.ptr(2002n, ({==}, {==})), raws(9n, 2003n, Left.s0(), {==}, words.left()))))

def words.m1() -> Words(Mid.s1(), 1488n):
  raws(511n, 1488n, Con{Re.Frame(), Mid.s0()}, {==}, (mem.ptr(1999n, ({==}, {==})), words.m0()))

def words.m2() -> Words(Mid.s2(), 976n):
  raws(47n, 976n, Con{Re.Kept(), Re.Raws(464n, Mid.s1())}, {==}, (mem.kept(1023n, ({==}, {==})), raws(464n, 1024n, Mid.s1(), {==}, words.m1())))

def words.m3() -> Words(Mid.s3(), 464n):
  raws(512n, 464n, Mid.s2(), {==}, words.m2())

def words.low() -> Words(Low(), 64n):
  (mem.count(64n, ({==}, {==})), (mem.ptr(65n, ({==}, {==})), raws(398n, 66n, Mid.s3(), {==}, words.m3())))

def memory() -> Words(Mem(), 0n):
  raws(2n, 0n, Con{Re.Done(), Con{Nt.Wd.none{}, Re.Raws(60n, Low())}}, {==}, (mem.done(), (mem.none(), raws(60n, 4n, Low(), {==}, words.low()))))

# What they hold
# --------------

def frame.of(+y: S.Lay, e: {y == Re.Lay() : S.Lay}) -> S.Holds(Mem(), y, Re.Shown(), Rl.Frames.tree([Sn.Fr()]), Re.Frame()):
  %Equal.sym(S.Lay, y, Re.Lay(), e) : S.Holds(Mem(), _, Re.Shown(), Rl.Frames.tree([Sn.Fr()]), Re.Frame())
  Inl{({==}, ({==}, ({==}, ({==}, Inr{Inr{Inl{(Inl{({==}, {==})}, ({==}, (({==}, {==}), (({==}, ({==}, ({==}, ({==}, Inr{Inr{Inr{({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))}}})))), Unit{}))))}}}))))}

def frame.at(+a: Nat, e: {Nt.Mem.get(Mem(), a) == Re.Frame() : Nt.Wd}) -> S.Holds(Mem(), Re.Lay(), Re.Shown(), Rl.Frames.tree([Sn.Fr()]), Nt.Mem.get(Mem(), a)):
  %Equal.sym(Nt.Wd, Nt.Mem.get(Mem(), a), Re.Frame(), e) : S.Holds(Mem(), Re.Lay(), Re.Shown(), Rl.Frames.tree([Sn.Fr()]), _)
  frame.of(Re.Lay(), {==})

# Adopt
# -----

def Ones() -> Lv.Ones():
  [Lv.One{Re.Lo(Re.Frame()), Re.Hi(Re.Frame()), S.Bytes(Re.Id()), 3}, Lv.One{Re.Lo(Re.Frame()), Re.Hi(Re.Frame()), S.Bytes(Other()), 1}]

# the value is in the frame at 64
def Vars() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 384}, L.Known{G.Base(), 512}, L.Known{Ma.Fp(), 64}, L.Known{G.KL(), 5}, L.Known{G.KH(), 3}], Sr.Zeros(90n))

def free(+a: Nat, x: {Me.Read(Bs(), 1, U32.add(Ls.At(a), 0)) == Some{0} : Maybe<&2, U32>}, y: {Me.Read(Bs(), 1, U32.add(Ls.At(a), 1)) == Some{0} : Maybe<&2, U32>}) -> Lv.Free.at(Bs(), a):
  ((0, x), (0, y))

# it runs, and the memory after it is that of At.After
def runs() -> Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Adopt()), 1, 0, 0, Vars(), Bs()) == Some{Me.St{L.Puts(V2.Un(X.Sets(Lv.Ents(Ones()), Ar.Num{Re.Hi(Re.Frame())}, Re.Lo(Re.Head())), X.Areas(Ln.Halves(8n), Re.Id(), Place(), 8256n, 64n, 2000n, Lv.Ents(Ones()))), Vars()), cs}} : Maybe<&2, Me.St>},
    Gc.And(La.Adopted(cs, 8n, 1n, 8256n, 64n, 2000n, 5, 3, Re.Hi(Re.Frame()), 1, Re.Id(), Ones()), Gc.And(Lw.Words(At.After(Ones(), Mem(), Place(), 8256n), Re.Nums(), Re.Marks(), cs, 1, 0n), {W.Size(cs, 1) == W.Size(Bs(), 1) : Maybe<&2, U32>})))):
  At.trees()(Vars())(Bs())(8n)(1n)(1)(Re.Id())(Place())(8256n)(64n)(2000n)(5)(3)(Re.Hi(Re.Frame()))(Re.Lo(Re.Head()))(1)(V(1n))(Ones())(Mem())(Re.Nums())(Re.Marks())(18n)({==})({==})(memory())({==})({==})({==})({==})(({==}, {==}))(Az.adopt())({==})(({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))(view(1n, {==}))({==})(at(1n, 431, 1, {==}, {==}, {==}))(at(1n, 486, S.Bytes(Re.Id()), {==}, {==}, {==}))(at(1n, 54, 73728, {==}, {==}, {==}))({==})({==})(({==}, {==}))({==})((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))((0, (0, (0, (0, (at(1n, 128, 0, {==}, {==}, {==}), (at(1n, 129, 0, {==}, {==}, {==}), (at(1n, 130, 0, {==}, {==}, {==}), at(1n, 131, 0, {==}, {==}, {==})))))))))((((Re.Lo(Re.Frame()), {==}), (Re.Hi(Re.Frame()), {==})), (free(8258n, {==}, {==}), (free(8259n, {==}, {==}), (free(8260n, {==}, {==}), (free(8261n, {==}, {==}), (free(8262n, {==}, {==}), (free(8263n, {==}, {==}), (free(8264n, {==}, {==}), Unit{})))))))))

# The frames that it watches
# --------------------------

def Lanes() -> List<&2, S.Lane>:
  [S.Lane{0n, Re.Root()}, S.Lane{1n, Re.Help()}]

# the own work: a call beside that goes on with F
def Work() -> S.Offer:
  S.Offer{Sn.Fr(), Nc.Beside{Fl.Code.jump{Sn.H(), Nil{}}, Fl.Val.nil{}, Nil{}, Sn.Fr(), Nil{}, Nil{}}}

def Offer() -> S.Entry:
  S.Entry{Other(), Sn.Off(), S.Phase.given{}, Nil{}}

def fine() -> S.Cells.fine(Re.Layout(), S.Cells{Mem(), Re.Shown(), Az.Notes.left(), Lanes()}):
  ((({==}, Inl{({==}, ({==}, ({==}, (({==}, ({==}, ({==}, {==}))), {==}))))}), (({==}, Inl{({==}, ({==}, ({==}, (({==}, ({==}, ({==}, {==}))), {==}))))}), Unit{})),
    (({==}, (({==}, Unit{}), (({==}, ({==}, ({==}, Unit{}))), ({==}, ({==}, ({==}, Unit{})))))), {==}))

# what is in the place that was left
def left() -> Aw.Left(Mem(), Re.Shown(), Az.Notes.left(), Lanes(), Bs(), Place(), Aw.Side(Work()), Nil{}, [Offer()]):
  (({==}, frame.at(2012n, {==})), (({==}, frame.at(2014n, {==})), (({==}, {==}), Unit{})))

def watches() -> S.Watched.at(S.Watched.own(Some{S.Own{Re.Id(), Work(), Nil{}}}, False{}, S.Watched.entries([Offer()], Nil{})), At.After(Ones(), Mem(), Place(), 8256n), Re.Lay(), Re.Shown(), 8257n):
  Aw.watched()(Re.Layout())(Mem())(Re.Shown())(Az.Notes.left())(Lanes())(Bs())(Place())(Re.Id())(Work())(Nil{})([Offer()])(Ones())(1n)(9216n)(12000n)(8256n)(13000n)(Sh.Regs.empty(64n, 9216n, 12000n, 13000n, U32.to_nat(73728), Nt.Wd.num{0n}))(Nil{})(Nil{})({==})(fine())({==})({==})(left())
