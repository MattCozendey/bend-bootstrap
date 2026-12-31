# The laws of Beside (./lanes_jumps.bend) on states that are written down here
# =============================================================================
#
# As ./lanes_note_real.bend, with one more frame: the first lane has made two cells, the frame of a fork at the word 1024, and at 1026 the frame under which the call beside goes on. Both are on the bottom frame. The jump goes on
# under the second one. t is the entry that the lane has: its own work, whose record is at 1000 (True), or the offer with the record at 8, that another lane has (False); j is what that record says in the bank 0, and its value is 7.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/exp.bend as Ex
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_jumps.bend as J
import ./lanes_watch.bend as Wa
import ./lanes_jumps_real.bend as Jr
import ./lanes_now.bend as Nw
import ../../Shader/proofs/shader.bend as Sr
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_note_real.bend as R
import ./lanes_beside.bend as Bo
import ./lanes_beside_none.bend as Bn
import ./lanes_beside_alone.bend as Ba
import ./lanes_beside_gets.bend as Bg

# The memory
# ----------

def Under() -> Nt.Fn:
  Nt.Fn.rt{6n}

def Frame.under() -> Fl.Frame:
  Fl.Frame{Under(), Fl.Val.nil{}}

def Marks() -> Lw.Marks():
  [Lr.Mark{Nt.Fn.rt{0n}, R.Fork(), True{}, False{}}, Lr.Mark{Nt.Fn.rt{0n}, Under(), False{}, True{}}]

def Head.under() -> Nt.Wd:
  Nt.Wd.hdr{2n, Under()}

def Cell() -> List<&2, Nt.Wd>:
  [R.Head(), R.Ptr(2n), Head.under(), R.Ptr(2n)]

def Rec(t: Bool) -> U32:
  match t:
    case False{}:
      64
    case True{}:
      8000

def Phase(t: Bool) -> U32:
  match t:
    case False{}:
      1
    case True{}:
      3

def Lo(+w: Nt.Wd) -> U32:
  R.Lo(w)

def Hi(+w: Nt.Wd) -> U32:
  R.Hi(w)

def Mem.of(+t: Bool, +j: U32) -> List<&2, Nt.Wd>:
  R.Fill(2n, Con{R.Bottom(), Con{Nt.Wd.none{}, R.Fill(60n, Con{Nt.Wd.num{1n}, Con{R.Ptr(U32.to_nat(1024)), R.Fill(U32.to_nat(957), Con{Nt.Wd.num{24n}, Cell()})}})}})

def Buffers.of(+t: Bool, +j: U32) -> Mm.Buffers:
  Jr.Buffers([Jr.Spot{16, 8224}, Jr.Spot{18, 2104832}, Jr.Spot{20, 3801088}, Jr.Spot{22, 4325376}, Jr.Spot{24, 3801088}, Jr.Spot{26, 4325376}, Jr.Spot{28, 6291456}, Jr.Spot{40, 8192}, Jr.Spot{42, 3801088}, Jr.Spot{50, 2104832}, Jr.Spot{54, 8192},
      Jr.Spot{448, Rec(t)}, Jr.Spot{449, Phase(t)}, Jr.Spot{486, 8000}],
    [Jr.Spot{4, Lo(R.Bottom())}, Jr.Spot{5, Hi(R.Bottom())}, Jr.Spot{6, Lo(Nt.Wd.none{})}, Jr.Spot{7, Hi(Nt.Wd.none{})}, Jr.Spot{128, 1}, Jr.Spot{130, 8192}, Jr.Spot{131, Hi(R.Ptr(U32.to_nat(1024)))},
      Jr.Spot{2046, 24}, Jr.Spot{2048, Lo(R.Head())}, Jr.Spot{2049, 18305}, Jr.Spot{2050, 16}, Jr.Spot{2051, Hi(R.Ptr(2n))}, Jr.Spot{2052, Lo(Head.under())}, Jr.Spot{2053, 18306}, Jr.Spot{2054, 16}, Jr.Spot{2055, Hi(R.Ptr(2n))}, Jr.Spot{18, j}, Jr.Spot{20, 7}])

def wide.of(+t: Bool, +j: U32) -> Wa.Pages(Buffers.of(t, j), R.Pages()):
  {==}

# words that nobody asks for
def fill(+t: Bool, +j: U32, k: Nat, +i: Nat, +rest: List<&2, Nt.Wd>, +le: Gc.Le(Nat.add(k, i), Q.times2(13n, R.Pages())), h: Lw.Words(rest, Jr.Names(), Marks(), Buffers.of(t, j), 1, Nat.add(k, i))) -> Lw.Words(R.Fill(k, rest), Jr.Names(), Marks(), Buffers.of(t, j), 1, i):
  match k:
    case 0n:
      h
    case 1n++p:
      (Wa.blank(Jr.Names(), Marks(), Buffers.of(t, j), R.Pages(), i, {==}, wide.of(t, j), K.le.trans(1n+i, 1n+Nat.add(p, i), Q.times2(13n, R.Pages()), K.le.right(p, i), le)),
        fill(t, j, p, 1n+i, rest, Wa.up(z => Gc.Le(z, Q.times2(13n, R.Pages())), p, i, le), Wa.up(z => Lw.Words(rest, Jr.Names(), Marks(), Buffers.of(t, j), 1, z), p, i, h)))

def cell.of(+t: Bool, +j: U32) -> Lw.Words(Cell(), Jr.Names(), Marks(), Buffers.of(t, j), 1, U32.to_nat(1024)):
  ((Lo(R.Head()), (18305, ((Nt.Fn.rt{0n}, (({==}, {==}), ({==}, {==}))), ({==}, {==})))), ((16, (Hi(R.Ptr(2n)), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Lo(Head.under()), (18306, ((Nt.Fn.rt{0n}, (({==}, {==}), ({==}, {==}))), ({==}, {==})))), ((16, (Hi(R.Ptr(2n)), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))), Unit{}))))

def count(+t: Bool, +j: U32) -> Lw.Has(Jr.Names(), Marks(), Nt.Wd.num{1n}, Buffers.of(t, j), 1, 64n):
  (1, (0, ((({==}, Unit{}), ({==}, {==})), ({==}, {==}))))

def memory.of(+t: Bool, +j: U32) -> Lw.Words(Mem.of(t, j), Jr.Names(), Marks(), Buffers.of(t, j), 1, 0n):
  fill(t, j, 2n, 0n, Con{R.Bottom(), Con{Nt.Wd.none{}, R.Fill(60n, Con{Nt.Wd.num{1n}, Con{R.Ptr(U32.to_nat(1024)), R.Fill(U32.to_nat(957), Con{Nt.Wd.num{24n}, Cell()})}})}}, {==},
    ((Lo(R.Bottom()), (Hi(R.Bottom()), ((Nt.Fn.rt{0n}, (({==}, {==}), ({==}, {==}))), ({==}, {==})))), ((Lo(Nt.Wd.none{}), (Hi(Nt.Wd.none{}), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
      fill(t, j, 60n, 4n, Con{Nt.Wd.num{1n}, Con{R.Ptr(U32.to_nat(1024)), R.Fill(U32.to_nat(957), Con{Nt.Wd.num{24n}, Cell()})}}, {==},
        (count(t, j), ((8192, (Hi(R.Ptr(U32.to_nat(1024))), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
          fill(t, j, U32.to_nat(957), 66n, Con{Nt.Wd.num{24n}, Cell()}, {==}, ((24, (0, ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))), cell.of(t, j)))))))))

# The lane
# --------

def Space() -> S.Space:
  S.Space{U32.to_nat(1024), U32.to_nat(263104), U32.to_nat(1024), U32.to_nat(475136),
    Gc.Regs{U32.to_nat(1028), U32.to_nat(263104), Nt.Wd.adr{U32.to_nat(475136)}, Nt.Wd.adr{U32.to_nat(540672)}, U32.to_nat(475136), U32.to_nat(540672), U32.to_nat(786432), Nt.Wd.num{0n}}, S.Lay{[Gc.Spot{U32.to_nat(1026), 2n}, Gc.Spot{U32.to_nat(1024), 2n}], Nil{}}}

def Cells.of(+t: Bool, +j: U32) -> S.Cells:
  S.Cells{Mem.of(t, j), Nil{}, [Gc.Spot{8n, 6n}], [S.Lane{0n, Space()}]}

def adr(+t: Bool, +j: U32, +a: Nat, +i: Nat, z: {0 == Hi(Nt.Wd.adr{a}) : U32}, f: {Nt.Wd.fit(Nt.Wd.adr{a}) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}, h: W.Holds(Buffers.of(t, j), 0, Ls.At(i), Cd.Low8(a), 0)) -> Ls.Has(Jr.Names(), Nt.Wd.adr{a}, Buffers.of(t, j), 0, i):
  (Cd.Low8(a), (0, (((f, Unit{}), (Equal.sym(U32, Lr.Number(Jr.Names(), Cd.Word32.k{Cd.Low8(a)}), Cd.Low8(a), Ex.number.k(Jr.Names(), Cd.Low8(a))), z)), h)))

def zero(+t: Bool, +j: U32, +i: Nat, h: W.Holds(Buffers.of(t, j), 0, Ls.At(i), 0, 0)) -> Ls.Has(Jr.Names(), Nt.Wd.num{0n}, Buffers.of(t, j), 0, i):
  (0, (0, ((({==}, Unit{}), ({==}, {==})), h)))

def space.of(+t: Bool, +j: U32) -> S.Space.at(Jr.Names(), Buffers.of(t, j), Space()):
  ((adr(t, j, U32.to_nat(1028), 8n, {==}, {==}, ({==}, {==})), (adr(t, j, U32.to_nat(263104), 9n, {==}, {==}, ({==}, {==})), (adr(t, j, U32.to_nat(475136), 10n, {==}, {==}, ({==}, {==})), (adr(t, j, U32.to_nat(540672), 11n, {==}, {==}, ({==}, {==})), (adr(t, j, U32.to_nat(475136), 12n, {==}, {==}, ({==}, {==})),
    (adr(t, j, U32.to_nat(540672), 13n, {==}, {==}, ({==}, {==})), (adr(t, j, U32.to_nat(786432), 14n, {==}, {==}, ({==}, {==})), (zero(t, j, 15n, ({==}, {==})), Unit{})))))))),
    (adr(t, j, U32.to_nat(1024), 20n, {==}, {==}, ({==}, {==})), (adr(t, j, U32.to_nat(475136), 21n, {==}, {==}, ({==}, {==})), (zero(t, j, 22n, ({==}, {==})), (adr(t, j, U32.to_nat(263104), 25n, {==}, {==}, ({==}, {==})), adr(t, j, U32.to_nat(1024), 27n, {==}, {==}, ({==}, {==})))))))

def stands.of(+t: Bool, +j: U32) -> J.Stands(0n, Cells.of(t, j), Space(), Buffers.of(t, j)):
  (((({==}, Inl{({==}, (({==}, ({==}, ({==}, ({==}, {==})))), ({==}, (({==}, ({==}, ({==}, {==}))), {==}))))}), Unit{}), (({==}, (Unit{}, (({==}, Unit{}), Unit{}))), {==})), ({==}, (R.Pages(), ({==}, (wide.of(t, j), {==})))))

# the pointers to the two frames
def holds.of(+t: Bool, +j: U32) -> S.Holds(Mem.of(t, j), S.Space.lay(Space()), Nil{}, Re.Frames.tree([R.Frame()]), R.Ptr(U32.to_nat(1024))):
  Inl{({==}, ({==}, ({==}, ({==}, Inl{(Inr{Inl{({==}, {==})}}, (({==}, {==}), (({==}, ({==}, ({==}, ({==}, Inr{Inr{Inr{({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))}}})))), Unit{})))}))))}

def under.of(+t: Bool, +j: U32) -> S.Holds(Mem.of(t, j), S.Space.lay(Space()), Nil{}, Re.Frames.tree([Frame.under()]), R.Ptr(U32.to_nat(1026))):
  Inl{({==}, ({==}, ({==}, ({==}, Inl{(Inl{({==}, {==})}, (({==}, {==}), (({==}, ({==}, ({==}, ({==}, Inr{Inr{Inr{({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))}}})))), Unit{})))}))))}

# The task
# --------

def Beside() -> Nc.Beside:
  Nc.Beside{Fl.Code.eval{Fl.Atom.loc{0n}}, Fl.Val.nil{}, Nil{}, Frame.under(), Nil{}, Nil{}}

def Offer() -> S.Offer:
  S.Offer{R.Frame(), Beside()}

def Own() -> Maybe<&2, S.Own>:
  Some{S.Own{U32.to_nat(1000), Offer(), Nil{}}}

def Offers() -> List<&2, S.Entry>:
  [S.Entry{8n, Offer(), S.Phase.given{}, Nil{}}]

def KH() -> U32:
  Hi(R.Ptr(U32.to_nat(1026)))

# the lane has one entry and is in its frame. ready: the bits of the values that the lane has seen
def Vars(+t: Bool, +ready: U32) -> List<&2, U32>:
  R.Vars([Le.Known{G.Rel(), Jr.Rel()}, Le.Known{G.On(), 1}, Le.Known{G.Ent(), 1}, Le.Known{G.Fc(), 1}, Le.Known{G.Ripe(), 1}, Le.Known{G.Join(), 1}, Le.Known{G.Watch(), 8192}, Le.Known{G.Phase(), Phase(t)}, Le.Known{G.KL(), 8208}, Le.Known{G.KH(), KH()}, Le.Known{G.Ready(), ready},
    Le.Known{Ma.Two(), 8}, Le.Known{Ma.Fp(), 32}, Le.Known{Ma.Sp(), 1}])

def offered(+j: U32, +r: U32) -> J.Tracks(None{}, Offers(), Nil{}, False{}, True{}, Vars(False{}, r), Buffers.of(False{}, j), Jr.Names(), Marks(), 8n, Cells.of(False{}, j), Space()):
  (1n, ((({==}, ({==}, ({==}, (((Offers(), (Nil{}, ({==}, ({==}, (Unit{}, {==}))))), ({==}, (1n, ({==}, Inl{{==}})))), {==})))), ((8192, ({==}, ({==}, Inl{({==}, (1, ({==}, {==})))}))), (Unit{}, ((({==}, {==}), Unit{}), ((holds.of(False{}, j), Unit{}), (space.of(False{}, j), memory.of(False{}, j)))))))))

def owned() -> J.Tracks(Own(), Nil{}, Nil{}, True{}, True{}, Vars(True{}, 0), Buffers.of(True{}, 0), Jr.Names(), Marks(), 8n, Cells.of(True{}, 0), Space()):
  (1n, ((({==}, ({==}, ({==}, (((Nil{}, (Nil{}, ({==}, ({==}, (Unit{}, {==}))))), ({==}, (1n, ({==}, Inl{{==}})))), {==})))), ((8192, ({==}, ({==}, Inl{({==}, (3, ({==}, {==})))}))), (({==}, ({==}, {==})), (Unit{}, ((holds.of(True{}, 0), Unit{}), (space.of(True{}, 0), memory.of(True{}, 0)))))))))

def frame.of(+t: Bool, +j: U32) -> J.Beside.frame(Jr.Names(), Cells.of(t, j), Space(), Beside(), Nil{}, 8208, KH()):
  (R.Ptr(U32.to_nat(1026)), ((({==}, Unit{}), ({==}, {==})), under.of(t, j)))

def kept(+j: U32) -> J.Kept.in(Offers(), Cells.of(False{}, j), Buffers.of(False{}, j)):
  ((Inl{({==}, {==})}, (R.Pages(), ({==}, (wide.of(False{}, j), {==})))), Unit{})

# the walk ends at the second frame: the bottom one is at 16
def Walked() -> Le.Sets():
  [Le.Known{G.T(), 0}, Le.Known{G.T2(), 2054}, Le.Known{G.CL(), 16}, Le.Known{G.CH(), Hi(R.Ptr(2n))}, Le.Known{G.GL(), 8208}, Le.Known{G.GH(), KH()}, Le.Known{G.Came(), 1}]

def walks(+t: Bool, +j: U32, +r: U32) -> J.Walks(Vars(t, r), Buffers.of(t, j), Space(), 0n, 8208, KH(), 8208, KH()):
  (8192, (16, ({==}, ({==}, (Le.Puts(Walked(), J.Walk.vars(Vars(t, r), 8208, KH(), 16)), ({==}, ({==}, ({==}, ({==}, ({==}, (Walked(), ({==}, ({==}, {==})))))))))))))

# The laws on it
# --------------

# LEMMA: all premises of Beside.none.law hold when the record says 3
def none() -> J.Beside.Gone(None{}, Offers(), Nil{}, Vars(False{}, 0), Buffers.of(False{}, 3), Jr.Names(), Marks(), 8n, Cells.of(False{}, 3), Space(), 0):
  Bn.none.law()(0n)(None{})(Offers())(Nil{})(8n)(Offer())(Nil{})(Vars(False{}, 0))(Buffers.of(False{}, 3))(Jr.Names())(Marks())(8n)(Cells.of(False{}, 3))(Space())(8208)(KH())(8208)(KH())(0)(0)({==})({==})(({==}, {==}))(stands.of(False{}, 3))(
    offered(3, 0))(({==}, (24n, ({==}, ({==}, {==})))))({==})({==})({==})({==})(Inl{{==}})(kept(3))(walks(False{}, 3, 0))({==})({==})({==})

# LEMMA: all premises of Beside.alone.law hold when it says nothing yet
def alone() -> J.Beside.Taken([J.Beside.Self(8n, Offer(), Beside(), Nil{})], 0n, Vars(False{}, 0), Buffers.of(False{}, 0), Jr.Names(), Marks(), 8n, Cells.of(False{}, 0), Space()):
  Ba.alone.law()(0n)(Offers())(Nil{})(8n)(Offer())(Beside())(Nil{})(Vars(False{}, 0))(Buffers.of(False{}, 0))(Jr.Names())(Marks())(8n)(Cells.of(False{}, 0))(Space())(8208)(KH())(8208)(KH())(0)(0)(0)({==})({==})(({==}, {==}))(({==}, {==}))(stands.of(False{}, 0))(
    offered(0, 0))(({==}, (24n, ({==}, ({==}, {==})))))({==})({==})({==})({==})({==})({==})({==})(kept(0))(walks(False{}, 0, 0))(frame.of(False{}, 0))({==})({==})({==})({==})({==})(
      (0, (0, (0, (0, (8224, (2104832, (2104832, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))))))))))))

# LEMMA: all premises of Beside.gets.law hold when it says 2, and also when only the ready bit of the lane says so
def Gets(+j: U32, +r: U32) -> Type:
  J.Beside.Got(None{}, Offers(), Nil{}, 32n, 7, 0, 8208, KH(), Lo(Head.under()), Vars(False{}, r), Buffers.of(False{}, j), Jr.Names(), Marks(), 8n, Cells.of(False{}, j), Space(), 0)

def gets.of(+j: U32, +r: U32, here: J.Beside.Here(j, r, 0n), +says: S.Note.is(Buffers.of(False{}, j), 8n, 2, j), +bit: S.Vars.has(Vars(False{}, r), G.Ready(), r)) -> Gets(j, r):
  Bg.gets.law()(0n)(None{})(Offers())(Nil{})(8n)(Offer())(Beside())(Nil{})(Vars(False{}, r))(Buffers.of(False{}, j))(Jr.Names())(Marks())(8n)(Cells.of(False{}, j))(Space())(8208)(KH())(8208)(KH())(0)(j)(r)(32n)(7)(0)(Lo(Head.under()))({==})({==})(({==}, {==}))(({==}, {==}))(
    stands.of(False{}, j))(offered(j, r))(({==}, (24n, ({==}, ({==}, {==})))))({==})({==})({==})(Inl{{==}})({==})((({==}, {==}), ((4096, ({==}, {==})), ((4096, ({==}, {==})), ((4096, ({==}, {==})), (4096, ({==}, {==})))))))(kept(j))(walks(False{}, j, r))(frame.of(False{}, j))(says)(bit)(here)({==})({==})({==})

def gets.word() -> Gets(2, 0):
  gets.of(2, 0, {==}, {==}, {==})

def gets.bit() -> Gets(0, 1):
  gets.of(0, 1, {==}, {==}, {==})

# LEMMA: all premises of Beside.own.law hold when the lane does the work of an offer
def own() -> Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => Sigma<List<&2, Nt.Wd>, m => J.Runs(G.Beside(), Vars(True{}, 0), Buffers.of(True{}, 0), ws, u) & J.Tracks(Own(), Nil{}, Nil{}, False{}, False{}, ws, u, Jr.Names(), Marks(), 8n, S.Cells.with(Cells.of(True{}, 0), m), Space()) &
    J.Sets(Vars(True{}, 0), ws, J.Beside.vars()) & J.Writes(Buffers.of(True{}, 0), u, Nil{}, [J.Root(Space(), 0n), U32.inc(J.Root(Space(), 0n))])>>>:
  Bo.own.law()(0n)(U32.to_nat(1000))(Offer())(Nil{})(Vars(True{}, 0))(Buffers.of(True{}, 0))(Jr.Names())(Marks())(8n)(Cells.of(True{}, 0))(Space())(8208)(KH())(8208)(KH())({==})(stands.of(True{}, 0))(owned())({==})({==})({==})(walks(True{}, 0, 0))(frame.of(True{}, 0))

# The code on it
# --------------

# the variable i after Beside and Top.late, and the word i of the buffer b
def Var(+t: Bool, +j: U32, +r: U32, +i: U32) -> Maybe<&2, U32>:
  Jr.After(Me.Code.run(G.Seq(G.Beside(), G.Top.late()), 0, 0, 0, Vars(t, r), Buffers.of(t, j)), i)

def Word.after(e: Maybe<&2, Me.St>, +b: U32, +i: U32) -> Maybe<&2, U32>:
  match e:
    case None{}:
      None{}
    case Some{Me.St{_, u}}:
      Me.Read(u, b, i)

def Is(+t: Bool, +j: U32, +r: U32, +b: U32, +i: U32) -> Maybe<&2, U32>:
  Word.after(Me.Code.run(G.Seq(G.Beside(), G.Top.late()), 0, 0, 0, Vars(t, r), Buffers.of(t, j)), b, i)

# nobody gives the value: the entry is gone, and the jump goes on with the call
def none.run() -> Gc.And({Var(False{}, 3, 0, G.Ent()) == Some{0} : Maybe<&2, U32>}, Gc.And({Var(False{}, 3, 0, G.KL()) == Some{8208} : Maybe<&2, U32>}, {Var(False{}, 3, 0, G.Taken()) == Some{0} : Maybe<&2, U32>})):
  ({==}, ({==}, {==}))

# the first lane runs the call itself: the entry stays, in the phase 2, and it watches the second frame
def alone.run() -> Gc.And({Var(False{}, 0, 0, G.Ent()) == Some{1} : Maybe<&2, U32>}, Gc.And({Var(False{}, 0, 0, G.Watch()) == Some{8208} : Maybe<&2, U32>}, {Is(False{}, 0, 0, 0, 449) == Some{2} : Maybe<&2, U32>})):
  ({==}, ({==}, {==}))

# the value 7 goes to the second frame, for the word 2 and for the bit alone
def gets.run() -> Gc.And({Var(False{}, 2, 0, G.Taken()) == Some{1} : Maybe<&2, U32>}, Gc.And({Var(False{}, 2, 0, G.Ent()) == Some{0} : Maybe<&2, U32>}, Gc.And({Is(False{}, 2, 0, 0, 64) == Some{7} : Maybe<&2, U32>}, {Is(False{}, 2, 0, 0, 66) == Some{8208} : Maybe<&2, U32>}))):
  ({==}, ({==}, ({==}, {==})))

def gets.bit.run() -> Gc.And({Var(False{}, 0, 1, G.Taken()) == Some{1} : Maybe<&2, U32>}, {Is(False{}, 0, 1, 0, 64) == Some{7} : Maybe<&2, U32>}):
  ({==}, {==})

# the lane goes on with its own work, and watches the second frame
def own.run() -> Gc.And({Var(True{}, 0, 0, G.Ent()) == Some{1} : Maybe<&2, U32>}, Gc.And({Var(True{}, 0, 0, G.Watch()) == Some{8208} : Maybe<&2, U32>}, {Var(True{}, 0, 0, G.Join()) == Some{0} : Maybe<&2, U32>})):
  ({==}, ({==}, {==}))
