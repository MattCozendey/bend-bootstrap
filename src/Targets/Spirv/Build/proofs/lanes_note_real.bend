# The laws of ./lanes_jumps.bend that speak of a fork: a state that there is
# =========================================================================
#
# The first lane, whose nursery is from the word 1024 on. It has made one cell there: a frame of the function g, which is a fork, on the bottom frame. The buffer of the cells
# has 96 pages. The word 65 of the memory, the first of the watched frames, points to this frame. The word 64 says whether the lane watches it (q), and the word 1023 that a collection
# may keep 24 words. The words 8 to 13 are a note, the record of an offer.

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
import ./lanes_note_run.bend as Nr
import ./lanes_jumps_real.bend as Jr
import ./lanes_now.bend as Nw
import ../../Shader/proofs/shader.bend as Sr

# The memory
# ----------

def Fork() -> Nt.Fn:
  Nt.Fn.rt{5n}

def Frame() -> Fl.Frame:
  Fl.Frame{Fork(), Fl.Val.nil{}}

def Marks() -> Lw.Marks():
  [Lr.Mark{Nt.Fn.rt{0n}, Fork(), True{}, False{}}]

def Head() -> Nt.Wd:
  Nt.Wd.hdr{2n, Fork()}

def Bottom() -> Nt.Wd:
  Nt.Wd.hdr{2n, Nt.Fn.rt{0n}}

def Ptr(+a: Nat) -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, False{}}

def Fill(n: Nat, rest: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  match n:
    case 0n:
      rest
    case 1n+p:
      Con{Nt.Wd.raw{Nil{}}, Fill(p, rest)}

def Cell() -> List<&2, Nt.Wd>:
  [Head(), Ptr(2n)]

# whether the frame is watched
def Count(q: Bool) -> Nat:
  match q:
    case False{}:
      0n
    case True{}:
      1n

def Lo.count(q: Bool) -> U32:
  match q:
    case False{}:
      0
    case True{}:
      1

# the first entry in the slice: the own work, whose record is at 1000, or the offer with the record at 8, whose call beside the lane runs itself
def Rec(q: Bool) -> U32:
  match q:
    case False{}:
      8000
    case True{}:
      64

def Phase(q: Bool) -> U32:
  match q:
    case False{}:
      3
    case True{}:
      2

def Vars(us: Le.Sets()) -> List<&2, U32>:
  Le.Puts(us, Sr.Zeros(Nat.add(U32.to_nat(G.Vars()), 2n)))

def Mem.of(+q: Bool) -> List<&2, Nt.Wd>:
  Fill(2n, Con{Bottom(), Con{Nt.Wd.none{}, Fill(60n, Con{Nt.Wd.num{Count(q)}, Con{Ptr(U32.to_nat(1024)), Fill(U32.to_nat(957), Con{Nt.Wd.num{24n}, Cell()})}})}})

def Lo(+w: Nt.Wd) -> U32:
  Lr.Lo(Jr.Names(), Cd.Wd.ref(w))

def Hi(+w: Nt.Wd) -> U32:
  Lr.Hi(Jr.Names(), Cd.Wd.ref(w))

def Buffers.of(+q: Bool) -> Mm.Buffers:
  Jr.Buffers([Jr.Spot{16, 8208}, Jr.Spot{18, 2104832}, Jr.Spot{20, 3801088}, Jr.Spot{22, 4325376}, Jr.Spot{24, 3801088}, Jr.Spot{26, 4325376}, Jr.Spot{28, 6291456}, Jr.Spot{40, 8192}, Jr.Spot{42, 3801088}, Jr.Spot{50, 2104832}, Jr.Spot{54, 8192},
      Jr.Spot{448, Rec(q)}, Jr.Spot{449, Phase(q)}, Jr.Spot{486, 8000}],
    [Jr.Spot{4, Lo(Bottom())}, Jr.Spot{5, Hi(Bottom())}, Jr.Spot{6, Lo(Nt.Wd.none{})}, Jr.Spot{7, Hi(Nt.Wd.none{})}, Jr.Spot{128, Lo.count(q)}, Jr.Spot{130, 8192}, Jr.Spot{131, Hi(Ptr(U32.to_nat(1024)))},
      Jr.Spot{2046, 24}, Jr.Spot{2048, Lo(Head())}, Jr.Spot{2049, 18305}, Jr.Spot{2050, 16}, Jr.Spot{2051, Hi(Ptr(2n))}])

def Pages() -> Nat:
  96n

def wide.of(+q: Bool) -> Wa.Pages(Buffers.of(q), Pages()):
  {==}

# words that nobody asks for
def fill(+q: Bool, k: Nat, +i: Nat, +rest: List<&2, Nt.Wd>, +le: Gc.Le(Nat.add(k, i), Q.times2(13n, Pages())), h: Lw.Words(rest, Jr.Names(), Marks(), Buffers.of(q), 1, Nat.add(k, i))) -> Lw.Words(Fill(k, rest), Jr.Names(), Marks(), Buffers.of(q), 1, i):
  match k:
    case 0n:
      h
    case 1n++p:
      (Wa.blank(Jr.Names(), Marks(), Buffers.of(q), Pages(), i, {==}, wide.of(q), K.le.trans(1n+i, 1n+Nat.add(p, i), Q.times2(13n, Pages()), K.le.right(p, i), le)),
        fill(q, p, 1n+i, rest, Wa.up(z => Gc.Le(z, Q.times2(13n, Pages())), p, i, le), Wa.up(z => Lw.Words(rest, Jr.Names(), Marks(), Buffers.of(q), 1, z), p, i, h)))

def cell.of(+q: Bool) -> Lw.Words(Cell(), Jr.Names(), Marks(), Buffers.of(q), 1, U32.to_nat(1024)):
  ((Lo(Head()), (18305, ((Nt.Fn.rt{0n}, (({==}, {==}), ({==}, {==}))), ({==}, {==})))), ((16, (Hi(Ptr(2n)), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))), Unit{}))

def count(q: Bool) -> Lw.Has(Jr.Names(), Marks(), Nt.Wd.num{Count(q)}, Buffers.of(q), 1, 64n):
  match q:
    case False{}:
      (0, (0, ((({==}, Unit{}), ({==}, {==})), ({==}, {==}))))
    case True{}:
      (1, (0, ((({==}, Unit{}), ({==}, {==})), ({==}, {==}))))

def memory.of(+q: Bool) -> Lw.Words(Mem.of(q), Jr.Names(), Marks(), Buffers.of(q), 1, 0n):
  fill(q, 2n, 0n, Con{Bottom(), Con{Nt.Wd.none{}, Fill(60n, Con{Nt.Wd.num{Count(q)}, Con{Ptr(U32.to_nat(1024)), Fill(U32.to_nat(957), Con{Nt.Wd.num{24n}, Cell()})}})}}, {==},
    ((Lo(Bottom()), (Hi(Bottom()), ((Nt.Fn.rt{0n}, (({==}, {==}), ({==}, {==}))), ({==}, {==})))), ((Lo(Nt.Wd.none{}), (Hi(Nt.Wd.none{}), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
      fill(q, 60n, 4n, Con{Nt.Wd.num{Count(q)}, Con{Ptr(U32.to_nat(1024)), Fill(U32.to_nat(957), Con{Nt.Wd.num{24n}, Cell()})}}, {==},
        (count(q), ((8192, (Hi(Ptr(U32.to_nat(1024))), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
          fill(q, U32.to_nat(957), 66n, Con{Nt.Wd.num{24n}, Cell()}, {==}, ((24, (0, ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))), cell.of(q)))))))))

# The lane
# --------

def Space() -> S.Space:
  S.Space{U32.to_nat(1024), U32.to_nat(263104), U32.to_nat(1024), U32.to_nat(475136),
    Gc.Regs{U32.to_nat(1026), U32.to_nat(263104), Nt.Wd.adr{U32.to_nat(475136)}, Nt.Wd.adr{U32.to_nat(540672)}, U32.to_nat(475136), U32.to_nat(540672), U32.to_nat(786432), Nt.Wd.num{0n}}, S.Lay{[Gc.Spot{U32.to_nat(1024), 2n}], Nil{}}}

def Cells.of(+q: Bool) -> S.Cells:
  S.Cells{Mem.of(q), Nil{}, [Gc.Spot{8n, 6n}], [S.Lane{0n, Space()}]}

def adr(+q: Bool, +a: Nat, +i: Nat, z: {0 == Hi(Nt.Wd.adr{a}) : U32}, f: {Nt.Wd.fit(Nt.Wd.adr{a}) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}, h: W.Holds(Buffers.of(q), 0, Ls.At(i), Cd.Low8(a), 0)) -> Ls.Has(Jr.Names(), Nt.Wd.adr{a}, Buffers.of(q), 0, i):
  (Cd.Low8(a), (0, (((f, Unit{}), (Equal.sym(U32, Lr.Number(Jr.Names(), Cd.Word32.k{Cd.Low8(a)}), Cd.Low8(a), Ex.number.k(Jr.Names(), Cd.Low8(a))), z)), h)))

def zero(+q: Bool, +i: Nat, h: W.Holds(Buffers.of(q), 0, Ls.At(i), 0, 0)) -> Ls.Has(Jr.Names(), Nt.Wd.num{0n}, Buffers.of(q), 0, i):
  (0, (0, ((({==}, Unit{}), ({==}, {==})), h)))

def space.of(+q: Bool) -> S.Space.at(Jr.Names(), Buffers.of(q), Space()):
  ((adr(q, U32.to_nat(1026), 8n, {==}, {==}, ({==}, {==})), (adr(q, U32.to_nat(263104), 9n, {==}, {==}, ({==}, {==})), (adr(q, U32.to_nat(475136), 10n, {==}, {==}, ({==}, {==})), (adr(q, U32.to_nat(540672), 11n, {==}, {==}, ({==}, {==})), (adr(q, U32.to_nat(475136), 12n, {==}, {==}, ({==}, {==})),
    (adr(q, U32.to_nat(540672), 13n, {==}, {==}, ({==}, {==})), (adr(q, U32.to_nat(786432), 14n, {==}, {==}, ({==}, {==})), (zero(q, 15n, ({==}, {==})), Unit{})))))))),
    (adr(q, U32.to_nat(1024), 20n, {==}, {==}, ({==}, {==})), (adr(q, U32.to_nat(475136), 21n, {==}, {==}, ({==}, {==})), (zero(q, 22n, ({==}, {==})), (adr(q, U32.to_nat(263104), 25n, {==}, {==}, ({==}, {==})), adr(q, U32.to_nat(1024), 27n, {==}, {==}, ({==}, {==})))))))

def stands.of(+q: Bool) -> J.Stands(0n, Cells.of(q), Space(), Buffers.of(q)):
  (((({==}, Inl{({==}, (({==}, ({==}, {==})), ({==}, (({==}, ({==}, ({==}, {==}))), {==}))))}), Unit{}), (({==}, (Unit{}, (({==}, Unit{}), Unit{}))), {==})), ({==}, (Pages(), ({==}, (wide.of(q), {==})))))

# the pointer to the frame
def holds.of(+q: Bool) -> S.Holds(Mem.of(q), S.Space.lay(Space()), Nil{}, Re.Frames.tree([Frame()]), Ptr(U32.to_nat(1024))):
  Inl{({==}, ({==}, ({==}, ({==}, Inl{(Inl{({==}, {==})}, (({==}, {==}), (({==}, ({==}, ({==}, ({==}, Inr{Inr{Inr{({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))}}})))), Unit{})))}))))}

def word.of(+q: Bool) -> J.Frame.word(Jr.Names(), Cells.of(q), Space(), Frame(), Nil{}, 8192, Hi(Ptr(U32.to_nat(1024)))):
  (Ptr(U32.to_nat(1024)), ((({==}, Unit{}), ({==}, {==})), holds.of(q)))

# the lane that watches nothing, and has its own work
# ---------------------------------------------------

def Mem() -> List<&2, Nt.Wd>:
  Mem.of(False{})

def Buffers() -> Mm.Buffers:
  Buffers.of(False{})

def Cells() -> S.Cells:
  Cells.of(False{})

def memory() -> Lw.Words(Mem(), Jr.Names(), Marks(), Buffers(), 1, 0n):
  memory.of(False{})

def space() -> S.Space.at(Jr.Names(), Buffers(), Space()):
  space.of(False{})

def stands() -> J.Stands(0n, Cells(), Space(), Buffers()):
  stands.of(False{})

def holds() -> S.Holds(Mem(), S.Space.lay(Space()), Nil{}, Re.Frames.tree([Frame()]), Ptr(U32.to_nat(1024))):
  holds.of(False{})

def word() -> J.Frame.word(Jr.Names(), Cells(), Space(), Frame(), Nil{}, 8192, Hi(Ptr(U32.to_nat(1024)))):
  word.of(False{})

# Note and Pushed
# ---------------
# It has no entry yet.

def Note.vars() -> List<&2, U32>:
  Vars([Le.Known{G.Rel(), Jr.Rel()}, Le.Known{G.On(), 1}, Le.Known{G.Mode(), G.Mode.many()}, Le.Known{G.Watch(), 4294967295}, Le.Known{G.KL(), 8192}, Le.Known{G.KH(), Hi(Ptr(U32.to_nat(1024)))}, Le.Known{Ma.RL(), 8192}, Le.Known{Ma.RH(), Hi(Ptr(U32.to_nat(1024)))}, Le.Known{Ma.Sp(), 1}])

def none() -> J.Tracks(None{}, Nil{}, Nil{}, False{}, False{}, Note.vars(), Buffers(), Jr.Names(), Marks(), 8n, Cells(), Space()):
  (0n, ((({==}, ({==}, ({==}, (((Nil{}, (Nil{}, ({==}, ({==}, (Unit{}, {==}))))), ({==}, (0n, ({==}, Inl{{==}})))), {==})))), (({==}, {==}), (Unit{}, (Unit{}, (Unit{}, (space(), memory()))))))))

def note() -> Gc.And({List.length(&2, U32, Note.vars()) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, Gc.And(J.Room(None{}, Nil{}, Nil{}), Gc.And(J.Stands(0n, Cells(), Space(), Buffers()),
  Gc.And(J.Tracks(None{}, Nil{}, Nil{}, False{}, False{}, Note.vars(), Buffers(), Jr.Names(), Marks(), 8n, Cells(), Space()), Gc.And(Nw.Room.now(Mem(), Space(), 0n), Gc.And(S.Vars.has(Note.vars(), G.KL(), 8192), Gc.And(S.Vars.has(Note.vars(), G.KH(), Hi(Ptr(U32.to_nat(1024)))),
    Gc.And(S.Vars.has(Note.vars(), G.Again(), 0), J.Frame.word(Jr.Names(), Cells(), Space(), Frame(), Nil{}, 8192, Hi(Ptr(U32.to_nat(1024)))))))))))):
  ({==}, (({==}, {==}), (stands(), (none(), (({==}, (24n, ({==}, ({==}, {==})))), ({==}, ({==}, ({==}, word()))))))))

# the fork is noted there: one more entry is the answer of the run
def Entries(e: Maybe<&2, Me.St>) -> Maybe<&2, U32>:
  match e:
    case None{}:
      None{}
    case Some{Me.St{vs, _}}:
      Me.At(U32, vs, G.Ent(), 0)

def note.run() -> {Entries(Me.Code.run(G.Seq(G.Note(), G.Top.late()), 0, 0, 0, Note.vars(), Buffers())) == Some{1} : Maybe<&2, U32>}:
  {==}

def pushed() -> Gc.And(S.Vars.has(Note.vars(), Ma.RL(), 8192), S.Vars.has(Note.vars(), Ma.RH(), Hi(Ptr(U32.to_nat(1024))))):
  ({==}, {==})

def pushed.run() -> {Entries(Me.Code.run(G.Seq(G.Pushed(), G.Top.late()), 0, 0, 0, Note.vars(), Buffers())) == Some{1} : Maybe<&2, U32>}:
  {==}

# Pushed.still and Back.finish
# ----------------------------
# The lane does the work of an offer, whose record is at the word 1000: the word 65 is the frame that it watches. The call beside of this offer goes on under the same frame.

def Beside() -> Nc.Beside:
  Nc.Beside{Fl.Code.eval{Fl.Atom.loc{0n}}, Fl.Val.nil{}, Nil{}, Frame(), Nil{}, Nil{}}

def Own() -> Maybe<&2, S.Own>:
  Some{S.Own{U32.to_nat(1000), S.Offer{Frame(), Beside()}, Nil{}}}

def Own.vars(+join: U32) -> List<&2, U32>:
  Vars([Le.Known{G.Rel(), Jr.Rel()}, Le.Known{G.On(), 1}, Le.Known{G.Ent(), 1}, Le.Known{G.Fc(), 1}, Le.Known{G.Ripe(), 1}, Le.Known{G.Join(), join}, Le.Known{G.Watch(), 8192}, Le.Known{G.Phase(), 3}, Le.Known{G.KL(), 8192}, Le.Known{G.KH(), Hi(Ptr(U32.to_nat(1024)))}, Le.Known{Ma.RL(), 8192},
    Le.Known{Ma.RH(), Hi(Ptr(U32.to_nat(1024)))}, Le.Known{Ma.Sp(), 1}])

def last(+vs: List<&2, U32>, a: S.Vars.has(vs, G.Watch(), 8192), b: S.Vars.has(vs, G.Phase(), 3)) -> J.Last(1n, 1n, vs, Buffers(), 8n, Space()):
  (8192, ({==}, (a, Inl{({==}, (3, ({==}, b)))})))

def works() -> J.Tracks(Own(), Nil{}, Nil{}, False{}, False{}, Own.vars(0), Buffers(), Jr.Names(), Marks(), 8n, Cells(), Space()):
  (1n, ((({==}, ({==}, ({==}, (((Nil{}, (Nil{}, ({==}, ({==}, (Unit{}, {==}))))), ({==}, (1n, ({==}, Inl{{==}})))), {==})))), (last(Own.vars(0), {==}, {==}), (({==}, ({==}, {==})), (Unit{}, ((holds(), Unit{}), (space(), memory()))))))))

def back.finish() -> Gc.And({List.length(&2, U32, Own.vars(0)) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, Gc.And(J.Tracks(Own(), Nil{}, Nil{}, False{}, False{}, Own.vars(0), Buffers(), Jr.Names(), Marks(), 8n, Cells(), Space()),
  Gc.And(S.Vars.has(Own.vars(0), G.KL(), 8192), Gc.And(S.Vars.has(Own.vars(0), G.KH(), Hi(Ptr(U32.to_nat(1024)))), J.Last.is(Own.vars(0), 3, 8192))))):
  ({==}, (works(), ({==}, ({==}, ({==}, {==})))))

# it is in the frame of the offer, whose value is a hole
def enters() -> J.Tracks(Own(), Nil{}, Nil{}, True{}, True{}, Own.vars(1), Buffers(), Jr.Names(), Marks(), 8n, Cells(), Space()):
  (1n, ((({==}, ({==}, ({==}, (((Nil{}, (Nil{}, ({==}, ({==}, (Unit{}, {==}))))), ({==}, (1n, ({==}, Inl{{==}})))), {==})))), (last(Own.vars(1), {==}, {==}), (({==}, ({==}, {==})), (Unit{}, ((holds(), Unit{}), (space(), memory()))))))))

def pushed.still() -> Gc.And({List.length(&2, U32, Own.vars(1)) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, Gc.And(J.Tracks(Own(), Nil{}, Nil{}, True{}, True{}, Own.vars(1), Buffers(), Jr.Names(), Marks(), 8n, Cells(), Space()),
  Gc.And(S.Vars.has(Own.vars(1), Ma.RL(), 8192), Gc.And(S.Vars.has(Own.vars(1), Ma.RH(), Hi(Ptr(U32.to_nat(1024)))), Gc.And(S.Vars.has(Own.vars(1), Ma.Sp(), 1), {Me.Read(Buffers(), 1, U32.add(U32.shrn(8192, 2n), 1)) == Some{18305} : Maybe<&2, U32>}))))):
  ({==}, (enters(), ({==}, ({==}, ({==}, {==})))))

# Back.pops
# ---------
# The lane watches the frame for its offer, whose call beside it runs itself, and the value goes back to this frame.

def Offers() -> List<&2, S.Entry>:
  [S.Entry{8n, S.Offer{Frame(), Beside()}, S.Phase.self{Beside()}, Nil{}}]

def Back.vars() -> List<&2, U32>:
  Vars([Le.Known{G.Rel(), Jr.Rel()}, Le.Known{G.On(), 1}, Le.Known{G.Ent(), 1}, Le.Known{G.Fc(), 1}, Le.Known{G.Ripe(), 1}, Le.Known{G.Watch(), 8192}, Le.Known{G.Phase(), 2}, Le.Known{G.KL(), 8192}, Le.Known{G.KH(), Hi(Ptr(U32.to_nat(1024)))}])

def offers() -> J.Tracks(None{}, Offers(), Nil{}, False{}, False{}, Back.vars(), Buffers.of(True{}), Jr.Names(), Marks(), 8n, Cells.of(True{}), Space()):
  (1n, ((({==}, ({==}, ({==}, (((Offers(), (Nil{}, ({==}, ({==}, (Unit{}, {==}))))), ({==}, (1n, ({==}, Inl{{==}})))), {==})))), ((8192, ({==}, ({==}, Inl{({==}, (2, ({==}, {==})))}))), (Unit{}, ((({==}, {==}), Unit{}), ((holds.of(True{}), Unit{}), (space.of(True{}), memory.of(True{})))))))))

# LEMMA: all premises of Back.pops.law hold for this state
def back.pops() -> Gc.And({List.length(&2, U32, Back.vars()) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, Gc.And(J.Room(None{}, Offers(), Nil{}), Gc.And(J.Stands(0n, Cells.of(True{}), Space(), Buffers.of(True{})),
  Gc.And(J.Tracks(None{}, Offers(), Nil{}, False{}, False{}, Back.vars(), Buffers.of(True{}), Jr.Names(), Marks(), 8n, Cells.of(True{}), Space()), Gc.And(Nw.Room.now(Mem.of(True{}), Space(), 1n), Gc.And(S.Vars.has(Back.vars(), G.KL(), 8192),
    Gc.And(S.Vars.has(Back.vars(), G.KH(), Hi(Ptr(U32.to_nat(1024)))), Gc.And(J.Frame.word(Jr.Names(), Cells.of(True{}), Space(), Frame(), Nil{}, 8192, Hi(Ptr(U32.to_nat(1024)))), Gc.And(S.Vars.has(Back.vars(), G.Again(), 0), Gc.And(S.Vars.has(Back.vars(), G.Bank(), 0),
      Gc.And(J.Kept.in(Offers(), Cells.of(True{}), Buffers.of(True{})), J.Last.is(Back.vars(), 2, 8192)))))))))))):
  ({==}, (({==}, {==}), (stands.of(True{}), (offers(), (({==}, (24n, ({==}, ({==}, {==})))), ({==}, ({==}, (word.of(True{}), ({==}, ({==}, (((Inl{({==}, {==})}, (Pages(), ({==}, (wide.of(True{}), {==})))), Unit{}), ({==}, {==}))))))))))))

# after the run the lane has no entry, and it has written that it needs the value of the offer no more
def Told(e: Maybe<&2, Me.St>) -> Maybe<&2, U32>:
  match e:
    case None{}:
      None{}
    case Some{Me.St{_, u}}:
      Me.Read(u, 1, 26)

def back.run() -> Gc.And({Entries(Me.Code.run(G.Seq(G.Back(), G.Top.late()), 0, 0, 0, Back.vars(), Buffers.of(True{}))) == Some{0} : Maybe<&2, U32>}, {Told(Me.Code.run(G.Seq(G.Back(), G.Top.late()), 0, 0, 0, Back.vars(), Buffers.of(True{}))) == Some{1} : Maybe<&2, U32>}):
  ({==}, {==})

# An offer that is still open
# ---------------------------
# Nobody has it yet, so the variable of those before the first open one is 0, and that of all offers is 1. Most real states are so.

def Open.offers() -> List<&2, S.Entry>:
  [S.Entry{8n, S.Offer{Frame(), Beside()}, S.Phase.open{}, Nil{}}]

def Open.vars() -> List<&2, U32>:
  Vars([Le.Known{G.Ent(), 1}, Le.Known{G.Ripe(), 1}])

def open.counted() -> J.Counted(None{}, Open.offers(), 1n, 0n, Open.vars()):
  ((Nil{}, (Open.offers(), ({==}, ({==}, (Unit{}, {==}))))), ({==}, (1n, ({==}, Inl{{==}}))))
