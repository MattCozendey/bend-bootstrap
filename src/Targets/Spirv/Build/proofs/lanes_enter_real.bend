# Enter and Enter.top of ./lanes_enter.bend: a state that there is
# ================================================================
#
# The first lane, with no cell, whose nursery is from the word 1024 on. The frame of the offer is a shown cell at the word 32, a fork of the function Fork on the bottom frame; the record of the
# offer is at the word 40. The registers are those of a lane that Clean has left, so Clean changes none of them.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Link/impl.bend as Lk
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/exp.bend as Ex
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_jumps.bend as J
import ./lanes_watch.bend as Wa
import ./lanes_jumps_real.bend as Jr
import ./lanes_note_real.bend as Nre
import ./lanes_enter.bend as E
import ./lanes_now.bend as Nw

# The memory
# ----------

def Names() -> Lr.Nums:
  Lr.Nums{Pl.Places.add(Pl.Places.none(), Lk.Fn.key(Nre.Fork()), 9), Lb.Labels.none(), Nil{}}

# where the function starts
def At() -> U32:
  Lr.Number(Names(), Cd.Word32.fn{Nre.Fork()})

def Mem() -> List<&2, Nt.Wd>:
  Nre.Fill(2n, Con{Nre.Bottom(), Con{Nt.Wd.none{}, Nre.Fill(28n, Con{Nre.Head(), Con{Nre.Ptr(2n), Nre.Fill(6n, [Nre.Ptr(32n)])}})}})

def Lo(+w: Nt.Wd) -> U32:
  Lr.Lo(Names(), Cd.Wd.ref(w))

def Hi(+w: Nt.Wd) -> U32:
  Lr.Hi(Names(), Cd.Wd.ref(w))

def Buffers() -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 1, Mm.Buffer{1572864, Jr.Words([Jr.Spot{4, Lo(Nre.Bottom())}, Jr.Spot{5, Hi(Nre.Bottom())}, Jr.Spot{6, Lo(Nt.Wd.none{})}, Jr.Spot{7, Hi(Nt.Wd.none{})}, Jr.Spot{64, At()}, Jr.Spot{65, 18305}, Jr.Spot{66, 16}, Jr.Spot{67, Hi(Nre.Ptr(2n))},
      Jr.Spot{80, 256}, Jr.Spot{81, Hi(Nre.Ptr(32n))}]), Tr.Tree.none{}}), 0,
    Mm.Buffer{512, Jr.Words([Jr.Spot{16, 8192}, Jr.Spot{18, 2104832}, Jr.Spot{20, 3801088}, Jr.Spot{22, 4325376}, Jr.Spot{24, 3801088}, Jr.Spot{26, 4325376}, Jr.Spot{28, 6291456}, Jr.Spot{40, 8192}, Jr.Spot{42, 3801088}, Jr.Spot{50, 2104832}, Jr.Spot{54, 8192}, Jr.Spot{56, 3801088}, Jr.Spot{480, 0}, Jr.Spot{481, 0}, Jr.Spot{486, 320}]), Tr.Tree.none{}})

def Pages() -> Nat:
  96n

def wide() -> Wa.Pages(Buffers(), Pages()):
  {==}

def fill(k: Nat, +i: Nat, +rest: List<&2, Nt.Wd>, +le: Gc.Le(Nat.add(k, i), Q.times2(13n, Pages())), h: Lw.Words(rest, Names(), Nre.Marks(), Buffers(), 1, Nat.add(k, i))) -> Lw.Words(Nre.Fill(k, rest), Names(), Nre.Marks(), Buffers(), 1, i):
  match k:
    case 0n:
      h
    case 1n++p:
      (Wa.blank(Names(), Nre.Marks(), Buffers(), Pages(), i, {==}, wide(), K.le.trans(1n+i, 1n+Nat.add(p, i), Q.times2(13n, Pages()), K.le.right(p, i), le)),
        fill(p, 1n+i, rest, Wa.up(z => Gc.Le(z, Q.times2(13n, Pages())), p, i, le), Wa.up(z => Lw.Words(rest, Names(), Nre.Marks(), Buffers(), 1, z), p, i, h)))

def memory() -> Lw.Words(Mem(), Names(), Nre.Marks(), Buffers(), 1, 0n):
  +rec = {[Nre.Ptr(32n)] : List<&2, Nt.Wd>}
  +tail = {Con{Nre.Head(), Con{Nre.Ptr(2n), Nre.Fill(6n, rec)}} : List<&2, Nt.Wd>}
  fill(2n, 0n, Con{Nre.Bottom(), Con{Nt.Wd.none{}, Nre.Fill(28n, tail)}}, {==},
    ((Lo(Nre.Bottom()), (Hi(Nre.Bottom()), ((Nt.Fn.rt{0n}, (({==}, {==}), ({==}, {==}))), ({==}, {==})))), ((Lo(Nt.Wd.none{}), (Hi(Nt.Wd.none{}), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
      fill(28n, 4n, tail, {==},
        ((At(), (18305, ((Nt.Fn.rt{0n}, (({==}, {==}), ({==}, {==}))), ({==}, {==})))), ((16, (Hi(Nre.Ptr(2n)), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
          fill(6n, 34n, rec, {==}, ((256, (Hi(Nre.Ptr(32n)), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))), Unit{}))))))))

# The lane
# --------

def Cells() -> S.Cells:
  S.Cells{Mem(), [Gc.Spot{32n, 2n}], [Gc.Spot{40n, 6n}], [S.Lane{0n, Jr.Start()}]}

def adr(+a: Nat, +i: Nat, z: {0 == Hi(Nt.Wd.adr{a}) : U32}, f: {Nt.Wd.fit(Nt.Wd.adr{a}) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}, h: W.Holds(Buffers(), 0, Ls.At(i), Cd.Low8(a), 0)) -> Ls.Has(Names(), Nt.Wd.adr{a}, Buffers(), 0, i):
  (Cd.Low8(a), (0, (((f, Unit{}), (Equal.sym(U32, Lr.Number(Names(), Cd.Word32.k{Cd.Low8(a)}), Cd.Low8(a), Ex.number.k(Names(), Cd.Low8(a))), z)), h)))

def zero(+i: Nat, h: W.Holds(Buffers(), 0, Ls.At(i), 0, 0)) -> Ls.Has(Names(), Nt.Wd.num{0n}, Buffers(), 0, i):
  (0, (0, ((({==}, Unit{}), ({==}, {==})), h)))

def space() -> S.Space.at(Names(), Buffers(), Jr.Start()):
  ((adr(U32.to_nat(1024), 8n, {==}, {==}, ({==}, {==})), (adr(U32.to_nat(263104), 9n, {==}, {==}, ({==}, {==})), (adr(U32.to_nat(475136), 10n, {==}, {==}, ({==}, {==})), (adr(U32.to_nat(540672), 11n, {==}, {==}, ({==}, {==})), (adr(U32.to_nat(475136), 12n, {==}, {==}, ({==}, {==})),
    (adr(U32.to_nat(540672), 13n, {==}, {==}, ({==}, {==})), (adr(U32.to_nat(786432), 14n, {==}, {==}, ({==}, {==})), (zero(15n, ({==}, {==})), Unit{})))))))),
    (adr(U32.to_nat(1024), 20n, {==}, {==}, ({==}, {==})), (adr(U32.to_nat(475136), 21n, {==}, {==}, ({==}, {==})), (zero(22n, ({==}, {==})), (adr(U32.to_nat(263104), 25n, {==}, {==}, ({==}, {==})), adr(U32.to_nat(1024), 27n, {==}, {==}, ({==}, {==})))))))

def stands() -> J.Stands(0n, Cells(), Jr.Start(), Buffers()):
  (((({==}, Inl{({==}, ({==}, ({==}, (({==}, ({==}, ({==}, {==}))), {==}))))}), Unit{}), (({==}, (({==}, Unit{}), (({==}, Unit{}), Unit{}))), {==})), ({==}, (Pages(), ({==}, (wide(), {==})))))

def has() -> E.Has(Names(), Nre.Marks(), 0n, Cells(), Jr.Start(), Buffers()):
  (stands(), ({==}, (space(), memory())))

# the pointer to the frame, which all can read
def shown() -> E.Shown(Cells(), Nre.Frame(), Nil{}, Nre.Ptr(32n)):
  Inl{({==}, ({==}, ({==}, ({==}, Inr{Inr{Inl{(Inl{({==}, {==})}, ({==}, (({==}, {==}), (({==}, ({==}, ({==}, ({==}, Inr{Inr{Inr{({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))}}})))), Unit{}))))}}}))))}

# Enter
# -----

def Vars() -> List<&2, U32>:
  Nre.Vars([Le.Known{G.Rel(), 384}, Le.Known{Ma.Two(), 8}, Le.Known{G.T(), 320}, Le.Known{G.On(), 1}])

def Offer() -> S.Offer:
  S.Offer{Nre.Frame(), Nre.Beside()}

# what Begin sets
def Begun() -> Le.Sets():
  [Le.Known{G.T(), 4325376}, Le.Known{G.T(), 3801088}]

def Begun.vars() -> List<&2, U32>:
  Le.Puts(Begun(), E.Named.vars(Vars(), 256, Hi(Nre.Ptr(32n))))

# LEMMA: all premises of Enter.law hold for this state
def enter() -> Gc.And({List.length(&2, U32, Vars()) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, Gc.And(E.Slice(Buffers(), 8n, 4n), Gc.And(S.Vars.has(Vars(), G.Rel(), Gr.U(Sl.Slice.links(8n))), Gc.And(S.Vars.has(Vars(), Ma.Two(), Gr.U(8n)), Gc.And(S.Vars.has(Vars(), G.T(), S.Bytes(40n)),
  Gc.And({N.fits(Nu.n32(), Nat.mul(8n, 40n)) == True{} : Bool}, Gc.And(S.Note.is(Buffers(), 40n, 0, 256), Gc.And(S.Note.is(Buffers(), 40n, 1, Hi(Nre.Ptr(32n))), Gc.And(Lr.Is(Names(), Nre.Ptr(32n), 256, Hi(Nre.Ptr(32n))), Gc.And(Lr.Place.at(Names(), E.Offer.fn(Offer()), At()),
    Gc.And(J.Runs(E.Begin(), E.Named.vars(Vars(), 256, Hi(Nre.Ptr(32n))), E.Named(Buffers(), 8n, 40n), Begun.vars(), Buffers()), Gc.And(J.Sets(E.Named.vars(Vars(), 256, Hi(Nre.Ptr(32n))), Begun.vars(), [G.T()]), Gc.And(S.Link.is(Buffers(), 8n, G.At.own(), S.Bytes(40n)),
      Gc.And(E.Has(Names(), Nre.Marks(), 0n, Cells(), Jr.Start(), Buffers()), E.Shown(Cells(), S.Offer.frame(Offer()), Nil{}, Nre.Ptr(32n)))))))))))))))):
  ({==}, (({==}, ({==}, ({==}, {==}))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ((({==}, Unit{}), ({==}, {==})), ({==}, ({==}, ((Begun(), ({==}, ({==}, {==}))), ({==}, (has(), shown()))))))))))))))

# and the machine then is behind the first word of the function
def Pc(e: Maybe<&2, Me.St>) -> Maybe<&2, U32>:
  match e:
    case None{}:
      None{}
    case Some{Me.St{vs, _}}:
      Me.At(U32, vs, Ma.Pc(), 0)

def enter.run() -> {Pc(Me.Code.run(G.Enter(), 0, 0, 0, Vars(), Buffers())) == Some{U32.inc(At())} : Maybe<&2, U32>}:
  {==}

# Enter.top
# ---------
# The lane of lanes_note_real.bend, in the frame of the offer whose work it does.

def top() -> Gc.And({List.length(&2, U32, Nre.Own.vars(1)) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, Gc.And(J.Stands(0n, Nre.Cells(), Nre.Space(), Nre.Buffers()), Gc.And(S.Vars.has(Nre.Own.vars(1), G.On(), 1), Gc.And(Nw.Room.now(S.Cells.mem(Nre.Cells()), Nre.Space(), 0n),
  E.Works(U32.to_nat(1000), S.Offer{Nre.Frame(), Nre.Beside()}, Nil{}, Nre.Own.vars(1), Nre.Buffers(), Jr.Names(), Nre.Marks(), 8n, Nre.Cells(), Nre.Space()))))):
  ({==}, (Nre.stands(), ({==}, (({==}, (24n, ({==}, {==}))), ((({==}, ({==}, ({==}, {==}))), (({==}, ({==}, {==})), ((Nre.holds(), Unit{}), (Nre.space(), Nre.memory())))))))))

def top.run() -> {Nre.Entries(Me.Code.run(G.Top(), 0, 0, 0, Nre.Own.vars(1), Nre.Buffers())) == Some{1} : Maybe<&2, U32>}:
  {==}
