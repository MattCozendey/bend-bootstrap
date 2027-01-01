# What a lane leaves when it gives its offer back
# ===============================================
#
# The zones of ./lanes_quits_zones.bend let a lane write any word of its slice below the links. In truth it writes 11 words there and some links (Jk.Thin), the link 87 and what the record of its offer is about.
# So the numbers that wait in its slice are as before. For the first lane, the end of the memory, the count of the pages and the links that others read are as before too.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/together.bend as Tt2
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Machine/proofs/zones.bend as Zo
import ./lanes_state.bend as S
import ./lanes_lane.bend as L
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as V
import ./lanes_rest_word.bend as Wo
import ./lanes_saved_memory.bend as Sm
import ./lanes_on_view.bend as Ov
import ./lanes_jumps.bend as J
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_own_zones.bend as Oz
import ./lanes_known_on.bend as Ko
import ./lanes_joins_count.bend as Jc
import ./lanes_joins_keeps.bend as Jk
import ./lanes_save_keeps.bend as Sk
import ./lanes_turn_keeps.bend as Tk
import ./lanes_quits_wide.bend as Wi
import ./lanes_saves_writes.bend as Sw
import ./lanes_quits_keeps.bend as Qk

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Four() -> Zo.Zones():
  [Sa.One.word(87n), Sa.One.word(104n), Sa.One.word(105n), Sa.One.word(17n), Sa.One.word(88n), Sa.One.word(65n), Sa.One.word(67n), Sa.One.word(69n), Sa.One.word(71n), Sa.One.word(73n), Sa.One.word(75n), Sa.One.word(77n), Sa.One.word(79n)]

def Zones(+l: Nat, +two: Nat, +ks: List<&2, U32>) -> Zo.Zones():
  List.append(&2, Zo.Zone, Jk.Thin(Jk.Start(l, two), two), List.append(&2, Zo.Zone, Wo.Moved(Four(), Nat.add(Jk.Start(l, two), Sl.Slice.links(two))), Wi.Cells(ks)))

# The words that it writes are in the zones
# -----------------------------------------

def cells(+l: Nat, +two: Nat, +ks: List<&2, U32>) -> Tk.Cells.in(ks, Zones(l, two, ks)):
  Wi.cells.of(ks, List.append(&2, Zo.Zone, Jk.Thin(Jk.Start(l, two), two), Wo.Moved(Four(), Nat.add(Jk.Start(l, two), Sl.Slice.links(two)))))

def saved(+l: Nat, +two: Nat, +ks: List<&2, U32>, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two)) -> Sk.Spots.in(Sk.Saved(), Zones(l, two, ks), Ko.Start(l, two), Ko.Rel(two)):
  +zs = Zones(l, two, ks)
  (Jk.one.at(l, two, zs, 6n, 6n, 5n, {==}, {==}, Jk.early(two, 6n, {==}), hl, ro, Inl{{==}}), (Jk.one.at(l, two, zs, 7n, 6n, 5n, {==}, {==}, Jk.early(two, 7n, {==}), hl, ro, Inl{{==}}), (Jk.one.at(l, two, zs, 8n, 6n, 5n, {==}, {==}, Jk.early(two, 8n, {==}), hl, ro, Inl{{==}}), (Jk.one.at(l, two, zs, 9n, 6n, 5n, {==}, {==}, Jk.early(two, 9n, {==}), hl, ro, Inl{{==}}), (Jk.one.at(l, two, zs, 10n, 6n, 5n, {==}, {==}, Jk.early(two, 10n, {==}), hl, ro, Inl{{==}}), (Jk.link(l, two, zs, 45, 45n, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}), (Jk.link(l, two, zs, 20, 20n, {==}, {==}, hl, ro, Inr{Inr{Inl{{==}}}}), (Jk.link(l, two, zs, 21, 21n, {==}, {==}, hl, ro, Inr{Inr{Inr{Inl{{==}}}}}), (Jk.link(l, two, zs, 22, 22n, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inl{{==}}}}}}), (Jk.link(l, two, zs, 44, 44n, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}), (Jk.link(l, two, zs, G.At.ready(), 103n, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}), Unit{})))))))))))

def control(+l: Nat, +two: Nat, +ks: List<&2, U32>, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two)) -> Tk.Control.in(Sw.Words(Sw.Calm(two), two), Zones(l, two, ks), Ko.Start(l, two)):
  +zs = Zones(l, two, ks)
  (Jk.link(l, two, zs, 104, 104n, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}), (Jk.link(l, two, zs, 105, 105n, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}), (Jk.link(l, two, zs, 17, 17n, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}), saved(l, two, ks, hl, ro))))

# the words of the turn, and those of the save
def Ls(+ps: List<&2, U32>, +ks: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, ps, ks)

# LEMMA
def keeps(+l: Nat, +two: Nat, +ps: List<&2, U32>, +ks: List<&2, U32>, +vs: List<&2, U32>, +bs: Mm.Buffers, +vb: Mm.Buffers, +u: Me.St, +ws: List<&2, U32>, +ds: Mm.Buffers, +v: Mm.Buffers, +us: List<&2, U32>, +y: Mm.Buffers, +w: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +r: Le.Room(vs), +s: Ov.Sees(vs, vb, bs, Ko.Start(l, two), Sl.Slice.size(two)), +h: S.Vars.has(vs, G.Rel(), Ko.Rel(two)), +e: {L.Does(L.Save.code(), Gr.U(l), Me.St{vs, bs}) == Some{u} : Maybe<&2, Me.St>}, +c: Jk.Calm(vs, vb),
  t1: Sa.From(Wi.Words(Ko.Start(l, two), Ko.Rel(two), ps), bs, ds), t2: Tk.Turn(L.Save.code(), Gr.U(l), ws, v, ds, us, y, w, Ko.Start(l, two), Sl.Slice.size(two)), wr: J.Writes(v, y, Sw.Words(Sw.Calm(two), two), ks)) -> Sa.Keeps(Zones(l, two, Ls(ps, ks)), C.St.bs(u), w):
  +zs = {Zones(l, two, Ls(ps, ks)) : Zo.Zones()}
  Qk.keeps(Gr.U(l), ws, v, ds, us, y, w, Ko.Start(l, two), Sl.Slice.size(two), Ko.Rel(two), ps, Sw.Words(Sw.Calm(two), two), ks, zs, bs, C.St.bs(u), {==}, (Jk.link(l, two, zs, 87, 87n, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}), (Jk.link(l, two, zs, 88, 88n, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}), Wi.cells.fst(ps, ks, zs, cells(l, two, Ls(ps, ks))))),
    control(l, two, Ls(ps, ks), hl, ro), Wi.cells.snd(ps, ks, zs, cells(l, two, Ls(ps, ks))), Jk.one(l, two, zs, vs, bs, u, vb, saved(l, two, Ls(ps, ks), hl, ro), r, s, h, e, c), t1, t2, wr)

# The words that it leaves
# ------------------------

def out(+two: Nat, +ks: List<&2, U32>, +j: U32, +a: No(Tt.Writes(Jk.Thin(0n, two), 0, j)), +b: No(Tt.Writes(Wo.Moved(Four(), Sl.Slice.links(two)), 0, j))) -> No(Tt.Writes(Zones(0n, two, ks), 0, j)):
  Wo.app(Jk.Thin(0n, two), List.append(&2, Zo.Zone, Wo.Moved(Four(), Sl.Slice.links(two)), Wi.Cells(ks)), Wo.At0(j), a, Wo.app(Wo.Moved(Four(), Sl.Slice.links(two)), Wi.Cells(ks), Wo.At0(j), b, Wi.cells.no(ks, j)))

# LEMMA
def word(+two: Nat, +ks: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, +j: U32, +a: No(Tt.Writes(Jk.Thin(0n, two), 0, j)), +b: No(Tt.Writes(Wo.Moved(Four(), Sl.Slice.links(two)), 0, j)), +k: Sa.Keeps(Zones(0n, two, ks), u, w)) -> {Me.Read(w, 0, j) == Me.Read(u, 0, j) : Maybe<&2, U32>}:
  V.same.read(u, w, 0, j, Pl.keeps(Zones(0n, two, ks), u, w, 0, j, out(two, ks, j, a, b), k, {==}))

# LEMMA
def link(+two: Nat, +ks: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, +i: U32, +ro: Re.Room(two), +h: S.Yes(Wo.Good(Wo.Rel(), i)), +o: No(Zo.Zones.have(Four(), Wo.At0(i))), +k: Sa.Keeps(Zones(0n, two, ks), u, w)) -> {S.Link(w, two, i) == S.Link(u, two, i) : Maybe<&2, U32>}:
  +j = {U32.add(Gr.U(Sl.Slice.links(two)), i) : U32}
  +e = {Jc.place(two, i, Wo.good.low(i, h), ro) : {U32.to_nat(j) == Nat.add(Sl.Slice.links(two), U32.to_nat(i)) : Nat}}
  word(two, ks, u, w, j, Jc.thin.no(two, i, j, e, h), Wo.moved(Four(), Sl.Slice.links(two), i, j, e, o), k)

# LEMMA: the end of the memory, and the count of its pages
def fixed(+two: Nat, +ks: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, +k: Sa.Keeps(Zones(0n, two, ks), u, w)) -> Gc.And(Gc.And({Me.Read(w, 0, 28) == Me.Read(u, 0, 28) : Maybe<&2, U32>}, {Me.Read(w, 0, 29) == Me.Read(u, 0, 29) : Maybe<&2, U32>}), {Me.Read(w, 0, G.Pages.all()) == Me.Read(u, 0, G.Pages.all()) : Maybe<&2, U32>}):
  ((word(two, ks, u, w, 28, {==}, {==}, k), word(two, ks, u, w, 29, {==}, {==}, k)), word(two, ks, u, w, G.Pages.all(), {==}, {==}, k))
