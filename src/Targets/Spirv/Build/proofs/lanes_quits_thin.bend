# What the first lane leaves when it gives its offer back
# =======================================================
#
# The zones of ./lanes_quits_zones.bend let the first lane write any word of its slice below the links. In truth it writes 11 words there and some links (Jk.Thin), the link 87 and what the record of its offer is about.
# So the end of the memory, the count of the pages and the links that others read are as before.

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
import ./lanes_fail_writes.bend as Fw
import ./lanes_saves_writes.bend as Sw
import ./lanes_quits_keeps.bend as Qk

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# one zone for each word of a record
def Cells(ks: List<&2, U32>) -> Zo.Zones():
  match ks:
    case Nil{}:
      Nil{}
    case Con{+j, rest}:
      Con{Zo.Zone{True{}, 1, U32.to_nat(j), 1n}, Cells(rest)}

def Four() -> Zo.Zones():
  [Sa.One.word(87n), Sa.One.word(104n), Sa.One.word(105n), Sa.One.word(17n)]

def Zones(+two: Nat, +ks: List<&2, U32>) -> Zo.Zones():
  List.append(&2, Zo.Zone, Jk.Thin(0n, two), List.append(&2, Zo.Zone, Wo.Moved(Four(), Sl.Slice.links(two)), Cells(ks)))

# The words that it writes are in the zones
# -----------------------------------------

def cells.of(ks: List<&2, U32>, +xs: Zo.Zones()) -> Tk.Cells.in(ks, List.append(&2, Zo.Zone, xs, Cells(ks))):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      +z = {Zo.Zone{True{}, 1, U32.to_nat(j), 1n} : Zo.Zone}
      (Oz.have(List.append(&2, Zo.Zone, xs, Cells(Con{j, rest})), z, Tt2.Touch{True{}, 1, j}, Oz.right(xs, Cells(Con{j, rest}), z, Inl{{==}}), Oz.one.in(1, U32.to_nat(j), j, {==}, {==})),
        (%K.app.assoc(Zo.Zone, xs, [z], Cells(rest)) : Tk.Cells.in(rest, _); cells.of(rest, List.append(&2, Zo.Zone, xs, [z]))))

def cells(+two: Nat, +ks: List<&2, U32>) -> Tk.Cells.in(ks, Zones(two, ks)):
  cells.of(ks, List.append(&2, Zo.Zone, Jk.Thin(0n, two), Wo.Moved(Four(), Sl.Slice.links(two))))

def saved(+two: Nat, +ks: List<&2, U32>, +ro: Re.Room(two)) -> Sk.Spots.in(Sk.Saved(), Zones(two, ks), Ko.Start(0n, two), Ko.Rel(two)):
  +zs = Zones(two, ks)
  (Jk.one.at(0n, two, zs, 6n, 6n, 5n, {==}, {==}, Jk.early(two, 6n, {==}), {==}, ro, Inl{{==}}), (Jk.one.at(0n, two, zs, 7n, 6n, 5n, {==}, {==}, Jk.early(two, 7n, {==}), {==}, ro, Inl{{==}}), (Jk.one.at(0n, two, zs, 8n, 6n, 5n, {==}, {==}, Jk.early(two, 8n, {==}), {==}, ro, Inl{{==}}), (Jk.one.at(0n, two, zs, 9n, 6n, 5n, {==}, {==}, Jk.early(two, 9n, {==}), {==}, ro, Inl{{==}}), (Jk.one.at(0n, two, zs, 10n, 6n, 5n, {==}, {==}, Jk.early(two, 10n, {==}), {==}, ro, Inl{{==}}), (Jk.link(0n, two, zs, 45, 45n, {==}, {==}, {==}, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}), (Jk.link(0n, two, zs, 20, 20n, {==}, {==}, {==}, ro, Inr{Inr{Inl{{==}}}}), (Jk.link(0n, two, zs, 21, 21n, {==}, {==}, {==}, ro, Inr{Inr{Inr{Inl{{==}}}}}), (Jk.link(0n, two, zs, 22, 22n, {==}, {==}, {==}, ro, Inr{Inr{Inr{Inr{Inl{{==}}}}}}), (Jk.link(0n, two, zs, 44, 44n, {==}, {==}, {==}, ro, Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}), (Jk.link(0n, two, zs, G.At.ready(), 103n, {==}, {==}, {==}, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}), Unit{})))))))))))

def control(+two: Nat, +ks: List<&2, U32>, +ro: Re.Room(two)) -> Tk.Control.in(Sw.Words(Sw.Calm(two), two), Zones(two, ks), Ko.Start(0n, two)):
  +zs = Zones(two, ks)
  (Jk.link(0n, two, zs, 104, 104n, {==}, {==}, {==}, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}), (Jk.link(0n, two, zs, 105, 105n, {==}, {==}, {==}, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}), (Jk.link(0n, two, zs, 17, 17n, {==}, {==}, {==}, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}), saved(two, ks, ro))))

# LEMMA
def keeps(+two: Nat, +ks: List<&2, U32>, +vs: List<&2, U32>, +bs: Mm.Buffers, +vb: Mm.Buffers, +u: Me.St, +ws: List<&2, U32>, +ds: Mm.Buffers, +v: Mm.Buffers, +us: List<&2, U32>, +y: Mm.Buffers, +w: Mm.Buffers, +ro: Re.Room(two), +r: Le.Room(vs), +s: Ov.Sees(vs, vb, bs, Ko.Start(0n, two), Sl.Slice.size(two)), +h: S.Vars.has(vs, G.Rel(), Ko.Rel(two)), +e: {L.Does(L.Save.code(), Gr.U(0n), Me.St{vs, bs}) == Some{u} : Maybe<&2, Me.St>}, +c: Jk.Calm(vs, vb),
  t1: Sa.From(Fw.Words(Ko.Start(0n, two), Ko.Rel(two)), bs, ds), t2: Tk.Turn(L.Save.code(), Gr.U(0n), ws, v, ds, us, y, w, Ko.Start(0n, two), Sl.Slice.size(two)), wr: J.Writes(v, y, Sw.Words(Sw.Calm(two), two), ks)) -> Sa.Keeps(Zones(two, ks), C.St.bs(u), w):
  +zs = {Zones(two, ks) : Zo.Zones()}
  Qk.keeps(Gr.U(0n), ws, v, ds, us, y, w, Ko.Start(0n, two), Sl.Slice.size(two), Ko.Rel(two), Sw.Words(Sw.Calm(two), two), ks, zs, bs, C.St.bs(u), {==}, Jk.link(0n, two, zs, 87, 87n, {==}, {==}, {==}, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}),
    control(two, ks, ro), cells(two, ks), Jk.one(0n, two, zs, vs, bs, u, vb, saved(two, ks, ro), r, s, h, e, c), t1, t2, wr)

# The words that it leaves
# ------------------------

def cells.no(ks: List<&2, U32>, +j: U32) -> No(Tt.Writes(Cells(ks), 0, j)):
  match ks:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      cells.no(rest, j)

def out(+two: Nat, +ks: List<&2, U32>, +j: U32, +a: No(Tt.Writes(Jk.Thin(0n, two), 0, j)), +b: No(Tt.Writes(Wo.Moved(Four(), Sl.Slice.links(two)), 0, j))) -> No(Tt.Writes(Zones(two, ks), 0, j)):
  Wo.app(Jk.Thin(0n, two), List.append(&2, Zo.Zone, Wo.Moved(Four(), Sl.Slice.links(two)), Cells(ks)), Wo.At0(j), a, Wo.app(Wo.Moved(Four(), Sl.Slice.links(two)), Cells(ks), Wo.At0(j), b, cells.no(ks, j)))

# LEMMA
def word(+two: Nat, +ks: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, +j: U32, +a: No(Tt.Writes(Jk.Thin(0n, two), 0, j)), +b: No(Tt.Writes(Wo.Moved(Four(), Sl.Slice.links(two)), 0, j)), +k: Sa.Keeps(Zones(two, ks), u, w)) -> {Me.Read(w, 0, j) == Me.Read(u, 0, j) : Maybe<&2, U32>}:
  V.same.read(u, w, 0, j, Pl.keeps(Zones(two, ks), u, w, 0, j, out(two, ks, j, a, b), k, {==}))

# LEMMA
def link(+two: Nat, +ks: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, +i: U32, +ro: Re.Room(two), +h: S.Yes(Re.Told.has(Re.Told.links(), i)), +o: No(Zo.Zones.have(Four(), Wo.At0(i))), +k: Sa.Keeps(Zones(two, ks), u, w)) -> {S.Link(w, two, i) == S.Link(u, two, i) : Maybe<&2, U32>}:
  +j = {U32.add(Gr.U(Sl.Slice.links(two)), i) : U32}
  +e = {Jc.place(two, i, Wo.told.low(i, h), ro) : {U32.to_nat(j) == Nat.add(Sl.Slice.links(two), U32.to_nat(i)) : Nat}}
  word(two, ks, u, w, j, Jc.thin.no(two, i, j, e, h), Wo.moved(Four(), Sl.Slice.links(two), i, j, e, o), k)

# LEMMA: the end of the memory, and the count of its pages
def fixed(+two: Nat, +ks: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, +k: Sa.Keeps(Zones(two, ks), u, w)) -> Gc.And(Gc.And({Me.Read(w, 0, 28) == Me.Read(u, 0, 28) : Maybe<&2, U32>}, {Me.Read(w, 0, 29) == Me.Read(u, 0, 29) : Maybe<&2, U32>}), {Me.Read(w, 0, G.Pages.all()) == Me.Read(u, 0, G.Pages.all()) : Maybe<&2, U32>}):
  ((word(two, ks, u, w, 28, {==}, {==}, k), word(two, ks, u, w, 29, {==}, {==}, k)), word(two, ks, u, w, G.Pages.all(), {==}, {==}, k))
