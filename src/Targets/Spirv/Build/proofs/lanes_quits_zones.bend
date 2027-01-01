# What a lane writes when it quits lies in its zones
# ==================================================
#
# The save behind the turn writes the words of the lane's own control, the links 17, 104 and 105, and the words of ./lanes_quits_recs.bend. The turn before it wrote the link 87. With them ./lanes_quits_keeps.bend gives Keeps.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Machine/proofs/drops.bend as D
import ../../Link/proofs/state.bend as Ls
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/lets.bend as Le
import ../../Shader/proofs/code.bend as C
import ./lanes_on_view.bend as V
import ./lanes_jumps.bend as J
import ./lanes_lane.bend as L
import ./lanes_saved.bend as Sa
import ./lanes_quits_wide.bend as Wi
import ./lanes_quits_keeps.bend as Qk
import ./lanes_known_on.bend as Ko
import ./lanes_joins_keeps.bend as Jk
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_ahead.bend as Wh
import ./lanes_own_zones.bend as Oz
import ./lanes_turn_keeps.bend as Tk
import ./lanes_failed.bend as Fd
import ./lanes_say.bend as Sy
import ./lanes_saves_writes.bend as Sw
import ./lanes_quits_notes.bend as Qn
import ./lanes_quits_recs.bend as Qr

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Es() -> Data:
  List<&2, S.Entry>

# the links that change. The last ones: whether the entries are given away, which the pass writes when others take them
def Links() -> List<&2, U32>:
  [87, 104, 105, 17, 88, 65, 67, 69, 71, 73, 75, 77, 79]

def fine() -> Re.Links.fine(Links()):
  (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))

def Zones(+g: N.Prog, +l: Nat, +cs: S.Cells, +id: Nat, +es: Es(), +b: U32, +w: Mm.Buffers) -> Zo.Zones():
  Re.Zones(g, l, cs, Qr.Recs(id, es, b, w), Links(), Nil{})

def start(+g: N.Prog, +l: Nat) -> U32:
  Gr.U(Nat.mul(l, Sl.Slice.size(N.Prog.two(g))))

# LEMMA
def control(+g: N.Prog, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g))) -> Tk.Control.in(Sw.Words(Sw.Calm(N.Prog.two(g)), N.Prog.two(g)), Re.Zones(g, l, cs, rs, Links(), Nil{}), start(g, l)):
  +n = {Nil{} : Re.Spots()}
  (Oz.link.of(g, l, cs, rs, Links(), n, 104, 104n, {==}, {==}, {==}, hl, ro, Inr{Inl{{==}}}), (Oz.link.of(g, l, cs, rs, Links(), n, 105, 105n, {==}, {==}, {==}, hl, ro, Inr{Inr{Inl{{==}}}}), (Oz.link.of(g, l, cs, rs, Links(), n, 17, 17n, {==}, {==}, {==}, hl, ro, Inr{Inr{Inr{Inl{{==}}}}}),
    (Oz.low(g, l, cs, rs, Links(), n, 6n, {==}, {==}, hl, ro), (Oz.low(g, l, cs, rs, Links(), n, 7n, {==}, {==}, hl, ro), (Oz.low(g, l, cs, rs, Links(), n, 8n, {==}, {==}, hl, ro), (Oz.low(g, l, cs, rs, Links(), n, 9n, {==}, {==}, hl, ro), (Oz.low(g, l, cs, rs, Links(), n, 10n, {==}, {==}, hl, ro), Oz.kept(g, l, cs, rs, Links(), n, hl, ro)))))))))

# The records
# -----------

def Sub(xs: Re.Recs(), +rs: Re.Recs()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Re.Rec{+id, +i, _}, rest}:
      Gc.And(Oz.Rec.in(rs, id, i), Sub(rest, rs))

def more(xs: Re.Recs(), +y: Re.Rec, +rs: Re.Recs(), h: Sub(xs, rs)) -> Sub(xs, Con{y, rs}):
  match xs y h:
    case Nil{} _ _:
      Unit{}
    case Con{Re.Rec{+id, +i, _}, +rest} Re.Rec{+jd, +j, +x} Tuple{a, r}:
      (Inr{a}, more(rest, Re.Rec{jd, j, x}, rs, r))

def self(xs: Re.Recs()) -> Sub(xs, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{Re.Rec{+id, +i, +x}, +rest}:
      (Inl{({==}, {==})}, more(rest, Re.Rec{id, i, x}, rest, self(rest)))

def cells.con(+g: N.Prog, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +j: U32, +js: List<&2, U32>, +id: Nat, +i: U32, +e: {j == U32.add(Ls.At(id), i) : U32}, a: Oz.Rec.in(rs, id, i), h: Tk.Cells.in(js, Re.Zones(g, l, cs, rs, Links(), Nil{}))) -> Tk.Cells.in(Con{j, js}, Re.Zones(g, l, cs, rs, Links(), Nil{})):
  ((%Equal.sym(U32, j, U32.add(Ls.At(id), i), e) : Yes(Tt.Writes(Re.Zones(g, l, cs, rs, Links(), Nil{}), 1, _)); Oz.rec(g, l, cs, rs, Links(), Nil{}, id, i, a)), h)

def marks(es: Es(), +g: N.Prog, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +b: U32, +v: Mm.Buffers, +w: Mm.Buffers, +js: List<&2, U32>, h: Fd.Records.in(es, b, v), s: Sub(Qr.Marks(es, b, w), rs), own: Tk.Cells.in(js, Re.Zones(g, l, cs, rs, Links(), Nil{}))) ->
  Tk.Cells.in(List.append(&2, U32, Fd.Places(es, b), js), Re.Zones(g, l, cs, rs, Links(), Nil{})):
  match es h s:
    case Nil{} _ _:
      own
    case Con{S.Entry.closed{_, _}, +rest} h s:
      marks(rest, g, l, cs, rs, b, v, w, js, h, s, own)
    case Con{S.Entry{+id, _, _, _}, +rest} Tuple{Tuple{+f, _}, h} Tuple{a, s}:
      cells.con(g, l, cs, rs, D.Place(S.Bytes(id), b), List.append(&2, U32, Fd.Places(rest, b), js), id, U32.add(9, J.Other(b)), Fd.place(id, b, f), a, marks(rest, g, l, cs, rs, b, v, w, js, h, s, own))

# LEMMA
def cells(+g: N.Prog, +l: Nat, +cs: S.Cells, +id: Nat, +es: Es(), +b: U32, +v: Mm.Buffers, +w: Mm.Buffers, +h: Fd.Records.in(es, b, v)) -> Tk.Cells.in(Sw.Notes(es, b, id), Zones(g, l, cs, id, es, b, w)):
  +rs = {Qr.Recs(id, es, b, w) : Re.Recs()}
  marks(es, g, l, cs, rs, b, v, w, [Sy.Note.at(id, b)], h, more(Qr.Marks(es, b, w), Re.Rec{id, U32.add(2, J.Other(b)), 3}, Qr.Marks(es, b, w), self(Qr.Marks(es, b, w))),
    cells.con(g, l, cs, rs, Sy.Note.at(id, b), Nil{}, id, U32.add(2, J.Other(b)), {==}, Inl{({==}, {==})}, Unit{}))

# Where the turn writes
# ---------------------

# the zones of the pass, and the words qs
def Plus(+g: N.Prog, +l: Nat, +cs: S.Cells, +id: Nat, +es: Es(), +b: U32, +w: Mm.Buffers, +qs: Wi.Ps()) -> Zo.Zones():
  List.append(&2, Zo.Zone, Zones(g, l, cs, id, es, b, w), Wi.Cells(qs))

def plus.none(+g: N.Prog, +l: Nat, +cs: S.Cells, +id: Nat, +es: Es(), +b: U32, +w: Mm.Buffers) -> {Plus(g, l, cs, id, es, b, w, Nil{}) == Zones(g, l, cs, id, es, b, w) : Zo.Zones()}:
  K.app.nil(Zo.Zone, Zones(g, l, cs, id, es, b, w))

def all.more(xs: Zo.Zones(), +zs: Zo.Zones(), +ys: Zo.Zones(), h: Jk.All.in(xs, zs)) -> Jk.All.in(xs, List.append(&2, Zo.Zone, zs, ys)):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+z, +rest} Tuple{a, r}:
      (Oz.left(zs, ys, z, a), all.more(rest, zs, ys, r))

# LEMMA. vs, bs: the lane before the first save, u: behind it; ws, ds: behind the turn, w: behind the second save. ps: the cells that the turn writes
def keeps(+g: N.Prog, +l: Nat, +cs: S.Cells, +id: Nat, +es: Es(), +b: U32, +ps: Wi.Ps(), +qs: Wi.Ps(), +vs: List<&2, U32>, +bs: Mm.Buffers, +vb: Mm.Buffers, +u: Me.St, +ws: List<&2, U32>, +ds: Mm.Buffers, +v: Mm.Buffers, +us: List<&2, U32>, +y: Mm.Buffers, +w: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +ri: Fd.Records.in(es, b, v), +ip: Tk.Cells.in(ps, Plus(g, l, cs, id, es, b, w, qs)),
  +r: Le.Room(vs), +s: V.Sees(vs, vb, bs, start(g, l), Sl.Slice.size(N.Prog.two(g))), +h: S.Vars.has(vs, G.Rel(), Fd.Rl(N.Prog.two(g))), +e: {L.Does(L.Save.code(), Gr.U(l), Me.St{vs, bs}) == Some{u} : Maybe<&2, Me.St>}, +c: Jk.Calm(vs, vb),
  t1: Sa.From(Wi.Words(start(g, l), Fd.Rl(N.Prog.two(g)), ps), bs, ds), t2: Tk.Turn(L.Save.code(), Gr.U(l), ws, v, ds, us, y, w, start(g, l), Sl.Slice.size(N.Prog.two(g))), wr: J.Writes(v, y, Sw.Words(Sw.Calm(N.Prog.two(g)), N.Prog.two(g)), Sw.Notes(es, b, id))) -> Sa.Keeps(Plus(g, l, cs, id, es, b, w, qs), C.St.bs(u), w):
  +z0 = {Zones(g, l, cs, id, es, b, w) : Zo.Zones()}
  +ys = {Wi.Cells(qs) : Zo.Zones()}
  +zs = {Plus(g, l, cs, id, es, b, w, qs) : Zo.Zones()}
  +rs = {Qr.Recs(id, es, b, w) : Re.Recs()}
  +two = N.Prog.two(g)
  Qk.keeps(Gr.U(l), ws, v, ds, us, y, w, start(g, l), Sl.Slice.size(two), Fd.Rl(two), ps, Sw.Words(Sw.Calm(two), two), Sw.Notes(es, b, id), zs, bs, C.St.bs(u), Wi.on.more(z0, ys, 0, Oz.on(g, l, cs, rs, Links(), Nil{})),
    (Wi.more(z0, ys, 0, Wi.Link(start(g, l), Fd.Rl(two), G.At.full()), Oz.link.of(g, l, cs, rs, Links(), Nil{}, 87, 87n, {==}, {==}, {==}, hl, ro, Inl{{==}})), (Wi.more(z0, ys, 0, Wi.Link(start(g, l), Fd.Rl(two), G.At.count()), Oz.link.of(g, l, cs, rs, Links(), Nil{}, 88, 88n, {==}, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inl{{==}}}}}})), ip)),
    Wi.control.more(Sw.Words(Sw.Calm(two), two), z0, ys, start(g, l), control(g, l, cs, rs, hl, ro)), Wi.cells.more(Sw.Notes(es, b, id), z0, ys, cells(g, l, cs, id, es, b, v, w, ri)), Jk.one(l, two, zs, vs, bs, u, vb, Jk.saved(l, two, zs, hl, ro, all.more(Sa.Control(Jk.Start(l, two), two), z0, ys, Jk.step(g, l, cs, rs, Links(), Nil{}))), r, s, h, e, c), t1, t2, wr)

# LEMMA: the lane's own cells are in the zones
def own(+g: N.Prog, +l: Nat, +cs: S.Cells, +id: Nat, +es: Es(), +b: U32, +w: Mm.Buffers, +ps: Wi.Ps(), +h: Tk.Cells.in(ps, Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g))))) -> Tk.Cells.in(ps, Plus(g, l, cs, id, es, b, w, Nil{})):
  +a = Nat.mul(l, Sl.Slice.size(N.Prog.two(g)))
  +x0 = {Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g))) : Zo.Zones()}
  +wh = {Wh.Of(N.Cells.lanes(cs), l) : List<&2, Gc.Spot>}
  +x = {Sa.Spots(List.append(&2, Gc.Spot, wh, Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)))) : Zo.Zones()}
  +hx = {(%Equal.sym(Zo.Zones(), Sa.Spots(List.append(&2, Gc.Spot, wh, Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)))), List.append(&2, Zo.Zone, Sa.Spots(wh), x0), Wh.spots(wh, Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)))) : Tk.Cells.in(ps, _); Wi.cells.behind(ps, Sa.Spots(wh), x0, h)) : Tk.Cells.in(ps, x)}
  +rs = {Qr.Recs(id, es, b, w) : Re.Recs()}
  +y1 = {List.append(&2, Zo.Zone, Sa.Arrays(l), x) : Zo.Zones()}
  +y2 = {List.append(&2, Zo.Zone, Re.Rec.zones(rs), y1) : Zo.Zones()}
  +y3 = {List.append(&2, Zo.Zone, Re.Link.zones(Links(), a, N.Prog.two(g)), y2) : Zo.Zones()}
  Wi.cells.more(ps, Zones(g, l, cs, id, es, b, w), Nil{},
    Wi.cells.behind(ps, Sa.Control(a, N.Prog.two(g)), y3, Wi.cells.behind(ps, Re.Link.zones(Links(), a, N.Prog.two(g)), y2, Wi.cells.behind(ps, Re.Rec.zones(rs), y1, Wi.cells.behind(ps, Sa.Arrays(l), x, hx)))))
