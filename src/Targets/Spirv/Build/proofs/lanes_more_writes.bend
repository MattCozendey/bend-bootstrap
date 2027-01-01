# The words of the pass that shows are in the zones of a step
# ===========================================================
#
#   own      LEMMA: a cell of the lane is in the zones
#   covers   LEMMA: what fits the room of the lane is one of its places
#   lifts    LEMMA: the cells of the new records are in the zones
#   saves, gives, puts, tops    LEMMAS: the save, the values of a jump, the two words of the watched frames before Show and after it
#   hides    LEMMA: Top writes the two words again

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Link/proofs/state.bend as Ls
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Machine/proofs/zones.bend as Zo
import ./lanes_apart.bend as Ap
import ./lanes_enter_step.bend as Es
import ./lanes_holds.bend as H
import ./lanes_joins_keeps.bend as Jk
import ./lanes_known_on.bend as Ko
import ./lanes_more_cells.bend as Mc
import ./lanes_more_keeps.bend as Mk
import ./lanes_more_places.bend as Mp
import ./lanes_more_zones.bend as Mz
import ./lanes_now.bend as N
import ./lanes_own_zones.bend as Oz
import ./lanes_pieces.bend as P
import ./lanes_quits_cells.bend as Qc
import ./lanes_quits_wide.bend as Wi
import ./lanes_records.bend as Rs
import ./lanes_rest.bend as Re
import ./lanes_rest_ahead.bend as Wh
import ./lanes_room.bend as Ro2
import ./lanes_save_keeps.bend as Sk
import ./lanes_saved.bend as Sa
import ./lanes_saves_on.bend as So
import ./lanes_shows_late.bend as La
import ./lanes_shows_quiet.bend as Qu
import ./lanes_shows_swap.bend as Sx
import ./lanes_shows_tail.bend as Ta
import ./lanes_state.bend as S
import ./lanes_topped.bend as Td2
import ./lanes_turn_keeps.bend as Tk
import ./lanes_watch.bend as Wa

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# Cells
# -----

# LEMMA
def own(+g: N.Prog, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +ps: Wi.Ps(), +h: Tk.Cells.in(ps, Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g))))) -> Tk.Cells.in(ps, Re.Zones(g, l, cs, rs, ls, gone)):
  +a = Nat.mul(l, Sl.Slice.size(N.Prog.two(g)))
  +x0 = {Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g))) : Zo.Zones()}
  +wh = {Wh.Of(N.Cells.lanes(cs), l) : List<&2, Gc.Spot>}
  +x = {Sa.Spots(List.append(&2, Gc.Spot, wh, Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)))) : Zo.Zones()}
  +hx = {(%Equal.sym(Zo.Zones(), Sa.Spots(List.append(&2, Gc.Spot, wh, Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)))), List.append(&2, Zo.Zone, Sa.Spots(wh), x0), Wh.spots(wh, Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)))) : Tk.Cells.in(ps, _); Wi.cells.behind(ps, Sa.Spots(wh), x0, h)) : Tk.Cells.in(ps, x)}
  +y0 = {List.append(&2, Zo.Zone, Sa.Spots(gone), x) : Zo.Zones()}
  +y1 = {List.append(&2, Zo.Zone, Sa.Arrays(l), y0) : Zo.Zones()}
  +y2 = {List.append(&2, Zo.Zone, Re.Rec.zones(rs), y1) : Zo.Zones()}
  +y3 = {List.append(&2, Zo.Zone, Re.Link.zones(ls, a, N.Prog.two(g)), y2) : Zo.Zones()}
  Wi.cells.behind(ps, Sa.Control(a, N.Prog.two(g)), y3, Wi.cells.behind(ps, Re.Link.zones(ls, a, N.Prog.two(g)), y2, Wi.cells.behind(ps, Re.Rec.zones(rs), y1, Wi.cells.behind(ps, Sa.Arrays(l), y0, Wi.cells.behind(ps, Sa.Spots(gone), x, hx)))))

def one.lift(e: Rs.One, +a: Nat, +g: N.Prog, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), h: Mz.One.cells(e, a, Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g))))) -> Mz.One.cells(e, a, Re.Zones(g, l, cs, rs, ls, gone)):
  match e h:
    case Rs.One{True{}, True{}, _, _, _, _, _} +h:
      own(g, l, cs, rs, ls, gone, Mz.Halves(a), h)
    case Rs.One{True{}, False{}, _, _, _, _, _} _:
      Unit{}
    case Rs.One{False{}, _, _, _, _, _, _} _:
      Unit{}

# LEMMA
def lifts(es: Rs.Ones(), +a: Nat, +g: N.Prog, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), h: Mz.All.cells(es, a, Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g))))) -> Mz.All.cells(es, a, Re.Zones(g, l, cs, rs, ls, gone)):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{+e, +rest} Tuple{x, y}:
      (one.lift(e, a, g, l, cs, rs, ls, gone, x), lifts(rest, Rs.Next(e, a), g, l, cs, rs, ls, gone, y))

# LEMMA
def covers(+y: Rt.Layout, +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +of: Ap.Of(ss, l, s)) -> P.Cover(Wa.Room(y, s), Re.Own.spans(ss, l, y)):
  %Equal.sym(H.Spots(), Re.Own.spans(ss, l, y), Ap.app(S.Space.spans(y, s), Nil{}), Es.own(ss, y, l, s, of)) : P.Cover(Wa.Room(y, s), _)
  Mc.room.in(y, s)

# Words of control
# ----------------

def word(+zs: Zo.Zones(), +start: U32, +i: U32, h: Yes(Tt.Writes(zs, 0, U32.add(start, i)))) -> Mk.One(zs, start, 0, i):
  Inl{({==}, h)}

def saves.of(+l: Nat, +two: Nat, +zs: Zo.Zones(), +vs: List<&2, U32>, +v: Mm.Buffers, h: Sk.Spots.in(Sk.Saved(), zs, Ko.Start(l, two), Ko.Rel(two))) -> Mk.Ins(So.Puts(two, vs, v), zs, Ko.Start(l, two)):
  (+a6, (+a7, (+a8, (+a9, (+a10, (+a45, (+a20, (+a21, (+a22, (+a44, (+a103, _))))))))))) = h
  (Inl{({==}, a103)}, (Inl{({==}, a44)}, (Inl{({==}, a22)}, (Inl{({==}, a21)}, (Inl{({==}, a20)}, (Inl{({==}, a45)}, (Inl{({==}, a10)}, (Inl{({==}, a9)}, (Inl{({==}, a8)}, (Inl{({==}, a7)}, (Inl{({==}, a6)}, Unit{})))))))))))

# LEMMA
def saves(+l: Nat, +two: Nat, +zs: Zo.Zones(), +vs: List<&2, U32>, +v: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), lo: Jk.Low(l, two, zs)) -> Mk.Ins(So.Puts(two, vs, v), zs, Ko.Start(l, two)):
  saves.of(l, two, zs, vs, v, Jk.saved(l, two, zs, hl, ro, lo))

def value(+l: Nat, +two: Nat, +zs: Zo.Zones(), +i: Nat, +k: Nat, +n: Nat, +hk: Gc.Le(1n+k, n), +lo: Gc.Le(64n, i), +wi: Gc.Le(Nat.add(n, i), Sl.Slice.links(two)), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +z: Oz.In(zs, Zo.Zone{True{}, 0, Nat.add(Jk.Start(l, two), 6n), Nat.sub(Sl.Slice.links(two), 6n)})) -> Mk.One(zs, Ko.Start(l, two), 0, U32.add(Gr.U(i), Gr.U(k))):
  %Gr.nat(i, k) : Mk.One(zs, Ko.Start(l, two), 0, _)
  Inl{({==}, Jk.low(l, two, zs, Nat.add(i, k), K.le.trans(6n, i, Nat.add(i, k), K.le.trans(6n, 64n, i, {==}, lo), K.le.add(i, k)), Qu.up(i, k, n, Sl.Slice.links(two), hk, wi), hl, ro, z))}

def value.first(+l: Nat, +two: Nat, +zs: Zo.Zones(), +i: Nat, +n: Nat, +wi: Gc.Le(Nat.add(1n+n, i), Sl.Slice.links(two)), +lo: Gc.Le(64n, i), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +z: Oz.In(zs, Zo.Zone{True{}, 0, Nat.add(Jk.Start(l, two), 6n), Nat.sub(Sl.Slice.links(two), 6n)})) -> Mk.One(zs, Ko.Start(l, two), 0, Gr.U(i)):
  Inl{({==}, Jk.low(l, two, zs, i, K.le.trans(6n, 64n, i, {==}, lo), K.le.trans(1n+i, Nat.add(1n+n, i), Sl.Slice.links(two), K.le.right(n, i), wi), hl, ro, z))}

# LEMMA
def gives(g: Ta.Gave, +l: Nat, +two: Nat, +zs: Zo.Zones(), +i: Nat, +lo: Gc.Le(64n, i), wi: Ta.Within(g, i, Sl.Slice.links(two)), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +z: Oz.In(zs, Zo.Zone{True{}, 0, Nat.add(Jk.Start(l, two), 6n), Nat.sub(Sl.Slice.links(two), 6n)})) -> Mk.Ins(Ta.Gives(g, Gr.U(i)), zs, Ko.Start(l, two)):
  match g wi:
    case Ta.Gave.none{} _:
      Unit{}
    case Ta.Gave.one{_, _} +wi:
      (value(l, two, zs, i, 1n, 2n, {==}, lo, wi, hl, ro, z), (value.first(l, two, zs, i, 1n, wi, lo, hl, ro, z), Unit{}))
    case Ta.Gave.two{_, _, _, _} +wi:
      (value(l, two, zs, i, 3n, 4n, {==}, lo, wi, hl, ro, z), (value(l, two, zs, i, 2n, 4n, {==}, lo, wi, hl, ro, z), (value(l, two, zs, i, 1n, 4n, {==}, lo, wi, hl, ro, z), (value.first(l, two, zs, i, 3n, wi, lo, hl, ro, z), Unit{}))))

# The two words
# -------------

# the words of the memory that the lane writes at each look at its last frame. t: where the frames end
def Two(+t: U32, +bb: Nat) -> Data:
  Gc.And({U32.sub(t, 1920) == Ls.At(bb) : U32}, {U32.sub(t, 2) == Ls.At(Td2.Late(bb)) : U32})

# LEMMA
def tops(+bb: Nat, +c: Nat, +x: Nat, +zs: Zo.Zones(), +start: U32, h: Tk.Cells.in([Ls.At(bb), Ls.At(Td2.Late(bb))], zs)) -> Mk.Ins(Td2.Cs(bb, c, x), zs, start):
  (+a, (+b, _)) = h
  (Inr{({==}, b)}, (Inr{({==}, a)}, Unit{}))

# LEMMA
def puts(p: La.Two, +t: U32, +bb: Nat, +zs: Zo.Zones(), +start: U32, +e: Two(t, bb), h: Tk.Cells.in([Ls.At(bb), Ls.At(Td2.Late(bb))], zs)) -> Mk.Ins(La.Puts(p, t), zs, start):
  match p e h:
    case La.Two.none{} _ _:
      Unit{}
    case La.Two.both{_, _} Tuple{+e1, +e2} Tuple{+a, Tuple{+b, _}}:
      (Inr{({==}, (%Equal.sym(U32, U32.sub(t, 2), Ls.At(Td2.Late(bb)), e2) : Yes(Tt.Writes(zs, 1, _)); b))}, (Inr{({==}, (%Equal.sym(U32, U32.sub(t, 1920), Ls.At(bb), e1) : Yes(Tt.Writes(zs, 1, _)); a))}, Unit{}))

def same(+i: U32) -> Yes(St.Same(1, i, 1, i)):
  Q.eq.same(i)

def or.l(a: Bool, +b: Bool, h: Yes(a)) -> Yes(Bool.or(a, b)):
  match a h:
    case True{} _:
      {==}
    case False{} h:
      K.ff(Yes(b), h)

def or.r(a: Bool, +b: Bool, h: Yes(b)) -> Yes(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

# LEMMA
def hides(p: La.Two, +t: U32, +bb: Nat, +c: Nat, +x: Nat, e: Two(t, bb)) -> Sx.Covers(La.Puts(p, t), Td2.Cs(bb, c, x)):
  match p e:
    case La.Two.none{} _:
      Unit{}
    case La.Two.both{_, _} Tuple{+e1, +e2}:
      +a = Ls.At(bb)
      +b = Ls.At(Td2.Late(bb))
      ((%Equal.sym(U32, U32.sub(t, 2), b, e2) : Yes(Sx.Has(Td2.Cs(bb, c, x), 1, _)); or.l(St.Same(1, b, 1, b), Bool.or(St.Same(1, a, 1, b), False{}), same(b))),
        ((%Equal.sym(U32, U32.sub(t, 1920), a, e1) : Yes(Sx.Has(Td2.Cs(bb, c, x), 1, _)); or.r(St.Same(1, b, 1, a), Bool.or(St.Same(1, a, 1, a), False{}), or.l(St.Same(1, a, 1, a), False{}, same(a)))), Unit{}))

# The cells of the two words
def cells(+g: N.Prog, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +s: S.Space, +bb: Nat, +eb: {Ro2.First(s) == bb : Nat}, +of: Ap.Of(N.Cells.lanes(cs), l, s), +hf: Qc.Fits(bb)) -> Tk.Cells.in([Ls.At(bb), Ls.At(Td2.Late(bb))], Re.Zones(g, l, cs, rs, ls, gone)):
  +y = N.Prog.layout(g)
  own(g, l, cs, rs, ls, gone, [Ls.At(bb), Ls.At(Td2.Late(bb))], (%Equal.sym(H.Spots(), Re.Own.spans(N.Cells.lanes(cs), l, y), Ap.app(S.Space.spans(y, s), Nil{}), Es.own(N.Cells.lanes(cs), y, l, s, of)) : Tk.Cells.in([Ls.At(bb), Ls.At(Td2.Late(bb))], Sa.Spots(_));
    %eb : Tk.Cells.in([Ls.At(_), Ls.At(Td2.Late(_))], Sa.Spots(Ap.app(S.Space.spans(y, s), Nil{}))); Qc.own.space(s, y, (%Equal.sym(Nat, Ro2.First(s), bb, eb) : Qc.Fits(_); hf))))
