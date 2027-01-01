# The places of the first lane, when a lane gives its offer back
# ===============================================================
#
# Ki.Grows of ./lanes_stay_kind.bend, for the cells Now of ./lanes_room.bend. The memory of the first lane ends where it did, or at the end of a page.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as Gl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_apart.bend as Ap
import ./lanes_goes.bend as Go
import ./lanes_ground_memory.bend as Mg
import ./lanes_holds.bend as H
import ./lanes_lane.bend as L
import ./lanes_next_opens.bend as Nx
import ./lanes_now.bend as N
import ./lanes_pieces.bend as P
import ./lanes_rest.bend as Re
import ./lanes_stay_kind.bend as Ki
import ./lanes_state.bend as S
import ./lanes_grows.bend as Gg9
import ./lanes_room.bend as Ro2

def Lanes() -> Data:
  List<&2, S.Lane>

def Grow(+y: Rt.Layout, +l: Nat, +cs: S.Cells, +ds: S.Cells) -> Data:
  Gc.Alt({Nat.is_eq(l, 0n) == False{} : Bool}, Ki.Places.in(Re.Own.spans(N.Cells.lanes(ds), 0n, y), Re.Own.all(N.Cells.lanes(cs), 0n, y)))

def paged(+y: Rt.Layout, +old: Nat, +r2: Gc.Regs, h: Mg.Paged(y, r2)) -> Gc.Le(Nat.add(Nat.sub(Gc.Regs.end(r2), old), old), Nat.add(Re.Ahead(), old)):
  match h:
    case Tuple{Tuple{+p, Tuple{+q, Tuple{_, +le}}}, _}:
      Gg9.far(old, Gc.Regs.end(r2), p, q, le)

def end(+y: Rt.Layout, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +fin: Nat, +r2: Gc.Regs, +i: Nat, h: Gc.Alt({Gc.Regs.end(r2) == fin : Nat}, Mg.Paged(y, r2))) ->
  S.In([Gc.Spot{0n, 1n}, Gc.Spot{old, Re.Ahead()}, Gc.Spot{Nat.sub(base, S.Watch.words()), S.Watch.words()}, Gc.Spot{start, i}, Gc.Spot{old, Nat.sub(fin, old)}], old, Nat.sub(Gc.Regs.end(r2), old)):
  match h:
    case Inr{+p}:
      Inr{Inl{(K.le.refl(old), paged(y, old, r2, p))}}
    case Inl{+ee}:
      Inr{Inr{Inr{Inr{Inl{(K.le.refl(old), (%Equal.sym(Nat, Gc.Regs.end(r2), fin, ee) : Gc.Le(Nat.add(Nat.sub(_, old), old), Nat.add(Nat.sub(fin, old), old)); K.le.refl(Nat.add(Nat.sub(fin, old), old))))}}}}}

def ends(+y: Rt.Layout, s: S.Space, +e: Nat, +nx: Nt.Wd, h: Ro2.Ends(0n, s, e), p: Mg.Paged(y, Go.Space.regs(Ro2.Grown(s, e, nx)))) -> Gc.Alt({Gc.Regs.end(Go.Space.regs(Ro2.Grown(s, e, nx))) == N.Space.last(s) : Nat}, Mg.Paged(y, Go.Space.regs(Ro2.Grown(s, e, nx)))):
  match s h p:
    case S.Space{_, _, _, _, Gc.Regs{_, _, _, _, _, _, _, _}, _} Inl{q} _:
      Inl{q}
    case S.Space{_, _, _, _, Gc.Regs{_, _, _, _, _, _, _, _}, _} Inr{_} p:
      Inr{p}

def places(+y: Rt.Layout, +q: Ss.Fix, +i: Nat, +j: Nat, s: S.Space, +e: Nat, +nx: Nt.Wd, h: Gc.Alt({Gc.Regs.end(Go.Space.regs(Ro2.Grown(s, e, nx))) == N.Space.last(s) : Nat}, Mg.Paged(y, Go.Space.regs(Ro2.Grown(s, e, nx))))) ->
  Ki.Places.in(S.Spaces.spans([S.Lane{j, Ro2.Grown(s, e, nx)}], y), List.append(&2, Gc.Spot, Re.Whole([S.Lane{i, s}], 0n), S.Spaces.spans([S.Lane{i, s}], y))):
  match s h:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{+hp, +l, +from, +to, +top, +full, +end0, +n0}, +lay} h:
      (Inr{Inr{Inl{(K.le.refl(Nat.sub(base, S.Watch.words())), K.le.refl(Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words()))))}}},
        (Inr{Inr{Inr{Inl{(K.le.refl(start), K.le.refl(Nat.add(Nat.sub(Nat.add(Rt.Layout.spare(y), lim), start), start)))}}}},
          (end(y, start, lim, base, old, end0, Gc.Regs{hp, l, from, to, top, full, e, nx}, Nat.sub(Nat.add(Rt.Layout.spare(y), lim), start), h), Unit{})))

def on(+y: Rt.Layout, +q: Ss.Fix, +ss: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd, h: Gc.Alt({Gc.Regs.end(Go.Space.regs(Ro2.Grown(s, e, nx))) == N.Space.last(s) : Nat}, Mg.Paged(y, Go.Space.regs(Ro2.Grown(s, e, nx)))), a: Sigma<&2, &2, Nat, i => {Re.Lanes.only(ss, 0n) == [S.Lane{i, s}] : Lanes()}>,
  b: Sigma<&2, &2, Nat, i => {Re.Lanes.only(P.Lanes.put(ss, 0n, Ro2.Grown(s, e, nx)), 0n) == [S.Lane{i, Ro2.Grown(s, e, nx)}] : Lanes()}>) -> Ki.Places.in(Re.Own.spans(P.Lanes.put(ss, 0n, Ro2.Grown(s, e, nx)), 0n, y), Re.Own.all(ss, 0n, y)):
  match a b:
    case Tuple{+i, e1} Tuple{+j, d}:
      +s2 = {Ro2.Grown(s, e, nx) : S.Space}
      %Equal.sym(Lanes(), Re.Lanes.only(P.Lanes.put(ss, 0n, s2), 0n), [S.Lane{j, s2}], d) : Ki.Places.in(S.Spaces.spans(_, y), Re.Own.all(ss, 0n, y))
      %Equal.sym(Lanes(), Re.Lanes.only(ss, 0n), [S.Lane{i, s}], e1) : Ki.Places.in(S.Spaces.spans([S.Lane{j, s2}], y), List.append(&2, Gc.Spot, Re.Whole(_, 0n), S.Spaces.spans(_, y)))
      places(y, q, i, j, s, e, nx, h)

# LEMMA
def grow(l: Nat, +y: Rt.Layout, +q: Ss.Fix, +rs: Re.Recs(), +m: H.Mem(), +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd, of: Ap.Of(ss, l, s), en: Ro2.Ends(l, s, e), pg: Mg.Paged(y, Go.Space.regs(Ro2.Grown(s, e, nx)))) -> Grow(y, l, S.Cells{m, shown, notes, ss}, Ro2.Now(rs, S.Cells{m, shown, notes, ss}, l, s, e, nx)):
  match l of en pg:
    case 1n+_ _ _ _:
      Inl{{==}}
    case 0n of en pg:
      +s2 = {Ro2.Grown(s, e, nx) : S.Space}
      Inr{on(y, q, ss, s, e, nx, ends(y, s, e, nx, en, pg), Gg9.only.some(ss, 0n, s, of), Gg9.only.some(P.Lanes.put(ss, 0n, s2), 0n, s2, Nx.put.of(ss, 0n, s2, {==})))}
