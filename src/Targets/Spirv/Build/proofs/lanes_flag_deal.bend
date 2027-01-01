# A lane says that it gave its task up: who takes what still holds
# ================================================================
#
# As Deal.law of ./lanes_rest_boards.bend, for the turn of ./lanes_flag.bend. Here the record may be one that another task works for.
#
#   due      LEMMA: one task that a lane will begin
#   deal     LEMMA

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_make_numbers.bend as Mn
import ./lanes_enter_numbers.bend as En
import ./lanes_boots_act.bend as Ac
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as V
import ./lanes_rest_held.bend as He
import ./lanes_rest_told.bend as Wo
import ./lanes_rest_pieces.bend as Pi
import ./lanes_rest_record.bend as Rd
import ./lanes_rest_boards.bend as Bo
import ./lanes_rest_first.bend as Fi
import ./lanes_rest_lines.bend as Ln
import ./lanes_rest_room.bend as Rm
import ./lanes_rest_others.bend as Ot
import ./lanes_flag.bend as Fw
import ./lanes_rest_due.bend as Du

def Tasks() -> Data:
  List<&2, S.Task>

# what the turn of l is for the lanes behind it
def Behind(+g: N.Prog, +l: Nat, +id: Nat, +i: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +cs2: S.Cells, +ts: Re.Tasks()) -> Data:
  Gc.And(Gc.And(Wo.Pre(g, l, Fw.Rs(id, i), ls, gone, cs, u, w), Fw.Six(i)), Gc.And(Re.Cells.step(N.Prog.layout(g), l, Fw.Rs(id, i), gone, cs, cs2), Gc.And(Re.Gone.right(l, g, gone, cs, u), Re.Recs.now(Fw.Rs(id, i), cs, u, w))))

def due(t: S.Task, +g: N.Prog, +l: Nat, +id: Nat, +i: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +cs2: S.Cells, +ts: Re.Tasks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +be: Behind(g, l, id, i, ls, gone, cs, u, w, cs2, ts), +hr: S.Yes(U32.is_lt(r, 2)), +hv: Du.Has(g, l, Fw.Rs(id, i), ls, gone, cs, cs2, u, w, r), h: N.Task.due(N.Turn{g, q, s, r, e, wd}, o, cs, u, t)) -> N.Task.due(N.Turn{g, q, s, r, e, wd}, o, cs2, w, t):
  match t be h:
    case S.Task{Some{S.Own{+id1, +f, +fs}}, S.Hand.runs{+n}, +p, +es} Tuple{Tuple{+st, +ha}, Tuple{+cst, Tuple{+gr, +rn}}} Tuple{Tuple{Tuple{+h0, +h1}, wa}, Tuple{c, Tuple{rec, Tuple{+xs, Tuple{+j, Tuple{+k, Tuple{+hk, Tuple{sh, Tuple{Tuple{+len, wi}, Tuple{+tk, sl}}}}}}}}}}:
      +b = U32.is_eq(N.Other(r), 1)
      +hx = {K.le.trans(List.length(&2, U32, xs), wd, 64n, len, hw) : Gc.Le(List.length(&2, U32, xs), 64n)}
      (((h0, h1), Du.waits.at(n, g, l, Fw.Rs(id, i), ls, gone, cs, cs2, u, w, K.le.trans(1n+l, o, n, ho, h0), K.le.trans(1n+n, wd, 64n, h1, hw), r, hr, e, hv, wa)), (c, (Fw.at(g, l, id, i, gone, cs, cs2, u, w, id1, S.Offer.frame(f), fs, ha, cst, gr, rn, rec),
        (xs, (j, (k, (hk, (Bo.shown(xs, g, l, Fw.Rs(id, i), ls, gone, cs, u, w, 0n, b, e, hx, st, sh), (Ln.wide(xs, g, l, Fw.Rs(id, i), ls, gone, cs, u, w, N.Other(r), wd, Ln.other(r, hr), st, (len, wi)), (tk, Bo.place(b, 1n+k, g, l, Fw.Rs(id, i), ls, gone, cs, u, w, j, S.Bytes(id1), K.le.trans(1n+j, List.length(&2, U32, xs), 64n, Bo.offer.lane(xs, n, j, k, tk), hx), hk, st, sl)))))))))))
    case S.Task{None{}, _, _, _} _ no:
      no
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.parks{}, _, _} _ no:
      no
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.leaves{_}, _, _} _ no:
      no
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.left{}, _, _} _ no:
      no

def takers(n: Nat, +k: Nat, +g: N.Prog, +l: Nat, +id: Nat, +i: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +cs2: S.Cells, +ts: Re.Tasks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +xs: List<&2, U32>, +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +be: Behind(g, l, id, i, ls, gone, cs, u, w, cs2, ts), +hr: S.Yes(U32.is_lt(r, 2)), +hv: Du.Has(g, l, Fw.Rs(id, i), ls, gone, cs, cs2, u, w, r), h: N.Takers.now(n, k, N.Turn{g, q, s, r, e, wd}, o, cs, u, xs, ts)) -> N.Takers.now(n, k, N.Turn{g, q, s, r, e, wd}, o, cs2, w, xs, ts):
  match n h:
    case 0n _:
      Unit{}
    case 1n+p Tuple{Inl{a}, c}:
      (Inl{a}, takers(p, 1n+k, g, l, id, i, ls, gone, cs, u, w, cs2, ts, q, s, r, e, wd, o, xs, ho, hw, be, hr, hv, c))
    case 1n+p Tuple{Inr{Inl{a}}, c}:
      (Inr{Inl{a}}, takers(p, 1n+k, g, l, id, i, ls, gone, cs, u, w, cs2, ts, q, s, r, e, wd, o, xs, ho, hw, be, hr, hv, c))
    case 1n+p Tuple{Inr{Inr{Tuple{+t, Tuple{+j, Tuple{a, d}}}}}, c}:
      (Inr{Inr{(t, (j, (a, due(t, g, l, id, i, ls, gone, cs, u, w, cs2, ts, q, s, r, e, wd, o, ho, hw, be, hr, hv, d))))}}, takers(p, 1n+k, g, l, id, i, ls, gone, cs, u, w, cs2, ts, q, s, r, e, wd, o, xs, ho, hw, be, hr, hv, c))

def deal.of(+g: N.Prog, +l: Nat, +id: Nat, +i: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +cs2: S.Cells, +ts: Re.Tasks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +w0: Nat, +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +be: Behind(g, l, id, i, ls, gone, cs, u, w, cs2, ts), +hr: S.Yes(U32.is_lt(r, 2)), +hv: Du.Has(g, l, Fw.Rs(id, i), ls, gone, cs, cs2, u, w, r), +st: Wo.Pre(g, l, Fw.Rs(id, i), ls, gone, cs, u, w), h: N.Deal.now(N.Turn{g, q, s, r, e, wd}, o, w0, ts, cs, u)) -> N.Deal.now(N.Turn{g, q, s, r, e, wd}, o, w0, ts, cs2, w):
  match h:
    case Tuple{+xs, Tuple{a, Tuple{+c, d}}}:
      +hx = {(%Equal.sym(Nat, List.length(&2, U32, xs), Nat.min(wd, w0), c) : Gc.Le(_, 64n); K.le.trans(Nat.min(wd, w0), wd, 64n, Mx.min.l(wd, w0), hw)) : Gc.Le(List.length(&2, U32, xs), 64n)}
      (xs, (Bo.shown(xs, g, l, Fw.Rs(id, i), ls, gone, cs, u, w, 0n, U32.is_eq(N.Other(r), 1), e, hx, st, a), (c, takers(Nat.sub(wd, o), o, g, l, id, i, ls, gone, cs, u, w, cs2, ts, q, s, r, e, wd, o, xs, ho, hw, be, hr, hv, d))))

def behind(+g: N.Prog, +l: Nat, +id: Nat, +i: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +cs2: S.Cells, +ts: Re.Tasks(), +pr: Wo.Pre(g, l, Fw.Rs(id, i), ls, gone, cs, u, w), +ha: Fw.Six(i), st: Re.Step(g, l, Fw.Rs(id, i), ls, gone, cs, cs2, u, w)) -> Behind(g, l, id, i, ls, gone, cs, u, w, cs2, ts):
  match st:
    case Tuple{_, Tuple{_, Tuple{+cst, Tuple{Tuple{+gr, +rn}, _}}}}:
      ((pr, ha), (cst, (gr, rn)))
