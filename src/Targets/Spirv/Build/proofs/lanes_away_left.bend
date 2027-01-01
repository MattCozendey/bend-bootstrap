# The first lane away waits for a record: in any bank
# ==================================================

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_begin.bend as Ab
import ./lanes_away_done.bend as Dn
import ./lanes_away_known.bend as Kw0
import ./lanes_away_leaves.bend as Lv2
import ./lanes_away_look.bend as Al
import ./lanes_away_none.bend as No
import ./lanes_away_opened.bend as Ao
import ./lanes_away_room.bend as Rm
import ./lanes_away_same.bend as Sa
import ./lanes_away_saves.bend as Sv
import ./lanes_away_split.bend as As
import ./lanes_away_state.bend as Ap
import ./lanes_away_task.bend as At
import ./lanes_away_words.bend as Aw
import ./lanes_bridge.bend as Br
import ./lanes_lane_sets.bend as Ls
import ./lanes_left_found.bend as Lf0
import ./lanes_left_given.bend as Lg
import ./lanes_left_state.bend as Lst
import ./lanes_noted_left.bend as Nd
import ./lanes_now.bend as N
import ./lanes_state.bend as S

def Xs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

def below(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +us: Mm.Buffers, h: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us)) -> S.Yes(U32.is_lt(r, 2)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+r2, _}}}}}}}}}:
      r2

def ran(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers, +tn: U32, +pk: U32, +cl: U32, +gr: U32, +xs: Xs(), +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +qn: Nc.Beside, +fs: S.Frames(), +es: Es(), +pg: Nat, +h1: Gc.Le(1n, w), +mi: Ao.Mine(N.Prog.two(g), w, tn, Ao.Reads(r), pk, cl, gr, vs, bs), +eb: {N.Other(r) == Me.Bit(Ao.Reads(r)) : U32}, +wr: Aw.Wrote(N.Prog.two(g), bs, us), +pa: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us), +ti: N.Task.in(N.All.tasks(a), S.Task{own, S.Hand.leaves{0n}, S.Point.waits{id, o, qn, fs}, es}), +go: L.Has.all(Ls.Loads(m, jo, se, rd, fc, rp), vs), +sa: Sv.Same(N.Prog.two(g), us, U32.from_nat(m), jo, se, rd, fc, rp), +be: Kw0.Before(N.Prog.two(g), w, w0, r, e, vs, bs, xs), +sz: Nd.Sized(bs, pg),
    h: Hp.Ex(Nat, i1 => Hp.Ex(S.Offer, o1 => Hp.Ex(S.Frames(), f1 => Gc.And({own == Some{S.Own{i1, o1, f1}} : Maybe<&2, S.Own>}, Lv2.Lane(N.Prog.two(g), Ao.Reads(r), us, pg, 1n+List.length(&2, S.Entry, es), i1, id)))))) -> Dn.Lands(N.Prog.two(g), vs, bs):
  match h:
    case Tuple{+i1, Tuple{+o1, Tuple{+f1, Tuple{+eo, +la}}}}:
      +two = N.Prog.two(g)
      Lv2.paged(i, g, q, s, r, e, w, w0, a, vs, bs, us, tn, pk, cl, gr, xs, m, jo, se, rd, fc, rp, own, id, o, qn, fs, es, pg, 1n+List.length(&2, S.Entry, es), o1, f1, i1, h1, mi, eb, wr, pa, ti, eo, go, sa, be, Dn.long(two, w, w0, r, e, vs, bs, xs, be), sz, No.had(two, w, tn, Ao.Reads(r), pk, cl, gr, vs, bs, mi), As.base.of(two, w, tn, Ao.Reads(r), pk, cl, gr, vs, bs, mi), la)

def lane(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers, +tn: U32, +pk: U32, +cl: U32, +gr: U32, +xs: Xs(), +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +qn: Nc.Beside, +fs: S.Frames(), +es: Es(), +pg: Nat, +cs: S.Cells, +h1: Gc.Le(1n, w), +mi: Ao.Mine(N.Prog.two(g), w, tn, Ao.Reads(r), pk, cl, gr, vs, bs), +eb: {N.Other(r) == Me.Bit(Ao.Reads(r)) : U32}, +wr: Aw.Wrote(N.Prog.two(g), bs, us), +pa: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us), +ti: N.Task.in(N.All.tasks(a), S.Task{own, S.Hand.leaves{0n}, S.Point.waits{id, o, qn, fs}, es}), +go: L.Has.all(Ls.Loads(m, jo, se, rd, fc, rp), vs), +sa: Sv.Same(N.Prog.two(g), us, U32.from_nat(m), jo, se, rd, fc, rp), +be: Kw0.Before(N.Prog.two(g), w, w0, r, e, vs, bs, xs), +sz: Nd.Sized(bs, pg), +gv: Lg.Given(N.Prog.two(g), w, bs), +re: N.Cells.real(N.Prog.layout(g), us, cs), h: Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(us, 0n, N.Prog.two(g), v), Gc.And(Lf0.Left(us, v, N.Prog.two(g), N.Cells.notes(cs), 1n+List.length(&2, S.Entry, es), id), Lst.Mine(g, own, 0n, id, cs, v))))) -> Dn.Lands(N.Prog.two(g), vs, bs):
  match h:
    case Tuple{+v, Tuple{+vw, Tuple{+lf, +mn}}}:
      +two = N.Prog.two(g)
      +sm = {Ab.small(two, w, bs, gv) : Sw.Small(two)}
      ran(i, g, q, s, r, e, w, w0, a, vs, bs, us, tn, pk, cl, gr, xs, m, jo, se, rd, fc, rp, own, id, o, qn, fs, es, pg, h1, mi, eb, wr, pa, ti, go, sa, be, sz,
        Lv2.lane.of(g, Ao.Reads(r), cs, us, v, own, id, 1n+List.length(&2, S.Entry, es), pg, sm, Al.size(us, bs, two, w, wr, gv), Sa.sized(pg, bs, us, Sa.sym(us, bs, Sa.wrote(two, bs, us, sm, wr)), sz), re, vw, lf, lf, mn))

def paged(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers, +tn: U32, +pk: U32, +cl: U32, +gr: U32, +xs: Xs(), +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +qn: Nc.Beside, +fs: S.Frames(), +es: Es(), +cs: S.Cells, +h1: Gc.Le(1n, w), +mi: Ao.Mine(N.Prog.two(g), w, tn, Ao.Reads(r), pk, cl, gr, vs, bs), +eb: {N.Other(r) == Me.Bit(Ao.Reads(r)) : U32}, +wr: Aw.Wrote(N.Prog.two(g), bs, us), +pa: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us), +ti: N.Task.in(N.All.tasks(a), S.Task{own, S.Hand.leaves{0n}, S.Point.waits{id, o, qn, fs}, es}), +go: L.Has.all(Ls.Loads(m, jo, se, rd, fc, rp), vs), +sa: Sv.Same(N.Prog.two(g), us, U32.from_nat(m), jo, se, rd, fc, rp), +be: Kw0.Before(N.Prog.two(g), w, w0, r, e, vs, bs, xs), +gv: Lg.Given(N.Prog.two(g), w, bs), +vi: Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(us, 0n, N.Prog.two(g), v), Gc.And(Lf0.Left(us, v, N.Prog.two(g), N.Cells.notes(cs), 1n+List.length(&2, S.Entry, es), id), Lst.Mine(g, own, 0n, id, cs, v)))), z: Hp.Ex(Nat, p => Nd.Sized(bs, p)), ha: As.Cells.has(g, q, a, cs, us)) -> Dn.Lands(N.Prog.two(g), vs, bs):
  match z ha:
    case Tuple{+pg, +sz} Tuple{+m1, +st}:
      lane(i, g, q, s, r, e, w, w0, a, vs, bs, us, tn, pk, cl, gr, xs, m, jo, se, rd, fc, rp, own, id, o, qn, fs, es, pg, cs, h1, mi, eb, wr, pa, ti, go, sa, be, sz, gv, Rm.real(g, q, a, cs, us, m1, st), vi)

def known(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers, +tn: U32, +pk: U32, +cl: U32, +gr: U32, +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +qn: Nc.Beside, +fs: S.Frames(), +es: Es(), +cs: S.Cells, +h1: Gc.Le(1n, w), +mi: Ao.Mine(N.Prog.two(g), w, tn, Ao.Reads(r), pk, cl, gr, vs, bs), +eb: {N.Other(r) == Me.Bit(Ao.Reads(r)) : U32}, +wr: Aw.Wrote(N.Prog.two(g), bs, us), +pa: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us), +ti: N.Task.in(N.All.tasks(a), S.Task{own, S.Hand.leaves{0n}, S.Point.waits{id, o, qn, fs}, es}), +vi: Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(us, 0n, N.Prog.two(g), v), Gc.And(Lf0.Left(us, v, N.Prog.two(g), N.Cells.notes(cs), 1n+List.length(&2, S.Entry, es), id), Lst.Mine(g, own, 0n, id, cs, v)))), +ha: As.Cells.has(g, q, a, cs, us), +gv: Lg.Given(N.Prog.two(g), w, bs), h: Kw0.Known(N.Turn{g, q, s, r, e, w}, w0, vs, bs, us)) -> Dn.Lands(N.Prog.two(g), vs, bs):
  match h:
    case Tuple{+xs, Tuple{+m, Tuple{+jo, Tuple{+se, Tuple{+rd, Tuple{+fc, Tuple{+rp, Tuple{Tuple{Tuple{+go, _}, +sa}, +be}}}}}}}}:
      paged(i, g, q, s, r, e, w, w0, a, vs, bs, us, tn, pk, cl, gr, xs, m, jo, se, rd, fc, rp, own, id, o, qn, fs, es, cs, h1, mi, eb, wr, pa, ti, go, sa, be, gv, vi, Dn.whole(N.Prog.two(g), w, bs, gv), ha)

# LEMMA. c: the bank in which the lane said that it leaves
def leaves(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers, +tn: U32, +pk: U32, +cl: U32, +gr: U32, +c: Bool, +cs: S.Cells, +z: S.Task, +h1: Gc.Le(1n, w), +mi: Ao.Mine(N.Prog.two(g), w, tn, Ao.Reads(r), pk, cl, gr, vs, bs), +eb: {N.Other(r) == Me.Bit(Ao.Reads(r)) : U32}, +wr: Aw.Wrote(N.Prog.two(g), bs, us), +pa: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us), +ti: N.Task.in(N.All.tasks(a), z), +ha: As.Cells.has(g, q, a, cs, us), +gv: Lg.Given(N.Prog.two(g), w, bs), +kn: Kw0.Known(N.Turn{g, q, s, r, e, w}, w0, vs, bs, us), h: At.Leaves(g, Me.Bit(c), e, S.Said.ids(N.All.said(a)), cs, us, z)) -> Dn.Lands(N.Prog.two(g), vs, bs):
  match h:
    case Tuple{+own, Tuple{+id, Tuple{+o, Tuple{+qn, Tuple{+fs, Tuple{+es, Tuple{+ez, +l}}}}}}}:
      known(i, g, q, s, r, e, w, w0, a, vs, bs, us, tn, pk, cl, gr, own, id, o, qn, fs, es, cs, h1, mi, eb, wr, pa, (%ez : N.Task.in(N.All.tasks(a), _); ti), Lst.there(g, c, e, S.Said.ids(N.All.said(a)), cs, us, own, 0n, id, o, qn, fs, es, l), ha, gv, kn)

def given(+two: Nat, +w: Nat, +gr: U32, +vs: Xs(), +bs: Mm.Buffers, h: As.Base.of(two, w, gr, vs, bs)) -> Lg.Given(two, w, bs):
  K.p2.fst(Lg.Given(two, w, bs), Gc.And(Bt.Vars.has(vs, Ma.Run(), 1), S.Link.is(bs, two, G.At.ground(), gr)), h)

# LEMMA. Cases 3 to 7
def left(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers, +tn: U32, +pk: U32, +cl: U32, +gr: U32, +cs: S.Cells, +z: S.Task, +h1: Gc.Le(1n, w), +mi: Ao.Mine(N.Prog.two(g), w, tn, Ao.Reads(r), pk, cl, gr, vs, bs), +eb: {N.Other(r) == Me.Bit(Ao.Reads(r)) : U32}, +wr: Aw.Wrote(N.Prog.two(g), bs, us), +pa: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us), +ti: N.Task.in(N.All.tasks(a), z), +ha: As.Cells.has(g, q, a, cs, us), +kn: Kw0.Known(N.Turn{g, q, s, r, e, w}, w0, vs, bs, us), h: Gc.Alt(At.Leaves(g, r, e, S.Said.ids(N.All.said(a)), cs, us, z), At.Leaves(g, N.Other(r), e, S.Said.ids(N.All.said(a)), cs, us, z))) -> Dn.Lands(N.Prog.two(g), vs, bs):
  match h:
    case Inl{+l}:
      +c = U32.is_eq(r, 1)
      +ec = {Equal.sym(U32, Me.Bit(c), r, Br.bit.of(r, below(i, g, q, s, r, e, w, w0, a, us, pa))) : {r == Me.Bit(c) : U32}}
      +gv = {given(N.Prog.two(g), w, gr, vs, bs, As.base.of(N.Prog.two(g), w, tn, Ao.Reads(r), pk, cl, gr, vs, bs, mi)) : Lg.Given(N.Prog.two(g), w, bs)}
      leaves(i, g, q, s, r, e, w, w0, a, vs, bs, us, tn, pk, cl, gr, c, cs, z, h1, mi, eb, wr, pa, ti, ha, gv, kn, (%ec : At.Leaves(g, _, e, S.Said.ids(N.All.said(a)), cs, us, z); l))
    case Inr{+l}:
      +c = U32.is_eq(r, 1)
      +ec = {Equal.sym(U32, Me.Bit(c), r, Br.bit.of(r, below(i, g, q, s, r, e, w, w0, a, us, pa))) : {r == Me.Bit(c) : U32}}
      +gv = {given(N.Prog.two(g), w, gr, vs, bs, As.base.of(N.Prog.two(g), w, tn, Ao.Reads(r), pk, cl, gr, vs, bs, mi)) : Lg.Given(N.Prog.two(g), w, bs)}
      leaves(i, g, q, s, r, e, w, w0, a, vs, bs, us, tn, pk, cl, gr, Ao.Reads(r), cs, z, h1, mi, eb, wr, pa, ti, ha, gv, kn, (%eb : At.Leaves(g, _, e, S.Said.ids(N.All.said(a)), cs, us, z); l))
