# A lane says that it gave its task up: the tasks of the other lanes
# ==================================================================
#
# As ./lanes_rest_walk.bend, for the turn of ./lanes_flag.bend. Another lane may work for this record, so here nothing is asked of the records that the others work for.
#
#   tasks    LEMMA

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/rel.bend as Rl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/board_text.bend as Bt
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_saved_memory.bend as Me2
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as Vi
import ./lanes_rest_places.bend as Pl
import ./lanes_rest_clear.bend as Cl
import ./lanes_rest_seen.bend as Sn
import ./lanes_rest_shown.bend as Sh
import ./lanes_rest_held.bend as Hd
import ./lanes_rest_notes.bend as No2
import ./lanes_rest_pieces.bend as Pi
import ./lanes_rest_lane.bend as La
import ./lanes_rest_slots.bend as St
import ./lanes_rest_left.bend as Lf
import ./lanes_rest_task.bend as Ta
import ./lanes_rest_kinds.bend as Ki
import ./lanes_still_state.bend as Ss2
import ./lanes_rest_word.bend as Wo
import ./lanes_rest_tasks.bend as Tk
import ./lanes_areas.bend as As2
import ./lanes_rest_waits.bend as Wa
import ./lanes_rest_idle.bend as Id
import ./lanes_rest_parks.bend as Pk
import ./lanes_rest_walk.bend as Wk
import ./lanes_rest_due.bend as Du
import ./lanes_rest_told.bend as To
import ./lanes_flag.bend as Fw
import ./lanes_flag_deal.bend as De
import ./lanes_boots_act.bend as Ba

# what the walk knows of a task
def Fit(+own: Maybe<&2, S.Own>, +hd: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +l: Nat, +ids: Re.Nats()) -> Data:
  Gc.And(Wk.No(S.Nats.has(Re.Hand.lanes(hd), l)), Gc.And(Unit, Gc.And(Ta.In(S.Point.ids(p), ids), Ta.In(S.Entries.ids(es), ids))))

def goes(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(Fw.Rs(id0, i0), ids, u), +e: U32, +said: Re.Nats(), +own: Maybe<&2, S.Own>, hd: S.Hand, p: S.Point, +es: List<&2, S.Entry>, +way: Ki.Ways(own, l, g, Fw.Rs(id0, i0), gone, ss, u), +h: Ta.Setting(g, l, Fw.Rs(id0, i0), ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), f: Fit(own, hd, p, es, l, ids), a: N.Task.goes.far(nr, g, e, said, S.Cells{m, shown, ns, ss}, u, S.Task{own, hd, p, es})) -> N.Task.goes.far(nr, g, e, said, S.Cells{k, shown2, ns2, ss2}, w, S.Task{own, hd, p, es}):
  match hd p f a:
    case S.Hand.runs{+i} S.Point.call{+c} Tuple{f1, Tuple{_, Tuple{_, f4}}} a:
      Ki.goes(nr, g, l, Fw.Rs(id0, i0), ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, e, said, i, own, c, es, Wk.alone(Nat.is_eq(l, i), f1), f4, way, h, a)
    case S.Hand.runs{_} S.Point.waits{_, _, _, _} _ no:
      match no:
    case S.Hand.parks{} _ _ no:
      match no:
    case S.Hand.leaves{_} _ _ no:
      match no:
    case S.Hand.left{} _ _ no:
      match no:

# what due asks of the turn
def Dues(+g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +r: U32, +o: Nat) -> Data:
  Gc.And(Gc.Le(1n+l, o), Gc.And(S.Yes(U32.is_lt(r, 2)), Gc.And(De.Behind(g, l, id0, i0, ls, gone, cs, u, w, cs2, Nil{}), Du.Has(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, r))))

def due(+g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +t: S.Task, +hw: Gc.Le(wd, 64n), ex: Dues(g, l, id0, i0, ls, gone, cs, cs2, u, w, r, o), a: N.Task.due(N.Turn{g, q, s, r, e, wd}, o, cs, u, t)) -> N.Task.due(N.Turn{g, q, s, r, e, wd}, o, cs2, w, t):
  match ex:
    case Tuple{+ho, Tuple{+hr, Tuple{+be, +hv}}}:
      De.due(t, g, l, id0, i0, ls, gone, cs, u, w, cs2, Nil{}, q, s, r, e, wd, o, ho, hw, be, hr, hv, a)

def leaves(+g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(Fw.Rs(id0, i0), ids, u), +b: U32, +bk: Wa.Bank(b), +e: U32, +said: Re.Nats(), +own: Maybe<&2, S.Own>, hd: S.Hand, p: S.Point, +es: List<&2, S.Entry>, +h: Ta.Setting(g, l, Fw.Rs(id0, i0), ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), f: Fit(own, hd, p, es, l, ids), a: N.Task.leaves(g, b, e, said, S.Cells{m, shown, ns, ss}, u, S.Task{own, hd, p, es})) -> N.Task.leaves(g, b, e, said, S.Cells{k, shown2, ns2, ss2}, w, S.Task{own, hd, p, es}):
  match hd p f a:
    case S.Hand.leaves{+i} S.Point.waits{+id, +o, +r, +fs} Tuple{f1, Tuple{_, Tuple{Tuple{f3, _}, f4}}} a:
      Wa.leaves(g, l, Fw.Rs(id0, i0), ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, b, e, said, i, own, id, o, r, fs, es, bk, Wk.alone(Nat.is_eq(l, i), f1), f3, f4, h, a)
    case S.Hand.leaves{_} S.Point.call{_} _ no:
      match no:
    case S.Hand.runs{_} _ _ no:
      match no:
    case S.Hand.parks{} _ _ no:
      match no:
    case S.Hand.left{} _ _ no:
      match no:

def left(+g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(Fw.Rs(id0, i0), ids, u), +b: U32, +bk: Wa.Bank(b), +own: Maybe<&2, S.Own>, hd: S.Hand, p: S.Point, +es: List<&2, S.Entry>, +h: Ta.Setting(g, l, Fw.Rs(id0, i0), ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), f: Fit(own, hd, p, es, l, ids), a: N.Task.left(b, S.Cells{m, shown, ns, ss}, u, S.Task{own, hd, p, es})) -> N.Task.left(b, S.Cells{k, shown2, ns2, ss2}, w, S.Task{own, hd, p, es}):
  match hd p f a:
    case S.Hand.left{} S.Point.waits{+id, +o, +r, +fs} Tuple{_, Tuple{_, Tuple{Tuple{f3, _}, f4}}} a:
      Wa.left(g, l, Fw.Rs(id0, i0), ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, b, own, id, o, r, fs, es, bk, f3, f4, h, a)
    case S.Hand.left{} S.Point.call{_} _ no:
      match no:
    case S.Hand.runs{_} _ _ no:
      match no:
    case S.Hand.parks{} _ _ no:
      match no:
    case S.Hand.leaves{_} _ _ no:
      match no:

def parks(+g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(Fw.Rs(id0, i0), ids, u), +said: Re.Nats(), own: Maybe<&2, S.Own>, hd: S.Hand, p: S.Point, +es: List<&2, S.Entry>, +h: Ta.Setting(g, l, Fw.Rs(id0, i0), ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), f: Fit(own, hd, p, es, l, ids), a: N.Task.parks(g, said, S.Cells{m, shown, ns, ss}, u, S.Task{own, hd, p, es})) -> N.Task.parks(g, said, S.Cells{k, shown2, ns2, ss2}, w, S.Task{own, hd, p, es}):
  match own hd p f a:
    case None{} S.Hand.parks{} S.Point.waits{+id, +o, +r, +fs} Tuple{f1, Tuple{_, Tuple{Tuple{f3, _}, f4}}} a:
      Pk.parks(g, l, Fw.Rs(id0, i0), ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, said, id, o, r, fs, es, Wk.alone(Nat.is_eq(l, 0n), f1), f3, f4, h, a)
    case None{} S.Hand.parks{} S.Point.call{_} _ no:
      match no:
    case None{} S.Hand.runs{_} _ _ no:
      match no:
    case None{} S.Hand.leaves{_} _ _ no:
      match no:
    case None{} S.Hand.left{} _ _ no:
      match no:
    case Some{_} _ _ _ no:
      match no:

# LEMMA
def now(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(Fw.Rs(id0, i0), ids, u), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +said: Re.Nats(), +own: Maybe<&2, S.Own>, +hd: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +hw: Gc.Le(wd, 64n), +bk: Wa.Bank(r), +way: Ki.Ways(own, l, g, Fw.Rs(id0, i0), gone, ss, u), +ex: Dues(g, l, id0, i0, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, r, o), +h: Ta.Setting(g, l, Fw.Rs(id0, i0), ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +f: Fit(own, hd, p, es, l, ids),
  a: N.Task.now.far(nr, N.Turn{g, q, s, r, e, wd}, o, said, S.Cells{m, shown, ns, ss}, u, S.Task{own, hd, p, es})) -> N.Task.now.far(nr, N.Turn{g, q, s, r, e, wd}, o, said, S.Cells{k, shown2, ns2, ss2}, w, S.Task{own, hd, p, es}):
  match a:
    case Inl{a}:
      Inl{goes(nr, g, l, id0, i0, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, e, said, own, hd, p, es, way, h, f, a)}
    case Inr{Inl{a}}:
      Inr{Inl{due(g, l, id0, i0, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, q, s, r, e, wd, o, S.Task{own, hd, p, es}, hw, ex, a)}}
    case Inr{Inr{Inl{a}}}:
      Inr{Inr{Inl{leaves(g, l, id0, i0, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, r, bk, e, said, own, hd, p, es, h, f, a)}}}
    case Inr{Inr{Inr{Inl{a}}}}:
      Inr{Inr{Inr{Inl{leaves(g, l, id0, i0, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, N.Other(r), Wa.other(r, bk), e, said, own, hd, p, es, h, f, a)}}}}
    case Inr{Inr{Inr{Inr{Inl{Tuple{a, b}}}}}}:
      Inr{Inr{Inr{Inr{Inl{(left(g, l, id0, i0, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, r, bk, own, hd, p, es, h, f, a), left(g, l, id0, i0, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, N.Other(r), Wa.other(r, bk), own, hd, p, es, h, f, b))}}}}}
    case Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Inr{Inr{Inr{Inr{Inr{parks(g, l, id0, i0, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, said, own, hd, p, es, h, f, a)}}}}}

# The list
# --------

def Fits(ts: Re.Tasks(), +l: Nat, +ids: Re.Nats()) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{S.Task{+own, +hd, +p, +es}, rest}:
      Gc.And(Fit(own, hd, p, es, l, ids), Fits(rest, l, ids))

def walk(+nr: Maybe<&2, N.Far>, ts: Re.Tasks(), +g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(Fw.Rs(id0, i0), ids, u), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +said: Re.Nats(), +hw: Gc.Le(wd, 64n), +bk: Wa.Bank(r), +way: Wk.Ways(ts, l, g, Fw.Rs(id0, i0), gone, ss, u), +ex: Dues(g, l, id0, i0, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, r, o), +h: Ta.Setting(g, l, Fw.Rs(id0, i0), ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), f: Fits(ts, l, ids), a: N.Tasks.now.far(nr, ts, N.Turn{g, q, s, r, e, wd}, o, said, S.Cells{m, shown, ns, ss}, u)) ->
  N.Tasks.now.far(nr, ts, N.Turn{g, q, s, r, e, wd}, o, said, S.Cells{k, shown2, ns2, ss2}, w):
  match ts way f a:
    case Nil{} _ _ _:
      Unit{}
    case Con{S.Task{+own, +hd, +p, +es}, +rest} +way Tuple{f, fr} Tuple{a, ar}:
      (now(nr, g, l, id0, i0, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, q, s, r, e, wd, o, said, own, hd, p, es, hw, bk, Wk.way.head(own, hd, p, es, rest, l, g, Fw.Rs(id0, i0), gone, ss, u, way), ex, h, f, a), walk(nr, rest, g, l, id0, i0, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, q, s, r, e, wd, o, said, hw, bk, Wk.way.tail(own, hd, p, es, rest, l, g, Fw.Rs(id0, i0), gone, ss, u, way), ex, h, fr, ar))

def but.of(+own: Maybe<&2, S.Own>, +hd: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +r: Re.Tasks(), +l: Nat, +ids: Re.Nats(), n: Wk.No(S.Nats.has(Re.Hand.lanes(hd), l)), pi: Ta.In(S.Point.ids(p), ids), i2: Gc.And(Ta.In(S.Entries.ids(es), ids), Ta.In(S.Tasks.wants(r), ids)), next: Ta.In(S.Tasks.wants(r), ids) -> Fits(r, l, ids)) -> Fits(Con{S.Task{own, hd, p, es}, r}, l, ids):
  match i2:
    case Tuple{ei, wi}:
      ((n, (Unit{}, (pi, ei))), next(wi))

def but.con(+own: Maybe<&2, S.Own>, +hd: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +r: Re.Tasks(), +l: Nat, +ids: Re.Nats(), n: Wk.No(S.Nats.has(Re.Hand.lanes(hd), l)), b: Gc.And(Ta.In(S.Point.ids(p), ids), Ta.In(List.append(&2, Nat, S.Entries.ids(es), S.Tasks.wants(r)), ids)), next: Ta.In(S.Tasks.wants(r), ids) -> Fits(r, l, ids)) -> Fits(Con{S.Task{own, hd, p, es}, r}, l, ids):
  match b:
    case Tuple{pi, c}:
      but.of(own, hd, p, es, r, l, ids, n, pi, Wk.in.left(S.Entries.ids(es), S.Tasks.wants(r), ids, c), next)

def but.pick(b: Bool, +own: Maybe<&2, S.Own>, +hd: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +r: Re.Tasks(), +l: Nat, +ids: Re.Nats(), +e: {Re.Hand.not(Re.Hand.lanes(hd), l) == b : Bool}, i2: Ta.In(S.Tasks.wants(Bool.pick(Re.Tasks(), b, Con{S.Task{own, hd, p, es}, r}, r)), ids), next: Ta.In(S.Tasks.wants(r), ids) -> Fits(r, l, ids)) -> Fits(Bool.pick(Re.Tasks(), b, Con{S.Task{own, hd, p, es}, r}, r), l, ids):
  match b:
    case True{}:
      but.con(own, hd, p, es, r, l, ids, Wk.not.in(S.Nats.has(Re.Hand.lanes(hd), l), e), Wk.in.left(S.Point.ids(p), List.append(&2, Nat, S.Entries.ids(es), S.Tasks.wants(r)), ids, i2), next)
    case False{}:
      next(i2)

def but(us: Re.Tasks(), +l: Nat, +ids: Re.Nats(), i2: Ta.In(S.Tasks.wants(Re.Tasks.but(us, l)), ids)) -> Fits(Re.Tasks.but(us, l), l, ids):
  match us i2:
    case Nil{} _:
      Unit{}
    case Con{S.Task{+own, +hd, +p, +es}, +rest} i2:
      but.pick(Re.Hand.not(Re.Hand.lanes(hd), l), own, hd, p, es, Re.Tasks.but(rest, l), l, ids, {==}, i2, j2 => but(rest, l, ids, j2))

# LEMMA. Nobody of the others wants this record
def tasks(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +id: Nat, +i: U32, +ls: List<&2, U32>, +gone: Re.Spots(), cs: S.Cells, cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, Fw.Rs(id, i), ls, gone, cs, cs2, u, w), +us: Re.Tasks(), +said: Re.Nats(), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +h6: Fw.Six(i),
  +way: Gc.Alt(Re.Back.fine(l, g, Fw.Rs(id, i), gone, cs, u), Wk.Owned(Re.Tasks.but(us, l))), +hv: Du.Has(g, l, Fw.Rs(id, i), ls, gone, cs, cs2, u, w, r), +re: N.Cells.real(N.Prog.layout(g), u, cs), +no: Wk.No(S.Nats.has(S.Tasks.wants(Re.Tasks.but(us, l)), id)), +mb: Re.Links.boards(ls), a: N.Tasks.now.far(nr, Re.Tasks.but(us, l), N.Turn{g, q, s, r, e, wd}, 1n+l, said, cs, u)) ->
  N.Tasks.now.far(nr, Re.Tasks.but(us, l), N.Turn{g, q, s, r, e, wd}, 1n+l, said, cs2, w):
  match cs cs2 st way hv re a:
    case S.Cells{+m, +shown, +ns, +ss} S.Cells{+k, +shown2, +ns2, +ss2} +st +way +hv +re a:
      +ts = Re.Tasks.but(us, l)
      +rs = Fw.Rs(id, i)
      +ids = S.Tasks.wants(ts)
      +c1 = {S.Cells{m, shown, ns, ss} : S.Cells}
      +c2 = {S.Cells{k, shown2, ns2, ss2} : S.Cells}
      walk(nr, ts, g, l, id, i, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, (Inl{no}, Unit{}), q, s, r, e, wd, 1n+l, said, hw, Ba.bit(r, b => Wa.Bank(b), hr, Inl{{==}}, Inr{{==}}), way, (K.le.refl(1n+l), (hr, (De.behind(g, l, id, i, ls, gone, c1, u, w, c2, Nil{}, To.pre(g, l, rs, ls, gone, c1, c2, u, w, st, mb), h6, st), hv))),
        Wk.setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, st, re), but(us, l, ids, Wk.in.all(ids)), a)
