# The first lane says what it owes: all tasks
# ===============================================
#
# As ./lanes_rest_walk.bend, when the turn writes only halves that no task reads, whatever they say: the word may be 2, and a task may want its record.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_task.bend as Ta
import ./lanes_rest_kinds.bend as Ki
import ./lanes_rest_tasks.bend as Tk
import ./lanes_rest_waits.bend as Wa
import ./lanes_said_kinds.bend as Kis
import ./lanes_said_waits.bend as Was
import ./lanes_said_parks.bend as Pks
import ./lanes_rest_walk.bend as Old
import ./lanes_said_off.bend as Pf

def goes(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Pf.Recs.off(rs, ids), +e: U32, +said: Re.Nats(), +own: Maybe<&2, S.Own>, hd: S.Hand, p: S.Point, +es: Old.Es(), +way: Pf.Pays(N.Prog.two(g), u), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), f: Old.Fit(own, hd, p, es, l, ids), a: N.Task.goes.far(nr, g, e, said, S.Cells{m, shown, ns, ss}, u, S.Task{own, hd, p, es})) -> N.Task.goes.far(nr, g, e, said, S.Cells{k, shown2, ns2, ss2}, w, S.Task{own, hd, p, es}):
  match hd p f a:
    case S.Hand.runs{+i} S.Point.call{+c} Tuple{f1, Tuple{_, Tuple{_, f4}}} a:
      Kis.goes(nr, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, e, said, i, own, c, es, Old.alone(Nat.is_eq(l, i), f1), f4, way, h, a)
    case S.Hand.runs{_} S.Point.waits{_, _, _, _} _ no:
      match no:
    case S.Hand.parks{} _ _ no:
      match no:
    case S.Hand.leaves{_} _ _ no:
      match no:
    case S.Hand.left{} _ _ no:
      match no:

def due(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Pf.Recs.off(rs, ids), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, own: Maybe<&2, S.Own>, hd: S.Hand, +p: S.Point, +es: Old.Es(), +hw: Gc.Le(wd, 64n), +bk: Wa.Bank(r), +ex: Tk.Extra(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, N.Other(r)), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), f: Old.Fit(own, hd, p, es, l, ids), a: N.Task.due(N.Turn{g, q, s, r, e, wd}, o, S.Cells{m, shown, ns, ss}, u, S.Task{own, hd, p, es})) -> N.Task.due(N.Turn{g, q, s, r, e, wd}, o, S.Cells{k, shown2, ns2, ss2}, w, S.Task{own, hd, p, es}):
  match own hd f a:
    case Some{S.Own{+id, +fr, +fs}} S.Hand.runs{+i} Tuple{f1, Tuple{f2, _}} a:
      Pks.due(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, q, s, r, e, wd, o, id, fr, fs, i, p, es, hw, Wa.other(r, bk), Old.alone(Nat.is_eq(l, i), f1), ex, f2, h, a)
    case None{} _ _ no:
      match no:
    case Some{S.Own{_, _, _}} S.Hand.parks{} _ no:
      match no:
    case Some{S.Own{_, _, _}} S.Hand.leaves{_} _ no:
      match no:
    case Some{S.Own{_, _, _}} S.Hand.left{} _ no:
      match no:

def leaves(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Pf.Recs.off(rs, ids), +b: U32, +bk: Wa.Bank(b), +e: U32, +said: Re.Nats(), +own: Maybe<&2, S.Own>, hd: S.Hand, p: S.Point, +es: Old.Es(), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), f: Old.Fit(own, hd, p, es, l, ids), a: N.Task.leaves(g, b, e, said, S.Cells{m, shown, ns, ss}, u, S.Task{own, hd, p, es})) -> N.Task.leaves(g, b, e, said, S.Cells{k, shown2, ns2, ss2}, w, S.Task{own, hd, p, es}):
  match hd p f a:
    case S.Hand.leaves{+i} S.Point.waits{+id, +o, +r, +fs} Tuple{f1, Tuple{_, Tuple{Tuple{f3, _}, f4}}} a:
      Was.leaves(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, b, e, said, i, own, id, o, r, fs, es, bk, Old.alone(Nat.is_eq(l, i), f1), f3, f4, h, a)
    case S.Hand.leaves{_} S.Point.call{_} _ no:
      match no:
    case S.Hand.runs{_} _ _ no:
      match no:
    case S.Hand.parks{} _ _ no:
      match no:
    case S.Hand.left{} _ _ no:
      match no:

def left(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Pf.Recs.off(rs, ids), +b: U32, +bk: Wa.Bank(b), +own: Maybe<&2, S.Own>, hd: S.Hand, p: S.Point, +es: Old.Es(), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), f: Old.Fit(own, hd, p, es, l, ids), a: N.Task.left(b, S.Cells{m, shown, ns, ss}, u, S.Task{own, hd, p, es})) -> N.Task.left(b, S.Cells{k, shown2, ns2, ss2}, w, S.Task{own, hd, p, es}):
  match hd p f a:
    case S.Hand.left{} S.Point.waits{+id, +o, +r, +fs} Tuple{_, Tuple{_, Tuple{Tuple{f3, _}, f4}}} a:
      Was.left(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, b, own, id, o, r, fs, es, bk, f3, f4, h, a)
    case S.Hand.left{} S.Point.call{_} _ no:
      match no:
    case S.Hand.runs{_} _ _ no:
      match no:
    case S.Hand.parks{} _ _ no:
      match no:
    case S.Hand.leaves{_} _ _ no:
      match no:

def parks(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Pf.Recs.off(rs, ids), +said: Re.Nats(), own: Maybe<&2, S.Own>, hd: S.Hand, p: S.Point, +es: Old.Es(), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), f: Old.Fit(own, hd, p, es, l, ids), a: N.Task.parks(g, said, S.Cells{m, shown, ns, ss}, u, S.Task{own, hd, p, es})) -> N.Task.parks(g, said, S.Cells{k, shown2, ns2, ss2}, w, S.Task{own, hd, p, es}):
  match own hd p f a:
    case None{} S.Hand.parks{} S.Point.waits{+id, +o, +r, +fs} Tuple{f1, Tuple{_, Tuple{Tuple{f3, _}, f4}}} a:
      Pks.parks(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, said, id, o, r, fs, es, Old.alone(Nat.is_eq(l, 0n), f1), f3, f4, h, a)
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

def now(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Pf.Recs.off(rs, ids), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +said: Re.Nats(), +own: Maybe<&2, S.Own>, +hd: S.Hand, +p: S.Point, +es: Old.Es(), +hw: Gc.Le(wd, 64n), +bk: Wa.Bank(r), +way: Pf.Pays(N.Prog.two(g), u), +ex: Tk.Extra(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, N.Other(r)), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +f: Old.Fit(own, hd, p, es, l, ids),
  a: N.Task.now.far(nr, N.Turn{g, q, s, r, e, wd}, o, said, S.Cells{m, shown, ns, ss}, u, S.Task{own, hd, p, es})) -> N.Task.now.far(nr, N.Turn{g, q, s, r, e, wd}, o, said, S.Cells{k, shown2, ns2, ss2}, w, S.Task{own, hd, p, es}):
  match a:
    case Inl{a}:
      Inl{goes(nr, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, e, said, own, hd, p, es, way, h, f, a)}
    case Inr{Inl{a}}:
      Inr{Inl{due(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, q, s, r, e, wd, o, own, hd, p, es, hw, bk, ex, h, f, a)}}
    case Inr{Inr{Inl{a}}}:
      Inr{Inr{Inl{leaves(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, r, bk, e, said, own, hd, p, es, h, f, a)}}}
    case Inr{Inr{Inr{Inl{a}}}}:
      Inr{Inr{Inr{Inl{leaves(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, N.Other(r), Wa.other(r, bk), e, said, own, hd, p, es, h, f, a)}}}}
    case Inr{Inr{Inr{Inr{Inl{Tuple{a, b}}}}}}:
      Inr{Inr{Inr{Inr{Inl{(left(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, r, bk, own, hd, p, es, h, f, a), left(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, N.Other(r), Wa.other(r, bk), own, hd, p, es, h, f, b))}}}}}
    case Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Inr{Inr{Inr{Inr{Inr{parks(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, said, own, hd, p, es, h, f, a)}}}}}

def walk(+nr: Maybe<&2, N.Far>, ts: Re.Tasks(), +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Pf.Recs.off(rs, ids), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +said: Re.Nats(), +hw: Gc.Le(wd, 64n), +bk: Wa.Bank(r), +way: Pf.Pays(N.Prog.two(g), u), +ex: Tk.Extra(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, N.Other(r)), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), f: Old.Fits(ts, l, ids), a: N.Tasks.now.far(nr, ts, N.Turn{g, q, s, r, e, wd}, o, said, S.Cells{m, shown, ns, ss}, u)) ->
  N.Tasks.now.far(nr, ts, N.Turn{g, q, s, r, e, wd}, o, said, S.Cells{k, shown2, ns2, ss2}, w):
  match ts way f a:
    case Nil{} _ _ _:
      Unit{}
    case Con{S.Task{+own, +hd, +p, +es}, +rest} +way Tuple{f, fr} Tuple{a, ar}:
      (now(nr, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, q, s, r, e, wd, o, said, own, hd, p, es, hw, bk, way, ex, h, f, a), walk(nr, rest, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, q, s, r, e, wd, o, said, hw, bk, way, ex, h, fr, ar))
