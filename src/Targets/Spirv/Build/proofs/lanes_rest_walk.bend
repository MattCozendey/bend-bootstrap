# The tasks of the other lanes, all of them
# =========================================
#
# For ./lanes_rest_tasks.bend. LEMMA setting: what Step and Cells.real say, for the cases. LEMMA now: one task. LEMMA walk: a list of them.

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

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Es() -> Data:
  List<&2, S.Entry>

# From Step
# ---------

def page(p: Nat) -> No(Nat.is_eq(6n, Nat.mul(p, N.Page.words()))):
  match p:
    case 0n:
      {==}
    case 1n+_:
      {==}

def page24(p: Nat) -> No(Nat.is_eq(24n, Nat.mul(p, N.Page.words()))):
  match p:
    case 0n:
      {==}
    case 1n+_:
      {==}

def Three(+gone: Re.Spots(), +two: Nat) -> Data:
  Gc.And(Cl.Sizes(gone, 6n), Gc.And(Cl.Sizes(gone, 24n), Cl.Sizes(gone, Nat.add(24n, two))))

def sizes.of(l: Nat, +g: N.Prog, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, h: Re.Piece.gone(l, g, gone, cs, u)) -> Three(gone, N.Prog.two(g)):
  match l h:
    case 0n no:
      match no:
    case 1n++i Tuple{+p, Tuple{+c, Tuple{_, Tuple{+e, Tuple{_, z}}}}}:
      +n = N.Piece.pages(c)
      %Equal.sym(Re.Spots(), gone, [N.Piece.spot(i, p, c)], e) : Three(_, N.Prog.two(g))
      ((page(n), Unit{}), ((page24(n), Unit{}), (Ta.flip(Nat.mul(n, N.Page.words()), Nat.add(24n, N.Prog.two(g)), z), Unit{})))

def sizes(+l: Nat, +g: N.Prog, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, h: Re.Gone.right(l, g, gone, cs, u)) -> Three(gone, N.Prog.two(g)):
  match h:
    case Inl{+e}:
      %Equal.sym(Re.Spots(), gone, Nil{}, e) : Three(_, N.Prog.two(g))
      (Unit{}, (Unit{}, Unit{}))
    case Inr{a}:
      sizes.of(l, g, gone, cs, u, a)

def setting.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +js: Re.Spots(), +e: {shown2 == List.append(&2, Gc.Spot, js, shown) : Re.Spots()}, kp: Gc.And(Sn.Known(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w), Sn.Parts(g, S.Cells{m, shown, ns, ss})), nw: Re.Shown.new(js, Re.New.places(ss, l, N.Prog.layout(g), gone)), le: {P.Lanes.less(ss, l) == P.Lanes.less(ss2, l) : List<&2, S.Lane>}, had: Re.All.had(ns, List.append(&2, Gc.Spot, ns2, gone)), few: N.Spaces.few(ss2),
  th: Three(gone, N.Prog.two(g)), la: S.Cells.last(N.Prog.layout(g), shown, ns, ss), re: N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, ns, ss})) -> Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w):
  match kp th re:
    case Tuple{a, b} Tuple{z1, Tuple{z2, z3}} Tuple{_, Tuple{+n, Tuple{sz, _}}}:
      ((a, (b, (had, ((js, e), (z1, (z2, z3)))))), ((few, le), ((n, (sz, la)), (js, (e, nw)))))

def last(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, h: S.Cells.fine(y, S.Cells{m, shown, ns, ss})) -> S.Cells.last(y, shown, ns, ss):
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

def setting.go(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, st: Re.Step(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w), kp: Gc.And(Sn.Known(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w), Sn.Parts(g, S.Cells{m, shown, ns, ss})), re: N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, ns, ss})) -> Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w):
  match st:
    case Tuple{_, Tuple{_, Tuple{Tuple{Tuple{+fine, _}, Tuple{Tuple{Tuple{+js, Tuple{+e, nw}}, le}, Tuple{Tuple{Tuple{_, had}, _}, Tuple{Tuple{_, few}, _}}}}, Tuple{Tuple{gr, _}, _}}}}:
      setting.of(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, js, e, kp, nw, le, had, few, sizes(l, g, gone, S.Cells{m, shown, ns, ss}, u, gr), last(N.Prog.layout(g), m, shown, ns, ss, fine), re)

# LEMMA
def setting(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w), +re: N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, ns, ss})) -> Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w):
  setting.go(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, st, Hd.known(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, st, re), re)

# One task
# --------

def alone(b: Bool, h: No(Bool.or(b, False{}))) -> No(b):
  match b:
    case True{}:
      h
    case False{}:
      {==}

def Own.in(own: Maybe<&2, S.Own>, +ids: Re.Nats()) -> Data:
  match own:
    case None{}:
      Unit
    case Some{S.Own{+id, _, _}}:
      S.Yes(S.Nats.has(ids, id))

# what the walk knows of a task
def Fit(+own: Maybe<&2, S.Own>, +hd: S.Hand, +p: S.Point, +es: Es(), +l: Nat, +ids: Re.Nats()) -> Data:
  Gc.And(No(S.Nats.has(Re.Hand.lanes(hd), l)), Gc.And(Own.in(own, ids), Gc.And(Ta.In(S.Point.ids(p), ids), Ta.In(S.Entries.ids(es), ids))))

def goes(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(rs, ids, u), +e: U32, +said: Re.Nats(), +own: Maybe<&2, S.Own>, hd: S.Hand, p: S.Point, +es: Es(), +way: Ki.Ways(own, l, g, rs, gone, ss, u), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), f: Fit(own, hd, p, es, l, ids), a: N.Task.goes.far(nr, g, e, said, S.Cells{m, shown, ns, ss}, u, S.Task{own, hd, p, es})) -> N.Task.goes.far(nr, g, e, said, S.Cells{k, shown2, ns2, ss2}, w, S.Task{own, hd, p, es}):
  match hd p f a:
    case S.Hand.runs{+i} S.Point.call{+c} Tuple{f1, Tuple{_, Tuple{_, f4}}} a:
      Ki.goes(nr, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, e, said, i, own, c, es, alone(Nat.is_eq(l, i), f1), f4, way, h, a)
    case S.Hand.runs{_} S.Point.waits{_, _, _, _} _ no:
      match no:
    case S.Hand.parks{} _ _ no:
      match no:
    case S.Hand.leaves{_} _ _ no:
      match no:
    case S.Hand.left{} _ _ no:
      match no:

def due(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(rs, ids, u), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, own: Maybe<&2, S.Own>, hd: S.Hand, +p: S.Point, +es: Es(), +hw: Gc.Le(wd, 64n), +bk: Wa.Bank(r), +ex: Tk.Extra(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, N.Other(r)), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), f: Fit(own, hd, p, es, l, ids), a: N.Task.due(N.Turn{g, q, s, r, e, wd}, o, S.Cells{m, shown, ns, ss}, u, S.Task{own, hd, p, es})) -> N.Task.due(N.Turn{g, q, s, r, e, wd}, o, S.Cells{k, shown2, ns2, ss2}, w, S.Task{own, hd, p, es}):
  match own hd f a:
    case Some{S.Own{+id, +fr, +fs}} S.Hand.runs{+i} Tuple{f1, Tuple{f2, _}} a:
      Pk.due(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, q, s, r, e, wd, o, id, fr, fs, i, p, es, hw, Wa.other(r, bk), alone(Nat.is_eq(l, i), f1), ex, f2, h, a)
    case None{} _ _ no:
      match no:
    case Some{S.Own{_, _, _}} S.Hand.parks{} _ no:
      match no:
    case Some{S.Own{_, _, _}} S.Hand.leaves{_} _ no:
      match no:
    case Some{S.Own{_, _, _}} S.Hand.left{} _ no:
      match no:

def leaves(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(rs, ids, u), +b: U32, +bk: Wa.Bank(b), +e: U32, +said: Re.Nats(), +own: Maybe<&2, S.Own>, hd: S.Hand, p: S.Point, +es: Es(), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), f: Fit(own, hd, p, es, l, ids), a: N.Task.leaves(g, b, e, said, S.Cells{m, shown, ns, ss}, u, S.Task{own, hd, p, es})) -> N.Task.leaves(g, b, e, said, S.Cells{k, shown2, ns2, ss2}, w, S.Task{own, hd, p, es}):
  match hd p f a:
    case S.Hand.leaves{+i} S.Point.waits{+id, +o, +r, +fs} Tuple{f1, Tuple{_, Tuple{Tuple{f3, _}, f4}}} a:
      Wa.leaves(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, b, e, said, i, own, id, o, r, fs, es, bk, alone(Nat.is_eq(l, i), f1), f3, f4, h, a)
    case S.Hand.leaves{_} S.Point.call{_} _ no:
      match no:
    case S.Hand.runs{_} _ _ no:
      match no:
    case S.Hand.parks{} _ _ no:
      match no:
    case S.Hand.left{} _ _ no:
      match no:

def left(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(rs, ids, u), +b: U32, +bk: Wa.Bank(b), +own: Maybe<&2, S.Own>, hd: S.Hand, p: S.Point, +es: Es(), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), f: Fit(own, hd, p, es, l, ids), a: N.Task.left(b, S.Cells{m, shown, ns, ss}, u, S.Task{own, hd, p, es})) -> N.Task.left(b, S.Cells{k, shown2, ns2, ss2}, w, S.Task{own, hd, p, es}):
  match hd p f a:
    case S.Hand.left{} S.Point.waits{+id, +o, +r, +fs} Tuple{_, Tuple{_, Tuple{Tuple{f3, _}, f4}}} a:
      Wa.left(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, b, own, id, o, r, fs, es, bk, f3, f4, h, a)
    case S.Hand.left{} S.Point.call{_} _ no:
      match no:
    case S.Hand.runs{_} _ _ no:
      match no:
    case S.Hand.parks{} _ _ no:
      match no:
    case S.Hand.leaves{_} _ _ no:
      match no:

def parks(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(rs, ids, u), +said: Re.Nats(), own: Maybe<&2, S.Own>, hd: S.Hand, p: S.Point, +es: Es(), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), f: Fit(own, hd, p, es, l, ids), a: N.Task.parks(g, said, S.Cells{m, shown, ns, ss}, u, S.Task{own, hd, p, es})) -> N.Task.parks(g, said, S.Cells{k, shown2, ns2, ss2}, w, S.Task{own, hd, p, es}):
  match own hd p f a:
    case None{} S.Hand.parks{} S.Point.waits{+id, +o, +r, +fs} Tuple{f1, Tuple{_, Tuple{Tuple{f3, _}, f4}}} a:
      Pk.parks(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, said, id, o, r, fs, es, alone(Nat.is_eq(l, 0n), f1), f3, f4, h, a)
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
def now(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(rs, ids, u), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +said: Re.Nats(), +own: Maybe<&2, S.Own>, +hd: S.Hand, +p: S.Point, +es: Es(), +hw: Gc.Le(wd, 64n), +bk: Wa.Bank(r), +way: Ki.Ways(own, l, g, rs, gone, ss, u), +ex: Tk.Extra(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, N.Other(r)), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +f: Fit(own, hd, p, es, l, ids),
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

# The list
# --------

def Fits(ts: Re.Tasks(), +l: Nat, +ids: Re.Nats()) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{S.Task{+own, +hd, +p, +es}, rest}:
      Gc.And(Fit(own, hd, p, es, l, ids), Fits(rest, l, ids))

# each task has a record
def Owned(ts: Re.Tasks()) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{S.Task{+own, _, _, _}, rest}:
      Gc.And({Maybe.is_none(&2, S.Own, own) == False{} : Bool}, Owned(rest))

def Ways(+ts: Re.Tasks(), +l: Nat, +g: N.Prog, +rs: Re.Recs(), +gone: Re.Spots(), +ss: List<&2, S.Lane>, +u: Mm.Buffers) -> Data:
  Gc.Alt(Ta.Way(l, g, rs, gone, ss, u), Owned(ts))

def way.head(+own: Maybe<&2, S.Own>, +hd: S.Hand, +p: S.Point, +es: Es(), +rest: Re.Tasks(), +l: Nat, +g: N.Prog, +rs: Re.Recs(), +gone: Re.Spots(), +ss: List<&2, S.Lane>, +u: Mm.Buffers, h: Ways(Con{S.Task{own, hd, p, es}, rest}, l, g, rs, gone, ss, u)) -> Ki.Ways(own, l, g, rs, gone, ss, u):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{a, _}}:
      Inr{a}

def way.tail(+own: Maybe<&2, S.Own>, +hd: S.Hand, +p: S.Point, +es: Es(), +rest: Re.Tasks(), +l: Nat, +g: N.Prog, +rs: Re.Recs(), +gone: Re.Spots(), +ss: List<&2, S.Lane>, +u: Mm.Buffers, h: Ways(Con{S.Task{own, hd, p, es}, rest}, l, g, rs, gone, ss, u)) -> Ways(rest, l, g, rs, gone, ss, u):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{_, b}}:
      Inr{b}

def walk(+nr: Maybe<&2, N.Far>, ts: Re.Tasks(), +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(rs, ids, u), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +said: Re.Nats(), +hw: Gc.Le(wd, 64n), +bk: Wa.Bank(r), +way: Ways(ts, l, g, rs, gone, ss, u), +ex: Tk.Extra(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, N.Other(r)), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), f: Fits(ts, l, ids), a: N.Tasks.now.far(nr, ts, N.Turn{g, q, s, r, e, wd}, o, said, S.Cells{m, shown, ns, ss}, u)) ->
  N.Tasks.now.far(nr, ts, N.Turn{g, q, s, r, e, wd}, o, said, S.Cells{k, shown2, ns2, ss2}, w):
  match ts way f a:
    case Nil{} _ _ _:
      Unit{}
    case Con{S.Task{+own, +hd, +p, +es}, +rest} +way Tuple{f, fr} Tuple{a, ar}:
      (now(nr, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, q, s, r, e, wd, o, said, own, hd, p, es, hw, bk, way.head(own, hd, p, es, rest, l, g, rs, gone, ss, u, way), ex, h, f, a), walk(nr, rest, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, q, s, r, e, wd, o, said, hw, bk, way.tail(own, hd, p, es, rest, l, g, rs, gone, ss, u, way), ex, h, fr, ar))

# each task of the list is one of the list
def in.con(+x: Nat, +xs: Re.Nats(), +ys: Re.Nats(), +ids: Re.Nats(), a: S.Yes(S.Nats.has(ids, x)), h: Gc.And(Ta.In(xs, ids), Ta.In(ys, ids))) -> Gc.And(Ta.In(Con{x, xs}, ids), Ta.In(ys, ids)):
  match h:
    case Tuple{b, c}:
      ((a, b), c)

def in.left(xs: Re.Nats(), +ys: Re.Nats(), +ids: Re.Nats(), h: Ta.In(List.append(&2, Nat, xs, ys), ids)) -> Gc.And(Ta.In(xs, ids), Ta.In(ys, ids)):
  match xs h:
    case Nil{} h:
      (Unit{}, h)
    case Con{+x, +rest} Tuple{a, r}:
      in.con(x, rest, ys, ids, a, in.left(rest, ys, ids, r))

def in.more(xs: Re.Nats(), +y: Nat, +ids: Re.Nats(), h: Ta.In(xs, ids)) -> Ta.In(xs, Con{y, ids}):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, rest} Tuple{a, r}:
      (P.or.right(Nat.is_eq(x, y), S.Nats.has(ids, x), a), in.more(rest, y, ids, r))

def in.all(xs: Re.Nats()) -> Ta.In(xs, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (P.or.left(Nat.is_eq(x, x), S.Nats.has(rest, x), K.eq.refl(x)), in.more(rest, x, rest, in.all(rest)))

def not.in(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> No(b):
  match b:
    case True{}:
      Equal.sym(Bool, False{}, True{}, h)
    case False{}:
      {==}

def owned(own: Maybe<&2, S.Own>, +hd: S.Hand, +p: S.Point, +es: Es(), +r: Re.Tasks(), +ids: Re.Nats(), h: Ta.In(S.Tasks.owns(Con{S.Task{own, hd, p, es}, r}), ids)) -> Gc.And(Own.in(own, ids), Ta.In(S.Tasks.owns(r), ids)):
  match own h:
    case None{} h:
      (Unit{}, h)
    case Some{S.Own{_, _, _}} Tuple{a, r1}:
      (a, r1)

def but.of(+own: Maybe<&2, S.Own>, +hd: S.Hand, +p: S.Point, +es: Es(), +r: Re.Tasks(), +l: Nat, +ids: Re.Nats(), n: No(S.Nats.has(Re.Hand.lanes(hd), l)), o: Own.in(own, ids), i1: Ta.In(S.Tasks.owns(r), ids), pi: Ta.In(S.Point.ids(p), ids), i2: Gc.And(Ta.In(S.Entries.ids(es), ids), Ta.In(S.Tasks.wants(r), ids)),
  next: Ta.In(S.Tasks.owns(r), ids) -> Ta.In(S.Tasks.wants(r), ids) -> Fits(r, l, ids)) -> Fits(Con{S.Task{own, hd, p, es}, r}, l, ids):
  match i2:
    case Tuple{ei, wi}:
      ((n, (o, (pi, ei))), next(i1)(wi))

def but.con(+own: Maybe<&2, S.Own>, +hd: S.Hand, +p: S.Point, +es: Es(), +r: Re.Tasks(), +l: Nat, +ids: Re.Nats(), n: No(S.Nats.has(Re.Hand.lanes(hd), l)), a: Gc.And(Own.in(own, ids), Ta.In(S.Tasks.owns(r), ids)), b: Gc.And(Ta.In(S.Point.ids(p), ids), Ta.In(List.append(&2, Nat, S.Entries.ids(es), S.Tasks.wants(r)), ids)),
  next: Ta.In(S.Tasks.owns(r), ids) -> Ta.In(S.Tasks.wants(r), ids) -> Fits(r, l, ids)) -> Fits(Con{S.Task{own, hd, p, es}, r}, l, ids):
  match a b:
    case Tuple{o, i1} Tuple{pi, c}:
      but.of(own, hd, p, es, r, l, ids, n, o, i1, pi, in.left(S.Entries.ids(es), S.Tasks.wants(r), ids, c), next)

def but.pick(b: Bool, +own: Maybe<&2, S.Own>, +hd: S.Hand, +p: S.Point, +es: Es(), +r: Re.Tasks(), +l: Nat, +ids: Re.Nats(), +e: {Re.Hand.not(Re.Hand.lanes(hd), l) == b : Bool}, i1: Ta.In(S.Tasks.owns(Bool.pick(Re.Tasks(), b, Con{S.Task{own, hd, p, es}, r}, r)), ids), i2: Ta.In(S.Tasks.wants(Bool.pick(Re.Tasks(), b, Con{S.Task{own, hd, p, es}, r}, r)), ids),
  next: Ta.In(S.Tasks.owns(r), ids) -> Ta.In(S.Tasks.wants(r), ids) -> Fits(r, l, ids)) -> Fits(Bool.pick(Re.Tasks(), b, Con{S.Task{own, hd, p, es}, r}, r), l, ids):
  match b:
    case True{}:
      but.con(own, hd, p, es, r, l, ids, not.in(S.Nats.has(Re.Hand.lanes(hd), l), e), owned(own, hd, p, es, r, ids, i1), in.left(S.Point.ids(p), List.append(&2, Nat, S.Entries.ids(es), S.Tasks.wants(r)), ids, i2), next)
    case False{}:
      next(i1)(i2)

# LEMMA. Those that are not in the hand of l
def but(us: Re.Tasks(), +l: Nat, +ids: Re.Nats(), i1: Ta.In(S.Tasks.owns(Re.Tasks.but(us, l)), ids), i2: Ta.In(S.Tasks.wants(Re.Tasks.but(us, l)), ids)) -> Fits(Re.Tasks.but(us, l), l, ids):
  match us i1 i2:
    case Nil{} _ _:
      Unit{}
    case Con{S.Task{+own, +hd, +p, +es}, +rest} i1 i2:
      but.pick(Re.Hand.not(Re.Hand.lanes(hd), l), own, hd, p, es, Re.Tasks.but(rest, l), l, ids, {==}, i1, i2, j1 => j2 => but(rest, l, ids, j1, j2))
