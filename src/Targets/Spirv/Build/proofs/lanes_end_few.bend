# The entries before the first offer are 8 at most
# =================================================
#
# Report reads the records from the number on that the word 44 of the lane says, so ./lanes_end_ran.bend asks for a small one. Each state of ./lanes_lane.bend gives it: of a lane with a task by its entries, of another one because it
# offers nothing.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/report_text.bend as Y
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_boards.bend as Bo
import ./lanes_still_end.bend as E
import ./lanes_end_helper.bend as He
import ./lanes_end_ids.bend as Id
import ./lanes_end_lanes.bend as La
import ./lanes_end_lead.bend as Le
import ./lanes_end_offers.bend as Of
import ./lanes_end_one.bend as On
import ./lanes_end_other.bend as Ot
import ./lanes_end_report.bend as Er
import ./lanes_end_says.bend as Sa
import ../../../../Shared/proofs/num.bend as Nu
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas.bend as Ar
import ./lanes_end_there.bend as Et
import ./lanes_end_run.bend as Ru
import ./lanes_end_shown.bend as Sh
import ./lanes_end_tasks.bend as Ta
import ./lanes_end_root.bend as Ro
import ./lanes_still_lane.bend as L0
import ./lanes_stood.bend as Sd

def Low(+two: Nat, +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => Gc.And(S.Link.is(v, two, 44, x), Gc.Le(U32.to_nat(x), 8n)))

# in a view of the slice l
def Lows(+l: Nat, +two: Nat, +yb: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(yb, l, two, v), Low(two, v)))

def few(+l: Nat, +two: Nat, +yb: Mm.Buffers, +sm: Sw.Small(two), h: Lows(l, two, yb)) -> Ru.Few(l, two, yb):
  match h:
    case (+v, (+vw, (+x, (a, b)))):
      (x, (Ln.holds(yb, two, l, Ln.Halves(two), v, 44n, x, Ln.halves(two), sm, vw, a, {==}), b))

# With entries, and without
# -------------------------

def small(+k: Nat, +h: Gc.Le(k, 8n)) -> Gc.Le(U32.to_nat(Gr.U(k)), 8n):
  %Nu.u32.from(k) : Gc.Le(U32.to_nat(_), 8n)
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(k)), k, Of.back(k, K.le.succ(k, 8n, h))) : Gc.Le(_, 8n)
  h

def len.app(ds: Le.Es(), +os: Le.Es()) -> Gc.Le(L0.Len(ds), L0.Len(List.append(&2, S.Entry, ds, os))):
  match ds:
    case Nil{}:
      K.le.of_zero(L0.Len(os))
    case Con{_, rest}:
      len.app(rest, os)

def add.le(o: Nat, +a: Nat, +b: Nat, h: Gc.Le(a, b)) -> Gc.Le(Nat.add(o, a), Nat.add(o, b)):
  match o:
    case 0n:
      h
    case 1n+p:
      add.le(p, a, b, h)

def count(+two: Nat, +v: Mm.Buffers, +o: Nat, +es: Le.Es(), h: N.Entries.count(v, two, o, es)) -> Low(two, v):
  match h:
    case (+ds, (+os, (+e, (_, (_, (+le, (a, _))))))):
      +k = {Nat.add(o, L0.Len(ds)) : Nat}
      (Gr.U(k), (a, small(k, K.le.trans(k, Nat.add(o, L0.Len(es)), 8n, (%Equal.sym(Le.Es(), es, List.append(&2, S.Entry, ds, os), e) : Gc.Le(Nat.add(o, L0.Len(ds)), Nat.add(o, L0.Len(_))); add.le(o, L0.Len(ds), L0.Len(List.append(&2, S.Entry, ds, os)), len.app(ds, os))), le))))

def none(+two: Nat, +v: Mm.Buffers, h: N.Offers.none(two, v)) -> Low(two, v):
  match h:
    case (+x, (_, (a, (_, (_, b))))):
      (x, (a, b))

# A lane with a task
# ------------------

def both.fst(+two: Nat, +v: Mm.Buffers, +o: Nat, +es: Le.Es(), +i: U32, h: Gc.And(N.Entries.count(v, two, o, es), S.Offers.at(es, v, two, i))) -> Low(two, v):
  match h:
    case (a, _):
      count(two, v, o, es, a)

def goes(+g: N.Prog, +e: U32, +l: Nat, +own: Maybe<&2, S.Own>, pt: S.Point, +es: Le.Es(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, h: N.Task.goes(g, e, said, cs, yb, S.Task{own, S.Hand.runs{l}, pt, es})) -> Lows(l, N.Prog.two(g), yb):
  match pt h:
    case S.Point.call{+c} Tuple{_, Tuple{+v, Tuple{+vw, Tuple{_, Tuple{_, Tuple{+p, Tuple{_, w}}}}}}}:
      (v, (vw, both.fst(N.Prog.two(g), v, S.Own.count(own), es, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own)))), Sh.either.words(g, l, own, c, es, cs, p, v, w))))
    case S.Point.waits{_, _, _, _} a:
      Empty.absurd(Lows(l, N.Prog.two(g), yb), a)

def runs(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, own: Maybe<&2, S.Own>, +pt: S.Point, +es: Le.Es(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, h: N.Task.now(N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, yb, S.Task{own, S.Hand.runs{l}, pt, es})) -> Lows(l, N.Prog.two(g), yb):
  match own h:
    case +own Inl{a}:
      goes(g, e, l, own, pt, es, said, cs, yb, a)
    case None{} Inr{Inl{a}}:
      Empty.absurd(Lows(l, N.Prog.two(g), yb), a)
    case Some{S.Own{_, _, _}} Inr{Inl{Tuple{Tuple{Tuple{a, _}, _}, _}}}:
      Ta.not.due(Lows(l, N.Prog.two(g), yb), l, a)
    case _ Inr{Inr{Inl{a}}}:
      Empty.absurd(Lows(l, N.Prog.two(g), yb), a)
    case _ Inr{Inr{Inr{Inl{a}}}}:
      Empty.absurd(Lows(l, N.Prog.two(g), yb), a)
    case _ Inr{Inr{Inr{Inr{Inl{Tuple{a, _}}}}}}:
      Empty.absurd(Lows(l, N.Prog.two(g), yb), a)
    case None{} Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Empty.absurd(Lows(l, N.Prog.two(g), yb), a)
    case Some{_} Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Empty.absurd(Lows(l, N.Prog.two(g), yb), a)

def leaves.then(+two: Nat, +v: Mm.Buffers, h: Gc.And(S.Link.is(v, two, 17, 4), N.Offers.none(two, v))) -> Low(two, v):
  match h:
    case (_, a):
      none(two, v, a)

def leaves.at(+g: N.Prog, +b: U32, +e: U32, +l: Nat, +own: Maybe<&2, S.Own>, pt: S.Point, +es: Le.Es(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, h: N.Task.leaves(g, b, e, said, cs, yb, S.Task{own, S.Hand.leaves{l}, pt, es})) -> Lows(l, N.Prog.two(g), yb):
  match pt h:
    case S.Point.waits{+id, +o, +r, +fs} Tuple{_, Tuple{_, Tuple{+v, Tuple{vw, Tuple{_, Tuple{_, Tuple{+p, Tuple{_, w}}}}}}}}:
      (v, (vw, leaves.then(N.Prog.two(g), v, Sh.leaves.none(g, l, own, es, r, fs, id, cs, p, v, w))))
    case S.Point.call{+c} x:
      Empty.absurd(Lows(l, N.Prog.two(g), yb), x)

def leaves(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, own: Maybe<&2, S.Own>, +pt: S.Point, +es: Le.Es(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, h: N.Task.now(N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, yb, S.Task{own, S.Hand.leaves{l}, pt, es})) -> Lows(l, N.Prog.two(g), yb):
  match own h:
    case _ Inl{a}:
      Empty.absurd(Lows(l, N.Prog.two(g), yb), a)
    case None{} Inr{Inl{a}}:
      Empty.absurd(Lows(l, N.Prog.two(g), yb), a)
    case Some{S.Own{_, _, _}} Inr{Inl{a}}:
      Empty.absurd(Lows(l, N.Prog.two(g), yb), a)
    case +own Inr{Inr{Inl{a}}}:
      leaves.at(g, r, e, l, own, pt, es, said, cs, yb, a)
    case +own Inr{Inr{Inr{Inl{a}}}}:
      leaves.at(g, N.Other(r), e, l, own, pt, es, said, cs, yb, a)
    case _ Inr{Inr{Inr{Inr{Inl{Tuple{a, _}}}}}}:
      Empty.absurd(Lows(l, N.Prog.two(g), yb), a)
    case None{} Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Empty.absurd(Lows(l, N.Prog.two(g), yb), a)
    case Some{_} Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Empty.absurd(Lows(l, N.Prog.two(g), yb), a)

# is it this one
def Had(+rest: Sh.Tasks(), +l: Nat) -> Data:
  {S.Nats.has(S.Tasks.lanes(rest), l) == True{} : Bool}

def runs.if(b: Bool, +k: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +own: Maybe<&2, S.Own>, +pt: S.Point, +es: Le.Es(), +rest: Sh.Tasks(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +eb: {Nat.is_eq(l, k) == b : Bool}, a: N.Task.now(N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, yb, S.Task{own, S.Hand.runs{k}, pt, es}), h: {b || S.Nats.has(S.Tasks.lanes(rest), l) == True{} : Bool}, next: Had(rest, l) -> Lows(l, N.Prog.two(g), yb)) -> Lows(l, N.Prog.two(g), yb):
  match b:
    case True{}:
      runs(g, q, s, r, e, w, l, own, pt, es, said, cs, yb, (%Equal.sym(Nat, l, k, K.eq.nat(l, k, eb)) : N.Task.now(N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, yb, S.Task{own, S.Hand.runs{_}, pt, es}); a))
    case False{}:
      next(h)

def leaves.if(b: Bool, +k: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +own: Maybe<&2, S.Own>, +pt: S.Point, +es: Le.Es(), +rest: Sh.Tasks(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +eb: {Nat.is_eq(l, k) == b : Bool}, a: N.Task.now(N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, yb, S.Task{own, S.Hand.leaves{k}, pt, es}), h: {b || S.Nats.has(S.Tasks.lanes(rest), l) == True{} : Bool}, next: Had(rest, l) -> Lows(l, N.Prog.two(g), yb)) -> Lows(l, N.Prog.two(g), yb):
  match b:
    case True{}:
      leaves(g, q, s, r, e, w, l, own, pt, es, said, cs, yb, (%Equal.sym(Nat, l, k, K.eq.nat(l, k, eb)) : N.Task.now(N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, yb, S.Task{own, S.Hand.leaves{_}, pt, es}); a))
    case False{}:
      next(h)

def tasks(ts: Sh.Tasks(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, a: N.Tasks.now(ts, N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, yb), h: Had(ts, l)) -> Lows(l, N.Prog.two(g), yb):
  match ts a h:
    case Nil{} _ h:
      K.ff(Lows(l, N.Prog.two(g), yb), h)
    case Con{S.Task{+own, S.Hand.runs{+k}, +pt, +es}, +rest} Tuple{a, more} h:
      runs.if(Nat.is_eq(l, k), k, g, q, s, r, e, w, l, own, pt, es, rest, said, cs, yb, {==}, a, h, h => tasks(rest, g, q, s, r, e, w, l, said, cs, yb, more, h))
    case Con{S.Task{+own, S.Hand.leaves{+k}, +pt, +es}, +rest} Tuple{a, more} h:
      leaves.if(Nat.is_eq(l, k), k, g, q, s, r, e, w, l, own, pt, es, rest, said, cs, yb, {==}, a, h, h => tasks(rest, g, q, s, r, e, w, l, said, cs, yb, more, h))
    case Con{S.Task{_, S.Hand.parks{}, _, _}, rest} Tuple{_, more} h:
      tasks(rest, g, q, s, r, e, w, l, said, cs, yb, more, h)
    case Con{S.Task{_, S.Hand.left{}, _, _}, rest} Tuple{_, more} h:
      tasks(rest, g, q, s, r, e, w, l, said, cs, yb, more, h)

# Another lane than the first one
# -------------------------------

def not.zero(+k: Nat, +i: Nat, +b: Bool, +e: {k == 0n : Nat}, h: {Nat.is_eq(1n+i, k) || b == True{} : Bool}) -> {b == True{} : Bool}:
  (%e : {Nat.is_eq(1n+i, _) || b == True{} : Bool}; h)

# the first task is never on it
def behind(ts: Sh.Tasks(), +i: Nat, h: S.Tasks.lead(ts), a: Had(ts, 1n+i)) -> Had(S.Tasks.rest(ts), 1n+i):
  match ts h a:
    case Nil{} h _:
      Empty.absurd(Had(Nil{}, 1n+i), h)
    case Con{S.Task{None{}, S.Hand.runs{+k}, _, _}, +rest} h a:
      not.zero(k, i, S.Nats.has(S.Tasks.lanes(rest), 1n+i), h, a)
    case Con{S.Task{None{}, S.Hand.parks{}, _, _}, _} _ a:
      a
    case Con{S.Task{None{}, S.Hand.leaves{_}, _, _}, +rest} h _:
      Empty.absurd(Had(rest, 1n+i), h)
    case Con{S.Task{None{}, S.Hand.left{}, _, _}, +rest} h _:
      Empty.absurd(Had(rest, 1n+i), h)
    case Con{S.Task{Some{_}, _, _, _}, +rest} h _:
      Empty.absurd(Had(rest, 1n+i), h)

def lane(+t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: Sh.Tasks(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +p: U32, +k: U32, +c: U32, +i: Nat, more: Had(ts, 1n+i) -> Lows(1n+i, N.Prog.two(g), yb), h: Ot.Now(t, g, e, o, ts, said, cs, yb, p, k, c, i)) -> Lows(1n+i, N.Prog.two(g), yb):
  match h:
    case Tuple{+v, Tuple{+vw, Tuple{_, Tuple{_, Tuple{_, Tuple{Inl{a}, _}}}}}}:
      more(a)
    case Tuple{+v, Tuple{+vw, Tuple{_, Tuple{_, Tuple{_, Tuple{Inr{a}, _}}}}}}:
      (v, (vw, none(N.Prog.two(g), v, Ta.free.none(N.Prog.two(g), v, yb, N.Cells.notes(cs), S.Tasks.owns(ts), S.Tasks.wants(ts), said, a))))

def lanes(+t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: Sh.Tasks(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +p: U32, +k: U32, +c: U32, +i: Nat, +hi: Gc.Le(2n+i, 64n), +sm: Sw.Small(N.Prog.two(g)), more: Had(ts, 1n+i) -> Lows(1n+i, N.Prog.two(g), yb), +ep: N.Lane.link(yb, N.Prog.two(g), 1n+i, G.At.epoch(), e), la: N.Lanes.now(63n, t, g, e, o, ts, said, cs, yb, p, k, c)) -> Lows(1n+i, N.Prog.two(g), yb):
  lane(t, g, e, o, ts, said, cs, yb, p, k, c, i, more, Ot.now.of(t, g, e, o, ts, said, cs, yb, p, k, c, i, sm, Ot.at(63n, i, t, g, e, o, ts, said, cs, yb, p, k, c, K.le.lt(i, 63n, hi), la), ep))

def once.lead(a: S.All, h: S.All.once(a)) -> S.Tasks.lead(N.All.tasks(a)):
  match a h:
    case S.All{_, _, _} Tuple{x, _}:
      x

def on.other(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +i: Nat, +a: S.All, +cs: S.Cells, +yb: Mm.Buffers, +p: U32, +k: U32, +c: U32, +hi: Gc.Le(2n+i, 64n), +sm: Sw.Small(N.Prog.two(g)), +ep: N.Lane.link(yb, N.Prog.two(g), 1n+i, G.At.epoch(), e), h: N.Others.now(N.Turn{g, q, s, r, e, w}, 2n+i, a, N.All.tasks(a), cs, yb, p, k, c)) -> Lows(1n+i, N.Prog.two(g), yb):
  match h:
    case (_, (ta, (_, (_, (_, la))))):
      lanes(N.Turn{g, q, s, r, e, w}, g, e, 2n+i, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs, yb, p, k, c, i, hi, sm, x => tasks(N.All.tasks(a), g, q, s, r, e, w, 1n+i, S.Said.ids(N.All.said(a)), cs, yb, ta, x), ep, la)

def off.other(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +i: Nat, +a: S.All, +cs: S.Cells, +yb: Mm.Buffers, +p: U32, +k: U32, +c: U32, +hi: Gc.Le(2n+i, 64n), +sm: Sw.Small(N.Prog.two(g)), +ep: N.Lane.link(yb, N.Prog.two(g), 1n+i, G.At.epoch(), e), h: N.Others.now(N.Turn{g, q, s, r, e, w}, 2n+i, a, S.Tasks.rest(N.All.tasks(a)), cs, yb, p, k, c)) -> Lows(1n+i, N.Prog.two(g), yb):
  match h:
    case (((_, (_, on))), (ta, (_, (_, (_, la))))):
      lanes(N.Turn{g, q, s, r, e, w}, g, e, 2n+i, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs, yb, p, k, c, i, hi, sm, x => tasks(S.Tasks.rest(N.All.tasks(a)), g, q, s, r, e, w, 1n+i, S.Said.ids(N.All.said(a)), cs, yb, ta, behind(N.All.tasks(a), i, once.lead(a, on), x)), ep, la)

# LEMMA. The first lane has its epoch
def other(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +i: Nat, +w0: Nat, +a: S.All, +yb: Mm.Buffers, +hi: Gc.Le(2n+i, 64n), +sm: Sw.Small(N.Prog.two(g)), h: L.Open(N.Turn{g, q, s, r, e, w}, 1n+i, w0, a, yb)) -> Ru.Few(1n+i, N.Prog.two(g), yb):
  match h:
    case Tuple{Tuple{Inl{Tuple{+cs, Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{Tuple{x, _}, _}}}}}}}, _}, Tuple{+ep, _}}:
      few(1n+i, N.Prog.two(g), yb, sm, on.other(g, q, s, r, e, w, i, a, cs, yb, p, k, c, hi, sm, ep, x))
    case Tuple{Tuple{Inr{Inl{Tuple{+cs, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{x, _}}}}}}}, _}, Tuple{+ep, _}}:
      few(1n+i, N.Prog.two(g), yb, sm, off.other(g, q, s, r, e, w, i, a, cs, yb, p, k, c, hi, sm, ep, x))
    case Tuple{Tuple{Inr{Inr{Tuple{_, Tuple{la, _}}}}, _}, Tuple{+ep, _}}:
      few(1n+i, N.Prog.two(g), yb, sm, lanes(N.Turn{g, q, s, r, e, w}, g, e, 2n+i, Nil{}, Nil{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, yb, 0, 0, 0, i, hi, sm, x => K.ff(Lows(1n+i, N.Prog.two(g), yb), x), ep, la))

# The first lane
# --------------

def root(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +cs: S.Cells, +yb: Mm.Buffers, +p: U32, +k: U32, +c: U32, +sm: Sw.Small(N.Prog.two(g)), vs: Ro.View(N.Prog.two(g), yb), i: N.Root.idle(g, N.All.tasks(a), cs, yb), h: N.Others.now(N.Turn{g, q, s, r, e, w}, 1n, a, N.All.tasks(a), cs, yb, p, k, c)) -> Lows(0n, N.Prog.two(g), yb):
  match vs i h:
    case _ Inl{x} Tuple{_, Tuple{ta, _}}:
      tasks(N.All.tasks(a), g, q, s, r, e, w, 0n, S.Said.ids(N.All.said(a)), cs, yb, ta, x)
    case Tuple{+v, +vw} Inr{Tuple{Tuple{_, Tuple{+a, +b}}, _}} _:
      (v, (vw, none(N.Prog.two(g), v, Ro.none.in(yb, N.Prog.two(g), v, sm, vw, Sh.none.of(0n, yb, N.Prog.two(g), {==}, a, b)))))

def halted.at(+two: Nat, +v: Mm.Buffers, h: Gc.And(S.Link.is(v, two, G.At.park(), 0), N.Offers.none(two, v))) -> Low(two, v):
  match h:
    case (_, a):
      none(two, v, a)

def halted(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +yb: Mm.Buffers, h: Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(yb, 0n, N.Prog.two(g), v), N.Halts.at(g, q, c, ck, v)))) -> Lows(0n, N.Prog.two(g), yb):
  match h:
    case (+v, (vw, x)):
      (v, (vw, halted.at(N.Prog.two(g), v, Ro.halts.none(g, q, c, ck, v, x))))

def back(+g: N.Prog, +q: Ss.Fix, +e: U32, +c: Ss.Call, +yb: Mm.Buffers, h: N.Root.back(g, q, e, c, yb)) -> Lows(0n, N.Prog.two(g), yb):
  match h:
    case (+m, (+x, ((_, (_, a)), _))):
      goes(g, e, 0n, None{}, S.Point.call{c}, Nil{}, Nil{}, S.Cells{m, Nil{}, Nil{}, [S.Lane{0n, x}]}, yb, a)

def new(+g: N.Prog, +q: Ss.Fix, +e: U32, +a: S.All, +yb: Mm.Buffers, h: L.Root.new(g, q, e, a, yb)) -> Lows(0n, N.Prog.two(g), yb):
  match h:
    case Inl{Tuple{+c, Tuple{_, Tuple{x, _}}}}:
      halted(g, q, c, N.All.check(a), yb, x)
    case Inr{Tuple{+c, Tuple{_, Tuple{_, Tuple{x, _}}}}}:
      back(g, q, U32.inc(e), c, yb, x)

# LEMMA
def first(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +yb: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +vs: Ro.View(N.Prog.two(g), yb), h: L.Open(N.Turn{g, q, s, r, e, w}, 0n, w0, a, yb)) -> Ru.Few(0n, N.Prog.two(g), yb):
  match h:
    case Tuple{Tuple{Inl{Tuple{+cs, Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{Tuple{x, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{i, _}}, _}}}}}, _}}}}}}}, _}, _}:
      few(0n, N.Prog.two(g), yb, sm, root(g, q, s, r, e, w, a, cs, yb, p, k, c, sm, vs, i, x))
    case Tuple{Tuple{Inr{Inl{Tuple{+cs, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{_, Tuple{_, Tuple{x, _}}}}}}}}}, _}, _}:
      few(0n, N.Prog.two(g), yb, sm, new(g, q, e, a, yb, Sd.lane(None{}, g, q, e, a, cs, yb, x)))
    case Tuple{Tuple{Inr{Inr{Tuple{Tuple{+c, Tuple{+ck, Tuple{_, x}}}, _}}}, _}, _}:
      few(0n, N.Prog.two(g), yb, sm, halted(g, q, c, ck, yb, x))
