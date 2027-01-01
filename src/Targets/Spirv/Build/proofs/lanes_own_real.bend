# The offers that a lane has to do with have a place
# ==================================================
#
# The records of all offers are notes of the state (Noted of ./lanes_now.bend), and no note is at the place 0. LEMMA real: so the offer that the lane works for has a place, and those that it made too.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_all.bend as Tl
import ./lanes_behind_facts.bend as Bf
import ./lanes_behind_ground.bend as Bg
import ./lanes_behind_saved.bend as Sv
import ./lanes_inside_law.bend as I
import ./lanes_inside_step.bend as St
import ./lanes_kept_count.bend as Kc
import ./lanes_main.bend as M
import ./lanes_next_call.bend as Nc
import ./lanes_now.bend as N
import ./lanes_place_state.bend as Ps
import ./lanes_save_counts.bend as Sc
import ./lanes_state.bend as S

def Ts() -> Data:
  List<&2, S.Task>

def Nats() -> Data:
  List<&2, Nat>

# what the state says of its notes
def Notes(+g: N.Prog, +a: S.All, +cs: S.Cells, +u: Mm.Buffers) -> Data:
  Gc.And(N.Cells.real(N.Prog.layout(g), u, cs), N.Noted(N.Numbers(a), N.Cells.notes(cs)))

def notes.of(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +a: S.All, +us: Ts(), +cs: S.Cells, +u: Mm.Buffers, +p: U32, +k: U32, +c: U32, h: N.Others.now.far(i, N.Turn{g, q, s, r, e, wd}, o, a, us, cs, u, p, k, c)) -> Notes(g, a, cs, u):
  match h:
    case Tuple{Tuple{Tuple{_, Tuple{re, _}}, _}, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{_, no}, _}, _}}}}:
      (re, no)

def notes(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +a: S.All, +i: N.Far, +cs: S.Cells, +u: Mm.Buffers, h: St.Open(St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j0, b0), a, i, cs, u)) -> Notes(g, a, cs, u):
  match h:
    case Inl{Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{Tuple{o, _}, _}}}}}}:
      notes.of(Some{i}, g, q, s, r, e, wd, 1n+l, a, N.All.tasks(a), cs, u, p, k, c, o)
    case Inr{Tuple{+p, Tuple{+k, Tuple{+c, Tuple{o, _}}}}}:
      notes.of(None{}, g, q, s, r, e, wd, 1n+l, a, S.Tasks.rest(N.All.tasks(a)), cs, u, p, k, c, o)

# the note of the offer that one of the tasks is for
def owned(xs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +c: Ss.Call, +es: List<&2, S.Entry>, +ys: Ts(), +more: Nats(), +ns: List<&2, Gc.Spot>, h: N.Noted(List.append(&2, Nat, S.Tasks.owns(Tl.Tasks.at(xs, Nc.Runs(l, Some{S.Own{id, o, fs}}, c, es), ys)), more), ns)) -> Gc.Spots.has(ns, id, S.Record.words()):
  match xs h:
    case Nil{} Tuple{a, _}:
      a
    case Con{S.Task{None{}, _, _, _}, +rest} h:
      owned(rest, id, o, fs, l, c, es, ys, more, ns, h)
    case Con{S.Task{Some{S.Own{_, _, _}}, _, _, _}, +rest} Tuple{_, h}:
      owned(rest, id, o, fs, l, c, es, ys, more, ns, h)

def own(own: Maybe<&2, S.Own>, +xs: Ts(), +l: Nat, +c: Ss.Call, +es: List<&2, S.Entry>, +ys: Ts(), +more: Nats(), +g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +re: N.Cells.real(N.Prog.layout(g), u, cs), +wh: M.Whole(u, 1), h: N.Noted(List.append(&2, Nat, S.Tasks.owns(Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys)), more), N.Cells.notes(cs))) -> Kc.Own.real(own):
  match own h:
    case None{} _:
      Unit{}
    case Some{S.Own{+id, +o, +fs}} h:
      Ps.place.some(N.Prog.layout(g), cs, u, id, S.Record.words(), re, owned(xs, id, o, fs, l, c, es, ys, more, N.Cells.notes(cs), h), wh)

def whole(d: M.Disp, +two: Nat, +wd: Nat, +u: Mm.Buffers, h: M.Fits(d, two, wd, u)) -> M.Whole(u, 1):
  match d h:
    case M.Disp{_, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{w, _}}}}}}}:
      w

def Real(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>) -> Data:
  Gc.And(Kc.Own.real(own), Sc.Ids(es))

def real.of(+g: N.Prog, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +xs: Ts(), +ys: Ts(), +own0: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: List<&2, S.Entry>, +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(l, own0, c, es), ys) : Ts()}, +wh: M.Whole(u, 1), +rc: S.Records.at(es, cs), h: Notes(g, a, cs, u)) -> Real(own0, es):
  match h:
    case Tuple{+re, no}:
      +more = List.append(&2, Nat, S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a)))
      (own(own0, xs, l, c, es, ys, more, g, cs, u, re, wh, (%eq : N.Noted(List.append(&2, Nat, S.Tasks.owns(_), more), N.Cells.notes(cs)); no)), Sv.ids(es, N.Prog.layout(g), cs, u, re, wh, rc))

# LEMMA
def real(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: Ts(), +ys: Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +u: Mm.Buffers, +old: I.Old(St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j0, b0), a, i, u), op: St.Open(St.H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j0, b0), a, i, cs, u),
  +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys) : Ts()}, +rc: S.Records.at(es, cs)) -> Real(own, es):
  real.of(g, a, cs, u, xs, ys, own, l, c, es, eq, whole(d, N.Prog.two(g), wd, u, Bf.fits.of(g, q, s, r, e, wd, d, l, w0, most, a0, j0, b0, a, i, u, old)), rc, notes(g, q, s, r, e, wd, d, l, w0, most, a0, j0, b0, a, i, cs, u, op))
