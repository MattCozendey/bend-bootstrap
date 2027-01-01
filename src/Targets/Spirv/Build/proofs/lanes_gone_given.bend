# The task of a lane that gives its work up, among all tasks
# =========================================================
#
# LEMMA placed: after some offers were given, the task is still there (Real of ./lanes_gone_lists.bend), with the same words, and a task is before it. LEMMA told: its cells are the notes of the state.

import Base
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_counted_proof.bend as Cp
import ./lanes_give.bend as Gv
import ./lanes_gone_lists.bend as Gl
import ./lanes_gone_swap.bend as Gs
import ./lanes_left_read_law.bend as Rl
import ./lanes_now.bend as N
import ./lanes_quits_base.bend as Qb
import ./lanes_quits_done.bend as Qd
import ./lanes_quits_state.bend as Q
import ./lanes_state.bend as S
import ./lanes_waits_rds.bend as Rd

def Ts() -> Data:
  List<&2, S.Task>

def Es() -> Data:
  List<&2, S.Entry>

def Placed(+a: S.All, +id: Nat, +o: S.Offer, +fs: S.Frames(), +k: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: Es()) -> Data:
  Hp.Ex(S.Task, t => Hp.Ex(Ts(), xs => Hp.Ex(Ts(), ys => {a == S.All{Gl.Real(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), N.All.said(a), N.All.check(a)} : S.All})))

def placed.of(a: S.All, +id: Nat, +o: S.Offer, +fs: S.Frames(), +k: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: Es(), h: Gl.Behind(N.All.tasks(a), id, o, fs, 1n+k, i1, o1, r1, f1, es)) -> Placed(a, id, o, fs, k, i1, o1, r1, f1, cx, es):
  match a h:
    case S.All{+ts, +ss, +ck} Tuple{+t, Tuple{+xs, Tuple{+ys, +e}}}:
      (t, (xs, (ys, Equal.cong(Ts(), S.All, z => S.All{z, ss, ck}, ts, Gl.Real(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), e))))

def in.give(a: S.All, +n: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +k: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +es: Es(), h: N.Task.in(N.All.tasks(a), Gl.Waits(id, o, fs, 1n+k, i1, o1, r1, f1, es))) -> N.Task.in(N.All.tasks(Gv.All.give(1n+k, n, a)), Gl.Waits(id, o, fs, 1n+k, i1, o1, r1, f1, es)):
  match a h:
    case S.All{+ts, +ss, +ck} h:
      Gv.in.of(ts, 1n+k, n, Gl.Waits(id, o, fs, 1n+k, i1, o1, r1, f1, es), h)

def once.give(a: S.All, +n: Nat, +l: Nat, h: S.All.once(a)) -> S.All.once(Gv.All.give(l, n, a)):
  match a h:
    case S.All{+ts, +ss, +ck} h:
      Gv.once(ts, ss, ck, l, n, h)

# LEMMA. n: how many offers of the lane are given
def placed(+a: S.All, +n: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +k: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: Es(), +on: S.All.once(a), h: N.Task.in(N.All.tasks(a), Gl.Waits(id, o, fs, 1n+k, i1, o1, r1, f1, es))) -> Placed(Gv.All.give(1n+k, n, a), id, o, fs, k, i1, o1, r1, f1, cx, es):
  +b = {Gv.All.give(1n+k, n, a) : S.All}
  placed.of(b, id, o, fs, k, i1, o1, r1, f1, cx, es, Gl.behind(N.All.tasks(b), id, o, fs, 1n+k, i1, o1, r1, f1, es, in.give(a, n, id, o, fs, k, i1, o1, r1, f1, es, h), Rl.lead(b, once.give(a, n, 1n+k, on))))

# The cells
# ---------

def notes.of(+a: S.All, +g: N.Prog, +cl: S.Cells, +cs: Mm.Buffers, h: Rd.State(a, g, cl, cs)) -> N.Noted(N.Numbers(a), N.Cells.notes(cl)):
  match h:
    case Tuple{Tuple{x, _}, _}:
      x

# LEMMA. u: the memory that the save starts from
def told(+g: N.Prog, +a: S.All, +n: Nat, +t: S.Task, +xs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +k: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: Es(), +ys: Ts(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cl: S.Cells, +cs: Mm.Buffers, +u: Mm.Buffers, +ea: {Gv.All.give(1n+k, n, a) == S.All{Gl.Real(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), ss, ck} : S.All}, +re: N.Cells.real(N.Prog.layout(g), u, cl), h: Rd.State(a, g, cl, cs)) -> Qd.Told(N.Prog.layout(g), cl, id, Con{Gl.Last(i1, o1, f1), es}, u):
  +nt = N.Cells.notes(cl)
  +x = {Cp.noted(a, 1n+k, n, nt, notes.of(a, g, cl, cs, h)) : N.Noted(N.Numbers(Gv.All.give(1n+k, n, a)), nt)}
  +y = {(%ea : N.Noted(N.Numbers(_), nt); x) : N.Noted(N.Numbers(S.All{Gl.Real(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), ss, ck}), nt)}
  +z = {(%Gs.numbers(t, xs, id, o, fs, k, i1, o1, r1, f1, cx, es, ys, ss, ck) : N.Noted(_, nt); y) : N.Noted(N.Numbers(S.All{Gl.Fake(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), ss, ck}), nt)}
  +e1 = {Con{Gl.Last(i1, o1, f1), es} : Es()}
  (re, (Q.noted(Con{t, xs}, ys, id, o, fs, 1n+k, S.Point.call{cx}, e1, ss, ck, nt, z), Qb.noted.wants(Gl.Fake(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), ss, ck, S.Entries.ids(e1), nt, Qb.own.wants(Con{t, xs}, id, o, fs, 1n+k, S.Point.call{cx}, e1, ys), z)))
