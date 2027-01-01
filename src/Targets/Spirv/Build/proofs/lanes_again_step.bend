# A lane that works again: its tasks behind the save, and how the state is opened
# ===============================================================================
#
# The pass left the words of the state in another tree of the cells (U of ./lanes_again_runs.bend), and the save starts from there. LEMMA tasks: the task of the lane is as it was, when the words that the save wrote are right for it. LEMMA opens: as
# LEMMA opens of ./lanes_waits_open.bend, where the cells are judged from the memory before the pass.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_after_at.bend as Aa
import ./lanes_again_runs.bend as Ru
import ./lanes_ghost.bend as Gh
import ./lanes_ghost_lane.bend as Gl
import ./lanes_give.bend as Gv
import ./lanes_left_which.bend as Wh
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_ready_moved.bend as Mv
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_tasks.bend as Tk
import ./lanes_rests_first.bend as F
import ./lanes_rests_slot.bend as Mw
import ./lanes_state.bend as S
import ./lanes_stay_ways.bend as Wy
import ./lanes_waits_open.bend as O

def Xs() -> Data:
  List<&2, U32>

def bit(c: Bool) -> S.Yes(U32.is_lt(Me.Bit(c), 2)):
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# The tasks
# ---------

def but.if(z: Bool, +t: S.Task, +r: Re.Tasks(), +l: Nat, +rs: U32, +said: Re.Nats(), h: Mv.Rds(Con{t, Nil{}}, l, rs, said), more: Mv.Rds(r, l, rs, said)) -> Mv.Rds(Bool.pick(Re.Tasks(), z, Con{t, r}, r), l, rs, said):
  match z t h:
    case True{} S.Task{_, _, _, _} Tuple{x, _}:
      (x, more)
    case False{} S.Task{_, _, _, _} _:
      more

def rds.but(ts: Re.Tasks(), +l: Nat, +rs: U32, +said: Re.Nats(), h: Mv.Rds(ts, l, rs, said)) -> Mv.Rds(Re.Tasks.but(ts, 0n), l, rs, said):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{S.Task{+own, +h, +p, +es}, +rest} Tuple{x, r}:
      but.if(Re.Hand.not(Re.Hand.lanes(h), 0n), S.Task{own, h, p, es}, Re.Tasks.but(rest, 0n), l, rs, said, (x, Unit{}), rds.but(rest, l, rs, said, r))

# LEMMA. dd: the cells that the pass left
def tasks(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +cl: S.Cells, +cs: Mm.Buffers, +dd: Mm.Buffer, +w: Mm.Buffers, +id: Nat, +i: U32, +y: U32, +rs: U32, +sm: Sw.Small(N.Prog.two(g)), +w64: Gc.Le(wd, 64n), +o: Gh.Only(cs, Ru.U(cs, dd)), +gh: Gl.Ghost(g, cl, cs, Ru.U(cs, dd), id, i, y), +de: Tk.Dealt(g, N.Other(Me.Bit(c)), cl, cs), +sy: Wh.Says(cs, N.Prog.two(g), 1n+k),
  +mv: Mv.Moved(N.Prog.two(g), 1n+k, rs, Ru.U(cs, dd), w), +rd: Mv.Rds(ts, 1n+k, rs, said), +h: N.Tasks.now.far(ix, ts, O.T(g, q, s, c, e, wd), 1n+k, said, cl, cs), +n: Nat) -> Al.Tasks.own(ix, Gv.Tasks.give(1n+k, n, ts), 1n+k, O.T(g, q, s, c, e, wd), said, cl, w):
  Gl.lifts(ts, ix, k, n, O.T(g, q, s, c, e, wd), said, cl, w, Mv.own(Re.Tasks.but(ts, 0n), ix, g, q, s, c, e, wd, 1n+k, n, said, cl, k, rs, Ru.U(cs, dd), w, sm, Gh.link(N.Prog.two(g), 1n+k, cs, Ru.U(cs, dd), 17, 4, dd, W.with.same(cs, 1, dd), o, sy), mv, rds.but(ts, 1n+k, rs, said, rd),
    Gl.tasks(ix, g, q, s, Me.Bit(c), e, wd, 1n+k, ts, said, cl, cs, Ru.U(cs, dd), id, i, y, w64, bit(c), gh, de, h)))

# The state
# ---------

# LEMMA. n: how many of its offers are given. u: the memory that the save starts from
def opens(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +xs: Xs(), +cs: Mm.Buffers, +u: Mm.Buffers, +n: Nat, +w: Mm.Buffers, +cl: S.Cells, +mc: Wy.Moved(Some{cl}, Some{cl}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), cs), +on: S.All.once(a), +mv: Mw.Moved(N.Prog.two(g), 1n+k, u, w), +r: F.Rest(N.Prog.two(g), u, w), +st: O.Kinds(g, q, s, c, e, wd, k, w0, Gv.All.give(1n+k, n, a), j, w, cl), m: N.Means(O.T(g, q, s, c, e, wd), a), h: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, xs, u, u)) -> Aa.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w):
  match h:
    case Tuple{Tuple{_, +h0}, Tuple{+fi, Tuple{_, Tuple{_, Tuple{+ep, Tuple{+nr, Tuple{+si, Tuple{+ld, Tuple{+qs, +ak}}}}}}}}}:
      O.join(g, q, s, c, e, wd, d, k, w0, most, a, j, us, n, w, cl, cl, cs, st, mc, m, O.far(g, q, s, c, e, wd, k, w0, a, j, n, u, w, cl, h0, O.epoch(N.Prog.two(g), 1n+k, e, u, w, mv, ep), ld, qs, ak, r, st), O.fits(d, N.Prog.two(g), wd, u, w, r, fi), nr, O.went(g, q, s, c, e, wd, d, k, w0, most, a, j, us, n, u, w, on, r, r, si))
