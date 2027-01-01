# The state with less of the task of the lane that has the turn
# =============================================================
#
# As ./lanes_fewer_state.bend, but what is of the lane l stays open: the state without it holds with the tasks us when it holds with ts (Less). So a lane that quits can drop its entries before ./lanes_rest_all.bend carries the state over its save. LEMMA body, LEMMA reads: the state "on". LEMMA off: when the first lane has
# begun the next epoch.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_fewer.bend as Fw
import ./lanes_fewer_state.bend as Fs
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_whole.bend as Wh
import ./lanes_state.bend as S

def echo(l: Nat, +ts: Re.Tasks(), +us: Re.Tasks(), +f: Fw.Few(ts, us), +t: N.Turn, +two: Nat, +bs: Mm.Buffers, +notes: Re.Spots(), +said: Re.Nats(), h: Al.Not.first(l, N.Echo.now(t, 1n+l, two, bs, bs, notes, ts, said))) -> Al.Not.first(l, N.Echo.now(t, 1n+l, two, bs, bs, notes, us, said)):
  match l:
    case 0n:
      Unit{}
    case 1n++j:
      Fs.echo.old(1n+j, ts, us, f, t, two, bs, notes, said, h)

def idle(+ts: Re.Tasks(), +us: Re.Tasks(), l: Nat, +g: N.Prog, +cs: S.Cells, +bs: Mm.Buffers, +y: Wh.Buts(ts, us, l), +r: U32, h: Al.Not.first(l, Gc.And(N.Root.idle(g, ts, cs, bs), N.Echo.first(1n, bs, N.Prog.two(g), r)))) -> Al.Not.first(l, Gc.And(N.Root.idle(g, us, cs, bs), N.Echo.first(1n, bs, N.Prog.two(g), r))):
  match l y h:
    case 0n _ _:
      Unit{}
    case 1n++j +y Tuple{a, b}:
      (Fs.idle.old(ts, us, 1n+j, g, cs, bs, y, a), b)

# LEMMA
def body(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +ts: Re.Tasks(), +us: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, le: Fs.Less(ts, us, ss, ck, l, G.Mode.many()),
  h: Al.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, S.All{ts, ss, ck}, cs, bs, G.Mode.many(), p, k, c)) -> Al.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, S.All{us, ss, ck}, cs, bs, G.Mode.many(), p, k, c):
  match le h:
    case Tuple{Tuple{+y, +f}, Tuple{n, Tuple{+lf, Tuple{dm, on}}}} Tuple{Tuple{Tuple{c1, Tuple{c2, _}}, Tuple{ta, Tuple{sa, Tuple{re, Tuple{ec, la}}}}}, Tuple{Tuple{Tuple{b1, b2}, b3}, Tuple{Tuple{_, Tuple{_, mn}}, Tuple{me, Tuple{Tuple{ep, ro}, pl}}}}}:
      +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      +sd = {S.Said.ids(ss) : Re.Nats()}
      (((c1, (c2, on)), ((%y : N.Tasks.now.far(nr, _, t, 1n+l, sd, cs, bs); ta), (sa, (Fs.records(g, q, s, r, e, wd, l, ts, us, ss, ck, cs, bs, f, n, lf, re), (echo(l, ts, us, f, t, N.Prog.two(g), bs, N.Cells.notes(cs), sd, ec), Fs.lanes(Nat.sub(N.Lanes.most(), 1n), ts, us, l, y, f, t, g, e, 1n+l, sd, cs, bs, p, k, c, la)))))),
        (((Wh.boards(l, ts, us, l, K.le.refl(l), y, bs, N.Prog.two(g), r, e, b1), b2), b3), ((Inl{{==}}, (dm, mn)), (me, ((ep, idle(ts, us, l, g, cs, bs, y, r, ro)), pl)))))

# LEMMA
def reads(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +ts: Re.Tasks(), +us: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, +y: Wh.Buts(ts, us, l),
  h: Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, ss, ck}, cs, bs, m, p, k, c)) -> Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, S.All{us, ss, ck}, cs, bs, m, p, k, c):
  match h:
    case Tuple{Tuple{x1, Tuple{x2, x3}}, x4}:
      ((Fs.read(g, q, s, r, e, wd, l, w0, ts, us, bs, y, x1), (Wh.deal(g, q, s, r, e, wd, l, w0, ts, us, cs, bs, y, x2), x3)), x4)

# LEMMA
def off(+i: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +w0: Nat, +t0: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32,
  le: Fs.Less(Con{t0, xs}, Con{t0, ys}, ss, ck, 1n+j, G.Mode.none()), +y1: Wh.Buts(xs, ys, 1n+j), h: Fs.But.off(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, xs}, ss, ck}, cs, bs, p, k, c)) -> Fs.But.off(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, ys}, ss, ck}, cs, bs, p, k, c):
  match le h:
    case Tuple{Tuple{+y, +f}, Tuple{n, Tuple{+lf, _}}} Tuple{c1, Tuple{ta, Tuple{Tuple{sa, re}, Tuple{Tuple{ec, la}, Tuple{Tuple{Tuple{x1, Tuple{x2, x3}}, z1}, pr}}}}}:
      +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      +ts = {Con{t0, xs} : Re.Tasks()}
      +us = {Con{t0, ys} : Re.Tasks()}
      +sd = {S.Said.ids(ss) : Re.Nats()}
      (c1, ((%y1 : N.Tasks.now.far(None{}, _, t, 2n+j, sd, cs, bs); ta), ((sa, Fs.records(g, q, s, r, e, wd, 1n+j, ts, us, ss, ck, cs, bs, f, n, lf, re)), ((Fs.echo.old(1n+j, ts, us, f, t, N.Prog.two(g), bs, N.Cells.notes(cs), sd, ec), Fs.lanes(Nat.sub(N.Lanes.most(), 1n), ts, us, 1n+j, y, f, t, g, e, 2n+j, sd, cs, bs, p, k, c, la)),
        (((Fs.read(g, q, s, r, e, wd, 1n+j, w0, ts, us, bs, y, x1), (Wh.deal(g, q, s, r, e, wd, 1n+j, w0, ts, us, cs, bs, y, x2), x3)), z1), Fs.program(i, g, q, r, e, t0, xs, ys, ss, ck, cs, bs, pr))))))
