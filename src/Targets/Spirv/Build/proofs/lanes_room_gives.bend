import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as Li
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_ground.bend as E
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_fewer_state.bend as Fs
import ./lanes_room.bend as Ro2
import ./lanes_room_state.bend as Rs
import ./lanes_room_rest.bend as Rr2

# THE LANE GIVES ITS PLACE OR ITS TASK AWAY
# =========================================
#
# What the kinds of this family share. The turn keeps all that is not of the lane (Rest.law, as rest of ./lanes_room_rest.bend), and one task changes: Less of ./lanes_fewer_state.bend. LEMMA but: the first part is what that file
# takes. LEMMA gives: so the state holds behind the turn, for the tasks us, when the lane left its own tasks and its slice so.

def firsts(l: Nat, A: Data, B: Data, h: Al.Not.first(l, Gc.And(A, B))) -> Gc.And(Fs.Not.first(l, A), Fs.Not.first(l, B)):
  match l h:
    case 0n _:
      (Unit{}, Unit{})
    case 1n+_ h:
      h

def not.first(l: Nat, A: Data, h: Al.Not.first(l, A)) -> Fs.Not.first(l, A):
  match l h:
    case 0n _:
      Unit{}
    case 1n+_ h:
      h

# LEMMA
def but(+i: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32,
  h: Gc.And(Al.Body.but(i, N.Turn{g, q, s, r, e, wd}, l, a, cs, bs, m, p, k, c), Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs, bs, m, p, k, c))) -> Fs.But(i, N.Turn{g, q, s, r, e, wd}, l, w0, a, cs, bs, m, p, k, c):
  match h:
    case Tuple{Tuple{Tuple{Tuple{c1, Tuple{Tuple{o, f}, _}}, Tuple{ta, Tuple{sa, Tuple{re, Tuple{ec, la}}}}}, Tuple{bo, Tuple{Tuple{_, Tuple{dm, _}}, Tuple{me, Tuple{Tuple{ep, ro}, Tuple{md, pl}}}}}}, Tuple{Tuple{x1, Tuple{x2, x3}}, x4}}:
      ((c1, (o, f)), (ta, ((sa, re), ((not.first(l, N.Echo.now(N.Turn{g, q, s, r, e, wd}, 1n+l, N.Prog.two(g), bs, bs, N.Cells.notes(cs), N.All.tasks(a), S.Said.ids(N.All.said(a))), ec), la), (bo, (((dm, me), ((ep, firsts(l, N.Root.idle(g, N.All.tasks(a), cs, bs), N.Echo.first(1n, bs, N.Prog.two(g), r), ro)), (md, pl))), ((x1, (x2, x3)), x4)))))))

# LEMMA: for each change of the task of the lane that Less allows
def gives(rule: Al.Rest.law(), +i: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +cs: S.Cells, +s: S.Space, +e: Nat, +nx: Nt.Wd, +u: Mm.Buffers, +w: Mm.Buffers, +ts: Re.Tasks(), +us: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +w0: Nat, +p: U32, +k: U32, +c: U32,
  +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +lay: Gc.Layout.fine(N.Prog.layout(g)), +ws: Gc.Le(S.Watch.words(), Rt.Layout.start(N.Prog.layout(g))), +hk: Rs.Some.call(ck), up: E.Ends.up(u, w),
  mv: Rr2.Moves(g, l, rs, ls, S.All{ts, ss, ck}, cs, s, e, nx, u, w, N.Turn{g, q, s0, r, e0, wd}), +body: L.Body.far(i, N.Turn{g, q, s0, r, e0, wd}, l, S.All{ts, ss, ck}, cs, u, G.Mode.many(), p, k, c), reads: Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, S.All{ts, ss, ck}, cs, u, G.Mode.many(), p, k, c),
  le: Fs.Less(ts, us, ss, ck, l, G.Mode.many()), ow: Fs.Tasks.own(us, i, l, N.Turn{g, q, s0, r, e0, wd}, S.Said.ids(ss), Ro2.Now(rs, cs, l, s, e, nx), w), so: Fs.Slot.own(l, N.Turn{g, q, s0, r, e0, wd}, S.All{us, ss, ck}, Ro2.Now(rs, cs, l, s, e, nx), w, p, k, c)) ->
    L.Open.on.far(i, N.Turn{g, q, s0, r, e0, wd}, l, w0, S.All{us, ss, ck}, w):
  +c2 = {Ro2.Now(rs, cs, l, s, e, nx) : S.Cells}
  Fs.fewer(i, g, q, s0, r, e0, wd, l, w0, ts, us, ss, ck, c2, w, p, k, c, le, ow, so, but(i, g, q, s0, r, e0, wd, l, w0, S.All{ts, ss, ck}, c2, w, G.Mode.many(), p, k, c,
    Rr2.rest(i, g, q, s0, r, e0, wd, l, rs, ls, cs, s, e, nx, u, w, S.All{ts, ss, ck}, w0, G.Mode.many(), p, k, c, rule, hw, h0, hr, hl, ro, lay, ws, hk, up, mv, body, reads)))
