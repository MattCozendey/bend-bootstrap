# The state that the lanes save behind a jump, with the cells named
# =================================================================
#
# As `whole` of ./lanes_rest_whole.bend and `fewer` of ./lanes_fewer_state.bend, but the cells cs have a name (On.with of ./lanes_lane_call.bend), as the own task of the lane is said in the same cells.
#
#   same     LEMMA: the lane keeps its entries, in each mode
#   fewer    LEMMA: entries go away; there are many lanes then

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_rest.bend as Re
import ./lanes_rest_others.bend as Ot
import ./lanes_rest_whole.bend as Wh
import ./lanes_fewer.bend as Fw
import ./lanes_rest_all.bend as Al
import ./lanes_lane_call.bend as Lc
import ./lanes_fewer_state.bend as Fs
import ./lanes_sole.bend as Ec

def Far() -> Data:
  Maybe<&2, N.Far>

def same(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +cs: S.Cells, +w: Mm.Buffers, +a: S.All, +b: S.All, +w0: Nat, +m: U32, +p: U32, +k: U32, +c: U32, +y: Wh.Both(a, b, l), on: S.All.once(b), dm: N.Done.mode(N.All.tasks(b), m), one: Gc.Alt({m == G.Mode.many() : U32}, S.Tasks.are_one(N.All.tasks(b))), hs: Wh.Holds(l, N.All.tasks(b), m, w, N.Prog.two(g), e),
  ta: Al.Tasks.own(nr, N.All.tasks(b), l, N.Turn{g, q, s, r, e, wd}, S.Said.ids(N.All.said(b)), cs, w), so: Al.Slot.own(l, N.Turn{g, q, s, r, e, wd}, g, e, b, cs, w, r, m, p, k, c),
  h: Gc.And(Al.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs, w, m, p, k, c), Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs, w, m, p, k, c))) -> Lc.On.with(nr, N.Turn{g, q, s, r, e, wd}, l, w0, b, w, cs):
  match h:
    case Tuple{x, Tuple{Tuple{h1, Tuple{h2, h4}}, h3}}:
      (m, (p, (k, (c, (Wh.body(nr, g, q, s, r, e, wd, l, cs, w, a, b, m, p, k, c, y, on, dm, one, hs, ta, so, x),
        ((Wh.read(g, q, s, r, e, wd, l, w0, N.All.tasks(a), N.All.tasks(b), w, Wh.buts(a, b, l, y), h1), (Wh.deal(g, q, s, r, e, wd, l, w0, N.All.tasks(a), N.All.tasks(b), cs, w, Wh.buts(a, b, l, y), h2), h4)), h3))))))

# Entries go away
# ---------------

def close(+i: Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +us: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32,
  h1: Gc.And(Gc.And(Gc.And(S.Cells.fine(N.Prog.layout(g), cs), Gc.And(N.Cells.real(N.Prog.layout(g), bs, cs), Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), bs, cs))), Gc.And(Gc.And(N.Spaces.order(N.Cells.lanes(cs), N.Prog.layout(g)), N.Spaces.few(N.Cells.lanes(cs))), S.All.once(S.All{us, ss, ck}))), N.Tasks.now.far(i, us, N.Turn{g, q, s, r, e, wd}, 1n+l, S.Said.ids(ss), cs, bs)),
  sa: N.Saids.now(ss, N.Turn{g, q, s, r, e, wd}, 1n+l, cs, bs),
  re: Gc.And(Gc.And(N.Records.quiet(S.Tasks.wants(us), S.Said.ids(ss), bs), N.Noted(N.Numbers(S.All{us, ss, ck}), N.Cells.notes(cs))), Gc.And(N.Opens.now(N.Tasks.open(us), N.Turn{g, q, s, r, e, wd}, 1n+l, List.append(&2, Nat, S.Tasks.owns(us), S.Said.ids(ss)), bs), Gc.And(N.Flags.now(List.append(&2, Nat, S.Tasks.owns(us), N.Tasks.open(us)), N.Tasks.lefts(us), bs), N.Fresh.now(List.append(&2, Nat, S.Tasks.owns(us), N.Tasks.open(us)), N.Turn{g, q, s, r, e, wd}, 1n+l, S.Tasks.owns(us), bs)))),
  hd: Gc.And(Gc.And(Gc.And(N.Echo.now(N.Turn{g, q, s, r, e, wd}, 1n+l, N.Prog.two(g), bs, bs, N.Cells.notes(cs), us, S.Said.ids(ss)), Ec.Sole(N.Lanes.most(), bs, N.Prog.two(g), e)), N.Lanes.now(Nat.sub(N.Lanes.most(), 1n), N.Turn{g, q, s, r, e, wd}, g, e, 1n+l, us, S.Said.ids(ss), cs, bs, p, k, c)), Gc.And(N.Root.idle(g, us, cs, bs), N.Echo.first(1n, bs, N.Prog.two(g), r))),
  bo: Gc.And(Gc.And(N.Boards.now(l, bs, N.Prog.two(g), r, e, us), N.Lines(l, 0n, bs, N.Prog.two(g), r, e)), N.Boards.pages(Nat.sub(l, 1n), bs, N.Prog.two(g), r, e, cs, p, k, c)), me: Gc.And(N.Done.mode(us, G.Mode.many()), N.Memory.now(g, q, cs, bs, G.Mode.many(), ck)),
  ro: Gc.And(Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.epoch(), e), N.Root.now(bs, N.Prog.two(g))), Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.mode(), G.Mode.many()), Gc.And(N.Pieces.are(bs, N.Prog.two(g), G.Mode.many(), p, k, c, cs), S.Yes(U32.is_lt(e, N.Epoch.top(G.Mode.many(), ck)))))),
  rd: Gc.And(N.Read.now(N.Turn{g, q, s, r, e, wd}, 1n+l, w0, us, bs), Gc.And(N.Deal.now(N.Turn{g, q, s, r, e, wd}, 1n+l, w0, us, cs, bs), Gc.And(L.Heard.now(l, bs, N.Prog.two(g), wd, cs, G.Mode.many(), p, k, c), N.Read.pieces(bs, N.Prog.two(g), N.Other(r), p, k, c, cs)))), la: Gc.And(N.Said.first(l, N.Firsts(bs, N.Prog.two(g), r, e, wd, G.Mode.many(), p, k, c)), N.Banks.now(bs, N.Prog.two(g), r, l, wd))) ->
  Lc.On.with(i, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{us, ss, ck}, bs, cs):
  match h1 re hd me ro rd:
    case Tuple{c1, ta} Tuple{r1, r2} Tuple{Tuple{ec, ls}, Tuple{id, ef}} Tuple{dm, mm} Tuple{ep, Tuple{md, Tuple{pi, le}}} Tuple{x1, Tuple{x2, x3}}:
      (G.Mode.many(), (p, (k, (c, (((c1, (ta, (sa, ((r1, r2), (ec, ls))))), (bo, ((Inl{{==}}, (dm, (Inl{{==}}, Inl{{==}}))), (mm, ((ep, (id, ef)), (md, (pi, le))))))), ((x1, (x2, x3)), la))))))

# LEMMA
def fewer(+i: Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +ts: Re.Tasks(), +us: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, le: Fs.Less(ts, us, ss, ck, l, G.Mode.many()), ow: Fs.Tasks.own(us, i, l, N.Turn{g, q, s, r, e, wd}, S.Said.ids(ss), cs, bs),
  so: Fs.Slot.own(l, N.Turn{g, q, s, r, e, wd}, S.All{us, ss, ck}, cs, bs, p, k, c), h: Fs.But(i, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, ss, ck}, cs, bs, G.Mode.many(), p, k, c)) -> Lc.On.with(i, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{us, ss, ck}, bs, cs):
  match le h:
    case Tuple{Tuple{+y, +f}, Tuple{n, Tuple{+lf, Tuple{dm, on}}}} Tuple{Tuple{c1, c2}, Tuple{ta, Tuple{Tuple{sa, re}, Tuple{Tuple{Tuple{ec, sl}, la}, Tuple{Tuple{Tuple{b1, b2}, b3}, Tuple{Tuple{Tuple{_, me}, Tuple{Tuple{r1, Tuple{r2, r3}}, r4}}, Tuple{Tuple{x1, Tuple{x2, x3}}, x4}}}}}}}:
      +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      close(i, g, q, s, r, e, wd, l, w0, us, ss, ck, cs, bs, p, k, c, ((c1, (c2, on)), Fs.tasks(us, i, l, t, S.Said.ids(ss), cs, bs, ow, (%y : N.Tasks.now.far(i, _, t, 1n+l, S.Said.ids(ss), cs, bs); ta))), sa, Fs.records(g, q, s, r, e, wd, l, ts, us, ss, ck, cs, bs, f, n, lf, re),
        Fs.heads(l, Nat.sub(N.Lanes.most(), 1n), g, q, s, r, e, wd, us, ss, ck, cs, bs, p, k, c, Fs.lanes(Nat.sub(N.Lanes.most(), 1n), ts, us, l, y, f, t, g, e, 1n+l, S.Said.ids(ss), cs, bs, p, k, c, la), Fs.echo.old(l, ts, us, f, t, N.Prog.two(g), bs, N.Cells.notes(cs), S.Said.ids(ss), ec), sl, Fs.idle.old(ts, us, l, g, cs, bs, y, r2), r3, so),
        ((Wh.boards(l, ts, us, l, K.le.refl(l), y, bs, N.Prog.two(g), r, e, b1), b2), b3), (dm, me), (r1, r4), (Fs.read(g, q, s, r, e, wd, l, w0, ts, us, bs, y, x1), (Wh.deal(g, q, s, r, e, wd, l, w0, ts, us, cs, bs, y, x2), x3)), x4)
