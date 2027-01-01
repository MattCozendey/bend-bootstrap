# The state "on" with more offers
# ===============================
#
# The lane l made a turn in which its task got the offers ds, whose records are new: they are not among the notes before (Olds of ./lanes_more_state.bend). Then all that is not of l stays (./lanes_rest_join.bend), and the state holds with the offers too.
# Recs: what the records of ds say. own, slot: what the lane l has itself.
#
#   on   LEMMA

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_others.bend as Ot
import ./lanes_rest_root.bend as Ro
import ./lanes_rest_join.bend as Rj
import ./lanes_lane_call.bend as Lc
import ./lanes_joins_on.bend as Jn
import ./lanes_fewer_state.bend as Fs
import ./lanes_more_state.bend as Mo
import ./lanes_more_tasks.bend as Mt
import ./lanes_sole.bend as Ec

# what the turn did, as Buts.law of ./lanes_rest_all.bend asks it: no old record changes, and no cell goes
def Turned(t: N.Turn, +l: Nat, +ls: List<&2, U32>, +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: S.All, +m: U32) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +wd}:
      Gc.And(Gc.And(Re.Step(g, l, Nil{}, ls, Nil{}, cs, cs2, u, w), Gc.And(Re.Links.miss(ls), Re.Back.fine(l, g, Nil{}, Nil{}, cs, u))), Gc.And(Gc.And(Re.Echo.over(g, l, Nil{}, ls, u, w), Al.Told.new(g, Nil{}, cs, cs2, w)),
        Gc.And(Gc.And(Al.Ids.noted(a, cs), Al.Ids.noted(a, cs2)), Gc.And(Ro.Grows(l, g, q, Nil{}, cs, cs2, N.All.check(a)), Gc.And(Ro.Alone.right(l, g, r, Nil{}, cs, cs2, u), Ro.Check.right(l, g, q, cs2, w, m, N.All.check(a)))))))

# The others
# ----------

def Heads(t: N.Turn, +l: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +cs: S.Cells, +u: Mm.Buffers, +p: U32, +k: U32, +c: U32) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +wd}:
      Gc.And(Gc.And(Al.Not.first(l, N.Echo.now(N.Turn{g, q, s, r, e, wd}, 1n+l, N.Prog.two(g), u, u, N.Cells.notes(cs), ts, said)), Ec.Sole(N.Lanes.most(), u, N.Prog.two(g), e)), Re.Lanes.but(Nat.sub(N.Lanes.most(), 1n), l, N.Turn{g, q, s, r, e, wd}, g, e, 1n+l, ts, said, cs, u, p, k, c))

def heads.in(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: Al.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs, u, m, p, k, c)) -> Heads(N.Turn{g, q, s, r, e, wd}, l, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs, u, p, k, c):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{ec, la}}}}}, _}:
      (ec, la)

# the old notes do not have ds, so all that is said of the old numbers is said of both. Then the turn of l changes nothing of it
def heads(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +ls: List<&2, U32>, +ds: Mo.Es(), +ts: Re.Tasks(), +said: Re.Nats(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +st: Re.Step(g, l, Nil{}, ls, Nil{}, cs, cs2, u, w), +mi: Re.Links.miss(ls), +over: Re.Echo.over(g, l, Nil{}, ls, u, w), +re: N.Cells.real(N.Prog.layout(g), u, cs), pi: N.Pieces.are(u, N.Prog.two(g), m, p, k, c, cs), cl: N.Class.now(u, N.Prog.two(g)), +od: Mo.Olds(ds, N.Cells.notes(cs)), h: Heads(N.Turn{g, q, s, r, e, wd}, l, ts, said, cs, u, p, k, c)) -> Heads(N.Turn{g, q, s, r, e, wd}, l, Mo.Fake(l, ds, ts), said, cs2, w, p, k, c):
  match h:
    case Tuple{Tuple{ec, sl}, +la}:
      +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      +fk = Mo.Fake(l, ds, ts)
      +mb = {Rj.boards.miss(ls, mi) : Re.Links.boards(ls)}
      (Rj.owed(l, g, q, s, r, e, wd, Nil{}, ls, Nil{}, cs, cs2, u, w, st, fk, said, p, k, c, hw, hr, mb, over, re, Unit{}, (Mo.echo.old(l, ds, ts, t, N.Prog.two(g), u, N.Cells.notes(cs), said, od, ec), sl), Mo.lanes(Nat.sub(N.Lanes.most(), 1n), l, ds, ts, t, g, e, 1n+l, said, cs, u, p, k, c, od, la)),
        Ot.buts()(g)(q)(s)(r)(e)(wd)(l)(Nil{})(ls)(Nil{})(cs)(cs2)(u)(w)(st)(Nat.sub(N.Lanes.most(), 1n))(fk)(said)(1n+l)(p)(k)(c)(m)(pi)(cl)({==})(K.le.refl(1n+l))(hw)(re)(Unit{})(Unit{})(over)(hr)(mb)(Mo.lanes(Nat.sub(N.Lanes.most(), 1n), l, ds, ts, t, g, e, 1n+l, said, cs, u, p, k, c, od, la)))

def dones(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: Al.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs, u, m, p, k, c)) -> N.Done.mode(N.All.tasks(a), m):
  match h:
    case Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{d, _}}, _}}}:
      d

def on.join(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +xs: Mt.Ts(), +ys: Mt.Ts(), +ow: Maybe<&2, S.Own>, +cl: Ss.Call, +es: Mo.Es(), +ds: Mo.Es(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +ls: List<&2, U32>, +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +p: U32, +k: U32, +c: U32,
  nw: Mo.Recs(ds, Mt.At(xs, l, ow, cl, es, ys), S.Said.ids(ss), N.Turn{g, q, s, r, e, wd}, l, cs2, w), on: S.All.once(S.All{Mt.At(xs, l, ow, cl, Mt.More(es, ds), ys), ss, ck}), own: Fs.Tasks.own(Mt.At(xs, l, ow, cl, Mt.More(es, ds), ys), Some{i}, l, N.Turn{g, q, s, r, e, wd}, S.Said.ids(ss), cs2, w), slot: Fs.Slot.own(l, N.Turn{g, q, s, r, e, wd}, S.All{Mt.At(xs, l, ow, cl, Mt.More(es, ds), ys), ss, ck}, cs2, w, p, k, c), d: N.Done.mode(Mt.At(xs, l, ow, cl, es, ys), G.Mode.many()), he: Heads(N.Turn{g, q, s, r, e, wd}, l, Mo.Fake(l, ds, Mt.At(xs, l, ow, cl, es, ys)), S.Said.ids(ss), cs2, w, p, k, c),
  b: Gc.And(Al.Body.but(Some{i}, N.Turn{g, q, s, r, e, wd}, l, S.All{Mt.At(xs, l, ow, cl, es, ys), ss, ck}, cs2, w, G.Mode.many(), p, k, c), Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, S.All{Mt.At(xs, l, ow, cl, es, ys), ss, ck}, cs2, w, G.Mode.many(), p, k, c))) -> Lc.On.with(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{Mt.At(xs, l, ow, cl, Mt.More(es, ds), ys), ss, ck}, w, cs2):
  (ec, la) = he
  +ts = Mt.At(xs, l, ow, cl, es, ys)
  Jn.fewer(Some{i}, g, q, s, r, e, wd, l, w0, Mo.Fake(l, ds, ts), Mt.At(xs, l, ow, cl, Mt.More(es, ds), ys), ss, ck, cs2, w, p, k, c, Mt.less(xs, l, ow, cl, es, ds, ys, ss, ck, G.Mode.many(), d, on), own, slot, Mo.join(Some{i}, g, q, s, r, e, wd, l, w0, ds, ts, ss, ck, cs2, w, p, k, c, Mo.fake.but(l, ds, ts), nw, ec, la, b))

def on.turn(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +xs: Mt.Ts(), +ys: Mt.Ts(), +ow: Maybe<&2, S.Own>, +cl: Ss.Call, +es: Mo.Es(), +ds: Mo.Es(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +ls: List<&2, U32>, +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +p: U32, +k: U32, +c: U32,
  +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), tu: Turned(N.Turn{g, q, s, r, e, wd}, l, ls, cs, cs2, u, w, S.All{Mt.At(xs, l, ow, cl, es, ys), ss, ck}, G.Mode.many()), x: Gc.And(N.Cells.real(N.Prog.layout(g), u, cs), Gc.And(N.Pieces.are(u, N.Prog.two(g), G.Mode.many(), p, k, c, cs), N.Class.now(u, N.Prog.two(g)))), od: Mo.Olds(ds, N.Cells.notes(cs)), nw: Mo.Recs(ds, Mt.At(xs, l, ow, cl, es, ys), S.Said.ids(ss), N.Turn{g, q, s, r, e, wd}, l, cs2, w), on: S.All.once(S.All{Mt.At(xs, l, ow, cl, Mt.More(es, ds), ys), ss, ck}), own: Fs.Tasks.own(Mt.At(xs, l, ow, cl, Mt.More(es, ds), ys), Some{i}, l, N.Turn{g, q, s, r, e, wd}, S.Said.ids(ss), cs2, w), slot: Fs.Slot.own(l, N.Turn{g, q, s, r, e, wd}, S.All{Mt.At(xs, l, ow, cl, Mt.More(es, ds), ys), ss, ck}, cs2, w, p, k, c), +h: Al.Body.but(Some{i}, N.Turn{g, q, s, r, e, wd}, l, S.All{Mt.At(xs, l, ow, cl, es, ys), ss, ck}, cs, u, G.Mode.many(), p, k, c), rd: Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, S.All{Mt.At(xs, l, ow, cl, es, ys), ss, ck}, cs, u, G.Mode.many(), p, k, c)) -> Lc.On.with(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{Mt.At(xs, l, ow, cl, Mt.More(es, ds), ys), ss, ck}, w, cs2):
  ((+st, (+mi, ba)), ((+over, tn), ((n1, n2), (gr, (ar, ch))))) = tu
  (+re, (+pi, +kl)) = x
  +a = {S.All{Mt.At(xs, l, ow, cl, es, ys), ss, ck} : S.All}
  on.join(i, g, q, s, r, e, wd, l, w0, xs, ys, ow, cl, es, ds, ss, ck, ls, cs, cs2, u, w, p, k, c, nw, on, own, slot, dones(Some{i}, g, q, s, r, e, wd, l, a, cs, u, G.Mode.many(), p, k, c, h),
    heads(g, q, s, r, e, wd, l, ls, ds, Mt.At(xs, l, ow, cl, es, ys), S.Said.ids(ss), cs, cs2, u, w, G.Mode.many(), p, k, c, hw, hr, st, mi, over, re, pi, kl, od, heads.in(Some{i}, g, q, s, r, e, wd, l, a, cs, u, G.Mode.many(), p, k, c, h)),
    Rj.rest.but()(Some{i})(g)(q)(s)(r)(e)(wd)(l)(Nil{})(ls)(Nil{})(cs)(cs2)(u)(w)(a)(w0)(G.Mode.many())(p)(k)(c)(hw)(h0)(hr)(st)(mi)(ba)(over)((Unit{}, ((Unit{}, Unit{}), (Unit{}, (Unit{}, Unit{})))))(n1)(n2)(tn)(gr)(ar)(ch)(h)(rd))

# LEMMA. w0: the turns that were there; the epoch is in the mode many
def on(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +xs: Mt.Ts(), +ys: Mt.Ts(), +ow: Maybe<&2, S.Own>, +cl: Ss.Call, +es: Mo.Es(), +ds: Mo.Es(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +ls: List<&2, U32>, +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +p: U32, +k: U32, +c: U32,
  +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), tu: Turned(N.Turn{g, q, s, r, e, wd}, l, ls, cs, cs2, u, w, S.All{Mt.At(xs, l, ow, cl, es, ys), ss, ck}, G.Mode.many()), od: Mo.Olds(ds, N.Cells.notes(cs)), nw: Mo.Recs(ds, Mt.At(xs, l, ow, cl, es, ys), S.Said.ids(ss), N.Turn{g, q, s, r, e, wd}, l, cs2, w), on: S.All.once(S.All{Mt.At(xs, l, ow, cl, Mt.More(es, ds), ys), ss, ck}), own: Fs.Tasks.own(Mt.At(xs, l, ow, cl, Mt.More(es, ds), ys), Some{i}, l, N.Turn{g, q, s, r, e, wd}, S.Said.ids(ss), cs2, w), slot: Fs.Slot.own(l, N.Turn{g, q, s, r, e, wd}, S.All{Mt.At(xs, l, ow, cl, Mt.More(es, ds), ys), ss, ck}, cs2, w, p, k, c), +h: Al.Body.but(Some{i}, N.Turn{g, q, s, r, e, wd}, l, S.All{Mt.At(xs, l, ow, cl, es, ys), ss, ck}, cs, u, G.Mode.many(), p, k, c), rd: Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, S.All{Mt.At(xs, l, ow, cl, es, ys), ss, ck}, cs, u, G.Mode.many(), p, k, c)) -> Lc.On.with(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{Mt.At(xs, l, ow, cl, Mt.More(es, ds), ys), ss, ck}, w, cs2):
  on.turn(i, g, q, s, r, e, wd, l, w0, xs, ys, ow, cl, es, ds, ss, ck, ls, cs, cs2, u, w, p, k, c, hw, h0, hr, tu, Rj.mode.in(Some{i}, g, l, q, s, r, e, wd, S.All{Mt.At(xs, l, ow, cl, es, ys), ss, ck}, cs, u, G.Mode.many(), p, k, c, h), od, nw, on, own, slot, h, rd)
