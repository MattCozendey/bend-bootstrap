# The state "on" behind a jump
# ============================
#
# For each jump after which the lane has the same entries. LEMMA on: Rest.law of ./lanes_rest_all.bend and the lens of ./lanes_joins_lens.bend as one step.
#
#   many      a lane from 1 on is there in the mode of the checkpoint only (N.Mode.now)
#   Own       what the lane says of itself behind the jump

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_all.bend as Tl
import ./lanes_ground.bend as E
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_join.bend as Rj
import ./lanes_room_rest.bend as Rr2
import ./lanes_next_call.bend as Nc
import ./lanes_lane_call.bend as Lc
import ./lanes_joins_step.bend as Js
import ./lanes_joins_alike.bend as Ja
import ./lanes_joins_own.bend as Jw
import ./lanes_joins_lens.bend as Jn
import ./lanes_joins_parked.bend as Jp
import ./lanes_joins_opens_off.bend as Of

def Tasks() -> Data:
  List<&2, S.Task>

def Lanes() -> Data:
  List<&2, S.Lane>

# The mode
# --------

def not.one(j: Nat, xs: Tasks(), own: Maybe<&2, S.Own>, +c: Ss.Call, es: List<&2, S.Entry>, ys: Tasks(), -X: Type, h: S.Tasks.are_one(Tl.Tasks.at(xs, Nc.Runs(1n+j, own, c, es), ys)), k: S.Yes(S.Nats.has(S.Tasks.lanes(Tl.Tasks.at(xs, Nc.Runs(1n+j, own, c, es), ys)), 0n))) -> X:
  match xs own es ys h:
    case Nil{} None{} Nil{} Nil{} _:
      K.ff(X, k)
    case Nil{} None{} Nil{} Con{_, _} h:
      Empty.absurd(X, h)
    case Nil{} None{} Con{_, _} _ h:
      Empty.absurd(X, h)
    case Nil{} Some{_} _ _ h:
      Empty.absurd(X, h)
    case Con{S.Task{None{}, _, _, Nil{}}, Nil{}} _ _ _ h:
      Empty.absurd(X, h)
    case Con{S.Task{None{}, _, _, Nil{}}, Con{_, _}} _ _ _ h:
      Empty.absurd(X, h)
    case Con{S.Task{None{}, _, _, Con{_, _}}, _} _ _ _ h:
      Empty.absurd(X, h)
    case Con{S.Task{Some{_}, _, _, _}, _} _ _ _ h:
      Empty.absurd(X, h)

def many(l: Nat, +xs: Tasks(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +ys: Tasks(), +bs: Mm.Buffers, +two: Nat, +r: U32, +e0: U32, +o: Nat, +m: U32, h: N.Mode.now(bs, two, r, e0, Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys), o, m)) -> Gc.Alt({l == 0n : Nat}, {m == G.Mode.many() : U32}):
  match l h:
    case 0n _:
      Inl{{==}}
    case 1n+_ Inl{a}:
      Inr{a}
    case 1n++j Inr{Tuple{Tuple{a, b}, _}}:
      not.one(j, xs, own, c, es, ys, Gc.Alt({1n+j == 0n : Nat}, {m == G.Mode.many() : U32}), a, b)

def none.not(+l: Nat, +m: U32, -X: Type, a: {m == G.Mode.many() : U32}, h: {U32.is_eq(m, G.Mode.many()) == False{} : Bool}) -> X:
  K.ft(X, (%a : {U32.is_eq(_, G.Mode.many()) == False{} : Bool}; h))

def called.some(+l: Nat, +ck: Maybe<&2, Ss.Call>, +c: Ss.Call, e: {ck == Some{c} : Maybe<&2, Ss.Call>}) -> Js.Called(l, ck):
  match l:
    case 0n:
      Unit{}
    case 1n+_:
      (c, e)

def called(+l: Nat, +g: N.Prog, +q: Ss.Fix, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, ck: Maybe<&2, Ss.Call>, k: Gc.Alt({l == 0n : Nat}, {m == G.Mode.many() : U32}), h: N.Memory.now(g, q, cs, bs, m, ck)) -> Js.Called(l, ck):
  match cs ck k h:
    case _ +ck Inl{e} _:
      %Equal.sym(Nat, l, 0n, e) : Js.Called(_, ck)
      Unit{}
    case _ Some{+c} _ _:
      called.some(l, Some{c}, c, {==})
    case S.Cells{_, _, _, _} None{} Inr{e} Tuple{Tuple{_, Tuple{_, Tuple{Tuple{a, _}, _}}}, _}:
      none.not(l, m, Js.Called(l, None{}), e, a)

def back(+l: Nat, +g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +m: U32, k: Gc.Alt({l == 0n : Nat}, {m == G.Mode.many() : U32}), h: S.Link.is(u, N.Prog.two(g), G.At.mode(), m)) -> Re.Back.fine(l, g, Nil{}, Nil{}, cs, u):
  match k:
    case Inl{e}:
      Inl{e}
    case Inr{e}:
      Inr{Inr{(%e : S.Link.is(u, N.Prog.two(g), G.At.mode(), _); h)}}

def body.mode(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: L.Body.far(i, N.Turn{g, q, s0, r, e0, wd}, l, a, cs, u, m, p, k, c)) ->
  Gc.And(N.Mode.now(u, N.Prog.two(g), r, e0, N.All.tasks(a), l, m), Gc.And(N.Done.mode(N.All.tasks(a), m), Gc.And(N.New.now(u, N.Prog.two(g), m), Gc.And(S.Link.is(u, N.Prog.two(g), G.At.mode(), m), N.Tasks.now.far(i, N.All.tasks(a), N.Turn{g, q, s0, r, e0, wd}, 1n+l, S.Said.ids(N.All.said(a)), cs, u))))):
  match h:
    case Tuple{Tuple{_, Tuple{ts, _}}, Tuple{_, Tuple{Tuple{mm, Tuple{dm, Tuple{nw, _}}}, Tuple{_, Tuple{_, Tuple{lk, _}}}}}}:
      (mm, (dm, (nw, (lk, ts))))

# The step
# --------

def moves(+g: N.Prog, +q: Ss.Fix, +ps: H.Spots(), +l: Nat, +r: U32, +wd: Nat, +w0: Nat, +ck: Maybe<&2, Ss.Call>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, bd: Of.Bound(g, r, wd, l, w0, u), jp: Of.Jump(g, q, ps, l, ck, m, shown, notes, ss, s, s2, u, w), ca: Js.Called(l, ck), ba: Re.Back.fine(l, g, Nil{}, Nil{}, S.Cells{m, shown, notes, ss}, u)) -> Js.Moves(g, q, l, Nil{}, ck, m, shown, notes, ss, s, s2, u, w):
  match bd jp:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, mf}}}} Tuple{Tuple{Tuple{_, kp}, of}, Tuple{sh, Tuple{f2, en}}}:
      ((of, (sh, (ca, f2))), ((kp, (Unit{}, Unit{})), (en, (Of.over(g, l, u), (ba, mf)))))

# In the mode of the first lane alone the words that New.now asks for are still 0
def News(+g: N.Prog, +l: Nat, +u: Mm.Buffers, +w: Mm.Buffers) -> Type:
  @+mo: U32 -> S.Link.is(u, N.Prog.two(g), G.At.mode(), mo) -> N.New.now(u, N.Prog.two(g), mo) -> Jn.New.first(l, w, N.Prog.two(g), mo)

def on.at(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +ps: H.Spots(), +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +xs: Tasks(), +ys: Tasks(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +mo: U32, +p: U32, +k: U32, +cl: U32,
  +bd: Of.Bound(g, r, wd, l, w0, u), +lay: Gc.Layout.fine(N.Prog.layout(g)), up: E.Ends.up(u, w), +jp: Of.Jump(g, q, ps, l, ck, m, shown, notes, ss, s, s2, u, w), hi: Jp.Highs(l, s, s2, u, w), en: Hp.Ex(Maybe<&2, S.Frames()>, x => S.Call.enters(e, x)), nw: News(g, l, u, w), +ow: N.Task.goes.far(Some{Nc.Far.next(l, i)}, g, e0, S.Said.ids(sd), Js.Now(m, shown, notes, ss, l, s2), w, Nc.Runs(l, own, e, es)),
  +body: L.Body.far(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, Nc.With(xs, Nc.Runs(l, own, c, es), ys, sd, ck), S.Cells{m, shown, notes, ss}, u, mo, p, k, cl), +hs: Rr2.Has(g, q, Nc.With(xs, Nc.Runs(l, own, c, es), ys, sd, ck), S.Cells{m, shown, notes, ss}, u, mo),
  x: Gc.And(N.Mode.now(u, N.Prog.two(g), r, e0, Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys), l, mo), Gc.And(N.Done.mode(Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys), mo), Gc.And(N.New.now(u, N.Prog.two(g), mo), Gc.And(S.Link.is(u, N.Prog.two(g), G.At.mode(), mo), N.Tasks.now.far(Some{i}, Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys), N.Turn{g, q, s0, r, e0, wd}, 1n+l, S.Said.ids(sd), S.Cells{m, shown, notes, ss}, u))))),
  rd: Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, Nc.With(xs, Nc.Runs(l, own, c, es), ys, sd, ck), S.Cells{m, shown, notes, ss}, u, mo, p, k, cl)) -> Lc.On.with(Some{Nc.Far.next(l, i)}, N.Turn{g, q, s0, r, e0, wd}, l, w0, Nc.With(xs, Nc.Runs(l, own, e, es), ys, sd, ck), w, Js.Now(m, shown, notes, ss, l, s2)):
  match bd jp en hs x:
    case Tuple{Tuple{+hw, +h0}, Tuple{+hr, Tuple{+hl, Tuple{+ro, +mf}}}} Tuple{Tuple{+sy, +of}, Tuple{+sh, Tuple{+f2, +er}}} Tuple{+z, +ez} Tuple{+hf, Tuple{+re, Tuple{+od, Tuple{+fw, Tuple{+oc, Tuple{+no, +me}}}}}} Tuple{+mm, Tuple{dm, Tuple{nn, Tuple{+lk, ts}}}}:
      +cs = {S.Cells{m, shown, notes, ss} : S.Cells}
      +nx = {Some{Nc.Far.next(l, i)} : Maybe<&2, N.Far>}
      +a = {Nc.With(xs, Nc.Runs(l, own, c, es), ys, sd, ck) : S.All}
      +ma = {many(l, xs, own, c, es, ys, u, N.Prog.two(g), r, e0, l, mo, mm) : Gc.Alt({l == 0n : Nat}, {mo == G.Mode.many() : U32})}
      +mv = {moves(g, q, ps, l, r, wd, w0, ck, m, shown, notes, ss, s, s2, u, w, ((hw, h0), (hr, (hl, (ro, mf)))), ((sy, of), (sh, (f2, er))), called(l, g, q, cs, u, mo, ck, ma, me), back(l, g, cs, u, mo, ma, lk)) : Js.Moves(g, q, l, Nil{}, ck, m, shown, notes, ss, s, s2, u, w)}
      Jn.on(i, g, ps, q, s0, r, e0, wd, l, w0, m, shown, notes, ss, s, s2, u, w, xs, ys, sd, ck, own, c, e, es, mo, p, k, cl, hw, hr, hl, ro, Of.slice(g, q, ps, l, ck, m, shown, notes, ss, s, s2, u, w, ((sy, of), (sh, (f2, er)))), Ja.done(xs, l, own, c, e, es, ys, mo, z, ez, dm), nw(mo)(lk)(nn), ow,
        Jp.parked(l, xs, Con{Nc.Runs(l, own, c, es), ys}, Some{i}, nx, g, q, s0, r, e0, wd, ps, m, shown, notes, ss, s, s2, u, w, a, mo, S.Said.ids(sd), hl, ro, sy, mv, (hf, (re, (od, (fw, (oc, (no, me)))))), hi, Jn.view(nx, g, e0, S.Said.ids(sd), Js.Now(m, shown, notes, ss, l, s2), w, l, own, e, es, ow), ts), body,
        Js.rest(Rj.rest(), Some{i}, g, q, s0, r, e0, wd, l, Nil{}, m, shown, notes, ss, s, s2, u, w, a, w0, mo, p, k, cl, hw, h0, hr, hl, ro, lay, up, mv, body, rd))

# LEMMA
def on(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +ps: H.Spots(), +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +xs: Tasks(), +ys: Tasks(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>,
  +bd: Of.Bound(g, r, wd, l, w0, u), +lay: Gc.Layout.fine(N.Prog.layout(g)), up: E.Ends.up(u, w), +jp: Of.Jump(g, q, ps, l, ck, m, shown, notes, ss, s, s2, u, w), hi: Jp.Highs(l, s, s2, u, w), en: Hp.Ex(Maybe<&2, S.Frames()>, x => S.Call.enters(e, x)), nw: News(g, l, u, w), +ow: N.Task.goes.far(Some{Nc.Far.next(l, i)}, g, e0, S.Said.ids(sd), Js.Now(m, shown, notes, ss, l, s2), w, Nc.Runs(l, own, e, es)),
  h: Lc.On.with(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, w0, Nc.With(xs, Nc.Runs(l, own, c, es), ys, sd, ck), u, S.Cells{m, shown, notes, ss})) -> Lc.On.with(Some{Nc.Far.next(l, i)}, N.Turn{g, q, s0, r, e0, wd}, l, w0, Nc.With(xs, Nc.Runs(l, own, e, es), ys, sd, ck), w, Js.Now(m, shown, notes, ss, l, s2)):
  match h:
    case Tuple{+mo, Tuple{+p, Tuple{+k, Tuple{+cl, Tuple{+body, rd}}}}}:
      +cs = {S.Cells{m, shown, notes, ss} : S.Cells}
      +a = {Nc.With(xs, Nc.Runs(l, own, c, es), ys, sd, ck) : S.All}
      on.at(i, g, q, ps, s0, r, e0, wd, l, w0, m, shown, notes, ss, s, s2, u, w, xs, ys, sd, ck, own, c, e, es, mo, p, k, cl, bd, lay, up, jp, hi, en, nw, ow, body, Rr2.has(Some{i}, g, q, s0, r, e0, wd, l, a, cs, u, mo, p, k, cl, body), body.mode(Some{i}, g, q, s0, r, e0, wd, l, a, cs, u, mo, p, k, cl, body), rd)
