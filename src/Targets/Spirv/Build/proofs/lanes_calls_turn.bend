# The turn of a sure jump of calls, up to Jumps
# =============================================
#
# From the answers of the kind calls (Call of ./lanes_calls_deed.bend) to what the lane sees of its slice after the head of the turn: LEMMA met. It is a return to a frame that the lane does not watch (Returns of ./lanes_joins.bend), and the operation only sets its mark.
# No late value is there and no turn to look at is left (./lanes_calls_late.bend).

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lets.bend as Le
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_firm.bend as Fm
import ./lanes_behind_slot.bend as Sl
import ./lanes_call_mark.bend as Cm
import ./lanes_calls_deed.bend as Cd
import ./lanes_calls_late.bend as Cl
import ./lanes_calls_mark.bend as Mk
import ./lanes_firm_facts.bend as Ff
import ./lanes_joins.bend as Jo
import ./lanes_jumps.bend as J
import ./lanes_kinds.bend as Kd
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_main.bend as M
import ./lanes_notes_kind.bend as Nk
import ./lanes_on_view.bend as V
import ./lanes_pops_turn.bend as Pt
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_turn_last.bend as Tl
import ./lanes_value_deed.bend as Vd
import ./lanes_value_met.bend as Vm

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# before the turn. w: the count of the variables, q: the late value
def Starts(+vs: Vs(), +w: U32, +q: U32) -> Data:
  Gc.And(Gc.And(S.Vars.has(vs, G.Vars(), w), S.Vars.has(vs, G.Fail(), 0)), Gc.And(Gc.And(S.Vars.has(vs, G.Goes(), 0), S.Vars.has(vs, G.Late.var(), q)), Cl.Some.late(q)))

# xs: after the head
def Met(+xs: Vs(), +v: Mm.Buffers, +q: U32) -> Data:
  Gc.And(Gc.And(Jo.Returns(xs, v, T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), q, T.D(xs, Ma.Left())), S.Vars.has(xs, G.Join(), 0)),
    Gc.And({U32.is_eq(T.D(xs, Ma.YL()), T.D(xs, G.Watch())) == False{} : Bool}, Mk.Goal(xs, v)))

# The words of the jump after the mark
# ------------------------------------

def d.on(+xs: Vs(), +g: U32, +i: U32, +n: {U32.is_eq(G.Goes(), i) == False{} : Bool}) -> {T.D(Pt.On(xs, g), i) == T.D(xs, i) : U32}:
  Equal.cong(Mu(), U32, m => Maybe.default(&2, U32, m, 0), Me.At(U32, Pt.On(xs, g), i, 0), Me.At(U32, xs, i, 0), Le.with.other(xs, G.Goes(), i, 0, g, n))

def Ends(+n: U32, +ys: Vs(), +b2: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +q: U32, +k: U32) -> Data:
  Hp.Ex(Me.St, z => {Cl.Go(G.Late(), n, Cl.Ws(ys, xl, xh, yl, yh, d, q, k), b2) == Some{z} : Cl.End()})

def ends.on(+n: U32, +xs: Vs(), +g: U32, +b2: Mm.Buffers, +q: U32, +k: U32, e: Ends(n, Pt.On(xs, g), b2, T.D(Pt.On(xs, g), Ma.XL()), T.D(Pt.On(xs, g), Ma.XHi()), T.D(Pt.On(xs, g), Ma.YL()), T.D(Pt.On(xs, g), Ma.YHi()), T.D(Pt.On(xs, g), Ma.PD()), q, k)) ->
  Ends(n, Pt.On(xs, g), b2, T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), T.D(xs, Ma.PD()), q, k):
  +ys = {Pt.On(xs, g) : Vs()}
  %d.on(xs, g, Ma.XL(), {==}) : Ends(n, ys, b2, _, T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), T.D(xs, Ma.PD()), q, k)
  %d.on(xs, g, Ma.XHi(), {==}) : Ends(n, ys, b2, T.D(ys, Ma.XL()), _, T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), T.D(xs, Ma.PD()), q, k)
  %d.on(xs, g, Ma.YL(), {==}) : Ends(n, ys, b2, T.D(ys, Ma.XL()), T.D(ys, Ma.XHi()), _, T.D(xs, Ma.YHi()), T.D(xs, Ma.PD()), q, k)
  %d.on(xs, g, Ma.YHi(), {==}) : Ends(n, ys, b2, T.D(ys, Ma.XL()), T.D(ys, Ma.XHi()), T.D(ys, Ma.YL()), _, T.D(xs, Ma.PD()), q, k)
  %d.on(xs, g, Ma.PD(), {==}) : Ends(n, ys, b2, T.D(ys, Ma.XL()), T.D(ys, Ma.XHi()), T.D(ys, Ma.YL()), T.D(ys, Ma.YHi()), _, q, k)
  e

def on.has(+xs: Vs(), +g: U32, +l: Pt.Long(xs), +i: U32, +ok: Le.Yes(Le.Ok(i)), +n: {U32.is_eq(G.Goes(), i) == False{} : Bool}) -> S.Vars.has(Pt.On(xs, g), i, T.D(xs, i)):
  Cm.put(xs, g, i, T.D(xs, i), n, T.held(xs, i, T.room(xs, l), ok))

def ready(+xs: Vs(), +g: U32, +q: U32, +l: Pt.Long(xs), +hc: S.Vars.has(xs, Ma.Code(), J.Goto()), +hq: S.Vars.has(xs, G.Late.var(), q), +sp: S.Vars.has(xs, Ma.Sp(), 1), +hj: S.Vars.has(xs, G.Join(), 0), +hf: S.Vars.has(xs, G.Fail(), 0)) ->
  Cl.Ready(Pt.On(xs, g), T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), T.D(xs, Ma.PD()), T.D(xs, G.Watch()), q, T.D(xs, Ma.Left()), T.D(xs, Ma.Pc())):
  ((Cm.put(xs, g, Ma.Code(), J.Goto(), {==}, hc), (on.has(xs, g, l, Ma.XL(), {==}, {==}), (on.has(xs, g, l, Ma.XHi(), {==}, {==}), (on.has(xs, g, l, Ma.YL(), {==}, {==}), (on.has(xs, g, l, Ma.YHi(), {==}, {==}), on.has(xs, g, l, Ma.PD(), {==}, {==})))))),
    ((Cm.put(xs, g, G.Late.var(), q, {==}, hq), (on.has(xs, g, l, Ma.Left(), {==}, {==}), on.has(xs, g, l, Ma.Pc(), {==}, {==}))), (Cm.put(xs, g, Ma.Sp(), 1, {==}, sp), (Cm.put(xs, g, G.Join(), 0, {==}, hj), (Cm.put(xs, g, G.Fail(), 0, {==}, hf), on.has(xs, g, l, G.Watch(), {==}, {==}))))))

# no entry waits for its value
def join.of(+n: U32, +x: Me.St, +l: Tl.Long(x), +h: {L.Is(G.V(G.Join()), n, Kd.Keys(n, Kd.Op(Mk.Op(), n, x))) == False{} : Bool}) -> L.Var(x, G.Join(), 0):
  +y = Kd.Op(Mk.Op(), n, x)
  +ly = {Vd.len.op(Mk.Op(), n, x, l) : Tl.Long(y)}
  +e = {(%Vd.stay(G.Group.op(Mk.Op()), n, x, G.Join(), {==}) : {_ == 0 : U32}; %Vd.stay(L.Keys.code(), n, y, G.Join(), {==}) : {_ == 0 : U32}; Nk.none(G.Join(), n, Kd.Keys(n, y), Vd.len.keys(n, y, ly), {==}, h)) : {Tl.D(x, G.Join()) == 0 : U32}}
  %e : L.Var(x, G.Join(), _)
  Tl.has(x, G.Join(), l, {==})

# From the kind
# -------------

# b2: the buffers after the mark
def closed(+n: U32, +xs: Vs(), +v: Mm.Buffers, +b2: Mm.Buffers, +start: U32, +size: Nat, +g: U32, +q: U32, +l: Pt.Long(xs), +s2: V.Sees(Pt.On(xs, g), v, b2, start, size), +hc: S.Vars.has(xs, Ma.Code(), J.Goto()), +hq: S.Vars.has(xs, G.Late.var(), q), +sp: S.Vars.has(xs, Ma.Sp(), 1), +hj: S.Vars.has(xs, G.Join(), 0), +hf: S.Vars.has(xs, G.Fail(), 0), +lq: Cl.Some.late(q),
  e: {q == 1 : U32} -> Ends(n, Pt.On(xs, g), b2, T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), T.D(xs, Ma.PD()), q, T.D(xs, Ma.Left())), +mk: Mk.Goal(xs, v),
  +f: Cd.Facts(b2, T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), T.D(xs, G.Watch())), qu: Kd.Quiet(n, Kd.Keys(n, Me.St{Pt.On(xs, g), b2}), Kd.Before(n, Me.St{Pt.On(xs, g), b2}), Kd.Done(n, Me.St{Pt.On(xs, g), b2}))) -> Met(xs, v, q):
  match f qu:
    case Tuple{+fr, Tuple{+nw, Tuple{+rd, Tuple{+x1, +yb}}}} Tuple{_, Tuple{_, Tuple{+le, +la}}}:
      +r = {T.room(xs, l) : Le.Room(xs)}
      +ys = {Pt.On(xs, g) : Vs()}
      +rv = {(%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 1), Mm.Buffers.at(b2, 1), Vm.shared(ys, v, b2, start, size, s2)) : {Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, U32.shrn(T.D(xs, Ma.YL()), 2n))) == Some{T.D(xs, Ma.XL())} : Mu()}; rd) : {Me.Read(v, 1, U32.shrn(T.D(xs, Ma.YL()), 2n)) == Some{T.D(xs, Ma.XL())} : Mu()}}
      +fq = {Cl.free(n, ys, b2, T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), T.D(xs, Ma.PD()), T.D(xs, G.Watch()), q, T.D(xs, Ma.Left()), T.D(xs, Ma.Pc()), Mk.long.on(xs, g, l), ready(xs, g, q, l, hc, hq, sp, hj, hf), (fr, (nw, (rd, (x1, yb)))), e, lq, le, la) : Cl.Free(q, T.D(xs, Ma.Left()))}
      ((((hc, (T.held(xs, Ma.XL(), r, {==}), (T.held(xs, Ma.XHi(), r, {==}), (T.held(xs, Ma.YL(), r, {==}), T.held(xs, Ma.YHi(), r, {==}))))), ((hq, (T.held(xs, Ma.Left(), r, {==}), (sp, hf))), ((x1, (yb, fr)), (rv, fq)))), hj), (nw, mk))

def Late.to(+n: U32, +y: Me.St, +q: U32, +k: U32) -> Type:
  {q == 1 : U32} -> Hp.Ex(Me.St, z => {Cl.Go(G.Late(), n, Cl.W(y, q, k), C.St.bs(y)) == Some{z} : Cl.End()})

def late.at(+n: U32, +xs: Vs(), +g: U32, +b2: Mm.Buffers, +q: U32, +k: U32, late: Late.to(n, Me.St{Pt.On(xs, g), b2}, q, k)) ->
  {q == 1 : U32} -> Ends(n, Pt.On(xs, g), b2, T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), T.D(xs, Ma.PD()), q, k):
  e => ends.on(n, xs, g, b2, q, k, late(e))

def after.mark(+n: U32, +xs: Vs(), +v: Mm.Buffers, +b1: Mm.Buffers, +start: U32, +size: Nat, +g: U32, +q: U32, +l: Pt.Long(xs), +hq: S.Vars.has(xs, G.Late.var(), q), +hf: S.Vars.has(xs, G.Fail(), 0), +lq: Cl.Some.late(q), late: Late.to(n, Kd.Op(Mk.Op(), n, Me.St{xs, b1}), q, T.D(xs, Ma.Left())), +mk: Mk.Goal(xs, v), +c: Cd.Call(n, Me.St{xs, b1}), h: V.Ended(G.Group.op(Mk.Op()), n, xs, b1, Pt.On(xs, g), v, start, size)) -> Met(xs, v, q):
  match c h:
    case Tuple{Tuple{+e, +f}, Tuple{+j, Tuple{_, Tuple{+sa, +qu}}}} Tuple{+b2, Tuple{+a, +s2}}:
      +x = {Me.St{xs, b1} : Me.St}
      +y = {Me.St{Pt.On(xs, g), b2} : Me.St}
      +i = {V.from(G.Group.op(Mk.Op()), n, x, y, x, a) : {Kd.Op(Mk.Op(), n, x) == y : Me.St}}
      +k = {T.D(xs, Ma.Left()) : U32}
      closed(n, xs, v, b2, start, size, g, q, l, s2, (%e : S.Vars.has(xs, Ma.Code(), _); T.held(xs, Ma.Code(), T.room(xs, l), {==})), hq, Ff.safe(Mk.Op(), n, x, l, {==}, sa), join.of(n, x, l, j), hf, lq, late.at(n, xs, g, b2, q, k, (%i : Late.to(n, _, q, k); late)), mk,
        (%i : Cd.Of(x, _); f), (%i : Kd.Quiet(n, Kd.Keys(n, _), Kd.Before(n, _), Kd.Done(n, _)); qu))

def marked(+n: U32, +xs: Vs(), +v: Mm.Buffers, +b1: Mm.Buffers, +start: U32, +size: Nat, +q: U32, +l: Pt.Long(xs), +s: V.Sees(xs, v, b1, start, size), +hq: S.Vars.has(xs, G.Late.var(), q), +hf: S.Vars.has(xs, G.Fail(), 0), +lq: Cl.Some.late(q), late: Late.to(n, Kd.Op(Mk.Op(), n, Me.St{xs, b1}), q, T.D(xs, Ma.Left())), +c: Cd.Call(n, Me.St{xs, b1}), +m: Mk.Goal(xs, v)) -> Met(xs, v, q):
  match m:
    case Tuple{+g, Tuple{+run, +gn}}:
      after.mark(n, xs, v, b1, start, size, g, q, l, hq, hf, lq, late, (g, (run, gn)), c, V.does(G.Group.op(Mk.Op()), n, xs, v, b1, Pt.On(xs, g), v, start, size, {==}, s, run))

def goes.of(+n: U32, +x: Me.St, c: Cd.Call(n, x)) -> Mk.Goes(n, x):
  (_, (_, (g, _))) = c
  g

def frame.of(+n: U32, +x: Me.St, c: Cd.Call(n, x)) -> {J.Jump.is_frame(Tl.D(x, Ma.YHi())) == True{} : Bool}:
  ((_, (f, _)), _) = c
  f

def after.head(+n: U32, +xs: Vs(), +v: Mm.Buffers, +b1: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +q: U32, +l: Pt.Long(xs), +s: V.Sees(xs, v, b1, start, size), +hw: S.Vars.has(xs, G.Vars(), w), +hq: S.Vars.has(xs, G.Late.var(), q), +hf: S.Vars.has(xs, G.Fail(), 0), +hg: S.Vars.has(xs, G.Goes(), 0), +lq: Cl.Some.late(q), late: Late.to(n, Kd.Op(Mk.Op(), n, Me.St{xs, b1}), q, T.D(xs, Ma.Left())), +c: Cd.Call(n, Me.St{xs, b1})) -> Met(xs, v, q):
  +r = {T.room(xs, l) : Le.Room(xs)}
  marked(n, xs, v, b1, start, size, q, l, s, hq, hf, lq, late, c,
    Mk.mark(n, xs, v, b1, start, size, T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), w, l, s, hw, hg, goes.of(n, Me.St{xs, b1}, c), T.held(xs, Ma.YL(), r, {==}), T.held(xs, Ma.YHi(), r, {==}), frame.of(n, Me.St{xs, b1}, c)))

def met.of(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +start: U32, +size: Nat, +xs: Vs(), +w: U32, +q: U32, +l: Pt.Long(vs), +jx: J.Sets(vs, xs, Pt.Head.vars()), +st: Starts(vs, w, q), late: Late.to(n, Cl.Mark(n, Me.St{vs, bs}), q, T.D(xs, Ma.Left())), +c: Cd.Call(n, Kd.Fetched(n, Me.St{vs, bs})), e: V.Ended(L.Fetch.code(), n, vs, bs, xs, v, start, size)) -> Met(xs, v, q):
  match st e:
    case Tuple{Tuple{+hw, +hf}, Tuple{Tuple{+hg, +hq}, +lq}} Tuple{+b1, Tuple{+a, +s}}:
      +x = {Me.St{vs, bs} : Me.St}
      +i = {V.from(L.Fetch.code(), n, x, Me.St{xs, b1}, x, a) : {Kd.Fetched(n, x) == Me.St{xs, b1} : Me.St}}
      +r = {T.room(vs, l) : Le.Room(vs)}
      +hv = Pt.Head.vars()
      after.head(n, xs, v, b1, start, size, w, q, Jo.long.sets(vs, xs, hv, l, jx), s, T.sets.stay(vs, xs, hv, G.Vars(), w, r, {==}, jx, hw), T.sets.stay(vs, xs, hv, G.Late.var(), q, r, {==}, jx, hq), T.sets.stay(vs, xs, hv, G.Fail(), 0, r, {==}, jx, hf), T.sets.stay(vs, xs, hv, G.Goes(), 0, r, {==}, jx, hg), lq,
        (%i : Late.to(n, Kd.Op(Mk.Op(), n, _), q, T.D(xs, Ma.Left())); late), (%i : Cd.Call(n, _); c))

def late.var(+vs: Vs(), +w: U32, +q: U32, h: Starts(vs, w, q)) -> S.Vars.has(vs, G.Late.var(), q):
  (_, ((_, hq), _)) = h
  hq

# LEMMA. vs, bs: the lane h before its turn; v: what it sees
def met(runs: Sl.Runs.law(), +h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +start: U32, +size: Nat, +xs: Vs(), +w: U32, +q: U32, +l: Pt.Long(vs), rt: M.Right(L.Here.t(h)), bd: Lc.Bound(h), wk: L.Works(h, Me.St{vs, bs}), +st: Starts(vs, w, q), +s: V.Sees(vs, v, bs, start, size), +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +jx: J.Sets(vs, xs, Pt.Head.vars()), +d: Fm.Deeds(L.Deed.calls{}, L.Here.n(h), Me.St{vs, bs})) -> Met(xs, v, q):
  +n = {L.Here.n(h) : U32}
  +x = {Me.St{vs, bs} : Me.St}
  +c = {Cd.call(n, x, l, d) : Cd.Call(n, Kd.Fetched(n, x))}
  met.of(n, vs, bs, v, start, size, xs, w, q, l, jx, st, Cl.comes.to(runs, h, x, l, goes.of(n, Kd.Fetched(n, x), c), rt, bd, wk, q, T.D(xs, Ma.Left()), late.var(vs, w, q, st)), c, V.does(L.Fetch.code(), n, vs, v, bs, xs, v, start, size, {==}, s, head))
