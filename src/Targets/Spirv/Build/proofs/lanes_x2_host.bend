# X2: the host after a dispatch of all lanes
# ==========================================
#
# host: X.Host.law of lanes_x2.bend in the place works, from Works.host.law and Module.law of lanes_x2_laws.bend. The place stays works, or the run ends for want of memory.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Drive/proofs/run_steps.bend as Rs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../shared/outcome.bend as Oc
import ../../../shared/target.bend as T
import ../../../shared/roles/proofs/turns_flow.bend as F
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/proofs/order.bend as Od
import ../../Machine/proofs/host/one.bend as On
import ../../Machine/proofs/host/settle.bend as Se
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_boots.bend as Br
import ./lanes_loop.bend as Lo
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L

import ./lanes_x2_ends.bend as En

# The driver
# ----------

def answer.some(gs: X.Grows(), h: {Sv.Spirv.grants(gs) == True{} : Bool}) -> S.Yes(Maybe.is_some(&2, Nat, Sv.Spirv.answer(gs))):
  match gs:
    case Nil{}:
      {==}
    case Con{None{}, _}:
      K.ff(S.Yes(Maybe.is_some(&2, Nat, None{})), h)
    case Con{Some{_}, _}:
      {==}

# the next answer is one that this driver gives
def gives.of(free: Bool, +most: U32, +gs: X.Grows(), h: X.Grants(free, gs)) -> Br.Driver.gives(Br.Driver{free, most}, Sv.Spirv.answer(gs)):
  match free:
    case True{}:
      Inr{answer.some(gs, h)}
    case False{}:
      Inl{{==}}

def gives(+z: X.Fixed, +gs: X.Grows(), h: X.Grants(X.Run.free(X.Fixed.run(z)), gs)) -> Br.Driver.gives(X.Fixed.driver(z), Sv.Spirv.answer(gs)):
  gives.of(X.Run.free(X.Fixed.run(z)), X.Fixed.most(z), gs, h)

def grants.rest(gs: X.Grows(), h: {Sv.Spirv.grants(gs) == True{} : Bool}) -> {Sv.Spirv.grants(Sv.Spirv.rest(Maybe<&2, Nat>, gs)) == True{} : Bool}:
  match gs:
    case Nil{}:
      {==}
    case Con{None{}, +rest}:
      K.ff({Sv.Spirv.grants(rest) == True{} : Bool}, h)
    case Con{Some{_}, _}:
      h

def rest(free: Bool, +gs: X.Grows(), h: X.Grants(free, gs)) -> X.Grants(free, Sv.Spirv.rest(Maybe<&2, Nat>, gs)):
  match free:
    case True{}:
      grants.rest(gs, h)
    case False{}:
      Unit{}

# The next dispatch
# -----------------

def go.is(+z: X.Fixed, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +xs: X.Bs(), +qs: X.Bs(), +bs: Mm.Buffers, h: L.Started(z, order, ts, gs, xs, qs, bs)) -> {Lo.Next.is_go(Sv.Spirv.dispatch(X.Fixed.host(z), bs, order, ts, gs, xs, qs)) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{+ls, Tuple{+c, Tuple{_, Tuple{Tuple{+ex, _}, _}}}}}:
      %Equal.sym(Sv.Spirv.Next, Sv.Spirv.dispatch(X.Fixed.host(z), bs, order, ts, gs, xs, qs), Sv.Spirv.Next.go{Sv.Spirv.State{Ds.Run.on{ls, Mm.Buffers.settle(On.Fresh(bs, Sv.Spirv.turn(ts)))}, c, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}}, ex) : {Lo.Next.is_go(_) == True{} : Bool}
      {==}

# the module of many lanes runs next, from the place v
def on(module: L.Module.law(), +z: X.Fixed, +w: X.Pos, +v: X.Pos, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +bs: Mm.Buffers, +fine: X.Fixed.fine(z), +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), +el: {X.Pos.left(v) == X.Pos.left(w) : Maybe<&2, Nat>}, +kp: L.Kept(z, Mm.Buffers.settle(On.Fresh(bs, Sv.Spirv.turn(ts)))),
  h: X.Held(True{}, z, v, On.Fresh(bs, Sv.Spirv.turn(ts)))) -> X.Hosted(z, w, X.Goes(z, v, order, ts, gs, bs)):
  match kp:
    case Tuple{+sz, +ct}:
      Inr{Tuple{v, Tuple{Tuple{el, go.is(z, order, ts, gs, X.Pos.xs(v), X.Pos.qs(v), bs, module(z)(order)(ts)(gs)(X.Pos.xs(v))(X.Pos.qs(v))(bs)(fine)(ct)(sz))}, Tuple{order, Tuple{ts, Tuple{gs, Tuple{bs, Tuple{h, Tuple{{==}, gr}}}}}}}}}

# the run ends for want of memory
def out(+z: X.Fixed, +w: X.Pos, +f: {X.Run.free(X.Fixed.run(z)) == False{} : Bool}) -> X.Hosted(z, w, Sv.Spirv.Next.end{Oc.Outcome.out_of_memory{}}):
  Inl{Tuple{Oc.Outcome.out_of_memory{}, Tuple{{==}, En.memory(z, f)}}}

# the turn gets stuck after its input, so it ended without a value
def stuck.ends(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), wh: X.Goes.where(z, t, n, us, asked, k, j, s, xs, qs), h: N.Stuck(X.Fixed.g(z), s)) -> X.Ended(z, t, n, us, asked, k, j, Fs.Turn.none{}):
  match wh h:
    case Tuple{+at, Tuple{+es, _}} Tuple{+m, +e}:
      Tuple{at, Tuple{m, (%es : {Fs.Step.turn(Fl.State.run(m, X.Fixed.blocks(z), _)) == Fs.Turn.none{} : Fs.Turn}; (%Equal.sym(Fl.Step, Fl.State.run(m, X.Fixed.blocks(z), s), Fl.Step.stuck{}, e) : {Fs.Step.turn(_) == Fs.Turn.none{} : Fs.Turn}; {==}))}}

# All lanes at work
# -----------------

def Place(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +c: Maybe<&2, Nat>, +left: Maybe<&2, Nat>) -> X.Pos:
  X.Pos{X.Place.works{c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}

# all but the buffers
def Rest(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +c: Maybe<&2, Nat>, +left: Maybe<&2, Nat>) -> Data:
  Gc.And(X.Goes.where(z, t, n, us, asked, k, j, s, xs, qs), Gc.And(X.Fixed.fine(z), Gc.And(Gc.And(S.Yes(U32.is_lt(U32.inc(e), 4294967294)), X.Lanes.fine(w0)), X.Counts(left, X.Place.works{c}, z, s, xs))))

def held(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +c: Maybe<&2, Nat>, +left: Maybe<&2, Nat>, +a: S.All, +b: Mm.Buffers, +r: Rest(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left), m: N.Means(X.Turn.of(z, s, X.Bank(odd), e, w0), a), +h: L.Before(z, X.Turn.of(z, s, X.Bank(odd), e, w0), a, c, Mm.Buffers.settle(b)), +hd: X.Heard(True{}, z, X.Turn.of(z, s, X.Bank(odd), e, w0), a, Mm.Buffers.settle(b))) -> X.Held(True{}, z, Place(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left), b):
  match r h:
    case Tuple{+wh, Tuple{+ff, Tuple{+fw, +cn}}} Tuple{+bt, Tuple{+rk, Tuple{+an, Tuple{+sz, +ct}}}}:
      Tuple{Tuple{Tuple{a, Tuple{m, Tuple{Tuple{bt, rk}, hd}}}, Tuple{sz, an}}, Tuple{wh, Tuple{ff, Tuple{Tuple{fw, ct}, cn}}}}

def kept(+z: X.Fixed, +t: N.Turn, +a: S.All, +c: Maybe<&2, Nat>, +u: Mm.Buffers, h: L.Before(z, t, a, c, u)) -> L.Kept(z, u):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, +kp}}}:
      kp

def few(+e: U32, +w0: Nat, h: Gc.And(L.Epoch.few(e), X.Lanes.fine(w0))) -> L.Epoch.few(e):
  match h:
    case Tuple{+f, _}:
      f

def answered.by(module: L.Module.law(), +z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +c: Maybe<&2, Nat>, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +ds: Mm.Buffers, +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), +r: Rest(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left), +v: Mm.Buffers, +kp: L.Kept(z, Mm.Buffers.settle(On.Fresh(v, Sv.Spirv.turn(ts)))),
  h: X.Held(True{}, z, Place(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left), On.Fresh(v, Sv.Spirv.turn(ts))), g: X.Given(Sv.Spirv.control(ds, 0), ds, Sv.Spirv.answer(gs), X.Fixed.most(z), v)) -> X.Hosted(z, Place(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left), X.Serves(z, Place(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left), order, ts, gs, ds)):
  match r g:
    case Tuple{_, Tuple{+fine, _}} Inl{Tuple{+q, +ev}}:
      +w = {Place(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left) : X.Pos}
      %Equal.sym(U32, Sv.Spirv.control(ds, 0), 0, q) : X.Hosted(z, w, Sv.Spirv.serve(_, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs))
      %ev : X.Hosted(z, w, Sv.Spirv.dispatch(X.Fixed.host(z), _, order, ts, gs, xs, qs))
      on(module, z, w, w, order, ts, gs, v, fine, gr, {==}, kp, h)
    case Tuple{_, Tuple{+fine, _}} Inr{Tuple{+q, +ev}}:
      +w = {Place(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left) : X.Pos}
      +g2 = {Sv.Spirv.rest(Maybe<&2, Nat>, gs) : X.Grows()}
      %Equal.sym(U32, Sv.Spirv.control(ds, 0), 4, q) : X.Hosted(z, w, Sv.Spirv.serve(_, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs))
      %Equal.sym(Maybe<&2, Mm.Buffers>, Sv.Spirv.grow(ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), Sv.Spirv.answer(gs), X.Fixed.most(z)), Some{v}, ev) : X.Hosted(z, w, Sv.Spirv.or_bad(Maybe.map(&2, Mm.Buffers, Sv.Spirv.Next, x => Sv.Spirv.dispatch(X.Fixed.host(z), x, order, ts, g2, xs, qs), _)))
      on(module, z, w, w, order, ts, g2, v, fine, rest(X.Run.free(X.Fixed.run(z)), gs, gr), {==}, kp, h)

def answered(module: L.Module.law(), +z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +c: Maybe<&2, Nat>, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +ds: Mm.Buffers, +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), +r: Rest(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left), +a: S.All, m: N.Means(X.Turn.of(z, s, X.Bank(odd), e, w0), a), +v: Mm.Buffers,
  +h: L.Before(z, X.Turn.of(z, s, X.Bank(odd), e, w0), a, c, Mm.Buffers.settle(On.Fresh(v, Sv.Spirv.turn(ts)))), +g: X.Given(Sv.Spirv.control(ds, 0), ds, Sv.Spirv.answer(gs), X.Fixed.most(z), v), +hd: X.Heard(True{}, z, X.Turn.of(z, s, X.Bank(odd), e, w0), a, Mm.Buffers.settle(On.Fresh(v, Sv.Spirv.turn(ts))))) -> X.Hosted(z, Place(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left), X.Serves(z, Place(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left), order, ts, gs, ds)):
  +kp = {kept(z, X.Turn.of(z, s, X.Bank(odd), e, w0), a, c, Mm.Buffers.settle(On.Fresh(v, Sv.Spirv.turn(ts))), h) : L.Kept(z, Mm.Buffers.settle(On.Fresh(v, Sv.Spirv.turn(ts))))}
  answered.by(module, z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left, order, ts, gs, ds, gr, r, v, kp, held(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left, a, On.Fresh(v, Sv.Spirv.turn(ts)), r, m, h, hd), g)

def stuck(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +c: Maybe<&2, Nat>, +left: Maybe<&2, Nat>, +w: X.Pos, +f: N.Stuck(X.Fixed.g(z), s), r: Rest(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left)) -> X.Hosted(z, w, Sv.Spirv.Next.end{Oc.Outcome.no_result{}}):
  match r:
    case Tuple{+wh, Tuple{+fine, _}}:
      Inl{Tuple{Oc.Outcome.no_result{}, Tuple{{==}, En.none(z, t, n, us, asked, k, j, fine, stuck.ends(z, t, n, us, asked, k, j, s, xs, qs, wh, f))}}}

def ran(module: L.Module.law(), +z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +c: Maybe<&2, Nat>, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +ds: Mm.Buffers, +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), +r: Rest(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left), +a: S.All, +b0: N.Between(X.Turn.of(z, s, X.Bank(odd), e, w0), a, Mm.Buffers.settle(ds)), +ask: X.Asked(z, s, Mm.Buffers.settle(ds)), +gv: Br.Driver.gives(X.Fixed.driver(z), Sv.Spirv.answer(gs)),
  h: L.Works.host.after(z, s, X.Bank(odd), e, w0, a, c, Sv.Spirv.answer(gs), Sv.Spirv.turn(ts), ds)) ->
  X.Hosted(z, Place(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left), X.Serves(z, Place(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left), order, ts, gs, ds)):
  match h:
    case Inl{Inr{Tuple{+q, +f}}}:
      %Equal.sym(U32, Sv.Spirv.control(ds, 0), 6, q) : X.Hosted(z, Place(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left), Sv.Spirv.serve(_, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs))
      stuck(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left, Place(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left), f, r)
    case Inl{Inl{Tuple{+q, +f}}}:
      %Equal.sym(U32, Sv.Spirv.control(ds, 0), 5, q) : X.Hosted(z, Place(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left), Sv.Spirv.serve(_, X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs))
      out(z, Place(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left), f)
    case Inr{Tuple{m, Tuple{+v, Tuple{+g, +b}}}}:
      answered(module, z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left, order, ts, gs, ds, gr, r, a, m, v, b, g, Tuple{ds, Tuple{Sv.Spirv.answer(gs), Tuple{Sv.Spirv.turn(ts), Tuple{v, Tuple{Tuple{b0, ask}, Tuple{Tuple{gv, g}, {==}}}}}}})

def host.use(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +c: Maybe<&2, Nat>, +x: Maybe<&2, Nat>, +n: Nat, +bs: Mm.Buffers, g: L.Works.host.goes(z, s, r, e, w, a, c, x, n, bs), +fine: X.Fixed.fine(z), +gv: Br.Driver.gives(X.Fixed.driver(z), x), +fw: Gc.And(L.Epoch.few(e), X.Lanes.fine(w)), m: N.Means(X.Turn.of(z, s, r, e, w), a), +bt: Gc.And(N.Between(X.Turn.of(z, s, r, e, w), a, Mm.Buffers.settle(bs)), X.Ranked(c, z, X.Turn.of(z, s, r, e, w), a, Mm.Buffers.settle(bs))), +ask: X.Asked(z, s, Mm.Buffers.settle(bs)),
  +kp: L.Kept(z, Mm.Buffers.settle(bs))) -> L.Works.host.after(z, s, r, e, w, a, c, x, n, bs):
  g(fine)(gv)(fw)(m)(bt)(ask)(kp)

# LAW: Host.law in this place
def host(module: L.Module.law(), rule: L.Works.host.law(), +z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +c: Maybe<&2, Nat>, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +ds: Mm.Buffers, +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), h: X.Held(False{}, z, Place(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left), Mm.Buffers.settle(ds))) ->
  X.Hosted(z, Place(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left), X.Serves(z, Place(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left), order, ts, gs, ds)):
  match h:
    case Tuple{Tuple{Tuple{+a, Tuple{m, Tuple{Tuple{+bw, +rk}, _}}}, Tuple{+sz, +ask}}, Tuple{+wh, Tuple{+fine, Tuple{Tuple{+fw, +ct}, +cn}}}}:
      +t0 = {X.Turn.of(z, s, X.Bank(odd), e, w0) : N.Turn}
      +tw = {Se.twice(ds) : {Mm.Buffers.settle(Mm.Buffers.settle(ds)) == Mm.Buffers.settle(ds) : Mm.Buffers}}
      +b2 = {(%tw : N.Between(t0, a, _); bw) : N.Between(t0, a, Mm.Buffers.settle(ds))}
      +as2 = {(%tw : X.Asked(z, s, _); ask) : X.Asked(z, s, Mm.Buffers.settle(ds))}
      ran(module, z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left, order, ts, gs, ds, gr, Tuple{wh, Tuple{fine, Tuple{fw, cn}}}, a, b2, as2, gives(z, gs, gr),
        host.use(z, s, X.Bank(odd), e, w0, a, c, Sv.Spirv.answer(gs), Sv.Spirv.turn(ts), ds, rule(z)(s)(odd)(e)(w0)(a)(c)(Sv.Spirv.answer(gs))(Sv.Spirv.turn(ts))(ds), fine, gives(z, gs, gr), fw, m,
          Tuple{b2, (%tw : X.Ranked(c, z, t0, a, _); rk)}, as2, Tuple{(%tw : X.Sized(z, _); sz), (%tw : S.Control.is(_, 1, 1); ct)}))
