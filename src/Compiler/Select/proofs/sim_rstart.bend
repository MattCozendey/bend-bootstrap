# selection: the start of a function of the runtime
# =================================================
#
# As sim_steps.bend and sim_begin.bend, for a round (sim_round.bend) in place of a block.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_mem.bend as M
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_enter.bend as En
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./find.bend as F
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_end.bend as Sn
import ./sim_test.bend as St
import ../../Runtime/proofs/arr_spec.bend as A
import ./sim_steps.bend as Sb
import ./sim_begin.bend as B
import ./sim_linked.bend as Ln
import ./sim_round.bend as Rd
import ./sim_words.bend as Wo

# Rounds
# ------

def fuel.shift(+a: Nat, +p: Nat, +p1: Nat, few: Gc.Le(a, 2n), h: Rd.Fuel(p, 1n, p1)) -> Rd.Fuel(Nat.add(a, p), 3n, p1):
  match h:
    case Tuple{lt, le}:
      (Sb.lt.up(a, p, p1, lt), Sb.le.shift(a, p, p1, few, le))

def next.shift(+x: Ss.Fix, +a: Nat, +p: Nat, +t: Fl.Step, +r: Nt.Res, few: Gc.Le(a, 2n), h: Rd.Round.next(x, 1n, p, t, r)) -> Rd.Round.next(x, 3n, Nat.add(a, p), t, r):
  match h:
    case Tuple{+i, Tuple{+s, Tuple{+d, Tuple{+p1, Tuple{e1, Tuple{e2, Tuple{w, Tuple{fuel, mk}}}}}}}}:
      (i, (s, (d, (p1, (e1, (e2, (w, (fuel.shift(a, p, p1, few, fuel), mk))))))))

def pass.shift(+x: Ss.Fix, +a: Nat, +p: Nat, +c: Ss.Call, +r: Nt.Res, few: Gc.Le(a, 2n), h: Rd.Round.pass(x, 1n, p, c, r)) -> Rd.Round.pass(x, 3n, Nat.add(a, p), c, r):
  match h:
    case Tuple{+d, Tuple{+p1, Tuple{e1, Tuple{rk, Tuple{w, Tuple{fuel, mk}}}}}}:
      (d, (p1, (e1, (rk, (w, (fuel.shift(a, p, p1, few, fuel), mk))))))

# the code runs after a <= 2 steps
def round.shift(+x: Ss.Fix, +a: Nat, +p: Nat, +c: Ss.Call, +r: Nt.Res, +few: Gc.Le(a, 2n), h: Rd.Round(x, Sn.Code.steps(x), 1n, p, c, r)) -> Rd.Round(x, Nat.add(3n, Gc.Steps(Ss.Fix.max(x))), 3n, Nat.add(a, p), c, r):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{e}}:
      Inr{Inl{e}}
    case Inr{Inr{Inl{e}}}:
      Inr{Inr{Inl{Sb.shift.more(x, a, p, r, few, e)}}}
    case Inr{Inr{Inr{Inl{e}}}}:
      Inr{Inr{Inr{Inl{e}}}}
    case Inr{Inr{Inr{Inr{Inl{e}}}}}:
      Inr{Inr{Inr{Inr{Inl{next.shift(x, a, p, Ss.Call.step(Ss.Fix.bs(x), c), r, few, e)}}}}}
    case Inr{Inr{Inr{Inr{Inr{e}}}}}:
      Inr{Inr{Inr{Inr{Inr{pass.shift(x, a, p, c, r, few, e)}}}}}

def call.good(+x: Ss.Fix, +c: Ss.Call, +p: Nat, -r: Nt.Res, h: Ss.Is.call(x, c, p, r)) -> Ss.T(Ss.Call.is_good(c)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, good}}}}}}}:
      good

def call.of(+x: Ss.Fix, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res, +i: Nat, +s: Fl.State, +d: Ss.Call, +p: Nat, e1: {Fl.State.run(i, Ss.Fix.bs(x), t) == Fl.Step.next{s} : Fl.Step}, e2: {Fl.State.step(Ss.Fix.bs(x), s) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step},
  e3: {Ss.Tail.call(s) == Some{d} : Maybe<&2, Ss.Call>}, fuel: Rd.Fuel(n, k, p), +mk: Ss.Is.call(x, d, p, r)) -> Rd.Round.next(x, k, n, t, r):
  (i, (s, (d, (p, (e1, (e2, (Wo.tail(s, d, e3, call.good(x, d, p, r, mk)), (fuel, mk))))))))

def call.next(+x: Ss.Fix, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res, h: Ss.Ends.call(x, k, n, t, r)) -> Rd.Round.next(x, k, n, t, r):
  match h:
    case Tuple{+i, Tuple{+s, Tuple{+d, Tuple{+p, Tuple{e1, Tuple{e2, Tuple{e3, Tuple{fuel, mk}}}}}}}}:
      call.of(x, k, n, t, r, i, s, d, p, e1, e2, e3, fuel, mk)

# a block that ends with a call makes a round
def ends.round(+x: Ss.Fix, +b: Nat, +k: Nat, +n: Nat, +c: Ss.Call, +r: Nt.Res, h: Ss.Ends(x, b, k, n, Ss.Call.step(Ss.Fix.bs(x), c), r)) -> Rd.Round(x, b, k, n, c, r):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{e}}:
      Inr{Inl{e}}
    case Inr{Inr{Inl{e}}}:
      Inr{Inr{Inl{e}}}
    case Inr{Inr{Inr{Inl{e}}}}:
      Inr{Inr{Inr{Inl{e}}}}
    case Inr{Inr{Inr{Inr{e}}}}:
      Inr{Inr{Inr{Inr{Inl{call.next(x, k, n, Ss.Call.step(Ss.Fix.bs(x), c), r, e)}}}}}

# The start of a function
# -----------------------

def state.eq(+m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>) -> {Ss.Here.state(Ss.Here{m, r, g, new, old}) == Hp.State.of(m, r, g) : Nt.State}:
  {==}

def fuel.few(+x: Ss.Fix, +p: Nat, +k: Nat, +few: Gc.Le(k, 2n), lt: Gc.Lt(p, Gc.Steps(Ss.Fix.max(x)))) -> Gc.Lt(Nat.add(k, p), Nat.add(3n, Gc.Steps(Ss.Fix.max(x)))):
  Sb.lt.shift(k, p, Gc.Steps(Ss.Fix.max(x)), few, lt)

def after(e: Hp.Turned, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +n0: Nat, +a: Nat, +xs: Gc.Tree, +k: Nat, +p: Nat, +few: Gc.Le(k, 2n), +t: Ss.Call, +c0: Nt.Ins, +r1: Nt.Res, er: {r1 == Hp.Turned.code(e, p, c0, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})) : Nt.Res}, +fl: Nt.Wd, +flat: Hp.Ex(List<&2, A.Blk>, ds => A.Flat.is(fl, ds, max)), mk: Ah.Turned.is(y, q, max, fl, xs, n0, 1n+a, e),
  body: @+p: Nat -> @+h2: Ss.Here -> @+ws2: List<&2, Nt.Wd> -> Ss.Here.live(Ss.Fix{y, q, max, st, ps}, h2) -> Ss.Here.room(h2, 1n+a) -> Ss.Here.all(h2, xs, ws2) -> {List.length(&2, Nt.Wd, ws2) == n0 : Nat} ->
    Rd.Round(Ss.Fix{y, q, max, st, ps}, Sn.Code.steps(Ss.Fix{y, q, max, st, ps}), 1n, p, t, Nt.Ins.run(p, c0, ws2, Ss.Here.state(h2), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})))) -> Rd.Round(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(Ss.Fix.max(Ss.Fix{y, q, max, st, ps}))), 3n, Nat.add(k, p), t, r1):
  match e er mk:
    case Hp.Turned.goes{+ws2, +m2, +r2, +g2, +new2, +old2} e1 Tuple{live, Tuple{all, Tuple{len, Tuple{+same, room}}}}:
      %Equal.sym(Nt.Res, r1, Nt.Ins.run(p, c0, ws2, Hp.State.of(m2, r2, g2), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), e1) : Rd.Round(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(Ss.Fix.max(Ss.Fix{y, q, max, st, ps}))), 3n, Nat.add(k, p), t, _)
      %state.eq(m2, r2, g2, new2, old2) : Rd.Round(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(Ss.Fix.max(Ss.Fix{y, q, max, st, ps}))), 3n, Nat.add(k, p), t, Nt.Ins.run(p, c0, ws2, _, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})))
      round.shift(Ss.Fix{y, q, max, st, ps}, k, p, t, Nt.Ins.run(p, c0, ws2, Ss.Here.state(Ss.Here{m2, r2, g2, new2, old2}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), few, body(p, Ss.Here{m2, r2, g2, new2, old2}, ws2, Sh.live.in(y, q, max, st, ps, m2, r2, g2, new2, old2, live, Sb.flats.of(m2, fl, max, same, flat)), room, all, len))
    case Hp.Turned.full{+s} e1 no:
      Inr{Inr{Inr{Inl{((s, e1), Inl{no})}}}}

def goes(e: Hp.Turned, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +n0: Nat, +a: Nat, +xs: Gc.Tree, +k: Nat, +p: Nat, +few: Gc.Le(k, 2n), +t: Ss.Call, +c0: Nt.Ins, +r1: Nt.Res, runs: Gc.Runs(p, max, r1, Hp.Turned.code(e, p, c0, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))), +fl: Nt.Wd, +flat: Hp.Ex(List<&2, A.Blk>, ds => A.Flat.is(fl, ds, max)), mk: Ah.Turned.is(y, q, max, fl, xs, n0, 1n+a, e),
  body: @+p: Nat -> @+h2: Ss.Here -> @+ws2: List<&2, Nt.Wd> -> Ss.Here.live(Ss.Fix{y, q, max, st, ps}, h2) -> Ss.Here.room(h2, 1n+a) -> Ss.Here.all(h2, xs, ws2) -> {List.length(&2, Nt.Wd, ws2) == n0 : Nat} ->
    Rd.Round(Ss.Fix{y, q, max, st, ps}, Sn.Code.steps(Ss.Fix{y, q, max, st, ps}), 1n, p, t, Nt.Ins.run(p, c0, ws2, Ss.Here.state(h2), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})))) -> Rd.Round(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(Ss.Fix.max(Ss.Fix{y, q, max, st, ps}))), 3n, Nat.add(k, p), t, r1):
  match runs:
    case Inl{er}:
      after(e, y, q, max, st, ps, n0, a, xs, k, p, few, t, c0, r1, er, fl, flat, mk, body)
    case Inr{Tuple{more, lt}}:
      Inr{Inr{Inl{(more, fuel.few(Ss.Fix{y, q, max, st, ps}, p, k, few, lt))}}}

def entered.at(+n: Nat, +e: Hp.Turned, +k: Nat, +few: Gc.Le(k, 2n), +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +f: Nt.Fn, +n0: Nat, +a: Nat, +c0: Nt.Ins, +ws: List<&2, Nt.Wd>, +xs: Gc.Tree, +t: Ss.Call, +fl: Nt.Wd, +flat: Hp.Ex(List<&2, A.Blk>, ds => A.Flat.is(fl, ds, max)), mk: Ah.Turned.is(y, q, max, fl, xs, n0, 1n+a, e), runs: (@+p: Nat -> Gc.Runs(p, max, Gc.Fn.run(Nat.add(k, p), f, ws, Hp.State.of(m, r, g), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), Hp.Turned.code(e, p, c0, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})))),
  less: (@+p: Nat -> Gc.Lt(p, k) -> {Gc.Fn.run(p, f, ws, Hp.State.of(m, r, g), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})) == Nt.Res.more{} : Nt.Res}), body: @+p: Nat -> @+h2: Ss.Here -> @+ws2: List<&2, Nt.Wd> -> Ss.Here.live(Ss.Fix{y, q, max, st, ps}, h2) -> Ss.Here.room(h2, 1n+a) -> Ss.Here.all(h2, xs, ws2) -> {List.length(&2, Nt.Wd, ws2) == n0 : Nat} ->
    Rd.Round(Ss.Fix{y, q, max, st, ps}, Sn.Code.steps(Ss.Fix{y, q, max, st, ps}), 1n, p, t, Nt.Ins.run(p, c0, ws2, Ss.Here.state(h2), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))), o: Gc.Alt(Gc.Le(k, n), Gc.Le(1n+n, k))) -> Rd.Round(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(Ss.Fix.max(Ss.Fix{y, q, max, st, ps}))), 3n, n, t, Gc.Fn.run(n, f, ws, Hp.State.of(m, r, g), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))):
  match o:
    case Inl{le}:
      %K.le.sub(k, n, le) : Rd.Round(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(Ss.Fix.max(Ss.Fix{y, q, max, st, ps}))), 3n, _, t, Gc.Fn.run(_, f, ws, Hp.State.of(m, r, g), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})))
      goes(e, y, q, max, st, ps, n0, a, xs, k, Nat.sub(n, k), few, t, c0, Gc.Fn.run(Nat.add(k, Nat.sub(n, k)), f, ws, Hp.State.of(m, r, g), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), runs(Nat.sub(n, k)), fl, flat, mk, body)
    case Inr{+lt}:
      Inr{Inr{Inl{(less(n, K.le.lt(n, k, lt)), K.lt.le.lt(n, k, Nat.add(3n, Gc.Steps(Ss.Fix.max(Ss.Fix{y, q, max, st, ps}))), K.le.lt(n, k, lt), K.le.trans(k, 2n, Nat.add(3n, Gc.Steps(Ss.Fix.max(Ss.Fix{y, q, max, st, ps}))), few, {==})))}}}

def entered(+n: Nat, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +f: Nt.Fn, +n0: Nat, +a: Nat, +c0: Nt.Ins, +ws: List<&2, Nt.Wd>, +xs: Gc.Tree, +t: Ss.Call, +flat: Ah.Flats(m, max), en: Ah.Enters(y, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), q, max, m, r, g, f, n0, a, c0, ws, xs), body: @+p: Nat -> @+h2: Ss.Here -> @+ws2: List<&2, Nt.Wd> -> Ss.Here.live(Ss.Fix{y, q, max, st, ps}, h2) -> Ss.Here.room(h2, 1n+a) -> Ss.Here.all(h2, xs, ws2) -> {List.length(&2, Nt.Wd, ws2) == n0 : Nat} ->
    Rd.Round(Ss.Fix{y, q, max, st, ps}, Sn.Code.steps(Ss.Fix{y, q, max, st, ps}), 1n, p, t, Nt.Ins.run(p, c0, ws2, Ss.Here.state(h2), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})))) -> Rd.Round(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(Ss.Fix.max(Ss.Fix{y, q, max, st, ps}))), 3n, n, t, Gc.Fn.run(n, f, ws, Hp.State.of(m, r, g), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))):
  (+e, (+k, (mk, (+le, (runs, less))))) = en
  entered.at(n, e, k, le, y, q, max, st, ps, m, r, g, f, n0, a, c0, ws, xs, t, Nt.Mem.get(m, Nt.Flat.at()), flat, mk, runs, less, body, M.le.or(k, n))

def fs.eq(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {F.Prog.funs(y, st, ps) == Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}) : List<&2, Nt.Fun>}:
  {==}

def linked(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> Gc.Funs.in(Rt.Runtime.funs.of(y), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})):
  %fs.eq(y, q, max, st, ps) : Gc.Funs.in(Rt.Runtime.funs.of(y), _)
  Ln.linked(y, st, ps)

def add.none(+n: Nat) -> {Nat.add(0n, n) == n : Nat}:
  {==}

# LAW: a function runs its code c0 from a heap with room for what it takes, or memory ends
def begin(m0: Nat, +n: Nat, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Gc.Layout.fine(y), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +f: Nt.Fn, +n0: Nat, +few: Gc.Le(n0, Gc.Roots.most()), +small: Gc.Le(m0, U32.to_nat(Gc.Ask.most())), +c0: Nt.Ins,
  +found: {Nt.Fun.find(Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), f) == Some{Sl.Fun.of(m0, f, n0, c0)} : Maybe<&2, Nt.Fun>}, +ws: List<&2, Nt.Wd>, +len: {List.length(&2, Nt.Wd, ws) == n0 : Nat}, +xs: Gc.Tree, +holds: Ah.Holds.all(xs, m, new, old, ws), +asks: Gc.Lim.asks(q, xs, m0), +t: Ss.Call, +tight: Gc.Regs.room(r, 0n),
  body: @+p: Nat -> @+h2: Ss.Here -> @+ws2: List<&2, Nt.Wd> -> Ss.Here.live(Ss.Fix{y, q, max, st, ps}, h2) -> Ss.Here.room(h2, m0) -> Ss.Here.all(h2, xs, ws2) -> {List.length(&2, Nt.Wd, ws2) == n0 : Nat} ->
    Rd.Round(Ss.Fix{y, q, max, st, ps}, Sn.Code.steps(Ss.Fix{y, q, max, st, ps}), 1n, p, t, Nt.Ins.run(p, c0, ws2, Ss.Here.state(h2), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})))) -> Rd.Round(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(Ss.Fix.max(Ss.Fix{y, q, max, st, ps}))), 3n, n, t, Gc.Fn.run(n, f, ws, Hp.State.of(m, r, g), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))):
  match m0:
    case 0n:
      %Equal.sym(Nt.Res, Gc.Fn.run(n, f, ws, Hp.State.of(m, r, g), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), Nt.Ins.run(n, c0, ws, Hp.State.of(m, r, g), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), B.fn.run(n, f, n0, c0, ws, Hp.State.of(m, r, g), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), B.found.none(Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), f, n0, c0, found), len)) : Rd.Round(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(Ss.Fix.max(Ss.Fix{y, q, max, st, ps}))), 3n, n, t, _)
      %state.eq(m, r, g, new, old) : Rd.Round(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(Ss.Fix.max(Ss.Fix{y, q, max, st, ps}))), 3n, n, t, Nt.Ins.run(n, c0, ws, _, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})))
      %add.none(n) : Rd.Round(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(Ss.Fix.max(Ss.Fix{y, q, max, st, ps}))), 3n, _, t, Nt.Ins.run(n, c0, ws, Ss.Here.state(Ss.Here{m, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})))
      round.shift(Ss.Fix{y, q, max, st, ps}, 0n, n, t, Nt.Ins.run(n, c0, ws, Ss.Here.state(Ss.Here{m, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), {==}, body(n, Ss.Here{m, r, g, new, old}, ws, Sh.live.in(y, q, max, st, ps, m, r, g, new, old, live, flats), tight, holds, len))
    case 1n+(+a):
      entered(n, y, q, max, st, ps, m, r, g, f, n0, a, c0, ws, xs, t, flats, Ah.enter(y, fine, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), linked(y, q, max, st, ps), q, max, m, r, g, new, old, live, f, n0, few, a, small, c0, found, ws, len, xs, holds, asks), body)
