# selection: the start of a function of the runtime
# =================================================
#
# As sim_steps.bend and sim_begin.bend, for a round (sim_round.bend) in place of a block.

import Base
import ../../../Shared/proofs/kit.bend as K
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
import ../../Runtime/proofs/arr_kept.bend as Ak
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

# the code runs after a <= 2 steps
def round.shift(+x: Ss.Fix, +a: Nat, +p: Nat, +c: Ss.Call, +r: Nt.Res, +few: Gc.Le(a, 2n), h: Rd.Round(x, Sn.Code.steps(x), 1n, p, c, r)) -> Rd.Round(x, Ss.add.max2(x), 3n, Nat.add(a, p), c, r):
  match h:
    case Inl{_}:
      h
    case Inr{Inl{_}}:
      h
    case Inr{Inr{Inl{e}}}:
      Inr{Inr{Inl{Sb.shift.more(x, a, p, r, few, e)}}}
    case Inr{Inr{Inr{Inl{_}}}}:
      h
    case Inr{Inr{Inr{Inr{Inl{e}}}}}:
      Inr{Inr{Inr{Inr{Inl{{\{Tuple: i => \{Tuple: s => \{Tuple: d => \{Tuple: +p1 => \{Tuple: e1 => \{Tuple: e2 => \{Tuple: w => \{Tuple: fuel => mk => (i, (s, (d, (p1, (e1, (e2, (w, (fuel.shift(a, p, p1, few, fuel), mk)))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h2: Rd.Round.next(x, 1n, p, Ss.Call.step(Ss.Fix.bs(x), c), r) -> Rd.Round.next(x, 3n, Nat.add(a, p), Ss.Call.step(Ss.Fix.bs(x), c), r)}(e)}}}}}
    case Inr{Inr{Inr{Inr{Inr{e}}}}}:
      Inr{Inr{Inr{Inr{Inr{{\{Tuple: d2 => \{Tuple: +p12 => \{Tuple: e12 => \{Tuple: rk => \{Tuple: w2 => \{Tuple: fuel2 => mk2 => (d2, (p12, (e12, (rk, (w2, (fuel.shift(a, p, p12, few, fuel2), mk2)))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h3: Rd.Round.pass(x, 1n, p, c, r) -> Rd.Round.pass(x, 3n, Nat.add(a, p), c, r)}(e)}}}}}

def call.good(+x: Ss.Fix, +c: Ss.Call, +p: Nat, -r: Nt.Res, h: Ss.Is.call(x, c, p, r)) -> K.Yes(Ss.Call.is_good(c)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, good}}}}}}}:
      good

# a block that ends with a call makes a round
def ends.round(+x: Ss.Fix, +b: Nat, +k: Nat, +n: Nat, +c: Ss.Call, +r: Nt.Res, h: Ss.Ends(x, b, k, n, Ss.Call.step(Ss.Fix.bs(x), c), r)) -> Rd.Round(x, b, k, n, c, r):
  match h:
    case Inl{_}:
      h
    case Inr{Inl{_}}:
      h
    case Inr{Inr{Inl{_}}}:
      h
    case Inr{Inr{Inr{Inl{_}}}}:
      h
    case Inr{Inr{Inr{Inr{e}}}}:
      Inr{Inr{Inr{Inr{Inl{{\{Tuple: i => \{Tuple: +s => \{Tuple: +d => \{Tuple: +p => \{Tuple: e1 => \{Tuple: e2 => \{Tuple: e3 => \{Tuple: fuel => mk_c => (+mk = {mk_c : Sigma<&2, &2, Ss.Go, o => Sigma<&2, &2, List<&2, Nt.Wd>, ws => Sigma<&2, &2, Ss.Here, h => Sigma<&2, &2, {r == Ss.run.state(p, o, ws, h, x) : Nt.Res}, _ => Sigma<&2, &2, Sigma<&2, &2, {Ss.Go.fn(o) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>}, _ => {Ss.Go.suits(o, d) == True{} : Bool}>, _ => Sigma<&2, &2, Sigma<&2, &2, Ss.Here.live(x, h), _ => Ss.Here.room(h, 0n)>, _ => Sigma<&2, &2, Ss.Here.all(h, Ss.Call.trees(d), ws), _ => {Ss.Call.is_good(d) == True{} : Bool}>>>>>>>}; (i, (s, (d, (p, (e1, (e2, (Wo.tail(s, d, e3, call.good(x, d, p, r, mk)), (fuel, mk))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h2: Ss.Ends.call(x, k, n, Ss.Call.step(Ss.Fix.bs(x), c), r) -> Rd.Round.next(x, k, n, Ss.Call.step(Ss.Fix.bs(x), c), r)}(e)}}}}}

# The start of a function
# -----------------------

def state.eq(+m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>) -> {Ss.Here.state(Ss.Here{m, r, g, new, old}) == Hp.State.of(m, r, g) : Nt.State}:
  {==}

def linked(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> Gc.Funs.in(Rt.Runtime.funs.of(y), Ss.fs.Fix(y, q, max, st, ps)):
  %{{==} : {F.Prog.funs(y, st, ps) == Ss.fs.Fix(y, q, max, st, ps) : List<&2, Nt.Fun>}} : Gc.Funs.in(Rt.Runtime.funs.of(y), _)
  Ln.linked(y, st, ps)

# LAW: a function runs its code c0 from a heap with room for what it takes, or memory ends
def begin(m0: Nat, +n: Nat, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Gc.Layout.fine(y), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +f: Nt.Fn, +n0: Nat, +few: Gc.Le(n0, Gc.Roots.most()), +small: Gc.le.most2(m0), +c0: Nt.Ins,
  +found: {Nt.Fun.find(Ss.fs.Fix(y, q, max, st, ps), f) == Some{Sl.Fun.of(m0, f, n0, c0)} : Maybe<&2, Nt.Fun>}, +ws: List<&2, Nt.Wd>, +len: {List.length(&2, Nt.Wd, ws) == n0 : Nat}, +xs: Gc.Tree, +pure: Ak.Pure(xs), +holds: Ah.Holds.all(xs, m, new, old, ws), +asks: Gc.Lim.asks(q, xs, m0), +t: Ss.Call, +tight: Gc.Regs.room(r, 0n),
  body: @+p: Nat -> @+h2: Ss.Here -> @+ws2: List<&2, Nt.Wd> -> Ss.Here.live(Ss.Fix{y, q, max, st, ps}, h2) -> Ss.Here.room(h2, m0) -> Ss.Here.all(h2, xs, ws2) -> {List.length(&2, Nt.Wd, ws2) == n0 : Nat} ->
    Rd.Round(Ss.Fix{y, q, max, st, ps}, Sn.Code.steps(Ss.Fix{y, q, max, st, ps}), 1n, p, t, Nt.Ins.run(p, c0, ws2, Ss.Here.state(h2), Ss.fs.Fix(y, q, max, st, ps)))) -> Rd.Round(Ss.Fix{y, q, max, st, ps}, Ss.add.max(y, q, max, st, ps), 3n, n, t, Gc.Fn.run(n, f, ws, Hp.State.of(m, r, g), Ss.fs.Fix(y, q, max, st, ps))):
  match m0:
    case 0n:
      +t3: Ss.Fix = Ss.Fix{y, q, max, st, ps}
      +t1 = Ss.fs.Fix(y, q, max, st, ps)
      +t2 = Nt.Ins.run(n, c0, ws, Ss.Here.state(Ss.Here{m, r, g, new, old}), t1)
      %Equal.sym(Nt.Res, Gc.Fn.run(n, f, ws, Hp.State.of(m, r, g), t1), Nt.Ins.run(n, c0, ws, Hp.State.of(m, r, g), t1), B.fn.run(n, f, n0, c0, ws, Hp.State.of(m, r, g), t1, B.found.none(t1, f, n0, c0, found), len)) : Rd.Round(t3, Ss.add.max(y, q, max, st, ps), 3n, n, t, _)
      %state.eq(m, r, g, new, old) : Rd.Round(t3, Ss.add.max(y, q, max, st, ps), 3n, n, t, Nt.Ins.run(n, c0, ws, _, t1))
      %{{==} : {Nat.add(0n, n) == n : Nat}} : Rd.Round(t3, Ss.add.max(y, q, max, st, ps), 3n, _, t, t2)
      round.shift(t3, 0n, n, t, t2, {==}, body(n, Ss.Here{m, r, g, new, old}, ws, Sh.live.in(y, q, max, st, ps, m, r, g, new, old, live, flats), tight, holds, len))
    case 1n+(+a):
      +t6: Ss.Fix = Ss.Fix{y, q, max, st, ps}
      +t5 = Ss.fs.Fix(y, q, max, st, ps)
      -t7 = Rd.Round(t6, Ss.add.max(y, q, max, st, ps), 3n, n, t, Gc.Fn.run(n, f, ws, Hp.State.of(m, r, g), t5))
      {\{Tuple: +e => \{Tuple: +k => (-t8 = Nat.add(k, Nat.sub(n, k)); (-t4 = Gc.Fn.run(t8, f, ws, Hp.State.of(m, r, g), t5); -t9 = Rd.Round(t6, Ss.add.max(y, q, max, st, ps), 3n, t8, t, t4); \{Tuple: mk => \{Tuple: +le => \{Tuple: runs => less => {\{Inl: le2 => (%K.le.sub(k, n, le2) : Rd.Round(t6, Ss.add.max(y, q, max, st, ps), 3n, _, t, Gc.Fn.run(_, f, ws, Hp.State.of(m, r, g), t5)); {\{Inl: er => {\{Hp.Turned.goes: +ws22 => +m2 => +r2 => +g2 => +new2 => +old2 => e1 => \{Tuple: live2 => \{Tuple: all => \{Tuple: len2 => \{Tuple: flat => room => (%Equal.sym(Nt.Res, t4, Nt.Ins.run(Nat.sub(n, k), c0, ws22, Hp.State.of(m2, r2, g2), t5), e1) : Rd.Round(t6, Ss.add.max(y, q, max, st, ps), 3n, t8, t, _); %state.eq(m2, r2, g2, new2, old2) : Rd.Round(t6, Ss.add.max(y, q, max, st, ps), 3n, t8, t, Nt.Ins.run(Nat.sub(n, k), c0, ws22, _, t5)); round.shift(t6, k, Nat.sub(n, k), t, Nt.Ins.run(Nat.sub(n, k), c0, ws22, Ss.Here.state(Ss.Here{m2, r2, g2, new2, old2}), t5), le, body(Nat.sub(n, k), Ss.Here{m2, r2, g2, new2, old2}, ws22, Sh.live.in(y, q, max, st, ps, m2, r2, g2, new2, old2, live2, flat), room, all, len2))); \{}}; \{}}; \{}}; \{}}; \{Hp.Turned.full: s => e1 => no => Inr{Inr{Inr{Inl{((s, e1), Inl{no})}}}}; \{}}} : @e2: Hp.Turned -> @er2: {t4 == Hp.Turned.code(e2, Nat.sub(n, k), c0, t5) : Nt.Res} -> @mk2: Ah.Turned.is(y, q, max, xs, n0, 1n+a, e2) -> t9}(e, er, mk); \{Inr: \{Tuple: more => lt2 => Inr{Inr{Inl{(more, Sb.lt.shift(k, Nat.sub(n, k), Gc.Steps(Ss.Fix.max(t6)), le, lt2))}}}; \{}}; \{}}} : @runs2: Gc.Runs(Nat.sub(n, k), max, t4, Hp.Turned.code(e, Nat.sub(n, k), c0, t5)) -> t9}(runs(Nat.sub(n, k)))); \{Inr: +lt => Inr{Inr{Inl{(less(n, K.le.lt(n, k, lt)), K.lt.le.lt(n, k, Ss.add.max(y, q, max, st, ps), K.le.lt(n, k, lt), K.le.trans(k, 2n, Ss.add.max(y, q, max, st, ps), le, {==})))}}}; \{}}} : @o2: Gc.Alt(Gc.Le(k, n), Gc.Le(1n+n, k)) -> t7}(M.le.or(k, n)); \{}}; \{}}; \{}})); \{}}; \{}} : @en2: Ah.Enters(y, t5, q, max, m, r, g, f, n0, a, c0, ws, xs) -> t7}(Ah.enter(y, fine, t5, linked(y, q, max, st, ps), q, max, m, r, g, new, old, live, flats, f, n0, few, a, small, c0, found, ws, len, xs, pure, holds, asks))
