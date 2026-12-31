# sim_steps.bend of Compiler/Select/proofs, with Flow in one block all the time: Ends of sim_spec.bend here. Made by a script

import Base
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./sim_spec.bend as Ss9
import ../../../../../Compiler/Select/proofs/sim_steps.bend as Own9
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Flow/spec.bend as Fs
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/find.bend as F
import ../../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M

def shift.call(+x: Ss.Fix, +a: Nat, +p: Nat, +t: Fl.Step, +r: Nt.Res, few: Gc.Le(a, 2n), h: Ss9.Ends.call(x, 1n, p, t, r)) -> Ss9.Ends.call(x, 3n, Nat.add(a, p), t, r):
  match h:
    case Tuple{+i, Tuple{+s, Tuple{+c, Tuple{+q, Tuple{e1, Tuple{e2, Tuple{e3, Tuple{Tuple{lt, le}, mk}}}}}}}}:
      (i, (s, (c, (q, (e1, (e2, (e3, ((Own9.lt.up(a, p, q, lt), Own9.le.shift(a, p, q, few, le)), mk))))))))

def ends.shift(+x: Ss.Fix, +a: Nat, +p: Nat, +t: Fl.Step, +r: Nt.Res, +few: Gc.Le(a, 2n), h: Ss9.Ends(x, Sn.Code.steps(x), 1n, p, t, r)) -> Ss9.Ends(x, Nat.add(3n, Gc.Steps(Ss.Fix.max(x))), 3n, Nat.add(a, p), t, r):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{e}}:
      Inr{Inl{e}}
    case Inr{Inr{Inl{e}}}:
      Inr{Inr{Inl{Own9.shift.more(x, a, p, r, few, e)}}}
    case Inr{Inr{Inr{Inl{e}}}}:
      Inr{Inr{Inr{Inl{e}}}}
    case Inr{Inr{Inr{Inr{e}}}}:
      Inr{Inr{Inr{Inr{shift.call(x, a, p, t, r, few, e)}}}}

def shifted(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +a: Nat, +p: Nat, +t: Fl.Step, +r: Nt.Res, +few: Gc.Le(a, 2n), h: Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Sn.Code.steps(Ss.Fix{y, q, max, st, ps}), 1n, p, t, r)) -> Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, Nat.add(a, p), t, r):
  %Own9.max.of(y, q, max, st, ps) : Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(_)), 3n, Nat.add(a, p), t, r)
  ends.shift(Ss.Fix{y, q, max, st, ps}, a, p, t, r, few, h)

def after(e: Hp.Turned, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +n0: Nat, +a: Nat, +xs: Gc.Tree, +k: Nat, +p: Nat, +few: Gc.Le(k, 2n), +t: Fl.Step, +c0: Nt.Ins, +r1: Nt.Res, er: {r1 == Hp.Turned.code(e, p, c0, F.Prog.funs(y, st, ps)) : Nt.Res}, mk: Ah.Turned.is(y, q, max, xs, n0, 1n+a, e),
  body: @+p: Nat -> @+h2: Ss.Here -> @+ws2: List<&2, Nt.Wd> -> Ss.Here.live(Ss.Fix{y, q, max, st, ps}, h2) -> Ss.Here.room(h2, 1n+a) -> Ss.Here.all(h2, xs, ws2) -> {List.length(&2, Nt.Wd, ws2) == n0 : Nat} ->
    Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Sn.Code.steps(Ss.Fix{y, q, max, st, ps}), 1n, p, t, Nt.Ins.run(p, c0, ws2, Ss.Here.state(h2), F.Prog.funs(y, st, ps)))) -> Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, Nat.add(k, p), t, r1):
  match e er mk:
    case Hp.Turned.goes{+ws2, +m2, +r2, +g2, +new2, +old2} e1 Tuple{live, Tuple{all, Tuple{len, Tuple{+flat, room}}}}:
      %Equal.sym(Nt.Res, r1, Nt.Ins.run(p, c0, ws2, Ss.Here.state(Ss.Here{m2, r2, g2, new2, old2}), F.Prog.funs(y, st, ps)), Own9.code.goes(m2, r2, g2, new2, old2, ws2, p, c0, F.Prog.funs(y, st, ps), r1, e1)) : Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, Nat.add(k, p), t, _)
      shifted(y, q, max, st, ps, k, p, t, Nt.Ins.run(p, c0, ws2, Ss.Here.state(Ss.Here{m2, r2, g2, new2, old2}), F.Prog.funs(y, st, ps)), few, body(p, Ss.Here{m2, r2, g2, new2, old2}, ws2, Sh.live.in(y, q, max, st, ps, m2, r2, g2, new2, old2, live, flat), room, all, len))
    case Hp.Turned.full{+s} e1 no:
      Inr{Inr{Inr{Inl{((s, e1), Inl{no})}}}}

def goes(e: Hp.Turned, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +n0: Nat, +a: Nat, +xs: Gc.Tree, +k: Nat, +p: Nat, +few: Gc.Le(k, 2n), +t: Fl.Step, +c0: Nt.Ins, +r1: Nt.Res, runs: Gc.Runs(p, max, r1, Hp.Turned.code(e, p, c0, F.Prog.funs(y, st, ps))), mk: Ah.Turned.is(y, q, max, xs, n0, 1n+a, e),
  body: @+p: Nat -> @+h2: Ss.Here -> @+ws2: List<&2, Nt.Wd> -> Ss.Here.live(Ss.Fix{y, q, max, st, ps}, h2) -> Ss.Here.room(h2, 1n+a) -> Ss.Here.all(h2, xs, ws2) -> {List.length(&2, Nt.Wd, ws2) == n0 : Nat} ->
    Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Sn.Code.steps(Ss.Fix{y, q, max, st, ps}), 1n, p, t, Nt.Ins.run(p, c0, ws2, Ss.Here.state(h2), F.Prog.funs(y, st, ps)))) -> Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, Nat.add(k, p), t, r1):
  match runs:
    case Inl{er}:
      after(e, y, q, max, st, ps, n0, a, xs, k, p, few, t, c0, r1, er, mk, body)
    case Inr{Tuple{more, lt}}:
      Inr{Inr{Inl{(more, Own9.lt.shift(k, p, Gc.Steps(max), few, lt))}}}

def entered.at(+n: Nat, +e: Hp.Turned, +k: Nat, +few: Gc.Le(k, 2n), +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +f: Nt.Fn, +n0: Nat, +a: Nat, +c0: Nt.Ins, +ws: List<&2, Nt.Wd>, +xs: Gc.Tree, +t: Fl.Step, mk: Ah.Turned.is(y, q, max, xs, n0, 1n+a, e), runs: (@+p: Nat -> Gc.Runs(p, max, Gc.Fn.run(Nat.add(k, p), f, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)), Hp.Turned.code(e, p, c0, F.Prog.funs(y, st, ps)))),
  less: (@+p: Nat -> Gc.Lt(p, k) -> {Gc.Fn.run(p, f, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)) == Nt.Res.more{} : Nt.Res}), body: @+p: Nat -> @+h2: Ss.Here -> @+ws2: List<&2, Nt.Wd> -> Ss.Here.live(Ss.Fix{y, q, max, st, ps}, h2) -> Ss.Here.room(h2, 1n+a) -> Ss.Here.all(h2, xs, ws2) -> {List.length(&2, Nt.Wd, ws2) == n0 : Nat} ->
    Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Sn.Code.steps(Ss.Fix{y, q, max, st, ps}), 1n, p, t, Nt.Ins.run(p, c0, ws2, Ss.Here.state(h2), F.Prog.funs(y, st, ps))), o: Gc.Alt(Gc.Le(k, n), Gc.Le(1n+n, k))) -> Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, t, Gc.Fn.run(n, f, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))):
  match o:
    case Inl{le}:
      %K.le.sub(k, n, le) : Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, _, t, Gc.Fn.run(_, f, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)))
      goes(e, y, q, max, st, ps, n0, a, xs, k, Nat.sub(n, k), few, t, c0, Gc.Fn.run(Nat.add(k, Nat.sub(n, k)), f, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)), runs(Nat.sub(n, k)), mk, body)
    case Inr{+lt}:
      Inr{Inr{Inl{(less(n, K.le.lt(n, k, lt)), K.lt.le.lt(n, k, Nat.add(3n, Gc.Steps(max)), K.le.lt(n, k, lt), K.le.trans(k, 2n, Nat.add(3n, Gc.Steps(max)), few, {==})))}}}

def entered(+n: Nat, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +f: Nt.Fn, +n0: Nat, +a: Nat, +c0: Nt.Ins, +ws: List<&2, Nt.Wd>, +xs: Gc.Tree, +t: Fl.Step, en: Ah.Enters(y, F.Prog.funs(y, st, ps), q, max, m, r, g, f, n0, a, c0, ws, xs), body: @+p: Nat -> @+h2: Ss.Here -> @+ws2: List<&2, Nt.Wd> -> Ss.Here.live(Ss.Fix{y, q, max, st, ps}, h2) -> Ss.Here.room(h2, 1n+a) -> Ss.Here.all(h2, xs, ws2) -> {List.length(&2, Nt.Wd, ws2) == n0 : Nat} ->
    Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Sn.Code.steps(Ss.Fix{y, q, max, st, ps}), 1n, p, t, Nt.Ins.run(p, c0, ws2, Ss.Here.state(h2), F.Prog.funs(y, st, ps)))) -> Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, t, Gc.Fn.run(n, f, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))):
  (+e, (+k, (mk, (+le, (runs, less))))) = en
  entered.at(n, e, k, le, y, q, max, st, ps, m, r, g, f, n0, a, c0, ws, xs, t, mk, runs, less, body, M.le.or(k, n))
