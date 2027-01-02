# selection: the steps before the code of a block
# ===============================================
#
# A call of a block runs its code at once, or collects first.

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
import ../../Runtime/proofs/arr_spec.bend as A
import ./find.bend as F
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_end.bend as Sn
import ./sim_test.bend as St

# Counts
# ------

def lt.more(a: Nat, b: Nat, +c: Nat, h: Gc.Lt(a, b)) -> Gc.Lt(a, Nat.add(b, c)):
  match a b:
    case 0n +b0:
      K.le.lt(0n, Nat.add(b0, c), K.le.trans(1n, b0, Nat.add(b0, c), K.lt.le(0n, b0, h), K.le.add(b0, c)))
    case 1n+(+p) 1n+q:
      lt.more(p, q, c, h)
    case 1n+(+p) 0n:
      K.lt.zero(Gc.Lt(1n+p, Nat.add(0n, c)), 1n+p, h)

# a steps more, for a <= 2
def lt.shift(a: Nat, +p: Nat, +b: Nat, few: Gc.Le(a, 2n), h: Gc.Lt(p, b)) -> Gc.Lt(Nat.add(a, p), Nat.add(3n, b)):
  match a:
    case 0n:
      K.le.lt(p, 3n+b, K.le.trans(1n+p, b, 3n+b, K.lt.le(p, b, h), Sh.le.up(3n, b)))
    case 1n:
      K.le.lt(p, 2n+b, K.le.trans(1n+p, b, 2n+b, K.lt.le(p, b, h), Sh.le.up(2n, b)))
    case 2n:
      K.le.lt(p, 1n+b, K.le.trans(1n+p, b, 1n+b, K.lt.le(p, b, h), Sh.le.up(1n, b)))
    case 3n+(+a1):
      K.ff(Gc.Lt(Nat.add(3n+a1, p), Nat.add(3n, b)), few)

def le.shift(a: Nat, +p: Nat, +q: Nat, few: Gc.Le(a, 2n), h: Gc.Le(p, 1n+q)) -> Gc.Le(Nat.add(a, p), Nat.add(3n, q)):
  match a:
    case 0n:
      K.le.trans(p, 1n+q, 3n+q, h, Sh.le.up(2n, 1n+q))
    case 1n:
      K.le.trans(p, 1n+q, 2n+q, h, Sh.le.up(1n, 1n+q))
    case 2n:
      h
    case 3n+(+a1):
      K.ff(Gc.Le(Nat.add(3n+a1, p), Nat.add(3n, q)), few)

def lt.up(+a: Nat, +p: Nat, +q: Nat, h: Gc.Lt(q, p)) -> Gc.Lt(q, Nat.add(a, p)):
  K.le.lt(q, Nat.add(a, p), K.le.trans(1n+q, p, Nat.add(a, p), K.lt.le(q, p, h), Sh.le.up(a, p)))

def steps.few(+max: Nat, a: Nat, +p: Nat, few: Gc.Le(a, 2n), h: Gc.Lt(p, 1n+Gc.Steps(max))) -> Gc.Lt(Nat.add(a, p), Nat.add(3n, Gc.Steps(max))):
  match a:
    case 0n:
      K.le.lt(p, 3n+Gc.Steps(max), K.le.trans(1n+p, 1n+Gc.Steps(max), 3n+Gc.Steps(max), K.lt.le(p, 1n+Gc.Steps(max), h), Sh.le.up(2n, 1n+Gc.Steps(max))))
    case 1n:
      K.le.lt(p, 2n+Gc.Steps(max), K.le.trans(1n+p, 1n+Gc.Steps(max), 2n+Gc.Steps(max), K.lt.le(p, 1n+Gc.Steps(max), h), Sh.le.up(1n, 1n+Gc.Steps(max))))
    case 2n:
      h
    case 3n+(+a1):
      K.ff(Gc.Lt(Nat.add(3n+a1, p), Nat.add(3n, Gc.Steps(max))), few)

def shift.more(+x: Ss.Fix, +a: Nat, +p: Nat, +r: Nt.Res, few: Gc.Le(a, 2n), h: Ss.Ends.more(Sn.Code.steps(x), p, r)) -> Ss.Ends.more(Nat.add(3n, Gc.Steps(Ss.Fix.max(x))), Nat.add(a, p), r):
  match h:
    case Tuple{e, lt}:
      (e, steps.few(Ss.Fix.max(x), a, p, few, lt))

def shifted(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +a: Nat, +p: Nat, +t: Fl.Step, +r: Nt.Res, +few: Gc.Le(a, 2n), h: Ss.Ends(Ss.Fix{y, q, max, st, ps}, Sn.Code.steps(Ss.Fix{y, q, max, st, ps}), 1n, p, t, r)) -> Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, Nat.add(a, p), t, r):
  %{{==} : {Ss.Fix.max(Ss.Fix{y, q, max, st, ps}) == max : Nat}} : Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(_)), 3n, Nat.add(a, p), t, r)
  {\{Inl: +w1899 => Inl{w1899}; \{Inr: \{Inl: +w1900 => Inr{Inl{w1900}}; \{Inr: \{Inl: e => Inr{Inr{Inl{shift.more(Ss.Fix{y, q, max, st, ps}, a, p, r, few, e)}}}; \{Inr: \{Inl: +w1901 => Inr{Inr{Inr{Inl{w1901}}}}; \{Inr: e => Inr{Inr{Inr{Inr{{\{Tuple: +i => \{Tuple: +s => \{Tuple: +c => \{Tuple: +q2 => \{Tuple: e1 => \{Tuple: e2 => \{Tuple: e3 => \{Tuple: \{Tuple: lt => le => mk => (i, (s, (c, (q2, (e1, (e2, (e3, ((lt.up(a, p, q2, lt), le.shift(a, p, q2, few, le)), mk)))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h2: Ss.Ends.call(Ss.Fix{y, q, max, st, ps}, 1n, p, t, r) -> Ss.Ends.call(Ss.Fix{y, q, max, st, ps}, 3n, Nat.add(a, p), t, r)}(e)}}}}; \{}}}; \{}}}; \{}}}; \{}}} : @h3: Ss.Ends(Ss.Fix{y, q, max, st, ps}, Sn.Code.steps(Ss.Fix{y, q, max, st, ps}), 1n, p, t, r) -> Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(Ss.Fix.max(Ss.Fix{y, q, max, st, ps}))), 3n, Nat.add(a, p), t, r)}(h)

def entered(+n: Nat, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +f: Nt.Fn, +n0: Nat, +a: Nat, +c0: Nt.Ins, +ws: List<&2, Nt.Wd>, +xs: Gc.Tree, +t: Fl.Step, en: Ah.Enters(y, F.Prog.funs(y, st, ps), q, max, m, r, g, f, n0, a, c0, ws, xs), body: @+p: Nat -> @+h2: Ss.Here -> @+ws2: List<&2, Nt.Wd> -> Ss.Here.live(Ss.Fix{y, q, max, st, ps}, h2) -> Ss.Here.room(h2, 1n+a) -> Ss.Here.all(h2, xs, ws2) -> {List.length(&2, Nt.Wd, ws2) == n0 : Nat} ->
    Ss.Ends(Ss.Fix{y, q, max, st, ps}, Sn.Code.steps(Ss.Fix{y, q, max, st, ps}), 1n, p, t, Nt.Ins.run(p, c0, ws2, Ss.Here.state(h2), F.Prog.funs(y, st, ps)))) -> Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, t, Gc.Fn.run(n, f, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))):
  (+e, (+k, (mk, (+le, (runs, less))))) = en
  {\{Inl: le2 => (%K.le.sub(k, n, le2) : Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, _, t, Gc.Fn.run(_, f, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))); {\{Inl: er => {\{Hp.Turned.goes: +ws22 => +m2 => +r2 => +g2 => +new2 => +old2 => e1 => \{Tuple: live => \{Tuple: all => \{Tuple: len => \{Tuple: +flat => room => (%Equal.sym(Nt.Res, Gc.Fn.run(Nat.add(k, Nat.sub(n, k)), f, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)), Nt.Ins.run(Nat.sub(n, k), c0, ws22, Ss.Here.state(Ss.Here{m2, r2, g2, new2, old2}), F.Prog.funs(y, st, ps)), e1) : Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, Nat.add(k, Nat.sub(n, k)), t, _); shifted(y, q, max, st, ps, k, Nat.sub(n, k), t, Nt.Ins.run(Nat.sub(n, k), c0, ws22, Ss.Here.state(Ss.Here{m2, r2, g2, new2, old2}), F.Prog.funs(y, st, ps)), le, body(Nat.sub(n, k), Ss.Here{m2, r2, g2, new2, old2}, ws22, Sh.live.in(y, q, max, st, ps, m2, r2, g2, new2, old2, live, flat), room, all, len))); \{}}; \{}}; \{}}; \{}}; \{Hp.Turned.full: +s => e1 => no => Inr{Inr{Inr{Inl{((s, e1), Inl{no})}}}}; \{}}} : @e2: Hp.Turned -> @er2: {Gc.Fn.run(Nat.add(k, Nat.sub(n, k)), f, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)) == Hp.Turned.code(e2, Nat.sub(n, k), c0, F.Prog.funs(y, st, ps)) : Nt.Res} -> @mk2: Ah.Turned.is(y, q, max, xs, n0, 1n+a, e2) -> Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, Nat.add(k, Nat.sub(n, k)), t, Gc.Fn.run(Nat.add(k, Nat.sub(n, k)), f, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)))}(e, er, mk); \{Inr: \{Tuple: more => lt2 => Inr{Inr{Inl{(more, lt.shift(k, Nat.sub(n, k), Gc.Steps(max), le, lt2))}}}; \{}}; \{}}} : @runs2: Gc.Runs(Nat.sub(n, k), max, Gc.Fn.run(Nat.add(k, Nat.sub(n, k)), f, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)), Hp.Turned.code(e, Nat.sub(n, k), c0, F.Prog.funs(y, st, ps))) -> Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, Nat.add(k, Nat.sub(n, k)), t, Gc.Fn.run(Nat.add(k, Nat.sub(n, k)), f, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)))}(runs(Nat.sub(n, k)))); \{Inr: +lt => Inr{Inr{Inl{(less(n, K.le.lt(n, k, lt)), K.lt.le.lt(n, k, Nat.add(3n, Gc.Steps(max)), K.le.lt(n, k, lt), K.le.trans(k, 2n, Nat.add(3n, Gc.Steps(max)), le, {==})))}}}; \{}}} : @o2: Gc.Alt(Gc.Le(k, n), Gc.Le(1n+n, k)) -> Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, t, Gc.Fn.run(n, f, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)))}(M.le.or(k, n))
