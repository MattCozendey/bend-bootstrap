# selection: codes that call a helper of the runtime
# =================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_test.bend as St

# Words of a call
# ---------------

def exps.nil(h: Ss.Here, +ls: List<&2, Nt.Wd>) -> {Nt.State.exps(Ss.Here.state(h), Nil{}, ls) == Some{Nil{}} : Maybe<&2, List<&2, Nt.Wd>>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      {==}

def exps.con(h: Ss.Here, +e: Nt.Exp, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +ws: List<&2, Nt.Wd>, g1: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  g2: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}) -> {Nt.State.exps(Ss.Here.state(h), Con{e, es}, ls) == Some{Con{w, ws}} : Maybe<&2, List<&2, Nt.Wd>>}:
  match h:
    case Ss.Here{+m, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g0), e, ls), Some{w}, g1) : {Nt.Wds.cons(_, Nt.State.exps(Hp.State.of(m, r, g0), es, ls)) == Some{Con{w, ws}} : Maybe<&2, List<&2, Nt.Wd>>}
      %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, Nt.State.exps(Hp.State.of(m, r, g0), es, ls), Some{ws}, g2) : {Nt.Wds.cons(Some{w}, _) == Some{Con{w, ws}} : Maybe<&2, List<&2, Nt.Wd>>}
      {==}

def exps.one(+h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exps(Ss.Here.state(h), [e], ls) == Some{[w]} : Maybe<&2, List<&2, Nt.Wd>>}:
  exps.con(h, e, Nil{}, ls, w, Nil{}, g, exps.nil(h, ls))

# Calls that come back
# --------------------

# the function u gives the word w and the heap i, then d goes on
def call.ret(-x: Ss.Fix, -y: Nat, -k: Nat, +p: Nat, -t: Fl.Step, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +i: Ss.Here,
  a: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, b: {Gc.Fn.run(p, Nt.Fn.rt{u}, ws, Ss.Here.state(h), fs) == Nt.Res.ret{w, Ss.Here.state(i)} : Nt.Res},
  e: Ss.Ends(x, y, k, 1n+p, t, Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), Ss.Here.state(i), fs))) -> Ss.Ends(x, y, k, 1n+p, t, Nt.Ins.run(1n+p, Nt.Ins.call{u, es, d}, ls, Ss.Here.state(h), fs)):
  St.ends.same(x, y, k, 1n+p, t, Nt.Ins.run(1n+p, Nt.Ins.call{u, es, d}, ls, Ss.Here.state(h), fs), Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), Ss.Here.state(i), fs),
    Sr.run.call(p, u, es, d, ls, Ss.Here.state(h), fs, ws, Nt.Res.ret{w, Ss.Here.state(i)}, a, b), e)

# the same for a call that a word makes needless, and one that can fail
def fix.has(-x: Ss.Fix, -y: Nat, -k: Nat, +n: Nat, -t: Fl.Step, +o: Nt.Test, +ex: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd,
  +g: {Nt.State.exp(Ss.Here.state(h), ex, ls) == Some{w} : Maybe<&2, Nt.Wd>}, q: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>},
  e: Ss.Ends(x, y, k, n, t, Nt.Ins.run(n, d, Nt.Wds.snoc(ls, w), Ss.Here.state(h), fs))) -> Ss.Ends(x, y, k, n, t, Nt.Ins.run(n, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, es, d}, ls, Ss.Here.state(h), fs)):
  St.ends.same(x, y, k, n, t, Nt.Ins.run(n, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, es, d}, ls, Ss.Here.state(h), fs), Nt.Ins.run(n, d, Nt.Wds.snoc(ls, w), Ss.Here.state(h), fs),
    Sr.run.fix.has(n, o, ex, Sl.Exp.any(), ex, u, es, d, ls, Ss.Here.state(h), fs, w, Sn.test.one(h, o, ex, ls, w, True{}, g, q), g), e)

def fix.ret(-x: Ss.Fix, -y: Nat, -k: Nat, +p: Nat, -t: Fl.Step, +o: Nt.Test, +ex: Nt.Exp, +u: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +v: Nt.Wd, +i: Ss.Here,
  +g: {Nt.State.exp(Ss.Here.state(h), ex, ls) == Some{w} : Maybe<&2, Nt.Wd>}, q: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  b: {Gc.Fn.run(p, Nt.Fn.rt{u}, [w], Ss.Here.state(h), fs) == Nt.Res.ret{v, Ss.Here.state(i)} : Nt.Res}, s: {Nt.Test.run(Nt.Test.none{}, v, v) == Some{False{}} : Maybe<&2, Bool>},
  e: Ss.Ends(x, y, k, 1n+p, t, Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, v), Ss.Here.state(i), fs))) -> Ss.Ends(x, y, k, 1n+p, t, Nt.Ins.run(1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, Ss.Here.state(h), fs)):
  St.ends.same(x, y, k, 1n+p, t, Nt.Ins.run(1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, Ss.Here.state(h), fs), Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, v), Ss.Here.state(i), fs),
    Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, Ss.Here.state(h), fs), Nt.Res.need(Nt.Res.ret{v, Ss.Here.state(i)}, w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)),
      Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, v), Ss.Here.state(i), fs),
      Sr.run.fix.call(p, o, ex, Sl.Exp.any(), ex, u, [ex], d, ls, Ss.Here.state(h), fs, [w], Nt.Res.ret{v, Ss.Here.state(i)}, Sn.test.one(h, o, ex, ls, w, False{}, g, q), exps.one(h, ex, ls, w, g), b),
      Sr.need.some(v, Ss.Here.state(i), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), s)), e)

# the function u gives none, where Flow is stuck
def fix.none(-x: Ss.Fix, -y: Nat, -k: Nat, +p: Nat, +o: Nt.Test, +ex: Nt.Exp, +u: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd,
  +g: {Nt.State.exp(Ss.Here.state(h), ex, ls) == Some{w} : Maybe<&2, Nt.Wd>}, q: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, b: Ss.Fails(Gc.Fn.run(p, Nt.Fn.rt{u}, [w], Ss.Here.state(h), fs))) ->
  Ss.Ends(x, y, k, 1n+p, Fl.Step.stuck{}, Nt.Ins.run(1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, Ss.Here.state(h), fs)):
  match b:
    case Tuple{+s, r}:
      Inr{Inl{((0n, {==}), Inl{(s,
        Sr.run.fix.call(p, o, ex, Sl.Exp.any(), ex, u, [ex], d, ls, Ss.Here.state(h), fs, [w], Nt.Res.ret{Nt.Wd.none{}, s}, Sn.test.one(h, o, ex, ls, w, False{}, g, q), exps.one(h, ex, ls, w, g), r))})}}

def lt.more(a: Nat, b: Nat, +c: Nat, h: Gc.Lt(a, b)) -> Gc.Lt(a, Nat.add(b, c)):
  match a b:
    case 0n +b0:
      K.le.lt(0n, Nat.add(b0, c), K.le.trans(1n, b0, Nat.add(b0, c), K.lt.le(0n, b0, h), K.le.add(b0, c)))
    case 1n+(+p) 1n+q:
      lt.more(p, q, c, h)
    case 1n+(+p) 0n:
      K.lt.zero(Gc.Lt(1n+p, Nat.add(0n, c)), 1n+p, h)

def short.lt(+x: Ss.Fix, +p: Nat, l: Gc.Lt(p, Ss.Helper.steps(x))) -> Gc.Lt(1n+p, Sn.Code.steps(x)):
  l

# there are not enough steps for the function u
def fix.more(+x: Ss.Fix, -k: Nat, +p: Nat, -t: Fl.Step, +o: Nt.Test, +ex: Nt.Exp, +u: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd,
  +g: {Nt.State.exp(Ss.Here.state(h), ex, ls) == Some{w} : Maybe<&2, Nt.Wd>}, q: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  b: Ss.Ends.more(Ss.Helper.steps(x), p, Gc.Fn.run(p, Nt.Fn.rt{u}, [w], Ss.Here.state(h), fs))) ->
  Ss.Ends(x, Sn.Code.steps(x), k, 1n+p, t, Nt.Ins.run(1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, Ss.Here.state(h), fs)):
  match b:
    case Tuple{r, l}:
      Sn.ends.more(x, Sn.Code.steps(x), k, 1n+p, t, Nt.Ins.run(1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, Ss.Here.state(h), fs),
        Sr.run.fix.call(p, o, ex, Sl.Exp.any(), ex, u, [ex], d, ls, Ss.Here.state(h), fs, [w], Nt.Res.more{}, Sn.test.one(h, o, ex, ls, w, False{}, g, q), exps.one(h, ex, ls, w, g), r), short.lt(x, p, l))

# the test that needs a call has no steps for it
def fix.zero(+x: Ss.Fix, -k: Nat, -t: Fl.Step, +o: Nt.Test, +ex: Nt.Exp, +u: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd,
  +g: {Nt.State.exp(Ss.Here.state(h), ex, ls) == Some{w} : Maybe<&2, Nt.Wd>}, q: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) ->
  Ss.Ends(x, Sn.Code.steps(x), k, 0n, t, Nt.Ins.run(0n, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, Ss.Here.state(h), fs)):
  Sn.ends.more(x, Sn.Code.steps(x), k, 0n, t, Nt.Ins.run(0n, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, Ss.Here.state(h), fs),
    Sr.res.fix(Nt.State.test(Ss.Here.state(h), o, ex, Sl.Exp.any(), ls), False{}, Nt.State.exp(Ss.Here.state(h), ex, ls), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), Ss.Here.state(h), fs), u => Nt.Res.more{},
      Sn.test.one(h, o, ex, ls, w, False{}, g, q)), {==})
