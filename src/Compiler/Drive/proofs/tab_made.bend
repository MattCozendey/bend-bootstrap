# Drive: the templates of functions, thunks and frames
# ====================================================
#
# The block of a template, with the values that it captured, means what the state's
# function, thunk or frames mean.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/proofs/kit.bend as Kt
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./val_kit.bend as Vk
import ./tab_kit.bend as K
import ./tab_less.bend as L
import ./tab_nat.bend as W
import ./tab_tpl.bend as P
import ./tab_abs.bend as A
import ./tab_syms.bend as S
import ./tab_frs.bend as F

# The start
# ---------

def start.hole(-x: R.Cx, -env: Fl.Val, -r: D.Rho()) -> A.Out(Dr.Abs.hole(), p => A.Any(p), x, env, r, True{}, Some{Nil{}}, 0n):
  (Fl.Val.nil{}, (Cd.Val.nil{}, ((({==}, {==}), ({==}, {==})), ([None{}], (Unit{}, ((({==}, ({==}, ({==}, {==}))), ({==}, ({==}, {==}))), (Unit{}, Unit{})))))))

def start.none(-x: R.Cx, -env: Fl.Val, -r: D.Rho()) -> A.Out(Dr.Abs.start(), p => A.Any(p), x, env, r, False{}, Some{Nil{}}, 0n):
  (Fl.Val.nil{}, (Cd.Val.nil{}, ((({==}, {==}), ({==}, {==})), (Nil{}, (Unit{}, ((({==}, ({==}, ({==}, {==}))), ({==}, ({==}, {==}))), (Unit{}, Unit{})))))))

# Meanings with a test
# --------------------

def when.mk(-ok: Bool, -v: Unit -> Maybe<&2, Cd.Val>, -y: Cd.Val, h: R.True(ok), g: R.Is(v(Unit{}), y)) -> R.Is(D.Maybe.when(ok, v), y):
  %Equal.sym(Bool, ok, True{}, h) : R.Is(D.Maybe.when(_, v), y)
  g

def holds.mk(-m: Maybe<&2, Cd.Val>, -ys: Cd.Val, -y: Cd.Val, h: R.Is(m, y), l: W.Le(Sp.Cell.words(D.Held.size(ys)), W.own(y))) -> R.Is(D.Holds.den(m, ys), y):
  %Equal.sym(Maybe<&2, Cd.Val>, m, Some{y}, h) : R.Is(D.Holds.den(_, ys), y)
  when.mk(Nat.is_le(Sp.Cell.words(D.Held.size(ys)), W.own(y)), u => Some{y}, y, l, {==})

# the table of a template fits the values that its block captured
def tab.fits(t: Dr.Tab, +hole: Bool, -kd: List<&2, Cd.Def>, +us: Fl.Val, -ys: Cd.Val, -p: D.Rho(), h: P.TabIs(t, hole, kd, us, ys, p)) -> R.True(D.Tab.fits(hole, t, P.Gets(hole, us))):
  match t:
    case Dr.Tab{+es, +m, +n}:
      ((_, (_, (e, _))), (a, (b, c))) = h
      K.and.i(Bool.or(Bool.not(hole), D.Ents.hole(D.Ix.list(es, m))), Bool.and(D.Ents.are_right(es, m, n), Bool.and(Nat.is_eq(n, Fl.Val.length(P.Gets(hole, us))), D.Ents.fit(D.Ix.list(es, m), P.Gets(hole, us)))), b,
        K.and.i(D.Ents.are_right(es, m, n), Bool.and(Nat.is_eq(n, Fl.Val.length(P.Gets(hole, us))), D.Ents.fit(D.Ix.list(es, m), P.Gets(hole, us))), a,
          K.and.i(Nat.is_eq(n, Fl.Val.length(P.Gets(hole, us))), D.Ents.fit(D.Ix.list(es, m), P.Gets(hole, us)), (%e : R.True(Nat.is_eq(n, _)); P.nat.same(n)), c)))

def tab.eval(t: Dr.Tab, -hole: Bool, -kd: List<&2, Cd.Def>, -us: Fl.Val, -ys: Cd.Val, -p: D.Rho(), h: P.TabIs(t, hole, kd, us, ys, p)) -> {p == D.Tab.eval(kd, t, P.Stand(hole, ys)) : D.Rho()}:
  match t:
    case Dr.Tab{es, m, n}:
      ((e, _), _) = h
      e

# Functions and thunks
# --------------------

# the function v: its block has the body b, whose names stand for p
def fun.den(+d: Bool, +b: Dr.Body, +t: Dr.Tab, -sl: Bool, -kd: List<&2, Cd.Def>, +us: Fl.Val, +ys: Cd.Val, -p: D.Rho(), -v: Cd.Val, c: R.True(Ks.Val.are_terms(ys)), k: R.True(D.Body.takes(b, d)), +h: P.TabIs(t, True{}, kd, us, ys, p),
  g: R.Is(D.Fun.den.body(b, kd, p, d), v), l: W.Le(Sp.Cell.words(D.Held.size(ys)), W.own(v))) -> R.Is(R.Clo.den(Dr.Tpl{Fl.Way.fun{d}, b, t, sl}, kd, us, ys), v):
  when.mk(Bool.and(D.Vals.fit(D.Fit.terms{}, ys), Bool.and(D.Body.takes(b, d), D.Tab.fits(True{}, t, Fl.Val.con{Fl.Val.nil{}, us}))), u => D.Holds.den(D.Fun.den.body(b, kd, D.Tab.eval(kd, t, Con{None{}, D.Rho.of(ys)}), d), ys), v,
    K.and.i(D.Vals.fit(D.Fit.terms{}, ys), Bool.and(D.Body.takes(b, d), D.Tab.fits(True{}, t, Fl.Val.con{Fl.Val.nil{}, us})), c,
      K.and.i(D.Body.takes(b, d), D.Tab.fits(True{}, t, Fl.Val.con{Fl.Val.nil{}, us}), k, tab.fits(t, True{}, kd, us, ys, p, h))),
    (%tab.eval(t, True{}, kd, us, ys, p, h) : R.Is(D.Holds.den(D.Fun.den.body(b, kd, _, d), ys), v); holds.mk(D.Fun.den.body(b, kd, p, d), ys, v, g, l)))

def exp.den(+b: Dr.Body, +t: Dr.Tab, -sl: Bool, -kd: List<&2, Cd.Def>, +us: Fl.Val, +ys: Cd.Val, -p: D.Rho(), -v: Cd.Val, c: R.True(Ks.Val.are_terms(ys)), +h: P.TabIs(t, False{}, kd, us, ys, p), g: R.Is(D.Exp.den.body(b, kd, p), v),
  l: W.Le(Sp.Cell.words(D.Held.size(ys)), W.own(v))) -> R.Is(R.Clo.den(Dr.Tpl{Fl.Way.exp{}, b, t, sl}, kd, us, ys), v):
  when.mk(Bool.and(D.Vals.fit(D.Fit.terms{}, ys), D.Tab.fits(False{}, t, us)), u => D.Holds.den(D.Exp.den.body(b, kd, D.Tab.eval(kd, t, D.Rho.of(ys))), ys), v,
    K.and.i(D.Vals.fit(D.Fit.terms{}, ys), D.Tab.fits(False{}, t, us), c, tab.fits(t, False{}, kd, us, ys, p, h)),
    (%tab.eval(t, False{}, kd, us, ys, p, h) : R.Is(D.Holds.den(D.Exp.den.body(b, kd, _), ys), v); holds.mk(D.Exp.den.body(b, kd, p), ys, v, g, l)))

# the words of the captured values, when the visit started with none
def cell.of(+n: Nat, +a: Nat, +b: Nat, h: W.Le(n, Nat.add(a, 0n)), g: W.Le(Sp.Cell.words(a), b)) -> W.Le(Sp.Cell.words(n), b):
  W.le.trans(Sp.Cell.words(n), Sp.Cell.words(a), b, W.cell.mono(n, a, W.le.to(n, Nat.add(a, 0n), a, h, Kt.add.zero(a))), g)

def fun.made(a: Dr.AbsSyms, +d: Bool, +f: Cd.Code, +x: R.Cx, -env: Fl.Val, -r: D.Rho(), -q: Maybe<&2, D.Rho()>, +xs: Cd.Val, h: A.SymsOut(a, x, env, r, True{}, q, xs, Nat.add(W.cost(xs), 0n))) -> T.Made.closes(Dr.Fun.made(a, d, f), x, env, r, Cd.Val.fun{d, f, xs}):
  match a:
    case Dr.AbsSyms{+vs, Dr.Abs{_, _, +t, None{}, True{}}}:
      (+us, (+ys, ((e, (c, l)), (+p, (_, (k, (_, g))))))) = h
      (us, (ys, (e, fun.den(d, Dr.Body.fun{f, vs}, t, False{}, R.Cx.defs(x), us, ys, p, Cd.Val.fun{d, f, xs}, c, {==}, k, S.map.mk(D.Syms.den(R.Cx.defs(x), p, vs), z => Cd.Val.fun{d, f, z}, xs, g),
        cell.of(D.Held.size(ys), W.cost(xs), W.own(Cd.Val.fun{d, f, xs}), l, W.le.refl(Sp.Cell.words(W.cost(xs))))))))
    case Dr.AbsSyms{_, Dr.Abs{_, _, _, Some{i}, True{}}}:
      (_, (_, (_, g))) = h
      g
    case Dr.AbsSyms{_, Dr.Abs{_, _, _, None{}, False{}}}:
      Unit{}
    case Dr.AbsSyms{_, Dr.Abs{_, _, _, Some{_}, False{}}}:
      Unit{}

# n: how deep the visit may go. The number itself is large, so the proof is about any one
def fun.any(~limits: Cfg.Limits, +n: Nat, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +d: Bool, +f: Cd.Code, +vs: List<&2, Dr.Sym>, +xs: Cd.Val, e: R.Is(D.Syms.den(R.Cx.defs(x), r, vs), xs)) ->
  T.Made.closes(Dr.Fun.made(Dr.Abs.syms(~limits, n, t, True{}, vs, Dr.Abs.hole()), d, f), x, env, r, Cd.Val.fun{d, f, xs}):
  fun.made(Dr.Abs.syms(~limits, n, t, True{}, vs, Dr.Abs.hole()), d, f, x, env, r, Some{Nil{}}, xs, S.syms.ok(~limits, n, t, True{}, vs, Dr.Abs.hole(), x, env, r, True{}, h, Some{Nil{}}, 0n, xs, e, start.hole(x, env, r)))

def T.fun.tpl(limits, t, x, env, r, h, d, f, vs, xs, e):
  fun.any(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, x, env, r, h, d, f, vs, xs, e)

def bool.same(d: Bool) -> R.True(Nt.Bool.is_eq(d, d)):
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def pap.made(a: Dr.AbsSyms, +k: List<&2, Word(8n)>, +d: Bool, +x: R.Cx, -env: Fl.Val, -r: D.Rho(), -q: Maybe<&2, D.Rho()>, +xs: Cd.Val, h: A.SymsOut(a, x, env, r, True{}, q, Cd.Val.con{xs, Cd.Val.nil{}}, Nat.add(W.one(xs), 0n))) ->
  T.Made.closes(Dr.Pap.made(a, k, d), x, env, r, Cd.Val.pap{k, d, xs}):
  match a:
    case Dr.AbsSyms{Con{+v, Nil{}}, Dr.Abs{_, _, +t, None{}, True{}}}:
      (+us, (+ys, ((e, (c, l)), (+p, (_, (j, (_, g))))))) = h
      (us, (ys, (e, fun.den(d, Dr.Body.pap{k, d, v}, t, False{}, R.Cx.defs(x), us, ys, p, Cd.Val.pap{k, d, xs}, c, bool.same(d), j,
        S.map.mk(D.Sym.den(R.Cx.defs(x), p, v), z => Cd.Val.pap{k, d, z}, xs, K.fst(R.Is(D.Sym.den(R.Cx.defs(x), p, v), xs), R.Is(Some{Cd.Val.nil{}}, Cd.Val.nil{}), S.cons.at(D.Sym.den(R.Cx.defs(x), p, v), Some{Cd.Val.nil{}}, xs, Cd.Val.nil{}, g))),
        cell.of(D.Held.size(ys), W.one(xs), W.own(Cd.Val.pap{k, d, xs}), l, W.pap.cell(k, d, xs))))))
    case Dr.AbsSyms{Con{_, Nil{}}, Dr.Abs{_, _, _, Some{i}, True{}}}:
      (_, (_, (_, g))) = h
      g
    case Dr.AbsSyms{Con{_, Nil{}}, Dr.Abs{_, _, _, None{}, False{}}}:
      Unit{}
    case Dr.AbsSyms{Con{_, Nil{}}, Dr.Abs{_, _, _, Some{_}, False{}}}:
      Unit{}
    case Dr.AbsSyms{Nil{}, _}:
      Unit{}
    case Dr.AbsSyms{Con{_, Con{_, _}}, _}:
      Unit{}

def pap.any(~limits: Cfg.Limits, +n: Nat, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +k: List<&2, Word(8n)>, +d: Bool, +p: Dr.Sym, +xs: Cd.Val, e: R.Is(D.Sym.den(R.Cx.defs(x), r, p), xs)) ->
  T.Made.closes(Dr.Pap.made(Dr.Abs.syms(~limits, n, t, True{}, [p], Dr.Abs.hole()), k, d), x, env, r, Cd.Val.pap{k, d, xs}):
  pap.made(Dr.Abs.syms(~limits, n, t, True{}, [p], Dr.Abs.hole()), k, d, x, env, r, Some{Nil{}}, xs, S.syms.ok(~limits, n, t, True{}, [p], Dr.Abs.hole(), x, env, r, True{}, h, Some{Nil{}}, 0n, Cd.Val.con{xs, Cd.Val.nil{}},
    Vk.con.mk(D.Sym.den(R.Cx.defs(x), r, p), Some{Cd.Val.nil{}}, xs, Cd.Val.nil{}, e, {==}), start.hole(x, env, r)))

def T.pap.tpl(limits, t, x, env, r, h, k, d, p, xs, e):
  pap.any(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, x, env, r, h, k, d, p, xs, e)

def exp.made(a: Dr.AbsSyms, +f: Cd.Code, +x: R.Cx, -env: Fl.Val, -r: D.Rho(), -q: Maybe<&2, D.Rho()>, +xs: Cd.Val, h: A.SymsOut(a, x, env, r, False{}, q, xs, Nat.add(W.cost(xs), 0n))) -> T.Made.closes(Dr.Exp.made(a, f), x, env, r, Cd.Val.exp{f, xs}):
  match a:
    case Dr.AbsSyms{+vs, Dr.Abs{_, +as, +t, None{}, True{}}}:
      (+us, (+ys, ((e, (c, l)), (+p, (_, (k, (_, g))))))) = h
      (us, (ys, (e, exp.den(Dr.Body.go{f, vs, Nil{}, List.length(&2, Fl.Atom, as)}, t, False{}, R.Cx.defs(x), us, ys, p, Cd.Val.exp{f, xs}, c, k, S.map.mk(D.Syms.den(R.Cx.defs(x), p, vs), z => Cd.Val.exp{f, z}, xs, g),
        cell.of(D.Held.size(ys), W.cost(xs), W.own(Cd.Val.exp{f, xs}), l, W.le.refl(Sp.Cell.words(W.cost(xs))))))))
    case Dr.AbsSyms{_, Dr.Abs{_, _, _, Some{i}, True{}}}:
      (_, (_, (_, g))) = h
      g
    case Dr.AbsSyms{_, Dr.Abs{_, _, _, None{}, False{}}}:
      Unit{}
    case Dr.AbsSyms{_, Dr.Abs{_, _, _, Some{_}, False{}}}:
      Unit{}

def exp.any(~limits: Cfg.Limits, +n: Nat, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +f: Cd.Code, +vs: List<&2, Dr.Sym>, +xs: Cd.Val, e: R.Is(D.Syms.den(R.Cx.defs(x), r, vs), xs)) ->
  T.Made.closes(Dr.Exp.made(Dr.Abs.syms(~limits, n, t, True{}, vs, Dr.Abs.start()), f), x, env, r, Cd.Val.exp{f, xs}):
  exp.made(Dr.Abs.syms(~limits, n, t, True{}, vs, Dr.Abs.start()), f, x, env, r, Some{Nil{}}, xs, S.syms.ok(~limits, n, t, True{}, vs, Dr.Abs.start(), x, env, r, False{}, h, Some{Nil{}}, 0n, xs, e, start.none(x, env, r)))

def T.exp.tpl(limits, t, x, env, r, h, f, vs, xs, e):
  exp.any(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, x, env, r, h, f, vs, xs, e)

# Frames
# ------

def frame.mk(-ok: Bool, -v: Unit -> Maybe<&2, List<&2, Cd.Frame>>, -hs: List<&2, Cd.Frame>, h: R.True(ok), g: L.FramesAre(v(Unit{}), hs)) -> L.FramesAre(D.Frame.when(ok, v), hs):
  %Equal.sym(Bool, ok, True{}, h) : L.FramesAre(D.Frame.when(_, v), hs)
  g

def holds.frames(-m: Maybe<&2, List<&2, Cd.Frame>>, -ys: Cd.Val, -kf: List<&2, Cd.Frame>, -hs: List<&2, Cd.Frame>, h: L.FramesAre(m, hs), l: W.Le(2n+Nat.add(D.Held.size(ys), Sp.Frames.words(kf)), Sp.Frames.words(hs))) -> L.FramesAre(D.Holds.frames(m, ys, kf), hs):
  %Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, m, Some{hs}, h) : L.FramesAre(D.Holds.frames(_, ys, kf), hs)
  frame.mk(Nat.is_le(2n+Nat.add(D.Held.size(ys), Sp.Frames.words(kf)), Sp.Frames.words(hs)), u => Some{hs}, hs, l, {==})

# the frames hs: their block has the frames fs, whose names stand for p
def frs.den(+fs: List<&2, Dr.Fr>, +t: Dr.Tab, -sl: Bool, -kd: List<&2, Cd.Def>, +us: Fl.Val, +ys: Cd.Val, -p: D.Rho(), -kf: List<&2, Cd.Frame>, -hs: List<&2, Cd.Frame>, c: R.True(Ks.Val.are_terms(ys)), +h: P.TabIs(t, True{}, kd, us, ys, p),
  g: L.FramesAre(D.Frs.den(kd, p, fs, kf), hs), l: W.Le(2n+Nat.add(D.Held.size(ys), Sp.Frames.words(kf)), Sp.Frames.words(hs))) ->
  L.FramesAre(D.Frame.den(Some{Dr.Tpl{Fl.Way.frame{}, Dr.Body.frs{fs}, t, sl}}, kd, D.Fit.terms{}, us, Some{ys}, Some{kf}), hs):
  frame.mk(Bool.and(D.Vals.fit(D.Fit.terms{}, ys), D.Tab.fits(True{}, t, Fl.Val.con{Fl.Val.nil{}, us})), u => D.Holds.frames(D.Frame.den.body(Dr.Body.frs{fs}, kd, D.Tab.eval(kd, t, Con{None{}, D.Rho.of(ys)}), kf), ys, kf), hs,
    K.and.i(D.Vals.fit(D.Fit.terms{}, ys), D.Tab.fits(True{}, t, Fl.Val.con{Fl.Val.nil{}, us}), c, tab.fits(t, True{}, kd, us, ys, p, h)),
    (%tab.eval(t, True{}, kd, us, ys, p, h) : L.FramesAre(D.Holds.frames(D.Frame.den.body(Dr.Body.frs{fs}, kd, _, kf), ys, kf), hs); holds.frames(D.Frs.den(kd, p, fs, kf), ys, kf, hs, g, l)))

def split.con(+f: Cd.Code, +vs: List<&2, Dr.Sym>, +mk: Dr.Mark, +top: List<&2, Dr.Fr>, +old: List<&2, Dr.Fr>, +kd: List<&2, Cd.Def>, +r: D.Rho(), -kf: List<&2, Cd.Frame>, -xs: Cd.Val, -zs: List<&2, Cd.Frame>, a: R.Is(D.Syms.den(kd, r, vs), xs),
  h: Sigma<&2, &2, List<&2, Cd.Frame>, js => R.P2(L.FramesAre(D.Frs.den(kd, r, old, kf), js), L.FramesAre(D.Frs.den(kd, r, top, js), zs))>) ->
  Sigma<&2, &2, List<&2, Cd.Frame>, js => R.P2(L.FramesAre(D.Frs.den(kd, r, old, kf), js), L.FramesAre(D.Frs.den(kd, r, Con{Dr.Fr{f, vs, mk}, top}, js), Con{Cd.Frame{f, xs}, zs}))>:
  (+js, (b, c)) = h
  (js, (b, F.cons.mk(f, D.Syms.den(kd, r, vs), D.Frs.den(kd, r, top, js), xs, zs, a, c)))

# the frames fs, taken apart after the first k ones
def frs.split(fs: List<&2, Dr.Fr>, k: Nat, +kd: List<&2, Cd.Def>, +r: D.Rho(), +kf: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, d: L.FramesAre(D.Frs.den(kd, r, fs, kf), hs)) ->
  Sigma<&2, &2, List<&2, Cd.Frame>, js => R.P2(L.FramesAre(D.Frs.den(kd, r, List.drop(&2, Dr.Fr, fs, k), kf), js), L.FramesAre(D.Frs.den(kd, r, List.take(&2, Dr.Fr, fs, k), js), hs))>:
  match fs k:
    case Nil{} _:
      (hs, (d, {==}))
    case Con{_, _} 0n:
      (hs, (d, {==}))
    case Con{Dr.Fr{+f, +vs, +mk}, +rest} 1n+(+j):
      F.cons.use(f, D.Syms.den(kd, r, vs), D.Frs.den(kd, r, rest, kf), z => Sigma<&2, &2, List<&2, Cd.Frame>, js => R.P2(L.FramesAre(D.Frs.den(kd, r, List.drop(&2, Dr.Fr, rest, j), kf), js), L.FramesAre(D.Frs.den(kd, r, Con{Dr.Fr{f, vs, mk}, List.take(&2, Dr.Fr, rest, j)}, js), z))>, hs, d,
        xs => zs => a => b => split.con(f, vs, mk, List.take(&2, Dr.Fr, rest, j), List.drop(&2, Dr.Fr, rest, j), kd, r, kf, xs, zs, a, frs.split(rest, j, kd, r, kf, zs, b)))
