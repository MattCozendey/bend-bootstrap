# Drive: a jump to a code with its environment, for some frames
# =============================================================
#
# The optimizer visits the environment first, then the frames. So the values of the
# environment are the first ones that the block captures, and they are among those that K
# held (T.Made.kept): the block starts with no more words than K has there.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_fuel.bend as Fu
import ./tab_kit.bend as K
import ./tab_less.bend as L
import ./tab_names.bend as N
import ./tab_nat.bend as W
import ./tab_tpl.bend as P
import ./tab_abs.bend as A
import ./tab_syms.bend as S
import ./tab_frs.bend as F
import ./tab_made.bend as M
import ./tab_known.bend as Kn
import ./tab_first.bend as Fi
import ./tab_grew.bend as G
import ./tab_within.bend as Wi
import ../../../Shared/proofs/split.bend as By

# The first values
# ----------------

# the first of the values that a block captured for its environment, and the end of the n
# first ones. hole: the block gets a value before them
def Lo(hole: Bool) -> Nat:
  match hole:
    case True{}:
      1n
    case False{}:
      0n

def Hi(hole: Bool, n: Nat) -> Nat:
  match hole:
    case True{}:
      1n+n
    case False{}:
      n

def are.length(as: List<&2, Fl.Atom>, -E: D.Env, +env: Fl.Val, -us: Fl.Val, +ys: Cd.Val, +E2: D.Env, h: {Fl.Atom.vals(env, as) == Some{us} : Maybe<&2, Fl.Val>}, d: R.Is(D.Val.den(E2, us), ys)) -> {D.Rho.length(D.Rho.of(ys)) == List.length(&2, Fl.Atom, as) : Nat}:
  match as:
    case Nil{}:
      %K.some.inj(Cd.Val, Cd.Val.nil{}, ys, (%Equal.sym(Fl.Val, Fl.Val.nil{}, us, K.some.inj(Fl.Val, Fl.Val.nil{}, us, h)) : R.Is(D.Val.den(E2, _), ys); d)) : {D.Rho.length(D.Rho.of(_)) == 0n : Nat}
      {==}
    case Con{+a, +rest}:
      {P.cons.use(Fl.Atom.val(env, a), Fl.Atom.vals(env, rest), us0 => R.Is(D.Val.den(E2, us0), ys) -> {D.Rho.length(D.Rho.of(ys)) == 1n+List.length(&2, Fl.Atom, rest) : Nat}, us, h,
        u => us1 => i => j => d2 => N.cons.use(D.Val.den(E2, u), D.Val.den(E2, us1), z => {D.Rho.length(D.Rho.of(z)) == 1n+List.length(&2, Fl.Atom, rest) : Nat}, ys, d2,
          y => ys1 => k => l => Equal.cong(Nat, Nat, n => 1n+n, D.Rho.length(D.Rho.of(ys1)), List.length(&2, Fl.Atom, rest), are.length(rest, E, env, us1, ys1, E2, j, l)))) : R.Is(D.Val.den(E2, us), ys) -> {D.Rho.length(D.Rho.of(ys)) == 1n+List.length(&2, Fl.Atom, rest) : Nat}}(d)

# the words of the values that b captured
def held(b: Dr.Abs, +x: R.Cx, +env: Fl.Val) -> Nat:
  Wi.size(G.atoms(b), R.Cx.env(x), env)

# what is known of the first values of a block: their names have few words, and there are
# as many as the block captured so far
def Firsts(-b: Dr.Abs, -hole: Bool, -x: R.Cx, -env: Fl.Val, -p: D.Rho()) -> Data:
  R.P2(Fi.Few(R.Cx.defs(x), p, G.Names(Dr.Abs.tab(b), Lo(hole), Hi(hole, Dr.Abs.count(b))), held(b, x, env)), W.Le(Hi(hole, Dr.Abs.count(b)), G.vals(b)))

def size.held(+as: List<&2, Fl.Atom>, +x: R.Cx, +env: Fl.Val, -us: Fl.Val, +ys: Cd.Val, h: R.Atoms.are(R.Cx.env(x), env, List.reverse(&2, Fl.Atom, as), us, ys)) -> {D.Held.size(ys) == Wi.size(as, R.Cx.env(x), env) : Nat}:
  (e, d) = h
  Equal.trans(Nat, D.Held.size(ys), Wi.size(List.reverse(&2, Fl.Atom, as), R.Cx.env(x), env), Wi.size(as, R.Cx.env(x), env), Wi.size.are(List.reverse(&2, Fl.Atom, as), R.Cx.env(x), env, us, ys, e, d), Wi.size.rev(as, R.Cx.env(x), env))

# in the names p of a table that is right
def firsts.of(hole: Bool, +es: Dr.Ix, +m: Nat, +n: Nat, +k: Nat, +w: Nat, +kd: List<&2, Cd.Def>, +us: Fl.Val, +ys: Cd.Val, -p: D.Rho(), h: P.TabIs(Dr.Tab{es, m, n}, hole, kd, us, ys, p), +e: {D.Rho.length(D.Rho.of(ys)) == k : Nat}, l: W.Le(W.cost(ys), w)) ->
  R.P2(Fi.Few(kd, p, Dr.Ents.first(es, m, Lo(hole), Hi(hole, k)), w), W.Le(Hi(hole, k), n)):
  match hole:
    case True{}:
      ((e1, (_, (_, e5))), (a, _)) = h
      +e4 = {e5 : {n == 1n+D.Rho.length(D.Rho.of(ys)) : Nat}}
      ((%Equal.sym(D.Rho(), p, D.Ents.eval(kd, D.Ix.list(es, m), Con{None{}, D.Rho.of(ys)}), e1) : Fi.Few(kd, _, Dr.Ents.first(es, m, 1n, 1n+k), w);
          Fi.few.more(kd, D.Ents.eval(kd, D.Ix.list(es, m), Con{None{}, D.Rho.of(ys)}), D.Ents.eval(kd, D.Ix.list(es, m), Con{None{}, D.Rho.of(ys)}), L.less.refl(D.Ents.eval(kd, D.Ix.list(es, m), Con{None{}, D.Rho.of(ys)})), Dr.Ents.first(es, m, 1n, 1n+k), W.cost(ys), w, l,
            Fi.first.up(es, m, n, 1n+k, kd, None{}, ys, a, e4))),
        W.le.eq(1n+k, n, Equal.trans(Nat, 1n+k, 1n+D.Rho.length(D.Rho.of(ys)), n, Equal.cong(Nat, Nat, i => 1n+i, k, D.Rho.length(D.Rho.of(ys)), Equal.sym(Nat, D.Rho.length(D.Rho.of(ys)), k, e)), Equal.sym(Nat, n, 1n+D.Rho.length(D.Rho.of(ys)), e4))))
    case False{}:
      ((e1, (_, (_, e5))), (a, _)) = h
      +e4 = {e5 : {n == D.Rho.length(D.Rho.of(ys)) : Nat}}
      ((%Equal.sym(D.Rho(), p, D.Ents.eval(kd, D.Ix.list(es, m), D.Rho.of(ys)), e1) : Fi.Few(kd, _, Dr.Ents.first(es, m, 0n, k), w);
          Fi.few.more(kd, D.Ents.eval(kd, D.Ix.list(es, m), D.Rho.of(ys)), D.Ents.eval(kd, D.Ix.list(es, m), D.Rho.of(ys)), L.less.refl(D.Ents.eval(kd, D.Ix.list(es, m), D.Rho.of(ys))), Dr.Ents.first(es, m, 0n, k), W.cost(ys), w, l, Fi.first.zero(es, m, n, k, kd, ys, a, e4))),
        W.le.eq(k, n, Equal.trans(Nat, k, D.Rho.length(D.Rho.of(ys)), n, Equal.sym(Nat, D.Rho.length(D.Rho.of(ys)), k, e), Equal.sym(Nat, n, D.Rho.length(D.Rho.of(ys)), e4))))

# the state b, with what is known of its first values, and no more words than they have
def first.out(b: Dr.Abs, -G0: D.Rho() -> Data, +x: R.Cx, +env: Fl.Val, -r: D.Rho(), +hole: Bool, -q: Maybe<&2, D.Rho()>, -w: Nat, h: A.Out(b, G0, x, env, r, hole, q, w)) -> A.Out(b, p => R.P2(G0(p), Firsts(b, hole, x, env, p)), x, env, r, hole, q, held(b, x, env)):
  match b:
    case Dr.Abs{_, +as, Dr.Tab{+es, +m, +n}, None{}, True{}}:
      (+us, (+ys, ((+a, (c, _)), (p, (l, (+t, (s, g))))))) = h
      +z = {size.held(as, x, env, us, ys, a) : {D.Held.size(ys) == Wi.size(as, R.Cx.env(x), env) : Nat}}
      (us, (ys, ((a, (c, W.le.eq(D.Held.size(ys), Wi.size(as, R.Cx.env(x), env), z))), (p, (l, (t, (s, (g, firsts.of(hole, es, m, n, List.length(&2, Fl.Atom, as), Wi.size(as, R.Cx.env(x), env), R.Cx.defs(x), us, ys, p, t, {\{Tuple: e => d => Equal.trans(Nat, D.Rho.length(D.Rho.of(ys)), List.length(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as)), List.length(&2, Fl.Atom, as), are.length(List.reverse(&2, Fl.Atom, as), R.Cx.env(x), env, us, ys, R.Cx.env(x), e, d), Equal.trans(Nat, List.length(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as)), Nat.add(List.length(&2, Fl.Atom, as), 0n), List.length(&2, Fl.Atom, as), Wi.rev.length(as, Nil{}), W.add.zero(List.length(&2, Fl.Atom, as)))); \{}} : @h2: R.Atoms.are(R.Cx.env(x), env, List.reverse(&2, Fl.Atom, as), us, ys) -> {D.Rho.length(D.Rho.of(ys)) == List.length(&2, Fl.Atom, as) : Nat}}(a),
        W.le.to(W.cost(ys), D.Held.size(ys), Wi.size(as, R.Cx.env(x), env), Kn.cost.size(ys), z))))))))))
    case Dr.Abs{_, +as, _, Some{_}, True{}}:
      (us, (+ys, ((+a, (c, _)), g))) = h
      (us, (ys, ((a, (c, W.le.eq(D.Held.size(ys), Wi.size(as, R.Cx.env(x), env), size.held(as, x, env, us, ys, a)))), g)))
    case Dr.Abs{_, +as, _, _, False{}}:
      (us, (+ys, ((+a, (c, _)), g))) = h
      (us, (ys, ((a, (c, W.le.eq(D.Held.size(ys), Wi.size(as, R.Cx.env(x), env), size.held(as, x, env, us, ys, a)))), g)))

# What the block gets
# -------------------

# the values of T.First.of in K
def Start(hole: Bool, ys: Cd.Val) -> Cd.Val:
  match hole:
    case True{}:
      Cd.Val.con{Cd.Val.rfl{}, ys}
    case False{}:
      ys

# All steps
# ---------

def count.of(b: Dr.Abs) -> {Dr.Abs.count(b) == List.length(&2, Fl.Atom, G.atoms(b)) : Nat}:
  match b:
    case Dr.Abs{_, _, _, _, _}:
      {==}

# what is known of the environment e and of the frames fs of a template, whose values up to
# the end of the environment are those of b
def Whole(-b: Dr.Abs, -hole: Bool, -x: R.Cx, -env: Fl.Val, -gs: List<&2, Cd.Frame>, -hs: List<&2, Cd.Frame>, -xs: Cd.Val, -e: List<&2, Dr.Sym>, -fs: List<&2, Dr.Fr>, -p: D.Rho()) -> Data:
  R.P3(R.Is(D.Syms.den(R.Cx.defs(x), p, e), xs), L.FramesAre(D.Frs.den(R.Cx.defs(x), p, fs, gs), hs), Firsts(b, hole, x, env, p))

def WholeOut(a: Dr.AbsFrs, -b: Dr.Abs, -hole: Bool, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -q: Maybe<&2, D.Rho()>, -gs: List<&2, Cd.Frame>, -hs: List<&2, Cd.Frame>, -xs: Cd.Val, -e: List<&2, Dr.Sym>, -w: Nat) -> Data:
  match a:
    case Dr.AbsFrs{fs, c}:
      A.Out(c, p => Whole(b, hole, x, env, gs, hs, xs, e, fs, p), x, env, r, hole, q, w)

# the words of the first values, which are among those that K held
def first.le(+k: List<&2, Fl.Atom>, +as: List<&2, Fl.Atom>, +bs: List<&2, Fl.Atom>, +cs: List<&2, Fl.Atom>, +n: Nat, +E: D.Env, +env: Fl.Val, +y0: Cd.Val, e: {as == List.append(&2, Fl.Atom, bs, cs) : List<&2, Fl.Atom>}, en: {n == List.length(&2, Fl.Atom, cs) : Nat},
  h: R.True(Dr.Atoms.within(List.take(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as), n), k)), l: W.Le(Wi.size(k, E, env), W.cost(y0))) -> W.Le(Wi.size(cs, E, env), W.cost(y0)):
  W.le.from(Wi.size(cs, E, env), Wi.size(List.take(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as), n), E, env), W.cost(y0),
    Equal.sym(Nat, Wi.size(List.take(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as), n), E, env), Wi.size(cs, E, env),
      (%Equal.sym(List<&2, Fl.Atom>, as, List.append(&2, Fl.Atom, bs, cs), e) : {Wi.size(List.take(&2, Fl.Atom, List.reverse(&2, Fl.Atom, _), n), E, env) == Wi.size(cs, E, env) : Nat};
        (%Equal.sym(Nat, n, List.length(&2, Fl.Atom, cs), en) : {Wi.size(List.take(&2, Fl.Atom, List.reverse(&2, Fl.Atom, List.append(&2, Fl.Atom, bs, cs)), _), E, env) == Wi.size(cs, E, env) : Nat}; Wi.first.size(bs, cs, E, env)))),
    W.le.trans(Wi.size(List.take(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as), n), E, env), Wi.size(k, E, env), W.cost(y0), Wi.within.size(List.take(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as), n), k, E, env, h), l))

def go.made(a: Dr.AbsFrs, +b: Dr.Abs, +w: Fl.Way, +c: Cd.Code, +e: List<&2, Dr.Sym>, +sl: Bool, +t0: Dr.Tab, +e0: List<&2, Dr.Sym>, +x: R.Cx, +env: Fl.Val, -r: D.Rho(), -q: Maybe<&2, D.Rho()>, +gs: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, +xs: Cd.Val, +y0: Cd.Val, +fc: Nat,
  h: WholeOut(a, b, T.Way.is_first(w), x, env, r, q, gs, hs, xs, e, Nat.add(fc, held(b, x, env))),
  g: W.Le(Hi(T.Way.is_first(w), Dr.Abs.count(b)), G.vals(b)) -> G.Frs(a, b, Lo(T.Way.is_first(w)), Hi(T.Way.is_first(w), Dr.Abs.count(b))),
  +l0: W.Le(Wi.size(Dr.Env.atoms(t0, e0), R.Cx.env(x), env), W.cost(y0)), l3: W.Le(Nat.add(fc, Sp.Frames.words(gs)), Sp.Frames.words(hs))) ->
  T.Made.jumps(T.Made.kept(Dr.Go.made(a, w, c, e, Dr.Abs.count(b), sl), t0, e0), T.Way.is_first(w), x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, R.Gives(y0, hs)):
  match a:
    case Dr.AbsFrs{+fs, Dr.Abs{+sn, +as, +t, None{}, True{}}}:
      (+us, (+ys, ((ha, (+ht, l2)), (+p, (_, (+k, (_, (de, (df, (fw, lv)))))))))) = h
      %Equal.sym(Dr.Made, Dr.Go.made(a, w, c, e, Dr.Abs.count(b), sl), Dr.Made.ok{Dr.Tpl{w, Dr.Body.go{c, e, fs, Dr.Abs.count(b)}, t, sl}, List.reverse(&2, Fl.Atom, as)}, {==}) : T.Made.jumps(T.Made.kept(_, t0, e0), T.Way.is_first(w), x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, R.Gives(y0, hs))
      {\{Tuple: \{Tuple: +bs => +ea => \{Tuple: _ => en => (%Equal.sym(Dr.Made, T.Made.kept(Dr.Made.ok{Dr.Tpl{w, Dr.Body.go{c, e, fs, Dr.Abs.count(b)}, t, sl}, List.reverse(&2, Fl.Atom, as)}, t0, e0), T.Kept.if(Dr.Atoms.within(Dr.Tpl.env(Dr.Tpl{w, Dr.Body.go{c, e, fs, Dr.Abs.count(b)}, t, sl}, List.reverse(&2, Fl.Atom, as)), Dr.Env.atoms(t0, e0)), Dr.Made.ok{Dr.Tpl{w, Dr.Body.go{c, e, fs, Dr.Abs.count(b)}, t, sl}, List.reverse(&2, Fl.Atom, as)}), Fu.kept.is(Dr.Tpl{w, Dr.Body.go{c, e, fs, Dr.Abs.count(b)}, t, sl}, List.reverse(&2, Fl.Atom, as), t0, e0)) : T.Made.jumps(_, T.Way.is_first(w), x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, R.Gives(y0, hs)); %Equal.sym(List<&2, Fl.Atom>, Dr.Tpl.env(Dr.Tpl{w, Dr.Body.go{c, e, fs, Dr.Abs.count(b)}, t, sl}, List.reverse(&2, Fl.Atom, as)), List.take(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as), Dr.Abs.count(b)), {==}) : T.Made.jumps(T.Kept.if(Dr.Atoms.within(_, Dr.Env.atoms(t0, e0)), Dr.Made.ok{Dr.Tpl{w, Dr.Body.go{c, e, fs, Dr.Abs.count(b)}, t, sl}, List.reverse(&2, Fl.Atom, as)}), T.Way.is_first(w), x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, R.Gives(y0, hs)); By.bool(Dr.Atoms.within(List.take(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as), Dr.Abs.count(b)), Dr.Env.atoms(t0, e0)), ok => @f: (R.True(ok) -> T.Made.jumps(Dr.Made.ok{Dr.Tpl{w, Dr.Body.go{c, e, fs, Dr.Abs.count(b)}, t, sl}, List.reverse(&2, Fl.Atom, as)}, T.Way.is_first(w), x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, R.Gives(y0, hs))) -> T.Made.jumps(T.Kept.if(ok, Dr.Made.ok{Dr.Tpl{w, Dr.Body.go{c, e, fs, Dr.Abs.count(b)}, t, sl}, List.reverse(&2, Fl.Atom, as)}), T.Way.is_first(w), x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, R.Gives(y0, hs)), f => f({==}), f => Unit{})(+m => {\{Tuple: e1 => +e2 => (+hole = T.Way.is_first(w); +kd = R.Cx.defs(x); +q2 = D.Tab.eval(R.Cx.defs(x), t, D.Rho.of(Start(T.Way.is_first(w), ys))); +l = {By.bool(hole, hole5 => @h3: P.TabIs(t, hole5, kd, us, ys, p) -> L.Less(p, D.Tab.eval(kd, t, D.Rho.of(Start(hole5, ys)))), h3 => (%Equal.sym(D.Rho(), p, D.Tab.eval(kd, t, Con{None{}, D.Rho.of(ys)}), M.tab.eval(t, True{}, kd, us, ys, p, h3)) : L.Less(_, D.Tab.eval(kd, t, Con{Some{Cd.Val.rfl{}}, D.Rho.of(ys)})); Kn.known.less(t, kd, Cd.Val.rfl{}, ys)), h3 => (%Equal.sym(D.Rho(), p, D.Tab.eval(kd, t, D.Rho.of(ys)), M.tab.eval(t, False{}, kd, us, ys, p, h3)) : L.Less(_, D.Tab.eval(kd, t, D.Rho.of(ys))); L.less.refl(D.Tab.eval(kd, t, D.Rho.of(ys)))))(k) : L.Less(p, D.Tab.eval(R.Cx.defs(x), t, D.Rho.of(Start(T.Way.is_first(w), ys))))}; +d3 = {By.bool(hole, hole2 => R.Is(D.Val.den(R.Cx.env(x), T.First.of(hole2, us)), Start(hole2, ys)), (%Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(R.Cx.env(x), us), Some{ys}, e2) : R.Is(Cd.Atom.vals.con(Some{Cd.Val.rfl{}}, _), Cd.Val.con{Cd.Val.rfl{}, ys}); {==}), e2) : R.Is(D.Val.den(R.Cx.env(x), T.First.of(T.Way.is_first(w), us)), Start(T.Way.is_first(w), ys))}; +j = {L.frs(kd, p, q2, l, fs, gs, hs, df) : L.FramesAre(D.Frs.den(R.Cx.defs(x), D.Tab.eval(R.Cx.defs(x), t, D.Rho.of(Start(T.Way.is_first(w), ys))), fs, gs), hs)}; (us, (e1, (Kn.pos.mk(D.Fit.terms{}, w, Dr.Body.go{c, e, fs, Dr.Abs.count(b)}, t, sl, R.Cx.env(x), T.First.of(hole, us), Start(hole, ys), gs, Cd.Step.next{Cd.State{c, xs, hs}}, d3, By.bool(hole, hole3 => R.True(Ks.Val.are_terms(Start(hole3, ys))), ht, ht), By.bool(hole, hole4 => @h2: P.TabIs(t, hole4, kd, us, ys, p) -> R.True(D.Tab.fits(False{}, t, T.First.of(hole4, us))), h2 => Kn.fits.fill(t, Fl.Val.rfl{}, us, M.tab.fits(t, True{}, kd, us, ys, p, h2)), h2 => M.tab.fits(t, False{}, kd, us, ys, p, h2))(k), (%Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, D.Frs.den(kd, q2, fs, gs), Some{hs}, j) : L.StepIs(D.Frames.then(_, js => D.Step.map(D.Syms.den(kd, q2, e), z => Cd.Step.next{Cd.State{c, z, js}})), Cd.Step.next{Cd.State{c, xs, hs}}); %Equal.sym(Maybe<&2, Cd.Val>, D.Syms.den(kd, q2, e), Some{xs}, L.syms(kd, p, q2, l, e, xs, de)) : L.StepIs(D.Step.map(_, z => Cd.Step.next{Cd.State{c, z, hs}}), Cd.Step.next{Cd.State{c, xs, hs}}); {==})), Kn.fits.mk(w, Dr.Body.go{c, e, fs, Dr.Abs.count(b)}, t, sl, R.Cx.env(x), T.First.of(hole, us), Start(hole, ys), gs, R.Gives(y0, hs), d3, {\{Tuple: +zs => \{Tuple: d2 => m2 => (%Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, D.Frs.den(kd, q2, fs, gs), Some{hs}, j) : W.Le(Nat.add(D.Maybe.words(D.Syms.den(kd, q2, Dr.Tab.first(t, w, Dr.Abs.count(b))), True{}), D.Frames.words(_)), R.Gives(y0, hs)); %Equal.sym(Maybe<&2, Cd.Val>, D.Syms.den(kd, q2, Dr.Tab.first(t, w, Dr.Abs.count(b))), Some{zs}, d2) : W.Le(Nat.add(D.Maybe.words(_, True{}), Sp.Frames.words(hs)), R.Gives(y0, hs)); W.le.add(W.cost(zs), W.cost(y0), Sp.Frames.words(hs), Sp.Frames.words(hs), W.le.trans(W.cost(zs), held(b, x, env), W.cost(y0), m2, first.le(Dr.Env.atoms(t0, e0), as, bs, G.atoms(b), Dr.Abs.count(b), R.Cx.env(x), env, y0, ea, count.of(b), m, l0)), W.le.refl(Sp.Frames.words(hs)))); \{}}; \{}} : @g2: Fi.Few(kd, q2, Dr.Tab.first(t, w, Dr.Abs.count(b)), held(b, x, env)) -> W.Le(Nat.add(D.Maybe.words(D.Syms.den(kd, q2, Dr.Tab.first(t, w, Dr.Abs.count(b))), True{}), D.Frames.words(D.Frs.den(kd, q2, fs, gs))), R.Gives(y0, hs))}((%Equal.sym(List<&2, Dr.Sym>, Dr.Tab.first(t, w, Dr.Abs.count(b)), G.Names(t, Lo(hole), Hi(hole, Dr.Abs.count(b))), {\{Fl.Way.frame: \{Dr.Tab: _ => _ => _ => {==}; \{}}; \{Fl.Way.run: \{Dr.Tab: _ => _ => _ => {==}; \{}}; \{Fl.Way.exp: \{Dr.Tab: _ => _ => _ => {==}; \{}}; \{Fl.Way.fun: _ => \{Dr.Tab: _ => _ => _ => {==}; \{}}; \{}}}}} : @w2: Fl.Way -> @t2: Dr.Tab -> {Dr.Tab.first(t2, w2, Dr.Abs.count(b)) == G.Names(t2, Lo(T.Way.is_first(w2)), Hi(T.Way.is_first(w2), Dr.Abs.count(b))) : List<&2, Dr.Sym>}}(w, t)) : Fi.Few(kd, q2, _, held(b, x, env)); Fi.few.more(kd, p, q2, l, G.Names(t, Lo(hole), Hi(hole, Dr.Abs.count(b))), held(b, x, env), held(b, x, env), W.le.refl(held(b, x, env)), (%Equal.sym(List<&2, Dr.Sym>, G.Names(t, Lo(T.Way.is_first(w)), Hi(T.Way.is_first(w), Dr.Abs.count(b))), G.Names(Dr.Abs.tab(b), Lo(T.Way.is_first(w)), Hi(T.Way.is_first(w), Dr.Abs.count(b))), en) : Fi.Few(R.Cx.defs(x), p, _, held(b, x, env)); fw)))), W.le.trans(Nat.add(W.cost(Start(hole, ys)), Sp.Frames.words(gs)), 1n+Nat.add(Nat.add(fc, W.cost(y0)), Sp.Frames.words(gs)), 1n+Nat.add(W.cost(y0), Sp.Frames.words(hs)), W.le.add(W.cost(Start(hole, ys)), 1n+Nat.add(fc, W.cost(y0)), Sp.Frames.words(gs), Sp.Frames.words(gs), W.le.trans(W.cost(Start(hole, ys)), 1n+W.cost(ys), 1n+Nat.add(fc, W.cost(y0)), By.bool(hole, hole22 => W.Le(W.cost(Start(hole22, ys)), 1n+W.cost(ys)), W.le.refl(1n+W.cost(ys)), W.le.s(W.cost(ys), W.cost(ys), W.le.refl(W.cost(ys)))), W.le.trans(W.cost(ys), D.Held.size(ys), Nat.add(fc, W.cost(y0)), Kn.cost.size(ys), W.le.trans(D.Held.size(ys), Nat.add(fc, held(b, x, env)), Nat.add(fc, W.cost(y0)), l2, W.le.add(fc, fc, held(b, x, env), W.cost(y0), W.le.refl(fc), first.le(Dr.Env.atoms(t0, e0), as, bs, G.atoms(b), Dr.Abs.count(b), R.Cx.env(x), env, y0, ea, count.of(b), m, l0))))), W.le.refl(Sp.Frames.words(gs))), W.le.from(Nat.add(Nat.add(fc, W.cost(y0)), Sp.Frames.words(gs)), Nat.add(W.cost(y0), Nat.add(fc, Sp.Frames.words(gs))), Nat.add(W.cost(y0), Sp.Frames.words(hs)), Equal.trans(Nat, Nat.add(Nat.add(fc, W.cost(y0)), Sp.Frames.words(gs)), Nat.add(fc, Nat.add(W.cost(y0), Sp.Frames.words(gs))), Nat.add(W.cost(y0), Nat.add(fc, Sp.Frames.words(gs))), W.add.assoc(fc, W.cost(y0), Sp.Frames.words(gs)), W.add.swap(fc, W.cost(y0), Sp.Frames.words(gs))), W.le.add(W.cost(y0), W.cost(y0), Nat.add(fc, Sp.Frames.words(gs)), Sp.Frames.words(hs), W.le.refl(W.cost(y0)), l3)))))))); \{}} : @ha2: R.Atoms.are(R.Cx.env(x), env, List.reverse(&2, Fl.Atom, as), us, ys) -> T.Jumps(Dr.Tpl{w, Dr.Body.go{c, e, fs, Dr.Abs.count(b)}, t, sl}, List.reverse(&2, Fl.Atom, as), T.Way.is_first(w), x, env, gs, Cd.Step.next{Cd.State{c, xs, hs}}, R.Gives(y0, hs))}(ha))); \{}}; \{}}; \{}} : @g3: G.Grew(b, Dr.Abs{sn, as, t, None{}, True{}}, Lo(T.Way.is_first(w)), Hi(T.Way.is_first(w), Dr.Abs.count(b))) -> T.Made.jumps(T.Made.kept(Dr.Made.ok{Dr.Tpl{w, Dr.Body.go{c, e, fs, Dr.Abs.count(b)}, t, sl}, List.reverse(&2, Fl.Atom, as)}, t0, e0), T.Way.is_first(w), x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, R.Gives(y0, hs))}(g(lv))
    case Dr.AbsFrs{_, Dr.Abs{_, _, _, Some{_}, True{}}}:
      (_, (_, (_, d))) = h
      d
    case Dr.AbsFrs{_, Dr.Abs{_, _, _, None{}, False{}}}:
      Unit{}
    case Dr.AbsFrs{_, Dr.Abs{_, _, _, Some{_}, False{}}}:
      Unit{}

# the words of the values that K held, by those of the list that they make
def env.size(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +e0: List<&2, Dr.Sym>, +ys: Cd.Val, h0: R.Is(D.Syms.den(R.Cx.defs(x), r, e0), ys)) -> W.Le(Wi.size(Dr.Env.atoms(t, e0), R.Cx.env(x), env), W.cost(ys)):
  %Equal.sym(List<&2, Fl.Atom>, Dr.Env.atoms(t, e0), List.reverse(&2, Fl.Atom, Dr.AbsSyms.atoms(Dr.Abs.syms(Dr.Abs.fuel(), t, False{}, e0, Dr.Abs.start()))), Fu.atoms.is(t, e0)) : W.Le(Wi.size(_, R.Cx.env(x), env), W.cost(ys))
  %Equal.sym(Nat, Wi.size(List.reverse(&2, Fl.Atom, Dr.AbsSyms.atoms(Dr.Abs.syms(Dr.Abs.fuel(), t, False{}, e0, Dr.Abs.start()))), R.Cx.env(x), env), Wi.size(Dr.AbsSyms.atoms(Dr.Abs.syms(Dr.Abs.fuel(), t, False{}, e0, Dr.Abs.start())), R.Cx.env(x), env), Wi.size.rev(Dr.AbsSyms.atoms(Dr.Abs.syms(Dr.Abs.fuel(), t, False{}, e0, Dr.Abs.start())), R.Cx.env(x), env)) : W.Le(_, W.cost(ys))
  W.le.to(Wi.size(Dr.AbsSyms.atoms(Dr.Abs.syms(Dr.Abs.fuel(), t, False{}, e0, Dr.Abs.start())), R.Cx.env(x), env), Nat.add(W.cost(ys), 0n), W.cost(ys),
    {\{Dr.AbsSyms: _ => \{Dr.Abs: _ => +as => _ => _ => _ => \{Tuple: us => \{Tuple: +ys2 => \{Tuple: \{Tuple: e => \{Tuple: _ => l => _ => W.le.from(Wi.size(as, R.Cx.env(x), env), D.Held.size(ys2), Nat.add(W.cost(ys), 0n), Equal.sym(Nat, D.Held.size(ys2), Wi.size(as, R.Cx.env(x), env), size.held(as, x, env, us, ys2, e)), l); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @a2: Dr.AbsSyms -> @h2: A.SymsOut(a2, x, env, r, False{}, Some{Nil{}}, ys, Nat.add(W.cost(ys), 0n)) -> W.Le(Wi.size(Dr.AbsSyms.atoms(a2), R.Cx.env(x), env), Nat.add(W.cost(ys), 0n))}(Dr.Abs.syms(Dr.Abs.fuel(), t, False{}, e0, Dr.Abs.start()), S.syms.ok(Dr.Abs.fuel(), t, False{}, e0, Dr.Abs.start(), x, env, r, False{}, h, Some{Nil{}}, 0n, ys, h0, M.start.none(x, env, r))), W.add.zero(W.cost(ys)))

# n: how deep the visit may go. The number itself is large, so the proof is about any one
def go.any(+n: Nat, +t: Dr.Tab, +w: Fl.Way, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +sl: Bool, +e0: List<&2, Dr.Sym>, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +tk: R.TabOk(t, x, env, r), +gs: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, +xs: Cd.Val, +ys: Cd.Val,
  he: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +hf: L.FramesAre(D.Frs.den(R.Cx.defs(x), r, fs, gs), hs), l0: W.Le(Wi.size(Dr.Env.atoms(t, e0), R.Cx.env(x), env), W.cost(ys))) ->
  T.Made.jumps(T.Made.kept(Dr.Go.made.env(Dr.Abs.syms(n, t, False{}, e, T.Way.abs(w)), t, w, c, fs, sl), t, e0), T.Way.is_first(w), x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, R.Gives(ys, hs)):
  {\{Dr.AbsSyms: +e2 => +b => h3 => go.made(Dr.Abs.frs(t, fs, Dr.Mark.some{}, b), b, w, c, e2, sl, t, e0, x, env, r, Some{Nil{}}, gs, hs, xs, ys, F.cost(fs, R.Cx.defs(x), r), {\{Dr.AbsFrs: +fs2 => +c3 => f2 => A.then(b, c3, p3 => R.P2(R.Is(D.Syms.den(R.Cx.defs(x), p3, e2), xs), Firsts(b, T.Way.is_first(w), x, env, p3)), p3 => L.FramesAre(D.Frs.den(R.Cx.defs(x), p3, fs2, gs), hs), p3 => Whole(b, T.Way.is_first(w), x, env, gs, hs, xs, e2, fs2, p3), x, env, r, T.Way.is_first(w), Some{Nil{}}, held(b, x, env), Nat.add(F.cost(fs, R.Cx.defs(x), r), held(b, x, env)), first.out(b, p5 => R.Is(D.Syms.den(R.Cx.defs(x), p5, e2), xs), x, env, r, T.Way.is_first(w), Some{Nil{}}, Nat.add(W.cost(xs), 0n), h3), f2, +p3 => +p2 => +l2 => i => j => {\{Tuple: a2 => \{Tuple: c2 => d => (L.syms(R.Cx.defs(x), p3, p2, l2, e2, xs, a2), (j, (Fi.few.more(R.Cx.defs(x), p3, p2, l2, G.Names(Dr.Abs.tab(b), Lo(T.Way.is_first(w)), Hi(T.Way.is_first(w), Dr.Abs.count(b))), held(b, x, env), held(b, x, env), W.le.refl(held(b, x, env)), c2), d))); \{}}; \{}} : @h2: R.P2(R.Is(D.Syms.den(R.Cx.defs(x), p3, e2), xs), Firsts(b, T.Way.is_first(w), x, env, p3)) -> Whole(b, T.Way.is_first(w), x, env, gs, hs, xs, e2, fs2, p2)}(i)); \{}} : @a3: Dr.AbsFrs -> @f2: (@+q22: Maybe<&2, D.Rho()> -> A.Out(b, p4 => A.Any(p4), x, env, r, T.Way.is_first(w), q22, held(b, x, env)) -> F.FrsOut(a3, x, env, r, T.Way.is_first(w), q22, gs, hs, Nat.add(F.cost(fs, R.Cx.defs(x), r), held(b, x, env)))) -> WholeOut(a3, b, T.Way.is_first(w), x, env, r, Some{Nil{}}, gs, hs, xs, e2, Nat.add(F.cost(fs, R.Cx.defs(x), r), held(b, x, env)))}(Dr.Abs.frs(t, fs, Dr.Mark.some{}, b), q2 => o => F.frs.ok(fs, t, Dr.Mark.some{}, b, x, env, r, T.Way.is_first(w), tk, q2, held(b, x, env), gs, hs, hf, o)), l => G.frs.grew(fs, t, Dr.Mark.some{}, b, Lo(T.Way.is_first(w)), Hi(T.Way.is_first(w), Dr.Abs.count(b)), l), l0, F.frs.words(fs, R.Cx.defs(x), r, gs, hs, hf)); \{}} : @a4: Dr.AbsSyms -> @h3: A.SymsOut(a4, x, env, r, T.Way.is_first(w), Some{Nil{}}, xs, Nat.add(W.cost(xs), 0n)) -> T.Made.jumps(T.Made.kept(Dr.Go.made.env(a4, t, w, c, fs, sl), t, e0), T.Way.is_first(w), x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, R.Gives(ys, hs))}(Dr.Abs.syms(n, t, False{}, e, T.Way.abs(w)), S.syms.ok(n, t, False{}, e, T.Way.abs(w), x, env, r, T.Way.is_first(w), tk, Some{Nil{}}, 0n, xs, he, {\{Fl.Way.frame: M.start.hole(x, env, r); \{Fl.Way.run: M.start.none(x, env, r); \{Fl.Way.exp: M.start.none(x, env, r); \{Fl.Way.fun: _ => M.start.none(x, env, r); \{}}}}} : @w2: Fl.Way -> A.Out(T.Way.abs(w2), p => A.Any(p), x, env, r, T.Way.is_first(w2), Some{Nil{}}, 0n)}(w)))

def T.go.ok(t, x, env, r, h, w, c, e, xs, he, sl, fs, gs, hs, hf, e0, ys, h0):
  +tk = {h : R.TabOk(t, x, env, r)}
  %Equal.sym(Dr.Made, Dr.Go.tpl(t, w, T.Way.abs(w), c, e, fs, sl), Dr.Go.made.env(Dr.Abs.syms(Dr.Abs.fuel(), t, False{}, e, T.Way.abs(w)), t, w, c, fs, sl), Fu.go.is(t, w, T.Way.abs(w), c, e, fs, sl)) :
    T.Made.jumps(T.Made.kept(_, t, e0), T.Way.is_first(w), x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, R.Gives(ys, hs))
  go.any(Dr.Abs.fuel(), t, w, c, e, fs, sl, e0, x, env, r, tk, gs, hs, xs, ys, he, hf, env.size(t, x, env, r, tk, e0, ys, h0))
