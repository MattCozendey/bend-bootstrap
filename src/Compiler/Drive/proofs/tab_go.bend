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
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/divide.bend as Dv
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/lin.bend as L1
import ../../../Shared/proofs/arith.bend as A1
import ./terms.bend as Te
import ../../Select/proofs/terms.bend as Te2

# The first values
# ----------------

def are.length(as: List<&2, Fl.Atom>, -E: D.Env, +env: Fl.Val, -us: Fl.Val, +ys: Cd.Val, +E2: D.Env, h: {Fl.Atom.vals(env, as) == Some{us} : Maybe<&2, Fl.Val>}, d: R.Is(D.Val.den(E2, us), ys)) -> {D.Rho.length(D.Rho.of(ys)) == List.length(&2, Fl.Atom, as) : Nat}:
  match as:
    case Nil{}:
      %K1.some.inj(Cd.Val, Cd.Val.nil{}, ys, (%Equal.sym(Fl.Val, Fl.Val.nil{}, us, K1.some.inj(Fl.Val, Fl.Val.nil{}, us, h)) : R.Is(D.Val.den(E2, _), ys); d)) : {D.Rho.length(D.Rho.of(_)) == 0n : Nat}
      {==}
    case Con{+a, +rest}:
      {P.cons.use(Fl.Atom.val(env, a), Fl.Atom.vals(env, rest), us0 => R.Is(D.Val.den(E2, us0), ys) -> {D.Rho.length(D.Rho.of(ys)) == 1n+Te2.length.of3(rest) : Nat}, us, h,
        u => us1 => i => j => d2 => N.cons.use(D.Val.den(E2, u), D.Val.den(E2, us1), z => {D.Rho.length(D.Rho.of(z)) == 1n+Te2.length.of3(rest) : Nat}, ys, d2,
          y => ys1 => k => l => (%are.length(rest, E, env, us1, ys1, E2, j, l) : {1n+D.Rho.length(D.Rho.of(ys1)) == 1n+_ : Nat}; {==}))) : R.Is(D.Val.den(E2, us), ys) -> {D.Rho.length(D.Rho.of(ys)) == 1n+Te2.length.of3(rest) : Nat}}(d)

# the words of the values that b captured
def held(b: Dr.Abs, +x: R.Cx, +env: Fl.Val) -> Nat:
  Wi.size(G.atoms(b), R.Cx.env(x), env)

# what is known of the first values of a block: their names have few words, and there are
# as many as the block captured so far
def Firsts(-b: Dr.Abs, -hole: Bool, -x: R.Cx, -env: Fl.Val, -p: D.Rho()) -> Data:
  K1.P2(Fi.Few(R.Cx.defs(x), p, G.Names(Dr.Abs.tab(b), Dv.one(hole), Sd.Nat.inc_if(hole, Dr.Abs.count(b))), held(b, x, env)), W.Le(Sd.Nat.inc_if(hole, Dr.Abs.count(b)), G.vals(b)))

def size.held(+as: List<&2, Fl.Atom>, +x: R.Cx, +env: Fl.Val, -us: Fl.Val, +ys: Cd.Val, h: R.Atoms.are(R.Cx.env(x), env, List.reverse(&2, Fl.Atom, as), us, ys)) -> {D.Held.size(ys) == Wi.size(as, R.Cx.env(x), env) : Nat}:
  (e, d) = h
  %Wi.size.rev(as, R.Cx.env(x), env) : {D.Held.size(ys) == _ : Nat}
  Wi.size.are(List.reverse(&2, Fl.Atom, as), R.Cx.env(x), env, us, ys, e, d)

# in the names p of a table that is right
def firsts.of(hole: Bool, +es: Dr.Ix, +m: Nat, +n: Nat, +k: Nat, +w: Nat, +kd: List<&2, Cd.Def>, +us: Fl.Val, +ys: Cd.Val, -p: D.Rho(), h: P.TabIs(Dr.Tab{es, m, n}, hole, kd, us, ys, p), +e: {D.Rho.length(D.Rho.of(ys)) == k : Nat}, l: W.Le(W.cost(ys), w)) ->
  K1.P2(Fi.Few(kd, p, Dr.Ents.first(es, m, Dv.one(hole), Sd.Nat.inc_if(hole, k)), w), W.Le(Sd.Nat.inc_if(hole, k), n)):
  match hole:
    case True{}:
      ((e1, (_, (_, e5))), (a, _)) = h
      +t2 = Dr.Ents.first(es, m, 1n, 1n+k)
      +t1 = D.Ents.eval(kd, D.Ix.list(es, m), Con{None{}, D.Rho.of(ys)})
      +e4 = {e5 : {n == 1n+D.Rho.length(D.Rho.of(ys)) : Nat}}
      ((%Equal.sym(D.Rho(), p, t1, e1) : Fi.Few(kd, _, t2, w);
          Fi.few.more(kd, t1, t1, L.less.refl(t1), t2, W.cost(ys), w, l,
            Fi.few.more(kd, t1, t1, L.less.refl(t1), t2, Fi.sum(Con{None{}, D.Rho.of(ys)}, 1n, n), W.cost(ys), (%Equal.sym(Nat, n, 1n+D.Rho.length(D.Rho.of(ys)), e4) : W.Le(Fi.sum(Con{None{}, D.Rho.of(ys)}, 1n, _), W.cost(ys)); W.le.from(Fi.sum(Con{None{}, D.Rho.of(ys)}, 1n, 1n+D.Rho.length(D.Rho.of(ys))), Fi.sum(D.Rho.of(ys), 0n, D.Rho.length(D.Rho.of(ys))), W.cost(ys), Fi.sum.up(None{}, D.Rho.of(ys), D.Rho.length(D.Rho.of(ys))), Fi.sum.of(ys))), Fi.first.den(es, m, n, kd, Con{None{}, D.Rho.of(ys)}, 1n, 1n+k, a, (%Equal.sym(Nat, n, 1n+D.Rho.length(D.Rho.of(ys)), e4) : Fi.Known(Con{None{}, D.Rho.of(ys)}, 1n, _); Fi.known.up(None{}, D.Rho.of(ys), D.Rho.length(D.Rho.of(ys)), Fi.known.of(ys, D.Rho.length(D.Rho.of(ys)), K1.le.refl(D.Rho.length(D.Rho.of(ys)))))))))),
        L1.eq.le(1n+k, n, (%Equal.sym(Nat, n, 1n+D.Rho.length(D.Rho.of(ys)), e4) : {1n+k == _ : Nat}; %Equal.sym(Nat, D.Rho.length(D.Rho.of(ys)), k, e) : {1n+k == 1n+_ : Nat}; {==})))
    case False{}:
      ((e1, (_, (_, e5))), (a, _)) = h
      +t3 = D.eval.list(kd, es, m, ys)
      +e4 = {e5 : {n == D.Rho.length(D.Rho.of(ys)) : Nat}}
      ((%Equal.sym(D.Rho(), p, t3, e1) : Fi.Few(kd, _, Dr.Ents.first(es, m, 0n, k), w);
          Fi.few.more(kd, t3, t3, L.less.refl(t3), Dr.Ents.first(es, m, 0n, k), W.cost(ys), w, l, Fi.first.zero(es, m, n, k, kd, ys, a, e4))),
        L1.eq.le(k, n, (%e : {_ == n : Nat}; Equal.sym(Nat, n, D.Rho.length(D.Rho.of(ys)), e4))))

# the state b, with what is known of its first values, and no more words than they have
def first.out(b: Dr.Abs, -G0: D.Rho() -> Data, +x: R.Cx, +env: Fl.Val, -r: D.Rho(), +hole: Bool, -q: Maybe<&2, D.Rho()>, -w: Nat, h: A.Out(b, G0, x, env, r, hole, q, w)) -> A.Out(b, p => K1.P2(G0(p), Firsts(b, hole, x, env, p)), x, env, r, hole, q, held(b, x, env)):
  match b:
    case Dr.Abs{_, +as, Dr.Tab{+es, +m, +n}, None{}, True{}}:
      (+us, (+ys, ((+a, (c, _)), (p, (l, (+t, (s, g))))))) = h
      +z = {size.held(as, x, env, us, ys, a) : {D.Held.size(ys) == Wi.size(as, R.Cx.env(x), env) : Nat}}
      (us, (ys, ((a, (c, L1.eq.le(D.Held.size(ys), Wi.size(as, R.Cx.env(x), env), z))), (p, (l, (t, (s, (g, firsts.of(hole, es, m, n, List.length(&2, Fl.Atom, as), Wi.size(as, R.Cx.env(x), env), R.Cx.defs(x), us, ys, p, t, {\{Tuple: e => d => (%K1.add.zero(List.length(&2, Fl.Atom, as)) : {D.Rho.length(D.Rho.of(ys)) == _ : Nat}; %Wi.rev.length(as, Nil{}) : {D.Rho.length(D.Rho.of(ys)) == _ : Nat}; are.length(List.reverse(&2, Fl.Atom, as), R.Cx.env(x), env, us, ys, R.Cx.env(x), e, d)); \{}} : @h2: R.Atoms.are(R.Cx.env(x), env, List.reverse(&2, Fl.Atom, as), us, ys) -> {D.Rho.length(D.Rho.of(ys)) == List.length(&2, Fl.Atom, as) : Nat}}(a),
        A1.le.to(W.cost(ys), D.Held.size(ys), Wi.size(as, R.Cx.env(x), env), Kn.cost.size(ys), z))))))))))
    case Dr.Abs{_, +as, _, Some{_}, True{}}:
      (us, (+ys, ((+a, (c, _)), g))) = h
      (us, (ys, ((a, (c, L1.eq.le(D.Held.size(ys), Wi.size(as, R.Cx.env(x), env), size.held(as, x, env, us, ys, a)))), g)))
    case Dr.Abs{_, +as, _, _, False{}}:
      (us, (+ys, ((+a, (c, _)), g))) = h
      (us, (ys, ((a, (c, L1.eq.le(D.Held.size(ys), Wi.size(as, R.Cx.env(x), env), size.held(as, x, env, us, ys, a)))), g)))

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
  K1.P3(R.Is(R.den.defs(x, p, e), xs), L.FramesAre(D.Frs.den(R.Cx.defs(x), p, fs, gs), hs), Firsts(b, hole, x, env, p))

def WholeOut(a: Dr.AbsFrs, -b: Dr.Abs, -hole: Bool, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -q: Maybe<&2, D.Rho()>, -gs: List<&2, Cd.Frame>, -hs: List<&2, Cd.Frame>, -xs: Cd.Val, -e: List<&2, Dr.Sym>, -w: Nat) -> Data:
  match a:
    case Dr.AbsFrs{fs, c}:
      A.Out(c, p => Whole(b, hole, x, env, gs, hs, xs, e, fs, p), x, env, r, hole, q, w)

# the words of the first values, which are among those that K held
def first.le(+k: List<&2, Fl.Atom>, +as: List<&2, Fl.Atom>, +bs: List<&2, Fl.Atom>, +cs: List<&2, Fl.Atom>, +n: Nat, +E: D.Env, +env: Fl.Val, +y0: Cd.Val, e: {as == Te.append.of4(bs, cs) : List<&2, Fl.Atom>}, en: {n == List.length(&2, Fl.Atom, cs) : Nat},
  h: K1.Yes(Dr.Atoms.within(List.take(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as), n), k)), l: W.Le(Wi.size(k, E, env), W.cost(y0))) -> W.Le(Wi.size(cs, E, env), W.cost(y0)):
  -t3 = List.length(&2, Fl.Atom, List.reverse(&2, Fl.Atom, cs))
  -t2 = List.reverse(&2, Fl.Atom, Te.append.of4(bs, cs))
  W.le.from(Wi.size(cs, E, env), Wi.size(List.take(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as), n), E, env), W.cost(y0),
    Equal.sym(Nat, Wi.size(List.take(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as), n), E, env), Wi.size(cs, E, env),
      (%Equal.sym(List<&2, Fl.Atom>, as, Te.append.of4(bs, cs), e) : {Wi.size(List.take(&2, Fl.Atom, List.reverse(&2, Fl.Atom, _), n), E, env) == Wi.size(cs, E, env) : Nat};
        (%Equal.sym(Nat, n, List.length(&2, Fl.Atom, cs), en) : {Wi.size(List.take(&2, Fl.Atom, t2, _), E, env) == Wi.size(cs, E, env) : Nat}; (+rs = List.reverse(&2, Fl.Atom, bs); -t1 = List.append(&2, Fl.Atom, List.reverse(&2, Fl.Atom, cs), rs); %Equal.sym(List<&2, Fl.Atom>, t2, t1, (%P.rev.go(cs, Nil{}, rs) : {t2 == _ : List<&2, Fl.Atom>}; Wi.rev.append(bs, cs, Nil{}))) : {Wi.size(List.take(&2, Fl.Atom, _, List.length(&2, Fl.Atom, cs)), E, env) == Wi.size(cs, E, env) : Nat}; %Equal.trans(Nat, t3, Nat.add(List.length(&2, Fl.Atom, cs), 0n), List.length(&2, Fl.Atom, cs), Wi.rev.length(cs, Nil{}), K1.add.zero(List.length(&2, Fl.Atom, cs))) : {Wi.size(List.take(&2, Fl.Atom, t1, _), E, env) == Wi.size(cs, E, env) : Nat}; %Equal.sym(List<&2, Fl.Atom>, List.take(&2, Fl.Atom, t1, t3), List.reverse(&2, Fl.Atom, cs), Wi.take.append(List.reverse(&2, Fl.Atom, cs), rs)) : {Wi.size(_, E, env) == Wi.size(cs, E, env) : Nat}; Wi.size.rev(cs, E, env))))),
    K1.le.trans(Wi.size(List.take(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as), n), E, env), Wi.size(k, E, env), W.cost(y0), Wi.within.size(List.take(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as), n), k, E, env, h), l))

def go.made(a: Dr.AbsFrs, +b: Dr.Abs, +w: Fl.Way, +c: Cd.Code, +e: List<&2, Dr.Sym>, +sl: Bool, +t0: Dr.Tab, +e0: List<&2, Dr.Sym>, +x: R.Cx, +env: Fl.Val, -r: D.Rho(), -q: Maybe<&2, D.Rho()>, +gs: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, +xs: Cd.Val, +y0: Cd.Val, +fc: Nat,
  h: WholeOut(a, b, T.Way.is_first(w), x, env, r, q, gs, hs, xs, e, Nat.add(fc, held(b, x, env))),
  g: W.Le(Sd.Nat.inc_if(T.Way.is_first(w), Dr.Abs.count(b)), G.vals(b)) -> G.Frs(a, b, Dv.one(T.Way.is_first(w)), Sd.Nat.inc_if(T.Way.is_first(w), Dr.Abs.count(b))),
  +l0: W.Le(Wi.size(Dr.Env.atoms(t0, e0), R.Cx.env(x), env), W.cost(y0)), l3: W.Le(Nat.add(fc, Sp.Frames.words(gs)), Sp.Frames.words(hs))) ->
  T.Made.jumps(T.Made.kept(Dr.Go.made(a, w, c, e, Dr.Abs.count(b), sl), t0, e0), T.Way.is_first(w), x, env, r, gs, Te.next.State(c, xs, hs), R.Gives(y0, hs)):
  match a:
    case Dr.AbsFrs{+fs, Dr.Abs{+sn, +as, +t, None{}, True{}}}:
      (+us, (+ys, ((ha, (+ht, l2)), (+p, (_, (+k, (_, (de, (df, (fw, lv)))))))))) = h
      +t13 = Dr.Env.atoms(t0, e0)
      +t11: Dr.Body = Dr.Body.go{c, e, fs, Dr.Abs.count(b)}
      -t6 = Dr.Tab.first(t, w, Dr.Abs.count(b))
      -t5 = Te.next.State(c, xs, hs)
      +t4: Dr.Tpl = Dr.Tpl{w, t11, t, sl}
      -t15 = Dr.Tpl.env(t4, List.reverse(&2, Fl.Atom, as))
      +t3 = T.Way.is_first(w)
      +t8 = D.Tab.eval(R.Cx.defs(x), t, D.Rho.of(Start(t3, ys)))
      -t1: Dr.Made = Dr.Made.ok{t4, List.reverse(&2, Fl.Atom, as)}
      %Equal.sym(Dr.Made, Dr.Go.made(a, w, c, e, Dr.Abs.count(b), sl), t1, {==}) : T.Made.jumps(T.Made.kept(_, t0, e0), t3, x, env, r, gs, t5, R.Gives(y0, hs))
      {\{Tuple: \{Tuple: +bs => ea_c => (+ea = {ea_c : {as == List.append(&2, Fl.Atom, bs, G.atoms(b)) : List<&2, Fl.Atom>}}; \{Tuple: _ => en => (%Equal.sym(Dr.Made, T.Made.kept(t1, t0, e0), T.Kept.if(Dr.Atoms.within(t15, t13), t1), Fu.kept.is(t4, List.reverse(&2, Fl.Atom, as), t0, e0)) : T.Made.jumps(_, t3, x, env, r, gs, t5, R.Gives(y0, hs)); %Equal.sym(List<&2, Fl.Atom>, t15, List.take(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as), Dr.Abs.count(b)), {==}) : T.Made.jumps(T.Kept.if(Dr.Atoms.within(_, t13), t1), t3, x, env, r, gs, t5, R.Gives(y0, hs)); By.bool(Dr.Atoms.within(List.take(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as), Dr.Abs.count(b)), t13), ok => @f: (K1.Yes(ok) -> T.Made.jumps(t1, t3, x, env, r, gs, t5, R.Gives(y0, hs))) -> T.Made.jumps(T.Kept.if(ok, t1), t3, x, env, r, gs, t5, R.Gives(y0, hs)), f => f({==}), f => Unit{})(+m => (+t7 = first.le(t13, as, bs, G.atoms(b), Dr.Abs.count(b), R.Cx.env(x), env, y0, ea, count.of(b), m, l0); {\{Tuple: e1 => +e2 => (+hole = t3; +t12 = Start(hole, ys); +t9 = G.Names(t, Dv.one(hole), Sd.Nat.inc_if(hole, Dr.Abs.count(b))); +kd = R.Cx.defs(x); +t10 = D.Tab.eval(kd, t, D.Rho.of(ys)); +q2 = t8; -t16 = D.Syms.den(kd, q2, t6); -t14 = D.Frs.den(kd, q2, fs, gs); +l = {By.bool(hole, hole5 => @h3: P.TabIs(t, hole5, kd, us, ys, p) -> L.Less(p, D.Tab.eval(kd, t, D.Rho.of(Start(hole5, ys)))), h3 => (%Equal.sym(D.Rho(), p, D.Tab.eval(kd, t, Con{None{}, D.Rho.of(ys)}), M.tab.eval(t, True{}, kd, us, ys, p, h3)) : L.Less(_, D.Tab.eval(kd, t, Con{Some{Cd.Val.rfl{}}, D.Rho.of(ys)})); Kn.known.less(t, kd, Cd.Val.rfl{}, ys)), h3 => (%Equal.sym(D.Rho(), p, t10, M.tab.eval(t, False{}, kd, us, ys, p, h3)) : L.Less(_, t10); L.less.refl(t10)))(k) : L.Less(p, t8)}; +d3 = {By.bool(hole, hole2 => R.Is(D.Val.den(R.Cx.env(x), T.First.of(hole2, us)), Start(hole2, ys)), (%Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(R.Cx.env(x), us), Some{ys}, e2) : R.Is(Cd.Atom.vals.con(Some{Cd.Val.rfl{}}, _), Cd.Val.con{Cd.Val.rfl{}, ys}); {==}), e2) : R.Is(D.Val.den(R.Cx.env(x), T.First.of(t3, us)), Start(t3, ys))}; +j = {L.frs(kd, p, q2, l, fs, gs, hs, df) : L.FramesAre(D.Frs.den(R.Cx.defs(x), t8, fs, gs), hs)}; (us, (e1, (Kn.pos.mk(D.Fit.terms{}, w, t11, t, sl, R.Cx.env(x), T.First.of(hole, us), t12, gs, t5, d3, By.bool(hole, hole3 => K1.Yes(Ks.Val.are_terms(Start(hole3, ys))), ht, ht), By.bool(hole, hole4 => @h2: P.TabIs(t, hole4, kd, us, ys, p) -> K1.Yes(D.Tab.fits(False{}, t, T.First.of(hole4, us))), h2 => Kn.fits.fill(t, Fl.Val.rfl{}, us, M.tab.fits(t, True{}, kd, us, ys, p, h2)), h2 => M.tab.fits(t, False{}, kd, us, ys, p, h2))(k), (%Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, t14, Some{hs}, j) : L.StepIs(D.Frames.then(_, js => D.Step.map(D.Syms.den(kd, q2, e), z => Te.next.State(c, z, js))), t5); %Equal.sym(Maybe<&2, Cd.Val>, D.Syms.den(kd, q2, e), Some{xs}, L.syms(kd, p, q2, l, e, xs, de)) : L.StepIs(D.Step.map(_, z => Te.next.State(c, z, hs)), t5); {==})), Kn.fits.mk(w, t11, t, sl, R.Cx.env(x), T.First.of(hole, us), t12, gs, R.Gives(y0, hs), d3, {\{Tuple: +zs => \{Tuple: d2 => m2 => (%Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, t14, Some{hs}, j) : W.Le(Nat.add(D.Maybe.words(t16, True{}), D.Frames.words(_)), R.Gives(y0, hs)); %Equal.sym(Maybe<&2, Cd.Val>, t16, Some{zs}, d2) : W.Le(Nat.add(D.Maybe.words(_, True{}), Sp.Frames.words(hs)), R.Gives(y0, hs)); L1.le.sum(W.cost(zs), W.cost(y0), Sp.Frames.words(hs), Sp.Frames.words(hs), K1.le.trans(W.cost(zs), held(b, x, env), W.cost(y0), m2, t7), K1.le.refl(Sp.Frames.words(hs)))); \{}}; \{}} : @g2: Fi.Few(kd, q2, t6, held(b, x, env)) -> W.Le(Nat.add(D.Maybe.words(t16, True{}), D.Frames.words(t14)), R.Gives(y0, hs))}((%Equal.sym(List<&2, Dr.Sym>, t6, t9, {\{Fl.Way.frame: \{Dr.Tab: _ => _ => _ => {==}; \{}}; \{Fl.Way.run: \{Dr.Tab: _ => _ => _ => {==}; \{}}; \{Fl.Way.exp: \{Dr.Tab: _ => _ => _ => {==}; \{}}; \{Fl.Way.fun: _ => \{Dr.Tab: _ => _ => _ => {==}; \{}}; \{}}}}} : @w2: Fl.Way -> @t2: Dr.Tab -> {Dr.Tab.first(t2, w2, Dr.Abs.count(b)) == G.Names(t2, Dv.one(T.Way.is_first(w2)), Sd.Nat.inc_if(T.Way.is_first(w2), Dr.Abs.count(b))) : List<&2, Dr.Sym>}}(w, t)) : Fi.Few(kd, q2, _, held(b, x, env)); Fi.few.more(kd, p, q2, l, t9, held(b, x, env), held(b, x, env), K1.le.refl(held(b, x, env)), (%Equal.sym(List<&2, Dr.Sym>, G.Names(t, Dv.one(t3), Sd.Nat.inc_if(t3, Dr.Abs.count(b))), G.Names(Dr.Abs.tab(b), Dv.one(t3), Sd.Nat.inc_if(t3, Dr.Abs.count(b))), en) : Fi.Few(R.Cx.defs(x), p, _, held(b, x, env)); fw)))), K1.le.trans(Nat.add(W.cost(t12), Sp.Frames.words(gs)), 1n+Nat.add(Nat.add(fc, W.cost(y0)), Sp.Frames.words(gs)), 1n+Nat.add(W.cost(y0), Sp.Frames.words(hs)), L1.le.sum(W.cost(t12), 1n+Nat.add(fc, W.cost(y0)), Sp.Frames.words(gs), Sp.Frames.words(gs), K1.le.trans(W.cost(t12), 1n+W.cost(ys), 1n+Nat.add(fc, W.cost(y0)), By.bool(hole, hole22 => W.Le(W.cost(Start(hole22, ys)), 1n+W.cost(ys)), K1.le.refl(1n+W.cost(ys)), K1.le.succ(W.cost(ys), W.cost(ys), K1.le.refl(W.cost(ys)))), K1.le.trans(W.cost(ys), D.Held.size(ys), Nat.add(fc, W.cost(y0)), Kn.cost.size(ys), K1.le.trans(D.Held.size(ys), Nat.add(fc, held(b, x, env)), Nat.add(fc, W.cost(y0)), l2, L1.le.sum(fc, fc, held(b, x, env), W.cost(y0), K1.le.refl(fc), t7)))), K1.le.refl(Sp.Frames.words(gs))), W.le.from(Nat.add(Nat.add(fc, W.cost(y0)), Sp.Frames.words(gs)), Nat.add(W.cost(y0), Nat.add(fc, Sp.Frames.words(gs))), Nat.add(W.cost(y0), Sp.Frames.words(hs)), (%K1.add.swap(W.cost(y0), fc, Sp.Frames.words(gs)) : {Nat.add(Nat.add(fc, W.cost(y0)), Sp.Frames.words(gs)) == _ : Nat}; K1.add.assoc(fc, W.cost(y0), Sp.Frames.words(gs))), L1.le.sum(W.cost(y0), W.cost(y0), Nat.add(fc, Sp.Frames.words(gs)), Sp.Frames.words(hs), K1.le.refl(W.cost(y0)), l3)))))))); \{}} : @ha2: R.Atoms.are(R.Cx.env(x), env, List.reverse(&2, Fl.Atom, as), us, ys) -> T.Jumps(t4, List.reverse(&2, Fl.Atom, as), t3, x, env, gs, t5, R.Gives(y0, hs))}(ha)))); \{}}); \{}}; \{}} : @g3: G.Grew(b, Dr.Abs{sn, as, t, None{}, True{}}, Dv.one(t3), Sd.Nat.inc_if(t3, Dr.Abs.count(b))) -> T.Made.jumps(T.Made.kept(t1, t0, e0), t3, x, env, r, gs, t5, R.Gives(y0, hs))}(g(lv))
    case Dr.AbsFrs{_, Dr.Abs{_, _, _, Some{_}, True{}}}:
      (_, (_, (_, d))) = h
      d
    case Dr.AbsFrs{_, Dr.Abs{_, _, _, None{}, False{}}}:
      Unit{}
    case Dr.AbsFrs{_, Dr.Abs{_, _, _, Some{_}, False{}}}:
      Unit{}

# the words of the values that K held, by those of the list that they make
def env.size(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +e0: List<&2, Dr.Sym>, +ys: Cd.Val, h0: R.is.defs2(x, r, e0, ys)) -> W.Le(Wi.size(Dr.Env.atoms(t, e0), R.Cx.env(x), env), W.cost(ys)):
  +t3 = Dr.Abs.syms(Dr.Abs.fuel(), t, False{}, e0, Dr.Abs.start())
  -t2 = Nat.add(W.cost(ys), 0n)
  +t1 = Dr.AbsSyms.atoms(t3)
  %Equal.sym(List<&2, Fl.Atom>, Dr.Env.atoms(t, e0), List.reverse(&2, Fl.Atom, t1), {==}) : W.Le(Wi.size(_, R.Cx.env(x), env), W.cost(ys))
  %Equal.sym(Nat, Wi.size(List.reverse(&2, Fl.Atom, t1), R.Cx.env(x), env), Wi.size(t1, R.Cx.env(x), env), Wi.size.rev(t1, R.Cx.env(x), env)) : W.Le(_, W.cost(ys))
  A1.le.to(Wi.size(t1, R.Cx.env(x), env), t2, W.cost(ys), {\{Dr.AbsSyms: _ => \{Dr.Abs: _ => +as => _ => _ => _ => \{Tuple: us => \{Tuple: +ys2 => \{Tuple: \{Tuple: e => \{Tuple: _ => l => _ => W.le.from(Wi.size(as, R.Cx.env(x), env), D.Held.size(ys2), t2, Equal.sym(Nat, D.Held.size(ys2), Wi.size(as, R.Cx.env(x), env), size.held(as, x, env, us, ys2, e)), l); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @a2: Dr.AbsSyms -> @h2: A.SymsOut(a2, x, env, r, False{}, Some{Nil{}}, ys, t2) -> W.Le(Wi.size(Dr.AbsSyms.atoms(a2), R.Cx.env(x), env), t2)}(t3, S.syms.ok(Dr.Abs.fuel(), t, False{}, e0, Dr.Abs.start(), x, env, r, False{}, h, Some{Nil{}}, 0n, ys, h0, M.start.none(x, env, r))), K1.add.zero(W.cost(ys)))

# n: how deep the visit may go. The number itself is large, so the proof is about any one
def go.any(+n: Nat, +t: Dr.Tab, +w: Fl.Way, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +sl: Bool, +e0: List<&2, Dr.Sym>, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +tk: R.TabOk(t, x, env, r), +gs: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, +xs: Cd.Val, +ys: Cd.Val,
  he: R.Is(R.den.defs(x, r, e), xs), +hf: L.FramesAre(D.Frs.den(R.Cx.defs(x), r, fs, gs), hs), l0: W.Le(Wi.size(Dr.Env.atoms(t, e0), R.Cx.env(x), env), W.cost(ys))) ->
  T.Made.jumps(T.Made.kept(Dr.Go.made.env(Dr.Abs.syms(n, t, False{}, e, T.Way.abs(w)), t, w, c, fs, sl), t, e0), T.Way.is_first(w), x, env, r, gs, Te.next.State(c, xs, hs), R.Gives(ys, hs)):
  +t3 = M.start.none(x, env, r)
  +t1 = T.Way.is_first(w)
  {\{Dr.AbsSyms: +e2 => +b => h3 => (-t2 = Nat.add(F.cost(fs, R.Cx.defs(x), r), held(b, x, env)); go.made(Dr.Abs.frs(t, fs, Dr.Mark.some{}, b), b, w, c, e2, sl, t, e0, x, env, r, Some{Nil{}}, gs, hs, xs, ys, F.cost(fs, R.Cx.defs(x), r), {\{Dr.AbsFrs: +fs2 => c3 => f2 => A.then(b, c3, p3 => K1.P2(R.is.defs2(x, p3, e2, xs), Firsts(b, t1, x, env, p3)), p3 => L.FramesAre(D.Frs.den(R.Cx.defs(x), p3, fs2, gs), hs), p3 => Whole(b, t1, x, env, gs, hs, xs, e2, fs2, p3), x, env, r, t1, Some{Nil{}}, held(b, x, env), t2, first.out(b, p5 => R.is.defs2(x, p5, e2, xs), x, env, r, t1, Some{Nil{}}, Nat.add(W.cost(xs), 0n), h3), f2, +p3 => +p2 => +l2 => i => j => {\{Tuple: a2 => \{Tuple: c2 => d => (L.syms(R.Cx.defs(x), p3, p2, l2, e2, xs, a2), (j, (Fi.few.more(R.Cx.defs(x), p3, p2, l2, G.Names(Dr.Abs.tab(b), Dv.one(t1), Sd.Nat.inc_if(t1, Dr.Abs.count(b))), held(b, x, env), held(b, x, env), K1.le.refl(held(b, x, env)), c2), d))); \{}}; \{}} : @h2: K1.P2(R.is.defs2(x, p3, e2, xs), Firsts(b, t1, x, env, p3)) -> Whole(b, t1, x, env, gs, hs, xs, e2, fs2, p2)}(i)); \{}} : @a3: Dr.AbsFrs -> @f2: (@+q22: Maybe<&2, D.Rho()> -> A.Out(b, p4 => A.Any(p4), x, env, r, t1, q22, held(b, x, env)) -> F.FrsOut(a3, x, env, r, t1, q22, gs, hs, t2)) -> WholeOut(a3, b, t1, x, env, r, Some{Nil{}}, gs, hs, xs, e2, t2)}(Dr.Abs.frs(t, fs, Dr.Mark.some{}, b), q2 => o => F.frs.ok(fs, t, Dr.Mark.some{}, b, x, env, r, t1, tk, q2, held(b, x, env), gs, hs, hf, o)), l => G.frs.grew(fs, t, Dr.Mark.some{}, b, Dv.one(t1), Sd.Nat.inc_if(t1, Dr.Abs.count(b)), l), l0, F.frs.words(fs, R.Cx.defs(x), r, gs, hs, hf))); \{}} : @a4: Dr.AbsSyms -> @h3: A.SymsOut(a4, x, env, r, t1, Some{Nil{}}, xs, Nat.add(W.cost(xs), 0n)) -> T.Made.jumps(T.Made.kept(Dr.Go.made.env(a4, t, w, c, fs, sl), t, e0), t1, x, env, r, gs, Te.next.State(c, xs, hs), R.Gives(ys, hs))}(Dr.Abs.syms(n, t, False{}, e, T.Way.abs(w)), S.syms.ok(n, t, False{}, e, T.Way.abs(w), x, env, r, t1, tk, Some{Nil{}}, 0n, xs, he, {\{Fl.Way.frame: M.start.hole(x, env, r); \{Fl.Way.run: t3; \{Fl.Way.exp: t3; \{Fl.Way.fun: _ => t3; \{}}}}} : @w2: Fl.Way -> A.Out(T.Way.abs(w2), p => A.Any(p), x, env, r, T.Way.is_first(w2), Some{Nil{}}, 0n)}(w)))

def T.go.ok(t, x, env, r, h, w, c, e, xs, he, sl, fs, gs, hs, hf, e0, ys, h0):
  +tk = {h : R.TabOk(t, x, env, r)}
  %Equal.sym(Dr.Made, Dr.Go.tpl(t, w, T.Way.abs(w), c, e, fs, sl), Dr.Go.made.env(Dr.Abs.syms(Dr.Abs.fuel(), t, False{}, e, T.Way.abs(w)), t, w, c, fs, sl), Fu.go.is(t, w, T.Way.abs(w), c, e, fs, sl)) :
    T.Made.jumps(T.Made.kept(_, t, e0), T.Way.is_first(w), x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, R.Gives(ys, hs))
  go.any(Dr.Abs.fuel(), t, w, c, e, fs, sl, e0, x, env, r, tk, gs, hs, xs, ys, he, hf, env.size(t, x, env, r, tk, e0, ys, h0))
