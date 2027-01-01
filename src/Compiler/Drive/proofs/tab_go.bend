# Drive: a jump to a code with its environment, for some frames
# =============================================================
#
# The optimizer visits the environment first, then the frames. So the values of the
# environment are the first ones that the block captures, and they are among those that K
# held (T.Made.kept): the block starts with no more words than K has there.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/proofs/lin.bend as Li
import ../../../Shared/tree.bend as Tr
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

def names.way(w: Fl.Way, t: Dr.Tab, -k: Nat) -> {Dr.Tab.first(t, w, k) == G.Names(t, Lo(T.Way.is_first(w)), Hi(T.Way.is_first(w), k)) : List<&2, Dr.Sym>}:
  match w t:
    case Fl.Way.frame{} Dr.Tab{_, _, _}:
      {==}
    case Fl.Way.run{} Dr.Tab{_, _, _}:
      {==}
    case Fl.Way.exp{} Dr.Tab{_, _, _}:
      {==}
    case Fl.Way.fun{_} Dr.Tab{_, _, _}:
      {==}

def start.way(w: Fl.Way, -x: R.Cx, -env: Fl.Val, -r: D.Rho()) -> A.Out(T.Way.abs(w), p => A.Any(p), x, env, r, T.Way.is_first(w), Some{Nil{}}, 0n):
  match w:
    case Fl.Way.frame{}:
      M.start.hole(x, env, r)
    case Fl.Way.run{}:
      M.start.none(x, env, r)
    case Fl.Way.exp{}:
      M.start.none(x, env, r)
    case Fl.Way.fun{_}:
      M.start.none(x, env, r)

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

def count.held(+as: List<&2, Fl.Atom>, +x: R.Cx, +env: Fl.Val, -us: Fl.Val, +ys: Cd.Val, h: R.Atoms.are(R.Cx.env(x), env, List.reverse(&2, Fl.Atom, as), us, ys)) -> {D.Rho.length(D.Rho.of(ys)) == List.length(&2, Fl.Atom, as) : Nat}:
  (e, d) = h
  Equal.trans(Nat, D.Rho.length(D.Rho.of(ys)), List.length(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as)), List.length(&2, Fl.Atom, as), are.length(List.reverse(&2, Fl.Atom, as), R.Cx.env(x), env, us, ys, R.Cx.env(x), e, d),
    Equal.trans(Nat, List.length(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as)), Nat.add(List.length(&2, Fl.Atom, as), 0n), List.length(&2, Fl.Atom, as), Wi.rev.length(as, Nil{}), Kt.add.zero(List.length(&2, Fl.Atom, as))))

# in the names p of a table that is right
def firsts.of(hole: Bool, +es: Tr.Tree<Maybe<&2, Dr.Ent>>, +m: Nat, +n: Nat, +k: Nat, +w: Nat, +kd: List<&2, Cd.Def>, +us: Fl.Val, +ys: Cd.Val, -p: D.Rho(), h: P.TabIs(Dr.Tab{es, m, n}, hole, kd, us, ys, p), +e: {D.Rho.length(D.Rho.of(ys)) == k : Nat}, l: W.Le(W.cost(ys), w)) ->
  R.P2(Fi.Few(kd, p, Dr.Ents.first(es, m, Lo(hole), Hi(hole, k)), w), W.Le(Hi(hole, k), n)):
  match hole:
    case True{}:
      ((e1, (_, (_, e5))), (a, _)) = h
      +e4 = {e5 : {n == 1n+D.Rho.length(D.Rho.of(ys)) : Nat}}
      ((%Equal.sym(D.Rho(), p, D.Ents.eval(kd, D.Ix.list(es, m), Con{None{}, D.Rho.of(ys)}), e1) : Fi.Few(kd, _, Dr.Ents.first(es, m, 1n, 1n+k), w);
          Fi.few.more(kd, D.Ents.eval(kd, D.Ix.list(es, m), Con{None{}, D.Rho.of(ys)}), D.Ents.eval(kd, D.Ix.list(es, m), Con{None{}, D.Rho.of(ys)}), L.less.refl(D.Ents.eval(kd, D.Ix.list(es, m), Con{None{}, D.Rho.of(ys)})), Dr.Ents.first(es, m, 1n, 1n+k), W.cost(ys), w, l,
            Fi.first.up(es, m, n, 1n+k, kd, None{}, ys, a, e4))),
        Li.eq.le(1n+k, n, Equal.trans(Nat, 1n+k, 1n+D.Rho.length(D.Rho.of(ys)), n, Equal.cong(Nat, Nat, i => 1n+i, k, D.Rho.length(D.Rho.of(ys)), Equal.sym(Nat, D.Rho.length(D.Rho.of(ys)), k, e)), Equal.sym(Nat, n, 1n+D.Rho.length(D.Rho.of(ys)), e4))))
    case False{}:
      ((e1, (_, (_, e5))), (a, _)) = h
      +e4 = {e5 : {n == D.Rho.length(D.Rho.of(ys)) : Nat}}
      ((%Equal.sym(D.Rho(), p, D.Ents.eval(kd, D.Ix.list(es, m), D.Rho.of(ys)), e1) : Fi.Few(kd, _, Dr.Ents.first(es, m, 0n, k), w);
          Fi.few.more(kd, D.Ents.eval(kd, D.Ix.list(es, m), D.Rho.of(ys)), D.Ents.eval(kd, D.Ix.list(es, m), D.Rho.of(ys)), L.less.refl(D.Ents.eval(kd, D.Ix.list(es, m), D.Rho.of(ys))), Dr.Ents.first(es, m, 0n, k), W.cost(ys), w, l, Fi.first.zero(es, m, n, k, kd, ys, a, e4))),
        Li.eq.le(k, n, Equal.trans(Nat, k, D.Rho.length(D.Rho.of(ys)), n, Equal.sym(Nat, D.Rho.length(D.Rho.of(ys)), k, e), Equal.sym(Nat, n, D.Rho.length(D.Rho.of(ys)), e4))))

# the state b, with what is known of its first values, and no more words than they have
def first.out(b: Dr.Abs, -G0: D.Rho() -> Data, +x: R.Cx, +env: Fl.Val, -r: D.Rho(), +hole: Bool, -q: Maybe<&2, D.Rho()>, -w: Nat, h: A.Out(b, G0, x, env, r, hole, q, w)) -> A.Out(b, p => R.P2(G0(p), Firsts(b, hole, x, env, p)), x, env, r, hole, q, held(b, x, env)):
  match b:
    case Dr.Abs{sn, +as, Dr.Tab{+es, +m, +n}, None{}, True{}}:
      (+us, (+ys, ((+a, (c, _)), (p, (l, (+t, (s, g))))))) = h
      +z = {size.held(as, x, env, us, ys, a) : {D.Held.size(ys) == Wi.size(as, R.Cx.env(x), env) : Nat}}
      (us, (ys, ((a, (c, Li.eq.le(D.Held.size(ys), Wi.size(as, R.Cx.env(x), env), z))), (p, (l, (t, (s, (g, firsts.of(hole, es, m, n, List.length(&2, Fl.Atom, as), Wi.size(as, R.Cx.env(x), env), R.Cx.defs(x), us, ys, p, t, count.held(as, x, env, us, ys, a),
        W.le.to(W.cost(ys), D.Held.size(ys), Wi.size(as, R.Cx.env(x), env), Kn.cost.size(ys), z))))))))))
    case Dr.Abs{_, +as, _, Some{_}, True{}}:
      (us, (+ys, ((+a, (c, _)), g))) = h
      (us, (ys, ((a, (c, Li.eq.le(D.Held.size(ys), Wi.size(as, R.Cx.env(x), env), size.held(as, x, env, us, ys, a)))), g)))
    case Dr.Abs{_, +as, _, _, False{}}:
      (us, (+ys, ((+a, (c, _)), g))) = h
      (us, (ys, ((a, (c, Li.eq.le(D.Held.size(ys), Wi.size(as, R.Cx.env(x), env), size.held(as, x, env, us, ys, a)))), g)))

# the values that an environment of the state holds, whether its template is made or not
def atoms.size(a: Dr.AbsSyms, +x: R.Cx, +env: Fl.Val, -r: D.Rho(), -hole: Bool, -q: Maybe<&2, D.Rho()>, -xs: Cd.Val, +w: Nat, h: A.SymsOut(a, x, env, r, hole, q, xs, w)) -> W.Le(Wi.size(Dr.AbsSyms.atoms(a), R.Cx.env(x), env), w):
  match a:
    case Dr.AbsSyms{_, Dr.Abs{_, +as, _, _, _}}:
      (us, (+ys, ((e, (_, l)), _))) = h
      W.le.from(Wi.size(as, R.Cx.env(x), env), D.Held.size(ys), w, Equal.sym(Nat, D.Held.size(ys), Wi.size(as, R.Cx.env(x), env), size.held(as, x, env, us, ys, e)), l)

# What the block gets
# -------------------

# the values of T.First.of in K
def Start(hole: Bool, ys: Cd.Val) -> Cd.Val:
  match hole:
    case True{}:
      Cd.Val.con{Cd.Val.rfl{}, ys}
    case False{}:
      ys

def start.den(hole: Bool, -E: D.Env, -us: Fl.Val, -ys: Cd.Val, d: R.Is(D.Val.den(E, us), ys)) -> R.Is(D.Val.den(E, T.First.of(hole, us)), Start(hole, ys)):
  match hole:
    case True{}:
      %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, us), Some{ys}, d) : R.Is(Cd.Atom.vals.con(Some{Cd.Val.rfl{}}, _), Cd.Val.con{Cd.Val.rfl{}, ys})
      {==}
    case False{}:
      d

def start.terms(hole: Bool, -ys: Cd.Val, h: R.True(Ks.Val.are_terms(ys))) -> R.True(Ks.Val.are_terms(Start(hole, ys))):
  match hole:
    case True{}:
      h
    case False{}:
      h

def start.fits(hole: Bool, +t: Dr.Tab, -kd: List<&2, Cd.Def>, +us: Fl.Val, -ys: Cd.Val, -p: D.Rho(), h: P.TabIs(t, hole, kd, us, ys, p)) -> R.True(D.Tab.fits(False{}, t, T.First.of(hole, us))):
  match hole:
    case True{}:
      Kn.fits.fill(t, Fl.Val.rfl{}, us, M.tab.fits(t, True{}, kd, us, ys, p, h))
    case False{}:
      M.tab.fits(t, False{}, kd, us, ys, p, h)

def start.less(hole: Bool, +t: Dr.Tab, +kd: List<&2, Cd.Def>, -us: Fl.Val, +ys: Cd.Val, -p: D.Rho(), h: P.TabIs(t, hole, kd, us, ys, p)) -> L.Less(p, D.Tab.eval(kd, t, D.Rho.of(Start(hole, ys)))):
  match hole:
    case True{}:
      %Equal.sym(D.Rho(), p, D.Tab.eval(kd, t, Con{None{}, D.Rho.of(ys)}), M.tab.eval(t, True{}, kd, us, ys, p, h)) : L.Less(_, D.Tab.eval(kd, t, Con{Some{Cd.Val.rfl{}}, D.Rho.of(ys)}))
      Kn.known.less(t, kd, Cd.Val.rfl{}, ys)
    case False{}:
      %Equal.sym(D.Rho(), p, D.Tab.eval(kd, t, D.Rho.of(ys)), M.tab.eval(t, False{}, kd, us, ys, p, h)) : L.Less(_, D.Tab.eval(kd, t, D.Rho.of(ys)))
      L.less.refl(D.Tab.eval(kd, t, D.Rho.of(ys)))

def start.cost(hole: Bool, +ys: Cd.Val) -> W.Le(W.cost(Start(hole, ys)), 1n+W.cost(ys)):
  match hole:
    case True{}:
      W.le.refl(1n+W.cost(ys))
    case False{}:
      W.le.s(W.cost(ys), W.cost(ys), W.le.refl(W.cost(ys)))

# The jump
# --------

def turn(+v: Nat, +u: Nat, +n: Nat) -> {Nat.add(Nat.add(v, u), n) == Nat.add(u, Nat.add(v, n)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(v, u), n), Nat.add(v, Nat.add(u, n)), Nat.add(u, Nat.add(v, n)), Kt.add.assoc(v, u, n), W.add.swap(v, u, n))

# fc: the words of the lists of the frames; s: those of the first values; y0: the environment
# that K held
def go.gives(+hole: Bool, +ys: Cd.Val, +y0: Cd.Val, +fc: Nat, +s: Nat, +m: Nat, +n: Nat, l1: W.Le(s, W.cost(y0)), l2: W.Le(D.Held.size(ys), Nat.add(fc, s)), l3: W.Le(Nat.add(fc, m), n)) -> W.Le(Nat.add(W.cost(Start(hole, ys)), m), 1n+Nat.add(W.cost(y0), n)):
  W.le.trans(Nat.add(W.cost(Start(hole, ys)), m), 1n+Nat.add(Nat.add(fc, W.cost(y0)), m), 1n+Nat.add(W.cost(y0), n),
    W.le.add(W.cost(Start(hole, ys)), 1n+Nat.add(fc, W.cost(y0)), m, m,
      W.le.trans(W.cost(Start(hole, ys)), 1n+W.cost(ys), 1n+Nat.add(fc, W.cost(y0)), start.cost(hole, ys),
        W.le.trans(W.cost(ys), D.Held.size(ys), Nat.add(fc, W.cost(y0)), Kn.cost.size(ys), W.le.trans(D.Held.size(ys), Nat.add(fc, s), Nat.add(fc, W.cost(y0)), l2, W.le.add(fc, fc, s, W.cost(y0), W.le.refl(fc), l1)))),
      W.le.refl(m)),
    W.le.from(Nat.add(Nat.add(fc, W.cost(y0)), m), Nat.add(W.cost(y0), Nat.add(fc, m)), Nat.add(W.cost(y0), n), turn(fc, W.cost(y0), m), W.le.add(W.cost(y0), W.cost(y0), Nat.add(fc, m), n, W.le.refl(W.cost(y0)), l3)))

def go.pos(-c: Cd.Code, -e: List<&2, Dr.Sym>, -fs: List<&2, Dr.Fr>, -kd: List<&2, Cd.Def>, -p: D.Rho(), -gs: List<&2, Cd.Frame>, -hs: List<&2, Cd.Frame>, -xs: Cd.Val, h: L.FramesAre(D.Frs.den(kd, p, fs, gs), hs), g: R.Is(D.Syms.den(kd, p, e), xs)) ->
  L.StepIs(D.Frames.then(D.Frs.den(kd, p, fs, gs), js => D.Step.map(D.Syms.den(kd, p, e), z => Cd.Step.next{Cd.State{c, z, js}})), Cd.Step.next{Cd.State{c, xs, hs}}):
  %Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, D.Frs.den(kd, p, fs, gs), Some{hs}, h) : L.StepIs(D.Frames.then(_, js => D.Step.map(D.Syms.den(kd, p, e), z => Cd.Step.next{Cd.State{c, z, js}})), Cd.Step.next{Cd.State{c, xs, hs}})
  %Equal.sym(Maybe<&2, Cd.Val>, D.Syms.den(kd, p, e), Some{xs}, g) : L.StepIs(D.Step.map(_, z => Cd.Step.next{Cd.State{c, z, hs}}), Cd.Step.next{Cd.State{c, xs, hs}})
  {==}

def go.words(-ss: List<&2, Dr.Sym>, -fs: List<&2, Dr.Fr>, +kd: List<&2, Cd.Def>, +p: D.Rho(), -gs: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, +s: Nat, +y0: Cd.Val, h: L.FramesAre(D.Frs.den(kd, p, fs, gs), hs), g: Fi.Few(kd, p, ss, s), l: W.Le(s, W.cost(y0))) ->
  W.Le(Nat.add(D.Maybe.words(D.Syms.den(kd, p, ss), True{}), D.Frames.words(D.Frs.den(kd, p, fs, gs))), R.Gives(y0, hs)):
  (+zs, (d, m)) = g
  %Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, D.Frs.den(kd, p, fs, gs), Some{hs}, h) : W.Le(Nat.add(D.Maybe.words(D.Syms.den(kd, p, ss), True{}), D.Frames.words(_)), R.Gives(y0, hs))
  %Equal.sym(Maybe<&2, Cd.Val>, D.Syms.den(kd, p, ss), Some{zs}, d) : W.Le(Nat.add(D.Maybe.words(_, True{}), Sp.Frames.words(hs)), R.Gives(y0, hs))
  W.le.add(W.cost(zs), W.cost(y0), Sp.Frames.words(hs), Sp.Frames.words(hs), W.le.trans(W.cost(zs), s, W.cost(y0), m, l), W.le.refl(Sp.Frames.words(hs)))

# the block of the template with the names p gets to the code c with the environment xs,
# on the frames hs. s: the words of its first values
def go.at(+w: Fl.Way, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +k: Nat, +t: Dr.Tab, +sl: Bool, -as: List<&2, Fl.Atom>, +x: R.Cx, -env: Fl.Val, +gs: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, +xs: Cd.Val, +us: Fl.Val, +ys: Cd.Val, +p: D.Rho(),
  +y0: Cd.Val, +s: Nat, +fc: Nat, ha: R.Atoms.are(R.Cx.env(x), env, as, us, ys), ht: R.True(Ks.Val.are_terms(ys)), +h: P.TabIs(t, T.Way.is_first(w), R.Cx.defs(x), us, ys, p), de: R.Is(D.Syms.den(R.Cx.defs(x), p, e), xs), df: L.FramesAre(D.Frs.den(R.Cx.defs(x), p, fs, gs), hs),
  fw: Fi.Few(R.Cx.defs(x), p, G.Names(t, Lo(T.Way.is_first(w)), Hi(T.Way.is_first(w), k)), s), +l1: W.Le(s, W.cost(y0)), l2: W.Le(D.Held.size(ys), Nat.add(fc, s)), l3: W.Le(Nat.add(fc, Sp.Frames.words(gs)), Sp.Frames.words(hs))) ->
  T.Jumps(Dr.Tpl{w, Dr.Body.go{c, e, fs, k}, t, sl}, as, T.Way.is_first(w), x, env, gs, Cd.Step.next{Cd.State{c, xs, hs}}, R.Gives(y0, hs)):
  (e1, e2) = ha
  +hole = T.Way.is_first(w)
  +kd = R.Cx.defs(x)
  +q = D.Tab.eval(R.Cx.defs(x), t, D.Rho.of(Start(T.Way.is_first(w), ys)))
  +l = {start.less(hole, t, kd, us, ys, p, h) : L.Less(p, D.Tab.eval(R.Cx.defs(x), t, D.Rho.of(Start(T.Way.is_first(w), ys))))}
  +d = {start.den(hole, R.Cx.env(x), us, ys, e2) : R.Is(D.Val.den(R.Cx.env(x), T.First.of(T.Way.is_first(w), us)), Start(T.Way.is_first(w), ys))}
  +j = {L.frs(kd, p, q, l, fs, gs, hs, df) : L.FramesAre(D.Frs.den(R.Cx.defs(x), D.Tab.eval(R.Cx.defs(x), t, D.Rho.of(Start(T.Way.is_first(w), ys))), fs, gs), hs)}
  (us, (e1,
    (Kn.pos.mk(D.Fit.terms{}, w, Dr.Body.go{c, e, fs, k}, t, sl, R.Cx.env(x), T.First.of(hole, us), Start(hole, ys), gs, Cd.Step.next{Cd.State{c, xs, hs}}, d, start.terms(hole, ys, ht), start.fits(hole, t, kd, us, ys, p, h),
        go.pos(c, e, fs, kd, q, gs, hs, xs, j, L.syms(kd, p, q, l, e, xs, de))),
      Kn.fits.mk(w, Dr.Body.go{c, e, fs, k}, t, sl, R.Cx.env(x), T.First.of(hole, us), Start(hole, ys), gs, R.Gives(y0, hs), d,
        go.words(Dr.Tab.first(t, w, k), fs, kd, q, gs, hs, s, y0, j,
          (%Equal.sym(List<&2, Dr.Sym>, Dr.Tab.first(t, w, k), G.Names(t, Lo(hole), Hi(hole, k)), names.way(w, t, k)) : Fi.Few(kd, q, _, s); Fi.few.more(kd, p, q, l, G.Names(t, Lo(hole), Hi(hole, k)), s, s, W.le.refl(s), fw)), l1),
        go.gives(hole, ys, y0, fc, s, Sp.Frames.words(gs), Sp.Frames.words(hs), l1, l2, l3)))))

# All steps
# ---------

def count.of(b: Dr.Abs) -> {Dr.Abs.count(b) == List.length(&2, Fl.Atom, G.atoms(b)) : Nat}:
  match b:
    case Dr.Abs{_, _, _, _, _}:
      {==}

def kept.if(ok: Bool, m: Dr.Made, -hole: Bool, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -gs: List<&2, Cd.Frame>, -s: Cd.Step, -n: Nat, f: R.True(ok) -> T.Made.jumps(m, hole, x, env, r, gs, s, n)) -> T.Made.jumps(T.Kept.if(ok, m), hole, x, env, r, gs, s, n):
  match ok:
    case True{}:
      f({==})
    case False{}:
      Unit{}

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

def env.is(+w: Fl.Way, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +n: Nat, +t: Dr.Tab, +sl: Bool, +as: List<&2, Fl.Atom>) -> {Dr.Tpl.env(Dr.Tpl{w, Dr.Body.go{c, e, fs, n}, t, sl}, as) == List.take(&2, Fl.Atom, as, n) : List<&2, Fl.Atom>}:
  {==}

# when no name is missing
def go.full(~limits: Cfg.Limits, +fs: List<&2, Dr.Fr>, +sn: List<&2, Dr.Seen>, +as: List<&2, Fl.Atom>, +t: Dr.Tab, +b: Dr.Abs, +w: Fl.Way, +c: Cd.Code, +e: List<&2, Dr.Sym>, +sl: Bool, +t0: Dr.Tab, +e0: List<&2, Dr.Sym>, +x: R.Cx, +env: Fl.Val, -r: D.Rho(), +gs: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, +xs: Cd.Val, +y0: Cd.Val, +fc: Nat,
  +us: Fl.Val, +ys: Cd.Val, +p: D.Rho(), ha: R.Atoms.are(R.Cx.env(x), env, List.reverse(&2, Fl.Atom, as), us, ys), ht: R.True(Ks.Val.are_terms(ys)), l2: W.Le(D.Held.size(ys), Nat.add(fc, held(b, x, env))), k: P.TabIs(t, T.Way.is_first(w), R.Cx.defs(x), us, ys, p),
  de: R.Is(D.Syms.den(R.Cx.defs(x), p, e), xs), df: L.FramesAre(D.Frs.den(R.Cx.defs(x), p, fs, gs), hs), fw: Fi.Few(R.Cx.defs(x), p, G.Names(Dr.Abs.tab(b), Lo(T.Way.is_first(w)), Hi(T.Way.is_first(w), Dr.Abs.count(b))), held(b, x, env)),
  g: G.Grew(b, Dr.Abs{sn, as, t, None{}, True{}}, Lo(T.Way.is_first(w)), Hi(T.Way.is_first(w), Dr.Abs.count(b))), l0: W.Le(Wi.size(Dr.Env.atoms(~limits, t0, e0), R.Cx.env(x), env), W.cost(y0)), l3: W.Le(Nat.add(fc, Sp.Frames.words(gs)), Sp.Frames.words(hs))) ->
  T.Made.jumps(T.Made.kept(~limits, Dr.Made.ok{Dr.Tpl{w, Dr.Body.go{c, e, fs, Dr.Abs.count(b)}, t, sl}, List.reverse(&2, Fl.Atom, as)}, t0, e0), T.Way.is_first(w), x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, R.Gives(y0, hs)):
  ((+bs, ea), (_, en)) = g
  %Equal.sym(Dr.Made, T.Made.kept(~limits, Dr.Made.ok{Dr.Tpl{w, Dr.Body.go{c, e, fs, Dr.Abs.count(b)}, t, sl}, List.reverse(&2, Fl.Atom, as)}, t0, e0), T.Kept.if(Dr.Atoms.within(Dr.Tpl.env(Dr.Tpl{w, Dr.Body.go{c, e, fs, Dr.Abs.count(b)}, t, sl}, List.reverse(&2, Fl.Atom, as)), Dr.Env.atoms(~limits, t0, e0)), Dr.Made.ok{Dr.Tpl{w, Dr.Body.go{c, e, fs, Dr.Abs.count(b)}, t, sl}, List.reverse(&2, Fl.Atom, as)}), Fu.kept.is(~limits, Dr.Tpl{w, Dr.Body.go{c, e, fs, Dr.Abs.count(b)}, t, sl}, List.reverse(&2, Fl.Atom, as), t0, e0)) : T.Made.jumps(_, T.Way.is_first(w), x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, R.Gives(y0, hs))
  %Equal.sym(List<&2, Fl.Atom>, Dr.Tpl.env(Dr.Tpl{w, Dr.Body.go{c, e, fs, Dr.Abs.count(b)}, t, sl}, List.reverse(&2, Fl.Atom, as)), List.take(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as), Dr.Abs.count(b)), env.is(w, c, e, fs, Dr.Abs.count(b), t, sl, List.reverse(&2, Fl.Atom, as))) : T.Made.jumps(T.Kept.if(Dr.Atoms.within(_, Dr.Env.atoms(~limits, t0, e0)), Dr.Made.ok{Dr.Tpl{w, Dr.Body.go{c, e, fs, Dr.Abs.count(b)}, t, sl}, List.reverse(&2, Fl.Atom, as)}), T.Way.is_first(w), x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, R.Gives(y0, hs))
  kept.if(Dr.Atoms.within(List.take(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as), Dr.Abs.count(b)), Dr.Env.atoms(~limits, t0, e0)), Dr.Made.ok{Dr.Tpl{w, Dr.Body.go{c, e, fs, Dr.Abs.count(b)}, t, sl}, List.reverse(&2, Fl.Atom, as)}, T.Way.is_first(w), x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, R.Gives(y0, hs),
    m => go.at(w, c, e, fs, Dr.Abs.count(b), t, sl, List.reverse(&2, Fl.Atom, as), x, env, gs, hs, xs, us, ys, p, y0, held(b, x, env), fc, ha, ht, k, de, df,
      (%Equal.sym(List<&2, Dr.Sym>, G.Names(t, Lo(T.Way.is_first(w)), Hi(T.Way.is_first(w), Dr.Abs.count(b))), G.Names(Dr.Abs.tab(b), Lo(T.Way.is_first(w)), Hi(T.Way.is_first(w), Dr.Abs.count(b))), en) : Fi.Few(R.Cx.defs(x), p, _, held(b, x, env)); fw),
      first.le(Dr.Env.atoms(~limits, t0, e0), as, bs, G.atoms(b), Dr.Abs.count(b), R.Cx.env(x), env, y0, ea, count.of(b), m, l0), l2, l3))

# a template with no name missing. All the parts are variables, so that nothing visits e0
def made.is(+fs: List<&2, Dr.Fr>, +sn: List<&2, Dr.Seen>, +as: List<&2, Fl.Atom>, +t: Dr.Tab, +w: Fl.Way, +c: Cd.Code, +e: List<&2, Dr.Sym>, +n: Nat, +sl: Bool) ->
  {Dr.Go.made(Dr.AbsFrs{fs, Dr.Abs{sn, as, t, None{}, True{}}}, w, c, e, n, sl) == Dr.Made.ok{Dr.Tpl{w, Dr.Body.go{c, e, fs, n}, t, sl}, List.reverse(&2, Fl.Atom, as)} : Dr.Made}:
  {==}

def go.made(~limits: Cfg.Limits, a: Dr.AbsFrs, +b: Dr.Abs, +w: Fl.Way, +c: Cd.Code, +e: List<&2, Dr.Sym>, +sl: Bool, +t0: Dr.Tab, +e0: List<&2, Dr.Sym>, +x: R.Cx, +env: Fl.Val, -r: D.Rho(), -q: Maybe<&2, D.Rho()>, +gs: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, +xs: Cd.Val, +y0: Cd.Val, +fc: Nat,
  h: WholeOut(a, b, T.Way.is_first(w), x, env, r, q, gs, hs, xs, e, Nat.add(fc, held(b, x, env))),
  g: W.Le(Hi(T.Way.is_first(w), Dr.Abs.count(b)), G.vals(b)) -> G.Frs(a, b, Lo(T.Way.is_first(w)), Hi(T.Way.is_first(w), Dr.Abs.count(b))),
  l0: W.Le(Wi.size(Dr.Env.atoms(~limits, t0, e0), R.Cx.env(x), env), W.cost(y0)), l3: W.Le(Nat.add(fc, Sp.Frames.words(gs)), Sp.Frames.words(hs))) ->
  T.Made.jumps(T.Made.kept(~limits, Dr.Go.made(a, w, c, e, Dr.Abs.count(b), sl), t0, e0), T.Way.is_first(w), x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, R.Gives(y0, hs)):
  match a:
    case Dr.AbsFrs{+fs, Dr.Abs{+sn, +as, +t, None{}, True{}}}:
      (+us, (+ys, ((ha, (ht, l2)), (+p, (_, (k, (_, (de, (df, (fw, lv)))))))))) = h
      %Equal.sym(Dr.Made, Dr.Go.made(Dr.AbsFrs{fs, Dr.Abs{sn, as, t, None{}, True{}}}, w, c, e, Dr.Abs.count(b), sl), Dr.Made.ok{Dr.Tpl{w, Dr.Body.go{c, e, fs, Dr.Abs.count(b)}, t, sl}, List.reverse(&2, Fl.Atom, as)}, made.is(fs, sn, as, t, w, c, e, Dr.Abs.count(b), sl)) : T.Made.jumps(T.Made.kept(~limits, _, t0, e0), T.Way.is_first(w), x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, R.Gives(y0, hs))
      go.full(~limits, fs, sn, as, t, b, w, c, e, sl, t0, e0, x, env, r, gs, hs, xs, y0, fc, us, ys, p, ha, ht, l2, k, de, df, fw, g(lv), l0, l3)
    case Dr.AbsFrs{_, Dr.Abs{_, _, _, Some{_}, True{}}}:
      (_, (_, (_, d))) = h
      d
    case Dr.AbsFrs{_, Dr.Abs{_, _, _, None{}, False{}}}:
      Unit{}
    case Dr.AbsFrs{_, Dr.Abs{_, _, _, Some{_}, False{}}}:
      Unit{}

def whole.more(+b: Dr.Abs, +hole: Bool, +x: R.Cx, +env: Fl.Val, -gs: List<&2, Cd.Frame>, -hs: List<&2, Cd.Frame>, -xs: Cd.Val, +e: List<&2, Dr.Sym>, -fs: List<&2, Dr.Fr>, +p: D.Rho(), +p2: D.Rho(), +l: L.Less(p, p2), h: R.P2(R.Is(D.Syms.den(R.Cx.defs(x), p, e), xs), Firsts(b, hole, x, env, p)),
  g: L.FramesAre(D.Frs.den(R.Cx.defs(x), p2, fs, gs), hs)) -> Whole(b, hole, x, env, gs, hs, xs, e, fs, p2):
  (a, (c, d)) = h
  (L.syms(R.Cx.defs(x), p, p2, l, e, xs, a), (g, (Fi.few.more(R.Cx.defs(x), p, p2, l, G.Names(Dr.Abs.tab(b), Lo(hole), Hi(hole, Dr.Abs.count(b))), held(b, x, env), held(b, x, env), W.le.refl(held(b, x, env)), c), d)))

# the frames, after the environment
def frs.then(a: Dr.AbsFrs, +b: Dr.Abs, +e: List<&2, Dr.Sym>, +x: R.Cx, +env: Fl.Val, -r: D.Rho(), +hole: Bool, +q: Maybe<&2, D.Rho()>, -w2: Nat, +gs: List<&2, Cd.Frame>, -hs: List<&2, Cd.Frame>, -xs: Cd.Val,
  h: A.Out(b, p => R.P2(R.Is(D.Syms.den(R.Cx.defs(x), p, e), xs), Firsts(b, hole, x, env, p)), x, env, r, hole, q, held(b, x, env)),
  f: @+q2: Maybe<&2, D.Rho()> -> A.Out(b, p => A.Any(p), x, env, r, hole, q2, held(b, x, env)) -> F.FrsOut(a, x, env, r, hole, q2, gs, hs, w2)) -> WholeOut(a, b, hole, x, env, r, q, gs, hs, xs, e, w2):
  match a:
    case Dr.AbsFrs{+fs, +c}:
      A.then(b, c, p => R.P2(R.Is(D.Syms.den(R.Cx.defs(x), p, e), xs), Firsts(b, hole, x, env, p)), p => L.FramesAre(D.Frs.den(R.Cx.defs(x), p, fs, gs), hs), p => Whole(b, hole, x, env, gs, hs, xs, e, fs, p), x, env, r, hole, q, held(b, x, env), w2, h, f,
        p => p2 => l => i => j => whole.more(b, hole, x, env, gs, hs, xs, e, fs, p, p2, l, i, j))

def go.env(~limits: Cfg.Limits, a: Dr.AbsSyms, +t: Dr.Tab, +w: Fl.Way, +c: Cd.Code, +fs: List<&2, Dr.Fr>, +sl: Bool, +e0: List<&2, Dr.Sym>, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +tk: R.TabOk(t, x, env, r), +q: Maybe<&2, D.Rho()>, -w1: Nat, +gs: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, +xs: Cd.Val, +y0: Cd.Val,
  h: A.SymsOut(a, x, env, r, T.Way.is_first(w), q, xs, w1), +hf: L.FramesAre(D.Frs.den(R.Cx.defs(x), r, fs, gs), hs), l0: W.Le(Wi.size(Dr.Env.atoms(~limits, t, e0), R.Cx.env(x), env), W.cost(y0))) ->
  T.Made.jumps(T.Made.kept(~limits, Dr.Go.made.env(~limits, a, t, w, c, fs, sl), t, e0), T.Way.is_first(w), x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, R.Gives(y0, hs)):
  match a:
    case Dr.AbsSyms{+e, +b}:
      go.made(~limits, Dr.Abs.frs(~limits, t, fs, Dr.Mark.some{}, b), b, w, c, e, sl, t, e0, x, env, r, q, gs, hs, xs, y0, F.cost(fs, R.Cx.defs(x), r),
        frs.then(Dr.Abs.frs(~limits, t, fs, Dr.Mark.some{}, b), b, e, x, env, r, T.Way.is_first(w), q, Nat.add(F.cost(fs, R.Cx.defs(x), r), held(b, x, env)), gs, hs, xs, first.out(b, p => R.Is(D.Syms.den(R.Cx.defs(x), p, e), xs), x, env, r, T.Way.is_first(w), q, w1, h),
          q2 => o => F.frs.ok(~limits, fs, t, Dr.Mark.some{}, b, x, env, r, T.Way.is_first(w), tk, q2, held(b, x, env), gs, hs, hf, o)),
        l => G.frs.grew(~limits, fs, t, Dr.Mark.some{}, b, Lo(T.Way.is_first(w)), Hi(T.Way.is_first(w), Dr.Abs.count(b)), l), l0, F.frs.words(fs, R.Cx.defs(x), r, gs, hs, hf))

# the words of the values that K held, by those of the list that they make
def env.size(~limits: Cfg.Limits, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +e0: List<&2, Dr.Sym>, +ys: Cd.Val, h0: R.Is(D.Syms.den(R.Cx.defs(x), r, e0), ys)) -> W.Le(Wi.size(Dr.Env.atoms(~limits, t, e0), R.Cx.env(x), env), W.cost(ys)):
  %Equal.sym(List<&2, Fl.Atom>, Dr.Env.atoms(~limits, t, e0), List.reverse(&2, Fl.Atom, Dr.AbsSyms.atoms(Dr.Abs.syms(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, False{}, e0, Dr.Abs.start()))), Fu.atoms.is(~limits, t, e0)) : W.Le(Wi.size(_, R.Cx.env(x), env), W.cost(ys))
  %Equal.sym(Nat, Wi.size(List.reverse(&2, Fl.Atom, Dr.AbsSyms.atoms(Dr.Abs.syms(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, False{}, e0, Dr.Abs.start()))), R.Cx.env(x), env), Wi.size(Dr.AbsSyms.atoms(Dr.Abs.syms(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, False{}, e0, Dr.Abs.start())), R.Cx.env(x), env), Wi.size.rev(Dr.AbsSyms.atoms(Dr.Abs.syms(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, False{}, e0, Dr.Abs.start())), R.Cx.env(x), env)) : W.Le(_, W.cost(ys))
  W.le.to(Wi.size(Dr.AbsSyms.atoms(Dr.Abs.syms(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, False{}, e0, Dr.Abs.start())), R.Cx.env(x), env), Nat.add(W.cost(ys), 0n), W.cost(ys),
    atoms.size(Dr.Abs.syms(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, False{}, e0, Dr.Abs.start()), x, env, r, False{}, Some{Nil{}}, ys, Nat.add(W.cost(ys), 0n),
      S.syms.ok(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, False{}, e0, Dr.Abs.start(), x, env, r, False{}, h, Some{Nil{}}, 0n, ys, h0, M.start.none(x, env, r))), Kt.add.zero(W.cost(ys)))

# n: how deep the visit may go. The number itself is large, so the proof is about any one
def go.any(~limits: Cfg.Limits, +n: Nat, +t: Dr.Tab, +w: Fl.Way, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +sl: Bool, +e0: List<&2, Dr.Sym>, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +tk: R.TabOk(t, x, env, r), +gs: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, +xs: Cd.Val, +ys: Cd.Val,
  he: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +hf: L.FramesAre(D.Frs.den(R.Cx.defs(x), r, fs, gs), hs), l0: W.Le(Wi.size(Dr.Env.atoms(~limits, t, e0), R.Cx.env(x), env), W.cost(ys))) ->
  T.Made.jumps(T.Made.kept(~limits, Dr.Go.made.env(~limits, Dr.Abs.syms(~limits, n, t, False{}, e, T.Way.abs(w)), t, w, c, fs, sl), t, e0), T.Way.is_first(w), x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, R.Gives(ys, hs)):
  go.env(~limits, Dr.Abs.syms(~limits, n, t, False{}, e, T.Way.abs(w)), t, w, c, fs, sl, e0, x, env, r, tk, Some{Nil{}}, Nat.add(W.cost(xs), 0n), gs, hs, xs, ys,
    S.syms.ok(~limits, n, t, False{}, e, T.Way.abs(w), x, env, r, T.Way.is_first(w), tk, Some{Nil{}}, 0n, xs, he, start.way(w, x, env, r)), hf, l0)

def T.go.ok(limits, t, x, env, r, h, w, c, e, xs, he, sl, fs, gs, hs, hf, e0, ys, h0):
  +tk = {h : R.TabOk(t, x, env, r)}
  %Equal.sym(Dr.Made, Dr.Go.tpl(~limits, t, w, T.Way.abs(w), c, e, fs, sl), Dr.Go.made.env(~limits, Dr.Abs.syms(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, False{}, e, T.Way.abs(w)), t, w, c, fs, sl), Fu.go.is(~limits, t, w, T.Way.abs(w), c, e, fs, sl)) :
    T.Made.jumps(T.Made.kept(~limits, _, t, e0), T.Way.is_first(w), x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, R.Gives(ys, hs))
  go.any(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, w, c, e, fs, sl, e0, x, env, r, tk, gs, hs, xs, ys, he, hf, env.size(~limits, t, x, env, r, tk, e0, ys, h0))
