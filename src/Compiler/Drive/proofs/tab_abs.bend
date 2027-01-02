# Drive: the template of some symbols
# ===================================
#
# Dr.Abs.syms goes through the symbols of a state and makes names of a template for them.
# Out says what is known of what it has so far: the values that the block captures are at
# the atoms, they have at most as many words as the visited symbols, and when no name is
# missing, the names of the template stand for what those of the state stand for.
#
# The past q of a run is what the names of the template stood for at its start: they stand
# for more at its end (Past). A run that starts when a name is missing has no past: it can
# not end well.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_less.bend as L
import ./tab_names.bend as N
import ./tab_nat.bend as W
import ./tab_tpl.bend as P
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/lin.bend as L1
import ./tab_view.bend as Tab
import ./tab_ix.bend as Tab2
import ./tab_kit.bend as Tab3
import ./terms.bend as Te

# What is known
# -------------

# each name that was visited stands for the same as its symbol
def Seens(sn: List<&2, Dr.Seen>, -kd: List<&2, Cd.Def>, -r: D.Rho(), -p: D.Rho()) -> Data:
  match sn:
    case Nil{}:
      Unit
    case Con{Dr.Seen{i, s}, rest}:
      K1.P2(Sigma<&2, &2, Cd.Val, v => K1.P2(R.Is(D.Rho.at(r, i), v), R.Is(D.Sym.den(kd, p, s), v))>, Seens(rest, kd, r, p))

# the values us, which are ys in K, are at the atoms as, the last one first; none is a list,
# and a cell needs at most w words for them
def Held(-as: List<&2, Fl.Atom>, -x: R.Cx, -env: Fl.Val, -us: Fl.Val, -ys: Cd.Val, -w: Nat) -> Data:
  K1.P3(R.Atoms.are(R.Cx.env(x), env, List.reverse(&2, Fl.Atom, as), us, ys), K1.Yes(Ks.Val.are_terms(ys)), W.Le(D.Held.size(ys), w))

def Past(q: Maybe<&2, D.Rho()>, p: D.Rho()) -> Data:
  match q:
    case Some{q0}:
      L.Less(q0, p)
    case None{}:
      Empty

# G: what else is known of the names
def Rest(ok: Bool, ms: Maybe<&2, Nat>, -sn: List<&2, Dr.Seen>, -t: Dr.Tab, -G: D.Rho() -> Data, -x: R.Cx, -r: D.Rho(), -hole: Bool, -us: Fl.Val, -ys: Cd.Val, -q: Maybe<&2, D.Rho()>) -> Data:
  match ok ms:
    case True{} None{}:
      Sigma<&2, &2, D.Rho(), p => K1.P4(Past(q, p), P.TabIs(t, hole, R.Cx.defs(x), us, ys, p), Seens(sn, R.Cx.defs(x), r, p), G(p))>
    case True{} Some{i}:
      R.Named(r, i)
    case False{} _:
      Unit

def Out(b: Dr.Abs, -G: D.Rho() -> Data, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, -q: Maybe<&2, D.Rho()>, -w: Nat) -> Data:
  match b:
    case Dr.Abs{sn, as, t, ms, ok}:
      Sigma<&2, &2, Fl.Val, us => Sigma<&2, &2, Cd.Val, ys => K1.P2(Held(as, x, env, us, ys, w), Rest(ok, ms, sn, t, G, x, r, hole, us, ys, q))>>

def Any(-p: D.Rho()) -> Data:
  Unit

# the symbols ss of the template stand for xs
def SymsOut(a: Dr.AbsSyms, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, -q: Maybe<&2, D.Rho()>, -xs: Cd.Val, -w: Nat) -> Data:
  match a:
    case Dr.AbsSyms{ss, b}:
      Out(b, p => R.is.defs2(x, p, ss, xs), x, env, r, hole, q, w)

# One run after another
# ---------------------

def past.trans(q: Maybe<&2, D.Rho()>, +p: D.Rho(), +p2: D.Rho(), h: Past(q, p), l: L.Less(p, p2)) -> Past(q, p2):
  match q:
    case Some{q0}:
      L.less.trans(q0, p, p2, h, l)
    case None{}:
      h

# the same end, with another past and other facts
def post(b: Dr.Abs, -G: D.Rho() -> Data, -H: D.Rho() -> Data, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, -q: Maybe<&2, D.Rho()>, -q2: Maybe<&2, D.Rho()>, -w: Nat, h: Out(b, G, x, env, r, hole, q, w),
  k: @+p: D.Rho() -> @+l: Past(q, p) -> G(p) -> K1.P2(Past(q2, p), H(p))) -> Out(b, H, x, env, r, hole, q2, w):
  match b:
    case Dr.Abs{sn, _, t, None{}, True{}}:
      (us, (ys, (a, (+p, (l, (d, (s, g))))))) = h
      (us, (ys, (a, (p, {\{Tuple: a2 => e => (a2, (d, (s, e))); \{}} : @z2: K1.P2(Past(q2, p), H(p)) -> K1.P4(Past(q2, p), P.TabIs(t, hole, R.Cx.defs(x), us, ys, p), Seens(sn, R.Cx.defs(x), r, p), H(p))}(k(p, l, g))))))
    case Dr.Abs{_, _, _, Some{_}, True{}}:
      h
    case Dr.Abs{_, _, _, _, False{}}:
      h

# more words
def weak(b: Dr.Abs, -G: D.Rho() -> Data, -H: D.Rho() -> Data, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, -q: Maybe<&2, D.Rho()>, +w: Nat, +w2: Nat, l: W.Le(w, w2), h: Out(b, G, x, env, r, hole, q, w),
  k: @+p: D.Rho() -> G(p) -> H(p)) -> Out(b, H, x, env, r, hole, q, w2):
  match b:
    case Dr.Abs{_, _, _, None{}, True{}}:
      (us, (+ys, ((a, (b, c)), (+p, (m, (d, (s, g))))))) = h
      (us, (ys, ((a, (b, K1.le.trans(D.Held.size(ys), w, w2, c, l))), (p, (m, (d, (s, k(p, g))))))))
    case Dr.Abs{_, _, _, Some{_}, True{}}:
      (us, (+ys, ((a, (b, c)), g))) = h
      (us, (ys, ((a, (b, K1.le.trans(D.Held.size(ys), w, w2, c, l))), g)))
    case Dr.Abs{_, _, _, _, False{}}:
      (us, (+ys, ((a, (b, c)), g))) = h
      (us, (ys, ((a, (b, K1.le.trans(D.Held.size(ys), w, w2, c, l))), g)))

# a run f from the state b, which ends with c
def then(b: Dr.Abs, c: Dr.Abs, -G: D.Rho() -> Data, -H: D.Rho() -> Data, -I: D.Rho() -> Data, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, +q: Maybe<&2, D.Rho()>, -w: Nat, -w2: Nat, h: Out(b, G, x, env, r, hole, q, w),
  f: @+q2: Maybe<&2, D.Rho()> -> Out(b, p => Any(p), x, env, r, hole, q2, w) -> Out(c, H, x, env, r, hole, q2, w2), g: @+p: D.Rho() -> @+p2: D.Rho() -> @+l: L.Less(p, p2) -> G(p) -> H(p2) -> I(p2)) -> Out(c, I, x, env, r, hole, q, w2):
  match b:
    case Dr.Abs{_, _, _, None{}, True{}}:
      (us, (ys, (a, (+p, (l, (d, (s, i))))))) = h
      post(c, H, I, x, env, r, hole, Some{p}, q, w2, f(Some{p}, (us, (ys, (a, (p, (L.less.refl(p), (d, (s, Unit{})))))))), p2 => m => j => (past.trans(q, p, p2, l, m), g(p, p2, m, i, j)))
    case Dr.Abs{_, _, _, Some{_}, True{}}:
      post(c, H, I, x, env, r, hole, None{}, q, w2, f(None{}, h), p2 => m => j => Empty.absurd(K1.P2(Past(q, p2), I(p2)), m))
    case Dr.Abs{_, _, _, _, False{}}:
      post(c, H, I, x, env, r, hole, None{}, q, w2, f(None{}, h), p2 => m => j => Empty.absurd(K1.P2(Past(q, p2), I(p2)), m))

# One more name
# -------------

def seens.less(sn: List<&2, Dr.Seen>, +kd: List<&2, Cd.Def>, -r: D.Rho(), +p: D.Rho(), +q: D.Rho(), +l: L.Less(p, q), h: Seens(sn, kd, r, p)) -> Seens(sn, kd, r, q):
  match sn:
    case Nil{}:
      Unit{}
    case Con{Dr.Seen{_, s}, rest}:
      ((v, (a, b)), g) = h
      ((v, (a, L.sym(kd, p, q, l, s, v, b))), seens.less(rest, kd, r, p, q, l, g))

# what the name of the last entry stands for
def last.at(-m: Nat, +p: D.Rho(), +y: Cd.Val, e: {m == D.Rho.length(p) : Nat}) -> R.Is(D.Rho.at(D.Rho.snoc(p, Some{y}), m), y):
  %Equal.sym(Nat, m, D.Rho.length(p), e) : R.Is(D.Rho.at(D.Rho.snoc(p, Some{y}), _), y)
  N.rho.last(p, Some{y})

# the symbol s stands for y
def Named(-s: Dr.Sym, -x: R.Cx, -y: Cd.Val, -p: D.Rho()) -> Data:
  R.is.defs(x, p, s, y)

# a new name for the name i of the state, which stands for y, as its node nd does
def add.ok(+sn: List<&2, Dr.Seen>, -as: List<&2, Fl.Atom>, t: Dr.Tab, ms: Maybe<&2, Nat>, ok: Bool, -i: Nat, +nd: Dr.Node, +so: Dr.Sort, +x: R.Cx, -env: Fl.Val, -r: D.Rho(), +hole: Bool, +q: Maybe<&2, D.Rho()>, -w: Nat, +y: Cd.Val, hy: R.Is(D.Rho.at(r, i), y),
  h: Out(Dr.Abs{sn, as, t, ms, ok}, p => R.Is(D.Node.den(R.Cx.defs(x), p, nd), y), x, env, r, hole, q, w)) ->
  Out(Dr.Abs{Con{Dr.Seen{i, Dr.Tab.next(t)}, sn}, as, Dr.Tab.add(t, Dr.Ent{None{}, nd, Dr.Node.sort(nd, so, t), None{}}), ms, ok}, p => Named(Dr.Tab.next(t), x, y, p), x, env, r, hole, q, w):
  match t ms ok:
    case Dr.Tab{+es, +m, +n} None{} True{}:
      (us, (+ys, (a, (+p, (l, (+d, (s, g))))))) = h
      -t6 = D.Ents.are_right(es, m, n)
      +t4 = D.Ix.list(es, m)
      +t2 = D.Rho.snoc(p, Some{y})
      +t1 = Dr.Node.sort(nd, so, Dr.Tab{es, m, n})
      -t7 = Dr.Sort.is_eq(t1, Dr.Node.sort(nd, t1, Dr.Tab{es, m, n}))
      +t5: Dr.Ent = Dr.Ent{None{}, nd, t1, None{}}
      +e = {last.at(m, p, y, P.tab.length(es, m, n, hole, R.Cx.defs(x), us, ys, p, d)) : R.Is(D.Rho.at(t2, m), y)}
      (us, (ys, (a, (t2, (past.trans(q, p, t2, l, N.less.snoc(p, Some{y})),
        ((+e = {t5 : Dr.Ent}; +t3 = Dr.Ix.set(es, m, e); +so2 = t1; %Equal.sym(List<&2, Dr.Ent>, D.Ix.list(t3, 1n+m), Con{e, t4}, Tab.list.push(es, m, e)) : P.TabIs.of(_, D.Ents.are_right(t3, 1n+m, n), 1n+m, n, hole, R.Cx.defs(x), us, ys, t2); %Equal.sym(Maybe<&2, Dr.Ent>, Dr.Ix.get(t3, m), Some{e}, Tab2.set.at(es, m, e)) : P.TabIs.of(Con{e, t4}, D.Ent.right(_, t3, m, n, j => D.Ents.are_right(t3, m, j)), 1n+m, n, hole, R.Cx.defs(x), us, ys, t2); %Tab.sort.same(nd, so2, es, t3, m, n, n, Equal.sym(List<&2, Dr.Ent>, D.Ix.list(t3, m), t4, Tab.list.other(es, m, e, m, K1.le.refl(m)))) : P.TabIs.of(Con{e, t4}, Bool.and(Dr.Sort.is_eq(so2, _), D.Ents.are_right(t3, m, n)), 1n+m, n, hole, R.Cx.defs(x), us, ys, t2); %Equal.sym(Bool, D.Ents.are_right(t3, m, n), t6, Tab.right.agree(t3, es, m, n, Tab.agree.set(es, m, e, m, K1.le.refl(m)))) : P.TabIs.of(Con{e, t4}, Bool.and(Dr.Sort.is_eq(so2, Dr.Node.sort(nd, so2, Dr.Tab{es, m, n})), _), 1n+m, n, hole, R.Cx.defs(x), us, ys, t2); {\{Tuple: \{Tuple: e1 => \{Tuple: e2 => \{Tuple: e3 => e4 => \{Tuple: a => \{Tuple: b => c => (((%e1 : {t2 == D.Rho.snoc(_, D.Node.den(R.Cx.defs(x), _, nd)) : D.Rho()}; (%Equal.sym(Maybe<&2, Cd.Val>, D.Node.den(R.Cx.defs(x), p, nd), Some{y}, g) : {t2 == D.Rho.snoc(p, _) : D.Rho()}; {==})), (Equal.trans(Nat, 1n+m, 1n+D.Rho.length(p), D.Rho.length(t2), (%e2 : {1n+m == 1n+_ : Nat}; {==}), Equal.sym(Nat, D.Rho.length(t2), 1n+D.Rho.length(p), N.rho.snoc.length(p, Some{y}))), (e3, e4))), (K1.and.i(t7, t6, P.sort.again(nd, so, Dr.Tab{es, m, n}), a), ({\{False: _ => h2 => {==}; \{True: \{Nil: h2 => K1.ff(K1.Yes(D.Ents.hole([t5])), h2); \{Con: _ => _ => h2 => h2; \{}}}; \{}}} : @hole2: Bool -> @es2: List<&2, Dr.Ent> -> @h2: K1.Yes(Bool.or(Bool.not(hole2), D.Ents.hole(es2))) -> K1.Yes(Bool.or(Bool.not(hole2), D.Ents.hole(Con{t5, es2})))}(hole, t4, b), c))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h3: P.TabIs.of(t4, t6, m, n, hole, R.Cx.defs(x), us, ys, p) -> P.TabIs.of(Con{t5, t4}, Bool.and(t7, t6), 1n+m, n, hole, R.Cx.defs(x), us, ys, t2)}(d)), (((y, (hy, e)), seens.less(sn, R.Cx.defs(x), r, p, t2, N.less.snoc(p, Some{y}), s)), e)))))))
    case t0 Some{_} True{}:
      h
    case t0 ms0 False{}:
      h

# the value u at the atom a is one more captured value
def held.more(+as: List<&2, Fl.Atom>, +a: Fl.Atom, +x: R.Cx, +env: Fl.Val, +us: Fl.Val, +ys: Cd.Val, +w: Nat, +u: Fl.Val, +v: Cd.Val, h: Held(as, x, env, us, ys, w), e: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, d: R.is.den(x, u, v), +c: K1.Yes(Ks.Val.is_term(v))) ->
  Held(Con{a, as}, x, env, Fl.Val.snoc(us, u), Cd.Val.snoc(ys, v), Nat.add(W.one(v), w)):
  ((i, j), (k, l)) = h
  ((%Equal.sym(List<&2, Fl.Atom>, List.reverse(&2, Fl.Atom, Con{a, as}), List.append(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as), [a]), P.rev.con(a, as)) : R.Atoms.are(R.Cx.env(x), env, _, Fl.Val.snoc(us, u), Cd.Val.snoc(ys, v));
      P.atoms.snoc(List.reverse(&2, Fl.Atom, as), a, R.Cx.env(x), env, us, ys, u, v, i, j, e, d)),
    (P.terms.snoc(ys, v, k, c),
      K1.le.trans(D.Held.size(Cd.Val.snoc(ys, v)), Nat.add(1n+W.own(v), D.Held.size(ys)), Nat.add(W.one(v), w), W.size.snoc(ys, v), L1.le.sum(1n+W.own(v), W.one(v), D.Held.size(ys), w, L1.eq.le(1n+W.own(v), W.one(v), Equal.sym(Nat, W.one(v), 1n+W.own(v), W.one.term(v, c))), l))))

# the sort of a value that a block captures fits
def Sorts(so: Dr.Sort, u: Fl.Val) -> Data:
  K1.Yes(D.Sort.has(so, Some{u}))

# a new name for the name i of the state, whose value is at the atom a
def capture.ok(+sn: List<&2, Dr.Seen>, +as: List<&2, Fl.Atom>, t: Dr.Tab, ms: Maybe<&2, Nat>, ok: Bool, -i: Nat, +a: Fl.Atom, +so: Dr.Sort, +x: R.Cx, +env: Fl.Val, -r: D.Rho(), +hole: Bool, +q: Maybe<&2, D.Rho()>, +w: Nat, +y: Cd.Val, hy: R.Is(D.Rho.at(r, i), y),
  +u: Fl.Val, +e: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, +d: R.is.den(x, u, y), +c: K1.Yes(Ks.Val.is_term(y)), +k: Sorts(so, u), h: Out(Dr.Abs{sn, as, t, ms, ok}, p => Any(p), x, env, r, hole, q, w)) ->
  Out(Dr.Abs{Con{Dr.Seen{i, Dr.Tab.next(t)}, sn}, Con{a, as}, Dr.Tab.new(t, Dr.Node.any{}, so, None{}), ms, ok}, p => Named(Dr.Tab.next(t), x, y, p), x, env, r, hole, q, Nat.add(W.one(y), w)):
  match t ms ok:
    case Dr.Tab{+es, +m, +n} None{} True{}:
      (+us, (+ys, (b, (+p, (l, (+f, (s, _))))))) = h
      +t14 = P.stand.snoc(hole, ys, y)
      +t13 = P.tab.eval(es, m, n, hole, R.Cx.defs(x), us, ys, p, f)
      -t11 = D.Ents.are_right(es, m, n)
      +t10 = Cd.Val.snoc(ys, y)
      +t9 = P.Gets(hole, us)
      +t8 = Fl.Val.snoc(us, u)
      +t6 = P.Stand(hole, t10)
      +t5 = D.Ix.list(es, m)
      +t4 = Fl.Val.snoc(t9, u)
      +t3 = P.Stand(hole, ys)
      -t12 = D.Rho.snoc(t3, Some{y})
      +t2 = D.Ents.eval(R.Cx.defs(x), t5, t6)
      +t1 = D.Rho.snoc(D.Ents.eval(R.Cx.defs(x), t5, P.Stand(hole, Cd.Val.snoc(ys, y))), Some{y})
      +p2 = t1
      +g = {(%Equal.sym(D.Rho(), p, D.Ents.eval(R.Cx.defs(x), t5, t3), t13) : L.Less(_, t1); L.less.trans(D.Ents.eval(R.Cx.defs(x), t5, t3), t2, t1, P.eval.less(t5, R.Cx.defs(x), t3, t6, (%Equal.sym(D.Rho(), t6, t12, t14) : L.Less(t3, _); N.less.snoc(t3, Some{y}))), N.less.snoc(t2, Some{y}))) : L.Less(p, t1)}
      +j = {last.at(m, t2, y,
          P.next.length(t5, hole, R.Cx.defs(x), ys, y, m, p, t13, P.tab.length(es, m, n, hole, R.Cx.defs(x), us, ys, p, f))) : R.Is(D.Rho.at(t1, m), y)}
      (t8, (t10, (held.more(as, a, x, env, us, ys, w, u, y, b, e, d, c),
        (p2, (past.trans(q, p, p2, l, g), ((+e = {Te.Ent.loc(n, so) : Dr.Ent}; +t7 = Dr.Ix.set(es, m, e); %Equal.sym(List<&2, Dr.Ent>, D.Ix.list(t7, 1n+m), Con{e, t5}, Tab.list.push(es, m, e)) : P.TabIs.of(_, D.Ents.are_right(t7, 1n+m, 1n+n), 1n+m, 1n+n, hole, R.Cx.defs(x), t8, t10, t1); %Equal.sym(Maybe<&2, Dr.Ent>, Dr.Ix.get(t7, m), Some{e}, Tab2.set.at(es, m, e)) : P.TabIs.of(Con{e, t5}, D.Ent.right(_, t7, m, 1n+n, j => D.Ents.are_right(t7, m, j)), 1n+m, 1n+n, hole, R.Cx.defs(x), t8, t10, t1); %Equal.sym(Bool, D.Ents.are_right(t7, m, n), t11, Tab.right.agree(t7, es, m, n, Tab.agree.set(es, m, e, m, K1.le.refl(m)))) : P.TabIs.of(Con{e, t5}, Bool.and(Nat.is_eq(1n+n, 1n+n), _), 1n+m, 1n+n, hole, R.Cx.defs(x), t8, t10, t1); {\{Tuple: \{Tuple: e1 => \{Tuple: e2 => \{Tuple: +e3 => e5 => \{Tuple: a => \{Tuple: b => c => (+e4 = {e5 : {n == D.Rho.length(t3) : Nat}}; (((%Equal.sym(Maybe<&2, Cd.Val>, D.Rho.at(t6, n), Some{y}, (%Equal.sym(Nat, n, D.Rho.length(t3), e4) : {D.Rho.at(t6, _) == Some{y} : Maybe<&2, Cd.Val>}; %Equal.sym(D.Rho(), t6, t12, t14) : {D.Rho.at(_, D.Rho.length(t3)) == Some{y} : Maybe<&2, Cd.Val>}; N.rho.last(t3, Some{y}))) : {t1 == D.Rho.snoc(t2, _) : D.Rho()}; {==}), (Equal.trans(Nat, 1n+m, 1n+D.Rho.length(t2), D.Rho.length(t1), (%P.next.length(t5, hole, R.Cx.defs(x), ys, y, m, p, e1, e2) : {1n+m == 1n+_ : Nat}; {==}), Equal.sym(Nat, D.Rho.length(t1), 1n+D.Rho.length(t2), N.rho.snoc.length(t2, Some{y}))), ((%Equal.sym(Fl.Val, P.Gets(hole, t8), t4, P.gets.snoc(hole, us, u)) : {1n+n == Fl.Val.length(_) : Nat}; (%Equal.sym(Nat, Fl.Val.length(t4), 1n+Fl.Val.length(t9), Tab3.snoc.length(t9, u)) : {1n+n == _ : Nat}; %e3 : {1n+n == 1n+_ : Nat}; {==})), (%Equal.sym(D.Rho(), t6, t12, t14) : {1n+n == D.Rho.length(_) : Nat}; (%Equal.sym(Nat, D.Rho.length(t12), 1n+D.Rho.length(t3), N.rho.snoc.length(t3, Some{y})) : {1n+n == _ : Nat}; %e4 : {1n+n == 1n+_ : Nat}; {==}))))), (K1.and.i(Nat.is_eq(n, n), t11, K1.eq.refl(n), a), (P.hole.loc(hole, n, so, None{}, t5, b), (%Equal.sym(Fl.Val, P.Gets(hole, t8), t4, P.gets.snoc(hole, us, u)) : K1.Yes(Bool.and(D.Sort.has(so, Fl.Val.at(_, n)), D.Ents.fit(t5, _))); K1.and.i(D.Sort.has(so, Fl.Val.at(t4, n)), D.Ents.fit(t5, t4), (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.at(t4, n), Some{u}, (%Equal.sym(Nat, n, Fl.Val.length(t9), e3) : {Fl.Val.at(t4, _) == Some{u} : Maybe<&2, Fl.Val>}; P.at.last(t9, u))) : K1.Yes(D.Sort.has(so, _)); k), P.fit.grow(t5, t9, t4, Tab3.snoc.more(t9, u), c))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h2: P.TabIs.of(t5, t11, m, n, hole, R.Cx.defs(x), us, ys, p) -> P.TabIs.of(Con{Te.Ent.loc(n, so), t5}, Bool.and(Nat.is_eq(1n+n, 1n+n), t11), 1n+m, 1n+n, hole, R.Cx.defs(x), t8, t10, t1)}(f)), (((y, (hy, j)), seens.less(sn, R.Cx.defs(x), r, p, p2, g, s)), j)))))))
    case t0 Some{_} True{}:
      (+us, (+ys, (b, g))) = h
      (Fl.Val.snoc(us, u), (Cd.Val.snoc(ys, y), (held.more(as, a, x, env, us, ys, w, u, y, b, e, d, c), g)))
    case t0 ms0 False{}:
      (+us, (+ys, (b, g))) = h
      (Fl.Val.snoc(us, u), (Cd.Val.snoc(ys, y), (held.more(as, a, x, env, us, ys, w, u, y, b, e, d, c), g)))

# Visits
# ------

# what to do for a symbol that stands for y
def Visits(v: Dr.Visit, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, -q: Maybe<&2, D.Rho()>, -w: Nat, -y: Cd.Val) -> Data:
  match v:
    case Dr.Visit.done{s, b}:
      Out(b, p => Named(s, x, y, p), x, env, r, hole, q, Nat.add(W.one(y), w))
    case Dr.Visit.con{a, b}:
      Sigma<&2, &2, Cd.Val, u => Sigma<&2, &2, Cd.Val, v => K1.P3({y == Cd.Val.con{u, v} : Cd.Val}, R.is.defs(x, r, a, u), R.is.defs(x, r, b, v))>>
    case Dr.Visit.node{i, nd, _}:
      K1.P2(R.Is(D.Rho.at(r, i), y), R.Is(D.Node.den(R.Cx.defs(x), r, nd), y))

def seen.ok(sn: List<&2, Dr.Seen>, +i: Nat, -s: Dr.Sym, -x: R.Cx, -r: D.Rho(), -p: D.Rho(), -y: Cd.Val, +hy: R.Is(D.Rho.at(r, i), y), h: Seens(sn, R.Cx.defs(x), r, p), e: {Dr.Seen.find(sn, i) == Some{s} : Maybe<&2, Dr.Sym>}) -> Named(s, x, y, p):
  match sn:
    case Nil{}:
      K1.none.some(Dr.Sym, Named(s, x, y, p), s, e)
    case Con{Dr.Seen{+j, +s2}, +rest}:
      ((+v, (a, b)), g) = h
      By.bool(Nat.is_eq(j, i), hit => @e2: {Dr.Seen.find.if(hit, s2, u => Dr.Seen.find(rest, i)) == Some{s} : Maybe<&2, Dr.Sym>} -> @f: (K1.Yes(hit) -> Named(s2, x, y, p)) -> Named(s, x, y, p), e2 => f => (%K1.some.inj(Dr.Sym, s2, s, e2) : Named(_, x, y, p); f({==})), e2 => f => seen.ok(rest, i, s, x, r, p, y, hy, g, e2))(e)(m => (%K1.some.inj(Cd.Val, v, y, (%hy : {Some{v} == _ : Maybe<&2, Cd.Val>}; Equal.sym(Maybe<&2, Cd.Val>, D.Rho.at(r, i), Some{v}, (%K1.eq.nat(j, i, m) : R.Is(D.Rho.at(r, _), v); a)))) : Named(s2, x, _, p); b))

def seen.out(b: Dr.Abs, +i: Nat, -s: Dr.Sym, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, -q: Maybe<&2, D.Rho()>, -w: Nat, -y: Cd.Val, hy: R.Is(D.Rho.at(r, i), y), e: {Dr.Abs.seen(b, i) == Some{s} : Maybe<&2, Dr.Sym>}, h: Out(b, p => Any(p), x, env, r, hole, q, w)) ->
  Out(b, p => Named(s, x, y, p), x, env, r, hole, q, w):
  match b:
    case Dr.Abs{+sn, _, _, None{}, True{}}:
      (us, (ys, (a, (p, (l, (d, (+g, _))))))) = h
      (us, (ys, (a, (p, (l, (d, (g, seen.ok(sn, i, s, x, r, p, y, hy, g, e))))))))
    case Dr.Abs{_, _, _, Some{_}, True{}}:
      h
    case Dr.Abs{_, _, _, _, False{}}:
      h

def out.miss(+sn: List<&2, Dr.Seen>, +as: List<&2, Fl.Atom>, +t: Dr.Tab, +ms: Maybe<&2, Nat>, +ok: Bool, +i: Nat, +so: Dr.Sort, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, -q: Maybe<&2, D.Rho()>, +w: Nat, +y: Cd.Val, hy: R.Is(D.Rho.at(r, i), y),
  h: Out(Dr.Abs{sn, as, t, ms, ok}, p => Any(p), x, env, r, hole, q, w)) -> Visits(Dr.Abs.miss(Dr.Abs{sn, as, t, ms, ok}, i, so), x, env, r, hole, q, w, y):
  +t2 = Dr.Tab.new(t, Dr.Node.any{}, so, None{})
  +t1 = Dr.Tab.next(t)
  weak(Dr.Abs{Con{Dr.Seen{i, t1}, sn}, as, t2, Dr.Miss.or(ms, i), ok}, p => Named(t1, x, y, p), p => Named(t1, x, y, p), x, env, r, hole, q, w, Nat.add(W.one(y), w),
    L1.le.up(W.one(y), w), {\{None: \{True: \{Tuple: us => \{Tuple: ys => \{Tuple: a => _ => (us, (ys, (a, (y, hy)))); \{}}; \{}}; \{}}; \{False: h2 => h2; \{}}}; \{Some: _ => \{True: h2 => h2; \{False: h2 => h2; \{}}}; \{}}} : @ms2: Maybe<&2, Nat> -> @ok2: Bool -> @h2: Out(Dr.Abs{sn, as, t, ms2, ok2}, p2 => Any(p2), x, env, r, hole, q, w) -> Out(Dr.Abs{Con{Dr.Seen{i, t1}, sn}, as, t2, Dr.Miss.or(ms2, i), ok2}, p => Named(t1, x, y, p), x, env, r, hole, q, w)}(ms, ok, h), p => g => g)

# the values of a pair or of a row, which a block can not capture unless they are built (bd)
def data.ok(bd: Bool, b: Dr.Abs, +i: Nat, -nd: Dr.Node, +so: Dr.Sort, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, -q: Maybe<&2, D.Rho()>, +w: Nat, +y: Cd.Val, hy: R.Is(D.Rho.at(r, i), y), d: R.Is(D.Node.den(R.Cx.defs(x), r, nd), y),
  h: Out(b, p => Any(p), x, env, r, hole, q, w)) -> Visits(Dr.Abs.data(bd, b, i, nd, so), x, env, r, hole, q, w, y):
  match bd b:
    case True{} Dr.Abs{+sn, +as, +t, +ms, +ok}:
      out.miss(sn, as, t, ms, ok, i, so, x, env, r, hole, q, w, y, hy, h)
    case False{} _:
      (hy, d)

def miss.any(b: Dr.Abs, +i: Nat, +so: Dr.Sort, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, -q: Maybe<&2, D.Rho()>, +w: Nat, +y: Cd.Val, hy: R.Is(D.Rho.at(r, i), y), h: Out(b, p => Any(p), x, env, r, hole, q, w)) ->
  Visits(Dr.Abs.miss(b, i, so), x, env, r, hole, q, w, y):
  match b:
    case Dr.Abs{+sn, +as, +t, +ms, +ok}:
      out.miss(sn, as, t, ms, ok, i, so, x, env, r, hole, q, w, y, hy, h)

# what has failed once is known no more
def fail.any(b: Dr.Abs, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, -q: Maybe<&2, D.Rho()>, +w: Nat, +y: Cd.Val, h: Out(b, p => Any(p), x, env, r, hole, q, w)) -> Visits(Dr.Abs.fail(b), x, env, r, hole, q, w, y):
  match b:
    case Dr.Abs{_, _, _, _, _}:
      (us, (+ys, ((a, (c, l)), _))) = h
      (us, (ys, ((a, (c, K1.le.trans(D.Held.size(ys), w, Nat.add(W.one(y), w), l, L1.le.up(W.one(y), w)))), Unit{})))

def capture.loc(b: Dr.Abs, +i: Nat, +j: Nat, +so: Dr.Sort, +x: R.Cx, +env: Fl.Val, -r: D.Rho(), +hole: Bool, +q: Maybe<&2, D.Rho()>, +w: Nat, +y: Cd.Val, hy: R.Is(D.Rho.at(r, i), y), c: K1.Yes(Ks.Val.is_clean(y)), s: R.Sorted(so, Some{Fl.Atom.loc{j}}, x, i, env, y),
  g: Sigma<&2, &2, Fl.Val, u => K1.P2({Fl.Val.at(env, j) == Some{u} : Maybe<&2, Fl.Val>}, R.is.den(x, u, y))>, h: Out(b, p => Any(p), x, env, r, hole, q, w)) -> Visits(Dr.Abs.capture(b, i, Fl.Atom.loc{j}, so), x, env, r, hole, q, w, y):
  match b:
    case Dr.Abs{+sn, +as, t, ms, ok}:
      (+u, (+e, d0)) = g
      +d = {d0 : R.is.den(x, u, y)}
      capture.ok(sn, as, t, ms, ok, i, Fl.Atom.loc{j}, so, x, env, r, hole, q, w, y, hy, u, e, d, N.clean.term(y, c), P.has.of(so, Fl.Atom.loc{j}, x, i, env, y, R.Cx.env(x), u, s, e, d), h)

# the entry e of the name i, which was not visited
def ent.ok(e: Dr.Ent, +bd: Bool, +b: Dr.Abs, +i: Nat, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +hole: Bool, +q: Maybe<&2, D.Rho()>, +w: Nat, +y: Cd.Val, +hy: R.Is(D.Rho.at(r, i), y), k: R.EntOk(e, x, i, env, r, y),
  h: Out(b, p => Any(p), x, env, r, hole, q, w)) -> Visits(Dr.Abs.ent(e, bd, b, i), x, env, r, hole, q, w, y):
  match e:
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.fun{_, _, _}, _, _}:
      (_, (_, (n, _))) = k
      (hy, n)
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.pap{_, _, _}, _, _}:
      (_, (_, (n, _))) = k
      (hy, n)
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.exp{_, _}, _, _}:
      (_, (_, (n, _))) = k
      (hy, n)
    case Dr.Ent{Some{Fl.Atom.imm{+u}}, Dr.Node.tup{_, _, _}, _, _}:
      (_, (d, _)) = k
      weak(b, p => Any(p), p => Named(Dr.Sym.imm{u}, x, y, p), x, env, r, hole, q, w, Nat.add(W.one(y), w), L1.le.up(W.one(y), w), h, p => g => d)
    case Dr.Ent{Some{Fl.Atom.imm{+u}}, Dr.Node.row{_}, _, _}:
      (_, (d, _)) = k
      weak(b, p => Any(p), p => Named(Dr.Sym.imm{u}, x, y, p), x, env, r, hole, q, w, Nat.add(W.one(y), w), L1.le.up(W.one(y), w), h, p => g => d)
    case Dr.Ent{Some{Fl.Atom.imm{+u}}, Dr.Node.ctor{_, _}, _, _}:
      (_, (d, _)) = k
      weak(b, p => Any(p), p => Named(Dr.Sym.imm{u}, x, y, p), x, env, r, hole, q, w, Nat.add(W.one(y), w), L1.le.up(W.one(y), w), h, p => g => d)
    case Dr.Ent{Some{Fl.Atom.imm{+u}}, Dr.Node.any{}, _, _}:
      (_, (d, _)) = k
      weak(b, p => Any(p), p => Named(Dr.Sym.imm{u}, x, y, p), x, env, r, hole, q, w, Nat.add(W.one(y), w), L1.le.up(W.one(y), w), h, p => g => d)
    case Dr.Ent{Some{Fl.Atom.imm{+u}}, Dr.Node.norm{_}, _, _}:
      (_, (d, _)) = k
      weak(b, p => Any(p), p => Named(Dr.Sym.imm{u}, x, y, p), x, env, r, hole, q, w, Nat.add(W.one(y), w), L1.le.up(W.one(y), w), h, p => g => d)
    case Dr.Ent{Some{Fl.Atom.imm{+u}}, Dr.Node.view{_, _}, _, _}:
      (_, (d, _)) = k
      weak(b, p => Any(p), p => Named(Dr.Sym.imm{u}, x, y, p), x, env, r, hole, q, w, Nat.add(W.one(y), w), L1.le.up(W.one(y), w), h, p => g => d)
    case Dr.Ent{Some{Fl.Atom.imm{+u}}, Dr.Node.two{_, _, _}, _, _}:
      (_, (d, _)) = k
      weak(b, p => Any(p), p => Named(Dr.Sym.imm{u}, x, y, p), x, env, r, hole, q, w, Nat.add(W.one(y), w), L1.le.up(W.one(y), w), h, p => g => d)
    case Dr.Ent{Some{Fl.Atom.imm{+u}}, Dr.Node.part{_, _, _}, _, _}:
      (_, (d, _)) = k
      weak(b, p => Any(p), p => Named(Dr.Sym.imm{u}, x, y, p), x, env, r, hole, q, w, Nat.add(W.one(y), w), L1.le.up(W.one(y), w), h, p => g => d)
    case Dr.Ent{Some{Fl.Atom.imm{+u}}, Dr.Node.rest{_, _}, _, _}:
      (_, (d, _)) = k
      weak(b, p => Any(p), p => Named(Dr.Sym.imm{u}, x, y, p), x, env, r, hole, q, w, Nat.add(W.one(y), w), L1.le.up(W.one(y), w), h, p => g => d)
    case Dr.Ent{Some{Fl.Atom.imm{+u}}, Dr.Node.tail{_, _, _}, _, _}:
      (_, (d, _)) = k
      weak(b, p => Any(p), p => Named(Dr.Sym.imm{u}, x, y, p), x, env, r, hole, q, w, Nat.add(W.one(y), w), L1.le.up(W.one(y), w), h, p => g => d)
    case Dr.Ent{Some{Fl.Atom.imm{+u}}, Dr.Node.open{_}, _, _}:
      (_, (d, _)) = k
      weak(b, p => Any(p), p => Named(Dr.Sym.imm{u}, x, y, p), x, env, r, hole, q, w, Nat.add(W.one(y), w), L1.le.up(W.one(y), w), h, p => g => d)
    case Dr.Ent{Some{Fl.Atom.imm{+u}}, Dr.Node.prim{_, _, _}, _, _}:
      (_, (d, _)) = k
      weak(b, p => Any(p), p => Named(Dr.Sym.imm{u}, x, y, p), x, env, r, hole, q, w, Nat.add(W.one(y), w), L1.le.up(W.one(y), w), h, p => g => d)
    case Dr.Ent{Some{Fl.Atom.imm{+u}}, Dr.Node.pick{_, _, _, _, _}, _, _}:
      (_, (d, _)) = k
      weak(b, p => Any(p), p => Named(Dr.Sym.imm{u}, x, y, p), x, env, r, hole, q, w, Nat.add(W.one(y), w), L1.le.up(W.one(y), w), h, p => g => d)
    case Dr.Ent{Some{Fl.Atom.loc{+j}}, _, +so, _}:
      (c, (d, (_, (s, _)))) = k
      capture.loc(b, i, j, so, x, env, r, hole, q, w, y, hy, c, s, N.vals.at(Fl.Val.at(env, j), R.Cx.env(x), y, d), h)
    case Dr.Ent{None{}, Dr.Node.fun{_, _, _}, _, _}:
      (_, (_, (n, _))) = k
      (hy, n)
    case Dr.Ent{None{}, Dr.Node.pap{_, _, _}, _, _}:
      (_, (_, (n, _))) = k
      (hy, n)
    case Dr.Ent{None{}, Dr.Node.exp{_, _}, _, _}:
      (_, (_, (n, _))) = k
      (hy, n)
    case Dr.Ent{None{}, Dr.Node.tup{+k0, +a, +c}, +so, _}:
      (_, (_, (n, _))) = k
      data.ok(bd, b, i, Dr.Node.tup{k0, a, c}, so, x, env, r, hole, q, w, y, hy, n, h)
    case Dr.Ent{None{}, Dr.Node.row{+vs}, +so, _}:
      (_, (_, (n, _))) = k
      data.ok(bd, b, i, Dr.Node.row{vs}, so, x, env, r, hole, q, w, y, hy, n, h)
    case Dr.Ent{None{}, Dr.Node.ctor{+k0, +vs}, +so, _}:
      (_, (_, (n, _))) = k
      data.ok(bd, b, i, Dr.Node.ctor{k0, vs}, so, x, env, r, hole, q, w, y, hy, n, h)
    case Dr.Ent{None{}, Dr.Node.part{_, _, _}, +so, _}:
      miss.any(b, i, so, x, env, r, hole, q, w, y, hy, h)
    case Dr.Ent{None{}, Dr.Node.tail{_, _, _}, +so, _}:
      miss.any(b, i, so, x, env, r, hole, q, w, y, hy, h)
    case Dr.Ent{None{}, Dr.Node.prim{_, _, _}, +so, _}:
      miss.any(b, i, so, x, env, r, hole, q, w, y, hy, h)
    case Dr.Ent{None{}, Dr.Node.pick{_, _, _, _, _}, +so, _}:
      miss.any(b, i, so, x, env, r, hole, q, w, y, hy, h)
    case Dr.Ent{None{}, Dr.Node.any{}, _, _}:
      fail.any(b, x, env, r, hole, q, w, y, h)
    case Dr.Ent{None{}, Dr.Node.norm{_}, _, _}:
      fail.any(b, x, env, r, hole, q, w, y, h)
    case Dr.Ent{None{}, Dr.Node.view{_, _}, _, _}:
      fail.any(b, x, env, r, hole, q, w, y, h)
    case Dr.Ent{None{}, Dr.Node.two{_, _, _}, _, _}:
      fail.any(b, x, env, r, hole, q, w, y, h)
    case Dr.Ent{None{}, Dr.Node.rest{_, _}, _, _}:
      fail.any(b, x, env, r, hole, q, w, y, h)
    case Dr.Ent{None{}, Dr.Node.open{_}, _, _}:
      fail.any(b, x, env, r, hole, q, w, y, h)

# a symbol that stands for y
def visit.ok(s: Dr.Sym, +t: Dr.Tab, +bd: Bool, +b: Dr.Abs, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +hole: Bool, +q: Maybe<&2, D.Rho()>, +w: Nat, +y: Cd.Val, +hy: R.is.defs(x, r, s, y), tk: R.TabOk(t, x, env, r), +h: Out(b, p => Any(p), x, env, r, hole, q, w)) ->
  Visits(Dr.Abs.visit(s, t, bd, b), x, env, r, hole, q, w, y):
  match s:
    case Dr.Sym.imm{+u}:
      weak(b, p => Any(p), p => Named(s, x, y, p), x, env, r, hole, q, w, Nat.add(W.one(y), w), L1.le.up(W.one(y), w), h, p => g => hy)
    case Dr.Sym.con{+a, +c}:
      N.con.look(D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, c), y, hy)
    case Dr.Sym.nam{+i}:
      By.maybe.of(Dr.Sym, Dr.Abs.seen(b, i), hit => Visits(Dr.Abs.nam(hit, t, bd, b, i), x, env, r, hole, q, w, y), e => By.bool(Dr.Abs.has_room(b), room => Visits(Dr.Abs.new(room, t, bd, b, i), x, env, r, hole, q, w, y), ent.ok(Dr.Tab.at(t, i), bd, b, i, x, env, r, hole, q, w, y, hy, N.tab.at(t, x, env, r, tk, i, y, hy), h), fail.any(b, x, env, r, hole, q, w, y, h)), +s2 => e => weak(b, p2 => Named(s2, x, y, p2), p2 => Named(s2, x, y, p2), x, env, r, hole, q, w, Nat.add(W.one(y), w), L1.le.up(W.one(y), w), seen.out(b, i, s2, x, env, r, hole, q, w, y, hy, e, h), p2 => g2 => g2))
