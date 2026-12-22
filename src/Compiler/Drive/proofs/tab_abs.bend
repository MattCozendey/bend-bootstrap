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
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./val_spec.bend as V
import ./tab_kit.bend as K
import ./tab_less.bend as L
import ./tab_names.bend as N
import ./tab_nat.bend as W
import ./tab_tpl.bend as P

# What is known
# -------------

# each name that was visited stands for the same as its symbol
def Seens(sn: List<&2, Dr.Seen>, -kd: List<&2, Cd.Def>, -r: D.Rho(), -p: D.Rho()) -> Data:
  match sn:
    case Nil{}:
      Unit
    case Con{Dr.Seen{i, s}, rest}:
      R.P2(Sigma<&2, &2, Cd.Val, v => R.P2(R.Is(D.Rho.at(r, i), v), R.Is(D.Sym.den(kd, p, s), v))>, Seens(rest, kd, r, p))

# the values us, which are ys in K, are at the atoms as, the last one first; none is a list,
# and a cell needs at most w words for them
def Held(-as: List<&2, Fl.Atom>, -x: R.Cx, -env: Fl.Val, -us: Fl.Val, -ys: Cd.Val, -w: Nat) -> Data:
  R.P3(R.Atoms.are(R.Cx.env(x), env, List.reverse(&2, Fl.Atom, as), us, ys), R.True(Ks.Val.are_terms(ys)), W.Le(D.Held.size(ys), w))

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
      Sigma<&2, &2, D.Rho(), p => R.P4(Past(q, p), P.TabIs(t, hole, R.Cx.defs(x), us, ys, p), Seens(sn, R.Cx.defs(x), r, p), G(p))>
    case True{} Some{i}:
      R.Named(r, i)
    case False{} _:
      Unit

def Out(b: Dr.Abs, -G: D.Rho() -> Data, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, -q: Maybe<&2, D.Rho()>, -w: Nat) -> Data:
  match b:
    case Dr.Abs{sn, as, t, ms, ok}:
      Sigma<&2, &2, Fl.Val, us => Sigma<&2, &2, Cd.Val, ys => R.P2(Held(as, x, env, us, ys, w), Rest(ok, ms, sn, t, G, x, r, hole, us, ys, q))>>

def Any(-p: D.Rho()) -> Data:
  Unit

# the symbols ss of the template stand for xs
def SymsOut(a: Dr.AbsSyms, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, -q: Maybe<&2, D.Rho()>, -xs: Cd.Val, -w: Nat) -> Data:
  match a:
    case Dr.AbsSyms{ss, b}:
      Out(b, p => R.Is(D.Syms.den(R.Cx.defs(x), p, ss), xs), x, env, r, hole, q, w)

# One run after another
# ---------------------

def past.trans(q: Maybe<&2, D.Rho()>, +p: D.Rho(), +p2: D.Rho(), h: Past(q, p), l: L.Less(p, p2)) -> Past(q, p2):
  match q:
    case Some{q0}:
      L.less.trans(q0, p, p2, h, l)
    case None{}:
      h

def four(-A: Data, -B: Data, -C: Data, -E: Data, z: R.P2(A, E), b: B, c: C) -> R.P4(A, B, C, E):
  (a, e) = z
  (a, (b, (c, e)))

# the same end, with another past and other facts
def post(b: Dr.Abs, -G: D.Rho() -> Data, -H: D.Rho() -> Data, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, -q: Maybe<&2, D.Rho()>, -q2: Maybe<&2, D.Rho()>, -w: Nat, h: Out(b, G, x, env, r, hole, q, w),
  k: @+p: D.Rho() -> @+l: Past(q, p) -> G(p) -> R.P2(Past(q2, p), H(p))) -> Out(b, H, x, env, r, hole, q2, w):
  match b:
    case Dr.Abs{sn, as, t, None{}, True{}}:
      (us, (ys, (a, (+p, (l, (d, (s, g))))))) = h
      (us, (ys, (a, (p, four(Past(q2, p), P.TabIs(t, hole, R.Cx.defs(x), us, ys, p), Seens(sn, R.Cx.defs(x), r, p), H(p), k(p, l, g), d, s)))))
    case Dr.Abs{_, _, _, Some{_}, True{}}:
      h
    case Dr.Abs{_, _, _, _, False{}}:
      h

# more words
def weak(b: Dr.Abs, -G: D.Rho() -> Data, -H: D.Rho() -> Data, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, -q: Maybe<&2, D.Rho()>, +w: Nat, +w2: Nat, l: W.Le(w, w2), h: Out(b, G, x, env, r, hole, q, w),
  k: @-p: D.Rho() -> G(p) -> H(p)) -> Out(b, H, x, env, r, hole, q, w2):
  match b:
    case Dr.Abs{sn, as, t, None{}, True{}}:
      (us, (+ys, ((a, (b, c)), (p, (m, (d, (s, g))))))) = h
      (us, (ys, ((a, (b, W.le.trans(D.Held.size(ys), w, w2, c, l))), (p, (m, (d, (s, k(p, g))))))))
    case Dr.Abs{_, _, _, Some{_}, True{}}:
      (us, (+ys, ((a, (b, c)), g))) = h
      (us, (ys, ((a, (b, W.le.trans(D.Held.size(ys), w, w2, c, l))), g)))
    case Dr.Abs{_, _, _, _, False{}}:
      (us, (+ys, ((a, (b, c)), g))) = h
      (us, (ys, ((a, (b, W.le.trans(D.Held.size(ys), w, w2, c, l))), g)))

# a run f from the state b, which ends with c
def then(b: Dr.Abs, c: Dr.Abs, -G: D.Rho() -> Data, -H: D.Rho() -> Data, -I: D.Rho() -> Data, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, +q: Maybe<&2, D.Rho()>, -w: Nat, -w2: Nat, h: Out(b, G, x, env, r, hole, q, w),
  f: @+q2: Maybe<&2, D.Rho()> -> Out(b, p => Any(p), x, env, r, hole, q2, w) -> Out(c, H, x, env, r, hole, q2, w2), g: @+p: D.Rho() -> @+p2: D.Rho() -> @+l: L.Less(p, p2) -> G(p) -> H(p2) -> I(p2)) -> Out(c, I, x, env, r, hole, q, w2):
  match b:
    case Dr.Abs{sn, as, t, None{}, True{}}:
      (us, (ys, (a, (+p, (l, (d, (s, i))))))) = h
      post(c, H, I, x, env, r, hole, Some{p}, q, w2, f(Some{p}, (us, (ys, (a, (p, (L.less.refl(p), (d, (s, Unit{})))))))), p2 => m => j => (past.trans(q, p, p2, l, m), g(p, p2, m, i, j)))
    case Dr.Abs{sn, as, t, Some{i}, True{}}:
      post(c, H, I, x, env, r, hole, None{}, q, w2, f(None{}, h), p2 => m => j => Empty.absurd(R.P2(Past(q, p2), I(p2)), m))
    case Dr.Abs{sn, as, t, ms, False{}}:
      post(c, H, I, x, env, r, hole, None{}, q, w2, f(None{}, h), p2 => m => j => Empty.absurd(R.P2(Past(q, p2), I(p2)), m))
