# Drive: two new names that speak of each other
# =============================================
#
# The components of a pair that the code has not taken apart are two names, and each one
# names the other. So the table is right only when it has both.

import Base
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_names.bend as Tn
import ./tab_view.bend as Tv
import ./name_pair.bend as N

def snoc2(+r: D.Rho(), +v: Cd.Val, +w: Cd.Val) -> D.Rho():
  D.Rho.snoc(D.Rho.snoc(r, Some{v}), Some{w})

def snoc.length(+r: D.Rho(), +v: Cd.Val) -> {D.Rho.length(D.Rho.snoc(r, Some{v})) == 1n+D.Rho.length(r) : Nat}:
  Tn.rho.snoc.length(r, Some{v})

# the values of the two new names
def snoc2.fst(+r: D.Rho(), +v: Cd.Val, +w: Cd.Val) -> R.Is(D.Rho.at(snoc2(r, v, w), D.Rho.length(r)), v):
  Equal.trans(Maybe<&2, Cd.Val>, D.Rho.at(snoc2(r, v, w), D.Rho.length(r)), D.Rho.at(D.Rho.snoc(r, Some{v}), D.Rho.length(r)), Some{v},
    Tn.rho.old(D.Rho.snoc(r, Some{v}), Some{w}, D.Rho.length(r), (%Equal.sym(Nat, D.Rho.length(D.Rho.snoc(r, Some{v})), 1n+D.Rho.length(r), snoc.length(r, v)) : R.True(Nat.is_lt(D.Rho.length(r), _)); (+n2 = D.Rho.length(r); Tn.lt.of_le(n2, 1n+n2, Tn.le.refl(1n+n2))))),
    Tn.rho.last(r, Some{v}))

def snoc2.snd(+r: D.Rho(), +v: Cd.Val, +w: Cd.Val) -> R.Is(D.Rho.at(snoc2(r, v, w), 1n+D.Rho.length(r)), w):
  %snoc.length(r, v) : R.Is(D.Rho.at(snoc2(r, v, w), _), w)
  Tn.rho.last(D.Rho.snoc(r, Some{v}), Some{w})

# the entry of the name i that stands for v
def name.at(+r: D.Rho(), +i: Nat, -j: Nat, e: {i == j : Nat}, -d: Dr.Ent, -x: R.Cx, -env: Fl.Val, -v: Cd.Val, q: R.Is(D.Rho.at(r, i), v), h: R.EntOk(d, x, i, env, r, v)) -> R.NameOk(D.Rho.at(r, j), d, x, j, env, r):
  %e : R.NameOk(D.Rho.at(r, _), d, x, _, env, r)
  Tn.name.mk(D.Rho.at(r, i), d, x, i, env, r, v, q, h)

def tab.add2(t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +a: Dr.Ent, +v: Cd.Val, +b: Dr.Ent, +w: Cd.Val, ka: R.EntOk(a, x, D.Rho.length(r), env, snoc2(r, v, w), v), kb: R.EntOk(b, x, 1n+D.Rho.length(r), env, snoc2(r, v, w), w)) ->
  R.TabOk(Dr.Tab.add(Dr.Tab.add(t, a), b), x, env, snoc2(r, v, w)):
  match t:
    case Dr.Tab{+es, +m, +n}:
      +t1 = Dr.Ix.set(es, m, a)
      %Equal.sym(List<&2, Dr.Ent>, D.Ix.list(Dr.Ix.set(t1, 1n+m, b), 2n+m), Con{b, D.Ix.list(t1, 1n+m)}, Tv.list.push(t1, 1n+m, b)) : Tn.Ok(_, 2n+m, n, x, env, snoc2(r, v, w))
      %Equal.sym(List<&2, Dr.Ent>, D.Ix.list(t1, 1n+m), Con{a, D.Ix.list(es, m)}, Tv.list.push(es, m, a)) : Tn.Ok(Con{b, _}, 2n+m, n, x, env, snoc2(r, v, w))
      {\{Tuple: +e1 => \{Tuple: +e2 => \{Tuple: e3 => h3 => (+l = List.length(&2, Dr.Ent, D.Ix.list(es, m)); +g = {Equal.trans(Nat, D.Rho.length(r), m, l, Equal.sym(Nat, m, D.Rho.length(r), e2), e1) : {D.Rho.length(r) == l : Nat}}; +le = {(%g : R.True(Nat.is_le(_, D.Rho.length(r))); Tn.le.refl(D.Rho.length(r))) : R.True(Nat.is_le(l, D.Rho.length(r)))}; +le1 = {(%Equal.sym(Nat, D.Rho.length(D.Rho.snoc(r, Some{v})), 1n+D.Rho.length(r), snoc.length(r, v)) : R.True(Nat.is_le(l, _)); (%g : R.True(Nat.is_le(_, 1n+D.Rho.length(r))); (+n2 = D.Rho.length(r); Tn.le.pred(n2, 1n+n2, Tn.le.refl(1n+n2))))) : R.True(Nat.is_le(l, D.Rho.length(D.Rho.snoc(r, Some{v}))))}; (Equal.cong(Nat, Nat, k => 2n+k, m, l, e1), (Equal.trans(Nat, 2n+m, 2n+D.Rho.length(r), D.Rho.length(snoc2(r, v, w)), Equal.cong(Nat, Nat, k => 2n+k, m, D.Rho.length(r), e2), Equal.sym(Nat, D.Rho.length(snoc2(r, v, w)), 2n+D.Rho.length(r), Equal.trans(Nat, D.Rho.length(snoc2(r, v, w)), 1n+D.Rho.length(D.Rho.snoc(r, Some{v})), 2n+D.Rho.length(r), Tn.rho.snoc.length(D.Rho.snoc(r, Some{v}), Some{w}), Equal.cong(Nat, Nat, n3 => 1n+n3, D.Rho.length(D.Rho.snoc(r, Some{v})), 1n+D.Rho.length(r), snoc.length(r, v))))), (e3, (name.at(snoc2(r, v, w), 1n+D.Rho.length(r), 1n+l, Equal.cong(Nat, Nat, k => 1n+k, D.Rho.length(r), l, g), b, x, env, w, snoc2.snd(r, v, w), kb), (name.at(snoc2(r, v, w), D.Rho.length(r), l, g, a, x, env, v, snoc2.fst(r, v, w), ka), Tn.ents.more(D.Ix.list(es, m), x, env, D.Rho.snoc(r, Some{v}), Some{w}, le1, Tn.ents.more(D.Ix.list(es, m), x, env, r, Some{v}, le, h3)))))))); \{}}; \{}}; \{}} : @h4: Tn.Ok(D.Ix.list(es, m), m, n, x, env, r) -> Tn.Ok(Con{b, Con{a, D.Ix.list(es, m)}}, 2n+m, n, x, env, snoc2(r, v, w))}(h)

def snoc2.grown(+r: D.Rho(), +v: Cd.Val, +w: Cd.Val) -> R.Grown(r, snoc2(r, v, w)):
  N.grown.trans(r, D.Rho.snoc(r, Some{v}), snoc2(r, v, w), N.grown.snoc(r, Some{v}), N.grown.snoc(D.Rho.snoc(r, Some{v}), Some{w}))
