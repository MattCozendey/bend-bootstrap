# What can still be said of the calls that the outside has
# ========================================================
#
# As turns.bend, but only an offer of the outside and a call that is with the outside count. So a message for the outside, or an answer of it, makes the number less, and no offer to a role makes it more.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/path.bend as Pt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/tree.bend as Tp
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./totals.bend as To

def Le(-a: Nat, -b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Calls() -> Data:
  L.Dict(L.Call)

def Opt() -> Data:
  Maybe<&2, L.Call>

# Two calls, one of them later
# ----------------------------

def Runs.out(r: L.Runs) -> Nat:
  match r:
    case L.Runs.new{L.Who.out{}}:
      3n
    case L.Runs.at{L.Who.out{}}:
      2n
    case L.Runs.stop{L.Who.out{}}:
      1n
    case _:
      0n

def Call.asks(x: L.Call) -> Bool:
  match x:
    case L.Call{_, w, _, _, _, o, _, _, _, _}:
      o && L.Who.is_same(w, L.Who.out{})

def Call.out(n: U32, +x: L.Call) -> Nat:
  Nat.add(I.one_if(Call.asks(x)), Runs.out(L.Call.runs(x)))

def opens(x: Opt()) -> Nat:
  match x:
    case Some{y}:
      I.one_if(Call.asks(y))
    case None{}:
      0n

def goes(x: Opt()) -> Nat:
  match x:
    case Some{y}:
      Runs.out(L.Call.runs(y))
    case None{}:
      0n

def Less(-x: Opt(), -y: Opt()) -> Data:
  K.P2(Le(opens(x), opens(y)), Le(goes(x), goes(y)))

def less.self(+x: Opt()) -> Less(x, x):
  Tuple{K.le.refl(opens(x)), K.le.refl(goes(x))}

def less.none(+y: Opt()) -> Less(None{}, y):
  Tuple{K.le.of_zero(opens(y)), K.le.of_zero(goes(y))}

def less.then(+x: Opt(), +y: Opt(), +z: Opt(), a: Less(x, y), b: Less(y, z)) -> Less(x, z):
  match a b:
    case Tuple{a1, a2} Tuple{b1, b2}:
      Tuple{K.le.trans(opens(x), opens(y), opens(z), a1, b1), K.le.trans(goes(x), goes(y), goes(z), a2, b2)}

def had(x: Opt()) -> Nat:
  To.had(~L.Call, ~Call.out, x, 0)

def had.is(x: Opt()) -> {had(x) == Nat.add(opens(x), goes(x)) : Nat}:
  match x:
    case Some{_}:
      {==}
    case None{}:
      {==}

def add.le(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h: Le(a, c), g: Le(b, d)) -> Le(Nat.add(a, b), Nat.add(c, d)):
  Li.le([a, b, c, d], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}, Li.Two{Li.E.v{1n}, Li.E.v{3n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}, Tuple{h, Tuple{g, Unit{}}}, {==})

def less.had(+x: Opt(), +y: Opt(), h: Less(x, y)) -> Le(had(x), had(y)):
  match h:
    case Tuple{a, b}:
      %Equal.sym(Nat, had(x), Nat.add(opens(x), goes(x)), had.is(x)) : Le(_, had(y))
      %Equal.sym(Nat, had(y), Nat.add(opens(y), goes(y)), had.is(y)) : Le(Nat.add(opens(x), goes(x)), _)
      add.le(opens(x), goes(x), opens(y), goes(y), a, b)

# Trees
# -----

def Under(s: Calls(), t: Calls()) -> Data:
  match s t:
    case Tr.Tree.none{} _:
      Unit
    case Tr.Tree.node{x, a, b} Tr.Tree.none{}:
      K.P2(Less(x, None{}), K.P2(Under(a, Tr.Tree.none{}), Under(b, Tr.Tree.none{})))
    case Tr.Tree.node{x, a, b} Tr.Tree.node{y, c, d}:
      K.P2(Less(x, y), K.P2(Under(a, c), Under(b, d)))

def under.none(t: Calls()) -> Under(Tr.Tree.none{}, t):
  match t:
    case Tr.Tree.none{}:
      Unit{}
    case Tr.Tree.node{_, _, _}:
      Unit{}

def under.self(t: Calls()) -> Under(t, t):
  match t:
    case Tr.Tree.none{}:
      Unit{}
    case Tr.Tree.node{+x, +a, +b}:
      Tuple{less.self(x), Tuple{under.self(a), under.self(b)}}

def under.then(s: Calls(), t: Calls(), u: Calls(), h: Under(s, t), g: Under(t, u)) -> Under(s, u):
  match s t u h g:
    case Tr.Tree.none{} _ +u0 _ _:
      under.none(u0)
    case Tr.Tree.node{+x, +a, +b} Tr.Tree.none{} Tr.Tree.none{} Tuple{h1, Tuple{h2, h3}} _:
      Tuple{h1, Tuple{h2, h3}}
    case Tr.Tree.node{+x, +a, +b} Tr.Tree.none{} Tr.Tree.node{+z, +e, +f} Tuple{h1, Tuple{h2, h3}} _:
      Tuple{less.then(x, None{}, z, h1, less.none(z)), Tuple{under.then(a, Tr.Tree.none{}, e, h2, under.none(e)), under.then(b, Tr.Tree.none{}, f, h3, under.none(f))}}
    case Tr.Tree.node{+x, +a, +b} Tr.Tree.node{+y, +c, +d} Tr.Tree.none{} Tuple{h1, Tuple{h2, h3}} Tuple{g1, Tuple{g2, g3}}:
      Tuple{less.then(x, y, None{}, h1, g1), Tuple{under.then(a, c, Tr.Tree.none{}, h2, g2), under.then(b, d, Tr.Tree.none{}, h3, g3)}}
    case Tr.Tree.node{+x, +a, +b} Tr.Tree.node{+y, +c, +d} Tr.Tree.node{+z, +e, +f} Tuple{h1, Tuple{h2, h3}} Tuple{g1, Tuple{g2, g3}}:
      Tuple{less.then(x, y, z, h1, g1), Tuple{under.then(a, c, e, h2, g2), under.then(b, d, f, h3, g3)}}

def look(w: Pt.Path, t: Calls()) -> Opt():
  To.look.at(L.Call, w, t)

# something else at one place
def under.set(w: Pt.Path, s: Calls(), t: Calls(), +y: L.Call, h: Under(s, t), g: Less(Some{y}, look(w, t))) -> Under(To.look.set(L.Call, w, s, y), t):
  match w s t h:
    case Pt.Path.here{} Tr.Tree.none{} Tr.Tree.none{} _:
      Tuple{g, Tuple{Unit{}, Unit{}}}
    case Pt.Path.here{} Tr.Tree.none{} Tr.Tree.node{+z, +c, +d} _:
      Tuple{g, Tuple{under.none(c), under.none(d)}}
    case Pt.Path.here{} Tr.Tree.node{_, _, _} Tr.Tree.none{} Tuple{_, Tuple{h2, h3}}:
      Tuple{g, Tuple{h2, h3}}
    case Pt.Path.here{} Tr.Tree.node{_, _, _} Tr.Tree.node{_, _, _} Tuple{_, Tuple{h2, h3}}:
      Tuple{g, Tuple{h2, h3}}
    case Pt.Path.lo{+r} Tr.Tree.none{} Tr.Tree.none{} _:
      Tuple{less.self(None{}), Tuple{under.set(r, Tr.Tree.none{}, Tr.Tree.none{}, y, Unit{}, (%Equal.sym(Opt(), look(r, Tr.Tree.none{}), None{}, Tp.at.none(Opt(), r, None{})) : Less(Some{y}, _); g)), Unit{}}}
    case Pt.Path.lo{+r} Tr.Tree.none{} Tr.Tree.node{+z, +c, +d} _:
      Tuple{less.none(z), Tuple{under.set(r, Tr.Tree.none{}, c, y, under.none(c), g), under.none(d)}}
    case Pt.Path.lo{+r} Tr.Tree.node{+x, +a, +b} Tr.Tree.none{} Tuple{h1, Tuple{h2, h3}}:
      Tuple{h1, Tuple{under.set(r, a, Tr.Tree.none{}, y, h2, (%Equal.sym(Opt(), look(r, Tr.Tree.none{}), None{}, Tp.at.none(Opt(), r, None{})) : Less(Some{y}, _); g)), h3}}
    case Pt.Path.lo{+r} Tr.Tree.node{+x, +a, +b} Tr.Tree.node{+z, +c, +d} Tuple{h1, Tuple{h2, h3}}:
      Tuple{h1, Tuple{under.set(r, a, c, y, h2, g), h3}}
    case Pt.Path.hi{+r} Tr.Tree.none{} Tr.Tree.none{} _:
      Tuple{less.self(None{}), Tuple{Unit{}, under.set(r, Tr.Tree.none{}, Tr.Tree.none{}, y, Unit{}, (%Equal.sym(Opt(), look(r, Tr.Tree.none{}), None{}, Tp.at.none(Opt(), r, None{})) : Less(Some{y}, _); g))}}
    case Pt.Path.hi{+r} Tr.Tree.none{} Tr.Tree.node{+z, +c, +d} _:
      Tuple{less.none(z), Tuple{under.none(c), under.set(r, Tr.Tree.none{}, d, y, under.none(d), g)}}
    case Pt.Path.hi{+r} Tr.Tree.node{+x, +a, +b} Tr.Tree.none{} Tuple{h1, Tuple{h2, h3}}:
      Tuple{h1, Tuple{h2, under.set(r, b, Tr.Tree.none{}, y, h3, (%Equal.sym(Opt(), look(r, Tr.Tree.none{}), None{}, Tp.at.none(Opt(), r, None{})) : Less(Some{y}, _); g))}}
    case Pt.Path.hi{+r} Tr.Tree.node{+x, +a, +b} Tr.Tree.node{+z, +c, +d} Tuple{h1, Tuple{h2, h3}}:
      Tuple{h1, Tuple{h2, under.set(r, b, d, y, h3, g)}}

def under.join(x: Opt(), a: Calls(), b: Calls(), t: Calls(), h: Under(Tr.Tree.node{x, a, b}, t)) -> Under(Tr.Tree.join(L.Call, x, a, b), t):
  match x a b:
    case None{} Tr.Tree.none{} Tr.Tree.none{}:
      under.none(t)
    case None{} Tr.Tree.none{} Tr.Tree.node{_, _, _}:
      h
    case None{} Tr.Tree.node{_, _, _} _:
      h
    case Some{_} _ _:
      h

# nothing at one place
def under.cut(w: Pt.Path, s: Calls(), t: Calls(), h: Under(s, t)) -> Under(Tp.cut(L.Call, w, s), t):
  match w s t h:
    case Pt.Path.here{} Tr.Tree.none{} +t0 _:
      under.none(t0)
    case Pt.Path.lo{_} Tr.Tree.none{} +t0 _:
      under.none(t0)
    case Pt.Path.hi{_} Tr.Tree.none{} +t0 _:
      under.none(t0)
    case Pt.Path.here{} Tr.Tree.node{+x, +a, +b} Tr.Tree.none{} Tuple{_, Tuple{h2, h3}}:
      under.join(None{}, a, b, Tr.Tree.none{}, Tuple{less.self(None{}), Tuple{h2, h3}})
    case Pt.Path.here{} Tr.Tree.node{+x, +a, +b} Tr.Tree.node{+z, +c, +d} Tuple{_, Tuple{h2, h3}}:
      under.join(None{}, a, b, Tr.Tree.node{z, c, d}, Tuple{less.none(z), Tuple{h2, h3}})
    case Pt.Path.lo{+r} Tr.Tree.node{+x, +a, +b} Tr.Tree.none{} Tuple{h1, Tuple{h2, h3}}:
      under.join(x, Tp.cut(L.Call, r, a), b, Tr.Tree.none{}, Tuple{h1, Tuple{under.cut(r, a, Tr.Tree.none{}, h2), h3}})
    case Pt.Path.lo{+r} Tr.Tree.node{+x, +a, +b} Tr.Tree.node{+z, +c, +d} Tuple{h1, Tuple{h2, h3}}:
      under.join(x, Tp.cut(L.Call, r, a), b, Tr.Tree.node{z, c, d}, Tuple{h1, Tuple{under.cut(r, a, c, h2), h3}})
    case Pt.Path.hi{+r} Tr.Tree.node{+x, +a, +b} Tr.Tree.none{} Tuple{h1, Tuple{h2, h3}}:
      under.join(x, a, Tp.cut(L.Call, r, b), Tr.Tree.none{}, Tuple{h1, Tuple{h2, under.cut(r, b, Tr.Tree.none{}, h3)}})
    case Pt.Path.hi{+r} Tr.Tree.node{+x, +a, +b} Tr.Tree.node{+z, +c, +d} Tuple{h1, Tuple{h2, h3}}:
      under.join(x, a, Tp.cut(L.Call, r, b), Tr.Tree.node{z, c, d}, Tuple{h1, Tuple{h2, under.cut(r, b, d, h3)}})

def under.at(w: Pt.Path, s: Calls(), t: Calls(), h: Under(s, t)) -> Less(look(w, s), look(w, t)):
  match w s t h:
    case +w0 Tr.Tree.none{} +t0 _:
      %Equal.sym(Opt(), look(w0, Tr.Tree.none{}), None{}, Tp.at.none(Opt(), w0, None{})) : Less(_, look(w0, t0))
      less.none(look(w0, t0))
    case Pt.Path.here{} Tr.Tree.node{_, _, _} Tr.Tree.none{} Tuple{h1, _}:
      h1
    case Pt.Path.here{} Tr.Tree.node{_, _, _} Tr.Tree.node{_, _, _} Tuple{h1, _}:
      h1
    case Pt.Path.lo{+r} Tr.Tree.node{+x, +a, +b} Tr.Tree.none{} Tuple{_, Tuple{h2, _}}:
      %Tp.at.none(Opt(), r, None{}) : Less(look(r, a), _)
      under.at(r, a, Tr.Tree.none{}, h2)
    case Pt.Path.lo{+r} Tr.Tree.node{+x, +a, +b} Tr.Tree.node{+z, +c, +d} Tuple{_, Tuple{h2, _}}:
      under.at(r, a, c, h2)
    case Pt.Path.hi{+r} Tr.Tree.node{+x, +a, +b} Tr.Tree.none{} Tuple{_, Tuple{_, h3}}:
      %Tp.at.none(Opt(), r, None{}) : Less(look(r, b), _)
      under.at(r, b, Tr.Tree.none{}, h3)
    case Pt.Path.hi{+r} Tr.Tree.node{+x, +a, +b} Tr.Tree.node{+z, +c, +d} Tuple{_, Tuple{_, h3}}:
      under.at(r, b, d, h3)

# Sums
# ----

def total(t: Calls()) -> Nat:
  I.sum(~L.Call, ~Call.out, t, 0)

def total.node(+x: Opt(), +a: Calls(), +b: Calls()) -> {total(Tr.Tree.node{x, a, b}) == Nat.add(had(x), Nat.add(total(a), total(b))) : Nat}:
  To.node(~L.Call, ~Call.out, x, a, b, 0)

def three(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat, +f: Nat, h: Le(a, d), g: Le(b, e), k: Le(c, f)) -> Le(Nat.add(a, Nat.add(b, c)), Nat.add(d, Nat.add(e, f))):
  add.le(a, Nat.add(b, c), d, Nat.add(e, f), h, add.le(b, c, e, f, g, k))

def nodes(+x: Opt(), +a: Calls(), +b: Calls(), +y: Opt(), +c: Calls(), +d: Calls(), h: Le(had(x), had(y)), g: Le(total(a), total(c)), k: Le(total(b), total(d))) -> Le(total(Tr.Tree.node{x, a, b}), total(Tr.Tree.node{y, c, d})):
  %Equal.sym(Nat, total(Tr.Tree.node{x, a, b}), Nat.add(had(x), Nat.add(total(a), total(b))), total.node(x, a, b)) : Le(_, total(Tr.Tree.node{y, c, d}))
  %Equal.sym(Nat, total(Tr.Tree.node{y, c, d}), Nat.add(had(y), Nat.add(total(c), total(d))), total.node(y, c, d)) : Le(Nat.add(had(x), Nat.add(total(a), total(b))), _)
  three(had(x), total(a), total(b), had(y), total(c), total(d), h, g, k)

def total.none() -> {total(Tr.Tree.node{None{}, Tr.Tree.none{}, Tr.Tree.none{}}) == 0n : Nat}:
  {==}

# LAW: less at each number is less in all
def total.le(s: Calls(), t: Calls(), h: Under(s, t)) -> Le(total(s), total(t)):
  match s t h:
    case Tr.Tree.none{} +t0 _:
      K.le.of_zero(total(t0))
    case Tr.Tree.node{+x, +a, +b} Tr.Tree.none{} Tuple{h1, Tuple{h2, h3}}:
      nodes(x, a, b, None{}, Tr.Tree.none{}, Tr.Tree.none{}, less.had(x, None{}, h1), total.le(a, Tr.Tree.none{}, h2), total.le(b, Tr.Tree.none{}, h3))
    case Tr.Tree.node{+x, +a, +b} Tr.Tree.node{+y, +c, +d} Tuple{h1, Tuple{h2, h3}}:
      nodes(x, a, b, y, c, d, less.had(x, y, h1), total.le(a, c, h2), total.le(b, d, h3))

# one of them is less by one
def one.le(+n: Nat, +w: Pt.Path, +t: Calls(), h: Le(n, had(look(w, t)))) -> Le(n, total(t)):
  %Equal.sym(Nat, total(t), Nat.add(had(look(w, t)), total(Tp.cut(L.Call, w, t))), To.cut.sum(~L.Call, ~Call.out, w, t, 0)) : Le(n, _)
  K.le.trans(n, had(look(w, t)), Nat.add(had(look(w, t)), total(Tp.cut(L.Call, w, t))), h, K.le.add(had(look(w, t)), total(Tp.cut(L.Call, w, t))))

def three.a(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat, +f: Nat, h: Le(1n+a, d), g: Le(b, e), k: Le(c, f)) -> Le(1n+Nat.add(a, Nat.add(b, c)), Nat.add(d, Nat.add(e, f))):
  add.le(1n+a, Nat.add(b, c), d, Nat.add(e, f), h, add.le(b, c, e, f, g, k))

def three.b(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat, +f: Nat, h: Le(a, d), g: Le(1n+b, e), k: Le(c, f)) -> Le(1n+Nat.add(a, Nat.add(b, c)), Nat.add(d, Nat.add(e, f))):
  %K.add.succ(a, Nat.add(b, c)) : Le(_, Nat.add(d, Nat.add(e, f)))
  add.le(a, Nat.add(1n+b, c), d, Nat.add(e, f), h, add.le(1n+b, c, e, f, g, k))

def three.c(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat, +f: Nat, h: Le(a, d), g: Le(b, e), k: Le(1n+c, f)) -> Le(1n+Nat.add(a, Nat.add(b, c)), Nat.add(d, Nat.add(e, f))):
  %K.add.succ(a, Nat.add(b, c)) : Le(_, Nat.add(d, Nat.add(e, f)))
  %K.add.succ(b, c) : Le(Nat.add(a, _), Nat.add(d, Nat.add(e, f)))
  add.le(a, Nat.add(b, 1n+c), d, Nat.add(e, f), h, add.le(b, 1n+c, e, f, g, k))

def over(+x: Opt(), +a: Calls(), +b: Calls(), +y: Opt(), +c: Calls(), +d: Calls(), h: Le(1n+Nat.add(had(x), Nat.add(total(a), total(b))), Nat.add(had(y), Nat.add(total(c), total(d))))) -> Le(1n+total(Tr.Tree.node{x, a, b}), total(Tr.Tree.node{y, c, d})):
  %Equal.sym(Nat, total(Tr.Tree.node{x, a, b}), Nat.add(had(x), Nat.add(total(a), total(b))), total.node(x, a, b)) : Le(1n+_, total(Tr.Tree.node{y, c, d}))
  %Equal.sym(Nat, total(Tr.Tree.node{y, c, d}), Nat.add(had(y), Nat.add(total(c), total(d))), total.node(y, c, d)) : Le(1n+Nat.add(had(x), Nat.add(total(a), total(b))), _)
  h

def Fewer(-w: Pt.Path, -s: Calls(), -t: Calls()) -> Data:
  Le(1n+had(look(w, s)), had(look(w, t)))

def fewer.no(-G: Type, -s: Calls(), w: Pt.Path, h: Fewer(w, s, Tr.Tree.none{})) -> G:
  K.ff(G, (%Tp.at.none(Opt(), w, None{}) : {Nat.is_le(1n+had(look(w, s)), had(_)) == True{} : Bool}; h))

# LAW: less at one number is less in all
def total.less(w: Pt.Path, s: Calls(), t: Calls(), h: Under(s, t), g: Fewer(w, s, t)) -> Le(1n+total(s), total(t)):
  match w s t h:
    case +w0 Tr.Tree.none{} +t0 _:
      one.le(1n, w0, t0, (%Tp.at.none(Opt(), w0, None{}) : Le(1n+had(_), had(look(w0, t0))); g))
    case +w0 Tr.Tree.node{+x, +a, +b} Tr.Tree.none{} _:
      fewer.no(Le(1n+total(Tr.Tree.node{x, a, b}), total(Tr.Tree.none{})), Tr.Tree.node{x, a, b}, w0, g)
    case Pt.Path.here{} Tr.Tree.node{+x, +a, +b} Tr.Tree.node{+y, +c, +d} Tuple{_, Tuple{h2, h3}}:
      over(x, a, b, y, c, d, three.a(had(x), total(a), total(b), had(y), total(c), total(d), g, total.le(a, c, h2), total.le(b, d, h3)))
    case Pt.Path.lo{+r} Tr.Tree.node{+x, +a, +b} Tr.Tree.node{+y, +c, +d} Tuple{h1, Tuple{h2, h3}}:
      over(x, a, b, y, c, d, three.b(had(x), total(a), total(b), had(y), total(c), total(d), less.had(x, y, h1), total.less(r, a, c, h2, g), total.le(b, d, h3)))
    case Pt.Path.hi{+r} Tr.Tree.node{+x, +a, +b} Tr.Tree.node{+y, +c, +d} Tuple{h1, Tuple{h2, h3}}:
      over(x, a, b, y, c, d, three.c(had(x), total(a), total(b), had(y), total(c), total(d), less.had(x, y, h1), total.le(a, c, h2), total.less(r, b, d, h3, g)))

# By a number
# -----------

def get(t: Calls(), k: U32) -> Opt():
  Tr.Tree.get(~L.Call, t, k)

def way(+k: U32) -> Pt.Path:
  Tp.way(Nu.n33(), k)

def get.is(+t: Calls(), +k: U32) -> {get(t, k) == look(way(k), t) : Opt()}:
  Tp.at.of(~Opt(), ~None{}, t, k)

def add(+s: Calls(), +t: Calls(), +k: U32, +y: L.Call, h: Under(s, t), g: Less(Some{y}, get(t, k))) -> Under(Tr.Tree.add(~L.Call, s, k, y), t):
  %Equal.sym(Calls(), Tr.Tree.add(~L.Call, s, k, y), To.look.set(L.Call, way(k), s, y), Tp.set.of(~Opt(), ~None{}, s, k, Some{y})) : Under(_, t)
  under.set(way(k), s, t, y, h, (%get.is(t, k) : Less(Some{y}, _); g))

def del(+s: Calls(), +t: Calls(), +k: U32, h: Under(s, t)) -> Under(Tr.Tree.del(~L.Call, s, k), t):
  %Equal.sym(Calls(), Tr.Tree.del(~L.Call, s, k), Tp.cut(L.Call, way(k), s), Tp.del.is(~L.Call, Nu.n32(), s, k, Tp.small(k))) : Under(_, t)
  under.cut(way(k), s, t, h)

def at(+s: Calls(), +t: Calls(), +k: U32, h: Under(s, t)) -> Less(get(s, k), get(t, k)):
  %Equal.sym(Opt(), get(s, k), look(way(k), s), get.is(s, k)) : Less(_, get(t, k))
  %Equal.sym(Opt(), get(t, k), look(way(k), t), get.is(t, k)) : Less(look(way(k), s), _)
  under.at(way(k), s, t, h)

def less.at(+s: Calls(), +t: Calls(), +k: U32, h: Under(s, t), g: Le(1n+had(get(s, k)), had(get(t, k)))) -> Le(1n+total(s), total(t)):
  total.less(way(k), s, t, h, (%get.is(s, k) : Le(1n+had(_), had(look(way(k), t))); %get.is(t, k) : Le(1n+had(get(s, k)), had(_)); g))

# what the outside has of a link
def of(l: L.Link) -> Nat:
  total(L.Link.calls(l))
