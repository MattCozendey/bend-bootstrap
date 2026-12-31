# The rest of the invariant after each small step
# ===============================================
#
# p: so many calls are a part of one that does not list them. o: so many are listed, and are no part any longer.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/taut.bend as Tt
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./keys.bend as Ks
import ./atoms.bend as At
import ./edits.bend as Ed
import ./totals.bend as To
import ./rest.bend as Re
import ./rest_out.bend as Ro

def Fitted(+l: L.Link) -> Data:
  W.Sides(w => W.Fits.side(L.Link.side(l, w)))

def Rest(+l: L.Link, -h: I.Ranks(), -p: Nat, -o: Nat) -> Data:
  K.P2(Ro.Link.table(l, h, p, o), Fitted(l))

# The sides
# ---------

def fitted.set(l: L.Link, w: L.Who, -s: L.Side, g: W.Fits.side(s), h: Fitted(l)) -> Fitted(L.Link.set(l, w, s)):
  match l w h:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} W.Three{_, b, c}:
      W.Three{g, b, c}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} W.Three{a, _, c}:
      W.Three{a, g, c}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} W.Three{a, b, _}:
      W.Three{a, b, g}

def fitted.at(l: L.Link, w: L.Who, h: Fitted(l)) -> W.Fits.side(L.Link.side(l, w)):
  match l w h:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} W.Three{a, _, _}:
      a
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} W.Three{_, b, _}:
      b
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} W.Three{_, _, c}:
      c

def fitted.put(l: L.Link, -c: U32, -y: L.Call, h: Fitted(l)) -> Fitted(L.Link.put(l, c, y)):
  match l h:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} W.Three{a, b, c}:
      W.Three{a, b, c}

def fitted.same(-l: L.Link, -m: L.Link, -a: L.Side, e: {L.Link.side(m, L.Who.one{}) == L.Link.side(l, L.Who.one{}) : L.Side}, f: {L.Link.side(m, L.Who.two{}) == L.Link.side(l, L.Who.two{}) : L.Side},
  g: {L.Link.side(m, L.Who.out{}) == L.Link.side(l, L.Who.out{}) : L.Side}, h: Fitted(l)) -> Fitted(m):
  match h:
    case W.Three{x, y, z}:
      W.Three{(%Equal.sym(L.Side, L.Link.side(m, L.Who.one{}), L.Link.side(l, L.Who.one{}), e) : W.Fits.side(_); x),
        (%Equal.sym(L.Side, L.Link.side(m, L.Who.two{}), L.Link.side(l, L.Who.two{}), f) : W.Fits.side(_); y),
        (%Equal.sym(L.Side, L.Link.side(m, L.Who.out{}), L.Link.side(l, L.Who.out{}), g) : W.Fits.side(_); z)}

def fit.push(s: L.Side, -f: Bool, -x: L.What, -c: U32, h: W.Fits.side(s)) -> W.Fits.side(L.Side.push(s, f, x, c)):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

def fitted.push.if(b: Bool, +l: L.Link, +w: L.Who, -s: L.Side, g: W.Fits.side(s), h: Fitted(l)) -> Fitted(L.Link.push.if(b, l, w, s)):
  match b:
    case True{}:
      h
    case False{}:
      fitted.set(l, w, s, g, h)

def fit.near(s: L.Side, -t: L.Marks(), h: W.Fits.side(s)) -> W.Fits.side(L.Side.with_near(s, t)):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

def fit.open(s: L.Side, +t: U32, h: W.Fits.side(s)) -> W.Fits.side(L.Side.with_open(s, Tr.Tree.del(~U32, L.Side.open(s), t))):
  match s h:
    case L.Side{_, _, +open, _, _, _, _, _, _, _, _, _, _, _} Tuple{a, Tuple{b, c}}:
      Tuple{a, Tuple{Ks.fit.del(~U32, open, t, b), c}}

def fit.work(b: Bool, s: L.Side, +c: U32, h: W.Fits.side(s)) -> W.Fits.side(L.Side.del_work.if(b, s, c)):
  match b s h:
    case True{} L.Side{_, _, _, +work, _, _, _, _, _, _, _, _, _, _} Tuple{a, d}:
      Tuple{Ks.fit.del(~Unit, work, c, a), d}
    case False{} _ h:
      h

# A step that keeps the calls, and what is seen
# ---------------------------------------------

def rest.keep(-l: L.Link, -m: L.Link, -h: I.Ranks(), -p: Nat, -o: Nat, es: {Re.seen(m) == Re.seen(l) : Re.Seen}, ec: {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, f: Fitted(m), t: Ro.Link.table(l, h, p, o)) -> Rest(m, h, p, o):
  Tuple{(%Equal.sym(Re.Seen, Re.seen(m), Re.seen(l), es) : Re.Table(_, L.Link.calls(m), h, p, o);
    %Equal.sym(L.Dict(L.Call), L.Link.calls(m), L.Link.calls(l), ec) : Re.Table(Re.seen(l), _, h, p, o); t), f}

def rest.push(+l: L.Link, +w: L.Who, +f: Bool, +x: L.What, +c: U32, -h: I.Ranks(), -p: Nat, -o: Nat, r: Rest(l, h, p, o)) -> Rest(L.Link.push(l, w, f, x, c), h, p, o):
  match r:
    case Tuple{t, +g}:
      rest.keep(l, L.Link.push(l, w, f, x, c), h, p, o, Re.push.seen(l, w, f, x, c), At.push.calls(l, w, f, x, c),
        fitted.push.if(L.Side.is_dead(L.Link.side(l, w)), l, w, L.Side.push(L.Link.side(l, w), f, x, c), fit.push(L.Link.side(l, w), f, x, c, fitted.at(l, w, g)), g), t)

def rest.far(+l: L.Link, +w: L.Who, +c: U32, -h: I.Ranks(), -p: Nat, -o: Nat, r: Rest(l, h, p, o)) -> Rest(L.Link.far(l, w, c), h, p, o):
  match r:
    case Tuple{t, +g}:
      rest.keep(l, L.Link.far(l, w, c), h, p, o, Re.far.seen(l, w, c), At.set.calls(l, w, L.Side.with_near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), c))),
        fitted.set(l, w, L.Side.with_near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), c)),
          fit.near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), c), fitted.at(l, w, g)), g), t)

def rest.unopen(+l: L.Link, +w: L.Who, +c: U32, -h: I.Ranks(), -p: Nat, -o: Nat, r: Rest(l, h, p, o)) -> Rest(L.Link.unopen(l, w, c), h, p, o):
  match r:
    case Tuple{t, +g}:
      rest.keep(l, L.Link.unopen(l, w, c), h, p, o, Re.unopen.seen(l, w, c), At.set.calls(l, w, L.Side.with_open(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.open(L.Link.side(l, w)), c))),
        fitted.set(l, w, L.Side.with_open(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.open(L.Link.side(l, w)), c)), fit.open(L.Link.side(l, w), c, fitted.at(l, w, g)), g), t)

def rest.work(+l: L.Link, +w: L.Who, +c: U32, -h: I.Ranks(), -p: Nat, -o: Nat, r: Rest(l, h, p, o)) -> Rest(L.Link.del_work(l, w, c), h, p, o):
  match r:
    case Tuple{t, +g}:
      rest.keep(l, L.Link.del_work(l, w, c), h, p, o, Re.drop.seen(l, w, c), At.set.calls(l, w, L.Side.del_work(L.Link.side(l, w), c)),
        fitted.set(l, w, L.Side.del_work(L.Link.side(l, w), c), fit.work(L.Dict.has(~Unit, L.Side.work(L.Link.side(l, w)), c), L.Link.side(l, w), c, fitted.at(l, w, g)), g), t)

# A step that changes one call
# ----------------------------

def rest.put(+l: L.Link, +h: I.Ranks(), +c: U32, +x: L.Call, +y: L.Call, +p: Nat, +o: Nat, +p2: Nat, +o2: Nat, +hx: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, +hw: {Re.weight(y) == Re.weight(x) : Re.Weight},
  +hf: W.Fits.call(Some{y}), d: Re.Step(x, y, p, o, p2, o2), r: Rest(l, h, p, o)) -> Rest(L.Link.put(l, c, y), h, p2, o2):
  match r:
    case Tuple{t, g}:
      Tuple{(%Equal.sym(Re.Seen, Re.seen(L.Link.put(l, c, y)), Re.seen(l), Re.put.seen(l, c, y)) : Re.Table(_, L.Link.calls(L.Link.put(l, c, y)), h, p2, o2);
          %Equal.sym(L.Dict(L.Call), L.Link.calls(L.Link.put(l, c, y)), Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), At.put.calls(l, c, y)) : Re.Table(Re.seen(l), _, h, p2, o2);
          Re.table.put(Re.seen(l), L.Link.calls(l), h, c, x, y, p, o, p2, o2, hx, hw, hf, d, t)),
        fitted.put(l, c, y, g)}

# what is known of the call c
def fits.of(+l: L.Link, -h: I.Ranks(), -p: Nat, -o: Nat, +c: U32, -x: L.Call, hx: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, r: Rest(l, h, p, o)) -> W.Fits.call(Some{x}):
  match r:
    case Tuple{Tuple{f, _}, _}:
      %hx : W.Fits.call(_)
      Ev.out(k => W.Fits.call(I.call(l, k)), f, c)

def step.same(+a: Nat, +b: Nat, +p: Nat, +o: Nat) -> Li.Le(Nat.add(Nat.add(a, b), Nat.add(p, o)), Nat.add(Nat.add(a, b), Nat.add(p, o))):
  K.le.refl(Nat.add(Nat.add(a, b), Nat.add(p, o)))

# A step that changes a call when it is there
# -------------------------------------------

def fits.back(+parts: L.Marks(), +away: L.Marks(), +c: U32, h: K.P2(Ks.Fit(Unit, parts), Ks.Fit(Unit, away))) -> K.P2(Ks.Fit(Unit, parts), Ks.Fit(Unit, Tr.Tree.del(~Unit, away, c))):
  match h:
    case Tuple{a, b}:
      Tuple{a, Ks.fit.del(~Unit, away, c, b)}

def fits.unpart(+parts: L.Marks(), +away: L.Marks(), +c: U32, h: K.P2(Ks.Fit(Unit, parts), Ks.Fit(Unit, away))) -> K.P2(Ks.Fit(Unit, Tr.Tree.del(~Unit, parts, c)), Ks.Fit(Unit, away)):
  match h:
    case Tuple{a, b}:
      Tuple{Ks.fit.del(~Unit, parts, c, a), b}

def rest.back.at(m: Maybe<&2, L.Call>, +l: L.Link, +k: U32, +c: U32, +h: I.Ranks(), +p: Nat, +o: Nat, +hm: {I.call(l, k) == m : Maybe<&2, L.Call>}, +r: Rest(l, h, p, o)) ->
  Rest(L.Link.edit.if(Maybe.is_some(&2, L.Call, m), l, k, Ed.back.f(c, Maybe.default(&2, L.Call, m, L.Call.none()))), h, p, o):
  match m:
    case Some{L.Call{+node, +w, +t, +under, +root, +is_open, +runs, +ans, +parts, +away}}:
      rest.put(l, h, k, L.Call{node, w, t, under, root, is_open, runs, ans, parts, away}, L.Call{node, w, t, under, root, is_open, runs, ans, parts, Tr.Tree.del(~Unit, away, c)}, p, o, p, o, hm, {==},
        fits.back(parts, away, c, fits.of(l, h, p, o, k, L.Call{node, w, t, under, root, is_open, runs, ans, parts, away}, hm, r)),
        step.same(W.count(~Unit, parts), I.one_if(is_open && Maybe.is_some(&2, U32, under)), p, o), r)
    case None{}:
      r

def fits.bare(-parts: L.Marks(), -away: L.Marks(), h: K.P2(Ks.Fit(Unit, parts), Ks.Fit(Unit, away))) -> K.P2(Ks.Fit(Unit, Tr.Tree.none{}), Ks.Fit(Unit, away)):
  match h:
    case Tuple{_, b}:
      Tuple{Unit{}, b}

def step.bare(+a: Nat, +b: Nat, +p: Nat, +o: Nat) -> Li.Le(Nat.add(Nat.add(0n, b), Nat.add(Nat.add(a, p), o)), Nat.add(Nat.add(a, b), Nat.add(p, o))):
  Li.le([a, b, p, o], Nil{}, Li.E.a{Li.E.a{Li.E.k{0n}, Li.E.v{1n}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.v{3n}}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}, Unit{}, {==})

def rest.back(+l: L.Link, w: L.Who, root: Maybe<&2, U32>, +c: U32, +h: I.Ranks(), +p: Nat, +o: Nat, +r: Rest(l, h, p, o)) -> Rest(L.Link.back(l, w, root, c), h, p, o):
  match w root:
    case L.Who.out{} Some{+k}:
      rest.back.at(I.call(l, k), l, k, c, h, p, o, {==}, r)
    case L.Who.out{} None{}:
      r
    case L.Who.one{} _:
      r
    case L.Who.two{} _:
      r

# whether the call that c is a part of lists it
def is_listed(m: Maybe<&2, U32>, l: L.Link, c: U32) -> Bool:
  match m:
    case Some{k}:
      I.c.part(l, k, c)
    case None{}:
      False{}

def had.one(m: Maybe<&2, Unit>) -> {To.had(~Unit, ~W.one(~Unit), m, 0) == I.one_if(Maybe.is_some(&2, Unit, m)) : Nat}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

# a list with one part less
def count.less(+t: L.Marks(), +c: U32) -> {W.count(~Unit, t) == Nat.add(I.one_if(L.Dict.has(~Unit, t, c)), W.count(~Unit, Tr.Tree.del(~Unit, t, c))) : Nat}:
  %had.one(Tr.Tree.get(~Unit, t, c)) : {W.count(~Unit, t) == Nat.add(_, W.count(~Unit, Tr.Tree.del(~Unit, t, c))) : Nat}
  To.del(~Unit, ~W.one(~Unit), t, c, 0)

def step.less(+a: Nat, +a2: Nat, +b: Nat, +g: Nat, +p: Nat, +o: Nat, e: {a == Nat.add(g, a2) : Nat}) -> Li.Le(Nat.add(Nat.add(a2, b), Nat.add(p, Nat.add(g, o))), Nat.add(Nat.add(a, b), Nat.add(p, o))):
  Li.le([a, a2, b, g, p, o], [Li.Two{Li.E.a{Li.E.v{3n}, Li.E.v{1n}}, Li.E.v{0n}}], Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{3n}, Li.E.v{5n}}}},
    Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{4n}, Li.E.v{5n}}}, Tuple{Re.le.eq(Nat.add(g, a2), a, Equal.sym(Nat, a, Nat.add(g, a2), e)), Unit{}}, {==})

def rest.unpart.at(m: Maybe<&2, L.Call>, +l: L.Link, +k: U32, +c: U32, +h: I.Ranks(), +p: Nat, +o: Nat, +hm: {I.call(l, k) == m : Maybe<&2, L.Call>},
  +r: Rest(l, h, p, Nat.add(I.one_if(I.there(L.Call, m, x => L.Dict.has(~Unit, L.Call.parts(x), c))), o))) ->
  Rest(L.Link.edit.if(Maybe.is_some(&2, L.Call, m), l, k, Ed.unpart.f(c, Maybe.default(&2, L.Call, m, L.Call.none()))), h, p, o):
  match m:
    case Some{L.Call{+node, +w, +t, +under, +root, +is_open, +runs, +ans, +parts, +away}}:
      rest.put(l, h, k, L.Call{node, w, t, under, root, is_open, runs, ans, parts, away}, L.Call{node, w, t, under, root, is_open, runs, ans, Tr.Tree.del(~Unit, parts, c), away},
        p, Nat.add(I.one_if(L.Dict.has(~Unit, parts, c)), o), p, o, hm, {==},
        fits.unpart(parts, away, c, fits.of(l, h, p, Nat.add(I.one_if(L.Dict.has(~Unit, parts, c)), o), k, L.Call{node, w, t, under, root, is_open, runs, ans, parts, away}, hm, r)),
        step.less(W.count(~Unit, parts), W.count(~Unit, Tr.Tree.del(~Unit, parts, c)), I.one_if(is_open && Maybe.is_some(&2, U32, under)), I.one_if(L.Dict.has(~Unit, parts, c)), p, o, count.less(parts, c)), r)
    case None{}:
      r

def rest.unpart(+l: L.Link, m: Maybe<&2, U32>, +c: U32, +h: I.Ranks(), +p: Nat, +o: Nat, +r: Rest(l, h, p, Nat.add(I.one_if(is_listed(m, l, c)), o))) -> Rest(L.Link.unpart(l, m, c), h, p, o):
  match m:
    case Some{+k}:
      rest.unpart.at(I.call(l, k), l, k, c, h, p, o, {==}, r)
    case None{}:
      r

# all that it listed is missing now
def rest.bare(+l: L.Link, +c: U32, +h: I.Ranks(), +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +o: Nat,
  +hx: {I.call(l, c) == Some{L.Call{node, w, t, under, root, is_open, runs, ans, parts, away}} : Maybe<&2, L.Call>}, +r: Rest(l, h, p, o)) -> Rest(L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{})), h, Nat.add(W.count(~Unit, parts), p), o):
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, w, t, under, root, is_open, runs, ans, parts, away}}, hx) :
    Rest(L.Link.edit.if(Maybe.is_some(&2, L.Call, _), l, c, L.Call.with_parts(Maybe.default(&2, L.Call, _, L.Call.none()), Tr.Tree.none{})), h, Nat.add(W.count(~Unit, parts), p), o)
  rest.put(l, h, c, L.Call{node, w, t, under, root, is_open, runs, ans, parts, away}, L.Call{node, w, t, under, root, is_open, runs, ans, Tr.Tree.none{}, away}, p, o, Nat.add(W.count(~Unit, parts), p), o, hx, {==},
    fits.bare(parts, away, fits.of(l, h, p, o, c, L.Call{node, w, t, under, root, is_open, runs, ans, parts, away}, hx, r)),
    step.bare(W.count(~Unit, parts), I.one_if(is_open && Maybe.is_some(&2, U32, under)), p, o), r)
