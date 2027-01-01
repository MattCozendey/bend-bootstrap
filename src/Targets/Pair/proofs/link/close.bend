# A call is closed
# ================
#
# Written by mkclose.py. The one who offered it does not count on it any longer. All that hangs below it is stopped, and when it is a call of the outside, the outside has nothing of it any longer.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/taut.bend as Tt
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./keys.bend as Ks
import ./atoms.bend as At
import ./tables.bend as Tb
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./traces.bend as Tc
import ./stops.bend as St
import ./free.bend as Fr
import ./facts.bend as Fc
import ./direct.bend as Dc
import ./roots.bend as Rt
import ./to_close.bend as Tl
import ./to_part.bend as Tp
import ./shut.bend as Sh
import ./shut_part.bend as Sp
import ./closed.bend as Cl

# There are enough steps
# ----------------------

def le.both(+x: Nat, +y: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, z: Li.Le(x, y), e: Li.Le(a, c), f: Li.Le(b, d)) -> Li.Le(Nat.add(x, Nat.add(a, b)), Nat.add(y, Nat.add(c, d))):
  Li.le([x, y, a, b, c, d], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{4n}}, Li.Two{Li.E.v{3n}, Li.E.v{5n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{4n}, Li.E.v{5n}}},
    Tuple{z, Tuple{e, Tuple{f, Unit{}}}}, {==})

def sum.le(~f: U32 -> L.Call -> Nat, ~g: U32 -> L.Call -> Nat, ~h: @+x: L.Call -> Li.Le(f(0, x), g(0, x)), t: L.Dict(L.Call)) -> Li.Le(I.sum(~L.Call, ~f, t, 0), I.sum(~L.Call, ~g, t, 0)):
  match t:
    case Tr.Tree.none{}:
      {==}
    case Tr.Tree.node{None{}, +lo, +hi}:
      le.both(0n, 0n, I.sum(~L.Call, ~f, lo, 0), I.sum(~L.Call, ~f, hi, 0), I.sum(~L.Call, ~g, lo, 0), I.sum(~L.Call, ~g, hi, 0), {==}, sum.le(~f, ~g, ~h, lo), sum.le(~f, ~g, ~h, hi))
    case Tr.Tree.node{Some{+x}, +lo, +hi}:
      le.both(f(0, x), g(0, x), I.sum(~L.Call, ~f, lo, 0), I.sum(~L.Call, ~f, hi, 0), I.sum(~L.Call, ~g, lo, 0), I.sum(~L.Call, ~g, hi, 0), h(x), sum.le(~f, ~g, ~h, lo), sum.le(~f, ~g, ~h, hi))

def pick.le(b: Bool, +n: Nat) -> Li.Le(Bool.pick(Nat, b, n, 0n), n):
  match b:
    case True{}:
      K.le.refl(n)
    case False{}:
      Li.le.zero(n)

def due.le(+x: L.Call) -> Li.Le(St.due(0, x), W.call.parts(0, x)):
  pick.le(St.Runs.is_at(L.Call.runs(x)), W.call.parts(0, x))

def one.le(+x: L.Call) -> Li.Le(W.call.is_part(0, x), 1n):
  pick.le(L.Call.is_open(x) && Maybe.is_some(&2, U32, L.Call.under(x)), 1n)

def names.top(s: L.Supply, +a: Nat, h: W.Names.is(s, a)) -> Li.Le(a, U32.to_nat(L.Supply.top(s))):
  match s:
    case L.Supply{+top, +ns}:
      Li.le([a, List.length(&2, U32, ns), U32.to_nat(top)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, Tuple{Re.le.eq(Nat.add(a, List.length(&2, U32, ns)), U32.to_nat(top), h), Unit{}}, {==})

def fuel.le(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat, +p: Nat, h1: Li.Le(a, b), h2: Li.Le(Nat.add(b, p), Nat.add(c, 0n)), h3: Li.Le(c, d), h4: Li.Le(d, e)) -> Li.Le(Nat.add(1n, a), 1n+e):
  Li.le([a, b, c, d, e, p], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{5n}}, Li.E.a{Li.E.v{2n}, Li.E.k{0n}}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
    Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.v{4n}}, Tuple{h1, Tuple{h2, Tuple{h3, Tuple{h4, Unit{}}}}}, {==})

# one call is pending: the parts are at most the calls, and these at most the numbers that were ever used
def fuel(+l: L.Link, +h: Re.Held, +p: Nat, r: Rs.Rest(l, h, p, 0n)) -> Li.Le(Nat.add(1n, St.left(L.Link.calls(l))), 1n+U32.to_nat(L.Supply.top(L.Link.names(l)))):
  match r:
    case Tuple{Tuple{_, Tuple{_, Tuple{Tuple{ha, hb}, _}}}, _}:
      fuel.le(St.left(L.Link.calls(l)), Re.parts(L.Link.calls(l)), Re.parted(L.Link.calls(l)), Re.all(L.Link.calls(l)), U32.to_nat(L.Supply.top(L.Link.names(l))), p,
        sum.le(~St.due, ~W.call.parts, ~due.le, L.Link.calls(l)), hb, sum.le(~W.call.is_part, ~W.one(~L.Call), ~one.le, L.Link.calls(l)), names.top(L.Link.names(l), Re.all(L.Link.calls(l)), ha))

def stop.all(+l: L.Link, +q: St.Mid, +c: U32, +p: Nat, +f: St.Fine(l, q, [c], p, 0n)) -> Fr.Then(l, L.Link.stop_all(l, [c]), q, Nil{}, p, 0n, Nil{}, Nil{}):
  St.stops(1n+U32.to_nat(L.Supply.top(L.Link.names(l))), [c], l, q, p, 0n, f, fuel(l, St.Mid.h(q), p, Fr.fine.rest(l, q, [c], p, 0n, f)))

# Nothing below a root that is over waits for an answer
# -----------------------------------------------------

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def none.part(o: Bool, a: Bool, r: Bool, h: So(Tt.so(o && r, False{}))) -> So(Bool.not(o && (a && r))):
  match o a r:
    case False{} _ _:
      {==}
    case True{} False{} _:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} True{} True{}:
      h

def up.no(+o: Bool, +a: Bool, +r: Bool, +o2: Bool, +a2: Bool, +r2: Bool, +w: Bool, +h: So(Tt.so(o && (a && (r && True{})), o2 && (a2 && (r2 && w)))), g: So(Tt.so(w, Bool.not(o2 && (a2 && r2))))) -> So(Bool.not(o && (a && r))):
  Tt.by(7n, [Tt.F.so{Tt.F.and{Tt.F.v{0n}, Tt.F.and{Tt.F.v{1n}, Tt.F.and{Tt.F.v{2n}, Tt.F.t{}}}}, Tt.F.and{Tt.F.v{3n}, Tt.F.and{Tt.F.v{4n}, Tt.F.and{Tt.F.v{5n}, Tt.F.v{6n}}}}}, Tt.F.so{Tt.F.v{6n}, Tt.F.not{Tt.F.and{Tt.F.v{3n}, Tt.F.and{Tt.F.v{4n}, Tt.F.v{5n}}}}}],
    Tt.F.not{Tt.F.and{Tt.F.v{0n}, Tt.F.and{Tt.F.v{1n}, Tt.F.v{2n}}}}, [o, a, r, o2, a2, r2, w], Tuple{h, Tuple{g, Unit{}}}, Unit{}, {==})

def when(b: Bool, -x: Bool, f: So(b) -> So(x)) -> So(Tt.so(b, x)):
  match b:
    case True{}:
      f({==})
    case False{}:
      {==}

def lone.none(+l: L.Link, +c: U32, +j: U32, h: {I.call(l, j) == None{} : Maybe<&2, L.Call>}) -> So(Bool.not(I.c.open(l, j) && (I.c.silent(l, j) && I.c.root(l, j, c)))):
  St.there.no(l, j, h, y => L.Call.is_open(y), I.c.silent(l, j) && I.c.root(l, j, c))

# n: more than the depth of j
def lone(n: Nat, m: Maybe<&2, L.Call>, +l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +old: St.Spots(l, Fr.with(q, zs, [c], Nil{}, Nil{}), Nil{}), +ho: So(Bool.not(I.c.open(l, c))), +j: U32, +h: {I.call(l, j) == m : Maybe<&2, L.Call>},
  hn: {Nat.is_lt(I.rank(St.Mid.g(q), j), n) == True{} : Bool}) -> So(Bool.not(I.c.open(l, j) && (I.c.silent(l, j) && I.c.root(l, j, c)))):
  match n m:
    case 0n _:
      K.lt.zero(So(Bool.not(I.c.open(l, j) && (I.c.silent(l, j) && I.c.root(l, j, c)))), I.rank(St.Mid.g(q), j), hn)
    case 1n+_ None{}:
      lone.none(l, c, j, h)
    case 1n+_ Some{L.Call{+node, +w1, +t0, None{}, +root, +is_open, +runs, +ans, +parts, +away}}:
      none.part(I.c.open(l, j), I.c.silent(l, j), I.c.root(l, j, c),
        (%At.of.at(l, j, L.Call{node, w1, t0, None{}, root, is_open, runs, ans, parts, away}, y => Maybe.is_some(&2, U32, L.Call.under(y)), h) : So(Tt.so(I.c.open(l, j) && I.c.root(l, j, c), _));
          Rt.roots.part(l, St.Mid.d(q), St.Mid.g(q), c, Nil{}, zs, [c], Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), old, ho, L.Who.one{}, j, 0, 0)))
    case 1n++m Some{L.Call{+node, +w1, +t0, Some{+k}, +root, +is_open, +runs, +ans, +parts, +away}}:
      up.no(I.c.open(l, j), I.c.silent(l, j), I.c.root(l, j, c), I.c.open(l, k), I.c.silent(l, k), I.c.root(l, k, c), I.g.less(St.Mid.g(q), k, j),
        (%Fr.at.is(l, j, L.Call{node, w1, t0, Some{k}, root, is_open, runs, ans, parts, away}, y => I.is_at(L.Call.under(y), k), True{}, h, At.eq.refl(k)) :
            So(Tt.so(I.c.open(l, j) && (I.c.silent(l, j) && (I.c.root(l, j, c) && _)), I.c.open(l, k) && (I.c.silent(l, k) && (I.c.root(l, k, c) && I.g.less(St.Mid.g(q), k, j)))));
          Rt.roots.up(l, St.Mid.d(q), St.Mid.g(q), c, Nil{}, zs, [c], Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), old, ho, L.Who.one{}, j, k, 0)),
        when(I.g.less(St.Mid.g(q), k, j), Bool.not(I.c.open(l, k) && (I.c.silent(l, k) && I.c.root(l, k, c))),
          e => lone(m, I.call(l, k), l, q, c, zs, old, ho, k, {==}, K.lt.le.lt(I.rank(St.Mid.g(q), k), I.rank(St.Mid.g(q), j), m, e, K.lt.le(I.rank(St.Mid.g(q), j), 1n+m, hn)))))

type Lone is Data:
  Lone{l: L.Link, q: St.Mid, c: U32, zs: L.Us()}

def lone.know(q: Lone) -> Data:
  match q:
    case Lone{+l, +q, +c, +zs}:
      K.P2(St.Spots(l, Fr.with(q, zs, [c], Nil{}, Nil{}), Nil{}), So(Bool.not(I.c.open(l, c))))

def lone.goal(q: Lone, +j: U32) -> Data:
  match q:
    case Lone{+l, +q, +c, +zs}:
      So(Bool.not(I.c.open(l, j) && (I.c.silent(l, j) && (Bool.not(I.c.goes(l, j)) && I.c.root(l, j, c)))))

def weaker(o: Bool, a: Bool, g: Bool, r: Bool, h: So(Bool.not(o && (a && r)))) -> So(Bool.not(o && (a && (g && r)))):
  match o a g:
    case False{} _ _:
      {==}
    case True{} False{} _:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} True{} True{}:
      h

def lone.each(+q: Lone, +hs: lone.know(q), +j: U32) -> lone.goal(q, j):
  match q hs:
    case Lone{+l, +q, +c, +zs} Tuple{+old, +ho}:
      weaker(I.c.open(l, j), I.c.silent(l, j), Bool.not(I.c.goes(l, j)), I.c.root(l, j, c), lone(1n+I.rank(St.Mid.g(q), j), I.call(l, j), l, q, c, zs, old, ho, j, {==}, K.lt.next(I.rank(St.Mid.g(q), j))))

# The step itself
# ---------------

def shut.link(+l: L.Link, +c: U32, +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks()) -> L.Link:
  L.Link.unpart(L.Link.unopen(L.Link.far(L.Link.put(l, c, L.Call{node, w1, t0, under, root, False{}, runs, ans, parts, Tr.Tree.none{}}), w1, c), w1, t0), under, c)

def listed.same(m: Maybe<&2, U32>, +l: L.Link, +c: U32, +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hx: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}) ->
  {Rs.is_listed(m, L.Link.unopen(L.Link.far(L.Link.put(l, c, L.Call{node, w1, t0, under, root, False{}, runs, ans, parts, Tr.Tree.none{}}), w1, c), w1, t0), c) == Rs.is_listed(m, l, c) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+k}:
      +a = {L.Link.put(l, c, L.Call{node, w1, t0, under, root, False{}, runs, ans, parts, Tr.Tree.none{}}) : L.Link}
      +b = {L.Link.far(a, w1, c) : L.Link}
      Equal.trans(Bool, I.c.part(L.Link.unopen(b, w1, t0), k, c), I.c.part(b, k, c), I.c.part(l, k, c),
        At.of.to(b, L.Link.unopen(b, w1, t0), k, y => L.Dict.has(~Unit, L.Call.parts(y), c), At.set.calls(b, w1, L.Side.with_open(L.Link.side(b, w1), Tr.Tree.del(~U32, L.Side.open(L.Link.side(b, w1)), t0)))),
        Equal.trans(Bool, I.c.part(b, k, c), I.c.part(a, k, c), I.c.part(l, k, c), At.of.to(a, b, k, y => L.Dict.has(~Unit, L.Call.parts(y), c), At.set.calls(a, w1, L.Side.with_near(L.Link.side(a, w1), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(a, w1)), c)))),
          At.of.keep(l, c, L.Call{node, w1, t0, under, root, True{}, runs, ans, parts, away}, L.Call{node, w1, t0, under, root, False{}, runs, ans, parts, Tr.Tree.none{}}, k, y => L.Dict.has(~Unit, L.Call.parts(y), c), hx, {==})))

def shut.step(+a: Nat, +u: Nat, +p: Nat, +p2: Nat, +b: Nat, hc: Li.Le(Nat.add(u, p2), Nat.add(b, p))) -> Li.Le(Nat.add(Nat.add(a, u), Nat.add(p2, 0n)), Nat.add(Nat.add(a, 0n), Nat.add(p, Nat.add(b, 0n)))):
  Li.le([a, u, p, p2, b], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{3n}}, Li.E.a{Li.E.v{4n}, Li.E.v{2n}}}], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{3n}, Li.E.k{0n}}},
    Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{0n}}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{4n}, Li.E.k{0n}}}}, Tuple{hc, Unit{}}, {==})

def fits.none(-parts: L.Marks(), -away: L.Marks(), h: K.P2(Ks.Fit(Unit, parts), Ks.Fit(Unit, away))) -> K.P2(Ks.Fit(Unit, parts), Ks.Fit(Unit, Tr.Tree.none{})):
  match h:
    case Tuple{a, _}:
      Tuple{a, Unit{}}

# p: how many calls are not listed by the one that they are a part of. The call c is one of them, or it is listed
def shut.rest(+l: L.Link, +h: Re.Held, +c: U32, +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +p2: Nat, +hx: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>},
  +hc: Li.Le(Nat.add(I.one_if(Maybe.is_some(&2, U32, under)), p2), Nat.add(I.one_if(Rs.is_listed(under, l, c)), p)), +r: Rs.Rest(l, h, p, 0n)) -> Rs.Rest(shut.link(l, c, node, w1, t0, under, root, runs, ans, parts), h, p2, 0n):
  +a = {L.Link.put(l, c, L.Call{node, w1, t0, under, root, False{}, runs, ans, parts, Tr.Tree.none{}}) : L.Link}
  +b = {L.Link.far(a, w1, c) : L.Link}
  +k = {L.Link.unopen(b, w1, t0) : L.Link}
  +g = {Nat.add(I.one_if(Rs.is_listed(under, l, c)), 0n) : Nat}
  Rs.rest.unpart(k, under, c, h, p2, 0n, (%Equal.sym(Bool, Rs.is_listed(under, k, c), Rs.is_listed(under, l, c), listed.same(under, l, c, node, w1, t0, under, root, runs, ans, parts, away, hx)) : Rs.Rest(k, h, p2, Nat.add(I.one_if(_), 0n));
    Rs.rest.unopen(b, w1, t0, h, p2, g, Rs.rest.far(a, w1, c, h, p2, g, Rs.rest.put(l, h, c, L.Call{node, w1, t0, under, root, True{}, runs, ans, parts, away}, L.Call{node, w1, t0, under, root, False{}, runs, ans, parts, Tr.Tree.none{}}, p, 0n, p2, g, hx, {==}, fits.none(parts, away, Rs.fits.of(l, h, p, 0n, c, L.Call{node, w1, t0, under, root, True{}, runs, ans, parts, away}, hx, r)),
      shut.step(W.count(~Unit, parts), I.one_if(Maybe.is_some(&2, U32, under)), p, p2, I.one_if(Rs.is_listed(under, l, c)), hc), r)))))

def shut.has(r: L.Runs, -node: U32, -w1: L.Who, -t0: U32, -under: Maybe<&2, U32>, -root: Maybe<&2, U32>, -a: L.Answer, -parts: L.Marks(), -away: L.Marks()) ->
  {Tc.Call.has(L.Call{node, w1, t0, under, root, False{}, r, a, parts, Tr.Tree.none{}}) == Tc.Call.has(L.Call{node, w1, t0, under, root, True{}, r, a, parts, away}) : Maybe<&2, Tc.Has>}:
  match r:
    case L.Runs.at{_}:
      {==}
    case L.Runs.stop{_}:
      {==}
    case L.Runs.new{_}:
      {==}
    case L.Runs.none{}:
      {==}

def shut.turn(+l: L.Link, +c: U32, +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hx: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}) -> Tc.Turn(l, shut.link(l, c, node, w1, t0, under, root, runs, ans, parts), [c], Nil{}):
  +a = {L.Link.put(l, c, L.Call{node, w1, t0, under, root, False{}, runs, ans, parts, Tr.Tree.none{}}) : L.Link}
  +b = {L.Link.far(a, w1, c) : L.Link}
  +k = {L.Link.unopen(b, w1, t0) : L.Link}
  Tc.turn.then(l, k, L.Link.unpart(k, under, c), [c], Nil{}, Nil{}, Nil{}, Tc.turn.then(l, b, k, [c], Nil{}, Nil{}, Nil{}, Tc.turn.then(l, a, b, [c], Nil{}, Nil{}, Nil{},
    Tc.turn.put(True{}, False{}, l, c, L.Call{node, w1, t0, under, root, True{}, runs, ans, parts, away}, L.Call{node, w1, t0, under, root, False{}, runs, ans, parts, Tr.Tree.none{}}, hx, {==}, shut.has(runs, node, w1, t0, under, root, ans, parts, away), Tc.new.ans(runs, node, w1, t0, under, root, True{}, False{}, ans, ans, parts, away, Tr.Tree.none{}), Unit{}), Tc.turn.far(a, w1, c)), Tc.turn.unopen(b, w1, t0)), Tc.turn.unpart(k, under, c))

# After it
# --------

def open.no(m: Maybe<&2, L.Call>, h: {I.by(L.Call, Tc.Opn, m, Tc.Call.opn) == None{} : Maybe<&2, Tc.Opn>}) -> {I.there(L.Call, m, y => L.Call.is_open(y)) == False{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{L.Call{_, _, _, _, _, False{}, _, _, _, _}}:
      {==}
    case Some{L.Call{node, w1, t0, under, root, True{}, _, _, _, _}}:
      K.none.some(Tc.Opn, {True{} == False{} : Bool}, Tc.Opn{node, w1, t0, under, root}, Equal.sym(Maybe<&2, Tc.Opn>, Some{Tc.Opn{node, w1, t0, under, root}}, None{}, h))

def cut.of(-l: L.Link, -m: L.Link, +c: U32, h: Tc.Turn.at(l, m, [c], Nil{}, c)) -> {Tc.opn(m, c) == None{} : Maybe<&2, Tc.Opn>}:
  match h:
    case Tuple{a, _}:
      Equal.trans(Maybe<&2, Tc.Opn>, Tc.opn(m, c), Tb.pick(Tc.Opn, U32.is_eq(c, c) || False{}, None{}, Tc.opn(l, c)), None{}, a,
        (%Equal.sym(Bool, U32.is_eq(c, c), True{}, At.eq.refl(c)) : {Tb.pick(Tc.Opn, _ || False{}, None{}, Tc.opn(l, c)) == None{} : Maybe<&2, Tc.Opn>}; {==}))

# what was cut stays so
def cut.at(-l: L.Link, -m: L.Link, +c: U32, h: Tc.Turn(l, m, [c], Nil{})) -> {Tc.opn(m, c) == None{} : Maybe<&2, Tc.Opn>}:
  match h:
    case Tuple{_, e}:
      cut.of(l, m, c, Ev.out(k => Tc.Turn.at(l, m, [c], Nil{}, k), e, c))

def not.open(+m: L.Link, +c: U32, h: {Tc.opn(m, c) == None{} : Maybe<&2, Tc.Opn>}) -> So(Bool.not(I.c.open(m, c))):
  %Equal.sym(Bool, I.c.open(m, c), False{}, open.no(I.call(m, c), h)) : So(Bool.not(_))
  {==}

def not.due(o: Bool, -a: Bool, -b: Bool, h: So(Bool.not(o))) -> So(Bool.not(o && a) || b):
  match o:
    case True{}:
      K.ff(So(Bool.not(a) || b), h)
    case False{}:
      {==}

# the last part of a close: the call is taken out when nobody runs it
def close.tidy(+l: L.Link, +m: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +ps: L.Us(), +p: Nat, +t: Tc.Turn(l, m, [c], Nil{}), +f: St.Fine(m, Fr.with(q, Con{c, zs}, Nil{}, Nil{}, ps), Nil{}, p, 0n)) -> Fr.Then(l, L.Link.tidy(m, c), Fr.with(q, zs, Nil{}, Nil{}, ps), Nil{}, p, 0n, [c], Nil{}):
  Fr.then.more(l, m, L.Link.tidy(m, c), Fr.with(q, zs, Nil{}, Nil{}, ps), p, 0n, [c], Nil{}, t, Fr.tidy.one(I.call(m, c), m, q, c, zs, Nil{}, Nil{}, ps, p, 0n, {==}, f,
    not.due(I.c.open(m, c), I.c.silent(m, c) && Bool.not(I.c.goes(m, c)), I.x.freed(m, I.X{Nil{}, Con{c, zs}, Nil{}, Nil{}, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c), not.open(m, c, cut.at(l, m, c, t)))))

# An offer of a role
# ------------------

def close.part.link(+l: L.Link, +c: U32, +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks()) -> L.Link:
  L.Link.tidy(L.Link.stop_all(shut.link(l, c, node, w1, t0, under, root, runs, ans, parts), [c]), c)

# c is one of the parts that are still to be closed
def close.part(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +ps: L.Us(), +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +p2: Nat, +hx: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>},
  +hw: So(Bool.not(L.Who.is_same(w1, L.Who.out{}))), +hc: Li.Le(Nat.add(I.one_if(Maybe.is_some(&2, U32, under)), p2), Nat.add(I.one_if(Rs.is_listed(under, l, c)), p)), +f: St.Fine(l, Fr.with(q, zs, Nil{}, Nil{}, Con{c, ps}), Nil{}, p, 0n)) ->
  Fr.Then(l, close.part.link(l, c, node, w1, t0, under, root, runs, ans, parts), Fr.with(q, zs, Nil{}, Nil{}, ps), Nil{}, p2, 0n, [c], Nil{}):
  +k = {shut.link(l, c, node, w1, t0, under, root, runs, ans, parts) : L.Link}
  +m = {L.Link.stop_all(k, [c]) : L.Link}
  +g = {stop.all(k, Fr.with(q, Con{c, zs}, Nil{}, Nil{}, ps), c, p2, Tuple{Sp.shut_part(l, St.Mid.d(q), St.Mid.g(q), c, node, w1, t0, under, root, runs, ans, parts, away, Nil{}, zs, Nil{}, Nil{}, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), hx, Fr.fine.spots(l, Fr.with(q, zs, Nil{}, Nil{}, Con{c, ps}), Nil{}, p, 0n, f), hw),
    shut.rest(l, St.Mid.h(q), c, node, w1, t0, under, root, runs, ans, parts, away, p, p2, hx, hc, Fr.fine.rest(l, Fr.with(q, zs, Nil{}, Nil{}, Con{c, ps}), Nil{}, p, 0n, f))}) : Fr.Then(k, m, Fr.with(q, Con{c, zs}, Nil{}, Nil{}, ps), Nil{}, p2, 0n, Nil{}, Nil{})}
  close.tidy(l, m, q, c, zs, ps, p2, Tc.turn.then(l, k, m, [c], Nil{}, Nil{}, Nil{}, shut.turn(l, c, node, w1, t0, under, root, runs, ans, parts, away, hx), Fr.then.turn(k, m, Fr.with(q, Con{c, zs}, Nil{}, Nil{}, ps), Nil{}, p2, 0n, Nil{}, Nil{}, g)),
    Fr.then.fine(k, m, Fr.with(q, Con{c, zs}, Nil{}, Nil{}, ps), Nil{}, p2, 0n, Nil{}, Nil{}, g))

def so.not(n: Bool, -r: Bool, h: So(Bool.not(n) || r)) -> So(Tt.so(n, r)):
  match n:
    case True{}:
      h
    case False{}:
      {==}

# a role that offered it does not wait for it by its name
def quiet.at(w: L.Who, v: L.Who, n: L.Who -> Bool, -r: L.Who -> Bool, h: So(Bool.not(n(w)) || r(w))) -> So(Tt.so(L.Who.is_same(w, v) && n(v), r(v))):
  match w v:
    case L.Who.one{} L.Who.one{}:
      so.not(n(L.Who.one{}), r(L.Who.one{}), h)
    case L.Who.two{} L.Who.two{}:
      so.not(n(L.Who.two{}), r(L.Who.two{}), h)
    case L.Who.out{} L.Who.out{}:
      so.not(n(L.Who.out{}), r(L.Who.out{}), h)
    case L.Who.one{} L.Who.two{}:
      {==}
    case L.Who.one{} L.Who.out{}:
      {==}
    case L.Who.two{} L.Who.one{}:
      {==}
    case L.Who.two{} L.Who.out{}:
      {==}
    case L.Who.out{} L.Who.one{}:
      {==}
    case L.Who.out{} L.Who.two{}:
      {==}

def to.part.at(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +ps: L.Us(), +x: L.Call, +v: L.Who, +hx: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, hq: So(Bool.not(I.s.named(l, L.Call.from(x), c)) || (I.s.runs(l, L.Call.from(x)) || I.x.over(I.X{Nil{}, zs, Nil{}, Nil{}, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, L.Call.from(x))))) -> {Tt.so(I.c.from(l, c, v) && I.s.named(l, v, c), I.s.runs(l, v) || I.x.over(I.X{Nil{}, zs, Nil{}, Nil{}, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, v)) == True{} : Bool}:
  %Equal.sym(Bool, I.c.from(l, c, v), L.Who.is_same(L.Call.from(x), v), At.of.at(l, c, x, y => L.Who.is_same(L.Call.from(y), v), hx)) : So(Tt.so(_ && I.s.named(l, v, c), I.s.runs(l, v) || I.x.over(I.X{Nil{}, zs, Nil{}, Nil{}, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, v)))
  quiet.at(L.Call.from(x), v, w => I.s.named(l, w, c), w => I.s.runs(l, w) || I.x.over(I.X{Nil{}, zs, Nil{}, Nil{}, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, w), hq)

def to.part(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +ps: L.Us(), +x: L.Call, +p: Nat, +hx: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, +hq: So(Bool.not(I.s.named(l, L.Call.from(x), c)) || (I.s.runs(l, L.Call.from(x)) || I.x.over(I.X{Nil{}, zs, Nil{}, Nil{}, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, L.Call.from(x)))), f: St.Fine(l, Fr.with(q, zs, Nil{}, Nil{}, ps), Nil{}, p, 0n)) -> St.Fine(l, Fr.with(q, zs, Nil{}, Nil{}, Con{c, ps}), Nil{}, p, 0n):
  match f:
    case Tuple{old, r}:
      Tuple{Tp.to_part(l, St.Mid.d(q), St.Mid.g(q), c, Nil{}, zs, Nil{}, Nil{}, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), old,
        W.Three{to.part.at(l, q, c, zs, ps, x, L.Who.one{}, hx, hq), to.part.at(l, q, c, zs, ps, x, L.Who.two{}, hx, hq), to.part.at(l, q, c, zs, ps, x, L.Who.out{}, hx, hq)}), r}

def to.freed.at(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +ps: L.Us(), +x: L.Call, +v: L.Who, +hx: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, hq: So(Bool.not(I.s.named(l, L.Call.from(x), c)) || (I.s.runs(l, L.Call.from(x)) || I.x.over(I.X{Nil{}, zs, [c], Nil{}, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, L.Call.from(x))))) -> {Tt.so(I.c.from(l, c, v) && I.s.named(l, v, c), I.s.runs(l, v) || I.x.over(I.X{Nil{}, zs, [c], Nil{}, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, v)) == True{} : Bool}:
  %Equal.sym(Bool, I.c.from(l, c, v), L.Who.is_same(L.Call.from(x), v), At.of.at(l, c, x, y => L.Who.is_same(L.Call.from(y), v), hx)) : So(Tt.so(_ && I.s.named(l, v, c), I.s.runs(l, v) || I.x.over(I.X{Nil{}, zs, [c], Nil{}, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, v)))
  quiet.at(L.Call.from(x), v, w => I.s.named(l, w, c), w => I.s.runs(l, w) || I.x.over(I.X{Nil{}, zs, [c], Nil{}, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, w), hq)

def to.freed(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +ps: L.Us(), +x: L.Call, +p: Nat, +hx: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, +hq: So(Bool.not(I.s.named(l, L.Call.from(x), c)) || (I.s.runs(l, L.Call.from(x)) || I.x.over(I.X{Nil{}, zs, [c], Nil{}, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, L.Call.from(x)))), f: St.Fine(l, Fr.with(q, zs, [c], Nil{}, ps), Nil{}, p, 0n)) -> St.Fine(l, Fr.with(q, zs, [c], Nil{}, Con{c, ps}), Nil{}, p, 0n):
  match f:
    case Tuple{old, r}:
      Tuple{Tp.to_part(l, St.Mid.d(q), St.Mid.g(q), c, Nil{}, zs, [c], Nil{}, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), old,
        W.Three{to.freed.at(l, q, c, zs, ps, x, L.Who.one{}, hx, hq), to.freed.at(l, q, c, zs, ps, x, L.Who.two{}, hx, hq), to.freed.at(l, q, c, zs, ps, x, L.Who.out{}, hx, hq)}), r}

# A call of the outside
# ---------------------

# all of a call but its list outside, and that list
def put.away(m: Maybe<&2, L.Call>, b: L.Marks()) -> Maybe<&2, L.Call>:
  match m:
    case Some{y}:
      Some{L.Call.with_away(y, b)}
    case None{}:
      None{}

def back.away(y: L.Call, -b: L.Marks()) -> {put.away(Fr.bare(y), b) == Some{L.Call.with_away(y, b)} : Maybe<&2, L.Call>}:
  match y:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def again.of(+y: L.Call, +x: L.Call, -b: L.Marks(), e: {L.Call.with_away(y, b) == y : L.Call}, h: {Fr.bare(y) == Fr.bare(x) : Maybe<&2, L.Call>}) -> {Some{y} == Some{L.Call.with_away(x, b)} : Maybe<&2, L.Call>}:
  Equal.trans(Maybe<&2, L.Call>, Some{y}, put.away(Fr.bare(y), b), Some{L.Call.with_away(x, b)},
    (%Equal.sym(Maybe<&2, L.Call>, put.away(Fr.bare(y), b), Some{L.Call.with_away(y, b)}, back.away(y, b)) : {Some{y} == _ : Maybe<&2, L.Call>}; Equal.cong(L.Call, Maybe<&2, L.Call>, z => Some{z}, y, L.Call.with_away(y, b), Equal.sym(L.Call, L.Call.with_away(y, b), y, e))),
    Equal.trans(Maybe<&2, L.Call>, put.away(Fr.bare(y), b), put.away(Fr.bare(x), b), Some{L.Call.with_away(x, b)}, Equal.cong(Maybe<&2, L.Call>, Maybe<&2, L.Call>, z => put.away(z, b), Fr.bare(y), Fr.bare(x), h), back.away(x, b)))

def again(-m: Maybe<&2, L.Call>, y: L.Call, +x: L.Call, h: {Fr.bare(y) == Fr.bare(x) : Maybe<&2, L.Call>}) -> {Some{y} == Some{L.Call.with_away(x, L.Call.away(y))} : Maybe<&2, L.Call>}:
  match y:
    case L.Call{node, w1, t0, under, root, is_open, runs, ans, parts, away}:
      again.of(L.Call{node, w1, t0, under, root, is_open, runs, ans, parts, away}, x, away, {==}, h)

def there.again(m: Maybe<&2, L.Call>, +x: L.Call, h: {I.by(L.Call, L.Call, m, Fr.bare) == Fr.bare(x) : Maybe<&2, L.Call>}) -> {m == Some{L.Call.with_away(x, L.Call.away(St.read(m)))} : Maybe<&2, L.Call>}:
  match m:
    case Some{y}:
      again(Some{y}, y, x, h)
    case None{}:
      K.none.some(L.Call, {None{} == Some{L.Call.with_away(x, L.Call.away(L.Call.none()))} : Maybe<&2, L.Call>}, L.Call.with_away(x, Tr.Tree.none{}), h)

def not.false(b: Bool, h: So(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.sym(Bool, False{}, True{}, h)
    case False{}:
      {==}

def or.not(n: Bool, -r: Bool, h: So(Bool.not(n))) -> So(Bool.not(n) || r):
  match n:
    case True{}:
      K.ff(So(r), h)
    case False{}:
      {==}

def from.out(+l: L.Link, +c: U32, +x: L.Call, -b: Bool, hx: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, e: {L.Who.is_same(L.Call.from(x), L.Who.out{}) == True{} : Bool}, h: So(Tt.so(I.c.from(l, c, L.Who.out{}), b))) -> So(b):
  Tt.so.get(I.c.from(l, c, L.Who.out{}), b, Fr.at.is(l, c, x, y => L.Who.is_same(L.Call.from(y), L.Who.out{}), True{}, hx, e), h)

def fit.away(-parts: L.Marks(), -away: L.Marks(), h: K.P2(Ks.Fit(Unit, parts), Ks.Fit(Unit, away))) -> Ks.Fit(Unit, away):
  match h:
    case Tuple{_, b}:
      b

def after.free(+l: L.Link, +a: L.Link, +m: L.Link, +q: St.Mid, -p: Nat, +c: U32, +done: L.Us(), t: Tc.Turn(l, a, Nil{}, done), g: Fr.Then(a, m, q, Nil{}, p, 0n, [c], Nil{})) -> Fr.Then(l, m, q, Nil{}, p, 0n, [c], done):
  match g:
    case Tuple{f, u}:
      Tuple{f, Tc.turn.then(l, a, m, Nil{}, done, [c], Nil{}, t, u)}

def flag.no(+b: Bool, +p: Nat, +g: Nat, h: So(Bool.not(b))) -> Li.Le(Nat.add(I.one_if(b), p), Nat.add(g, p)):
  %Equal.sym(Bool, b, False{}, not.false(b, h)) : Li.Le(Nat.add(I.one_if(_), p), Nat.add(g, p))
  K.le.right(g, p)

# below c nobody waits. So it is no root any longer that is still to be freed
def close.root(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +p: Nat, +ho: So(Bool.not(I.c.open(l, c))), f: St.Fine(l, Fr.with(q, zs, [c], Nil{}, Nil{}), Nil{}, p, 0n)) -> St.Fine(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n):
  match f:
    case Tuple{+old, r}:
      Tuple{Cl.closed(l, St.Mid.d(q), St.Mid.g(q), c, Nil{}, zs, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), old, Ev.in(~Lone, ~lone.know, ~lone.goal, ~lone.each, Lone{l, q, c, zs}, Tuple{old, ho})), r}

# m: the link after the calls outside were freed
def close.out.then(+m: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +node: U32, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +a2: L.Marks(), +p: Nat, +hx: {I.call(m, c) == Some{L.Call{node, L.Who.out{}, t0, under, root, True{}, runs, ans, parts, a2}} : Maybe<&2, L.Call>}, +f: St.Fine(m, Fr.with(q, zs, [c], Nil{}, Nil{}), Nil{}, p, 0n)) ->
  Fr.Then(m, close.part.link(m, c, node, L.Who.out{}, t0, under, root, runs, ans, parts), Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, [c], Nil{}):
  +old = {Fr.fine.spots(m, Fr.with(q, zs, [c], Nil{}, Nil{}), Nil{}, p, 0n, f) : St.Spots(m, Fr.with(q, zs, [c], Nil{}, Nil{}), Nil{})}
  +k = {shut.link(m, c, node, L.Who.out{}, t0, under, root, runs, ans, parts) : L.Link}
  +n = {L.Link.stop_all(k, [c]) : L.Link}
  +g1 = {to.freed(m, q, c, zs, Nil{}, L.Call{node, L.Who.out{}, t0, under, root, True{}, runs, ans, parts, a2}, p, hx, or.not(I.s.named(m, L.Who.out{}, c), I.s.runs(m, L.Who.out{}) || I.x.over(I.X{Nil{}, zs, [c], Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, L.Who.out{}),
    Ge.alone(m, St.Mid.d(q), St.Mid.g(q), I.X{Nil{}, zs, [c], Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, old, L.Who.one{}, c, 0, 0)), f) : St.Fine(m, Fr.with(q, zs, [c], Nil{}, [c]), Nil{}, p, 0n)}
  +hu = {flag.no(Maybe.is_some(&2, U32, under), p, I.one_if(Rs.is_listed(under, m, c)),
    (%At.of.at(m, c, L.Call{node, L.Who.out{}, t0, under, root, True{}, runs, ans, parts, a2}, y => Maybe.is_some(&2, U32, L.Call.under(y)), hx) : So(Bool.not(_));
      from.out(m, c, L.Call{node, L.Who.out{}, t0, under, root, True{}, runs, ans, parts, a2}, Bool.not(I.c.is_part(m, c)), hx, {==}, Fc.facts.no_part(m, St.Mid.d(q), St.Mid.g(q), c, Nil{}, zs, [c], Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), old, L.Who.one{}, 0, 0, 0)))) : Li.Le(Nat.add(I.one_if(Maybe.is_some(&2, U32, under)), p), Nat.add(I.one_if(Rs.is_listed(under, m, c)), p))}
  +g = {stop.all(k, Fr.with(q, Con{c, zs}, [c], Nil{}, Nil{}), c, p, Tuple{Sh.shut(m, St.Mid.d(q), St.Mid.g(q), c, node, L.Who.out{}, t0, under, root, runs, ans, parts, a2, Nil{}, zs, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), hx, Fr.fine.spots(m, Fr.with(q, zs, [c], Nil{}, [c]), Nil{}, p, 0n, g1)),
    shut.rest(m, St.Mid.h(q), c, node, L.Who.out{}, t0, under, root, runs, ans, parts, a2, p, p, hx, hu, Fr.fine.rest(m, Fr.with(q, zs, [c], Nil{}, [c]), Nil{}, p, 0n, g1))}) : Fr.Then(k, n, Fr.with(q, Con{c, zs}, [c], Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, Nil{})}
  +t = {Tc.turn.then(m, k, n, [c], Nil{}, Nil{}, Nil{}, shut.turn(m, c, node, L.Who.out{}, t0, under, root, runs, ans, parts, a2, hx), Fr.then.turn(k, n, Fr.with(q, Con{c, zs}, [c], Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, Nil{}, g)) : Tc.Turn(m, n, [c], Nil{})}
  close.tidy(m, n, q, c, zs, Nil{}, p, t, close.root(n, q, c, Con{c, zs}, p, not.open(n, c, cut.at(m, n, c, t)), Fr.then.fine(k, n, Fr.with(q, Con{c, zs}, [c], Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, Nil{}, g)))

def apart.no(b: Bool, -l: L.Link, -m: L.Link, -e: U32, h: {b == False{} : Bool}, s: Fr.Apart(b, l, m, e)) -> Fr.Same(l, m, e):
  match b:
    case True{}:
      K.ft(Fr.Same(l, m, e), h)
    case False{}:
      s

def freed.fine(+l: L.Link, +m: L.Link, +q: St.Mid, -p: Nat, -o: Nat, +done: L.Us(), +cs: L.Us(), +e: U32, g: Fr.Freed(l, m, q, p, o, done, cs, e)) -> Fr.Then(l, m, q, Nil{}, p, o, Nil{}, done):
  match g:
    case Tuple{f, _}:
      f

def freed.same(+l: L.Link, +m: L.Link, +q: St.Mid, -p: Nat, -o: Nat, +done: L.Us(), +cs: L.Us(), +e: U32, h: {I.has(cs, e) == False{} : Bool}, g: Fr.Freed(l, m, q, p, o, done, cs, e)) -> Fr.Same(l, m, e):
  match g:
    case Tuple{_, s}:
      apart.no(I.has(cs, e), l, m, e, h, s)

# c came from the outside, and all that the outside has of it ends too
def close.out(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +node: U32, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +hx: {I.call(l, c) == Some{L.Call{node, L.Who.out{}, t0, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}, +f: St.Fine(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n)) ->
  Fr.Then(l, close.part.link(L.Link.free_all(Tr.Tree.keys(~Unit, away), l), c, node, L.Who.out{}, t0, under, root, runs, ans, parts), Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, [c], Fr.undone(Tr.Tree.keys(~Unit, away))):
  +old = {Fr.fine.spots(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, f) : St.Spots(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{})}
  +r = {Fr.fine.rest(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, f) : Rs.Rest(l, St.Mid.h(q), p, 0n)}
  +hf = {fit.away(parts, away, Rs.fits.of(l, St.Mid.h(q), p, 0n, c, L.Call{node, L.Who.out{}, t0, under, root, True{}, runs, ans, parts, away}, hx, r)) : Ks.Fit(Unit, away)}
  +m = {L.Link.free_all(Tr.Tree.keys(~Unit, away), l) : L.Link}
  +qm = {Fr.with(q, zs, [c], Nil{}, Nil{}) : St.Mid}
  +g = {Fr.free.all(Tr.Tree.keys(~Unit, away), l, q, zs, [c], Nil{}, p, 0n, c, Tuple{Tl.to_close(l, St.Mid.d(q), St.Mid.g(q), c, node, L.Who.out{}, t0, under, root, True{}, runs, ans, parts, away, Nil{}, zs, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), hx, old, hf), r}) : Fr.Freed(l, m, qm, p, 0n, Fr.undone(Tr.Tree.keys(~Unit, away)), Tr.Tree.keys(~Unit, away), c)}
  +ne = {Equal.trans(Bool, I.has(Tr.Tree.keys(~Unit, away), c), L.Dict.has(~Unit, away, c), False{}, Ks.keys(~Unit, away, c, hf), not.false(L.Dict.has(~Unit, away, c),
    (%At.of.at(l, c, L.Call{node, L.Who.out{}, t0, under, root, True{}, runs, ans, parts, away}, y => L.Dict.has(~Unit, L.Call.away(y), c), hx) : So(Bool.not(_));
      from.out(l, c, L.Call{node, L.Who.out{}, t0, under, root, True{}, runs, ans, parts, away}, Bool.not(I.c.away(l, c, c)), hx, {==}, Fc.facts.no_self(l, St.Mid.d(q), St.Mid.g(q), c, Nil{}, zs, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), old, L.Who.one{}, 0, 0, 0))))) : {I.has(Tr.Tree.keys(~Unit, away), c) == False{} : Bool}}
  +s = {Equal.trans(Maybe<&2, L.Call>, Tc.ask(L.Call, m, c, Fr.bare), Tc.ask(L.Call, l, c, Fr.bare), Fr.bare(L.Call{node, L.Who.out{}, t0, under, root, True{}, runs, ans, parts, away}), freed.same(l, m, qm, p, 0n, Fr.undone(Tr.Tree.keys(~Unit, away)), Tr.Tree.keys(~Unit, away), c, ne, g), Tc.ask.at(L.Call, l, c, L.Call{node, L.Who.out{}, t0, under, root, True{}, runs, ans, parts, away}, Fr.bare, hx)) :
    {Tc.ask(L.Call, m, c, Fr.bare) == Fr.bare(L.Call{node, L.Who.out{}, t0, under, root, True{}, runs, ans, parts, away}) : Maybe<&2, L.Call>}}
  +h1 = {freed.fine(l, m, qm, p, 0n, Fr.undone(Tr.Tree.keys(~Unit, away)), Tr.Tree.keys(~Unit, away), c, g) : Fr.Then(l, m, qm, Nil{}, p, 0n, Nil{}, Fr.undone(Tr.Tree.keys(~Unit, away)))}
  after.free(l, m, close.part.link(m, c, node, L.Who.out{}, t0, under, root, runs, ans, parts), Fr.with(q, zs, Nil{}, Nil{}, Nil{}), p, c, Fr.undone(Tr.Tree.keys(~Unit, away)), Fr.then.turn(l, m, qm, Nil{}, p, 0n, Nil{}, Fr.undone(Tr.Tree.keys(~Unit, away)), h1),
    close.out.then(m, q, c, zs, node, t0, under, root, runs, ans, parts, L.Call.away(St.read(I.call(m, c))), p, there.again(I.call(m, c), L.Call{node, L.Who.out{}, t0, under, root, True{}, runs, ans, parts, away}, s), Fr.then.fine(l, m, qm, Nil{}, p, 0n, Nil{}, Fr.undone(Tr.Tree.keys(~Unit, away)), h1)))

# The close of an open call
# -------------------------

def nil.of(cs: L.Us(), h: Ev.Every(k => {I.has(cs, k) == False{} : Bool})) -> {cs == Nil{} : L.Us()}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.ft({Con{c, rest} == Nil{} : L.Us()}, Equal.trans(Bool, True{}, I.has(Con{c, rest}, c), False{}, Equal.sym(Bool, I.has(Con{c, rest}, c), True{}, Fr.has.first(c, I.has(rest, c))), Ev.out(k => {I.has(Con{c, rest}, k) == False{} : Bool}, h, c)))

def both(a: Bool, -b: Bool, h: So(a), g: So(b)) -> So(a && b):
  match a:
    case True{}:
      g
    case False{}:
      K.ff(So(False{}), h)

type Bare is Data:
  Bare{l: L.Link, q: St.Mid, c: U32, zs: L.Us(), ps: L.Us(), x: L.Call}

def bare.know(b: Bare) -> Data:
  match b:
    case Bare{+l, +q, +c, +zs, +ps, +x}:
      K.P2(St.Spots(l, Fr.with(q, zs, Nil{}, Nil{}, ps), Nil{}), K.P2({I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, K.P2(So(Bool.not(L.Who.is_same(L.Call.from(x), L.Who.out{}))), Ks.Fit(Unit, L.Call.away(x)))))

def bare.goal(b: Bare, +k: U32) -> Data:
  match b:
    case Bare{_, _, _, _, _, +x}:
      {I.has(Tr.Tree.keys(~Unit, L.Call.away(x)), k) == False{} : Bool}

def bare.each(+b: Bare, +hs: bare.know(b), +k: U32) -> bare.goal(b, k):
  match b hs:
    case Bare{+l, +q, +c, +zs, +ps, +x} Tuple{+old, Tuple{+hx, Tuple{+hw, +hf}}}:
      Equal.trans(Bool, I.has(Tr.Tree.keys(~Unit, L.Call.away(x)), k), L.Dict.has(~Unit, L.Call.away(x), k), False{}, Ks.keys(~Unit, L.Call.away(x), k, hf), not.false(L.Dict.has(~Unit, L.Call.away(x), k),
        (%At.of.at(l, c, x, y => L.Dict.has(~Unit, L.Call.away(y), k), hx) : So(Bool.not(_));
          Tt.so.get(I.c.from(l, c, L.Call.from(x)) && Bool.not(L.Who.is_same(L.Call.from(x), L.Who.out{})), Bool.not(I.c.away(l, c, k)),
            both(I.c.from(l, c, L.Call.from(x)), Bool.not(L.Who.is_same(L.Call.from(x), L.Who.out{})), Fr.at.is(l, c, x, y => L.Who.is_same(L.Call.from(y), L.Call.from(x)), True{}, hx, At.who.refl(L.Call.from(x))), hw),
            Fc.facts.no_away(l, St.Mid.d(q), St.Mid.g(q), c, Nil{}, zs, Nil{}, Nil{}, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), old, L.Call.from(x), 0, k, 0)))))

# the outside has nothing of an offer of a role
def bare.nil(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +ps: L.Us(), +x: L.Call, +old: St.Spots(l, Fr.with(q, zs, Nil{}, Nil{}, ps), Nil{}), +hx: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, +hw: So(Bool.not(L.Who.is_same(L.Call.from(x), L.Who.out{}))), +hf: Ks.Fit(Unit, L.Call.away(x))) -> {Tr.Tree.keys(~Unit, L.Call.away(x)) == Nil{} : L.Us()}:
  nil.of(Tr.Tree.keys(~Unit, L.Call.away(x)), Ev.in(~Bare, ~bare.know, ~bare.goal, ~bare.each, Bare{l, q, c, zs, ps, x}, Tuple{old, Tuple{hx, Tuple{hw, hf}}}))

def closing(+l: L.Link, +c: U32, +x: L.Call) -> L.Link:
  L.Link.close.if(True{}, l, c, x)

# c is one of the parts of a call that is over
def close.role(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +ps: L.Us(), +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +p2: Nat, +hx: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>},
  +hw: So(Bool.not(L.Who.is_same(w1, L.Who.out{}))), +hc: Li.Le(Nat.add(I.one_if(Maybe.is_some(&2, U32, under)), p2), Nat.add(I.one_if(Rs.is_listed(under, l, c)), p)), +f: St.Fine(l, Fr.with(q, zs, Nil{}, Nil{}, Con{c, ps}), Nil{}, p, 0n)) ->
  Fr.Then(l, closing(l, c, L.Call{node, w1, t0, under, root, True{}, runs, ans, parts, away}), Fr.with(q, zs, Nil{}, Nil{}, ps), Nil{}, p2, 0n, [c], Nil{}):
  %Equal.sym(L.Us(), Tr.Tree.keys(~Unit, away), Nil{}, bare.nil(l, q, c, zs, Con{c, ps}, L.Call{node, w1, t0, under, root, True{}, runs, ans, parts, away}, Fr.fine.spots(l, Fr.with(q, zs, Nil{}, Nil{}, Con{c, ps}), Nil{}, p, 0n, f), hx, hw,
      fit.away(parts, away, Rs.fits.of(l, St.Mid.h(q), p, 0n, c, L.Call{node, w1, t0, under, root, True{}, runs, ans, parts, away}, hx, Fr.fine.rest(l, Fr.with(q, zs, Nil{}, Nil{}, Con{c, ps}), Nil{}, p, 0n, f))))) :
    Fr.Then(l, close.part.link(L.Link.free_all(_, l), c, node, w1, t0, under, root, runs, ans, parts), Fr.with(q, zs, Nil{}, Nil{}, ps), Nil{}, p2, 0n, [c], Nil{})
  close.part(l, q, c, zs, ps, node, w1, t0, under, root, runs, ans, parts, away, p, p2, hx, hw, hc, f)

# Whoever offered it, as long as he does not wait for it by its name. done: what the outside had of it
def Closed(+l: L.Link, +m: L.Link, +q: St.Mid, -p: Nat, +c: U32, +x: L.Call) -> Data:
  Fr.Then(l, m, q, Nil{}, p, 0n, [c], Fr.undone(Tr.Tree.keys(~Unit, L.Call.away(x))))

def listed.of(m: Maybe<&2, U32>, +l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +p: Nat, -x: L.Call, +hx: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, ho: {L.Call.is_open(x) == True{} : Bool}, hu: {L.Call.under(x) == m : Maybe<&2, U32>}, +old: St.Spots(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{})) ->
  Li.Le(Nat.add(I.one_if(Maybe.is_some(&2, U32, m)), p), Nat.add(I.one_if(Rs.is_listed(m, l, c)), p)):
  match m:
    case None{}:
      K.le.refl(p)
    case Some{+k}:
      %Equal.sym(Bool, I.c.part(l, k, c), True{}, Tt.so.get(I.c.open(l, c) && I.c.under(l, c, k), I.c.part(l, k, c),
          both(I.c.open(l, c), I.c.under(l, c, k), Fr.at.is(l, c, x, y => L.Call.is_open(y), True{}, hx, ho), Fr.at.is(l, c, x, y => I.is_at(L.Call.under(y), k), True{}, hx, (%Equal.sym(Maybe<&2, U32>, L.Call.under(x), Some{k}, hu) : {I.is_at(_, k) == True{} : Bool}; At.eq.refl(k)))),
          Dc.direct.lists(l, St.Mid.d(q), St.Mid.g(q), c, Nil{}, zs, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), old, L.Who.one{}, 0, k, 0))) : Li.Le(Nat.add(1n, p), Nat.add(I.one_if(_), p))
      K.le.refl(1n+p)

def close.offer(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +hx: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}, +hw: So(Bool.not(L.Who.is_same(w1, L.Who.out{}))),
  +hq: So(Bool.not(I.s.named(l, w1, c)) || (I.s.runs(l, w1) || I.x.over(I.X{Nil{}, zs, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, w1))), +f: St.Fine(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n)) -> Closed(l, closing(l, c, L.Call{node, w1, t0, under, root, True{}, runs, ans, parts, away}), Fr.with(q, zs, Nil{}, Nil{}, Nil{}), p, c, L.Call{node, w1, t0, under, root, True{}, runs, ans, parts, away}):
  +old = {Fr.fine.spots(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, f) : St.Spots(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{})}
  %Equal.sym(L.Us(), Tr.Tree.keys(~Unit, away), Nil{}, bare.nil(l, q, c, zs, Nil{}, L.Call{node, w1, t0, under, root, True{}, runs, ans, parts, away}, old, hx, hw, fit.away(parts, away, Rs.fits.of(l, St.Mid.h(q), p, 0n, c, L.Call{node, w1, t0, under, root, True{}, runs, ans, parts, away}, hx, Fr.fine.rest(l, Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, f))))) :
    Fr.Then(l, closing(l, c, L.Call{node, w1, t0, under, root, True{}, runs, ans, parts, away}), Fr.with(q, zs, Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, [c], Fr.undone(_))
  close.role(l, q, c, zs, Nil{}, node, w1, t0, under, root, runs, ans, parts, away, p, p, hx, hw, listed.of(under, l, q, c, zs, p, L.Call{node, w1, t0, under, root, True{}, runs, ans, parts, away}, hx, {==}, {==}, old), to.part(l, q, c, zs, Nil{}, L.Call{node, w1, t0, under, root, True{}, runs, ans, parts, away}, p, hx, hq, f))
