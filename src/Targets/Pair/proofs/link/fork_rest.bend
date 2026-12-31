# The counts after a new call
# ===========================
#
# Written by mkfork.py. The link counts the user of the node first. Then the call comes and is this user, its ticket is written, and its parent lists it.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/lin.bend as Li
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./keys.bend as Ks
import ./atoms.bend as At
import ./tables.bend as Tb
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./ended.bend as En
import ./release_run.bend as Rn
import ./rows.bend as R
import ./alike.bend as Al
import ./look.bend as Lo
import ./build.bend as Nb
import ./owing.bend as Ow
import ./rest_use.bend as Us
import ./totals.bend as To2
import ./going.bend as Go
import ./supply.bend as Su9
import ../../../../Shared/proofs/nat.bend as Na9
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The user comes later
# --------------------

def early.one(y: L.Shape, -z: Maybe<&2, Nat>, +u: Nat, h: Ow.Own.is(Some{y}, z, u, 0n, 0n)) -> Ow.Own.is(Some{Us.more(y)}, z, u, 0n, Nat.add(1n, 0n)):
  match y h:
    case L.Shape{_, _, +us} Tuple{a, b}:
      Tuple{Li.eq([us, u], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{0n}}, Li.E.a{Li.E.v{1n}, Li.E.k{0n}}}], Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{0n}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.k{0n}}}, Tuple{a, Unit{}}, {==}, {==}), b}

def early.is(b: Bool, -s: Re.Seen, +n: U32, +y: L.Shape, +j: U32, -z: Maybe<&2, Nat>, +u: Nat, e: {U32.is_eq(n, j) == b : Bool}, +hy: {Re.shape(s, n) == Some{y} : Maybe<&2, L.Shape>}, h: Ow.Own.is(Re.shape(s, j), z, u, 0n, 0n)) -> Ow.Own.is(Tb.pick(L.Shape, b, Some{Us.more(y)}, Re.shape(s, j)), z, u, 0n, Nat.add(I.one_if(b), 0n)):
  match b:
    case True{}:
      early.one(y, z, u, (%hy : Ow.Own.is(_, z, u, 0n, 0n); %Equal.sym(U32, n, j, Q.eq.of(n, j, e)) : Ow.Own.is(Re.shape(s, _), z, u, 0n, 0n); h))
    case False{}:
      h

def node.early(+s: Re.Seen, +x: Nat, +h: Re.Held, +n: U32, +y: L.Shape, +j: U32, +hy: {Re.shape(s, n) == Some{y} : Maybe<&2, L.Shape>}, o: Ow.Own(s, x, h, Nil{}, Nil{}, j)) -> Ow.Own(Us.used(s, n, y), x, h, Nil{}, [n], j):
  match o:
    case Tuple{a, b}:
      Tuple{(%Equal.sym(Maybe<&2, L.Shape>, Re.shape(Us.used(s, n, y), j), Tb.pick(L.Shape, U32.is_eq(n, j), Some{Us.more(y)}, Re.shape(s, j)), Us.shape.used(s, n, y, j)) : Ow.Own.is(_, Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(Us.used(s, n, y), Re.owed(h, x, j), j), 0n, Nat.add(I.one_if(U32.is_eq(n, j)), 0n));
          %Equal.sym(Nat, Re.others(Us.used(s, n, y), Re.owed(h, x, j), j), Re.others(s, Re.owed(h, x, j), j), Us.others.used(s, n, y, 0n, Re.owed(h, x, j), j, hy)) : Ow.Own.is(Tb.pick(L.Shape, U32.is_eq(n, j), Some{Us.more(y)}, Re.shape(s, j)), Tr.Tree.get(~Nat, Re.Held.h(h), j), _, 0n, Nat.add(I.one_if(U32.is_eq(n, j)), 0n));
          early.is(U32.is_eq(n, j), s, n, y, j, Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(s, Re.owed(h, x, j), j), {==}, hy, a)),
        (%Equal.sym(Nat, Re.bodies(Us.used(s, n, y), j), Re.bodies(s, j), Us.bodies.used(s, n, y, j, hy)) : {_ == I.one_if(L.Dict.has(~Nat, Re.Held.h(h), j)) : Nat}; b)}

# The call
# --------

def respared(s: Re.Seen, k: L.Supply) -> Re.Seen:
  match s:
    case Re.Seen{a, b, c, d, e, f, g, i, m, v1, v2, v3, _}:
      Re.Seen{a, b, c, d, e, f, g, i, m, v1, v2, v3, k}

def spare.shape(s: Re.Seen, -k: L.Supply, -j: U32) -> {Re.shape(respared(s, k), j) == Re.shape(s, j) : Maybe<&2, L.Shape>}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def spare.bodies(s: Re.Seen, -k: L.Supply, -j: U32) -> {Re.bodies(respared(s, k), j) == Re.bodies(s, j) : Nat}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def spare.is(s: Re.Seen, -k: L.Supply) -> {Re.spare(respared(s, k)) == k : L.Supply}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def spare.views(s: Re.Seen, -k: L.Supply, h: Re.Views(s)) -> Re.Views(respared(s, k)):
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

def spare.others(s: Re.Seen, -k: L.Supply, +v: Nat, +x: Nat, +x2: Nat, +q: Nat, +j: U32, h: {x2 == Nat.add(q, x) : Nat}) -> {Re.others(respared(s, k), Nat.add(v, x2), j) == Nat.add(q, Re.others(s, Nat.add(v, x), j)) : Nat}:
  match s:
    case Re.Seen{+a, +b, +c, +d, +e, _, _, _, _, _, _, _, _}:
      Li.eq([x2, q, x, I.sum(~U32, ~I.key.uses, b, j), I.sum(~U32, ~I.key.uses, c, j), I.sum(~U32, ~I.key.uses, d, j), I.sum(~L.Shape, ~I.shape.uses, a, j), v, I.times(e, j)], [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}], Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{5n}, Li.E.a{Li.E.v{6n}, Li.E.a{Li.E.a{Li.E.v{7n}, Li.E.v{0n}}, Li.E.v{8n}}}}}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{5n}, Li.E.a{Li.E.v{6n}, Li.E.a{Li.E.a{Li.E.v{7n}, Li.E.v{2n}}, Li.E.v{8n}}}}}}}, Tuple{h, Unit{}}, {==}, {==})

def born.is(m: Maybe<&2, L.Shape>, -z: Maybe<&2, Nat>, +u: Nat, +u2: Nat, +q: Nat, h: {u2 == Nat.add(q, u) : Nat}, o: Ow.Own.is(m, z, u, 0n, Nat.add(q, 0n))) -> Ow.Own.is(m, z, u2, 0n, 0n):
  match m o:
    case Some{+y} Tuple{a, b}:
      Tuple{Li.eq([L.Shape.users(y), u, q, u2], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{0n}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.k{0n}}}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.v{3n}}], Li.E.a{Li.E.v{0n}, Li.E.k{0n}}, Li.E.a{Li.E.v{3n}, Li.E.k{0n}}, Tuple{a, Tuple{Equal.sym(Nat, u2, Nat.add(q, u), h), Unit{}}}, {==}, {==}), b}
    case None{} a:
      Li.eq([u, q, u2], [Li.Two{Li.E.k{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{0n}}}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.v{2n}}], Li.E.k{0n}, Li.E.a{Li.E.v{2n}, Li.E.k{0n}}, Tuple{a, Tuple{Equal.sym(Nat, u2, Nat.add(q, u), h), Unit{}}}, {==}, {==})

def node.born(+s: Re.Seen, +k: L.Supply, +x: Nat, +x2: Nat, +h: Re.Held, +n: U32, +j: U32, +hx: {x2 == Nat.add(I.one_if(U32.is_eq(n, j)), x) : Nat}, o: Ow.Own(s, x, h, Nil{}, [n], j)) -> Re.Node.of(respared(s, k), x2, h, j):
  match o:
    case Tuple{a, b}:
      Ow.shut(respared(s, k), x2, h, j, Tuple{(%Equal.sym(Maybe<&2, L.Shape>, Re.shape(respared(s, k), j), Re.shape(s, j), spare.shape(s, k, j)) : Ow.Own.is(_, Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(respared(s, k), Re.owed(h, x2, j), j), 0n, 0n);
          born.is(Re.shape(s, j), Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(s, Re.owed(h, x, j), j), Re.others(respared(s, k), Re.owed(h, x2, j), j), I.one_if(U32.is_eq(n, j)), spare.others(s, k, I.times(Re.Held.v(h), j), x, x2, I.one_if(U32.is_eq(n, j)), j, hx), a)),
        (%Equal.sym(Nat, Re.bodies(respared(s, k), j), Re.bodies(s, j), spare.bodies(s, k, j)) : {_ == I.one_if(L.Dict.has(~Nat, Re.Held.h(h), j)) : Nat}; b)})

# a sum with one call more
def sum.new(~f: U32 -> L.Call -> Nat, +t: L.Dict(L.Call), +c: U32, +y: L.Call, +n: U32, hc: {Tr.Tree.get(~L.Call, t, c) == None{} : Maybe<&2, L.Call>}) -> {I.sum(~L.Call, ~f, Tr.Tree.add(~L.Call, t, c, y), n) == Nat.add(f(n, y), I.sum(~L.Call, ~f, t, n)) : Nat}:
  Equal.sym(Nat, Nat.add(f(n, y), I.sum(~L.Call, ~f, t, n)), I.sum(~L.Call, ~f, Tr.Tree.add(~L.Call, t, c, y), n),
    (%hc : {Nat.add(f(n, y), I.sum(~L.Call, ~f, t, n)) == Nat.add(To2.had(~L.Call, ~f, _, n), I.sum(~L.Call, ~f, Tr.Tree.add(~L.Call, t, c, y), n)) : Nat}; To2.add(~L.Call, ~f, t, c, y, n)))

type Br is Data:
  Br{s: Re.Seen, k: L.Supply, t0: L.Dict(L.Call), h: Re.Held, c: U32, y: L.Call, n: U32}

def br.know(q: Br) -> Data:
  match q:
    case Br{+s, _, +t0, +h, c, +y, +n}:
      K.P2(Ev.Every(j => Ow.Own(s, I.sum(~L.Call, ~I.call.uses, t0, j), h, Nil{}, [n], j)), K.P2({Tr.Tree.get(~L.Call, t0, c) == None{} : Maybe<&2, L.Call>}, {Re.weight(y) == Re.Weight{n, None{}} : Re.Weight}))

def br.goal(q: Br, +j: U32) -> Data:
  match q:
    case Br{s, k, t0, +h, c, y, _}:
      Re.Node.of(respared(s, k), I.sum(~L.Call, ~I.call.uses, Tr.Tree.add(~L.Call, t0, c, y), j), h, j)

def br.each(+q: Br, +hs: br.know(q), +j: U32) -> br.goal(q, j):
  match q hs:
    case Br{+s, +k, +t0, +h, +c, +y, +n} Tuple{+a, Tuple{+hc, +hw}}:
      node.born(s, k, I.sum(~L.Call, ~I.call.uses, t0, j), I.sum(~L.Call, ~I.call.uses, Tr.Tree.add(~L.Call, t0, c, y), j), h, n, j,
        Equal.trans(Nat, I.sum(~L.Call, ~I.call.uses, Tr.Tree.add(~L.Call, t0, c, y), j), Nat.add(I.call.uses(j, y), I.sum(~L.Call, ~I.call.uses, t0, j)), Nat.add(I.one_if(U32.is_eq(n, j)), I.sum(~L.Call, ~I.call.uses, t0, j)), sum.new(~I.call.uses, t0, c, y, j, hc),
          Equal.cong(Nat, Nat, z => Nat.add(z, I.sum(~L.Call, ~I.call.uses, t0, j)), I.call.uses(j, y), I.one_if(U32.is_eq(n, j)), Equal.trans(Nat, I.call.uses(j, y), Nat.add(I.one_if(U32.is_eq(n, j)), 0n), I.one_if(U32.is_eq(n, j)), Us.by.weight(y, Re.Weight{n, None{}}, j, hw), K.add.zero(I.one_if(U32.is_eq(n, j)))))),
        Ev.out(i => Ow.Own(s, I.sum(~L.Call, ~I.call.uses, t0, i), h, Nil{}, [n], i), a, j))

# The numbers
# -----------

def names.take(s: L.Supply, +n: Nat, h: W.Names.is(s, n), +ne: Su9.Fa(L.Supply.is_full(s))) -> W.Names.is(L.Supply.take(s), 1n+n):
  match s h:
    case L.Supply{+top, Nil{}} e:
      %Equal.sym(Bool, U32.is_eq(top, 4294967295), False{}, ne) : {Nat.add(1n+n, 0n) == U32.to_nat(Bool.pick(U32, _, top, U32.inc(top))) : Nat}
      %Equal.sym(Nat, U32.to_nat(U32.inc(top)), 1n+U32.to_nat(top), Na9.inc.to(top, 4294967295, Su9.lt.max(top, ne))) : {Nat.add(1n+n, 0n) == _ : Nat}
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(n, 0n), U32.to_nat(top), e)
    case L.Supply{+top, Con{_, +r}} e:
      Equal.trans(Nat, Nat.add(1n+n, List.length(&2, U32, r)), Nat.add(n, 1n+List.length(&2, U32, r)), U32.to_nat(top), Equal.sym(Nat, Nat.add(n, 1n+List.length(&2, U32, r)), 1n+Nat.add(n, List.length(&2, U32, r)), K.add.succ(n, List.length(&2, U32, r))), e)

def le.new(+p: Nat, +q: Nat, +p2: Nat, +q2: Nat, +e: Nat, hp: {p2 == p : Nat}, hq: {q2 == Nat.add(e, q) : Nat}, h: Li.Le(Nat.add(p, 0n), Nat.add(q, 0n))) -> Li.Le(Nat.add(p2, e), Nat.add(q2, 0n)):
  Li.le([p, q, p2, q2, e], [Li.Two{Li.E.v{2n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.v{4n}, Li.E.v{1n}}, Li.E.v{3n}}, Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{0n}}, Li.E.a{Li.E.v{1n}, Li.E.k{0n}}}], Li.E.a{Li.E.v{2n}, Li.E.v{4n}}, Li.E.a{Li.E.v{3n}, Li.E.k{0n}},
    Tuple{Re.le.eq(p2, p, hp), Tuple{Re.le.eq(Nat.add(e, q), q2, Equal.sym(Nat, q2, Nat.add(e, q), hq)), Tuple{h, Unit{}}}}, {==})

def count.born(+s: L.Supply, +t0: L.Dict(L.Call), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +hc: {Tr.Tree.get(~L.Call, t0, c) == None{} : Maybe<&2, L.Call>}, ne: Su9.Fa(L.Supply.is_full(s)), h: Re.Count(s, t0, 0n, 0n)) -> Re.Count(L.Supply.take(s), Tr.Tree.add(~L.Call, t0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), I.one_if(Maybe.is_some(&2, U32, under)), 0n):
  match h:
    case Tuple{a, b}:
      Tuple{(%Equal.sym(Nat, Re.all(Tr.Tree.add(~L.Call, t0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}})), 1n+Re.all(t0), sum.new(~W.one(~L.Call), t0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}, 0, hc)) : W.Names.is(L.Supply.take(s), _); names.take(s, Re.all(t0), a, ne)),
        le.new(Re.parts(t0), Re.parted(t0), Re.parts(Tr.Tree.add(~L.Call, t0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}})), Re.parted(Tr.Tree.add(~L.Call, t0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}})), I.one_if(Maybe.is_some(&2, U32, under)), sum.new(~W.call.parts, t0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}, 0, hc), sum.new(~W.call.is_part, t0, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}, 0, hc), b)}

# The link
# --------

def born.seen(l: L.Link, -k: L.Supply, -c: U32, -y: L.Call) -> {Re.seen(Nb.born(l, k, c, y)) == respared(Re.seen(l), k) : Re.Seen}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def born.fitted(l: L.Link, -k: L.Supply, -c: U32, -y: L.Call, h: Rs.Fitted(l)) -> Rs.Fitted(Nb.born(l, k, c, y)):
  match l h:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} W.Three{a, b, c2}:
      W.Three{a, b, c2}

def none.fits(u: Unit) -> Ks.Fit(Unit, Tr.Tree.none{}):
  Unit{}

type Er is Data:
  Er{s: Re.Seen, t0: L.Dict(L.Call), h: I.Ranks(), n: U32, y: L.Shape}

def er.know(q: Er) -> Data:
  match q:
    case Er{+s, +t0, +h, n, y}:
      K.P2({Re.shape(s, n) == Some{y} : Maybe<&2, L.Shape>}, Ev.Every(j => Ow.Own(s, I.sum(~L.Call, ~I.call.uses, t0, j), Re.Held{h, Nil{}}, Nil{}, Nil{}, j)))

def er.goal(q: Er, +j: U32) -> Data:
  match q:
    case Er{s, t0, +h, +n, y}:
      Ow.Own(Us.used(s, n, y), I.sum(~L.Call, ~I.call.uses, t0, j), Re.Held{h, Nil{}}, Nil{}, [n], j)

def er.each(+q: Er, +hs: er.know(q), +j: U32) -> er.goal(q, j):
  match q hs:
    case Er{+s, +t0, +h, +n, +y} Tuple{+a, +b}:
      node.early(s, I.sum(~L.Call, ~I.call.uses, t0, j), Re.Held{h, Nil{}}, n, y, j, a, Ev.out(i => Ow.Own(s, I.sum(~L.Call, ~I.call.uses, t0, i), Re.Held{h, Nil{}}, Nil{}, Nil{}, i), b, j))

# the user is counted before it comes
def use.early(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +n: U32, +y: L.Shape, +hy: {I.shape(l, n) == Some{y} : Maybe<&2, L.Shape>}, f: Go.Going(l, d, g, h, Nil{}, Nil{})) -> K.P2(Go.Going(Us.use.link(l, n, y), d, g, h, Nil{}, [n]), Go.Near(l, Us.use.link(l, n, y))):
  match f:
    case Tuple{+old, Tuple{+c, fr}}:
      +eh = {Go.use.hush(l, n, y) : {Rn.hush(Us.use.link(l, n, y)) == Rn.hush(l) : Rn.Hush}}
      +hn = {Ev.in(~Go.Ut, ~Go.ut.know, ~Go.ut.node, ~Go.ut.node.each, Go.Ut{l, n, y, 0}, hy) : Lo.Same.nodes(l, Us.use.link(l, n, y))}
      Tuple{Tuple{Al.alike(l, d, g, Us.use.link(l, n, y), Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}, old, Rn.alike(l, Us.use.link(l, n, y), eh, hn, Ev.in(~Go.Ut, ~Go.ut.know, ~Go.ut.kids, ~Go.ut.kids.each, Go.Ut{l, n, y, 0}, hy))),
          Tuple{Go.counts.to(Us.use.link(l, n, y), L.Link.calls(l), Us.used(Re.seen(l), n, y), h, Nil{}, [n], Us.use.seen(l, n, y), Us.use.calls(l, n, y), Ev.in(~Er, ~er.know, ~er.goal, ~er.each, Er{Re.seen(l), L.Link.calls(l), h, n, y}, Tuple{hy, c})),
            Go.frame.to(l, Us.use.link(l, n, y), Us.use.calls(l, n, y), (%Equal.sym(Re.Seen, Re.seen(Us.use.link(l, n, y)), Us.used(Re.seen(l), n, y), Us.use.seen(l, n, y)) : {Re.spare(_) == Re.spare(Re.seen(l)) : L.Supply}; Us.spare.used(Re.seen(l), n, y)),
              v => (%Equal.sym(Re.Seen, Re.seen(Us.use.link(l, n, y)), Us.used(Re.seen(l), n, y), Us.use.seen(l, n, y)) : Re.Views(_); Us.views.used(Re.seen(l), n, y, v)), +z => Rn.fitted(l, Us.use.link(l, n, y), eh, z), fr)}},
        Tuple{eh, Tuple{R.fewer.calm(l, Us.use.link(l, n, y), En.calm.use(l, n, y, hy)), Tuple{Go.use.left(l, n, y), hn}}}}

def rest.born(+l: L.Link, +h: I.Ranks(), +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +hc: {I.call(l, L.Supply.next(Re.spare(Re.seen(l)))) == None{} : Maybe<&2, L.Call>}, +ne: Su9.Fa(L.Supply.is_full(Re.spare(Re.seen(l)))), +c: Go.Counts(l, L.Link.calls(l), h, Nil{}, [node]), f: Go.Frame(l)) -> Rs.Rest(Nb.born(l, L.Supply.take(Re.spare(Re.seen(l))), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), Re.Held{h, Nil{}}, I.one_if(Maybe.is_some(&2, U32, under)), 0n):
  match f:
    case Tuple{+a, Tuple{b, Tuple{+fr, Tuple{v, z}}}}:
      Tuple{(%Equal.sym(Re.Seen, Re.seen(Nb.born(l, L.Supply.take(Re.spare(Re.seen(l))), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}})), respared(Re.seen(l), L.Supply.take(Re.spare(Re.seen(l)))), born.seen(l, L.Supply.take(Re.spare(Re.seen(l))), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}})) : Re.Table(_, L.Link.calls(Nb.born(l, L.Supply.take(Re.spare(Re.seen(l))), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}})), Re.Held{h, Nil{}}, I.one_if(Maybe.is_some(&2, U32, under)), 0n);
          %Equal.sym(L.Dict(L.Call), L.Link.calls(Nb.born(l, L.Supply.take(Re.spare(Re.seen(l))), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}})), Tr.Tree.add(~L.Call, L.Link.calls(l), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), Nb.born.calls(l, L.Supply.take(Re.spare(Re.seen(l))), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}})) : Re.Table(respared(Re.seen(l), L.Supply.take(Re.spare(Re.seen(l)))), _, Re.Held{h, Nil{}}, I.one_if(Maybe.is_some(&2, U32, under)), 0n);
          Tuple{Ev.in(~Re.Put, ~Re.Put.fits.know, ~Re.Put.fits.goal, ~Re.Put.fits.each, Re.Put{Re.seen(l), L.Link.calls(l), Re.Held{h, Nil{}}, L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}}, Tuple{a, Tuple{Unit{}, Unit{}}}),
            Tuple{Ev.in(~Br, ~br.know, ~br.goal, ~br.each, Br{Re.seen(l), L.Supply.take(Re.spare(Re.seen(l))), L.Link.calls(l), Re.Held{h, Nil{}}, L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}, node}, Tuple{c, Tuple{hc, {==}}}),
              (%Equal.sym(L.Supply, Re.spare(respared(Re.seen(l), L.Supply.take(Re.spare(Re.seen(l))))), L.Supply.take(Re.spare(Re.seen(l))), spare.is(Re.seen(l), L.Supply.take(Re.spare(Re.seen(l))))) : K.P2(Re.Count(_, Tr.Tree.add(~L.Call, L.Link.calls(l), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), I.one_if(Maybe.is_some(&2, U32, under)), 0n), K.P2(Su9.Free(~L.Call, _, Tr.Tree.add(~L.Call, L.Link.calls(l), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}})), Re.Views(respared(Re.seen(l), L.Supply.take(Re.spare(Re.seen(l)))))));
                Tuple{count.born(Re.spare(Re.seen(l)), L.Link.calls(l), L.Supply.next(Re.spare(Re.seen(l))), node, w, t, under, root, hc, ne, b), Tuple{Su9.take(~L.Call, Re.spare(Re.seen(l)), L.Link.calls(l), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}, fr, Su9.not_full(~L.Call, Re.spare(Re.seen(l)), L.Link.calls(l), fr, ne)), spare.views(Re.seen(l), L.Supply.take(Re.spare(Re.seen(l))), v)}})}}),
        born.fitted(l, L.Supply.take(Re.spare(Re.seen(l))), L.Supply.next(Re.spare(Re.seen(l))), L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}, z)}

# The ticket
# ----------

def fit.open(s: L.Side, -t: L.Dict(U32), f: Ks.Fit(U32, L.Side.open(s)) -> Ks.Fit(U32, t), h: W.Fits.side(s)) -> W.Fits.side(L.Side.with_open(s, t)):
  match s h:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _} Tuple{a, Tuple{b, c}}:
      Tuple{a, Tuple{f(b), c}}

def rest.open(+l: L.Link, +w: L.Who, +t: U32, +c: U32, +h: Re.Held, -p: Nat, -o: Nat, r: Rs.Rest(l, h, p, o)) -> Rs.Rest(L.Link.open(l, w, t, c), h, p, o):
  match r:
    case Tuple{a, +g}:
      Rs.rest.keep(l, L.Link.set(l, w, L.Side.with_open(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(l, w)), t, c))), h, p, o, Re.set.seen(l, w, L.Side.with_open(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(l, w)), t, c)), Re.unopen.kept(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(l, w)), t, c))), At.set.calls(l, w, L.Side.with_open(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(l, w)), t, c))), Rs.fitted.set(l, w, L.Side.with_open(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(l, w)), t, c)), fit.open(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(l, w)), t, c), z => Ks.fit.add(~U32, L.Side.open(L.Link.side(l, w)), t, c, z), Rs.fitted.at(l, w, g)), g), a)

# The parent
# ----------

def count.more(+t: L.Marks(), +c: U32, hc: {L.Dict.has(~Unit, t, c) == False{} : Bool}) -> {W.count(~Unit, L.Marks.add(t, c)) == 1n+W.count(~Unit, t) : Nat}:
  Equal.sym(Nat, 1n+W.count(~Unit, t), W.count(~Unit, L.Marks.add(t, c)), Equal.trans(Nat, 1n+W.count(~Unit, t), Nat.add(To2.had(~Unit, ~W.one(~Unit), Tr.Tree.get(~Unit, t, c), 0), W.count(~Unit, L.Marks.add(t, c))), W.count(~Unit, L.Marks.add(t, c)), To2.add(~Unit, ~W.one(~Unit), t, c, Unit{}, 0),
    (%Equal.sym(Nat, To2.had(~Unit, ~W.one(~Unit), Tr.Tree.get(~Unit, t, c), 0), I.one_if(L.Dict.has(~Unit, t, c)), Rs.had.one(Tr.Tree.get(~Unit, t, c))) : {Nat.add(_, W.count(~Unit, L.Marks.add(t, c))) == W.count(~Unit, L.Marks.add(t, c)) : Nat};
      %Equal.sym(Bool, L.Dict.has(~Unit, t, c), False{}, hc) : {Nat.add(I.one_if(_), W.count(~Unit, L.Marks.add(t, c))) == W.count(~Unit, L.Marks.add(t, c)) : Nat}; {==})))

def step.more(+a: Nat, +a2: Nat, +b: Nat, e: {a2 == 1n+a : Nat}) -> Li.Le(Nat.add(Nat.add(a2, b), Nat.add(0n, 0n)), Nat.add(Nat.add(a, b), Nat.add(1n, 0n))):
  Li.le([a, a2, b], [Li.Two{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}], Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, Li.E.a{Li.E.k{0n}, Li.E.k{0n}}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{1n}, Li.E.k{0n}}}, Tuple{Re.le.eq(a2, 1n+a, e), Unit{}}, {==})

def fits.more(+parts: L.Marks(), -away: L.Marks(), +c: U32, h: K.P2(Ks.Fit(Unit, parts), Ks.Fit(Unit, away))) -> K.P2(Ks.Fit(Unit, L.Marks.add(parts, c)), Ks.Fit(Unit, away)):
  match h:
    case Tuple{a, b}:
      Tuple{Ks.fit.add(~Unit, parts, c, Unit{}, a), b}

def part.is(+l: L.Link, +k: U32, +c: U32, +x: L.Call, h: {I.call(l, k) == Some{x} : Maybe<&2, L.Call>}) -> {L.Link.part(l, Some{k}, c) == L.Link.put(l, k, Nb.part.f(c, x)) : L.Link}:
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, k), Some{x}, h) : {L.Link.edit.if(Maybe.is_some(&2, L.Call, _), l, k, Nb.part.f(c, Maybe.default(&2, L.Call, _, L.Call.none()))) == L.Link.put(l, k, Nb.part.f(c, x)) : L.Link}
  {==}

def no.is(b: Bool, h: So(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# the parent is there, and does not list c
def Parent(m: Maybe<&2, U32>, +l: L.Link, +c: U32) -> Data:
  match m:
    case Some{k}:
      So(I.of(l, k, x => Bool.not(L.Dict.has(~Unit, L.Call.parts(x), c))))
    case None{}:
      Unit

def rest.part.at(m: Maybe<&2, L.Call>, +l: L.Link, +k: U32, +c: U32, +h: Re.Held, +hm: {I.call(l, k) == m : Maybe<&2, L.Call>}, hc: So(I.there(L.Call, m, x => Bool.not(L.Dict.has(~Unit, L.Call.parts(x), c)))), +r: Rs.Rest(l, h, 1n, 0n)) -> Rs.Rest(L.Link.part(l, Some{k}, c), h, 0n, 0n):
  match m:
    case Some{L.Call{+a1, +a2, +a3, +a4, +a5, +a6, +a7, +a8, +parts, +away}}:
      %Equal.sym(L.Link, L.Link.part(l, Some{k}, c), L.Link.put(l, k, L.Call{a1, a2, a3, a4, a5, a6, a7, a8, L.Marks.add(parts, c), away}), part.is(l, k, c, L.Call{a1, a2, a3, a4, a5, a6, a7, a8, parts, away}, hm)) : Rs.Rest(_, h, 0n, 0n)
      Rs.rest.put(l, h, k, L.Call{a1, a2, a3, a4, a5, a6, a7, a8, parts, away}, L.Call{a1, a2, a3, a4, a5, a6, a7, a8, L.Marks.add(parts, c), away}, 1n, 0n, 0n, 0n, hm, {==}, fits.more(parts, away, c, Rs.fits.of(l, h, 1n, 0n, k, L.Call{a1, a2, a3, a4, a5, a6, a7, a8, parts, away}, hm, r)),
        step.more(W.count(~Unit, parts), W.count(~Unit, L.Marks.add(parts, c)), I.one_if(a6 && Maybe.is_some(&2, U32, a4)), count.more(parts, c, no.is(L.Dict.has(~Unit, parts, c), hc))), r)
    case None{}:
      K.ff(Rs.Rest(L.Link.part(l, Some{k}, c), h, 0n, 0n), hc)

def rest.part(under: Maybe<&2, U32>, +l: L.Link, +c: U32, +h: Re.Held, hc: Parent(under, l, c), +r: Rs.Rest(l, h, I.one_if(Maybe.is_some(&2, U32, under)), 0n)) -> Rs.Rest(L.Link.part(l, under, c), h, 0n, 0n):
  match under:
    case Some{+k}:
      rest.part.at(I.call(l, k), l, k, c, h, {==}, hc, r)
    case None{}:
      r
