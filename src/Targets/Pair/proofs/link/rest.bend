# The rest of the invariant after a small change
# ==============================================
#
# Rest: the trees, the users of the nodes, the counts and the free numbers. All of it but the calls is in one record, so that a step that
# leaves it alone says so with one equation.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./keys.bend as Ks
import ./supply.bend as Su
import ./tables.bend as Tb
import ./totals.bend as To
import ./atoms.bend as At

# What stays
# ----------

type Seen is Data:
  Seen{shapes: L.Dict(L.Shape), k1: L.Dict(U32), k2: L.Dict(U32), k3: L.Dict(U32), loose: L.Us(), user: L.Us(), ask: Maybe<&2, L.Body>, asked: L.Us(), gone: L.Us(), v1: L.View, v2: L.View, v3: L.View, names: L.Supply}

def word(s: L.Side) -> L.Us():
  I.user.body(L.Side.user(s))

def seen(+l: L.Link) -> Seen:
  Seen{L.Link.shapes(l), L.Side.keys(L.Link.side(l, L.Who.one{})), L.Side.keys(L.Link.side(l, L.Who.two{})), L.Side.keys(L.Link.side(l, L.Who.out{})), L.Link.loose(l), word(L.Link.side(l, L.Who.one{})),
    L.Link.ask(l), I.asked(l), L.Link.gone(l), L.Side.view(L.Link.side(l, L.Who.one{})), L.Side.view(L.Link.side(l, L.Who.two{})), L.Side.view(L.Link.side(l, L.Who.out{})), L.Link.names(l)}

# what of a side stays
type Kept is Data:
  Kept{view: L.View, keys: L.Dict(U32), user: L.Us()}

def kept(+s: L.Side) -> Kept:
  Kept{L.Side.view(s), L.Side.keys(s), word(s)}

def put.seen(l: L.Link, -c: U32, -y: L.Call) -> {seen(L.Link.put(l, c, y)) == seen(l) : Seen}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# the same with a side in its place
def at.one(s: Seen, k: Kept) -> Seen:
  match s k:
    case Seen{a, _, c, d, e, _, g, h, i, _, k0, m, n} Kept{v, ks, u}:
      Seen{a, ks, c, d, e, u, g, h, i, v, k0, m, n}

def at.two(s: Seen, k: Kept) -> Seen:
  match s k:
    case Seen{a, b, _, d, e, f, g, h, i, j, _, m, n} Kept{v, ks, _}:
      Seen{a, b, ks, d, e, f, g, h, i, j, v, m, n}

def at.out(s: Seen, k: Kept) -> Seen:
  match s k:
    case Seen{a, b, c, _, e, f, g, h, i, j, k0, _, n} Kept{v, ks, _}:
      Seen{a, b, c, ks, e, f, g, h, i, j, k0, v, n}

def at.side(s: Seen, w: L.Who, k: Kept) -> Seen:
  match w:
    case L.Who.one{}:
      at.one(s, k)
    case L.Who.two{}:
      at.two(s, k)
    case L.Who.out{}:
      at.out(s, k)

def set.at(l: L.Link, w: L.Who, +s: L.Side) -> {seen(L.Link.set(l, w, s)) == at.side(seen(l), w, kept(s)) : Seen}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def at.same(l: L.Link, w: L.Who) -> {at.side(seen(l), w, kept(L.Link.side(l, w))) == seen(l) : Seen}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def set.seen(+l: L.Link, +w: L.Who, +s: L.Side, e: {kept(s) == kept(L.Link.side(l, w)) : Kept}) -> {seen(L.Link.set(l, w, s)) == seen(l) : Seen}:
  Equal.trans(Seen, seen(L.Link.set(l, w, s)), at.side(seen(l), w, kept(s)), seen(l), set.at(l, w, s),
    (%Equal.sym(Kept, kept(s), kept(L.Link.side(l, w)), e) : {at.side(seen(l), w, _) == seen(l) : Seen}; at.same(l, w)))

def push.kept(s: L.Side, -f: Bool, -x: L.What, -c: U32) -> {kept(L.Side.push(s, f, x, c)) == kept(s) : Kept}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def push.seen.if(b: Bool, +l: L.Link, +w: L.Who, +s: L.Side, e: {kept(s) == kept(L.Link.side(l, w)) : Kept}) -> {seen(L.Link.push.if(b, l, w, s)) == seen(l) : Seen}:
  match b:
    case True{}:
      {==}
    case False{}:
      set.seen(l, w, s, e)

def push.seen(+l: L.Link, +w: L.Who, +f: Bool, +x: L.What, +c: U32) -> {seen(L.Link.push(l, w, f, x, c)) == seen(l) : Seen}:
  push.seen.if(L.Side.is_dead(L.Link.side(l, w)), l, w, L.Side.push(L.Link.side(l, w), f, x, c), push.kept(L.Link.side(l, w), f, x, c))

def far.kept(s: L.Side, -t: L.Marks()) -> {kept(L.Side.with_near(s, t)) == kept(s) : Kept}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def far.seen(+l: L.Link, +w: L.Who, +c: U32) -> {seen(L.Link.far(l, w, c)) == seen(l) : Seen}:
  set.seen(l, w, L.Side.with_near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), c)), far.kept(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), c)))

def unopen.kept(s: L.Side, -t: L.Dict(U32)) -> {kept(L.Side.with_open(s, t)) == kept(s) : Kept}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def unopen.seen(+l: L.Link, +w: L.Who, +t: U32) -> {seen(L.Link.unopen(l, w, t)) == seen(l) : Seen}:
  set.seen(l, w, L.Side.with_open(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.open(L.Link.side(l, w)), t)), unopen.kept(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.open(L.Link.side(l, w)), t)))

def drop.kept(b: Bool, s: L.Side, -c: U32) -> {kept(L.Side.del_work.if(b, s, c)) == kept(s) : Kept}:
  match b s:
    case True{} L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case False{} _:
      {==}

def drop.seen(+l: L.Link, +w: L.Who, +c: U32) -> {seen(L.Link.del_work(l, w, c)) == seen(l) : Seen}:
  set.seen(l, w, L.Side.del_work(L.Link.side(l, w), c), drop.kept(L.Dict.has(~Unit, L.Side.work(L.Link.side(l, w)), c), L.Link.side(l, w), c))

def edit.seen(b: Bool, +l: L.Link, -c: U32, -y: L.Call) -> {seen(L.Link.edit.if(b, l, c, y)) == seen(l) : Seen}:
  match b:
    case True{}:
      put.seen(l, c, y)
    case False{}:
      {==}

# The users of the nodes
# ----------------------

def shape(s: Seen, n: U32) -> Maybe<&2, L.Shape>:
  match s:
    case Seen{a, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tr.Tree.get(~L.Shape, a, n)

# what uses the node n, but the calls
def others(s: Seen, +x: Nat, +n: U32) -> Nat:
  match s:
    case Seen{a, b, c, d, e, _, _, _, _, _, _, _, _}:
      Nat.add(I.sum(~U32, ~I.key.uses, b, n), Nat.add(I.sum(~U32, ~I.key.uses, c, n), Nat.add(I.sum(~U32, ~I.key.uses, d, n), Nat.add(I.sum(~L.Shape, ~I.shape.uses, a, n), Nat.add(x, I.times(e, n))))))

def bodies(s: Seen, +n: U32) -> Nat:
  match s:
    case Seen{a, _, _, _, _, f, g, h, i, _, _, _, _}:
      Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, Tr.Tree.get(~L.Shape, a, n))), Nat.add(I.times(f, n), Nat.add(I.times(L.Body.name(g), n), Nat.add(I.times(h, n), I.times(i, n)))))

def users(l: L.Link, +n: U32) -> Nat:
  I.sum(~L.Call, ~I.call.uses, L.Link.calls(l), n)

# h: how many bytes each body has. v: nodes that lost a user, which is not said yet
type Held is Data:
  Held{h: I.Ranks(), v: L.Us()}

def Held.h(h: Held) -> I.Ranks():
  match h:
    case Held{a, _}:
      a

def Held.v(h: Held) -> L.Us():
  match h:
    case Held{_, v}:
      v

def owed(h: Held, x: Nat, n: U32) -> Nat:
  Nat.add(I.times(Held.v(h), n), x)

def Node.of(-s: Seen, -x: Nat, +h: Held, +n: U32) -> Data:
  K.P2(W.Node.is(shape(s, n), Tr.Tree.get(~Nat, Held.h(h), n), others(s, owed(h, x, n), n)), {bodies(s, n) == I.one_if(L.Dict.has(~Nat, Held.h(h), n)) : Nat})

def node.of(-l: L.Link, -hh: I.Ranks(), +n: U32, h0: W.Node.at(l, hh, n)) -> Node.of(seen(l), users(l, n), Held{hh, Nil{}}, n):
  h0

# a step that keeps all but the calls, and what these use
def node.keep(-l: L.Link, -m: L.Link, -hh: I.Ranks(), +n: U32, e: {seen(m) == seen(l) : Seen}, u: {users(m, n) == users(l, n) : Nat}, h0: W.Node.at(l, hh, n)) -> W.Node.at(m, hh, n):
  %Equal.sym(Seen, seen(m), seen(l), e) : Node.of(_, users(m, n), Held{hh, Nil{}}, n)
  %Equal.sym(Nat, users(m, n), users(l, n), u) : Node.of(seen(l), _, Held{hh, Nil{}}, n)
  h0

# The table of the calls
# ----------------------

def le.eq(+a: Nat, -b: Nat, e: {a == b : Nat}) -> Li.Le(a, b):
  %e : Li.Le(a, _)
  Li.le([a], Nil{}, Li.E.v{0n}, Li.E.v{0n}, Unit{}, {==})

# what a call has of its users: its node, and the node of its answer
type Weight is Data:
  Weight{node: U32, answer: Maybe<&2, U32>}

def Answer.node(a: L.Answer) -> Maybe<&2, U32>:
  match a:
    case L.Answer.value{n}:
      Some{n}
    case L.Answer.none{}:
      None{}
    case L.Answer.local{}:
      None{}

def weight(+x: L.Call) -> Weight:
  Weight{L.Call.node(x), Answer.node(L.Call.answer(x))}

def Weight.uses(w: Weight, +n: U32) -> Nat:
  match w:
    case Weight{k, Some{v}}:
      Nat.add(I.one_if(U32.is_eq(k, n)), I.one_if(U32.is_eq(v, n)))
    case Weight{k, None{}}:
      Nat.add(I.one_if(U32.is_eq(k, n)), 0n)

def weight.uses(x: L.Call, +n: U32) -> {I.call.uses(n, x) == Weight.uses(weight(x), n) : Nat}:
  match x:
    case L.Call{_, _, _, _, _, _, _, L.Answer.value{_}, _, _}:
      {==}
    case L.Call{_, _, _, _, _, _, _, L.Answer.none{}, _, _}:
      {==}
    case L.Call{_, _, _, _, _, _, _, L.Answer.local{}, _, _}:
      {==}

def weight.same(+x: L.Call, +y: L.Call, +n: U32, e: {weight(y) == weight(x) : Weight}) -> {I.call.uses(n, y) == I.call.uses(n, x) : Nat}:
  %Equal.sym(Nat, I.call.uses(n, y), Weight.uses(weight(y), n), weight.uses(y, n)) : {_ == I.call.uses(n, x) : Nat}
  %Equal.sym(Nat, I.call.uses(n, x), Weight.uses(weight(x), n), weight.uses(x, n)) : {Weight.uses(weight(y), n) == _ : Nat}
  Equal.cong(Weight, Nat, w => Weight.uses(w, n), weight(y), weight(x), e)

# a sum after a call has changed
def sum.put(~f: U32 -> L.Call -> Nat, +t: L.Dict(L.Call), +c: U32, +x: L.Call, +y: L.Call, +n: U32, hx: {Tr.Tree.get(~L.Call, t, c) == Some{x} : Maybe<&2, L.Call>}) ->
  {Nat.add(f(n, y), I.sum(~L.Call, ~f, t, n)) == Nat.add(f(n, x), I.sum(~L.Call, ~f, Tr.Tree.add(~L.Call, t, c, y), n)) : Nat}:
  %hx : {Nat.add(f(n, y), I.sum(~L.Call, ~f, t, n)) == Nat.add(To.had(~L.Call, ~f, _, n), I.sum(~L.Call, ~f, Tr.Tree.add(~L.Call, t, c, y), n)) : Nat}
  To.add(~L.Call, ~f, t, c, y, n)

def sum.del(~f: U32 -> L.Call -> Nat, +t: L.Dict(L.Call), +c: U32, +x: L.Call, +n: U32, hx: {Tr.Tree.get(~L.Call, t, c) == Some{x} : Maybe<&2, L.Call>}) ->
  {I.sum(~L.Call, ~f, t, n) == Nat.add(f(n, x), I.sum(~L.Call, ~f, Tr.Tree.del(~L.Call, t, c), n)) : Nat}:
  %hx : {I.sum(~L.Call, ~f, t, n) == Nat.add(To.had(~L.Call, ~f, _, n), I.sum(~L.Call, ~f, Tr.Tree.del(~L.Call, t, c), n)) : Nat}
  To.del(~L.Call, ~f, t, c, n)

def cancel(+a: Nat, +b: Nat, +s: Nat, +t: Nat, e: {b == a : Nat}, h: {Nat.add(b, s) == Nat.add(a, t) : Nat}) -> {t == s : Nat}:
  Li.eq([a, b, s, t], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{3n}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.Two{Li.E.v{1n}, Li.E.v{0n}}], Li.E.v{3n}, Li.E.v{2n},
    Tuple{Equal.sym(Nat, Nat.add(b, s), Nat.add(a, t), h), Tuple{e, Unit{}}}, {==}, {==})

def sum.same(~f: U32 -> L.Call -> Nat, +t: L.Dict(L.Call), +c: U32, +x: L.Call, +y: L.Call, +n: U32, hx: {Tr.Tree.get(~L.Call, t, c) == Some{x} : Maybe<&2, L.Call>}, e: {f(n, y) == f(n, x) : Nat}) ->
  {I.sum(~L.Call, ~f, Tr.Tree.add(~L.Call, t, c, y), n) == I.sum(~L.Call, ~f, t, n) : Nat}:
  cancel(f(n, x), f(n, y), I.sum(~L.Call, ~f, t, n), I.sum(~L.Call, ~f, Tr.Tree.add(~L.Call, t, c, y), n), e, sum.put(~f, t, c, x, y, n, hx))

# The counts
# ----------

def parts(t: L.Dict(L.Call)) -> Nat:
  I.sum(~L.Call, ~W.call.parts, t, 0)

def parted(t: L.Dict(L.Call)) -> Nat:
  I.sum(~L.Call, ~W.call.is_part, t, 0)

def all(t: L.Dict(L.Call)) -> Nat:
  W.count(~L.Call, t)

# s: so many calls are a part of one that does not list them. o: so many are listed, and are no part any longer
def Count(-n: L.Supply, -t: L.Dict(L.Call), -s: Nat, -o: Nat) -> Data:
  K.P2(W.Names.is(n, all(t)), Li.Le(Nat.add(parts(t), s), Nat.add(parted(t), o)))

def count.le(+p: Nat, +q: Nat, +p2: Nat, +q2: Nat, +px: Nat, +py: Nat, +qx: Nat, +qy: Nat, +s: Nat, +o: Nat, +s2: Nat, +o2: Nat,
  a: {Nat.add(py, p) == Nat.add(px, p2) : Nat}, b: {Nat.add(qy, q) == Nat.add(qx, q2) : Nat}, h: Li.Le(Nat.add(p, s), Nat.add(q, o)),
  d: Li.Le(Nat.add(Nat.add(py, qx), Nat.add(s2, o)), Nat.add(Nat.add(px, qy), Nat.add(s, o2)))) -> Li.Le(Nat.add(p2, s2), Nat.add(q2, o2)):
  Li.le([p, q, p2, q2, px, py, qx, qy, s, o, s2, o2],
    [Li.Two{Li.E.a{Li.E.v{4n}, Li.E.v{2n}}, Li.E.a{Li.E.v{5n}, Li.E.v{0n}}}, Li.Two{Li.E.a{Li.E.v{7n}, Li.E.v{1n}}, Li.E.a{Li.E.v{6n}, Li.E.v{3n}}},
      Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{8n}}, Li.E.a{Li.E.v{1n}, Li.E.v{9n}}},
      Li.Two{Li.E.a{Li.E.a{Li.E.v{5n}, Li.E.v{6n}}, Li.E.a{Li.E.v{10n}, Li.E.v{9n}}}, Li.E.a{Li.E.a{Li.E.v{4n}, Li.E.v{7n}}, Li.E.a{Li.E.v{8n}, Li.E.v{11n}}}}],
    Li.E.a{Li.E.v{2n}, Li.E.v{10n}}, Li.E.a{Li.E.v{3n}, Li.E.v{11n}},
    Tuple{le.eq(Nat.add(px, p2), Nat.add(py, p), Equal.sym(Nat, Nat.add(py, p), Nat.add(px, p2), a)), Tuple{le.eq(Nat.add(qy, q), Nat.add(qx, q2), b), Tuple{h, Tuple{d, Unit{}}}}}, {==})

# how the parts and the calls that are parts differ for one call
def Step(-x: L.Call, -y: L.Call, -s: Nat, -o: Nat, -s2: Nat, -o2: Nat) -> Data:
  Li.Le(Nat.add(Nat.add(W.call.parts(0, y), W.call.is_part(0, x)), Nat.add(s2, o)), Nat.add(Nat.add(W.call.parts(0, x), W.call.is_part(0, y)), Nat.add(s, o2)))

def count.put(+n: L.Supply, +t: L.Dict(L.Call), +c: U32, +x: L.Call, +y: L.Call, +s: Nat, +o: Nat, +s2: Nat, +o2: Nat, +hx: {Tr.Tree.get(~L.Call, t, c) == Some{x} : Maybe<&2, L.Call>},
  d: Step(x, y, s, o, s2, o2), h: Count(n, t, s, o)) -> Count(n, Tr.Tree.add(~L.Call, t, c, y), s2, o2):
  match h:
    case Tuple{ha, hb}:
      Tuple{(%Equal.sym(Nat, all(Tr.Tree.add(~L.Call, t, c, y)), all(t), sum.same(~W.one(~L.Call), t, c, x, y, 0, hx, {==})) : W.Names.is(n, _); ha),
        count.le(parts(t), parted(t), parts(Tr.Tree.add(~L.Call, t, c, y)), parted(Tr.Tree.add(~L.Call, t, c, y)), W.call.parts(0, x), W.call.parts(0, y), W.call.is_part(0, x), W.call.is_part(0, y), s, o, s2, o2,
          sum.put(~W.call.parts, t, c, x, y, 0, hx), sum.put(~W.call.is_part, t, c, x, y, 0, hx), hb, d)}

# All that speaks of the calls
# ----------------------------

def spare(s: Seen) -> L.Supply:
  match s:
    case Seen{_, _, _, _, _, _, _, _, _, _, _, _, n}:
      n

def Views(s: Seen) -> Data:
  match s:
    case Seen{_, _, _, _, _, _, _, _, _, v1, v2, _, _}:
      K.P2(Su.Free(~U32, W.names(v1), L.View.cells(v1)), Su.Free(~U32, W.names(v2), L.View.cells(v2)))

def Table(+s: Seen, -t: L.Dict(L.Call), +h: Held, -p: Nat, -o: Nat) -> Data:
  K.P2(Ev.Every(c => W.Fits.call(Tr.Tree.get(~L.Call, t, c))), K.P2(Ev.Every(n => Node.of(s, I.sum(~L.Call, ~I.call.uses, t, n), h, n)),
    K.P2(Count(spare(s), t, p, o), K.P2(Su.Free(~L.Call, spare(s), t), Views(s)))))

type Put is Data:
  Put{s: Seen, t: L.Dict(L.Call), h: Held, c: U32, x: L.Call, y: L.Call}

def Put.fits.know(q: Put) -> Data:
  match q:
    case Put{_, t, _, _, _, y}:
      K.P2(Ev.Every(k => W.Fits.call(Tr.Tree.get(~L.Call, t, k))), W.Fits.call(Some{y}))

def Put.fits.goal(q: Put, k: U32) -> Data:
  match q:
    case Put{_, t, _, c, _, y}:
      W.Fits.call(Tr.Tree.get(~L.Call, Tr.Tree.add(~L.Call, t, c, y), k))

def fits.pick(b: Bool, -m: Maybe<&2, L.Call>, -u: Maybe<&2, L.Call>, h: W.Fits.call(m), g: W.Fits.call(u)) -> W.Fits.call(Tb.pick(L.Call, b, m, u)):
  match b:
    case True{}:
      h
    case False{}:
      g

def Put.fits.each(+q: Put, +hs: Put.fits.know(q), +k: U32) -> Put.fits.goal(q, k):
  match q hs:
    case Put{_, +t, _, +c, _, +y} Tuple{+h, +g}:
      %Equal.sym(Maybe<&2, L.Call>, Tr.Tree.get(~L.Call, Tr.Tree.add(~L.Call, t, c, y), k), Tb.pick(L.Call, U32.is_eq(c, k), Some{y}, Tr.Tree.get(~L.Call, t, k)), Tb.dict.add(~L.Call, t, c, y, k)) : W.Fits.call(_)
      fits.pick(U32.is_eq(c, k), Some{y}, Tr.Tree.get(~L.Call, t, k), g, Ev.out(j => W.Fits.call(Tr.Tree.get(~L.Call, t, j)), h, k))

def Put.node.know(q: Put) -> Data:
  match q:
    case Put{+s, +t, +h, c, +x, +y}:
      K.P2(Ev.Every(n => Node.of(s, I.sum(~L.Call, ~I.call.uses, t, n), h, n)), K.P2({Tr.Tree.get(~L.Call, t, c) == Some{x} : Maybe<&2, L.Call>}, {weight(y) == weight(x) : Weight}))

def Put.node.goal(q: Put, +n: U32) -> Data:
  match q:
    case Put{+s, +t, +h, +c, +x, +y}:
      Node.of(s, I.sum(~L.Call, ~I.call.uses, Tr.Tree.add(~L.Call, t, c, y), n), h, n)

def Put.node.each(+q: Put, +hs: Put.node.know(q), +n: U32) -> Put.node.goal(q, n):
  match q hs:
    case Put{+s, +t, +h, +c, +x, +y} Tuple{+old, Tuple{+hx, +hw}}:
      %Equal.sym(Nat, I.sum(~L.Call, ~I.call.uses, Tr.Tree.add(~L.Call, t, c, y), n), I.sum(~L.Call, ~I.call.uses, t, n), sum.same(~I.call.uses, t, c, x, y, n, hx, weight.same(x, y, n, hw))) : Node.of(s, _, h, n)
      Ev.out(j => Node.of(s, I.sum(~L.Call, ~I.call.uses, t, j), h, j), old, n)

def has.some(-A: Data, -m: Maybe<&2, A>, -x: A, hx: {m == Some{x} : Maybe<&2, A>}) -> {Maybe.is_some(&2, A, m) == True{} : Bool}:
  %Equal.sym(Maybe<&2, A>, m, Some{x}, hx) : {Maybe.is_some(&2, A, _) == True{} : Bool}
  {==}

# a call changes, but not what it uses
def table.put(+s: Seen, +t: L.Dict(L.Call), +h: Held, +c: U32, +x: L.Call, +y: L.Call, +p: Nat, +o: Nat, +p2: Nat, +o2: Nat, +hx: {Tr.Tree.get(~L.Call, t, c) == Some{x} : Maybe<&2, L.Call>},
  +hw: {weight(y) == weight(x) : Weight}, +hf: W.Fits.call(Some{y}), d: Step(x, y, p, o, p2, o2), hs: Table(s, t, h, p, o)) -> Table(s, Tr.Tree.add(~L.Call, t, c, y), h, p2, o2):
  match hs:
    case Tuple{+h1, Tuple{+h2, Tuple{h3, Tuple{h4, h5}}}}:
      Tuple{Ev.in(~Put, ~Put.fits.know, ~Put.fits.goal, ~Put.fits.each, Put{s, t, h, c, x, y}, Tuple{h1, hf}),
        Tuple{Ev.in(~Put, ~Put.node.know, ~Put.node.goal, ~Put.node.each, Put{s, t, h, c, x, y}, Tuple{h2, Tuple{hx, hw}}),
          Tuple{count.put(spare(s), t, c, x, y, p, o, p2, o2, hx, d, h3), Tuple{Su.put(~L.Call, spare(s), c, t, y, h4, has.some(L.Call, Tr.Tree.get(~L.Call, t, c), x, hx)), h5}}}}
