# The bodies that nobody needs go
# ===============================
#
# The numbers in `gone` of a link are bodies and no nodes, each one once. So they can all leave the heap, and the link is right for the heap that is left.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../shared/target.bend as T
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./tables.bend as Tb
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./supply.bend as Su9
import ./says_law.bend as Sw9
def So(b: Bool) -> Data:
  {b == True{} : Bool}

def NN(a: Nat, b: Nat) -> Data:
  {a == b : Nat}

def Heap() -> Data:
  Ne.Heap<T.Bytes()>

# One number
# ----------

def no.succ(-G: Type, +r: Nat, +t: Nat, h: NN(Nat.add(r, 1n+t), 0n)) -> G:
  K.zero.succ(G, Nat.add(r, t), Equal.trans(Nat, 0n, Nat.add(r, 1n+t), 1n+Nat.add(r, t), Equal.sym(Nat, Nat.add(r, 1n+t), 0n, h), K.add.succ(r, t)))

# c: whether it is the number that goes. r: the other uses of the body, t: how often it goes later
def step.at(c: Bool, x: Maybe<&2, L.Shape>, z: Maybe<&2, Nat>, -u: Nat, +r: Nat, +t: Nat, n: W.Node.is(x, z, u), e: NN(Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, x)), Nat.add(r, Nat.add(Bool.pick(Nat, c, 1n, 0n), t))), I.one_if(Maybe.is_some(&2, Nat, z)))) ->
  K.P2(W.Node.is(x, Tb.pick(Nat, c, None{}, z), u), NN(Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, x)), Nat.add(r, t)), I.one_if(Maybe.is_some(&2, Nat, Tb.pick(Nat, c, None{}, z))))):
  match c x z:
    case False{} _ _:
      (n, e)
    case True{} Some{_} None{}:
      K.zero.succ(K.P2(W.Node.is(x, Tb.pick(Nat, True{}, None{}, None{}), u), NN(Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, x)), Nat.add(r, t)), I.one_if(Maybe.is_some(&2, Nat, Tb.pick(Nat, True{}, None{}, None{}))))), Nat.add(r, 1n+t), Equal.sym(Nat, 1n+Nat.add(r, 1n+t), 0n, e))
    case True{} Some{_} Some{_}:
      no.succ(K.P2(W.Node.is(x, Tb.pick(Nat, True{}, None{}, z), u), NN(Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, x)), Nat.add(r, t)), I.one_if(Maybe.is_some(&2, Nat, Tb.pick(Nat, True{}, None{}, z))))), r, t, K.succ.inj(Nat.add(r, 1n+t), 0n, e))
    case True{} None{} None{}:
      no.succ(K.P2(W.Node.is(None{}, Tb.pick(Nat, True{}, None{}, None{}), u), NN(Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, None{})), Nat.add(r, t)), I.one_if(Maybe.is_some(&2, Nat, Tb.pick(Nat, True{}, None{}, None{}))))), r, t, e)
    case True{} None{} Some{_}:
      (n, K.succ.inj(Nat.add(r, t), 0n, Equal.trans(Nat, 1n+Nat.add(r, t), Nat.add(r, 1n+t), 1n, Equal.sym(Nat, Nat.add(r, 1n+t), 1n+Nat.add(r, t), K.add.succ(r, t)), e)))

def three(+f: Nat, +g: Nat, +h: Nat, +i: Nat) -> NN(Nat.add(f, Nat.add(g, Nat.add(h, i))), Nat.add(Nat.add(f, Nat.add(g, h)), i)):
  Equal.sym(Nat, Nat.add(Nat.add(f, Nat.add(g, h)), i), Nat.add(f, Nat.add(g, Nat.add(h, i))), Equal.trans(Nat, Nat.add(Nat.add(f, Nat.add(g, h)), i), Nat.add(f, Nat.add(Nat.add(g, h), i)), Nat.add(f, Nat.add(g, Nat.add(h, i))),
    K.add.assoc(f, Nat.add(g, h), i), Equal.cong(Nat, Nat, w => Nat.add(f, w), Nat.add(Nat.add(g, h), i), Nat.add(g, Nat.add(h, i)), K.add.assoc(g, h, i))))

# the uses of a body, but as a node and as one that goes
def Used(s: Re.Seen, +n: U32) -> Nat:
  match s:
    case Re.Seen{_, _, _, _, _, f, g, h, _, _, _, _, _}:
      Nat.add(I.times(f, n), Nat.add(I.times(L.Body.name(g), n), I.times(h, n)))

def Seen.gone(s: Re.Seen, n: U32) -> Nat:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, i, _, _, _, _}:
      I.times(i, n)

def bodies.is(s: Re.Seen, +n: U32) -> NN(Re.bodies(s, n), Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, Re.shape(s, n))), Nat.add(Used(s, n), Seen.gone(s, n)))):
  match s:
    case Re.Seen{+a, _, _, _, _, +f, +g, +h, +i, _, _, _, _}:
      Equal.cong(Nat, Nat, w => Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, Tr.Tree.get(~L.Shape, a, n))), w), Nat.add(I.times(f, n), Nat.add(I.times(L.Body.name(g), n), Nat.add(I.times(h, n), I.times(i, n)))), Nat.add(Nat.add(I.times(f, n), Nat.add(I.times(L.Body.name(g), n), I.times(h, n))), I.times(i, n)),
        three(I.times(f, n), I.times(L.Body.name(g), n), I.times(h, n), I.times(i, n)))

# The nodes
# ---------

def H(z: I.Ranks()) -> Re.Held:
  Re.Held{z, Nil{}}

type Gq is Data:
  Gq{m: L.Link, k: U32, r: L.Us(), z: I.Ranks()}

def Nodes(-l: L.Link, -z: I.Ranks()) -> Data:
  Ev.Every(n => Re.Node.of(Re.seen(l), Re.users(l, n), H(z), n))

def gone.know(q: Gq) -> Data:
  match q:
    case Gq{m, k, r, z}:
      Nodes(L.Link.with_gone(m, Con{k, r}), z)

def gone.goal(q: Gq, +n: U32) -> Data:
  match q:
    case Gq{m, +k, r, +z}:
      Re.Node.of(Re.seen(L.Link.with_gone(m, r)), Re.users(L.Link.with_gone(m, r), n), H(Tr.Tree.del(~Nat, z, k)), n)

def gone.at(m: L.Link, +k: U32, +r: L.Us(), +z: I.Ranks(), +n: U32, h: Re.Node.of(Re.seen(L.Link.with_gone(m, Con{k, r})), Re.users(L.Link.with_gone(m, Con{k, r}), n), H(z), n)) ->
  Re.Node.of(Re.seen(L.Link.with_gone(m, r)), Re.users(L.Link.with_gone(m, r), n), H(Tr.Tree.del(~Nat, z, k)), n):
  match m h:
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, +places, +ask, +asked, +loose, +gone} Tuple{a, b}:
      +l = {L.Link{main, cap, slots, names, shapes, calls, one, two, out, places, ask, asked, loose, Con{k, r}} : L.Link}
      +v = {L.Link{main, cap, slots, names, shapes, calls, one, two, out, places, ask, asked, loose, r} : L.Link}
      +u = {Re.others(Re.seen(v), Re.owed(H(z), Re.users(v, n), n), n) : Nat}
      %Equal.sym(Maybe<&2, Nat>, Tr.Tree.get(~Nat, Tr.Tree.del(~Nat, z, k), n), Tb.pick(Nat, U32.is_eq(k, n), None{}, Tr.Tree.get(~Nat, z, n)), Tb.dict.del(~Nat, z, k, n)) :
        K.P2(W.Node.is(Tr.Tree.get(~L.Shape, shapes, n), _, u), NN(Re.bodies(Re.seen(v), n), I.one_if(Maybe.is_some(&2, Nat, _))))
      %Equal.sym(Nat, Re.bodies(Re.seen(v), n), Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, Tr.Tree.get(~L.Shape, shapes, n))), Nat.add(Used(Re.seen(v), n), I.times(r, n))), bodies.is(Re.seen(v), n)) :
        K.P2(W.Node.is(Tr.Tree.get(~L.Shape, shapes, n), Tb.pick(Nat, U32.is_eq(k, n), None{}, Tr.Tree.get(~Nat, z, n)), u), NN(_, I.one_if(Maybe.is_some(&2, Nat, Tb.pick(Nat, U32.is_eq(k, n), None{}, Tr.Tree.get(~Nat, z, n))))))
      step.at(U32.is_eq(k, n), Tr.Tree.get(~L.Shape, shapes, n), Tr.Tree.get(~Nat, z, n), u, Used(Re.seen(v), n), I.times(r, n), a,
        Equal.trans(Nat, Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, Tr.Tree.get(~L.Shape, shapes, n))), Nat.add(Used(Re.seen(l), n), I.times(Con{k, r}, n))), Re.bodies(Re.seen(l), n), I.one_if(Maybe.is_some(&2, Nat, Tr.Tree.get(~Nat, z, n))),
          Equal.sym(Nat, Re.bodies(Re.seen(l), n), Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, Tr.Tree.get(~L.Shape, shapes, n))), Nat.add(Used(Re.seen(l), n), I.times(Con{k, r}, n))), bodies.is(Re.seen(l), n)), b))

def gone.each(+q: Gq, +h: gone.know(q), +n: U32) -> gone.goal(q, n):
  match q h:
    case Gq{+m, +k, +r, +z} +h:
      gone.at(m, k, r, z, n, Ev.out(j => Re.Node.of(Re.seen(L.Link.with_gone(m, Con{k, r})), Re.users(L.Link.with_gone(m, Con{k, r}), j), H(z), j), h, n))

def nodes(+m: L.Link, +k: U32, +r: L.Us(), +z: I.Ranks(), +h: Nodes(L.Link.with_gone(m, Con{k, r}), z)) -> Nodes(L.Link.with_gone(m, r), Tr.Tree.del(~Nat, z, k)):
  Ev.in(~Gq, ~gone.know, ~gone.goal, ~gone.each, Gq{m, k, r, z}, h)

def table.nodes(-l: L.Link, -z: I.Ranks(), h: Rs.Rest(l, H(z), 0n, 0n)) -> Nodes(l, z):
  match h:
    case Tuple{Tuple{_, Tuple{n, _}}, _}:
      n

def rest.step(m: L.Link, +k: U32, +r: L.Us(), +z: I.Ranks(), n: Nodes(L.Link.with_gone(m, r), Tr.Tree.del(~Nat, z, k)), h: Rs.Rest(L.Link.with_gone(m, Con{k, r}), H(z), 0n, 0n)) -> Rs.Rest(L.Link.with_gone(m, r), H(Tr.Tree.del(~Nat, z, k)), 0n, 0n):
  match m n h:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} n Tuple{Tuple{a, Tuple{_, Tuple{c, Tuple{f, v}}}}, W.Three{x, y, u}}:
      ((a, (n, (c, (f, v)))), W.Three{x, y, u})

# The heap
# --------

def Sizes(-b: L.Dict(T.Bytes()), -z: I.Ranks()) -> Data:
  Ev.Every(n => {Tr.Tree.get(~Nat, z, n) == Sw9.size(Tr.Tree.get(~T.Bytes(), b, n)) : Maybe<&2, Nat>})

type Hq is Data:
  Hq{b: L.Dict(T.Bytes()), z: I.Ranks(), k: U32}

def del.know(q: Hq) -> Data:
  match q:
    case Hq{b, z, _}:
      Sizes(b, z)

def del.goal(q: Hq, +n: U32) -> Data:
  match q:
    case Hq{+b, +z, +k}:
      {Tr.Tree.get(~Nat, Tr.Tree.del(~Nat, z, k), n) == Sw9.size(Tr.Tree.get(~T.Bytes(), Tr.Tree.del(~T.Bytes(), b, k), n)) : Maybe<&2, Nat>}

def pick.size(c: Bool, -z: Maybe<&2, Nat>, -b: Maybe<&2, T.Bytes()>, e: {z == Sw9.size(b) : Maybe<&2, Nat>}) -> {Tb.pick(Nat, c, None{}, z) == Sw9.size(Tb.pick(T.Bytes(), c, None{}, b)) : Maybe<&2, Nat>}:
  match c:
    case True{}:
      {==}
    case False{}:
      e

def del.each(+q: Hq, +h: del.know(q), +n: U32) -> del.goal(q, n):
  match q h:
    case Hq{+b, +z, +k} +h:
      %Equal.sym(Maybe<&2, Nat>, Tr.Tree.get(~Nat, Tr.Tree.del(~Nat, z, k), n), Tb.pick(Nat, U32.is_eq(k, n), None{}, Tr.Tree.get(~Nat, z, n)), Tb.dict.del(~Nat, z, k, n)) : {_ == Sw9.size(Tr.Tree.get(~T.Bytes(), Tr.Tree.del(~T.Bytes(), b, k), n)) : Maybe<&2, Nat>}
      %Equal.sym(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), Tr.Tree.del(~T.Bytes(), b, k), n), Tb.pick(T.Bytes(), U32.is_eq(k, n), None{}, Tr.Tree.get(~T.Bytes(), b, n)), Tb.dict.del(~T.Bytes(), b, k, n)) : {Tb.pick(Nat, U32.is_eq(k, n), None{}, Tr.Tree.get(~Nat, z, n)) == Sw9.size(_) : Maybe<&2, Nat>}
      pick.size(U32.is_eq(k, n), Tr.Tree.get(~Nat, z, n), Tr.Tree.get(~T.Bytes(), b, n), Ev.out(j => {Tr.Tree.get(~Nat, z, j) == Sw9.size(Tr.Tree.get(~T.Bytes(), b, j)) : Maybe<&2, Nat>}, h, n))

def sizes.del(+b: L.Dict(T.Bytes()), +z: I.Ranks(), +k: U32, +h: Sizes(b, z)) -> Sizes(Tr.Tree.del(~T.Bytes(), b, k), Tr.Tree.del(~Nat, z, k)):
  Ev.in(~Hq, ~del.know, ~del.goal, ~del.each, Hq{b, z, k}, h)

# a body that goes is there
def some.of(b: Maybe<&2, T.Bytes()>, -x: Nat, -r: Nat, -t: Nat, e: NN(Nat.add(x, Nat.add(r, 1n+t)), I.one_if(Maybe.is_some(&2, Nat, Sw9.size(b)))), h: NN(Nat.add(x, Nat.add(r, 1n+t)), 1n+Nat.add(x, Nat.add(r, t)))) -> So(Maybe.is_some(&2, T.Bytes(), b)):
  match b:
    case Some{_}:
      {==}
    case None{}:
      K.zero.succ(So(False{}), Nat.add(x, Nat.add(r, t)), Equal.trans(Nat, 0n, Nat.add(x, Nat.add(r, 1n+t)), 1n+Nat.add(x, Nat.add(r, t)), Equal.sym(Nat, Nat.add(x, Nat.add(r, 1n+t)), 0n, e), h))

def up(+x: Nat, +r: Nat, +t: Nat) -> NN(Nat.add(x, Nat.add(r, 1n+t)), 1n+Nat.add(x, Nat.add(r, t))):
  Equal.trans(Nat, Nat.add(x, Nat.add(r, 1n+t)), Nat.add(x, 1n+Nat.add(r, t)), 1n+Nat.add(x, Nat.add(r, t)), Equal.cong(Nat, Nat, w => Nat.add(x, w), Nat.add(r, 1n+t), 1n+Nat.add(r, t), K.add.succ(r, t)), K.add.succ(x, Nat.add(r, t)))

def bodies.two(m: L.Link, +k: U32, +r: L.Us(), +n: U32) -> NN(Re.bodies(Re.seen(L.Link.with_gone(m, Con{k, r})), n), Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, I.shape(m, n))), Nat.add(Used(Re.seen(m), n), I.times(Con{k, r}, n)))):
  match m:
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, +places, +ask, +asked, +loose, +gone}:
      bodies.is(Re.seen(L.Link{main, cap, slots, names, shapes, calls, one, two, out, places, ask, asked, loose, Con{k, r}}), n)

def is.there(+m: L.Link, +k: U32, +r: L.Us(), +z: I.Ranks(), +b: L.Dict(T.Bytes()), n: Re.Node.of(Re.seen(L.Link.with_gone(m, Con{k, r})), Re.users(L.Link.with_gone(m, Con{k, r}), k), H(z), k), s: {Tr.Tree.get(~Nat, z, k) == Sw9.size(Tr.Tree.get(~T.Bytes(), b, k)) : Maybe<&2, Nat>}) -> So(L.Dict.has(~T.Bytes(), b, k)):
  match n:
    case Tuple{_, e}:
      +x = {I.one_if(Maybe.is_some(&2, L.Shape, I.shape(m, k))) : Nat}
      +u = {Used(Re.seen(m), k) : Nat}
      some.of(Tr.Tree.get(~T.Bytes(), b, k), x, u, I.times(r, k),
        (%s : NN(Nat.add(x, Nat.add(u, 1n+I.times(r, k))), I.one_if(Maybe.is_some(&2, Nat, _)));
          (%Q.eq.same(k) : NN(Nat.add(x, Nat.add(u, Nat.add(Bool.pick(Nat, _, 1n, 0n), I.times(r, k)))), I.one_if(Maybe.is_some(&2, Nat, Tr.Tree.get(~Nat, z, k))));
          Equal.trans(Nat, Nat.add(x, Nat.add(u, I.times(Con{k, r}, k))), Re.bodies(Re.seen(L.Link.with_gone(m, Con{k, r})), k), I.one_if(Maybe.is_some(&2, Nat, Tr.Tree.get(~Nat, z, k))), Equal.sym(Nat, Re.bodies(Re.seen(L.Link.with_gone(m, Con{k, r})), k), Nat.add(x, Nat.add(u, I.times(Con{k, r}, k))), bodies.two(m, k, r, k)), e))), up(x, u, I.times(r, k)))

# All of them
# -----------

def Kept(-m: L.Link, +ns: L.Us(), -names: L.Supply, -b: L.Dict(T.Bytes()), +z: I.Ranks()) -> Data:
  K.P2(Rs.Rest(L.Link.with_gone(m, ns), H(z), 0n, 0n), K.P2(Su9.Free(~T.Bytes(), names, b), Sizes(b, z)))

def KeptIn(-m: L.Link, x: Heap(), +z: I.Ranks()) -> Data:
  match x:
    case Ne.Heap{names, b}:
      Kept(m, Nil{}, names, b, z)

def dels(ns: L.Us(), z: I.Ranks()) -> I.Ranks():
  match ns:
    case Nil{}:
      z
    case Con{+n, r}:
      dels(r, Tr.Tree.del(~Nat, z, n))

def step(+m: L.Link, +k: U32, +r: L.Us(), +names: L.Supply, +b: L.Dict(T.Bytes()), +z: I.Ranks(), h: Kept(m, Con{k, r}, names, b, z)) -> Kept(m, r, L.Supply.give(names, k), Tr.Tree.del(~T.Bytes(), b, k), Tr.Tree.del(~Nat, z, k)):
  match h:
    case Tuple{+a, Tuple{f, +s}}:
      +ns = {table.nodes(L.Link.with_gone(m, Con{k, r}), z, a) : Nodes(L.Link.with_gone(m, Con{k, r}), z)}
      (rest.step(m, k, r, z, nodes(m, k, r, z, ns), a), (Su9.give(~T.Bytes(), names, k, b, f, is.there(m, k, r, z, b, Ev.out(j => Re.Node.of(Re.seen(L.Link.with_gone(m, Con{k, r})), Re.users(L.Link.with_gone(m, Con{k, r}), j), H(z), j), ns, k),
        Ev.out(j => {Tr.Tree.get(~Nat, z, j) == Sw9.size(Tr.Tree.get(~T.Bytes(), b, j)) : Maybe<&2, Nat>}, s, k))), sizes.del(b, z, k, s)))

# LAW: the bodies in ns leave the heap
def free(ns: L.Us(), +m: L.Link, +names: L.Supply, +b: L.Dict(T.Bytes()), +z: I.Ranks(), h: Kept(m, ns, names, b, z)) -> KeptIn(m, Ne.Heap.free(~T.Bytes(), ns, Ne.Heap{names, b}), dels(ns, z)):
  match ns:
    case Nil{}:
      h
    case Con{+k, +r}:
      free(r, m, L.Supply.give(names, k), Tr.Tree.del(~T.Bytes(), b, k), Tr.Tree.del(~Nat, z, k), step(m, k, r, names, b, z, h))

def bytes(x: Heap()) -> L.Dict(T.Bytes()):
  match x:
    case Ne.Heap{_, b}:
      b

def pick.none(c: Bool, -t: Nat, -b: Maybe<&2, T.Bytes()>, h: NN(Nat.add(Bool.pick(Nat, c, 1n, 0n), t), 0n)) -> K.P2({Tb.pick(T.Bytes(), c, None{}, b) == b : Maybe<&2, T.Bytes()>}, NN(t, 0n)):
  match c:
    case True{}:
      K.zero.succ(K.P2({None{} == b : Maybe<&2, T.Bytes()>}, NN(t, 0n)), t, Equal.sym(Nat, 1n+t, 0n, h))
    case False{}:
      ({==}, h)

# LAW: a body that does not go stays
def free.get(ns: L.Us(), +names: L.Supply, +b: L.Dict(T.Bytes()), +j: U32, h: NN(I.times(ns, j), 0n)) -> {Tr.Tree.get(~T.Bytes(), bytes(Ne.Heap.free(~T.Bytes(), ns, Ne.Heap{names, b})), j) == Tr.Tree.get(~T.Bytes(), b, j) : Maybe<&2, T.Bytes()>}:
  match ns:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      +p = {pick.none(U32.is_eq(k, j), I.times(r, j), Tr.Tree.get(~T.Bytes(), b, j), h) : K.P2({Tb.pick(T.Bytes(), U32.is_eq(k, j), None{}, Tr.Tree.get(~T.Bytes(), b, j)) == Tr.Tree.get(~T.Bytes(), b, j) : Maybe<&2, T.Bytes()>}, NN(I.times(r, j), 0n))}
      +c = {Tr.Tree.del(~T.Bytes(), b, k) : L.Dict(T.Bytes())}
      Equal.trans(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), bytes(Ne.Heap.free(~T.Bytes(), r, Ne.Heap{L.Supply.give(names, k), c})), j), Tr.Tree.get(~T.Bytes(), c, j), Tr.Tree.get(~T.Bytes(), b, j),
        free.get(r, L.Supply.give(names, k), c, j, K.p2.snd({Tb.pick(T.Bytes(), U32.is_eq(k, j), None{}, Tr.Tree.get(~T.Bytes(), b, j)) == Tr.Tree.get(~T.Bytes(), b, j) : Maybe<&2, T.Bytes()>}, NN(I.times(r, j), 0n), p)),
        Equal.trans(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), c, j), Tb.pick(T.Bytes(), U32.is_eq(k, j), None{}, Tr.Tree.get(~T.Bytes(), b, j)), Tr.Tree.get(~T.Bytes(), b, j), Tb.dict.del(~T.Bytes(), b, k, j),
          K.p2.fst({Tb.pick(T.Bytes(), U32.is_eq(k, j), None{}, Tr.Tree.get(~T.Bytes(), b, j)) == Tr.Tree.get(~T.Bytes(), b, j) : Maybe<&2, T.Bytes()>}, NN(I.times(r, j), 0n), p)))
