# What a change of lifetimes keeps: the invariant, and the private bytes that still have a range
# ==============================================================================================

import Base
import ../control.bend as C
import ../storage.bend as M
import ../Model/host.bend as H
import ../Model/proofs/host.bend as S
import ./fine.bend as F
import ./grows.bend as G
import ../../shared/target.bend as T
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
import ../../../Shared/proofs/tree_nat.bend as Tp
import ../../../Shared/proofs/tree_nat_all.bend as Ta
import ../../../Shared/proofs/kit.bend as K

def Live(t: H.Regions(), k: Nat) -> Maybe<&2, H.Backing>:
  Tn.Tree.nat.get(~H.Backing, t, k)

def Gone(t: H.Regions(), k: Nat) -> H.Regions():
  Tn.Tree.nat.set(~Maybe<&2, H.Backing>, ~None{}, t, k, None{})

# What a name says of the table
# -----------------------------

type Hit<-t: H.Regions(), -o: Maybe<&2, Nat>, -a: Nat, -n: Nat> is Data:
  Hit{slot: Nat, stamp: Nat, base: Nat, size: Nat, off: Nat, at: {Live(t, slot) == Some{H.Backing{o, stamp, base, size}} : Maybe<&2, H.Backing>},
    adds: {Nat.add(base, off) == a : Nat}, fits: {Nat.is_le(Nat.add(off, n), size) == True{} : Bool}}

def Same(b: Maybe<&2, H.Backing>, -o: Maybe<&2, Nat>, -a: Nat, -n: Nat) -> Data:
  match b:
    case Some{H.Backing{p, _, x, l}}:
      K.P2({p == o : Maybe<&2, Nat>}, K.P2({x == a : Nat}, {l == n : Nat}))
    case None{}:
      Empty

def cut.if(b: Bool, -p: Maybe<&2, Nat>, -g: Nat, -x: Nat, -l: Nat, -o: Maybe<&2, Nat>, -a: Nat, -n: Nat, h: Same(Bool.pick(Maybe<&2, H.Backing>, b, Some{H.Backing{p, g, x, l}}, None{}), o, a, n)) ->
  K.P2({b == True{} : Bool}, Same(Some{H.Backing{p, g, x, l}}, o, a, n)):
  match b:
    case True{}:
      Tuple{{==}, h}
    case False{}:
      Empty.absurd(K.P2({False{} == True{} : Bool}, Same(Some{H.Backing{p, g, x, l}}, o, a, n)), h)

def hit.make(-t: H.Regions(), -o: Maybe<&2, Nat>, -a: Nat, -n: Nat, +j: Nat, +w: Nat, +y: Nat, +m: Nat, +x: Nat, -l: Nat, -p: Maybe<&2, Nat>, +g: Nat,
  at: {Live(t, j) == Some{H.Backing{p, w, y, m}} : Maybe<&2, H.Backing>},
  h: K.P2({Bool.and(Nat.is_eq(g, w), Nat.is_le(Nat.add(x, l), m)) == True{} : Bool}, Same(Some{H.Backing{p, g, Nat.add(y, x), l}}, o, a, n))) -> Hit<t, o, a, n>:
  match h:
    case Tuple{c, Tuple{eo, Tuple{ea, en}}}:
      Hit{j, w, y, m, x, (%eo : {Live(t, j) == Some{H.Backing{_, w, y, m}} : Maybe<&2, H.Backing>}; at), ea,
        (%en : {Nat.is_le(Nat.add(x, _), m) == True{} : Bool}; K.and.r(Nat.is_eq(g, w), Nat.is_le(Nat.add(x, l), m), c))}

def hit.at(src: Maybe<&2, H.Backing>, -t: H.Regions(), -o: Maybe<&2, Nat>, -a: Nat, -n: Nat, +j: Nat, +g: Nat, +x: Nat, +l: Nat, at: {Live(t, j) == src : Maybe<&2, H.Backing>},
  h: Same(H.Range.cut(H.Range{j, g, x, l}, src), o, a, n)) -> Hit<t, o, a, n>:
  match src:
    case Some{H.Backing{+p, +w, +y, +m}}:
      hit.make(t, o, a, n, j, w, y, m, x, l, p, g, at,
        cut.if(Nat.is_eq(g, w) && Nat.is_le(Nat.add(x, l), m), p, g, Nat.add(y, x), l, o, a, n, h))
    case None{}:
      Empty.absurd(Hit<t, o, a, n>, h)

def hit(+t: H.Regions(), +o: Maybe<&2, Nat>, +a: Nat, +n: Nat, h: S.Named(t, o, a, n)) -> Hit<t, o, a, n>:
  match h:
    case Tuple{H.Range{+j, +g, +x, +l}, Tuple{+v, eq}}:
      hit.at(Live(t, j), t, o, a, n, j, g, x, l, {==},
        (%Equal.sym(Maybe<&2, H.Backing>, H.Range.cut(H.Range{j, g, x, l}, Live(t, j)), Some{H.Backing{o, v, a, n}}, eq) : Same(_, o, a, n); Tuple{{==}, Tuple{{==}, {==}}}))

# The drops
# ---------

# the private memory at the address d was that of a slot k, which has no range now
def Freed(live: H.Regions(), +d: Nat) -> Data:
  +live = live
  S.Ex(Nat, k => S.Ex(Nat, n => K.P2({Live(live, k) == None{} : Maybe<&2, H.Backing>}, Ta.All(H.Backing, live, F.Clear(F.Slot{k, d, n})))))

def Frees(ls: List<&2, Nat>, +live: H.Regions()) -> Data:
  match ls:
    case Nil{}:
      Unit
    case Con{+d, rest}:
      K.P2(Freed(live, d), Frees(rest, live))

def gone.at(b: Bool, +live: H.Regions(), +i: Nat, +k: Nat, same: {Nat.is_eq(i, k) == b : Bool}, h: {Live(live, k) == None{} : Maybe<&2, H.Backing>}) -> {Live(Gone(live, i), k) == None{} : Maybe<&2, H.Backing>}:
  match b:
    case True{}:
      %K.eq.nat(i, k, same) : {Live(Gone(live, i), _) == None{} : Maybe<&2, H.Backing>}
      Tp.nat.same(~Maybe<&2, H.Backing>, ~None{}, live, i, None{})
    case False{}:
      %Equal.sym(Maybe<&2, H.Backing>, Live(Gone(live, i), k), Live(live, k), Tp.nat.other(~Maybe<&2, H.Backing>, ~None{}, live, i, k, None{}, same)) : {_ == None{} : Maybe<&2, H.Backing>}
      h

def frees.gone(ls: List<&2, Nat>, +live: H.Regions(), +i: Nat, h: Frees(ls, live)) -> Frees(ls, Gone(live, i)):
  match ls h:
    case Nil{} _:
      Unit{}
    case Con{+d, rest} Tuple{Tuple{+k, Tuple{+n, Tuple{no, clear}}}, more}:
      Tuple{Tuple{k, Tuple{n, Tuple{gone.at(Nat.is_eq(i, k), live, i, k, {==}, no), F.clear.cut(live, i, F.Slot{k, d, n}, clear)}}}, frees.gone(rest, live, i, more)}

def Changed.fine(c: Maybe<&2, C.Changed>) -> Data:
  match c:
    case None{}:
      Unit
    case Some{C.Changed{+t, ls}}:
      K.P2(F.Table.fine(t), Frees(ls, C.Table.live(t)))

def fine.if(b: Bool, c: Maybe<&2, C.Changed>, h: Changed.fine(c)) -> Changed.fine(Bool.pick(Maybe<&2, C.Changed>, b, c, None{})):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

def one.holds(-live: H.Regions(), -i: Nat, -q: Nat -> H.Backing -> Data, -b: H.Backing, at: {Live(live, i) == Some{b} : Maybe<&2, H.Backing>}, h: Ta.Holds(H.Backing, Live(live, i), q(i))) -> Ta.Holds(H.Backing, Some{b}, q(i)):
  %at : Ta.Holds(H.Backing, _, q(i))
  h

# what holds for each value of a table holds for the one at i
def one.at(+live: H.Regions(), +i: Nat, -q: Nat -> H.Backing -> Data, -b: H.Backing, at: {Live(live, i) == Some{b} : Maybe<&2, H.Backing>}, h: Ta.All(H.Backing, live, q)) -> q(i)(b):
  K.p2.fst(q(i)(b), Unit, one.holds(live, i, q, b, at, Ta.get.all(~H.Backing, live, q, i, h)))

def drop.fine(+live: H.Regions(), +xs: List<&2, Nat>, +next: Nat, +stamp: Nat, +top: Nat, +ls: List<&2, Nat>, +i: Nat, g: Nat, n: Nat, old: Maybe<&2, H.Backing>,
  at: {Live(live, i) == old : Maybe<&2, H.Backing>}, +ht: F.Table.fine(C.Table{live, xs, next, stamp, top}), hf: Frees(ls, live)) ->
  Changed.fine(C.Changed.drop(C.Changed{C.Table{live, xs, next, stamp, top}, ls}, i, g, n, old)):
  match old:
    case None{}:
      Unit{}
    case Some{H.Backing{Some{o}, v, a, m}}:
      fine.if(Nat.is_eq(g, v) && Nat.is_eq(n, m), Some{C.Changed{C.Table{Gone(live, i), Con{i, xs}, next, stamp, top}, ls}},
        Tuple{F.cut.fine(live, top, i, ht), frees.gone(ls, live, i, hf)})
    case Some{H.Backing{None{}, +v, +a, +m}}:
      +clear = K.p2.snd({Nat.is_lt(Nat.add(a, m), top) == True{} : Bool}, Ta.All(H.Backing, live, F.Clear(F.Slot{i, a, m})), one.at(live, i, F.Good(F.World{live, top}), H.Backing{None{}, v, a, m}, at, ht))
      fine.if(Nat.is_eq(g, v) && Nat.is_eq(n, m), Some{C.Changed{C.Table{Gone(live, i), Con{i, xs}, next, stamp, top}, Con{a, ls}}},
        Tuple{F.cut.fine(live, top, i, ht), Tuple{Tuple{i, Tuple{m, Tuple{Tp.nat.same(~Maybe<&2, H.Backing>, ~None{}, live, i, None{}), F.clear.cut(live, i, F.Slot{i, a, m}, clear)}}}, frees.gone(ls, live, i, hf)}})

def apply.fine(xs: List<&2, H.Range>, c: Maybe<&2, C.Changed>, h: Changed.fine(c)) -> Changed.fine(C.Changed.apply(xs, c)):
  match xs c h:
    case Nil{} _ old:
      old
    case Con{H.Range{+i, +g, 0n, +n}, rest} Some{C.Changed{C.Table{+live, +spare, +next, +stamp, +top}, +ls}} Tuple{ht, hf}:
      apply.fine(rest, C.Changed.drop(C.Changed{C.Table{live, spare, next, stamp, top}, ls}, i, g, n, Live(live, i)),
        drop.fine(live, spare, next, stamp, top, ls, i, g, n, Live(live, i), {==}, ht, hf))
    case Con{H.Range{_, _, 0n, _}, _} None{} _:
      Unit{}
    case Con{H.Range{_, _, 1n+_, _}, _} _ _:
      Unit{}

def change.fine(+t: C.Table, c: H.Change, h: F.Table.fine(t)) -> Changed.fine(C.Table.change(t, c)):
  match c:
    case H.Change{keep, +drop}:
      fine.if(C.Table.keep(keep, t), C.Changed.apply(drop, Some{C.Changed{t, Nil{}}}), apply.fine(drop, Some{C.Changed{t, Nil{}}}, Tuple{h, Unit{}}))

# The private memory
# ------------------

def Bytes(m: Tr.Tree<Maybe<&2, T.Bytes()>>, a: Nat) -> Maybe<&2, T.Bytes()>:
  Tn.Tree.nat.get(~T.Bytes(), m, a)

def none.at(b: Bool) -> {None{} == Bool.pick(Unit -> Maybe<&2, T.Bytes()>, b, _ => None{}, _ => None{})(Unit{}) : Maybe<&2, T.Bytes()>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a pruned node gives what the node gives
def node.is(x: Maybe<&2, T.Bytes()>, l: Tr.Tree<Maybe<&2, T.Bytes()>>, r: Tr.Tree<Maybe<&2, T.Bytes()>>, i: Nat) -> {Bytes(C.Tree.node(~T.Bytes(), x, l, r), i) == Bytes(Tr.Tree.node{x, l, r}, i) : Maybe<&2, T.Bytes()>}:
  match x l r i:
    case Some{_} _ _ _:
      {==}
    case None{} Tr.Tree.node{_, _, _} _ _:
      {==}
    case None{} Tr.Tree.none{} Tr.Tree.node{_, _, _} _:
      {==}
    case None{} Tr.Tree.none{} Tr.Tree.none{} 0n:
      {==}
    case None{} Tr.Tree.none{} Tr.Tree.none{} 1n+(+p):
      none.at(Tn.Nat.is_even(p))

def halves.if(s: Bool, +p: Nat, +q: Nat, es: {Nat.is_eq(Nat.div(p, 2n), Nat.div(q, 2n)) == s : Bool}, em: {Nat.mod(p, 2n) == Nat.mod(q, 2n) : Nat}, ne: {Nat.is_eq(p, q) == False{} : Bool}) -> {s == False{} : Bool}:
  match s:
    case False{}:
      {==}
    case True{}:
      +eq = Tp.half.same(p, q, K.eq.nat(Nat.div(p, 2n), Nat.div(q, 2n), es), em)
      Equal.trans(Bool, True{}, Nat.is_eq(p, q), False{}, (%eq : {True{} == Nat.is_eq(p, _) : Bool}; Equal.sym(Bool, Nat.is_eq(p, p), True{}, K.eq.refl(p))), ne)

# two numbers on the same side have two halves
def halves(+p: Nat, +q: Nat, em: {Nat.mod(p, 2n) == Nat.mod(q, 2n) : Nat}, ne: {Nat.is_eq(p, q) == False{} : Bool}) -> {Nat.is_eq(Nat.div(p, 2n), Nat.div(q, 2n)) == False{} : Bool}:
  halves.if(Nat.is_eq(Nat.div(p, 2n), Nat.div(q, 2n)), p, q, {==}, em, ne)

def side(b: Bool, x: Maybe<&2, T.Bytes()>, l: Tr.Tree<Maybe<&2, T.Bytes()>>, r: Tr.Tree<Maybe<&2, T.Bytes()>>, l2: Tr.Tree<Maybe<&2, T.Bytes()>>, r2: Tr.Tree<Maybe<&2, T.Bytes()>>) ->
  {Bytes(Bool.pick(Unit -> Tr.Tree<Maybe<&2, T.Bytes()>>, b, _ => C.Tree.node(~T.Bytes(), x, l2, r), _ => C.Tree.node(~T.Bytes(), x, l, r2))(Unit{}), 0n) == x : Maybe<&2, T.Bytes()>}:
  match b:
    case True{}:
      node.is(x, l2, r, 0n)
    case False{}:
      node.is(x, l, r2, 0n)

def Pick(b: Bool, l: Maybe<&2, T.Bytes()>, r: Maybe<&2, T.Bytes()>) -> Maybe<&2, T.Bytes()>:
  match b:
    case True{}:
      l
    case False{}:
      r

def below.if(c: Bool, x: Maybe<&2, T.Bytes()>, +l: Tr.Tree<Maybe<&2, T.Bytes()>>, +r: Tr.Tree<Maybe<&2, T.Bytes()>>, +q: Nat, e: {Tn.Nat.is_even(q) == c : Bool}) ->
  {Bytes(Tr.Tree.node{x, l, r}, 1n+q) == Pick(c, Bytes(l, Nat.div(q, 2n)), Bytes(r, Nat.div(q, 2n))) : Maybe<&2, T.Bytes()>}:
  match c:
    case True{}:
      %Equal.sym(Bool, Tn.Nat.is_even(q), True{}, e) : {Bool.pick(Unit -> Maybe<&2, T.Bytes()>, _, u => Bytes(l, Nat.div(q, 2n)), u => Bytes(r, Nat.div(q, 2n)))(Unit{}) == Bytes(l, Nat.div(q, 2n)) : Maybe<&2, T.Bytes()>}
      {==}
    case False{}:
      %Equal.sym(Bool, Tn.Nat.is_even(q), False{}, e) : {Bool.pick(Unit -> Maybe<&2, T.Bytes()>, _, u => Bytes(l, Nat.div(q, 2n)), u => Bytes(r, Nat.div(q, 2n)))(Unit{}) == Bytes(r, Nat.div(q, 2n)) : Maybe<&2, T.Bytes()>}
      {==}

def below(+c: Bool, +x: Maybe<&2, T.Bytes()>, +l: Tr.Tree<Maybe<&2, T.Bytes()>>, +r: Tr.Tree<Maybe<&2, T.Bytes()>>, +q: Nat, e: {Tn.Nat.is_even(q) == c : Bool}) ->
  {Bytes(C.Tree.node(~T.Bytes(), x, l, r), 1n+q) == Pick(c, Bytes(l, Nat.div(q, 2n)), Bytes(r, Nat.div(q, 2n))) : Maybe<&2, T.Bytes()>}:
  Equal.trans(Maybe<&2, T.Bytes()>, Bytes(C.Tree.node(~T.Bytes(), x, l, r), 1n+q), Bytes(Tr.Tree.node{x, l, r}, 1n+q), Pick(c, Bytes(l, Nat.div(q, 2n)), Bytes(r, Nat.div(q, 2n))),
    node.is(x, l, r, 1n+q), below.if(c, x, l, r, q, e))

def mod.one(+p: Nat, h: {Tn.Nat.is_even(p) == False{} : Bool}) -> {Nat.mod(p, 2n) == 1n : Nat}:
  Tp.bit.one(Nat.mod(p, 2n), Tp.bit.le(p), h)

def erase.step(b: Bool, c: Bool, +x: Maybe<&2, T.Bytes()>, +l: Tr.Tree<Maybe<&2, T.Bytes()>>, +r: Tr.Tree<Maybe<&2, T.Bytes()>>, +l2: Tr.Tree<Maybe<&2, T.Bytes()>>, +r2: Tr.Tree<Maybe<&2, T.Bytes()>>, +p: Nat, +q: Nat,
  +ep: {Tn.Nat.is_even(p) == b : Bool}, +eq: {Tn.Nat.is_even(q) == c : Bool}, ne: {Nat.is_eq(p, q) == False{} : Bool},
  hl: {Nat.is_eq(Nat.div(p, 2n), Nat.div(q, 2n)) == False{} : Bool} -> {Bytes(l2, Nat.div(q, 2n)) == Bytes(l, Nat.div(q, 2n)) : Maybe<&2, T.Bytes()>},
  hr: {Nat.is_eq(Nat.div(p, 2n), Nat.div(q, 2n)) == False{} : Bool} -> {Bytes(r2, Nat.div(q, 2n)) == Bytes(r, Nat.div(q, 2n)) : Maybe<&2, T.Bytes()>}) ->
  {Bytes(Bool.pick(Unit -> Tr.Tree<Maybe<&2, T.Bytes()>>, b, _ => C.Tree.node(~T.Bytes(), x, l2, r), _ => C.Tree.node(~T.Bytes(), x, l, r2))(Unit{}), 1n+q) ==
   Pick(c, Bytes(l, Nat.div(q, 2n)), Bytes(r, Nat.div(q, 2n))) : Maybe<&2, T.Bytes()>}:
  match b c:
    case True{} True{}:
      Equal.trans(Maybe<&2, T.Bytes()>, Bytes(C.Tree.node(~T.Bytes(), x, l2, r), 1n+q), Bytes(l2, Nat.div(q, 2n)), Bytes(l, Nat.div(q, 2n)), below(True{}, x, l2, r, q, eq),
        hl(halves(p, q, Equal.trans(Nat, Nat.mod(p, 2n), 0n, Nat.mod(q, 2n), K.eq.nat(Nat.mod(p, 2n), 0n, ep), Equal.sym(Nat, Nat.mod(q, 2n), 0n, K.eq.nat(Nat.mod(q, 2n), 0n, eq))), ne)))
    case True{} False{}:
      below(False{}, x, l2, r, q, eq)
    case False{} True{}:
      below(True{}, x, l, r2, q, eq)
    case False{} False{}:
      Equal.trans(Maybe<&2, T.Bytes()>, Bytes(C.Tree.node(~T.Bytes(), x, l, r2), 1n+q), Bytes(r2, Nat.div(q, 2n)), Bytes(r, Nat.div(q, 2n)), below(False{}, x, l, r2, q, eq),
        hr(halves(p, q, Equal.trans(Nat, Nat.mod(p, 2n), 1n, Nat.mod(q, 2n), mod.one(p, ep), Equal.sym(Nat, Nat.mod(q, 2n), 1n, mod.one(q, eq))), ne)))

# the release of one address keeps each other address
def erase.other(m: Tr.Tree<Maybe<&2, T.Bytes()>>, +d: Nat, +a: Nat, ne: {Nat.is_eq(d, a) == False{} : Bool}) -> {Bytes(C.Tree.erase(~T.Bytes(), m, d), a) == Bytes(m, a) : Maybe<&2, T.Bytes()>}:
  match m d a:
    case Tr.Tree.none{} _ _:
      {==}
    case Tr.Tree.node{x, l, r} 0n 0n:
      K.ft({Bytes(C.Tree.erase(~T.Bytes(), Tr.Tree.node{x, l, r}, 0n), 0n) == Bytes(Tr.Tree.node{x, l, r}, 0n) : Maybe<&2, T.Bytes()>}, ne)
    case Tr.Tree.node{x, l, r} 0n 1n+(+q):
      node.is(None{}, l, r, 1n+q)
    case Tr.Tree.node{x, +l, +r} 1n+(+p) 0n:
      side(Tn.Nat.is_even(p), x, l, r, C.Tree.erase(~T.Bytes(), l, Nat.div(p, 2n)), C.Tree.erase(~T.Bytes(), r, Nat.div(p, 2n)))
    case Tr.Tree.node{+x, +l, +r} 1n+(+p) 1n+(+q):
      +c = Tn.Nat.is_even(q)
      +l2 = C.Tree.erase(~T.Bytes(), l, Nat.div(p, 2n))
      +r2 = C.Tree.erase(~T.Bytes(), r, Nat.div(p, 2n))
      Equal.trans(Maybe<&2, T.Bytes()>, Bytes(C.Tree.erase(~T.Bytes(), Tr.Tree.node{x, l, r}, 1n+p), 1n+q), Pick(c, Bytes(l, Nat.div(q, 2n)), Bytes(r, Nat.div(q, 2n))), Bytes(Tr.Tree.node{x, l, r}, 1n+q),
        erase.step(Tn.Nat.is_even(p), c, x, l, r, l2, r2, p, q, {==}, {==}, ne,
          no => erase.other(l, Nat.div(p, 2n), Nat.div(q, 2n), no), no => erase.other(r, Nat.div(p, 2n), Nat.div(q, 2n), no)),
        Equal.sym(Maybe<&2, T.Bytes()>, Bytes(Tr.Tree.node{x, l, r}, 1n+q), Pick(c, Bytes(l, Nat.div(q, 2n)), Bytes(r, Nat.div(q, 2n))), below.if(c, x, l, r, q, {==})))

def eq.flip(a: Nat, b: Nat) -> {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      eq.flip(p, q)

# an address inside of a private range that is still there is none of those that were freed
def miss.or(a1: Bool, a2: Bool, a3: Bool, +k: Nat, +j: Nat, +live: H.Regions(), +d: Nat, +n: Nat, +y: Nat, +m: Nat, +x: Nat, -v: H.Backing,
  e1: {Nat.is_lt(Nat.add(d, n), y) == a1 : Bool}, e2: {Nat.is_lt(Nat.add(y, m), d) == a2 : Bool}, e3: {Nat.is_eq(k, j) == a3 : Bool},
  h: {Bool.or(a1, Bool.or(a2, a3)) == True{} : Bool}, no: {Live(live, k) == None{} : Maybe<&2, H.Backing>}, at: {Live(live, j) == Some{v} : Maybe<&2, H.Backing>}, fits: {Nat.is_le(x, m) == True{} : Bool}) ->
  {Nat.is_eq(d, Nat.add(y, x)) == False{} : Bool}:
  match a1 a2 a3:
    case True{} _ _:
      K.lt.ne(d, Nat.add(y, x), K.le.lt.lt(d, Nat.add(d, n), Nat.add(y, x), K.le.add(d, n), K.lt.le.lt(Nat.add(d, n), y, Nat.add(y, x), e1, K.le.add(y, x))))
    case False{} True{} _:
      %eq.flip(Nat.add(y, x), d) : {_ == False{} : Bool}
      K.lt.ne(Nat.add(y, x), d, K.le.lt.lt(Nat.add(y, x), Nat.add(y, m), d, K.le.mono(y, x, m, fits), e2))
    case False{} False{} True{}:
      K.none.some(H.Backing, {Nat.is_eq(d, Nat.add(y, x)) == False{} : Bool}, v,
        Equal.trans(Maybe<&2, H.Backing>, None{}, Live(live, k), Some{v}, Equal.sym(Maybe<&2, H.Backing>, Live(live, k), None{}, no),
          (%Equal.sym(Nat, k, j, K.eq.nat(k, j, e3)) : {Live(live, _) == Some{v} : Maybe<&2, H.Backing>}; at)))
    case False{} False{} False{}:
      K.ff({Nat.is_eq(d, Nat.add(y, x)) == False{} : Bool}, h)

def Misses(ls: List<&2, Nat>, +a: Nat) -> Data:
  match ls:
    case Nil{}:
      Unit
    case Con{d, rest}:
      K.P2({Nat.is_eq(d, a) == False{} : Bool}, Misses(rest, a))

def misses(ls: List<&2, Nat>, +live: H.Regions(), +j: Nat, +g: Nat, +y: Nat, +m: Nat, +x: Nat, +at: {Live(live, j) == Some{H.Backing{None{}, g, y, m}} : Maybe<&2, H.Backing>}, +fits: {Nat.is_le(x, m) == True{} : Bool}, h: Frees(ls, live)) -> Misses(ls, Nat.add(y, x)):
  match ls h:
    case Nil{} _:
      Unit{}
    case Con{+d, rest} Tuple{Tuple{+k, Tuple{+n, Tuple{no, clear}}}, more}:
      Tuple{miss.or(Nat.is_lt(Nat.add(d, n), y), Nat.is_lt(Nat.add(y, m), d), Nat.is_eq(k, j), k, j, live, d, n, y, m, x, H.Backing{None{}, g, y, m}, {==}, {==}, {==},
        one.at(live, j, F.Clear(F.Slot{k, d, n}), H.Backing{None{}, g, y, m}, at, clear), no, at, fits), misses(rest, live, j, g, y, m, x, at, fits, more)}

def release.is(ls: List<&2, Nat>, +m: Tr.Tree<Maybe<&2, T.Bytes()>>, +a: Nat, h: Misses(ls, a)) -> {Bytes(C.Tree.release(~T.Bytes(), ls, m), a) == Bytes(m, a) : Maybe<&2, T.Bytes()>}:
  match ls h:
    case Nil{} _:
      {==}
    case Con{+d, rest} Tuple{no, more}:
      Equal.trans(Maybe<&2, T.Bytes()>, Bytes(C.Tree.release(~T.Bytes(), rest, C.Tree.erase(~T.Bytes(), m, d)), a), Bytes(C.Tree.erase(~T.Bytes(), m, d), a), Bytes(m, a),
        release.is(rest, C.Tree.erase(~T.Bytes(), m, d), a, more), erase.other(m, d, a, no))
