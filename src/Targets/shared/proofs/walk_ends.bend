# Build: a walk ends
# ==================
#
# The homes that came are all different, and each one is a side of a def. So there are at
# most three for each def, and the walk has rounds enough.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Naive/proofs/kit.bend as Nk
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Bp
import ../../../Compiler/Build/proofs/kit.bend as K
import ./walk_homes.bend as H
import ./walk_step.bend as S
import ../walk.bend as Wk
import ../../../Shared/proofs/bools.bend as Boo

def Name() -> Data:
  List<&2, Word(8n)>

# The names of a trie
# -------------------

# those of its nodes, then r
def Trie.names(-V: Data, t: Nm.Trie<V>, r: List<&2, Name()>) -> List<&2, Name()>:
  match t:
    case Nm.Trie.empty{}:
      r
    case Nm.Trie.node{_, k, _, lo, hi}:
      Trie.names(V, lo, Trie.names(V, hi, Con{k, r}))

def len(ks: List<&2, Name()>) -> Nat:
  List.length(&2, Name(), ks)

def names.len(-V: Data, t: Nm.Trie<V>, +r: List<&2, Name()>) -> {len(Trie.names(V, t, r)) == Bd.Trie.size(V, t, len(r)) : Nat}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      %names.len(V, hi, Con{k, r}) : {len(Trie.names(V, lo, Trie.names(V, hi, Con{k, r}))) == Bd.Trie.size(V, lo, _) : Nat}
      names.len(V, lo, Trie.names(V, hi, Con{k, r}))

def Names.has(ks: List<&2, Name()>, +k: Name()) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{j, rest}:
      Bool.or(Sd.Name.is_eq(j, k), Names.has(rest, k))

def names.keep(-V: Data, t: Nm.Trie<V>, +r: List<&2, Name()>, +k: Name(), h: Boo.True(Names.has(r, k))) -> Boo.True(Names.has(Trie.names(V, t, r), k)):
  match t:
    case Nm.Trie.empty{}:
      h
    case Nm.Trie.node{_, +j, _, +lo, +hi}:
      names.keep(V, lo, Trie.names(V, hi, Con{j, r}), k, names.keep(V, hi, Con{j, r}, k, Boo.or.r(Sd.Name.is_eq(j, k), Names.has(r, k), h)))

def find.if(-V: Data, has: Bool, zero: Bool, -v: Maybe<&2, V>, -a: Maybe<&2, V>, -b: Maybe<&2, V>, -G: Type, e: Boo.True(Maybe.is_some(&2, V, Nm.Find.if(V, has, zero, v, u => a, u => b))), f: @h: Boo.True(has) -> G, g: @h: Boo.True(Maybe.is_some(&2, V, a)) -> G, k: @h: Boo.True(Maybe.is_some(&2, V, b)) -> G) -> G:
  match has zero:
    case True{} _:
      f({==})
    case False{} True{}:
      g(e)
    case False{} False{}:
      k(e)

# a name with a value is the name of a node, wherever it is
def names.find(-V: Data, t: Nm.Trie<V>, +r: List<&2, Name()>, +b: U32, +h: U32, +k: Name(), e: Boo.True(Maybe.is_some(&2, V, Nm.Trie.find(V, t, b, h, k)))) -> Boo.True(Names.has(Trie.names(V, t, r), k)):
  match t:
    case Nm.Trie.empty{}:
      K.ff(Boo.True(Names.has(r, k)), e)
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      find.if(V, Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), v, Nm.Trie.find(V, lo, U32.shr(b), h, k), Nm.Trie.find(V, hi, U32.shr(b), h, k), Boo.True(Names.has(Trie.names(V, lo, Trie.names(V, hi, Con{j, r})), k)), e,
        a => names.keep(V, lo, Trie.names(V, hi, Con{j, r}), k, names.keep(V, hi, Con{j, r}, k, Boo.or.l(Sd.Name.is_eq(j, k), Names.has(r, k), Np.same.t(U32.is_eq(i, h), j, k, a)))),
        a => names.find(V, lo, Trie.names(V, hi, Con{j, r}), U32.shr(b), h, k, a),
        a => names.keep(V, lo, Trie.names(V, hi, Con{j, r}), k, names.find(V, hi, Con{j, r}, U32.shr(b), h, k, a)))

def names.get(-V: Data, +t: Nm.Trie<V>, +k: Name(), e: Boo.True(Maybe.is_some(&2, V, Nm.Trie.get(V, k, t)))) -> Boo.True(Names.has(Trie.names(V, t, Nil{}), k)):
  names.find(V, t, Nil{}, Nm.Name.hash(k), Nm.Name.hash(k), k, Np.to.find(V, m => Boo.True(Maybe.is_some(&2, V, m)), k, t, e))

# The homes of all defs
# ---------------------

# the sides s of the names ks, then r
def Sides(+s: Nt.Side, ks: List<&2, Name()>, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match ks:
    case Nil{}:
      r
    case Con{k, rest}:
      Con{Nt.Home.def{s, k}, Sides(s, rest, r)}

def All(+ks: List<&2, Name()>) -> List<&2, Nt.Home>:
  Sides(Nt.Side.call{}, ks, Sides(Nt.Side.value{}, ks, Sides(Nt.Side.tree{}, ks, Nil{})))

def count(hs: List<&2, Nt.Home>) -> Nat:
  List.length(&2, Nt.Home, hs)

def sides.len(-s: Nt.Side, ks: List<&2, Name()>, +r: List<&2, Nt.Home>) -> {count(Sides(s, ks, r)) == Nat.add(len(ks), count(r)) : Nat}:
  match ks:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, count(Sides(s, rest, r)), Nat.add(len(rest), count(r)), sides.len(s, rest, r))

def all.len(+ks: List<&2, Name()>) -> {count(All(ks)) == Nat.mul(3n, len(ks)) : Nat}:
  +c = Sides(Nt.Side.tree{}, ks, Nil{})
  +b = Sides(Nt.Side.value{}, ks, c)
  %Equal.sym(Nat, count(Sides(Nt.Side.call{}, ks, b)), Nat.add(len(ks), count(b)), sides.len(Nt.Side.call{}, ks, b)) : {_ == Nat.mul(3n, len(ks)) : Nat}
  %Equal.sym(Nat, count(b), Nat.add(len(ks), count(c)), sides.len(Nt.Side.value{}, ks, c)) : {Nat.add(len(ks), _) == Nat.mul(3n, len(ks)) : Nat}
  %Equal.sym(Nat, count(c), Nat.add(len(ks), 0n), sides.len(Nt.Side.tree{}, ks, Nil{})) : {Nat.add(len(ks), Nat.add(len(ks), _)) == Nat.mul(3n, len(ks)) : Nat}
  {==}

def sides.keep(+s: Nt.Side, ks: List<&2, Name()>, +r: List<&2, Nt.Home>, +h: Nt.Home, e: Boo.True(Bp.Homes.has(r, h))) -> Boo.True(Bp.Homes.has(Sides(s, ks, r), h)):
  match ks:
    case Nil{}:
      e
    case Con{+k, +rest}:
      Boo.or.r(Nt.Home.is_eq(Nt.Home.def{s, k}, h), Bp.Homes.has(Sides(s, rest, r), h), sides.keep(s, rest, r, h, e))

def sides.if(hit: Bool, +s: Nt.Side, +j: Name(), +k: Name(), -r: Bool, -n: Bool, eq: {Sd.Name.is_eq(j, k) == hit : Bool}, e: Boo.True(Bool.or(hit, n)), f: @x: Boo.True(n) -> Boo.True(r)) -> Boo.True(Bool.or(Nt.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{s, k}), r)):
  match hit:
    case True{}:
      Boo.or.l(Nt.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{s, k}), r, (%Np.name.eq(j, k, eq) : Boo.True(Nt.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{s, _})); H.home.refl(Nt.Home.def{s, j})))
    case False{}:
      Boo.or.r(Nt.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{s, k}), r, f(e))

def sides.in(+s: Nt.Side, ks: List<&2, Name()>, +r: List<&2, Nt.Home>, +k: Name(), e: Boo.True(Names.has(ks, k))) -> Boo.True(Bp.Homes.has(Sides(s, ks, r), Nt.Home.def{s, k})):
  match ks:
    case Nil{}:
      K.ff(Boo.True(Bp.Homes.has(r, Nt.Home.def{s, k})), e)
    case Con{+j, +rest}:
      sides.if(Sd.Name.is_eq(j, k), s, j, k, Bp.Homes.has(Sides(s, rest, r), Nt.Home.def{s, k}), Names.has(rest, k), {==}, e, a => sides.in(s, rest, r, k, a))

def all.in(s: Nt.Side, +ks: List<&2, Name()>, +k: Name(), e: Boo.True(Names.has(ks, k))) -> Boo.True(Bp.Homes.has(All(ks), Nt.Home.def{s, k})):
  match s:
    case Nt.Side.call{}:
      sides.in(Nt.Side.call{}, ks, Sides(Nt.Side.value{}, ks, Sides(Nt.Side.tree{}, ks, Nil{})), k, e)
    case Nt.Side.value{}:
      sides.keep(Nt.Side.call{}, ks, Sides(Nt.Side.value{}, ks, Sides(Nt.Side.tree{}, ks, Nil{})), Nt.Home.def{Nt.Side.value{}, k}, sides.in(Nt.Side.value{}, ks, Sides(Nt.Side.tree{}, ks, Nil{}), k, e))
    case Nt.Side.tree{}:
      sides.keep(Nt.Side.call{}, ks, Sides(Nt.Side.value{}, ks, Sides(Nt.Side.tree{}, ks, Nil{})), Nt.Home.def{Nt.Side.tree{}, k}, sides.keep(Nt.Side.value{}, ks, Sides(Nt.Side.tree{}, ks, Nil{}), Nt.Home.def{Nt.Side.tree{}, k}, sides.in(Nt.Side.tree{}, ks, Nil{}, k, e)))

# Each home once
# --------------

def less.if(hit: Bool, g: Nt.Home, rest: List<&2, Nt.Home>, r: Unit -> List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match hit:
    case True{}:
      rest
    case False{}:
      Con{g, r(Unit{})}

# hs without the first h
def less(hs: List<&2, Nt.Home>, +h: Nt.Home) -> List<&2, Nt.Home>:
  match hs:
    case Nil{}:
      Nil{}
    case Con{+g, +rest}:
      less.if(Nt.Home.is_eq(g, h), g, rest, u => less(rest, h))

def home.ne(+g: Nt.Home, +h: Nt.Home, b: Bool, +eb: {Nt.Home.is_eq(h, g) == b : Bool}, e: {Nt.Home.is_eq(g, h) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Nt.Home.is_eq(g, h), False{}, Equal.sym(Bool, Nt.Home.is_eq(g, h), True{}, (%H.home.eq(h, g, eb) : {Nt.Home.is_eq(_, h) == True{} : Bool}; H.home.refl(h))), e))
    case False{}:
      {==}

def len.if(hit: Bool, -g: Nt.Home, -h: Nt.Home, -rest: List<&2, Nt.Home>, e: Boo.True(Bool.or(hit, Bp.Homes.has(rest, h))), f: @x: Boo.True(Bp.Homes.has(rest, h)) -> {count(rest) == 1n+count(less(rest, h)) : Nat}) ->
  {1n+count(rest) == 1n+count(less.if(hit, g, rest, u => less(rest, h))) : Nat}:
  match hit:
    case False{}:
      (%f(e) : {1n+List.length(&2, Nt.Home, rest) == 1n+_ : Nat}; {==})
    case True{}:
      {==}

def less.len(hs: List<&2, Nt.Home>, +h: Nt.Home, e: Boo.True(Bp.Homes.has(hs, h))) -> {count(hs) == 1n+count(less(hs, h)) : Nat}:
  match hs:
    case Nil{}:
      Empty.absurd({count([]) == 1n+count(less([], h)) : Nat}, {(%e : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Con{head, tail}:
      len.if(Nt.Home.is_eq(head, h), head, h, tail, e, x => less.len(tail, h, x))

def ne.has(-x: Nt.Home, -g: Nt.Home, -r: Bool, n: {Nt.Home.is_eq(x, g) == False{} : Bool}, e: Boo.True(Bool.or(Nt.Home.is_eq(x, g), r))) -> Boo.True(r):
  %n : Boo.True(Bool.or(_, r))
  e

def or.on(a: Bool, -b: Bool, -c: Bool, e: Boo.True(Bool.or(a, b)), f: @x: Boo.True(b) -> Boo.True(c)) -> Boo.True(Bool.or(a, c)):
  match a:
    case True{}:
      {==}
    case False{}:
      f(e)

def less.has.if(hit: Bool, +x: Nt.Home, +g: Nt.Home, +h: Nt.Home, +rest: List<&2, Nt.Home>, eq: {Nt.Home.is_eq(x, h) == hit : Bool}, n: {Nt.Home.is_eq(g, h) == False{} : Bool}, e: Boo.True(Bool.or(Nt.Home.is_eq(x, g), Bp.Homes.has(rest, g))), f: @a: Boo.True(Bp.Homes.has(rest, g)) -> Boo.True(Bp.Homes.has(less(rest, h), g))) ->
  Boo.True(Bp.Homes.has(less.if(hit, x, rest, u => less(rest, h)), g)):
  match hit:
    case True{}:
      ne.has(x, g, Bp.Homes.has(rest, g), (%Equal.sym(Nt.Home, x, h, H.home.eq(x, h, eq)) : {Nt.Home.is_eq(_, g) == False{} : Bool}; home.ne(g, h, Nt.Home.is_eq(h, g), {==}, n)), e)
    case False{}:
      or.on(Nt.Home.is_eq(x, g), Bp.Homes.has(rest, g), Bp.Homes.has(less(rest, h), g), e, f)

# the other homes stay
def less.has(hs: List<&2, Nt.Home>, +g: Nt.Home, +h: Nt.Home, +n: {Nt.Home.is_eq(g, h) == False{} : Bool}, e: Boo.True(Bp.Homes.has(hs, g))) -> Boo.True(Bp.Homes.has(less(hs, h), g)):
  match hs:
    case Nil{}:
      e
    case Con{+x, +rest}:
      less.has.if(Nt.Home.is_eq(x, h), x, g, h, rest, {==}, n, e, a => less.has(rest, g, h, n, a))

# The items
# ---------

# each item is new for the ones before it
def Once(-O: Data, qs: List<&2, H.Item<O>>) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{H.Item{s, k, _}, rest}:
      K.P2({H.Items.find(O, rest, Nt.Home.def{s, k}) == None{} : Maybe<&2, Wk.Seen<O>>}, Once(O, rest))

# each item has its home in hs
def Each(-O: Data, qs: List<&2, H.Item<O>>, -hs: List<&2, Nt.Home>) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{H.Item{s, k, _}, rest}:
      K.P2(Boo.True(Bp.Homes.has(hs, Nt.Home.def{s, k})), Each(O, rest, hs))

def none.ne(-O: Data, hit: Bool, -v: Wk.Seen<O>, -m: Maybe<&2, Wk.Seen<O>>, e: {H.Items.find.if(O, hit, v, u => m) == None{} : Maybe<&2, Wk.Seen<O>>}) -> K.P2({hit == False{} : Bool}, {m == None{} : Maybe<&2, Wk.Seen<O>>}):
  match hit:
    case False{}:
      Tuple{{==}, e}
    case True{}:
      Empty.absurd(K.P2({True{} == False{} : Bool}, {m == None{} : Maybe<&2, Wk.Seen<O>>}), {(%e : {\{None: Empty; \{Some: f0 => Unit; \{}}} : Maybe<&2, Wk.Seen<O>> -> Type}(_); Unit{}) : Empty})

def each.if(-O: Data, +s: Nt.Side, +k: Name(), -v: Wk.Seen<O>, +rest: List<&2, H.Item<O>>, +hs: List<&2, Nt.Home>, +h: Nt.Home, n: K.P2({Nt.Home.is_eq(Nt.Home.def{s, k}, h) == False{} : Bool}, {H.Items.find(O, rest, h) == None{} : Maybe<&2, Wk.Seen<O>>}), a: Boo.True(Bp.Homes.has(hs, Nt.Home.def{s, k})), f: @c: {H.Items.find(O, rest, h) == None{} : Maybe<&2, Wk.Seen<O>>} -> Each(O, rest, less(hs, h))) ->
  Each(O, Con{H.Item{s, k, v}, rest}, less(hs, h)):
  (x, y) = n
  (less.has(hs, Nt.Home.def{s, k}, h, x, a), f(y))

def each.less(-O: Data, qs: List<&2, H.Item<O>>, +hs: List<&2, Nt.Home>, +h: Nt.Home, n: {H.Items.find(O, qs, h) == None{} : Maybe<&2, Wk.Seen<O>>}, e: Each(O, qs, hs)) -> Each(O, qs, less(hs, h)):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, +v}, +rest}:
      (a, b) = e
      each.if(O, s, k, v, rest, hs, h, none.ne(O, Nt.Home.is_eq(Nt.Home.def{s, k}, h), v, H.Items.find(O, rest, h), n), a, c => each.less(O, rest, hs, h, c, b))

def le.zero(n: Nat) -> Boo.True(Nat.is_le(0n, n)):
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

# FACT: items with different homes of hs are no more than hs
def pigeon(-O: Data, qs: List<&2, H.Item<O>>, +hs: List<&2, Nt.Home>, o: Once(O, qs), e: Each(O, qs, hs)) -> Boo.True(Nat.is_le(List.length(&2, H.Item<O>, qs), count(hs))):
  match qs:
    case Nil{}:
      le.zero(count(hs))
    case Con{H.Item{+s, +k, +v}, +rest}:
      (n, o2) = o
      (+a, e2) = e
      %Equal.sym(Nat, count(hs), 1n+count(less(hs, Nt.Home.def{s, k})), less.len(hs, Nt.Home.def{s, k}, a)) : Boo.True(Nat.is_le(1n+List.length(&2, H.Item<O>, rest), _))
      pigeon(O, rest, less(hs, Nt.Home.def{s, k}), o2, each.less(O, rest, hs, Nt.Home.def{s, k}, n, e2))

# The items of a walk
# -------------------

def ok.once(~O: Data, ~homes: O -> List<&2, Nt.Home>, qs: List<&2, H.Item<O>>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, O>, h: S.Items.ok(O, homes, qs, ss, obj)) -> Once(O, qs):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, +v}, +rest}:
      (_, (n, (_, (_, o)))) = h
      (n, ok.once(~O, ~homes, rest, ss, obj, o))

# each one is a side of a def of dom(x)
def ok.each(~O: Data, ~homes: O -> List<&2, Nt.Home>, ~X: Data, ~obj: X -> Nt.Home -> Maybe<&2, O>, ~dom: X -> Nm.Trie<Bk.Def>, ~kn: @+x: X -> @+h: Nt.Home -> Boo.True(Bool.or(Bool.not(Maybe.is_some(&2, O, obj(x, h))), Bp.Home.is_known(h, dom(x)))),
  qs: List<&2, H.Item<O>>, +x: X, -ss: List<&2, Nt.Home>, h: S.Items.ok(O, homes, qs, ss, g => obj(x, g))) -> Each(O, qs, All(Trie.names(Bk.Def, dom(x), Nil{}))):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, +v}, +rest}:
      (e, (_, (_, (_, o)))) = h
      (all.in(s, Trie.names(Bk.Def, dom(x), Nil{}), k, names.get(Bk.Def, dom(x), k, S.known.by(O, obj(x, Nt.Home.def{s, k}), S.Seen.obj(O, v), Bp.Home.is_known(Nt.Home.def{s, k}, dom(x)), e, kn(x, Nt.Home.def{s, k})))), ok.each(~O, ~homes, ~X, ~obj, ~dom, ~kn, rest, x, ss, o))

# FACT: at most three homes for each def came
def ok.few(~O: Data, ~homes: O -> List<&2, Nt.Home>, ~X: Data, ~obj: X -> Nt.Home -> Maybe<&2, O>, ~dom: X -> Nm.Trie<Bk.Def>, ~kn: @+x: X -> @+h: Nt.Home -> Boo.True(Bool.or(Bool.not(Maybe.is_some(&2, O, obj(x, h))), Bp.Home.is_known(h, dom(x)))),
  +qs: List<&2, H.Item<O>>, +x: X, +ss: List<&2, Nt.Home>, +h: S.Items.ok(O, homes, qs, ss, g => obj(x, g))) -> Boo.True(Nat.is_le(List.length(&2, H.Item<O>, qs), Nat.mul(3n, Bd.Trie.size(Bk.Def, dom(x), 0n)))):
  +ks = Trie.names(Bk.Def, dom(x), Nil{})
  %names.len(Bk.Def, dom(x), Nil{}) : Boo.True(Nat.is_le(List.length(&2, H.Item<O>, qs), Nat.mul(3n, _)))
  %all.len(ks) : Boo.True(Nat.is_le(List.length(&2, H.Item<O>, qs), _))
  pigeon(O, qs, All(ks), ok.once(~O, ~homes, qs, ss, g => obj(x, g), h), ok.each(~O, ~homes, ~X, ~obj, ~dom, ~kn, qs, x, ss, h))
