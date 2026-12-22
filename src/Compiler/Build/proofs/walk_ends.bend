# Build: a walk ends
# ==================
#
# The homes that came are all different, and each one is a side of a def. So there are at
# most three for each def, and the walk has rounds enough.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Naive/proofs/kit.bend as Nk
import ../impl.bend as Bd
import ../program.bend as Bp
import ./kit.bend as K
import ./walk_homes.bend as H
import ./walk_step.bend as S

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

def names.keep(-V: Data, t: Nm.Trie<V>, +r: List<&2, Name()>, +k: Name(), h: H.True(Names.has(r, k))) -> H.True(Names.has(Trie.names(V, t, r), k)):
  match t:
    case Nm.Trie.empty{}:
      h
    case Nm.Trie.node{_, +j, _, +lo, +hi}:
      names.keep(V, lo, Trie.names(V, hi, Con{j, r}), k, names.keep(V, hi, Con{j, r}, k, H.or.r(Sd.Name.is_eq(j, k), Names.has(r, k), h)))

def find.if(-V: Data, has: Bool, zero: Bool, -v: Maybe<&2, V>, -a: Maybe<&2, V>, -b: Maybe<&2, V>, -G: Type, e: H.True(Maybe.is_some(&2, V, Nm.Find.if(V, has, zero, v, u => a, u => b))), f: @h: H.True(has) -> G, g: @h: H.True(Maybe.is_some(&2, V, a)) -> G, k: @h: H.True(Maybe.is_some(&2, V, b)) -> G) -> G:
  match has zero:
    case True{} _:
      f({==})
    case False{} True{}:
      g(e)
    case False{} False{}:
      k(e)

# a name with a value is the name of a node, wherever it is
def names.find(-V: Data, t: Nm.Trie<V>, +r: List<&2, Name()>, +b: U32, +h: U32, +k: Name(), e: H.True(Maybe.is_some(&2, V, Nm.Trie.find(V, t, b, h, k)))) -> H.True(Names.has(Trie.names(V, t, r), k)):
  match t:
    case Nm.Trie.empty{}:
      K.ff(H.True(Names.has(r, k)), e)
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      find.if(V, Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), v, Nm.Trie.find(V, lo, U32.shr(b), h, k), Nm.Trie.find(V, hi, U32.shr(b), h, k), H.True(Names.has(Trie.names(V, lo, Trie.names(V, hi, Con{j, r})), k)), e,
        a => names.keep(V, lo, Trie.names(V, hi, Con{j, r}), k, names.keep(V, hi, Con{j, r}, k, H.or.l(Sd.Name.is_eq(j, k), Names.has(r, k), Np.same.t(U32.is_eq(i, h), j, k, a)))),
        a => names.find(V, lo, Trie.names(V, hi, Con{j, r}), U32.shr(b), h, k, a),
        a => names.keep(V, lo, Trie.names(V, hi, Con{j, r}), k, names.find(V, hi, Con{j, r}, U32.shr(b), h, k, a)))

def names.get(-V: Data, +t: Nm.Trie<V>, +k: Name(), e: H.True(Maybe.is_some(&2, V, Nm.Trie.get(V, k, t)))) -> H.True(Names.has(Trie.names(V, t, Nil{}), k)):
  names.find(V, t, Nil{}, Nm.Name.hash(k), Nm.Name.hash(k), k, e)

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

def sides.keep(+s: Nt.Side, ks: List<&2, Name()>, +r: List<&2, Nt.Home>, +h: Nt.Home, e: H.True(Bp.Homes.has(r, h))) -> H.True(Bp.Homes.has(Sides(s, ks, r), h)):
  match ks:
    case Nil{}:
      e
    case Con{+k, +rest}:
      H.or.r(Nt.Home.is_eq(Nt.Home.def{s, k}, h), Bp.Homes.has(Sides(s, rest, r), h), sides.keep(s, rest, r, h, e))

def sides.if(hit: Bool, +s: Nt.Side, +j: Name(), +k: Name(), -r: Bool, -n: Bool, eq: {Sd.Name.is_eq(j, k) == hit : Bool}, e: H.True(Bool.or(hit, n)), f: @x: H.True(n) -> H.True(r)) -> H.True(Bool.or(Nt.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{s, k}), r)):
  match hit:
    case True{}:
      H.or.l(Nt.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{s, k}), r, (%Np.name.eq(j, k, eq) : H.True(Nt.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{s, _})); H.home.refl(Nt.Home.def{s, j})))
    case False{}:
      H.or.r(Nt.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{s, k}), r, f(e))

def sides.in(+s: Nt.Side, ks: List<&2, Name()>, +r: List<&2, Nt.Home>, +k: Name(), e: H.True(Names.has(ks, k))) -> H.True(Bp.Homes.has(Sides(s, ks, r), Nt.Home.def{s, k})):
  match ks:
    case Nil{}:
      K.ff(H.True(Bp.Homes.has(r, Nt.Home.def{s, k})), e)
    case Con{+j, +rest}:
      sides.if(Sd.Name.is_eq(j, k), s, j, k, Bp.Homes.has(Sides(s, rest, r), Nt.Home.def{s, k}), Names.has(rest, k), {==}, e, a => sides.in(s, rest, r, k, a))

def all.in(s: Nt.Side, +ks: List<&2, Name()>, +k: Name(), e: H.True(Names.has(ks, k))) -> H.True(Bp.Homes.has(All(ks), Nt.Home.def{s, k})):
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

def len.if(hit: Bool, -g: Nt.Home, -h: Nt.Home, -rest: List<&2, Nt.Home>, e: H.True(Bool.or(hit, Bp.Homes.has(rest, h))), f: @x: H.True(Bp.Homes.has(rest, h)) -> {count(rest) == 1n+count(less(rest, h)) : Nat}) ->
  {1n+count(rest) == 1n+count(less.if(hit, g, rest, u => less(rest, h))) : Nat}:
  match hit:
    case False{}:
      (%f(e) : {1n+List.length(&2, Nt.Home, rest) == 1n+_ : Nat}; {==})
    case True{}:
      {==}

def less.len(hs: List<&2, Nt.Home>, +h: Nt.Home, e: H.True(Bp.Homes.has(hs, h))) -> {count(hs) == 1n+count(less(hs, h)) : Nat}:
  match hs:
    case Nil{}:
      Empty.absurd({count([]) == 1n+count(less([], h)) : Nat}, {(%e : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Con{head, tail}:
      len.if(Nt.Home.is_eq(head, h), head, h, tail, e, x => less.len(tail, h, x))

def ne.has(-x: Nt.Home, -g: Nt.Home, -r: Bool, n: {Nt.Home.is_eq(x, g) == False{} : Bool}, e: H.True(Bool.or(Nt.Home.is_eq(x, g), r))) -> H.True(r):
  %n : H.True(Bool.or(_, r))
  e

def or.on(a: Bool, -b: Bool, -c: Bool, e: H.True(Bool.or(a, b)), f: @x: H.True(b) -> H.True(c)) -> H.True(Bool.or(a, c)):
  match a:
    case True{}:
      {==}
    case False{}:
      f(e)

def less.has.if(hit: Bool, +x: Nt.Home, +g: Nt.Home, +h: Nt.Home, +rest: List<&2, Nt.Home>, eq: {Nt.Home.is_eq(x, h) == hit : Bool}, n: {Nt.Home.is_eq(g, h) == False{} : Bool}, e: H.True(Bool.or(Nt.Home.is_eq(x, g), Bp.Homes.has(rest, g))), f: @a: H.True(Bp.Homes.has(rest, g)) -> H.True(Bp.Homes.has(less(rest, h), g))) ->
  H.True(Bp.Homes.has(less.if(hit, x, rest, u => less(rest, h)), g)):
  match hit:
    case True{}:
      ne.has(x, g, Bp.Homes.has(rest, g), (%Equal.sym(Nt.Home, x, h, H.home.eq(x, h, eq)) : {Nt.Home.is_eq(_, g) == False{} : Bool}; home.ne(g, h, Nt.Home.is_eq(h, g), {==}, n)), e)
    case False{}:
      or.on(Nt.Home.is_eq(x, g), Bp.Homes.has(rest, g), Bp.Homes.has(less(rest, h), g), e, f)

# the other homes stay
def less.has(hs: List<&2, Nt.Home>, +g: Nt.Home, +h: Nt.Home, +n: {Nt.Home.is_eq(g, h) == False{} : Bool}, e: H.True(Bp.Homes.has(hs, g))) -> H.True(Bp.Homes.has(less(hs, h), g)):
  match hs:
    case Nil{}:
      e
    case Con{+x, +rest}:
      less.has.if(Nt.Home.is_eq(x, h), x, g, h, rest, {==}, n, e, a => less.has(rest, g, h, n, a))

# The items
# ---------

# each item is new for the ones before it
def Once(qs: List<&2, H.Item>) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{H.Item{s, k, _}, rest}:
      K.P2({H.Items.find(rest, Nt.Home.def{s, k}) == None{} : Maybe<&2, Bd.Seen>}, Once(rest))

# each item has its home in hs
def Each(qs: List<&2, H.Item>, -hs: List<&2, Nt.Home>) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{H.Item{s, k, _}, rest}:
      K.P2(H.True(Bp.Homes.has(hs, Nt.Home.def{s, k})), Each(rest, hs))

def none.ne(hit: Bool, -v: Bd.Seen, -m: Maybe<&2, Bd.Seen>, e: {H.Items.find.if(hit, v, u => m) == None{} : Maybe<&2, Bd.Seen>}) -> K.P2({hit == False{} : Bool}, {m == None{} : Maybe<&2, Bd.Seen>}):
  match hit:
    case False{}:
      Tuple{{==}, e}
    case True{}:
      Empty.absurd(K.P2({True{} == False{} : Bool}, {m == None{} : Maybe<&2, Bd.Seen>}), {(%e : {\{None: Empty; \{Some: f0 => Unit; \{}}} : Maybe<&2, Bd.Seen> -> Type}(_); Unit{}) : Empty})

def each.if(+s: Nt.Side, +k: Name(), -v: Bd.Seen, +rest: List<&2, H.Item>, +hs: List<&2, Nt.Home>, +h: Nt.Home, n: K.P2({Nt.Home.is_eq(Nt.Home.def{s, k}, h) == False{} : Bool}, {H.Items.find(rest, h) == None{} : Maybe<&2, Bd.Seen>}), a: H.True(Bp.Homes.has(hs, Nt.Home.def{s, k})), f: @c: {H.Items.find(rest, h) == None{} : Maybe<&2, Bd.Seen>} -> Each(rest, less(hs, h))) ->
  Each(Con{H.Item{s, k, v}, rest}, less(hs, h)):
  (x, y) = n
  (less.has(hs, Nt.Home.def{s, k}, h, x, a), f(y))

def each.less(qs: List<&2, H.Item>, +hs: List<&2, Nt.Home>, +h: Nt.Home, n: {H.Items.find(qs, h) == None{} : Maybe<&2, Bd.Seen>}, e: Each(qs, hs)) -> Each(qs, less(hs, h)):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, +v}, +rest}:
      (a, b) = e
      each.if(s, k, v, rest, hs, h, none.ne(Nt.Home.is_eq(Nt.Home.def{s, k}, h), v, H.Items.find(rest, h), n), a, c => each.less(rest, hs, h, c, b))

def le.zero(n: Nat) -> H.True(Nat.is_le(0n, n)):
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

# FACT: items with different homes of hs are no more than hs
def pigeon(qs: List<&2, H.Item>, +hs: List<&2, Nt.Home>, o: Once(qs), e: Each(qs, hs)) -> H.True(Nat.is_le(List.length(&2, H.Item, qs), count(hs))):
  match qs:
    case Nil{}:
      le.zero(count(hs))
    case Con{H.Item{+s, +k, +v}, +rest}:
      (n, o2) = o
      (+a, e2) = e
      %Equal.sym(Nat, count(hs), 1n+count(less(hs, Nt.Home.def{s, k})), less.len(hs, Nt.Home.def{s, k}, a)) : H.True(Nat.is_le(1n+List.length(&2, H.Item, rest), _))
      pigeon(rest, less(hs, Nt.Home.def{s, k}), o2, each.less(rest, hs, Nt.Home.def{s, k}, n, e2))

# The items of a walk
# -------------------

def ok.once(qs: List<&2, H.Item>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, h: S.Items.ok(qs, ss, obj)) -> Once(qs):
  match qs:
    case Nil{}:
      Unit{}
    case Con{head, tail}:
      match head:
        case H.Item{s, k, v}:
          {\{Tuple: h1 => h2 => {\{Tuple: h21 => h22 => {\{Tuple: h221 => h222 => {\{Tuple: h2221 => h2222 => Tuple{h21, ok.once(tail, ss, obj, h2222)}} : K.P2(S.Named(Nt.Home.def{s, k}, S.Seen.for(v), tail, ss), S.Items.ok(tail, ss, obj)) -> Once(H.Item{s, k, v} <> tail)}(h222)} : H.P3({S.Seen.rank(v) == List.length(&2, H.Item, tail) : Nat}, S.Named(Nt.Home.def{s, k}, S.Seen.for(v), tail, ss), S.Items.ok(tail, ss, obj)) -> Once(H.Item{s, k, v} <> tail)}(h22)} : H.P4({H.Items.find(tail, Nt.Home.def{s, k}) == None{} : Maybe<&2, Bd.Seen>}, {S.Seen.rank(v) == List.length(&2, H.Item, tail) : Nat}, S.Named(Nt.Home.def{s, k}, S.Seen.for(v), tail, ss), S.Items.ok(tail, ss, obj)) -> Once(H.Item{s, k, v} <> tail)}(h2)} : S.Items.ok(H.Item{s, k, v} <> tail, ss, obj) -> Once(H.Item{s, k, v} <> tail)}(h)

# each one is a side of a def of dom(x)
def ok.each(~X: Data, ~obj: X -> Nt.Home -> Maybe<&2, Ob.Obj>, ~dom: X -> Nm.Trie<Bk.Def>, ~kn: @+x: X -> @+h: Nt.Home -> @+o: Ob.Obj -> @e: {obj(x, h) == Some{o} : Maybe<&2, Ob.Obj>} -> H.True(Bp.Home.is_known(h, dom(x))),
  qs: List<&2, H.Item>, +x: X, -ss: List<&2, Nt.Home>, h: S.Items.ok(qs, ss, g => obj(x, g))) -> Each(qs, All(Trie.names(Bk.Def, dom(x), Nil{}))):
  ?TODO

# FACT: at most three homes for each def came
def ok.few(~X: Data, ~obj: X -> Nt.Home -> Maybe<&2, Ob.Obj>, ~dom: X -> Nm.Trie<Bk.Def>, ~kn: @+x: X -> @+h: Nt.Home -> @+o: Ob.Obj -> @e: {obj(x, h) == Some{o} : Maybe<&2, Ob.Obj>} -> H.True(Bp.Home.is_known(h, dom(x))),
  +qs: List<&2, H.Item>, +x: X, +ss: List<&2, Nt.Home>, +h: S.Items.ok(qs, ss, g => obj(x, g))) -> H.True(Nat.is_le(List.length(&2, H.Item, qs), Nat.mul(3n, Bd.Trie.size(Bk.Def, dom(x), 0n)))):
  ?TODO
