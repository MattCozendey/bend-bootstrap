# Build: a walk ends
# ==================
#
# The homes that came are all different, and each one is a side of a def. So there are at
# most three for each def, and the walk has rounds enough.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../Names/impl.bend as Nm
import ../../../Names/proof.bend as Np
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../Naive/proofs/kit.bend as Nk
import ../../../Build/impl.bend as Bd
import ../../../Build/program.bend as Bp
import ./walk_homes.bend as H
import ./walk_step.bend as S
import ../impl.bend as Bui
import ../../../../Shared/proofs/bools.bend as Boo
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/kit.bend as K1
import ../../../Spirv/Build/proofs/terms.bend as Te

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

def names.len(-V: Data, t: Nm.Trie<V>, +r: List<&2, Name()>) -> {Sd.Names.len(Trie.names(V, t, r)) == Bd.Trie.size(V, t, Sd.Names.len(r)) : Nat}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      %names.len(V, hi, Con{k, r}) : {Sd.Names.len(Trie.names(V, lo, Trie.names(V, hi, Con{k, r}))) == Bd.Trie.size(V, lo, _) : Nat}
      names.len(V, lo, Trie.names(V, hi, Con{k, r}))

def names.keep(-V: Data, t: Nm.Trie<V>, +r: List<&2, Name()>, +k: Name(), h: K1.Yes(Sd.Names.has(r, k))) -> K1.Yes(Sd.Names.has(Trie.names(V, t, r), k)):
  match t:
    case Nm.Trie.empty{}:
      h
    case Nm.Trie.node{_, +j, _, +lo, +hi}:
      names.keep(V, lo, Trie.names(V, hi, Con{j, r}), k, names.keep(V, hi, Con{j, r}, k, Boo.or.r(Sd.Name.is_eq(j, k), Sd.Names.has(r, k), h)))

def find.if(-V: Data, has: Bool, zero: Bool, -v: Maybe<&2, V>, -a: Maybe<&2, V>, -b: Maybe<&2, V>, -G: Type, e: K1.Yes(Maybe.is_some(&2, V, Nm.Find.if(V, has, zero, v, u => a, u => b))), f: @h: K1.Yes(has) -> G, g: @h: K1.Yes(Maybe.is_some(&2, V, a)) -> G, k: @h: K1.Yes(Maybe.is_some(&2, V, b)) -> G) -> G:
  match has zero:
    case True{} _:
      f({==})
    case False{} True{}:
      g(e)
    case False{} False{}:
      k(e)

# a name with a value is the name of a node, wherever it is
def names.find(-V: Data, t: Nm.Trie<V>, +r: List<&2, Name()>, +b: U32, +h: U32, +k: Name(), e: K1.Yes(Maybe.is_some(&2, V, Nm.Trie.find(V, t, b, h, k)))) -> K1.Yes(Sd.Names.has(Trie.names(V, t, r), k)):
  match t:
    case Nm.Trie.empty{}:
      K1.ff(K1.Yes(Sd.Names.has(r, k)), e)
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      find.if(V, Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), v, Nm.Trie.find(V, lo, U32.shr(b), h, k), Nm.Trie.find(V, hi, U32.shr(b), h, k), K1.Yes(Sd.Names.has(Trie.names(V, lo, Trie.names(V, hi, Con{j, r})), k)), e,
        a => names.keep(V, lo, Trie.names(V, hi, Con{j, r}), k, names.keep(V, hi, Con{j, r}, k, Boo.or.l(Sd.Name.is_eq(j, k), Sd.Names.has(r, k), Np.same.t(U32.is_eq(i, h), j, k, a)))),
        a => names.find(V, lo, Trie.names(V, hi, Con{j, r}), U32.shr(b), h, k, a),
        a => names.keep(V, lo, Trie.names(V, hi, Con{j, r}), k, names.find(V, hi, Con{j, r}, U32.shr(b), h, k, a)))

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

def sides.len(-s: Nt.Side, ks: List<&2, Name()>, +r: List<&2, Nt.Home>) -> {count(Sides(s, ks, r)) == Nat.add(Sd.Names.len(ks), count(r)) : Nat}:
  match ks:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %sides.len(s, rest, r) : {1n+count(Sides(s, rest, r)) == 1n+_ : Nat}
      {==}

def sides.keep(+s: Nt.Side, ks: List<&2, Name()>, +r: List<&2, Nt.Home>, +h: Nt.Home, e: K1.Yes(Bp.Homes.has(r, h))) -> K1.Yes(Bp.Homes.has(Sides(s, ks, r), h)):
  match ks:
    case Nil{}:
      e
    case Con{+k, +rest}:
      Boo.or.r(Nt.Home.is_eq(Nt.Home.def{s, k}, h), Bp.Homes.has(Sides(s, rest, r), h), sides.keep(s, rest, r, h, e))

def sides.in(+s: Nt.Side, ks: List<&2, Name()>, +r: List<&2, Nt.Home>, +k: Name(), e: K1.Yes(Sd.Names.has(ks, k))) -> K1.Yes(Bp.Homes.has(Sides(s, ks, r), Nt.Home.def{s, k})):
  match ks:
    case Nil{}:
      K1.ff(K1.Yes(Te.has.def(r, s, k)), e)
    case Con{+j, +rest}:
      -t2 = Bp.Homes.has(Sides(s, rest, r), Nt.Home.def{s, k})
      +t1 = Nt.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{s, k})
      By.bool.of(Sd.Name.is_eq(j, k), hit => @e2: K1.Yes(Bool.or(hit, Sd.Names.has(rest, k))) -> K1.Yes(Bool.or(t1, t2)), eq => e2 => Boo.or.l(t1, t2, (%Np.name.eq(j, k, eq) : K1.Yes(Nt.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{s, _})); H.home.refl(Nt.Home.def{s, j}))), eq => e2 => Boo.or.r(t1, t2, sides.in(s, rest, r, k, e2)))(e)

def all.in(s: Nt.Side, +ks: List<&2, Name()>, +k: Name(), e: K1.Yes(Sd.Names.has(ks, k))) -> K1.Yes(Bp.Homes.has(All(ks), Nt.Home.def{s, k})):
  match s:
    case Nt.Side.call{}:
      sides.in(s, ks, Sides(Nt.Side.value{}, ks, Sides(Nt.Side.tree{}, ks, Nil{})), k, e)
    case Nt.Side.value{}:
      sides.keep(Nt.Side.call{}, ks, Sides(s, ks, Sides(Nt.Side.tree{}, ks, Nil{})), Nt.Home.def{s, k}, sides.in(s, ks, Sides(Nt.Side.tree{}, ks, Nil{}), k, e))
    case Nt.Side.tree{}:
      sides.keep(Nt.Side.call{}, ks, Sides(Nt.Side.value{}, ks, Sides(s, ks, Nil{})), Nt.Home.def{s, k}, sides.keep(Nt.Side.value{}, ks, Sides(s, ks, Nil{}), Nt.Home.def{s, k}, sides.in(s, ks, Nil{}, k, e)))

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
      hs
    case Con{+g, +rest}:
      less.if(Nt.Home.is_eq(g, h), g, rest, u => less(rest, h))

def home.ne(+g: Nt.Home, +h: Nt.Home, b: Bool, +eb: {Nt.Home.is_eq(h, g) == b : Bool}, e: K1.No(Nt.Home.is_eq(g, h))) -> K1.No(b):
  match b:
    case True{}:
      K1.ft(K1.No(b), (%e : {b == _ : Bool}; Equal.sym(Bool, Nt.Home.is_eq(g, h), b, (%H.home.eq(h, g, eb) : {Nt.Home.is_eq(_, h) == b : Bool}; H.home.refl(h)))))
    case False{}:
      {==}

def less.len(hs: List<&2, Nt.Home>, +h: Nt.Home, e: K1.Yes(Bp.Homes.has(hs, h))) -> {count(hs) == 1n+count(less(hs, h)) : Nat}:
  match hs:
    case Nil{}:
      Empty.absurd({count([]) == 1n+count(less([], h)) : Nat}, {(%e : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Con{+head, +tail}:
      By.bool(Nt.Home.is_eq(head, h), hit => @e2: K1.Yes(Bool.or(hit, Bp.Homes.has(tail, h))) -> {1n+count(tail) == 1n+count(less.if(hit, head, tail, u => less(tail, h))) : Nat}, e2 => {==}, e2 => (%less.len(tail, h, e2) : {1n+List.length(&2, Nt.Home, tail) == 1n+_ : Nat}; {==}))(e)

def ne.has(-x: Nt.Home, -g: Nt.Home, -r: Bool, n: K1.No(Nt.Home.is_eq(x, g)), e: K1.Yes(Bool.or(Nt.Home.is_eq(x, g), r))) -> K1.Yes(r):
  %n : K1.Yes(Bool.or(_, r))
  e

# the other homes stay
def less.has(hs: List<&2, Nt.Home>, +g: Nt.Home, +h: Nt.Home, +n: K1.No(Nt.Home.is_eq(g, h)), +e: K1.Yes(Bp.Homes.has(hs, g))) -> K1.Yes(Bp.Homes.has(less(hs, h), g)):
  match hs:
    case Nil{}:
      e
    case Con{+x, +rest}:
      By.bool.of(Nt.Home.is_eq(x, h), hit => K1.Yes(Bp.Homes.has(less.if(hit, x, rest, u => less(rest, h)), g)), eq => ne.has(x, g, Bp.Homes.has(rest, g), (%Equal.sym(Nt.Home, x, h, H.home.eq(x, h, eq)) : K1.No(Nt.Home.is_eq(_, g)); home.ne(g, h, Nt.Home.is_eq(h, g), {==}, n)), e), eq => By.bool(Nt.Home.is_eq(x, g), a2 => @e2: K1.Yes(Bool.or(a2, Bp.Homes.has(rest, g))) -> K1.Yes(Bool.or(a2, Bp.Homes.has(less(rest, h), g))), e2 => {==}, e2 => less.has(rest, g, h, n, e2))(e))

# The items
# ---------

# each item is new for the ones before it
def Once(qs: List<&2, H.Item>) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{H.Item{s, k, _}, rest}:
      K1.P2({H.Items.find(rest, Nt.Home.def{s, k}) == None{} : Maybe<&2, Bui.Seen>}, Once(rest))

# each item has its home in hs
def Each(qs: List<&2, H.Item>, -hs: List<&2, Nt.Home>) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{H.Item{s, k, _}, rest}:
      K1.P2(K1.Yes(Te.has.def(hs, s, k)), Each(rest, hs))

def none.ne(hit: Bool, -v: Bui.Seen, -m: Maybe<&2, Bui.Seen>, e: {H.Items.find.if(hit, v, u => m) == None{} : Maybe<&2, Bui.Seen>}) -> K1.P2(K1.No(hit), {m == None{} : Maybe<&2, Bui.Seen>}):
  match hit:
    case False{}:
      Tuple{{==}, e}
    case True{}:
      Empty.absurd(K1.P2(K1.No(hit), {m == None{} : Maybe<&2, Bui.Seen>}), {(%e : {\{None: Empty; \{Some: f0 => Unit; \{}}} : Maybe<&2, Bui.Seen> -> Type}(_); Unit{}) : Empty})

def each.less(qs: List<&2, H.Item>, +hs: List<&2, Nt.Home>, +h: Nt.Home, n: {H.Items.find(qs, h) == None{} : Maybe<&2, Bui.Seen>}, e: Each(qs, hs)) -> Each(qs, less(hs, h)):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, +v}, +rest}:
      (a, b) = e
      {\{Tuple: x => y => (less.has(hs, Nt.Home.def{s, k}, h, x, a), each.less(rest, hs, h, y, b)); \{}} : @n2: K1.P2(K1.No(Nt.Home.is_eq(Nt.Home.def{s, k}, h)), {H.Items.find(rest, h) == None{} : Maybe<&2, Bui.Seen>}) -> Each(Con{H.Item{s, k, v}, rest}, less(hs, h))}(none.ne(Nt.Home.is_eq(Nt.Home.def{s, k}, h), v, H.Items.find(rest, h), n))

# FACT: items with different homes of hs are no more than hs
def pigeon(qs: List<&2, H.Item>, +hs: List<&2, Nt.Home>, o: Once(qs), e: Each(qs, hs)) -> K1.Yes(Nat.is_le(List.length(&2, H.Item, qs), count(hs))):
  match qs:
    case Nil{}:
      By.nat(count(hs), n2 => K1.Yes(Nat.is_le(0n, n2)), {==}, _ => {==})
    case Con{H.Item{+s, +k, _}, +rest}:
      (n, o2) = o
      (+a, e2) = e
      %Equal.sym(Nat, count(hs), 1n+count(less(hs, Nt.Home.def{s, k})), less.len(hs, Nt.Home.def{s, k}, a)) : K1.Yes(Nat.is_le(1n+List.length(&2, H.Item, rest), _))
      pigeon(rest, less(hs, Nt.Home.def{s, k}), o2, each.less(rest, hs, Nt.Home.def{s, k}, n, e2))

# The items of a walk
# -------------------

def ok.once(qs: List<&2, H.Item>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, h: S.Items.ok(qs, ss, obj)) -> Once(qs):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{_, _, _}, +rest}:
      (_, (n, (_, (_, o)))) = h
      (n, ok.once(rest, ss, obj, o))

# each one is a side of a def of dom(x)
def ok.each(~X: Data, ~obj: X -> Nt.Home -> Maybe<&2, Ob.Obj>, ~dom: X -> Nm.Trie<Bk.Def>, ~kn: @+x: X -> @+h: Nt.Home -> K1.Yes(Bool.or(Bool.not(Maybe.is_some(&2, Ob.Obj, obj(x, h))), Bp.Home.is_known(h, dom(x)))),
  qs: List<&2, H.Item>, +x: X, -ss: List<&2, Nt.Home>, h: S.Items.ok(qs, ss, g => obj(x, g))) -> Each(qs, All(Trie.names(Bk.Def, dom(x), Nil{}))):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, +v}, +rest}:
      (e, (_, (_, (_, o)))) = h
      (all.in(s, Trie.names(Bk.Def, dom(x), Nil{}), k, names.find(Bk.Def, dom(x), Nil{}, Nm.Name.hash(k), Nm.Name.hash(k), k, Np.to.find(Bk.Def, m => K1.Yes(Maybe.is_some(&2, Bk.Def, m)), k, dom(x), S.known.by(obj(x, Nt.Home.def{s, k}), S.Seen.obj(v), Bp.Home.is_known(Nt.Home.def{s, k}, dom(x)), e, kn(x, Nt.Home.def{s, k}))))), ok.each(~X, ~obj, ~dom, ~kn, rest, x, ss, o))
