# SPIR-V Build: a walk ends
# =========================
#
# Each visited known home is a distinct side of a def in the book's trie, so there are at
# most 3 * size(ds) of them and Walk.go has enough rounds to finish.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/bools.bend as Boo
import ../../../../Book/impl.bend as Bk
import ../../../Names/impl.bend as Nm
import ../../../Names/proof.bend as Np
import ../../../Native/impl.bend as Nt
import ../../../Build/impl.bend as Bui
import ../../../Build/program.bend as Bp
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/kit.bend as K1
import ./terms.bend as Te

def Name() -> Data:
  List<&2, Word(8n)>

def side.eq(s: Nt.Side, t: Nt.Side, e: K1.Yes(Nt.Side.is_eq(s, t))) -> {s == t : Nt.Side}:
  match s t:
    case Nt.Side.call{} Nt.Side.call{}:
      {==}
    case Nt.Side.value{} Nt.Side.value{}:
      {==}
    case Nt.Side.tree{} Nt.Side.tree{}:
      {==}
    case Nt.Side.call{} Nt.Side.value{}:
      K1.ff({s == t : Nt.Side}, e)
    case Nt.Side.call{} Nt.Side.tree{}:
      K1.ff({s == t : Nt.Side}, e)
    case Nt.Side.value{} Nt.Side.call{}:
      K1.ff({s == t : Nt.Side}, e)
    case Nt.Side.value{} Nt.Side.tree{}:
      K1.ff({s == t : Nt.Side}, e)
    case Nt.Side.tree{} Nt.Side.call{}:
      K1.ff({s == t : Nt.Side}, e)
    case Nt.Side.tree{} Nt.Side.value{}:
      K1.ff({s == t : Nt.Side}, e)

def home.refl(h: Nt.Home) -> K1.Yes(Nt.Home.is_eq(h, h)):
  match h:
    case Nt.Home.rt{}:
      {==}
    case Nt.Home.def{+s, +k}:
      K1.and.i(Bool.and(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k)), True{}, K1.and.i(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k), {\{Nt.Side.call: {==}; \{Nt.Side.value: {==}; \{Nt.Side.tree: {==}; \{}}}} : @s2: Nt.Side -> K1.Yes(Nt.Side.is_eq(s2, s2))}(s), Np.name.refl(k)), {==})

def home.eq(g: Nt.Home, h: Nt.Home, e: K1.Yes(Nt.Home.is_eq(g, h))) -> {g == h : Nt.Home}:
  match g h:
    case Nt.Home.rt{} Nt.Home.rt{}:
      {==}
    case Nt.Home.rt{} Nt.Home.def{_, _}:
      K1.ff({g == h : Nt.Home}, e)
    case Nt.Home.def{_, _} Nt.Home.rt{}:
      K1.ff({g == h : Nt.Home}, e)
    case Nt.Home.def{+s, +k} Nt.Home.def{+t, +j}:
      +esk = K1.and.l(Bool.and(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, j)), True{}, e)
      +es = K1.and.l(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, j), esk)
      +ek = K1.and.r(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, j), esk)
      %Equal.sym(Nt.Side, s, t, side.eq(s, t, es)) : {Nt.Home.def{_, k} == h : Nt.Home}
      Equal.cong(Name(), Nt.Home, x => Nt.Home.def{t, x}, k, j, Np.name.eq(k, j, ek))

def home.ne(+g: Nt.Home, +h: Nt.Home, b: Bool, +eb: {Nt.Home.is_eq(h, g) == b : Bool}, e: K1.No(Nt.Home.is_eq(g, h))) -> K1.No(b):
  match b:
    case True{}:
      K1.ft(K1.No(b), (%e : {b == _ : Bool}; Equal.sym(Bool, Nt.Home.is_eq(g, h), b, (%home.eq(h, g, eb) : {Nt.Home.is_eq(_, h) == b : Bool}; home.refl(h)))))
    case False{}:
      {==}

# The names of a trie
# -------------------

def Trie.names(-V: Data, t: Nm.Trie<V>, r: List<&2, Name()>) -> List<&2, Name()>:
  match t:
    case Nm.Trie.empty{}:
      r
    case Nm.Trie.node{_, k, _, lo, hi}:
      Trie.names(V, lo, Trie.names(V, hi, Con{k, r}))

def names.len(-V: Data, t: Nm.Trie<V>, +r: List<&2, Name()>) -> {Sd.Names.len(Trie.names(V, t, r)) == Bui.Trie.size(V, t, Sd.Names.len(r)) : Nat}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      %names.len(V, hi, Con{k, r}) : {Sd.Names.len(Trie.names(V, lo, Trie.names(V, hi, Con{k, r}))) == Bui.Trie.size(V, lo, _) : Nat}
      names.len(V, lo, Trie.names(V, hi, Con{k, r}))

def names.keep(-V: Data, t: Nm.Trie<V>, +r: List<&2, Name()>, +k: Name(), h: K1.Yes(Sd.Names.has(r, k))) -> K1.Yes(Sd.Names.has(Trie.names(V, t, r), k)):
  match t:
    case Nm.Trie.empty{}:
      h
    case Nm.Trie.node{_, +j, _, +lo, +hi}:
      names.keep(V, lo, Trie.names(V, hi, Con{j, r}), k, names.keep(V, hi, Con{j, r}, k, Boo.or.r(Sd.Name.is_eq(j, k), Sd.Names.has(r, k), h)))

def names.find(-V: Data, t: Nm.Trie<V>, +r: List<&2, Name()>, +b: U32, +h: U32, +k: Name(),
  e: K1.Yes(Maybe.is_some(&2, V, Nm.Trie.find(V, t, b, h, k)))) -> K1.Yes(Sd.Names.has(Trie.names(V, t, r), k)):
  match t:
    case Nm.Trie.empty{}:
      K1.ff(K1.Yes(Sd.Names.has(r, k)), e)
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      -t1 = K1.Yes(Sd.Names.has(Trie.names(V, lo, Trie.names(V, hi, Con{j, r})), k))
      {\{True: _ => e2 => f2 => f2({==}); \{False: \{True: e2 => f2 => names.find(V, lo, Trie.names(V, hi, Con{j, r}), U32.shr(b), h, k, e2); \{False: e2 => f2 => names.keep(V, lo, Trie.names(V, hi, Con{j, r}), k, names.find(V, hi, Con{j, r}, U32.shr(b), h, k, e2)); \{}}}; \{}}} : @has2: Bool -> @zero2: Bool -> @e2: K1.Yes(Maybe.is_some(&2, V, Nm.Find.if(V, has2, zero2, v, u => Nm.Trie.find(V, lo, U32.shr(b), h, k), u => Nm.Trie.find(V, hi, U32.shr(b), h, k)))) -> @f2: (@h2: K1.Yes(has2) -> t1) -> t1}(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), e, a => names.keep(V, lo, Trie.names(V, hi, Con{j, r}), k, names.keep(V, hi, Con{j, r}, k, Boo.or.l(Sd.Name.is_eq(j, k), Sd.Names.has(r, k), Np.same.t(U32.is_eq(i, h), j, k, a)))))

# The homes of all defs
# ---------------------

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
      By.bool.of(Sd.Name.is_eq(j, k), hit => @e2: K1.Yes(Bool.or(hit, Sd.Names.has(rest, k))) -> K1.Yes(Bool.or(t1, t2)), eq => e2 => Boo.or.l(t1, t2, (%Np.name.eq(j, k, eq) : K1.Yes(Nt.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{s, _})); home.refl(Nt.Home.def{s, j}))), eq => e2 => Boo.or.r(t1, t2, sides.in(s, rest, r, k, e2)))(e)

def all.in(s: Nt.Side, +ks: List<&2, Name()>, +k: Name(), e: K1.Yes(Sd.Names.has(ks, k))) -> K1.Yes(Bp.Homes.has(All(ks), Nt.Home.def{s, k})):
  match s:
    case Nt.Side.call{}:
      sides.in(s, ks, Sides(Nt.Side.value{}, ks, Sides(Nt.Side.tree{}, ks, Nil{})), k, e)
    case Nt.Side.value{}:
      sides.keep(Nt.Side.call{}, ks, Sides(s, ks, Sides(Nt.Side.tree{}, ks, Nil{})), Nt.Home.def{s, k}, sides.in(s, ks, Sides(Nt.Side.tree{}, ks, Nil{}), k, e))
    case Nt.Side.tree{}:
      sides.keep(Nt.Side.call{}, ks, Sides(Nt.Side.value{}, ks, Sides(s, ks, Nil{})), Nt.Home.def{s, k}, sides.keep(Nt.Side.value{}, ks, Sides(s, ks, Nil{}), Nt.Home.def{s, k}, sides.in(s, ks, Nil{}, k, e)))

# Pigeonhole on distinct homes
# ----------------------------

def less.if(hit: Bool, g: Nt.Home, rest: List<&2, Nt.Home>, r: Unit -> List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match hit:
    case True{}:
      rest
    case False{}:
      Con{g, r(Unit{})}

def less(hs: List<&2, Nt.Home>, +h: Nt.Home) -> List<&2, Nt.Home>:
  match hs:
    case Nil{}:
      hs
    case Con{+g, +rest}:
      less.if(Nt.Home.is_eq(g, h), g, rest, u => less(rest, h))

def less.len(hs: List<&2, Nt.Home>, +h: Nt.Home, e: K1.Yes(Bp.Homes.has(hs, h))) -> {count(hs) == 1n+count(less(hs, h)) : Nat}:
  match hs:
    case Nil{}:
      K1.ff({count(hs) == 1n+count(less(hs, h)) : Nat}, e)
    case Con{+head, +tail}:
      By.bool(Nt.Home.is_eq(head, h), hit => @e2: K1.Yes(Bool.or(hit, Bp.Homes.has(tail, h))) -> {1n+count(tail) == 1n+count(less.if(hit, head, tail, u => less(tail, h))) : Nat}, e2 => {==}, e2 => (%less.len(tail, h, e2) : {1n+List.length(&2, Nt.Home, tail) == 1n+_ : Nat}; {==}))(e)

def less.has(hs: List<&2, Nt.Home>, +g: Nt.Home, +h: Nt.Home, +n: K1.No(Nt.Home.is_eq(g, h)), +e: K1.Yes(Bp.Homes.has(hs, g))) -> K1.Yes(Bp.Homes.has(less(hs, h), g)):
  match hs:
    case Nil{}:
      e
    case Con{+x, +rest}:
      By.bool.of(Nt.Home.is_eq(x, h), hit => K1.Yes(Bp.Homes.has(less.if(hit, x, rest, u => less(rest, h)), g)), eq => (%{(%Equal.sym(Nt.Home, x, h, home.eq(x, h, eq)) : K1.No(Nt.Home.is_eq(_, g)); home.ne(g, h, Nt.Home.is_eq(h, g), {==}, n)) : K1.No(Nt.Home.is_eq(x, g))} : K1.Yes(Bool.or(_, Bp.Homes.has(rest, g))); e), eq => By.bool(Nt.Home.is_eq(x, g), a2 => @e2: K1.Yes(Bool.or(a2, Bp.Homes.has(rest, g))) -> K1.Yes(Bool.or(a2, Bp.Homes.has(less(rest, h), g))), e2 => {==}, e2 => less.has(rest, g, h, n, e2))(e))

def Each(xs: List<&2, Nt.Home>, -ys: List<&2, Nt.Home>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{h, rest}:
      K1.P2(K1.Yes(Bp.Homes.has(ys, h)), Each(rest, ys))

def each.less(xs: List<&2, Nt.Home>, +ys: List<&2, Nt.Home>, +h: Nt.Home,
  +n: K1.No(Bp.Homes.has(xs, h)), e: Each(xs, ys)) -> Each(xs, less(ys, h)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+g, +rest}:
      (a, b) = e
      +ng = K1.or.l(Nt.Home.is_eq(g, h), Bp.Homes.has(rest, h), n)
      +nr = K1.or.r(Nt.Home.is_eq(g, h), Bp.Homes.has(rest, h), n)
      (less.has(ys, g, h, ng, a), each.less(rest, ys, h, nr, b))

def pigeon(xs: List<&2, Nt.Home>, +ys: List<&2, Nt.Home>,
  +once: K1.Yes(Bp.Homes.are_once(xs)), e: Each(xs, ys)) -> K1.Yes(Nat.is_le(count(xs), count(ys))):
  match xs:
    case Nil{}:
      By.nat(count(ys), n => K1.Yes(Nat.is_le(0n, n)), {==}, _ => {==})
    case Con{+h, +rest}:
      (+a, e2) = e
      +nh = K1.not_has(Bp.Homes.has(rest, h), K1.and.l(Bool.not(Bp.Homes.has(rest, h)), Bp.Homes.are_once(rest), once))
      +or2 = K1.and.r(Bool.not(Bp.Homes.has(rest, h)), Bp.Homes.are_once(rest), once)
      %Equal.sym(Nat, count(ys), 1n+count(less(ys, h)), less.len(ys, h, a)) : K1.Yes(Nat.is_le(1n+count(rest), _))
      pigeon(rest, less(ys, h), or2, each.less(rest, ys, h, nh, e2))

# Bound on distinct known homes
# -----------------------------

def AllKnown(hs: List<&2, Nt.Home>, +t: Nm.Trie<Bk.Def>) -> Data:
  match hs:
    case Nil{}:
      Unit
    case Con{h, rest}:
      K1.P2(K1.Yes(Bp.Home.is_known(h, t)), AllKnown(rest, t))

def known.each(hs: List<&2, Nt.Home>, +t: Nm.Trie<Bk.Def>, hk: AllKnown(hs, t)) -> Each(hs, All(Trie.names(Bk.Def, t, Nil{}))):
  match hs:
    case Nil{}:
      Unit{}
    case Con{+h, +rest}:
      (a, b) = hk
      +t1 = Trie.names(Bk.Def, t, Nil{})
      ({\{Nt.Home.rt: hk2 => K1.ff(K1.Yes(Bp.Homes.has(All(t1), Nt.Home.rt{})), hk2); \{Nt.Home.def: s => +k => hk2 => all.in(s, t1, k, names.find(Bk.Def, t, Nil{}, Nm.Name.hash(k), Nm.Name.hash(k), k, Np.to.find(Bk.Def, m => K1.Yes(Maybe.is_some(&2, Bk.Def, m)), k, t, hk2))); \{}}} : @h2: Nt.Home -> @hk2: K1.Yes(Bp.Home.is_known(h2, t)) -> K1.Yes(Bp.Homes.has(All(t1), h2))}(h, a), known.each(rest, t, b))
