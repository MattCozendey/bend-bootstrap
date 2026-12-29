# SPIR-V Build: a walk ends
# =========================
#
# Each visited known home is a distinct side of a def in the book's trie, so there are at
# most 3 * size(ds) of them and Walk.go has enough rounds to finish.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/bools.bend as Boo
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Build/impl.bend as Bui
import ../../../../Compiler/Build/program.bend as Bp
import ../../../../Compiler/Build/proofs/kit.bend as K

def Name() -> Data:
  List<&2, Word(8n)>

# Home equality
# -------------

def side.refl(s: Nt.Side) -> Boo.True(Nt.Side.is_eq(s, s)):
  match s:
    case Nt.Side.call{}:
      {==}
    case Nt.Side.value{}:
      {==}
    case Nt.Side.tree{}:
      {==}

def side.eq(s: Nt.Side, t: Nt.Side, e: Boo.True(Nt.Side.is_eq(s, t))) -> {s == t : Nt.Side}:
  match s t:
    case Nt.Side.call{} Nt.Side.call{}:
      {==}
    case Nt.Side.value{} Nt.Side.value{}:
      {==}
    case Nt.Side.tree{} Nt.Side.tree{}:
      {==}
    case Nt.Side.call{} Nt.Side.value{}:
      K.ff({Nt.Side.call{} == Nt.Side.value{} : Nt.Side}, e)
    case Nt.Side.call{} Nt.Side.tree{}:
      K.ff({Nt.Side.call{} == Nt.Side.tree{} : Nt.Side}, e)
    case Nt.Side.value{} Nt.Side.call{}:
      K.ff({Nt.Side.value{} == Nt.Side.call{} : Nt.Side}, e)
    case Nt.Side.value{} Nt.Side.tree{}:
      K.ff({Nt.Side.value{} == Nt.Side.tree{} : Nt.Side}, e)
    case Nt.Side.tree{} Nt.Side.call{}:
      K.ff({Nt.Side.tree{} == Nt.Side.call{} : Nt.Side}, e)
    case Nt.Side.tree{} Nt.Side.value{}:
      K.ff({Nt.Side.tree{} == Nt.Side.value{} : Nt.Side}, e)

def home.refl(h: Nt.Home) -> Boo.True(Nt.Home.is_eq(h, h)):
  match h:
    case Nt.Home.rt{}:
      {==}
    case Nt.Home.def{+s, +k}:
      Boo.and.i(Bool.and(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k)), True{},
        Boo.and.i(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k), side.refl(s), Np.name.refl(k)), {==})

def home.eq(g: Nt.Home, h: Nt.Home, e: Boo.True(Nt.Home.is_eq(g, h))) -> {g == h : Nt.Home}:
  match g h:
    case Nt.Home.rt{} Nt.Home.rt{}:
      {==}
    case Nt.Home.rt{} Nt.Home.def{_, _}:
      K.ff({Nt.Home.rt{} == h : Nt.Home}, e)
    case Nt.Home.def{_, _} Nt.Home.rt{}:
      K.ff({g == Nt.Home.rt{} : Nt.Home}, e)
    case Nt.Home.def{+s, +k} Nt.Home.def{+t, +j}:
      +esk = K.and.l(Bool.and(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, j)), True{}, e)
      +es = K.and.l(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, j), esk)
      +ek = K.and.r(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, j), esk)
      %Equal.sym(Nt.Side, s, t, side.eq(s, t, es)) : {Nt.Home.def{_, k} == Nt.Home.def{t, j} : Nt.Home}
      Equal.cong(Name(), Nt.Home, x => Nt.Home.def{t, x}, k, j, Np.name.eq(k, j, ek))

def home.ne(+g: Nt.Home, +h: Nt.Home, b: Bool, +eb: {Nt.Home.is_eq(h, g) == b : Bool}, e: {Nt.Home.is_eq(g, h) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Nt.Home.is_eq(g, h), False{},
        Equal.sym(Bool, Nt.Home.is_eq(g, h), True{}, (%home.eq(h, g, eb) : {Nt.Home.is_eq(_, h) == True{} : Bool}; home.refl(h))), e))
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

def len(ks: List<&2, Name()>) -> Nat:
  List.length(&2, Name(), ks)

def names.len(-V: Data, t: Nm.Trie<V>, +r: List<&2, Name()>) -> {len(Trie.names(V, t, r)) == Bui.Trie.size(V, t, len(r)) : Nat}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      %names.len(V, hi, Con{k, r}) : {len(Trie.names(V, lo, Trie.names(V, hi, Con{k, r}))) == Bui.Trie.size(V, lo, _) : Nat}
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

def find.if(-V: Data, has: Bool, zero: Bool, -v: Maybe<&2, V>, -a: Maybe<&2, V>, -b: Maybe<&2, V>, -G: Type,
  e: Boo.True(Maybe.is_some(&2, V, Nm.Find.if(V, has, zero, v, u => a, u => b))),
  f: @h: Boo.True(has) -> G, g: @h: Boo.True(Maybe.is_some(&2, V, a)) -> G, k: @h: Boo.True(Maybe.is_some(&2, V, b)) -> G) -> G:
  match has zero:
    case True{} _:
      f({==})
    case False{} True{}:
      g(e)
    case False{} False{}:
      k(e)

def names.find(-V: Data, t: Nm.Trie<V>, +r: List<&2, Name()>, +b: U32, +h: U32, +k: Name(),
  e: Boo.True(Maybe.is_some(&2, V, Nm.Trie.find(V, t, b, h, k)))) -> Boo.True(Names.has(Trie.names(V, t, r), k)):
  match t:
    case Nm.Trie.empty{}:
      K.ff(Boo.True(Names.has(r, k)), e)
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      find.if(V, Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), v, Nm.Trie.find(V, lo, U32.shr(b), h, k), Nm.Trie.find(V, hi, U32.shr(b), h, k),
        Boo.True(Names.has(Trie.names(V, lo, Trie.names(V, hi, Con{j, r})), k)), e,
        a => names.keep(V, lo, Trie.names(V, hi, Con{j, r}), k, names.keep(V, hi, Con{j, r}, k, Boo.or.l(Sd.Name.is_eq(j, k), Names.has(r, k), Np.same.t(U32.is_eq(i, h), j, k, a)))),
        a => names.find(V, lo, Trie.names(V, hi, Con{j, r}), U32.shr(b), h, k, a),
        a => names.keep(V, lo, Trie.names(V, hi, Con{j, r}), k, names.find(V, hi, Con{j, r}, U32.shr(b), h, k, a)))

def names.get(-V: Data, +t: Nm.Trie<V>, +k: Name(), e: Boo.True(Maybe.is_some(&2, V, Nm.Trie.get(V, k, t)))) -> Boo.True(Names.has(Trie.names(V, t, Nil{}), k)):
  names.find(V, t, Nil{}, Nm.Name.hash(k), Nm.Name.hash(k), k, Np.to.find(V, m => Boo.True(Maybe.is_some(&2, V, m)), k, t, e))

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

def sides.if(hit: Bool, +s: Nt.Side, +j: Name(), +k: Name(), -r: Bool, -n: Bool, eq: {Sd.Name.is_eq(j, k) == hit : Bool},
  e: Boo.True(Bool.or(hit, n)), f: @x: Boo.True(n) -> Boo.True(r)) -> Boo.True(Bool.or(Nt.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{s, k}), r)):
  match hit:
    case True{}:
      Boo.or.l(Nt.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{s, k}), r, (%Np.name.eq(j, k, eq) : Boo.True(Nt.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{s, _})); home.refl(Nt.Home.def{s, j})))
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
      Nil{}
    case Con{+g, +rest}:
      less.if(Nt.Home.is_eq(g, h), g, rest, u => less(rest, h))

def len.if(hit: Bool, -g: Nt.Home, -h: Nt.Home, -rest: List<&2, Nt.Home>, e: Boo.True(Bool.or(hit, Bp.Homes.has(rest, h))),
  f: @x: Boo.True(Bp.Homes.has(rest, h)) -> {count(rest) == 1n+count(less(rest, h)) : Nat}) ->
  {1n+count(rest) == 1n+count(less.if(hit, g, rest, u => less(rest, h))) : Nat}:
  match hit:
    case False{}:
      (%f(e) : {1n+List.length(&2, Nt.Home, rest) == 1n+_ : Nat}; {==})
    case True{}:
      {==}

def less.len(hs: List<&2, Nt.Home>, +h: Nt.Home, e: Boo.True(Bp.Homes.has(hs, h))) -> {count(hs) == 1n+count(less(hs, h)) : Nat}:
  match hs:
    case Nil{}:
      K.ff({count(Nil{}) == 1n+count(less(Nil{}, h)) : Nat}, e)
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

def less.has.if(hit: Bool, +x: Nt.Home, +g: Nt.Home, +h: Nt.Home, +rest: List<&2, Nt.Home>,
  eq: {Nt.Home.is_eq(x, h) == hit : Bool}, n: {Nt.Home.is_eq(g, h) == False{} : Bool},
  e: Boo.True(Bool.or(Nt.Home.is_eq(x, g), Bp.Homes.has(rest, g))),
  f: @a: Boo.True(Bp.Homes.has(rest, g)) -> Boo.True(Bp.Homes.has(less(rest, h), g))) ->
  Boo.True(Bp.Homes.has(less.if(hit, x, rest, u => less(rest, h)), g)):
  match hit:
    case True{}:
      ne.has(x, g, Bp.Homes.has(rest, g), (%Equal.sym(Nt.Home, x, h, home.eq(x, h, eq)) : {Nt.Home.is_eq(_, g) == False{} : Bool}; home.ne(g, h, Nt.Home.is_eq(h, g), {==}, n)), e)
    case False{}:
      or.on(Nt.Home.is_eq(x, g), Bp.Homes.has(rest, g), Bp.Homes.has(less(rest, h), g), e, f)

def less.has(hs: List<&2, Nt.Home>, +g: Nt.Home, +h: Nt.Home, +n: {Nt.Home.is_eq(g, h) == False{} : Bool}, e: Boo.True(Bp.Homes.has(hs, g))) -> Boo.True(Bp.Homes.has(less(hs, h), g)):
  match hs:
    case Nil{}:
      e
    case Con{+x, +rest}:
      less.has.if(Nt.Home.is_eq(x, h), x, g, h, rest, {==}, n, e, a => less.has(rest, g, h, n, a))

def Each(xs: List<&2, Nt.Home>, -ys: List<&2, Nt.Home>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{h, rest}:
      K.P2(Boo.True(Bp.Homes.has(ys, h)), Each(rest, ys))

def not.false(b: Bool, e: Boo.True(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ff({True{} == False{} : Bool}, e)

def or.false.l(a: Bool, -b: Bool, e: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      K.ft({True{} == False{} : Bool}, e)

def or.false.r(a: Bool, -b: Bool, e: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case False{}:
      e
    case True{}:
      K.ft({b == False{} : Bool}, e)

def each.less(xs: List<&2, Nt.Home>, +ys: List<&2, Nt.Home>, +h: Nt.Home,
  +n: {Bp.Homes.has(xs, h) == False{} : Bool}, e: Each(xs, ys)) -> Each(xs, less(ys, h)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+g, +rest}:
      (a, b) = e
      +ng = or.false.l(Nt.Home.is_eq(g, h), Bp.Homes.has(rest, h), n)
      +nr = or.false.r(Nt.Home.is_eq(g, h), Bp.Homes.has(rest, h), n)
      (less.has(ys, g, h, ng, a), each.less(rest, ys, h, nr, b))

def le.zero(n: Nat) -> Boo.True(Nat.is_le(0n, n)):
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def pigeon(xs: List<&2, Nt.Home>, +ys: List<&2, Nt.Home>,
  +once: Boo.True(Bp.Homes.are_once(xs)), e: Each(xs, ys)) -> Boo.True(Nat.is_le(count(xs), count(ys))):
  match xs:
    case Nil{}:
      le.zero(count(ys))
    case Con{+h, +rest}:
      (+a, e2) = e
      +nh = not.false(Bp.Homes.has(rest, h), K.and.l(Bool.not(Bp.Homes.has(rest, h)), Bp.Homes.are_once(rest), once))
      +or2 = K.and.r(Bool.not(Bp.Homes.has(rest, h)), Bp.Homes.are_once(rest), once)
      %Equal.sym(Nat, count(ys), 1n+count(less(ys, h)), less.len(ys, h, a)) : Boo.True(Nat.is_le(1n+count(rest), _))
      pigeon(rest, less(ys, h), or2, each.less(rest, ys, h, nh, e2))

# Bound on distinct known homes
# -----------------------------

def AllKnown(hs: List<&2, Nt.Home>, +t: Nm.Trie<Bk.Def>) -> Data:
  match hs:
    case Nil{}:
      Unit
    case Con{h, rest}:
      K.P2(Boo.True(Bp.Home.is_known(h, t)), AllKnown(rest, t))

def known.in(h: Nt.Home, +t: Nm.Trie<Bk.Def>, hk: Boo.True(Bp.Home.is_known(h, t))) -> Boo.True(Bp.Homes.has(All(Trie.names(Bk.Def, t, Nil{})), h)):
  match h:
    case Nt.Home.rt{}:
      K.ff(Boo.True(Bp.Homes.has(All(Trie.names(Bk.Def, t, Nil{})), Nt.Home.rt{})), hk)
    case Nt.Home.def{+s, +k}:
      all.in(s, Trie.names(Bk.Def, t, Nil{}), k, names.get(Bk.Def, t, k, hk))

def known.each(hs: List<&2, Nt.Home>, +t: Nm.Trie<Bk.Def>, hk: AllKnown(hs, t)) -> Each(hs, All(Trie.names(Bk.Def, t, Nil{}))):
  match hs:
    case Nil{}:
      Unit{}
    case Con{+h, +rest}:
      (a, b) = hk
      (known.in(h, t, a), known.each(rest, t, b))

# FACT: distinct known homes are at most 3 * size(t)
def homes.few(+hs: List<&2, Nt.Home>, +t: Nm.Trie<Bk.Def>,
  once: Boo.True(Bp.Homes.are_once(hs)), hk: AllKnown(hs, t)) ->
  Boo.True(Nat.is_le(count(hs), Nat.mul(3n, Bui.Trie.size(Bk.Def, t, 0n)))):
  +ks = Trie.names(Bk.Def, t, Nil{})
  %names.len(Bk.Def, t, Nil{}) : Boo.True(Nat.is_le(count(hs), Nat.mul(3n, _)))
  %all.len(ks) : Boo.True(Nat.is_le(count(hs), _))
  pigeon(hs, All(ks), once, known.each(hs, t, hk))
