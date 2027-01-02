# Names: what a map gives
# =======================

import Base
import ../../Shared/shared.bend as Sd
import ./impl.bend as Nm
import ../../Shared/proofs/split.bend as By
import ../../Shared/proofs/kit.bend as K
import ../../Shared/proofs/word.bend as W
import ../../Shared/proofs/numop.bend as Q

# Bools
# -----

def fin.bit(c: Cmp, x: Bool, y: Bool, h: K.Yes(Cmp.is_eq(Word.cmp.fin(x, y, c)))) -> {x == y : Bool}:
  match c:
    case LT{}:
      K.ff({x == y : Bool}, h)
    case EQ{}:
      match x y:
        case True{} True{}:
          {==}
        case False{} False{}:
          {==}
        case True{} False{}:
          K.ff({x == y : Bool}, h)
        case False{} True{}:
          K.ff({x == y : Bool}, h)
    case GT{}:
      K.ff({x == y : Bool}, h)

# words that compare equal are equal
def word.eq(n: Nat, a: Word(n), b: Word(n), +h: K.Yes(Cmp.is_eq(Word.cmp(n, a, b)))) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b:
        case WCon{+x, +at} WCon{+y, +bt}:
          +c = Word.cmp(p, at, bt)
          %fin.bit(c, x, y, h) : {a == WCon{_, bt} : Word(1n+p)}
          %word.eq(p, at, bt, By.cmp(c, c2 => @h2: K.Yes(Cmp.is_eq(Word.cmp.fin(x, y, c2))) -> K.Yes(Cmp.is_eq(c2)), h2 => h2, h2 => {==}, h2 => h2)(h)) : {a == WCon{x, _} : Word(1n+p)}
          {==}

# Names
# -----

# names that compare equal are equal
def name.eq(a: List<&2, Word(8n)>, b: List<&2, Word(8n)>, +h: K.Yes(Sd.Name.is_eq(a, b))) -> {a == b : List<&2, Word(8n)>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K.ff({a == b : List<&2, Word(8n)>}, h)
    case Con{_, _} Nil{}:
      K.ff({a == b : List<&2, Word(8n)>}, h)
    case Con{+x, +xs} Con{+y, +ys}:
      %word.eq(8n, x, y, K.and.l(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xs, ys), h)) : {a == Con{_, ys} : List<&2, Word(8n)>}
      %name.eq(xs, ys, K.and.r(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xs, ys), h)) : {a == Con{x, _} : List<&2, Word(8n)>}
      {==}

def name.refl(a: List<&2, Word(8n)>) -> K.Yes(Sd.Name.is_eq(a, a)):
  match a:
    case Nil{}:
      {==}
    case Con{+x, +xs}:
      %Equal.sym(Cmp, Word.cmp(8n, x, x), EQ{}, W.cmp.same(8n, x)) : K.Yes(Bool.and(Cmp.is_eq(_), Sd.Name.is_eq(xs, xs)))
      name.refl(xs)

def name.ne(+j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, f: {j == k : List<&2, Word(8n)>} -> Empty) -> K.No(Sd.Name.is_eq(j, k)):
  By.bool.of(Sd.Name.is_eq(j, k), b => @g: (@h: K.Yes(b) -> {j == k : List<&2, Word(8n)>}) -> K.No(b), e => g => Empty.absurd(K.No(True{}), f(g({==}))), e => g => {==})(h => name.eq(j, k, h))

def name.sym(+j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, h: K.No(Sd.Name.is_eq(j, k))) -> K.No(Sd.Name.is_eq(k, j)):
  By.bool.of(Sd.Name.is_eq(k, j), b => K.No(b), e => K.ff(K.No(True{}), (%name.refl(j) : {False{} == _ : Bool}; (%name.eq(k, j, e) : {False{} == Sd.Name.is_eq(j, _) : Bool}; Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, h) : {False{} == Sd.Name.is_eq(j, j) : Bool}))), e => {==})

# FACT: the comparison that stops early says what the other one says
def same.is(j: List<&2, Word(8n)>, k: List<&2, Word(8n)>) -> {Nm.Name.same(j, k) == Sd.Name.is_eq(j, k) : Bool}:
  match j k:
    case _ Nil{}:
      {==}
    case Nil{} Con{_, _}:
      {==}
    case Con{+a, +r} Con{+b, +s}:
      -t1 = Sd.Name.is_eq(r, s)
      %Equal.sym(Bool, Nm.Name.same(r, s), t1, same.is(r, s)) : {Sd.Bool.then(Sd.Byte.is_eq(a, b), u => _) == Bool.and(Sd.Byte.is_eq(a, b), t1) : Bool}
      By.bool(Sd.Byte.is_eq(a, b), b2 => {Sd.Bool.then(b2, u2 => t1) == Bool.and(b2, t1) : Bool}, {==}, {==})

def same.eq(+j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +h: K.Yes(Nm.Name.same(j, k))) -> {j == k : List<&2, Word(8n)>}:
  name.eq(j, k, (%same.is(j, k) : K.Yes(_); h))
# Nodes
# -----


def same.f(b: Bool, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, h: K.No(Sd.Name.is_eq(j, k))) -> K.No(Nm.Same.if(b, j, k)):
  match b:
    case True{}:
      %Equal.sym(Bool, Nm.Name.same(j, k), Sd.Name.is_eq(j, k), same.is(j, k)) : K.No(_)
      h
    case False{}:
      {==}

def same.t(b: Bool, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, h: K.Yes(Nm.Same.if(b, j, k))) -> K.Yes(Sd.Name.is_eq(j, k)):
  match b:
    case True{}:
      %same.is(j, k) : {_ == b : Bool}
      h
    case False{}:
      K.ff(K.Yes(Sd.Name.is_eq(j, k)), h)

# The value that was set
# ----------------------

def same.node(-V: Data, has: Bool, zero: Bool, -i: U32, -l: List<&2, Word(8n)>, -u: Maybe<&2, V>, -lo: Nm.Trie<V>, -hi: Nm.Trie<V>, -b: U32, -h: U32, -k: List<&2, Word(8n)>, -v: Maybe<&2, V>,
  eh: {Nm.Node.has(i, l, h, k) == has : Bool}, ez: {Nm.Bit.is_zero(b) == zero : Bool},
  pl: {Nm.Trie.find(V, Nm.Trie.put(V, lo, U32.shr(b), h, k, v), U32.shr(b), h, k) == v : Maybe<&2, V>}, ph: {Nm.Trie.find(V, Nm.Trie.put(V, hi, U32.shr(b), h, k, v), U32.shr(b), h, k) == v : Maybe<&2, V>}) -> {Nm.Trie.find(V, Nm.Put.if(V, has, zero, x => Nm.Trie.node{i, l, v, lo, hi}, x => Nm.Trie.node{i, l, u, Nm.Trie.put(V, lo, U32.shr(b), h, k, v), hi}, x => Nm.Trie.node{i, l, u, lo, Nm.Trie.put(V, hi, U32.shr(b), h, k, v)}), b, h, k) == v : Maybe<&2, V>}:
  match has zero:
    case True{} _:
      %Equal.sym(Bool, Nm.Node.has(i, l, h, k), has, eh) : {Nm.Find.if(V, _, Nm.Bit.is_zero(b), v, u2 => Nm.Trie.find(V, lo, U32.shr(b), h, k), u2 => Nm.Trie.find(V, hi, U32.shr(b), h, k)) == v : Maybe<&2, V>}
      {==}
    case False{} True{}:
      -t1 = Nm.Trie.find(V, Nm.Trie.put(V, lo, U32.shr(b), h, k, v), U32.shr(b), h, k)
      %Equal.sym(Bool, Nm.Node.has(i, l, h, k), has, eh) : {Nm.Find.if(V, _, Nm.Bit.is_zero(b), u, u2 => t1, u2 => Nm.Trie.find(V, hi, U32.shr(b), h, k)) == v : Maybe<&2, V>}
      %Equal.sym(Bool, Nm.Bit.is_zero(b), zero, ez) : {Nm.Find.if(V, has, _, u, u2 => t1, u2 => Nm.Trie.find(V, hi, U32.shr(b), h, k)) == v : Maybe<&2, V>}
      pl
    case False{} False{}:
      -t2 = Nm.Trie.find(V, Nm.Trie.put(V, hi, U32.shr(b), h, k, v), U32.shr(b), h, k)
      %Equal.sym(Bool, Nm.Node.has(i, l, h, k), has, eh) : {Nm.Find.if(V, _, Nm.Bit.is_zero(b), u, u2 => Nm.Trie.find(V, lo, U32.shr(b), h, k), u2 => t2) == v : Maybe<&2, V>}
      %Equal.sym(Bool, Nm.Bit.is_zero(b), has, ez) : {Nm.Find.if(V, has, _, u, u2 => Nm.Trie.find(V, lo, U32.shr(b), h, k), u2 => t2) == v : Maybe<&2, V>}
      ph

def find.same(-V: Data, t: Nm.Trie<V>, +b: U32, +h: U32, +k: List<&2, Word(8n)>, +v: Maybe<&2, V>) -> {Nm.Trie.find(V, Nm.Trie.put(V, t, b, h, k, v), b, h, k) == v : Maybe<&2, V>}:
  match t:
    case Nm.Trie.empty{}:
      %Equal.sym(Bool, Nm.Node.has(h, k, h, k), True{}, (%Equal.sym(Bool, U32.is_eq(h, h), True{}, Q.eq.same(h)) : K.Yes(Nm.Same.if(_, k, k)); %Equal.sym(Bool, Nm.Name.same(k, k), Sd.Name.is_eq(k, k), same.is(k, k)) : K.Yes(_); name.refl(k))) : {Nm.Find.if(V, _, Nm.Bit.is_zero(b), v, u => None{}, u => None{}) == v : Maybe<&2, V>}
      {==}
    case Nm.Trie.node{+i, +l, +u, +lo, +hi}:
      same.node(V, Nm.Node.has(i, l, h, k), Nm.Bit.is_zero(b), i, l, u, lo, hi, b, h, k, v, {==}, {==}, find.same(V, lo, U32.shr(b), h, k, v), find.same(V, hi, U32.shr(b), h, k, v))

# what one gets of a name is what one finds by its hash
def get.find(-V: Data, +k: List<&2, Word(8n)>, t: Nm.Trie<V>) -> {Nm.Trie.get(V, k, t) == Nm.Trie.find(V, t, Nm.Name.hash(k), Nm.Name.hash(k), k) : Maybe<&2, V>}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{_, _, _, _, _}:
      {==}

# so what holds of the one holds of the other
def to.get(-V: Data, -P: Maybe<&2, V> -> Type, +k: List<&2, Word(8n)>, +t: Nm.Trie<V>, x: P(Nm.Trie.find(V, t, Nm.Name.hash(k), Nm.Name.hash(k), k))) -> P(Nm.Trie.get(V, k, t)):
  %Equal.sym(Maybe<&2, V>, Nm.Trie.get(V, k, t), Nm.Trie.find(V, t, Nm.Name.hash(k), Nm.Name.hash(k), k), get.find(V, k, t)) : P(_)
  x

def to.find(-V: Data, -P: Maybe<&2, V> -> Type, +k: List<&2, Word(8n)>, +t: Nm.Trie<V>, x: P(Nm.Trie.get(V, k, t))) -> P(Nm.Trie.find(V, t, Nm.Name.hash(k), Nm.Name.hash(k), k)):
  %get.find(V, k, t) : P(_)
  x

# the name k has the value v in the map with it
def get.same(-V: Data, +k: List<&2, Word(8n)>, +v: Maybe<&2, V>, +t: Nm.Trie<V>) -> {Nm.Trie.get(V, k, Nm.Trie.set(V, k, v, t)) == v : Maybe<&2, V>}:
  to.get(V, m => {m == v : Maybe<&2, V>}, k, Nm.Trie.set(V, k, v, t), find.same(V, t, Nm.Name.hash(k), Nm.Name.hash(k), k, v))

# The other values
# ----------------

def fi.lo(-V: Data, has: Bool, zero: Bool, -u: Maybe<&2, V>, -a: Maybe<&2, V>, -b: Maybe<&2, V>, -c: Maybe<&2, V>, e: {a == b : Maybe<&2, V>}) -> {Nm.Find.if(V, has, zero, u, x => a, x => c) == Nm.Find.if(V, has, zero, u, x => b, x => c) : Maybe<&2, V>}:
  match has zero:
    case True{} _:
      {==}
    case False{} True{}:
      e
    case False{} False{}:
      {==}

def fi.hi(-V: Data, has: Bool, zero: Bool, -u: Maybe<&2, V>, -a: Maybe<&2, V>, -b: Maybe<&2, V>, -c: Maybe<&2, V>, e: {a == b : Maybe<&2, V>}) -> {Nm.Find.if(V, has, zero, u, x => c, x => a) == Nm.Find.if(V, has, zero, u, x => c, x => b) : Maybe<&2, V>}:
  match has zero:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      e

def fi.skip(-V: Data, zero: Bool, -u: Maybe<&2, V>, -v: Maybe<&2, V>, -a: Maybe<&2, V>, -b: Maybe<&2, V>) -> {Nm.Find.if(V, False{}, zero, u, x => a, x => b) == Nm.Find.if(V, False{}, zero, v, x => a, x => b) : Maybe<&2, V>}:
  match zero:
    case True{}:
      {==}
    case False{}:
      {==}

def other.node(-V: Data, has: Bool, zero: Bool, +i: U32, +l: List<&2, Word(8n)>, -u: Maybe<&2, V>, -lo: Nm.Trie<V>, -hi: Nm.Trie<V>, -b: U32, +h: U32, +k: List<&2, Word(8n)>, -v: Maybe<&2, V>, +c: U32, +g: U32, +j: List<&2, Word(8n)>,
  eh: {Nm.Node.has(i, l, h, k) == has : Bool}, hj: K.No(Sd.Name.is_eq(k, j)),
  pl: {Nm.Trie.find(V, Nm.Trie.put(V, lo, U32.shr(b), h, k, v), U32.shr(c), g, j) == Nm.Trie.find(V, lo, U32.shr(c), g, j) : Maybe<&2, V>}, ph: {Nm.Trie.find(V, Nm.Trie.put(V, hi, U32.shr(b), h, k, v), U32.shr(c), g, j) == Nm.Trie.find(V, hi, U32.shr(c), g, j) : Maybe<&2, V>}) -> {Nm.Trie.find(V, Nm.Put.if(V, has, zero, x => Nm.Trie.node{i, l, v, lo, hi}, x => Nm.Trie.node{i, l, u, Nm.Trie.put(V, lo, U32.shr(b), h, k, v), hi}, x => Nm.Trie.node{i, l, u, lo, Nm.Trie.put(V, hi, U32.shr(b), h, k, v)}), c, g, j) == Nm.Trie.find(V, Nm.Trie.node{i, l, u, lo, hi}, c, g, j) : Maybe<&2, V>}:
  match has zero:
    case True{} _:
      -t2 = Nm.Trie.find(V, hi, U32.shr(c), g, j)
      -t1 = Nm.Trie.find(V, lo, U32.shr(c), g, j)
      %Equal.sym(Bool, Nm.Node.has(i, l, g, j), False{}, same.f(U32.is_eq(i, g), l, j, (%Equal.sym(List<&2, Word(8n)>, l, k, name.eq(l, k, same.t(U32.is_eq(i, h), l, k, eh))) : K.No(Sd.Name.is_eq(_, j)); hj : K.No(Sd.Name.is_eq(l, j))))) :
        {Nm.Find.if(V, _, Nm.Bit.is_zero(c), v, x => t1, x => t2) == Nm.Find.if(V, _, Nm.Bit.is_zero(c), u, x => t1, x => t2) : Maybe<&2, V>}
      fi.skip(V, Nm.Bit.is_zero(c), v, u, t1, t2)
    case False{} True{}:
      fi.lo(V, Nm.Node.has(i, l, g, j), Nm.Bit.is_zero(c), u, Nm.Trie.find(V, Nm.Trie.put(V, lo, U32.shr(b), h, k, v), U32.shr(c), g, j), Nm.Trie.find(V, lo, U32.shr(c), g, j), Nm.Trie.find(V, hi, U32.shr(c), g, j), pl)
    case False{} False{}:
      fi.hi(V, Nm.Node.has(i, l, g, j), Nm.Bit.is_zero(c), u, Nm.Trie.find(V, Nm.Trie.put(V, hi, U32.shr(b), h, k, v), U32.shr(c), g, j), Nm.Trie.find(V, hi, U32.shr(c), g, j), Nm.Trie.find(V, lo, U32.shr(c), g, j), ph)

def fi.none(-V: Data, zero: Bool, -v: Maybe<&2, V>) -> {Nm.Find.if(V, False{}, zero, v, x => None{}, x => None{}) == None{} : Maybe<&2, V>}:
  match zero:
    case True{}:
      {==}
    case False{}:
      {==}

def find.other(-V: Data, t: Nm.Trie<V>, +b: U32, +c: U32, +h: U32, +k: List<&2, Word(8n)>, +v: Maybe<&2, V>, +g: U32, +j: List<&2, Word(8n)>, +hj: K.No(Sd.Name.is_eq(k, j))) -> {Nm.Trie.find(V, Nm.Trie.put(V, t, b, h, k, v), c, g, j) == Nm.Trie.find(V, t, c, g, j) : Maybe<&2, V>}:
  match t:
    case Nm.Trie.empty{}:
      %Equal.sym(Bool, Nm.Node.has(h, k, g, j), False{}, same.f(U32.is_eq(h, g), k, j, hj)) : {Nm.Find.if(V, _, Nm.Bit.is_zero(c), v, x => None{}, x => None{}) == None{} : Maybe<&2, V>}
      fi.none(V, Nm.Bit.is_zero(c), v)
    case Nm.Trie.node{+i, +l, +u, +lo, +hi}:
      other.node(V, Nm.Node.has(i, l, h, k), Nm.Bit.is_zero(b), i, l, u, lo, hi, b, h, k, v, c, g, j, {==}, hj,
        find.other(V, lo, U32.shr(b), U32.shr(c), h, k, v, g, j, hj), find.other(V, hi, U32.shr(b), U32.shr(c), h, k, v, g, j, hj))

# any other name has the value that it had
def get.other(-V: Data, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +v: Maybe<&2, V>, +t: Nm.Trie<V>, h: K.No(Sd.Name.is_eq(j, k))) -> {Nm.Trie.get(V, j, Nm.Trie.set(V, k, v, t)) == Nm.Trie.get(V, j, t) : Maybe<&2, V>}:
  +t1 = Nm.Name.hash(j)
  to.get(V, m => {m == Nm.Trie.get(V, j, t) : Maybe<&2, V>}, j, Nm.Trie.set(V, k, v, t),
    to.get(V, m => {Nm.Trie.find(V, Nm.Trie.set(V, k, v, t), t1, t1, j) == m : Maybe<&2, V>}, j, t,
      find.other(V, t, Nm.Name.hash(k), t1, Nm.Name.hash(k), k, v, t1, j, name.sym(j, k, h))))
def ft(-X: Type, h: {False{} == True{} : Bool}) -> X:
  Empty.absurd(X, (%h : (b => Bool.pick(Type, b, Empty, Unit))(_); Unit{} : Empty))

def and.r(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      ft({b == True{} : Bool}, h)

def and.l(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h
