# Names: what a map gives
# =======================

import Base
import ../../Shared/shared.bend as Sd
import ./impl.bend as Nm

# Bools
# -----

def ft(-X: Type, h: {False{} == True{} : Bool}) -> X:
  Empty.absurd(X, (%h : (b => Bool.pick(Type, b, Empty, Unit))(_); Unit{} : Empty))

def and.l(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def and.r(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      ft({b == True{} : Bool}, h)

# Words
# -----

def fin.eq(-x: Bool, -y: Bool, c: Cmp, h: {Cmp.is_eq(Word.cmp.fin(x, y, c)) == True{} : Bool}) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      h
    case EQ{}:
      {==}
    case GT{}:
      h

def fin.bit(c: Cmp, x: Bool, y: Bool, h: {Cmp.is_eq(Word.cmp.fin(x, y, c)) == True{} : Bool}) -> {x == y : Bool}:
  match c:
    case LT{}:
      ft({x == y : Bool}, h)
    case EQ{}:
      match x y:
        case True{} True{}:
          {==}
        case False{} False{}:
          {==}
        case True{} False{}:
          ft({True{} == False{} : Bool}, h)
        case False{} True{}:
          ft({False{} == True{} : Bool}, h)
    case GT{}:
      ft({x == y : Bool}, h)

# words that compare equal are equal
def word.eq(n: Nat, a: Word(n), b: Word(n), +h: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b:
        case WCon{+x, +at} WCon{+y, +bt}:
          +c = Word.cmp(p, at, bt)
          %fin.bit(c, x, y, h) : {WCon{x, at} == WCon{_, bt} : Word(1n+p)}
          %word.eq(p, at, bt, fin.eq(x, y, c, h)) : {WCon{x, at} == WCon{x, _} : Word(1n+p)}
          {==}

def word.refl(n: Nat, a: Word(n)) -> {Word.cmp(n, a, a) == EQ{} : Cmp}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      match a:
        case WCon{x, +t}:
          match x:
            case True{}:
              Equal.cong(Cmp, Cmp, c => Word.cmp.fin(True{}, True{}, c), Word.cmp(p, t, t), EQ{}, word.refl(p, t))
            case False{}:
              Equal.cong(Cmp, Cmp, c => Word.cmp.fin(False{}, False{}, c), Word.cmp(p, t, t), EQ{}, word.refl(p, t))

def u32.refl(h: U32) -> {U32.is_eq(h, h) == True{} : Bool}:
  match h:
    case U32{+w}:
      Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(32n, w, w), EQ{}, word.refl(32n, w))

# Names
# -----

# names that compare equal are equal
def name.eq(a: List<&2, Word(8n)>, b: List<&2, Word(8n)>, +h: {Sd.Name.is_eq(a, b) == True{} : Bool}) -> {a == b : List<&2, Word(8n)>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{y, ys}:
      ft({Nil{} == Con{y, ys} : List<&2, Word(8n)>}, h)
    case Con{x, xs} Nil{}:
      ft({Con{x, xs} == Nil{} : List<&2, Word(8n)>}, h)
    case Con{+x, +xs} Con{+y, +ys}:
      %word.eq(8n, x, y, and.l(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xs, ys), h)) : {Con{x, xs} == Con{_, ys} : List<&2, Word(8n)>}
      %name.eq(xs, ys, and.r(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xs, ys), h)) : {Con{x, xs} == Con{x, _} : List<&2, Word(8n)>}
      {==}

def name.refl(a: List<&2, Word(8n)>) -> {Sd.Name.is_eq(a, a) == True{} : Bool}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +xs}:
      %Equal.sym(Cmp, Word.cmp(8n, x, x), EQ{}, word.refl(8n, x)) : {Bool.and(Cmp.is_eq(_), Sd.Name.is_eq(xs, xs)) == True{} : Bool}
      name.refl(xs)

# names that differ compare as different, in both orders
def name.ne.go(b: Bool, -j: List<&2, Word(8n)>, -k: List<&2, Word(8n)>, e: {Sd.Name.is_eq(j, k) == b : Bool}, f: {j == k : List<&2, Word(8n)>} -> Empty, g: @h: {b == True{} : Bool} -> {j == k : List<&2, Word(8n)>}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, f(g({==})))
    case False{}:
      {==}

def name.ne(+j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, f: {j == k : List<&2, Word(8n)>} -> Empty) -> {Sd.Name.is_eq(j, k) == False{} : Bool}:
  name.ne.go(Sd.Name.is_eq(j, k), j, k, {==}, f, h => name.eq(j, k, h))

def name.sym.go(b: Bool, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, e: {Sd.Name.is_eq(k, j) == b : Bool}, h: {Sd.Name.is_eq(j, k) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      ft({True{} == False{} : Bool}, Equal.trans(Bool, False{}, Sd.Name.is_eq(j, j), True{},
        (%name.eq(k, j, e) : {False{} == Sd.Name.is_eq(j, _) : Bool}; Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, h) : {False{} == Sd.Name.is_eq(j, j) : Bool}), name.refl(j)))
    case False{}:
      {==}

def name.sym(+j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, h: {Sd.Name.is_eq(j, k) == False{} : Bool}) -> {Sd.Name.is_eq(k, j) == False{} : Bool}:
  name.sym.go(Sd.Name.is_eq(k, j), j, k, {==}, h)

# The twin
# --------

def rest.and(b: Bool, -c: Bool) -> {Nm.Name.rest(b, u => c) == Bool.and(b, c) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# FACT: the comparison that stops early says what the other one says
def same.is(j: List<&2, Word(8n)>, k: List<&2, Word(8n)>) -> {Nm.Name.same(j, k) == Sd.Name.is_eq(j, k) : Bool}:
  match j k:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{+a, +r} Con{+b, +s}:
      %Equal.sym(Bool, Nm.Name.same(r, s), Sd.Name.is_eq(r, s), same.is(r, s)) : {Nm.Name.rest(Sd.Byte.is_eq(a, b), u => _) == Bool.and(Sd.Byte.is_eq(a, b), Sd.Name.is_eq(r, s)) : Bool}
      rest.and(Sd.Byte.is_eq(a, b), Sd.Name.is_eq(r, s))

def same.eq(+j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +h: {Nm.Name.same(j, k) == True{} : Bool}) -> {j == k : List<&2, Word(8n)>}:
  name.eq(j, k, (%same.is(j, k) : {_ == True{} : Bool}; h))

# Nodes
# -----

# a node with the name of the def has it
def has.same(+h: U32, +k: List<&2, Word(8n)>) -> {Nm.Node.has(h, k, h, k) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(h, h), True{}, u32.refl(h)) : {Nm.Same.if(_, k, k) == True{} : Bool}
  %Equal.sym(Bool, Nm.Name.same(k, k), Sd.Name.is_eq(k, k), same.is(k, k)) : {_ == True{} : Bool}
  name.refl(k)

def same.f(b: Bool, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, h: {Sd.Name.is_eq(j, k) == False{} : Bool}) -> {Nm.Same.if(b, j, k) == False{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Bool, Nm.Name.same(j, k), Sd.Name.is_eq(j, k), same.is(j, k)) : {_ == False{} : Bool}
      h
    case False{}:
      {==}

def same.t(b: Bool, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, h: {Nm.Same.if(b, j, k) == True{} : Bool}) -> {Sd.Name.is_eq(j, k) == True{} : Bool}:
  match b:
    case True{}:
      %same.is(j, k) : {_ == True{} : Bool}
      h
    case False{}:
      ft({Sd.Name.is_eq(j, k) == True{} : Bool}, h)

# The value that was set
# ----------------------

def same.node(-V: Data, has: Bool, zero: Bool, -i: U32, -l: List<&2, Word(8n)>, -u: Maybe<&2, V>, -lo: Nm.Trie<V>, -hi: Nm.Trie<V>, -b: U32, -h: U32, -k: List<&2, Word(8n)>, -v: Maybe<&2, V>,
  eh: {Nm.Node.has(i, l, h, k) == has : Bool}, ez: {Nm.Bit.is_zero(b) == zero : Bool},
  pl: {Nm.Trie.find(V, Nm.Trie.put(V, lo, U32.shr(b), h, k, v), U32.shr(b), h, k) == v : Maybe<&2, V>}, ph: {Nm.Trie.find(V, Nm.Trie.put(V, hi, U32.shr(b), h, k, v), U32.shr(b), h, k) == v : Maybe<&2, V>}) -> {Nm.Trie.find(V, Nm.Put.if(V, has, zero, x => Nm.Trie.node{i, l, v, lo, hi}, x => Nm.Trie.node{i, l, u, Nm.Trie.put(V, lo, U32.shr(b), h, k, v), hi}, x => Nm.Trie.node{i, l, u, lo, Nm.Trie.put(V, hi, U32.shr(b), h, k, v)}), b, h, k) == v : Maybe<&2, V>}:
  match has zero:
    case True{} _:
      %Equal.sym(Bool, Nm.Node.has(i, l, h, k), True{}, eh) : {Nm.Find.if(V, _, Nm.Bit.is_zero(b), v, u2 => Nm.Trie.find(V, lo, U32.shr(b), h, k), u2 => Nm.Trie.find(V, hi, U32.shr(b), h, k)) == v : Maybe<&2, V>}
      {==}
    case False{} True{}:
      %Equal.sym(Bool, Nm.Node.has(i, l, h, k), False{}, eh) : {Nm.Find.if(V, _, Nm.Bit.is_zero(b), u, u2 => Nm.Trie.find(V, Nm.Trie.put(V, lo, U32.shr(b), h, k, v), U32.shr(b), h, k), u2 => Nm.Trie.find(V, hi, U32.shr(b), h, k)) == v : Maybe<&2, V>}
      %Equal.sym(Bool, Nm.Bit.is_zero(b), True{}, ez) : {Nm.Find.if(V, False{}, _, u, u2 => Nm.Trie.find(V, Nm.Trie.put(V, lo, U32.shr(b), h, k, v), U32.shr(b), h, k), u2 => Nm.Trie.find(V, hi, U32.shr(b), h, k)) == v : Maybe<&2, V>}
      pl
    case False{} False{}:
      %Equal.sym(Bool, Nm.Node.has(i, l, h, k), False{}, eh) : {Nm.Find.if(V, _, Nm.Bit.is_zero(b), u, u2 => Nm.Trie.find(V, lo, U32.shr(b), h, k), u2 => Nm.Trie.find(V, Nm.Trie.put(V, hi, U32.shr(b), h, k, v), U32.shr(b), h, k)) == v : Maybe<&2, V>}
      %Equal.sym(Bool, Nm.Bit.is_zero(b), False{}, ez) : {Nm.Find.if(V, False{}, _, u, u2 => Nm.Trie.find(V, lo, U32.shr(b), h, k), u2 => Nm.Trie.find(V, Nm.Trie.put(V, hi, U32.shr(b), h, k, v), U32.shr(b), h, k)) == v : Maybe<&2, V>}
      ph

def find.same(-V: Data, t: Nm.Trie<V>, +b: U32, +h: U32, +k: List<&2, Word(8n)>, +v: Maybe<&2, V>) -> {Nm.Trie.find(V, Nm.Trie.put(V, t, b, h, k, v), b, h, k) == v : Maybe<&2, V>}:
  match t:
    case Nm.Trie.empty{}:
      %Equal.sym(Bool, Nm.Node.has(h, k, h, k), True{}, has.same(h, k)) : {Nm.Find.if(V, _, Nm.Bit.is_zero(b), v, u => None{}, u => None{}) == v : Maybe<&2, V>}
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

def not.k(+i: U32, +l: List<&2, Word(8n)>, +h: U32, +k: List<&2, Word(8n)>, +g: U32, +j: List<&2, Word(8n)>, eh: {Nm.Node.has(i, l, h, k) == True{} : Bool}, hj: {Sd.Name.is_eq(k, j) == False{} : Bool}) -> {Nm.Node.has(i, l, g, j) == False{} : Bool}:
  same.f(U32.is_eq(i, g), l, j,
    (%Equal.sym(List<&2, Word(8n)>, l, k, name.eq(l, k, same.t(U32.is_eq(i, h), l, k, eh))) : {Sd.Name.is_eq(_, j) == False{} : Bool}; hj : {Sd.Name.is_eq(l, j) == False{} : Bool}))

def other.node(-V: Data, has: Bool, zero: Bool, +i: U32, +l: List<&2, Word(8n)>, -u: Maybe<&2, V>, -lo: Nm.Trie<V>, -hi: Nm.Trie<V>, -b: U32, +h: U32, +k: List<&2, Word(8n)>, -v: Maybe<&2, V>, +c: U32, +g: U32, +j: List<&2, Word(8n)>,
  eh: {Nm.Node.has(i, l, h, k) == has : Bool}, hj: {Sd.Name.is_eq(k, j) == False{} : Bool},
  pl: {Nm.Trie.find(V, Nm.Trie.put(V, lo, U32.shr(b), h, k, v), U32.shr(c), g, j) == Nm.Trie.find(V, lo, U32.shr(c), g, j) : Maybe<&2, V>}, ph: {Nm.Trie.find(V, Nm.Trie.put(V, hi, U32.shr(b), h, k, v), U32.shr(c), g, j) == Nm.Trie.find(V, hi, U32.shr(c), g, j) : Maybe<&2, V>}) -> {Nm.Trie.find(V, Nm.Put.if(V, has, zero, x => Nm.Trie.node{i, l, v, lo, hi}, x => Nm.Trie.node{i, l, u, Nm.Trie.put(V, lo, U32.shr(b), h, k, v), hi}, x => Nm.Trie.node{i, l, u, lo, Nm.Trie.put(V, hi, U32.shr(b), h, k, v)}), c, g, j) == Nm.Trie.find(V, Nm.Trie.node{i, l, u, lo, hi}, c, g, j) : Maybe<&2, V>}:
  match has zero:
    case True{} _:
      %Equal.sym(Bool, Nm.Node.has(i, l, g, j), False{}, not.k(i, l, h, k, g, j, eh, hj)) :
        {Nm.Find.if(V, _, Nm.Bit.is_zero(c), v, x => Nm.Trie.find(V, lo, U32.shr(c), g, j), x => Nm.Trie.find(V, hi, U32.shr(c), g, j)) == Nm.Find.if(V, _, Nm.Bit.is_zero(c), u, x => Nm.Trie.find(V, lo, U32.shr(c), g, j), x => Nm.Trie.find(V, hi, U32.shr(c), g, j)) : Maybe<&2, V>}
      fi.skip(V, Nm.Bit.is_zero(c), v, u, Nm.Trie.find(V, lo, U32.shr(c), g, j), Nm.Trie.find(V, hi, U32.shr(c), g, j))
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

def find.other(-V: Data, t: Nm.Trie<V>, +b: U32, +c: U32, +h: U32, +k: List<&2, Word(8n)>, +v: Maybe<&2, V>, +g: U32, +j: List<&2, Word(8n)>, +hj: {Sd.Name.is_eq(k, j) == False{} : Bool}) -> {Nm.Trie.find(V, Nm.Trie.put(V, t, b, h, k, v), c, g, j) == Nm.Trie.find(V, t, c, g, j) : Maybe<&2, V>}:
  match t:
    case Nm.Trie.empty{}:
      %Equal.sym(Bool, Nm.Node.has(h, k, g, j), False{}, same.f(U32.is_eq(h, g), k, j, hj)) : {Nm.Find.if(V, _, Nm.Bit.is_zero(c), v, x => None{}, x => None{}) == None{} : Maybe<&2, V>}
      fi.none(V, Nm.Bit.is_zero(c), v)
    case Nm.Trie.node{+i, +l, +u, +lo, +hi}:
      other.node(V, Nm.Node.has(i, l, h, k), Nm.Bit.is_zero(b), i, l, u, lo, hi, b, h, k, v, c, g, j, {==}, hj,
        find.other(V, lo, U32.shr(b), U32.shr(c), h, k, v, g, j, hj), find.other(V, hi, U32.shr(b), U32.shr(c), h, k, v, g, j, hj))

# any other name has the value that it had
def get.other(-V: Data, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +v: Maybe<&2, V>, +t: Nm.Trie<V>, h: {Sd.Name.is_eq(j, k) == False{} : Bool}) -> {Nm.Trie.get(V, j, Nm.Trie.set(V, k, v, t)) == Nm.Trie.get(V, j, t) : Maybe<&2, V>}:
  to.get(V, m => {m == Nm.Trie.get(V, j, t) : Maybe<&2, V>}, j, Nm.Trie.set(V, k, v, t),
    to.get(V, m => {Nm.Trie.find(V, Nm.Trie.set(V, k, v, t), Nm.Name.hash(j), Nm.Name.hash(j), j) == m : Maybe<&2, V>}, j, t,
      find.other(V, t, Nm.Name.hash(k), Nm.Name.hash(j), Nm.Name.hash(k), k, v, Nm.Name.hash(j), j, name.sym(j, k, h))))

# the same for names that are not equal
def get.ne(-V: Data, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +v: Maybe<&2, V>, +t: Nm.Trie<V>, f: {j != k : List<&2, Word(8n)>}) -> {Nm.Trie.get(V, j, Nm.Trie.set(V, k, v, t)) == Nm.Trie.get(V, j, t) : Maybe<&2, V>}:
  get.other(V, j, k, v, t, name.ne(j, k, f))
