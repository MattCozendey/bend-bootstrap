# flat: how many names a table has
# ================================
#
# A table has each name once. So when all its names are in the list xs, it has no more of
# them than xs has entries. The proof counts the entries of xs that the table has (hits):
# a new name makes the table one larger, and it hits an entry more.

import Base
import ../../../Shared/shared.bend as Sd
import ../../shared/wasm/kit.bend as K
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Object/impl.bend as Ob
import ../../Link/proofs/labels_out.bend as Lo
import ../../Runtime/proofs/gc_lin.bend as L
import ./plain.bend as Pl

def Key() -> Data:
  List<&2, Word(8n)>

def Keys() -> Data:
  List<&2, List<&2, Word(8n)>>

def Tab() -> Data:
  Nm.Trie<Ob.Place>

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# Names in a list
# ---------------

def has(xs: Keys(), +k: Key()) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x, rest}:
      Bool.or(Sd.Name.is_eq(x, k), has(rest, k))

def In(xs: Keys(), +k: Key()) -> Data:
  {has(xs, k) == True{} : Bool}

# each name of ys is in xs
def Sub(ys: Keys(), +xs: Keys()) -> Data:
  match ys:
    case Nil{}:
      Unit
    case Con{+y, rest}:
      K.P2(In(xs, y), Sub(rest, xs))

def or.r(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def in.more(+x: Key(), +xs: Keys(), +k: Key(), h: In(xs, k)) -> In(Con{x, xs}, k):
  or.r(Sd.Name.is_eq(x, k), has(xs, k), h)

def in.first(+x: Key(), -xs: Keys()) -> In(Con{x, xs}, x):
  %Equal.sym(Bool, Sd.Name.is_eq(x, x), True{}, Np.name.refl(x)) : {Bool.or(_, has(xs, x)) == True{} : Bool}
  {==}

def sub.more(ys: Keys(), +x: Key(), +xs: Keys(), h: Sub(ys, xs)) -> Sub(ys, Con{x, xs}):
  match ys:
    case Nil{}:
      Unit{}
    case Con{+y, +rest}:
      (a, b) = h
      (in.more(x, xs, y, a), sub.more(rest, x, xs, b))

def sub.refl(xs: Keys()) -> Sub(xs, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (in.first(x, rest), sub.more(rest, x, rest, sub.refl(rest)))

# Entries that a table has
# ------------------------

def One(b: Bool) -> Nat:
  match b:
    case True{}:
      1n
    case False{}:
      0n

def there(+t: Tab(), +x: Key()) -> Bool:
  Maybe.is_some(&2, Ob.Place, Nm.Trie.get(Ob.Place, x, t))

def hits(xs: Keys(), +t: Tab()) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{+x, rest}:
      Nat.add(One(there(t, x)), hits(rest, t))

def one.most(b: Bool) -> {Nat.is_le(One(b), 1n) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def hits.most(xs: Keys(), +t: Tab()) -> {Nat.is_le(hits(xs, t), List.length(&2, Key(), xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      L.le.both(One(there(t, x)), 1n, hits(rest, t), List.length(&2, Key(), rest), one.most(there(t, x)), hits.most(rest, t))

# t with the name k: the other names stay
def With(+k: Key(), +q: Ob.Place, +t: Tab()) -> Tab():
  Nm.Trie.set(Ob.Place, k, Some{q}, t)

def it(+k: Key(), +q: Ob.Place, +t: Tab()) -> {there(With(k, q, t), k) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Ob.Place>, Nm.Trie.get(Ob.Place, k, With(k, q, t)), Some{q}, Np.get.same(Ob.Place, k, Some{q}, t)) : {Maybe.is_some(&2, Ob.Place, _) == True{} : Bool}
  {==}

def one.true(b: Bool, -c: Bool, e: {c == True{} : Bool}) -> {Nat.is_le(One(b), One(c)) == True{} : Bool}:
  %Equal.sym(Bool, c, True{}, e) : {Nat.is_le(One(b), One(_)) == True{} : Bool}
  one.most(b)

def one.up(b: Bool, +x: Key(), +k: Key(), +q: Ob.Place, +t: Tab(), e: {Sd.Name.is_eq(x, k) == b : Bool}) -> {Nat.is_le(One(there(t, x)), One(there(With(k, q, t), x))) == True{} : Bool}:
  match b:
    case True{}:
      one.true(there(t, x), there(With(k, q, t), x), (%Equal.sym(Key(), x, k, Np.name.eq(x, k, e)) : {there(With(k, q, t), _) == True{} : Bool}; it(k, q, t) : {there(With(k, q, t), x) == True{} : Bool}))
    case False{}:
      %Equal.sym(Maybe<&2, Ob.Place>, Nm.Trie.get(Ob.Place, x, With(k, q, t)), Nm.Trie.get(Ob.Place, x, t), Np.get.other(Ob.Place, x, k, Some{q}, t, e)) : {Nat.is_le(One(there(t, x)), One(Maybe.is_some(&2, Ob.Place, _))) == True{} : Bool}
      K.le.refl(One(there(t, x)))

def hits.up(xs: Keys(), +k: Key(), +q: Ob.Place, +t: Tab()) -> {Nat.is_le(hits(xs, t), hits(xs, With(k, q, t))) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      L.le.both(One(there(t, x)), One(there(With(k, q, t), x)), hits(rest, t), hits(rest, With(k, q, t)), one.up(Sd.Name.is_eq(x, k), x, k, q, t, {==}), hits.up(rest, k, q, t))

def one.new(+x: Key(), +k: Key(), +q: Ob.Place, +t: Tab(), +e: {Sd.Name.is_eq(x, k) == True{} : Bool}, no: {there(t, k) == False{} : Bool}) -> {Nat.is_le(1n+One(there(t, x)), One(there(With(k, q, t), x))) == True{} : Bool}:
  %Equal.sym(Key(), x, k, Np.name.eq(x, k, e)) : {Nat.is_le(1n+One(there(t, _)), One(there(With(k, q, t), _))) == True{} : Bool}
  %Equal.sym(Bool, there(t, k), False{}, no) : {Nat.is_le(1n+One(_), One(there(With(k, q, t), k))) == True{} : Bool}
  %Equal.sym(Bool, there(With(k, q, t), k), True{}, it(k, q, t)) : {Nat.is_le(1n, One(_)) == True{} : Bool}
  {==}

def later(+a: Nat, +a2: Nat, +b: Nat, +b2: Nat, h: {Nat.is_le(a, a2) == True{} : Bool}, g: {Nat.is_le(1n+b, b2) == True{} : Bool}) -> {Nat.is_le(1n+Nat.add(a, b), Nat.add(a2, b2)) == True{} : Bool}:
  L.lin([a, a2, b, b2], L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}, L.P{L.V{1n}, L.V{3n}}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}], (h, (g, Unit{})), {==})

def hits.if(b: Bool, +x: Key(), +rest: Keys(), +k: Key(), +q: Ob.Place, +t: Tab(), +e: {Sd.Name.is_eq(x, k) == b : Bool}, h: {Bool.or(b, has(rest, k)) == True{} : Bool}, no: {there(t, k) == False{} : Bool},
  ih: In(rest, k) -> {there(t, k) == False{} : Bool} -> {Nat.is_le(1n+hits(rest, t), hits(rest, With(k, q, t))) == True{} : Bool}) -> {Nat.is_le(1n+hits(Con{x, rest}, t), hits(Con{x, rest}, With(k, q, t))) == True{} : Bool}:
  match b:
    case True{}:
      L.le.both(1n+One(there(t, x)), One(there(With(k, q, t), x)), hits(rest, t), hits(rest, With(k, q, t)), one.new(x, k, q, t, e, no), hits.up(rest, k, q, t))
    case False{}:
      later(One(there(t, x)), One(there(With(k, q, t), x)), hits(rest, t), hits(rest, With(k, q, t)), one.up(False{}, x, k, q, t, e), ih(h, no))

# a new name of xs hits an entry more
def hits.new(xs: Keys(), +k: Key(), +q: Ob.Place, +t: Tab(), h: In(xs, k), no: {there(t, k) == False{} : Bool}) -> {Nat.is_le(1n+hits(xs, t), hits(xs, With(k, q, t))) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.ff({Nat.is_le(1n+hits(Nil{}, t), hits(Nil{}, With(k, q, t))) == True{} : Bool}, h)
    case Con{+x, +rest}:
      hits.if(Sd.Name.is_eq(x, k), x, rest, k, q, t, {==}, h, no, i => n => hits.new(rest, k, q, t, i, n))

# Tables
# ------

def size.if(-most: Nat, here: Bool, zero: Bool, -a: Unit -> Tab(), -b: Unit -> Tab(), -c: Unit -> Tab(), x: {Nat.is_le(Pl.Table.size(a(Unit{})), most) == True{} : Bool}, y: {Nat.is_le(Pl.Table.size(b(Unit{})), most) == True{} : Bool}, z: {Nat.is_le(Pl.Table.size(c(Unit{})), most) == True{} : Bool}) ->
  {Nat.is_le(Pl.Table.size(Nm.Put.if(Ob.Place, here, zero, a, b, c)), most) == True{} : Bool}:
  match here zero:
    case True{} _:
      x
    case False{} True{}:
      y
    case False{} False{}:
      z

def size.lo(+a: Nat, +a2: Nat, +b: Nat, h: {Nat.is_le(a2, 1n+a) == True{} : Bool}) -> {Nat.is_le(1n+Nat.add(a2, b), 2n+Nat.add(a, b)) == True{} : Bool}:
  L.lin([a, a2, b], L.P{L.C{1n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.C{2n}, L.P{L.V{0n}, L.V{2n}}}, [L.F{L.V{1n}, L.P{L.C{1n}, L.V{0n}}}], (h, Unit{}), {==})

def size.hi(+a: Nat, +b: Nat, +b2: Nat, h: {Nat.is_le(b2, 1n+b) == True{} : Bool}) -> {Nat.is_le(1n+Nat.add(a, b2), 2n+Nat.add(a, b)) == True{} : Bool}:
  L.lin([a, b, b2], L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}, L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, [L.F{L.V{2n}, L.P{L.C{1n}, L.V{1n}}}], (h, Unit{}), {==})

def size.put(t: Tab(), +b: U32, +h: U32, +k: Key(), +v: Maybe<&2, Ob.Place>) -> {Nat.is_le(Pl.Table.size(Nm.Trie.put(Ob.Place, t, b, h, k, v)), 1n+Pl.Table.size(t)) == True{} : Bool}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{+i, +j, +u, +lo, +hi}:
      +a = Pl.Table.size(lo)
      +c = Pl.Table.size(hi)
      size.if(2n+Nat.add(a, c), Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), x => Nm.Trie.node{i, j, v, lo, hi}, x => Nm.Trie.node{i, j, u, Nm.Trie.put(Ob.Place, lo, U32.shr(b), h, k, v), hi},
        x => Nm.Trie.node{i, j, u, lo, Nm.Trie.put(Ob.Place, hi, U32.shr(b), h, k, v)}, K.le.succ(1n+Nat.add(a, c), 1n+Nat.add(a, c), K.le.refl(1n+Nat.add(a, c))),
        size.lo(a, Pl.Table.size(Nm.Trie.put(Ob.Place, lo, U32.shr(b), h, k, v)), c, size.put(lo, U32.shr(b), h, k, v)), size.hi(a, c, Pl.Table.size(Nm.Trie.put(Ob.Place, hi, U32.shr(b), h, k, v)), size.put(hi, U32.shr(b), h, k, v)))

# t has no more names than it hits entries of xs
def Fit(+t: Tab(), +xs: Keys()) -> Data:
  {Nat.is_le(Pl.Table.size(t), hits(xs, t)) == True{} : Bool}

def add.if(p: Maybe<&2, Ob.Place>, +k: Key(), +t: Tab(), +xs: Keys(), e: {Nm.Trie.get(Ob.Place, k, t) == p : Maybe<&2, Ob.Place>}, h: In(xs, k), g: Fit(t, xs)) -> Fit(Lo.Added.t(Ob.Table.add.if(p, Nm.Name.hash(k), k, t)), xs):
  match p:
    case Some{_}:
      g
    case None{}:
      +q = Ob.Table.free(t, Nm.Name.hash(k))
      +no = {(%Equal.sym(Maybe<&2, Ob.Place>, Nm.Trie.get(Ob.Place, k, t), None{}, e) : {Maybe.is_some(&2, Ob.Place, _) == False{} : Bool}; {==} : {there(t, k) == False{} : Bool}) : {there(t, k) == False{} : Bool}}
      K.le.trans(Pl.Table.size(With(k, q, t)), 1n+Pl.Table.size(t), hits(xs, With(k, q, t)), size.put(t, Nm.Name.hash(k), Nm.Name.hash(k), k, Some{q}),
        K.le.trans(1n+Pl.Table.size(t), 1n+hits(xs, t), hits(xs, With(k, q, t)), g, hits.new(xs, k, q, t, h, no)))

# FACT: so it is after one more name of xs
def add(+k: Key(), +t: Tab(), +xs: Keys(), h: In(xs, k), g: Fit(t, xs)) -> Fit(Lo.Added.t(Ob.Table.add(k, t)), xs):
  %Np.get.find(Ob.Place, k, t) : Fit(Lo.Added.t(Ob.Table.add.if(_, Nm.Name.hash(k), k, t)), xs)
  add.if(Nm.Trie.get(Ob.Place, k, t), k, t, xs, {==}, h, g)

# FACT: and then it has at most as many as xs
def room(+t: Tab(), +xs: Keys(), h: Fit(t, xs)) -> {Nat.is_le(Pl.Table.size(t), List.length(&2, Key(), xs)) == True{} : Bool}:
  K.le.trans(Pl.Table.size(t), hits(xs, t), List.length(&2, Key(), xs), h, hits.most(xs, t))
