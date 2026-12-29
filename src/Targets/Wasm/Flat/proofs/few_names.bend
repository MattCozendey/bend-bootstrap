# How many labels the plain code asks for: its table of them
# ==========================================================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../Object/impl.bend as Ob
import ../../Link/proofs/labels_out.bend as Lo
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ./plain.bend as Pla
import ../../../../Compiler/Flat/proofs/few_names.bend as Few

def Tab() -> Data:
  Nm.Trie<Ob.Place>

def there(+t: Tab(), +x: Few.Key()) -> Bool:
  Maybe.is_some(&2, Ob.Place, Nm.Trie.get(Ob.Place, x, t))

def hits(xs: Few.Keys(), +t: Tab()) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{+x, rest}:
      Nat.add(Few.One(there(t, x)), hits(rest, t))

def hits.most(xs: Few.Keys(), +t: Tab()) -> {Nat.is_le(hits(xs, t), List.length(&2, Few.Key(), xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      L.le.both(Few.One(there(t, x)), 1n, hits(rest, t), List.length(&2, Few.Key(), rest), Few.one.most(there(t, x)), hits.most(rest, t))

# t with the name k: the other names stay
def With(+k: Few.Key(), +q: Ob.Place, +t: Tab()) -> Tab():
  Nm.Trie.set(Ob.Place, k, Some{q}, t)

def it(+k: Few.Key(), +q: Ob.Place, +t: Tab()) -> {there(With(k, q, t), k) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Ob.Place>, Nm.Trie.get(Ob.Place, k, With(k, q, t)), Some{q}, Np.get.same(Ob.Place, k, Some{q}, t)) : {Maybe.is_some(&2, Ob.Place, _) == True{} : Bool}
  {==}

def one.up(b: Bool, +x: Few.Key(), +k: Few.Key(), +q: Ob.Place, +t: Tab(), e: {Sd.Name.is_eq(x, k) == b : Bool}) -> {Nat.is_le(Few.One(there(t, x)), Few.One(there(With(k, q, t), x))) == True{} : Bool}:
  match b:
    case True{}:
      Few.one.true(there(t, x), there(With(k, q, t), x), (%Equal.sym(Few.Key(), x, k, Np.name.eq(x, k, e)) : {there(With(k, q, t), _) == True{} : Bool}; it(k, q, t) : {there(With(k, q, t), x) == True{} : Bool}))
    case False{}:
      %Equal.sym(Maybe<&2, Ob.Place>, Nm.Trie.get(Ob.Place, x, With(k, q, t)), Nm.Trie.get(Ob.Place, x, t), Np.get.other(Ob.Place, x, k, Some{q}, t, e)) : {Nat.is_le(Few.One(there(t, x)), Few.One(Maybe.is_some(&2, Ob.Place, _))) == True{} : Bool}
      K.le.refl(Few.One(there(t, x)))

def hits.up(xs: Few.Keys(), +k: Few.Key(), +q: Ob.Place, +t: Tab()) -> {Nat.is_le(hits(xs, t), hits(xs, With(k, q, t))) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      L.le.both(Few.One(there(t, x)), Few.One(there(With(k, q, t), x)), hits(rest, t), hits(rest, With(k, q, t)), one.up(Sd.Name.is_eq(x, k), x, k, q, t, {==}), hits.up(rest, k, q, t))

def one.new(+x: Few.Key(), +k: Few.Key(), +q: Ob.Place, +t: Tab(), +e: {Sd.Name.is_eq(x, k) == True{} : Bool}, no: {there(t, k) == False{} : Bool}) -> {Nat.is_le(1n+Few.One(there(t, x)), Few.One(there(With(k, q, t), x))) == True{} : Bool}:
  %Equal.sym(Few.Key(), x, k, Np.name.eq(x, k, e)) : {Nat.is_le(1n+Few.One(there(t, _)), Few.One(there(With(k, q, t), _))) == True{} : Bool}
  %Equal.sym(Bool, there(t, k), False{}, no) : {Nat.is_le(1n+Few.One(_), Few.One(there(With(k, q, t), k))) == True{} : Bool}
  %Equal.sym(Bool, there(With(k, q, t), k), True{}, it(k, q, t)) : {Nat.is_le(1n, Few.One(_)) == True{} : Bool}
  {==}

def hits.if(b: Bool, +x: Few.Key(), +rest: Few.Keys(), +k: Few.Key(), +q: Ob.Place, +t: Tab(), +e: {Sd.Name.is_eq(x, k) == b : Bool}, h: {Bool.or(b, Few.has(rest, k)) == True{} : Bool}, no: {there(t, k) == False{} : Bool},
  ih: Few.In(rest, k) -> {there(t, k) == False{} : Bool} -> {Nat.is_le(1n+hits(rest, t), hits(rest, With(k, q, t))) == True{} : Bool}) -> {Nat.is_le(1n+hits(Con{x, rest}, t), hits(Con{x, rest}, With(k, q, t))) == True{} : Bool}:
  match b:
    case True{}:
      L.le.both(1n+Few.One(there(t, x)), Few.One(there(With(k, q, t), x)), hits(rest, t), hits(rest, With(k, q, t)), one.new(x, k, q, t, e, no), hits.up(rest, k, q, t))
    case False{}:
      Few.later(Few.One(there(t, x)), Few.One(there(With(k, q, t), x)), hits(rest, t), hits(rest, With(k, q, t)), one.up(False{}, x, k, q, t, e), ih(h, no))

# a new name of xs hits an entry more
def hits.new(xs: Few.Keys(), +k: Few.Key(), +q: Ob.Place, +t: Tab(), h: Few.In(xs, k), no: {there(t, k) == False{} : Bool}) -> {Nat.is_le(1n+hits(xs, t), hits(xs, With(k, q, t))) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.ff({Nat.is_le(1n+hits(Nil{}, t), hits(Nil{}, With(k, q, t))) == True{} : Bool}, h)
    case Con{+x, +rest}:
      hits.if(Sd.Name.is_eq(x, k), x, rest, k, q, t, {==}, h, no, i => n => hits.new(rest, k, q, t, i, n))

# Tables
# ------

def size.if(-most: Nat, here: Bool, zero: Bool, -a: Unit -> Tab(), -b: Unit -> Tab(), -c: Unit -> Tab(), x: {Nat.is_le(Pla.Table.size(a(Unit{})), most) == True{} : Bool}, y: {Nat.is_le(Pla.Table.size(b(Unit{})), most) == True{} : Bool}, z: {Nat.is_le(Pla.Table.size(c(Unit{})), most) == True{} : Bool}) ->
  {Nat.is_le(Pla.Table.size(Nm.Put.if(Ob.Place, here, zero, a, b, c)), most) == True{} : Bool}:
  match here zero:
    case True{} _:
      x
    case False{} True{}:
      y
    case False{} False{}:
      z

def size.put(t: Tab(), +b: U32, +h: U32, +k: Few.Key(), +v: Maybe<&2, Ob.Place>) -> {Nat.is_le(Pla.Table.size(Nm.Trie.put(Ob.Place, t, b, h, k, v)), 1n+Pla.Table.size(t)) == True{} : Bool}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{+i, +j, +u, +lo, +hi}:
      +a = Pla.Table.size(lo)
      +c = Pla.Table.size(hi)
      size.if(2n+Nat.add(a, c), Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), x => Nm.Trie.node{i, j, v, lo, hi}, x => Nm.Trie.node{i, j, u, Nm.Trie.put(Ob.Place, lo, U32.shr(b), h, k, v), hi},
        x => Nm.Trie.node{i, j, u, lo, Nm.Trie.put(Ob.Place, hi, U32.shr(b), h, k, v)}, K.le.succ(1n+Nat.add(a, c), 1n+Nat.add(a, c), K.le.refl(1n+Nat.add(a, c))),
        Few.size.lo(a, Pla.Table.size(Nm.Trie.put(Ob.Place, lo, U32.shr(b), h, k, v)), c, size.put(lo, U32.shr(b), h, k, v)), Few.size.hi(a, c, Pla.Table.size(Nm.Trie.put(Ob.Place, hi, U32.shr(b), h, k, v)), size.put(hi, U32.shr(b), h, k, v)))

# t has no more names than it hits entries of xs
def Fit(+t: Tab(), +xs: Few.Keys()) -> Data:
  {Nat.is_le(Pla.Table.size(t), hits(xs, t)) == True{} : Bool}

def add.if(p: Maybe<&2, Ob.Place>, +k: Few.Key(), +t: Tab(), +xs: Few.Keys(), e: {Nm.Trie.get(Ob.Place, k, t) == p : Maybe<&2, Ob.Place>}, h: Few.In(xs, k), g: Fit(t, xs)) -> Fit(Lo.Added.t(Ob.Table.add.if(p, Nm.Name.hash(k), k, t)), xs):
  match p:
    case Some{_}:
      g
    case None{}:
      +q = Ob.Table.free(t, Nm.Name.hash(k))
      +no = {(%Equal.sym(Maybe<&2, Ob.Place>, Nm.Trie.get(Ob.Place, k, t), None{}, e) : {Maybe.is_some(&2, Ob.Place, _) == False{} : Bool}; {==} : {there(t, k) == False{} : Bool}) : {there(t, k) == False{} : Bool}}
      K.le.trans(Pla.Table.size(With(k, q, t)), 1n+Pla.Table.size(t), hits(xs, With(k, q, t)), size.put(t, Nm.Name.hash(k), Nm.Name.hash(k), k, Some{q}),
        K.le.trans(1n+Pla.Table.size(t), 1n+hits(xs, t), hits(xs, With(k, q, t)), g, hits.new(xs, k, q, t, h, no)))

# FACT: so it is after one more name of xs
def add(+k: Few.Key(), +t: Tab(), +xs: Few.Keys(), h: Few.In(xs, k), g: Fit(t, xs)) -> Fit(Lo.Added.t(Ob.Table.add(k, t)), xs):
  %Np.get.find(Ob.Place, k, t) : Fit(Lo.Added.t(Ob.Table.add.if(_, Nm.Name.hash(k), k, t)), xs)
  add.if(Nm.Trie.get(Ob.Place, k, t), k, t, xs, {==}, h, g)

# FACT: and then it has at most as many as xs
def room(+t: Tab(), +xs: Few.Keys(), h: Fit(t, xs)) -> {Nat.is_le(Pla.Table.size(t), List.length(&2, Few.Key(), xs)) == True{} : Bool}:
  K.le.trans(Pla.Table.size(t), hits(xs, t), List.length(&2, Few.Key(), xs), h, hits.most(xs, t))
