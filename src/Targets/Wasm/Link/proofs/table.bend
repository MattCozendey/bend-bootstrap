# Link: the places of names in the tables of an object
# ====================================================
#
# A table only grows while an object is made (Sub), so the place that a name got
# stays its place (add, sub.at).

import Base
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K

def Key() -> Data:
  List<&2, Word(8n)>

def Tab() -> Data:
  Nm.Trie<Ob.Place>

# the name at the place p of the table t
def at(t: Tab(), p: Ob.Place) -> Maybe<&2, Key()>:
  match t p:
    case Nm.Trie.node{_, k, _, _, _} Ob.Place.here{}:
      Some{k}
    case Nm.Trie.node{_, _, _, lo, _} Ob.Place.lo{q}:
      at(lo, q)
    case Nm.Trie.node{_, _, _, _, hi} Ob.Place.hi{q}:
      at(hi, q)
    case Nm.Trie.empty{} _:
      None{}

# Growth
# ------

# u has each name of t, at its place
def Sub(t: Tab(), u: Tab()) -> Data:
  match t u:
    case Nm.Trie.empty{} _:
      Unit
    case Nm.Trie.node{_, j, _, lo, hi} Nm.Trie.node{_, k, _, lo2, hi2}:
      K.P2({j == k : Key()}, K.P2(Sub(lo, lo2), Sub(hi, hi2)))
    case Nm.Trie.node{_, _, _, _, _} Nm.Trie.empty{}:
      Empty

def sub.refl(t: Tab()) -> Sub(t, t):
  match t:
    case Nm.Trie.empty{}:
      Unit{}
    case Nm.Trie.node{_, _, _, lo, hi}:
      ({==}, (sub.refl(lo), sub.refl(hi)))

def sub.trans(t: Tab(), u: Tab(), v: Tab(), s: Sub(t, u), r: Sub(u, v)) -> Sub(t, v):
  match t u v:
    case Nm.Trie.empty{} _ _:
      Unit{}
    case Nm.Trie.node{_, +i, _, lo, hi} Nm.Trie.node{_, +j, _, lo2, hi2} Nm.Trie.node{_, +k, _, lo3, hi3}:
      (a, sr) = s
      (sl, sh) = sr
      (b, rr) = r
      (rl, rh) = rr
      (Equal.trans(Key(), i, j, k, a, b), (sub.trans(lo, lo2, lo3, sl, rl), sub.trans(hi, hi2, hi3, sh, rh)))
    case Nm.Trie.node{_, _, _, _, _} Nm.Trie.node{_, _, _, _, _} Nm.Trie.empty{}:
      Empty.absurd(Empty, r)
    case Nm.Trie.node{+i, +j, +x, +lo, +hi} Nm.Trie.empty{} +v0:
      Empty.absurd(Sub(Nm.Trie.node{i, j, x, lo, hi}, v0), s)

def sub.at(t: Tab(), u: Tab(), p: Ob.Place, +k: Key(), s: Sub(t, u), e: {at(t, p) == Some{k} : Maybe<&2, Key()>}) -> {at(u, p) == Some{k} : Maybe<&2, Key()>}:
  match t u p:
    case Nm.Trie.empty{} +u0 +p0:
      K.none.some(Key(), {at(u0, p0) == Some{k} : Maybe<&2, Key()>}, k, e)
    case Nm.Trie.node{_, +i, _, _, _} Nm.Trie.node{_, +j, _, _, _} Ob.Place.here{}:
      (a, _) = s
      Equal.trans(Maybe<&2, Key()>, Some{j}, Some{i}, Some{k}, Equal.cong(Key(), Maybe<&2, Key()>, x => Some{x}, j, i, Equal.sym(Key(), i, j, a)), e)
    case Nm.Trie.node{_, _, _, lo, _} Nm.Trie.node{_, _, _, lo2, _} Ob.Place.lo{q}:
      (_, r) = s
      (sl, _) = r
      sub.at(lo, lo2, q, k, sl, e)
    case Nm.Trie.node{_, _, _, _, hi} Nm.Trie.node{_, _, _, _, hi2} Ob.Place.hi{q}:
      (_, r) = s
      (_, sh) = r
      sub.at(hi, hi2, q, k, sh, e)
    case Nm.Trie.node{_, _, _, _, _} Nm.Trie.empty{} _:
      Empty.absurd({None{} == Some{k} : Maybe<&2, Key()>}, s)

def sub.put.if(has: Bool, zero: Bool, -h: U32, -j: Key(), -u: Maybe<&2, Ob.Place>, -v: Maybe<&2, Ob.Place>, +lo: Tab(), +hi: Tab(), -lo2: Tab(), -hi2: Tab(), sl: Sub(lo, lo2), sh: Sub(hi, hi2)) ->
  Sub(Nm.Trie.node{h, j, u, lo, hi}, Nm.Put.if(Ob.Place, has, zero, x => Nm.Trie.node{h, j, v, lo, hi}, x => Nm.Trie.node{h, j, u, lo2, hi}, x => Nm.Trie.node{h, j, u, lo, hi2})):
  match has zero:
    case True{} _:
      ({==}, (sub.refl(lo), sub.refl(hi)))
    case False{} True{}:
      ({==}, (sl, sub.refl(hi)))
    case False{} False{}:
      ({==}, (sub.refl(lo), sh))

# a table with one more name
def sub.put(t: Tab(), +b: U32, +h: U32, +k: Key(), +v: Maybe<&2, Ob.Place>) -> Sub(t, Nm.Trie.put(Ob.Place, t, b, h, k, v)):
  match t:
    case Nm.Trie.empty{}:
      Unit{}
    case Nm.Trie.node{+i, +j, +u, +lo, +hi}:
      sub.put.if(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), i, j, u, v, lo, hi, Nm.Trie.put(Ob.Place, lo, U32.shr(b), h, k, v), Nm.Trie.put(Ob.Place, hi, U32.shr(b), h, k, v),
        sub.put(lo, U32.shr(b), h, k, v), sub.put(hi, U32.shr(b), h, k, v))

# Places
# ------

# each node of t has its place, which f gives from the place below the root of t, and
# the hash of its name
def Own(t: Tab(), -f: Ob.Place -> Ob.Place) -> Data:
  match t:
    case Nm.Trie.empty{}:
      Unit
    case Nm.Trie.node{h, k, v, lo, hi}:
      K.P2({v == Some{f(Ob.Place.here{})} : Maybe<&2, Ob.Place>}, K.P2({h == Nm.Name.hash(k) : U32}, K.P2(Own(lo, q => f(Ob.Place.lo{q})), Own(hi, q => f(Ob.Place.hi{q})))))

# p is what f gives for a place of t that has the name k
def Found(-t: Tab(), -f: Ob.Place -> Ob.Place, -p: Ob.Place, -k: Key()) -> Data:
  Sigma<&2, &2, Ob.Place, q => K.P2({f(q) == p : Ob.Place}, {at(t, q) == Some{k} : Maybe<&2, Key()>})>

def found.lo(-h: U32, -j: Key(), -u: Maybe<&2, Ob.Place>, -lo: Tab(), -hi: Tab(), -f: Ob.Place -> Ob.Place, -p: Ob.Place, -k: Key(), r: Found(lo, q => f(Ob.Place.lo{q}), p, k)) -> Found(Nm.Trie.node{h, j, u, lo, hi}, f, p, k):
  (q, s) = r
  (Ob.Place.lo{q}, s)

def found.hi(-h: U32, -j: Key(), -u: Maybe<&2, Ob.Place>, -lo: Tab(), -hi: Tab(), -f: Ob.Place -> Ob.Place, -p: Ob.Place, -k: Key(), r: Found(hi, q => f(Ob.Place.hi{q}), p, k)) -> Found(Nm.Trie.node{h, j, u, lo, hi}, f, p, k):
  (q, s) = r
  (Ob.Place.hi{q}, s)

def found.if(has: Bool, zero: Bool, -h: U32, +j: Key(), -u: Maybe<&2, Ob.Place>, -lo: Tab(), -hi: Tab(), -f: Ob.Place -> Ob.Place, -a: Maybe<&2, Ob.Place>, -b: Maybe<&2, Ob.Place>, +p: Ob.Place, +k: Key(),
  ej: {has == True{} : Bool} -> {j == k : Key()}, eu: {u == Some{f(Ob.Place.here{})} : Maybe<&2, Ob.Place>}, e: {Nm.Find.if(Ob.Place, has, zero, u, x => a, x => b) == Some{p} : Maybe<&2, Ob.Place>},
  il: {a == Some{p} : Maybe<&2, Ob.Place>} -> Found(lo, q => f(Ob.Place.lo{q}), p, k), ih: {b == Some{p} : Maybe<&2, Ob.Place>} -> Found(hi, q => f(Ob.Place.hi{q}), p, k)) -> Found(Nm.Trie.node{h, j, u, lo, hi}, f, p, k):
  match has zero:
    case True{} _:
      (Ob.Place.here{}, (Equal.sym(Ob.Place, p, f(Ob.Place.here{}), K.some.inj(Ob.Place, p, f(Ob.Place.here{}), Equal.trans(Maybe<&2, Ob.Place>, Some{p}, u, Some{f(Ob.Place.here{})}, Equal.sym(Maybe<&2, Ob.Place>, u, Some{p}, e), eu))),
        Equal.cong(Key(), Maybe<&2, Key()>, x => Some{x}, j, k, ej({==}))))
    case False{} True{}:
      found.lo(h, j, u, lo, hi, f, p, k, il(e))
    case False{} False{}:
      found.hi(h, j, u, lo, hi, f, p, k, ih(e))

# the value of the name k is the place of k
def found(t: Tab(), -f: Ob.Place -> Ob.Place, +b: U32, +h: U32, +k: Key(), +p: Ob.Place, o: Own(t, f), e: {Nm.Trie.find(Ob.Place, t, b, h, k) == Some{p} : Maybe<&2, Ob.Place>}) -> Found(t, f, p, k):
  match t:
    case Nm.Trie.empty{}:
      K.none.some(Ob.Place, Found(Nm.Trie.empty{}, f, p, k), p, e)
    case Nm.Trie.node{+i, +j, +u, +lo, +hi}:
      (eu, r) = o
      (_, s) = r
      (ol, oh) = s
      found.if(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), i, j, u, lo, hi, f, Nm.Trie.find(Ob.Place, lo, U32.shr(b), h, k), Nm.Trie.find(Ob.Place, hi, U32.shr(b), h, k), p, k,
        x => Np.name.eq(j, k, Np.same.t(U32.is_eq(i, h), j, k, x)), eu, e, x => found(lo, q => f(Ob.Place.lo{q}), U32.shr(b), h, k, p, ol, x), x => found(hi, q => f(Ob.Place.hi{q}), U32.shr(b), h, k, p, oh, x))

# a new name k with the place that Table.free gives: the node at this place has it, and
# each node still has its place
def Put(-t: Tab(), -f: Ob.Place -> Ob.Place, -q: Ob.Place, -k: Key()) -> Data:
  K.P2(Own(t, f), {at(t, q) == Some{k} : Maybe<&2, Key()>})

def free.lo(-h: U32, -j: Key(), -u: Maybe<&2, Ob.Place>, -lo2: Tab(), -hi: Tab(), -f: Ob.Place -> Ob.Place, -x: Ob.Place, -k: Key(),
  eu: {u == Some{f(Ob.Place.here{})} : Maybe<&2, Ob.Place>}, eh: {h == Nm.Name.hash(j) : U32}, oh: Own(hi, q => f(Ob.Place.hi{q})), r: Put(lo2, q => f(Ob.Place.lo{q}), x, k)) -> Put(Nm.Trie.node{h, j, u, lo2, hi}, f, Ob.Place.lo{x}, k):
  (ol, e) = r
  ((eu, (eh, (ol, oh))), e)

def free.hi(-h: U32, -j: Key(), -u: Maybe<&2, Ob.Place>, -lo: Tab(), -hi2: Tab(), -f: Ob.Place -> Ob.Place, -y: Ob.Place, -k: Key(),
  eu: {u == Some{f(Ob.Place.here{})} : Maybe<&2, Ob.Place>}, eh: {h == Nm.Name.hash(j) : U32}, ol: Own(lo, q => f(Ob.Place.lo{q})), r: Put(hi2, q => f(Ob.Place.hi{q}), y, k)) -> Put(Nm.Trie.node{h, j, u, lo, hi2}, f, Ob.Place.hi{y}, k):
  (oh, e) = r
  ((eu, (eh, (ol, oh))), e)

def free.if(has: Bool, zero: Bool, -h: U32, -j: Key(), +u: Maybe<&2, Ob.Place>, -v: Maybe<&2, Ob.Place>, -lo: Tab(), -hi: Tab(), -lo2: Tab(), -hi2: Tab(), -f: Ob.Place -> Ob.Place, -x: Ob.Place, -y: Ob.Place, -k: Key(), -p: Ob.Place,
  -a: Maybe<&2, Ob.Place>, -b: Maybe<&2, Ob.Place>, eu: {u == Some{f(Ob.Place.here{})} : Maybe<&2, Ob.Place>}, eh: {h == Nm.Name.hash(j) : U32}, ol: Own(lo, q => f(Ob.Place.lo{q})), oh: Own(hi, q => f(Ob.Place.hi{q})),
  e: {Nm.Find.if(Ob.Place, has, zero, u, x => a, x => b) == None{} : Maybe<&2, Ob.Place>}, hp: {p == f(Ob.Place.if(zero, u => x, u => y)) : Ob.Place},
  il: Own(lo, q => f(Ob.Place.lo{q})) -> {a == None{} : Maybe<&2, Ob.Place>} -> {p == f(Ob.Place.lo{x}) : Ob.Place} -> Put(lo2, q => f(Ob.Place.lo{q}), x, k),
  ih: Own(hi, q => f(Ob.Place.hi{q})) -> {b == None{} : Maybe<&2, Ob.Place>} -> {p == f(Ob.Place.hi{y}) : Ob.Place} -> Put(hi2, q => f(Ob.Place.hi{q}), y, k)) ->
  Put(Nm.Put.if(Ob.Place, has, zero, x => Nm.Trie.node{h, j, v, lo, hi}, x => Nm.Trie.node{h, j, u, lo2, hi}, x => Nm.Trie.node{h, j, u, lo, hi2}), f, Ob.Place.if(zero, u => x, u => y), k):
  match has zero:
    case True{} +z:
      K.none.some(Ob.Place, Put(Nm.Trie.node{h, j, v, lo, hi}, f, Ob.Place.if(z, u => x, u => y), k), f(Ob.Place.here{}), Equal.trans(Maybe<&2, Ob.Place>, None{}, u, Some{f(Ob.Place.here{})}, Equal.sym(Maybe<&2, Ob.Place>, u, None{}, e), eu))
    case False{} True{}:
      free.lo(h, j, u, lo2, hi, f, x, k, eu, eh, oh, il(ol, e, hp))
    case False{} False{}:
      free.hi(h, j, u, lo, hi2, f, y, k, eu, eh, ol, ih(oh, e, hp))

def free(t: Tab(), -f: Ob.Place -> Ob.Place, +b: U32, +h: U32, +k: Key(), +p: Ob.Place, +hp: {p == f(Ob.Table.free(t, b)) : Ob.Place}, +hh: {h == Nm.Name.hash(k) : U32}, o: Own(t, f), e: {Nm.Trie.find(Ob.Place, t, b, h, k) == None{} : Maybe<&2, Ob.Place>}) ->
  Put(Nm.Trie.put(Ob.Place, t, b, h, k, Some{p}), f, Ob.Table.free(t, b), k):
  match t:
    case Nm.Trie.empty{}:
      ((Equal.cong(Ob.Place, Maybe<&2, Ob.Place>, q => Some{q}, p, f(Ob.Place.here{}), hp), (hh, (Unit{}, Unit{}))), {==})
    case Nm.Trie.node{+i, +j, +u, +lo, +hi}:
      (eu, r) = o
      (eh, s) = r
      (ol, oh) = s
      free.if(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), i, j, u, Some{p}, lo, hi, Nm.Trie.put(Ob.Place, lo, U32.shr(b), h, k, Some{p}), Nm.Trie.put(Ob.Place, hi, U32.shr(b), h, k, Some{p}), f,
        Ob.Table.free(lo, U32.shr(b)), Ob.Table.free(hi, U32.shr(b)), k, p, Nm.Trie.find(Ob.Place, lo, U32.shr(b), h, k), Nm.Trie.find(Ob.Place, hi, U32.shr(b), h, k), eu, eh, ol, oh, e, hp,
        o1 => c => d => free(lo, q => f(Ob.Place.lo{q}), U32.shr(b), h, k, p, d, hh, o1, c), o2 => c => d => free(hi, q => f(Ob.Place.hi{q}), U32.shr(b), h, k, p, d, hh, o2, c))

# The names of an object
# ----------------------

def Fine(t: Tab()) -> Data:
  Own(t, p => p)

# the table u and the place p that come from t with the name k
def Added(-t: Tab(), -k: Key(), a: Ob.Added) -> Data:
  match a:
    case Ob.Added{u, p}:
      K.P2(Fine(u), K.P2(Sub(t, u), {at(u, p) == Some{k} : Maybe<&2, Key()>}))

def add.found(+t: Tab(), +k: Key(), -p: Ob.Place, o: Fine(t), r: Found(t, q => q, p, k)) -> Added(t, k, Ob.Added{t, p}):
  (q, s) = r
  (e, a) = s
  (o, (sub.refl(t), (%e : {at(t, _) == Some{k} : Maybe<&2, Key()>}; a : {at(t, p) == Some{k} : Maybe<&2, Key()>})))

def add.free(+t: Tab(), +k: Key(), -q: Ob.Place, r: Put(Nm.Trie.set(Ob.Place, k, Some{q}, t), p => p, q, k), s: Sub(t, Nm.Trie.set(Ob.Place, k, Some{q}, t))) -> Added(t, k, Ob.Added{Nm.Trie.set(Ob.Place, k, Some{q}, t), q}):
  (o, a) = r
  (o, (s, a))

def add.if(m: Maybe<&2, Ob.Place>, +t: Tab(), +k: Key(), +o: Fine(t), e: {Nm.Trie.get(Ob.Place, k, t) == m : Maybe<&2, Ob.Place>}) -> Added(t, k, Ob.Table.add.if(m, Nm.Name.hash(k), k, t)):
  match m:
    case Some{+p}:
      add.found(t, k, p, o, found(t, q => q, Nm.Name.hash(k), Nm.Name.hash(k), k, p, o, Np.to.find(Ob.Place, m => {m == Some{p} : Maybe<&2, Ob.Place>}, k, t, e)))
    case None{}:
      +h = Nm.Name.hash(k)
      +q = Ob.Table.free(t, h)
      add.free(t, k, q, free(t, p => p, h, h, k, q, {==}, {==}, o, Np.to.find(Ob.Place, m => {m == None{} : Maybe<&2, Ob.Place>}, k, t, e)), sub.put(t, h, h, k, Some{q}))

def add(+t: Tab(), +k: Key(), +o: Fine(t)) -> Added(t, k, Ob.Table.add(k, t)):
  %Np.get.find(Ob.Place, k, t) : Added(t, k, Ob.Table.add.if(_, Nm.Name.hash(k), k, t))
  add.if(Nm.Trie.get(Ob.Place, k, t), t, k, o, {==})
