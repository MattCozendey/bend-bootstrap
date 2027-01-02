# Build: few labels are not the first with their bits
# ===================================================
#
# These labels are in their order, so all of them are different; and each one is a name that
# an object of the program uses. So there are at most as many as the uses.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as L
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nb
import ../../Link/proofs/num_order.bend as O
import ../../Link/proofs/num_sorted.bend as S
import ../../Link/proofs/num_edit.bend as E
import ../../Link/proofs/num_labels.bend as La
import ./status_code.bend as Sc
import ../../../../Shared/proofs/order.bend as Ord
import ../../../../Shared/proofs/split.bend as By

def Len(ks: La.Names()) -> Nat:
  List.length(&2, La.Name(), ks)

# each of xs is one of ys
def Within(xs: La.Names(), +ys: La.Names()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{k, rest}:
      K.P2({La.Mem(ys, k) == True{} : Bool}, Within(rest, ys))

# Different names
# ---------------

def Less.if(b: Bool, y: La.Name(), rest: La.Names(), more: Unit -> La.Names()) -> La.Names():
  match b:
    case True{}:
      rest
    case False{}:
      Con{y, more(Unit{})}

# ys without the first one that is k
def Less(ys: La.Names(), +k: La.Name()) -> La.Names():
  match ys:
    case Nil{}:
      ys
    case Con{+y, +rest}:
      Less.if(Cmp.is_eq(Lk.Name.cmp(k, y)), y, rest, u => Less(rest, k))

def or.map(a: Bool, -b: Bool, -c: Bool, h: {Bool.or(a, b) == True{} : Bool}, f: {b == True{} : Bool} -> {c == True{} : Bool}) -> {Bool.or(a, c) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      f(h)

def less.len(ys: La.Names(), +k: La.Name(), h: {La.Mem(ys, k) == True{} : Bool}) -> {Nat.is_le(1n+Len(Less(ys, k)), Len(ys)) == True{} : Bool}:
  match ys:
    case Nil{}:
      K.ff({Nat.is_le(1n, 0n) == True{} : Bool}, h)
    case Con{+y, +rest}:
      By.bool(Cmp.is_eq(Lk.Name.cmp(k, y)), b => @h2: {Bool.or(b, La.Mem(rest, k)) == True{} : Bool} -> {Nat.is_le(1n+Len(Less.if(b, y, rest, u => Less(rest, k))), 1n+Len(rest)) == True{} : Bool}, h2 => K.le.refl(1n+Len(rest)), h2 => less.len(rest, k, h2))(h)

def less.here(ys: La.Names(), +k: La.Name(), +j: La.Name(), +n: {Cmp.is_eq(Lk.Name.cmp(j, k)) == False{} : Bool}, +h: {La.Mem(ys, j) == True{} : Bool}) -> {La.Mem(Less(ys, k), j) == True{} : Bool}:
  match ys:
    case Nil{}:
      h
    case Con{+y, +rest}:
      By.bool.of(Cmp.is_eq(Lk.Name.cmp(k, y)), b => {La.Mem(Less.if(b, y, rest, u => Less(rest, k)), j) == True{} : Bool}, eb => (%n : {Bool.or(_, La.Mem(rest, j)) == True{} : Bool}; (%Equal.sym(Cmp, Lk.Name.cmp(j, k), Lk.Name.cmp(j, y), La.name.same(k, y, j, E.is.eq(Lk.Name.cmp(k, y), eb))) : {Bool.or(Cmp.is_eq(_), La.Mem(rest, j)) == True{} : Bool}; h)), eb => or.map(Cmp.is_eq(Lk.Name.cmp(j, y)), La.Mem(rest, j), La.Mem(Less(rest, k), j), h, q => less.here(rest, k, j, n, q)))

def less.all(xs: La.Names(), +ys: La.Names(), +k: La.Name(), l: S.All(La.Name(), xs, j => {Lk.Name.cmp(k, j) == LT{} : Cmp}), h: Within(xs, ys)) -> Within(xs, Less(ys, k)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (lj, lr) = l
      (hj, hr) = h
      (less.here(ys, k, j, (%Equal.sym(Cmp, Lk.Name.cmp(j, k), Ord.flip(Lk.Name.cmp(k, j)), La.name.flip(k, j)) : {Cmp.is_eq(_) == False{} : Bool}; %Equal.sym(Cmp, Lk.Name.cmp(k, j), LT{}, lj) : {Cmp.is_eq(Ord.flip(_)) == False{} : Bool}; {==}), hj), less.all(rest, ys, k, lr, hr))

# names in their order are at most as many as the names that they are among
def pigeon(xs: La.Names(), +ys: La.Names(), o: La.Ord(xs), h: Within(xs, ys)) -> {Nat.is_le(Len(xs), Len(ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.le.of_zero(Len(ys))
    case Con{+k, +rest}:
      (lo, +or) = o
      (hk, hr) = h
      L.le([Len(rest), Len(Less(ys, k)), Len(ys)], [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.V{2n}}], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, (pigeon(rest, Less(ys, k), or, less.all(rest, ys, k, S.lows(~La.Name(), ~Lk.Name.cmp, ~La.name.trans, rest, k, lo, or), hr)), (less.len(ys, k, hk), {==})))

def count.here(os: La.Ops(), +k: La.Name(), +n: Nat, e: {La.Count(os, k) == 1n+n : Nat}) -> {La.Mem(La.Of(os), k) == True{} : Bool}:
  match os:
    case Nil{}:
      K.ft({False{} == True{} : Bool}, Equal.cong(Nat, Bool, m2 => Nat.is_eq(m2, 0n), 0n, 1n+n, e))
    case Con{+o, +rest}:
      +m = La.Count(rest, k)
      By.cmp(Lk.Name.cmp(k, La.Op.name(o)), c => @e2: {La.Pick(c, La.After(o, m), m) == 1n+n : Nat} -> {Bool.or(Cmp.is_eq(c), La.Mem(La.Of(rest), k)) == True{} : Bool}, e2 => count.here(rest, k, n, e2), e2 => {==}, e2 => count.here(rest, k, n, e2))(e)

# one finds each name of the uses us
def look(zs: La.Uses(), +us: La.Uses(), +k: La.Name(), h: {La.Mem(Lk.Uses.names(zs), k) == True{} : Bool}, a: S.All(Lk.Use, zs, x => S.Has(~Lk.Use, ~Lk.Use.cmp, us, x))) -> {Maybe.is_some(&2, Lk.Use, La.Look(us, k)) == True{} : Bool}:
  match zs:
    case Nil{}:
      K.ff({Maybe.is_some(&2, Lk.Use, La.Look(us, k)) == True{} : Bool}, h)
    case Con{Lk.Use{+j, +n}, +rest}:
      (a1, ar) = a
      By.bool.of(Cmp.is_eq(Lk.Name.cmp(k, j)), b => @h2: {Bool.or(b, La.Mem(Lk.Uses.names(rest), k)) == True{} : Bool} -> {Maybe.is_some(&2, Lk.Use, La.Look(us, k)) == True{} : Bool}, eb => h2 => (%Equal.sym(La.Name(), k, j, O.name.eq(k, j, E.is.eq(Lk.Name.cmp(k, j), eb))) : {Maybe.is_some(&2, Lk.Use, La.Look(us, _)) == True{} : Bool}; %La.look.any(us, j, n) : {Maybe.is_some(&2, Lk.Use, _) == True{} : Bool}; %Equal.sym(Maybe<&2, Lk.Use>, Lk.Sorted.find(~Lk.Use, ~Lk.Use.cmp, us, Lk.Use{j, n}), Some{Lk.Use{j, n}}, a1) : {Maybe.is_some(&2, Lk.Use, _) == True{} : Bool}; {==}), eb => h2 => look(rest, us, k, h2, ar))(h)

def or.right(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  %Equal.sym(Bool, b, True{}, h) :
    {Bool.or(a, _) == True{} : Bool}
  K.or.t(a)

def others.here(js: La.Names(), +os: La.Ops(), h: S.All(La.Name(), js, k => S.Has(~La.Name(), ~Lk.Name.cmp, Lk.Labels.others(La.Run(os)), k))) -> Within(js, La.Of(os)):
  match js:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      (hk, hr) = h
      ((+us = Lk.Labels.at(La.Run(os), La.Cell(k)); By.nat.of(La.Count(os, k), n => @h2: {Maybe.is_some(&2, Lk.Use, La.Seen(k, n)) == True{} : Bool} -> {La.Mem(La.Of(os), k) == True{} : Bool}, e2 => h2 => K.ff({La.Mem(La.Of(os), k) == True{} : Bool}, h2), +p => e2 => h2 => count.here(os, k, p, e2))((%La.at.find(os, k) : {Maybe.is_some(&2, Lk.Use, _) == True{} : Bool}; look(us, us, k, {\{Nil: h3 => h3; \{Con: \{Lk.Use: +j => _ => +rest2 => h3 => or.right(Cmp.is_eq(Lk.Name.cmp(k, j)), La.Mem(Lk.Uses.names(rest2), k), h3); \{}}; \{}}} : @us2: La.Uses() -> @h3: {La.Mem(Lk.Uses.rest(us2), k) == True{} : Bool} -> {La.Mem(Lk.Uses.names(us2), k) == True{} : Bool}}(us, By.bool(La.Late(La.Run(os), k), b => @e: {La.Also(b, k, None{}) == Some{k} : Maybe<&2, La.Name()>} -> {b == True{} : Bool}, e => {==}, e => Empty.absurd({False{} == True{} : Bool}, {(%e : {\{None: Unit; \{Some: f0 => Empty; \{}}} : Maybe<&2, La.Name()> -> Type}(_); Unit{}) : Empty}))((%La.others.find(os, k) : {_ == Some{k} : Maybe<&2, La.Name()>}; hk))), S.self.all(~Lk.Use, ~Lk.Use.cmp, ~La.use.flip, ~La.use.trans, ~La.use.refl, us, La.at.is(os, La.Cell(k))))))), others.here(rest, os, hr))

def of.len(os: La.Ops()) -> {Len(La.Of(os)) == List.length(&2, La.Op, os) : Nat}:
  match os:
    case Nil{}:
      {==}
    case Con{head, tail}:
      %of.len(tail) :
        {Len(La.Of(head <> tail)) == 1n+_ : Nat}
      {==}

# The objects of a program
# ------------------------

# how many labels they name
def Labs(ps: List<&2, Nb.Part>) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{Nb.Part{_, o}, rest}:
      Nat.add(Sc.Trie.count(Ob.Place, Lk.Obj.labels(o)), Labs(rest))
