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
import ../../Link/proofs/num_labels.bend as La
import ./status_code.bend as Sc
import ../../../../Shared/proofs/order.bend as Ord
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/bools.bend as Bo
import ./walk_same.bend as Swalk_s

# each of xs is one of ys
def Within(xs: La.Names(), +ys: La.Names()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{k, rest}:
      K.P2(K.Yes(La.Mem(ys, k)), Within(rest, ys))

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

def less.len(ys: La.Names(), +k: La.Name(), h: K.Yes(La.Mem(ys, k))) -> K.Yes(Nat.is_le(1n+Sd.Names.len(Less(ys, k)), Sd.Names.len(ys))):
  match ys:
    case Nil{}:
      K.ff(K.Yes(Nat.is_le(1n, 0n)), h)
    case Con{+y, +rest}:
      By.bool(Cmp.is_eq(Lk.Name.cmp(k, y)), b => @h2: K.Yes(Bool.or(b, La.Mem(rest, k))) -> {Nat.is_le(1n+Sd.Names.len(Less.if(b, y, rest, u => Less(rest, k))), 1n+Sd.Names.len(rest)) == True{} : Bool}, h2 => K.le.refl(1n+Sd.Names.len(rest)), h2 => less.len(rest, k, h2))(h)

def less.here(ys: La.Names(), +k: La.Name(), +j: La.Name(), +n: K.No(Cmp.is_eq(Lk.Name.cmp(j, k))), +h: K.Yes(La.Mem(ys, j))) -> K.Yes(La.Mem(Less(ys, k), j)):
  match ys:
    case Nil{}:
      h
    case Con{+y, +rest}:
      By.bool.of(Cmp.is_eq(Lk.Name.cmp(k, y)), b => {La.Mem(Less.if(b, y, rest, u => Less(rest, k)), j) == True{} : Bool}, eb => (%n : K.Yes(Bool.or(_, La.Mem(rest, j))); (%Equal.sym(Cmp, Lk.Name.cmp(j, k), Lk.Name.cmp(j, y), La.name.same(k, y, j, W.is_eq.cmp(Lk.Name.cmp(k, y), eb))) : K.Yes(Bool.or(Cmp.is_eq(_), La.Mem(rest, j))); h)), eb => K.or_map(Cmp.is_eq(Lk.Name.cmp(j, y)), La.Mem(rest, j), La.Mem(Less(rest, k), j), h, q => less.here(rest, k, j, n, q)))

def less.all(xs: La.Names(), +ys: La.Names(), +k: La.Name(), l: S.All(La.Name(), xs, j => {Lk.Name.cmp(k, j) == LT{} : Cmp}), h: Within(xs, ys)) -> Within(xs, Less(ys, k)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (lj, lr) = l
      (hj, hr) = h
      (less.here(ys, k, j, (%Equal.sym(Cmp, Lk.Name.cmp(j, k), Ord.flip(Lk.Name.cmp(k, j)), O.name.flip(k, j)) : K.No(Cmp.is_eq(_)); %Equal.sym(Cmp, Lk.Name.cmp(k, j), LT{}, lj) : K.No(Cmp.is_eq(Ord.flip(_))); {==}), hj), less.all(rest, ys, k, lr, hr))

# names in their order are at most as many as the names that they are among
def pigeon(xs: La.Names(), +ys: La.Names(), o: La.Ord(xs), h: Within(xs, ys)) -> K.Yes(Nat.is_le(Sd.Names.len(xs), Sd.Names.len(ys))):
  match xs:
    case Nil{}:
      K.le.of_zero(Sd.Names.len(ys))
    case Con{+k, +rest}:
      (lo, +or) = o
      (hk, hr) = h
      L.le([Sd.Names.len(rest), Sd.Names.len(Less(ys, k)), Sd.Names.len(ys)], [L.F{L.V{0n}, L.V{1n}}, L.f.P6()], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, (pigeon(rest, Less(ys, k), or, less.all(rest, ys, k, S.lows(~La.Name(), ~Lk.Name.cmp, ~O.name.trans, rest, k, lo, or), hr)), (less.len(ys, k, hk), {==})))

def count.here(os: La.Ops(), +k: La.Name(), +n: Nat, e: {La.Count(os, k) == 1n+n : Nat}) -> K.Yes(La.Mem(La.Of(os), k)):
  match os:
    case Nil{}:
      K.ft(K.Yes(False{}), Equal.cong(Nat, Bool, m2 => Nat.is_eq(m2, 0n), 0n, 1n+n, e))
    case Con{+o, +rest}:
      +m = La.Count(rest, k)
      By.cmp(Lk.Name.cmp(k, La.Op.name(o)), c => @e2: {La.Pick(c, La.After(o, m), m) == 1n+n : Nat} -> K.Yes(Bool.or(Cmp.is_eq(c), La.Mem(La.Of(rest), k))), e2 => count.here(rest, k, n, e2), e2 => {==}, e2 => count.here(rest, k, n, e2))(e)

# one finds each name of the uses us
def look(zs: La.Uses(), +us: La.Uses(), +k: La.Name(), h: K.Yes(La.Mem(Lk.Uses.names(zs), k)), a: S.All(Lk.Use, zs, x => S.Has(~Lk.Use, ~Lk.Use.cmp, us, x))) -> K.Yes(Maybe.is_some(&2, Lk.Use, La.Look(us, k))):
  match zs:
    case Nil{}:
      K.ff(K.Yes(Maybe.is_some(&2, Lk.Use, La.Look(us, k))), h)
    case Con{Lk.Use{+j, +n}, +rest}:
      (a1, ar) = a
      By.bool.of(Cmp.is_eq(Lk.Name.cmp(k, j)), b => @h2: K.Yes(Bool.or(b, La.Mem(Lk.Uses.names(rest), k))) -> K.Yes(Maybe.is_some(&2, Lk.Use, La.Look(us, k))), eb => h2 => (%Equal.sym(La.Name(), k, j, Swalk_s.name.eq(k, j, W.is_eq.cmp(Lk.Name.cmp(k, j), eb))) : K.Yes(Maybe.is_some(&2, Lk.Use, La.Look(us, _))); %La.look.any(us, j, n) : K.Yes(Maybe.is_some(&2, Lk.Use, _)); %Equal.sym(Maybe<&2, Lk.Use>, Lk.Sorted.find(~Lk.Use, ~Lk.Use.cmp, us, Lk.Use{j, n}), Some{Lk.Use{j, n}}, a1) : K.Yes(Maybe.is_some(&2, Lk.Use, _)); {==}), eb => h2 => look(rest, us, k, h2, ar))(h)

def others.here(js: La.Names(), +os: La.Ops(), h: S.All(La.Name(), js, k => S.Has(~La.Name(), ~Lk.Name.cmp, Lk.Labels.others(La.Run(os)), k))) -> Within(js, La.Of(os)):
  match js:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      (hk, hr) = h
      ((+us = La.at.Run(os, k); By.nat.of(La.Count(os, k), n => @h2: K.Yes(Maybe.is_some(&2, Lk.Use, La.Seen(k, n))) -> K.Yes(La.Mem(La.Of(os), k)), e2 => h2 => K.ff(K.Yes(La.Mem(La.Of(os), k)), h2), p => e2 => h2 => count.here(os, k, p, e2))((%La.at.find(os, k) : K.Yes(Maybe.is_some(&2, Lk.Use, _)); look(us, us, k, {\{Nil: h3 => h3; \{Con: \{Lk.Use: j => _ => rest2 => h3 => Bo.or.r(Cmp.is_eq(Lk.Name.cmp(k, j)), La.Mem(Lk.Uses.names(rest2), k), h3); \{}}; \{}}} : @us2: La.Uses() -> @h3: K.Yes(La.Mem(Lk.Uses.rest(us2), k)) -> K.Yes(La.Mem(Lk.Uses.names(us2), k))}(us, By.bool(La.Late(La.Run(os), k), b => @e: {La.Also(b, k, None{}) == Some{k} : Maybe<&2, La.Name()>} -> K.Yes(b), e => {==}, e => Empty.absurd(K.Yes(False{}), {(%e : {\{None: Unit; \{Some: f0 => Empty; \{}}} : Maybe<&2, La.Name()> -> Type}(_); Unit{}) : Empty}))((%La.others.find(os, k) : {_ == Some{k} : Maybe<&2, La.Name()>}; hk))), S.self.all(~Lk.Use, ~Lk.Use.cmp, ~La.use.flip, ~La.use.trans, ~La.use.refl, us, La.at.is(os, La.Cell(k))))))), others.here(rest, os, hr))

def of.len(os: La.Ops()) -> {Sd.Names.len(La.Of(os)) == List.length(&2, La.Op, os) : Nat}:
  match os:
    case Nil{}:
      {==}
    case Con{head, tail}:
      %of.len(tail) :
        {Sd.Names.len(La.Of(head <> tail)) == 1n+_ : Nat}
      {==}

# The objects of a program
# ------------------------

# how many labels they name
def Labs(ps: List<&2, Nb.Part>) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{Nb.Part{_, o}, rest}:
      Nat.add(Sc.count.labels(o), Labs(rest))
