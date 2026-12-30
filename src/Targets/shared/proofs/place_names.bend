import Base
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/u32_group.bend as Gr
import ../place.bend as Pl
import ./place_laws.bend as La

# The places of names
# ===================
#
# The tree gives each name the place that a running sum gives it (run.is), and still does so after a new size of one part
# (set.is).

def Key() -> Data:
  List<&2, Word(8n)>

def place.none(i: Maybe<&2, Nat>, -at: U32, -t: Pl.Sums) ->
  {Maybe.is_none(&2, Nat, i) == Maybe.is_none(&2, U32, Pl.Places.place(i, at, t)) : Bool}:
  match i:
    case None{}: {==}
    case Some{_}: {==}

def slot.none(p: Pl.Places, k: Key(), -at: U32) ->
  {Maybe.is_none(&2, Nat, Pl.Places.slot(p, k)) == Maybe.is_none(&2, U32, Pl.Places.get(p, k, at)) : Bool}:
  match p:
    case Pl.Places{ks, t}: place.none(Nm.Trie.get(Nat, k, ks), at, t)

# Parallel insertions give a slot table and a plain set the same domain.
type Domain<-p: Pl.Places, -t: Nm.Trie<Unit>> is Data:
  Domain.none{ps: {Pl.Places.none() == p : Pl.Places}, keys: {Nm.Trie.empty{} == t : Nm.Trie<Unit>}}
  Domain.add{q: Pl.Places, s: Nm.Trie<Unit>, j: Key(), n: U32, prev: Domain<q, s>,
    ps: {Pl.Places.add(q, j, n) == p : Pl.Places}, keys: {Nm.Trie.set(Unit, j, Some{Unit{}}, s) == t : Nm.Trie<Unit>}}

def Same(-p: Pl.Places, -t: Nm.Trie<Unit>, -k: Key()) -> Data:
  {Maybe.is_none(&2, Nat, Pl.Places.slot(p, k)) == Maybe.is_none(&2, Unit, Nm.Trie.get(Unit, k, t)) : Bool}

def same.add(b: Bool, p: Pl.Places, +t: Nm.Trie<Unit>, +k: Key(), +j: Key(), +n: U32,
  +e: {Sd.Name.is_eq(k, j) == b : Bool}, h: Same(p, t, k)) ->
  Same(Pl.Places.add(p, j, n), Nm.Trie.set(Unit, j, Some{Unit{}}, t), k):
  match b p:
    case True{} Pl.Places{+ks, +s}:
      +i = Pl.Sums.count(s)
      %Equal.sym(Key(), k, j, Np.name.eq(k, j, e)) : Same(Pl.Places.add(Pl.Places{ks, s}, j, n), Nm.Trie.set(Unit, j, Some{Unit{}}, t), _)
      %Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, j, Nm.Trie.set(Nat, j, Some{i}, ks)), Some{i}, Np.get.same(Nat, j, Some{i}, ks)) :
        {Maybe.is_none(&2, Nat, _) == Maybe.is_none(&2, Unit, Nm.Trie.get(Unit, j, Nm.Trie.set(Unit, j, Some{Unit{}}, t))) : Bool}
      %Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, j, Nm.Trie.set(Unit, j, Some{Unit{}}, t)), Some{Unit{}}, Np.get.same(Unit, j, Some{Unit{}}, t)) :
        {False{} == Maybe.is_none(&2, Unit, _) : Bool}
      {==}
    case False{} Pl.Places{+ks, +s}:
      +i = Pl.Sums.count(s)
      %Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, k, Nm.Trie.set(Nat, j, Some{i}, ks)), Nm.Trie.get(Nat, k, ks), Np.get.other(Nat, k, j, Some{i}, ks, e)) :
        {Maybe.is_none(&2, Nat, _) == Maybe.is_none(&2, Unit, Nm.Trie.get(Unit, k, Nm.Trie.set(Unit, j, Some{Unit{}}, t))) : Bool}
      %Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, k, Nm.Trie.set(Unit, j, Some{Unit{}}, t)), Nm.Trie.get(Unit, k, t), Np.get.other(Unit, k, j, Some{Unit{}}, t, e)) :
        {Maybe.is_none(&2, Nat, Nm.Trie.get(Nat, k, ks)) == Maybe.is_none(&2, Unit, _) : Bool}
      h

def domain.same(-p: Pl.Places, -t: Nm.Trie<Unit>, +k: Key(), h: Domain<p, t>) -> Same(p, t, k):
  match h:
    case Domain.none{a, b}:
      %a : Same(_, t, k)
      %b : Same(Pl.Places.none(), _, k)
      {==}
    case Domain.add{+q, +s, +j, +n, prev, a, b}:
      %a : Same(_, t, k)
      %b : Same(Pl.Places.add(q, j, n), _, k)
      same.add(Sd.Name.is_eq(k, j), q, s, k, j, n, {==}, domain.same(q, s, k, prev))

def Parts() -> Data:
  List<&2, Pl.Part>

# the places of the parts ps, from the place at on
def Run(ps: Parts(), +at: U32, t: Nm.Trie<U32>) -> Nm.Trie<U32>:
  match ps:
    case Nil{}:
      t
    case Con{Pl.Part{k, n}, rest}:
      Run(rest, U32.add(at, n), Nm.Trie.set(U32, k, Some{at}, t))

def Below(i: Maybe<&2, Nat>, c: Nat) -> Data:
  match i:
    case None{}:
      Unit
    case Some{j}:
      {Nat.is_lt(j, c) == True{} : Bool}

# One part more
# -------------

def len.add(+t: Pl.Sums, +n: U32, +h: La.Ok(t)) -> {Pl.Sums.count(Pl.Sums.add(t, n)) == 1n+Pl.Sums.count(t) : Nat}:
  %Equal.sym(Nat, Pl.Sums.count(Pl.Sums.add(t, n)), K.len(U32, La.Flat(Pl.Sums.add(t, n))), La.count.is(Pl.Sums.add(t, n), La.ok.add(t, n, h))) : {_ == 1n+Pl.Sums.count(t) : Nat}
  %Equal.sym(La.Xs(), La.Flat(Pl.Sums.add(t, n)), K.app(U32, La.Flat(t), [n]), La.flat.add(t, n)) : {K.len(U32, _) == 1n+Pl.Sums.count(t) : Nat}
  %Equal.sym(Nat, K.len(U32, K.app(U32, La.Flat(t), [n])), Nat.add(K.len(U32, La.Flat(t)), 1n), K.len.app(U32, La.Flat(t), [n])) : {_ == 1n+Pl.Sums.count(t) : Nat}
  %La.count.is(t, h) : {Nat.add(_, 1n) == 1n+Pl.Sums.count(t) : Nat}
  %Equal.sym(Nat, Nat.add(Pl.Sums.count(t), 1n), 1n+Nat.add(Pl.Sums.count(t), 0n), K.add.succ(Pl.Sums.count(t), 0n)) : {_ == 1n+Pl.Sums.count(t) : Nat}
  Equal.cong(Nat, Nat, m => 1n+m, Nat.add(Pl.Sums.count(t), 0n), Pl.Sums.count(t), K.add.zero(Pl.Sums.count(t)))

def total.add(+t: Pl.Sums, +n: U32, +h: La.Ok(t)) -> {Pl.Sums.total(Pl.Sums.add(t, n)) == U32.add(Pl.Sums.total(t), n) : U32}:
  %Equal.sym(U32, Pl.Sums.total(Pl.Sums.add(t, n)), La.Sum(La.Flat(Pl.Sums.add(t, n))), La.total.is(Pl.Sums.add(t, n), La.ok.add(t, n, h))) : {_ == U32.add(Pl.Sums.total(t), n) : U32}
  %Equal.sym(La.Xs(), La.Flat(Pl.Sums.add(t, n)), K.app(U32, La.Flat(t), [n]), La.flat.add(t, n)) : {La.Sum(_) == U32.add(Pl.Sums.total(t), n) : U32}
  %Equal.sym(U32, La.Sum(K.app(U32, La.Flat(t), [n])), U32.add(La.Sum(La.Flat(t)), U32.add(n, 0)), La.sum.app(La.Flat(t), [n])) : {_ == U32.add(Pl.Sums.total(t), n) : U32}
  %La.total.is(t, h) : {U32.add(_, U32.add(n, 0)) == U32.add(Pl.Sums.total(t), n) : U32}
  Equal.cong(U32, U32, m => U32.add(Pl.Sums.total(t), m), U32.add(n, 0), n, Gr.zero(n))

# a part that comes later does not move the part j
def at.old(+t: Pl.Sums, +n: U32, +j: Nat, +h: La.Ok(t), +b: {Nat.is_lt(j, Pl.Sums.count(t)) == True{} : Bool}) -> {Pl.Sums.at(Pl.Sums.add(t, n), j) == Pl.Sums.at(t, j) : U32}:
  %Equal.sym(U32, Pl.Sums.at(Pl.Sums.add(t, n), j), La.Upto(La.Flat(Pl.Sums.add(t, n)), j), La.at.is(Pl.Sums.add(t, n), j, La.ok.add(t, n, h))) : {_ == Pl.Sums.at(t, j) : U32}
  %Equal.sym(La.Xs(), La.Flat(Pl.Sums.add(t, n)), K.app(U32, La.Flat(t), [n]), La.flat.add(t, n)) : {La.Upto(_, j) == Pl.Sums.at(t, j) : U32}
  %Equal.sym(U32, Pl.Sums.at(t, j), La.Upto(La.Flat(t), j), La.at.is(t, j, h)) : {La.Upto(K.app(U32, La.Flat(t), [n]), j) == _ : U32}
  La.upto.lo(La.Flat(t), [n], j, (%La.count.is(t, h) : {Nat.is_lt(j, _) == True{} : Bool}; b))

def upto.end(+xs: La.Xs(), +n: U32) -> {La.Upto(K.app(U32, xs, [n]), K.len(U32, xs)) == La.Sum(xs) : U32}:
  +l = K.len(U32, xs)
  %Equal.sym(U32, La.Upto(K.app(U32, xs, [n]), l), U32.add(La.Sum(xs), La.Upto([n], Nat.sub(l, l))), La.upto.hi(xs, [n], l, U321.lt.no(l, l, K.le.refl(l)))) : {_ == La.Sum(xs) : U32}
  %K.add.zero(l) : {U32.add(La.Sum(xs), La.Upto([n], Nat.sub(_, l))) == La.Sum(xs) : U32}
  %Equal.sym(Nat, Nat.sub(Nat.add(l, 0n), l), 0n, K.sub.add(l, 0n)) : {U32.add(La.Sum(xs), La.Upto([n], _)) == La.Sum(xs) : U32}
  Gr.zero(La.Sum(xs))

# and it is where the others end
def at.new(+t: Pl.Sums, +n: U32, +h: La.Ok(t)) -> {Pl.Sums.at(Pl.Sums.add(t, n), Pl.Sums.count(t)) == Pl.Sums.total(t) : U32}:
  %Equal.sym(U32, Pl.Sums.at(Pl.Sums.add(t, n), Pl.Sums.count(t)), La.Upto(La.Flat(Pl.Sums.add(t, n)), Pl.Sums.count(t)), La.at.is(Pl.Sums.add(t, n), Pl.Sums.count(t), La.ok.add(t, n, h))) : {_ == Pl.Sums.total(t) : U32}
  %Equal.sym(La.Xs(), La.Flat(Pl.Sums.add(t, n)), K.app(U32, La.Flat(t), [n]), La.flat.add(t, n)) : {La.Upto(_, Pl.Sums.count(t)) == Pl.Sums.total(t) : U32}
  %Equal.sym(Nat, Pl.Sums.count(t), K.len(U32, La.Flat(t)), La.count.is(t, h)) : {La.Upto(K.app(U32, La.Flat(t), [n]), _) == Pl.Sums.total(t) : U32}
  %Equal.sym(U32, Pl.Sums.total(t), La.Sum(La.Flat(t)), La.total.is(t, h)) : {La.Upto(K.app(U32, La.Flat(t), [n]), K.len(U32, La.Flat(t))) == _ : U32}
  upto.end(La.Flat(t), n)

# The running sum
# ---------------

def place.old(i: Maybe<&2, Nat>, +at: U32, +t: Pl.Sums, +n: U32, +h: La.Ok(t), b: Below(i, Pl.Sums.count(t))) -> {Pl.Places.place(i, at, Pl.Sums.add(t, n)) == Pl.Places.place(i, at, t) : Maybe<&2, U32>}:
  match i b:
    case None{} _:
      {==}
    case Some{+j} +b0:
      Equal.cong(U32, Maybe<&2, U32>, x => Some{U32.add(at, x)}, Pl.Sums.at(Pl.Sums.add(t, n), j), Pl.Sums.at(t, j), at.old(t, n, j, h, b0))

def below.more(i: Maybe<&2, Nat>, +c: Nat, b: Below(i, c)) -> Below(i, 1n+c):
  match i b:
    case None{} _:
      Unit{}
    case Some{+j} b0:
      K.lt.succ(j, c, b0)

def lt.next(+n: Nat) -> {Nat.is_lt(n, 1n+n) == True{} : Bool}:
  K.le.lt(n, 1n+n, K.le.refl(1n+n))

# what the name k has, before and after the part j of the size n
def Now(+ks: Nm.Trie<Nat>, +t: Pl.Sums, +r: Nm.Trie<U32>, +at: U32, +k: Key()) -> Data:
  K.P2({Pl.Places.place(Nm.Trie.get(Nat, k, ks), at, t) == Nm.Trie.get(U32, k, r) : Maybe<&2, U32>}, Below(Nm.Trie.get(Nat, k, ks), Pl.Sums.count(t)))

def now.here(+ks: Nm.Trie<Nat>, +t: Pl.Sums, +r: Nm.Trie<U32>, +at: U32, +j: Key(), +n: U32, +h: La.Ok(t)) ->
  Now(Nm.Trie.set(Nat, j, Some{Pl.Sums.count(t)}, ks), Pl.Sums.add(t, n), Nm.Trie.set(U32, j, Some{U32.add(at, Pl.Sums.total(t))}, r), at, j):
  +e = Np.get.same(Nat, j, Some{Pl.Sums.count(t)}, ks)
  +e1 : {Pl.Places.place(Nm.Trie.get(Nat, j, Nm.Trie.set(Nat, j, Some{Pl.Sums.count(t)}, ks)), at, Pl.Sums.add(t, n)) == Nm.Trie.get(U32, j, Nm.Trie.set(U32, j, Some{U32.add(at, Pl.Sums.total(t))}, r)) : Maybe<&2, U32>} =
    (%Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, j, Nm.Trie.set(Nat, j, Some{Pl.Sums.count(t)}, ks)), Some{Pl.Sums.count(t)}, e) : {Pl.Places.place(_, at, Pl.Sums.add(t, n)) == Nm.Trie.get(U32, j, Nm.Trie.set(U32, j, Some{U32.add(at, Pl.Sums.total(t))}, r)) : Maybe<&2, U32>};
     %Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, j, Nm.Trie.set(U32, j, Some{U32.add(at, Pl.Sums.total(t))}, r)), Some{U32.add(at, Pl.Sums.total(t))}, Np.get.same(U32, j, Some{U32.add(at, Pl.Sums.total(t))}, r)) : {Pl.Places.place(Some{Pl.Sums.count(t)}, at, Pl.Sums.add(t, n)) == _ : Maybe<&2, U32>};
     Equal.cong(U32, Maybe<&2, U32>, x => Some{U32.add(at, x)}, Pl.Sums.at(Pl.Sums.add(t, n), Pl.Sums.count(t)), Pl.Sums.total(t), at.new(t, n, h)))
  +e2 : Below(Nm.Trie.get(Nat, j, Nm.Trie.set(Nat, j, Some{Pl.Sums.count(t)}, ks)), Pl.Sums.count(Pl.Sums.add(t, n))) =
    (%Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, j, Nm.Trie.set(Nat, j, Some{Pl.Sums.count(t)}, ks)), Some{Pl.Sums.count(t)}, e) : Below(_, Pl.Sums.count(Pl.Sums.add(t, n)));
     %Equal.sym(Nat, Pl.Sums.count(Pl.Sums.add(t, n)), 1n+Pl.Sums.count(t), len.add(t, n, h)) : Below(Some{Pl.Sums.count(t)}, _);
     lt.next(Pl.Sums.count(t)))
  (e1, e2)

def now.other(+ks: Nm.Trie<Nat>, +t: Pl.Sums, +r: Nm.Trie<U32>, +at: U32, +k: Key(), +j: Key(), +n: U32, +h: La.Ok(t), +e: {Sd.Name.is_eq(k, j) == False{} : Bool},
  p: {Pl.Places.place(Nm.Trie.get(Nat, k, ks), at, t) == Nm.Trie.get(U32, k, r) : Maybe<&2, U32>}, +q: Below(Nm.Trie.get(Nat, k, ks), Pl.Sums.count(t))) ->
  Now(Nm.Trie.set(Nat, j, Some{Pl.Sums.count(t)}, ks), Pl.Sums.add(t, n), Nm.Trie.set(U32, j, Some{U32.add(at, Pl.Sums.total(t))}, r), at, k):
  +g = Np.get.other(Nat, k, j, Some{Pl.Sums.count(t)}, ks, e)
  +e1 : {Pl.Places.place(Nm.Trie.get(Nat, k, Nm.Trie.set(Nat, j, Some{Pl.Sums.count(t)}, ks)), at, Pl.Sums.add(t, n)) == Nm.Trie.get(U32, k, Nm.Trie.set(U32, j, Some{U32.add(at, Pl.Sums.total(t))}, r)) : Maybe<&2, U32>} =
    (%Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, k, Nm.Trie.set(Nat, j, Some{Pl.Sums.count(t)}, ks)), Nm.Trie.get(Nat, k, ks), g) : {Pl.Places.place(_, at, Pl.Sums.add(t, n)) == Nm.Trie.get(U32, k, Nm.Trie.set(U32, j, Some{U32.add(at, Pl.Sums.total(t))}, r)) : Maybe<&2, U32>};
     %Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, k, Nm.Trie.set(U32, j, Some{U32.add(at, Pl.Sums.total(t))}, r)), Nm.Trie.get(U32, k, r), Np.get.other(U32, k, j, Some{U32.add(at, Pl.Sums.total(t))}, r, e)) : {Pl.Places.place(Nm.Trie.get(Nat, k, ks), at, Pl.Sums.add(t, n)) == _ : Maybe<&2, U32>};
     Equal.trans(Maybe<&2, U32>, Pl.Places.place(Nm.Trie.get(Nat, k, ks), at, Pl.Sums.add(t, n)), Pl.Places.place(Nm.Trie.get(Nat, k, ks), at, t), Nm.Trie.get(U32, k, r), place.old(Nm.Trie.get(Nat, k, ks), at, t, n, h, q), p))
  +e2 : Below(Nm.Trie.get(Nat, k, Nm.Trie.set(Nat, j, Some{Pl.Sums.count(t)}, ks)), Pl.Sums.count(Pl.Sums.add(t, n))) =
    (%Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, k, Nm.Trie.set(Nat, j, Some{Pl.Sums.count(t)}, ks)), Nm.Trie.get(Nat, k, ks), g) : Below(_, Pl.Sums.count(Pl.Sums.add(t, n)));
     %Equal.sym(Nat, Pl.Sums.count(Pl.Sums.add(t, n)), 1n+Pl.Sums.count(t), len.add(t, n, h)) : Below(Nm.Trie.get(Nat, k, ks), _);
     below.more(Nm.Trie.get(Nat, k, ks), Pl.Sums.count(t), q))
  (e1, e2)

def now.if(b: Bool, +ks: Nm.Trie<Nat>, +t: Pl.Sums, +r: Nm.Trie<U32>, +at: U32, +k: Key(), +j: Key(), +n: U32, +h: La.Ok(t), e: {Sd.Name.is_eq(k, j) == b : Bool}, w: Now(ks, t, r, at, k)) ->
  Now(Nm.Trie.set(Nat, j, Some{Pl.Sums.count(t)}, ks), Pl.Sums.add(t, n), Nm.Trie.set(U32, j, Some{U32.add(at, Pl.Sums.total(t))}, r), at, k):
  match b:
    case True{}:
      %Equal.sym(Key(), k, j, Np.name.eq(k, j, e)) : Now(Nm.Trie.set(Nat, j, Some{Pl.Sums.count(t)}, ks), Pl.Sums.add(t, n), Nm.Trie.set(U32, j, Some{U32.add(at, Pl.Sums.total(t))}, r), at, _)
      now.here(ks, t, r, at, j, n, h)
    case False{}:
      (p, q) = w
      now.other(ks, t, r, at, k, j, n, h, e, p, q)

def run.go(ps: Parts(), +ks: Nm.Trie<Nat>, +t: Pl.Sums, +r: Nm.Trie<U32>, +at: U32, +k: Key(), +h: La.Ok(t), +w: Now(ks, t, r, at, k)) ->
  {Pl.Places.get(Pl.Places.adds(ps, Pl.Places{ks, t}), k, at) == Nm.Trie.get(U32, k, Run(ps, U32.add(at, Pl.Sums.total(t)), r)) : Maybe<&2, U32>}:
  match ps:
    case Nil{}:
      K.p2.fst({Pl.Places.place(Nm.Trie.get(Nat, k, ks), at, t) == Nm.Trie.get(U32, k, r) : Maybe<&2, U32>}, Below(Nm.Trie.get(Nat, k, ks), Pl.Sums.count(t)), w)
    case Con{Pl.Part{+j, +n}, +rest}:
      +r1 = Nm.Trie.set(U32, j, Some{U32.add(at, Pl.Sums.total(t))}, r)
      %Equal.sym(U32, U32.add(U32.add(at, Pl.Sums.total(t)), n), U32.add(at, U32.add(Pl.Sums.total(t), n)), La.add.assoc(at, Pl.Sums.total(t), n)) : {Pl.Places.get(Pl.Places.adds(rest, Pl.Places{Nm.Trie.set(Nat, j, Some{Pl.Sums.count(t)}, ks), Pl.Sums.add(t, n)}), k, at) == Nm.Trie.get(U32, k, Run(rest, _, r1)) : Maybe<&2, U32>}
      %total.add(t, n, h) : {Pl.Places.get(Pl.Places.adds(rest, Pl.Places{Nm.Trie.set(Nat, j, Some{Pl.Sums.count(t)}, ks), Pl.Sums.add(t, n)}), k, at) == Nm.Trie.get(U32, k, Run(rest, U32.add(at, _), r1)) : Maybe<&2, U32>}
      run.go(rest, Nm.Trie.set(Nat, j, Some{Pl.Sums.count(t)}, ks), Pl.Sums.add(t, n), r1, at, k, La.ok.add(t, n, h), now.if(Sd.Name.is_eq(k, j), ks, t, r, at, k, j, n, h, {==}, w))

# LAW: each name has the place that a running sum gives it
def run.is(+ps: Parts(), +at: U32, +k: Key()) -> {Pl.Places.get(Pl.Places.adds(ps, Pl.Places.none()), k, at) == Nm.Trie.get(U32, k, Run(ps, at, Nm.Trie.empty{})) : Maybe<&2, U32>}:
  %Gr.zero(at) : {Pl.Places.get(Pl.Places.adds(ps, Pl.Places.none()), k, at) == Nm.Trie.get(U32, k, Run(ps, _, Nm.Trie.empty{})) : Maybe<&2, U32>}
  run.go(ps, Nm.Trie.empty{}, Pl.Sums.none{}, Nm.Trie.empty{}, at, k, Unit{}, ({==}, Unit{}))

# A new size
# ----------

def len.put(xs: La.Xs(), i: Nat, +n: U32) -> {K.len(U32, La.Put(xs, i, n)) == K.len(U32, xs) : Nat}:
  match xs i:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{+x, +rest} 1n++p:
      Equal.cong(Nat, Nat, m => 1n+m, K.len(U32, La.Put(rest, p, n)), K.len(U32, rest), len.put(rest, p, n))

# u is t, but the part j has the size n
def Sized(+t: Pl.Sums, +u: Pl.Sums, +j: Nat, +n: U32) -> Data:
  K.P2({La.Flat(u) == La.Put(La.Flat(t), j, n) : La.Xs()}, {Nat.is_lt(j, Pl.Sums.count(t)) == True{} : Bool})

def sized.count(+t: Pl.Sums, +u: Pl.Sums, +j: Nat, +n: U32, +h: La.Ok(t), +g: La.Ok(u), e: {La.Flat(u) == La.Put(La.Flat(t), j, n) : La.Xs()}) -> {Pl.Sums.count(u) == Pl.Sums.count(t) : Nat}:
  %Equal.sym(Nat, Pl.Sums.count(u), K.len(U32, La.Flat(u)), La.count.is(u, g)) : {_ == Pl.Sums.count(t) : Nat}
  %Equal.sym(Nat, Pl.Sums.count(t), K.len(U32, La.Flat(t)), La.count.is(t, h)) : {K.len(U32, La.Flat(u)) == _ : Nat}
  %Equal.sym(La.Xs(), La.Flat(u), La.Put(La.Flat(t), j, n), e) : {K.len(U32, _) == K.len(U32, La.Flat(t)) : Nat}
  len.put(La.Flat(t), j, n)

def sized.add(+t: Pl.Sums, +u: Pl.Sums, +j: Nat, +n: U32, +m: U32, +h: La.Ok(t), e: {La.Flat(u) == La.Put(La.Flat(t), j, n) : La.Xs()}, +b: {Nat.is_lt(j, Pl.Sums.count(t)) == True{} : Bool}) ->
  Sized(Pl.Sums.add(t, m), Pl.Sums.add(u, m), j, n):
  +e1 : {La.Flat(Pl.Sums.add(u, m)) == La.Put(La.Flat(Pl.Sums.add(t, m)), j, n) : La.Xs()} =
    (%Equal.sym(La.Xs(), La.Flat(Pl.Sums.add(u, m)), K.app(U32, La.Flat(u), [m]), La.flat.add(u, m)) : {_ == La.Put(La.Flat(Pl.Sums.add(t, m)), j, n) : La.Xs()};
     %Equal.sym(La.Xs(), La.Flat(Pl.Sums.add(t, m)), K.app(U32, La.Flat(t), [m]), La.flat.add(t, m)) : {K.app(U32, La.Flat(u), [m]) == La.Put(_, j, n) : La.Xs()};
     %Equal.sym(La.Xs(), La.Flat(u), La.Put(La.Flat(t), j, n), e) : {K.app(U32, _, [m]) == La.Put(K.app(U32, La.Flat(t), [m]), j, n) : La.Xs()};
     Equal.sym(La.Xs(), La.Put(K.app(U32, La.Flat(t), [m]), j, n), K.app(U32, La.Put(La.Flat(t), j, n), [m]),
       La.put.lo(La.Flat(t), [m], j, n, (%La.count.is(t, h) : {Nat.is_lt(j, _) == True{} : Bool}; b))))
  +e2 : {Nat.is_lt(j, Pl.Sums.count(Pl.Sums.add(t, m))) == True{} : Bool} =
    (%Equal.sym(Nat, Pl.Sums.count(Pl.Sums.add(t, m)), 1n+Pl.Sums.count(t), len.add(t, m, h)) : {Nat.is_lt(j, _) == True{} : Bool};
     K.lt.succ(j, Pl.Sums.count(t), b))
  (e1, e2)

def place.set(i: Maybe<&2, Nat>, +at: U32, +t: Pl.Sums, +u: Pl.Sums, +j: Nat, +n: U32, +h: La.Ok(t), +g: La.Ok(u), +e: {La.Flat(u) == La.Put(La.Flat(t), j, n) : La.Xs()}) ->
  {Pl.Places.place(i, at, Pl.Sums.set(t, j, n)) == Pl.Places.place(i, at, u) : Maybe<&2, U32>}:
  match i:
    case None{}:
      {==}
    case Some{+l}:
      %Equal.sym(U32, Pl.Sums.at(Pl.Sums.set(t, j, n), l), La.Upto(La.Flat(Pl.Sums.set(t, j, n)), l), La.at.is(Pl.Sums.set(t, j, n), l, La.ok.set(t, j, n, h))) : {Some{U32.add(at, _)} == Some{U32.add(at, Pl.Sums.at(u, l))} : Maybe<&2, U32>}
      %Equal.sym(U32, Pl.Sums.at(u, l), La.Upto(La.Flat(u), l), La.at.is(u, l, g)) : {Some{U32.add(at, La.Upto(La.Flat(Pl.Sums.set(t, j, n)), l))} == Some{U32.add(at, _)} : Maybe<&2, U32>}
      %Equal.sym(La.Xs(), La.Flat(u), La.Put(La.Flat(t), j, n), e) : {Some{U32.add(at, La.Upto(La.Flat(Pl.Sums.set(t, j, n)), l))} == Some{U32.add(at, La.Upto(_, l))} : Maybe<&2, U32>}
      %Equal.sym(La.Xs(), La.Flat(Pl.Sums.set(t, j, n)), La.Put(La.Flat(t), j, n), La.set.is(t, j, n, h)) : {Some{U32.add(at, La.Upto(_, l))} == Some{U32.add(at, La.Upto(La.Put(La.Flat(t), j, n), l))} : Maybe<&2, U32>}
      {==}

# none of the parts ps has the name k
def Absent(ps: Parts(), +k: Key()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Pl.Part{j, _}, rest}:
      K.P2({Sd.Name.is_eq(k, j) == False{} : Bool}, Absent(rest, k))

def set.go(ps: Parts(), +ks: Nm.Trie<Nat>, +t: Pl.Sums, +u: Pl.Sums, +j: Nat, +q: Key(), +n: U32, +at: U32, +k: Key(), +h: La.Ok(t), +g: La.Ok(u), +e: {Nm.Trie.get(Nat, q, ks) == Some{j} : Maybe<&2, Nat>},
  +a: Absent(ps, q), +w: Sized(t, u, j, n)) -> {Pl.Places.get(Pl.Places.set(Pl.Places.adds(ps, Pl.Places{ks, t}), q, n), k, at) == Pl.Places.get(Pl.Places.adds(ps, Pl.Places{ks, u}), k, at) : Maybe<&2, U32>}:
  match ps a w:
    case Nil{} _ Tuple{+e1, _}:
      %Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, q, ks), Some{j}, e) : {Pl.Places.get(Pl.Places.sized(_, ks, t, n), k, at) == Pl.Places.place(Nm.Trie.get(Nat, k, ks), at, u) : Maybe<&2, U32>}
      place.set(Nm.Trie.get(Nat, k, ks), at, t, u, j, n, h, g, e1)
    case Con{Pl.Part{+l, +m}, +rest} Tuple{+ne, +a1} Tuple{+e1, +b}:
      +ks1 = Nm.Trie.set(Nat, l, Some{Pl.Sums.count(t)}, ks)
      %Equal.sym(Nat, Pl.Sums.count(u), Pl.Sums.count(t), sized.count(t, u, j, n, h, g, e1)) :
        {Pl.Places.get(Pl.Places.set(Pl.Places.adds(rest, Pl.Places{ks1, Pl.Sums.add(t, m)}), q, n), k, at) == Pl.Places.get(Pl.Places.adds(rest, Pl.Places{Nm.Trie.set(Nat, l, Some{_}, ks), Pl.Sums.add(u, m)}), k, at) : Maybe<&2, U32>}
      set.go(rest, ks1, Pl.Sums.add(t, m), Pl.Sums.add(u, m), j, q, n, at, k, La.ok.add(t, m, h), La.ok.add(u, m, g),
        Equal.trans(Maybe<&2, Nat>, Nm.Trie.get(Nat, q, ks1), Nm.Trie.get(Nat, q, ks), Some{j}, Np.get.other(Nat, q, l, Some{Pl.Sums.count(t)}, ks, ne), e), a1, sized.add(t, u, j, n, m, h, e1, b))

def put.end(xs: La.Xs(), +m: U32, +n: U32) -> {K.app(U32, xs, [n]) == La.Put(K.app(U32, xs, [m]), K.len(U32, xs), n) : La.Xs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(La.Xs(), La.Xs(), s => Con{x, s}, K.app(U32, rest, [n]), La.Put(K.app(U32, rest, [m]), K.len(U32, rest), n), put.end(rest, m, n))

def sized.new(+t: Pl.Sums, +m: U32, +n: U32, +h: La.Ok(t)) -> Sized(Pl.Sums.add(t, m), Pl.Sums.add(t, n), Pl.Sums.count(t), n):
  +e1 : {La.Flat(Pl.Sums.add(t, n)) == La.Put(La.Flat(Pl.Sums.add(t, m)), Pl.Sums.count(t), n) : La.Xs()} =
    (%Equal.sym(La.Xs(), La.Flat(Pl.Sums.add(t, n)), K.app(U32, La.Flat(t), [n]), La.flat.add(t, n)) : {_ == La.Put(La.Flat(Pl.Sums.add(t, m)), Pl.Sums.count(t), n) : La.Xs()};
     %Equal.sym(La.Xs(), La.Flat(Pl.Sums.add(t, m)), K.app(U32, La.Flat(t), [m]), La.flat.add(t, m)) : {K.app(U32, La.Flat(t), [n]) == La.Put(_, Pl.Sums.count(t), n) : La.Xs()};
     %Equal.sym(Nat, Pl.Sums.count(t), K.len(U32, La.Flat(t)), La.count.is(t, h)) : {K.app(U32, La.Flat(t), [n]) == La.Put(K.app(U32, La.Flat(t), [m]), _, n) : La.Xs()};
     put.end(La.Flat(t), m, n))
  +e2 : {Nat.is_lt(Pl.Sums.count(t), Pl.Sums.count(Pl.Sums.add(t, m))) == True{} : Bool} =
    (%Equal.sym(Nat, Pl.Sums.count(Pl.Sums.add(t, m)), 1n+Pl.Sums.count(t), len.add(t, m, h)) : {Nat.is_lt(Pl.Sums.count(t), _) == True{} : Bool}; lt.next(Pl.Sums.count(t)))
  (e1, e2)

def set.at(ps: Parts(), +ks: Nm.Trie<Nat>, +t: Pl.Sums, +q: Key(), +m: U32, +n: U32, +rest: Parts(), +at: U32, +k: Key(), +h: La.Ok(t), +a: Absent(rest, q)) ->
  {Pl.Places.get(Pl.Places.set(Pl.Places.adds(K.app(Pl.Part, ps, Con{Pl.Part{q, m}, rest}), Pl.Places{ks, t}), q, n), k, at) == Pl.Places.get(Pl.Places.adds(K.app(Pl.Part, ps, Con{Pl.Part{q, n}, rest}), Pl.Places{ks, t}), k, at) : Maybe<&2, U32>}:
  match ps:
    case Nil{}:
      set.go(rest, Nm.Trie.set(Nat, q, Some{Pl.Sums.count(t)}, ks), Pl.Sums.add(t, m), Pl.Sums.add(t, n), Pl.Sums.count(t), q, n, at, k, La.ok.add(t, m, h), La.ok.add(t, n, h), Np.get.same(Nat, q, Some{Pl.Sums.count(t)}, ks), a, sized.new(t, m, n, h))
    case Con{Pl.Part{+l, +x}, +more}:
      set.at(more, Nm.Trie.set(Nat, l, Some{Pl.Sums.count(t)}, ks), Pl.Sums.add(t, x), q, m, n, rest, at, k, La.ok.add(t, x, h), a)

# LAW: after a new size n of the part q, each name has the place that it has when the parts are made anew with that size
def set.is(+ps: Parts(), +q: Key(), +m: U32, +n: U32, +rest: Parts(), +at: U32, +k: Key(), a: Absent(rest, q)) ->
  {Pl.Places.get(Pl.Places.set(Pl.Places.adds(K.app(Pl.Part, ps, Con{Pl.Part{q, m}, rest}), Pl.Places.none()), q, n), k, at) == Nm.Trie.get(U32, k, Run(K.app(Pl.Part, ps, Con{Pl.Part{q, n}, rest}), at, Nm.Trie.empty{})) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Pl.Places.get(Pl.Places.set(Pl.Places.adds(K.app(Pl.Part, ps, Con{Pl.Part{q, m}, rest}), Pl.Places.none()), q, n), k, at),
    Pl.Places.get(Pl.Places.adds(K.app(Pl.Part, ps, Con{Pl.Part{q, n}, rest}), Pl.Places.none()), k, at),
    Nm.Trie.get(U32, k, Run(K.app(Pl.Part, ps, Con{Pl.Part{q, n}, rest}), at, Nm.Trie.empty{})),
    set.at(ps, Nm.Trie.empty{}, Pl.Sums.none{}, q, m, n, rest, at, k, Unit{}, a), run.is(K.app(Pl.Part, ps, Con{Pl.Part{q, n}, rest}), at, k))
