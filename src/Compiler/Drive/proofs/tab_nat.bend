# Drive: how many words the values that a block captures have
# ===========================================================
#
# A captured value has a word of the cell, and its own words (D.Held.size). It comes from
# a symbol of the state, whose value is in the list that K holds, or is part of a value
# there: so the captured values have at most as many words as that list.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ./den.bend as D
import ./rel.bend as R
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/lin.bend as L
import ../../../Shared/proofs/arith.bend as A
import ./terms.bend as Te

# Numbers
# -------

def Le(-a: Nat, -b: Nat) -> Data:
  K1.Yes(Nat.is_le(a, b))

def le.from(-a: Nat, -b: Nat, -c: Nat, e: {a == b : Nat}, h: Le(b, c)) -> Le(a, c):
  %Equal.sym(Nat, a, b, e) : Le(_, c)
  h

# Words
# -----

# the words of a list whose values are captured
def cost(xs: Cd.Val) -> Nat:
  Sp.Val.words(xs, True{})

def own(v: Cd.Val) -> Nat:
  Sp.Val.words(v, False{})

def sum.own(+v: Cd.Val, +ys: Cd.Val) -> L.Le(Nat.add(own(v), ( 0n)), Nat.add(( own(v)), ( D.Held.size(ys)))):
  L.le.sum(own(v), own(v), 0n, D.Held.size(ys), K1.le.refl(own(v)), K1.le.of_zero(D.Held.size(ys)))


# those of one captured value
def one(v: Cd.Val) -> Nat:
  cost(Cd.Val.con{v, Cd.Val.nil{}})

def entry.add(a: Cd.Val, +n: Nat, +r: Nat) -> {Sp.Entry.words(a, n, r) == Nat.add(Sp.Entry.words(a, n, 0n), r) : Nat}:
  match a:
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      Equal.cong(Nat, Nat, i => 1n+i, Nat.add(n, r), Nat.add(Nat.add(n, 0n), r), (%Equal.sym(Nat, Nat.add(n, 0n), n, K1.add.zero(n)) : {Nat.add(n, r) == Nat.add(_, r) : Nat}; {==}))
    case Cd.Val.lab{_}:
      Equal.cong(Nat, Nat, i => 1n+i, Nat.add(n, r), Nat.add(Nat.add(n, 0n), r), (%Equal.sym(Nat, Nat.add(n, 0n), n, K1.add.zero(n)) : {Nat.add(n, r) == Nat.add(_, r) : Nat}; {==}))
    case Cd.Val.rfl{}:
      Equal.cong(Nat, Nat, i => 1n+i, Nat.add(n, r), Nat.add(Nat.add(n, 0n), r), (%Equal.sym(Nat, Nat.add(n, 0n), n, K1.add.zero(n)) : {Nat.add(n, r) == Nat.add(_, r) : Nat}; {==}))
    case Cd.Val.opq{}:
      Equal.cong(Nat, Nat, i => 1n+i, Nat.add(n, r), Nat.add(Nat.add(n, 0n), r), (%Equal.sym(Nat, Nat.add(n, 0n), n, K1.add.zero(n)) : {Nat.add(n, r) == Nat.add(_, r) : Nat}; {==}))
    case Cd.Val.tup{_, _, _}:
      Equal.cong(Nat, Nat, i => 1n+i, Nat.add(n, r), Nat.add(Nat.add(n, 0n), r), (%Equal.sym(Nat, Nat.add(n, 0n), n, K1.add.zero(n)) : {Nat.add(n, r) == Nat.add(_, r) : Nat}; {==}))
    case Cd.Val.fun{_, _, _}:
      Equal.cong(Nat, Nat, i => 1n+i, Nat.add(n, r), Nat.add(Nat.add(n, 0n), r), (%Equal.sym(Nat, Nat.add(n, 0n), n, K1.add.zero(n)) : {Nat.add(n, r) == Nat.add(_, r) : Nat}; {==}))
    case Cd.Val.exp{_, _}:
      Equal.cong(Nat, Nat, i => 1n+i, Nat.add(n, r), Nat.add(Nat.add(n, 0n), r), (%Equal.sym(Nat, Nat.add(n, 0n), n, K1.add.zero(n)) : {Nat.add(n, r) == Nat.add(_, r) : Nat}; {==}))
    case Cd.Val.pap{_, _, _}:
      Equal.cong(Nat, Nat, i => 1n+i, Nat.add(n, r), Nat.add(Nat.add(n, 0n), r), (%Equal.sym(Nat, Nat.add(n, 0n), n, K1.add.zero(n)) : {Nat.add(n, r) == Nat.add(_, r) : Nat}; {==}))

def entry.le(a: Cd.Val, +n: Nat, +r: Nat) -> Le(Sp.Entry.words(a, n, r), 1n+Nat.add(n, r)):
  match a:
    case Cd.Val.nil{}:
      K1.le.succ(r, Nat.add(n, r), L.le.up(n, r))
    case Cd.Val.con{_, _}:
      K1.le.refl(1n+Nat.add(n, r))
    case Cd.Val.lab{_}:
      K1.le.refl(1n+Nat.add(n, r))
    case Cd.Val.rfl{}:
      K1.le.refl(1n+Nat.add(n, r))
    case Cd.Val.opq{}:
      K1.le.refl(1n+Nat.add(n, r))
    case Cd.Val.tup{_, _, _}:
      K1.le.refl(1n+Nat.add(n, r))
    case Cd.Val.fun{_, _, _}:
      K1.le.refl(1n+Nat.add(n, r))
    case Cd.Val.exp{_, _}:
      K1.le.refl(1n+Nat.add(n, r))
    case Cd.Val.pap{_, _, _}:
      K1.le.refl(1n+Nat.add(n, r))

# a list from its first value and the rest, on top of w
def cost.con(+y: Cd.Val, +ys: Cd.Val, +w: Nat) -> {Nat.add(cost(ys), Nat.add(one(y), w)) == Nat.add(cost(Cd.Val.con{y, ys}), w) : Nat}:
  %Equal.sym(Nat, cost(Cd.Val.con{y, ys}), Nat.add(one(y), cost(ys)), entry.add(y, own(y), cost(ys))) : {Nat.add(cost(ys), Nat.add(one(y), w)) == Nat.add(_, w) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(one(y), cost(ys)), w), Nat.add(one(y), Nat.add(cost(ys), w)), K1.add.assoc(one(y), cost(ys), w)) : {Nat.add(cost(ys), Nat.add(one(y), w)) == _ : Nat}
  K1.add.swap(one(y), cost(ys), w)

# a value that is no list has a word of its own
def one.term(v: Cd.Val, h: K1.Yes(Ks.Val.is_term(v))) -> {one(v) == 1n+own(v) : Nat}:
  match v:
    case Cd.Val.nil{}:
      K1.ff({one(v) == 1n+own(v) : Nat}, h)
    case Cd.Val.con{+a, +b}:
      %K1.add.zero(own(v)) : {1n+Nat.add(own(v), 0n) == 1n+_ : Nat}
      {==}
    case Cd.Val.lab{+k}:
      %K1.add.zero(own(v)) : {1n+Nat.add(own(v), 0n) == 1n+_ : Nat}
      {==}
    case Cd.Val.rfl{}:
      %K1.add.zero(own(v)) : {1n+Nat.add(own(v), 0n) == 1n+_ : Nat}
      {==}
    case Cd.Val.opq{}:
      %K1.add.zero(own(v)) : {1n+Nat.add(own(v), 0n) == 1n+_ : Nat}
      {==}
    case Cd.Val.tup{+q, +a, +b}:
      %K1.add.zero(own(v)) : {1n+Nat.add(own(v), 0n) == 1n+_ : Nat}
      {==}
    case Cd.Val.fun{+d, +f, +vs}:
      %K1.add.zero(own(v)) : {1n+Nat.add(own(v), 0n) == 1n+_ : Nat}
      {==}
    case Cd.Val.exp{+f, +vs}:
      %K1.add.zero(own(v)) : {1n+Nat.add(own(v), 0n) == 1n+_ : Nat}
      {==}
    case Cd.Val.pap{+k, +d, +vs}:
      %K1.add.zero(own(v)) : {1n+Nat.add(own(v), 0n) == 1n+_ : Nat}
      {==}

# one more captured value
def size.snoc(ys: Cd.Val, +v: Cd.Val) -> Le(D.Held.size(Cd.Val.snoc(ys, v)), Nat.add(1n+own(v), D.Held.size(ys))):
  match ys:
    case Cd.Val.con{+a, +b}:
      -t2 = Nat.add(own(v), D.Held.size(b))
      -t1 = Nat.add(own(a), D.Held.size(b))
      A.le.to(1n+Nat.add(own(a), D.Held.size(Cd.Val.snoc(b, v))), 1n+Nat.add(own(a), Nat.add(1n+own(v), D.Held.size(b))), Nat.add(1n+own(v), 1n+t1), L.le.sum(own(a), own(a), D.Held.size(Cd.Val.snoc(b, v)), Nat.add(1n+own(v), D.Held.size(b)), K1.le.refl(own(a)), size.snoc(b, v)), (%Equal.sym(Nat, Nat.add(own(v), 1n+t1), 1n+Nat.add(own(v), t1), K1.add.succ(own(v), t1))
            : {1n+Nat.add(own(a), 1n+t2) == 1n+_ : Nat};
          (%Equal.sym(Nat, Nat.add(own(a), 1n+t2), 1n+Nat.add(own(a), t2), K1.add.succ(own(a), t2))
              : {1n+_ == 2n+Nat.add(own(v), t1) : Nat};
            (%K1.add.swap(own(v), own(a), D.Held.size(b)) : {2n+Nat.add(own(a), t2) == 2n+_ : Nat}; {==}))))
    case Cd.Val.lab{+k}:
      sum.own(v, ys)
    case Cd.Val.rfl{}:
      sum.own(v, ys)
    case Cd.Val.opq{}:
      sum.own(v, ys)
    case Cd.Val.tup{+q, +a, +b}:
      sum.own(v, ys)
    case Cd.Val.fun{+d, +f, +vs}:
      sum.own(v, ys)
    case Cd.Val.exp{+f, +vs}:
      sum.own(v, ys)
    case Cd.Val.pap{+k, +d, +vs}:
      sum.own(v, ys)
    case Cd.Val.nil{}:
      sum.own(v, ys)

def two.kids(+u: Cd.Val, +v: Cd.Val) -> Le(cost(Te.con.con(u, v)), 2n+Nat.add(own(u), own(v))):
  A.le.to(cost(Te.con.con(u, v)), 1n+Nat.add(own(u), 1n+Nat.add(own(v), 0n)), 2n+Nat.add(own(u), own(v)), K1.le.trans(cost(Te.con.con(u, v)), 1n+Nat.add(own(u), one(v)), 1n+Nat.add(own(u), 1n+Nat.add(own(v), 0n)), entry.le(u, own(u), one(v)), L.le.sum(own(u), own(u), one(v), 1n+Nat.add(own(v), 0n), K1.le.refl(own(u)), entry.le(v, own(v), 0n))), (%Equal.sym(Nat, Nat.add(own(v), 0n), own(v), K1.add.zero(own(v))) : {1n+Nat.add(own(u), 1n+_) == 2n+Nat.add(own(u), own(v)) : Nat}; (%K1.add.succ(own(u), own(v)) : {1n+Nat.add(own(u), 1n+own(v)) == 1n+_ : Nat}; {==})))

# the same when the rest has a value
def con.some(+u: Cd.Val, +v: Cd.Val, e: {own(Cd.Val.con{u, v}) == 2n+Nat.add(own(u), own(v)) : Nat}) -> Le(cost(Te.con.con(u, v)), one(Cd.Val.con{u, v})):
  K1.le.trans(cost(Te.con.con(u, v)), 2n+Nat.add(own(u), own(v)), one(Cd.Val.con{u, v}), two.kids(u, v), (%Equal.sym(Nat, own(Cd.Val.con{u, v}), 2n+Nat.add(own(u), own(v)), e) : Le(2n+Nat.add(own(u), own(v)), 1n+Nat.add(_, 0n));
      A.le.to(2n+Nat.add(own(u), own(v)), 3n+Nat.add(own(u), own(v)), 1n+Nat.add(2n+Nat.add(own(u), own(v)), 0n), K1.le.succ(2n+Nat.add(own(u), own(v)), 2n+Nat.add(own(u), own(v)), K1.le.refl(2n+Nat.add(own(u), own(v)))), (%Equal.sym(Nat, Nat.add(Nat.add(own(u), own(v)), 0n), Nat.add(own(u), own(v)), K1.add.zero(Nat.add(own(u), own(v)))) : {3n+Nat.add(own(u), own(v)) == 3n+_ : Nat}; {==}))))

# of a list: its first value and the rest
def con.kids(+u: Cd.Val, v: Cd.Val) -> Le(cost(Te.con.con(u, v)), one(Cd.Val.con{u, v})):
  match v:
    case Cd.Val.nil{}:
      entry.le(u, own(u), 0n)
    case Cd.Val.con{+a, +b}:
      con.some(u, v, {==})
    case Cd.Val.lab{+k}:
      con.some(u, v, {==})
    case Cd.Val.rfl{}:
      con.some(u, v, {==})
    case Cd.Val.opq{}:
      con.some(u, v, {==})
    case Cd.Val.tup{+q, +a, +b}:
      con.some(u, v, {==})
    case Cd.Val.fun{+d, +f, +vs}:
      con.some(u, v, {==})
    case Cd.Val.exp{+f, +vs}:
      con.some(u, v, {==})
    case Cd.Val.pap{+k, +d, +vs}:
      con.some(u, v, {==})

# of a row, whose values are terms
def row.kids(xs: Cd.Val, +h: K1.Yes(Ks.Val.are_terms(xs))) -> Le(cost(xs), own(D.K.row(xs))):
  match xs:
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{+a, +b}:
      K1.le.trans(cost(xs), 1n+Nat.add(own(a), cost(b)), 2n+Nat.add(own(a), own(D.K.row(b))), entry.le(a, own(a), cost(b)), K1.le.succ(Nat.add(own(a), cost(b)), Nat.add(own(a), own(D.K.row(b))), L.le.sum(own(a), own(a), cost(b), own(D.K.row(b)), K1.le.refl(own(a)), row.kids(b, K1.and.r(Ks.Val.is_term(a), Ks.Val.are_terms(b), h)))))
    case Cd.Val.lab{_}:
      K1.ff(Le(cost(xs), own(D.K.row(xs))), h)
    case Cd.Val.rfl{}:
      K1.ff(Le(cost(xs), own(D.K.row(xs))), h)
    case Cd.Val.opq{}:
      K1.ff(Le(cost(xs), own(D.K.row(xs))), h)
    case Cd.Val.tup{_, _, _}:
      K1.ff(Le(cost(xs), own(D.K.row(xs))), h)
    case Cd.Val.fun{_, _, _}:
      K1.ff(Le(cost(xs), own(D.K.row(xs))), h)
    case Cd.Val.exp{_, _}:
      K1.ff(Le(cost(xs), own(D.K.row(xs))), h)
    case Cd.Val.pap{_, _, _}:
      K1.ff(Le(cost(xs), own(D.K.row(xs))), h)

# a value has at most as many words as when it is captured
def one.le(+v: Cd.Val, h: K1.Yes(Ks.Val.is_term(v))) -> Le(own(v), one(v)):
  A.le.to(own(v), 1n+own(v), one(v), K1.le.succ(own(v), own(v), K1.le.refl(own(v))), Equal.sym(Nat, one(v), 1n+own(v), one.term(v, h)))

# a cell has at least the words of its values
def cell.le(n: Nat) -> Le(n, Sp.Cell.words(n)):
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      K1.succ.refl2(m)

def cell.mono(a: Nat, b: Nat, h: Le(a, b)) -> Le(Sp.Cell.words(a), Sp.Cell.words(b)):
  match a b:
    case 0n +b0:
      K1.le.of_zero(Sp.Cell.words(b0))
    case 1n+_ 0n:
      K1.ff(Le(Sp.Cell.words(a), 0n), h)
    case 1n+a1 1n+b1:
      h

# a def on the list xs of arguments: the list is captured as one value, or taken apart
def pap.cell(+k: List<&2, Word(8n)>, +d: Bool, xs: Cd.Val) -> Le(Sp.Cell.words(one(xs)), own(Cd.Val.pap{k, d, xs})):
  match xs:
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{+a, +b}:
      L.eq.le(2n+Nat.add(own(xs), 0n), 2n+own(xs), (%K1.add.zero(own(xs)) : {2n+Nat.add(own(xs), 0n) == 2n+_ : Nat}; {==}))
    case Cd.Val.lab{+k}:
      L.eq.le(2n+Nat.add(own(xs), 0n), 2n+own(xs), (%K1.add.zero(own(xs)) : {2n+Nat.add(own(xs), 0n) == 2n+_ : Nat}; {==}))
    case Cd.Val.rfl{}:
      L.eq.le(2n+Nat.add(own(xs), 0n), 2n+own(xs), (%K1.add.zero(own(xs)) : {2n+Nat.add(own(xs), 0n) == 2n+_ : Nat}; {==}))
    case Cd.Val.opq{}:
      L.eq.le(2n+Nat.add(own(xs), 0n), 2n+own(xs), (%K1.add.zero(own(xs)) : {2n+Nat.add(own(xs), 0n) == 2n+_ : Nat}; {==}))
    case Cd.Val.tup{+q, +a, +b}:
      L.eq.le(2n+Nat.add(own(xs), 0n), 2n+own(xs), (%K1.add.zero(own(xs)) : {2n+Nat.add(own(xs), 0n) == 2n+_ : Nat}; {==}))
    case Cd.Val.fun{+d, +f, +vs}:
      L.eq.le(2n+Nat.add(own(xs), 0n), 2n+own(xs), (%K1.add.zero(own(xs)) : {2n+Nat.add(own(xs), 0n) == 2n+_ : Nat}; {==}))
    case Cd.Val.exp{+f, +vs}:
      L.eq.le(2n+Nat.add(own(xs), 0n), 2n+own(xs), (%K1.add.zero(own(xs)) : {2n+Nat.add(own(xs), 0n) == 2n+_ : Nat}; {==}))
    case Cd.Val.pap{+k, +d, +vs}:
      L.eq.le(2n+Nat.add(own(xs), 0n), 2n+own(xs), (%K1.add.zero(own(xs)) : {2n+Nat.add(own(xs), 0n) == 2n+_ : Nat}; {==}))
