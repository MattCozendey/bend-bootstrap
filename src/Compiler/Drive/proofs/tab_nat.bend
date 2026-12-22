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
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_kit.bend as K

# Numbers
# -------

def Le(-a: Nat, -b: Nat) -> Data:
  R.True(Nat.is_le(a, b))

def add.zero(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, 0n), p, add.zero(p))

def add.succ(a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, 1n+b), 1n+Nat.add(p, b), add.succ(p, b))

def add.comm(a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, add.zero(b))
    case 1n+(+p):
      Equal.trans(Nat, 1n+Nat.add(p, b), 1n+Nat.add(b, p), Nat.add(b, 1n+p), Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, b), Nat.add(b, p), add.comm(p, b)),
        Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), add.succ(b, p)))

def add.assoc(a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), add.assoc(p, b, c))

# a + (b + c) is b + (a + c)
def add.swap(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(a, Nat.add(b, c)) == Nat.add(b, Nat.add(a, c)) : Nat}:
  %add.assoc(a, b, c) : {_ == Nat.add(b, Nat.add(a, c)) : Nat}
  %add.assoc(b, a, c) : {Nat.add(Nat.add(a, b), c) == _ : Nat}
  %add.comm(a, b) : {Nat.add(Nat.add(a, b), c) == Nat.add(_, c) : Nat}
  {==}

def le.refl(a: Nat) -> Le(a, a):
  match a:
    case 0n:
      {==}
    case 1n+b:
      le.refl(b)

def le.zero(a: Nat) -> Le(0n, a):
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def le.trans(a: Nat, b: Nat, c: Nat, h: Le(a, b), g: Le(b, c)) -> Le(a, c):
  match a b c:
    case 0n _ +c0:
      le.zero(c0)
    case 1n+_ 0n _:
      K.ff(Le(a, c), h)
    case 1n+_ 1n+_ 0n:
      K.ff(Le(a, 0n), g)
    case 1n+a1 1n+b1 1n+c1:
      le.trans(a1, b1, c1, h, g)

# one more on the right side
def le.s(a: Nat, b: Nat, h: Le(a, b)) -> Le(a, 1n+b):
  match a b:
    case 0n _:
      {==}
    case 1n+_ 0n:
      K.ff(Le(a, 1n), h)
    case 1n+a1 1n+b1:
      le.s(a1, b1, h)

# b is at most a + b
def le.more(a: Nat, +b: Nat) -> Le(b, Nat.add(a, b)):
  match a:
    case 0n:
      le.refl(b)
    case 1n+(+p):
      le.s(b, Nat.add(p, b), le.more(p, b))

def le.add(a: Nat, b: Nat, +c: Nat, +d: Nat, h: Le(a, b), g: Le(c, d)) -> Le(Nat.add(a, c), Nat.add(b, d)):
  match a b:
    case 0n +b0:
      le.trans(c, d, Nat.add(b0, d), g, le.more(b0, d))
    case 1n+_ 0n:
      K.ff(Le(Nat.add(a, c), d), h)
    case 1n+a1 1n+b1:
      le.add(a1, b1, c, d, h, g)

def le.eq(+a: Nat, -b: Nat, e: {a == b : Nat}) -> Le(a, b):
  %e : Le(a, _)
  le.refl(a)

def le.to(-a: Nat, -b: Nat, -c: Nat, h: Le(a, b), e: {b == c : Nat}) -> Le(a, c):
  %e : Le(a, _)
  h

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

# those of one captured value
def one(v: Cd.Val) -> Nat:
  cost(Cd.Val.con{v, Cd.Val.nil{}})

def entry.add(a: Cd.Val, +n: Nat, +r: Nat) -> {Sp.Entry.words(a, n, r) == Nat.add(Sp.Entry.words(a, n, 0n), r) : Nat}:
  match a:
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      Equal.cong(Nat, Nat, i => 1n+i, Nat.add(n, r), Nat.add(Nat.add(n, 0n), r), (%Equal.sym(Nat, Nat.add(n, 0n), n, add.zero(n)) : {Nat.add(n, r) == Nat.add(_, r) : Nat}; {==}))
    case Cd.Val.lab{_}:
      Equal.cong(Nat, Nat, i => 1n+i, Nat.add(n, r), Nat.add(Nat.add(n, 0n), r), (%Equal.sym(Nat, Nat.add(n, 0n), n, add.zero(n)) : {Nat.add(n, r) == Nat.add(_, r) : Nat}; {==}))
    case Cd.Val.rfl{}:
      Equal.cong(Nat, Nat, i => 1n+i, Nat.add(n, r), Nat.add(Nat.add(n, 0n), r), (%Equal.sym(Nat, Nat.add(n, 0n), n, add.zero(n)) : {Nat.add(n, r) == Nat.add(_, r) : Nat}; {==}))
    case Cd.Val.opq{}:
      Equal.cong(Nat, Nat, i => 1n+i, Nat.add(n, r), Nat.add(Nat.add(n, 0n), r), (%Equal.sym(Nat, Nat.add(n, 0n), n, add.zero(n)) : {Nat.add(n, r) == Nat.add(_, r) : Nat}; {==}))
    case Cd.Val.tup{_, _, _}:
      Equal.cong(Nat, Nat, i => 1n+i, Nat.add(n, r), Nat.add(Nat.add(n, 0n), r), (%Equal.sym(Nat, Nat.add(n, 0n), n, add.zero(n)) : {Nat.add(n, r) == Nat.add(_, r) : Nat}; {==}))
    case Cd.Val.fun{_, _, _}:
      Equal.cong(Nat, Nat, i => 1n+i, Nat.add(n, r), Nat.add(Nat.add(n, 0n), r), (%Equal.sym(Nat, Nat.add(n, 0n), n, add.zero(n)) : {Nat.add(n, r) == Nat.add(_, r) : Nat}; {==}))
    case Cd.Val.exp{_, _}:
      Equal.cong(Nat, Nat, i => 1n+i, Nat.add(n, r), Nat.add(Nat.add(n, 0n), r), (%Equal.sym(Nat, Nat.add(n, 0n), n, add.zero(n)) : {Nat.add(n, r) == Nat.add(_, r) : Nat}; {==}))
    case Cd.Val.pap{_, _, _}:
      Equal.cong(Nat, Nat, i => 1n+i, Nat.add(n, r), Nat.add(Nat.add(n, 0n), r), (%Equal.sym(Nat, Nat.add(n, 0n), n, add.zero(n)) : {Nat.add(n, r) == Nat.add(_, r) : Nat}; {==}))

def entry.le(a: Cd.Val, +n: Nat, +r: Nat) -> Le(Sp.Entry.words(a, n, r), 1n+Nat.add(n, r)):
  match a:
    case Cd.Val.nil{}:
      le.s(r, Nat.add(n, r), le.more(n, r))
    case Cd.Val.con{_, _}:
      le.refl(1n+Nat.add(n, r))
    case Cd.Val.lab{_}:
      le.refl(1n+Nat.add(n, r))
    case Cd.Val.rfl{}:
      le.refl(1n+Nat.add(n, r))
    case Cd.Val.opq{}:
      le.refl(1n+Nat.add(n, r))
    case Cd.Val.tup{_, _, _}:
      le.refl(1n+Nat.add(n, r))
    case Cd.Val.fun{_, _, _}:
      le.refl(1n+Nat.add(n, r))
    case Cd.Val.exp{_, _}:
      le.refl(1n+Nat.add(n, r))
    case Cd.Val.pap{_, _, _}:
      le.refl(1n+Nat.add(n, r))

# a list from its first value and the rest, on top of w
def cost.con(+y: Cd.Val, +ys: Cd.Val, +w: Nat) -> {Nat.add(cost(ys), Nat.add(one(y), w)) == Nat.add(cost(Cd.Val.con{y, ys}), w) : Nat}:
  %Equal.sym(Nat, cost(Cd.Val.con{y, ys}), Nat.add(one(y), cost(ys)), entry.add(y, own(y), cost(ys))) : {Nat.add(cost(ys), Nat.add(one(y), w)) == Nat.add(_, w) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(one(y), cost(ys)), w), Nat.add(one(y), Nat.add(cost(ys), w)), add.assoc(one(y), cost(ys), w)) : {Nat.add(cost(ys), Nat.add(one(y), w)) == _ : Nat}
  add.swap(cost(ys), one(y), w)

# a value that is no list has a word of its own
def one.term(v: Cd.Val, h: R.True(Ks.Val.is_term(v))) -> {one(v) == 1n+own(v) : Nat}:
  match v:
    case Cd.Val.nil{}:
      K.ff({one(Cd.Val.nil{}) == 1n+own(Cd.Val.nil{}) : Nat}, h)
    case Cd.Val.con{+a, +b}:
      Equal.cong(Nat, Nat, i => 1n+i, Nat.add(own(Cd.Val.con{a, b}), 0n), own(Cd.Val.con{a, b}), add.zero(own(Cd.Val.con{a, b})))
    case Cd.Val.lab{+k}:
      Equal.cong(Nat, Nat, i => 1n+i, Nat.add(own(Cd.Val.lab{k}), 0n), own(Cd.Val.lab{k}), add.zero(own(Cd.Val.lab{k})))
    case Cd.Val.rfl{}:
      Equal.cong(Nat, Nat, i => 1n+i, Nat.add(own(Cd.Val.rfl{}), 0n), own(Cd.Val.rfl{}), add.zero(own(Cd.Val.rfl{})))
    case Cd.Val.opq{}:
      Equal.cong(Nat, Nat, i => 1n+i, Nat.add(own(Cd.Val.opq{}), 0n), own(Cd.Val.opq{}), add.zero(own(Cd.Val.opq{})))
    case Cd.Val.tup{+q, +a, +b}:
      Equal.cong(Nat, Nat, i => 1n+i, Nat.add(own(Cd.Val.tup{q, a, b}), 0n), own(Cd.Val.tup{q, a, b}), add.zero(own(Cd.Val.tup{q, a, b})))
    case Cd.Val.fun{+d, +f, +vs}:
      Equal.cong(Nat, Nat, i => 1n+i, Nat.add(own(Cd.Val.fun{d, f, vs}), 0n), own(Cd.Val.fun{d, f, vs}), add.zero(own(Cd.Val.fun{d, f, vs})))
    case Cd.Val.exp{+f, +vs}:
      Equal.cong(Nat, Nat, i => 1n+i, Nat.add(own(Cd.Val.exp{f, vs}), 0n), own(Cd.Val.exp{f, vs}), add.zero(own(Cd.Val.exp{f, vs})))
    case Cd.Val.pap{+k, +d, +vs}:
      Equal.cong(Nat, Nat, i => 1n+i, Nat.add(own(Cd.Val.pap{k, d, vs}), 0n), own(Cd.Val.pap{k, d, vs}), add.zero(own(Cd.Val.pap{k, d, vs})))

# one more captured value
def size.snoc(ys: Cd.Val, +v: Cd.Val) -> Le(D.Held.size(Cd.Val.snoc(ys, v)), Nat.add(1n+own(v), D.Held.size(ys))):
  match ys:
    case Cd.Val.con{+a, +b}:
      le.to(1n+Nat.add(own(a), D.Held.size(Cd.Val.snoc(b, v))), 1n+Nat.add(own(a), Nat.add(1n+own(v), D.Held.size(b))), Nat.add(1n+own(v), 1n+Nat.add(own(a), D.Held.size(b))),
        le.add(own(a), own(a), D.Held.size(Cd.Val.snoc(b, v)), Nat.add(1n+own(v), D.Held.size(b)), le.refl(own(a)), size.snoc(b, v)),
        (%Equal.sym(Nat, Nat.add(own(v), 1n+Nat.add(own(a), D.Held.size(b))), 1n+Nat.add(own(v), Nat.add(own(a), D.Held.size(b))), add.succ(own(v), Nat.add(own(a), D.Held.size(b))))
            : {1n+Nat.add(own(a), 1n+Nat.add(own(v), D.Held.size(b))) == 1n+_ : Nat};
          (%Equal.sym(Nat, Nat.add(own(a), 1n+Nat.add(own(v), D.Held.size(b))), 1n+Nat.add(own(a), Nat.add(own(v), D.Held.size(b))), add.succ(own(a), Nat.add(own(v), D.Held.size(b))))
              : {1n+_ == 2n+Nat.add(own(v), Nat.add(own(a), D.Held.size(b))) : Nat};
            Equal.cong(Nat, Nat, i => 2n+i, Nat.add(own(a), Nat.add(own(v), D.Held.size(b))), Nat.add(own(v), Nat.add(own(a), D.Held.size(b))), add.swap(own(a), own(v), D.Held.size(b))))))
    case Cd.Val.lab{+k}:
      le.add(own(v), own(v), 0n, D.Held.size(Cd.Val.lab{k}), le.refl(own(v)), le.zero(D.Held.size(Cd.Val.lab{k})))
    case Cd.Val.rfl{}:
      le.add(own(v), own(v), 0n, D.Held.size(Cd.Val.rfl{}), le.refl(own(v)), le.zero(D.Held.size(Cd.Val.rfl{})))
    case Cd.Val.opq{}:
      le.add(own(v), own(v), 0n, D.Held.size(Cd.Val.opq{}), le.refl(own(v)), le.zero(D.Held.size(Cd.Val.opq{})))
    case Cd.Val.tup{+q, +a, +b}:
      le.add(own(v), own(v), 0n, D.Held.size(Cd.Val.tup{q, a, b}), le.refl(own(v)), le.zero(D.Held.size(Cd.Val.tup{q, a, b})))
    case Cd.Val.fun{+d, +f, +vs}:
      le.add(own(v), own(v), 0n, D.Held.size(Cd.Val.fun{d, f, vs}), le.refl(own(v)), le.zero(D.Held.size(Cd.Val.fun{d, f, vs})))
    case Cd.Val.exp{+f, +vs}:
      le.add(own(v), own(v), 0n, D.Held.size(Cd.Val.exp{f, vs}), le.refl(own(v)), le.zero(D.Held.size(Cd.Val.exp{f, vs})))
    case Cd.Val.pap{+k, +d, +vs}:
      le.add(own(v), own(v), 0n, D.Held.size(Cd.Val.pap{k, d, vs}), le.refl(own(v)), le.zero(D.Held.size(Cd.Val.pap{k, d, vs})))
    case Cd.Val.nil{}:
      le.add(own(v), own(v), 0n, D.Held.size(Cd.Val.nil{}), le.refl(own(v)), le.zero(D.Held.size(Cd.Val.nil{})))

# The parts of a value
# --------------------
#
# The parts of a value, captured one by one, have at most as many words as the value.

# two values
def two.le(+u: Cd.Val, +v: Cd.Val) -> Le(cost(Cd.Val.con{u, Cd.Val.con{v, Cd.Val.nil{}}}), 1n+Nat.add(own(u), 1n+Nat.add(own(v), 0n))):
  le.trans(cost(Cd.Val.con{u, Cd.Val.con{v, Cd.Val.nil{}}}), 1n+Nat.add(own(u), one(v)), 1n+Nat.add(own(u), 1n+Nat.add(own(v), 0n)), entry.le(u, own(u), one(v)),
    le.add(own(u), own(u), one(v), 1n+Nat.add(own(v), 0n), le.refl(own(u)), entry.le(v, own(v), 0n)))

# a + 1 + b + 0 is 1 + a + b
def two.eq(+a: Nat, +b: Nat) -> {1n+Nat.add(a, 1n+Nat.add(b, 0n)) == 2n+Nat.add(a, b) : Nat}:
  %Equal.sym(Nat, Nat.add(b, 0n), b, add.zero(b)) : {1n+Nat.add(a, 1n+_) == 2n+Nat.add(a, b) : Nat}
  Equal.cong(Nat, Nat, i => 1n+i, Nat.add(a, 1n+b), 1n+Nat.add(a, b), add.succ(a, b))

def two.kids(+u: Cd.Val, +v: Cd.Val) -> Le(cost(Cd.Val.con{u, Cd.Val.con{v, Cd.Val.nil{}}}), 2n+Nat.add(own(u), own(v))):
  le.to(cost(Cd.Val.con{u, Cd.Val.con{v, Cd.Val.nil{}}}), 1n+Nat.add(own(u), 1n+Nat.add(own(v), 0n)), 2n+Nat.add(own(u), own(v)), two.le(u, v), two.eq(own(u), own(v)))

# of a pair
def tup.kids(+q: Bk.Quan, +u: Cd.Val, +v: Cd.Val) -> Le(cost(Cd.Val.con{u, Cd.Val.con{v, Cd.Val.nil{}}}), one(Cd.Val.tup{q, u, v})):
  le.trans(cost(Cd.Val.con{u, Cd.Val.con{v, Cd.Val.nil{}}}), 2n+Nat.add(own(u), own(v)), one(Cd.Val.tup{q, u, v}), two.kids(u, v),
    le.to(2n+Nat.add(own(u), own(v)), 1n+(2n+Nat.add(own(u), own(v))), one(Cd.Val.tup{q, u, v}), le.s(2n+Nat.add(own(u), own(v)), 2n+Nat.add(own(u), own(v)), le.refl(2n+Nat.add(own(u), own(v)))),
      Equal.sym(Nat, one(Cd.Val.tup{q, u, v}), 1n+own(Cd.Val.tup{q, u, v}), one.term(Cd.Val.tup{q, u, v}, {==}))))

# the same when the rest has a value
def con.some(+u: Cd.Val, +v: Cd.Val, e: {own(Cd.Val.con{u, v}) == 2n+Nat.add(own(u), own(v)) : Nat}) -> Le(cost(Cd.Val.con{u, Cd.Val.con{v, Cd.Val.nil{}}}), one(Cd.Val.con{u, v})):
  le.trans(cost(Cd.Val.con{u, Cd.Val.con{v, Cd.Val.nil{}}}), 2n+Nat.add(own(u), own(v)), one(Cd.Val.con{u, v}), two.kids(u, v),
    (%Equal.sym(Nat, own(Cd.Val.con{u, v}), 2n+Nat.add(own(u), own(v)), e) : Le(2n+Nat.add(own(u), own(v)), 1n+Nat.add(_, 0n));
      le.to(2n+Nat.add(own(u), own(v)), 3n+Nat.add(own(u), own(v)), 1n+Nat.add(2n+Nat.add(own(u), own(v)), 0n), le.s(2n+Nat.add(own(u), own(v)), 2n+Nat.add(own(u), own(v)), le.refl(2n+Nat.add(own(u), own(v)))),
        Equal.cong(Nat, Nat, i => 3n+i, Nat.add(own(u), own(v)), Nat.add(Nat.add(own(u), own(v)), 0n), Equal.sym(Nat, Nat.add(Nat.add(own(u), own(v)), 0n), Nat.add(own(u), own(v)), add.zero(Nat.add(own(u), own(v))))))))

# of a list: its first value and the rest
def con.kids(+u: Cd.Val, v: Cd.Val) -> Le(cost(Cd.Val.con{u, Cd.Val.con{v, Cd.Val.nil{}}}), one(Cd.Val.con{u, v})):
  match v:
    case Cd.Val.nil{}:
      entry.le(u, own(u), 0n)
    case Cd.Val.con{+a, +b}:
      con.some(u, Cd.Val.con{a, b}, {==})
    case Cd.Val.lab{+k}:
      con.some(u, Cd.Val.lab{k}, {==})
    case Cd.Val.rfl{}:
      con.some(u, Cd.Val.rfl{}, {==})
    case Cd.Val.opq{}:
      con.some(u, Cd.Val.opq{}, {==})
    case Cd.Val.tup{+q, +a, +b}:
      con.some(u, Cd.Val.tup{q, a, b}, {==})
    case Cd.Val.fun{+d, +f, +vs}:
      con.some(u, Cd.Val.fun{d, f, vs}, {==})
    case Cd.Val.exp{+f, +vs}:
      con.some(u, Cd.Val.exp{f, vs}, {==})
    case Cd.Val.pap{+k, +d, +vs}:
      con.some(u, Cd.Val.pap{k, d, vs}, {==})

# of a row, whose values are terms
def row.kids(xs: Cd.Val, +h: R.True(Ks.Val.are_terms(xs))) -> Le(cost(xs), own(D.K.row(xs))):
  match xs:
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{+a, +b}:
      le.trans(cost(Cd.Val.con{a, b}), 1n+Nat.add(own(a), cost(b)), 2n+Nat.add(own(a), own(D.K.row(b))), entry.le(a, own(a), cost(b)),
        le.s(Nat.add(own(a), cost(b)), Nat.add(own(a), own(D.K.row(b))), le.add(own(a), own(a), cost(b), own(D.K.row(b)), le.refl(own(a)), row.kids(b, K.and.r(Ks.Val.is_term(a), Ks.Val.are_terms(b), h)))))
    case Cd.Val.lab{+k}:
      K.ff(Le(cost(Cd.Val.lab{k}), own(D.K.row(Cd.Val.lab{k}))), h)
    case Cd.Val.rfl{}:
      K.ff(Le(cost(Cd.Val.rfl{}), own(D.K.row(Cd.Val.rfl{}))), h)
    case Cd.Val.opq{}:
      K.ff(Le(cost(Cd.Val.opq{}), own(D.K.row(Cd.Val.opq{}))), h)
    case Cd.Val.tup{+q, +a, +b}:
      K.ff(Le(cost(Cd.Val.tup{q, a, b}), own(D.K.row(Cd.Val.tup{q, a, b}))), h)
    case Cd.Val.fun{+d, +f, +vs}:
      K.ff(Le(cost(Cd.Val.fun{d, f, vs}), own(D.K.row(Cd.Val.fun{d, f, vs}))), h)
    case Cd.Val.exp{+f, +vs}:
      K.ff(Le(cost(Cd.Val.exp{f, vs}), own(D.K.row(Cd.Val.exp{f, vs}))), h)
    case Cd.Val.pap{+k, +d, +vs}:
      K.ff(Le(cost(Cd.Val.pap{k, d, vs}), own(D.K.row(Cd.Val.pap{k, d, vs}))), h)

def row.term(xs: Cd.Val) -> R.True(Ks.Val.is_term(D.K.row(xs))):
  match xs:
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}

# a value has at most as many words as when it is captured
def one.le(+v: Cd.Val, h: R.True(Ks.Val.is_term(v))) -> Le(own(v), one(v)):
  le.to(own(v), 1n+own(v), one(v), le.s(own(v), own(v), le.refl(own(v))), Equal.sym(Nat, one(v), 1n+own(v), one.term(v, h)))

def row.one(+xs: Cd.Val, +h: R.True(Ks.Val.are_terms(xs))) -> Le(cost(xs), one(D.K.row(xs))):
  le.trans(cost(xs), own(D.K.row(xs)), one(D.K.row(xs)), row.kids(xs, h), one.le(D.K.row(xs), row.term(xs)))

def ctor.one(+k: List<&2, Word(8n)>, +xs: Cd.Val, +h: R.True(Ks.Val.are_terms(xs))) -> Le(cost(xs), one(D.K.ctor(k, xs))):
  le.trans(cost(xs), own(D.K.row(xs)), one(D.K.ctor(k, xs)), row.kids(xs, h),
    le.trans(own(D.K.row(xs)), 2n+own(D.K.row(xs)), one(D.K.ctor(k, xs)), le.more(2n, own(D.K.row(xs))), one.le(D.K.ctor(k, xs), {==})))

# a cell has at least the words of its values
def cell.le(n: Nat) -> Le(n, Sp.Cell.words(n)):
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      le.s(m, m, le.refl(m))

def cell.mono(a: Nat, b: Nat, h: Le(a, b)) -> Le(Sp.Cell.words(a), Sp.Cell.words(b)):
  match a b:
    case 0n +b0:
      le.zero(Sp.Cell.words(b0))
    case 1n+_ 0n:
      K.ff(Le(Sp.Cell.words(a), 0n), h)
    case 1n+a1 1n+b1:
      h

def fun.one(+d: Bool, +f: Cd.Code, +xs: Cd.Val) -> Le(cost(xs), one(Cd.Val.fun{d, f, xs})):
  le.trans(cost(xs), own(Cd.Val.fun{d, f, xs}), one(Cd.Val.fun{d, f, xs}), cell.le(cost(xs)), one.le(Cd.Val.fun{d, f, xs}, {==}))

def exp.one(+f: Cd.Code, +xs: Cd.Val) -> Le(cost(xs), one(Cd.Val.exp{f, xs})):
  le.trans(cost(xs), own(Cd.Val.exp{f, xs}), one(Cd.Val.exp{f, xs}), cell.le(cost(xs)), one.le(Cd.Val.exp{f, xs}, {==}))

# a def on the list xs of arguments: the list is captured as one value, or taken apart
def pap.cell(+k: List<&2, Word(8n)>, +d: Bool, xs: Cd.Val) -> Le(Sp.Cell.words(one(xs)), own(Cd.Val.pap{k, d, xs})):
  match xs:
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{+a, +b}:
      le.eq(2n+Nat.add(own(Cd.Val.con{a, b}), 0n), 2n+own(Cd.Val.con{a, b}), Equal.cong(Nat, Nat, i => 2n+i, Nat.add(own(Cd.Val.con{a, b}), 0n), own(Cd.Val.con{a, b}), add.zero(own(Cd.Val.con{a, b}))))
    case Cd.Val.lab{+k}:
      le.eq(2n+Nat.add(own(Cd.Val.lab{k}), 0n), 2n+own(Cd.Val.lab{k}), Equal.cong(Nat, Nat, i => 2n+i, Nat.add(own(Cd.Val.lab{k}), 0n), own(Cd.Val.lab{k}), add.zero(own(Cd.Val.lab{k}))))
    case Cd.Val.rfl{}:
      le.eq(2n+Nat.add(own(Cd.Val.rfl{}), 0n), 2n+own(Cd.Val.rfl{}), Equal.cong(Nat, Nat, i => 2n+i, Nat.add(own(Cd.Val.rfl{}), 0n), own(Cd.Val.rfl{}), add.zero(own(Cd.Val.rfl{}))))
    case Cd.Val.opq{}:
      le.eq(2n+Nat.add(own(Cd.Val.opq{}), 0n), 2n+own(Cd.Val.opq{}), Equal.cong(Nat, Nat, i => 2n+i, Nat.add(own(Cd.Val.opq{}), 0n), own(Cd.Val.opq{}), add.zero(own(Cd.Val.opq{}))))
    case Cd.Val.tup{+q, +a, +b}:
      le.eq(2n+Nat.add(own(Cd.Val.tup{q, a, b}), 0n), 2n+own(Cd.Val.tup{q, a, b}), Equal.cong(Nat, Nat, i => 2n+i, Nat.add(own(Cd.Val.tup{q, a, b}), 0n), own(Cd.Val.tup{q, a, b}), add.zero(own(Cd.Val.tup{q, a, b}))))
    case Cd.Val.fun{+d, +f, +vs}:
      le.eq(2n+Nat.add(own(Cd.Val.fun{d, f, vs}), 0n), 2n+own(Cd.Val.fun{d, f, vs}), Equal.cong(Nat, Nat, i => 2n+i, Nat.add(own(Cd.Val.fun{d, f, vs}), 0n), own(Cd.Val.fun{d, f, vs}), add.zero(own(Cd.Val.fun{d, f, vs}))))
    case Cd.Val.exp{+f, +vs}:
      le.eq(2n+Nat.add(own(Cd.Val.exp{f, vs}), 0n), 2n+own(Cd.Val.exp{f, vs}), Equal.cong(Nat, Nat, i => 2n+i, Nat.add(own(Cd.Val.exp{f, vs}), 0n), own(Cd.Val.exp{f, vs}), add.zero(own(Cd.Val.exp{f, vs}))))
    case Cd.Val.pap{+k, +d, +vs}:
      le.eq(2n+Nat.add(own(Cd.Val.pap{k, d, vs}), 0n), 2n+own(Cd.Val.pap{k, d, vs}), Equal.cong(Nat, Nat, i => 2n+i, Nat.add(own(Cd.Val.pap{k, d, vs}), 0n), own(Cd.Val.pap{k, d, vs}), add.zero(own(Cd.Val.pap{k, d, vs}))))

def pap.one(+k: List<&2, Word(8n)>, +d: Bool, +xs: Cd.Val) -> Le(one(xs), one(Cd.Val.pap{k, d, xs})):
  le.trans(one(xs), Sp.Cell.words(one(xs)), one(Cd.Val.pap{k, d, xs}), cell.le(one(xs)),
    le.trans(Sp.Cell.words(one(xs)), own(Cd.Val.pap{k, d, xs}), one(Cd.Val.pap{k, d, xs}), pap.cell(k, d, xs), one.le(Cd.Val.pap{k, d, xs}, {==})))
