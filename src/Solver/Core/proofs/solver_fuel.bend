import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/sums.bend as U
import ../turns.bend as T
import ./conv_sucs.bend as Cs
import ./store_loose.bend as Lo
import ./top_nums.bend as Tn
import ../../../Shared/proofs/divide.bend as Di
import ../../../Shared/proofs/double.bend as Do
import ../../../Shared/proofs/arith.bend as A1
import ../../../Shared/proofs/u32.bend as U3
import ../../../Shared/proofs/nat.bend as Znat

# What is left of a price that is paid in two parts
# =================================================


# The naturals
# ------------

def Need(p: Nat, q: Nat) -> Nat:
  Nat.max(1n, Nat.sub(p, q))

# The numbers
# -----------

def n(x: U32) -> Nat:
  U32.to_nat(x)
def sub_most(p: Nat, q: Nat) -> {Nat.sub(Nat.max(p, q), q) == Nat.sub(p, q) : Nat}:
  match p q:
    case 0n q:
      A1.sub.same(q)
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      sub_most(p, q)

# f units less than all of d leave the others
def need_left(d: Nat, f: Nat, h: K.No(Nat.is_le(Nat.max(1n, d), f))) -> {Nat.max(1n, d) == Nat.add(f, Nat.max(1n, Nat.sub(d, f))) : Nat}:
  match d f:
    case +d 0n:
      %Equal.sym(Nat, Nat.sub(d, 0n), d, K.sub.zero(d)) : {Nat.max(1n, d) == Nat.max(1n, _) : Nat}
      {==}
    case 0n 1n+(+f):
      K.ft({1n == Nat.add(1n+f, 1n) : Nat}, (%K.le.of_zero(f) : K.No(_); h))
    case 1n 1n+(+f):
      K.ft({1n == Nat.add(1n+f, Nat.max(1n, Nat.sub(0n, f))) : Nat}, (%K.le.of_zero(f) : K.No(_); h))
    case 1n+(1n+(+d)) 1n+(+f):
      %need_left(1n+d, f, h) : {1n+1n+d == 1n+_ : Nat}
      {==}

def paid_low(p: Nat, q: Nat, f: Nat, h: K.No(Nat.is_le(Need(p, q), f))) -> K.Yes(Nat.is_le(Nat.add(q, f), Nat.max(p, q))):
  match p q f:
    case 0n 0n 0n:
      {==}
    case 0n 0n 1n+(+f):
      K.ft(K.Yes(Nat.is_le(1n+f, 0n)), (%K.le.of_zero(f) : K.No(_); h))
    case 1n+(+p) 0n +f:
      Di.le.other(1n+p, f, h)
    case 0n 1n+(+q) 0n:
      %Equal.sym(Nat, Nat.add(q, 0n), q, K.add.zero(q)) : K.Yes(Nat.is_le(_, q))
      K.le.refl(q)
    case 0n 1n+q 1n+(+f):
      K.ft(K.Yes(Nat.is_le(Nat.add(1n+q, 1n+f), 1n+q)), (%K.le.of_zero(f) : K.No(_); h))
    case 1n+p 1n+q f:
      paid_low(p, q, f, h)

def le_add(f: Nat, -a: Nat, -b: Nat) -> {Nat.is_le(Nat.add(f, a), Nat.add(f, b)) == Nat.is_le(a, b) : Bool}:
  match f:
    case 0n:
      {==}
    case 1n+f:
      le_add(f, a, b)

def take_add(f: Nat, -a: Nat, -b: Nat) -> {Nat.sub(Nat.add(f, a), Nat.add(f, b)) == Nat.sub(a, b) : Nat}:
  match f:
    case 0n:
      {==}
    case 1n+f:
      take_add(f, a, b)

def add_is(+x: U32, +y: U32, +h: K.Yes(N.fits(32n, Nat.add(n(x), n(y))))) -> {n(U32.add(x, y)) == Nat.add(n(x), n(y)) : Nat}:
  +s = Nat.add(n(x), n(y))
  %U3.back(x) : {n(U32.add(_, y)) == s : Nat}
  %U3.back(y) : {n(U32.add(U.U(n(x)), _)) == s : Nat}
  %Equal.sym(U32, U32.add(U.U(n(x)), U.U(n(y))), U.U(s), U.add(n(x), n(y))) : {n(_) == s : Nat}
  Tn.nat_u(s, h)

def need_is(+p: U32, +q: U32) -> {n(T.U32.less(p, q)) == Need(n(p), n(q)) : Nat}:
  +m = U32.max(p, q)
  %Equal.sym(Nat, n(U32.max(1, U32.sub(m, q))), Nat.max(1n, n(U32.sub(m, q))), Lo.max(1, U32.sub(m, q))) : {_ == Need(n(p), n(q)) : Nat}
  %Equal.sym(Nat, n(U32.sub(m, q)), Nat.sub(n(m), n(q)), Cs.sub_to(m, q, (%Equal.sym(Nat, n(m), Nat.max(n(p), n(q)), Lo.max(p, q)) : K.Yes(Nat.is_le(n(q), _)); A1.max.r(n(p), n(q))))) : {Nat.max(1n, _) == Need(n(p), n(q)) : Nat}
  %Equal.sym(Nat, n(m), Nat.max(n(p), n(q)), Lo.max(p, q)) : {Nat.max(1n, Nat.sub(_, n(q))) == Need(n(p), n(q)) : Nat}
  %sub_most(n(p), n(q)) : {Nat.max(1n, Nat.sub(Nat.max(n(p), n(q)), n(q))) == Nat.max(1n, _) : Nat}
  {==}

# A price p, of which q is paid. f is not enough for it, and k is f and g
# ----------------------------------------------------------------------

def no_need(+p: U32, +q: U32, +f: U32, h: K.No(U32.is_le(T.U32.less(p, q), f))) -> K.No(Nat.is_le(Need(n(p), n(q)), n(f))):
  %need_is(p, q) : K.No(Nat.is_le(_, n(f)))
  %Znat.le.to(T.U32.less(p, q), f) : K.No(_)
  h

def paid_fits(+p: U32, +q: U32, +f: U32, h: K.No(U32.is_le(T.U32.less(p, q), f))) -> K.Yes(N.fits(32n, Nat.add(n(q), n(f)))):
  N.fits.le(32n, Nat.add(n(q), n(f)), Nat.max(n(p), n(q)), paid_low(n(p), n(q), n(f), no_need(p, q, f, h)),
    (%Lo.max(p, q) : K.Yes(N.fits(32n, _)); Do.fits.u32(U32.max(p, q))))

# the need before is f and the need after
def need_after(+p: U32, +q: U32, +f: U32, +h: K.No(U32.is_le(T.U32.less(p, q), f))) -> {n(T.U32.less(p, q)) == Nat.add(n(f), n(T.U32.less(p, U32.add(q, f)))) : Nat}:
  %Equal.sym(Nat, n(T.U32.less(p, q)), Need(n(p), n(q)), need_is(p, q)) : {_ == Nat.add(n(f), n(T.U32.less(p, U32.add(q, f)))) : Nat}
  %Equal.sym(Nat, n(T.U32.less(p, U32.add(q, f))), Need(n(p), n(U32.add(q, f))), need_is(p, U32.add(q, f))) : {Need(n(p), n(q)) == Nat.add(n(f), _) : Nat}
  %Equal.sym(Nat, n(U32.add(q, f)), Nat.add(n(q), n(f)), add_is(q, f, paid_fits(p, q, f, h))) : {Need(n(p), n(q)) == Nat.add(n(f), Need(n(p), _)) : Nat}
  %Equal.sym(Nat, Nat.sub(n(p), Nat.add(n(q), n(f))), Nat.sub(Nat.sub(n(p), n(q)), n(f)), Equal.sym(Nat, Nat.sub(Nat.sub(n(p), n(q)), n(f)), Nat.sub(n(p), Nat.add(n(q), n(f))), A1.sub.sub(n(p), n(q), n(f)))) : {Need(n(p), n(q)) == Nat.add(n(f), Nat.max(1n, _)) : Nat}
  need_left(Nat.sub(n(p), n(q)), n(f), no_need(p, q, f, h))

def Sum(k: U32, f: U32, g: U32) -> Data:
  {n(k) == Nat.add(n(f), n(g)) : Nat}

def enough_after(+p: U32, +q: U32, +f: U32, +g: U32, +k: U32, ek: Sum(k, f, g), h: K.No(U32.is_le(T.U32.less(p, q), f))) -> {U32.is_le(T.U32.less(p, U32.add(q, f)), g) == U32.is_le(T.U32.less(p, q), k) : Bool}:
  +a = T.U32.less(p, q)
  +b = T.U32.less(p, U32.add(q, f))
  -t1 = Nat.is_le(n(b), n(g))
  %Equal.sym(Bool, U32.is_le(b, g), t1, Znat.le.to(b, g)) : {_ == U32.is_le(a, k) : Bool}
  %Equal.sym(Bool, U32.is_le(a, k), Nat.is_le(n(a), n(k)), Znat.le.to(a, k)) : {t1 == _ : Bool}
  %Equal.sym(Nat, n(k), Nat.add(n(f), n(g)), ek) : {t1 == Nat.is_le(n(a), _) : Bool}
  %Equal.sym(Nat, n(a), Nat.add(n(f), n(b)), need_after(p, q, f, h)) : {t1 == Nat.is_le(_, Nat.add(n(f), n(g))) : Bool}
  Equal.sym(Bool, Nat.is_le(Nat.add(n(f), n(b)), Nat.add(n(f), n(g))), t1, le_add(n(f), n(b), n(g)))

def sub_is(+x: U32, +y: U32, h: K.Yes(U32.is_le(y, x))) -> {n(U32.sub(x, y)) == Nat.sub(n(x), n(y)) : Nat}:
  Cs.sub_to(x, y, (%Znat.le.to(y, x) : K.Yes(_); h))

# when k is not enough either, all of k is paid
def paid_after(+p: U32, +q: U32, +f: U32, +g: U32, +k: U32, +ek: Sum(k, f, g), +h: K.No(U32.is_le(T.U32.less(p, q), f)), +hk: K.No(U32.is_le(T.U32.less(p, q), k))) -> {U32.add(U32.add(q, f), g) == U32.add(q, k) : U32}:
  -t1 = Nat.add(n(q), n(k))
  +w : K.Yes(N.fits(32n, t1)) = paid_fits(p, q, k, hk)
  +e : {Nat.add(n(U32.add(q, f)), n(g)) == t1 : Nat} =
    (%Equal.sym(Nat, n(U32.add(q, f)), Nat.add(n(q), n(f)), add_is(q, f, paid_fits(p, q, f, h))) : {Nat.add(_, n(g)) == t1 : Nat};
     %Equal.sym(Nat, n(k), Nat.add(n(f), n(g)), ek) : {Nat.add(Nat.add(n(q), n(f)), n(g)) == Nat.add(n(q), _) : Nat};
     K.add.assoc(n(q), n(f), n(g)))
  Tn.to_inj(U32.add(U32.add(q, f), g), U32.add(q, k),
    (%Equal.sym(Nat, n(U32.add(q, k)), t1, add_is(q, k, w)) : {n(U32.add(U32.add(q, f), g)) == _ : Nat}; %e : {n(U32.add(U32.add(q, f), g)) == _ : Nat}; add_is(U32.add(q, f), g, (%Equal.sym(Nat, Nat.add(n(U32.add(q, f)), n(g)), t1, e) : K.Yes(N.fits(32n, _)); w))))

# there is always a unit to pay
def need_one(+p: U32, +q: U32) -> K.Yes(Nat.is_le(1n, n(T.U32.less(p, q)))):
  %Equal.sym(Nat, n(T.U32.less(p, q)), Need(n(p), n(q)), need_is(p, q)) : K.Yes(Nat.is_le(1n, _))
  {\{Zero: {==}; \{Succ: d2 => K.le.of_zero(d2); \{}}} : @d3: Nat -> K.Yes(Nat.is_le(1n, Nat.max(1n, d3)))}(Nat.sub(n(p), n(q)))

# k is enough too, and what is left of it is what is left of f, and g
def enough_more(+a: U32, +f: U32, +g: U32, +k: U32, ek: Sum(k, f, g), h: K.Yes(U32.is_le(a, f))) -> K.Yes(U32.is_le(a, k)):
  %Equal.sym(Bool, U32.is_le(a, k), Nat.is_le(n(a), n(k)), Znat.le.to(a, k)) : K.Yes(_)
  %Equal.sym(Nat, n(k), Nat.add(n(f), n(g)), ek) : K.Yes(Nat.is_le(n(a), _))
  +f2 = n(f)
  +g2 = n(g)
  K.le.trans(n(a), f2, Nat.add(f2, g2), (%Znat.le.to(a, f) : K.Yes(_); h), (%K.add.zero(f2) : K.Yes(Nat.is_le(_, Nat.add(f2, g2))); %Equal.sym(Bool, Nat.is_le(Nat.add(f2, 0n), Nat.add(f2, g2)), Nat.is_le(0n, g2), le_add(f2, 0n, g2)) : K.Yes(_); K.le.of_zero(g2)))

def sub_more(a: Nat, f: Nat, g: Nat, h: K.Yes(Nat.is_le(a, f))) -> {Nat.sub(Nat.add(f, g), a) == Nat.add(Nat.sub(f, a), g) : Nat}:
  match a f:
    case 0n 0n:
      K.sub.zero(g)
    case 0n 1n+f:
      {==}
    case 1n+a 0n:
      K.ff({Nat.sub(g, 1n+a) == g : Nat}, h)
    case 1n+a 1n+f:
      sub_more(a, f, g, h)

# each step leaves less
def sub_one(a: Nat, f: Nat, m: Nat, h1: K.Yes(Nat.is_le(1n, a)), hf: K.Yes(Nat.is_le(f, 1n+m))) -> K.Yes(Nat.is_le(Nat.sub(f, a), m)):
  match a f:
    case 0n f:
      K.ff(K.Yes(Nat.is_le(Nat.sub(f, 0n), m)), h1)
    case 1n+a 0n:
      K.le.of_zero(m)
    case 1n+(+a) 1n+(+f):
      +m = m
      K.le.trans(Nat.sub(f, a), f, m, A1.sub.le(f, a), hf)

def step_less(+a: U32, +f: U32, +m: Nat, +h: K.Yes(U32.is_le(a, f)), h1: K.Yes(Nat.is_le(1n, n(a))), hf: K.Yes(Nat.is_le(n(f), 1n+m))) -> K.Yes(Nat.is_le(n(U32.sub(f, a)), m)):
  %Equal.sym(Nat, n(U32.sub(f, a)), Nat.sub(n(f), n(a)), sub_is(f, a, h)) : K.Yes(Nat.is_le(_, m))
  sub_one(n(a), n(f), m, h1, hf)
