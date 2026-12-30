import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../turns.bend as T
import ./meaning.bend as Mg
import ./conv_sucs.bend as Cs
import ./store_loose.bend as Lo
import ./top_nums.bend as Tn
import ./ctx.bend as Ctx

# What is left of a price that is paid in two parts
# =================================================

# These three stand here, since the files that have them load laws that are not proven there
def le.other(a: Nat, b: Nat, h: {Nat.is_le(a, b) == False{} : Bool}) -> {Nat.is_le(b, a) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      K.ft({Nat.is_le(1n+q, 0n) == True{} : Bool}, h)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      le.other(p, q, h)

def lit.cmp(a: U32, b: U32) -> {U32.cmp(a, b) == Nat.cmp(U32.to_nat(a), U32.to_nat(b)) : Cmp}:
  match a b:
    case U32{+x} U32{+y}:
      Q.cmp.to(32n, x, y)

def lit.fits(a: U32) -> {N.fits(32n, U32.to_nat(a)) == True{} : Bool}:
  match a:
    case U32{+x}:
      N.eq.fits(32n, N.to(32n, x), Equal.cong(Word(32n), Nat, w => N.to(32n, w), N.from(32n, N.to(32n, x)), x, Q.inc.to(32n, x)))

# The naturals
# ------------

def Need(p: Nat, q: Nat) -> Nat:
  Mg.Most(1n, Nat.sub(p, q))

def add_zero(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+a:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(a, 0n), a, add_zero(a))

def sub_zero(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def sub_none(f: Nat) -> {0n == Nat.sub(0n, f) : Nat}:
  {==}

def sub_add(p: Nat, q: Nat, +f: Nat) -> {Nat.sub(p, Nat.add(q, f)) == Nat.sub(Nat.sub(p, q), f) : Nat}:
  match p q:
    case +p 0n:
      Equal.cong(Nat, Nat, n => Nat.sub(n, f), p, Nat.sub(p, 0n), Equal.sym(Nat, Nat.sub(p, 0n), p, sub_zero(p)))
    case 0n 1n+q:
      sub_none(f)
    case 1n+p 1n+q:
      sub_add(p, q, f)

def sub_self(q: Nat) -> {Nat.sub(q, q) == 0n : Nat}:
  match q:
    case 0n:
      {==}
    case 1n+q:
      sub_self(q)

def sub_most(p: Nat, q: Nat) -> {Nat.sub(Mg.Most(p, q), q) == Nat.sub(p, q) : Nat}:
  match p q:
    case 0n q:
      sub_self(q)
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      sub_most(p, q)

def most_r(p: Nat, q: Nat) -> Ctx.Is(Nat.is_le(q, Mg.Most(p, q))):
  match p q:
    case 0n +q:
      K.le.refl(q)
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      most_r(p, q)

# f units less than all of d leave the others
def need_left(d: Nat, f: Nat, h: Ctx.No(Nat.is_le(Mg.Most(1n, d), f))) -> {Mg.Most(1n, d) == Nat.add(f, Mg.Most(1n, Nat.sub(d, f))) : Nat}:
  match d f:
    case +d 0n:
      Equal.cong(Nat, Nat, n => Mg.Most(1n, n), d, Nat.sub(d, 0n), Equal.sym(Nat, Nat.sub(d, 0n), d, sub_zero(d)))
    case 0n 1n+(+f):
      K.ft({1n == Nat.add(1n+f, 1n) : Nat}, (%K.le.of_zero(f) : Ctx.No(_); h))
    case 1n 1n+(+f):
      K.ft({1n == Nat.add(1n+f, Mg.Most(1n, Nat.sub(0n, f))) : Nat}, (%K.le.of_zero(f) : Ctx.No(_); h))
    case 1n+(1n+(+d)) 1n+(+f):
      Equal.cong(Nat, Nat, n => 1n+n, 1n+d, Nat.add(f, Mg.Most(1n, Nat.sub(1n+d, f))), need_left(1n+d, f, h))

def paid_low(p: Nat, q: Nat, f: Nat, h: Ctx.No(Nat.is_le(Need(p, q), f))) -> Ctx.Is(Nat.is_le(Nat.add(q, f), Mg.Most(p, q))):
  match p q f:
    case 0n 0n 0n:
      {==}
    case 0n 0n 1n+(+f):
      K.ft(Ctx.Is(Nat.is_le(1n+f, 0n)), (%K.le.of_zero(f) : Ctx.No(_); h))
    case 1n+(+p) 0n +f:
      le.other(1n+p, f, h)
    case 0n 1n+(+q) 0n:
      %Equal.sym(Nat, Nat.add(q, 0n), q, add_zero(q)) : Ctx.Is(Nat.is_le(_, q))
      K.le.refl(q)
    case 0n 1n+q 1n+(+f):
      K.ft(Ctx.Is(Nat.is_le(Nat.add(1n+q, 1n+f), 1n+q)), (%K.le.of_zero(f) : Ctx.No(_); h))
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

def add_assoc(a: Nat, -b: Nat, -c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+a:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), add_assoc(a, b, c))

# The numbers
# -----------

def n(x: U32) -> Nat:
  U32.to_nat(x)

def le_is(x: U32, y: U32) -> {U32.is_le(x, y) == Nat.is_le(n(x), n(y)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_le(c), U32.cmp(x, y), Nat.cmp(n(x), n(y)), lit.cmp(x, y))

def add_is(+x: U32, +y: U32, +h: Ctx.Is(N.fits(32n, Nat.add(n(x), n(y))))) -> {n(U32.add(x, y)) == Nat.add(n(x), n(y)) : Nat}:
  +s = Nat.add(n(x), n(y))
  %Tn.u_nat(x) : {n(U32.add(_, y)) == s : Nat}
  %Tn.u_nat(y) : {n(U32.add(U.U(n(x)), _)) == s : Nat}
  %Equal.sym(U32, U32.add(U.U(n(x)), U.U(n(y))), U.U(s), U.add(n(x), n(y))) : {n(_) == s : Nat}
  Tn.nat_u(s, h)

def need_is(+p: U32, +q: U32) -> {n(T.U32.less(p, q)) == Need(n(p), n(q)) : Nat}:
  +m = U32.max(p, q)
  %Equal.sym(Nat, n(U32.max(1, U32.sub(m, q))), Mg.Most(1n, n(U32.sub(m, q))), Lo.max(1, U32.sub(m, q))) : {_ == Need(n(p), n(q)) : Nat}
  %Equal.sym(Nat, n(U32.sub(m, q)), Nat.sub(n(m), n(q)), Cs.sub_to(m, q, (%Equal.sym(Nat, n(m), Mg.Most(n(p), n(q)), Lo.max(p, q)) : Ctx.Is(Nat.is_le(n(q), _)); most_r(n(p), n(q))))) : {Mg.Most(1n, _) == Need(n(p), n(q)) : Nat}
  %Equal.sym(Nat, n(m), Mg.Most(n(p), n(q)), Lo.max(p, q)) : {Mg.Most(1n, Nat.sub(_, n(q))) == Need(n(p), n(q)) : Nat}
  Equal.cong(Nat, Nat, x => Mg.Most(1n, x), Nat.sub(Mg.Most(n(p), n(q)), n(q)), Nat.sub(n(p), n(q)), sub_most(n(p), n(q)))

# A price p, of which q is paid. f is not enough for it, and k is f and g
# ----------------------------------------------------------------------

def no_need(+p: U32, +q: U32, +f: U32, h: Ctx.No(U32.is_le(T.U32.less(p, q), f))) -> Ctx.No(Nat.is_le(Need(n(p), n(q)), n(f))):
  %need_is(p, q) : Ctx.No(Nat.is_le(_, n(f)))
  %le_is(T.U32.less(p, q), f) : Ctx.No(_)
  h

def paid_fits(+p: U32, +q: U32, +f: U32, h: Ctx.No(U32.is_le(T.U32.less(p, q), f))) -> Ctx.Is(N.fits(32n, Nat.add(n(q), n(f)))):
  N.fits.le(32n, Nat.add(n(q), n(f)), Mg.Most(n(p), n(q)), paid_low(n(p), n(q), n(f), no_need(p, q, f, h)),
    (%Lo.max(p, q) : Ctx.Is(N.fits(32n, _)); lit.fits(U32.max(p, q))))

# the need before is f and the need after
def need_after(+p: U32, +q: U32, +f: U32, +h: Ctx.No(U32.is_le(T.U32.less(p, q), f))) -> {n(T.U32.less(p, q)) == Nat.add(n(f), n(T.U32.less(p, U32.add(q, f)))) : Nat}:
  %Equal.sym(Nat, n(T.U32.less(p, q)), Need(n(p), n(q)), need_is(p, q)) : {_ == Nat.add(n(f), n(T.U32.less(p, U32.add(q, f)))) : Nat}
  %Equal.sym(Nat, n(T.U32.less(p, U32.add(q, f))), Need(n(p), n(U32.add(q, f))), need_is(p, U32.add(q, f))) : {Need(n(p), n(q)) == Nat.add(n(f), _) : Nat}
  %Equal.sym(Nat, n(U32.add(q, f)), Nat.add(n(q), n(f)), add_is(q, f, paid_fits(p, q, f, h))) : {Need(n(p), n(q)) == Nat.add(n(f), Need(n(p), _)) : Nat}
  %Equal.sym(Nat, Nat.sub(n(p), Nat.add(n(q), n(f))), Nat.sub(Nat.sub(n(p), n(q)), n(f)), sub_add(n(p), n(q), n(f))) : {Need(n(p), n(q)) == Nat.add(n(f), Mg.Most(1n, _)) : Nat}
  need_left(Nat.sub(n(p), n(q)), n(f), no_need(p, q, f, h))

def Sum(k: U32, f: U32, g: U32) -> Data:
  {n(k) == Nat.add(n(f), n(g)) : Nat}

def enough_after(+p: U32, +q: U32, +f: U32, +g: U32, +k: U32, ek: Sum(k, f, g), h: Ctx.No(U32.is_le(T.U32.less(p, q), f))) -> {U32.is_le(T.U32.less(p, U32.add(q, f)), g) == U32.is_le(T.U32.less(p, q), k) : Bool}:
  +a = T.U32.less(p, q)
  +b = T.U32.less(p, U32.add(q, f))
  %Equal.sym(Bool, U32.is_le(b, g), Nat.is_le(n(b), n(g)), le_is(b, g)) : {_ == U32.is_le(a, k) : Bool}
  %Equal.sym(Bool, U32.is_le(a, k), Nat.is_le(n(a), n(k)), le_is(a, k)) : {Nat.is_le(n(b), n(g)) == _ : Bool}
  %Equal.sym(Nat, n(k), Nat.add(n(f), n(g)), ek) : {Nat.is_le(n(b), n(g)) == Nat.is_le(n(a), _) : Bool}
  %Equal.sym(Nat, n(a), Nat.add(n(f), n(b)), need_after(p, q, f, h)) : {Nat.is_le(n(b), n(g)) == Nat.is_le(_, Nat.add(n(f), n(g))) : Bool}
  Equal.sym(Bool, Nat.is_le(Nat.add(n(f), n(b)), Nat.add(n(f), n(g))), Nat.is_le(n(b), n(g)), le_add(n(f), n(b), n(g)))

def sub_is(+x: U32, +y: U32, h: Ctx.Is(U32.is_le(y, x))) -> {n(U32.sub(x, y)) == Nat.sub(n(x), n(y)) : Nat}:
  Cs.sub_to(x, y, (%le_is(y, x) : Ctx.Is(_); h))

def left_after(+p: U32, +q: U32, +f: U32, +g: U32, +k: U32, +ek: Sum(k, f, g), +h: Ctx.No(U32.is_le(T.U32.less(p, q), f)), +hk: Ctx.Is(U32.is_le(T.U32.less(p, q), k))) -> {U32.sub(g, T.U32.less(p, U32.add(q, f))) == U32.sub(k, T.U32.less(p, q)) : U32}:
  +a = T.U32.less(p, q)
  +b = T.U32.less(p, U32.add(q, f))
  Tn.to_inj(U32.sub(g, b), U32.sub(k, a),
    (%Equal.sym(Nat, n(U32.sub(g, b)), Nat.sub(n(g), n(b)), sub_is(g, b, (%Equal.sym(Bool, U32.is_le(b, g), U32.is_le(a, k), enough_after(p, q, f, g, k, ek, h)) : Ctx.Is(_); hk))) : {_ == n(U32.sub(k, a)) : Nat};
     %Equal.sym(Nat, n(U32.sub(k, a)), Nat.sub(n(k), n(a)), sub_is(k, a, hk)) : {Nat.sub(n(g), n(b)) == _ : Nat};
     %Equal.sym(Nat, n(k), Nat.add(n(f), n(g)), ek) : {Nat.sub(n(g), n(b)) == Nat.sub(_, n(a)) : Nat};
     %Equal.sym(Nat, n(a), Nat.add(n(f), n(b)), need_after(p, q, f, h)) : {Nat.sub(n(g), n(b)) == Nat.sub(Nat.add(n(f), n(g)), _) : Nat};
     Equal.sym(Nat, Nat.sub(Nat.add(n(f), n(g)), Nat.add(n(f), n(b))), Nat.sub(n(g), n(b)), take_add(n(f), n(g), n(b)))))

# when k is not enough either, all of k is paid
def paid_after(+p: U32, +q: U32, +f: U32, +g: U32, +k: U32, +ek: Sum(k, f, g), +h: Ctx.No(U32.is_le(T.U32.less(p, q), f)), +hk: Ctx.No(U32.is_le(T.U32.less(p, q), k))) -> {U32.add(U32.add(q, f), g) == U32.add(q, k) : U32}:
  +w : Ctx.Is(N.fits(32n, Nat.add(n(q), n(k)))) = paid_fits(p, q, k, hk)
  +e : {Nat.add(n(U32.add(q, f)), n(g)) == Nat.add(n(q), n(k)) : Nat} =
    (%Equal.sym(Nat, n(U32.add(q, f)), Nat.add(n(q), n(f)), add_is(q, f, paid_fits(p, q, f, h))) : {Nat.add(_, n(g)) == Nat.add(n(q), n(k)) : Nat};
     %Equal.sym(Nat, n(k), Nat.add(n(f), n(g)), ek) : {Nat.add(Nat.add(n(q), n(f)), n(g)) == Nat.add(n(q), _) : Nat};
     add_assoc(n(q), n(f), n(g)))
  Tn.to_inj(U32.add(U32.add(q, f), g), U32.add(q, k),
    Equal.trans(Nat, n(U32.add(U32.add(q, f), g)), Nat.add(n(U32.add(q, f)), n(g)), n(U32.add(q, k)),
      add_is(U32.add(q, f), g, (%Equal.sym(Nat, Nat.add(n(U32.add(q, f)), n(g)), Nat.add(n(q), n(k)), e) : Ctx.Is(N.fits(32n, _)); w)),
      Equal.trans(Nat, Nat.add(n(U32.add(q, f)), n(g)), Nat.add(n(q), n(k)), n(U32.add(q, k)), e, Equal.sym(Nat, n(U32.add(q, k)), Nat.add(n(q), n(k)), add_is(q, k, w)))))

# A price that f is enough for
# ----------------------------

def most_l(d: Nat) -> Ctx.Is(Nat.is_le(1n, Mg.Most(1n, d))):
  match d:
    case 0n:
      {==}
    case 1n+(+d):
      K.le.of_zero(d)

# there is always a unit to pay
def need_one(+p: U32, +q: U32) -> Ctx.Is(Nat.is_le(1n, n(T.U32.less(p, q)))):
  %Equal.sym(Nat, n(T.U32.less(p, q)), Need(n(p), n(q)), need_is(p, q)) : Ctx.Is(Nat.is_le(1n, _))
  most_l(Nat.sub(n(p), n(q)))

def le_more(+a: Nat, f: Nat, g: Nat, h: Ctx.Is(Nat.is_le(a, f))) -> Ctx.Is(Nat.is_le(a, Nat.add(f, g))):
  +f = f
  +g = g
  K.le.trans(a, f, Nat.add(f, g), h, (%add_zero(f) : Ctx.Is(Nat.is_le(_, Nat.add(f, g))); %Equal.sym(Bool, Nat.is_le(Nat.add(f, 0n), Nat.add(f, g)), Nat.is_le(0n, g), le_add(f, 0n, g)) : Ctx.Is(_); K.le.of_zero(g)))

# k is enough too, and what is left of it is what is left of f, and g
def enough_more(+a: U32, +f: U32, +g: U32, +k: U32, ek: Sum(k, f, g), h: Ctx.Is(U32.is_le(a, f))) -> Ctx.Is(U32.is_le(a, k)):
  %Equal.sym(Bool, U32.is_le(a, k), Nat.is_le(n(a), n(k)), le_is(a, k)) : Ctx.Is(_)
  %Equal.sym(Nat, n(k), Nat.add(n(f), n(g)), ek) : Ctx.Is(Nat.is_le(n(a), _))
  le_more(n(a), n(f), n(g), (%le_is(a, f) : Ctx.Is(_); h))

def sub_more(a: Nat, f: Nat, g: Nat, h: Ctx.Is(Nat.is_le(a, f))) -> {Nat.sub(Nat.add(f, g), a) == Nat.add(Nat.sub(f, a), g) : Nat}:
  match a f:
    case 0n 0n:
      sub_zero(g)
    case 0n 1n+f:
      {==}
    case 1n+a 0n:
      K.ff({Nat.sub(g, 1n+a) == g : Nat}, h)
    case 1n+a 1n+f:
      sub_more(a, f, g, h)

def left_sum(+a: U32, +f: U32, +g: U32, +k: U32, +ek: Sum(k, f, g), +h: Ctx.Is(U32.is_le(a, f))) -> Sum(U32.sub(k, a), U32.sub(f, a), g):
  %Equal.sym(Nat, n(U32.sub(k, a)), Nat.sub(n(k), n(a)), sub_is(k, a, enough_more(a, f, g, k, ek, h))) : {_ == Nat.add(n(U32.sub(f, a)), n(g)) : Nat}
  %Equal.sym(Nat, n(U32.sub(f, a)), Nat.sub(n(f), n(a)), sub_is(f, a, h)) : {Nat.sub(n(k), n(a)) == Nat.add(_, n(g)) : Nat}
  %Equal.sym(Nat, n(k), Nat.add(n(f), n(g)), ek) : {Nat.sub(_, n(a)) == Nat.add(Nat.sub(n(f), n(a)), n(g)) : Nat}
  sub_more(n(a), n(f), n(g), (%le_is(a, f) : Ctx.Is(_); h))

# each step leaves less
def sub_one(a: Nat, f: Nat, m: Nat, h1: Ctx.Is(Nat.is_le(1n, a)), hf: Ctx.Is(Nat.is_le(f, 1n+m))) -> Ctx.Is(Nat.is_le(Nat.sub(f, a), m)):
  match a f:
    case 0n f:
      K.ff(Ctx.Is(Nat.is_le(Nat.sub(f, 0n), m)), h1)
    case 1n+a 0n:
      K.le.of_zero(m)
    case 1n+(+a) 1n+(+f):
      +m = m
      K.le.trans(Nat.sub(f, a), f, m, Cs.nsub_le(f, a), hf)

def step_less(+a: U32, +f: U32, +m: Nat, +h: Ctx.Is(U32.is_le(a, f)), h1: Ctx.Is(Nat.is_le(1n, n(a))), hf: Ctx.Is(Nat.is_le(n(f), 1n+m))) -> Ctx.Is(Nat.is_le(n(U32.sub(f, a)), m)):
  %Equal.sym(Nat, n(U32.sub(f, a)), Nat.sub(n(f), n(a)), sub_is(f, a, h)) : Ctx.Is(Nat.is_le(_, m))
  sub_one(n(a), n(f), m, h1, hf)
