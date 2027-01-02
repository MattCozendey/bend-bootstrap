# Facts about doubled numbers
# ===========================

import Base
import ./kit.bend as K
import ./num.bend as N
import ./numop.bend as Q
import ./lin.bend as L
import ../../Compiler/Spirv/Link/proofs/terms.bend as Te

def double.add(a: Nat, -b: Nat) -> {Nat.double(Nat.add(a, b)) == Te.add.of4(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      %double.add(p, b) : {2n+Nat.double(Nat.add(p, b)) == 2n+_ : Nat}
      {==}

def times2.le(k: Nat, +a: Nat, +b: Nat, +h: K.Yes(Nat.is_le(a, b))) -> K.Yes(Nat.is_le(Q.times2(k, a), Q.times2(k, b))):
  match k:
    case 0n:
      h
    case 1n++p:
      times2.le(p, Nat.double(a), Nat.double(b), (%Equal.sym(Cmp, Nat.cmp(Nat.double(a), Nat.double(b)), Nat.cmp(a, b), Q.cmp.even(a, b)) : K.Yes(Cmp.is_le(_)); h : K.Yes(Nat.is_le(Nat.double(a), Nat.double(b)))))

def fits.times2(k: Nat, +w: Nat, +n: Nat, +h: K.Yes(N.fits(w, n))) -> K.Yes(N.fits(Nat.add(k, w), Q.times2(k, n))):
  match k:
    case 0n:
      h
    case 1n++p:
      %K.add.succ(p, w) : K.Yes(N.fits(_, Q.times2(p, Nat.double(n))))
      fits.times2(p, 1n+w, Nat.double(n), Q.fits.double(n, w, h))

def more.times2(+q: Nat, fq: K.Yes(N.fits(16n, q))) -> K.Yes(N.fits(Nat.add(29n, ( 2n)), ( Q.times2(13n, q)))):
  N.fits.more(29n, 2n, Q.times2(13n, q), fits.times2(13n, 16n, q, fq))


def mul.double(p: Nat, +x: Nat) -> {Nat.mul(p, Nat.double(x)) == Nat.double(Nat.mul(p, x)) : Nat}:
  match p:
    case 0n:
      {==}
    case 1n++q:
      -t1 = Nat.add(Nat.double(x), Nat.mul(q, Nat.double(x)))
      %Equal.sym(Nat, Nat.double(Nat.add(x, Nat.mul(q, x))), Nat.add(Nat.double(x), Nat.double(Nat.mul(q, x))), double.add(x, Nat.mul(q, x))) : {t1 == _ : Nat}
      %mul.double(q, x) : {t1 == Nat.add(Nat.double(x), _) : Nat}
      {==}

# the number of a word is a number
def fits.to(+w: Nat, +x: Word(w)) -> K.Yes(N.fits(w, N.to(w, x))):
  N.eq.fits(w, N.to(w, x), (%Q.inc.to(w, x) : {N.to(w, N.from(w, N.to(w, x))) == N.to(w, _) : Nat}; {==}))

def fits.u32(u: U32) -> K.Yes(N.fits(32n, U32.to_nat(u))):
  match u:
    case U32{+w}:
      fits.to(32n, w)

# Two factors
# -----------

def mul.even(+p: Nat, +x: Nat) -> {Nat.mul(Nat.double(p), x) == Nat.double(Nat.mul(p, x)) : Nat}:
  %L.mul.flip(x, Nat.double(p)) : {_ == Nat.double(Nat.mul(p, x)) : Nat}
  %L.mul.flip(x, p) : {Nat.mul(x, Nat.double(p)) == Nat.double(_) : Nat}
  mul.double(x, p)

def mul.times2.l(k: Nat, +a: Nat, +b: Nat) -> {Nat.mul(Q.times2(k, a), b) == Q.times2(k, Nat.mul(a, b)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %mul.even(a, b) : {Nat.mul(Q.times2(p, Nat.double(a)), b) == Q.times2(p, _) : Nat}
      mul.times2.l(p, Nat.double(a), b)

def mul.times2.r(k: Nat, +a: Nat, +b: Nat) -> {Nat.mul(a, Q.times2(k, b)) == Q.times2(k, Nat.mul(a, b)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %mul.double(a, b) : {Nat.mul(a, Q.times2(p, Nat.double(b))) == Q.times2(p, _) : Nat}
      mul.times2.r(p, a, Nat.double(b))

# times 2^k
def mul.times2(+k: Nat, +p: Nat) -> {Nat.mul(p, Q.times2(k, 1n)) == Q.times2(k, p) : Nat}:
  %L.mul.one(p) : {Nat.mul(p, Q.times2(k, 1n)) == Q.times2(k, _) : Nat}
  mul.times2.r(k, p, 1n)

# k doubles, k halves
# -------------------

def times2.add(a: Nat, -b: Nat, -n: Nat) -> {Q.times2(Nat.add(a, b), n) == Q.times2(b, Q.times2(a, n)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      times2.add(p, b, Nat.double(n))

def times2.zero(k: Nat) -> {Q.times2(k, 0n) == 0n : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      times2.zero(p)

def times2.sum(k: Nat, +a: Nat, +b: Nat) -> {Q.times2(k, Nat.add(a, b)) == Nat.add(Q.times2(k, a), Q.times2(k, b)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.double(Nat.add(a, b)), Te.add.of4(a, b), double.add(a, b)) : {Q.times2(p, _) == Nat.add(Q.times2(p, Nat.double(a)), Q.times2(p, Nat.double(b))) : Nat}
      times2.sum(p, Nat.double(a), Nat.double(b))

def double.sub(a: Nat, b: Nat) -> {Nat.sub(Nat.double(a), Nat.double(b)) == Nat.double(Nat.sub(a, b)) : Nat}:
  match a b:
    case _ 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+p 1n+q:
      double.sub(p, q)

def times2.sub(k: Nat, +a: Nat, +b: Nat) -> {Nat.sub(Q.times2(k, a), Q.times2(k, b)) == Q.times2(k, Nat.sub(a, b)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %double.sub(a, b) : {Nat.sub(Q.times2(p, Nat.double(a)), Q.times2(p, Nat.double(b))) == Q.times2(p, _) : Nat}
      times2.sub(p, Nat.double(a), Nat.double(b))

def times2.none(k: Nat, +a: Nat) -> {Nat.is_eq(Q.times2(k, a), 0n) == Nat.is_eq(a, 0n) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      Equal.trans(Bool, Nat.is_eq(Q.times2(p, Nat.double(a)), 0n), Nat.is_eq(Nat.double(a), 0n), Nat.is_eq(a, 0n), times2.none(p, Nat.double(a)),
        {\{Zero: {==}; \{Succ: _ => {==}; \{}}} : @a2: Nat -> {Nat.is_eq(Nat.double(a2), 0n) == Nat.is_eq(a2, 0n) : Bool}}(a))

def half.double(n: Nat) -> {Q.half(Nat.double(n)) == n : Nat}:
  Q.bit.half(False{}, n)

def halved.times2(k: Nat, +n: Nat) -> {Q.halved(k, Q.times2(k, n)) == n : Nat}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Q.times2.out(p, n) : {Q.halved(p, Q.half(_)) == n : Nat}
      %Equal.sym(Nat, Q.half(Nat.double(Q.times2(p, n))), Q.times2(p, n), half.double(Q.times2(p, n))) : {Q.halved(p, _) == n : Nat}
      halved.times2(p, n)

def halved.le(k: Nat, +n: Nat) -> K.Yes(Nat.is_le(Q.halved(k, n), n)):
  match k:
    case 0n:
      K.le.refl(n)
    case 1n++p:
      K.le.trans(Q.halved(p, Q.half(n)), Q.half(n), n, halved.le(p, Q.half(n)), Q.half.le(n))

def bit.add(b: Bool, +n: Nat, +m: Nat) -> {Q.bit(b, Nat.add(n, m)) == Nat.add(Q.bit(b, n), Nat.double(m)) : Nat}:
  match b:
    case True{}:
      %double.add(n, m) : {1n+Nat.double(Nat.add(n, m)) == 1n+_ : Nat}
      {==}
    case False{}:
      double.add(n, m)

def even.odd(a: Nat, b: Nat) -> K.No(Nat.is_eq(Nat.double(a), 1n+Nat.double(b))):
  match a b:
    case 0n _:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      even.odd(p, q)

# What a memory holds
# -------------------

# n is below 2^w: it fits
def lt.double(a: Nat, b: Nat, h: K.Yes(Nat.is_lt(Nat.double(a), Nat.double(b)))) -> K.Yes(Nat.is_lt(a, b)):
  match a b:
    case _ 0n:
      h
    case 0n 1n+_:
      {==}
    case 1n+p 1n+q:
      lt.double(p, q, h)

def lt.odd(a: Nat, b: Nat, h: K.Yes(Nat.is_lt(1n+Nat.double(a), Nat.double(b)))) -> K.Yes(Nat.is_lt(a, b)):
  match a b:
    case _ 0n:
      h
    case 0n 1n+_:
      {==}
    case 1n+p 1n+q:
      lt.odd(p, q, h)

def lt.unbit(b: Bool, +n: Nat, +k: Nat, h: K.Yes(Nat.is_lt(Q.bit(b, n), Nat.double(k)))) -> K.Yes(Nat.is_lt(n, k)):
  match b:
    case False{}:
      lt.double(n, k, h)
    case True{}:
      lt.odd(n, k, h)
