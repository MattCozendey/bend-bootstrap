import Base
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Shared/num/float.bend as Fl
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Shared/proofs/numop.bend as Q
import ../../../../../Shared/proofs/double.bend as D
import ../../../../../Shared/proofs/amount.bend as Am
import ../../../../../Shared/proofs/sums.bend as Su
import ../../../Shader/proofs/meaning.bend as Me
import ../operand.bend as O
import ../words.bend as Wo
import ../../../../../Shared/proofs/u32.bend as Uu
import ../../../../../Shared/proofs/eight.bend as Ei
import ../../../../../Shared/proofs/lin.bend as Li
import ../../../../../Shared/proofs/u32_group.bend as Gr
import ./digits.bend as Dg
import ./numbers.bend as Nu
import ./nearest.bend as Ne
import ./finish.bend as Fi
import ./length.bend as Le
import ./half.bend as Ha

import ../../../../../Shared/proofs/nat.bend as Na
import ./round.bend as Ro
import ./put.bend as Pu
import ../../../../../Shared/proofs/nums.bend as Nms

# The rounding of the machine gives the nearest float
# ===================================================

# The highest bit
# ---------------

def high(+n: Nat) -> {U32.is_ge(Gr.U(n), 2147483648) == Q.odd(Q.halved(Nms.n31(), n)) : Bool}:
  %Uu.sign.ge(Gr.U(n)) : {_ == Q.odd(Q.halved(Nms.n31(), n)) : Bool}
  Ne.msb(Nms.n31(), n)

def high.no(+n: Nat, h: Ne.Fits(Nms.n31(), n)) -> {U32.is_ge(Gr.U(n), 2147483648) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_ge(Gr.U(n), 2147483648), Q.odd(Q.halved(Nms.n31(), n)), high(n)) : {_ == False{} : Bool}
  %Equal.sym(Nat, Q.halved(Nms.n31(), n), 0n, Dg.fits.none(Q.halved(Nms.n31(), n), Dg.halved.fits(Nms.n31(), 0n, n, h))) : {Q.odd(_) == False{} : Bool}
  {==}

def odd.none(n: Nat, h: Li.Le(n, 1n), e: {Q.odd(n) == False{} : Bool}) -> Ne.Fits(0n, n):
  match n:
    case 0n:
      {==}
    case 1n:
      K.ft(Ne.Fits(0n, 1n), e)
    case 2n+m:
      K.ff(Ne.Fits(0n, 2n+m), h)

def high.fits(+n: Nat, h: Nu.Fits(n), e: {U32.is_ge(Gr.U(n), 2147483648) == False{} : Bool}) -> Ne.Fits(Nms.n31(), n):
  Dg.fits.halved(Nms.n31(), 0n, n, odd.none(Q.halved(Nms.n31(), n), Pu.fits.one(Q.halved(Nms.n31(), n), Dg.halved.fits(Nms.n31(), 1n, n, h)), (%high(n) : {_ == False{} : Bool}; e : {Q.odd(Q.halved(Nms.n31(), n)) == False{} : Bool})))

def zero.of(+n: Nat, +h: Nu.Fits(n), +z: {0 == Gr.U(n) : U32}) -> Dg.Eq(0n, n):
  %Nu.to(n, h) : Dg.Eq(0n, _)
  %z : Dg.Eq(0n, U32.to_nat(_))
  {==}

# a number that is less than 0
def below.if(c: Bool, +y: Nat, +d: Nat, +fy: Nu.Fits(y), +fd: Ne.Fits(Nms.n31(), d), +l: Li.Le(1n, d), +z: {0 == Gr.U(Nat.add(y, d)) : U32}, +e: {U32.is_ge(Gr.U(y), 2147483648) == c : Bool}) -> {c == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      +s = {(%Equal.sym(Nat, 0n, Nat.add(y, d), zero.of(Nat.add(y, d), Su.fits.sum(y, d, Nms.n31(), high.fits(y, fy, e), fd), z)) : Li.Le(d, _); K.le.right(y, d)) : Li.Le(d, 0n)}
      Pu.le.not(1n, 0n, {False{} == True{} : Bool}, {==}, K.le.trans(1n, d, 0n, l, s))

def below(+u: U32, +d: Nat, +fd: Ne.Fits(Nms.n31(), d), +l: Li.Le(1n, d), +z: {0 == U32.add(u, Gr.U(d)) : U32}) -> {U32.is_ge(u, 2147483648) == True{} : Bool}:
  %Equal.sym(U32, u, Gr.U(U32.to_nat(u)), Nu.of(u)) : {U32.is_ge(_, 2147483648) == True{} : Bool}
  below.if(U32.is_ge(Gr.U(U32.to_nat(u)), 2147483648), U32.to_nat(u), d, Nu.to.fits(u), fd, l,
    (%Equal.sym(U32, Gr.U(Nat.add(U32.to_nat(u), d)), U32.add(Gr.U(U32.to_nat(u)), Gr.U(d)), Gr.nat(U32.to_nat(u), d)) : {0 == _ : U32}; %Nu.of(u) : {0 == U32.add(_, Gr.U(d)) : U32}; z : {0 == Gr.U(Nat.add(U32.to_nat(u), d)) : U32}), {==})

# The digits that a small number loses
# ------------------------------------

def lose.fits(+k: Nat, +j: Nat, +n: Nat, h: Ne.Fits(1n+Nat.add(j, k), n)) -> Ne.Fits(1n+j, Dg.Lose(k, n)):
  %K.add.zero(j) : Ne.Fits(1n+_, Dg.Lose(k, n))
  Dg.fits.halved(1n+j, 0n, Dg.Lose(k, n),
    (%Equal.sym(Nat, Q.halved(1n+j, Dg.Lose(k, n)), Q.halved(1n+Nat.add(j, k), n), Dg.halved.lose(j, k, n)) : Ne.Fits(0n, _);
     Dg.halved.fits(1n+Nat.add(j, k), 0n, n, (%Equal.sym(Nat, Nat.add(Nat.add(j, k), 0n), Nat.add(j, k), K.add.zero(Nat.add(j, k))) : Ne.Fits(1n+_, n); h : Ne.Fits(1n+Nat.add(Nat.add(j, k), 0n), n))) : Ne.Fits(0n, Q.halved(1n+j, Dg.Lose(k, n)))))

def lose.swap(+a: Nat, +b: Nat, +n: Nat) -> Dg.Eq(Dg.Lose(a, Dg.Lose(b, n)), Dg.Lose(b, Dg.Lose(a, n))):
  %Dg.lose.add(b, a, n) : Dg.Eq(_, Dg.Lose(b, Dg.Lose(a, n)))
  %Dg.lose.add(a, b, n) : Dg.Eq(Dg.Lose(Nat.add(b, a), n), _)
  Equal.cong(Nat, Nat, x => Dg.Lose(x, n), Nat.add(b, a), Nat.add(a, b), K.add.comm(b, a))

def lose.most.of(+d: Nat, +k: Nat, +a: Nat, +r: Nat, +f: Nat, +h: Dg.Top(k, f), +e: Dg.Eq(Nat.add(k, r), Nat.add(a, d))) -> Dg.Eq(Dg.Lose(d, Dg.Lose(a, f)), 1n):
  %Dg.lose.add(a, d, f) : Dg.Eq(_, 1n)
  %e : Dg.Eq(Dg.Lose(_, f), 1n)
  Dg.lose.all(k, r, f, h)

# past the digits, it is one
def lose.most(+a: Nat, +f: Nat, +h: Dg.Top(Nms.n31(), f), +l: Li.Le(Nms.n25(), a)) -> Dg.Eq(Dg.Lose(6n, Dg.Lose(a, f)), 1n):
  lose.most.of(6n, Nms.n31(), a, Nat.sub(a, Nms.n25()), f, h,
    Li.eq([Nat.sub(a, Nms.n25()), a], [Li.Two{Li.E.a{Li.E.k{Nms.n25()}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{Nms.n31()}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.k{6n}}, (K.le.sub(Nms.n25(), a, l), Unit{}), {==}, {==}))

def least.if(c: Bool, +d: Nat, +l: Li.Le(Nms.n26(), d)) -> Li.Le(Nms.n25(), Bool.pick(Nat, c, d, Nms.n31())):
  match c:
    case True{}:
      Li.le([d], [Li.Two{Li.E.k{Nms.n26()}, Li.E.v{0n}}], Li.E.k{Nms.n25()}, Li.E.v{0n}, (l, Unit{}), {==})
    case False{}:
      {==}

def least.true(+d: Nat, +e: {Nat.is_lt(d, Nms.n26()) == True{} : Bool}) -> Dg.Eq(d, Ro.Least(d, Nms.n31())):
  %Equal.sym(Bool, Nat.is_lt(d, Nms.n31()), True{}, K.lt.le.lt(d, Nms.n26(), Nms.n31(), e, {==})) : Dg.Eq(d, Bool.pick(Nat, _, d, Nms.n31()))
  {==}

def same.false(+k: Nat, +d: Nat, +f: Nat, +h: Dg.Top(Nms.n31(), f), +l: Li.Le(Nms.n26(), d), +lk: Li.Le(Nms.n25(), k)) -> Dg.Eq(Dg.Lose(6n, Dg.Lose(Ro.Least(d, Nms.n31()), f)), Dg.Lose(k, Dg.Lose(6n, f))):
  %Equal.sym(Nat, Dg.Lose(6n, Dg.Lose(Ro.Least(d, Nms.n31()), f)), 1n, lose.most(Ro.Least(d, Nms.n31()), f, h, least.if(Nat.is_lt(d, Nms.n31()), d, l))) : Dg.Eq(_, Dg.Lose(k, Dg.Lose(6n, f)))
  %lose.swap(6n, k, f) : Dg.Eq(1n, _)
  Equal.sym(Nat, Dg.Lose(6n, Dg.Lose(k, f)), 1n, lose.most(k, f, h, lk))

def same.if(c: Bool, +d: Nat, +f: Nat, +h: Dg.Top(Nms.n31(), f), +e: {Nat.is_lt(d, Nms.n26()) == c : Bool}) -> Dg.Eq(Dg.Lose(6n, Dg.Lose(Ro.Least(d, Nms.n31()), f)), Dg.Lose(Bool.pick(Nat, c, d, Nms.n26()), Dg.Lose(6n, f))):
  match c:
    case True{}:
      %least.true(d, e) : Dg.Eq(Dg.Lose(6n, Dg.Lose(_, f)), Dg.Lose(Bool.pick(Nat, True{}, d, Nms.n26()), Dg.Lose(6n, f)))
      %{{==} : Dg.Eq(d, Bool.pick(Nat, True{}, d, Nms.n26()))} : Dg.Eq(Dg.Lose(6n, Dg.Lose(d, f)), Dg.Lose(_, Dg.Lose(6n, f)))
      lose.swap(6n, d, f)
    case False{}:
      %{{==} : Dg.Eq(Nms.n26(), Bool.pick(Nat, False{}, d, Nms.n26()))} : Dg.Eq(Dg.Lose(6n, Dg.Lose(Ro.Least(d, Nms.n31()), f)), Dg.Lose(_, Dg.Lose(6n, f)))
      same.false(Nms.n26(), d, f, h, K.lt.not(d, Nms.n26(), e), {==})

# Last
# ----
#
# x: the exponent of the first digit; c: the one of the smallest number with all digits.

# all digits stay
def more(+s: Bool, +f: Nat, +b: Nat, +h: Dg.Top(Nms.n31(), f), +fb: Ne.Fits(Nms.n31(), b)) -> {Ro.Last(Ro.Sign(s), Gr.U(b), Gr.U(f)) == U32{Fi.Done(s, b, Dg.Lose(6n, f))} : U32}:
  %Equal.sym(Bool, U32.is_ge(Gr.U(b), 2147483648), False{}, high.no(b, fb)) :
    {Bool.pick(U32, _, U32.or(Ro.Put(0, Ro.Lose(Gr.U(f), U32.sub(0, Gr.U(b)))), Ro.Sign(s)), U32.or(Ro.Put(Gr.U(b), Gr.U(f)), Ro.Sign(s))) == U32{Fi.Done(s, b, Dg.Lose(6n, f))} : U32}
  Pu.put(s, b, f, h, fb)

# the last d digits are lost
def less(+s: Bool, +f: Nat, +u: U32, +d: Nat, +h: Dg.Top(Nms.n31(), f), +fd: Ne.Fits(Nms.n31(), d), +l: Li.Le(1n, d), +z: {0 == U32.add(u, Gr.U(d)) : U32}) ->
  {Ro.Last(Ro.Sign(s), u, Gr.U(f)) == U32{Fi.Done(s, 0n, Dg.Lose(Bool.pick(Nat, Nat.is_lt(d, Nms.n26()), d, Nms.n26()), Dg.Lose(6n, f)))} : U32}:
  %Equal.sym(Bool, U32.is_ge(u, 2147483648), True{}, below(u, d, fd, l, z)) :
    {Bool.pick(U32, _, U32.or(Ro.Put(0, Ro.Lose(Gr.U(f), U32.sub(0, u))), Ro.Sign(s)), U32.or(Ro.Put(u, Gr.U(f)), Ro.Sign(s))) == U32{Fi.Done(s, 0n, Dg.Lose(Bool.pick(Nat, Nat.is_lt(d, Nms.n26()), d, Nms.n26()), Dg.Lose(6n, f)))} : U32}
  %Equal.sym(U32, 0, U32.add(u, Gr.U(d)), z) :
    {U32.or(Ro.Put(0, Ro.Lose(Gr.U(f), U32.sub(_, u))), Ro.Sign(s)) == U32{Fi.Done(s, 0n, Dg.Lose(Bool.pick(Nat, Nat.is_lt(d, Nms.n26()), d, Nms.n26()), Dg.Lose(6n, f)))} : U32}
  %(Gr.eq([d], [u], Gr.G.n{Li.E.v{0n}}, Gr.G.s{Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.v{0n}}}, Gr.G.v{0n}}, {==})) :
    {U32.or(Ro.Put(0, Ro.Lose(Gr.U(f), _)), Ro.Sign(s)) == U32{Fi.Done(s, 0n, Dg.Lose(Bool.pick(Nat, Nat.is_lt(d, Nms.n26()), d, Nms.n26()), Dg.Lose(6n, f)))} : U32}
  %Equal.sym(U32, Ro.Lose(Gr.U(f), Gr.U(d)), Gr.U(Dg.Lose(Ro.Least(d, Nms.n31()), f)), Ro.lose(f, d, Dg.fits.of(Nms.n31(), f, h), Nu.small(Nms.n31(), d, {==}, fd))) :
    {U32.or(Ro.Put(0, _), Ro.Sign(s)) == U32{Fi.Done(s, 0n, Dg.Lose(Bool.pick(Nat, Nat.is_lt(d, Nms.n26()), d, Nms.n26()), Dg.Lose(6n, f)))} : U32}
  %same.if(Nat.is_lt(d, Nms.n26()), d, f, h, {==}) : {U32.or(Ro.Put(0, Gr.U(Dg.Lose(Ro.Least(d, Nms.n31()), f))), Ro.Sign(s)) == U32{Fi.Done(s, 0n, _)} : U32}
  %Equal.sym(U32, Ro.Sum(0, Gr.U(Dg.Lose(Ro.Least(d, Nms.n31()), f))), Gr.U(Nat.add(Q.times2(Nms.n23(), 0n), Fi.Keep(Dg.Lose(6n, Dg.Lose(Ro.Least(d, Nms.n31()), f))))), Ro.sum(0n, Dg.Lose(Ro.Least(d, Nms.n31()), f), Ne.lose.fits(Ro.Least(d, Nms.n31()), Nms.n31(), f, Dg.fits.of(Nms.n31(), f, h)))) :
    {U32.or(_, Ro.Sign(s)) == U32{Fi.Done(s, 0n, Dg.Lose(6n, Dg.Lose(Ro.Least(d, Nms.n31()), f)))} : U32}
  Pu.low(s, 0n, Dg.Lose(6n, Dg.Lose(Ro.Least(d, Nms.n31()), f)), lose.fits(6n, Nms.n25(), Dg.Lose(Ro.Least(d, Nms.n31()), f), Ne.lose.fits(Ro.Least(d, Nms.n31()), Nms.n31(), f, Dg.fits.of(Nms.n31(), f, h))), {==})

# The rounding
# ------------

def is.c(+c: Nat, h: {c == U32.to_nat(65410) : Nat}) -> {65410 == Gr.U(c) : U32}:
  %Equal.sym(Nat, c, U32.to_nat(65410), h) : {65410 == Gr.U(_) : U32}
  Nu.of(65410)

def c.fits(+c: Nat, h: {c == U32.to_nat(65410) : Nat}) -> Ne.Fits(Nms.n31(), c):
  %Equal.sym(Nat, c, U32.to_nat(65410), h) : Ne.Fits(Nms.n31(), _)
  high.fits(U32.to_nat(65410), Nu.to.fits(65410), (%Nu.of(65410) : {U32.is_ge(_, 2147483648) == False{} : Bool}; {==} : {U32.is_ge(Gr.U(U32.to_nat(65410)), 2147483648) == False{} : Bool}))

def sum.is(+a: Nat, +b: Nat, +c: Nat, h: {Nat.add(a, b) == c : Nat}) -> {Nat.add(b, a) == c : Nat}:
  %h : {Nat.add(b, a) == _ : Nat}
  K.add.comm(b, a)

def last.more(+s: Bool, +f: Nat, +x: Nat, +b: Nat, +c: Nat, +h: Dg.Top(Nms.n31(), f), +fx: Ne.Fits(Nms.n31(), x), +hc: {65410 == Gr.U(c) : U32}, +ht: Ne.Fits(Nms.n26(), Dg.Lose(6n, f)), +e: {Nat.add(b, c) == x : Nat}) ->
  {Ro.Last(Ro.Sign(s), U32.sub(Gr.U(x), 65410), Gr.U(f)) == U32{Fi.Final(s, Dg.Lose(6n, f), Gr.U(x), U32.max(Gr.U(x), 65410))} : U32}:
  +fs = {(%Equal.sym(Nat, Nat.add(b, c), x, e) : Ne.Fits(Nms.n31(), _); fx) : Ne.Fits(Nms.n31(), Nat.add(b, c))}
  %e : {Ro.Last(Ro.Sign(s), U32.sub(Gr.U(_), 65410), Gr.U(f)) == U32{Fi.Final(s, Dg.Lose(6n, f), Gr.U(_), U32.max(Gr.U(_), 65410))} : U32}
  %Equal.sym(Fi.Bits(), Fi.Final(s, Dg.Lose(6n, f), Gr.U(Nat.add(b, c)), U32.max(Gr.U(Nat.add(b, c)), 65410)), Fi.Done(s, b, Dg.Lose(6n, f)), Fi.normal(s, Dg.Lose(6n, f), b, c, ht, hc, Nu.small(Nms.n31(), Nat.add(b, c), {==}, fs))) :
    {Ro.Last(Ro.Sign(s), U32.sub(Gr.U(Nat.add(b, c)), 65410), Gr.U(f)) == U32{_} : U32}
  %Equal.sym(U32, U32.sub(Gr.U(Nat.add(b, c)), 65410), Gr.U(b), (%Equal.sym(U32, 65410, Gr.U(c), hc) : {U32.sub(Gr.U(Nat.add(b, c)), _) == Gr.U(b) : U32}; Gr.eq([b, c], [], Gr.G.s{Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.n{Li.E.v{0n}}, {==}) : {U32.sub(Gr.U(Nat.add(b, c)), 65410) == Gr.U(b) : U32})) :
    {Ro.Last(Ro.Sign(s), _, Gr.U(f)) == U32{Fi.Done(s, b, Dg.Lose(6n, f))} : U32}
  more(s, f, b, h, N.fits.add(Nms.n31(), b, c, fs))

def last.less(+s: Bool, +f: Nat, +x: Nat, +d: Nat, +c: Nat, +h: Dg.Top(Nms.n31(), f), +fc: Ne.Fits(Nms.n31(), c), +hc: {65410 == Gr.U(c) : U32}, +ht: Ne.Fits(Nms.n26(), Dg.Lose(6n, f)), +e: {Nat.add(d, x) == c : Nat}, +l: Li.Le(1n, d)) ->
  {Ro.Last(Ro.Sign(s), U32.sub(Gr.U(x), 65410), Gr.U(f)) == U32{Fi.Final(s, Dg.Lose(6n, f), Gr.U(x), U32.max(Gr.U(x), 65410))} : U32}:
  %Equal.sym(Fi.Bits(), Fi.Final(s, Dg.Lose(6n, f), Gr.U(x), U32.max(Gr.U(x), 65410)), Fi.Done(s, 0n, Dg.Lose(Bool.pick(Nat, Nat.is_lt(d, Nms.n26()), d, Nms.n26()), Dg.Lose(6n, f))), Fi.less(s, Dg.Lose(6n, f), x, d, c, ht, hc, Nu.small(Nms.n31(), c, {==}, fc), e, l)) :
    {Ro.Last(Ro.Sign(s), U32.sub(Gr.U(x), 65410), Gr.U(f)) == U32{_} : U32}
  less(s, f, U32.sub(Gr.U(x), 65410), d, h, N.fits.le(Nms.n31(), d, c, Li.le([d, c, x], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, [d, c, x]), Li.Ev(Li.E.v{1n}, [d, c, x]), e), Unit{}), {==}), fc), l,
    (%Equal.sym(U32, 65410, Gr.U(c), hc) : {0 == U32.add(U32.sub(Gr.U(x), _), Gr.U(d)) : U32}; %e : {0 == U32.add(U32.sub(Gr.U(x), Gr.U(_)), Gr.U(d)) : U32}; Gr.eq([x, d], [], Gr.G.k{0}, Gr.G.a{Gr.G.s{Gr.G.n{Li.E.v{0n}}, Gr.G.n{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}}, Gr.G.n{Li.E.v{1n}}}, {==}) : {0 == U32.add(U32.sub(Gr.U(x), 65410), Gr.U(d)) : U32}))

def last.of(o: Bool, +s: Bool, +f: Nat, +x: Nat, +c: Nat, +h: Dg.Top(Nms.n31(), f), +fx: Ne.Fits(Nms.n31(), x), +fc: Ne.Fits(Nms.n31(), c), +hc: {65410 == Gr.U(c) : U32}, +ht: Ne.Fits(Nms.n26(), Dg.Lose(6n, f)), +z: {Nat.is_lt(x, c) == o : Bool}) ->
  {Ro.Last(Ro.Sign(s), U32.sub(Gr.U(x), 65410), Gr.U(f)) == U32{Fi.Final(s, Dg.Lose(6n, f), Gr.U(x), U32.max(Gr.U(x), 65410))} : U32}:
  match o:
    case False{}:
      +e = {sum.is(c, Nat.sub(x, c), x, K.le.sub(c, x, K.lt.not(x, c, z))) : {Nat.add(Nat.sub(x, c), c) == x : Nat}}
      last.more(s, f, x, Nat.sub(x, c), c, h, fx, hc, ht, e)
    case True{}:
      +l = {K.lt.le(x, c, z) : Li.Le(1n+x, c)}
      +e = {sum.is(x, Nat.sub(c, x), c, K.le.sub(x, c, K.lt.weak(x, c, z))) : {Nat.add(Nat.sub(c, x), x) == c : Nat}}
      last.less(s, f, x, Nat.sub(c, x), c, h, fc, hc, ht, e, Li.le([Nat.sub(c, x), x, c], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.Two{Li.E.v{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}], Li.E.k{1n}, Li.E.v{0n}, (l, (Li.eq.le(Li.Ev(Li.E.v{2n}, [Nat.sub(c, x), x, c]), Li.Ev(Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, [Nat.sub(c, x), x, c]), Li.flip(Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}, [Nat.sub(c, x), x, c], e)), Unit{})), {==}))

def last.if(o: Bool, +s: Bool, +f: Nat, +x: Nat, +c: Nat, +q: U32, +h: Dg.Top(Nms.n31(), f), +fx: Ne.Fits(Nms.n31(), x), +fc: Ne.Fits(Nms.n31(), c), +hc: {65410 == Gr.U(c) : U32}, +e: {U32.add(q, 25) == Gr.U(x) : U32}, +z: {Nat.is_lt(x, c) == o : Bool}) ->
  {Ro.Last(Ro.Sign(s), U32.sub(Gr.U(x), 65410), Gr.U(f)) == U32{Fl.Float.round.final(Nms.n23(), 8n, s, N.from(Nms.n26(), Dg.Lose(6n, f)), q)} : U32}:
  +t = {Dg.Lose(6n, f) : Nat}
  +ht = {lose.fits(6n, Nms.n25(), f, Dg.fits.of(Nms.n31(), f, h)) : Ne.Fits(Nms.n26(), Dg.Lose(6n, f))}
  %Equal.sym(Fi.Bits(), Fl.Float.round.final(Nms.n23(), 8n, s, N.from(Nms.n26(), t), q), Fi.Final(s, t, Gr.U(x), U32.max(Gr.U(x), 65410)), Fi.final.x(s, t, x, q, e)) :
    {Ro.Last(Ro.Sign(s), U32.sub(Gr.U(x), 65410), Gr.U(f)) == U32{_} : U32}
  last.of(o, s, f, x, c, h, fx, fc, hc, ht, z)

def not.zero(+k: Nat, m: Nat, +h: Dg.Top(k, m), +f: Nu.Fits(m)) -> {U32.is_eq(Gr.U(m), 0) == False{} : Bool}:
  Ne.zero.not(Nms.n32(), k, m, h, f)

# the machine shifts by j digits, so that the number has 32
def shifted(+k: Nat, +j: Nat, +m: Nat, +h: Dg.Top(k, m), +i: Dg.Eq(Nat.add(j, k), Nms.n31())) -> {Ro.Shift(Gr.U(m)) == Gr.U(j) : U32}:
  %Equal.sym(U32, Le.Len(Gr.U(m)), Gr.U(1n+k), Le.len(k, m, h, Li.le([k, j], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.k{Nms.n31()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n32()}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, [k, j]), Li.Ev(Li.E.k{Nms.n31()}, [k, j]), i), Unit{}), {==}))) : {U32.sub(32, _) == Gr.U(j) : U32}
  %(Gr.eq([j, k], [], Gr.G.s{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}}, Gr.G.n{Li.E.v{0n}}, {==})) : {U32.sub(32, Gr.U(1n+k)) == _ : U32}
  %Equal.sym(Nat, Nat.add(j, k), Nms.n31(), i) : {U32.sub(32, Gr.U(1n+k)) == U32.sub(Gr.U(1n+_), Gr.U(1n+k)) : U32}
  {==}

def round.of(+s: Bool, +q: U32, +m: Nat, +k: Nat, +j: Nat, +x: Nat, +c: Nat, +h: Dg.Top(k, m), +i: Dg.Eq(Nat.add(j, k), Nms.n31()), +fx: Ne.Fits(Nms.n31(), x), +e: {U32.add(q, Gr.U(k)) == Gr.U(x) : U32}, +ec: {c == U32.to_nat(65410) : Nat}) ->
  {Ro.Round(Ro.Sign(s), U32.sub(q, 65378), Gr.U(m)) == U32{Ne.Near(s, k, m, q)} : U32}:
  +fm = {N.fits.le(Nms.n32(), m, Q.times2(j, m), Ei.up(j, m), (%(Li.eq([j, k], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{Nms.n31()}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{Nms.n32()}, (i, Unit{}), {==}, {==})) : Ne.Fits(_, Q.times2(j, m)); D.fits.times2(j, 1n+k, m, Dg.fits.of(k, m, h)) : Nu.Fits(Q.times2(j, m)))) : Nu.Fits(m)}
  +ht = {(%i : Dg.Top(_, Q.times2(j, m)); %K.add.comm(k, j) : Dg.Top(_, Q.times2(j, m)); Dg.top.times2(k, j, m, h)) : Dg.Top(Nms.n31(), Q.times2(j, m))}
  %Equal.sym(Bool, U32.is_eq(Gr.U(m), 0), False{}, not.zero(k, m, h, fm)) :
    {Bool.pick(U32, Bool.not(_), Ro.Last(Ro.Sign(s), U32.sub(U32.sub(U32.sub(q, 65378), Ro.Shift(Gr.U(m))), 1), O.Left(Gr.U(m), Wo.Bits(Ro.Shift(Gr.U(m))))), U32.or(0, Ro.Sign(s))) == U32{Ne.Near(s, k, m, q)} : U32}
  %Equal.sym(U32, Ro.Shift(Gr.U(m)), Gr.U(j), shifted(k, j, m, h, i)) :
    {Ro.Last(Ro.Sign(s), U32.sub(U32.sub(U32.sub(q, 65378), _), 1), O.Left(Gr.U(m), Wo.Bits(_))) == U32{Ne.Near(s, k, m, q)} : U32}
  %Equal.sym(Nat, Wo.Bits(Gr.U(j)), j, Ro.amount(j, K.le.lt(j, Nms.n32(), Li.le([j, k], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{Nms.n31()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n32()}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, [j, k]), Li.Ev(Li.E.k{Nms.n31()}, [j, k]), i), Unit{}), {==})))) :
    {Ro.Last(Ro.Sign(s), U32.sub(U32.sub(U32.sub(q, 65378), Gr.U(j)), 1), O.Left(Gr.U(m), _)) == U32{Ne.Near(s, k, m, q)} : U32}
  %Equal.sym(U32, O.Left(Gr.U(m), j), Gr.U(Q.times2(j, m)), Nu.left(j, m)) :
    {Ro.Last(Ro.Sign(s), U32.sub(U32.sub(U32.sub(q, 65378), Gr.U(j)), 1), _) == U32{Ne.Near(s, k, m, q)} : U32}
  %Dg.lose.move(6n, j, k, Nms.n25(), m, Li.eq([k, j], [Li.Two{Li.E.k{Nms.n31()}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}], Li.E.a{Li.E.k{6n}, Li.E.k{Nms.n25()}}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Li.flip(Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.k{Nms.n31()}, [k, j], i), Unit{}), {==}, {==})) :
    {Ro.Last(Ro.Sign(s), U32.sub(U32.sub(U32.sub(q, 65378), Gr.U(j)), 1), Gr.U(Q.times2(j, m))) == U32{Fl.Float.round.final(Nms.n23(), 8n, s, N.from(Nms.n26(), _), U32.sub(U32.add(q, Gr.U(k)), 25))} : U32}
  %Equal.sym(U32, U32.sub(U32.sub(U32.sub(q, 65378), Gr.U(j)), 1), U32.sub(Gr.U(x), 65410),
      (%(Gr.eq([j, k], [q], Gr.G.s{Gr.G.a{Gr.G.s{Gr.G.s{Gr.G.v{0n}, Gr.G.k{65378}}, Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.k{1}}, Gr.G.s{Gr.G.s{Gr.G.s{Gr.G.v{0n}, Gr.G.k{65378}}, Gr.G.n{Li.E.v{0n}}}, Gr.G.k{1}}, {==})) : {_ == U32.sub(Gr.U(x), 65410) : U32};
       %Equal.sym(Nat, Nat.add(j, k), Nms.n31(), i) : {U32.sub(U32.add(U32.sub(U32.sub(q, 65378), Gr.U(_)), Gr.U(k)), 1) == U32.sub(Gr.U(x), 65410) : U32};
       %e : {U32.sub(U32.add(U32.sub(U32.sub(q, 65378), 31), Gr.U(k)), 1) == U32.sub(_, 65410) : U32};
       Gr.eq([k], [q], Gr.G.s{Gr.G.a{Gr.G.s{Gr.G.s{Gr.G.v{0n}, Gr.G.k{65378}}, Gr.G.k{31}}, Gr.G.n{Li.E.v{0n}}}, Gr.G.k{1}}, Gr.G.s{Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.v{0n}}}, Gr.G.k{65410}}, {==}) : {U32.sub(U32.sub(U32.sub(q, 65378), Gr.U(j)), 1) == U32.sub(Gr.U(x), 65410) : U32})) :
    {Ro.Last(Ro.Sign(s), _, Gr.U(Q.times2(j, m))) == U32{Fl.Float.round.final(Nms.n23(), 8n, s, N.from(Nms.n26(), Dg.Lose(6n, Q.times2(j, m))), U32.sub(U32.add(q, Gr.U(k)), 25))} : U32}
  last.if(Nat.is_lt(x, c), s, Q.times2(j, m), x, c, U32.sub(U32.add(q, Gr.U(k)), 25), ht, fx, c.fits(c, ec), is.c(c, ec),
    (%e : {U32.add(U32.sub(U32.add(q, Gr.U(k)), 25), 25) == _ : U32}; Gr.eq([k], [q], Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.v{0n}}}, Gr.G.k{25}}, Gr.G.k{25}}, Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.v{0n}}}, {==}) : {U32.add(U32.sub(U32.add(q, Gr.U(k)), 25), 25) == Gr.U(x) : U32}), {==})

# FACT: the machine rounds the number m of 1 + k digits as Float.round does
def round(+s: Bool, +q: U32, +m: Nat, +k: Nat, +x: Nat, +h: Dg.Top(k, m), +l: Li.Le(k, Nms.n31()), +fx: Ne.Fits(Nms.n31(), x), +e: {U32.add(q, Gr.U(k)) == Gr.U(x) : U32}) ->
  {Ro.Round(Ro.Sign(s), U32.sub(q, 65378), Gr.U(m)) == U32{Ne.Near(s, k, m, q)} : U32}:
  round.of(s, q, m, k, Nat.sub(Nms.n31(), k), x, U32.to_nat(65410), h, sum.is(k, Nat.sub(Nms.n31(), k), Nms.n31(), K.le.sub(k, Nms.n31(), l)), fx, e, {==})

def zero(+s: Bool, +e: U32) -> {Ro.Round(Ro.Sign(s), e, 0) == U32{Fl.Float.zero(Nms.n23(), 8n, s)} : U32}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}
