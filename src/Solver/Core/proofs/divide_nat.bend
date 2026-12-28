# Facts about Wasm: quotients and remainders
# ==========================================
#
# Compiler/shared/wasm/divide.bend on lin_nat.bend, so that the solver's proofs do not reach the laws of Naive.
# The instructions div_u and rem_u are Sd.Word.divmod, which works on bits from the highest one
# on. It gives what Nat.divmod gives for the numbers of its words; so does U32.divmod.go.

import Base
import ../../../Shared/shared.bend as Sd
import ./lin_nat.bend as Li
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/word.bend as W
import ../../../Compiler/shared/wasm/half.bend as H
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/access.bend as A

def Le(-a: Nat, -b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# Nat.divmod
# ----------

# a is q times 1 + c, and r more
def Is(a: Nat, q: Nat, c: Nat, r: Nat) -> Data:
  K.P2({a == Nat.add(Nat.mul(q, 1n+c), r) : Nat}, {Nat.is_le(r, c) == True{} : Bool})

def le.right(+a: Nat, +b: Nat) -> {Nat.is_le(b, Nat.add(a, b)) == True{} : Bool}:
  %K.add.comm(b, a) : {Nat.is_le(b, _) == True{} : Bool}
  K.le.add(b, a)

# n is left; it is c less r until the next unit of the quotient
def go(n: Nat, m: Nat, +d: Nat, +r: Nat, +a: Nat, +c: Nat, +e: {a == Nat.add(n, Nat.add(Nat.mul(d, 1n+c), r)) : Nat}, +h: {c == Nat.add(m, r) : Nat}) ->
  Is(a, Nat.div.go(Nat.divmod.go(n, m, d, r)), c, Nat.mod.go(Nat.divmod.go(n, m, d, r))):
  match n m:
    case 0n +m0:
      (e, (%Equal.sym(Nat, c, Nat.add(m0, r), h) : {Nat.is_le(r, _) == True{} : Bool}; le.right(m0, r)))
    case 1n++p 0n:
      +x = Nat.mul(d, 1n+c)
      go(p, r, 1n+d, 0n, a, c, Equal.trans(Nat, a, 1n+Nat.add(p, Nat.add(x, r)), Nat.add(p, Nat.add(1n+Nat.add(c, x), 0n)), e,
          (%Equal.sym(Nat, c, r, h) : {1n+Nat.add(p, Nat.add(x, r)) == Nat.add(p, Nat.add(1n+Nat.add(_, x), 0n)) : Nat}; Li.lineq([p, x, r], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}, Li.Ex.k{0n}}}, {==}))),
        Equal.trans(Nat, c, r, Nat.add(r, 0n), h, Equal.sym(Nat, Nat.add(r, 0n), r, K.add.zero(r))))
    case 1n++p 1n++q:
      +x = Nat.mul(d, 1n+c)
      go(p, q, d, 1n+r, a, c, Equal.trans(Nat, a, 1n+Nat.add(p, Nat.add(x, r)), Nat.add(p, Nat.add(x, 1n+r)), e, Li.lineq([p, x, r], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}, {==})),
        Equal.trans(Nat, c, 1n+Nat.add(q, r), Nat.add(q, 1n+r), h, Equal.sym(Nat, Nat.add(q, 1n+r), 1n+Nat.add(q, r), K.add.succ(q, r))))

# what Nat.divmod gives for 1 + c
def divmod.is(+a: Nat, +c: Nat) -> Is(a, Nat.div(a, 1n+c), c, Nat.mod(a, 1n+c)):
  go(a, c, 0n, 0n, a, c, Equal.sym(Nat, Nat.add(a, 0n), a, K.add.zero(a)), Equal.sym(Nat, Nat.add(c, 0n), c, K.add.zero(c)))

# no quotient but one
def past(-G: Type, +c: Nat, +x: Nat, +r: Nat, +r2: Nat, h: {Nat.is_le(r, c) == True{} : Bool}, e: {r == Nat.add(1n+Nat.add(c, x), r2) : Nat}) -> G:
  +g = {(%e : {Nat.is_le(_, c) == True{} : Bool}; h) : {Nat.is_le(Nat.add(1n+Nat.add(c, x), r2), c) == True{} : Bool}}
  K.ff(G, Li.lin([c, x, r2], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.v{0n}}], Li.Ex.k{1n}, Li.Ex.k{0n}, {==}, (g, {==})))

def uniq.up(-p: Nat, -s: Nat, -r: Nat, -r2: Nat, i: K.P2({p == s : Nat}, {r == r2 : Nat})) -> K.P2({1n+p == 1n+s : Nat}, {r == r2 : Nat}):
  (a, b) = i
  (Equal.cong(Nat, Nat, x => 1n+x, p, s, a), b)

def uniq(q: Nat, +r: Nat, q2: Nat, +r2: Nat, +c: Nat, +e: {Nat.add(Nat.mul(q, 1n+c), r) == Nat.add(Nat.mul(q2, 1n+c), r2) : Nat}, +h: {Nat.is_le(r, c) == True{} : Bool}, +h2: {Nat.is_le(r2, c) == True{} : Bool}) -> K.P2({q == q2 : Nat}, {r == r2 : Nat}):
  match q q2:
    case 0n 0n:
      ({==}, e)
    case 0n 1n++s:
      past(K.P2({0n == 1n+s : Nat}, {r == r2 : Nat}), c, Nat.mul(s, 1n+c), r, r2, h, e)
    case 1n++p 0n:
      past(K.P2({1n+p == 0n : Nat}, {r == r2 : Nat}), c, Nat.mul(p, 1n+c), r2, r, h2, Equal.sym(Nat, Nat.add(1n+Nat.add(c, Nat.mul(p, 1n+c)), r), r2, e))
    case 1n++p 1n++s:
      +x = Nat.mul(p, 1n+c)
      +y = Nat.mul(s, 1n+c)
      uniq.up(p, s, r, r2, uniq(p, r, s, r2, c, Li.cancel(1n+c, Nat.add(x, r), Nat.add(y, r2),
        Equal.trans(Nat, Nat.add(Nat.add(x, r), 1n+c), Nat.add(1n+Nat.add(c, x), r), Nat.add(Nat.add(y, r2), 1n+c), Li.lineq([x, r, c], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, {==}),
          Equal.trans(Nat, Nat.add(1n+Nat.add(c, x), r), Nat.add(1n+Nat.add(c, y), r2), Nat.add(Nat.add(y, r2), 1n+c), e, Li.lineq([c, y, r2], Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==})))), h, h2))

def divmod.two(+a: Nat, +q: Nat, +c: Nat, +r: Nat, +e: {a == Nat.add(Nat.mul(q, 1n+c), r) : Nat}, +h: {Nat.is_le(r, c) == True{} : Bool}, j: Is(a, Nat.div(a, 1n+c), c, Nat.mod(a, 1n+c))) -> K.P2({Nat.div(a, 1n+c) == q : Nat}, {Nat.mod(a, 1n+c) == r : Nat}):
  (f, g) = j
  uniq(Nat.div(a, 1n+c), Nat.mod(a, 1n+c), q, r, c, Equal.trans(Nat, Nat.add(Nat.mul(Nat.div(a, 1n+c), 1n+c), Nat.mod(a, 1n+c)), a, Nat.add(Nat.mul(q, 1n+c), r), Equal.sym(Nat, a, Nat.add(Nat.mul(Nat.div(a, 1n+c), 1n+c), Nat.mod(a, 1n+c)), f), e), g, h)

# so these are the quotient and the remainder
def divmod.of(+a: Nat, +q: Nat, +c: Nat, +r: Nat, i: Is(a, q, c, r)) -> K.P2({Nat.div(a, 1n+c) == q : Nat}, {Nat.mod(a, 1n+c) == r : Nat}):
  (+e, +h) = i
  divmod.two(a, q, c, r, e, h, divmod.is(a, c))

# A shift that keeps the last bit
# -------------------------------

def bool.same(a: Bool, b: Bool, f: {a == True{} : Bool} -> {b == True{} : Bool}, g: {b == True{} : Bool} -> {a == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      Equal.sym(Bool, False{}, True{}, f({==}))
    case False{} True{}:
      g({==})
    case False{} False{}:
      {==}

def fits.next(+b: Bool, +n: Nat, +w: Nat) -> {N.fits(w, n) == N.fits(1n+w, Q.bit(b, n)) : Bool}:
  bool.same(N.fits(w, n), N.fits(1n+w, Q.bit(b, n)), h => Q.fits.bit(b, n, w, h), h => Q.fits.unbit(b, n, w, h))

# the pair of the bit that a shift of r puts out, and the word that stays
def Out(+w: Nat, +n: Nat) -> Bool & Word(w):
  (Bool.not(N.fits(w, n)), N.from(w, n))

def shl_out.none(c: Bool, r: Nat, h: {N.fits(0n, r) == True{} : Bool}) -> {Word.shl.out(0n, c, N.from(0n, r)) == Out(0n, Q.bit(c, r)) : Bool & Word(0n)}:
  match c r:
    case False{} 0n:
      {==}
    case True{} 0n:
      {==}
    case +c0 1n+(+p):
      K.ff({Word.shl.out(0n, c0, N.from(0n, 1n+p)) == Out(0n, Q.bit(c0, 1n+p)) : Bool & Word(0n)}, h)

def shl_out(w: Nat, +c: Bool, +r: Nat, +h: {N.fits(w, r) == True{} : Bool}) -> {Word.shl.out(w, c, N.from(w, r)) == Out(w, Q.bit(c, r)) : Bool & Word(w)}:
  match w:
    case 0n:
      shl_out.none(c, r, h)
    case 1n++p:
      %Equal.sym(Word(1n+p), N.from(1n+p, r), WCon{Q.odd(r), N.from(p, Q.half(r))}, Q.from.half(r, p)) : {Word.shl.out(1n+p, c, _) == Out(1n+p, Q.bit(c, r)) : Bool & Word(1n+p)}
      %Equal.sym(Bool & Word(p), Word.shl.out(p, Q.odd(r), N.from(p, Q.half(r))), Out(p, Q.bit(Q.odd(r), Q.half(r))), shl_out(p, Q.odd(r), Q.half(r), Q.fits.half(r, p, h))) :
        {Word.shl.out.con(p, c, _) == Out(1n+p, Q.bit(c, r)) : Bool & Word(1n+p)}
      %Equal.sym(Nat, Q.bit(Q.odd(r), Q.half(r)), r, Q.halves(r)) : {Word.shl.out.con(p, c, Out(p, _)) == Out(1n+p, Q.bit(c, r)) : Bool & Word(1n+p)}
      %fits.next(c, r, p) : {Word.shl.out.con(p, c, Out(p, r)) == (Bool.not(_), N.from(1n+p, Q.bit(c, r))) : Bool & Word(1n+p)}
      %Equal.sym(Word(1n+p), N.from(1n+p, Q.bit(c, r)), WCon{c, N.from(p, r)}, Q.from.bit(c, r, p)) : {Word.shl.out.con(p, c, Out(p, r)) == (Bool.not(N.fits(p, r)), _) : Bool & Word(1n+p)}
      {==}

# One step
# --------

def ge.le(a: Nat, b: Nat) -> {Cmp.is_ge(Nat.cmp(a, b)) == Nat.is_le(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      ge.le(p, q)

# whether the divisor b goes into n, of which the bits past w are in the bit before them
def Goes(+w: Nat, +n: Nat, +b: Nat) -> Bool:
  Bool.or(Bool.not(N.fits(w, n)), Cmp.is_ge(Word.cmp(w, N.from(w, n), N.from(w, b))))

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

def le.total(+a: Nat, +b: Nat, c: Bool, e: {Nat.is_le(a, b) == c : Bool}) -> Either<&2, &2, {Nat.is_le(a, b) == True{} : Bool}, {Nat.is_le(b, a) == True{} : Bool}>:
  match c:
    case True{}:
      Inl{e}
    case False{}:
      Inr{le.other(a, b, e)}

def goes.past(+w: Nat, +n: Nat, +b: Nat, +hb: {N.fits(w, b) == True{} : Bool}, e: {N.fits(w, n) == False{} : Bool}, t: Either<&2, &2, {Nat.is_le(b, n) == True{} : Bool}, {Nat.is_le(n, b) == True{} : Bool}>) -> {Nat.is_le(b, n) == True{} : Bool}:
  match t:
    case Inl{h}:
      h
    case Inr{+h}:
      K.ft({Nat.is_le(b, n) == True{} : Bool}, (%N.fits.le(w, n, b, h, hb) : {_ == False{} : Bool}; e))

def goes.if(f: Bool, +w: Nat, +n: Nat, +b: Nat, +hb: {N.fits(w, b) == True{} : Bool}, +e: {N.fits(w, n) == f : Bool}) -> {Bool.or(Bool.not(f), Cmp.is_ge(Word.cmp(w, N.from(w, n), N.from(w, b)))) == Nat.is_le(b, n) : Bool}:
  match f:
    case True{}:
      %Equal.sym(Cmp, Word.cmp(w, N.from(w, n), N.from(w, b)), Nat.cmp(n, b), Q.cmp(w, n, b, e, hb)) : {Cmp.is_ge(_) == Nat.is_le(b, n) : Bool}
      ge.le(n, b)
    case False{}:
      Equal.sym(Bool, Nat.is_le(b, n), True{}, goes.past(w, n, b, hb, e, le.total(b, n, Nat.is_le(b, n), {==})))

def goes(+w: Nat, +n: Nat, +b: Nat, +hb: {N.fits(w, b) == True{} : Bool}) -> {Goes(w, n, b) == Nat.is_le(b, n) : Bool}:
  goes.if(N.fits(w, n), w, n, b, hb, {==})

def Left(g: Bool, n: Nat, b: Nat) -> Nat:
  match g:
    case True{}:
      Nat.sub(n, b)
    case False{}:
      n

def fin(g: Bool, +p: Nat, +w: Nat, +q: Nat, +n: Nat, +b: Nat, +e: {Nat.is_le(b, n) == g : Bool}) ->
  {Sd.Word.divmod.fin(p, w, N.from(p, q), N.from(w, n), N.from(w, b), g) == (N.from(1n+p, Q.bit(g, q)), N.from(w, Left(g, n, b))) : Word(1n+p) & Word(w)}:
  match g:
    case True{}:
      %Equal.sym(Word(1n+p), N.from(1n+p, Q.bit(True{}, q)), WCon{True{}, N.from(p, q)}, Q.from.bit(True{}, q, p)) :
        {Sd.Word.divmod.fin(p, w, N.from(p, q), N.from(w, n), N.from(w, b), True{}) == (_, N.from(w, Nat.sub(n, b))) : Word(1n+p) & Word(w)}
      %N.sub.le(n, b, w, e) : {Sd.Word.divmod.fin(p, w, N.from(p, q), N.from(w, n), N.from(w, b), True{}) == (WCon{True{}, N.from(p, q)}, _) : Word(1n+p) & Word(w)}
      {==}
    case False{}:
      %Equal.sym(Word(1n+p), N.from(1n+p, Q.bit(False{}, q)), WCon{False{}, N.from(p, q)}, Q.from.bit(False{}, q, p)) :
        {Sd.Word.divmod.fin(p, w, N.from(p, q), N.from(w, n), N.from(w, b), False{}) == (_, N.from(w, n)) : Word(1n+p) & Word(w)}
      {==}

# The numbers of a step
# ---------------------

def one(o: Bool) -> Nat:
  match o:
    case True{}:
      1n
    case False{}:
      0n

def bit.sum(o: Bool, +n: Nat) -> {Q.bit(o, n) == Nat.add(one(o), Nat.add(n, n)) : Nat}:
  match o:
    case True{}:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.double(n), Nat.add(n, n), Q.twice(n))
    case False{}:
      Q.twice(n)

def mul.twice(+q: Nat, +b: Nat) -> {Nat.mul(Nat.double(q), b) == Nat.add(Nat.mul(q, b), Nat.mul(q, b)) : Nat}:
  Equal.trans(Nat, Nat.mul(Nat.double(q), b), Nat.double(Nat.mul(q, b)), Nat.add(Nat.mul(q, b), Nat.mul(q, b)), U.mul.even(q, b), Q.twice(Nat.mul(q, b)))

# with one bit more, twice the quotient goes in, and what was left twice and the bit are left
def more(+o: Bool, +a: Nat, +m: Nat, +r: Nat, h: {a == Nat.add(m, r) : Nat}) -> {Q.bit(o, a) == Nat.add(Nat.add(m, m), Q.bit(o, r)) : Nat}:
  %Equal.sym(Nat, a, Nat.add(m, r), h) : {Q.bit(o, _) == Nat.add(Nat.add(m, m), Q.bit(o, r)) : Nat}
  %Equal.sym(Nat, Q.bit(o, Nat.add(m, r)), Nat.add(one(o), Nat.add(Nat.add(m, r), Nat.add(m, r))), bit.sum(o, Nat.add(m, r))) : {_ == Nat.add(Nat.add(m, m), Q.bit(o, r)) : Nat}
  %Equal.sym(Nat, Q.bit(o, r), Nat.add(one(o), Nat.add(r, r)), bit.sum(o, r)) : {Nat.add(one(o), Nat.add(Nat.add(m, r), Nat.add(m, r))) == Nat.add(Nat.add(m, m), _) : Nat}
  Li.lineq([one(o), m, r], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}}}, {==})

def le.less(c: Nat, n: Nat, h: {Nat.is_le(1n+c, n) == False{} : Bool}) -> {Nat.is_le(n, c) == True{} : Bool}:
  match c n:
    case +c0 0n:
      K.le.of_zero(c0)
    case 0n 1n+(+q):
      K.ft({Nat.is_le(1n+q, 0n) == True{} : Bool}, (%K.le.of_zero(q) : {_ == False{} : Bool}; h))
    case 1n+p 1n+q:
      le.less(p, q, h)

def one.le(o: Bool) -> {Nat.is_le(one(o), 1n) == True{} : Bool}:
  match o:
    case True{}:
      {==}
    case False{}:
      {==}

# what is left of n = bit(o, r) after 1 + c went in
def rest.le(+o: Bool, +r: Nat, +c: Nat, +t: Nat, h: {Nat.is_le(r, c) == True{} : Bool}, +e: {Nat.add(1n+c, t) == Q.bit(o, r) : Nat}) -> {Nat.is_le(t, c) == True{} : Bool}:
  +g = {(%Equal.sym(Nat, Nat.add(1n+c, t), Q.bit(o, r), e) : {Nat.is_le(_, Nat.add(one(o), Nat.add(r, r))) == True{} : Bool}; (%Equal.sym(Nat, Q.bit(o, r), Nat.add(one(o), Nat.add(r, r)), bit.sum(o, r)) : {Nat.is_le(_, Nat.add(one(o), Nat.add(r, r))) == True{} : Bool}; K.le.refl(Nat.add(one(o), Nat.add(r, r))))) : {Nat.is_le(Nat.add(1n+c, t), Nat.add(one(o), Nat.add(r, r))) == True{} : Bool}}
  Li.lin([c, t, one(o), r], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{3n}}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.k{1n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.v{0n}}], Li.Ex.v{1n}, Li.Ex.v{0n}, {==}, (g, (one.le(o), (h, {==}))))

def next(g: Bool, +o: Bool, +a: Nat, +q: Nat, +c: Nat, +r: Nat, +h: {a == Nat.add(Nat.mul(q, 1n+c), r) : Nat}, +l: {Nat.is_le(r, c) == True{} : Bool}, +e: {Nat.is_le(1n+c, Q.bit(o, r)) == g : Bool}) -> Is(Q.bit(o, a), Q.bit(g, q), c, Left(g, Q.bit(o, r), 1n+c)):
  match g:
    case True{}:
      +n = Q.bit(o, r)
      +m = Nat.mul(q, 1n+c)
      +t = Nat.sub(n, 1n+c)
      +s = {K.le.sub(1n+c, n, e) : {Nat.add(1n+c, t) == n : Nat}}
      (Equal.trans(Nat, Q.bit(o, a), Nat.add(Nat.add(m, m), n), Nat.add(Nat.add(1n+c, Nat.mul(Nat.double(q), 1n+c)), t), more(o, a, m, r, h),
          (%s : {Nat.add(Nat.add(m, m), _) == Nat.add(Nat.add(1n+c, Nat.mul(Nat.double(q), 1n+c)), t) : Nat};
            %Equal.sym(Nat, Nat.mul(Nat.double(q), 1n+c), Nat.add(m, m), mul.twice(q, 1n+c)) : {Nat.add(Nat.add(m, m), Nat.add(1n+c, t)) == Nat.add(Nat.add(1n+c, _), t) : Nat};
            Li.lineq([m, c, t], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}}, {==}))),
        rest.le(o, r, c, t, l, s))
    case False{}:
      +m = Nat.mul(q, 1n+c)
      ((%Equal.sym(Nat, Nat.mul(Nat.double(q), 1n+c), Nat.add(m, m), mul.twice(q, 1n+c)) : {Q.bit(o, a) == Nat.add(_, Q.bit(o, r)) : Nat}; more(o, a, m, r, h)), le.less(c, Q.bit(o, r), e))

# Divisions of words
# ------------------

def Parts(+m: Nat, +w: Nat, q: Nat, r: Nat) -> Word(m) & Word(w):
  (N.from(m, q), N.from(w, r))

# all bits but the first are divided; a: what they are
def step(+p: Nat, +w: Nat, +o: Bool, +a: Nat, +q: Nat, +c: Nat, +r: Nat, i: Is(a, q, c, r), +hb: {N.fits(w, 1n+c) == True{} : Bool}) ->
  {Sd.Word.divmod.rec(p, w, o, N.from(w, 1n+c), Parts(p, w, q, r)) == Parts(1n+p, w, Nat.div(Q.bit(o, a), 1n+c), Nat.mod(Q.bit(o, a), 1n+c)) : Word(1n+p) & Word(w)}:
  (+h, +l) = i
  +n = Q.bit(o, r)
  +g = Nat.is_le(1n+c, n)
  +hr = {N.fits.le(w, r, 1n+c, K.le.succ(r, c, l), hb) : {N.fits(w, r) == True{} : Bool}}
  +j = {divmod.of(Q.bit(o, a), Q.bit(g, q), c, Left(g, n, 1n+c), next(g, o, a, q, c, r, h, l, {==})) : K.P2({Nat.div(Q.bit(o, a), 1n+c) == Q.bit(g, q) : Nat}, {Nat.mod(Q.bit(o, a), 1n+c) == Left(g, n, 1n+c) : Nat})}
  %Equal.sym(Nat, Nat.div(Q.bit(o, a), 1n+c), Q.bit(g, q), K.p2.fst({Nat.div(Q.bit(o, a), 1n+c) == Q.bit(g, q) : Nat}, {Nat.mod(Q.bit(o, a), 1n+c) == Left(g, n, 1n+c) : Nat}, j)) :
    {Sd.Word.divmod.rec(p, w, o, N.from(w, 1n+c), Parts(p, w, q, r)) == Parts(1n+p, w, _, Nat.mod(Q.bit(o, a), 1n+c)) : Word(1n+p) & Word(w)}
  %Equal.sym(Nat, Nat.mod(Q.bit(o, a), 1n+c), Left(g, n, 1n+c), K.p2.snd({Nat.div(Q.bit(o, a), 1n+c) == Q.bit(g, q) : Nat}, {Nat.mod(Q.bit(o, a), 1n+c) == Left(g, n, 1n+c) : Nat}, j)) :
    {Sd.Word.divmod.rec(p, w, o, N.from(w, 1n+c), Parts(p, w, q, r)) == Parts(1n+p, w, Q.bit(g, q), _) : Word(1n+p) & Word(w)}
  %Equal.sym(Bool & Word(w), Word.shl.out(w, o, N.from(w, r)), Out(w, n), shl_out(w, o, r, hr)) :
    {Sd.Word.divmod.shl(p, w, N.from(p, q), N.from(w, 1n+c), _) == Parts(1n+p, w, Q.bit(g, q), Left(g, n, 1n+c)) : Word(1n+p) & Word(w)}
  %Equal.sym(Bool, Goes(w, n, 1n+c), g, goes(w, n, 1n+c, hb)) :
    {Sd.Word.divmod.fin(p, w, N.from(p, q), N.from(w, n), N.from(w, 1n+c), _) == Parts(1n+p, w, Q.bit(g, q), Left(g, n, 1n+c)) : Word(1n+p) & Word(w)}
  fin(g, p, w, q, n, 1n+c, {==})

def none(a: Nat, +w: Nat, +c: Nat, h: {N.fits(0n, a) == True{} : Bool}) -> {Sd.Word.divmod(w, 0n, N.from(0n, a), N.from(w, 1n+c)) == Parts(0n, w, Nat.div(a, 1n+c), Nat.mod(a, 1n+c)) : Word(0n) & Word(w)}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      K.ff({Sd.Word.divmod(w, 0n, N.from(0n, 1n+p), N.from(w, 1n+c)) == Parts(0n, w, Nat.div(1n+p, 1n+c), Nat.mod(1n+p, 1n+c)) : Word(0n) & Word(w)}, h)

# FACT: the words of a and of 1 + c
def words(+w: Nat, m: Nat, +a: Nat, +c: Nat, +ha: {N.fits(m, a) == True{} : Bool}, +hb: {N.fits(w, 1n+c) == True{} : Bool}) ->
  {Sd.Word.divmod(w, m, N.from(m, a), N.from(w, 1n+c)) == Parts(m, w, Nat.div(a, 1n+c), Nat.mod(a, 1n+c)) : Word(m) & Word(w)}:
  match m:
    case 0n:
      none(a, w, c, ha)
    case 1n++p:
      +o = Q.odd(a)
      +h = Q.half(a)
      %Equal.sym(Word(1n+p), N.from(1n+p, a), WCon{o, N.from(p, h)}, Q.from.half(a, p)) :
        {Sd.Word.divmod(w, 1n+p, _, N.from(w, 1n+c)) == Parts(1n+p, w, Nat.div(a, 1n+c), Nat.mod(a, 1n+c)) : Word(1n+p) & Word(w)}
      %Equal.sym(Word(p) & Word(w), Sd.Word.divmod(w, p, N.from(p, h), N.from(w, 1n+c)), Parts(p, w, Nat.div(h, 1n+c), Nat.mod(h, 1n+c)), words(w, p, h, c, Q.fits.half(a, p, ha), hb)) :
        {Sd.Word.divmod.rec(p, w, o, N.from(w, 1n+c), _) == Parts(1n+p, w, Nat.div(a, 1n+c), Nat.mod(a, 1n+c)) : Word(1n+p) & Word(w)}
      %Q.halves(a) : {Sd.Word.divmod.rec(p, w, o, N.from(w, 1n+c), Parts(p, w, Nat.div(h, 1n+c), Nat.mod(h, 1n+c))) == Parts(1n+p, w, Nat.div(_, 1n+c), Nat.mod(_, 1n+c)) : Word(1n+p) & Word(w)}
      step(p, w, o, h, Nat.div(h, 1n+c), c, Nat.mod(h, 1n+c), divmod.is(h, c), hb)

# U32
# ---

# U32.divmod.go works on the same bits
def As(+m: Nat, r: Word(m) & Word(32n)) -> Word(m) & U32:
  (q, w) = r
  (q, U32{w})

def same.fin(-p: Nat, q: Word(p), s: Word(32n), b: Word(32n), g: Bool) -> {U32.divmod.go.fin(p, q, U32{s}, U32{b}, g) == As(1n+p, Sd.Word.divmod.fin(p, 32n, q, s, b, g)) : Word(1n+p) & U32}:
  match g:
    case True{}:
      {==}
    case False{}:
      {==}

def same.shl(+p: Nat, +q: Word(p), +b: Word(32n), t: Bool & Word(32n)) -> {U32.divmod.go.shl(p, q, U32{b}, t) == As(1n+p, Sd.Word.divmod.shl(p, 32n, q, b, t)) : Word(1n+p) & U32}:
  (+c, +s) = t
  same.fin(p, q, s, b, Bool.or(c, Cmp.is_ge(Word.cmp(32n, s, b))))

def same.rec(+p: Nat, +a: Bool, +b: Word(32n), r: Word(p) & Word(32n)) -> {U32.divmod.go.rec(p, a, U32{b}, As(p, r)) == As(1n+p, Sd.Word.divmod.rec(p, 32n, a, b, r)) : Word(1n+p) & U32}:
  (+q, +w) = r
  same.shl(p, q, b, Word.shl.out(32n, a, w))

def same(m: Nat, a: Word(m), +b: Word(32n)) -> {U32.divmod.go(m, a, U32{b}) == As(m, Sd.Word.divmod(32n, m, a, b)) : Word(m) & U32}:
  match m a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+x, +h}:
      %Equal.sym(Word(p) & U32, U32.divmod.go(p, h, U32{b}), As(p, Sd.Word.divmod(32n, p, h, b)), same(p, h, b)) : {U32.divmod.go.rec(p, x, U32{b}, _) == As(1n+p, Sd.Word.divmod.rec(p, 32n, x, b, Sd.Word.divmod(32n, p, h, b))) : Word(1n+p) & U32}
      same.rec(p, x, b, Sd.Word.divmod(32n, p, h, b))

# the number that a word holds
def U32.nat(+a: U32) -> {a == U32{N.from(32n, U32.to_nat(a))} : U32}:
  match a:
    case U32{+w}:
      Equal.cong(Word(32n), U32, v => U32{v}, w, N.from(32n, N.to(32n, w)), Equal.sym(Word(32n), N.from(32n, N.to(32n, w)), w, Q.inc.to(32n, w)))

# FACT: quotient and remainder of the numbers a and 1 + c
def u32.words(+a: Nat, +c: Nat, +ha: {N.fits(32n, a) == True{} : Bool}, +hb: {N.fits(32n, 1n+c) == True{} : Bool}) ->
  {U32.divmod.go(32n, N.from(32n, a), U32{N.from(32n, 1n+c)}) == (N.from(32n, Nat.div(a, 1n+c)), U32{N.from(32n, Nat.mod(a, 1n+c))}) : Word(32n) & U32}:
  %Equal.sym(Word(32n) & U32, U32.divmod.go(32n, N.from(32n, a), U32{N.from(32n, 1n+c)}), As(32n, Sd.Word.divmod(32n, 32n, N.from(32n, a), N.from(32n, 1n+c))), same(32n, N.from(32n, a), N.from(32n, 1n+c))) :
    {_ == (N.from(32n, Nat.div(a, 1n+c)), U32{N.from(32n, Nat.mod(a, 1n+c))}) : Word(32n) & U32}
  %Equal.sym(Word(32n) & Word(32n), Sd.Word.divmod(32n, 32n, N.from(32n, a), N.from(32n, 1n+c)), Parts(32n, 32n, Nat.div(a, 1n+c), Nat.mod(a, 1n+c)), words(32n, 32n, a, c, ha, hb)) :
    {As(32n, _) == (N.from(32n, Nat.div(a, 1n+c)), U32{N.from(32n, Nat.mod(a, 1n+c))}) : Word(32n) & U32}
  {==}

# Bounds
# ------

def le.mul(q: Nat, +c: Nat) -> {Nat.is_le(q, Nat.mul(q, 1n+c)) == True{} : Bool}:
  match q:
    case 0n:
      {==}
    case 1n++p:
      K.le.trans(p, Nat.mul(p, 1n+c), Nat.add(c, Nat.mul(p, 1n+c)), le.mul(p, c), le.right(c, Nat.mul(p, 1n+c)))

def div.is(+a: Nat, +q: Nat, +c: Nat, +r: Nat, i: Is(a, q, c, r)) -> K.P2({Nat.is_le(q, a) == True{} : Bool}, {Nat.is_le(r, a) == True{} : Bool}):
  (+h, _) = i
  +m = Nat.mul(q, 1n+c)
  (K.le.trans(q, m, a, le.mul(q, c), (%Equal.sym(Nat, a, Nat.add(m, r), h) : {Nat.is_le(m, _) == True{} : Bool}; K.le.add(m, r))), (%Equal.sym(Nat, a, Nat.add(m, r), h) : {Nat.is_le(r, _) == True{} : Bool}; le.right(m, r)))

# neither is more than the number
def div.le(+a: Nat, b: Nat) -> {Nat.is_le(Nat.div(a, b), a) == True{} : Bool}:
  match b:
    case 0n:
      K.le.of_zero(a)
    case 1n+(+c):
      K.p2.fst({Nat.is_le(Nat.div(a, 1n+c), a) == True{} : Bool}, {Nat.is_le(Nat.mod(a, 1n+c), a) == True{} : Bool}, div.is(a, Nat.div(a, 1n+c), c, Nat.mod(a, 1n+c), divmod.is(a, c)))

def mod.le(+a: Nat, b: Nat) -> {Nat.is_le(Nat.mod(a, b), a) == True{} : Bool}:
  match b:
    case 0n:
      K.le.refl(a)
    case 1n+(+c):
      K.p2.snd({Nat.is_le(Nat.div(a, 1n+c), a) == True{} : Bool}, {Nat.is_le(Nat.mod(a, 1n+c), a) == True{} : Bool}, div.is(a, Nat.div(a, 1n+c), c, Nat.mod(a, 1n+c), divmod.is(a, c)))

def div.fits(+w: Nat, +a: Nat, +b: Nat, h: {N.fits(w, a) == True{} : Bool}) -> {N.fits(w, Nat.div(a, b)) == True{} : Bool}:
  N.fits.le(w, Nat.div(a, b), a, div.le(a, b), h)

def mod.fits(+w: Nat, +a: Nat, +b: Nat, h: {N.fits(w, a) == True{} : Bool}) -> {N.fits(w, Nat.mod(a, b)) == True{} : Bool}:
  N.fits.le(w, Nat.mod(a, b), a, mod.le(a, b), h)

# Numbers of 32 bits
# ------------------

def zero.is(+b: Nat, +h: {N.fits(32n, b) == True{} : Bool}) -> {U32.is_zero(U.U(b)) == Nat.is_eq(b, 0n) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(U.U(b), U.U(0n)), Nat.cmp(b, 0n), U.cmp(b, 0n, h, {==}))

def bits.u(+n: Nat) -> {U.U(n) == U32{N.from(32n, n)} : U32}:
  N.u32.from(n)

# FACT: U32.div and U32.mod on numbers, 0 too
def u32.div(+a: Nat, b: Nat, +ha: {N.fits(32n, a) == True{} : Bool}, +hb: {N.fits(32n, b) == True{} : Bool}) -> {U32.div(U.U(a), U.U(b)) == U.U(Nat.div(a, b)) : U32}:
  match b:
    case 0n:
      %Equal.sym(U32, U.U(a), U32{N.from(32n, a)}, bits.u(a)) : {U32.div(_, U.U(0n)) == U.U(Nat.div(a, 0n)) : U32}
      {==}
    case 1n++c:
      %Equal.sym(U32, U.U(Nat.div(a, 1n+c)), U32{N.from(32n, Nat.div(a, 1n+c))}, bits.u(Nat.div(a, 1n+c))) : {U32.div(U.U(a), U.U(1n+c)) == _ : U32}
      %Equal.sym(U32, U.U(a), U32{N.from(32n, a)}, bits.u(a)) : {U32.div(_, U.U(1n+c)) == U32{N.from(32n, Nat.div(a, 1n+c))} : U32}
      %Equal.sym(U32, U.U(1n+c), U32{N.from(32n, 1n+c)}, bits.u(1n+c)) : {U32.div(U32{N.from(32n, a)}, _) == U32{N.from(32n, Nat.div(a, 1n+c))} : U32}
      %Equal.sym(Bool, U32.is_zero(U32{N.from(32n, 1n+c)}), False{}, (%bits.u(1n+c) : {U32.is_zero(_) == False{} : Bool}; zero.is(1n+c, hb))) :
        {U32.div.if(N.from(32n, a), U32{N.from(32n, 1n+c)}, _) == U32{N.from(32n, Nat.div(a, 1n+c))} : U32}
      %Equal.sym(Word(32n) & U32, U32.divmod.go(32n, N.from(32n, a), U32{N.from(32n, 1n+c)}), (N.from(32n, Nat.div(a, 1n+c)), U32{N.from(32n, Nat.mod(a, 1n+c))}), u32.words(a, c, ha, hb)) :
        {U32.div.fin(_) == U32{N.from(32n, Nat.div(a, 1n+c))} : U32}
      {==}

def u32.mod(+a: Nat, b: Nat, +ha: {N.fits(32n, a) == True{} : Bool}, +hb: {N.fits(32n, b) == True{} : Bool}) -> {U32.mod(U.U(a), U.U(b)) == U.U(Nat.mod(a, b)) : U32}:
  match b:
    case 0n:
      %Equal.sym(U32, U.U(a), U32{N.from(32n, a)}, bits.u(a)) : {U32.mod(_, U.U(0n)) == _ : U32}
      {==}
    case 1n++c:
      %Equal.sym(U32, U.U(Nat.mod(a, 1n+c)), U32{N.from(32n, Nat.mod(a, 1n+c))}, bits.u(Nat.mod(a, 1n+c))) : {U32.mod(U.U(a), U.U(1n+c)) == _ : U32}
      %Equal.sym(U32, U.U(a), U32{N.from(32n, a)}, bits.u(a)) : {U32.mod(_, U.U(1n+c)) == U32{N.from(32n, Nat.mod(a, 1n+c))} : U32}
      %Equal.sym(U32, U.U(1n+c), U32{N.from(32n, 1n+c)}, bits.u(1n+c)) : {U32.mod(U32{N.from(32n, a)}, _) == U32{N.from(32n, Nat.mod(a, 1n+c))} : U32}
      %Equal.sym(Bool, U32.is_zero(U32{N.from(32n, 1n+c)}), False{}, (%bits.u(1n+c) : {U32.is_zero(_) == False{} : Bool}; zero.is(1n+c, hb))) :
        {U32.mod.if(N.from(32n, a), U32{N.from(32n, 1n+c)}, _) == U32{N.from(32n, Nat.mod(a, 1n+c))} : U32}
      %Equal.sym(Word(32n) & U32, U32.divmod.go(32n, N.from(32n, a), U32{N.from(32n, 1n+c)}), (N.from(32n, Nat.div(a, 1n+c)), U32{N.from(32n, Nat.mod(a, 1n+c))}), u32.words(a, c, ha, hb)) :
        {U32.mod.fin(_) == U32{N.from(32n, Nat.mod(a, 1n+c))} : U32}
      {==}

# In 64 bits
# ----------

def wide(+n: Nat, h: {N.fits(32n, n) == True{} : Bool}) -> {N.fits(64n, n) == True{} : Bool}:
  N.fits.more(32n, 32n, n, h)

def quot.of(+a: Nat, +c: Nat, +h: U32, +l: U32, +ha: {N.fits(32n, a) == True{} : Bool}, +hb: {N.fits(64n, 1n+c) == True{} : Bool}, +e: {H.W64(h, l) == N.from(64n, 1n+c) : Word(64n)}) ->
  {H.Quot(0, U.U(a), h, l) == H.W64(0, U.U(Nat.div(a, 1n+c))) : Word(64n)}:
  %Equal.sym(Word(64n), H.W64(0, U.U(Nat.div(a, 1n+c))), N.from(64n, Nat.div(a, 1n+c)), Q.wide(Nat.div(a, 1n+c), div.fits(32n, a, 1n+c, ha))) : {H.Quot(0, U.U(a), h, l) == _ : Word(64n)}
  %Equal.sym(Word(64n), H.W64(0, U.U(a)), N.from(64n, a), Q.wide(a, ha)) : {Pair.fst(Word(64n), Word(64n), Sd.Word.divmod(64n, 64n, _, H.W64(h, l))) == N.from(64n, Nat.div(a, 1n+c)) : Word(64n)}
  %Equal.sym(Word(64n), H.W64(h, l), N.from(64n, 1n+c), e) : {Pair.fst(Word(64n), Word(64n), Sd.Word.divmod(64n, 64n, N.from(64n, a), _)) == N.from(64n, Nat.div(a, 1n+c)) : Word(64n)}
  %Equal.sym(Word(64n) & Word(64n), Sd.Word.divmod(64n, 64n, N.from(64n, a), N.from(64n, 1n+c)), Parts(64n, 64n, Nat.div(a, 1n+c), Nat.mod(a, 1n+c)), words(64n, 64n, a, c, wide(a, ha), hb)) :
    {Pair.fst(Word(64n), Word(64n), _) == N.from(64n, Nat.div(a, 1n+c)) : Word(64n)}
  {==}

def rest.of(+a: Nat, +c: Nat, +h: U32, +l: U32, +ha: {N.fits(32n, a) == True{} : Bool}, +hb: {N.fits(64n, 1n+c) == True{} : Bool}, +e: {H.W64(h, l) == N.from(64n, 1n+c) : Word(64n)}) ->
  {H.Rest(0, U.U(a), h, l) == H.W64(0, U.U(Nat.mod(a, 1n+c))) : Word(64n)}:
  %Equal.sym(Word(64n), H.W64(0, U.U(Nat.mod(a, 1n+c))), N.from(64n, Nat.mod(a, 1n+c)), Q.wide(Nat.mod(a, 1n+c), mod.fits(32n, a, 1n+c, ha))) : {H.Rest(0, U.U(a), h, l) == _ : Word(64n)}
  %Equal.sym(Word(64n), H.W64(0, U.U(a)), N.from(64n, a), Q.wide(a, ha)) : {Pair.snd(Word(64n), Word(64n), Sd.Word.divmod(64n, 64n, _, H.W64(h, l))) == N.from(64n, Nat.mod(a, 1n+c)) : Word(64n)}
  %Equal.sym(Word(64n), H.W64(h, l), N.from(64n, 1n+c), e) : {Pair.snd(Word(64n), Word(64n), Sd.Word.divmod(64n, 64n, N.from(64n, a), _)) == N.from(64n, Nat.mod(a, 1n+c)) : Word(64n)}
  %Equal.sym(Word(64n) & Word(64n), Sd.Word.divmod(64n, 64n, N.from(64n, a), N.from(64n, 1n+c)), Parts(64n, 64n, Nat.div(a, 1n+c), Nat.mod(a, 1n+c)), words(64n, 64n, a, c, wide(a, ha), hb)) :
    {Pair.snd(Word(64n), Word(64n), _) == N.from(64n, Nat.mod(a, 1n+c)) : Word(64n)}
  {==}

# FACT: by a number that is not 0
def quot(+a: Nat, +c: Nat, +ha: {N.fits(32n, a) == True{} : Bool}, +hb: {N.fits(32n, 1n+c) == True{} : Bool}) -> {H.Quot(0, U.U(a), 0, U.U(1n+c)) == H.W64(0, U.U(Nat.div(a, 1n+c))) : Word(64n)}:
  quot.of(a, c, 0, U.U(1n+c), ha, wide(1n+c, hb), Q.wide(1n+c, hb))

def rest(+a: Nat, +c: Nat, +ha: {N.fits(32n, a) == True{} : Bool}, +hb: {N.fits(32n, 1n+c) == True{} : Bool}) -> {H.Rest(0, U.U(a), 0, U.U(1n+c)) == H.W64(0, U.U(Nat.mod(a, 1n+c))) : Word(64n)}:
  rest.of(a, c, 0, U.U(1n+c), ha, wide(1n+c, hb), Q.wide(1n+c, hb))

# 2^32. The exponent is a variable: with 32 a checker counts up to it
def top.pred(k: Nat, +n: Nat) -> {Q.times2(k, 1n+n) == 1n+K.pred(Q.times2(k, 1n+n)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n++j:
      top.pred(j, 1n+Nat.double(n))

def top.word(+k: Nat, e: {32n == k : Nat}) -> {H.W64(1, 0) == N.from(64n, Q.times2(k, 1n)) : Word(64n)}:
  %Q.shl(k, 64n, 1n) : {H.W64(1, 0) == _ : Word(64n)}
  %e : {H.W64(1, 0) == Sd.Word.shl_by(64n, _, N.from(64n, 1n)) : Word(64n)}
  {==}

def top.fits(+k: Nat, e: {32n == k : Nat}) -> {N.fits(64n, Q.times2(k, 1n)) == True{} : Bool}:
  %Equal.sym(Nat, 32n, k, e) : {N.fits(Nat.add(_, 32n), Q.times2(k, 1n)) == True{} : Bool}
  A.fits.times2(k, 32n, 1n, {==})

def top.most(+k: Nat, +a: Nat, e: {32n == k : Nat}, h: {N.fits(32n, a) == True{} : Bool}) -> {Nat.is_le(1n+a, Q.times2(k, 1n)) == True{} : Bool}:
  +g = {U.mul.le(k, a, 1n, (%e : {N.fits(_, a) == True{} : Bool}; h)) : {Nat.is_le(Nat.mul(1n+a, 1n), Q.times2(k, 1n)) == True{} : Bool}}
  %Li.mul.one(1n+a) : {Nat.is_le(_, Q.times2(k, 1n)) == True{} : Bool}
  g

# FACT: by 2^32, in place of 0
def over(+a: Nat, +c: Nat, +h: {Nat.is_le(1n+a, 1n+c) == True{} : Bool}) -> K.P2({Nat.div(a, 1n+c) == 0n : Nat}, {Nat.mod(a, 1n+c) == a : Nat}):
  divmod.of(a, 0n, c, a, ({==}, h))

def quot.top(+k: Nat, +a: Nat, +e: {32n == k : Nat}, +ha: {N.fits(32n, a) == True{} : Bool}) -> {H.Quot(0, U.U(a), 1, 0) == H.W64(0, 0) : Word(64n)}:
  +c = K.pred(Q.times2(k, 1n))
  +p = top.pred(k, 0n)
  +o = {over(a, c, (%p : {Nat.is_le(1n+a, _) == True{} : Bool}; top.most(k, a, e, ha))) : K.P2({Nat.div(a, 1n+c) == 0n : Nat}, {Nat.mod(a, 1n+c) == a : Nat})}
  Equal.trans(Word(64n), H.Quot(0, U.U(a), 1, 0), H.W64(0, U.U(Nat.div(a, 1n+c))), H.W64(0, 0), quot.of(a, c, 1, 0, ha, (%p : {N.fits(64n, _) == True{} : Bool}; top.fits(k, e)), (%p : {H.W64(1, 0) == N.from(64n, _) : Word(64n)}; top.word(k, e))),
    Equal.cong(Nat, Word(64n), n => H.W64(0, U.U(n)), Nat.div(a, 1n+c), 0n, K.p2.fst({Nat.div(a, 1n+c) == 0n : Nat}, {Nat.mod(a, 1n+c) == a : Nat}, o)))

def rest.top(+k: Nat, +a: Nat, +e: {32n == k : Nat}, +ha: {N.fits(32n, a) == True{} : Bool}) -> {H.Rest(0, U.U(a), 1, 0) == H.W64(0, U.U(a)) : Word(64n)}:
  +c = K.pred(Q.times2(k, 1n))
  +p = top.pred(k, 0n)
  +o = {over(a, c, (%p : {Nat.is_le(1n+a, _) == True{} : Bool}; top.most(k, a, e, ha))) : K.P2({Nat.div(a, 1n+c) == 0n : Nat}, {Nat.mod(a, 1n+c) == a : Nat})}
  Equal.trans(Word(64n), H.Rest(0, U.U(a), 1, 0), H.W64(0, U.U(Nat.mod(a, 1n+c))), H.W64(0, U.U(a)), rest.of(a, c, 1, 0, ha, (%p : {N.fits(64n, _) == True{} : Bool}; top.fits(k, e)), (%p : {H.W64(1, 0) == N.from(64n, _) : Word(64n)}; top.word(k, e))),
    Equal.cong(Nat, Word(64n), n => H.W64(0, U.U(n)), Nat.mod(a, 1n+c), a, K.p2.snd({Nat.div(a, 1n+c) == 0n : Nat}, {Nat.mod(a, 1n+c) == a : Nat}, o)))
