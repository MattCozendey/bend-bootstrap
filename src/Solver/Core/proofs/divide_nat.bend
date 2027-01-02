# Facts about Wasm: quotients and remainders
# ==========================================
#
# Shared/proofs/divide.bend on lin_nat.bend, so that the solver's proofs do not reach the laws of Naive.
# The instructions div_u and rem_u are Sd.Word.divmod, which works on bits from the highest one
# on. It gives what Nat.divmod gives for the numbers of its words; so does U32.divmod.go.

import Base
import ../../../Shared/shared.bend as Sd
import ./lin_nat.bend as Li
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../../../Shared/proofs/split.bend as By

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
      {\{Tuple: a => b => (Equal.cong(Nat, Nat, x2 => 1n+x2, p, s, a), b); \{}} : @i2: K.P2({p == s : Nat}, {r == r2 : Nat}) -> K.P2({1n+p == 1n+s : Nat}, {r == r2 : Nat})}(uniq(p, r, s, r2, c, Li.cancel(1n+c, Nat.add(x, r), Nat.add(y, r2), Equal.trans(Nat, Nat.add(Nat.add(x, r), 1n+c), Nat.add(1n+Nat.add(c, x), r), Nat.add(Nat.add(y, r2), 1n+c), Li.lineq([x, r, c], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, {==}), Equal.trans(Nat, Nat.add(1n+Nat.add(c, x), r), Nat.add(1n+Nat.add(c, y), r2), Nat.add(Nat.add(y, r2), 1n+c), e, Li.lineq([c, y, r2], Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==})))), h, h2))

# so these are the quotient and the remainder
def divmod.of(+a: Nat, +q: Nat, +c: Nat, +r: Nat, i: Is(a, q, c, r)) -> K.P2({Nat.div(a, 1n+c) == q : Nat}, {Nat.mod(a, 1n+c) == r : Nat}):
  (+e, +h) = i
  {\{Tuple: f => g => uniq(Nat.div(a, 1n+c), Nat.mod(a, 1n+c), q, r, c, Equal.trans(Nat, Nat.add(Nat.mul(Nat.div(a, 1n+c), 1n+c), Nat.mod(a, 1n+c)), a, Nat.add(Nat.mul(q, 1n+c), r), Equal.sym(Nat, a, Nat.add(Nat.mul(Nat.div(a, 1n+c), 1n+c), Nat.mod(a, 1n+c)), f), e), g, h); \{}} : @j2: Is(a, Nat.div(a, 1n+c), c, Nat.mod(a, 1n+c)) -> K.P2({Nat.div(a, 1n+c) == q : Nat}, {Nat.mod(a, 1n+c) == r : Nat})}(divmod.is(a, c))

# the pair of the bit that a shift of r puts out, and the word that stays
def Out(+w: Nat, +n: Nat) -> Bool & Word(w):
  (Bool.not(N.fits(w, n)), N.from(w, n))

def shl_out(w: Nat, +c: Bool, +r: Nat, +h: {N.fits(w, r) == True{} : Bool}) -> {Word.shl.out(w, c, N.from(w, r)) == Out(w, Q.bit(c, r)) : Bool & Word(w)}:
  match w:
    case 0n:
      match c r:
        case False{} 0n:
          {==}
        case True{} 0n:
          {==}
        case +c0 1n+(+p2):
          K.ff({Word.shl.out(0n, c0, N.from(0n, 1n+p2)) == Out(0n, Q.bit(c0, 1n+p2)) : Bool & Word(0n)}, h)
    case 1n++p:
      %Equal.sym(Word(1n+p), N.from(1n+p, r), WCon{Q.odd(r), N.from(p, Q.half(r))}, Q.from.half(r, p)) : {Word.shl.out(1n+p, c, _) == Out(1n+p, Q.bit(c, r)) : Bool & Word(1n+p)}
      %Equal.sym(Bool & Word(p), Word.shl.out(p, Q.odd(r), N.from(p, Q.half(r))), Out(p, Q.bit(Q.odd(r), Q.half(r))), shl_out(p, Q.odd(r), Q.half(r), Q.fits.half(r, p, h))) :
        {Word.shl.out.con(p, c, _) == Out(1n+p, Q.bit(c, r)) : Bool & Word(1n+p)}
      %Equal.sym(Nat, Q.bit(Q.odd(r), Q.half(r)), r, Q.halves(r)) : {Word.shl.out.con(p, c, Out(p, _)) == Out(1n+p, Q.bit(c, r)) : Bool & Word(1n+p)}
      %{{\{True: \{True: f2 => g2 => {==}; \{False: f2 => g2 => Equal.sym(Bool, False{}, True{}, f2({==})); \{}}}; \{False: \{True: f2 => g2 => g2({==}); \{False: f2 => g2 => {==}; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @f2: ({a2 == True{} : Bool} -> {b2 == True{} : Bool}) -> @g2: ({b2 == True{} : Bool} -> {a2 == True{} : Bool}) -> {a2 == b2 : Bool}}(N.fits(p, r), N.fits(1n+p, Q.bit(c, r)), h2 => Q.fits.bit(c, r, p, h2), h2 => Q.fits.unbit(c, r, p, h2)) : {N.fits(p, r) == N.fits(1n+p, Q.bit(c, r)) : Bool}} : {Word.shl.out.con(p, c, Out(p, r)) == (Bool.not(_), N.from(1n+p, Q.bit(c, r))) : Bool & Word(1n+p)}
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

def Left(g: Bool, n: Nat, b: Nat) -> Nat:
  match g:
    case True{}:
      Nat.sub(n, b)
    case False{}:
      n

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
  +j = {divmod.of(Q.bit(o, a), Q.bit(g, q), c, Left(g, n, 1n+c), By.bool(g, g3 => @+e2: {Nat.is_le(1n+c, Q.bit(o, r)) == g3 : Bool} -> Is(Q.bit(o, a), Q.bit(g3, q), c, Left(g3, Q.bit(o, r), 1n+c)), +e2 => (+n2 = Q.bit(o, r); +m = Nat.mul(q, 1n+c); +t = Nat.sub(n2, 1n+c); +s = {K.le.sub(1n+c, n2, e2) : {Nat.add(1n+c, t) == n2 : Nat}}; (Equal.trans(Nat, Q.bit(o, a), Nat.add(Nat.add(m, m), n2), Nat.add(Nat.add(1n+c, Nat.mul(Nat.double(q), 1n+c)), t), more(o, a, m, r, h), (%s : {Nat.add(Nat.add(m, m), _) == Nat.add(Nat.add(1n+c, Nat.mul(Nat.double(q), 1n+c)), t) : Nat}; %Equal.sym(Nat, Nat.mul(Nat.double(q), 1n+c), Nat.add(m, m), mul.twice(q, 1n+c)) : {Nat.add(Nat.add(m, m), Nat.add(1n+c, t)) == Nat.add(Nat.add(1n+c, _), t) : Nat}; Li.lineq([m, c, t], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}}, {==}))), (+g4 = {(%Equal.sym(Nat, Nat.add(1n+c, t), Q.bit(o, r), s) : {Nat.is_le(_, Nat.add(one(o), Nat.add(r, r))) == True{} : Bool}; (%Equal.sym(Nat, Q.bit(o, r), Nat.add(one(o), Nat.add(r, r)), bit.sum(o, r)) : {Nat.is_le(_, Nat.add(one(o), Nat.add(r, r))) == True{} : Bool}; K.le.refl(Nat.add(one(o), Nat.add(r, r))))) : {Nat.is_le(Nat.add(1n+c, t), Nat.add(one(o), Nat.add(r, r))) == True{} : Bool}}; Li.lin([c, t, one(o), r], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{3n}}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.k{1n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.v{0n}}], Li.Ex.v{1n}, Li.Ex.v{0n}, {==}, (g4, (By.bool(o, o2 => {Nat.is_le(one(o2), 1n) == True{} : Bool}, {==}, {==}), (l, {==}))))))), +e2 => (+m = Nat.mul(q, 1n+c); ((%Equal.sym(Nat, Nat.mul(Nat.double(q), 1n+c), Nat.add(m, m), mul.twice(q, 1n+c)) : {Q.bit(o, a) == Nat.add(_, Q.bit(o, r)) : Nat}; more(o, a, m, r, h)), le.less(c, Q.bit(o, r), e2))))({==})) : K.P2({Nat.div(Q.bit(o, a), 1n+c) == Q.bit(g, q) : Nat}, {Nat.mod(Q.bit(o, a), 1n+c) == Left(g, n, 1n+c) : Nat})}
  %Equal.sym(Nat, Nat.div(Q.bit(o, a), 1n+c), Q.bit(g, q), K.p2.fst({Nat.div(Q.bit(o, a), 1n+c) == Q.bit(g, q) : Nat}, {Nat.mod(Q.bit(o, a), 1n+c) == Left(g, n, 1n+c) : Nat}, j)) :
    {Sd.Word.divmod.rec(p, w, o, N.from(w, 1n+c), Parts(p, w, q, r)) == Parts(1n+p, w, _, Nat.mod(Q.bit(o, a), 1n+c)) : Word(1n+p) & Word(w)}
  %Equal.sym(Nat, Nat.mod(Q.bit(o, a), 1n+c), Left(g, n, 1n+c), K.p2.snd({Nat.div(Q.bit(o, a), 1n+c) == Q.bit(g, q) : Nat}, {Nat.mod(Q.bit(o, a), 1n+c) == Left(g, n, 1n+c) : Nat}, j)) :
    {Sd.Word.divmod.rec(p, w, o, N.from(w, 1n+c), Parts(p, w, q, r)) == Parts(1n+p, w, Q.bit(g, q), _) : Word(1n+p) & Word(w)}
  %Equal.sym(Bool & Word(w), Word.shl.out(w, o, N.from(w, r)), Out(w, n), shl_out(w, o, r, hr)) :
    {Sd.Word.divmod.shl(p, w, N.from(p, q), N.from(w, 1n+c), _) == Parts(1n+p, w, Q.bit(g, q), Left(g, n, 1n+c)) : Word(1n+p) & Word(w)}
  %Equal.sym(Bool, Goes(w, n, 1n+c), g, By.bool.of(N.fits(w, n), f => {Bool.or(Bool.not(f), Cmp.is_ge(Word.cmp(w, N.from(w, n), N.from(w, 1n+c)))) == Nat.is_le(1n+c, n) : Bool}, +e3 => (%Equal.sym(Cmp, Word.cmp(w, N.from(w, n), N.from(w, 1n+c)), Nat.cmp(n, 1n+c), Q.cmp(w, n, 1n+c, e3, hb)) : {Cmp.is_ge(_) == Nat.is_le(1n+c, n) : Bool}; ge.le(n, 1n+c)), +e3 => Equal.sym(Bool, Nat.is_le(1n+c, n), True{}, {\{Inl: h2 => h2; \{Inr: +h2 => K.ft({Nat.is_le(1n+c, n) == True{} : Bool}, (%N.fits.le(w, n, 1n+c, h2, hb) : {_ == False{} : Bool}; e3)); \{}}} : @t2: Either<&2, &2, {Nat.is_le(1n+c, n) == True{} : Bool}, {Nat.is_le(n, 1n+c) == True{} : Bool}> -> {Nat.is_le(1n+c, n) == True{} : Bool}}(By.bool.of(Nat.is_le(1n+c, n), c2 => Either<&2, &2, {Nat.is_le(1n+c, n) == True{} : Bool}, {Nat.is_le(n, 1n+c) == True{} : Bool}>, e22 => Inl{e22}, e22 => Inr{le.other(1n+c, n, e22)}))))) :
    {Sd.Word.divmod.fin(p, w, N.from(p, q), N.from(w, n), N.from(w, 1n+c), _) == Parts(1n+p, w, Q.bit(g, q), Left(g, n, 1n+c)) : Word(1n+p) & Word(w)}
  By.bool(g, g2 => @+e: {Nat.is_le(1n+c, n) == g2 : Bool} -> {Sd.Word.divmod.fin(p, w, N.from(p, q), N.from(w, n), N.from(w, 1n+c), g2) == (N.from(1n+p, Q.bit(g2, q)), N.from(w, Left(g2, n, 1n+c))) : Word(1n+p) & Word(w)}, +e => (%Equal.sym(Word(1n+p), N.from(1n+p, Q.bit(True{}, q)), WCon{True{}, N.from(p, q)}, Q.from.bit(True{}, q, p)) : {Sd.Word.divmod.fin(p, w, N.from(p, q), N.from(w, n), N.from(w, 1n+c), True{}) == (_, N.from(w, Nat.sub(n, 1n+c))) : Word(1n+p) & Word(w)}; %N.sub.le(n, 1n+c, w, e) : {Sd.Word.divmod.fin(p, w, N.from(p, q), N.from(w, n), N.from(w, 1n+c), True{}) == (WCon{True{}, N.from(p, q)}, _) : Word(1n+p) & Word(w)}; {==}), +e => (%Equal.sym(Word(1n+p), N.from(1n+p, Q.bit(False{}, q)), WCon{False{}, N.from(p, q)}, Q.from.bit(False{}, q, p)) : {Sd.Word.divmod.fin(p, w, N.from(p, q), N.from(w, n), N.from(w, 1n+c), False{}) == (_, N.from(w, n)) : Word(1n+p) & Word(w)}; {==}))({==})

# FACT: the words of a and of 1 + c
def words(+w: Nat, m: Nat, +a: Nat, +c: Nat, +ha: {N.fits(m, a) == True{} : Bool}, +hb: {N.fits(w, 1n+c) == True{} : Bool}) ->
  {Sd.Word.divmod(w, m, N.from(m, a), N.from(w, 1n+c)) == Parts(m, w, Nat.div(a, 1n+c), Nat.mod(a, 1n+c)) : Word(m) & Word(w)}:
  match m:
    case 0n:
      By.nat(a, a2 => @h2: {N.fits(0n, a2) == True{} : Bool} -> {Sd.Word.divmod(w, 0n, N.from(0n, a2), N.from(w, 1n+c)) == Parts(0n, w, Nat.div(a2, 1n+c), Nat.mod(a2, 1n+c)) : Word(0n) & Word(w)}, h2 => {==}, +p2 => h2 => K.ff({Sd.Word.divmod(w, 0n, N.from(0n, 1n+p2), N.from(w, 1n+c)) == Parts(0n, w, Nat.div(1n+p2, 1n+c), Nat.mod(1n+p2, 1n+c)) : Word(0n) & Word(w)}, h2))(ha)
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

def same(m: Nat, a: Word(m), +b: Word(32n)) -> {U32.divmod.go(m, a, U32{b}) == As(m, Sd.Word.divmod(32n, m, a, b)) : Word(m) & U32}:
  match m a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+x, +h}:
      %Equal.sym(Word(p) & U32, U32.divmod.go(p, h, U32{b}), As(p, Sd.Word.divmod(32n, p, h, b)), same(p, h, b)) : {U32.divmod.go.rec(p, x, U32{b}, _) == As(1n+p, Sd.Word.divmod.rec(p, 32n, x, b, Sd.Word.divmod(32n, p, h, b))) : Word(1n+p) & U32}
      {\{Tuple: +q => +w => {\{Tuple: +c => +s => By.bool(Bool.or(c, Cmp.is_ge(Word.cmp(32n, s, b))), g => {U32.divmod.go.fin(p, q, U32{s}, U32{b}, g) == As(1n+p, Sd.Word.divmod.fin(p, 32n, q, s, b, g)) : Word(1n+p) & U32}, {==}, {==}); \{}} : @t2: Bool & Word(32n) -> {U32.divmod.go.shl(p, q, U32{b}, t2) == As(1n+p, Sd.Word.divmod.shl(p, 32n, q, b, t2)) : Word(1n+p) & U32}}(Word.shl.out(32n, x, w)); \{}} : @r2: Word(p) & Word(32n) -> {U32.divmod.go.rec(p, x, U32{b}, As(p, r2)) == As(1n+p, Sd.Word.divmod.rec(p, 32n, x, b, r2)) : Word(1n+p) & U32}}(Sd.Word.divmod(32n, p, h, b))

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

def div.fits(+w: Nat, +a: Nat, +b: Nat, h: {N.fits(w, a) == True{} : Bool}) -> {N.fits(w, Nat.div(a, b)) == True{} : Bool}:
  N.fits.le(w, Nat.div(a, b), a, By.nat(b, b2 => {Nat.is_le(Nat.div(a, b2), a) == True{} : Bool}, K.le.of_zero(a), +c => K.p2.fst({Nat.is_le(Nat.div(a, 1n+c), a) == True{} : Bool}, {Nat.is_le(Nat.mod(a, 1n+c), a) == True{} : Bool}, div.is(a, Nat.div(a, 1n+c), c, Nat.mod(a, 1n+c), divmod.is(a, c)))), h)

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
