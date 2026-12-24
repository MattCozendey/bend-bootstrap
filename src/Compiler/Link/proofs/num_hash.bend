# Link: the page of a hash
# ========================
#
# When there are more pages, a hash stays at its page or goes to a new one (grow). It stays
# as long as there are no more than Hash.next says (next).

import Base
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/numop.bend as Q
import ../impl.bend as Lk
import ./num_order.bend as O
import ./num_nat.bend as T
import ./num_tree.bend as R

# Comparisons
# -----------

def cmp.not.lt(c: Cmp, h: {Cmp.is_lt(c) == False{} : Bool}) -> {Cmp.is_ge(c) == True{} : Bool}:
  match c:
    case LT{}:
      K.ft({Cmp.is_ge(LT{}) == True{} : Bool}, h)
    case EQ{}:
      {==}
    case GT{}:
      {==}

def cmp.le.flip(c: Cmp, h: {Cmp.is_ge(c) == True{} : Bool}) -> {Cmp.is_le(O.flip(c)) == True{} : Bool}:
  match c:
    case LT{}:
      h
    case EQ{}:
      {==}
    case GT{}:
      {==}

# not a < b: b <= a
def not.lt(+a: U32, +b: U32, h: {U32.is_lt(a, b) == False{} : Bool}) -> {U32.is_le(b, a) == True{} : Bool}:
  %Equal.sym(Cmp, U32.cmp(b, a), O.flip(U32.cmp(a, b)), O.u32.flip(a, b)) : {Cmp.is_le(_) == True{} : Bool}
  cmp.le.flip(U32.cmp(a, b), cmp.not.lt(U32.cmp(a, b), h))

def cmp.lt.le(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      K.ff({Cmp.is_le(EQ{}) == True{} : Bool}, h)
    case GT{}:
      h

def lt.le(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_le(a, b) == True{} : Bool}:
  cmp.lt.le(U32.cmp(a, b), h)

def le.trans.of(+a: U32, +b: U32, +c: U32, d: Cmp, e: {U32.cmp(a, b) == d : Cmp}, h: {Cmp.is_le(d) == True{} : Bool}, g: {U32.is_le(b, c) == True{} : Bool}) -> {U32.is_le(a, c) == True{} : Bool}:
  match d:
    case LT{}:
      lt.le(a, c, Q.lt.le.trans(a, b, c, (%Equal.sym(Cmp, U32.cmp(a, b), LT{}, e) : {Cmp.is_lt(_) == True{} : Bool}; {==}), g))
    case EQ{}:
      %Equal.sym(U32, a, b, O.u32.eq(a, b, e)) : {U32.is_le(_, c) == True{} : Bool}
      g
    case GT{}:
      K.ff({U32.is_le(a, c) == True{} : Bool}, h)

def le.trans(+a: U32, +b: U32, +c: U32, h: {U32.is_le(a, b) == True{} : Bool}, g: {U32.is_le(b, c) == True{} : Bool}) -> {U32.is_le(a, c) == True{} : Bool}:
  le.trans.of(a, b, c, U32.cmp(a, b), {==}, h, g)

def cmp.lt.not(c: Cmp, h: {Cmp.is_le(c) == True{} : Bool}) -> {Cmp.is_lt(O.flip(c)) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      K.ff({Cmp.is_lt(O.flip(GT{})) == False{} : Bool}, h)

# a <= b: not b < a
def le.not(+a: U32, +b: U32, h: {U32.is_le(a, b) == True{} : Bool}) -> {U32.is_lt(b, a) == False{} : Bool}:
  %Equal.sym(Cmp, U32.cmp(b, a), O.flip(U32.cmp(a, b)), O.u32.flip(a, b)) : {Cmp.is_lt(_) == False{} : Bool}
  cmp.lt.not(U32.cmp(a, b), h)

# Bits
# ----

def fin.le(c: Cmp, a: Bool, b: Bool, h: {Cmp.is_le(c) == True{} : Bool}, g: {Cmp.is_le(Bool.cmp(a, b)) == True{} : Bool}) -> {Cmp.is_le(Word.cmp.fin(a, b, c)) == True{} : Bool}:
  match c a b:
    case LT{} _ _:
      {==}
    case EQ{} True{} True{}:
      {==}
    case EQ{} True{} False{}:
      g
    case EQ{} False{} True{}:
      {==}
    case EQ{} False{} False{}:
      {==}
    case GT{} _ _:
      K.ff({Cmp.is_le(Word.cmp.fin(a, b, GT{})) == True{} : Bool}, h)

def and.bit(a: Bool, b: Bool) -> {Cmp.is_le(Bool.cmp(Bool.and(a, b), b)) == True{} : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def and.word(n: Nat, a: Word(n), b: Word(n)) -> {Cmp.is_le(Word.cmp(n, Word.and(n, a, b), b)) == True{} : Bool}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +t} WCon{+y, +u}:
      fin.le(Word.cmp(p, Word.and(p, t, u), u), Bool.and(x, y), y, and.word(p, t, u), and.bit(x, y))

def and.le(a: U32, b: U32) -> {U32.is_le(U32.and(a, b), b) == True{} : Bool}:
  match a b:
    case U32{x} U32{y}:
      and.word(32n, x, y)

def one.bit(a: Bool) -> {Cmp.is_le(Bool.cmp(a, True{})) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def Ones(n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n++p:
      WCon{True{}, Ones(p)}

def ones.word(n: Nat, a: Word(n)) -> {Cmp.is_le(Word.cmp(n, a, Ones(n))) == True{} : Bool}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+x, +t}:
      fin.le(Word.cmp(p, t, Ones(p)), x, True{}, ones.word(p, t), one.bit(x))

def never.le(a: U32) -> {U32.is_le(a, Lk.Page.never()) == True{} : Bool}:
  match a:
    case U32{x}:
      ones.word(32n, x)

# Levels
# ------

# the level e has fewer than 2^32 pages, and not more than the next one begins with
def Mask(+e: Nat) -> Data:
  {U32.is_lt(U32.sub(U32.shl(U32.shln(1, e)), 1), U32.shl(U32.shln(1, e))) == True{} : Bool}

def Level(+e: Nat) -> Data:
  K.P2(Mask(e), {U32.is_le(U32.shln(1, e), U32.shln(1, 1n+e)) == True{} : Bool})

# the n levels from e on
def Levels(n: Nat, +e: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      K.P2(Level(e), Levels(p, 1n+e))

def ask.lt(+x: U32, +e: Nat, +i: U32, h: Mask(e)) -> {U32.is_lt(Lk.Hash.ask(x, U32.shln(1, e), i), U32.shl(U32.shln(1, e))) == True{} : Bool}:
  +m = U32.shln(1, e)
  Q.le.lt.trans(Lk.Hash.ask(x, m, i), U32.sub(U32.shl(m), 1), U32.shl(m), and.le(Lk.Hash.mix(U32.add(x, U32.add(U32.mul(m, 2654435769), U32.mul(i, 2246822519)))), U32.sub(U32.shl(m), 1)), h)

# More pages
# ----------

# q, or p when q is none of the pages from b on
def New(b: U32, p: Maybe<&2, U32>, q: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match q:
    case Some{+j}:
      Bool.pick(Maybe<&2, U32>, U32.is_le(b, j), Some{j}, p)
    case None{}:
      p

def new.same(b: Bool, -q: Maybe<&2, U32>) -> {q == Bool.pick(Maybe<&2, U32>, b, q, q) : Maybe<&2, U32>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# l: the hash asks for a lower level; tb, tc: for a page that is there, among b and among c
def grow.if(l: Bool, tb: Bool, tc: Bool, +q: U32, +b: U32, +c: U32, -rb: Maybe<&2, U32>, -rc: Maybe<&2, U32>, eb: {U32.is_lt(q, b) == tb : Bool}, ec: {U32.is_lt(q, c) == tc : Bool}, bc: {U32.is_le(b, c) == True{} : Bool},
  ih: {rc == New(b, rb, rc) : Maybe<&2, U32>}) -> {Lk.Page.ask.if(l, tc, q, u => rc) == New(b, Lk.Page.ask.if(l, tb, q, u => rb), Lk.Page.ask.if(l, tc, q, u => rc)) : Maybe<&2, U32>}:
  match l tb tc:
    case True{} _ _:
      {==}
    case False{} True{} True{}:
      new.same(U32.is_le(b, q), Some{q})
    case False{} True{} False{}:
      K.ft({rc == New(b, Some{q}, rc) : Maybe<&2, U32>}, (%Q.lt.le.trans(q, b, c, eb, bc) : {_ == False{} : Bool}; ec))
    case False{} False{} True{}:
      %Equal.sym(Bool, U32.is_le(b, q), True{}, not.lt(q, b, eb)) : {Some{q} == Bool.pick(Maybe<&2, U32>, _, Some{q}, rb) : Maybe<&2, U32>}
      {==}
    case False{} False{} False{}:
      ih

def ask.grow(n: Nat, +x: U32, +m: U32, +i: U32, +b: U32, +c: U32, +bc: {U32.is_le(b, c) == True{} : Bool}) -> {Lk.Page.ask(n, x, m, i, c) == New(b, Lk.Page.ask(n, x, m, i, b), Lk.Page.ask(n, x, m, i, c)) : Maybe<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +q = Lk.Hash.ask(x, m, i)
      grow.if(U32.is_lt(q, m), U32.is_lt(q, b), U32.is_lt(q, c), q, b, c, Lk.Page.ask(p, x, m, U32.inc(i), b), Lk.Page.ask(p, x, m, U32.inc(i), c), {==}, {==}, bc, ask.grow(p, x, m, U32.inc(i), b, c, bc))

# A level without pages
# ---------------------

def low.if(l: Bool, tb: Bool, +q: U32, +m: U32, +b: U32, -r: Maybe<&2, U32>, el: {U32.is_lt(q, m) == l : Bool}, eb: {U32.is_lt(q, b) == tb : Bool}, bm: {U32.is_le(b, m) == True{} : Bool}, ih: {r == None{} : Maybe<&2, U32>}) ->
  {Lk.Page.ask.if(l, tb, q, u => r) == None{} : Maybe<&2, U32>}:
  match l tb:
    case True{} _:
      {==}
    case False{} True{}:
      K.ft({Some{q} == None{} : Maybe<&2, U32>}, (%Q.lt.le.trans(q, b, m, eb, bm) : {_ == False{} : Bool}; el))
    case False{} False{}:
      ih

def ask.low(n: Nat, +x: U32, +m: U32, +i: U32, +b: U32, +bm: {U32.is_le(b, m) == True{} : Bool}) -> {Lk.Page.ask(n, x, m, i, b) == None{} : Maybe<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +q = Lk.Hash.ask(x, m, i)
      low.if(U32.is_lt(q, m), U32.is_lt(q, b), q, m, b, Lk.Page.ask(p, x, m, U32.inc(i), b), {==}, {==}, bm, ask.low(p, x, m, U32.inc(i), b, bm))

def level.if(t: Bool, -r: Maybe<&2, U32>, h: {t == True{} : Bool} -> {r == None{} : Maybe<&2, U32>}) -> {Lk.Page.level(t, u => r) == r : Maybe<&2, U32>}:
  match t:
    case True{}:
      Equal.sym(Maybe<&2, U32>, r, None{}, h({==}))
    case False{}:
      {==}

def level(+n: Nat, +x: U32, +m: U32, +i: U32, +b: U32) -> {Lk.Page.level(U32.is_le(b, m), u => Lk.Page.ask(n, x, m, i, b)) == Lk.Page.ask(n, x, m, i, b) : Maybe<&2, U32>}:
  level.if(U32.is_le(b, m), Lk.Page.ask(n, x, m, i, b), h => ask.low(n, x, m, i, b, h))

# K.Unfold for a word
def Unfold(-u: Bool, p: K.P2(U32, U32)) -> Data:
  match p:
    case Tuple{U32{w}, c}:
      {U32{w} == c : U32}

def Unfold.proof(p: K.P2(U32, U32)) -> Type:
  @e: {p == p : K.P2(U32, U32)} -> Unfold(True{}, p)

def unfold.refl(-u: Bool, b: U32) -> Unfold(u, (b, b)):
  match b:
    case U32{_}:
      {==}

def unfold.get(-u: Bool, b: U32, -c: U32, h: Unfold(u, (b, c))) -> {b == c : U32}:
  match b:
    case U32{_}:
      h

def unfold.eq(+b: U32, -c: U32, h: Unfold.proof((b, c))) -> {b == c : U32}:
  unfold.get(True{}, b, c, h({==}))

def cmp.le(+a: U32, +b: U32) -> {Cmp.is_le(U32.cmp(a, b)) == U32.is_le(a, b) : Bool}:
  {==}

def cmp.eq(+a: U32, +b: U32) -> {Cmp.is_eq(U32.cmp(a, b)) == U32.is_eq(a, b) : Bool}:
  {==}

def level.is(+e: Nat, +x: U32, +b: U32) -> {Lk.Page.find(1n+e, x, b) == Lk.Page.or(Lk.Page.level(U32.is_le(b, U32.shln(1, e)), u => Lk.Page.ask(64n, x, U32.shln(1, e), 0, b)), u => Lk.Page.find(e, x, b)) : U32}:
  %cmp.le(b, U32.shln(1, e)) : {Lk.Page.find(1n+e, x, b) == Lk.Page.or(Lk.Page.level(_, u => Lk.Page.ask(64n, x, U32.shln(1, e), 0, b)), u => Lk.Page.find(e, x, b)) : U32}
  unfold.eq(Lk.Page.find(1n+e, x, b), Lk.Page.or(Lk.Page.level(Cmp.is_le(U32.cmp(b, U32.shln(1, e))), u => Lk.Page.ask(64n, x, U32.shln(1, e), 0, b)), u => Lk.Page.find(e, x, b)), e0 => %e0 : Unfold(Bool.not(False{}), _); unfold.refl(Bool.not(False{}), Lk.Page.or(Lk.Page.level(Cmp.is_le(U32.cmp(b, U32.shln(1, e))), u => Lk.Page.ask(64n, x, U32.shln(1, e), 0, b)), u => Lk.Page.find(e, x, b))))

# one level more
def find.is(+e: Nat, +x: U32, +b: U32) -> {Lk.Page.find(1n+e, x, b) == Lk.Page.or(Lk.Page.ask(64n, x, U32.shln(1, e), 0, b), u => Lk.Page.find(e, x, b)) : U32}:
  %level(64n, x, U32.shln(1, e), 0, b) : {Lk.Page.find(1n+e, x, b) == Lk.Page.or(_, u => Lk.Page.find(e, x, b)) : U32}
  level.is(e, x, b)

def or.grow(pc: Maybe<&2, U32>, -pb: Maybe<&2, U32>, +b: U32, -fc: U32, -fb: U32, near: {pc == New(b, pb, pc) : Maybe<&2, U32>}, h: {U32.is_le(b, Lk.Page.or(pc, u => fc)) == False{} : Bool}, ih: {U32.is_le(b, fc) == False{} : Bool} -> {fc == fb : U32}) ->
  {Lk.Page.or(pc, u => fc) == Lk.Page.or(pb, u => fb) : U32}:
  match pc:
    case Some{+j}:
      %{(%h : {Some{j} == Bool.pick(Maybe<&2, U32>, _, Some{j}, pb) : Maybe<&2, U32>}; near) : {Some{j} == pb : Maybe<&2, U32>}} : {j == Lk.Page.or(_, u => fb) : U32}
      {==}
    case None{}:
      %near : {fc == Lk.Page.or(_, u => fb) : U32}
      ih(h)

# FACT: when there are more pages, a hash that is not at a new one is where it was
def grow(d: Nat, +x: U32, +b: U32, +c: U32, +bc: {U32.is_le(b, c) == True{} : Bool}, h: {U32.is_le(b, Lk.Page.find(d, x, c)) == False{} : Bool}) -> {Lk.Page.find(d, x, c) == Lk.Page.find(d, x, b) : U32}:
  match d:
    case 0n:
      {==}
    case 1n++e:
      +m = U32.shln(1, e)
      %Equal.sym(U32, Lk.Page.find(1n+e, x, c), Lk.Page.or(Lk.Page.ask(64n, x, m, 0, c), u => Lk.Page.find(e, x, c)), find.is(e, x, c)) : {_ == Lk.Page.find(1n+e, x, b) : U32}
      %Equal.sym(U32, Lk.Page.find(1n+e, x, b), Lk.Page.or(Lk.Page.ask(64n, x, m, 0, b), u => Lk.Page.find(e, x, b)), find.is(e, x, b)) : {Lk.Page.or(Lk.Page.ask(64n, x, m, 0, c), u => Lk.Page.find(e, x, c)) == _ : U32}
      or.grow(Lk.Page.ask(64n, x, m, 0, c), Lk.Page.ask(64n, x, m, 0, b), b, Lk.Page.find(e, x, c), Lk.Page.find(e, x, b), ask.grow(64n, x, m, 0, b, c, bc),
        (%find.is(e, x, c) : {U32.is_le(b, _) == False{} : Bool}; h), g => grow(e, x, b, c, bc, g))

# A page is there
# ---------------

def Under(b: U32, q: Maybe<&2, U32>) -> Data:
  match q:
    case Some{j}:
      {U32.is_lt(j, b) == True{} : Bool}
    case None{}:
      Unit

def under.if(l: Bool, tb: Bool, +q: U32, +b: U32, -r: Maybe<&2, U32>, eb: {U32.is_lt(q, b) == tb : Bool}, ih: Under(b, r)) -> Under(b, Lk.Page.ask.if(l, tb, q, u => r)):
  match l tb:
    case True{} _:
      Unit{}
    case False{} True{}:
      eb
    case False{} False{}:
      ih

def ask.under(n: Nat, +x: U32, +m: U32, +i: U32, +b: U32) -> Under(b, Lk.Page.ask(n, x, m, i, b)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      +q = Lk.Hash.ask(x, m, i)
      under.if(U32.is_lt(q, m), U32.is_lt(q, b), q, b, Lk.Page.ask(p, x, m, U32.inc(i), b), {==}, ask.under(p, x, m, U32.inc(i), b))

def or.under(q: Maybe<&2, U32>, -b: U32, -f: U32, h: Under(b, q), g: {U32.is_lt(f, b) == True{} : Bool}) -> {U32.is_lt(Lk.Page.or(q, u => f), b) == True{} : Bool}:
  match q:
    case Some{_}:
      h
    case None{}:
      g

# FACT: the page is one of those that are there
def there(d: Nat, +x: U32, +b: U32, +h: {U32.is_lt(0, b) == True{} : Bool}) -> {U32.is_lt(Lk.Page.find(d, x, b), b) == True{} : Bool}:
  match d:
    case 0n:
      h
    case 1n++e:
      %Equal.sym(U32, Lk.Page.find(1n+e, x, b), Lk.Page.or(Lk.Page.ask(64n, x, U32.shln(1, e), 0, b), u => Lk.Page.find(e, x, b)), find.is(e, x, b)) : {U32.is_lt(_, b) == True{} : Bool}
      or.under(Lk.Page.ask(64n, x, U32.shln(1, e), 0, b), b, Lk.Page.find(e, x, b), ask.under(64n, x, U32.shln(1, e), 0, b), there(e, x, b, h))

# The next page
# -------------

def min.is(a: U32, b: U32) -> {U32.min(a, b) == Bool.pick(U32, U32.is_lt(a, b), a, b) : U32}:
  match a b:
    case U32{x} U32{y}:
      {==}

def min.le.of(b: Bool, +x: U32, +y: U32, +c: U32, eb: {U32.is_lt(x, y) == b : Bool}, +h: {U32.is_le(c, Bool.pick(U32, b, x, y)) == True{} : Bool}) -> K.P2({U32.is_le(c, x) == True{} : Bool}, {U32.is_le(c, y) == True{} : Bool}):
  match b:
    case True{}:
      (h, le.trans(c, x, y, h, lt.le(x, y, eb)))
    case False{}:
      (le.trans(c, y, x, h, not.lt(x, y, eb)), h)

# below the smaller of two
def min.le(+x: U32, +y: U32, +c: U32, h: {U32.is_le(c, U32.min(x, y)) == True{} : Bool}) -> K.P2({U32.is_le(c, x) == True{} : Bool}, {U32.is_le(c, y) == True{} : Bool}):
  min.le.of(U32.is_lt(x, y), x, y, c, {==}, (%min.is(x, y) : {U32.is_le(c, _) == True{} : Bool}; h))

def skip.le.if(b: Bool, +s: U32, +q: U32, -r: U32, +c: U32, h: {U32.is_le(c, Lk.Page.skip.if(b, s, u => r)) == True{} : Bool}, ih: {U32.is_le(c, r) == True{} : Bool} -> {U32.is_le(c, U32.min(s, q)) == True{} : Bool}) -> {U32.is_le(c, s) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      K.p2.fst({U32.is_le(c, s) == True{} : Bool}, {U32.is_le(c, q) == True{} : Bool}, min.le(s, q, c, ih(h)))

def skip.le(n: Nat, +x: U32, +m: U32, +i: U32, +b: U32, +s: U32, +c: U32, h: {U32.is_le(c, Lk.Page.skip(n, x, m, i, b, s)) == True{} : Bool}) -> {U32.is_le(c, s) == True{} : Bool}:
  match n:
    case 0n:
      h
    case 1n+p:
      +q = Lk.Hash.ask(x, m, i)
      skip.le.if(Bool.or(U32.is_lt(q, m), U32.is_lt(q, b)), s, q, Lk.Page.skip(p, x, m, U32.inc(i), b, U32.min(s, q)), c, h, g => skip.le(p, x, m, U32.inc(i), b, U32.min(s, q), c, g))

def stay.if(l: Bool, tb: Bool, tc: Bool, +q: U32, +b: U32, +c: U32, +s: U32, -r: U32, -rb: Maybe<&2, U32>, -rc: Maybe<&2, U32>, eb: {U32.is_lt(q, b) == tb : Bool}, ec: {U32.is_lt(q, c) == tc : Bool}, bc: {U32.is_le(b, c) == True{} : Bool},
  h: {U32.is_le(c, Lk.Page.skip.if(Bool.or(l, tb), s, u => r)) == True{} : Bool}, sk: {U32.is_le(c, r) == True{} : Bool} -> {U32.is_le(c, U32.min(s, q)) == True{} : Bool}, ih: {U32.is_le(c, r) == True{} : Bool} -> {rc == rb : Maybe<&2, U32>}) ->
  {Lk.Page.ask.if(l, tc, q, u => rc) == Lk.Page.ask.if(l, tb, q, u => rb) : Maybe<&2, U32>}:
  match l tb tc:
    case True{} _ _:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      K.ft({rc == Some{q} : Maybe<&2, U32>}, (%Q.lt.le.trans(q, b, c, eb, bc) : {_ == False{} : Bool}; ec))
    case False{} False{} True{}:
      K.ft({Some{q} == rb : Maybe<&2, U32>}, (%le.not(c, q, K.p2.snd({U32.is_le(c, s) == True{} : Bool}, {U32.is_le(c, q) == True{} : Bool}, min.le(s, q, c, sk(h)))) : {True{} == _ : Bool}; Equal.sym(Bool, U32.is_lt(q, c), True{}, ec)))
    case False{} False{} False{}:
      ih(h)

# up to the first page that takes it away, a level says the same
def ask.stay(n: Nat, +x: U32, +m: U32, +i: U32, +b: U32, +s: U32, +c: U32, +bc: {U32.is_le(b, c) == True{} : Bool}, h: {U32.is_le(c, Lk.Page.skip(n, x, m, i, b, s)) == True{} : Bool}) -> {Lk.Page.ask(n, x, m, i, c) == Lk.Page.ask(n, x, m, i, b) : Maybe<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      +q = Lk.Hash.ask(x, m, i)
      stay.if(U32.is_lt(q, m), U32.is_lt(q, b), U32.is_lt(q, c), q, b, c, s, Lk.Page.skip(p, x, m, U32.inc(i), b, U32.min(s, q)), Lk.Page.ask(p, x, m, U32.inc(i), b), Lk.Page.ask(p, x, m, U32.inc(i), c), {==}, {==}, bc, h,
        g => skip.le(p, x, m, U32.inc(i), b, U32.min(s, q), c, g), g => ask.stay(p, x, m, U32.inc(i), b, U32.min(s, q), c, bc, g))

# Past a level
# ------------

def two.shl(e: Nat) -> {U32.shln(2, e) == U32.shl(U32.shln(1, e)) : U32}:
  match e:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(U32, U32, u => U32.shl(u), U32.shln(2, p), U32.shl(U32.shln(1, p)), two.shl(p))

def small.eq(b: Bool, +r: U32, +q: U32, +s: U32, +m: U32, eb: {U32.is_eq(r, q) == b : Bool}, h: {Bool.or(b, U32.is_lt(r, m)) == True{} : Bool}, g: {U32.is_lt(q, m) == True{} : Bool}) -> {Bool.or(U32.is_eq(r, s), U32.is_lt(r, m)) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(U32, r, q, Q.eq.of(r, q, eb)) : {Bool.or(U32.is_eq(_, s), U32.is_lt(_, m)) == True{} : Bool}
      %Equal.sym(Bool, U32.is_lt(q, m), True{}, g) : {Bool.or(U32.is_eq(q, s), _) == True{} : Bool}
      K.or.t(U32.is_eq(q, s))
    case False{}:
      %Equal.sym(Bool, U32.is_lt(r, m), True{}, h) : {Bool.or(U32.is_eq(r, s), _) == True{} : Bool}
      K.or.t(U32.is_eq(r, s))

def small.min(b: Bool, +r: U32, +s: U32, +q: U32, +m: U32, h: {Bool.or(U32.is_eq(r, Bool.pick(U32, b, s, q)), U32.is_lt(r, m)) == True{} : Bool}, g: {U32.is_lt(q, m) == True{} : Bool}) -> {Bool.or(U32.is_eq(r, s), U32.is_lt(r, m)) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      small.eq(U32.is_eq(r, q), r, q, s, m, {==}, h, g)

def small.if(b: Bool, +s: U32, +m: U32, +r: U32, h: {Bool.or(U32.is_eq(r, s), U32.is_lt(r, m)) == True{} : Bool}) -> {Bool.or(U32.is_eq(Lk.Page.skip.if(b, s, u => r), s), U32.is_lt(Lk.Page.skip.if(b, s, u => r), m)) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(s, s), True{}, Q.eq.same(s)) : {Bool.or(_, U32.is_lt(s, m)) == True{} : Bool}
      {==}
    case False{}:
      h

# what a level says is one of its pages
def skip.small(n: Nat, +x: U32, +e: Nat, +i: U32, +b: U32, +s: U32, +lv: Mask(e)) ->
  {Bool.or(U32.is_eq(Lk.Page.skip(n, x, U32.shln(1, e), i, b, s), s), U32.is_lt(Lk.Page.skip(n, x, U32.shln(1, e), i, b, s), U32.shl(U32.shln(1, e)))) == True{} : Bool}:
  match n:
    case 0n:
      %Equal.sym(Bool, U32.is_eq(s, s), True{}, Q.eq.same(s)) : {Bool.or(_, U32.is_lt(s, U32.shl(U32.shln(1, e)))) == True{} : Bool}
      {==}
    case 1n++p:
      +m = U32.shln(1, e)
      +q = Lk.Hash.ask(x, m, i)
      small.if(Bool.or(U32.is_lt(q, m), U32.is_lt(q, b)), s, U32.shl(m), Lk.Page.skip(p, x, m, U32.inc(i), b, U32.min(s, q)),
        small.min(U32.is_lt(s, q), Lk.Page.skip(p, x, m, U32.inc(i), b, U32.min(s, q)), s, q, U32.shl(m),
          (%min.is(s, q) : {Bool.or(U32.is_eq(Lk.Page.skip(p, x, m, U32.inc(i), b, U32.min(s, q)), _), U32.is_lt(Lk.Page.skip(p, x, m, U32.inc(i), b, U32.min(s, q)), U32.shl(m))) == True{} : Bool};
           skip.small(p, x, e, U32.inc(i), b, U32.min(s, q), lv)),
          ask.lt(x, e, i, lv)))

def full.if(l: Bool, tb: Bool, tc: Bool, -q: U32, -rb: Maybe<&2, U32>, -rc: Maybe<&2, U32>, eb: {tb == True{} : Bool}, ec: {tc == True{} : Bool}) -> {Lk.Page.ask.if(l, tc, q, u => rc) == Lk.Page.ask.if(l, tb, q, u => rb) : Maybe<&2, U32>}:
  match l tb tc:
    case True{} _ _:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      K.ff({rc == Some{q} : Maybe<&2, U32>}, ec)
    case False{} False{} _:
      K.ff({Lk.Page.ask.if(False{}, tc, q, u => rc) == rb : Maybe<&2, U32>}, eb)

# when all pages of a level are there, a page more says nothing new there
def ask.full(+n: Nat, +x: U32, +e: Nat, +i: U32, +b: U32, +c: U32, lv: Mask(e), +bc: {U32.is_le(b, c) == True{} : Bool}, h: {U32.is_le(U32.shl(U32.shln(1, e)), b) == True{} : Bool}) ->
  {Lk.Page.ask(1n+n, x, U32.shln(1, e), i, c) == Lk.Page.ask(1n+n, x, U32.shln(1, e), i, b) : Maybe<&2, U32>}:
  +m = U32.shln(1, e)
  +q = Lk.Hash.ask(x, m, i)
  +g = Q.lt.le.trans(q, U32.shl(m), b, ask.lt(x, e, i, lv), h)
  full.if(U32.is_lt(q, m), U32.is_lt(q, b), U32.is_lt(q, c), q, Lk.Page.ask(n, x, m, U32.inc(i), b), Lk.Page.ask(n, x, m, U32.inc(i), c), g, Q.lt.le.trans(q, b, c, g, bc))

# the start of a level that is not full
def up.is(-s: U32) -> {s == Lk.Page.up(False{}, u => s) : U32}:
  {==}

def shl.is(+e: Nat) -> {U32.shl(U32.shln(1, e)) == U32.shln(1, 1n+e) : U32}:
  {==}

def level.stay(f: Bool, +x: U32, +e: Nat, +b: U32, +c: U32, lv: Mask(e), +bc: {U32.is_le(b, c) == True{} : Bool}, ef: {U32.is_le(U32.shln(2, e), b) == f : Bool}, h: {U32.is_le(c, Lk.Page.up(f, u => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Lk.Page.never()))) == True{} : Bool}) ->
  {Lk.Page.ask(64n, x, U32.shln(1, e), 0, c) == Lk.Page.ask(64n, x, U32.shln(1, e), 0, b) : Maybe<&2, U32>}:
  match f:
    case True{}:
      ask.full(63n, x, e, 0, b, c, lv, bc, (%two.shl(e) : {U32.is_le(_, b) == True{} : Bool}; ef))
    case False{}:
      ask.stay(64n, x, U32.shln(1, e), 0, b, Lk.Page.never(), c, bc, (%Equal.sym(U32, Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Lk.Page.never()), Lk.Page.up(False{}, u => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Lk.Page.never())), up.is(Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Lk.Page.never()))) : {U32.is_le(c, _) == True{} : Bool}; h))

def or.none(q: Maybe<&2, U32>, -f: U32, h: {q == None{} : Maybe<&2, U32>}) -> {Lk.Page.or(q, u => f) == f : U32}:
  %Equal.sym(Maybe<&2, U32>, q, None{}, h) : {Lk.Page.or(_, u => f) == f : U32}
  {==}

# the levels without pages say nothing
def up(n: Nat, +e: Nat, +x: U32, +c: U32, lv: Levels(n, e), +h: {U32.is_le(c, U32.shln(1, e)) == True{} : Bool}) -> {Lk.Page.find(Nat.add(n, e), x, c) == Lk.Page.find(e, x, c) : U32}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      (l, rest) = lv
      (_, w) = l
      %{{==} : {1n+Nat.add(p, e) == Nat.add(1n+p, e) : Nat}} : {Lk.Page.find(_, x, c) == Lk.Page.find(e, x, c) : U32}
      %K.add.succ(p, e) : {Lk.Page.find(_, x, c) == Lk.Page.find(e, x, c) : U32}
      Equal.trans(U32, Lk.Page.find(Nat.add(p, 1n+e), x, c), Lk.Page.find(1n+e, x, c), Lk.Page.find(e, x, c),
        up(p, 1n+e, x, c, rest, le.trans(c, U32.shln(1, e), U32.shln(1, 1n+e), h, w)),
        Equal.trans(U32, Lk.Page.find(1n+e, x, c), Lk.Page.or(Lk.Page.ask(64n, x, U32.shln(1, e), 0, c), u => Lk.Page.find(e, x, c)), Lk.Page.find(e, x, c),
          find.is(e, x, c), or.none(Lk.Page.ask(64n, x, U32.shln(1, e), 0, c), Lk.Page.find(e, x, c), ask.low(64n, x, U32.shln(1, e), 0, c, h))))

# the levels up to e say the same
def find.stay(+x: U32, +e: Nat, +b: U32, +c: U32, a: {Lk.Page.ask(64n, x, U32.shln(1, e), 0, c) == Lk.Page.ask(64n, x, U32.shln(1, e), 0, b) : Maybe<&2, U32>}, base: {Lk.Page.find(e, x, c) == Lk.Page.find(e, x, b) : U32}) ->
  {Lk.Page.find(1n+e, x, c) == Lk.Page.find(1n+e, x, b) : U32}:
  %Equal.sym(U32, Lk.Page.find(1n+e, x, c), Lk.Page.or(Lk.Page.ask(64n, x, U32.shln(1, e), 0, c), u => Lk.Page.find(e, x, c)), find.is(e, x, c)) : {_ == Lk.Page.find(1n+e, x, b) : U32}
  %Equal.sym(U32, Lk.Page.find(1n+e, x, b), Lk.Page.or(Lk.Page.ask(64n, x, U32.shln(1, e), 0, b), u => Lk.Page.find(e, x, b)), find.is(e, x, b)) : {Lk.Page.or(Lk.Page.ask(64n, x, U32.shln(1, e), 0, c), u => Lk.Page.find(e, x, c)) == _ : U32}
  %a : {Lk.Page.or(Lk.Page.ask(64n, x, U32.shln(1, e), 0, c), u => Lk.Page.find(e, x, c)) == Lk.Page.or(_, u => Lk.Page.find(e, x, b)) : U32}
  %base : {Lk.Page.or(Lk.Page.ask(64n, x, U32.shln(1, e), 0, c), u => Lk.Page.find(e, x, c)) == Lk.Page.or(Lk.Page.ask(64n, x, U32.shln(1, e), 0, c), u => _) : U32}
  {==}

def or.not(a: Bool, -b: Bool, h: {Bool.or(a, b) == True{} : Bool}, g: {a == False{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      K.ft({b == True{} : Bool}, g)
    case False{}:
      h

# what the level e says for more pages than its own is one of them
def up.small(f: Bool, +x: U32, +e: Nat, +b: U32, lv: Mask(e), h: {U32.is_eq(Lk.Page.up(f, u => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Lk.Page.never())), Lk.Page.never()) == False{} : Bool}) ->
  {U32.is_lt(Lk.Page.up(f, u => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Lk.Page.never())), U32.shln(1, 1n+e)) == True{} : Bool}:
  match f:
    case True{}:
      K.ft({U32.is_lt(Lk.Page.never(), U32.shln(1, 1n+e)) == True{} : Bool}, (%Q.eq.same(Lk.Page.never()) : {_ == False{} : Bool}; h))
    case False{}:
      %up.is(Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Lk.Page.never())) : {U32.is_lt(_, U32.shln(1, 1n+e)) == True{} : Bool}
      or.not(U32.is_eq(Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Lk.Page.never()), Lk.Page.never()), U32.is_lt(Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Lk.Page.never()), U32.shln(1, 1n+e)),
        (%shl.is(e) : {Bool.or(U32.is_eq(Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Lk.Page.never()), Lk.Page.never()), U32.is_lt(Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Lk.Page.never()), _)) == True{} : Bool}; skip.small(64n, x, e, 0, b, Lk.Page.never(), lv)),
        (%Equal.sym(U32, Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Lk.Page.never()), Lk.Page.up(False{}, u => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Lk.Page.never())), up.is(Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Lk.Page.never()))) : {U32.is_eq(_, Lk.Page.never()) == False{} : Bool}; h))

def next.if(t: Bool, +n: Nat, +e: Nat, +x: U32, +b: U32, +c: U32, +s: U32, -r: U32, et: {U32.is_eq(s, Lk.Page.never()) == t : Bool}, h: {U32.is_le(c, Lk.Page.first(t, s, u => r)) == True{} : Bool}, +bc: {U32.is_le(b, c) == True{} : Bool}, lv: Levels(n, 1n+e),
  small: {U32.is_eq(s, Lk.Page.never()) == False{} : Bool} -> {U32.is_lt(s, U32.shln(1, 1n+e)) == True{} : Bool},
  stay: {U32.is_le(c, s) == True{} : Bool} -> {Lk.Page.find(1n+e, x, c) == Lk.Page.find(1n+e, x, b) : U32},
  ih: {U32.is_le(c, r) == True{} : Bool} -> {Lk.Page.find(1n+e, x, c) == Lk.Page.find(1n+e, x, b) : U32} -> {Lk.Page.find(Nat.add(n, 1n+e), x, c) == Lk.Page.find(Nat.add(n, 1n+e), x, b) : U32}) ->
  {Lk.Page.find(Nat.add(n, 1n+e), x, c) == Lk.Page.find(Nat.add(n, 1n+e), x, b) : U32}:
  match t:
    case True{}:
      ih(h, stay((%Equal.sym(U32, s, Lk.Page.never(), Q.eq.of(s, Lk.Page.never(), et)) : {U32.is_le(c, _) == True{} : Bool}; never.le(c))))
    case False{}:
      +g = {h : {U32.is_le(c, s) == True{} : Bool}}
      +cm = le.trans(c, s, U32.shln(1, 1n+e), g, lt.le(s, U32.shln(1, 1n+e), small(et)))
      +lw = {lv : Levels(n, 1n+e)}
      Equal.trans(U32, Lk.Page.find(Nat.add(n, 1n+e), x, c), Lk.Page.find(1n+e, x, c), Lk.Page.find(Nat.add(n, 1n+e), x, b), up(n, 1n+e, x, c, lw, cm),
        Equal.trans(U32, Lk.Page.find(1n+e, x, c), Lk.Page.find(1n+e, x, b), Lk.Page.find(Nat.add(n, 1n+e), x, b), stay(g),
          Equal.sym(U32, Lk.Page.find(Nat.add(n, 1n+e), x, b), Lk.Page.find(1n+e, x, b), up(n, 1n+e, x, b, lw, le.trans(b, c, U32.shln(1, 1n+e), bc, cm)))))

def next.is(+p: Nat, +x: U32, +e: Nat, +b: U32) -> {Lk.Page.next(1n+p, x, e, b) == Lk.Page.first(U32.is_eq(Lk.Page.up(U32.is_le(U32.shln(2, e), b), u => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Lk.Page.never())), Lk.Page.never()), Lk.Page.up(U32.is_le(U32.shln(2, e), b), u => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Lk.Page.never())), u => Lk.Page.next(p, x, 1n+e, b)) : U32}:
  %cmp.eq(Lk.Page.up(U32.is_le(U32.shln(2, e), b), u => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Lk.Page.never())), Lk.Page.never()) : {Lk.Page.next(1n+p, x, e, b) == Lk.Page.first(_, Lk.Page.up(U32.is_le(U32.shln(2, e), b), u => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Lk.Page.never())), u => Lk.Page.next(p, x, 1n+e, b)) : U32}
  %cmp.le(U32.shln(2, e), b) : {Lk.Page.next(1n+p, x, e, b) == Lk.Page.first(Cmp.is_eq(U32.cmp(Lk.Page.up(_, u => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Lk.Page.never())), Lk.Page.never())), Lk.Page.up(_, u => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Lk.Page.never())), u => Lk.Page.next(p, x, 1n+e, b)) : U32}
  unfold.eq(Lk.Page.next(1n+p, x, e, b), Lk.Page.first(Cmp.is_eq(U32.cmp(Lk.Page.up(Cmp.is_le(U32.cmp(U32.shln(2, e), b)), u => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Lk.Page.never())), Lk.Page.never())), Lk.Page.up(Cmp.is_le(U32.cmp(U32.shln(2, e), b)), u => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Lk.Page.never())), u => Lk.Page.next(p, x, 1n+e, b)), e0 => %e0 : Unfold(Bool.not(False{}), _); unfold.refl(Bool.not(False{}), Lk.Page.first(Cmp.is_eq(U32.cmp(Lk.Page.up(Cmp.is_le(U32.cmp(U32.shln(2, e), b)), u => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Lk.Page.never())), Lk.Page.never())), Lk.Page.up(Cmp.is_le(U32.cmp(U32.shln(2, e), b)), u => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Lk.Page.never())), u => Lk.Page.next(p, x, 1n+e, b))))

# FACT: a hash stays at its page as long as there are not more pages than Page.next says
def next(n: Nat, +x: U32, +e: Nat, +b: U32, +c: U32, +bc: {U32.is_le(b, c) == True{} : Bool}, h: {U32.is_le(c, Lk.Page.next(n, x, e, b)) == True{} : Bool}, lv: Levels(n, e), +base: {Lk.Page.find(e, x, c) == Lk.Page.find(e, x, b) : U32}) ->
  {Lk.Page.find(Nat.add(n, e), x, c) == Lk.Page.find(Nat.add(n, e), x, b) : U32}:
  match n:
    case 0n:
      base
    case 1n++p:
      (l, +rest) = lv
      (+k, _) = l
      +f = U32.is_le(U32.shln(2, e), b)
      +s = Lk.Page.up(U32.is_le(U32.shln(2, e), b), u => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Lk.Page.never()))
      %{{==} : {1n+Nat.add(p, e) == Nat.add(1n+p, e) : Nat}} : {Lk.Page.find(_, x, c) == Lk.Page.find(_, x, b) : U32}
      %K.add.succ(p, e) : {Lk.Page.find(_, x, c) == Lk.Page.find(_, x, b) : U32}
      next.if(U32.is_eq(s, Lk.Page.never()), p, e, x, b, c, s, Lk.Page.next(p, x, 1n+e, b), {==}, (%next.is(p, x, e, b) : {U32.is_le(c, _) == True{} : Bool}; h), bc, rest,
        g => up.small(f, x, e, b, k, g),
        g => find.stay(x, e, b, c, level.stay(f, x, e, b, c, k, bc, {==}, g), base),
        g => i => next(p, x, 1n+e, b, c, bc, g, rest, i))

# Pages of hashes
# ---------------

# the levels below d
def Below(d: Nat) -> Data:
  match d:
    case 0n:
      Unit
    case 1n++e:
      K.P2(Level(e), Below(e))

# a depth of the tree of the pages that is right
def Deep(+deep: Nat) -> Data:
  K.P2(Levels(deep, 0n), K.P2(Below(deep), {Nat.is_le(1n+deep, 32n) == True{} : Bool}))

# FACT: that of all programs is
def deep() -> Deep(Lk.Pages.depth()):
  ((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))))))))))))),
   ((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))))))))))))), {==}))

def deep.levels(+n: Nat, h: Deep(n)) -> Levels(n, 0n):
  (a, _) = h
  a

def deep.below(+n: Nat, h: Deep(n)) -> Below(n):
  (_, b) = h
  (a, _) = b
  a

def deep.few(+n: Nat, h: Deep(n)) -> {Nat.is_le(1n+n, 32n) == True{} : Bool}:
  (_, b) = h
  (_, a) = b
  a

# FACT: when there are c pages, which are not fewer, a hash stays, if Hash.next says so
def page.stay(+n: Nat, +x: U32, +b: U32, +c: U32, dp: Deep(n), +h: {U32.is_lt(0, b) == True{} : Bool}, +bc: {U32.is_le(b, c) == True{} : Bool}, g: {U32.is_lt(Lk.Hash.next(n, x, U32.inc(Lk.Page.find(n, x, b))), c) == False{} : Bool}) ->
  {Lk.Page.find(n, x, c) == Lk.Page.find(n, x, b) : U32}:
  +a = Lk.Page.find(n, x, b)
  +ab = there(n, x, b, h)
  +ib = T.inc.le(a, b, ab)
  Equal.trans(U32, Lk.Page.find(n, x, c), Lk.Page.find(n, x, U32.inc(a)), a,
    (%K.add.zero(n) : {Lk.Page.find(_, x, c) == Lk.Page.find(_, x, U32.inc(a)) : U32};
     next(n, x, 0n, U32.inc(a), c, le.trans(U32.inc(a), b, c, ib, bc), not.lt(Lk.Hash.next(n, x, U32.inc(a)), c, g), deep.levels(n, dp), {==})),
    Equal.sym(U32, a, Lk.Page.find(n, x, U32.inc(a)), grow(n, x, U32.inc(a), b, ib, T.inc.not(a, b, ab))))

# FACT: when there are c pages, which are not more, a hash stays, if its page is there
def page.back(+n: Nat, +x: U32, +b: U32, +c: U32, +cb: {U32.is_le(c, b) == True{} : Bool}, g: {U32.is_le(c, Lk.Page.find(n, x, b)) == False{} : Bool}) -> {Lk.Page.find(n, x, b) == Lk.Page.find(n, x, c) : U32}:
  grow(n, x, c, b, cb, g)

# Pages as numbers
# ----------------

def ask.small.if(l: Bool, tb: Bool, +q: U32, +m: U32, -r: Maybe<&2, U32>, g: {U32.is_lt(q, m) == True{} : Bool}, ih: Under(m, r)) -> Under(m, Lk.Page.ask.if(l, tb, q, u => r)):
  match l tb:
    case True{} _:
      Unit{}
    case False{} True{}:
      g
    case False{} False{}:
      ih

def ask.small(n: Nat, +x: U32, +e: Nat, +i: U32, +b: U32, +lv: Mask(e)) -> Under(U32.shl(U32.shln(1, e)), Lk.Page.ask(n, x, U32.shln(1, e), i, b)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      +m = U32.shln(1, e)
      +q = Lk.Hash.ask(x, m, i)
      ask.small.if(U32.is_lt(q, m), U32.is_lt(q, b), q, U32.shl(m), Lk.Page.ask(p, x, m, U32.inc(i), b), ask.lt(x, e, i, lv), ask.small(p, x, e, U32.inc(i), b, lv))

def find.small(d: Nat, +x: U32, +b: U32, h: Below(d)) -> {U32.is_lt(Lk.Page.find(d, x, b), U32.shln(1, d)) == True{} : Bool}:
  match d:
    case 0n:
      {==}
    case 1n++e:
      (l, rest) = h
      (k, w) = l
      %Equal.sym(U32, Lk.Page.find(1n+e, x, b), Lk.Page.or(Lk.Page.ask(64n, x, U32.shln(1, e), 0, b), u => Lk.Page.find(e, x, b)), find.is(e, x, b)) : {U32.is_lt(_, U32.shln(1, 1n+e)) == True{} : Bool}
      or.under(Lk.Page.ask(64n, x, U32.shln(1, e), 0, b), U32.shln(1, 1n+e), Lk.Page.find(e, x, b), (%shl.is(e) : Under(_, Lk.Page.ask(64n, x, U32.shln(1, e), 0, b)); ask.small(64n, x, e, 0, b, k)),
        Q.lt.le.trans(Lk.Page.find(e, x, b), U32.shln(1, e), U32.shln(1, 1n+e), find.small(e, x, b, rest), w))

# FACT: a page is one of 2^n
def page.small(+n: Nat, +x: U32, +b: U32, +dp: Deep(n)) -> {Nat.is_lt(U32.to_nat(Lk.Page.find(n, x, b)), R.Two(n)) == True{} : Bool}:
  %R.half.two(n, deep.few(n, dp)) : {Nat.is_lt(U32.to_nat(Lk.Page.find(n, x, b)), _) == True{} : Bool}
  %T.lt.to(Lk.Page.find(n, x, b), U32.shln(1, n)) : {_ == True{} : Bool}
  find.small(n, x, b, deep.below(n, dp))
