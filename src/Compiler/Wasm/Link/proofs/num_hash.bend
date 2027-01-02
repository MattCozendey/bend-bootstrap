# Link: the page of a hash
# ========================
#
# When there are more pages, a hash stays at its page or goes to a new one (grow). It stays
# as long as there are no more than Hash.next says (next).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../impl.bend as Lk
import ../../../../Shared/proofs/nat.bend as T
import ./num_tree.bend as R
import ../../../../Shared/proofs/order.bend as Ord
import ../../../../Shared/order.bend as Ord1
import ../../../../Shared/proofs/split.bend as By

# Comparisons
# -----------

# not a < b: b <= a

def not.lt(+a: U32, +b: U32, h: {U32.is_lt(a, b) == False{} : Bool}) -> {U32.is_le(b, a) == True{} : Bool}:
  %Equal.sym(Cmp, U32.cmp(b, a), Ord.flip(U32.cmp(a, b)), Ord.u32.flip(a, b)) : {Cmp.is_le(_) == True{} : Bool}
  By.cmp(U32.cmp(a, b), c2 => @h3: {Cmp.is_ge(c2) == True{} : Bool} -> {Cmp.is_le(Ord.flip(c2)) == True{} : Bool}, h3 => h3, h3 => {==}, h3 => {==})(By.cmp(U32.cmp(a, b), c => @h2: {Cmp.is_lt(c) == False{} : Bool} -> {Cmp.is_ge(c) == True{} : Bool}, h2 => K.ft({Cmp.is_ge(LT{}) == True{} : Bool}, h2), h2 => {==}, h2 => {==})(h))

# a <= b: not b < a
def le.not(+a: U32, +b: U32, h: {U32.is_le(a, b) == True{} : Bool}) -> {U32.is_lt(b, a) == False{} : Bool}:
  %Equal.sym(Cmp, U32.cmp(b, a), Ord.flip(U32.cmp(a, b)), Ord.u32.flip(a, b)) : {Cmp.is_lt(_) == False{} : Bool}
  By.cmp(U32.cmp(a, b), c => @h2: {Cmp.is_le(c) == True{} : Bool} -> {Cmp.is_lt(Ord.flip(c)) == False{} : Bool}, h2 => {==}, h2 => {==}, h2 => K.ff({Cmp.is_lt(Ord.flip(GT{})) == False{} : Bool}, h2))(h)

def and.word(n: Nat, a: Word(n), b: Word(n)) -> {Cmp.is_le(Word.cmp(n, Word.and(n, a, b), b)) == True{} : Bool}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +t} WCon{+y, +u}:
      Ord.fin.le(Word.cmp(p, Word.and(p, t, u), u), Bool.and(x, y), y, and.word(p, t, u), {\{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> {Cmp.is_le(Bool.cmp(Bool.and(a2, b2), b2)) == True{} : Bool}}(x, y))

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
  Q.le.lt.trans(Lk.Hash.ask(x, m, i), U32.sub(U32.shl(m), 1), U32.shl(m), {\{U32: x2 => \{U32: y => and.word(32n, x2, y); \{}}; \{}} : @a2: U32 -> @b2: U32 -> {U32.is_le(U32.and(a2, b2), b2) == True{} : Bool}}(Lk.Hash.mix(U32.add(x, U32.add(U32.mul(m, 2654435769), U32.mul(i, 2246822519)))), U32.sub(U32.shl(m), 1)), h)

# More pages
# ----------

# q, or p when q is none of the pages from b on
def New(b: U32, p: Maybe<&2, U32>, q: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match q:
    case Some{+j}:
      Bool.pick(Maybe<&2, U32>, U32.is_le(b, j), q, p)
    case None{}:
      p

def ask.grow(n: Nat, +x: U32, +m: U32, +i: U32, +b: U32, +c: U32, +bc: {U32.is_le(b, c) == True{} : Bool}) -> {Lk.Page.ask(n, x, m, i, c) == New(b, Lk.Page.ask(n, x, m, i, b), Lk.Page.ask(n, x, m, i, c)) : Maybe<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +q = Lk.Hash.ask(x, m, i)
      {\{True: _ => _ => eb2 => ec2 => {==}; \{False: \{True: \{True: eb2 => ec2 => By.bool(U32.is_le(b, q), b2 => {Some{q} == Bool.pick(Maybe<&2, U32>, b2, Some{q}, Some{q}) : Maybe<&2, U32>}, {==}, {==}); \{False: eb2 => ec2 => K.ft({Lk.Page.ask(p, x, m, U32.inc(i), c) == New(b, Some{q}, Lk.Page.ask(p, x, m, U32.inc(i), c)) : Maybe<&2, U32>}, (%Q.lt.le.trans(q, b, c, eb2, bc) : {_ == False{} : Bool}; ec2)); \{}}}; \{False: \{True: eb2 => ec2 => (%Equal.sym(Bool, U32.is_le(b, q), True{}, not.lt(q, b, eb2)) : {Some{q} == Bool.pick(Maybe<&2, U32>, _, Some{q}, Lk.Page.ask(p, x, m, U32.inc(i), b)) : Maybe<&2, U32>}; {==}); \{False: eb2 => ec2 => ask.grow(p, x, m, U32.inc(i), b, c, bc); \{}}}; \{}}}; \{}}} : @l2: Bool -> @tb2: Bool -> @tc2: Bool -> @eb2: {U32.is_lt(q, b) == tb2 : Bool} -> @ec2: {U32.is_lt(q, c) == tc2 : Bool} -> {Lk.Page.ask.if(l2, tc2, q, u => Lk.Page.ask(p, x, m, U32.inc(i), c)) == New(b, Lk.Page.ask.if(l2, tb2, q, u => Lk.Page.ask(p, x, m, U32.inc(i), b)), Lk.Page.ask.if(l2, tc2, q, u => Lk.Page.ask(p, x, m, U32.inc(i), c))) : Maybe<&2, U32>}}(U32.is_lt(q, m), U32.is_lt(q, b), U32.is_lt(q, c), {==}, {==})

def ask.low(n: Nat, +x: U32, +m: U32, +i: U32, +b: U32, +bm: {U32.is_le(b, m) == True{} : Bool}) -> {Lk.Page.ask(n, x, m, i, b) == None{} : Maybe<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +q = Lk.Hash.ask(x, m, i)
      By.bool.of(U32.is_lt(q, m), l => {Lk.Page.ask.if(l, U32.is_lt(q, b), q, u => Lk.Page.ask(p, x, m, U32.inc(i), b)) == None{} : Maybe<&2, U32>}, el => By.bool.of(U32.is_lt(q, b), tb => {Lk.Page.ask.if(True{}, tb, q, u => Lk.Page.ask(p, x, m, U32.inc(i), b)) == None{} : Maybe<&2, U32>}, eb => {==}, eb => {==}), el => By.bool.of(U32.is_lt(q, b), tb => {Lk.Page.ask.if(False{}, tb, q, u => Lk.Page.ask(p, x, m, U32.inc(i), b)) == None{} : Maybe<&2, U32>}, eb => K.ft({Some{q} == None{} : Maybe<&2, U32>}, (%Q.lt.le.trans(q, b, m, eb, bm) : {_ == False{} : Bool}; el)), eb => ask.low(p, x, m, U32.inc(i), b, bm)))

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

def unfold.eq(+b: U32, -c: U32, h: Unfold.proof((b, c))) -> {b == c : U32}:
  match b:
    case U32{_}:
      h({==})

def cmp.le(+a: U32, +b: U32) -> {Cmp.is_le(U32.cmp(a, b)) == U32.is_le(a, b) : Bool}:
  {==}

def cmp.eq(+a: U32, +b: U32) -> {Cmp.is_eq(U32.cmp(a, b)) == U32.is_eq(a, b) : Bool}:
  {==}

# one level more
def find.is(+e: Nat, +x: U32, +b: U32) -> {Lk.Page.find(1n+e, x, b) == Lk.Page.or(Lk.Page.ask(64n, x, U32.shln(1, e), 0, b), u => Lk.Page.find(e, x, b)) : U32}:
  %By.bool(U32.is_le(b, U32.shln(1, e)), t => @h2: ({t == True{} : Bool} -> {Lk.Page.ask(64n, x, U32.shln(1, e), 0, b) == None{} : Maybe<&2, U32>}) -> {Lk.Page.level(t, u2 => Lk.Page.ask(64n, x, U32.shln(1, e), 0, b)) == Lk.Page.ask(64n, x, U32.shln(1, e), 0, b) : Maybe<&2, U32>}, h2 => Equal.sym(Maybe<&2, U32>, Lk.Page.ask(64n, x, U32.shln(1, e), 0, b), None{}, h2({==})), h2 => {==})(h => ask.low(64n, x, U32.shln(1, e), 0, b, h)) : {Lk.Page.find(1n+e, x, b) == Lk.Page.or(_, u => Lk.Page.find(e, x, b)) : U32}
  %cmp.le(b, U32.shln(1, e)) : {Lk.Page.find(1n+e, x, b) == Lk.Page.or(Lk.Page.level(_, u3 => Lk.Page.ask(64n, x, U32.shln(1, e), 0, b)), u3 => Lk.Page.find(e, x, b)) : U32}
  unfold.eq(Lk.Page.find(1n+e, x, b), Lk.Page.or(Lk.Page.level(Cmp.is_le(U32.cmp(b, U32.shln(1, e))), u3 => Lk.Page.ask(64n, x, U32.shln(1, e), 0, b)), u3 => Lk.Page.find(e, x, b)), e0 => %e0 : Unfold(Bool.not(False{}), _); unfold.refl(Bool.not(False{}), Lk.Page.or(Lk.Page.level(Cmp.is_le(U32.cmp(b, U32.shln(1, e))), u3 => Lk.Page.ask(64n, x, U32.shln(1, e), 0, b)), u3 => Lk.Page.find(e, x, b))))

# FACT: when there are more pages, a hash that is not at a new one is where it was
def grow(d: Nat, +x: U32, +b: U32, +c: U32, +bc: {U32.is_le(b, c) == True{} : Bool}, h: {U32.is_le(b, Lk.Page.find(d, x, c)) == False{} : Bool}) -> {Lk.Page.find(d, x, c) == Lk.Page.find(d, x, b) : U32}:
  match d:
    case 0n:
      {==}
    case 1n++e:
      +m = U32.shln(1, e)
      %Equal.sym(U32, Lk.Page.find(1n+e, x, c), Lk.Page.or(Lk.Page.ask(64n, x, m, 0, c), u => Lk.Page.find(e, x, c)), find.is(e, x, c)) : {_ == Lk.Page.find(1n+e, x, b) : U32}
      %Equal.sym(U32, Lk.Page.find(1n+e, x, b), Lk.Page.or(Lk.Page.ask(64n, x, m, 0, b), u => Lk.Page.find(e, x, b)), find.is(e, x, b)) : {Lk.Page.or(Lk.Page.ask(64n, x, m, 0, c), u => Lk.Page.find(e, x, c)) == _ : U32}
      By.maybe(U32, Lk.Page.ask(64n, x, m, 0, c), pc => @near: {pc == New(b, Lk.Page.ask(64n, x, m, 0, b), pc) : Maybe<&2, U32>} -> @h2: {U32.is_le(b, Lk.Page.or(pc, u2 => Lk.Page.find(e, x, c))) == False{} : Bool} -> {Lk.Page.or(pc, u2 => Lk.Page.find(e, x, c)) == Lk.Page.or(Lk.Page.ask(64n, x, m, 0, b), u2 => Lk.Page.find(e, x, b)) : U32}, near => h2 => (%near : {Lk.Page.find(e, x, c) == Lk.Page.or(_, u2 => Lk.Page.find(e, x, b)) : U32}; grow(e, x, b, c, bc, h2)), +j => near => h2 => (%{(%h2 : {Some{j} == Bool.pick(Maybe<&2, U32>, _, Some{j}, Lk.Page.ask(64n, x, m, 0, b)) : Maybe<&2, U32>}; near) : {Some{j} == Lk.Page.ask(64n, x, m, 0, b) : Maybe<&2, U32>}} : {j == Lk.Page.or(_, u2 => Lk.Page.find(e, x, b)) : U32}; {==}))(ask.grow(64n, x, m, 0, b, c, bc))((%find.is(e, x, c) : {U32.is_le(b, _) == False{} : Bool}; h))

# A page is there
# ---------------

def Under(b: U32, q: Maybe<&2, U32>) -> Data:
  match q:
    case Some{j}:
      {U32.is_lt(j, b) == True{} : Bool}
    case None{}:
      Unit

def ask.under(n: Nat, +x: U32, +m: U32, +i: U32, +b: U32) -> Under(b, Lk.Page.ask(n, x, m, i, b)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      +q = Lk.Hash.ask(x, m, i)
      {\{True: _ => eb2 => Unit{}; \{False: \{True: eb2 => eb2; \{False: eb2 => ask.under(p, x, m, U32.inc(i), b); \{}}}; \{}}} : @l2: Bool -> @tb2: Bool -> @eb2: {U32.is_lt(q, b) == tb2 : Bool} -> Under(b, Lk.Page.ask.if(l2, tb2, q, u => Lk.Page.ask(p, x, m, U32.inc(i), b)))}(U32.is_lt(q, m), U32.is_lt(q, b), {==})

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
    case U32{_} U32{_}:
      {==}

# below the smaller of two
def min.le(+x: U32, +y: U32, +c: U32, h: {U32.is_le(c, U32.min(x, y)) == True{} : Bool}) -> K.P2({U32.is_le(c, x) == True{} : Bool}, {U32.is_le(c, y) == True{} : Bool}):
  By.bool.of(U32.is_lt(x, y), b => @+h2: {U32.is_le(c, Bool.pick(U32, b, x, y)) == True{} : Bool} -> K.P2({U32.is_le(c, x) == True{} : Bool}, {U32.is_le(c, y) == True{} : Bool}), eb => +h2 => (h2, Ord.le.trans(c, x, y, h2, Ord.lt.le(x, y, eb))), eb => +h2 => (Ord.le.trans(c, y, x, h2, not.lt(x, y, eb)), h2))((%min.is(x, y) : {U32.is_le(c, _) == True{} : Bool}; h))

def skip.le(n: Nat, +x: U32, +m: U32, +i: U32, +b: U32, +s: U32, +c: U32, h: {U32.is_le(c, Lk.Page.skip(n, x, m, i, b, s)) == True{} : Bool}) -> {U32.is_le(c, s) == True{} : Bool}:
  match n:
    case 0n:
      h
    case 1n+p:
      +q = Lk.Hash.ask(x, m, i)
      By.bool(Bool.or(U32.is_lt(q, m), U32.is_lt(q, b)), b2 => @h2: {U32.is_le(c, Lk.Page.skip.if(b2, s, u => Lk.Page.skip(p, x, m, U32.inc(i), b, U32.min(s, q)))) == True{} : Bool} -> {U32.is_le(c, s) == True{} : Bool}, h2 => h2, h2 => K.p2.fst({U32.is_le(c, s) == True{} : Bool}, {U32.is_le(c, q) == True{} : Bool}, min.le(s, q, c, skip.le(p, x, m, U32.inc(i), b, U32.min(s, q), c, h2))))(h)

# up to the first page that takes it away, a level says the same
def ask.stay(n: Nat, +x: U32, +m: U32, +i: U32, +b: U32, +s: U32, +c: U32, +bc: {U32.is_le(b, c) == True{} : Bool}, h: {U32.is_le(c, Lk.Page.skip(n, x, m, i, b, s)) == True{} : Bool}) -> {Lk.Page.ask(n, x, m, i, c) == Lk.Page.ask(n, x, m, i, b) : Maybe<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      +q = Lk.Hash.ask(x, m, i)
      {\{True: _ => _ => eb2 => ec2 => h2 => {==}; \{False: \{True: \{True: eb2 => ec2 => h2 => {==}; \{False: eb2 => ec2 => h2 => K.ft({Lk.Page.ask(p, x, m, U32.inc(i), c) == Some{q} : Maybe<&2, U32>}, (%Q.lt.le.trans(q, b, c, eb2, bc) : {_ == False{} : Bool}; ec2)); \{}}}; \{False: \{True: eb2 => ec2 => h2 => K.ft({Some{q} == Lk.Page.ask(p, x, m, U32.inc(i), b) : Maybe<&2, U32>}, (%le.not(c, q, K.p2.snd({U32.is_le(c, s) == True{} : Bool}, {U32.is_le(c, q) == True{} : Bool}, min.le(s, q, c, skip.le(p, x, m, U32.inc(i), b, U32.min(s, q), c, h2)))) : {True{} == _ : Bool}; Equal.sym(Bool, U32.is_lt(q, c), True{}, ec2))); \{False: eb2 => ec2 => h2 => ask.stay(p, x, m, U32.inc(i), b, U32.min(s, q), c, bc, h2); \{}}}; \{}}}; \{}}} : @l2: Bool -> @tb2: Bool -> @tc2: Bool -> @eb2: {U32.is_lt(q, b) == tb2 : Bool} -> @ec2: {U32.is_lt(q, c) == tc2 : Bool} -> @h2: {U32.is_le(c, Lk.Page.skip.if(Bool.or(l2, tb2), s, u => Lk.Page.skip(p, x, m, U32.inc(i), b, U32.min(s, q)))) == True{} : Bool} -> {Lk.Page.ask.if(l2, tc2, q, u => Lk.Page.ask(p, x, m, U32.inc(i), c)) == Lk.Page.ask.if(l2, tb2, q, u => Lk.Page.ask(p, x, m, U32.inc(i), b)) : Maybe<&2, U32>}}(U32.is_lt(q, m), U32.is_lt(q, b), U32.is_lt(q, c), {==}, {==}, h)

# Past a level
# ------------

def two.shl(e: Nat) -> {U32.shln(2, e) == U32.shl(U32.shln(1, e)) : U32}:
  match e:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(U32, U32, u => U32.shl(u), U32.shln(2, p), U32.shl(U32.shln(1, p)), two.shl(p))

def small.min(b: Bool, +r: U32, +s: U32, +q: U32, +m: U32, h: {Bool.or(U32.is_eq(r, Bool.pick(U32, b, s, q)), U32.is_lt(r, m)) == True{} : Bool}, g: {U32.is_lt(q, m) == True{} : Bool}) -> {Bool.or(U32.is_eq(r, s), U32.is_lt(r, m)) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      By.bool.of(U32.is_eq(r, q), b2 => @h2: {Bool.or(b2, U32.is_lt(r, m)) == True{} : Bool} -> {Bool.or(U32.is_eq(r, s), U32.is_lt(r, m)) == True{} : Bool}, eb => h2 => (%Equal.sym(U32, r, q, Q.eq.of(r, q, eb)) : {Bool.or(U32.is_eq(_, s), U32.is_lt(_, m)) == True{} : Bool}; %Equal.sym(Bool, U32.is_lt(q, m), True{}, g) : {Bool.or(U32.is_eq(q, s), _) == True{} : Bool}; K.or.t(U32.is_eq(q, s))), eb => h2 => (%Equal.sym(Bool, U32.is_lt(r, m), True{}, h2) : {Bool.or(U32.is_eq(r, s), _) == True{} : Bool}; K.or.t(U32.is_eq(r, s))))(h)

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
      By.bool(Bool.or(U32.is_lt(q, m), U32.is_lt(q, b)), b2 => {Bool.or(U32.is_eq(Lk.Page.skip.if(b2, s, u => Lk.Page.skip(p, x, m, U32.inc(i), b, U32.min(s, q))), s), U32.is_lt(Lk.Page.skip.if(b2, s, u => Lk.Page.skip(p, x, m, U32.inc(i), b, U32.min(s, q))), U32.shl(m))) == True{} : Bool}, (%Equal.sym(Bool, U32.is_eq(s, s), True{}, Q.eq.same(s)) : {Bool.or(_, U32.is_lt(s, U32.shl(m))) == True{} : Bool}; {==}), small.min(U32.is_lt(s, q), Lk.Page.skip(p, x, m, U32.inc(i), b, U32.min(s, q)), s, q, U32.shl(m), (%min.is(s, q) : {Bool.or(U32.is_eq(Lk.Page.skip(p, x, m, U32.inc(i), b, U32.min(s, q)), _), U32.is_lt(Lk.Page.skip(p, x, m, U32.inc(i), b, U32.min(s, q)), U32.shl(m))) == True{} : Bool}; skip.small(p, x, e, U32.inc(i), b, U32.min(s, q), lv)), ask.lt(x, e, i, lv)))

def full.if(l: Bool, tb: Bool, tc: Bool, -q: U32, -rb: Maybe<&2, U32>, -rc: Maybe<&2, U32>, eb: {tb == True{} : Bool}, ec: {tc == True{} : Bool}) -> {Lk.Page.ask.if(l, tc, q, u => rc) == Lk.Page.ask.if(l, tb, q, u => rb) : Maybe<&2, U32>}:
  match l tb tc:
    case True{} _ _:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      K.ff({rc == Some{q} : Maybe<&2, U32>}, ec)
    case False{} False{} _:
      K.ff({Lk.Page.ask.if(l, tc, q, u => rc) == rb : Maybe<&2, U32>}, eb)

# the start of a level that is not full
def up.is(-s: U32) -> {s == Lk.Page.up(False{}, u => s) : U32}:
  {==}

def shl.is(+e: Nat) -> {U32.shl(U32.shln(1, e)) == U32.shln(1, 1n+e) : U32}:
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
        up(p, 1n+e, x, c, rest, Ord.le.trans(c, U32.shln(1, e), U32.shln(1, 1n+e), h, w)),
        Equal.trans(U32, Lk.Page.find(1n+e, x, c), Lk.Page.or(Lk.Page.ask(64n, x, U32.shln(1, e), 0, c), u => Lk.Page.find(e, x, c)), Lk.Page.find(e, x, c),
          find.is(e, x, c), (%Equal.sym(Maybe<&2, U32>, Lk.Page.ask(64n, x, U32.shln(1, e), 0, c), None{}, ask.low(64n, x, U32.shln(1, e), 0, c, h)) : {Lk.Page.or(_, u2 => Lk.Page.find(e, x, c)) == Lk.Page.find(e, x, c) : U32}; {==})))

def or.not(a: Bool, -b: Bool, h: {Bool.or(a, b) == True{} : Bool}, g: {a == False{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      K.ft({b == a : Bool}, g)
    case False{}:
      h

def next.if(t: Bool, +n: Nat, +e: Nat, +x: U32, +b: U32, +c: U32, +s: U32, -r: U32, et: {U32.is_eq(s, Ord1.Page.never()) == t : Bool}, h: {U32.is_le(c, Lk.Page.first(t, s, u => r)) == True{} : Bool}, +bc: {U32.is_le(b, c) == True{} : Bool}, lv: Levels(n, 1n+e),
  small: {U32.is_eq(s, Ord1.Page.never()) == False{} : Bool} -> {U32.is_lt(s, U32.shln(1, 1n+e)) == True{} : Bool},
  stay: {U32.is_le(c, s) == True{} : Bool} -> {Lk.Page.find(1n+e, x, c) == Lk.Page.find(1n+e, x, b) : U32},
  ih: {U32.is_le(c, r) == True{} : Bool} -> {Lk.Page.find(1n+e, x, c) == Lk.Page.find(1n+e, x, b) : U32} -> {Lk.Page.find(Nat.add(n, 1n+e), x, c) == Lk.Page.find(Nat.add(n, 1n+e), x, b) : U32}) ->
  {Lk.Page.find(Nat.add(n, 1n+e), x, c) == Lk.Page.find(Nat.add(n, 1n+e), x, b) : U32}:
  match t:
    case True{}:
      ih(h, stay((%Equal.sym(U32, s, Ord1.Page.never(), Q.eq.of(s, Ord1.Page.never(), et)) : {U32.is_le(c, _) == t : Bool}; Ord.never.le(c))))
    case False{}:
      +g = {h : {U32.is_le(c, s) == True{} : Bool}}
      +cm = Ord.le.trans(c, s, U32.shln(1, 1n+e), g, Ord.lt.le(s, U32.shln(1, 1n+e), small(et)))
      +lw = {lv : Levels(n, 1n+e)}
      Equal.trans(U32, Lk.Page.find(Nat.add(n, 1n+e), x, c), Lk.Page.find(1n+e, x, c), Lk.Page.find(Nat.add(n, 1n+e), x, b), up(n, 1n+e, x, c, lw, cm),
        Equal.trans(U32, Lk.Page.find(1n+e, x, c), Lk.Page.find(1n+e, x, b), Lk.Page.find(Nat.add(n, 1n+e), x, b), stay(g),
          Equal.sym(U32, Lk.Page.find(Nat.add(n, 1n+e), x, b), Lk.Page.find(1n+e, x, b), up(n, 1n+e, x, b, lw, Ord.le.trans(b, c, U32.shln(1, 1n+e), bc, cm)))))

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
      +s = Lk.Page.up(U32.is_le(U32.shln(2, e), b), u => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Ord1.Page.never()))
      %{{==} : {1n+Nat.add(p, e) == Nat.add(1n+p, e) : Nat}} : {Lk.Page.find(_, x, c) == Lk.Page.find(_, x, b) : U32}
      %K.add.succ(p, e) : {Lk.Page.find(_, x, c) == Lk.Page.find(_, x, b) : U32}
      next.if(U32.is_eq(s, Ord1.Page.never()), p, e, x, b, c, s, Lk.Page.next(p, x, 1n+e, b), {==}, (%{(%cmp.eq(Lk.Page.up(U32.is_le(U32.shln(2, e), b), u5 => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Ord1.Page.never())), Ord1.Page.never()) : {Lk.Page.next(1n+p, x, e, b) == Lk.Page.first(_, Lk.Page.up(U32.is_le(U32.shln(2, e), b), u5 => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Ord1.Page.never())), u5 => Lk.Page.next(p, x, 1n+e, b)) : U32}; %cmp.le(U32.shln(2, e), b) : {Lk.Page.next(1n+p, x, e, b) == Lk.Page.first(Cmp.is_eq(U32.cmp(Lk.Page.up(_, u5 => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Ord1.Page.never())), Ord1.Page.never())), Lk.Page.up(_, u5 => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Ord1.Page.never())), u5 => Lk.Page.next(p, x, 1n+e, b)) : U32}; unfold.eq(Lk.Page.next(1n+p, x, e, b), Lk.Page.first(Cmp.is_eq(U32.cmp(Lk.Page.up(Cmp.is_le(U32.cmp(U32.shln(2, e), b)), u5 => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Ord1.Page.never())), Ord1.Page.never())), Lk.Page.up(Cmp.is_le(U32.cmp(U32.shln(2, e), b)), u5 => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Ord1.Page.never())), u5 => Lk.Page.next(p, x, 1n+e, b)), e0 => %e0 : Unfold(Bool.not(False{}), _); unfold.refl(Bool.not(False{}), Lk.Page.first(Cmp.is_eq(U32.cmp(Lk.Page.up(Cmp.is_le(U32.cmp(U32.shln(2, e), b)), u5 => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Ord1.Page.never())), Ord1.Page.never())), Lk.Page.up(Cmp.is_le(U32.cmp(U32.shln(2, e), b)), u5 => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Ord1.Page.never())), u5 => Lk.Page.next(p, x, 1n+e, b))))) : {Lk.Page.next(1n+p, x, e, b) == Lk.Page.first(U32.is_eq(Lk.Page.up(U32.is_le(U32.shln(2, e), b), u6 => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Ord1.Page.never())), Ord1.Page.never()), Lk.Page.up(U32.is_le(U32.shln(2, e), b), u6 => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Ord1.Page.never())), u6 => Lk.Page.next(p, x, 1n+e, b)) : U32}} : {U32.is_le(c, _) == True{} : Bool}; h), bc, rest,
        g => By.bool(f, f3 => @h3: {U32.is_eq(Lk.Page.up(f3, u3 => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Ord1.Page.never())), Ord1.Page.never()) == False{} : Bool} -> {U32.is_lt(Lk.Page.up(f3, u3 => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Ord1.Page.never())), U32.shln(1, 1n+e)) == True{} : Bool}, h3 => K.ft({U32.is_lt(Ord1.Page.never(), U32.shln(1, 1n+e)) == True{} : Bool}, (%Q.eq.same(Ord1.Page.never()) : {_ == False{} : Bool}; h3)), h3 => (%up.is(Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Ord1.Page.never())) : {U32.is_lt(_, U32.shln(1, 1n+e)) == True{} : Bool}; or.not(U32.is_eq(Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Ord1.Page.never()), Ord1.Page.never()), U32.is_lt(Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Ord1.Page.never()), U32.shln(1, 1n+e)), (%shl.is(e) : {Bool.or(U32.is_eq(Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Ord1.Page.never()), Ord1.Page.never()), U32.is_lt(Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Ord1.Page.never()), _)) == True{} : Bool}; skip.small(64n, x, e, 0, b, Ord1.Page.never(), k)), (%Equal.sym(U32, Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Ord1.Page.never()), Lk.Page.up(False{}, u3 => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Ord1.Page.never())), up.is(Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Ord1.Page.never()))) : {U32.is_eq(_, Ord1.Page.never()) == False{} : Bool}; h3))))(g),
        g => (%Equal.sym(U32, Lk.Page.find(1n+e, x, c), Lk.Page.or(Lk.Page.ask(64n, x, U32.shln(1, e), 0, c), u4 => Lk.Page.find(e, x, c)), find.is(e, x, c)) : {_ == Lk.Page.find(1n+e, x, b) : U32}; %Equal.sym(U32, Lk.Page.find(1n+e, x, b), Lk.Page.or(Lk.Page.ask(64n, x, U32.shln(1, e), 0, b), u4 => Lk.Page.find(e, x, b)), find.is(e, x, b)) : {Lk.Page.or(Lk.Page.ask(64n, x, U32.shln(1, e), 0, c), u4 => Lk.Page.find(e, x, c)) == _ : U32}; %By.bool(f, f2 => @ef: {U32.is_le(U32.shln(2, e), b) == f2 : Bool} -> @h2: {U32.is_le(c, Lk.Page.up(f2, u2 => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Ord1.Page.never()))) == True{} : Bool} -> {Lk.Page.ask(64n, x, U32.shln(1, e), 0, c) == Lk.Page.ask(64n, x, U32.shln(1, e), 0, b) : Maybe<&2, U32>}, ef => h2 => (+m = U32.shln(1, e); +q = Lk.Hash.ask(x, m, 0); +g2 = Q.lt.le.trans(q, U32.shl(m), b, ask.lt(x, e, 0, k), (%two.shl(e) : {U32.is_le(_, b) == True{} : Bool}; ef)); full.if(U32.is_lt(q, m), U32.is_lt(q, b), U32.is_lt(q, c), q, Lk.Page.ask(63n, x, m, U32.inc(0), b), Lk.Page.ask(63n, x, m, U32.inc(0), c), g2, Q.lt.le.trans(q, b, c, g2, bc))), ef => h2 => ask.stay(64n, x, U32.shln(1, e), 0, b, Ord1.Page.never(), c, bc, (%Equal.sym(U32, Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Ord1.Page.never()), Lk.Page.up(False{}, u2 => Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Ord1.Page.never())), up.is(Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Ord1.Page.never()))) : {U32.is_le(c, _) == True{} : Bool}; h2)))({==})(g) : {Lk.Page.or(Lk.Page.ask(64n, x, U32.shln(1, e), 0, c), u4 => Lk.Page.find(e, x, c)) == Lk.Page.or(_, u4 => Lk.Page.find(e, x, b)) : U32}; %base : {Lk.Page.or(Lk.Page.ask(64n, x, U32.shln(1, e), 0, c), u4 => Lk.Page.find(e, x, c)) == Lk.Page.or(Lk.Page.ask(64n, x, U32.shln(1, e), 0, c), u4 => _) : U32}; {==}),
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
     next(n, x, 0n, U32.inc(a), c, Ord.le.trans(U32.inc(a), b, c, ib, bc), not.lt(Lk.Hash.next(n, x, U32.inc(a)), c, g), {\{Tuple: a2 => _ => a2; \{}} : @h2: Deep(n) -> Levels(n, 0n)}(dp), {==})),
    Equal.sym(U32, a, Lk.Page.find(n, x, U32.inc(a)), grow(n, x, U32.inc(a), b, ib, T.inc.not(a, b, ab))))

# FACT: when there are c pages, which are not more, a hash stays, if its page is there
def page.back(+n: Nat, +x: U32, +b: U32, +c: U32, +cb: {U32.is_le(c, b) == True{} : Bool}, g: {U32.is_le(c, Lk.Page.find(n, x, b)) == False{} : Bool}) -> {Lk.Page.find(n, x, b) == Lk.Page.find(n, x, c) : U32}:
  grow(n, x, c, b, cb, g)

def ask.small(n: Nat, +x: U32, +e: Nat, +i: U32, +b: U32, +lv: Mask(e)) -> Under(U32.shl(U32.shln(1, e)), Lk.Page.ask(n, x, U32.shln(1, e), i, b)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      +m = U32.shln(1, e)
      +q = Lk.Hash.ask(x, m, i)
      By.bool(U32.is_lt(q, m), l => Under(U32.shl(m), Lk.Page.ask.if(l, U32.is_lt(q, b), q, u => Lk.Page.ask(p, x, m, U32.inc(i), b))), By.bool(U32.is_lt(q, b), tb => Under(U32.shl(m), Lk.Page.ask.if(True{}, tb, q, u => Lk.Page.ask(p, x, m, U32.inc(i), b))), Unit{}, Unit{}), By.bool(U32.is_lt(q, b), tb => Under(U32.shl(m), Lk.Page.ask.if(False{}, tb, q, u => Lk.Page.ask(p, x, m, U32.inc(i), b))), ask.lt(x, e, i, lv), ask.small(p, x, e, U32.inc(i), b, lv)))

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
  find.small(n, x, b, {\{Tuple: _ => \{Tuple: a => _ => a; \{}}; \{}} : @h2: Deep(n) -> Below(n)}(dp))
