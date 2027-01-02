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
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/bools.bend as Bo
import ./flat.bend as Sflat

# Comparisons
# -----------

# not a < b: b <= a

def ask.of2(x: U32, e: Nat, b: U32) -> Maybe<&2, U32>:
  Lk.Page.ask(64n, x, U32.shln(1, e), 0, b)

def and.word(n: Nat, a: Word(n), b: Word(n)) -> K.Yes(Cmp.is_le(Word.cmp(n, Word.and(n, a, b), b))):
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +t} WCon{+y, +u}:
      Ord.fin.le(Word.cmp(p, Word.and(p, t, u), u), Bool.and(x, y), y, and.word(p, t, u), {\{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> K.Yes(Cmp.is_le(Bool.cmp(Bool.and(a2, b2), b2)))}(x, y))

# Levels
# ------

# the level e has fewer than 2^32 pages, and not more than the next one begins with
def Mask(+e: Nat) -> Data:
  K.Yes(U32.is_lt(U32.sub(U32.shl(U32.shln(1, e)), 1), U32.shl(U32.shln(1, e))))

def Level(+e: Nat) -> Data:
  K.P2(Mask(e), K.Yes(U32.is_le(U32.shln(1, e), U32.shln(1, 1n+e))))

# the n levels from e on
def Levels(n: Nat, +e: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      K.P2(Level(e), Levels(p, 1n+e))

def ask.lt(+x: U32, +e: Nat, +i: U32, h: Mask(e)) -> K.Yes(U32.is_lt(Lk.Hash.ask(x, U32.shln(1, e), i), U32.shl(U32.shln(1, e)))):
  +m = U32.shln(1, e)
  Q.le.lt.trans(Lk.Hash.ask(x, m, i), U32.sub(U32.shl(m), 1), U32.shl(m), {\{U32: x2 => \{U32: y => and.word(32n, x2, y); \{}}; \{}} : @a2: U32 -> @b2: U32 -> K.Yes(U32.is_le(U32.and(a2, b2), b2))}(Lk.Hash.mix(U32.add(x, U32.add(U32.mul(m, 2654435769), U32.mul(i, 2246822519)))), U32.sub(U32.shl(m), 1)), h)

# More pages
# ----------

# q, or p when q is none of the pages from b on
def New(b: U32, p: Maybe<&2, U32>, q: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match q:
    case Some{+j}:
      Bool.pick(Maybe<&2, U32>, U32.is_le(b, j), q, p)
    case None{}:
      p

def ask.grow(n: Nat, +x: U32, +m: U32, +i: U32, +b: U32, +c: U32, +bc: K.Yes(U32.is_le(b, c))) -> {Lk.Page.ask(n, x, m, i, c) == New(b, Lk.Page.ask(n, x, m, i, b), Lk.Page.ask(n, x, m, i, c)) : Maybe<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      -t1 = Lk.Page.ask(p, x, m, U32.inc(i), c)
      +q = Lk.Hash.ask(x, m, i)
      {\{True: _ => _ => eb2 => ec2 => {==}; \{False: \{True: \{True: eb2 => ec2 => By.bool(U32.is_le(b, q), b2 => {Some{q} == Bool.pick(Maybe<&2, U32>, b2, Some{q}, Some{q}) : Maybe<&2, U32>}, {==}, {==}); \{False: eb2 => ec2 => K.ft({t1 == New(b, Some{q}, t1) : Maybe<&2, U32>}, (%Q.lt.le.trans(q, b, c, eb2, bc) : K.No(_); ec2)); \{}}}; \{False: \{True: eb2 => ec2 => (%Equal.sym(Bool, U32.is_le(b, q), True{}, Sflat.not.lt(q, b, eb2)) : {Some{q} == Bool.pick(Maybe<&2, U32>, _, Some{q}, Lk.Page.ask(p, x, m, U32.inc(i), b)) : Maybe<&2, U32>}; {==}); \{False: eb2 => ec2 => ask.grow(p, x, m, U32.inc(i), b, c, bc); \{}}}; \{}}}; \{}}} : @l2: Bool -> @tb2: Bool -> @tc2: Bool -> @eb2: {U32.is_lt(q, b) == tb2 : Bool} -> @ec2: {U32.is_lt(q, c) == tc2 : Bool} -> {Lk.Page.ask.if(l2, tc2, q, u => t1) == New(b, Lk.Page.ask.if(l2, tb2, q, u => Lk.Page.ask(p, x, m, U32.inc(i), b)), Lk.Page.ask.if(l2, tc2, q, u => t1)) : Maybe<&2, U32>}}(U32.is_lt(q, m), U32.is_lt(q, b), U32.is_lt(q, c), {==}, {==})

def ask.low(n: Nat, +x: U32, +m: U32, +i: U32, +b: U32, +bm: K.Yes(U32.is_le(b, m))) -> {Lk.Page.ask(n, x, m, i, b) == None{} : Maybe<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      -t1 = Lk.Page.ask(p, x, m, U32.inc(i), b)
      +q = Lk.Hash.ask(x, m, i)
      By.bool.of(U32.is_lt(q, m), l => {Lk.Page.ask.if(l, U32.is_lt(q, b), q, u => t1) == None{} : Maybe<&2, U32>}, el => By.bool.of(U32.is_lt(q, b), tb => {Lk.Page.ask.if(True{}, tb, q, u => t1) == None{} : Maybe<&2, U32>}, eb => {==}, eb => {==}), el => By.bool.of(U32.is_lt(q, b), tb => {Lk.Page.ask.if(False{}, tb, q, u => t1) == None{} : Maybe<&2, U32>}, eb => K.ft({Some{q} == None{} : Maybe<&2, U32>}, (%Q.lt.le.trans(q, b, m, eb, bm) : K.No(_); el)), eb => ask.low(p, x, m, U32.inc(i), b, bm)))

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
def find.is(+e: Nat, +x: U32, +b: U32) -> {Lk.Page.find(1n+e, x, b) == Lk.Page.or(ask.of2(x, e, b), u => Lk.Page.find(e, x, b)) : U32}:
  +t3 = Lk.Page.find(1n+e, x, b)
  +t2 = Lk.Page.find(e, x, b)
  +t1 = ask.of2(x, e, b)
  %By.bool(U32.is_le(b, U32.shln(1, e)), t => @h2: (K.Yes(t) -> {t1 == None{} : Maybe<&2, U32>}) -> {Lk.Page.level(t, u2 => t1) == t1 : Maybe<&2, U32>}, h2 => Equal.sym(Maybe<&2, U32>, t1, None{}, h2({==})), h2 => {==})(h => ask.low(64n, x, U32.shln(1, e), 0, b, h)) : {t3 == Lk.Page.or(_, u => t2) : U32}
  %cmp.le(b, U32.shln(1, e)) : {t3 == Lk.Page.or(Lk.Page.level(_, u3 => t1), u3 => t2) : U32}
  unfold.eq(t3, Lk.Page.or(Lk.Page.level(Cmp.is_le(U32.cmp(b, U32.shln(1, e))), u3 => t1), u3 => t2), e0 => %e0 : Unfold(Bool.not(False{}), _); unfold.refl(Bool.not(False{}), Lk.Page.or(Lk.Page.level(Cmp.is_le(U32.cmp(b, U32.shln(1, e))), u3 => t1), u3 => t2)))

# FACT: when there are more pages, a hash that is not at a new one is where it was
def grow(d: Nat, +x: U32, +b: U32, +c: U32, +bc: K.Yes(U32.is_le(b, c)), h: K.No(U32.is_le(b, Lk.Page.find(d, x, c)))) -> {Lk.Page.find(d, x, c) == Lk.Page.find(d, x, b) : U32}:
  match d:
    case 0n:
      {==}
    case 1n++e:
      -t3 = Lk.Page.find(e, x, b)
      -t2 = Lk.Page.find(e, x, c)
      +m = U32.shln(1, e)
      +t4 = Lk.Page.ask(64n, x, m, 0, c)
      -t1 = Lk.Page.ask(64n, x, m, 0, b)
      %Equal.sym(U32, Lk.Page.find(1n+e, x, c), Lk.Page.or(t4, u => t2), find.is(e, x, c)) : {_ == Lk.Page.find(1n+e, x, b) : U32}
      %Equal.sym(U32, Lk.Page.find(1n+e, x, b), Lk.Page.or(t1, u => t3), find.is(e, x, b)) : {Lk.Page.or(t4, u => t2) == _ : U32}
      By.maybe(U32, t4, pc => @near: {pc == New(b, t1, pc) : Maybe<&2, U32>} -> @h2: {U32.is_le(b, Lk.Page.or(pc, u2 => t2)) == False{} : Bool} -> {Lk.Page.or(pc, u2 => t2) == Lk.Page.or(t1, u2 => t3) : U32}, near => h2 => (%near : {t2 == Lk.Page.or(_, u2 => t3) : U32}; grow(e, x, b, c, bc, h2)), +j => near => h2 => (%{(%h2 : {Some{j} == Bool.pick(Maybe<&2, U32>, _, Some{j}, t1) : Maybe<&2, U32>}; near) : {Some{j} == t1 : Maybe<&2, U32>}} : {j == Lk.Page.or(_, u2 => t3) : U32}; {==}))(ask.grow(64n, x, m, 0, b, c, bc))((%find.is(e, x, c) : K.No(U32.is_le(b, _)); h))

# A page is there
# ---------------

def Under(b: U32, q: Maybe<&2, U32>) -> Data:
  match q:
    case Some{j}:
      K.Yes(U32.is_lt(j, b))
    case None{}:
      Unit

def ask.under(n: Nat, +x: U32, +m: U32, +i: U32, +b: U32) -> Under(b, Lk.Page.ask(n, x, m, i, b)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      +q = Lk.Hash.ask(x, m, i)
      {\{True: _ => eb2 => Unit{}; \{False: \{True: eb2 => eb2; \{False: eb2 => ask.under(p, x, m, U32.inc(i), b); \{}}}; \{}}} : @l2: Bool -> @tb2: Bool -> @eb2: {U32.is_lt(q, b) == tb2 : Bool} -> Under(b, Lk.Page.ask.if(l2, tb2, q, u => Lk.Page.ask(p, x, m, U32.inc(i), b)))}(U32.is_lt(q, m), U32.is_lt(q, b), {==})

def or.under(q: Maybe<&2, U32>, -b: U32, -f: U32, h: Under(b, q), g: K.Yes(U32.is_lt(f, b))) -> K.Yes(U32.is_lt(Lk.Page.or(q, u => f), b)):
  match q:
    case Some{_}:
      h
    case None{}:
      g

# FACT: the page is one of those that are there
def there(d: Nat, +x: U32, +b: U32, +h: K.Yes(U32.is_lt(0, b))) -> K.Yes(U32.is_lt(Lk.Page.find(d, x, b), b)):
  match d:
    case 0n:
      h
    case 1n++e:
      %Equal.sym(U32, Lk.Page.find(1n+e, x, b), Lk.Page.or(ask.of2(x, e, b), u => Lk.Page.find(e, x, b)), find.is(e, x, b)) : K.Yes(U32.is_lt(_, b))
      or.under(ask.of2(x, e, b), b, Lk.Page.find(e, x, b), ask.under(64n, x, U32.shln(1, e), 0, b), there(e, x, b, h))

# The next page
# -------------

# below the smaller of two
def min.le(+x: U32, +y: U32, +c: U32, h: K.Yes(U32.is_le(c, U32.min(x, y)))) -> K.P2(K.Yes(U32.is_le(c, x)), K.Yes(U32.is_le(c, y))):
  By.bool.of(U32.is_lt(x, y), b => @+h2: K.Yes(U32.is_le(c, Bool.pick(U32, b, x, y))) -> K.P2(K.Yes(U32.is_le(c, x)), K.Yes(U32.is_le(c, y))), eb => +h2 => (h2, Ord.le.trans(c, x, y, h2, Ord.lt.le(x, y, eb))), eb => +h2 => (Ord.le.trans(c, y, x, h2, Sflat.not.lt(x, y, eb)), h2))((%Ord.min.is(x, y) : K.Yes(U32.is_le(c, _)); h))

def skip.le(n: Nat, +x: U32, +m: U32, +i: U32, +b: U32, +s: U32, +c: U32, h: K.Yes(U32.is_le(c, Lk.Page.skip(n, x, m, i, b, s)))) -> K.Yes(U32.is_le(c, s)):
  match n:
    case 0n:
      h
    case 1n+p:
      +q = Lk.Hash.ask(x, m, i)
      By.bool(Bool.or(U32.is_lt(q, m), U32.is_lt(q, b)), b2 => @h2: {U32.is_le(c, Sd.U32.or_else(b2, s, u => Lk.Page.skip(p, x, m, U32.inc(i), b, U32.min(s, q)))) == True{} : Bool} -> K.Yes(U32.is_le(c, s)), h2 => h2, h2 => K.p2.fst(K.Yes(U32.is_le(c, s)), K.Yes(U32.is_le(c, q)), min.le(s, q, c, skip.le(p, x, m, U32.inc(i), b, U32.min(s, q), c, h2))))(h)

# up to the first page that takes it away, a level says the same
def ask.stay(n: Nat, +x: U32, +m: U32, +i: U32, +b: U32, +s: U32, +c: U32, +bc: K.Yes(U32.is_le(b, c)), h: K.Yes(U32.is_le(c, Lk.Page.skip(n, x, m, i, b, s)))) -> {Lk.Page.ask(n, x, m, i, c) == Lk.Page.ask(n, x, m, i, b) : Maybe<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      +q = Lk.Hash.ask(x, m, i)
      {\{True: _ => _ => eb2 => ec2 => h2 => {==}; \{False: \{True: \{True: eb2 => ec2 => h2 => {==}; \{False: eb2 => ec2 => h2 => K.ft({Lk.Page.ask(p, x, m, U32.inc(i), c) == Some{q} : Maybe<&2, U32>}, (%Q.lt.le.trans(q, b, c, eb2, bc) : K.No(_); ec2)); \{}}}; \{False: \{True: eb2 => ec2 => h2 => K.ft({Some{q} == Lk.Page.ask(p, x, m, U32.inc(i), b) : Maybe<&2, U32>}, (%Q.le.not(c, q, K.p2.snd(K.Yes(U32.is_le(c, s)), K.Yes(U32.is_le(c, q)), min.le(s, q, c, skip.le(p, x, m, U32.inc(i), b, U32.min(s, q), c, h2)))) : {True{} == _ : Bool}; Equal.sym(Bool, U32.is_lt(q, c), True{}, ec2))); \{False: eb2 => ec2 => h2 => ask.stay(p, x, m, U32.inc(i), b, U32.min(s, q), c, bc, h2); \{}}}; \{}}}; \{}}} : @l2: Bool -> @tb2: Bool -> @tc2: Bool -> @eb2: {U32.is_lt(q, b) == tb2 : Bool} -> @ec2: {U32.is_lt(q, c) == tc2 : Bool} -> @h2: {U32.is_le(c, Sd.U32.or_else(Bool.or(l2, tb2), s, u => Lk.Page.skip(p, x, m, U32.inc(i), b, U32.min(s, q)))) == True{} : Bool} -> {Lk.Page.ask.if(l2, tc2, q, u => Lk.Page.ask(p, x, m, U32.inc(i), c)) == Lk.Page.ask.if(l2, tb2, q, u => Lk.Page.ask(p, x, m, U32.inc(i), b)) : Maybe<&2, U32>}}(U32.is_lt(q, m), U32.is_lt(q, b), U32.is_lt(q, c), {==}, {==}, h)

# Past a level
# ------------

def two.shl(e: Nat) -> {U32.shln(2, e) == U32.shl(U32.shln(1, e)) : U32}:
  match e:
    case 0n:
      {==}
    case 1n++p:
      %two.shl(p) : {U32.shl(U32.shln(2, p)) == U32.shl(_) : U32}
      {==}

def small.min(b: Bool, +r: U32, +s: U32, +q: U32, +m: U32, h: K.Yes(Bool.or(U32.is_eq(r, Bool.pick(U32, b, s, q)), U32.is_lt(r, m))), g: K.Yes(U32.is_lt(q, m))) -> K.Yes(Bool.or(U32.is_eq(r, s), U32.is_lt(r, m))):
  match b:
    case True{}:
      h
    case False{}:
      By.bool.of(U32.is_eq(r, q), b2 => @h2: K.Yes(Bool.or(b2, U32.is_lt(r, m))) -> K.Yes(Bool.or(U32.is_eq(r, s), U32.is_lt(r, m))), eb => h2 => (%Equal.sym(U32, r, q, Q.eq.of(r, q, eb)) : K.Yes(Bool.or(U32.is_eq(_, s), U32.is_lt(_, m))); %Equal.sym(Bool, U32.is_lt(q, m), True{}, g) : K.Yes(Bool.or(U32.is_eq(q, s), _)); K.or.t(U32.is_eq(q, s))), eb => h2 => (%Equal.sym(Bool, U32.is_lt(r, m), True{}, h2) : K.Yes(Bool.or(U32.is_eq(r, s), _)); K.or.t(U32.is_eq(r, s))))(h)

# what a level says is one of its pages
def skip.small(n: Nat, +x: U32, +e: Nat, +i: U32, +b: U32, +s: U32, +lv: Mask(e)) ->
  K.Yes(Bool.or(U32.is_eq(Lk.Page.skip(n, x, U32.shln(1, e), i, b, s), s), U32.is_lt(Lk.Page.skip(n, x, U32.shln(1, e), i, b, s), U32.shl(U32.shln(1, e))))):
  match n:
    case 0n:
      %Equal.sym(Bool, U32.is_eq(s, s), True{}, Q.eq.same(s)) : K.Yes(Bool.or(_, U32.is_lt(s, U32.shl(U32.shln(1, e)))))
      {==}
    case 1n++p:
      +m = U32.shln(1, e)
      +q = Lk.Hash.ask(x, m, i)
      +t1 = Lk.Page.skip(p, x, m, U32.inc(i), b, U32.min(s, q))
      By.bool(Bool.or(U32.is_lt(q, m), U32.is_lt(q, b)), b2 => {Bool.or(U32.is_eq(Sd.U32.or_else(b2, s, u => t1), s), U32.is_lt(Sd.U32.or_else(b2, s, u => t1), U32.shl(m))) == True{} : Bool}, (%Equal.sym(Bool, U32.is_eq(s, s), True{}, Q.eq.same(s)) : K.Yes(Bool.or(_, U32.is_lt(s, U32.shl(m)))); {==}), small.min(U32.is_lt(s, q), t1, s, q, U32.shl(m), (%Ord.min.is(s, q) : K.Yes(Bool.or(U32.is_eq(t1, _), U32.is_lt(t1, U32.shl(m)))); skip.small(p, x, e, U32.inc(i), b, U32.min(s, q), lv)), ask.lt(x, e, i, lv)))

def full.if(l: Bool, tb: Bool, tc: Bool, -q: U32, -rb: Maybe<&2, U32>, -rc: Maybe<&2, U32>, eb: K.Yes(tb), ec: K.Yes(tc)) -> {Lk.Page.ask.if(l, tc, q, u => rc) == Lk.Page.ask.if(l, tb, q, u => rb) : Maybe<&2, U32>}:
  match l tb tc:
    case True{} _ _:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      K.ff({rc == Some{q} : Maybe<&2, U32>}, ec)
    case False{} False{} _:
      K.ff({Lk.Page.ask.if(l, tc, q, u => rc) == rb : Maybe<&2, U32>}, eb)

def shl.is(+e: Nat) -> {U32.shl(U32.shln(1, e)) == U32.shln(1, 1n+e) : U32}:
  {==}

# the levels without pages say nothing
def up(n: Nat, +e: Nat, +x: U32, +c: U32, lv: Levels(n, e), +h: K.Yes(U32.is_le(c, U32.shln(1, e)))) -> {Lk.Page.find(Nat.add(n, e), x, c) == Lk.Page.find(e, x, c) : U32}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      (l, rest) = lv
      (_, w) = l
      -t1 = Lk.Page.find(e, x, c)
      %{{==} : {1n+Nat.add(p, e) == Nat.add(1n+p, e) : Nat}} : {Lk.Page.find(_, x, c) == t1 : U32}
      %K.add.succ(p, e) : {Lk.Page.find(_, x, c) == t1 : U32}
      %Equal.trans(U32, Lk.Page.find(1n+e, x, c), Lk.Page.or(ask.of2(x, e, c), u => t1), t1,
          find.is(e, x, c), (%Equal.sym(Maybe<&2, U32>, ask.of2(x, e, c), None{}, ask.low(64n, x, U32.shln(1, e), 0, c, h)) : {Lk.Page.or(_, u2 => t1) == t1 : U32}; {==})) : {Lk.Page.find(Nat.add(p, 1n+e), x, c) == _ : U32}
      up(p, 1n+e, x, c, rest, Ord.le.trans(c, U32.shln(1, e), U32.shln(1, 1n+e), h, w))

def next.if(t: Bool, +n: Nat, +e: Nat, +x: U32, +b: U32, +c: U32, +s: U32, -r: U32, et: {U32.is_eq(s, Ord1.Page.never()) == t : Bool}, h: K.Yes(U32.is_le(c, Lk.Page.first(t, s, u => r))), +bc: K.Yes(U32.is_le(b, c)), lv: Levels(n, 1n+e),
  small: K.No(U32.is_eq(s, Ord1.Page.never())) -> K.Yes(U32.is_lt(s, U32.shln(1, 1n+e))),
  stay: K.Yes(U32.is_le(c, s)) -> {Lk.Page.find(1n+e, x, c) == Lk.Page.find(1n+e, x, b) : U32},
  ih: K.Yes(U32.is_le(c, r)) -> {Lk.Page.find(1n+e, x, c) == Lk.Page.find(1n+e, x, b) : U32} -> {Lk.Page.find(Nat.add(n, 1n+e), x, c) == Lk.Page.find(Nat.add(n, 1n+e), x, b) : U32}) ->
  {Lk.Page.find(Nat.add(n, 1n+e), x, c) == Lk.Page.find(Nat.add(n, 1n+e), x, b) : U32}:
  match t:
    case True{}:
      ih(h, stay((%Equal.sym(U32, s, Ord1.Page.never(), Q.eq.of(s, Ord1.Page.never(), et)) : {U32.is_le(c, _) == t : Bool}; Ord.never.le(c))))
    case False{}:
      +g = {h : K.Yes(U32.is_le(c, s))}
      +cm = Ord.le.trans(c, s, U32.shln(1, 1n+e), g, Ord.lt.le(s, U32.shln(1, 1n+e), small(et)))
      +lw = {lv : Levels(n, 1n+e)}
      %Equal.sym(U32, Lk.Page.find(Nat.add(n, 1n+e), x, b), Lk.Page.find(1n+e, x, b), up(n, 1n+e, x, b, lw, Ord.le.trans(b, c, U32.shln(1, 1n+e), bc, cm))) : {Lk.Page.find(Nat.add(n, 1n+e), x, c) == _ : U32}
      %stay(g) : {Lk.Page.find(Nat.add(n, 1n+e), x, c) == _ : U32}
      up(n, 1n+e, x, c, lw, cm)

# FACT: a hash stays at its page as long as there are not more pages than Page.next says
def next(n: Nat, +x: U32, +e: Nat, +b: U32, +c: U32, +bc: K.Yes(U32.is_le(b, c)), h: K.Yes(U32.is_le(c, Lk.Page.next(n, x, e, b))), lv: Levels(n, e), +base: {Lk.Page.find(e, x, c) == Lk.Page.find(e, x, b) : U32}) ->
  {Lk.Page.find(Nat.add(n, e), x, c) == Lk.Page.find(Nat.add(n, e), x, b) : U32}:
  match n:
    case 0n:
      base
    case 1n++p:
      (l, +rest) = lv
      (+k, _) = l
      -t7 = U32.shln(1, 1n+e)
      +t5 = Lk.Page.next(1n+p, x, e, b)
      +t4 = Lk.Page.next(p, x, 1n+e, b)
      -t3 = Lk.Page.or(ask.of2(x, e, c), u4 => Lk.Page.find(e, x, c))
      +t2 = Ord1.Page.never()
      +t1 = Lk.Page.skip(64n, x, U32.shln(1, e), 0, b, Ord1.Page.never())
      -t6 = Lk.Page.up(U32.is_le(U32.shln(2, e), b), u6 => t1)
      +f = U32.is_le(U32.shln(2, e), b)
      +s = Lk.Page.up(U32.is_le(U32.shln(2, e), b), u => t1)
      %{{==} : {1n+Nat.add(p, e) == Nat.add(1n+p, e) : Nat}} : {Lk.Page.find(_, x, c) == Lk.Page.find(_, x, b) : U32}
      %K.add.succ(p, e) : {Lk.Page.find(_, x, c) == Lk.Page.find(_, x, b) : U32}
      next.if(U32.is_eq(s, t2), p, e, x, b, c, s, t4, {==}, (%{(%cmp.eq(Lk.Page.up(U32.is_le(U32.shln(2, e), b), u5 => t1), t2) : {t5 == Lk.Page.first(_, Lk.Page.up(U32.is_le(U32.shln(2, e), b), u5 => t1), u5 => t4) : U32}; %cmp.le(U32.shln(2, e), b) : {t5 == Lk.Page.first(Cmp.is_eq(U32.cmp(Lk.Page.up(_, u5 => t1), t2)), Lk.Page.up(_, u5 => t1), u5 => t4) : U32}; unfold.eq(t5, Lk.Page.first(Cmp.is_eq(U32.cmp(Lk.Page.up(Cmp.is_le(U32.cmp(U32.shln(2, e), b)), u5 => t1), t2)), Lk.Page.up(Cmp.is_le(U32.cmp(U32.shln(2, e), b)), u5 => t1), u5 => t4), e0 => %e0 : Unfold(Bool.not(False{}), _); unfold.refl(Bool.not(False{}), Lk.Page.first(Cmp.is_eq(U32.cmp(Lk.Page.up(Cmp.is_le(U32.cmp(U32.shln(2, e), b)), u5 => t1), t2)), Lk.Page.up(Cmp.is_le(U32.cmp(U32.shln(2, e), b)), u5 => t1), u5 => t4)))) : {t5 == Lk.Page.first(U32.is_eq(t6, t2), t6, u6 => t4) : U32}} : K.Yes(U32.is_le(c, _)); h), bc, rest,
        g => By.bool(f, f3 => @h3: {U32.is_eq(Lk.Page.up(f3, u3 => t1), t2) == False{} : Bool} -> {U32.is_lt(Lk.Page.up(f3, u3 => t1), t7) == True{} : Bool}, h3 => K.ft(K.Yes(U32.is_lt(t2, t7)), (%Q.eq.same(t2) : K.No(_); h3)), h3 => (%Equal.sym(U32, t1, t1, {==}) : K.Yes(U32.is_lt(_, t7)); Bo.or.not(U32.is_eq(t1, t2), U32.is_lt(t1, t7), (%shl.is(e) : K.Yes(Bool.or(U32.is_eq(t1, t2), U32.is_lt(t1, _))); skip.small(64n, x, e, 0, b, t2, k)), (%Equal.sym(U32, t1, Lk.Page.up(False{}, u3 => t1), Equal.sym(U32, t1, t1, {==})) : K.No(U32.is_eq(_, t2)); h3))))(g),
        g => (%Equal.sym(U32, Lk.Page.find(1n+e, x, c), t3, find.is(e, x, c)) : {_ == Lk.Page.find(1n+e, x, b) : U32}; %Equal.sym(U32, Lk.Page.find(1n+e, x, b), Lk.Page.or(ask.of2(x, e, b), u4 => Lk.Page.find(e, x, b)), find.is(e, x, b)) : {t3 == _ : U32}; %By.bool(f, f2 => @ef: {U32.is_le(U32.shln(2, e), b) == f2 : Bool} -> @h2: {U32.is_le(c, Lk.Page.up(f2, u2 => t1)) == True{} : Bool} -> {ask.of2(x, e, c) == ask.of2(x, e, b) : Maybe<&2, U32>}, ef => h2 => (+m = U32.shln(1, e); +q = Lk.Hash.ask(x, m, 0); +g2 = Q.lt.le.trans(q, U32.shl(m), b, ask.lt(x, e, 0, k), (%two.shl(e) : K.Yes(U32.is_le(_, b)); ef)); full.if(U32.is_lt(q, m), U32.is_lt(q, b), U32.is_lt(q, c), q, Lk.Page.ask(63n, x, m, U32.inc(0), b), Lk.Page.ask(63n, x, m, U32.inc(0), c), g2, Q.lt.le.trans(q, b, c, g2, bc))), ef => h2 => ask.stay(64n, x, U32.shln(1, e), 0, b, t2, c, bc, (%Equal.sym(U32, t1, Lk.Page.up(False{}, u2 => t1), Equal.sym(U32, t1, t1, {==})) : K.Yes(U32.is_le(c, _)); h2)))({==})(g) : {t3 == Lk.Page.or(_, u4 => Lk.Page.find(e, x, b)) : U32}; %base : {t3 == Lk.Page.or(ask.of2(x, e, c), u4 => _) : U32}; {==}),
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
  K.P2(Levels(deep, 0n), K.P2(Below(deep), K.Yes(Nat.is_le(1n+deep, 32n))))

# FACT: that of all programs is
def deep() -> Deep(Lk.Pages.depth()):
  ((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))))))))))))),
   ((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))))))))))))), {==}))

def deep.few(+n: Nat, h: Deep(n)) -> K.Yes(Nat.is_le(1n+n, 32n)):
  (_, b) = h
  (_, a) = b
  a

# FACT: when there are c pages, which are not more, a hash stays, if its page is there

def ask.small(n: Nat, +x: U32, +e: Nat, +i: U32, +b: U32, +lv: Mask(e)) -> Under(U32.shl(U32.shln(1, e)), Lk.Page.ask(n, x, U32.shln(1, e), i, b)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      +m = U32.shln(1, e)
      -t1 = Lk.Page.ask(p, x, m, U32.inc(i), b)
      +q = Lk.Hash.ask(x, m, i)
      By.bool(U32.is_lt(q, m), l => Under(U32.shl(m), Lk.Page.ask.if(l, U32.is_lt(q, b), q, u => t1)), By.bool(U32.is_lt(q, b), tb => Under(U32.shl(m), Lk.Page.ask.if(True{}, tb, q, u => t1)), Unit{}, Unit{}), By.bool(U32.is_lt(q, b), tb => Under(U32.shl(m), Lk.Page.ask.if(False{}, tb, q, u => t1)), ask.lt(x, e, i, lv), ask.small(p, x, e, U32.inc(i), b, lv)))

def find.small(d: Nat, +x: U32, +b: U32, h: Below(d)) -> K.Yes(U32.is_lt(Lk.Page.find(d, x, b), U32.shln(1, d))):
  match d:
    case 0n:
      {==}
    case 1n++e:
      (l, rest) = h
      (k, w) = l
      %Equal.sym(U32, Lk.Page.find(1n+e, x, b), Lk.Page.or(ask.of2(x, e, b), u => Lk.Page.find(e, x, b)), find.is(e, x, b)) : K.Yes(U32.is_lt(_, U32.shln(1, 1n+e)))
      or.under(ask.of2(x, e, b), U32.shln(1, 1n+e), Lk.Page.find(e, x, b), (%shl.is(e) : Under(_, ask.of2(x, e, b)); ask.small(64n, x, e, 0, b, k)),
        Q.lt.le.trans(Lk.Page.find(e, x, b), U32.shln(1, e), U32.shln(1, 1n+e), find.small(e, x, b, rest), w))

# FACT: a page is one of 2^n
def page.small(+n: Nat, +x: U32, +b: U32, +dp: Deep(n)) -> K.Yes(Nat.is_lt(U32.to_nat(Lk.Page.find(n, x, b)), R.Two(n))):
  %R.half.two(n, deep.few(n, dp)) : K.Yes(Nat.is_lt(U32.to_nat(Lk.Page.find(n, x, b)), _))
  %T.lt.to(Lk.Page.find(n, x, b), U32.shln(1, n)) : K.Yes(_)
  find.small(n, x, b, {\{Tuple: _ => \{Tuple: a => _ => a; \{}}; \{}} : @h2: Deep(n) -> Below(n)}(dp))
