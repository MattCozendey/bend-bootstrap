# Facts about the order of numbers of 32 bits
# ===========================================

import Base
import ./kit.bend as K
import ./numop.bend as Q
import ./word.bend as W
import ../order.bend as Ord
import ./split.bend as By

def lt.le(+a: U32, +b: U32, h: K.Yes(U32.is_lt(a, b))) -> K.Yes(U32.is_le(a, b)):
  By.cmp(U32.cmp(a, b), c => @h2: K.Yes(Cmp.is_lt(c)) -> K.Yes(Cmp.is_le(c)), h2 => {==}, h2 => K.ff(K.Yes(Cmp.is_le(EQ{})), h2), h2 => h2)(h)

def u32.eq(a: U32, b: U32, h: {U32.cmp(a, b) == EQ{} : Cmp}) -> {a == b : U32}:
  match a b:
    case U32{+x} U32{+y}:
      %W.eq.word(32n, x, y, h) : {U32{x} == U32{_} : U32}
      {==}

def le.trans(+a: U32, +b: U32, +c: U32, h: K.Yes(U32.is_le(a, b)), +g: K.Yes(U32.is_le(b, c))) -> K.Yes(U32.is_le(a, c)):
  By.cmp.of(U32.cmp(a, b), d => @h2: K.Yes(Cmp.is_le(d)) -> K.Yes(U32.is_le(a, c)), e => h2 => lt.le(a, c, Q.lt.le.trans(a, b, c, (%Equal.sym(Cmp, U32.cmp(a, b), LT{}, e) : K.Yes(Cmp.is_lt(_)); {==}), g)), e => h2 => (%Equal.sym(U32, a, b, u32.eq(a, b, e)) : K.Yes(U32.is_le(_, c)); g), e => h2 => K.ff(K.Yes(U32.is_le(a, c)), h2))(h)

# Bits
# ----

def fin.le(c: Cmp, a: Bool, b: Bool, h: K.Yes(Cmp.is_le(c)), g: K.Yes(Cmp.is_le(Bool.cmp(a, b)))) -> K.Yes(Cmp.is_le(Word.cmp.fin(a, b, c))):
  match c a b:
    case LT{} _ _:
      {==}
    case EQ{} _ True{}:
      {==}
    case EQ{} True{} False{}:
      g
    case EQ{} False{} False{}:
      {==}
    case GT{} _ _:
      K.ff(K.Yes(Cmp.is_le(Word.cmp.fin(a, b, c))), h)

def Ones(n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n++p:
      WCon{True{}, Ones(p)}

def ones.word(n: Nat, a: Word(n)) -> K.Yes(Cmp.is_le(Word.cmp(n, a, Ones(n)))):
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+x, +t}:
      fin.le(Word.cmp(p, t, Ones(p)), x, True{}, ones.word(p, t), By.bool(x, a2 => K.Yes(Cmp.is_le(Bool.cmp(a2, True{}))), {==}, {==}))

def never.le(a: U32) -> K.Yes(U32.is_le(a, Ord.Page.never())):
  match a:
    case U32{x}:
      ones.word(32n, x)

# The size that stops
# -------------------

def min.is(a: U32, b: U32) -> {U32.min(a, b) == Bool.pick(U32, U32.is_lt(a, b), a, b) : U32}:
  match a b:
    case U32{_} U32{_}:
      {==}

def min.lt(+a: U32, +b: U32, h: K.Yes(U32.is_lt(a, b))) -> {U32.min(a, b) == a : U32}:
  %Equal.sym(U32, U32.min(a, b), Bool.pick(U32, U32.is_lt(a, b), a, b), min.is(a, b)) : {_ == a : U32}
  %Equal.sym(Bool, U32.is_lt(a, b), True{}, h) : {Bool.pick(U32, _, a, b) == a : U32}
  {==}

def min.no(+a: U32, +b: U32, h: K.No(U32.is_lt(a, b))) -> {U32.min(a, b) == b : U32}:
  %Equal.sym(U32, U32.min(a, b), Bool.pick(U32, U32.is_lt(a, b), a, b), min.is(a, b)) : {_ == b : U32}
  %Equal.sym(Bool, U32.is_lt(a, b), False{}, h) : {Bool.pick(U32, _, a, b) == b : U32}
  {==}

def flip(c: Cmp) -> Cmp:
  match c:
    case LT{}:
      GT{}
    case EQ{}:
      c
    case GT{}:
      LT{}

# no two results are the same
def Tag(c: Cmp) -> Type:
  match c:
    case LT{}:
      Empty
    case EQ{}:
      Unit
    case GT{}:
      Empty

def eq.lt(-G: Type, h: {EQ{} == LT{} : Cmp}) -> G:
  Empty.absurd(G, (%h : Tag(_); Unit{}))

def gt.lt(-G: Type, h: {GT{} == LT{} : Cmp}) -> G:
  K.ff(G, (%h : {Cmp.is_lt(GT{}) == Cmp.is_lt(_) : Bool}; {==}))

# One order after another
# -----------------------

def or.flip(c: Cmp, -d: Cmp, -e: Cmp, h: {e == flip(d) : Cmp}) -> {Ord.Cmp.or(flip(c), u => e) == flip(Ord.Cmp.or(c, u => d)) : Cmp}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      h
    case GT{}:
      {==}

# c, d: of a and b; e, f: of b and c; g, h: of a and c
def or.trans(c: Cmp, e: Cmp, -g: Cmp, -d: Cmp, -f: Cmp, -h: Cmp,
  p: {c == LT{} : Cmp} -> {e == LT{} : Cmp} -> {g == LT{} : Cmp},
  q: {c == EQ{} : Cmp} -> {g == e : Cmp},
  r: {e == EQ{} : Cmp} -> {g == c : Cmp},
  s: {d == LT{} : Cmp} -> {f == LT{} : Cmp} -> {h == LT{} : Cmp},
  x: {Ord.Cmp.or(c, u => d) == LT{} : Cmp}, y: {Ord.Cmp.or(e, u => f) == LT{} : Cmp}) -> {Ord.Cmp.or(g, u => h) == LT{} : Cmp}:
  match c e:
    case LT{} LT{}:
      %Equal.sym(Cmp, g, c, p({==}, {==})) : {Ord.Cmp.or(_, u => h) == c : Cmp}
      {==}
    case LT{} EQ{}:
      %Equal.sym(Cmp, g, c, r({==})) : {Ord.Cmp.or(_, u => h) == c : Cmp}
      {==}
    case LT{} GT{}:
      gt.lt({Ord.Cmp.or(g, u => h) == c : Cmp}, y)
    case EQ{} LT{}:
      %Equal.sym(Cmp, g, e, q({==})) : {Ord.Cmp.or(_, u => h) == e : Cmp}
      {==}
    case EQ{} EQ{}:
      %Equal.sym(Cmp, g, c, q({==})) : {Ord.Cmp.or(_, u => h) == LT{} : Cmp}
      s(x, y)
    case EQ{} GT{}:
      gt.lt({Ord.Cmp.or(g, u => h) == LT{} : Cmp}, y)
    case GT{} _:
      gt.lt({Ord.Cmp.or(g, u => h) == LT{} : Cmp}, x)

def bool.trans(a: Bool, b: Bool, c: Bool, h: {Bool.cmp(a, b) == LT{} : Cmp}, g: {Bool.cmp(b, c) == LT{} : Cmp}) -> {Bool.cmp(a, c) == LT{} : Cmp}:
  match a b c:
    case False{} False{} _:
      eq.lt({Bool.cmp(a, c) == LT{} : Cmp}, h)
    case False{} True{} False{}:
      gt.lt({Bool.cmp(a, a) == LT{} : Cmp}, g)
    case False{} True{} True{}:
      {==}
    case True{} False{} _:
      gt.lt({Bool.cmp(a, c) == LT{} : Cmp}, h)
    case True{} True{} _:
      eq.lt({Bool.cmp(a, c) == LT{} : Cmp}, h)

# the lowest bit comes last
def fin.or(-a: Bool, -b: Bool, c: Cmp) -> {Word.cmp.fin(a, b, c) == Ord.Cmp.or(c, u => Bool.cmp(a, b)) : Cmp}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def word.flip(n: Nat, a: Word(n), b: Word(n)) -> {Word.cmp(n, b, a) == flip(Word.cmp(n, a, b)) : Cmp}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +t} WCon{+y, +u}:
      -t2 = Ord.Cmp.or(Word.cmp(p, t, u), v => Bool.cmp(x, y))
      -t1 = Ord.Cmp.or(Word.cmp(p, u, t), v => Bool.cmp(y, x))
      %Equal.sym(Cmp, Word.cmp.fin(y, x, Word.cmp(p, u, t)), t1, fin.or(y, x, Word.cmp(p, u, t))) : {_ == flip(Word.cmp.fin(x, y, Word.cmp(p, t, u))) : Cmp}
      %Equal.sym(Cmp, Word.cmp.fin(x, y, Word.cmp(p, t, u)), t2, fin.or(x, y, Word.cmp(p, t, u))) : {t1 == flip(_) : Cmp}
      %Equal.sym(Cmp, Word.cmp(p, u, t), flip(Word.cmp(p, t, u)), word.flip(p, t, u)) : {Ord.Cmp.or(_, v => Bool.cmp(y, x)) == flip(t2) : Cmp}
      or.flip(Word.cmp(p, t, u), Bool.cmp(x, y), Bool.cmp(y, x), By.bool(x, a2 => {Bool.cmp(y, a2) == flip(Bool.cmp(a2, y)) : Cmp}, By.bool(y, b2 => {Bool.cmp(b2, True{}) == flip(Bool.cmp(True{}, b2)) : Cmp}, {==}, {==}), By.bool(y, b2 => {Bool.cmp(b2, False{}) == flip(Bool.cmp(False{}, b2)) : Cmp}, {==}, {==})))

def word.trans(n: Nat, a: Word(n), b: Word(n), c: Word(n), h: {Word.cmp(n, a, b) == LT{} : Cmp}, g: {Word.cmp(n, b, c) == LT{} : Cmp}) -> {Word.cmp(n, a, c) == LT{} : Cmp}:
  match n a b c:
    case 0n WNil{} WNil{} WNil{}:
      h
    case 1n++p WCon{+x, +t} WCon{+y, +u} WCon{+z, +v}:
      %Equal.sym(Cmp, Word.cmp.fin(x, z, Word.cmp(p, t, v)), Ord.Cmp.or(Word.cmp(p, t, v), w => Bool.cmp(x, z)), fin.or(x, z, Word.cmp(p, t, v))) : {_ == LT{} : Cmp}
      or.trans(Word.cmp(p, t, u), Word.cmp(p, u, v), Word.cmp(p, t, v), Bool.cmp(x, y), Bool.cmp(y, z), Bool.cmp(x, z),
        i => j => word.trans(p, t, u, v, i, j),
        i => (%W.eq.word(p, t, u, i) : {Word.cmp(p, t, v) == Word.cmp(p, _, v) : Cmp}; {==}),
        i => (%W.eq.word(p, u, v, i) : {Word.cmp(p, t, _) == Word.cmp(p, t, u) : Cmp}; {==}),
        i => j => bool.trans(x, y, z, i, j),
        (%fin.or(x, y, Word.cmp(p, t, u)) : {_ == LT{} : Cmp}; h),
        (%fin.or(y, z, Word.cmp(p, u, v)) : {_ == LT{} : Cmp}; g))

def u32.refl(a: U32) -> {U32.cmp(a, a) == EQ{} : Cmp}:
  match a:
    case U32{+x}:
      W.cmp.same(32n, x)

def u32.flip(a: U32, b: U32) -> {U32.cmp(b, a) == flip(U32.cmp(a, b)) : Cmp}:
  match a b:
    case U32{x} U32{y}:
      word.flip(32n, x, y)

def u32.trans(a: U32, b: U32, c: U32, h: {U32.cmp(a, b) == LT{} : Cmp}, g: {U32.cmp(b, c) == LT{} : Cmp}) -> {U32.cmp(a, c) == LT{} : Cmp}:
  match a b c:
    case U32{x} U32{y} U32{z}:
      word.trans(32n, x, y, z, h, g)

def nat.flip(a: Nat, b: Nat) -> {Nat.cmp(b, a) == flip(Nat.cmp(a, b)) : Cmp}:
  match a b:
    case _ 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+p 1n+q:
      nat.flip(p, q)
