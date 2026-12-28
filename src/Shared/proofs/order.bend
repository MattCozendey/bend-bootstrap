# Facts about the order of numbers of 32 bits
# ===========================================

import Base
import ./kit.bend as K
import ./numop.bend as Q
import ./word.bend as W
import ../order.bend as Ord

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

def u32.eq(a: U32, b: U32, h: {U32.cmp(a, b) == EQ{} : Cmp}) -> {a == b : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, w => U32{w}, x, y, W.eq.word(32n, x, y, h))

def le.trans.of(+a: U32, +b: U32, +c: U32, d: Cmp, e: {U32.cmp(a, b) == d : Cmp}, h: {Cmp.is_le(d) == True{} : Bool}, g: {U32.is_le(b, c) == True{} : Bool}) -> {U32.is_le(a, c) == True{} : Bool}:
  match d:
    case LT{}:
      lt.le(a, c, Q.lt.le.trans(a, b, c, (%Equal.sym(Cmp, U32.cmp(a, b), LT{}, e) : {Cmp.is_lt(_) == True{} : Bool}; {==}), g))
    case EQ{}:
      %Equal.sym(U32, a, b, u32.eq(a, b, e)) : {U32.is_le(_, c) == True{} : Bool}
      g
    case GT{}:
      K.ff({U32.is_le(a, c) == True{} : Bool}, h)

def le.trans(+a: U32, +b: U32, +c: U32, h: {U32.is_le(a, b) == True{} : Bool}, g: {U32.is_le(b, c) == True{} : Bool}) -> {U32.is_le(a, c) == True{} : Bool}:
  le.trans.of(a, b, c, U32.cmp(a, b), {==}, h, g)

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

def never.le(a: U32) -> {U32.is_le(a, Ord.Page.never()) == True{} : Bool}:
  match a:
    case U32{x}:
      ones.word(32n, x)

# The size that stops
# -------------------

def min.is(a: U32, b: U32) -> {U32.min(a, b) == Bool.pick(U32, U32.is_lt(a, b), a, b) : U32}:
  match a b:
    case U32{_} U32{_}:
      {==}

def min.lt(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.min(a, b) == a : U32}:
  %Equal.sym(U32, U32.min(a, b), Bool.pick(U32, U32.is_lt(a, b), a, b), min.is(a, b)) : {_ == a : U32}
  %Equal.sym(Bool, U32.is_lt(a, b), True{}, h) : {Bool.pick(U32, _, a, b) == a : U32}
  {==}

def min.no(+a: U32, +b: U32, h: {U32.is_lt(a, b) == False{} : Bool}) -> {U32.min(a, b) == b : U32}:
  %Equal.sym(U32, U32.min(a, b), Bool.pick(U32, U32.is_lt(a, b), a, b), min.is(a, b)) : {_ == b : U32}
  %Equal.sym(Bool, U32.is_lt(a, b), False{}, h) : {Bool.pick(U32, _, a, b) == b : U32}
  {==}

def flip(c: Cmp) -> Cmp:
  match c:
    case LT{}:
      GT{}
    case EQ{}:
      EQ{}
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
  K.ff(G, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), GT{}, LT{}, h))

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
      %Equal.sym(Cmp, g, LT{}, p({==}, {==})) : {Ord.Cmp.or(_, u => h) == LT{} : Cmp}
      {==}
    case LT{} EQ{}:
      %Equal.sym(Cmp, g, LT{}, r({==})) : {Ord.Cmp.or(_, u => h) == LT{} : Cmp}
      {==}
    case LT{} GT{}:
      gt.lt({Ord.Cmp.or(g, u => h) == LT{} : Cmp}, y)
    case EQ{} LT{}:
      %Equal.sym(Cmp, g, LT{}, q({==})) : {Ord.Cmp.or(_, u => h) == LT{} : Cmp}
      {==}
    case EQ{} EQ{}:
      %Equal.sym(Cmp, g, EQ{}, q({==})) : {Ord.Cmp.or(_, u => h) == LT{} : Cmp}
      s(x, y)
    case EQ{} GT{}:
      gt.lt({Ord.Cmp.or(g, u => h) == LT{} : Cmp}, y)
    case GT{} _:
      gt.lt({Ord.Cmp.or(g, u => h) == LT{} : Cmp}, x)

# Words
# -----

def bool.flip(a: Bool, b: Bool) -> {Bool.cmp(b, a) == flip(Bool.cmp(a, b)) : Cmp}:
  match a b:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def bool.trans(a: Bool, b: Bool, c: Bool, h: {Bool.cmp(a, b) == LT{} : Cmp}, g: {Bool.cmp(b, c) == LT{} : Cmp}) -> {Bool.cmp(a, c) == LT{} : Cmp}:
  match a b c:
    case False{} False{} _:
      eq.lt({Bool.cmp(False{}, c) == LT{} : Cmp}, h)
    case False{} True{} False{}:
      gt.lt({Bool.cmp(False{}, False{}) == LT{} : Cmp}, g)
    case False{} True{} True{}:
      {==}
    case True{} False{} _:
      gt.lt({Bool.cmp(True{}, c) == LT{} : Cmp}, h)
    case True{} True{} _:
      eq.lt({Bool.cmp(True{}, c) == LT{} : Cmp}, h)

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
      %Equal.sym(Cmp, Word.cmp.fin(y, x, Word.cmp(p, u, t)), Ord.Cmp.or(Word.cmp(p, u, t), v => Bool.cmp(y, x)), fin.or(y, x, Word.cmp(p, u, t))) : {_ == flip(Word.cmp.fin(x, y, Word.cmp(p, t, u))) : Cmp}
      %Equal.sym(Cmp, Word.cmp.fin(x, y, Word.cmp(p, t, u)), Ord.Cmp.or(Word.cmp(p, t, u), v => Bool.cmp(x, y)), fin.or(x, y, Word.cmp(p, t, u))) : {Ord.Cmp.or(Word.cmp(p, u, t), v => Bool.cmp(y, x)) == flip(_) : Cmp}
      %Equal.sym(Cmp, Word.cmp(p, u, t), flip(Word.cmp(p, t, u)), word.flip(p, t, u)) : {Ord.Cmp.or(_, v => Bool.cmp(y, x)) == flip(Ord.Cmp.or(Word.cmp(p, t, u), v => Bool.cmp(x, y))) : Cmp}
      or.flip(Word.cmp(p, t, u), Bool.cmp(x, y), Bool.cmp(y, x), bool.flip(x, y))

# equal words compare in the same way with another one
def word.same.l(+n: Nat, +a: Word(n), +b: Word(n), -c: Word(n), h: {Word.cmp(n, a, b) == EQ{} : Cmp}) -> {Word.cmp(n, a, c) == Word.cmp(n, b, c) : Cmp}:
  %W.eq.word(n, a, b, h) : {Word.cmp(n, a, c) == Word.cmp(n, _, c) : Cmp}
  {==}

def word.same.r(+n: Nat, +a: Word(n), +b: Word(n), -c: Word(n), h: {Word.cmp(n, a, b) == EQ{} : Cmp}) -> {Word.cmp(n, c, b) == Word.cmp(n, c, a) : Cmp}:
  %W.eq.word(n, a, b, h) : {Word.cmp(n, c, _) == Word.cmp(n, c, a) : Cmp}
  {==}

def word.trans(n: Nat, a: Word(n), b: Word(n), c: Word(n), h: {Word.cmp(n, a, b) == LT{} : Cmp}, g: {Word.cmp(n, b, c) == LT{} : Cmp}) -> {Word.cmp(n, a, c) == LT{} : Cmp}:
  match n a b c:
    case 0n WNil{} WNil{} WNil{}:
      h
    case 1n++p WCon{+x, +t} WCon{+y, +u} WCon{+z, +v}:
      %Equal.sym(Cmp, Word.cmp.fin(x, z, Word.cmp(p, t, v)), Ord.Cmp.or(Word.cmp(p, t, v), w => Bool.cmp(x, z)), fin.or(x, z, Word.cmp(p, t, v))) : {_ == LT{} : Cmp}
      or.trans(Word.cmp(p, t, u), Word.cmp(p, u, v), Word.cmp(p, t, v), Bool.cmp(x, y), Bool.cmp(y, z), Bool.cmp(x, z),
        i => j => word.trans(p, t, u, v, i, j),
        i => word.same.l(p, t, u, v, i),
        i => word.same.r(p, u, v, t, i),
        i => j => bool.trans(x, y, z, i, j),
        Equal.trans(Cmp, Ord.Cmp.or(Word.cmp(p, t, u), w => Bool.cmp(x, y)), Word.cmp.fin(x, y, Word.cmp(p, t, u)), LT{}, Equal.sym(Cmp, Word.cmp.fin(x, y, Word.cmp(p, t, u)), Ord.Cmp.or(Word.cmp(p, t, u), w => Bool.cmp(x, y)), fin.or(x, y, Word.cmp(p, t, u))), h),
        Equal.trans(Cmp, Ord.Cmp.or(Word.cmp(p, u, v), w => Bool.cmp(y, z)), Word.cmp.fin(y, z, Word.cmp(p, u, v)), LT{}, Equal.sym(Cmp, Word.cmp.fin(y, z, Word.cmp(p, u, v)), Ord.Cmp.or(Word.cmp(p, u, v), w => Bool.cmp(y, z)), fin.or(y, z, Word.cmp(p, u, v))), g))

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
