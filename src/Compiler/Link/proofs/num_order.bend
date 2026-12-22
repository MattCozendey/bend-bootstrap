# Link: the orders of the linker
# ==============================
#
# An order is a function that compares. It says EQ of a thing and itself; the other way
# round it says the opposite; and what is less than something less is less.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Native/impl.bend as Nt
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/word.bend as W
import ../impl.bend as Lk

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

def gt.eq(-G: Type, h: {GT{} == EQ{} : Cmp}) -> G:
  K.ff(G, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), GT{}, EQ{}, h))

def lt.eq(-G: Type, h: {LT{} == EQ{} : Cmp}) -> G:
  K.ff(G, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), LT{}, EQ{}, h))

# One order after another
# -----------------------

def or.flip(c: Cmp, -d: Cmp, -e: Cmp, h: {e == flip(d) : Cmp}) -> {Lk.Cmp.or(flip(c), u => e) == flip(Lk.Cmp.or(c, u => d)) : Cmp}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      h
    case GT{}:
      {==}

def or.eq.l(c: Cmp, -d: Cmp, h: {Lk.Cmp.or(c, u => d) == EQ{} : Cmp}) -> {c == EQ{} : Cmp}:
  match c:
    case LT{}:
      lt.eq({LT{} == EQ{} : Cmp}, h)
    case EQ{}:
      {==}
    case GT{}:
      gt.eq({GT{} == EQ{} : Cmp}, h)

def or.eq.r(c: Cmp, -d: Cmp, h: {Lk.Cmp.or(c, u => d) == EQ{} : Cmp}) -> {d == EQ{} : Cmp}:
  match c:
    case LT{}:
      lt.eq({d == EQ{} : Cmp}, h)
    case EQ{}:
      h
    case GT{}:
      gt.eq({d == EQ{} : Cmp}, h)

# c, d: of a and b; e, f: of b and c; g, h: of a and c
def or.trans(c: Cmp, e: Cmp, -g: Cmp, -d: Cmp, -f: Cmp, -h: Cmp,
  p: {c == LT{} : Cmp} -> {e == LT{} : Cmp} -> {g == LT{} : Cmp},
  q: {c == EQ{} : Cmp} -> {g == e : Cmp},
  r: {e == EQ{} : Cmp} -> {g == c : Cmp},
  s: {d == LT{} : Cmp} -> {f == LT{} : Cmp} -> {h == LT{} : Cmp},
  x: {Lk.Cmp.or(c, u => d) == LT{} : Cmp}, y: {Lk.Cmp.or(e, u => f) == LT{} : Cmp}) -> {Lk.Cmp.or(g, u => h) == LT{} : Cmp}:
  match c e:
    case LT{} LT{}:
      %Equal.sym(Cmp, g, LT{}, p({==}, {==})) : {Lk.Cmp.or(_, u => h) == LT{} : Cmp}
      {==}
    case LT{} EQ{}:
      %Equal.sym(Cmp, g, LT{}, r({==})) : {Lk.Cmp.or(_, u => h) == LT{} : Cmp}
      {==}
    case LT{} GT{}:
      gt.lt({Lk.Cmp.or(g, u => h) == LT{} : Cmp}, y)
    case EQ{} LT{}:
      %Equal.sym(Cmp, g, LT{}, q({==})) : {Lk.Cmp.or(_, u => h) == LT{} : Cmp}
      {==}
    case EQ{} EQ{}:
      %Equal.sym(Cmp, g, EQ{}, q({==})) : {Lk.Cmp.or(_, u => h) == LT{} : Cmp}
      s(x, y)
    case EQ{} GT{}:
      gt.lt({Lk.Cmp.or(g, u => h) == LT{} : Cmp}, y)
    case GT{} _:
      gt.lt({Lk.Cmp.or(g, u => h) == LT{} : Cmp}, x)

# Numbers
# -------

def nat.eq(a: Nat, b: Nat, h: {Nat.cmp(a, b) == EQ{} : Cmp}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      lt.eq({0n == 1n+q : Nat}, h)
    case 1n+p 0n:
      gt.eq({1n+p == 0n : Nat}, h)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, n => 1n+n, p, q, nat.eq(p, q, h))

def nat.flip(a: Nat, b: Nat) -> {Nat.cmp(b, a) == flip(Nat.cmp(a, b)) : Cmp}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      nat.flip(p, q)

def nat.trans(a: Nat, b: Nat, c: Nat, h: {Nat.cmp(a, b) == LT{} : Cmp}, g: {Nat.cmp(b, c) == LT{} : Cmp}) -> {Nat.cmp(a, c) == LT{} : Cmp}:
  match a b c:
    case 0n _ 1n+r:
      {==}
    case 0n 0n 0n:
      h
    case 0n 1n+q 0n:
      gt.lt({Nat.cmp(0n, 0n) == LT{} : Cmp}, g)
    case 1n+p 0n _:
      gt.lt({Nat.cmp(1n+p, c) == LT{} : Cmp}, h)
    case 1n+p 1n+q 0n:
      gt.lt({Nat.cmp(1n+p, 0n) == LT{} : Cmp}, g)
    case 1n+p 1n+q 1n+r:
      nat.trans(p, q, r, h, g)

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
def fin.or(-a: Bool, -b: Bool, c: Cmp) -> {Word.cmp.fin(a, b, c) == Lk.Cmp.or(c, u => Bool.cmp(a, b)) : Cmp}:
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
      %Equal.sym(Cmp, Word.cmp.fin(y, x, Word.cmp(p, u, t)), Lk.Cmp.or(Word.cmp(p, u, t), v => Bool.cmp(y, x)), fin.or(y, x, Word.cmp(p, u, t))) : {_ == flip(Word.cmp.fin(x, y, Word.cmp(p, t, u))) : Cmp}
      %Equal.sym(Cmp, Word.cmp.fin(x, y, Word.cmp(p, t, u)), Lk.Cmp.or(Word.cmp(p, t, u), v => Bool.cmp(x, y)), fin.or(x, y, Word.cmp(p, t, u))) : {Lk.Cmp.or(Word.cmp(p, u, t), v => Bool.cmp(y, x)) == flip(_) : Cmp}
      %Equal.sym(Cmp, Word.cmp(p, u, t), flip(Word.cmp(p, t, u)), word.flip(p, t, u)) : {Lk.Cmp.or(_, v => Bool.cmp(y, x)) == flip(Lk.Cmp.or(Word.cmp(p, t, u), v => Bool.cmp(x, y))) : Cmp}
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
      %Equal.sym(Cmp, Word.cmp.fin(x, z, Word.cmp(p, t, v)), Lk.Cmp.or(Word.cmp(p, t, v), w => Bool.cmp(x, z)), fin.or(x, z, Word.cmp(p, t, v))) : {_ == LT{} : Cmp}
      or.trans(Word.cmp(p, t, u), Word.cmp(p, u, v), Word.cmp(p, t, v), Bool.cmp(x, y), Bool.cmp(y, z), Bool.cmp(x, z),
        i => j => word.trans(p, t, u, v, i, j),
        i => word.same.l(p, t, u, v, i),
        i => word.same.r(p, u, v, t, i),
        i => j => bool.trans(x, y, z, i, j),
        Equal.trans(Cmp, Lk.Cmp.or(Word.cmp(p, t, u), w => Bool.cmp(x, y)), Word.cmp.fin(x, y, Word.cmp(p, t, u)), LT{}, Equal.sym(Cmp, Word.cmp.fin(x, y, Word.cmp(p, t, u)), Lk.Cmp.or(Word.cmp(p, t, u), w => Bool.cmp(x, y)), fin.or(x, y, Word.cmp(p, t, u))), h),
        Equal.trans(Cmp, Lk.Cmp.or(Word.cmp(p, u, v), w => Bool.cmp(y, z)), Word.cmp.fin(y, z, Word.cmp(p, u, v)), LT{}, Equal.sym(Cmp, Word.cmp.fin(y, z, Word.cmp(p, u, v)), Lk.Cmp.or(Word.cmp(p, u, v), w => Bool.cmp(y, z)), fin.or(y, z, Word.cmp(p, u, v))), g))

def u32.eq(a: U32, b: U32, h: {U32.cmp(a, b) == EQ{} : Cmp}) -> {a == b : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, w => U32{w}, x, y, W.eq.word(32n, x, y, h))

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

# Names
# -----

def Name() -> Data:
  List<&2, Word(8n)>

def bits(u: U32) -> Word(32n):
  match u:
    case U32{w}:
      w

# a byte is the lowest 8 bits of its number
def byte.low(+a: Word(8n)) -> {Sd.Word.low(8n, 24n, bits(Sd.Byte.to_u32(a))) == a : Word(8n)}:
  %Equal.sym(Word(32n), Sd.Word.pad(8n, 24n, a), W.cat(8n, 24n, a, Word.zero(24n)), W.pad.cat(8n, 24n, a)) : {Sd.Word.low(8n, 24n, _) == a : Word(8n)}
  W.low.cat(8n, 24n, a, Word.zero(24n))

def byte.eq(+a: Word(8n), +b: Word(8n), h: {Sd.Byte.to_u32(a) == Sd.Byte.to_u32(b) : U32}) -> {a == b : Word(8n)}:
  Equal.trans(Word(8n), a, Sd.Word.low(8n, 24n, bits(Sd.Byte.to_u32(a))), b, Equal.sym(Word(8n), Sd.Word.low(8n, 24n, bits(Sd.Byte.to_u32(a))), a, byte.low(a)),
    Equal.trans(Word(8n), Sd.Word.low(8n, 24n, bits(Sd.Byte.to_u32(a))), Sd.Word.low(8n, 24n, bits(Sd.Byte.to_u32(b))), b,
      Equal.cong(U32, Word(8n), u => Sd.Word.low(8n, 24n, bits(u)), Sd.Byte.to_u32(a), Sd.Byte.to_u32(b), h), byte.low(b)))

def name.eq(j: Name(), k: Name(), h: {Lk.Name.cmp(j, k) == EQ{} : Cmp}) -> {j == k : Name()}:
  match j k:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{b, s}:
      lt.eq({Nil{} == Con{b, s} : Name()}, h)
    case Con{a, r} Nil{}:
      gt.eq({Con{a, r} == Nil{} : Name()}, h)
    case Con{+a, +r} Con{+b, +s}:
      +g = {h : {Lk.Cmp.or(U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)), u => Lk.Name.cmp(r, s)) == EQ{} : Cmp}}
      %byte.eq(a, b, u32.eq(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b), or.eq.l(U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)), Lk.Name.cmp(r, s), g))) : {Con{a, r} == Con{_, s} : Name()}
      %name.eq(r, s, or.eq.r(U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)), Lk.Name.cmp(r, s), g)) : {Con{a, r} == Con{a, _} : Name()}
      {==}

def name.refl(k: Name()) -> {Lk.Name.cmp(k, k) == EQ{} : Cmp}:
  match k:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %Equal.sym(Cmp, U32.cmp(Sd.Byte.to_u32(b), Sd.Byte.to_u32(b)), EQ{}, u32.refl(Sd.Byte.to_u32(b))) : {Lk.Cmp.or(_, u => Lk.Name.cmp(rest, rest)) == EQ{} : Cmp}
      name.refl(rest)

def name.flip(j: Name(), k: Name()) -> {Lk.Name.cmp(k, j) == flip(Lk.Name.cmp(j, k)) : Cmp}:
  match j k:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{b, s}:
      {==}
    case Con{a, r} Nil{}:
      {==}
    case Con{+a, +r} Con{+b, +s}:
      %Equal.sym(Cmp, U32.cmp(Sd.Byte.to_u32(b), Sd.Byte.to_u32(a)), flip(U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b))), u32.flip(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b))) :
        {Lk.Cmp.or(_, u => Lk.Name.cmp(s, r)) == flip(Lk.Cmp.or(U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)), u => Lk.Name.cmp(r, s))) : Cmp}
      or.flip(U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)), Lk.Name.cmp(r, s), Lk.Name.cmp(s, r), name.flip(r, s))

def u32.same.l(+a: U32, +b: U32, -c: U32, h: {U32.cmp(a, b) == EQ{} : Cmp}) -> {U32.cmp(a, c) == U32.cmp(b, c) : Cmp}:
  %u32.eq(a, b, h) : {U32.cmp(a, c) == U32.cmp(_, c) : Cmp}
  {==}

def u32.same.r(+a: U32, +b: U32, -c: U32, h: {U32.cmp(a, b) == EQ{} : Cmp}) -> {U32.cmp(c, b) == U32.cmp(c, a) : Cmp}:
  %u32.eq(a, b, h) : {U32.cmp(c, _) == U32.cmp(c, a) : Cmp}
  {==}

def name.trans(i: Name(), j: Name(), k: Name(), h: {Lk.Name.cmp(i, j) == LT{} : Cmp}, g: {Lk.Name.cmp(j, k) == LT{} : Cmp}) -> {Lk.Name.cmp(i, k) == LT{} : Cmp}:
  match i j k:
    case Nil{} _ Con{_, _}:
      {==}
    case Nil{} Nil{} Nil{}:
      h
    case Nil{} Con{_, _} Nil{}:
      gt.lt({Lk.Name.cmp(Nil{}, Nil{}) == LT{} : Cmp}, g)
    case Con{a, r} Nil{} _:
      gt.lt({Lk.Name.cmp(Con{a, r}, k) == LT{} : Cmp}, h)
    case Con{a, r} Con{_, _} Nil{}:
      gt.lt({Lk.Name.cmp(Con{a, r}, Nil{}) == LT{} : Cmp}, g)
    case Con{+a, +r} Con{+b, +s} Con{+c, +t}:
      or.trans(U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)), U32.cmp(Sd.Byte.to_u32(b), Sd.Byte.to_u32(c)), U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(c)), Lk.Name.cmp(r, s), Lk.Name.cmp(s, t), Lk.Name.cmp(r, t),
        x => y => u32.trans(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b), Sd.Byte.to_u32(c), x, y),
        x => u32.same.l(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b), Sd.Byte.to_u32(c), x),
        x => u32.same.r(Sd.Byte.to_u32(b), Sd.Byte.to_u32(c), Sd.Byte.to_u32(a), x),
        x => y => name.trans(r, s, t, x, y), h, g)

# Homes
# -----

def side.eq(s: Nt.Side, t: Nt.Side, h: {Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(t)) == EQ{} : Cmp}) -> {s == t : Nt.Side}:
  match s t:
    case Nt.Side.call{} Nt.Side.call{}:
      {==}
    case Nt.Side.call{} Nt.Side.value{}:
      lt.eq({Nt.Side.call{} == Nt.Side.value{} : Nt.Side}, h)
    case Nt.Side.call{} Nt.Side.tree{}:
      lt.eq({Nt.Side.call{} == Nt.Side.tree{} : Nt.Side}, h)
    case Nt.Side.value{} Nt.Side.call{}:
      gt.eq({Nt.Side.value{} == Nt.Side.call{} : Nt.Side}, h)
    case Nt.Side.value{} Nt.Side.value{}:
      {==}
    case Nt.Side.value{} Nt.Side.tree{}:
      lt.eq({Nt.Side.value{} == Nt.Side.tree{} : Nt.Side}, h)
    case Nt.Side.tree{} Nt.Side.call{}:
      gt.eq({Nt.Side.tree{} == Nt.Side.call{} : Nt.Side}, h)
    case Nt.Side.tree{} Nt.Side.value{}:
      gt.eq({Nt.Side.tree{} == Nt.Side.value{} : Nt.Side}, h)
    case Nt.Side.tree{} Nt.Side.tree{}:
      {==}

def home.eq(h: Nt.Home, i: Nt.Home, e: {Lk.Home.cmp(h, i) == EQ{} : Cmp}) -> {h == i : Nt.Home}:
  match h i:
    case Nt.Home.rt{} Nt.Home.rt{}:
      {==}
    case Nt.Home.rt{} Nt.Home.def{t, k}:
      lt.eq({Nt.Home.rt{} == Nt.Home.def{t, k} : Nt.Home}, e)
    case Nt.Home.def{s, j} Nt.Home.rt{}:
      gt.eq({Nt.Home.def{s, j} == Nt.Home.rt{} : Nt.Home}, e)
    case Nt.Home.def{+s, +j} Nt.Home.def{+t, +k}:
      +g = {e : {Lk.Cmp.or(Lk.Name.cmp(j, k), u => Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(t))) == EQ{} : Cmp}}
      %name.eq(j, k, or.eq.l(Lk.Name.cmp(j, k), Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(t)), g)) : {Nt.Home.def{s, j} == Nt.Home.def{t, _} : Nt.Home}
      %side.eq(s, t, or.eq.r(Lk.Name.cmp(j, k), Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(t)), g)) : {Nt.Home.def{s, j} == Nt.Home.def{_, j} : Nt.Home}
      {==}

def home.refl(h: Nt.Home) -> {Lk.Home.cmp(h, h) == EQ{} : Cmp}:
  match h:
    case Nt.Home.rt{}:
      {==}
    case Nt.Home.def{+s, +k}:
      %Equal.sym(Cmp, Lk.Name.cmp(k, k), EQ{}, name.refl(k)) : {Lk.Cmp.or(_, u => Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(s))) == EQ{} : Cmp}
      K.cmp.refl(Lk.Side.rank(s))

def home.flip(h: Nt.Home, i: Nt.Home) -> {Lk.Home.cmp(i, h) == flip(Lk.Home.cmp(h, i)) : Cmp}:
  match h i:
    case Nt.Home.rt{} Nt.Home.rt{}:
      {==}
    case Nt.Home.rt{} Nt.Home.def{t, k}:
      {==}
    case Nt.Home.def{s, j} Nt.Home.rt{}:
      {==}
    case Nt.Home.def{+s, +j} Nt.Home.def{+t, +k}:
      %Equal.sym(Cmp, Lk.Name.cmp(k, j), flip(Lk.Name.cmp(j, k)), name.flip(j, k)) :
        {Lk.Cmp.or(_, u => Nat.cmp(Lk.Side.rank(t), Lk.Side.rank(s))) == flip(Lk.Cmp.or(Lk.Name.cmp(j, k), u => Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(t)))) : Cmp}
      or.flip(Lk.Name.cmp(j, k), Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(t)), Nat.cmp(Lk.Side.rank(t), Lk.Side.rank(s)), nat.flip(Lk.Side.rank(s), Lk.Side.rank(t)))

def name.same.l(+a: Name(), +b: Name(), -c: Name(), h: {Lk.Name.cmp(a, b) == EQ{} : Cmp}) -> {Lk.Name.cmp(a, c) == Lk.Name.cmp(b, c) : Cmp}:
  %name.eq(a, b, h) : {Lk.Name.cmp(a, c) == Lk.Name.cmp(_, c) : Cmp}
  {==}

def name.same.r(+a: Name(), +b: Name(), -c: Name(), h: {Lk.Name.cmp(a, b) == EQ{} : Cmp}) -> {Lk.Name.cmp(c, b) == Lk.Name.cmp(c, a) : Cmp}:
  %name.eq(a, b, h) : {Lk.Name.cmp(c, _) == Lk.Name.cmp(c, a) : Cmp}
  {==}

def home.trans(h: Nt.Home, i: Nt.Home, j: Nt.Home, x: {Lk.Home.cmp(h, i) == LT{} : Cmp}, y: {Lk.Home.cmp(i, j) == LT{} : Cmp}) -> {Lk.Home.cmp(h, j) == LT{} : Cmp}:
  match h i j:
    case Nt.Home.rt{} _ Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{} Nt.Home.rt{} Nt.Home.rt{}:
      x
    case Nt.Home.rt{} Nt.Home.def{_, _} Nt.Home.rt{}:
      gt.lt({Lk.Home.cmp(Nt.Home.rt{}, Nt.Home.rt{}) == LT{} : Cmp}, y)
    case Nt.Home.def{s, a} Nt.Home.rt{} _:
      gt.lt({Lk.Home.cmp(Nt.Home.def{s, a}, j) == LT{} : Cmp}, x)
    case Nt.Home.def{s, a} Nt.Home.def{_, _} Nt.Home.rt{}:
      gt.lt({Lk.Home.cmp(Nt.Home.def{s, a}, Nt.Home.rt{}) == LT{} : Cmp}, y)
    case Nt.Home.def{+s, +a} Nt.Home.def{+t, +b} Nt.Home.def{+u, +c}:
      or.trans(Lk.Name.cmp(a, b), Lk.Name.cmp(b, c), Lk.Name.cmp(a, c), Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(t)), Nat.cmp(Lk.Side.rank(t), Lk.Side.rank(u)), Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(u)),
        p => q => name.trans(a, b, c, p, q), p => name.same.l(a, b, c, p), p => name.same.r(b, c, a, p),
        p => q => nat.trans(Lk.Side.rank(s), Lk.Side.rank(t), Lk.Side.rank(u), p, q), x, y)
