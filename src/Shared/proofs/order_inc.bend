import Base
import ./kit.bend as K
import ./num.bend as N
import ./word.bend as W
import ./numop.bend as Q
import ./nums.bend as Nu

# U32: the next number, and order
# ===============================

def word.inc_add(+w: Nat, +x: Word(w)) -> {Word.add(w, x, N.from(w, 1n)) == Word.inc(w, x) : Word(w)}:
  %Q.inc.to(w, x) : {Word.add(w, _, N.from(w, 1n)) == Word.inc(w, x) : Word(w)}
  %Equal.sym(Word(w), Word.add(w, N.from(w, N.to(w, x)), N.from(w, 1n)), N.from(w, Nat.add(N.to(w, x), 1n)), N.add(N.to(w, x), 1n, w)) : {_ == Word.inc(w, x) : Word(w)}
  %Equal.sym(Nat, Nat.add(N.to(w, x), 1n), 1n+Nat.add(N.to(w, x), 0n), K.add.succ(N.to(w, x), 0n)) : {N.from(w, _) == Word.inc(w, x) : Word(w)}
  %Equal.sym(Nat, Nat.add(N.to(w, x), 0n), N.to(w, x), K.add.zero(N.to(w, x))) : {N.from(w, 1n+_) == Word.inc(w, x) : Word(w)}
  Equal.cong(Word(w), Word(w), y => Word.inc(w, y), N.from(w, N.to(w, x)), x, Q.inc.to(w, x))

def u32.inc_eq(a: U32) -> {U32.add(a, 1) == U32.inc(a) : U32}:
  match a:
    case U32{+x}:
      Equal.cong(Word(Nu.n32()), U32, y => U32{y}, Word.add(Nu.n32(), x, N.from(Nu.n32(), 1n)), Word.inc(Nu.n32(), x), word.inc_add(Nu.n32(), x))

def full.lt(b: Bool, h: {Cmp.is_lt(Bool.pick(Cmp, b, EQ{}, LT{})) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ff({True{} == False{} : Bool}, h)

def u32.inc_nat(a: U32, h: {U32.is_lt(a, 4294967295) == True{} : Bool}) -> {U32.to_nat(U32.add(a, 1)) == 1n+U32.to_nat(a) : Nat}:
  match a:
    case U32{+x}:
      +nf = full.lt(N.full(Nu.n32(), x), (%Q.lt.ones(Nu.n32(), x) : {Cmp.is_lt(_) == True{} : Bool}; h))
      %Equal.sym(U32, U32.add(U32{x}, 1), U32.inc(U32{x}), u32.inc_eq(U32{x})) : {U32.to_nat(_) == 1n+U32.to_nat(U32{x}) : Nat}
      %Equal.sym(Nat, N.to(Nu.n32(), Word.inc(Nu.n32(), x)), N.bump(N.full(Nu.n32(), x), N.to(Nu.n32(), x)), N.inc.nat(Nu.n32(), x)) : {_ == 1n+N.to(Nu.n32(), x) : Nat}
      %Equal.sym(Bool, N.full(Nu.n32(), x), False{}, nf) : {N.bump(_, N.to(Nu.n32(), x)) == 1n+N.to(Nu.n32(), x) : Nat}
      {==}

def u32.le_refl(a: U32) -> {U32.is_le(a, a) == True{} : Bool}:
  match a:
    case U32{+x}:
      %Equal.sym(Cmp, Word.cmp(Nu.n32(), x, x), EQ{}, W.cmp.same(Nu.n32(), x)) : {Cmp.is_le(_) == True{} : Bool}
      {==}

def u32.lt_not_le(a: U32, b: U32, h: {U32.is_lt(a, b) == False{} : Bool}) -> {U32.is_le(b, a) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %Equal.sym(Cmp, Word.cmp(Nu.n32(), y, x), Nat.cmp(N.to(Nu.n32(), y), N.to(Nu.n32(), x)), Q.cmp.to(Nu.n32(), y, x)) : {Cmp.is_le(_) == True{} : Bool}
      K.lt.not(N.to(Nu.n32(), x), N.to(Nu.n32(), y), (%Q.cmp.to(Nu.n32(), x, y) : {Cmp.is_lt(_) == False{} : Bool}; h))

def u32.lt_inc(a: U32, h: {U32.is_lt(a, 4294967295) == True{} : Bool}) -> {U32.is_lt(a, U32.add(a, 1)) == True{} : Bool}:
  match a:
    case U32{+x}:
      +y = Word.add(Nu.n32(), x, N.from(Nu.n32(), 1n))
      %Equal.sym(Cmp, Word.cmp(Nu.n32(), x, y), Nat.cmp(N.to(Nu.n32(), x), N.to(Nu.n32(), y)), Q.cmp.to(Nu.n32(), x, y)) : {Cmp.is_lt(_) == True{} : Bool}
      %Equal.sym(Nat, N.to(Nu.n32(), y), 1n+N.to(Nu.n32(), x), u32.inc_nat(U32{x}, h)) : {Nat.is_lt(N.to(Nu.n32(), x), _) == True{} : Bool}
      K.le.lt(N.to(Nu.n32(), x), 1n+N.to(Nu.n32(), x), K.le.refl(1n+N.to(Nu.n32(), x)))

def u32.lt_to_le_inc(a: U32, b: U32, h: {U32.is_lt(a, 4294967295) == True{} : Bool}, g: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_le(U32.add(a, 1), b) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+z}:
      +y = Word.add(Nu.n32(), x, N.from(Nu.n32(), 1n))
      %Equal.sym(Cmp, Word.cmp(Nu.n32(), y, z), Nat.cmp(N.to(Nu.n32(), y), N.to(Nu.n32(), z)), Q.cmp.to(Nu.n32(), y, z)) : {Cmp.is_le(_) == True{} : Bool}
      %Equal.sym(Nat, N.to(Nu.n32(), y), 1n+N.to(Nu.n32(), x), u32.inc_nat(U32{x}, h)) : {Nat.is_le(_, N.to(Nu.n32(), z)) == True{} : Bool}
      K.lt.le(N.to(Nu.n32(), x), N.to(Nu.n32(), z), Q.lt.nat(U32{x}, U32{z}, g))

def u32.le_to_lt_or_eq.go(c: Cmp, +a: U32, +b: U32, e: {U32.cmp(a, b) == c : Cmp}, h: {Cmp.is_le(c) == True{} : Bool}) -> Either<{a == b : U32}, {U32.is_lt(a, b) == True{} : Bool}>:
  match c:
    case LT{}:
      Inr{(%Equal.sym(Cmp, U32.cmp(a, b), LT{}, e) : {Cmp.is_lt(_) == True{} : Bool}; {==})}
    case EQ{}:
      Inl{Q.eq.of(a, b, (%Equal.sym(Cmp, U32.cmp(a, b), EQ{}, e) : {Cmp.is_eq(_) == True{} : Bool}; {==}))}
    case GT{}:
      K.ff(Either<{a == b : U32}, {U32.is_lt(a, b) == True{} : Bool}>, h)

def u32.le_to_lt_or_eq(+a: U32, +b: U32, h: {U32.is_le(a, b) == True{} : Bool}) -> Either<{a == b : U32}, {U32.is_lt(a, b) == True{} : Bool}>:
  u32.le_to_lt_or_eq.go(U32.cmp(a, b), a, b, {==}, h)

def u32.add_succ(a: U32, +n: Nat) -> {U32.add(U32.add(a, 1), U32.from_nat(n)) == U32.add(a, U32.from_nat(1n+n)) : U32}:
  match a:
    case U32{+x}:
      %Equal.sym(U32, U32.from_nat(n), U32{N.from(Nu.n32(), n)}, N.u32.from(n)) : {U32.add(U32.add(U32{x}, 1), _) == U32.add(U32{x}, U32.from_nat(1n+n)) : U32}
      %Equal.sym(U32, U32.from_nat(1n+n), U32{N.from(Nu.n32(), 1n+n)}, N.u32.from(1n+n)) : {U32.add(U32.add(U32{x}, 1), U32{N.from(Nu.n32(), n)}) == U32.add(U32{x}, _) : U32}
      %Q.inc.to(Nu.n32(), x) : {U32{Word.add(Nu.n32(), Word.add(Nu.n32(), _, N.from(Nu.n32(), 1n)), N.from(Nu.n32(), n))} == U32{Word.add(Nu.n32(), _, N.from(Nu.n32(), 1n+n))} : U32}
      %Equal.sym(Word(Nu.n32()), Word.add(Nu.n32(), N.from(Nu.n32(), N.to(Nu.n32(), x)), N.from(Nu.n32(), 1n)), N.from(Nu.n32(), Nat.add(N.to(Nu.n32(), x), 1n)), N.add(N.to(Nu.n32(), x), 1n, Nu.n32())) : {U32{Word.add(Nu.n32(), _, N.from(Nu.n32(), n))} == U32{Word.add(Nu.n32(), N.from(Nu.n32(), N.to(Nu.n32(), x)), N.from(Nu.n32(), 1n+n))} : U32}
      %Equal.sym(Word(Nu.n32()), Word.add(Nu.n32(), N.from(Nu.n32(), Nat.add(N.to(Nu.n32(), x), 1n)), N.from(Nu.n32(), n)), N.from(Nu.n32(), Nat.add(Nat.add(N.to(Nu.n32(), x), 1n), n)), N.add(Nat.add(N.to(Nu.n32(), x), 1n), n, Nu.n32())) : {U32{_} == U32{Word.add(Nu.n32(), N.from(Nu.n32(), N.to(Nu.n32(), x)), N.from(Nu.n32(), 1n+n))} : U32}
      %Equal.sym(Word(Nu.n32()), Word.add(Nu.n32(), N.from(Nu.n32(), N.to(Nu.n32(), x)), N.from(Nu.n32(), 1n+n)), N.from(Nu.n32(), Nat.add(N.to(Nu.n32(), x), 1n+n)), N.add(N.to(Nu.n32(), x), 1n+n, Nu.n32())) : {U32{N.from(Nu.n32(), Nat.add(Nat.add(N.to(Nu.n32(), x), 1n), n))} == U32{_} : U32}
      Equal.cong(Nat, U32, k => U32{N.from(Nu.n32(), k)}, Nat.add(Nat.add(N.to(Nu.n32(), x), 1n), n), Nat.add(N.to(Nu.n32(), x), 1n+n), K.add.assoc(N.to(Nu.n32(), x), 1n, n))

def u32.ne_gt(+a: U32, +b: U32, h: {U32.is_lt(b, a) == True{} : Bool}) -> {U32.is_eq(a, b) == False{} : Bool}:
  Q.eq.sym(b, a, False{}, Q.lt.ne(b, a, h))
