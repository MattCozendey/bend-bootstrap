import Base
import ./kit.bend as K
import ./num.bend as N
import ../../Compiler/Names/proof.bend as Np
import ./numop.bend as Q

# U32: the next number, and order
# ===============================

def word.inc_add(+w: Nat, +x: Word(w)) -> {Word.add(w, x, N.from(w, 1n)) == Word.inc(w, x) : Word(w)}:
  %Q.inc.to(w, x) : {Word.add(w, _, N.from(w, 1n)) == Word.inc(w, x) : Word(w)}
  %Equal.sym(Word(w), Word.add(w, N.from(w, N.to(w, x)), N.from(w, 1n)), N.from(w, Nat.add(N.to(w, x), 1n)), N.add(N.to(w, x), 1n, w)) : {_ == Word.inc(w, x) : Word(w)}
  %Equal.sym(Nat, Nat.add(N.to(w, x), 1n), 1n+N.to(w, x), Equal.trans(Nat, Nat.add(N.to(w, x), 1n), 1n+Nat.add(N.to(w, x), 0n), 1n+N.to(w, x), K.add.succ(N.to(w, x), 0n), Equal.cong(Nat, Nat, m => 1n+m, Nat.add(N.to(w, x), 0n), N.to(w, x), K.add.zero(N.to(w, x))))) : {N.from(w, _) == Word.inc(w, x) : Word(w)}
  Equal.cong(Word(w), Word(w), y => Word.inc(w, y), N.from(w, N.to(w, x)), x, Q.inc.to(w, x))

def u32.inc_eq(a: U32) -> {U32.add(a, 1) == U32.inc(a) : U32}:
  match a:
    case U32{+x}:
      Equal.cong(Word(32n), U32, y => U32{y}, Word.add(32n, x, N.from(32n, 1n)), Word.inc(32n, x), word.inc_add(32n, x))

def word.full_ones(w: Nat, x: Word(w), h: {N.full(w, x) == True{} : Bool}) -> {x == Word.not(w, Word.zero(w)) : Word(w)}:
  match w x:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      K.ff({WCon{False{}, t} == Word.not(1n+p, Word.zero(1n+p)) : Word(1n+p)}, h)
    case 1n++p WCon{True{}, +t}:
      Equal.cong(Word(p), Word(1n+p), y => WCon{True{}, y}, t, Word.not(p, Word.zero(p)), word.full_ones(p, t, h))

def u32.not_full.go(b: Bool, +x: Word(32n), e: {N.full(32n, x) == b : Bool}, h: {U32.is_lt(U32{x}, 4294967295) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +eq = word.full_ones(32n, x, e)
      K.ff({True{} == False{} : Bool}, (%eq : {U32.is_lt(U32{_}, 4294967295) == True{} : Bool}; h))

def u32.not_full(+x: Word(32n), h: {U32.is_lt(U32{x}, 4294967295) == True{} : Bool}) -> {N.full(32n, x) == False{} : Bool}:
  u32.not_full.go(N.full(32n, x), x, {==}, h)

def u32.inc_nat(a: U32, h: {U32.is_lt(a, 4294967295) == True{} : Bool}) -> {U32.to_nat(U32.add(a, 1)) == 1n+U32.to_nat(a) : Nat}:
  match a:
    case U32{+x}:
      %Equal.sym(U32, U32.add(U32{x}, 1), U32.inc(U32{x}), u32.inc_eq(U32{x})) : {U32.to_nat(_) == 1n+U32.to_nat(U32{x}) : Nat}
      %Equal.sym(Nat, N.to(32n, Word.inc(32n, x)), N.bump(N.full(32n, x), N.to(32n, x)), N.inc.nat(32n, x)) : {_ == 1n+N.to(32n, x) : Nat}
      %Equal.sym(Bool, N.full(32n, x), False{}, u32.not_full(x, h)) : {N.bump(_, N.to(32n, x)) == 1n+N.to(32n, x) : Nat}
      {==}

def u32.le_refl(a: U32) -> {U32.is_le(a, a) == True{} : Bool}:
  match a:
    case U32{+x}:
      %Equal.sym(Cmp, Word.cmp(32n, x, x), EQ{}, Np.word.refl(32n, x)) : {Cmp.is_le(_) == True{} : Bool}
      {==}

def u32.le_trans(a: U32, b: U32, c: U32, h: {U32.is_le(a, b) == True{} : Bool}, g: {U32.is_le(b, c) == True{} : Bool}) -> {U32.is_le(a, c) == True{} : Bool}:
  match a b c:
    case U32{+x} U32{+y} U32{+z}:
      %Equal.sym(Cmp, Word.cmp(32n, x, z), Nat.cmp(N.to(32n, x), N.to(32n, z)), Q.cmp.to(32n, x, z)) : {Cmp.is_le(_) == True{} : Bool}
      K.le.trans(N.to(32n, x), N.to(32n, y), N.to(32n, z), Q.le.nat(U32{x}, U32{y}, h), Q.le.nat(U32{y}, U32{z}, g))

def u32.lt_weak(a: U32, b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_le(a, b) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %Equal.sym(Cmp, Word.cmp(32n, x, y), Nat.cmp(N.to(32n, x), N.to(32n, y)), Q.cmp.to(32n, x, y)) : {Cmp.is_le(_) == True{} : Bool}
      K.lt.weak(N.to(32n, x), N.to(32n, y), Q.lt.nat(U32{x}, U32{y}, h))

def u32.lt_not_le(a: U32, b: U32, h: {U32.is_lt(a, b) == False{} : Bool}) -> {U32.is_le(b, a) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %Equal.sym(Cmp, Word.cmp(32n, y, x), Nat.cmp(N.to(32n, y), N.to(32n, x)), Q.cmp.to(32n, y, x)) : {Cmp.is_le(_) == True{} : Bool}
      K.lt.not(N.to(32n, x), N.to(32n, y), (%Q.cmp.to(32n, x, y) : {Cmp.is_lt(_) == False{} : Bool}; h))

def u32.lt_inc(a: U32, h: {U32.is_lt(a, 4294967295) == True{} : Bool}) -> {U32.is_lt(a, U32.add(a, 1)) == True{} : Bool}:
  match a:
    case U32{+x}:
      +y = Word.add(32n, x, N.from(32n, 1n))
      %Equal.sym(Cmp, Word.cmp(32n, x, y), Nat.cmp(N.to(32n, x), N.to(32n, y)), Q.cmp.to(32n, x, y)) : {Cmp.is_lt(_) == True{} : Bool}
      %Equal.sym(Nat, N.to(32n, y), 1n+N.to(32n, x), u32.inc_nat(U32{x}, h)) : {Nat.is_lt(N.to(32n, x), _) == True{} : Bool}
      K.le.lt(N.to(32n, x), 1n+N.to(32n, x), K.le.refl(1n+N.to(32n, x)))

def u32.lt_to_le_inc(a: U32, b: U32, h: {U32.is_lt(a, 4294967295) == True{} : Bool}, g: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_le(U32.add(a, 1), b) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+z}:
      +y = Word.add(32n, x, N.from(32n, 1n))
      %Equal.sym(Cmp, Word.cmp(32n, y, z), Nat.cmp(N.to(32n, y), N.to(32n, z)), Q.cmp.to(32n, y, z)) : {Cmp.is_le(_) == True{} : Bool}
      %Equal.sym(Nat, N.to(32n, y), 1n+N.to(32n, x), u32.inc_nat(U32{x}, h)) : {Nat.is_le(_, N.to(32n, z)) == True{} : Bool}
      K.lt.le(N.to(32n, x), N.to(32n, z), Q.lt.nat(U32{x}, U32{z}, g))

def nat.le_ne_lt(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}, e: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      K.ff({False{} == True{} : Bool}, Equal.sym(Bool, True{}, False{}, e))
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      K.ff({False{} == True{} : Bool}, h)
    case 1n+p 1n+q:
      nat.le_ne_lt(p, q, h, e)

def u32.le_to_lt_or_eq.go(c: Bool, +a: U32, +b: U32, h: {U32.is_le(a, b) == True{} : Bool}, e: {U32.is_eq(a, b) == c : Bool}) -> Either<{a == b : U32}, {U32.is_lt(a, b) == True{} : Bool}>:
  match c:
    case True{}:
      Inl{Q.eq.of(a, b, e)}
    case False{}:
      match a b:
        case U32{+x} U32{+y}:
          Inr{((%Equal.sym(Cmp, Word.cmp(32n, x, y), Nat.cmp(N.to(32n, x), N.to(32n, y)), Q.cmp.to(32n, x, y)) : {Cmp.is_lt(_) == True{} : Bool};
            nat.le_ne_lt(N.to(32n, x), N.to(32n, y), Q.le.nat(U32{x}, U32{y}, h), (%Q.cmp.to(32n, x, y) : {Cmp.is_eq(_) == False{} : Bool}; e))))}

def u32.le_to_lt_or_eq(+a: U32, +b: U32, h: {U32.is_le(a, b) == True{} : Bool}) -> Either<{a == b : U32}, {U32.is_lt(a, b) == True{} : Bool}>:
  u32.le_to_lt_or_eq.go(U32.is_eq(a, b), a, b, h, {==})

def u32.add_zero(a: U32) -> {U32.add(a, 0) == a : U32}:
  match a:
    case U32{+x}:
      %Equal.sym(Word(32n), Word.add(32n, x, Word.zero(32n)), Word.add(32n, Word.zero(32n), x), Word.add_comm(32n, x, Word.zero(32n))) : {U32{_} == U32{x} : U32}
      Equal.cong(Word(32n), U32, y => U32{y}, Word.add(32n, Word.zero(32n), x), x, N.zero.add(32n, x))

def u32.add_succ(a: U32, +n: Nat) -> {U32.add(U32.add(a, 1), U32.from_nat(n)) == U32.add(a, U32.from_nat(1n+n)) : U32}:
  match a:
    case U32{+x}:
      %Equal.sym(U32, U32.from_nat(n), U32{N.from(32n, n)}, N.u32.from(n)) : {U32.add(U32.add(U32{x}, 1), _) == U32.add(U32{x}, U32.from_nat(1n+n)) : U32}
      %Equal.sym(U32, U32.from_nat(1n+n), U32{N.from(32n, 1n+n)}, N.u32.from(1n+n)) : {U32.add(U32.add(U32{x}, 1), U32{N.from(32n, n)}) == U32.add(U32{x}, _) : U32}
      %Q.inc.to(32n, x) : {U32{Word.add(32n, Word.add(32n, _, N.from(32n, 1n)), N.from(32n, n))} == U32{Word.add(32n, _, N.from(32n, 1n+n))} : U32}
      %Equal.sym(Word(32n), Word.add(32n, N.from(32n, N.to(32n, x)), N.from(32n, 1n)), N.from(32n, Nat.add(N.to(32n, x), 1n)), N.add(N.to(32n, x), 1n, 32n)) : {U32{Word.add(32n, _, N.from(32n, n))} == U32{Word.add(32n, N.from(32n, N.to(32n, x)), N.from(32n, 1n+n))} : U32}
      %Equal.sym(Word(32n), Word.add(32n, N.from(32n, Nat.add(N.to(32n, x), 1n)), N.from(32n, n)), N.from(32n, Nat.add(Nat.add(N.to(32n, x), 1n), n)), N.add(Nat.add(N.to(32n, x), 1n), n, 32n)) : {U32{_} == U32{Word.add(32n, N.from(32n, N.to(32n, x)), N.from(32n, 1n+n))} : U32}
      %Equal.sym(Word(32n), Word.add(32n, N.from(32n, N.to(32n, x)), N.from(32n, 1n+n)), N.from(32n, Nat.add(N.to(32n, x), 1n+n)), N.add(N.to(32n, x), 1n+n, 32n)) : {U32{N.from(32n, Nat.add(Nat.add(N.to(32n, x), 1n), n))} == U32{_} : U32}
      Equal.cong(Nat, U32, k => U32{N.from(32n, k)}, Nat.add(Nat.add(N.to(32n, x), 1n), n), Nat.add(N.to(32n, x), 1n+n), K.add.assoc(N.to(32n, x), 1n, n))

def u32.ne_gt(+a: U32, +b: U32, h: {U32.is_lt(b, a) == True{} : Bool}) -> {U32.is_eq(a, b) == False{} : Bool}:
  Q.eq.sym(b, a, False{}, Q.lt.ne(b, a, h))
