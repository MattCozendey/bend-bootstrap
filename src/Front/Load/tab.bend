import Base
import ../../Compiler/shared/wasm/kit.bend as K
import ../../Compiler/shared/wasm/num.bend as N
import ../../Compiler/shared/wasm/numop.bend as Q
import ../../Compiler/Names/proof.bend as Np
import ../Term/impl.bend as T

# U32 and Tab facts
# =================
#
# Non-overflow U32 increment/order facts, and structural get/set laws for T.Tab.

# U32 increment and order
# -----------------------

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
      Np.ft({WCon{False{}, t} == Word.not(1n+p, Word.zero(1n+p)) : Word(1n+p)}, h)
    case 1n++p WCon{True{}, +t}:
      Equal.cong(Word(p), Word(1n+p), y => WCon{True{}, y}, t, Word.not(p, Word.zero(p)), word.full_ones(p, t, h))

def u32.not_full.go(b: Bool, +x: Word(32n), e: {N.full(32n, x) == b : Bool}, h: {U32.is_lt(U32{x}, 4294967295) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +eq = word.full_ones(32n, x, e)
      Np.ft({True{} == False{} : Bool}, (%eq : {U32.is_lt(U32{_}, 4294967295) == True{} : Bool}; h))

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
      Np.ft({False{} == True{} : Bool}, Equal.sym(Bool, True{}, False{}, e))
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      Np.ft({False{} == True{} : Bool}, h)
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

# Bit decomposition of U32 keys in T.Tab
# --------------------------------------

def word.and_zero(w: Nat, x: Word(w)) -> {Word.and(w, x, Word.zero(w)) == Word.zero(w) : Word(w)}:
  match w x:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{b, +t}:
      %Equal.sym(Bool, Bool.and(b, False{}), False{}, K.and.f(b)) : {WCon{_, Word.and(p, t, Word.zero(p))} == WCon{False{}, Word.zero(p)} : Word(1n+p)}
      Equal.cong(Word(p), Word(1n+p), y => WCon{False{}, y}, Word.and(p, t, Word.zero(p)), Word.zero(p), word.and_zero(p, t))

def u32.odd_bit(b: Bool, +t: Word(31n)) -> {U32.is_eq(U32.and(U32{WCon{b, t}}, 1), 1) == b : Bool}:
  match b:
    case True{}:
      %Equal.sym(Word(31n), Word.and(31n, t, Word.zero(31n)), Word.zero(31n), word.and_zero(31n, t)) : {U32.is_eq(U32{WCon{True{}, _}}, 1) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Word(31n), Word.and(31n, t, Word.zero(31n)), Word.zero(31n), word.and_zero(31n, t)) : {U32.is_eq(U32{WCon{False{}, _}}, 1) == False{} : Bool}
      {==}

def word.hd(-p: Nat, z: Word(1n+p)) -> Bool:
  match z:
    case WCon{c, _}:
      c

def word.tl(-p: Nat, z: Word(1n+p)) -> Word(p):
  match z:
    case WCon{_, r}:
      r

def u32.val(u: U32) -> Word(32n):
  match u:
    case U32{z}:
      z

def word.pad_inj(w: Nat, x: Word(w), y: Word(w), +h: {Word.shr.pad(w, x) == Word.shr.pad(w, y) : Word(1n+w)}) -> {x == y : Word(w)}:
  match w x y:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+a, +xt} WCon{+b, +yt}:
      +hb = Equal.cong(Word(2n+p), Bool, z => word.hd(1n+p, z), WCon{a, Word.shr.pad(p, xt)}, WCon{b, Word.shr.pad(p, yt)}, h)
      +ht = Equal.cong(Word(2n+p), Word(1n+p), z => word.tl(1n+p, z), WCon{a, Word.shr.pad(p, xt)}, WCon{b, Word.shr.pad(p, yt)}, h)
      %hb : {WCon{a, xt} == WCon{_, yt} : Word(1n+p)}
      Equal.cong(Word(p), Word(1n+p), r => WCon{a, r}, xt, yt, word.pad_inj(p, xt, yt, ht))

def u32.sub_inj(a: U32, b: U32, h: {U32.sub(a, 1) == U32.sub(b, 1) : U32}) -> {a == b : U32}:
  match a b:
    case U32{+x} U32{+y}:
      +hs = Equal.cong(U32, Word(32n), u => u32.val(u), U32{Word.sub(32n, x, N.from(32n, 1n))}, U32{Word.sub(32n, y, N.from(32n, 1n))}, h)
      +ha = Equal.cong(Word(32n), Word(32n), z => Word.adc(32n, z, N.from(32n, 1n), False{}, False{}), Word.sub(32n, x, N.from(32n, 1n)), Word.sub(32n, y, N.from(32n, 1n)), hs)
      Equal.cong(Word(32n), U32, z => U32{z}, x, y,
        Equal.trans(Word(32n), x, Word.adc(32n, Word.sub(32n, x, N.from(32n, 1n)), N.from(32n, 1n), False{}, False{}), y,
          Equal.sym(Word(32n), Word.adc(32n, Word.sub(32n, x, N.from(32n, 1n)), N.from(32n, 1n), False{}, False{}), x, N.sub.add(32n, x, N.from(32n, 1n), True{})),
          Equal.trans(Word(32n), Word.adc(32n, Word.sub(32n, x, N.from(32n, 1n)), N.from(32n, 1n), False{}, False{}), Word.adc(32n, Word.sub(32n, y, N.from(32n, 1n)), N.from(32n, 1n), False{}, False{}), y,
            ha, N.sub.add(32n, y, N.from(32n, 1n), True{}))))

def u32.bits_inj(j1: U32, j2: U32, ho: {U32.is_eq(U32.and(j1, 1), 1) == U32.is_eq(U32.and(j2, 1), 1) : Bool}, hs: {U32.shr(j1) == U32.shr(j2) : U32}) -> {j1 == j2 : U32}:
  match j1 j2:
    case U32{WCon{+b1, +t1}} U32{WCon{+b2, +t2}}:
      +hb = Equal.trans(Bool, b1, U32.is_eq(U32.and(U32{WCon{b1, t1}}, 1), 1), b2,
        Equal.sym(Bool, U32.is_eq(U32.and(U32{WCon{b1, t1}}, 1), 1), b1, u32.odd_bit(b1, t1)),
        Equal.trans(Bool, U32.is_eq(U32.and(U32{WCon{b1, t1}}, 1), 1), U32.is_eq(U32.and(U32{WCon{b2, t2}}, 1), 1), b2, ho, u32.odd_bit(b2, t2)))
      +ht = word.pad_inj(31n, t1, t2, Equal.cong(U32, Word(32n), u => u32.val(u), U32{Word.shr.pad(31n, t1)}, U32{Word.shr.pad(31n, t2)}, hs))
      %hb : {U32{WCon{b1, t1}} == U32{WCon{_, t2}} : U32}
      %ht : {U32{WCon{b1, t1}} == U32{WCon{b1, _}} : U32}
      {==}

def u32.step_ne.go(c: Bool, +k1: U32, +k2: U32, e: {U32.is_eq(U32.shr(U32.sub(k1, 1)), U32.shr(U32.sub(k2, 1))) == c : Bool},
  hne: {U32.is_eq(k1, k2) == False{} : Bool}, ho: {U32.is_eq(U32.and(U32.sub(k1, 1), 1), 1) == U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1) : Bool}) -> {c == False{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      +eq = u32.sub_inj(k1, k2, u32.bits_inj(U32.sub(k1, 1), U32.sub(k2, 1), ho, Q.eq.of(U32.shr(U32.sub(k1, 1)), U32.shr(U32.sub(k2, 1)), e)))
      Np.ft({True{} == False{} : Bool}, Equal.trans(Bool, False{}, U32.is_eq(k1, k1), True{},
        Equal.sym(Bool, U32.is_eq(k1, k1), False{}, (%Equal.sym(U32, k1, k2, eq) : {U32.is_eq(k1, _) == False{} : Bool}; hne)), Q.eq.same(k1)))

def u32.step_ne(+k1: U32, +k2: U32, hne: {U32.is_eq(k1, k2) == False{} : Bool}, ho: {U32.is_eq(U32.and(U32.sub(k1, 1), 1), 1) == U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1) : Bool})
  -> {U32.is_eq(U32.shr(U32.sub(k1, 1)), U32.shr(U32.sub(k2, 1))) == False{} : Bool}:
  u32.step_ne.go(U32.is_eq(U32.shr(U32.sub(k1, 1)), U32.shr(U32.sub(k2, 1))), k1, k2, {==}, hne, ho)

def u32.both_zero(-G: Type, +k1: U32, +k2: U32, h1: {U32.is_zero(k1) == True{} : Bool}, h2: {U32.is_zero(k2) == True{} : Bool}, hne: {U32.is_eq(k1, k2) == False{} : Bool}) -> G:
  +e1 = Q.eq.of(k1, 0, h1)
  +e2 = Q.eq.of(k2, 0, h2)
  Np.ft(G, Equal.trans(Bool, False{}, U32.is_eq(0, 0), True{},
    Equal.sym(Bool, U32.is_eq(0, 0), False{}, (%e2 : {U32.is_eq(0, _) == False{} : Bool}; (%e1 : {U32.is_eq(_, k2) == False{} : Bool}; hne))), {==}))

# Bit-width bound for Tab.get after Tab.set.go (zero Peano arithmetic)
# --------------------------------------------------------------------

# whether all bits of x at index >= d are False
def hi_zero(w: Nat, d: Nat, x: Word(w)) -> Bool:
  match w d x:
    case 0n _ WNil{}:
      True{}
    case 1n+p 0n WCon{False{}, t}:
      hi_zero(p, 0n, t)
    case 1n+_ 0n WCon{True{}, _}:
      False{}
    case 1n+p 1n+q WCon{_, t}:
      hi_zero(p, q, t)

def hi_zero.all(w: Nat, x: Word(w)) -> {hi_zero(w, w, x) == True{} : Bool}:
  match w x:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{_, t}:
      hi_zero.all(p, t)

def hi_zero.zero(w: Nat, x: Word(w), h: {hi_zero(w, 0n, x) == True{} : Bool}) -> {x == Word.zero(w) : Word(w)}:
  match w x:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r}, t, Word.zero(p), hi_zero.zero(p, t, h))
    case 1n+p WCon{True{}, t}:
      Np.ft({WCon{True{}, t} == Word.zero(1n+p) : Word(1n+p)}, h)

def hi_zero.pad(w: Nat, d: Nat, x: Word(w), h: {hi_zero(w, d, x) == True{} : Bool}) -> {hi_zero(1n+w, d, Word.shr.pad(w, x)) == True{} : Bool}:
  match w d x:
    case 0n 0n WNil{}:
      {==}
    case 0n 1n+_ WNil{}:
      {==}
    case 1n+p 0n WCon{False{}, t}:
      hi_zero.pad(p, 0n, t, h)
    case 1n+p 0n WCon{True{}, t}:
      Np.ft({hi_zero(2n+p, 0n, Word.shr.pad(1n+p, WCon{True{}, t})) == True{} : Bool}, h)
    case 1n+p 1n+q WCon{_, t}:
      hi_zero.pad(p, q, t, h)

def hi_zero.shr(w: Nat, d: Nat, x: Word(1n+w), h: {hi_zero(1n+w, 1n+d, x) == True{} : Bool}) -> {hi_zero(1n+w, d, Word.shr(1n+w, x)) == True{} : Bool}:
  match x:
    case WCon{_, t}:
      hi_zero.pad(w, d, t, h)

def word.sub_zero(w: Nat, x: Word(w)) -> {Word.adc(w, x, Word.zero(w), True{}, True{}) == x : Word(w)}:
  match w x:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r}, Word.adc(p, t, Word.zero(p), True{}, True{}), t, word.sub_zero(p, t))
    case 1n++p WCon{True{}, +t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{True{}, r}, Word.adc(p, t, Word.zero(p), True{}, True{}), t, word.sub_zero(p, t))

def word.is_z(w: Nat, x: Word(w)) -> Bool:
  match w x:
    case 0n WNil{}:
      True{}
    case 1n+p WCon{False{}, t}:
      word.is_z(p, t)
    case 1n+_ WCon{True{}, _}:
      False{}

def word.is_z.zero(w: Nat) -> {word.is_z(w, Word.zero(w)) == True{} : Bool}:
  match w:
    case 0n:
      {==}
    case 1n+p:
      word.is_z.zero(p)

def word.is_z.eq(w: Nat, x: Word(w), h: {word.is_z(w, x) == True{} : Bool}) -> {x == Word.zero(w) : Word(w)}:
  match w x:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r}, t, Word.zero(p), word.is_z.eq(p, t, h))
    case 1n+p WCon{True{}, t}:
      Np.ft({WCon{True{}, t} == Word.zero(1n+p) : Word(1n+p)}, h)

def hi_zero.dec(w: Nat, d: Nat, x: Word(w), h: {hi_zero(w, d, x) == True{} : Bool}, hz: {word.is_z(w, x) == False{} : Bool}) -> {hi_zero(w, d, Word.adc(w, x, Word.zero(w), True{}, False{})) == True{} : Bool}:
  match w d x:
    case 0n _ WNil{}:
      Np.ft({True{} == True{} : Bool}, Equal.sym(Bool, True{}, False{}, hz))
    case 1n++p 0n WCon{False{}, +t}:
      +ez = hi_zero.zero(p, t, h)
      Np.ft({hi_zero(1n+p, 0n, Word.adc(1n+p, WCon{False{}, t}, Word.zero(1n+p), True{}, False{})) == True{} : Bool},
        Equal.trans(Bool, False{}, word.is_z(p, Word.zero(p)), True{},
          Equal.sym(Bool, word.is_z(p, Word.zero(p)), False{}, (%ez : {word.is_z(p, _) == False{} : Bool}; hz)),
          word.is_z.zero(p)))
    case 1n+p 0n WCon{True{}, t}:
      Np.ft({hi_zero(1n+p, 0n, Word.adc(1n+p, WCon{True{}, t}, Word.zero(1n+p), True{}, False{})) == True{} : Bool}, h)
    case 1n+p 1n+q WCon{True{}, +t}:
      %Equal.sym(Word(p), Word.adc(p, t, Word.zero(p), True{}, True{}), t, word.sub_zero(p, t)) : {hi_zero(p, q, _) == True{} : Bool}
      h
    case 1n+p 1n+q WCon{False{}, t}:
      hi_zero.dec(p, q, t, h, hz)

def hi_zero.sub1(w: Nat, d: Nat, x: Word(1n+w), h: {hi_zero(1n+w, 1n+d, x) == True{} : Bool}, hz: {word.is_z(1n+w, x) == False{} : Bool}) -> {hi_zero(1n+w, 1n+d, Word.sub(1n+w, x, N.from(1n+w, 1n))) == True{} : Bool}:
  match x:
    case WCon{True{}, +t}:
      %Equal.sym(Word(w), Word.adc(w, t, Word.zero(w), True{}, True{}), t, word.sub_zero(w, t)) : {hi_zero(w, d, _) == True{} : Bool}
      h
    case WCon{False{}, t}:
      hi_zero.dec(w, d, t, h, hz)

def u32.hi_zero(d: Nat, k: U32) -> Bool:
  match k:
    case U32{x}:
      hi_zero(32n, d, x)

def u32.not_z.go(b: Bool, +x: Word(32n), e: {word.is_z(32n, x) == b : Bool}, hz: {U32.is_zero(U32{x}) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +eq = word.is_z.eq(32n, x, e)
      Np.ft({True{} == False{} : Bool}, Equal.sym(Bool, True{}, False{}, (%eq : {U32.is_zero(U32{_}) == False{} : Bool}; hz)))

def u32.hi_zero.step(k: U32, +d: Nat, h: {u32.hi_zero(1n+d, k) == True{} : Bool}, hz: {U32.is_zero(k) == False{} : Bool}) -> {u32.hi_zero(d, U32.shr(U32.sub(k, 1))) == True{} : Bool}:
  match k:
    case U32{+x}:
      hi_zero.shr(31n, d, Word.sub(32n, x, N.from(32n, 1n)), hi_zero.sub1(31n, d, x, h, u32.not_z.go(word.is_z(32n, x), x, {==}, hz)))

def u32.hi_zero.zero(k: U32, h: {u32.hi_zero(0n, k) == True{} : Bool}) -> {U32.is_zero(k) == True{} : Bool}:
  match k:
    case U32{+x}:
      %Equal.sym(Word(32n), x, Word.zero(32n), hi_zero.zero(32n, x, h)) : {U32.is_zero(U32{_}) == True{} : Bool}
      {==}

# T.Tab structural laws
# ---------------------

def get.same.if(-V: Data, z: Bool, o: Bool, +v: Maybe<&2, V>, +l: T.Tab<V>, +r: T.Tab<V>, +k: U32, +x: Maybe<&2, V>,
  +ez: {U32.is_zero(k) == z : Bool}, eo: {U32.is_eq(U32.and(U32.sub(k, 1), 1), 1) == o : Bool},
  +p: Nat, ih: @+tt: T.Tab<V> -> @+kk: U32 -> @hzz: {U32.is_zero(k) == False{} : Bool} -> @ekk: {kk == U32.shr(U32.sub(k, 1)) : U32} -> {T.Tab.get(V, T.Tab.set.go(V, p, tt, kk, x), kk) == x : Maybe<&2, V>})
  -> {T.Tab.get(V, T.Tab.set.if(V, z, o, u => T.Bin{x, l, r}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k, 1)), x), r}, u => T.Bin{v, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k, 1)), x)}), k) == x : Maybe<&2, V>}:
  match z o:
    case True{} _:
      %Equal.sym(Bool, U32.is_zero(k), True{}, ez) : {T.Tab.get.if(V, _, U32.is_eq(U32.and(U32.sub(k, 1), 1), 1), x, u => T.Tab.get(V, l, U32.shr(U32.sub(k, 1))), u => T.Tab.get(V, r, U32.shr(U32.sub(k, 1)))) == x : Maybe<&2, V>}
      {==}
    case False{} False{}:
      %Equal.sym(Bool, U32.is_zero(k), False{}, ez) : {T.Tab.get.if(V, _, U32.is_eq(U32.and(U32.sub(k, 1), 1), 1), v, u => T.Tab.get(V, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k, 1)), x), U32.shr(U32.sub(k, 1))), u => T.Tab.get(V, r, U32.shr(U32.sub(k, 1)))) == x : Maybe<&2, V>}
      %Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(k, 1), 1), 1), False{}, eo) : {T.Tab.get.if(V, False{}, _, v, u => T.Tab.get(V, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k, 1)), x), U32.shr(U32.sub(k, 1))), u => T.Tab.get(V, r, U32.shr(U32.sub(k, 1)))) == x : Maybe<&2, V>}
      ih(l, U32.shr(U32.sub(k, 1)), ez, {==})
    case False{} True{}:
      %Equal.sym(Bool, U32.is_zero(k), False{}, ez) : {T.Tab.get.if(V, _, U32.is_eq(U32.and(U32.sub(k, 1), 1), 1), v, u => T.Tab.get(V, l, U32.shr(U32.sub(k, 1))), u => T.Tab.get(V, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k, 1)), x), U32.shr(U32.sub(k, 1)))) == x : Maybe<&2, V>}
      %Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(k, 1), 1), 1), True{}, eo) : {T.Tab.get.if(V, False{}, _, v, u => T.Tab.get(V, l, U32.shr(U32.sub(k, 1))), u => T.Tab.get(V, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k, 1)), x), U32.shr(U32.sub(k, 1)))) == x : Maybe<&2, V>}
      ih(r, U32.shr(U32.sub(k, 1)), ez, {==})

def tab.get.same.go(-V: Data, d: Nat, t: T.Tab<V>, +k: U32, +x: Maybe<&2, V>, +hb: {u32.hi_zero(d, k) == True{} : Bool})
  -> {T.Tab.get(V, T.Tab.set.go(V, 1n+d, t, k, x), k) == x : Maybe<&2, V>}:
  match d t:
    case 0n T.Tip{}:
      get.same.if(V, U32.is_zero(k), U32.is_eq(U32.and(U32.sub(k, 1), 1), 1), None{}, T.Tip{}, T.Tip{}, k, x, {==}, {==}, 0n,
        +tt => +kk => hzz => ekk => Np.ft({T.Tab.get(V, T.Tab.set.go(V, 0n, tt, kk, x), kk) == x : Maybe<&2, V>},
          Equal.trans(Bool, False{}, U32.is_zero(k), True{}, Equal.sym(Bool, U32.is_zero(k), False{}, hzz), u32.hi_zero.zero(k, hb))))
    case 0n T.Bin{+v, +l, +r}:
      get.same.if(V, U32.is_zero(k), U32.is_eq(U32.and(U32.sub(k, 1), 1), 1), v, l, r, k, x, {==}, {==}, 0n,
        +tt => +kk => hzz => ekk => Np.ft({T.Tab.get(V, T.Tab.set.go(V, 0n, tt, kk, x), kk) == x : Maybe<&2, V>},
          Equal.trans(Bool, False{}, U32.is_zero(k), True{}, Equal.sym(Bool, U32.is_zero(k), False{}, hzz), u32.hi_zero.zero(k, hb))))
    case 1n++p T.Tip{}:
      get.same.if(V, U32.is_zero(k), U32.is_eq(U32.and(U32.sub(k, 1), 1), 1), None{}, T.Tip{}, T.Tip{}, k, x, {==}, {==}, 1n+p,
        +tt => +kk => hzz => ekk => (%Equal.sym(U32, kk, U32.shr(U32.sub(k, 1)), ekk) : {T.Tab.get(V, T.Tab.set.go(V, 1n+p, tt, _, x), _) == x : Maybe<&2, V>}; tab.get.same.go(V, p, tt, U32.shr(U32.sub(k, 1)), x, u32.hi_zero.step(k, p, hb, hzz))))
    case 1n++p T.Bin{+v, +l, +r}:
      get.same.if(V, U32.is_zero(k), U32.is_eq(U32.and(U32.sub(k, 1), 1), 1), v, l, r, k, x, {==}, {==}, 1n+p,
        +tt => +kk => hzz => ekk => (%Equal.sym(U32, kk, U32.shr(U32.sub(k, 1)), ekk) : {T.Tab.get(V, T.Tab.set.go(V, 1n+p, tt, _, x), _) == x : Maybe<&2, V>}; tab.get.same.go(V, p, tt, U32.shr(U32.sub(k, 1)), x, u32.hi_zero.step(k, p, hb, hzz))))

def hi_zero.succ(w: Nat, d: Nat, x: Word(w), h: {hi_zero(w, d, x) == True{} : Bool}) -> {hi_zero(w, 1n+d, x) == True{} : Bool}:
  match w d x:
    case 0n _ WNil{}:
      {==}
    case 1n+p 0n WCon{False{}, t}:
      h
    case 1n+p 0n WCon{True{}, t}:
      Np.ft({hi_zero(1n+p, 1n, WCon{True{}, t}) == True{} : Bool}, h)
    case 1n+p 1n+q WCon{_, t}:
      hi_zero.succ(p, q, t, h)

def tab.get.same(-V: Data, t: T.Tab<V>, +k: U32, +x: Maybe<&2, V>) -> {T.Tab.get(V, T.Tab.set.go(V, 34n, t, k, x), k) == x : Maybe<&2, V>}:
  match k:
    case U32{+w}:
      tab.get.same.go(V, 33n, t, U32{w}, x, hi_zero.succ(32n, 32n, w, hi_zero.all(32n, w)))

def tab.put.same(-V: Data, t: T.Tab<V>, +k: U32, +x: V) -> {T.Tab.get(V, T.Tab.put(V, t, k, x), k) == Some{x} : Maybe<&2, V>}:
  tab.get.same(V, t, k, Some{x})

def get.other.if(-V: Data, z1: Bool, o1: Bool, z2: Bool, o2: Bool, +p: Nat, +v: Maybe<&2, V>, +l: T.Tab<V>, +r: T.Tab<V>, +k1: U32, +k2: U32, +x: Maybe<&2, V>,
  ez1: {U32.is_zero(k1) == z1 : Bool}, eo1: {U32.is_eq(U32.and(U32.sub(k1, 1), 1), 1) == o1 : Bool},
  ez2: {U32.is_zero(k2) == z2 : Bool}, +eo2: {U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1) == o2 : Bool},
  hne: {U32.is_eq(k1, k2) == False{} : Bool},
  ih: @+tt: T.Tab<V> -> @+a: U32 -> @+b: U32 -> @hn: {U32.is_eq(a, b) == False{} : Bool} -> {T.Tab.get(V, T.Tab.set.go(V, p, tt, a, x), b) == T.Tab.get(V, tt, b) : Maybe<&2, V>})
  -> {T.Tab.get(V, T.Tab.set.if(V, z1, o1, u => T.Bin{x, l, r}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), r}, u => T.Bin{v, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x)}), k2) == T.Tab.get(V, T.Bin{v, l, r}, k2) : Maybe<&2, V>}:
  match z1 o1 z2 o2:
    case True{} _ True{} _:
      u32.both_zero({T.Tab.get(V, T.Bin{x, l, r}, k2) == T.Tab.get(V, T.Bin{v, l, r}, k2) : Maybe<&2, V>}, k1, k2, ez1, ez2, hne)
    case True{} _ False{} False{}:
      %Equal.sym(Bool, U32.is_zero(k2), False{}, ez2) : {T.Tab.get.if(V, _, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), x, u => T.Tab.get(V, l, U32.shr(U32.sub(k2, 1))), u => T.Tab.get(V, r, U32.shr(U32.sub(k2, 1)))) == T.Tab.get.if(V, _, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), v, u => T.Tab.get(V, l, U32.shr(U32.sub(k2, 1))), u => T.Tab.get(V, r, U32.shr(U32.sub(k2, 1)))) : Maybe<&2, V>}
      %Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), False{}, eo2) : {T.Tab.get.if(V, False{}, _, x, u => T.Tab.get(V, l, U32.shr(U32.sub(k2, 1))), u => T.Tab.get(V, r, U32.shr(U32.sub(k2, 1)))) == T.Tab.get.if(V, False{}, _, v, u => T.Tab.get(V, l, U32.shr(U32.sub(k2, 1))), u => T.Tab.get(V, r, U32.shr(U32.sub(k2, 1)))) : Maybe<&2, V>}
      {==}
    case True{} _ False{} True{}:
      %Equal.sym(Bool, U32.is_zero(k2), False{}, ez2) : {T.Tab.get.if(V, _, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), x, u => T.Tab.get(V, l, U32.shr(U32.sub(k2, 1))), u => T.Tab.get(V, r, U32.shr(U32.sub(k2, 1)))) == T.Tab.get.if(V, _, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), v, u => T.Tab.get(V, l, U32.shr(U32.sub(k2, 1))), u => T.Tab.get(V, r, U32.shr(U32.sub(k2, 1)))) : Maybe<&2, V>}
      %Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), True{}, eo2) : {T.Tab.get.if(V, False{}, _, x, u => T.Tab.get(V, l, U32.shr(U32.sub(k2, 1))), u => T.Tab.get(V, r, U32.shr(U32.sub(k2, 1)))) == T.Tab.get.if(V, False{}, _, v, u => T.Tab.get(V, l, U32.shr(U32.sub(k2, 1))), u => T.Tab.get(V, r, U32.shr(U32.sub(k2, 1)))) : Maybe<&2, V>}
      {==}
    case False{} False{} True{} _:
      %Equal.sym(Bool, U32.is_zero(k2), True{}, ez2) : {T.Tab.get.if(V, _, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), v, u => T.Tab.get(V, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), U32.shr(U32.sub(k2, 1))), u => T.Tab.get(V, r, U32.shr(U32.sub(k2, 1)))) == T.Tab.get.if(V, _, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), v, u => T.Tab.get(V, l, U32.shr(U32.sub(k2, 1))), u => T.Tab.get(V, r, U32.shr(U32.sub(k2, 1)))) : Maybe<&2, V>}
      {==}
    case False{} False{} False{} True{}:
      %Equal.sym(Bool, U32.is_zero(k2), False{}, ez2) : {T.Tab.get.if(V, _, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), v, u => T.Tab.get(V, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), U32.shr(U32.sub(k2, 1))), u => T.Tab.get(V, r, U32.shr(U32.sub(k2, 1)))) == T.Tab.get.if(V, _, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), v, u => T.Tab.get(V, l, U32.shr(U32.sub(k2, 1))), u => T.Tab.get(V, r, U32.shr(U32.sub(k2, 1)))) : Maybe<&2, V>}
      %Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), True{}, eo2) : {T.Tab.get.if(V, False{}, _, v, u => T.Tab.get(V, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), U32.shr(U32.sub(k2, 1))), u => T.Tab.get(V, r, U32.shr(U32.sub(k2, 1)))) == T.Tab.get.if(V, False{}, _, v, u => T.Tab.get(V, l, U32.shr(U32.sub(k2, 1))), u => T.Tab.get(V, r, U32.shr(U32.sub(k2, 1)))) : Maybe<&2, V>}
      {==}
    case False{} False{} False{} False{}:
      %Equal.sym(Bool, U32.is_zero(k2), False{}, ez2) : {T.Tab.get.if(V, _, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), v, u => T.Tab.get(V, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), U32.shr(U32.sub(k2, 1))), u => T.Tab.get(V, r, U32.shr(U32.sub(k2, 1)))) == T.Tab.get.if(V, _, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), v, u => T.Tab.get(V, l, U32.shr(U32.sub(k2, 1))), u => T.Tab.get(V, r, U32.shr(U32.sub(k2, 1)))) : Maybe<&2, V>}
      %Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), False{}, eo2) : {T.Tab.get.if(V, False{}, _, v, u => T.Tab.get(V, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), U32.shr(U32.sub(k2, 1))), u => T.Tab.get(V, r, U32.shr(U32.sub(k2, 1)))) == T.Tab.get.if(V, False{}, _, v, u => T.Tab.get(V, l, U32.shr(U32.sub(k2, 1))), u => T.Tab.get(V, r, U32.shr(U32.sub(k2, 1)))) : Maybe<&2, V>}
      ih(l, U32.shr(U32.sub(k1, 1)), U32.shr(U32.sub(k2, 1)), u32.step_ne(k1, k2, hne, Equal.trans(Bool, U32.is_eq(U32.and(U32.sub(k1, 1), 1), 1), False{}, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), eo1, Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), False{}, eo2))))
    case False{} True{} True{} _:
      %Equal.sym(Bool, U32.is_zero(k2), True{}, ez2) : {T.Tab.get.if(V, _, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), v, u => T.Tab.get(V, l, U32.shr(U32.sub(k2, 1))), u => T.Tab.get(V, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x), U32.shr(U32.sub(k2, 1)))) == T.Tab.get.if(V, _, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), v, u => T.Tab.get(V, l, U32.shr(U32.sub(k2, 1))), u => T.Tab.get(V, r, U32.shr(U32.sub(k2, 1)))) : Maybe<&2, V>}
      {==}
    case False{} True{} False{} False{}:
      %Equal.sym(Bool, U32.is_zero(k2), False{}, ez2) : {T.Tab.get.if(V, _, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), v, u => T.Tab.get(V, l, U32.shr(U32.sub(k2, 1))), u => T.Tab.get(V, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x), U32.shr(U32.sub(k2, 1)))) == T.Tab.get.if(V, _, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), v, u => T.Tab.get(V, l, U32.shr(U32.sub(k2, 1))), u => T.Tab.get(V, r, U32.shr(U32.sub(k2, 1)))) : Maybe<&2, V>}
      %Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), False{}, eo2) : {T.Tab.get.if(V, False{}, _, v, u => T.Tab.get(V, l, U32.shr(U32.sub(k2, 1))), u => T.Tab.get(V, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x), U32.shr(U32.sub(k2, 1)))) == T.Tab.get.if(V, False{}, _, v, u => T.Tab.get(V, l, U32.shr(U32.sub(k2, 1))), u => T.Tab.get(V, r, U32.shr(U32.sub(k2, 1)))) : Maybe<&2, V>}
      {==}
    case False{} True{} False{} True{}:
      %Equal.sym(Bool, U32.is_zero(k2), False{}, ez2) : {T.Tab.get.if(V, _, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), v, u => T.Tab.get(V, l, U32.shr(U32.sub(k2, 1))), u => T.Tab.get(V, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x), U32.shr(U32.sub(k2, 1)))) == T.Tab.get.if(V, _, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), v, u => T.Tab.get(V, l, U32.shr(U32.sub(k2, 1))), u => T.Tab.get(V, r, U32.shr(U32.sub(k2, 1)))) : Maybe<&2, V>}
      %Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), True{}, eo2) : {T.Tab.get.if(V, False{}, _, v, u => T.Tab.get(V, l, U32.shr(U32.sub(k2, 1))), u => T.Tab.get(V, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x), U32.shr(U32.sub(k2, 1)))) == T.Tab.get.if(V, False{}, _, v, u => T.Tab.get(V, l, U32.shr(U32.sub(k2, 1))), u => T.Tab.get(V, r, U32.shr(U32.sub(k2, 1)))) : Maybe<&2, V>}
      ih(r, U32.shr(U32.sub(k1, 1)), U32.shr(U32.sub(k2, 1)), u32.step_ne(k1, k2, hne, Equal.trans(Bool, U32.is_eq(U32.and(U32.sub(k1, 1), 1), 1), True{}, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), eo1, Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), True{}, eo2))))

def tab.get.tip_bin.go(-V: Data, z: Bool, o: Bool) -> {T.Tab.get.if(V, z, o, None{}, u => None{}, u => None{}) == None{} : Maybe<&2, V>}:
  match z o:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def tab.get.tip_bin(-V: Data, +k: U32) -> {T.Tab.get(V, T.Bin{None{}, T.Tip{}, T.Tip{}}, k) == None{} : Maybe<&2, V>}:
  tab.get.tip_bin.go(V, U32.is_zero(k), U32.is_eq(U32.and(U32.sub(k, 1), 1), 1))

def tab.get.other(-V: Data, n: Nat, t: T.Tab<V>, +k1: U32, +k2: U32, +x: Maybe<&2, V>, hne: {U32.is_eq(k1, k2) == False{} : Bool})
  -> {T.Tab.get(V, T.Tab.set.go(V, n, t, k1, x), k2) == T.Tab.get(V, t, k2) : Maybe<&2, V>}:
  match n t:
    case 0n _:
      {==}
    case 1n++p T.Tip{}:
      Equal.trans(Maybe<&2, V>, T.Tab.get(V, T.Tab.set.go(V, 1n+p, T.Tip{}, k1, x), k2), T.Tab.get(V, T.Bin{None{}, T.Tip{}, T.Tip{}}, k2), None{},
        get.other.if(V, U32.is_zero(k1), U32.is_eq(U32.and(U32.sub(k1, 1), 1), 1), U32.is_zero(k2), U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), p, None{}, T.Tip{}, T.Tip{}, k1, k2, x, {==}, {==}, {==}, {==}, hne,
          +tt => +a => +b => hn => tab.get.other(V, p, tt, a, b, x, hn)),
        tab.get.tip_bin(V, k2))
    case 1n++p T.Bin{+v, +l, +r}:
      get.other.if(V, U32.is_zero(k1), U32.is_eq(U32.and(U32.sub(k1, 1), 1), 1), U32.is_zero(k2), U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), p, v, l, r, k1, k2, x, {==}, {==}, {==}, {==}, hne,
        +tt => +a => +b => hn => tab.get.other(V, p, tt, a, b, x, hn))

def tab.put.other(-V: Data, t: T.Tab<V>, +k1: U32, +k2: U32, +x: V, hne: {U32.is_eq(k1, k2) == False{} : Bool})
  -> {T.Tab.get(V, T.Tab.put(V, t, k1, x), k2) == T.Tab.get(V, t, k2) : Maybe<&2, V>}:
  tab.get.other(V, 34n, t, k1, k2, Some{x}, hne)

def set.comm.if(-V: Data, z1: Bool, o1: Bool, z2: Bool, o2: Bool, +p: Nat, +v: Maybe<&2, V>, +l: T.Tab<V>, +r: T.Tab<V>, +k1: U32, +k2: U32, +x: Maybe<&2, V>, +y: Maybe<&2, V>,
  ez1: {U32.is_zero(k1) == z1 : Bool}, +eo1: {U32.is_eq(U32.and(U32.sub(k1, 1), 1), 1) == o1 : Bool},
  ez2: {U32.is_zero(k2) == z2 : Bool}, +eo2: {U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1) == o2 : Bool},
  hne: {U32.is_eq(k1, k2) == False{} : Bool},
  ih: @+tt: T.Tab<V> -> @+a: U32 -> @+b: U32 -> @hn: {U32.is_eq(a, b) == False{} : Bool} -> {T.Tab.set.go(V, p, T.Tab.set.go(V, p, tt, a, x), b, y) == T.Tab.set.go(V, p, T.Tab.set.go(V, p, tt, b, y), a, x) : T.Tab<V>})
  -> {T.Tab.set.go(V, 1n+p, T.Tab.set.if(V, z1, o1, u => T.Bin{x, l, r}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), r}, u => T.Bin{v, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x)}), k2, y) ==
      T.Tab.set.go(V, 1n+p, T.Tab.set.if(V, z2, o2, u => T.Bin{y, l, r}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), r}, u => T.Bin{v, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)}), k1, x) : T.Tab<V>}:
  match z1 o1 z2 o2:
    case True{} _ True{} _:
      u32.both_zero({T.Tab.set.go(V, 1n+p, T.Bin{x, l, r}, k2, y) == T.Tab.set.go(V, 1n+p, T.Bin{y, l, r}, k1, x) : T.Tab<V>}, k1, k2, ez1, ez2, hne)
    case True{} _ False{} False{}:
      %Equal.sym(Bool, U32.is_zero(k2), False{}, ez2) : {T.Tab.set.if(V, _, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), u => T.Bin{y, l, r}, u => T.Bin{x, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), r}, u => T.Bin{x, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)}) == T.Tab.set.go(V, 1n+p, T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), r}, k1, x) : T.Tab<V>}
      %Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), False{}, eo2) : {T.Tab.set.if(V, False{}, _, u => T.Bin{y, l, r}, u => T.Bin{x, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), r}, u => T.Bin{x, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)}) == T.Tab.set.go(V, 1n+p, T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), r}, k1, x) : T.Tab<V>}
      %Equal.sym(Bool, U32.is_zero(k1), True{}, ez1) : {T.Bin{x, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), r} == T.Tab.set.if(V, _, U32.is_eq(U32.and(U32.sub(k1, 1), 1), 1), u => T.Bin{x, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), r}, u => T.Bin{v, T.Tab.set.go(V, p, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), U32.shr(U32.sub(k1, 1)), x), r}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x)}) : T.Tab<V>}
      {==}
    case True{} _ False{} True{}:
      %Equal.sym(Bool, U32.is_zero(k2), False{}, ez2) : {T.Tab.set.if(V, _, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), u => T.Bin{y, l, r}, u => T.Bin{x, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), r}, u => T.Bin{x, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)}) == T.Tab.set.go(V, 1n+p, T.Bin{v, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)}, k1, x) : T.Tab<V>}
      %Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), True{}, eo2) : {T.Tab.set.if(V, False{}, _, u => T.Bin{y, l, r}, u => T.Bin{x, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), r}, u => T.Bin{x, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)}) == T.Tab.set.go(V, 1n+p, T.Bin{v, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)}, k1, x) : T.Tab<V>}
      %Equal.sym(Bool, U32.is_zero(k1), True{}, ez1) : {T.Bin{x, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)} == T.Tab.set.if(V, _, U32.is_eq(U32.and(U32.sub(k1, 1), 1), 1), u => T.Bin{x, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)}, u => T.Bin{v, l, T.Tab.set.go(V, p, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y), U32.shr(U32.sub(k1, 1)), x)}) : T.Tab<V>}
      {==}
    case False{} False{} True{} _:
      %Equal.sym(Bool, U32.is_zero(k2), True{}, ez2) : {T.Tab.set.if(V, _, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), u => T.Bin{y, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), r}, u => T.Bin{v, T.Tab.set.go(V, p, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), U32.shr(U32.sub(k2, 1)), y), r}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)}) == T.Tab.set.go(V, 1n+p, T.Bin{y, l, r}, k1, x) : T.Tab<V>}
      %Equal.sym(Bool, U32.is_zero(k1), False{}, ez1) : {T.Bin{y, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), r} == T.Tab.set.if(V, _, U32.is_eq(U32.and(U32.sub(k1, 1), 1), 1), u => T.Bin{x, l, r}, u => T.Bin{y, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), r}, u => T.Bin{y, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x)}) : T.Tab<V>}
      %Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(k1, 1), 1), 1), False{}, eo1) : {T.Bin{y, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), r} == T.Tab.set.if(V, False{}, _, u => T.Bin{x, l, r}, u => T.Bin{y, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), r}, u => T.Bin{y, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x)}) : T.Tab<V>}
      {==}
    case False{} True{} True{} _:
      %Equal.sym(Bool, U32.is_zero(k2), True{}, ez2) : {T.Tab.set.if(V, _, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), u => T.Bin{y, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x)}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x)}, u => T.Bin{v, l, T.Tab.set.go(V, p, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x), U32.shr(U32.sub(k2, 1)), y)}) == T.Tab.set.go(V, 1n+p, T.Bin{y, l, r}, k1, x) : T.Tab<V>}
      %Equal.sym(Bool, U32.is_zero(k1), False{}, ez1) : {T.Bin{y, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x)} == T.Tab.set.if(V, _, U32.is_eq(U32.and(U32.sub(k1, 1), 1), 1), u => T.Bin{x, l, r}, u => T.Bin{y, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), r}, u => T.Bin{y, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x)}) : T.Tab<V>}
      %Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(k1, 1), 1), 1), True{}, eo1) : {T.Bin{y, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x)} == T.Tab.set.if(V, False{}, _, u => T.Bin{x, l, r}, u => T.Bin{y, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), r}, u => T.Bin{y, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x)}) : T.Tab<V>}
      {==}
    case False{} False{} False{} True{}:
      %Equal.sym(Bool, U32.is_zero(k2), False{}, ez2) : {T.Tab.set.if(V, _, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), u => T.Bin{y, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), r}, u => T.Bin{v, T.Tab.set.go(V, p, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), U32.shr(U32.sub(k2, 1)), y), r}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)}) == T.Tab.set.go(V, 1n+p, T.Bin{v, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)}, k1, x) : T.Tab<V>}
      %Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), True{}, eo2) : {T.Tab.set.if(V, False{}, _, u => T.Bin{y, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), r}, u => T.Bin{v, T.Tab.set.go(V, p, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), U32.shr(U32.sub(k2, 1)), y), r}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)}) == T.Tab.set.go(V, 1n+p, T.Bin{v, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)}, k1, x) : T.Tab<V>}
      %Equal.sym(Bool, U32.is_zero(k1), False{}, ez1) : {T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)} == T.Tab.set.if(V, _, U32.is_eq(U32.and(U32.sub(k1, 1), 1), 1), u => T.Bin{x, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)}, u => T.Bin{v, l, T.Tab.set.go(V, p, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y), U32.shr(U32.sub(k1, 1)), x)}) : T.Tab<V>}
      %Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(k1, 1), 1), 1), False{}, eo1) : {T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)} == T.Tab.set.if(V, False{}, _, u => T.Bin{x, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)}, u => T.Bin{v, l, T.Tab.set.go(V, p, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y), U32.shr(U32.sub(k1, 1)), x)}) : T.Tab<V>}
      {==}
    case False{} True{} False{} False{}:
      %Equal.sym(Bool, U32.is_zero(k2), False{}, ez2) : {T.Tab.set.if(V, _, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), u => T.Bin{y, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x)}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x)}, u => T.Bin{v, l, T.Tab.set.go(V, p, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x), U32.shr(U32.sub(k2, 1)), y)}) == T.Tab.set.go(V, 1n+p, T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), r}, k1, x) : T.Tab<V>}
      %Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), False{}, eo2) : {T.Tab.set.if(V, False{}, _, u => T.Bin{y, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x)}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x)}, u => T.Bin{v, l, T.Tab.set.go(V, p, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x), U32.shr(U32.sub(k2, 1)), y)}) == T.Tab.set.go(V, 1n+p, T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), r}, k1, x) : T.Tab<V>}
      %Equal.sym(Bool, U32.is_zero(k1), False{}, ez1) : {T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x)} == T.Tab.set.if(V, _, U32.is_eq(U32.and(U32.sub(k1, 1), 1), 1), u => T.Bin{x, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), r}, u => T.Bin{v, T.Tab.set.go(V, p, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), U32.shr(U32.sub(k1, 1)), x), r}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x)}) : T.Tab<V>}
      %Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(k1, 1), 1), 1), True{}, eo1) : {T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x)} == T.Tab.set.if(V, False{}, _, u => T.Bin{x, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), r}, u => T.Bin{v, T.Tab.set.go(V, p, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), U32.shr(U32.sub(k1, 1)), x), r}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x)}) : T.Tab<V>}
      {==}
    case False{} False{} False{} False{}:
      %Equal.sym(Bool, U32.is_zero(k2), False{}, ez2) : {T.Tab.set.if(V, _, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), u => T.Bin{y, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), r}, u => T.Bin{v, T.Tab.set.go(V, p, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), U32.shr(U32.sub(k2, 1)), y), r}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)}) == T.Tab.set.go(V, 1n+p, T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), r}, k1, x) : T.Tab<V>}
      %Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), False{}, eo2) : {T.Tab.set.if(V, False{}, _, u => T.Bin{y, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), r}, u => T.Bin{v, T.Tab.set.go(V, p, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), U32.shr(U32.sub(k2, 1)), y), r}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)}) == T.Tab.set.go(V, 1n+p, T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), r}, k1, x) : T.Tab<V>}
      %Equal.sym(Bool, U32.is_zero(k1), False{}, ez1) : {T.Bin{v, T.Tab.set.go(V, p, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), U32.shr(U32.sub(k2, 1)), y), r} == T.Tab.set.if(V, _, U32.is_eq(U32.and(U32.sub(k1, 1), 1), 1), u => T.Bin{x, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), r}, u => T.Bin{v, T.Tab.set.go(V, p, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), U32.shr(U32.sub(k1, 1)), x), r}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x)}) : T.Tab<V>}
      %Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(k1, 1), 1), 1), False{}, eo1) : {T.Bin{v, T.Tab.set.go(V, p, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), U32.shr(U32.sub(k2, 1)), y), r} == T.Tab.set.if(V, False{}, _, u => T.Bin{x, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), r}, u => T.Bin{v, T.Tab.set.go(V, p, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), U32.shr(U32.sub(k1, 1)), x), r}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x)}) : T.Tab<V>}
      Equal.cong(T.Tab<V>, T.Tab<V>, t => T.Bin{v, t, r}, T.Tab.set.go(V, p, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), U32.shr(U32.sub(k2, 1)), y), T.Tab.set.go(V, p, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), U32.shr(U32.sub(k1, 1)), x),
        ih(l, U32.shr(U32.sub(k1, 1)), U32.shr(U32.sub(k2, 1)), u32.step_ne(k1, k2, hne, Equal.trans(Bool, U32.is_eq(U32.and(U32.sub(k1, 1), 1), 1), False{}, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), eo1, Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), False{}, eo2)))))
    case False{} True{} False{} True{}:
      %Equal.sym(Bool, U32.is_zero(k2), False{}, ez2) : {T.Tab.set.if(V, _, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), u => T.Bin{y, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x)}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x)}, u => T.Bin{v, l, T.Tab.set.go(V, p, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x), U32.shr(U32.sub(k2, 1)), y)}) == T.Tab.set.go(V, 1n+p, T.Bin{v, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)}, k1, x) : T.Tab<V>}
      %Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), True{}, eo2) : {T.Tab.set.if(V, False{}, _, u => T.Bin{y, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x)}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k2, 1)), y), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x)}, u => T.Bin{v, l, T.Tab.set.go(V, p, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x), U32.shr(U32.sub(k2, 1)), y)}) == T.Tab.set.go(V, 1n+p, T.Bin{v, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)}, k1, x) : T.Tab<V>}
      %Equal.sym(Bool, U32.is_zero(k1), False{}, ez1) : {T.Bin{v, l, T.Tab.set.go(V, p, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x), U32.shr(U32.sub(k2, 1)), y)} == T.Tab.set.if(V, _, U32.is_eq(U32.and(U32.sub(k1, 1), 1), 1), u => T.Bin{x, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)}, u => T.Bin{v, l, T.Tab.set.go(V, p, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y), U32.shr(U32.sub(k1, 1)), x)}) : T.Tab<V>}
      %Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(k1, 1), 1), 1), True{}, eo1) : {T.Bin{v, l, T.Tab.set.go(V, p, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x), U32.shr(U32.sub(k2, 1)), y)} == T.Tab.set.if(V, False{}, _, u => T.Bin{x, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k1, 1)), x), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y)}, u => T.Bin{v, l, T.Tab.set.go(V, p, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y), U32.shr(U32.sub(k1, 1)), x)}) : T.Tab<V>}
      Equal.cong(T.Tab<V>, T.Tab<V>, t => T.Bin{v, l, t}, T.Tab.set.go(V, p, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k1, 1)), x), U32.shr(U32.sub(k2, 1)), y), T.Tab.set.go(V, p, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k2, 1)), y), U32.shr(U32.sub(k1, 1)), x),
        ih(r, U32.shr(U32.sub(k1, 1)), U32.shr(U32.sub(k2, 1)), u32.step_ne(k1, k2, hne, Equal.trans(Bool, U32.is_eq(U32.and(U32.sub(k1, 1), 1), 1), True{}, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), eo1, Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), True{}, eo2)))))

def tab.set.comm(-V: Data, n: Nat, t: T.Tab<V>, +k1: U32, +k2: U32, +x: Maybe<&2, V>, +y: Maybe<&2, V>, hne: {U32.is_eq(k1, k2) == False{} : Bool})
  -> {T.Tab.set.go(V, n, T.Tab.set.go(V, n, t, k1, x), k2, y) == T.Tab.set.go(V, n, T.Tab.set.go(V, n, t, k2, y), k1, x) : T.Tab<V>}:
  match n t:
    case 0n _:
      {==}
    case 1n++p T.Tip{}:
      set.comm.if(V, U32.is_zero(k1), U32.is_eq(U32.and(U32.sub(k1, 1), 1), 1), U32.is_zero(k2), U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), p, None{}, T.Tip{}, T.Tip{}, k1, k2, x, y, {==}, {==}, {==}, {==}, hne,
        +tt => +a => +b => hn => tab.set.comm(V, p, tt, a, b, x, y, hn))
    case 1n++p T.Bin{+v, +l, +r}:
      set.comm.if(V, U32.is_zero(k1), U32.is_eq(U32.and(U32.sub(k1, 1), 1), 1), U32.is_zero(k2), U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1), p, v, l, r, k1, k2, x, y, {==}, {==}, {==}, {==}, hne,
        +tt => +a => +b => hn => tab.set.comm(V, p, tt, a, b, x, y, hn))

def tab.put.comm(-V: Data, t: T.Tab<V>, +k1: U32, +k2: U32, +x: V, +y: V, hne: {U32.is_eq(k1, k2) == False{} : Bool})
  -> {T.Tab.put(V, T.Tab.put(V, t, k1, x), k2, y) == T.Tab.put(V, T.Tab.put(V, t, k2, y), k1, x) : T.Tab<V>}:
  tab.set.comm(V, 34n, t, k1, k2, Some{x}, Some{y}, hne)

def set.same.if(-V: Data, z: Bool, o: Bool, +p: Nat, +v: Maybe<&2, V>, +l: T.Tab<V>, +r: T.Tab<V>, +k: U32, +x: Maybe<&2, V>, +y: Maybe<&2, V>,
  ez: {U32.is_zero(k) == z : Bool}, eo: {U32.is_eq(U32.and(U32.sub(k, 1), 1), 1) == o : Bool},
  ih: @+tt: T.Tab<V> -> @+a: U32 -> {T.Tab.set.go(V, p, T.Tab.set.go(V, p, tt, a, x), a, y) == T.Tab.set.go(V, p, tt, a, y) : T.Tab<V>})
  -> {T.Tab.set.go(V, 1n+p, T.Tab.set.if(V, z, o, u => T.Bin{x, l, r}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k, 1)), x), r}, u => T.Bin{v, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k, 1)), x)}), k, y) ==
      T.Tab.set.if(V, z, o, u => T.Bin{y, l, r}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k, 1)), y), r}, u => T.Bin{v, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k, 1)), y)}) : T.Tab<V>}:
  match z o:
    case True{} _:
      %Equal.sym(Bool, U32.is_zero(k), True{}, ez) : {T.Tab.set.if(V, _, U32.is_eq(U32.and(U32.sub(k, 1), 1), 1), u => T.Bin{y, l, r}, u => T.Bin{x, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k, 1)), y), r}, u => T.Bin{x, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k, 1)), y)}) == T.Bin{y, l, r} : T.Tab<V>}
      {==}
    case False{} False{}:
      %Equal.sym(Bool, U32.is_zero(k), False{}, ez) : {T.Tab.set.if(V, _, U32.is_eq(U32.and(U32.sub(k, 1), 1), 1), u => T.Bin{y, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k, 1)), x), r}, u => T.Bin{v, T.Tab.set.go(V, p, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k, 1)), x), U32.shr(U32.sub(k, 1)), y), r}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k, 1)), x), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k, 1)), y)}) == T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k, 1)), y), r} : T.Tab<V>}
      %Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(k, 1), 1), 1), False{}, eo) : {T.Tab.set.if(V, False{}, _, u => T.Bin{y, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k, 1)), x), r}, u => T.Bin{v, T.Tab.set.go(V, p, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k, 1)), x), U32.shr(U32.sub(k, 1)), y), r}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k, 1)), x), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k, 1)), y)}) == T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k, 1)), y), r} : T.Tab<V>}
      Equal.cong(T.Tab<V>, T.Tab<V>, t => T.Bin{v, t, r}, T.Tab.set.go(V, p, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k, 1)), x), U32.shr(U32.sub(k, 1)), y), T.Tab.set.go(V, p, l, U32.shr(U32.sub(k, 1)), y), ih(l, U32.shr(U32.sub(k, 1))))
    case False{} True{}:
      %Equal.sym(Bool, U32.is_zero(k), False{}, ez) : {T.Tab.set.if(V, _, U32.is_eq(U32.and(U32.sub(k, 1), 1), 1), u => T.Bin{y, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k, 1)), x)}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k, 1)), y), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k, 1)), x)}, u => T.Bin{v, l, T.Tab.set.go(V, p, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k, 1)), x), U32.shr(U32.sub(k, 1)), y)}) == T.Bin{v, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k, 1)), y)} : T.Tab<V>}
      %Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(k, 1), 1), 1), True{}, eo) : {T.Tab.set.if(V, False{}, _, u => T.Bin{y, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k, 1)), x)}, u => T.Bin{v, T.Tab.set.go(V, p, l, U32.shr(U32.sub(k, 1)), y), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k, 1)), x)}, u => T.Bin{v, l, T.Tab.set.go(V, p, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k, 1)), x), U32.shr(U32.sub(k, 1)), y)}) == T.Bin{v, l, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k, 1)), y)} : T.Tab<V>}
      Equal.cong(T.Tab<V>, T.Tab<V>, t => T.Bin{v, l, t}, T.Tab.set.go(V, p, T.Tab.set.go(V, p, r, U32.shr(U32.sub(k, 1)), x), U32.shr(U32.sub(k, 1)), y), T.Tab.set.go(V, p, r, U32.shr(U32.sub(k, 1)), y), ih(r, U32.shr(U32.sub(k, 1))))

def tab.set.same(-V: Data, n: Nat, t: T.Tab<V>, +k: U32, +x: Maybe<&2, V>, +y: Maybe<&2, V>)
  -> {T.Tab.set.go(V, n, T.Tab.set.go(V, n, t, k, x), k, y) == T.Tab.set.go(V, n, t, k, y) : T.Tab<V>}:
  match n t:
    case 0n _:
      {==}
    case 1n++p T.Tip{}:
      set.same.if(V, U32.is_zero(k), U32.is_eq(U32.and(U32.sub(k, 1), 1), 1), p, None{}, T.Tip{}, T.Tip{}, k, x, y, {==}, {==}, +tt => +a => tab.set.same(V, p, tt, a, x, y))
    case 1n++p T.Bin{+v, +l, +r}:
      set.same.if(V, U32.is_zero(k), U32.is_eq(U32.and(U32.sub(k, 1), 1), 1), p, v, l, r, k, x, y, {==}, {==}, +tt => +a => tab.set.same(V, p, tt, a, x, y))

def tab.put.same_key(-V: Data, t: T.Tab<V>, +k: U32, +x: V, +y: V) -> {T.Tab.put(V, T.Tab.put(V, t, k, x), k, y) == T.Tab.put(V, t, k, y) : T.Tab<V>}:
  tab.set.same(V, 34n, t, k, Some{x}, Some{y})
