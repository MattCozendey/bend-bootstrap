import Base
import ../../Shared/proofs/nums.bend as Nu

# a Bool as a type: True is Unit, False is Empty
def is_true(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

# False is not True
def no(-T: Type, e: {False{} == True{}: Bool}) -> T:
  Empty.absurd(T, (%Equal.sym(Bool, False{}, True{}, e) : is_true(_); Unit{} : Empty))

def zero_le(x: Nat) -> {Nat.is_le(0n, x) == True{}: Bool}:
  match x:
    case 0n:
      {==}
    case 1n+xp:
      {==}

def bool_cmp_refl(b: Bool) -> {Bool.cmp(b, b) == EQ{}: Cmp}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def word_cmp_refl(n: Nat, w: Word(n)) -> {Word.cmp(n, w, w) == EQ{}: Cmp}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{+b, +t}:
          Equal.trans(
            Cmp,
            Word.cmp.fin(b, b, Word.cmp(p, t, t)),
            Bool.cmp(b, b),
            EQ{},
            Equal.cong(Cmp, Cmp, c => Word.cmp.fin(b, b, c), Word.cmp(p, t, t), EQ{}, word_cmp_refl(p, t)),
            bool_cmp_refl(b)
          )

def u32_le_refl(+a: U32) -> {U32.is_le(a, a) == True{}: Bool}:
  match a:
    case U32{+w}:
      Equal.cong(Cmp, Bool, c => Cmp.is_le(c), Word.cmp(Nu.n32(), w, w), EQ{}, word_cmp_refl(Nu.n32(), w))
