import Base
import ../../Shared/shared.bend as Sd
import ./run_lists.bend as Ls

# Run: names
# ==========
#
# Names that compare equal are equal, and a name is equal to itself: what
# the lookups of exports by name (Wasm/i32/impl.bend, impl.bend) need.

def cmp.fin.eq(x: Bool, y: Bool, c: Cmp, h: {Cmp.is_eq(Word.cmp.fin(x, y, c)) == True{} : Bool}) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      h
    case EQ{}:
      {==}
    case GT{}:
      h

def cmp.fin.bit(c: Cmp, x: Bool, y: Bool, h: {Cmp.is_eq(Word.cmp.fin(x, y, c)) == True{} : Bool}) -> {x == y : Bool}:
  match c:
    case LT{}:
      Ls.ft({x == y : Bool}, h)
    case EQ{}:
      match x y:
        case True{} True{}:
          {==}
        case False{} False{}:
          {==}
        case True{} False{}:
          Ls.ft({True{} == False{} : Bool}, h)
        case False{} True{}:
          Ls.ft({False{} == True{} : Bool}, h)
    case GT{}:
      Ls.ft({x == y : Bool}, h)

# words that compare equal are equal
def word.eq(n: Nat, a: Word(n), b: Word(n), +h: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b:
        case WCon{+x, +at} WCon{+y, +bt}:
          +c = Word.cmp(p, at, bt)
          %cmp.fin.bit(c, x, y, h) : {WCon{x, at} == WCon{_, bt} : Word(1n+p)}
          %word.eq(p, at, bt, cmp.fin.eq(x, y, c, h)) : {WCon{x, at} == WCon{x, _} : Word(1n+p)}
          {==}

def bool.refl(x: Bool) -> {Cmp.is_eq(Bool.cmp(x, x)) == True{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

# a word compares equal to itself
def word.refl(n: Nat, a: Word(n)) -> {Word.cmp(n, a, a) == EQ{} : Cmp}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      match a:
        case WCon{x, +t}:
          match x:
            case True{}:
              %word.refl(p, t) : {Word.cmp.fin(True{}, True{}, Word.cmp(p, t, t)) == Word.cmp.fin(True{}, True{}, _) : Cmp}
              {==}
            case False{}:
              %word.refl(p, t) : {Word.cmp.fin(False{}, False{}, Word.cmp(p, t, t)) == Word.cmp.fin(False{}, False{}, _) : Cmp}
              {==}

def and.l(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      {==}

def and.r(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case False{}:
      Ls.ft({b == True{} : Bool}, h)
    case True{}:
      h

# names that compare equal are equal
def name.eq(a: List<&2, Word(8n)>, b: List<&2, Word(8n)>, +h: {Sd.Name.is_eq(a, b) == True{} : Bool}) -> {a == b : List<&2, Word(8n)>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{y, ys}:
      Ls.ft({Nil{} == Con{y, ys} : List<&2, Word(8n)>}, h)
    case Con{x, xs} Nil{}:
      Ls.ft({Con{x, xs} == Nil{} : List<&2, Word(8n)>}, h)
    case Con{+x, +xs} Con{+y, +ys}:
      +e1 = word.eq(8n, x, y, and.l(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xs, ys), h))
      +e2 = name.eq(xs, ys, and.r(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xs, ys), h))
      %e1 : {Con{x, xs} == Con{_, ys} : List<&2, Word(8n)>}
      %e2 : {Con{x, xs} == Con{x, _} : List<&2, Word(8n)>}
      {==}

# a name compares equal to itself
def name.refl(a: List<&2, Word(8n)>) -> {Sd.Name.is_eq(a, a) == True{} : Bool}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +xs}:
      %Equal.sym(Cmp, Word.cmp(8n, x, x), EQ{}, word.refl(8n, x)) : {Bool.and(Cmp.is_eq(_), Sd.Name.is_eq(xs, xs)) == True{} : Bool}
      name.refl(xs)
