import Base

type Color is Data:
  Red{}
  Green{}
  Blue{}

def Color.next(c: Color) -> Color:
  match c:
    case Red{}:
      Green{}
    case Green{}:
      Blue{}
    case Blue{}:
      Red{}

def law_not_not(b: Bool) -> {Bool.not(Bool.not(b)) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def law_and_comm(a: Bool, b: Bool) -> {Bool.and(a, b) == Bool.and(b, a) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def law_and_assoc(a: Bool, b: Bool, c: Bool) -> {Bool.and(Bool.and(a, b), c) == Bool.and(a, Bool.and(b, c)) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def law_de_morgan(a: Bool, b: Bool) -> {Bool.not(Bool.and(a, b)) == Bool.or(Bool.not(a), Bool.not(b)) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def law_xor_comm(a: Bool, b: Bool) -> {Bool.xor(a, b) == Bool.xor(b, a) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def law_next3(c: Color) -> {Color.next(Color.next(Color.next(c))) == c : Color}:
  match c:
    case Red{}:
      {==}
    case Green{}:
      {==}
    case Blue{}:
      {==}

def law_add_zero_left(n: Nat) -> {Nat.add(0n, n) == n : Nat}:
  {==}

def law_and_true_right(a: Bool) -> {Bool.and(a, True{}) == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def fun_id(x: Bool) -> Bool:
  x

def fun_swap(p: Bool & Nat) -> Nat & Bool:
  match p:
    case (a, b):
      (b, a)

