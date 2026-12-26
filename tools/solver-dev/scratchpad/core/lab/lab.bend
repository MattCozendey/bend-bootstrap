import Base

def neg(b: Bool) -> Bool:
  match b:
    case True{}:
      False{}
    case False{}:
      True{}

def both(a: Bool, b: Bool) -> Bool:
  match a:
    case True{}:
      b
    case False{}:
      False{}

def add(a: Nat, b: Nat) -> Nat:
  match a:
    case 0n:
      b
    case 1n+p:
      1n+add(p, b)

def mul(a: Nat, +b: Nat) -> Nat:
  match a:
    case 0n:
      0n
    case 1n+p:
      add(b, mul(p, b))

def dbl(a: Nat) -> Nat:
  match a:
    case 0n:
      0n
    case 1n+p:
      2n+dbl(p)

def half(a: Nat) -> Nat:
  match a:
    case 0n:
      0n
    case 1n:
      0n
    case 2n+p:
      1n+half(p)

def app(xs: List<&2, Nat>, ys: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      ys
    case Con{x, r}:
      Con{x, app(r, ys)}

def rev(xs: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, r}:
      app(rev(r), [x])

def len(xs: List<&2, Nat>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{_, r}:
      1n+len(r)

def map(f: Nat -> Nat, xs: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, r}:
      Con{x, map(f, r)}

type Tree is Data:
  Leaf{}
  Node{l: Tree, v: Nat, r: Tree}

def mirror(t: Tree) -> Tree:
  match t:
    case Leaf{}:
      Leaf{}
    case Node{l, v, r}:
      Node{mirror(r), v, mirror(l)}

type Op is Data:
  Inc{}
  Dec{}
  Clr{}

def enc(o: Op) -> Nat:
  match o:
    case Inc{}:
      0n
    case Dec{}:
      1n
    case Clr{}:
      2n

def dec(n: Nat) -> Op:
  match n:
    case 0n:
      Inc{}
    case 1n:
      Dec{}
    case 2n+_:
      Clr{}

def ins(x: Nat, xs: List<&2, Nat>) -> List<&2, Nat>:
  Con{x, xs}

def sort(xs: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, r}:
      ins(x, sort(r))

def neg_a() -> {neg(True{}) == False{} : Bool}:
  ?TODO

def neg_neg(+b: Bool) -> {neg(neg(b)) == b : Bool}:
  ?TODO

def both_t(+b: Bool) -> {both(True{}, b) == b : Bool}:
  ?TODO

def both_c(+a: Bool, +b: Bool) -> {both(a, b) == both(b, a) : Bool}:
  ?TODO

def both_f() -> {both(True{}, False{}) == False{} : Bool}:
  ?TODO

def both_tt() -> {both(False{}, False{}) == False{} : Bool}:
  ?TODO

def add_23() -> {add(2n, 3n) == 5n : Nat}:
  ?TODO

def add_10() -> {add(1n, 0n) == 1n : Nat}:
  ?TODO

def add_z(+b: Nat) -> {add(b, 0n) == b : Nat}:
  ?TODO

def add_s(+a: Nat, +b: Nat) -> {add(a, 1n+b) == 1n+add(a, b) : Nat}:
  ?TODO

def add_c(+a: Nat, +b: Nat) -> {add(a, b) == add(b, a) : Nat}:
  ?TODO

def add_a(+a: Nat, +b: Nat, +c: Nat) -> {add(add(a, b), c) == add(a, add(b, c)) : Nat}:
  ?TODO

def mul_23() -> {mul(2n, 3n) == 6n : Nat}:
  ?TODO

def mul_32() -> {mul(3n, 2n) == 6n : Nat}:
  ?TODO

def mul_14() -> {mul(1n, 4n) == 4n : Nat}:
  ?TODO

def mul_z(+a: Nat) -> {mul(a, 0n) == 0n : Nat}:
  ?TODO

def mul_s(+a: Nat, +b: Nat) -> {mul(a, 1n+b) == add(a, mul(a, b)) : Nat}:
  ?TODO

def mul_c(+a: Nat, +b: Nat) -> {mul(a, b) == mul(b, a) : Nat}:
  ?TODO

def mul_d(+a: Nat, +b: Nat, +c: Nat) -> {mul(add(a, b), c) == add(mul(a, c), mul(b, c)) : Nat}:
  ?TODO

def half_dbl(+a: Nat) -> {half(dbl(a)) == a : Nat}:
  ?TODO

def dbl_add(+a: Nat) -> {dbl(a) == add(a, a) : Nat}:
  ?TODO

def half_5() -> {half(5n) == 2n : Nat}:
  ?TODO

def dbl_2() -> {dbl(2n) == 4n : Nat}:
  ?TODO

def app_n(+xs: List<&2, Nat>) -> {app(xs, []) == xs : List<&2, Nat>}:
  ?TODO

def app_a(+xs: List<&2, Nat>, +ys: List<&2, Nat>, +zs: List<&2, Nat>) -> {app(app(xs, ys), zs) == app(xs, app(ys, zs)) : List<&2, Nat>}:
  ?TODO

def app_12() -> {app([1n, 2n], [3n]) == [1n, 2n, 3n] : List<&2, Nat>}:
  ?TODO

def rev_123() -> {rev([1n, 2n, 3n]) == [3n, 2n, 1n] : List<&2, Nat>}:
  ?TODO

def rev_app(+xs: List<&2, Nat>, +ys: List<&2, Nat>) -> {rev(app(xs, ys)) == app(rev(ys), rev(xs)) : List<&2, Nat>}:
  ?TODO

def rev_rev(+xs: List<&2, Nat>) -> {rev(rev(xs)) == xs : List<&2, Nat>}:
  ?TODO

def len_app(+xs: List<&2, Nat>, +ys: List<&2, Nat>) -> {len(app(xs, ys)) == add(len(xs), len(ys)) : Nat}:
  ?TODO

def len_3() -> {len([5n, 5n, 5n]) == 3n : Nat}:
  ?TODO

def len_rev(+xs: List<&2, Nat>) -> {len(rev(xs)) == len(xs) : Nat}:
  ?TODO

def map_123() -> {map(x => 1n+x, [1n, 2n, 3n]) == [2n, 3n, 4n] : List<&2, Nat>}:
  ?TODO

def map_app(+xs: List<&2, Nat>, +ys: List<&2, Nat>) -> {map(x => 1n+x, app(xs, ys)) == app(map(x => 1n+x, xs), map(x => 1n+x, ys)) : List<&2, Nat>}:
  ?TODO

def mir_1() -> {mirror(Node{Node{Leaf{}, 1n, Leaf{}}, 2n, Leaf{}}) == Node{Leaf{}, 2n, Node{Leaf{}, 1n, Leaf{}}} : Tree}:
  ?TODO

def mir_mir(+t: Tree) -> {mirror(mirror(t)) == t : Tree}:
  ?TODO

def dec_enc(+o: Op) -> {dec(enc(o)) == o : Op}:
  ?TODO

def bad(+a: Nat, +b: Nat) -> {add(a, b) == add(a, a) : Nat}:
  ?TODO

def sort_1() -> {sort([3n, 1n, 2n]) == [3n, 1n, 2n] : List<&2, Nat>}:
  ?TODO

