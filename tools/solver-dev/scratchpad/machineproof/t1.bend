import Base
import /home/user/bend-bootstrap/src/Book/impl.bend as Bk
import /home/user/bend-bootstrap/src/Eval/impl.bend as Ev

def Many(n: Nat, P: Type) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+m:
      Sigma<P, _ => Many(m, P)>

def twice(f: Nat -> Nat) -> Nat:
  Nat.add(f(1n), f(2n))

def twice2(+f: Nat -> Nat) -> Nat:
  Nat.add(f(1n), f(2n))

def iter(n: Nat, fs: Many(n, Nat -> Nat), x: Nat) -> Nat:
  match n fs:
    case 0n _:
      x
    case 1n+p Tuple{f, rest}:
      iter(p, rest, f(x))

def eq2(a: Nat, b: Nat, e: {a == b : Nat}) -> Sigma<{a == b : Nat}, _ => {a == b : Nat}>:
  (e, e)

def eq3(a: Nat, b: Nat, +e: {a == b : Nat}) -> Sigma<{a == b : Nat}, _ => {a == b : Nat}>:
  (e, e)
