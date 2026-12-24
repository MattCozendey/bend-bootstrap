# Object: at most how many bytes a code is (x86-64)
# =================================================
#
# Code.most reuses the layout-independent upper bound from status_code.bend; room.le and
# sized.le stay available for status_sums.bend (names section size).

import Base
import ../../shared/wasm/kit.bend as Kt
import ../../Emit/impl.bend as Em
import ../../Link/impl.bend as Lk
import ./status_code.bend as Sc

def le.two(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h: {Nat.is_le(a, b) == True{} : Bool}, g: {Nat.is_le(c, d) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, c), Nat.add(b, d)) == True{} : Bool}:
  Kt.le.trans(Nat.add(a, c), Nat.add(b, c), Nat.add(b, d), Sc.le.mono.l(a, b, c, h), Kt.le.mono(b, c, d, g))

# Numbers (for Names section)
# ---------------------------

def room.if(last: Bool, +m: Nat, +n: Nat, h: {Nat.is_le(m, n) == True{} : Bool}) -> {Nat.is_le(Lk.Room.if(last, u => m), 1n+n) == True{} : Bool}:
  match last:
    case True{}:
      Kt.le.of_zero(n)
    case False{}:
      h

def room.le(n: Nat, +x: U32) -> {Nat.is_le(Lk.Uleb.room.go(n, x), n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      room.if(U32.is_lt(x, 128), Lk.Uleb.room.go(p, U32.shrn(x, 7n)), p, room.le(p, U32.shrn(x, 7n)))

def sized.le(+n: Nat, +m: Nat, h: {Nat.is_le(n, m) == True{} : Bool}) -> {Nat.is_le(Lk.Sized.room(n), 5n+m) == True{} : Bool}:
  le.two(Lk.Uleb.room(U32.from_nat(n)), 5n, n, m, room.le(5n, U32.from_nat(n)), h)

# Codes & functions
# -----------------

def Code.most(xs: List<&2, Em.Instr>) -> Nat:
  Sc.Code.size(xs)

# at most how many bytes the function b is, with its 8-byte header
def Fun.most(b: Em.Body) -> Nat:
  16n+Sc.Fun.size(b)

def Funs.most(fs: List<&2, Em.Body>) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{f, rest}:
      Nat.add(Fun.most(f), Funs.most(rest))

def fun.le(+b: Em.Body) -> {Nat.is_le(16n+Sc.Fun.size(b), Fun.most(b)) == True{} : Bool}:
  Kt.le.refl(Fun.most(b))
