# roles: the bytes of a field, one after the other
# ================================================
#
# F.Field.put counts its steps with the number itself. Here is what it puts first, and what is left.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/shift.bend as Sh
import ../../../Pair/Model/impl.bend as F
import ./field_num.bend as D

def Le(-a: Nat, -b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# the bytes after the first one hold less
def less(q: Nat, +r: Nat, +n: Nat, +k: Nat, e: {n == Nat.add(Nat.mul(q, 128n), r) : Nat}, h: Le(n, 1n+k)) -> Le(q, k):
  match q:
    case 0n:
      K.le.of_zero(k)
    case 1n+(+p):
      +g = {(%e : Le(_, 1n+k); h) : Le(Nat.add(Nat.mul(1n+p, 128n), r), 1n+k)}
      +j = {(%Li.mul.flip(1n+p, 128n) : Le(Nat.add(_, r), 1n+k); g) : Le(Nat.add(Nat.mul(128n, 1n+p), r), 1n+k)}
      Li.lin([p, r, k], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{128n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}],
        Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (j, {==}))

def less.div(+n: Nat, +k: Nat, h: Le(n, 1n+k)) -> Le(Nat.div(n, 128n), k):
  +e = K.p2.fst({n == Nat.add(Nat.mul(Nat.div(n, 128n), 128n), Nat.mod(n, 128n)) : Nat}, Le(Nat.mod(n, 128n), 127n), Dv.divmod.is(n, 127n))
  less(Nat.div(n, 128n), Nat.mod(n, 128n), n, k, e, h)

def same.if(b: Bool, +n: Nat, +tail: D.Bytes(), +j: Nat, +k: Nat, h: {F.Field.go(j, Nat.div(n, 128n), tail) == F.Field.go(k, Nat.div(n, 128n), tail) : D.Bytes()}) ->
  {F.Field.write(b, n, tail, m => bs => F.Field.go(j, m, bs)) == F.Field.write(b, n, tail, m => bs => F.Field.go(k, m, bs)) : D.Bytes()}:
  match b:
    case True{}:
      {==}
    case False{}:
      Equal.cong(D.Bytes(), D.Bytes(), bs => Con{N.from(8n, Nat.add(128n, Nat.mod(n, 128n))), bs}, F.Field.go(j, Nat.div(n, 128n), tail), F.Field.go(k, Nat.div(n, 128n), tail), h)

# any count of steps is right that is large enough
def same(j: Nat, k: Nat, +n: Nat, +tail: D.Bytes(), +hj: Le(n, j), +hk: Le(n, k)) -> {F.Field.go(j, n, tail) == F.Field.go(k, n, tail) : D.Bytes()}:
  match j k:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      %Equal.sym(Nat, n, 0n, K.le.zero(n, hj)) : {F.Field.go(0n, _, tail) == F.Field.go(1n+q, _, tail) : D.Bytes()}
      {==}
    case 1n+(+p) 0n:
      %Equal.sym(Nat, n, 0n, K.le.zero(n, hk)) : {F.Field.go(1n+p, _, tail) == F.Field.go(0n, _, tail) : D.Bytes()}
      {==}
    case 1n+(+p) 1n+(+q):
      same.if(Nat.is_lt(n, 128n), n, tail, p, q, same(p, q, Nat.div(n, 128n), tail, less.div(n, p, hj), less.div(n, q, hk)))

# LEMMA: a number below 128 is one byte
def put.last(n: Nat, +tail: D.Bytes(), h: {Nat.is_lt(n, 128n) == True{} : Bool}) -> {F.Field.put(n, tail) == Con{N.from(8n, n), tail} : D.Bytes()}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Bool, Nat.is_lt(1n+p, 128n), True{}, h) : {F.Field.write(_, 1n+p, tail, m => bs => F.Field.go(p, m, bs)) == Con{N.from(8n, 1n+p), tail} : D.Bytes()}
      {==}

# LEMMA: another one is a byte, and then the field of the quotient
def put.more(n: Nat, +tail: D.Bytes(), h: {Nat.is_lt(n, 128n) == False{} : Bool}) ->
  {F.Field.put(n, tail) == Con{N.from(8n, Nat.add(128n, Nat.mod(n, 128n))), F.Field.put(Nat.div(n, 128n), tail)} : D.Bytes()}:
  match n:
    case 0n:
      K.ft({F.Field.put(0n, tail) == Con{N.from(8n, Nat.add(128n, Nat.mod(0n, 128n))), F.Field.put(Nat.div(0n, 128n), tail)} : D.Bytes()}, h)
    case 1n+(+p):
      +q = Nat.div(1n+p, 128n)
      %Equal.sym(Bool, Nat.is_lt(1n+p, 128n), False{}, h) : {F.Field.write(_, 1n+p, tail, m => bs => F.Field.go(p, m, bs)) == Con{N.from(8n, Nat.add(128n, Nat.mod(1n+p, 128n))), F.Field.put(q, tail)} : D.Bytes()}
      Equal.cong(D.Bytes(), D.Bytes(), bs => Con{N.from(8n, Nat.add(128n, Nat.mod(1n+p, 128n))), bs}, F.Field.go(p, q, tail), F.Field.put(q, tail),
        same(p, q, q, tail, less.div(1n+p, p, K.le.refl(1n+p)), K.le.refl(q)))

# How many bytes
# --------------
#
# After k more bytes nothing is left of x. A number of 32 bits has at most 4 more.

def More(k: Nat) -> Nat:
  match k:
    case 0n:
      7n
    case 1n+p:
      Nat.add(7n, More(p))

def Few(+k: Nat, +x: U32) -> Data:
  {U32.shrn(x, More(k)) == 0 : U32}

def shrn.add(j: Nat, +k: Nat, +x: U32) -> {U32.shrn(U32.shrn(x, j), k) == U32.shrn(x, Nat.add(j, k)) : U32}:
  match j:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(U32, U32.shrn(U32.shr(U32.shrn(x, p)), k), U32.shrn(U32.shrn(x, p), 1n+k), Sh.shrn.shr(k, U32.shrn(x, p))) : {_ == U32.shr(U32.shrn(x, Nat.add(p, k))) : U32}
      Equal.cong(U32, U32, y => U32.shr(y), U32.shrn(U32.shrn(x, p), k), U32.shrn(x, Nat.add(p, k)), shrn.add(p, k, x))

def few.next(+k: Nat, +x: U32, h: Few(1n+k, x)) -> Few(k, U32.shrn(x, 7n)):
  %Equal.sym(U32, U32.shrn(U32.shrn(x, 7n), More(k)), U32.shrn(x, Nat.add(7n, More(k))), shrn.add(7n, More(k), x)) : {_ == 0 : U32}
  h

def few.all(x: U32) -> Few(4n, x):
  match x:
    case U32{w}:
      match w:
        case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
          {==}

# LEMMA: with nothing left it is the last byte
def few.last(+x: U32, h: Few(0n, x)) -> {Nat.is_lt(U32.to_nat(x), 128n) == True{} : Bool}:
  +n = U32.to_nat(x)
  +q = Nat.div(n, 128n)
  +zero = {(%h : {U32.to_nat(_) == q : Nat}; D.shifted(x)) : {0n == q : Nat}}
  +i = Dv.divmod.is(n, 127n)
  +e = K.p2.fst({n == Nat.add(Nat.mul(q, 128n), Nat.mod(n, 128n)) : Nat}, Le(Nat.mod(n, 128n), 127n), i)
  +r = K.p2.snd({n == Nat.add(Nat.mul(q, 128n), Nat.mod(n, 128n)) : Nat}, Le(Nat.mod(n, 128n), 127n), i)
  +m = {(%Equal.sym(Nat, 0n, q, zero) : {n == Nat.add(Nat.mul(_, 128n), Nat.mod(n, 128n)) : Nat}; e) : {n == Nat.mod(n, 128n) : Nat}}
  %Equal.sym(Nat, n, Nat.mod(n, 128n), m) : {Nat.is_lt(_, 128n) == True{} : Bool}
  K.le.lt(Nat.mod(n, 128n), 128n, r)
