# How many bytes something takes at most
# ======================================
#
# fields.bend has the least number of bytes, this file the most. A name takes 5, since 5 times 7 bits are more than 32.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../shared/target.bend as T
import ../../../shared/roles/proofs/field_go.bend as Fg
import ../../../shared/roles/proofs/field_num.bend as D
import ../../../../Shared/proofs/num.bend as N
import ../../Model/impl.bend as F
import ../../role.bend as Ro
import ../../link.bend as L

def Le(-a: Nat, -b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Bs() -> Data:
  T.Bytes()

def Us() -> Data:
  List<&2, U32>

def len(ks: Us()) -> Nat:
  List.length(&2, U32, ks)

# Numbers
# -------

def go.if(b: Bool, +j: Nat, +n: Nat, +tail: Bs(), ih: Le(Ro.size(F.Field.go(j, Nat.div(n, 128n), tail)), 1n+Nat.add(j, Ro.size(tail)))) ->
  Le(Ro.size(F.Field.write(b, n, tail, m => bs => F.Field.go(j, m, bs))), 2n+Nat.add(j, Ro.size(tail))):
  match b:
    case True{}:
      K.le.trans(Ro.size(tail), Nat.add(j, Ro.size(tail)), 1n+Nat.add(j, Ro.size(tail)), K.le.right(j, Ro.size(tail)), K.le.succ(Nat.add(j, Ro.size(tail)), Nat.add(j, Ro.size(tail)), K.le.refl(Nat.add(j, Ro.size(tail)))))
    case False{}:
      ih

def go(j: Nat, +n: Nat, +tail: Bs()) -> Le(Ro.size(F.Field.go(j, n, tail)), 1n+Nat.add(j, Ro.size(tail))):
  match j:
    case 0n:
      K.le.refl(1n+Ro.size(tail))
    case 1n+(+k):
      go.if(Nat.is_lt(n, 128n), k, n, tail, go(k, Nat.div(n, 128n), tail))

# LAW: a number takes at most one byte more than it is
def number(+n: Nat, +tail: Bs()) -> Le(Ro.size(F.Field.put(n, tail)), 1n+Nat.add(n, Ro.size(tail))):
  go(n, n, tail)

def few.last(+k: Nat, +x: U32, +tail: Bs(), h: {Nat.is_lt(U32.to_nat(x), 128n) == True{} : Bool}) -> Le(Ro.size(F.Field.put(U32.to_nat(x), tail)), 1n+Nat.add(k, Ro.size(tail))):
  %Equal.sym(Bs(), F.Field.put(U32.to_nat(x), tail), Con{N.from(8n, U32.to_nat(x)), tail}, Fg.put.last(U32.to_nat(x), tail, h)) : Le(Ro.size(_), 1n+Nat.add(k, Ro.size(tail)))
  K.le.right(k, Ro.size(tail))

def few.more(+k: Nat, +x: U32, +tail: Bs(), h: {Nat.is_lt(U32.to_nat(x), 128n) == False{} : Bool}, ih: Le(Ro.size(F.Field.put(U32.to_nat(U32.shrn(x, 7n)), tail)), 1n+Nat.add(k, Ro.size(tail)))) ->
  Le(Ro.size(F.Field.put(U32.to_nat(x), tail)), 2n+Nat.add(k, Ro.size(tail))):
  %Equal.sym(Bs(), F.Field.put(U32.to_nat(x), tail), Con{N.from(8n, Nat.add(128n, Nat.mod(U32.to_nat(x), 128n))), F.Field.put(Nat.div(U32.to_nat(x), 128n), tail)}, Fg.put.more(U32.to_nat(x), tail, h)) : Le(Ro.size(_), 2n+Nat.add(k, Ro.size(tail)))
  %D.shifted(x) : Le(Ro.size(F.Field.put(_, tail)), 1n+Nat.add(k, Ro.size(tail)))
  ih

def few.if(b: Bool, +k: Nat, +x: U32, +tail: Bs(), +e: {Nat.is_lt(U32.to_nat(x), 128n) == b : Bool}, ih: Le(Ro.size(F.Field.put(U32.to_nat(U32.shrn(x, 7n)), tail)), 1n+Nat.add(k, Ro.size(tail)))) -> Le(Ro.size(F.Field.put(U32.to_nat(x), tail)), 2n+Nat.add(k, Ro.size(tail))):
  match b:
    case True{}:
      few.last(1n+k, x, tail, e)
    case False{}:
      few.more(k, x, tail, e, ih)

def few(k: Nat, +x: U32, +tail: Bs(), +h: Fg.Few(k, x)) -> Le(Ro.size(F.Field.put(U32.to_nat(x), tail)), 1n+Nat.add(k, Ro.size(tail))):
  match k:
    case 0n:
      few.last(0n, x, tail, Fg.few.last(x, h))
    case 1n+(+j):
      few.if(Nat.is_lt(U32.to_nat(x), 128n), j, x, tail, {==}, few(j, U32.shrn(x, 7n), tail, Fg.few.next(j, x, h)))

# LAW: a name takes at most 5 bytes
def name(+x: U32, +tail: Bs()) -> Le(Ro.size(Ro.Name.put(x, tail)), Nat.add(5n, Ro.size(tail))):
  few(4n, x, tail, Fg.few.all(x))

# Lists of names, and bytes
# -------------------------

def names(ks: Us(), +tail: Bs()) -> Le(Ro.size(Ro.Names.put(ks, tail)), Nat.add(Nat.mul(5n, len(ks)), Ro.size(tail))):
  match ks:
    case Nil{}:
      K.le.refl(Ro.size(tail))
    case Con{+k, +rest}:
      +a = Ro.size(Ro.Names.put(rest, tail))
      Li.lin([Ro.size(Ro.Name.put(k, Ro.Names.put(rest, tail))), a, len(rest), Ro.size(tail)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{2n}}, Li.Ex.v{3n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, {==}, Tuple{name(k, Ro.Names.put(rest, tail)), Tuple{names(rest, tail), {==}}})

def list(+ks: Us(), +tail: Bs()) -> Le(Ro.size(Ro.Names.list(ks, tail)), 1n+Nat.add(Nat.mul(6n, len(ks)), Ro.size(tail))):
  +xs = Ro.Names.put(ks, tail)
  Li.lin([Ro.size(Ro.Names.list(ks, tail)), Ro.size(xs), len(ks), Ro.size(tail)],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{2n}}, Li.Ex.v{3n}}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{2n}}, Li.Ex.v{3n}}}, {==}, Tuple{number(len(ks), xs), Tuple{names(ks, tail), {==}}})

def append(xs: Bs(), +tail: Bs()) -> {Ro.size(List.append(&2, Word(8n), xs, tail)) == Nat.add(Ro.size(xs), Ro.size(tail)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Ro.size(List.append(&2, Word(8n), rest, tail)), Nat.add(Ro.size(rest), Ro.size(tail)), append(rest, tail))

# n: at least the bytes of xs
def bytes(+xs: Bs(), +tail: Bs(), +n: Nat, h: Le(Ro.size(xs), n)) -> Le(Ro.size(Ro.Bytes.put(xs, tail)), 1n+Nat.add(Nat.mul(2n, n), Ro.size(tail))):
  +ys = List.append(&2, Word(8n), xs, tail)
  Li.lin([Ro.size(Ro.Bytes.put(xs, tail)), Ro.size(ys), Ro.size(xs), n, Ro.size(tail)],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.v{3n}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{4n}}}, {==},
    Tuple{number(Ro.size(xs), ys), Tuple{(%Equal.sym(Nat, Ro.size(ys), Nat.add(Ro.size(xs), Ro.size(tail)), append(xs, tail)) : Le(_, Nat.add(Ro.size(xs), Ro.size(tail))); K.le.refl(Nat.add(Ro.size(xs), Ro.size(tail)))), Tuple{h, {==}}}})
