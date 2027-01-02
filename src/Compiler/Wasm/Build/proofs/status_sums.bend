# Link: what a program counts of its runtime
# ==========================================
#
# The functions of the runtime are in their order, then up to 15 numbers are free. How many
# bytes they and their names are, and the largest type (Lk.Slots.*), from the functions of
# the object (status_objs.bend).

import Base
import ../../../../Shared/proofs/kit.bend as Kt
import ../../../../Shared/proofs/word.bend as Wo
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nu
import ../../Link/proofs/num_func.bend as Nf
import ../../Link/proofs/object.bend as Oj
import ./status_most.bend as Sm
import ./status_objs.bend as So
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/arith.bend as A

# The other way round
# -------------------

def rev.room(bs: List<&2, Ob.Body>, +r: List<&2, Ob.Body>) -> {So.Bodies.room(Lk.Bodies.rev(bs, r)) == Nat.add(So.Bodies.room(bs), So.Bodies.room(r)) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %Equal.sym(Nat, Nat.add(Nat.add(Lk.Body.room(b), So.Bodies.room(rest)), So.Bodies.room(r)), Nat.add(So.Bodies.room(rest), Nat.add(Lk.Body.room(b), So.Bodies.room(r))), A.add.turn(Lk.Body.room(b), So.Bodies.room(rest), So.Bodies.room(r))) : {So.Bodies.room(Lk.Bodies.rev(rest, Con{b, r})) == _ : Nat}
      rev.room(rest, Con{b, r})

def rev.low(bs: List<&2, Ob.Body>, +r: List<&2, Ob.Body>, +n: U32, +h: Kt.Yes(So.Bodies.low(bs, n)), g: Kt.Yes(So.Bodies.low(r, n))) -> Kt.Yes(So.Bodies.low(Lk.Bodies.rev(bs, r), n)):
  match bs:
    case Nil{}:
      g
    case Con{Ob.Body{+t, +m, +ps}, +rest}:
      rev.low(rest, Con{Ob.Body{t, m, ps}, r}, n, Kt.and.r(U32.is_lt(t, n), So.Bodies.low(rest, n), h), Kt.and.i(U32.is_lt(t, n), So.Bodies.low(r, n), Kt.and.l(U32.is_lt(t, n), So.Bodies.low(rest, n), h), g))

def bodies.room(o: Ob.Obj) -> {So.Bodies.room(Lk.Obj.bodies(o)) == So.Bodies.room(Oj.Obj.bs(o)) : Nat}:
  match o:
    case Ob.Obj{_, _, +bs, _}:
      %Kt.add.zero(So.Bodies.room(bs)) : {So.Bodies.room(Lk.Bodies.rev(bs, Nil{})) == _ : Nat}
      rev.room(bs, Nil{})

def bodies.low(o: Ob.Obj, +n: U32, h: Kt.Yes(So.Bodies.low(Oj.Obj.bs(o), n))) -> Kt.Yes(So.Bodies.low(Lk.Obj.bodies(o), n)):
  match o:
    case Ob.Obj{_, _, +bs, _}:
      rev.low(bs, Nil{}, n, h, {==})

# Bytes
# -----

def fns.size(bs: List<&2, Ob.Body>, +h: Nt.Home, +u: Nat, +r: List<&2, Lk.Slot>) -> {Lk.Slots.size(Lk.Funcs.slots(Nf.Fns.of(bs, h, u, Nil{}), r)) == Nat.add(So.Bodies.room(bs), Lk.Slots.size(r)) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      -t1 = Nat.add(Lk.Body.room(b), Lk.Slots.size(Lk.Funcs.slots(Nf.Fns.of(rest, h, 1n+u, Nil{}), r)))
      %Equal.sym(Nat, Nat.add(Nat.add(Lk.Body.room(b), So.Bodies.room(rest)), Lk.Slots.size(r)), Nat.add(Lk.Body.room(b), Nat.add(So.Bodies.room(rest), Lk.Slots.size(r))), Kt.add.assoc(Lk.Body.room(b), So.Bodies.room(rest), Lk.Slots.size(r))) :
        {t1 == _ : Nat}
      %fns.size(rest, h, 1n+u, r) : {t1 == Nat.add(Lk.Body.room(b), _) : Nat}
      {==}

def free.size(k: Nat, c: Nat, h: Kt.Yes(Nat.is_le(k, c))) -> Kt.Yes(Nat.is_le(Lk.Slots.size(Lk.Slots.free(k, Nil{})), Lk.Slots.size(Lk.Slots.free(c, Nil{})))):
  match k c:
    case 0n +d:
      Kt.le.of_zero(Lk.Slots.size(Lk.Slots.free(d, Nil{})))
    case 1n+j 0n:
      Kt.ff(Kt.Yes(Nat.is_le(Lk.Slots.size(Lk.Slots.free(1n+j, Nil{})), 0n)), h)
    case 1n+j 1n+d:
      free.size(j, d, h)

def max.low(+a: U32, +b: U32, +n: U32, h: Kt.Yes(U32.is_lt(a, n)), g: Kt.Yes(U32.is_lt(b, n))) -> Kt.Yes(U32.is_lt(U32.max(a, b), n)):
  match a b:
    case U32{+x} U32{+y}:
      By.bool(U32.is_lt(a, b), c => Kt.Yes(U32.is_lt(Bool.pick(U32, c, b, a), n)), g, h)

def free.low(k: Nat, +n: U32, z: Kt.Yes(U32.is_lt(0, n))) -> Kt.Yes(U32.is_lt(Lk.Slots.top(Lk.Slots.free(k, Nil{})), n)):
  match k:
    case 0n:
      z
    case 1n+j:
      free.low(j, n, z)

def fns.low(bs: List<&2, Ob.Body>, +h: Nt.Home, +u: Nat, +k: Nat, +n: U32, +e: Kt.Yes(So.Bodies.low(bs, n)), z: Kt.Yes(U32.is_lt(0, n))) -> Kt.Yes(U32.is_lt(Lk.Slots.top(Lk.Funcs.slots(Nf.Fns.of(bs, h, u, Nil{}), Lk.Slots.free(k, Nil{}))), n)):
  match bs:
    case Nil{}:
      free.low(k, n, z)
    case Con{Ob.Body{+t, _, _}, +rest}:
      max.low(t, Lk.Slots.top(Lk.Funcs.slots(Nf.Fns.of(rest, h, 1n+u, Nil{}), Lk.Slots.free(k, Nil{}))), n, Kt.and.l(U32.is_lt(t, n), So.Bodies.low(rest, n), e), fns.low(rest, h, 1n+u, k, n, Kt.and.r(U32.is_lt(t, n), So.Bodies.low(rest, n), e), z))

# the next number has at most one more digit
def next.le(ds: List<&2, U32>) -> Kt.Yes(Nat.is_le(List.length(&2, U32, Lk.Digits.next(ds)), 1n+List.length(&2, U32, ds))):
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      By.bool(U32.is_eq(d, 57), nine => {Nat.is_le(List.length(&2, U32, Lk.Digits.next.if(nine, d, rest, u => Lk.Digits.next(rest))), 1n+(1n+List.length(&2, U32, rest))) == True{} : Bool}, next.le(rest), Kt.le.succ(1n+List.length(&2, U32, rest), 1n+List.length(&2, U32, rest), Kt.le.refl(1n+List.length(&2, U32, rest))))

def digits.le(u: Nat) -> Kt.Yes(Nat.is_le(List.length(&2, U32, Nu.Digits.of(u)), 1n+u)):
  match u:
    case 0n:
      {==}
    case 1n++p:
      Kt.le.trans(List.length(&2, U32, Lk.Digits.next(Nu.Digits.of(p))), 1n+List.length(&2, U32, Nu.Digits.of(p)), 1n+(1n+p), next.le(Nu.Digits.of(p)), digits.le(p))

# at most how many bytes the names of c functions are, from the function u on
def Names.most(c: Nat, +u: Nat) -> Nat:
  match c:
    case 0n:
      0n
    case 1n+p:
      Nat.add(15n+u, Names.most(p, 1n+u))

def names.mono(a: Nat, b: Nat, +u: Nat, h: Kt.Yes(Nat.is_le(a, b))) -> Kt.Yes(Nat.is_le(Names.most(a, u), Names.most(b, u))):
  match a b:
    case 0n +c:
      Kt.le.of_zero(Names.most(c, u))
    case 1n++p 0n:
      Kt.ff(Kt.Yes(Nat.is_le(Names.most(1n+p, u), 0n)), h)
    case 1n++p 1n++q:
      Kt.le.mono(15n+u, Names.most(p, 1n+u), Names.most(q, 1n+u), names.mono(p, q, 1n+u, h))

# the names of the runtime are full in each program. ms: the numbers of its homes
def free.names(k: Nat, +i: U32, +ms: Lk.Homes<Lk.Member>) -> Kt.Yes(Nat.is_le(Lk.Slots.short.size(Lk.Slots.free(k, Nil{}), i, ms), 0n)):
  match k:
    case 0n:
      {==}
    case 1n+j:
      free.names(j, U32.inc(i), ms)

def fns.names(bs: List<&2, Ob.Body>, +u: Nat, +i: U32, +k: Nat, +ms: Lk.Homes<Lk.Member>) -> Kt.Yes(Nat.is_le(Lk.Slots.short.size(Lk.Funcs.slots(Nf.Fns.of(bs, Nt.Home.rt{}, u, Nil{}), Lk.Slots.free(k, Nil{})), i, ms), Names.most(List.length(&2, Ob.Body, bs), u))):
  match bs:
    case Nil{}:
      free.names(k, i, ms)
    case Con{_, +rest}:
      Kt.both.le(Nat.add(Lk.Uleb.room(i), Lk.Sized.room(Nat.add(List.length(&2, U32, Nu.Digits.of(u)), 4n))), Lk.Slots.short.size(Lk.Funcs.slots(Nf.Fns.of(rest, Nt.Home.rt{}, 1n+u, Nil{}), Lk.Slots.free(k, Nil{})), U32.inc(i), ms), 15n+u, Names.most(List.length(&2, Ob.Body, rest), 1n+u), Kt.both.le(Lk.Uleb.room(i), Lk.Sized.room(Nat.add(List.length(&2, U32, Nu.Digits.of(u)), 4n)), 5n, 10n+u, Sm.room.le(5n, i), Sm.sized.le(Nat.add(List.length(&2, U32, Nu.Digits.of(u)), 4n), 5n+u, (%Kt.add.comm(4n, List.length(&2, U32, Nu.Digits.of(u))) : Kt.Yes(Nat.is_le(_, 5n+u)); digits.le(u)))), fns.names(rest, 1n+u, U32.inc(i), k, ms))
