# Facts about Wasm: the table of functions
# ========================================
#
# The table of a module of ours holds each of its n functions at its number
# (entry), from the start on: nothing changes it.

import Base
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Shared/shared.bend as Sd
import ../../Model/shared/shared/syntax.bend as Sx
import ../../../../Shared/num/int.bend as In
import ../../Model/shared/shared/memory.bend as Mm
import ../../Model/shared/exec.bend as Ex
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ./memstep.bend as Ms
import ../../../../Shared/proofs/nums.bend as Nu

# The tree of references
# ----------------------
#
# Its paths are the bits of an index, the highest first.

# their order
def order(n: Nat, a: Word(n), b: Word(n)) -> Cmp:
  match n a b:
    case 0n WNil{} WNil{}:
      EQ{}
    case 1n+_ WCon{False{}, _} WCon{True{}, _}:
      LT{}
    case 1n+_ WCon{True{}, _} WCon{False{}, _}:
      GT{}
    case 1n+p WCon{False{}, t} WCon{False{}, u}:
      order(p, t, u)
    case 1n+p WCon{True{}, t} WCon{True{}, u}:
      order(p, t, u)

def order.push(n: Nat, a: Word(n), b: Word(n), x: Bool, y: Bool) -> {order(1n+n, Sd.Word.push(n, x, a), Sd.Word.push(n, y, b)) == Word.cmp.fin(x, y, order(n, a, b)) : Cmp}:
  match n a b x y:
    case 0n WNil{} WNil{} False{} False{}:
      {==}
    case 0n WNil{} WNil{} False{} True{}:
      {==}
    case 0n WNil{} WNil{} True{} False{}:
      {==}
    case 0n WNil{} WNil{} True{} True{}:
      {==}
    case 1n+_ WCon{False{}, _} WCon{True{}, _} _ _:
      {==}
    case 1n+_ WCon{True{}, _} WCon{False{}, _} _ _:
      {==}
    case 1n+p WCon{False{}, t} WCon{False{}, u} x0 y0:
      order.push(p, t, u, x0, y0)
    case 1n+p WCon{True{}, t} WCon{True{}, u} x0 y0:
      order.push(p, t, u, x0, y0)

def order.rev(n: Nat, a: Word(n), b: Word(n)) -> {order(n, In.Int.rev(n, a), In.Int.rev(n, b)) == Word.cmp(n, a, b) : Cmp}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +t} WCon{+y, +u}:
      Equal.trans(Cmp, order(1n+p, Sd.Word.push(p, x, In.Int.rev(p, t)), Sd.Word.push(p, y, In.Int.rev(p, u))), Word.cmp.fin(x, y, order(p, In.Int.rev(p, t), In.Int.rev(p, u))), Word.cmp.fin(x, y, Word.cmp(p, t, u)),
        order.push(p, In.Int.rev(p, t), In.Int.rev(p, u), x, y),
        Equal.cong(Cmp, Cmp, c => Word.cmp.fin(x, y, c), order(p, In.Int.rev(p, t), In.Int.rev(p, u)), Word.cmp(p, t, u), order.rev(p, t, u)))

def get.go(n: Nat, w: Word(n), t: Ex.Wasm.Refs) -> Sx.Wasm.Value:
  Ex.Wasm.Refs.get.go(n, w, t)

def get.lo(p: Nat, w: Word(p), t: Ex.Wasm.Refs) -> {get.go(p, w, Ex.Wasm.Refs.lo(t)) == get.go(1n+p, WCon{False{}, w}, t) : Sx.Wasm.Value}:
  match p w t:
    case 0n WNil{} Ex.Wasm.Refs.all{_}:
      {==}
    case 0n WNil{} Ex.Wasm.Refs.node{_, _}:
      {==}
    case 1n+_ WCon{False{}, _} Ex.Wasm.Refs.all{_}:
      {==}
    case 1n+_ WCon{True{}, _} Ex.Wasm.Refs.all{_}:
      {==}
    case 1n+_ _ Ex.Wasm.Refs.node{_, _}:
      {==}

def get.hi(p: Nat, w: Word(p), t: Ex.Wasm.Refs) -> {get.go(p, w, Ex.Wasm.Refs.hi(t)) == get.go(1n+p, WCon{True{}, w}, t) : Sx.Wasm.Value}:
  match p w t:
    case 0n WNil{} Ex.Wasm.Refs.all{_}:
      {==}
    case 0n WNil{} Ex.Wasm.Refs.node{_, _}:
      {==}
    case 1n+_ WCon{False{}, _} Ex.Wasm.Refs.all{_}:
      {==}
    case 1n+_ WCon{True{}, _} Ex.Wasm.Refs.all{_}:
      {==}
    case 1n+_ _ Ex.Wasm.Refs.node{_, _}:
      {==}

def get.all(n: Nat, w: Word(n), +v: Sx.Wasm.Value) -> {get.go(n, w, Ex.Wasm.Refs.all{v}) == v : Sx.Wasm.Value}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+_ WCon{False{}, _}:
      {==}
    case 1n+_ WCon{True{}, _}:
      {==}

def pick.eq(b: Bool, -x: Sx.Wasm.Value, -x1: Sx.Wasm.Value, -y: Sx.Wasm.Value, -y1: Sx.Wasm.Value, e: {x == x1 : Sx.Wasm.Value}, f: {y == y1 : Sx.Wasm.Value}) -> {Bool.pick(Sx.Wasm.Value, b, x, y) == Bool.pick(Sx.Wasm.Value, b, x1, y1) : Sx.Wasm.Value}:
  match b:
    case True{}:
      e
    case False{}:
      f

# a below the index w, and b from there on
def get.splice(n: Nat, k: Word(n), w: Word(n), +a: Ex.Wasm.Refs, +b: Ex.Wasm.Refs) ->
  {get.go(n, k, Ex.Wasm.Refs.splice.go(n, w, a, b)) == Bool.pick(Sx.Wasm.Value, Cmp.is_lt(order(n, k, w)), get.go(n, k, a), get.go(n, k, b)) : Sx.Wasm.Value}:
  match n k w:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{False{}, +t} WCon{False{}, +u}:
      Equal.trans(Sx.Wasm.Value, get.go(p, t, Ex.Wasm.Refs.splice.go(p, u, Ex.Wasm.Refs.lo(a), Ex.Wasm.Refs.lo(b))),
        Bool.pick(Sx.Wasm.Value, Cmp.is_lt(order(p, t, u)), get.go(p, t, Ex.Wasm.Refs.lo(a)), get.go(p, t, Ex.Wasm.Refs.lo(b))),
        Bool.pick(Sx.Wasm.Value, Cmp.is_lt(order(p, t, u)), get.go(1n+p, WCon{False{}, t}, a), get.go(1n+p, WCon{False{}, t}, b)),
        get.splice(p, t, u, Ex.Wasm.Refs.lo(a), Ex.Wasm.Refs.lo(b)),
        pick.eq(Cmp.is_lt(order(p, t, u)), get.go(p, t, Ex.Wasm.Refs.lo(a)), get.go(1n+p, WCon{False{}, t}, a), get.go(p, t, Ex.Wasm.Refs.lo(b)), get.go(1n+p, WCon{False{}, t}, b), get.lo(p, t, a), get.lo(p, t, b)))
    case 1n++p WCon{False{}, +t} WCon{True{}, _}:
      get.lo(p, t, a)
    case 1n++p WCon{True{}, +t} WCon{False{}, _}:
      get.hi(p, t, b)
    case 1n++p WCon{True{}, +t} WCon{True{}, +u}:
      Equal.trans(Sx.Wasm.Value, get.go(p, t, Ex.Wasm.Refs.splice.go(p, u, Ex.Wasm.Refs.hi(a), Ex.Wasm.Refs.hi(b))),
        Bool.pick(Sx.Wasm.Value, Cmp.is_lt(order(p, t, u)), get.go(p, t, Ex.Wasm.Refs.hi(a)), get.go(p, t, Ex.Wasm.Refs.hi(b))),
        Bool.pick(Sx.Wasm.Value, Cmp.is_lt(order(p, t, u)), get.go(1n+p, WCon{True{}, t}, a), get.go(1n+p, WCon{True{}, t}, b)),
        get.splice(p, t, u, Ex.Wasm.Refs.hi(a), Ex.Wasm.Refs.hi(b)),
        pick.eq(Cmp.is_lt(order(p, t, u)), get.go(p, t, Ex.Wasm.Refs.hi(a)), get.go(1n+p, WCon{True{}, t}, a), get.go(p, t, Ex.Wasm.Refs.hi(b)), get.go(1n+p, WCon{True{}, t}, b), get.hi(p, t, a), get.hi(p, t, b)))

# At a number
# -----------

# the reference i
def Refs.at(t: Ex.Wasm.Refs, i: Nat) -> Sx.Wasm.Value:
  Ex.Wasm.Refs.get(t, N.from(Nu.n64(), i))

def Small(i: Nat) -> Data:
  {N.fits(Nu.n64(), i) == True{} : Bool}

def at.splice(+a: Ex.Wasm.Refs, +b: Ex.Wasm.Refs, +i: Nat, +j: Nat, +hi: Small(i), +hj: Small(j)) ->
  {Refs.at(Ex.Wasm.Refs.splice(a, b, N.from(Nu.n64(), i)), j) == Bool.pick(Sx.Wasm.Value, Nat.is_lt(j, i), Refs.at(a, j), Refs.at(b, j)) : Sx.Wasm.Value}:
  +wi = N.from(Nu.n64(), i)
  +wj = N.from(Nu.n64(), j)
  +e = Equal.trans(Cmp, order(Nu.n64(), In.Int.rev(Nu.n64(), wj), In.Int.rev(Nu.n64(), wi)), Word.cmp(Nu.n64(), wj, wi), Nat.cmp(j, i), order.rev(Nu.n64(), wj, wi), Q.cmp(Nu.n64(), j, i, hj, hi))
  %e : {Refs.at(Ex.Wasm.Refs.splice(a, b, wi), j) == Bool.pick(Sx.Wasm.Value, Cmp.is_lt(_), Refs.at(a, j), Refs.at(b, j)) : Sx.Wasm.Value}
  get.splice(Nu.n64(), In.Int.rev(Nu.n64(), wj), In.Int.rev(Nu.n64(), wi), a, b)

# after a write at i
def at.set(+t: Ex.Wasm.Refs, +i: Nat, +v: Sx.Wasm.Value, +j: Nat, +hi: Small(1n+i), +hj: Small(j)) ->
  {Refs.at(Ex.Wasm.Refs.set(t, N.from(Nu.n64(), i), v), j) == Bool.pick(Sx.Wasm.Value, Nat.is_lt(j, i), Refs.at(t, j), Bool.pick(Sx.Wasm.Value, Nat.is_lt(j, 1n+i), v, Refs.at(t, j))) : Sx.Wasm.Value}:
  +b = Ex.Wasm.Refs.splice(Ex.Wasm.Refs.all{v}, t, N.from(Nu.n64(), 1n+i))
  Equal.trans(Sx.Wasm.Value, Refs.at(Ex.Wasm.Refs.splice(t, b, N.from(Nu.n64(), i)), j), Bool.pick(Sx.Wasm.Value, Nat.is_lt(j, i), Refs.at(t, j), Refs.at(b, j)),
    Bool.pick(Sx.Wasm.Value, Nat.is_lt(j, i), Refs.at(t, j), Bool.pick(Sx.Wasm.Value, Nat.is_lt(j, 1n+i), v, Refs.at(t, j))),
    at.splice(t, b, i, j, N.fits.pred(Nu.n64(), i, hi), hj),
    pick.eq(Nat.is_lt(j, i), Refs.at(t, j), Refs.at(t, j), Refs.at(b, j), Bool.pick(Sx.Wasm.Value, Nat.is_lt(j, 1n+i), v, Refs.at(t, j)), {==},
      Equal.trans(Sx.Wasm.Value, Refs.at(b, j), Bool.pick(Sx.Wasm.Value, Nat.is_lt(j, 1n+i), Refs.at(Ex.Wasm.Refs.all{v}, j), Refs.at(t, j)), Bool.pick(Sx.Wasm.Value, Nat.is_lt(j, 1n+i), v, Refs.at(t, j)),
        at.splice(Ex.Wasm.Refs.all{v}, t, 1n+i, j, hi, hj),
        pick.eq(Nat.is_lt(j, 1n+i), Refs.at(Ex.Wasm.Refs.all{v}, j), v, Refs.at(t, j), Refs.at(t, j), get.all(Nu.n64(), In.Int.rev(Nu.n64(), N.from(Nu.n64(), j)), v), {==}))))

# the references with the values xs from i on
def Refs.write(xs: List<&2, Sx.Wasm.Value>, i: Nat, t: Ex.Wasm.Refs) -> Ex.Wasm.Refs:
  Ex.Wasm.Refs.write(xs, N.from(Nu.n64(), i), t)

def Len(xs: List<&2, Sx.Wasm.Value>) -> Nat:
  List.length(&2, Sx.Wasm.Value, xs)

def small.next(+n: Nat, +i: Nat, h: Small(1n+Nat.add(n, i))) -> Small(Nat.add(n, 1n+i)):
  %Equal.sym(Nat, Nat.add(n, 1n+i), 1n+Nat.add(n, i), K.add.succ(n, i)) : {N.fits(Nu.n64(), _) == True{} : Bool}
  h

# what is before i stays
def write.below(xs: List<&2, Sx.Wasm.Value>, +i: Nat, +t: Ex.Wasm.Refs, +j: Nat, +h: Small(Nat.add(Len(xs), i)), +l: {Nat.is_lt(j, i) == True{} : Bool}) ->
  {Refs.at(Refs.write(xs, i, t), j) == Refs.at(t, j) : Sx.Wasm.Value}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +hi = N.fits.part(Len(rest), Nu.n64(), 1n+i, small.next(Len(rest), i, h))
      +hj = N.fits.le(Nu.n64(), j, 1n+i, K.le.succ(j, i, K.lt.weak(j, i, l)), hi)
      +u = Ex.Wasm.Refs.set(t, N.from(Nu.n64(), i), x)
      Equal.trans(Sx.Wasm.Value, Refs.at(Refs.write(rest, 1n+i, u), j), Refs.at(u, j), Refs.at(t, j),
        write.below(rest, 1n+i, u, j, small.next(Len(rest), i, h), K.lt.succ(j, i, l)),
        Equal.trans(Sx.Wasm.Value, Refs.at(u, j), Bool.pick(Sx.Wasm.Value, Nat.is_lt(j, i), Refs.at(t, j), Bool.pick(Sx.Wasm.Value, Nat.is_lt(j, 1n+i), x, Refs.at(t, j))), Refs.at(t, j),
          at.set(t, i, x, j, hi, hj),
          Equal.cong(Bool, Sx.Wasm.Value, b => Bool.pick(Sx.Wasm.Value, b, Refs.at(t, j), Bool.pick(Sx.Wasm.Value, Nat.is_lt(j, 1n+i), x, Refs.at(t, j))), Nat.is_lt(j, i), True{}, l)))

def set.same(+t: Ex.Wasm.Refs, +i: Nat, +v: Sx.Wasm.Value, +hi: Small(1n+i)) -> {Refs.at(Ex.Wasm.Refs.set(t, N.from(Nu.n64(), i), v), i) == v : Sx.Wasm.Value}:
  Equal.trans(Sx.Wasm.Value, Refs.at(Ex.Wasm.Refs.set(t, N.from(Nu.n64(), i), v), i), Bool.pick(Sx.Wasm.Value, Nat.is_lt(i, i), Refs.at(t, i), Bool.pick(Sx.Wasm.Value, Nat.is_lt(i, 1n+i), v, Refs.at(t, i))), v,
    at.set(t, i, v, i, hi, N.fits.pred(Nu.n64(), i, hi)),
    (%Equal.sym(Bool, Nat.is_lt(i, i), False{}, U.lt.no(i, i, K.le.refl(i))) : {Bool.pick(Sx.Wasm.Value, _, Refs.at(t, i), Bool.pick(Sx.Wasm.Value, Nat.is_lt(i, 1n+i), v, Refs.at(t, i))) == v : Sx.Wasm.Value};
     %Equal.sym(Bool, Nat.is_lt(i, 1n+i), True{}, K.lt.next(i)) : {Bool.pick(Sx.Wasm.Value, _, v, Refs.at(t, i)) == v : Sx.Wasm.Value};
     {==}
     : {Bool.pick(Sx.Wasm.Value, Nat.is_lt(i, i), Refs.at(t, i), Bool.pick(Sx.Wasm.Value, Nat.is_lt(i, 1n+i), v, Refs.at(t, i))) == v : Sx.Wasm.Value}))

# the value number d of xs is at i + d
def write.at(xs: List<&2, Sx.Wasm.Value>, +i: Nat, +t: Ex.Wasm.Refs, d: Nat, -v: Sx.Wasm.Value, +h: Small(Nat.add(Len(xs), i)), g: {List.get(&2, Sx.Wasm.Value, xs, d) == Some{v} : Maybe<&2, Sx.Wasm.Value>}) ->
  {Refs.at(Refs.write(xs, i, t), Nat.add(d, i)) == v : Sx.Wasm.Value}:
  match xs d:
    case Nil{} +d0:
      K.none.some(Sx.Wasm.Value, {Refs.at(t, Nat.add(d0, i)) == v : Sx.Wasm.Value}, v, g)
    case Con{+x, +rest} 0n:
      +u = Ex.Wasm.Refs.set(t, N.from(Nu.n64(), i), x)
      %K.some.inj(Sx.Wasm.Value, x, v, g) : {Refs.at(Refs.write(rest, 1n+i, u), i) == _ : Sx.Wasm.Value}
      Equal.trans(Sx.Wasm.Value, Refs.at(Refs.write(rest, 1n+i, u), i), Refs.at(u, i), x,
        write.below(rest, 1n+i, u, i, small.next(Len(rest), i, h), K.lt.next(i)),
        set.same(t, i, x, N.fits.part(Len(rest), Nu.n64(), 1n+i, small.next(Len(rest), i, h))))
    case Con{+x, +rest} 1n++e:
      %K.add.succ(e, i) : {Refs.at(Refs.write(rest, 1n+i, Ex.Wasm.Refs.set(t, N.from(Nu.n64(), i), x)), _) == v : Sx.Wasm.Value}
      write.at(rest, 1n+i, Ex.Wasm.Refs.set(t, N.from(Nu.n64(), i), x), e, v, small.next(Len(rest), i, h), g)

# The table
# ---------

# the functions i to i + n
def Funcs(n: Nat, +i: Nat) -> List<&2, Sx.Wasm.Value>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Sx.Wasm.Value.func{U32.from_nat(i)}, Funcs(p, 1n+i)}

def funcs.len(n: Nat, +i: Nat) -> {Len(Funcs(n, i)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, k => 1n+k, Len(Funcs(p, 1n+i)), p, funcs.len(p, 1n+i))

def funcs.get(n: Nat, +i: Nat, d: Nat, h: {Nat.is_lt(d, n) == True{} : Bool}) -> {List.get(&2, Sx.Wasm.Value, Funcs(n, i), d) == Some{Sx.Wasm.Value.func{U32.from_nat(Nat.add(d, i))}} : Maybe<&2, Sx.Wasm.Value>}:
  match n d:
    case 0n +d0:
      K.lt.zero({None{} == Some{Sx.Wasm.Value.func{U32.from_nat(Nat.add(d0, i))}} : Maybe<&2, Sx.Wasm.Value>}, d0, h)
    case 1n+_ 0n:
      {==}
    case 1n++p 1n++e:
      %K.add.succ(e, i) : {List.get(&2, Sx.Wasm.Value, Funcs(p, 1n+i), e) == Some{Sx.Wasm.Value.func{U32.from_nat(_)}} : Maybe<&2, Sx.Wasm.Value>}
      funcs.get(p, 1n+i, e, h)

# the table of a module of n functions
def Table(+n: Nat) -> Ex.Wasm.Tab:
  Ex.Wasm.Tab{False{}, H.W64(0, U32.from_nat(n)), None{}, Refs.write(Funcs(n, 0n), 0n, Ex.Wasm.Refs.all{Sx.Wasm.Value.null{Sx.Wasm.Heaptype.func{}}})}

# i + k <= n, as the model tests it
def inside(+n: Nat, +i: Nat, +k: Nat, +hn: Small(n), +h: {Nat.is_le(Nat.add(i, k), n) == True{} : Bool}) -> {Ex.Wasm.fits64(N.from(Nu.n64(), n), N.from(Nu.n64(), i), N.from(Nu.n64(), k)) == True{} : Bool}:
  +hs = N.fits.le(Nu.n64(), Nat.add(i, k), n, h, hn)
  %Equal.sym(Word(Nu.n80()), Mm.Wasm.Mem.wide(N.from(Nu.n64(), i)), N.from(Nu.n80(), i), N.pad(i, Nu.n64(), Nu.n16(), N.fits.add(Nu.n64(), i, k, hs))) :
    {Cmp.is_le(Word.cmp(Nu.n80(), Word.add(Nu.n80(), _, Mm.Wasm.Mem.wide(N.from(Nu.n64(), k))), Mm.Wasm.Mem.wide(N.from(Nu.n64(), n)))) == True{} : Bool}
  %Equal.sym(Word(Nu.n80()), Mm.Wasm.Mem.wide(N.from(Nu.n64(), k)), N.from(Nu.n80(), k), N.pad(k, Nu.n64(), Nu.n16(), N.fits.part(i, Nu.n64(), k, hs))) :
    {Cmp.is_le(Word.cmp(Nu.n80(), Word.add(Nu.n80(), N.from(Nu.n80(), i), _), Mm.Wasm.Mem.wide(N.from(Nu.n64(), n)))) == True{} : Bool}
  %Equal.sym(Word(Nu.n80()), Mm.Wasm.Mem.wide(N.from(Nu.n64(), n)), N.from(Nu.n80(), n), N.pad(n, Nu.n64(), Nu.n16(), hn)) :
    {Cmp.is_le(Word.cmp(Nu.n80(), Word.add(Nu.n80(), N.from(Nu.n80(), i), N.from(Nu.n80(), k)), _)) == True{} : Bool}
  %Equal.sym(Word(Nu.n80()), Word.add(Nu.n80(), N.from(Nu.n80(), i), N.from(Nu.n80(), k)), N.from(Nu.n80(), Nat.add(i, k)), N.add(i, k, Nu.n80())) :
    {Cmp.is_le(Word.cmp(Nu.n80(), _, N.from(Nu.n80(), n))) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(Nu.n80(), N.from(Nu.n80(), Nat.add(i, k)), N.from(Nu.n80(), n)), Nat.cmp(Nat.add(i, k), n), Q.cmp(Nu.n80(), Nat.add(i, k), n, N.fits.more(Nu.n64(), Nu.n16(), Nat.add(i, k), hs), N.fits.more(Nu.n64(), Nu.n16(), n, hn))) :
    {Cmp.is_le(_) == True{} : Bool}
  h

def small32(+n: Nat, +h: {N.fits(Nu.n32(), n) == True{} : Bool}) -> Small(n):
  N.fits.more(Nu.n32(), Nu.n32(), n, h)

def entry.at(+n: Nat, +i: Nat, +hn: {N.fits(Nu.n32(), n) == True{} : Bool}, +h: {Nat.is_lt(i, n) == True{} : Bool}) ->
  {Refs.at(Refs.write(Funcs(n, 0n), 0n, Ex.Wasm.Refs.all{Sx.Wasm.Value.null{Sx.Wasm.Heaptype.func{}}}), i) == Sx.Wasm.Value.func{U32.from_nat(i)} : Sx.Wasm.Value}:
  %K.add.zero(i) : {Refs.at(Refs.write(Funcs(n, 0n), 0n, Ex.Wasm.Refs.all{Sx.Wasm.Value.null{Sx.Wasm.Heaptype.func{}}}), _) == Sx.Wasm.Value.func{U32.from_nat(_)} : Sx.Wasm.Value}
  write.at(Funcs(n, 0n), 0n, Ex.Wasm.Refs.all{Sx.Wasm.Value.null{Sx.Wasm.Heaptype.func{}}}, i, Sx.Wasm.Value.func{U32.from_nat(Nat.add(i, 0n))},
    (%Equal.sym(Nat, Nat.add(Len(Funcs(n, 0n)), 0n), Len(Funcs(n, 0n)), K.add.zero(Len(Funcs(n, 0n)))) : {N.fits(Nu.n64(), _) == True{} : Bool};
     %Equal.sym(Nat, Len(Funcs(n, 0n)), n, funcs.len(n, 0n)) : {N.fits(Nu.n64(), _) == True{} : Bool};
     small32(n, hn) : Small(Nat.add(Len(Funcs(n, 0n)), 0n))),
    funcs.get(n, 0n, i, h))

# the function i is at the index i
def entry(+n: Nat, +i: Nat, +hn: {N.fits(Nu.n32(), n) == True{} : Bool}, +h: {Nat.is_lt(i, n) == True{} : Bool}) ->
  {Ex.Wasm.table.entry(Some{Table(n)}, Ex.Wasm.addr(Ms.Num(i))) == Some{Sx.Wasm.Value.func{U32.from_nat(i)}} : Maybe<&2, Sx.Wasm.Value>}:
  +refs = Refs.write(Funcs(n, 0n), 0n, Ex.Wasm.Refs.all{Sx.Wasm.Value.null{Sx.Wasm.Heaptype.func{}}})
  +hi = N.fits.le(Nu.n32(), i, n, K.lt.weak(i, n, h), hn)
  %Equal.sym(Word(Nu.n64()), Ex.Wasm.addr(Ms.Num(i)), N.from(Nu.n64(), i), Ms.addr(i, hi)) :
    {Bool.pick(Maybe<&2, Sx.Wasm.Value>, Ex.Wasm.fits64(H.W64(0, U32.from_nat(n)), _, Ex.Wasm.one()), Some{Ex.Wasm.Refs.get(refs, _)}, None{}) == Some{Sx.Wasm.Value.func{U32.from_nat(i)}} : Maybe<&2, Sx.Wasm.Value>}
  %Equal.sym(Word(Nu.n64()), H.W64(0, U32.from_nat(n)), N.from(Nu.n64(), n), Q.wide(n, hn)) :
    {Bool.pick(Maybe<&2, Sx.Wasm.Value>, Ex.Wasm.fits64(_, N.from(Nu.n64(), i), N.from(Nu.n64(), 1n)), Some{Refs.at(refs, i)}, None{}) == Some{Sx.Wasm.Value.func{U32.from_nat(i)}} : Maybe<&2, Sx.Wasm.Value>}
  %Equal.sym(Bool, Ex.Wasm.fits64(N.from(Nu.n64(), n), N.from(Nu.n64(), i), N.from(Nu.n64(), 1n)), True{},
    inside(n, i, 1n, small32(n, hn), (%K.add.comm(1n, i) : {Nat.is_le(_, n) == True{} : Bool}; K.lt.le(i, n, h) : {Nat.is_le(Nat.add(i, 1n), n) == True{} : Bool}))) :
    {Bool.pick(Maybe<&2, Sx.Wasm.Value>, _, Some{Refs.at(refs, i)}, None{}) == Some{Sx.Wasm.Value.func{U32.from_nat(i)}} : Maybe<&2, Sx.Wasm.Value>}
  Equal.cong(Sx.Wasm.Value, Maybe<&2, Sx.Wasm.Value>, v => Some{v}, Refs.at(refs, i), Sx.Wasm.Value.func{U32.from_nat(i)},
    entry.at(n, i, hn, h))
