import Base
import ../../../Shared/leaf.bend as Lf
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ./array.bend as Ar
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/double.bend as Dou
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/nums.bend as Nu

# Places of an array
# ==================
#
# Two numbers below the size of an array that differ are two places of it.

# 2^d
def Pow(d: Nat) -> Nat:
  match d:
    case 0n:
      1n
    case 1n+p:
      Nat.double(Pow(p))

# a has 2^d elements, each one d steps down
def Full(-T: Data, d: Nat, a: Lf.Leaf<T>) -> Data:
  match d a:
    case 0n Lf.Leaf.one{_}:
      Unit
    case 1n++p Lf.Leaf.two{xs, ys}:
      Ar.Both<Full(T, p, xs), Full(T, p, ys)>
    case _ _:
      Empty

# a has 2^d elements for some d, and an U32 counts them
type Uses<-a: Lf.Leaf<U32>> is Data:
  Uses{d: Nat, hd: Bo.True(Nat.is_le(d, 24n)), fu: Full(U32, d, a)}

def le_double(n: Nat) -> Bo.True(Nat.is_le(n, Nat.double(n))):
  match n:
    case 0n:
      {==}
    case 1n++p:
      K.le.succ(p, Nat.double(p), le_double(p))

def half_double(n: Nat) -> {Q.half(Nat.double(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, m => 1n+m, Q.half(Nat.double(p)), p, half_double(p))

def fits_pred(+p: Nat, h: Bo.True(N.fits(Nu.n32(), Nat.double(Pow(p))))) -> Bo.True(N.fits(Nu.n32(), Pow(p))):
  N.fits.le(Nu.n32(), Pow(p), Nat.double(Pow(p)), le_double(Pow(p)), h)

def fits_below(+i: Nat, +n: Nat, h: Bo.True(Nat.is_lt(i, n)), hn: Bo.True(N.fits(Nu.n32(), n))) -> Bo.True(N.fits(Nu.n32(), i)):
  N.fits.le(Nu.n32(), i, n, K.lt.weak(i, n, h), hn)

# the half of 2^(1+p)
def shr_pow(+p: Nat, h: Bo.True(N.fits(Nu.n32(), Nat.double(Pow(p))))) -> {U32.shr(U.U(Nat.double(Pow(p)))) == U.U(Pow(p)) : U32}:
  %half_double(Pow(p)) : {U32.shr(U.U(Nat.double(Pow(p)))) == U.U(_) : U32}
  U321.shr.half(Nat.double(Pow(p)), h)

def lt_u(+a: Nat, +b: Nat, ha: Bo.True(N.fits(Nu.n32(), a)), hb: Bo.True(N.fits(Nu.n32(), b))) -> {U32.is_lt(U.U(a), U.U(b)) == Nat.is_lt(a, b) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(U.U(a), U.U(b)), Nat.cmp(a, b), U.cmp(a, b, ha, hb))

# i - P < P when i < 2 P
def sub_lt(+i: Nat, P: Nat, +n: Nat, h: Bo.True(Nat.is_lt(i, Nat.add(P, n))), g: Bo.False(Nat.is_lt(i, P)), z: Bo.True(Nat.is_lt(0n, n))) -> Bo.True(Nat.is_lt(Nat.sub(i, P), n)):
  match i P:
    case i 0n:
      %Equal.sym(Nat, Nat.sub(i, 0n), i, K.sub.zero(i)) : Bo.True(Nat.is_lt(_, n))
      h
    case 0n 1n+q:
      z
    case 1n++k 1n+q:
      sub_lt(k, q, n, h, g, z)

def pow_pos(d: Nat) -> Bo.True(Nat.is_lt(0n, Pow(d))):
  match d:
    case 0n:
      {==}
    case 1n++p:
      K.lt.le.lt(0n, Pow(p), Nat.double(Pow(p)), pow_pos(p), le_double(Pow(p)))

def sub_pow(+i: Nat, +p: Nat, h: Bo.True(Nat.is_lt(i, Pow(1n+p))), g: Bo.False(Nat.is_lt(i, Pow(p)))) -> Bo.True(Nat.is_lt(Nat.sub(i, Pow(p)), Pow(p))):
  sub_lt(i, Pow(p), Pow(p), (%Q.twice(Pow(p)) : Bo.True(Nat.is_lt(i, _)); h), g, pow_pos(p))

# numbers from P on that differ, differ without P
def sub_ne(i: Nat, j: Nat, P: Nat, gi: Bo.False(Nat.is_lt(i, P)), gj: Bo.False(Nat.is_lt(j, P)), ne: Bo.False(Nat.is_eq(i, j))) -> Bo.False(Nat.is_eq(Nat.sub(i, P), Nat.sub(j, P))):
  match i j P:
    case +i +j 0n:
      %Equal.sym(Nat, Nat.sub(i, 0n), i, K.sub.zero(i)) : Bo.False(Nat.is_eq(_, Nat.sub(j, 0n)))
      %Equal.sym(Nat, Nat.sub(j, 0n), j, K.sub.zero(j)) : Bo.False(Nat.is_eq(i, _))
      ne
    case 0n +j 1n+q:
      Ar.no(Bo.False(Nat.is_eq(Nat.sub(0n, 1n+q), Nat.sub(j, 1n+q))), Equal.sym(Bool, True{}, False{}, gi))
    case 1n+a 0n 1n+q:
      Ar.no(Bo.False(Nat.is_eq(Nat.sub(1n+a, 1n+q), Nat.sub(0n, 1n+q))), Equal.sym(Bool, True{}, False{}, gj))
    case 1n+a 1n+b 1n+q:
      sub_ne(a, b, q, gi, gj, ne)

# whether the way of i goes to the first half of 2^(1+p) elements
def First(+n: U32, i: U32) -> Bool:
  U32.is_lt(i, U32.shr(n))

def first_is(+p: Nat, +i: Nat, +h: Bo.True(N.fits(Nu.n32(), Pow(1n+p))), hi: Bo.True(Nat.is_lt(i, Pow(1n+p)))) -> {First(U.U(Pow(1n+p)), U.U(i)) == Nat.is_lt(i, Pow(p)) : Bool}:
  %Equal.sym(U32, U32.shr(U.U(Pow(1n+p))), U.U(Pow(p)), shr_pow(p, h)) : {U32.is_lt(U.U(i), _) == Nat.is_lt(i, Pow(p)) : Bool}
  lt_u(i, Pow(p), fits_below(i, Pow(1n+p), hi, h), fits_pred(p, h))

# the goal for a and the places i and j
def Parted(-T: Data, a: Lf.Leaf<T>, +n: U32, +i: U32, +j: U32) -> Data:
  Bo.True(Ar.Apart(T, a, n, i, j, First(n, i), First(n, j)))

def sub_u(+i: Nat, +p: Nat, h: Bo.False(Nat.is_lt(i, Pow(p)))) -> {U32.sub(U.U(i), U.U(Pow(p))) == U.U(Nat.sub(i, Pow(p))) : U32}:
  U.sub(i, Pow(p), K.lt.not(i, Pow(p), h))

# the law for arrays of 2^p elements
def Half(-T: Data, +p: Nat, xs: Lf.Leaf<T>) -> Type:
  @+i: Nat -> @+j: Nat -> @+hi: Bo.True(Nat.is_lt(i, Pow(p))) -> @+hj: Bo.True(Nat.is_lt(j, Pow(p))) -> @ne: Bo.False(Nat.is_eq(i, j)) -> Parted(T, xs, U.U(Pow(p)), U.U(i), U.U(j))

def apart_node(-T: Data, +p: Nat, -xs: Lf.Leaf<T>, -ys: Lf.Leaf<T>, +i: Nat, +j: Nat, y: Bool, z: Bool, +h: Bo.True(N.fits(Nu.n32(), Pow(1n+p))), +hi: Bo.True(Nat.is_lt(i, Pow(1n+p))), +hj: Bo.True(Nat.is_lt(j, Pow(1n+p))), ne: Bo.False(Nat.is_eq(i, j)), +ey: {Nat.is_lt(i, Pow(p)) == y : Bool}, +ez: {Nat.is_lt(j, Pow(p)) == z : Bool}, l: Half(T, p, xs), r: Half(T, p, ys)) -> Bo.True(Ar.Apart(T, Lf.Leaf.two{xs, ys}, U.U(Pow(1n+p)), U.U(i), U.U(j), y, z)):
  match y z:
    case True{} True{}:
      %Equal.sym(U32, U32.shr(U.U(Pow(1n+p))), U.U(Pow(p)), shr_pow(p, h)) : Bo.True(Ar.Apart(T, xs, _, U.U(i), U.U(j), U32.is_lt(U.U(i), U32.shr(_)), U32.is_lt(U.U(j), U32.shr(_))))
      l(i, j, ey, ez, ne)
    case False{} False{}:
      %Equal.sym(U32, U32.shr(U.U(Pow(1n+p))), U.U(Pow(p)), shr_pow(p, h)) : Bo.True(Ar.Apart(T, ys, _, U32.sub(U.U(i), _), U32.sub(U.U(j), _), U32.is_lt(U32.sub(U.U(i), _), U32.shr(_)), U32.is_lt(U32.sub(U.U(j), _), U32.shr(_))))
      %Equal.sym(U32, U32.sub(U.U(i), U.U(Pow(p))), U.U(Nat.sub(i, Pow(p))), sub_u(i, p, ey)) : Bo.True(Ar.Apart(T, ys, U.U(Pow(p)), _, U32.sub(U.U(j), U.U(Pow(p))), U32.is_lt(_, U32.shr(U.U(Pow(p)))), U32.is_lt(U32.sub(U.U(j), U.U(Pow(p))), U32.shr(U.U(Pow(p))))))
      %Equal.sym(U32, U32.sub(U.U(j), U.U(Pow(p))), U.U(Nat.sub(j, Pow(p))), sub_u(j, p, ez)) : Bo.True(Ar.Apart(T, ys, U.U(Pow(p)), U.U(Nat.sub(i, Pow(p))), _, U32.is_lt(U.U(Nat.sub(i, Pow(p))), U32.shr(U.U(Pow(p)))), U32.is_lt(_, U32.shr(U.U(Pow(p))))))
      r(Nat.sub(i, Pow(p)), Nat.sub(j, Pow(p)), sub_pow(i, p, hi, ey), sub_pow(j, p, hj, ez), sub_ne(i, j, Pow(p), ey, ez, ne))
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}

# places that differ part
def apart(-T: Data, d: Nat, a: Lf.Leaf<T>, f: Full(T, d, a), +h: Bo.True(N.fits(Nu.n32(), Pow(d)))) -> Half(T, d, a):
  match d a:
    case 0n Lf.Leaf.one{x}:
      +i => +j => +hi => +hj => ne =>
        Ar.no(Parted(T, Lf.Leaf.one{x}, U.U(Pow(0n)), U.U(i), U.U(j)),
          (%ne : Bo.True(_);
           %Equal.sym(Nat, i, 0n, K.lt.one(i, hi)) : Bo.True(Nat.is_eq(_, j));
           %Equal.sym(Nat, j, 0n, K.lt.one(j, hj)) : Bo.True(Nat.is_eq(0n, _));
           {==} : Bo.True(False{})))
    case 0n Lf.Leaf.two{xs, ys}:
      Empty.absurd(Half(T, 0n, Lf.Leaf.two{xs, ys}), f)
    case 1n+p Lf.Leaf.one{x}:
      Empty.absurd(Half(T, 1n+p, Lf.Leaf.one{x}), f)
    case 1n++p Lf.Leaf.two{xs, ys}:
      Ar.Both{l, r} = f
      +i => +j => +hi => +hj => ne =>
        (%Equal.sym(Bool, First(U.U(Pow(1n+p)), U.U(i)), Nat.is_lt(i, Pow(p)), first_is(p, i, h, hi)) : Bo.True(Ar.Apart(T, Lf.Leaf.two{xs, ys}, U.U(Pow(1n+p)), U.U(i), U.U(j), _, First(U.U(Pow(1n+p)), U.U(j))));
         %Equal.sym(Bool, First(U.U(Pow(1n+p)), U.U(j)), Nat.is_lt(j, Pow(p)), first_is(p, j, h, hj)) : Bo.True(Ar.Apart(T, Lf.Leaf.two{xs, ys}, U.U(Pow(1n+p)), U.U(i), U.U(j), Nat.is_lt(i, Pow(p)), _));
         apart_node(T, p, xs, ys, i, j, Nat.is_lt(i, Pow(p)), Nat.is_lt(j, Pow(p)), h, hi, hj, ne, {==}, {==}, apart(T, p, xs, l, fits_pred(p, h)), apart(T, p, ys, r, fits_pred(p, h))) : Parted(T, Lf.Leaf.two{xs, ys}, U.U(Pow(1n+p)), U.U(i), U.U(j)))

# Reads and writes
# ----------------

def Size(-T: Data, a: Lf.Leaf<T>) -> U32:
  match a:
    case Lf.Leaf.one{_}:
      1
    case Lf.Leaf.two{xs, _}:
      U32.shl(Size(T, xs))

def size_go(-T: Data, a: Lf.Leaf<T>) -> {Array.size(T, Ar.arr(T, a)) == (Ar.arr(T, a), Size(T, a)) : Array<T> & U32}:
  match a:
    case Lf.Leaf.one{_}:
      {==}
    case Lf.Leaf.two{+xs, +ys}:
      %Equal.sym(Array<T> & U32, Array.size(T, Ar.arr(T, xs)), (Ar.arr(T, xs), Size(T, xs)), size_go(T, xs)) : {Array.size.node(T, Ar.arr(T, ys), _) == (Ar.arr(T, Lf.Leaf.two{xs, ys}), U32.shl(Size(T, xs))) : Array<T> & U32}
      {==}

# the place of the index i
def Wrap(n: U32, i: U32) -> U32:
  U32.and(i, U32.sub(n, 1))

# the element at i
def At(-T: Data, +a: Lf.Leaf<T>, +i: U32) -> T:
  +n = Size(T, a)
  Ar.Look(T, a, n, Wrap(n, i), First(n, Wrap(n, i)))

# a with v at i
def With(-T: Data, +a: Lf.Leaf<T>, +i: U32, v: T) -> Lf.Leaf<T>:
  +n = Size(T, a)
  Ar.Put(T, a, n, Wrap(n, i), v, First(n, Wrap(n, i)))

def get_is(-T: Data, +a: Lf.Leaf<T>, +i: U32) -> {Array.get(T, Ar.arr(T, a), i) == (Ar.arr(T, a), At(T, a, i)) : Array<T> & T}:
  +n = Size(T, a)
  %Equal.sym(Array<T> & U32, Array.size(T, Ar.arr(T, a)), (Ar.arr(T, a), n), size_go(T, a)) : {Array.get.at(T, i, _) == (Ar.arr(T, a), At(T, a, i)) : Array<T> & T}
  Ar.get_go(T, a, n, Wrap(n, i), First(n, Wrap(n, i)))

def set_is(-T: Data, +a: Lf.Leaf<T>, +i: U32, +v: T) -> {Array.set(T, Ar.arr(T, a), i, v) == Ar.arr(T, With(T, a, i, v)) : Array<T>}:
  +n = Size(T, a)
  +w = Wrap(n, i)
  %Equal.sym(Array<T> & U32, Array.size(T, Ar.arr(T, a)), (Ar.arr(T, a), n), size_go(T, a)) : {Array.set.fin(T, Array.swap.at(T, i, v, _)) == Ar.arr(T, With(T, a, i, v)) : Array<T>}
  %Equal.sym(Array<T> & T, Array.swap.go(T, Ar.arr(T, a), n, w, v, First(n, w)), (Ar.arr(T, With(T, a, i, v)), At(T, a, i)), Ar.swap_go(T, a, n, w, v, First(n, w))) : {Array.set.fin(T, _) == Ar.arr(T, With(T, a, i, v)) : Array<T>}
  {==}

# a write keeps the size, and the form
def put_size(-T: Data, a: Lf.Leaf<T>, +n: U32, +i: U32, -v: T, z: Bool) -> {Size(T, Ar.Put(T, a, n, i, v, z)) == Size(T, a) : U32}:
  match a z:
    case Lf.Leaf.one{_} _:
      {==}
    case Lf.Leaf.two{xs, ys} True{}:
      +h = U32.shr(n)
      Equal.cong(U32, U32, m => U32.shl(m), Size(T, Ar.Put(T, xs, h, i, v, U32.is_lt(i, U32.shr(h)))), Size(T, xs), put_size(T, xs, h, i, v, U32.is_lt(i, U32.shr(h))))
    case Lf.Leaf.two{_, _} False{}:
      {==}

def put_full(-T: Data, d: Nat, a: Lf.Leaf<T>, +n: U32, +i: U32, -v: T, z: Bool, f: Full(T, d, a)) -> Full(T, d, Ar.Put(T, a, n, i, v, z)):
  match d a z:
    case 0n Lf.Leaf.one{_} _:
      f
    case 0n Lf.Leaf.two{xs, ys} +z:
      Empty.absurd(Full(T, 0n, Ar.Put(T, Lf.Leaf.two{xs, ys}, n, i, v, z)), f)
    case 1n+p Lf.Leaf.one{x} +z:
      Empty.absurd(Full(T, 1n+p, Ar.Put(T, Lf.Leaf.one{x}, n, i, v, z)), f)
    case 1n+p Lf.Leaf.two{xs, _} True{}:
      Ar.Both{l, r} = f
      +h = U32.shr(n)
      Ar.Both{put_full(T, p, xs, h, i, v, U32.is_lt(i, U32.shr(h)), l), r}
    case 1n+p Lf.Leaf.two{_, ys} False{}:
      Ar.Both{l, r} = f
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      Ar.Both{l, put_full(T, p, ys, h, j, v, U32.is_lt(j, U32.shr(h)), r)}

# the size of an array of 2^d elements
def shl_u(+n: Nat) -> {U32.shl(U.U(n)) == U.U(Nat.double(n)) : U32}:
  %Equal.sym(U32, U.U(n), U32{N.from(Nu.n32(), n)}, N.u32.from(n)) : {U32.shl(_) == U.U(Nat.double(n)) : U32}
  %Equal.sym(U32, U.U(Nat.double(n)), U32{N.from(Nu.n32(), Nat.double(n))}, N.u32.from(Nat.double(n))) : {U32.shl(U32{N.from(Nu.n32(), n)}) == _ : U32}
  Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.shl(Nu.n32(), N.from(Nu.n32(), n)), N.from(Nu.n32(), Nat.double(n)), Q.shl.one(Nu.n32(), n))

def full_size(-T: Data, d: Nat, a: Lf.Leaf<T>, f: Full(T, d, a)) -> {Size(T, a) == U.U(Pow(d)) : U32}:
  match d a:
    case 0n Lf.Leaf.one{_}:
      {==}
    case 0n Lf.Leaf.two{xs, ys}:
      Empty.absurd({Size(T, Lf.Leaf.two{xs, ys}) == U.U(Pow(0n)) : U32}, f)
    case 1n+p Lf.Leaf.one{x}:
      Empty.absurd({Size(T, Lf.Leaf.one{x}) == U.U(Pow(1n+p)) : U32}, f)
    case 1n++p Lf.Leaf.two{xs, _}:
      Ar.Both{l, _} = f
      Equal.trans(U32, U32.shl(Size(T, xs)), U32.shl(U.U(Pow(p))), U.U(Pow(1n+p)),
        Equal.cong(U32, U32, m => U32.shl(m), Size(T, xs), U.U(Pow(p)), full_size(T, p, xs, l)), shl_u(Pow(p)))

# 2^d - 1
def Ones(d: Nat) -> Nat:
  match d:
    case 0n:
      0n
    case 1n+p:
      1n+Nat.double(Ones(p))

def pow_ones(d: Nat) -> {Pow(d) == 1n+Ones(d) : Nat}:
  match d:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, n => Nat.double(n), Pow(p), 1n+Ones(p), pow_ones(p))

def nil(x: Word(0n), -y: Word(0n)) -> {Word.and(0n, x, y) == x : Word(0n)}:
  match x:
    case WNil{}:
      {==}

def and_zero(w: Nat) -> {Word.and(w, N.from(w, 0n), N.from(w, 0n)) == N.from(w, 0n) : Word(w)}:
  match w:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Word(p), Word(1n+p), t => WCon{False{}, t}, Word.and(p, N.from(p, 0n), N.from(p, 0n)), N.from(p, 0n), and_zero(p))

# the last d bits of a number below 2^d are all it has
def and_ones(d: Nat, +w: Nat, +i: Nat, +h: Bo.True(Nat.is_lt(i, Pow(d)))) -> {Word.and(w, N.from(w, i), N.from(w, Ones(d))) == N.from(w, i) : Word(w)}:
  match d w:
    case 0n +w:
      %Equal.sym(Nat, i, 0n, K.lt.one(i, h)) : {Word.and(w, N.from(w, _), N.from(w, 0n)) == N.from(w, _) : Word(w)}
      and_zero(w)
    case 1n+p 0n:
      nil(N.from(0n, i), N.from(0n, Ones(1n+p)))
    case 1n++p 1n++w:
      %Equal.sym(Word(1n+w), N.from(1n+w, i), WCon{Q.odd(i), N.from(w, Q.half(i))}, Q.from.half(i, w)) : {Word.and(1n+w, _, N.from(1n+w, Ones(1n+p))) == _ : Word(1n+w)}
      %Equal.sym(Word(1n+w), N.from(1n+w, Ones(1n+p)), WCon{True{}, N.from(w, Ones(p))}, Q.from.bit(True{}, Ones(p), w)) : {Word.and(1n+w, WCon{Q.odd(i), N.from(w, Q.half(i))}, _) == WCon{Q.odd(i), N.from(w, Q.half(i))} : Word(1n+w)}
      %Equal.sym(Word(w), Word.and(w, N.from(w, Q.half(i)), N.from(w, Ones(p))), N.from(w, Q.half(i)), and_ones(p, w, Q.half(i), Dou.lt.unbit(Q.odd(i), Q.half(i), Pow(p), (%Equal.sym(Nat, Q.bit(Q.odd(i), Q.half(i)), i, Q.halves(i)) : Bo.True(Nat.is_lt(_, Pow(1n+p))); h : Bo.True(Nat.is_lt(Q.bit(Q.odd(i), Q.half(i)), Pow(1n+p))))))) : {WCon{Bool.and(Q.odd(i), True{}), _} == WCon{Q.odd(i), N.from(w, Q.half(i))} : Word(1n+w)}
      Equal.cong(Bool, Word(1n+w), b => WCon{b, N.from(w, Q.half(i))}, Bool.and(Q.odd(i), True{}), Q.odd(i), K.and.t(Q.odd(i)))

# a place below the size is its own
def wrap_u(+d: Nat, +i: Nat, h: Bo.True(Nat.is_lt(i, Pow(d)))) -> {Wrap(U.U(Pow(d)), U.U(i)) == U.U(i) : U32}:
  %Equal.sym(Nat, Pow(d), 1n+Ones(d), pow_ones(d)) : {Wrap(U.U(_), U.U(i)) == U.U(i) : U32}
  %Equal.sym(U32, U32.sub(U.U(1n+Ones(d)), 1), U.U(Ones(d)), U321.succ.pred(Ones(d))) : {U32.and(U.U(i), _) == U.U(i) : U32}
  %Equal.sym(U32, U.U(Ones(d)), U32{N.from(Nu.n32(), Ones(d))}, N.u32.from(Ones(d))) : {U32.and(U.U(i), _) == U.U(i) : U32}
  %Equal.sym(U32, U.U(i), U32{N.from(Nu.n32(), i)}, N.u32.from(i)) : {U32.and(_, U32{N.from(Nu.n32(), Ones(d))}) == _ : U32}
  Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.and(Nu.n32(), N.from(Nu.n32(), i), N.from(Nu.n32(), Ones(d))), N.from(Nu.n32(), i), and_ones(d, Nu.n32(), i, h))

# A row that is written leaves the ones before it
# -----------------------------------------------

def with_same(-T: Data, +a: Lf.Leaf<T>, +i: U32, -v: T) -> {At(T, With(T, a, i, v), i) == v : T}:
  +n = Size(T, a)
  +w = Wrap(n, i)
  %Equal.sym(U32, Size(T, With(T, a, i, v)), n, put_size(T, a, n, w, v, First(n, w))) : {Ar.Look(T, With(T, a, i, v), _, Wrap(_, i), First(_, Wrap(_, i))) == v : T}
  Ar.look_put_same(T, a, n, w, v, First(n, w))

def with_other(-T: Data, +d: Nat, +a: Lf.Leaf<T>, +i: Nat, +j: Nat, -v: T, +f: Full(T, d, a), +h: Bo.True(N.fits(Nu.n32(), Pow(d))), +hi: Bo.True(Nat.is_lt(i, Pow(d))), +hj: Bo.True(Nat.is_lt(j, Pow(d))), ne: Bo.False(Nat.is_eq(i, j))) -> {At(T, With(T, a, U.U(i), v), U.U(j)) == At(T, a, U.U(j)) : T}:
  +n = Size(T, a)
  +e = full_size(T, d, a, f)
  +w = Wrap(n, U.U(i))
  %Equal.sym(U32, Size(T, With(T, a, U.U(i), v)), n, put_size(T, a, n, w, v, First(n, w))) : {Ar.Look(T, With(T, a, U.U(i), v), _, Wrap(_, U.U(j)), First(_, Wrap(_, U.U(j)))) == At(T, a, U.U(j)) : T}
  Ar.look_put_other(T, a, n, w, Wrap(n, U.U(j)), v, First(n, w), First(n, Wrap(n, U.U(j))),
    (%Equal.sym(U32, n, U.U(Pow(d)), e) : Bo.True(Ar.Apart(T, a, _, Wrap(_, U.U(i)), Wrap(_, U.U(j)), First(_, Wrap(_, U.U(i))), First(_, Wrap(_, U.U(j)))));
     %Equal.sym(U32, Wrap(U.U(Pow(d)), U.U(i)), U.U(i), wrap_u(d, i, hi)) : Bo.True(Ar.Apart(T, a, U.U(Pow(d)), _, Wrap(U.U(Pow(d)), U.U(j)), First(U.U(Pow(d)), _), First(U.U(Pow(d)), Wrap(U.U(Pow(d)), U.U(j)))));
     %Equal.sym(U32, Wrap(U.U(Pow(d)), U.U(j)), U.U(j), wrap_u(d, j, hj)) : Bo.True(Ar.Apart(T, a, U.U(Pow(d)), U.U(i), _, First(U.U(Pow(d)), U.U(i)), First(U.U(Pow(d)), _)));
     apart(T, d, a, f, h)(i, j, hi, hj, ne)
     : Bo.True(Ar.Apart(T, a, n, w, Wrap(n, U.U(j)), First(n, w), First(n, Wrap(n, U.U(j)))))))

def with_full(-T: Data, +d: Nat, +a: Lf.Leaf<T>, +i: U32, -v: T, f: Full(T, d, a)) -> Full(T, d, With(T, a, i, v)):
  +n = Size(T, a)
  put_full(T, d, a, n, Wrap(n, i), v, First(n, Wrap(n, i)), f)

# what holds of each element holds of the one at i, and still holds after a write of one more
def at_all(-T: Data, -P: T -> Data, +a: Lf.Leaf<T>, +i: U32, p: Ar.All<T, P, a>) -> P(At(T, a, i)):
  +n = Size(T, a)
  Ar.look_all(T, P, a, p, n, Wrap(n, i), First(n, Wrap(n, i)))

def with_all(-T: Data, -P: T -> Data, +a: Lf.Leaf<T>, +i: U32, +v: T, p: Ar.All<T, P, a>, pv: P(v)) -> Ar.All<T, P, With(T, a, i, v)>:
  +n = Size(T, a)
  Ar.put_all(T, P, a, p, n, Wrap(n, i), v, First(n, Wrap(n, i)), pv)
