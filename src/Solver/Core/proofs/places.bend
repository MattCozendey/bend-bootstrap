import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ./array.bend as Ar
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/double.bend as Dou
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/arith.bend as A1
import ../../../Shared/proofs/word.bend as W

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
def Full(-T: Data, d: Nat, a: Ar.Tree<T>) -> Data:
  match d a:
    case 0n Ar.Leaf{_}:
      Unit
    case 1n++p Ar.Node{xs, ys}:
      Ar.Both<Full(T, p, xs), Full(T, p, ys)>
    case _ _:
      Empty

# a has 2^d elements for some d, and an U32 counts them
type Uses<-a: Ar.Tree<U32>> is Data:
  Uses{d: Nat, hd: K.Yes(Nat.is_le(d, 24n)), fu: Full(U32, d, a)}

def fits_pred(+p: Nat, h: K.Yes(N.fits(32n, Nat.double(Pow(p))))) -> K.Yes(N.fits(32n, Pow(p))):
  N.fits.le(32n, Pow(p), Nat.double(Pow(p)), A1.le.double(Pow(p)), h)

def fits_below(+i: Nat, +n: Nat, h: K.Yes(Nat.is_lt(i, n)), hn: K.Yes(N.fits(32n, n))) -> K.Yes(N.fits(32n, i)):
  N.fits.le(32n, i, n, K.lt.weak(i, n, h), hn)

# the half of 2^(1+p)
def shr_pow(+p: Nat, h: K.Yes(N.fits(32n, Nat.double(Pow(p))))) -> {U32.shr(U.U(Nat.double(Pow(p)))) == U.U(Pow(p)) : U32}:
  %Dou.half.double(Pow(p)) : {U32.shr(U.U(Nat.double(Pow(p)))) == U.U(_) : U32}
  U321.shr.half(Nat.double(Pow(p)), h)
# i - P < P when i < 2 P
def sub_lt(+i: Nat, P: Nat, +n: Nat, h: K.Yes(Nat.is_lt(i, Nat.add(P, n))), g: K.No(Nat.is_lt(i, P)), z: K.Yes(Nat.is_lt(0n, n))) -> K.Yes(Nat.is_lt(Nat.sub(i, P), n)):
  match i P:
    case i 0n:
      %Equal.sym(Nat, Nat.sub(i, 0n), i, K.sub.zero(i)) : K.Yes(Nat.is_lt(_, n))
      h
    case 0n 1n+q:
      z
    case 1n++k 1n+q:
      sub_lt(k, q, n, h, g, z)
def pow_pos(d: Nat) -> K.Yes(Nat.is_lt(0n, Pow(d))):
  match d:
    case 0n:
      {==}
    case 1n++p:
      K.lt.le.lt(0n, Pow(p), Nat.double(Pow(p)), pow_pos(p), A1.le.double(Pow(p)))

def sub_pow(+i: Nat, +p: Nat, h: K.Yes(Nat.is_lt(i, Pow(1n+p))), g: K.No(Nat.is_lt(i, Pow(p)))) -> K.Yes(Nat.is_lt(Nat.sub(i, Pow(p)), Pow(p))):
  sub_lt(i, Pow(p), Pow(p), (%Q.twice(Pow(p)) : K.Yes(Nat.is_lt(i, _)); h), g, pow_pos(p))

# numbers from P on that differ, differ without P
def sub_ne(i: Nat, j: Nat, P: Nat, gi: K.No(Nat.is_lt(i, P)), gj: K.No(Nat.is_lt(j, P)), ne: K.No(Nat.is_eq(i, j))) -> K.No(Nat.is_eq(Nat.sub(i, P), Nat.sub(j, P))):
  match i j P:
    case +i +j 0n:
      %Equal.sym(Nat, Nat.sub(i, 0n), i, K.sub.zero(i)) : K.No(Nat.is_eq(_, Nat.sub(j, 0n)))
      %Equal.sym(Nat, Nat.sub(j, 0n), j, K.sub.zero(j)) : K.No(Nat.is_eq(i, _))
      ne
    case 0n +j 1n+q:
      K.ff(K.No(Nat.is_eq(Nat.sub(0n, 1n+q), Nat.sub(j, 1n+q))), Equal.sym(Bool, True{}, False{}, gi))
    case 1n+a 0n 1n+q:
      K.ff(K.No(Nat.is_eq(Nat.sub(1n+a, 1n+q), Nat.sub(0n, 1n+q))), Equal.sym(Bool, True{}, False{}, gj))
    case 1n+a 1n+b 1n+q:
      sub_ne(a, b, q, gi, gj, ne)

# whether the way of i goes to the first half of 2^(1+p) elements
def First(+n: U32, i: U32) -> Bool:
  U32.is_lt(i, U32.shr(n))

def first_is(+p: Nat, +i: Nat, +h: K.Yes(N.fits(32n, Pow(1n+p))), hi: K.Yes(Nat.is_lt(i, Pow(1n+p)))) -> {First(U.U(Pow(1n+p)), U.U(i)) == Nat.is_lt(i, Pow(p)) : Bool}:
  %Equal.sym(U32, U32.shr(U.U(Pow(1n+p))), U.U(Pow(p)), shr_pow(p, h)) : {U32.is_lt(U.U(i), _) == Nat.is_lt(i, Pow(p)) : Bool}
  U321.lt.nat(i, Pow(p), fits_below(i, Pow(1n+p), hi, h), fits_pred(p, h))

# the goal for a and the places i and j
def Parted(-T: Data, a: Ar.Tree<T>, +n: U32, +i: U32, +j: U32) -> Data:
  K.Yes(Ar.Apart(T, a, n, i, j, First(n, i), First(n, j)))

def sub_u(+i: Nat, +p: Nat, h: K.No(Nat.is_lt(i, Pow(p)))) -> {U32.sub(U.U(i), U.U(Pow(p))) == U.U(Nat.sub(i, Pow(p))) : U32}:
  U.sub(i, Pow(p), K.lt.not(i, Pow(p), h))

# the law for arrays of 2^p elements
def Half(-T: Data, +p: Nat, xs: Ar.Tree<T>) -> Type:
  @+i: Nat -> @+j: Nat -> @+hi: K.Yes(Nat.is_lt(i, Pow(p))) -> @+hj: K.Yes(Nat.is_lt(j, Pow(p))) -> @ne: K.No(Nat.is_eq(i, j)) -> Parted(T, xs, U.U(Pow(p)), U.U(i), U.U(j))

# places that differ part
def apart(-T: Data, d: Nat, +a: Ar.Tree<T>, f: Full(T, d, a), +h: K.Yes(N.fits(32n, Pow(d)))) -> Half(T, d, a):
  match d a:
    case 0n Ar.Leaf{_}:
      +i => +j => +hi => +hj => ne =>
        K.ff(Parted(T, a, U.U(Pow(0n)), U.U(i), U.U(j)),
          (%ne : K.Yes(_);
           %Equal.sym(Nat, i, 0n, K.lt.one(i, hi)) : K.Yes(Nat.is_eq(_, j));
           %Equal.sym(Nat, j, 0n, K.lt.one(j, hj)) : K.Yes(Nat.is_eq(0n, _));
           {==} : K.Yes(False{})))
    case 0n Ar.Node{_, _}:
      Empty.absurd(Half(T, 0n, a), f)
    case 1n+p Ar.Leaf{_}:
      Empty.absurd(Half(T, 1n+p, a), f)
    case 1n++p Ar.Node{+xs, +ys}:
      Ar.Both{l, r} = f
      -t3 = U32.shr(U.U(Pow(p)))
      +t1 = U.U(Pow(1n+p))
      +i => +j => +hi => +hj => +ne =>
        (-t4 = U.U(Nat.sub(i, Pow(p))); (-t2 = U32.sub(U.U(j), U.U(Pow(p))); (%Equal.sym(Bool, First(t1, U.U(i)), Nat.is_lt(i, Pow(p)), first_is(p, i, h, hi)) : K.Yes(Ar.Apart(T, a, t1, U.U(i), U.U(j), _, First(t1, U.U(j))));
         %Equal.sym(Bool, First(t1, U.U(j)), Nat.is_lt(j, Pow(p)), first_is(p, j, h, hj)) : K.Yes(Ar.Apart(T, a, t1, U.U(i), U.U(j), Nat.is_lt(i, Pow(p)), _));
         By.bool.of(Nat.is_lt(i, Pow(p)), y => K.Yes(Ar.Apart(T, Ar.Node{xs, ys}, t1, U.U(i), U.U(j), y, Nat.is_lt(j, Pow(p)))), +ey => By.bool.of(Nat.is_lt(j, Pow(p)), z => K.Yes(Ar.Apart(T, Ar.Node{xs, ys}, t1, U.U(i), U.U(j), True{}, z)), +ez => (%Equal.sym(U32, U32.shr(t1), U.U(Pow(p)), shr_pow(p, h)) : K.Yes(Ar.Apart(T, xs, _, U.U(i), U.U(j), U32.is_lt(U.U(i), U32.shr(_)), U32.is_lt(U.U(j), U32.shr(_)))); apart(T, p, xs, l, fits_pred(p, h))(i, j, ey, ez, ne)), ez => {==}), +ey => By.bool.of(Nat.is_lt(j, Pow(p)), z => K.Yes(Ar.Apart(T, Ar.Node{xs, ys}, t1, U.U(i), U.U(j), False{}, z)), +ez => {==}, +ez => (%Equal.sym(U32, U32.shr(t1), U.U(Pow(p)), shr_pow(p, h)) : K.Yes(Ar.Apart(T, ys, _, U32.sub(U.U(i), _), U32.sub(U.U(j), _), U32.is_lt(U32.sub(U.U(i), _), U32.shr(_)), U32.is_lt(U32.sub(U.U(j), _), U32.shr(_)))); %Equal.sym(U32, U32.sub(U.U(i), U.U(Pow(p))), t4, sub_u(i, p, ey)) : K.Yes(Ar.Apart(T, ys, U.U(Pow(p)), _, t2, U32.is_lt(_, t3), U32.is_lt(t2, t3))); %Equal.sym(U32, t2, U.U(Nat.sub(j, Pow(p))), sub_u(j, p, ez)) : K.Yes(Ar.Apart(T, ys, U.U(Pow(p)), t4, _, U32.is_lt(t4, t3), U32.is_lt(_, t3))); apart(T, p, ys, r, fits_pred(p, h))(Nat.sub(i, Pow(p)), Nat.sub(j, Pow(p)), sub_pow(i, p, hi, ey), sub_pow(j, p, hj, ez), sub_ne(i, j, Pow(p), ey, ez, ne))))) : Parted(T, a, t1, U.U(i), U.U(j)))))

# Reads and writes
# ----------------

def Size(-T: Data, a: Ar.Tree<T>) -> U32:
  match a:
    case Ar.Leaf{_}:
      1
    case Ar.Node{xs, _}:
      U32.shl(Size(T, xs))

def size_go(-T: Data, a: Ar.Tree<T>) -> {Array.size(T, Ar.arr(T, a)) == (Ar.arr(T, a), Size(T, a)) : Array<T> & U32}:
  match a:
    case Ar.Leaf{_}:
      {==}
    case Ar.Node{+xs, +ys}:
      %Equal.sym(Array<T> & U32, Array.size(T, Ar.arr(T, xs)), (Ar.arr(T, xs), Size(T, xs)), size_go(T, xs)) : {Array.size.node(T, Ar.arr(T, ys), _) == (Ar.arr(T, a), U32.shl(Size(T, xs))) : Array<T> & U32}
      {==}

# the place of the index i
def Wrap(n: U32, i: U32) -> U32:
  U32.and(i, U32.sub(n, 1))

# the element at i
def At(-T: Data, +a: Ar.Tree<T>, +i: U32) -> T:
  +n = Size(T, a)
  Ar.Look(T, a, n, Wrap(n, i), First(n, Wrap(n, i)))

# a with v at i
def With(-T: Data, +a: Ar.Tree<T>, +i: U32, v: T) -> Ar.Tree<T>:
  +n = Size(T, a)
  Ar.Put(T, a, n, Wrap(n, i), v, First(n, Wrap(n, i)))

def get_is(-T: Data, +a: Ar.Tree<T>, +i: U32) -> {Array.get(T, Ar.arr(T, a), i) == (Ar.arr(T, a), At(T, a, i)) : Array<T> & T}:
  +n = Size(T, a)
  %Equal.sym(Array<T> & U32, Array.size(T, Ar.arr(T, a)), (Ar.arr(T, a), n), size_go(T, a)) : {Array.get.at(T, i, _) == (Ar.arr(T, a), At(T, a, i)) : Array<T> & T}
  Ar.get_go(T, a, n, Wrap(n, i), First(n, Wrap(n, i)))

def set_is(-T: Data, +a: Ar.Tree<T>, +i: U32, +v: T) -> {Array.set(T, Ar.arr(T, a), i, v) == Ar.arr(T, With(T, a, i, v)) : Array<T>}:
  -t1 = Ar.arr(T, With(T, a, i, v))
  +n = Size(T, a)
  +w = Wrap(n, i)
  %Equal.sym(Array<T> & U32, Array.size(T, Ar.arr(T, a)), (Ar.arr(T, a), n), size_go(T, a)) : {Array.set.fin(T, Array.swap.at(T, i, v, _)) == t1 : Array<T>}
  %Equal.sym(Array<T> & T, Array.swap.go(T, Ar.arr(T, a), n, w, v, First(n, w)), (t1, At(T, a, i)), Ar.swap_go(T, a, n, w, v, First(n, w))) : {Array.set.fin(T, _) == t1 : Array<T>}
  {==}

# a write keeps the size, and the form
def put_size(-T: Data, a: Ar.Tree<T>, +n: U32, +i: U32, -v: T, z: Bool) -> {Size(T, Ar.Put(T, a, n, i, v, z)) == Size(T, a) : U32}:
  match a z:
    case Ar.Leaf{_} _:
      {==}
    case Ar.Node{xs, _} True{}:
      +h = U32.shr(n)
      %put_size(T, xs, h, i, v, U32.is_lt(i, U32.shr(h))) : {U32.shl(Size(T, Ar.Put(T, xs, h, i, v, U32.is_lt(i, U32.shr(h))))) == U32.shl(_) : U32}
      {==}
    case Ar.Node{_, _} False{}:
      {==}

def put_full(-T: Data, d: Nat, a: Ar.Tree<T>, +n: U32, +i: U32, -v: T, z: Bool, f: Full(T, d, a)) -> Full(T, d, Ar.Put(T, a, n, i, v, z)):
  match d a z:
    case 0n Ar.Leaf{_} _:
      f
    case 0n Ar.Node{_, _} +z:
      Empty.absurd(Full(T, 0n, Ar.Put(T, a, n, i, v, z)), f)
    case 1n+p Ar.Leaf{_} +z:
      Empty.absurd(Full(T, 1n+p, Ar.Put(T, a, n, i, v, z)), f)
    case 1n+p Ar.Node{xs, _} True{}:
      Ar.Both{l, r} = f
      +h = U32.shr(n)
      Ar.Both{put_full(T, p, xs, h, i, v, U32.is_lt(i, U32.shr(h)), l), r}
    case 1n+p Ar.Node{_, ys} False{}:
      Ar.Both{l, r} = f
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      Ar.Both{l, put_full(T, p, ys, h, j, v, U32.is_lt(j, U32.shr(h)), r)}
def full_size(-T: Data, d: Nat, a: Ar.Tree<T>, f: Full(T, d, a)) -> {Size(T, a) == U.U(Pow(d)) : U32}:
  match d a:
    case 0n Ar.Leaf{_}:
      {==}
    case 0n Ar.Node{_, _}:
      Empty.absurd({Size(T, a) == U.U(Pow(0n)) : U32}, f)
    case 1n+p Ar.Leaf{_}:
      Empty.absurd({Size(T, a) == U.U(Pow(1n+p)) : U32}, f)
    case 1n++p Ar.Node{xs, _}:
      Ar.Both{l, _} = f
      %U321.shl(Pow(p)) : {U32.shl(Size(T, xs)) == _ : U32}
      %full_size(T, p, xs, l) : {U32.shl(Size(T, xs)) == U32.shl(_) : U32}
      {==}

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
      %pow_ones(p) : {Nat.double(Pow(p)) == Nat.double(_) : Nat}
      {==}

# the last d bits of a number below 2^d are all it has
def and_ones(d: Nat, +w: Nat, +i: Nat, +h: K.Yes(Nat.is_lt(i, Pow(d)))) -> {Word.and(w, N.from(w, i), N.from(w, Ones(d))) == N.from(w, i) : Word(w)}:
  match d w:
    case 0n +w:
      %Equal.sym(Nat, i, 0n, K.lt.one(i, h)) : {Word.and(w, N.from(w, _), N.from(w, 0n)) == N.from(w, _) : Word(w)}
      W.and.zero(w, Word.zero(w))
    case 1n+p 0n:
      {\{WNil: {==}; \{}} : @x2: Word(0n) -> {Word.and(0n, x2, N.from(0n, Ones(1n+p))) == x2 : Word(0n)}}(N.from(0n, i))
    case 1n++p 1n++w:
      -t1 = N.from(w, Q.half(i))
      %Equal.sym(Word(1n+w), N.from(1n+w, i), WCon{Q.odd(i), t1}, Q.from.half(i, w)) : {Word.and(1n+w, _, N.from(1n+w, Ones(1n+p))) == _ : Word(1n+w)}
      %Equal.sym(Word(1n+w), N.from(1n+w, Ones(1n+p)), WCon{True{}, N.from(w, Ones(p))}, Q.from.bit(True{}, Ones(p), w)) : {Word.and(1n+w, WCon{Q.odd(i), t1}, _) == WCon{Q.odd(i), t1} : Word(1n+w)}
      %Equal.sym(Word(w), Word.and(w, t1, N.from(w, Ones(p))), t1, and_ones(p, w, Q.half(i), Dou.lt.unbit(Q.odd(i), Q.half(i), Pow(p), (%Equal.sym(Nat, Q.bit(Q.odd(i), Q.half(i)), i, Q.halves(i)) : K.Yes(Nat.is_lt(_, Pow(1n+p))); h : K.Yes(Nat.is_lt(Q.bit(Q.odd(i), Q.half(i)), Pow(1n+p))))))) : {WCon{Bool.and(Q.odd(i), True{}), _} == WCon{Q.odd(i), t1} : Word(1n+w)}
      Equal.cong(Bool, Word(1n+w), b => WCon{b, t1}, Bool.and(Q.odd(i), True{}), Q.odd(i), By.bool(Q.odd(i), b2 => {Bool.and(b2, True{}) == b2 : Bool}, {==}, {==}))

# a place below the size is its own
def wrap_u(+d: Nat, +i: Nat, h: K.Yes(Nat.is_lt(i, Pow(d)))) -> {Wrap(U.U(Pow(d)), U.U(i)) == U.U(i) : U32}:
  %Equal.sym(Nat, Pow(d), 1n+Ones(d), pow_ones(d)) : {Wrap(U.U(_), U.U(i)) == U.U(i) : U32}
  %Equal.sym(U32, U32.sub(U.U(1n+Ones(d)), 1), U.U(Ones(d)), U321.succ.pred(Ones(d))) : {U32.and(U.U(i), _) == U.U(i) : U32}
  %Equal.sym(U32, U.U(Ones(d)), U32{N.from(32n, Ones(d))}, N.u32.from(Ones(d))) : {U32.and(U.U(i), _) == U.U(i) : U32}
  %Equal.sym(U32, U.U(i), U32{N.from(32n, i)}, N.u32.from(i)) : {U32.and(_, U32{N.from(32n, Ones(d))}) == _ : U32}
  %and_ones(d, 32n, i, h) : {U32{Word.and(32n, N.from(32n, i), N.from(32n, Ones(d)))} == U32{_} : U32}
  {==}

# A row that is written leaves the ones before it
# -----------------------------------------------

def with_same(-T: Data, +a: Ar.Tree<T>, +i: U32, -v: T) -> {At(T, With(T, a, i, v), i) == v : T}:
  +n = Size(T, a)
  +w = Wrap(n, i)
  %Equal.sym(U32, Size(T, With(T, a, i, v)), n, put_size(T, a, n, w, v, First(n, w))) : {Ar.Look(T, With(T, a, i, v), _, Wrap(_, i), First(_, Wrap(_, i))) == v : T}
  Ar.look_put_same(T, a, n, w, v, First(n, w))

def with_other(-T: Data, +d: Nat, +a: Ar.Tree<T>, +i: Nat, +j: Nat, -v: T, +f: Full(T, d, a), +h: K.Yes(N.fits(32n, Pow(d))), +hi: K.Yes(Nat.is_lt(i, Pow(d))), +hj: K.Yes(Nat.is_lt(j, Pow(d))), ne: K.No(Nat.is_eq(i, j))) -> {At(T, With(T, a, U.U(i), v), U.U(j)) == At(T, a, U.U(j)) : T}:
  -t1 = Wrap(U.U(Pow(d)), U.U(j))
  +n = Size(T, a)
  +t2 = Wrap(n, U.U(j))
  +e = full_size(T, d, a, f)
  +w = Wrap(n, U.U(i))
  %Equal.sym(U32, Size(T, With(T, a, U.U(i), v)), n, put_size(T, a, n, w, v, First(n, w))) : {Ar.Look(T, With(T, a, U.U(i), v), _, Wrap(_, U.U(j)), First(_, Wrap(_, U.U(j)))) == At(T, a, U.U(j)) : T}
  Ar.look_put_other(T, a, n, w, t2, v, First(n, w), First(n, t2),
    (%Equal.sym(U32, n, U.U(Pow(d)), e) : K.Yes(Ar.Apart(T, a, _, Wrap(_, U.U(i)), Wrap(_, U.U(j)), First(_, Wrap(_, U.U(i))), First(_, Wrap(_, U.U(j)))));
     %Equal.sym(U32, Wrap(U.U(Pow(d)), U.U(i)), U.U(i), wrap_u(d, i, hi)) : K.Yes(Ar.Apart(T, a, U.U(Pow(d)), _, t1, First(U.U(Pow(d)), _), First(U.U(Pow(d)), t1)));
     %Equal.sym(U32, t1, U.U(j), wrap_u(d, j, hj)) : K.Yes(Ar.Apart(T, a, U.U(Pow(d)), U.U(i), _, First(U.U(Pow(d)), U.U(i)), First(U.U(Pow(d)), _)));
     apart(T, d, a, f, h)(i, j, hi, hj, ne)
     : K.Yes(Ar.Apart(T, a, n, w, t2, First(n, w), First(n, t2)))))

def with_full(-T: Data, +d: Nat, +a: Ar.Tree<T>, +i: U32, -v: T, f: Full(T, d, a)) -> Full(T, d, With(T, a, i, v)):
  +n = Size(T, a)
  put_full(T, d, a, n, Wrap(n, i), v, First(n, Wrap(n, i)), f)

# what holds of each element holds of the one at i, and still holds after a write of one more
def at_all(-T: Data, -P: T -> Data, +a: Ar.Tree<T>, +i: U32, p: Ar.All<T, P, a>) -> P(At(T, a, i)):
  +n = Size(T, a)
  Ar.look_all(T, P, a, p, n, Wrap(n, i), First(n, Wrap(n, i)))

def with_all(-T: Data, -P: T -> Data, +a: Ar.Tree<T>, +i: U32, +v: T, p: Ar.All<T, P, a>, pv: P(v)) -> Ar.All<T, P, With(T, a, i, v)>:
  +n = Size(T, a)
  Ar.put_all(T, P, a, p, n, Wrap(n, i), v, First(n, Wrap(n, i)), pv)
