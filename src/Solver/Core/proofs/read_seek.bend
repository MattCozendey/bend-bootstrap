import Base
import ../../../Shared/leaf.bend as Lf
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ../read.bend as R
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./store_keep.bend as Kp
import ./store_fill.bend as Fi
import ./store_loose.bend as Lo
import ./store_chain.bend as Ch
import ./store_is.bend as Si
import ./store_mat.bend as Ma
import ./store_name.bend as Nm
import ./store_bits.bend as B
import ./top_nums.bend as T

# The letters of the reader
# =========================

# the letter at the place i: the byte b before the name at the place p, the next one of its chain n, and
# the name k that it is
type Lt is Data:
  Lt{i: U32, b: U32, p: U32, n: U32, k: Mg.Name}

# the letters, the last one first
def Lts() -> Data:
  List<&2, Lt>

def Len(l: Lts) -> Nat:
  List.length(&2, Lt, l)

type In<-l: Lts, -e: Lt> is Data:
  In.here{-t: Lts, eq: {l == Con{e, t} : Lts}}
  In.there{-h: Lt, -t: Lts, p: In<t, e>, eq: {l == Con{h, t} : Lts}}

# n is 0, or the place of a letter of l
type Nx<-l: Lts, -n: U32> is Data:
  Nx.none{e: {U32.is_zero(n) == True{} : Bool}}
  Nx.some{b: U32, p: U32, m: U32, k: Mg.Name, in: In<l, Lt{n, b, p, m, k}>}

def Miss(+b: U32, +p: U32, b2: U32, p2: U32) -> Bool:
  U32.is_zero(U32.or(U32.xor(b, b2), U32.xor(p, p2)))

# l has a letter with these parts
def Has(l: Lts, +b: U32, +p: U32) -> Bool:
  match l:
    case Nil{}:
      False{}
    case Con{Lt{_, b2, p2, _, _}, t}:
      Bool.or(Miss(b, p, b2, p2), Has(t, b, p))

# the letter e, which comes after those of t. X: what holds of those
type LtOk<-e: Lt, -t: Lts, -rows: Lf.Leaf<R.Letter>, -X: Data> is Data:
  LtOk.zero{ee: {e == Lt{0, 0, 0, 0, Nil{}} : Lt}, et: {t == Nil{} : Lts}, at: {P.At(R.Letter, rows, 0) == R.Letter{0, 0, 0} : R.Letter}, r: X}
  LtOk.next{
    i: U32, p: U32, n: U32, bt: Word(8n), kp: Mg.Name, ee: {e == Lt{i, Sd.Byte.to_u32(bt), p, n, Con{bt, kp}} : Lt},
    ei: {i == U.U(Len(t)) : U32}, ti: {Nat.is_eq(Len(t), 0n) == False{} : Bool},
    at: {P.At(R.Letter, rows, i) == R.Letter{Sd.Byte.to_u32(bt), p, n} : R.Letter},
    nb: {U32.is_zero(Sd.Byte.to_u32(bt)) == False{} : Bool},
    pb: U32, pp: U32, pn: U32, ip: In<t, Lt{p, pb, pp, pn, kp}>, nx: Nx<t, n>, hu: {Has(t, Sd.Byte.to_u32(bt), p) == False{} : Bool}, r: X}

def LtsOk(l: Lts, -rows: Lf.Leaf<R.Letter>) -> Data:
  match l:
    case Nil{}:
      Unit
    case Con{e, +t}:
      LtOk<e, t, rows, LtsOk(t, rows)>

# Places
# ------

def Place(e: Lt) -> U32:
  match e:
    case Lt{i, _, _, _, _}:
      i

def Next(e: Lt) -> U32:
  match e:
    case Lt{_, _, _, n, _}:
      n

def Row(e: Lt) -> R.Letter:
  match e:
    case Lt{_, b, p, n, _}:
      R.Letter{b, p, n}

def Head(l: Lts, d: Lt) -> Lt:
  match l:
    case Nil{}:
      d
    case Con{e, _}:
      e

def Tail(l: Lts) -> Lts:
  match l:
    case Nil{}:
      Nil{}
    case Con{_, t}:
      t

def in_nil(-e: Lt, -G: Type, h: In<Nil{}, e>) -> G:
  match h:
    case In.here{t, eq}:
      K.ff(G, Equal.cong(Lts, Bool, l => Nat.is_eq(Len(l), 0n), Con{e, t}, Nil{}, Equal.sym(Lts, Nil{}, Con{e, t}, eq)))
    case In.there{h, t, p, eq}:
      K.ff(G, Equal.cong(Lts, Bool, l => Nat.is_eq(Len(l), 0n), Con{h, t}, Nil{}, Equal.sym(Lts, Nil{}, Con{h, t}, eq)))

# e is the first one, or one of the others
type Was<-h: Lt, -t: Lts, -e: Lt> is Data:
  Was.now{e: {e == h : Lt}}
  Was.old{p: In<t, e>}

def was(-h: Lt, -t: Lts, -e: Lt, p: In<Con{h, t}, e>) -> Was<h, t, e>:
  match p:
    case In.here{t2, eq}:
      Was.now{Equal.cong(Lts, Lt, l => Head(l, e), Con{e, t2}, Con{h, t}, Equal.sym(Lts, Con{h, t}, Con{e, t2}, eq))}
    case In.there{h2, t2, q, eq}:
      Was.old{(%Equal.cong(Lts, Lts, l => Tail(l), Con{h2, t2}, Con{h, t}, Equal.sym(Lts, Con{h, t}, Con{h2, t2}, eq)) : In<_, e>; q)}

def in_more(-h: Lt, -t: Lts, -e: Lt, p: In<t, e>) -> In<Con{h, t}, e>:
  In.there{h, t, p, {==}}

# l has the letters of t, and more after them
type Sub<-t: Lts, -l: Lts> is Data:
  Sub.same{e: {l == t : Lts}}
  Sub.more{-h: Lt, -r: Lts, p: Sub<t, r>, e: {l == Con{h, r} : Lts}}

def in_sub(-t: Lts, -l: Lts, -e: Lt, s: Sub<t, l>, p: In<t, e>) -> In<l, e>:
  match s:
    case Sub.same{eq}:
      %Equal.sym(Lts, l, t, eq) : In<_, e>
      p
    case Sub.more{h, r, s, eq}:
      In.there{h, r, in_sub(t, r, e, s, p), eq}

def nx_sub(-t: Lts, -l: Lts, -n: U32, s: Sub<t, l>, p: Nx<t, n>) -> Nx<l, n>:
  match p:
    case Nx.none{e}:
      Nx.none{e}
    case Nx.some{b, p, m, k, in}:
      Nx.some{b, p, m, k, in_sub(t, l, Lt{n, b, p, m, k}, s, in)}

def nx_more(-h: Lt, -t: Lts, -n: U32, p: Nx<t, n>) -> Nx<Con{h, t}, n>:
  match p:
    case Nx.none{e}:
      Nx.none{e}
    case Nx.some{b, p, m, k, in}:
      Nx.some{b, p, m, k, In.there{h, t, in, {==}}}

def rest_of(-e: Lt, -t: Lts, -rows: Lf.Leaf<R.Letter>, -X: Data, k: LtOk<e, t, rows, X>) -> X:
  match k:
    case LtOk.zero{ee, et, at, r}:
      r
    case LtOk.next{i, p, n, bt, kp, ee, ei, ti, at, nb, pb, pp, pn, ip, nx, hu, r}:
      r

# what the first letter says: its row, the next one of its chain, and its place
type One<-e: Lt, -t: Lts, -rows: Lf.Leaf<R.Letter>> is Data:
  One{at: {P.At(R.Letter, rows, Place(e)) == Row(e) : R.Letter}, nx: Nx<t, Next(e)>, ei: {Place(e) == U.U(Len(t)) : U32}}

def one_of(-e: Lt, -t: Lts, -rows: Lf.Leaf<R.Letter>, -X: Data, k: LtOk<e, t, rows, X>) -> One<e, t, rows>:
  match k:
    case LtOk.zero{ee, et, at, r}:
      %Equal.sym(Lt, e, Lt{0, 0, 0, 0, Nil{}}, ee) : One<_, t, rows>
      One{at, Nx.none{{==}}, (%Equal.sym(Lts, t, Nil{}, et) : {0 == U.U(Len(_)) : U32}; {==})}
    case LtOk.next{i, p, n, bt, kp, ee, ei, ti, at, nb, pb, pp, pn, ip, nx, hu, r}:
      %Equal.sym(Lt, e, Lt{i, Sd.Byte.to_u32(bt), p, n, Con{bt, kp}}, ee) : One<_, t, rows>
      One{at, nx, ei}

# e has the letters t before it in l
type Cut<-e: Lt, -l: Lts, -rows: Lf.Leaf<R.Letter>> is Data:
  Cut{t: Lts, k: LtOk<e, t, rows, LtsOk(t, rows)>, lt: {Nat.is_lt(Len(t), Len(l)) == True{} : Bool}, up: Sub<t, l>}

def lt_up(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  K.lt.succ(a, b, h)

def lt_next(a: Nat) -> {Nat.is_lt(a, 1n+a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      lt_next(p)

def cut_more(-h: Lt, -t: Lts, +tl: Lts, +el: {tl == t : Lts}, -e: Lt, -rows: Lf.Leaf<R.Letter>, c: Cut<e, t, rows>) -> Cut<e, Con{h, t}, rows>:
  match c:
    case Cut{+t2, k, lt, up}:
      Cut{t2, k, (%el : {Nat.is_lt(Len(t2), 1n+Len(_)) == True{} : Bool}; lt_up(Len(t2), Len(tl), (%Equal.sym(Lts, tl, t, el) : {Nat.is_lt(Len(t2), Len(_)) == True{} : Bool}; lt))), Sub.more{h, t, up, {==}}}

def cut_if(-h: Lt, +t: Lts, -rows: Lf.Leaf<R.Letter>, -e: Lt, w: Was<h, t, e>, k: LtOk<h, t, rows, LtsOk(t, rows)>, f: LtsOk(t, rows) -> In<t, e> -> Cut<e, t, rows>) -> Cut<e, Con{h, t}, rows>:
  match w:
    case Was.now{eq}:
      %Equal.sym(Lt, e, h, eq) : Cut<_, Con{h, t}, rows>
      Cut{t, k, lt_next(Len(t)), Sub.more{h, t, Sub.same{{==}}, {==}}}
    case Was.old{p}:
      cut_more(h, t, t, {==}, e, rows, f(rest_of(h, t, rows, LtsOk(t, rows), k), p))

def cut(l: Lts, -rows: Lf.Leaf<R.Letter>, -e: Lt, ok: LtsOk(l, rows), p: In<l, e>) -> Cut<e, l, rows>:
  match l:
    case Nil{}:
      in_nil(e, Cut<e, Nil{}, rows>, p)
    case Con{+h, +t}:
      cut_if(h, t, rows, e, was(h, t, e, p), ok, k => q => cut(t, rows, e, k, q))

type Low<-n: U32, -i: U32> is Data:
  Low.none{e: {U32.is_zero(n) == True{} : Bool}}
  Low.some{e: {Nat.is_lt(U32.to_nat(n), U32.to_nat(i)) == True{} : Bool}}

# a letter of l is in its row, and the next one of its chain is in l, at a lower place
type Row.Is<-l: Lts, -rows: Lf.Leaf<R.Letter>, -e: Lt> is Data:
  Row.Is{at: {P.At(R.Letter, rows, Place(e)) == Row(e) : R.Letter}, nx: Nx<l, Next(e)>, lo: Low<Next(e), Place(e)>, sm: {Nat.is_lt(U32.to_nat(Place(e)), Len(l)) == True{} : Bool}}

# the place of a letter, as a natural
def place_nat(+t: Lts, -i: U32, ei: {i == U.U(Len(t)) : U32}, ft: {N.fits(32n, Len(t)) == True{} : Bool}) -> {U32.to_nat(i) == Len(t) : Nat}:
  %Equal.sym(U32, i, U.U(Len(t)), ei) : {U32.to_nat(_) == Len(t) : Nat}
  T.nat_u(Len(t), ft)

def ei_of(-e: Lt, -t: Lts, -rows: Lf.Leaf<R.Letter>, o: One<e, t, rows>) -> {Place(e) == U.U(Len(t)) : U32}:
  match o:
    case One{at, nx, ei}:
      ei

# the place of e in l, with l small
def place_lt(+l: Lts, -rows: Lf.Leaf<R.Letter>, -e: Lt, c: Cut<e, l, rows>, fl: {N.fits(32n, Len(l)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Place(e)), Len(l)) == True{} : Bool}:
  match c:
    case Cut{+t, k, +lt, up}:
      %Equal.sym(Nat, U32.to_nat(Place(e)), Len(t), place_nat(t, Place(e), ei_of(e, t, rows, one_of(e, t, rows, LtsOk(t, rows), k)), N.fits.le(32n, Len(t), Len(l), K.lt.weak(Len(t), Len(l), lt), fl))) : {Nat.is_lt(_, Len(l)) == True{} : Bool}
      lt

def low_of(+t: Lts, -rows: Lf.Leaf<R.Letter>, +ok: LtsOk(t, rows), -n: U32, -i: U32, nx: Nx<t, n>, ei: {i == U.U(Len(t)) : U32}, +ft: {N.fits(32n, Len(t)) == True{} : Bool}) -> Low<n, i>:
  match nx:
    case Nx.none{e}:
      Low.none{e}
    case Nx.some{b, p, m, k, in}:
      Low.some{
        (%Equal.sym(Nat, U32.to_nat(i), Len(t), place_nat(t, i, ei, ft)) : {Nat.is_lt(U32.to_nat(n), _) == True{} : Bool};
         place_lt(t, rows, Lt{n, b, p, m, k}, cut(t, rows, Lt{n, b, p, m, k}, ok, in), ft))}

def row_one(-l: Lts, -rows: Lf.Leaf<R.Letter>, -e: Lt, +t: Lts, +k: LtsOk(t, rows), up: Sub<t, l>, ft: {N.fits(32n, Len(t)) == True{} : Bool}, sm: {Nat.is_lt(U32.to_nat(Place(e)), Len(l)) == True{} : Bool}, o: One<e, t, rows>) -> Row.Is<l, rows, e>:
  match o:
    case One{at, +nx, ei}:
      Row.Is{at, nx_sub(t, l, Next(e), up, nx), low_of(t, rows, k, Next(e), Place(e), nx, ei, ft), sm}

def row_cut(+l: Lts, -rows: Lf.Leaf<R.Letter>, -e: Lt, c: Cut<e, l, rows>, +fl: {N.fits(32n, Len(l)) == True{} : Bool}) -> Row.Is<l, rows, e>:
  match c:
    case Cut{+t, +k, +lt, +up}:
      row_one(l, rows, e, t, rest_of(e, t, rows, LtsOk(t, rows), k), up, N.fits.le(32n, Len(t), Len(l), K.lt.weak(Len(t), Len(l), lt), fl),
        place_lt(l, rows, e, Cut{t, k, lt, up}, fl), one_of(e, t, rows, LtsOk(t, rows), k))

def row_is(+l: Lts, -rows: Lf.Leaf<R.Letter>, -e: Lt, ok: LtsOk(l, rows), p: In<l, e>, fl: {N.fits(32n, Len(l)) == True{} : Bool}) -> Row.Is<l, rows, e>:
  row_cut(l, rows, e, cut(l, rows, e, ok, p), fl)

# A chain
# -------

# the letter at a place, and its row
type Letter.At<-l: Lts, -rows: Lf.Leaf<R.Letter>, -i: U32> is Data:
  Letter.At{b: U32, p: U32, n: U32, -k: Mg.Name, in: In<l, Lt{i, b, p, n, k}>, at: {P.At(R.Letter, rows, i) == R.Letter{b, p, n} : R.Letter}}

def at_first(h: Lt, -t: Lts, -rows: Lf.Leaf<R.Letter>, -i: U32, o: One<h, t, rows>, e: {i == U.U(Len(t)) : U32}) -> Letter.At<Con{h, t}, rows, i>:
  match h o:
    case Lt{i2, b, p, n, k} One{at, nx, ei}:
      %Equal.trans(U32, i2, U.U(Len(t)), i, ei, Equal.sym(U32, i, U.U(Len(t)), e)) : Letter.At<Con{Lt{i2, b, p, n, k}, t}, rows, _>
      Letter.At{b, p, n, k, In.here{t, {==}}, at}

def at_more(-h: Lt, -t: Lts, -rows: Lf.Leaf<R.Letter>, -i: U32, a: Letter.At<t, rows, i>) -> Letter.At<Con{h, t}, rows, i>:
  match a:
    case Letter.At{+b, +p, +n, k, in, at}:
      Letter.At{b, p, n, k, in_more(h, t, Lt{i, b, p, n, k}, in), at}

def lt_before(a: Nat, b: Nat, h: {Nat.is_lt(a, 1n+b) == True{} : Bool}, e: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      K.ff({False{} == True{} : Bool}, Equal.sym(Bool, True{}, False{}, e))
    case 0n 1n+_:
      {==}
    case 1n+a 0n:
      K.lt.zero({False{} == True{} : Bool}, a, h)
    case 1n+a 1n+b:
      lt_before(a, b, h, e)

def at_if(z: Bool, +h: Lt, +t: Lts, -rows: Lf.Leaf<R.Letter>, k: LtOk<h, t, rows, LtsOk(t, rows)>, +i: U32, +e: {Nat.is_eq(U32.to_nat(i), Len(t)) == z : Bool}, g: {Nat.is_lt(U32.to_nat(i), 1n+Len(t)) == True{} : Bool},
  f: LtsOk(t, rows) -> @g: {Nat.is_lt(U32.to_nat(i), Len(t)) == True{} : Bool} -> Letter.At<t, rows, i>) -> Letter.At<Con{h, t}, rows, i>:
  match z:
    case True{}:
      at_first(h, t, rows, i, one_of(h, t, rows, LtsOk(t, rows), k),
        Equal.trans(U32, i, U.U(U32.to_nat(i)), U.U(Len(t)), Equal.sym(U32, U.U(U32.to_nat(i)), i, T.u_nat(i)),
          Equal.cong(Nat, U32, x => U.U(x), U32.to_nat(i), Len(t), K.eq.nat(U32.to_nat(i), Len(t), e))))
    case False{}:
      at_more(h, t, rows, i, f(rest_of(h, t, rows, LtsOk(t, rows), k), lt_before(U32.to_nat(i), Len(t), g, e)))

# each place below the count has a letter
def letter_at(l: Lts, -rows: Lf.Leaf<R.Letter>, ok: LtsOk(l, rows), +i: U32, g: {Nat.is_lt(U32.to_nat(i), Len(l)) == True{} : Bool}) -> Letter.At<l, rows, i>:
  match l:
    case Nil{}:
      K.lt.zero(Letter.At<Nil{}, rows, i>, U32.to_nat(i), g)
    case Con{+h, +t}:
      at_if(Nat.is_eq(U32.to_nat(i), Len(t)), h, t, rows, ok, i, {==}, g, k => q => letter_at(t, rows, k, i, q))

# the chain from the place i on has a letter with the parts b and p
type Reach<-l: Lts, -i: U32, -b: U32, -p: U32> is Data:
  Reach.here{-n: U32, -k: Mg.Name, in: In<l, Lt{i, b, p, n, k}>}
  Reach.more{-b2: U32, -p2: U32, -n: U32, -k: Mg.Name, in: In<l, Lt{i, b2, p2, n, k}>, r: Reach<l, n, b, p>}

# the walk found the letter i, or there is none in the chain from i0 on
type Sought<-l: Lts, -rows: Lf.Leaf<R.Letter>, -x: R.Seek, -i0: U32, -b: U32, -p: U32> is Type:
  Sought.no{i: U32, q: Bool, e: {x == R.Seek{Ar.arr(R.Letter, rows), i, q} : R.Seek}, z: {U32.is_zero(i) == True{} : Bool}, f: Reach<l, i0, b, p> -> Empty}
  Sought.yes{i: U32, q: Bool, e: {x == R.Seek{Ar.arr(R.Letter, rows), i, q} : R.Seek}, nz: {U32.is_zero(i) == False{} : Bool}, n: U32, -k: Mg.Name, in: In<l, Lt{i, b, p, n, k}>}

# no letter has no byte
def Row.b(r: R.Letter) -> U32:
  match r:
    case R.Letter{b, _, _}:
      b

def Row.p(r: R.Letter) -> U32:
  match r:
    case R.Letter{_, p, _}:
      p

def Row.n(r: R.Letter) -> U32:
  match r:
    case R.Letter{_, _, n}:
      n

def zero_if(-e: Lt, +t: Lts, -rows: Lf.Leaf<R.Letter>, k: LtOk<e, t, rows, LtsOk(t, rows)>, f: LtsOk(t, rows) -> @h: {Nat.is_eq(Len(t), 0n) == False{} : Bool} -> {P.At(R.Letter, rows, 0) == R.Letter{0, 0, 0} : R.Letter}) -> {P.At(R.Letter, rows, 0) == R.Letter{0, 0, 0} : R.Letter}:
  match k:
    case LtOk.zero{ee, et, at, r}:
      at
    case LtOk.next{i, p, n, bt, kp, ee, ei, ti, at, nb, pb, pp, pn, ip, nx, hu, r}:
      f(r, ti)

# the row of the place 0
def zero_at(l: Lts, -rows: Lf.Leaf<R.Letter>, ok: LtsOk(l, rows), h: {Nat.is_eq(Len(l), 0n) == False{} : Bool}) -> {P.At(R.Letter, rows, 0) == R.Letter{0, 0, 0} : R.Letter}:
  match l:
    case Nil{}:
      K.ff({P.At(R.Letter, rows, 0) == R.Letter{0, 0, 0} : R.Letter}, Equal.sym(Bool, True{}, False{}, h))
    case Con{e, +t}:
      zero_if(e, t, rows, ok, k => g => zero_at(t, rows, k, g))

def row_eq(-l: Lts, -rows: Lf.Leaf<R.Letter>, -e: Lt, r: Row.Is<l, rows, e>) -> {P.At(R.Letter, rows, Place(e)) == Row(e) : R.Letter}:
  match r:
    case Row.Is{at, nx, lo, sm}:
      at

# two letters at one place have the same parts
def same_row(+l: Lts, -rows: Lf.Leaf<R.Letter>, +ok: LtsOk(l, rows), +fl: {N.fits(32n, Len(l)) == True{} : Bool}, -i: U32, -b: U32, -p: U32, -n: U32, -k: Mg.Name, -b2: U32, -p2: U32, -n2: U32, -k2: Mg.Name,
  x: In<l, Lt{i, b, p, n, k}>, y: In<l, Lt{i, b2, p2, n2, k2}>) -> {R.Letter{b, p, n} == R.Letter{b2, p2, n2} : R.Letter}:
  Equal.trans(R.Letter, R.Letter{b, p, n}, P.At(R.Letter, rows, i), R.Letter{b2, p2, n2},
    Equal.sym(R.Letter, P.At(R.Letter, rows, i), R.Letter{b, p, n}, row_eq(l, rows, Lt{i, b, p, n, k}, row_is(l, rows, Lt{i, b, p, n, k}, ok, x, fl))),
    row_eq(l, rows, Lt{i, b2, p2, n2, k2}, row_is(l, rows, Lt{i, b2, p2, n2, k2}, ok, y, fl)))

# the chain of the place 0 has no letter with a byte
def reach_zero(+l: Lts, -rows: Lf.Leaf<R.Letter>, +ok: LtsOk(l, rows), +fl: {N.fits(32n, Len(l)) == True{} : Bool}, +z: {P.At(R.Letter, rows, 0) == R.Letter{0, 0, 0} : R.Letter}, -i: U32, -b: U32, -p: U32, +nb: {U32.is_zero(b) == False{} : Bool}, r: Reach<l, i, b, p>, +ei: {i == 0 : U32}) -> Empty:
  match r:
    case Reach.here{n, k, in}:
      K.ff(Empty, Equal.trans(Bool, False{}, U32.is_zero(b), True{}, Equal.sym(Bool, U32.is_zero(b), False{}, nb),
        Equal.cong(R.Letter, Bool, x => U32.is_zero(Row.b(x)), R.Letter{b, p, n}, R.Letter{0, 0, 0},
          Equal.trans(R.Letter, R.Letter{b, p, n}, P.At(R.Letter, rows, i), R.Letter{0, 0, 0},
            Equal.sym(R.Letter, P.At(R.Letter, rows, i), R.Letter{b, p, n}, row_eq(l, rows, Lt{i, b, p, n, k}, row_is(l, rows, Lt{i, b, p, n, k}, ok, in, fl))),
            (%Equal.sym(U32, i, 0, ei) : {P.At(R.Letter, rows, _) == R.Letter{0, 0, 0} : R.Letter}; z)))))
    case Reach.more{b2, p2, n, k, in, r}:
      reach_zero(l, rows, ok, fl, z, n, b, p, nb, r,
        Equal.cong(R.Letter, U32, x => Row.n(x), R.Letter{b2, p2, n}, R.Letter{0, 0, 0},
          Equal.trans(R.Letter, R.Letter{b2, p2, n}, P.At(R.Letter, rows, i), R.Letter{0, 0, 0},
            Equal.sym(R.Letter, P.At(R.Letter, rows, i), R.Letter{b2, p2, n}, row_eq(l, rows, Lt{i, b2, p2, n, k}, row_is(l, rows, Lt{i, b2, p2, n, k}, ok, in, fl))),
            (%Equal.sym(U32, i, 0, ei) : {P.At(R.Letter, rows, _) == R.Letter{0, 0, 0} : R.Letter}; z))))

# A walk
# ------

def xor_word(n: Nat, w: Word(n)) -> {Word.xor(n, w, w) == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{True{}, t}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.xor(p, t, t), Word.zero(p), xor_word(p, t))
    case 1n++p WCon{False{}, t}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.xor(p, t, t), Word.zero(p), xor_word(p, t))

def xor_self(x: U32) -> {U32.xor(x, x) == 0 : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.xor(32n, w, w), Word.zero(32n), xor_word(32n, w))

def miss_same(+b: U32, +p: U32) -> {Miss(b, p, b, p) == True{} : Bool}:
  %Equal.sym(U32, U32.xor(b, b), 0, xor_self(b)) : {U32.is_zero(U32.or(_, U32.xor(p, p))) == True{} : Bool}
  %Equal.sym(U32, U32.xor(p, p), 0, xor_self(p)) : {U32.is_zero(U32.or(0, _)) == True{} : Bool}
  {==}

# the parts of a letter that the walk stops at
def miss_b(+b: U32, +p: U32, +b2: U32, +p2: U32, h: {Miss(b, p, b2, p2) == True{} : Bool}) -> {b == b2 : U32}:
  Ch.xor_zero(b, b2, K.p2.fst({B.Fits(0n, U32.xor(b, b2)) == True{} : Bool}, {B.Fits(0n, U32.xor(p, p2)) == True{} : Bool}, Ch.or_zero(U32.xor(b, b2), U32.xor(p, p2), Ch.zero_fits(U32.or(U32.xor(b, b2), U32.xor(p, p2)), h))))

def miss_p(+b: U32, +p: U32, +b2: U32, +p2: U32, h: {Miss(b, p, b2, p2) == True{} : Bool}) -> {p == p2 : U32}:
  Ch.xor_zero(p, p2, K.p2.snd({B.Fits(0n, U32.xor(b, b2)) == True{} : Bool}, {B.Fits(0n, U32.xor(p, p2)) == True{} : Bool}, Ch.or_zero(U32.xor(b, b2), U32.xor(p, p2), Ch.zero_fits(U32.or(U32.xor(b, b2), U32.xor(p, p2)), h))))

# the letter i is not the one, so the chain goes on from n2
def reach_next(+l: Lts, -rows: Lf.Leaf<R.Letter>, +ok: LtsOk(l, rows), +fl: {N.fits(32n, Len(l)) == True{} : Bool}, -i: U32, +b: U32, +p: U32, -b2: U32, -p2: U32, -n2: U32, -k2: Mg.Name,
  in: In<l, Lt{i, b2, p2, n2, k2}>, ms: {Miss(b, p, b2, p2) == False{} : Bool}, f: Reach<l, n2, b, p> -> Empty, r: Reach<l, i, b, p>) -> Empty:
  match r:
    case Reach.here{n, k, in2}:
      K.ff(Empty, Equal.trans(Bool, False{}, Miss(b, p, b2, p2), True{}, Equal.sym(Bool, Miss(b, p, b2, p2), False{}, ms),
        (%same_row(l, rows, ok, fl, i, b, p, n, k, b2, p2, n2, k2, in2, in) : {Miss(b, p, Row.b(_), Row.p(_)) == True{} : Bool};
         miss_same(b, p))))
    case Reach.more{b3, p3, n, k, in2, r}:
      f((%Equal.cong(R.Letter, U32, x => Row.n(x), R.Letter{b3, p3, n}, R.Letter{b2, p2, n2}, same_row(l, rows, ok, fl, i, b3, p3, n, k, b2, p2, n2, k2, in2, in)) : Reach<l, _, b, p>; r))

def sought_next(+l: Lts, -rows: Lf.Leaf<R.Letter>, +ok: LtsOk(l, rows), +fl: {N.fits(32n, Len(l)) == True{} : Bool}, -i: U32, +b: U32, +p: U32, -b2: U32, -p2: U32, -n2: U32, -k2: Mg.Name,
  in: In<l, Lt{i, b2, p2, n2, k2}>, ms: {Miss(b, p, b2, p2) == False{} : Bool}, -x: R.Seek, s: Sought<l, rows, x, n2, b, p>) -> Sought<l, rows, x, i, b, p>:
  match s:
    case Sought.no{j, q, e, z, f}:
      Sought.no{j, q, e, z, r => reach_next(l, rows, ok, fl, i, b, p, b2, p2, n2, k2, in, ms, f, r)}
    case Sought.yes{j, q, e, nz, n, k, in2}:
      Sought.yes{j, q, e, nz, n, k, in2}

# a walk that has ended stays
def ended(q: Nat, -rows: Array<R.Letter>, -i: U32, -b: U32, -p: U32, h: {Nat.is_lt(0n, q) == True{} : Bool}) -> {R.Seek.go(q, R.Seek{rows, i, True{}}, b, p) == R.Seek{rows, i, True{}} : R.Seek}:
  match q:
    case 0n:
      K.ff({R.Seek.go(0n, R.Seek{rows, i, True{}}, b, p) == R.Seek{rows, i, True{}} : R.Seek}, h)
    case 1n+_:
      {==}

def Go(-l: Lts, -rows: Lf.Leaf<R.Letter>, -b: U32, -p: U32, -q: Nat) -> Type:
  @+n: U32 -> Nx<l, n> -> @h: {Nat.is_lt(U32.to_nat(n), q) == True{} : Bool} -> Sought<l, rows, R.Seek.go(q, R.Seek{Ar.arr(R.Letter, rows), n, U32.is_zero(n)}, b, p), n, b, p>

def low_lt(+n: U32, +i: U32, +q: Nat, lo: Low<n, i>, +h: {Nat.is_lt(U32.to_nat(i), 1n+q) == True{} : Bool}, nz: {Nat.is_lt(0n, U32.to_nat(i)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(n), q) == True{} : Bool}:
  match lo:
    case Low.none{e}:
      %Equal.sym(U32, n, 0, U.zero.eq(n, e)) : {Nat.is_lt(U32.to_nat(_), q) == True{} : Bool}
      K.lt.le.lt(0n, U32.to_nat(i), q, nz, K.lt.le(U32.to_nat(i), 1n+q, h))
    case Low.some{e}:
      K.lt.le.lt(U32.to_nat(n), U32.to_nat(i), q, e, K.lt.le(U32.to_nat(i), 1n+q, h))

def pos_not(n: Nat, h: {Nat.is_eq(n, 0n) == False{} : Bool}) -> {Nat.is_lt(0n, n) == True{} : Bool}:
  match n:
    case 0n:
      K.ff({Nat.is_lt(0n, 0n) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case 1n+_:
      {==}

def pos(+i: U32, nz: {U32.is_zero(i) == False{} : Bool}) -> {Nat.is_lt(0n, U32.to_nat(i)) == True{} : Bool}:
  pos_not(U32.to_nat(i), (%Lo.eq_nat(i, 0) : {_ == False{} : Bool}; nz))

# after the letter i, with the parts b2, p2 and n2
def step_if(z: Bool, +q: Nat, +l: Lts, +rows: Lf.Leaf<R.Letter>, +ok: LtsOk(l, rows), +fl: {N.fits(32n, Len(l)) == True{} : Bool}, +i: U32, +b: U32, +p: U32, +b2: U32, +p2: U32, +n2: U32, -k2: Mg.Name,
  in: In<l, Lt{i, b2, p2, n2, k2}>, nx: Nx<l, n2>, lo: Low<n2, i>, +h: {Nat.is_lt(U32.to_nat(i), 1n+q) == True{} : Bool}, +nz: {U32.is_zero(i) == False{} : Bool},
  +ms: {Miss(b, p, b2, p2) == z : Bool}, f: Go(l, rows, b, p, q)) ->
  Sought<l, rows, R.Seek.go(q, R.Seek{Ar.arr(R.Letter, rows), Bool.pick(U32, z, i, n2), Bool.or(z, U32.is_zero(n2))}, b, p), i, b, p>:
  match z:
    case True{}:
      %Equal.sym(R.Seek, R.Seek.go(q, R.Seek{Ar.arr(R.Letter, rows), i, True{}}, b, p), R.Seek{Ar.arr(R.Letter, rows), i, True{}},
          ended(q, Ar.arr(R.Letter, rows), i, b, p, K.lt.le.lt(0n, U32.to_nat(i), q, pos(i, nz), K.lt.le(U32.to_nat(i), 1n+q, h)))) : Sought<l, rows, _, i, b, p>
      Sought.yes{i, True{}, {==}, nz, n2, k2,
        (%Equal.sym(U32, b, b2, miss_b(b, p, b2, p2, ms)) : In<l, Lt{i, _, p, n2, k2}>;
         %Equal.sym(U32, p, p2, miss_p(b, p, b2, p2, ms)) : In<l, Lt{i, b2, _, n2, k2}>;
         in)}
    case False{}:
      sought_next(l, rows, ok, fl, i, b, p, b2, p2, n2, k2, in, ms, R.Seek.go(q, R.Seek{Ar.arr(R.Letter, rows), n2, U32.is_zero(n2)}, b, p),
        f(n2, nx, low_lt(n2, i, q, lo, h, pos(i, nz))))

def step_row(+q: Nat, +l: Lts, +rows: Lf.Leaf<R.Letter>, +ok: LtsOk(l, rows), +fl: {N.fits(32n, Len(l)) == True{} : Bool}, +i: U32, +b: U32, +p: U32, +b2: U32, +p2: U32, +n2: U32, -k2: Mg.Name,
  in: In<l, Lt{i, b2, p2, n2, k2}>, r: Row.Is<l, rows, Lt{i, b2, p2, n2, k2}>, h: {Nat.is_lt(U32.to_nat(i), 1n+q) == True{} : Bool}, nz: {U32.is_zero(i) == False{} : Bool}, f: Go(l, rows, b, p, q)) ->
  Sought<l, rows, R.Seek.go(q, R.Seek.at(Array.get(R.Letter, Ar.arr(R.Letter, rows), i), i, b, p), b, p), i, b, p>:
  match r:
    case Row.Is{at, nx, lo, sm}:
      %Equal.sym(Array<R.Letter> & R.Letter, Array.get(R.Letter, Ar.arr(R.Letter, rows), i), (Ar.arr(R.Letter, rows), P.At(R.Letter, rows, i)), P.get_is(R.Letter, rows, i)) :
        Sought<l, rows, R.Seek.go(q, R.Seek.at(_, i, b, p), b, p), i, b, p>
      %Equal.sym(R.Letter, P.At(R.Letter, rows, i), R.Letter{b2, p2, n2}, at) : Sought<l, rows, R.Seek.go(q, R.Seek.at((Ar.arr(R.Letter, rows), _), i, b, p), b, p), i, b, p>
      step_if(Miss(b, p, b2, p2), q, l, rows, ok, fl, i, b, p, b2, p2, n2, k2, in, nx, lo, h, nz, {==}, f)

def nx_in(-G: Type, -n: U32, e: {U32.is_zero(n) == True{} : Bool}, nz: {U32.is_zero(n) == False{} : Bool}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, U32.is_zero(n), True{}, Equal.sym(Bool, U32.is_zero(n), False{}, nz), e))

def seek_if(z: Bool, +q: Nat, +l: Lts, +rows: Lf.Leaf<R.Letter>, +ok: LtsOk(l, rows), +fl: {N.fits(32n, Len(l)) == True{} : Bool}, +z0: {P.At(R.Letter, rows, 0) == R.Letter{0, 0, 0} : R.Letter}, +b: U32, +p: U32, +nb: {U32.is_zero(b) == False{} : Bool},
  +i: U32, nx: Nx<l, i>, +ez: {U32.is_zero(i) == z : Bool}, h: {Nat.is_lt(U32.to_nat(i), 1n+q) == True{} : Bool}, f: Go(l, rows, b, p, q)) -> Sought<l, rows, R.Seek.go(1n+q, R.Seek{Ar.arr(R.Letter, rows), i, z}, b, p), i, b, p>:
  match z nx:
    case True{} _:
      Sought.no{i, True{}, {==}, ez, r => reach_zero(l, rows, ok, fl, z0, i, b, p, nb, r, U.zero.eq(i, ez))}
    case False{} Nx.none{e}:
      nx_in(Sought<l, rows, R.Seek.go(1n+q, R.Seek{Ar.arr(R.Letter, rows), i, False{}}, b, p), i, b, p>, i, e, ez)
    case False{} Nx.some{+b2, +p2, +n2, +k2, +in}:
      step_row(q, l, rows, ok, fl, i, b, p, b2, p2, n2, k2, in, row_is(l, rows, Lt{i, b2, p2, n2, k2}, ok, in, fl), h, ez, f)

def seek(n: Nat, +l: Lts, +rows: Lf.Leaf<R.Letter>, +ok: LtsOk(l, rows), +fl: {N.fits(32n, Len(l)) == True{} : Bool}, +z0: {P.At(R.Letter, rows, 0) == R.Letter{0, 0, 0} : R.Letter}, +b: U32, +p: U32, +nb: {U32.is_zero(b) == False{} : Bool}) -> Go(l, rows, b, p, n):
  match n:
    case 0n:
      +i => nx => h => K.lt.zero(Sought<l, rows, R.Seek.go(0n, R.Seek{Ar.arr(R.Letter, rows), i, U32.is_zero(i)}, b, p), i, b, p>, U32.to_nat(i), h)
    case 1n++q:
      +i => nx => h => seek_if(U32.is_zero(i), q, l, rows, ok, fl, z0, b, p, nb, i, nx, {==}, h, seek(q, l, rows, ok, fl, z0, b, p, nb))
