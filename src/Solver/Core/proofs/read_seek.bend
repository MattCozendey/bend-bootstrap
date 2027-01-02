import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/sums.bend as U
import ../read.bend as R
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./store_chain.bend as Ch
import ./store_bits.bend as B
import ./top_nums.bend as T
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/nat.bend as Na
import ../../../Shared/proofs/arith.bend as A1
import ../../../Shared/proofs/u32.bend as U3
import ../../../Shared/proofs/numop.bend as Q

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
  Nx.none{e: K.Yes(U32.is_zero(n))}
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
type LtOk<-e: Lt, -t: Lts, -rows: Ar.Tree<R.Letter>, -X: Data> is Data:
  LtOk.zero{ee: {e == Lt{0, 0, 0, 0, Nil{}} : Lt}, et: {t == Nil{} : Lts}, at: {P.At(R.Letter, rows, 0) == R.Letter{0, 0, 0} : R.Letter}, r: X}
  LtOk.next{
    i: U32, p: U32, n: U32, bt: Word(8n), kp: Mg.Name, ee: {e == Lt{i, Sd.Byte.to_u32(bt), p, n, Con{bt, kp}} : Lt},
    ei: {i == U.U(Len(t)) : U32}, ti: K.No(Nat.is_eq(Len(t), 0n)),
    at: {P.At(R.Letter, rows, i) == R.Letter{Sd.Byte.to_u32(bt), p, n} : R.Letter},
    nb: K.No(U32.is_zero(Sd.Byte.to_u32(bt))),
    pb: U32, pp: U32, pn: U32, ip: In<t, Lt{p, pb, pp, pn, kp}>, nx: Nx<t, n>, hu: K.No(Has(t, Sd.Byte.to_u32(bt), p)), r: X}

def LtsOk(l: Lts, -rows: Ar.Tree<R.Letter>) -> Data:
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
      Was.now{Equal.cong(Lts, Lt, l => {\{Nil: e; \{Con: e2 => _ => e2; \{}}} : @l2: Lts -> Lt}(l), Con{e, t2}, Con{h, t}, Equal.sym(Lts, Con{h, t}, Con{e, t2}, eq))}
    case In.there{h2, t2, q, eq}:
      Was.old{(%Equal.cong(Lts, Lts, l => {\{Nil: Nil{}; \{Con: _ => t3 => t3; \{}}} : @l3: Lts -> Lts}(l), Con{h2, t2}, Con{h, t}, Equal.sym(Lts, Con{h, t}, Con{h2, t2}, eq)) : In<_, e>; q)}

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

def nx_more(-h: Lt, -t: Lts, -n: U32, p: Nx<t, n>) -> Nx<Con{h, t}, n>:
  match p:
    case Nx.none{_}:
      p
    case Nx.some{b, p, m, k, in}:
      Nx.some{b, p, m, k, In.there{h, t, in, {==}}}

def rest_of(-e: Lt, -t: Lts, -rows: Ar.Tree<R.Letter>, -X: Data, k: LtOk<e, t, rows, X>) -> X:
  match k:
    case LtOk.zero{_, _, _, r}:
      r
    case LtOk.next{_, _, _, _, _, _, ei, _, at, _, _, _, _, _, nx, _, r}:
      r

# what the first letter says: its row, the next one of its chain, and its place
type One<-e: Lt, -t: Lts, -rows: Ar.Tree<R.Letter>> is Data:
  One{at: {P.At(R.Letter, rows, Place(e)) == Row(e) : R.Letter}, nx: Nx<t, Next(e)>, ei: {Place(e) == U.U(Len(t)) : U32}}

def one_of(-e: Lt, -t: Lts, -rows: Ar.Tree<R.Letter>, -X: Data, k: LtOk<e, t, rows, X>) -> One<e, t, rows>:
  match k:
    case LtOk.zero{ee, et, at, _}:
      %Equal.sym(Lt, e, Lt{0, 0, 0, 0, Nil{}}, ee) : One<_, t, rows>
      One{at, Nx.none{{==}}, (%Equal.sym(Lts, t, Nil{}, et) : {0 == U.U(Len(_)) : U32}; {==})}
    case LtOk.next{i, p, n, bt, kp, ee, ei, _, at, _, _, _, _, _, nx, _, _}:
      %Equal.sym(Lt, e, Lt{i, Sd.Byte.to_u32(bt), p, n, Con{bt, kp}}, ee) : One<_, t, rows>
      One{at, nx, ei}

# e has the letters t before it in l
type Cut<-e: Lt, -l: Lts, -rows: Ar.Tree<R.Letter>> is Data:
  Cut{t: Lts, k: LtOk<e, t, rows, LtsOk(t, rows)>, lt: K.Yes(Nat.is_lt(Len(t), Len(l))), up: Sub<t, l>}
def cut_more(-h: Lt, -t: Lts, +tl: Lts, +el: {tl == t : Lts}, -e: Lt, -rows: Ar.Tree<R.Letter>, c: Cut<e, t, rows>) -> Cut<e, Con{h, t}, rows>:
  match c:
    case Cut{+t2, k, lt, up}:
      Cut{t2, k, (%el : K.Yes(Nat.is_lt(Len(t2), 1n+Len(_))); K.lt.succ(Len(t2), Len(tl), (%Equal.sym(Lts, tl, t, el) : K.Yes(Nat.is_lt(Len(t2), Len(_))); lt))), Sub.more{h, t, up, {==}}}

def cut(l: Lts, -rows: Ar.Tree<R.Letter>, -e: Lt, ok: LtsOk(l, rows), p: In<l, e>) -> Cut<e, l, rows>:
  match l:
    case Nil{}:
      in_nil(e, Cut<e, l, rows>, p)
    case Con{+h, +t}:
      {\{Was.now: eq => (%Equal.sym(Lt, e, h, eq) : Cut<_, Con{h, t}, rows>; Cut{t, ok, A1.lt.next(Len(t)), Sub.more{h, t, Sub.same{{==}}, {==}}}); \{Was.old: p2 => cut_more(h, t, t, {==}, e, rows, cut(t, rows, e, rest_of(h, t, rows, LtsOk(t, rows), ok), p2)); \{}}} : @w2: Was<h, t, e> -> Cut<e, Con{h, t}, rows>}(was(h, t, e, p))

type Low<-n: U32, -i: U32> is Data:
  Low.none{e: K.Yes(U32.is_zero(n))}
  Low.some{e: K.Yes(Nat.is_lt(U32.to_nat(n), U32.to_nat(i)))}

# a letter of l is in its row, and the next one of its chain is in l, at a lower place
type Row.Is<-l: Lts, -rows: Ar.Tree<R.Letter>, -e: Lt> is Data:
  Row.Is{at: {P.At(R.Letter, rows, Place(e)) == Row(e) : R.Letter}, nx: Nx<l, Next(e)>, lo: Low<Next(e), Place(e)>, sm: K.Yes(Nat.is_lt(U32.to_nat(Place(e)), Len(l)))}

# the place of a letter, as a natural
def place_nat(+t: Lts, -i: U32, ei: {i == U.U(Len(t)) : U32}, ft: K.Yes(N.fits(32n, Len(t)))) -> {U32.to_nat(i) == Len(t) : Nat}:
  %Equal.sym(U32, i, U.U(Len(t)), ei) : {U32.to_nat(_) == Len(t) : Nat}
  T.nat_u(Len(t), ft)

def ei_of(-e: Lt, -t: Lts, -rows: Ar.Tree<R.Letter>, o: One<e, t, rows>) -> {Place(e) == U.U(Len(t)) : U32}:
  match o:
    case One{_, _, ei}:
      ei

# the place of e in l, with l small
def place_lt(+l: Lts, -rows: Ar.Tree<R.Letter>, -e: Lt, c: Cut<e, l, rows>, fl: K.Yes(N.fits(32n, Len(l)))) -> K.Yes(Nat.is_lt(U32.to_nat(Place(e)), Len(l))):
  match c:
    case Cut{+t, k, +lt, _}:
      %Equal.sym(Nat, U32.to_nat(Place(e)), Len(t), place_nat(t, Place(e), ei_of(e, t, rows, one_of(e, t, rows, LtsOk(t, rows), k)), N.fits.le(32n, Len(t), Len(l), K.lt.weak(Len(t), Len(l), lt), fl))) : K.Yes(Nat.is_lt(_, Len(l)))
      lt

def row_is(+l: Lts, -rows: Ar.Tree<R.Letter>, -e: Lt, ok: LtsOk(l, rows), p: In<l, e>, +fl: K.Yes(N.fits(32n, Len(l)))) -> Row.Is<l, rows, e>:
  {\{Cut: +t => +k => +lt => +up => (+t1 = N.fits.le(32n, Len(t), Len(l), K.lt.weak(Len(t), Len(l), lt), fl); {\{One: at => +nx => ei => Row.Is{at, {\{Nx.none: w3165 => Nx.none{w3165}; \{Nx.some: b => p2 => m => k2 => in => Nx.some{b, p2, m, k2, in_sub(t, l, Lt{Next(e), b, p2, m, k2}, up, in)}; \{}}} : @p3: Nx<t, Next(e)> -> Nx<l, Next(e)>}(nx), {\{Nx.none: e2 => Low.none{e2}; \{Nx.some: b2 => p4 => m2 => k3 => in2 => Low.some{ (%Equal.sym(Nat, U32.to_nat(Place(e)), Len(t), place_nat(t, Place(e), ei, t1)) : K.Yes(Nat.is_lt(U32.to_nat(Next(e)), _)); place_lt(t, rows, Lt{Next(e), b2, p4, m2, k3}, cut(t, rows, Lt{Next(e), b2, p4, m2, k3}, rest_of(e, t, rows, LtsOk(t, rows), k), in2), t1))}; \{}}} : @nx2: Nx<t, Next(e)> -> Low<Next(e), Place(e)>}(nx), place_lt(l, rows, e, Cut{t, k, lt, up}, fl)}; \{}} : @o2: One<e, t, rows> -> Row.Is<l, rows, e>}(one_of(e, t, rows, LtsOk(t, rows), k))); \{}} : @c2: Cut<e, l, rows> -> Row.Is<l, rows, e>}(cut(l, rows, e, ok, p))

# A chain
# -------

# the letter at a place, and its row
type Letter.At<-l: Lts, -rows: Ar.Tree<R.Letter>, -i: U32> is Data:
  Letter.At{b: U32, p: U32, n: U32, -k: Mg.Name, in: In<l, Lt{i, b, p, n, k}>, at: {P.At(R.Letter, rows, i) == R.Letter{b, p, n} : R.Letter}}

def lt_before(a: Nat, b: Nat, h: K.Yes(Nat.is_lt(a, 1n+b)), e: K.No(Nat.is_eq(a, b))) -> K.Yes(Nat.is_lt(a, b)):
  match a b:
    case 0n 0n:
      K.ff(K.Yes(False{}), Equal.sym(Bool, True{}, False{}, e))
    case 0n 1n+_:
      {==}
    case 1n+a 0n:
      K.lt.zero(K.Yes(False{}), a, h)
    case 1n+a 1n+b:
      lt_before(a, b, h, e)

# each place below the count has a letter
def letter_at(l: Lts, -rows: Ar.Tree<R.Letter>, +ok: LtsOk(l, rows), +i: U32, g: K.Yes(Nat.is_lt(U32.to_nat(i), Len(l)))) -> Letter.At<l, rows, i>:
  match l:
    case Nil{}:
      K.lt.zero(Letter.At<l, rows, i>, U32.to_nat(i), g)
    case Con{+h, +t}:
      By.bool.of(Nat.is_eq(U32.to_nat(i), Len(t)), z => Letter.At<Con{h, t}, rows, i>, +e => {\{Lt: +i2 => +b => +p => +n => +k => \{One: at => _ => ei => (%Equal.trans(U32, i2, U.U(Len(t)), i, ei, Equal.sym(U32, i, U.U(Len(t)), (%U3.back(i) : {_ == U.U(Len(t)) : U32}; %K.eq.nat(U32.to_nat(i), Len(t), e) : {U.U(U32.to_nat(i)) == U.U(_) : U32}; {==}))) : Letter.At<Con{Lt{i2, b, p, n, k}, t}, rows, _>; Letter.At{b, p, n, k, In.here{t, {==}}, at}); \{}}; \{}} : @h2: Lt -> @o2: One<h2, t, rows> -> Letter.At<Con{h2, t}, rows, i>}(h, one_of(h, t, rows, LtsOk(t, rows), ok)), e => {\{Letter.At: +b2 => +p2 => +n2 => k2 => in => at2 => Letter.At{b2, p2, n2, k2, in_more(h, t, Lt{i, b2, p2, n2, k2}, in), at2}; \{}} : @a2: Letter.At<t, rows, i> -> Letter.At<Con{h, t}, rows, i>}(letter_at(t, rows, rest_of(h, t, rows, LtsOk(t, rows), ok), i, lt_before(U32.to_nat(i), Len(t), g, e))))

# the chain from the place i on has a letter with the parts b and p
type Reach<-l: Lts, -i: U32, -b: U32, -p: U32> is Data:
  Reach.here{-n: U32, -k: Mg.Name, in: In<l, Lt{i, b, p, n, k}>}
  Reach.more{-b2: U32, -p2: U32, -n: U32, -k: Mg.Name, in: In<l, Lt{i, b2, p2, n, k}>, r: Reach<l, n, b, p>}

# the walk found the letter i, or there is none in the chain from i0 on
type Sought<-l: Lts, -rows: Ar.Tree<R.Letter>, -x: R.Seek, -i0: U32, -b: U32, -p: U32> is Type:
  Sought.no{i: U32, q: Bool, e: {x == R.Seek{Ar.arr(R.Letter, rows), i, q} : R.Seek}, z: K.Yes(U32.is_zero(i)), f: Reach<l, i0, b, p> -> Empty}
  Sought.yes{i: U32, q: Bool, e: {x == R.Seek{Ar.arr(R.Letter, rows), i, q} : R.Seek}, nz: K.No(U32.is_zero(i)), n: U32, -k: Mg.Name, in: In<l, Lt{i, b, p, n, k}>}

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

# the row of the place 0
def zero_at(l: Lts, -rows: Ar.Tree<R.Letter>, ok: LtsOk(l, rows), h: K.No(Nat.is_eq(Len(l), 0n))) -> {P.At(R.Letter, rows, 0) == R.Letter{0, 0, 0} : R.Letter}:
  match l:
    case Nil{}:
      K.ff({P.At(R.Letter, rows, 0) == R.Letter{0, 0, 0} : R.Letter}, Equal.sym(Bool, True{}, False{}, h))
    case Con{e, +t}:
      match ok:
        case LtOk.zero{_, _, at, _}:
          at
        case LtOk.next{_, _, _, _, _, _, _, ti, _, _, _, _, _, _, _, _, r}:
          zero_at(t, rows, r, ti)

def row_eq(-l: Lts, -rows: Ar.Tree<R.Letter>, -e: Lt, r: Row.Is<l, rows, e>) -> {P.At(R.Letter, rows, Place(e)) == Row(e) : R.Letter}:
  match r:
    case Row.Is{at, _, _, _}:
      at

# two letters at one place have the same parts
def same_row(+l: Lts, -rows: Ar.Tree<R.Letter>, +ok: LtsOk(l, rows), +fl: K.Yes(N.fits(32n, Len(l))), -i: U32, -b: U32, -p: U32, -n: U32, -k: Mg.Name, -b2: U32, -p2: U32, -n2: U32, -k2: Mg.Name,
  x: In<l, Lt{i, b, p, n, k}>, y: In<l, Lt{i, b2, p2, n2, k2}>) -> {R.Letter{b, p, n} == R.Letter{b2, p2, n2} : R.Letter}:
  %row_eq(l, rows, Lt{i, b, p, n, k}, row_is(l, rows, Lt{i, b, p, n, k}, ok, x, fl)) : {_ == R.Letter{b2, p2, n2} : R.Letter}
  row_eq(l, rows, Lt{i, b2, p2, n2, k2}, row_is(l, rows, Lt{i, b2, p2, n2, k2}, ok, y, fl))

# the chain of the place 0 has no letter with a byte
def reach_zero(+l: Lts, -rows: Ar.Tree<R.Letter>, +ok: LtsOk(l, rows), +fl: K.Yes(N.fits(32n, Len(l))), +z: {P.At(R.Letter, rows, 0) == R.Letter{0, 0, 0} : R.Letter}, -i: U32, -b: U32, -p: U32, +nb: K.No(U32.is_zero(b)), r: Reach<l, i, b, p>, +ei: {i == 0 : U32}) -> Empty:
  match r:
    case Reach.here{n, k, in}:
      K.ff(Empty, (%nb : {_ == True{} : Bool}; %Equal.trans(R.Letter, R.Letter{b, p, n}, P.At(R.Letter, rows, i), R.Letter{0, 0, 0},
            Equal.sym(R.Letter, P.At(R.Letter, rows, i), R.Letter{b, p, n}, row_eq(l, rows, Lt{i, b, p, n, k}, row_is(l, rows, Lt{i, b, p, n, k}, ok, in, fl))),
            (%Equal.sym(U32, i, 0, ei) : {P.At(R.Letter, rows, _) == R.Letter{0, 0, 0} : R.Letter}; z)) : {U32.is_zero(Row.b(R.Letter{b, p, n})) == U32.is_zero(Row.b(_)) : Bool}; {==}))
    case Reach.more{b2, p2, n, k, in, r}:
      reach_zero(l, rows, ok, fl, z, n, b, p, nb, r,
        (%Equal.trans(R.Letter, R.Letter{b2, p2, n}, P.At(R.Letter, rows, i), R.Letter{0, 0, 0},
            Equal.sym(R.Letter, P.At(R.Letter, rows, i), R.Letter{b2, p2, n}, row_eq(l, rows, Lt{i, b2, p2, n, k}, row_is(l, rows, Lt{i, b2, p2, n, k}, ok, in, fl))),
            (%Equal.sym(U32, i, 0, ei) : {P.At(R.Letter, rows, _) == R.Letter{0, 0, 0} : R.Letter}; z)) : {Row.n(R.Letter{b2, p2, n}) == Row.n(_) : U32}; {==}))

# A walk
# ------

def xor_word(n: Nat, w: Word(n)) -> {Word.xor(n, w, w) == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{True{}, t}:
      %xor_word(p, t) : {WCon{False{}, Word.xor(p, t, t)} == WCon{False{}, _} : Word(1n+p)}
      {==}
    case 1n++p WCon{False{}, t}:
      %xor_word(p, t) : {WCon{False{}, Word.xor(p, t, t)} == WCon{False{}, _} : Word(1n+p)}
      {==}

def xor_self(x: U32) -> {U32.xor(x, x) == 0 : U32}:
  match x:
    case U32{+w}:
      %xor_word(32n, w) : {U32{Word.xor(32n, w, w)} == U32{_} : U32}
      {==}

def miss_same(+b: U32, +p: U32) -> K.Yes(Miss(b, p, b, p)):
  %Equal.sym(U32, U32.xor(b, b), 0, xor_self(b)) : K.Yes(U32.is_zero(U32.or(_, U32.xor(p, p))))
  %Equal.sym(U32, U32.xor(p, p), 0, xor_self(p)) : K.Yes(U32.is_zero(U32.or(0, _)))
  {==}

# the parts of a letter that the walk stops at
def miss_b(+b: U32, +p: U32, +b2: U32, +p2: U32, h: K.Yes(Miss(b, p, b2, p2))) -> {b == b2 : U32}:
  Ch.xor_zero(b, b2, K.p2.fst(K.Yes(B.Fits(0n, U32.xor(b, b2))), K.Yes(B.Fits(0n, U32.xor(p, p2))), Ch.or_zero(U32.xor(b, b2), U32.xor(p, p2), Ch.zero_fits(U32.or(U32.xor(b, b2), U32.xor(p, p2)), h))))

def miss_p(+b: U32, +p: U32, +b2: U32, +p2: U32, h: K.Yes(Miss(b, p, b2, p2))) -> {p == p2 : U32}:
  Ch.xor_zero(p, p2, K.p2.snd(K.Yes(B.Fits(0n, U32.xor(b, b2))), K.Yes(B.Fits(0n, U32.xor(p, p2))), Ch.or_zero(U32.xor(b, b2), U32.xor(p, p2), Ch.zero_fits(U32.or(U32.xor(b, b2), U32.xor(p, p2)), h))))

def Go(-l: Lts, -rows: Ar.Tree<R.Letter>, -b: U32, -p: U32, -q: Nat) -> Type:
  @+n: U32 -> Nx<l, n> -> @h: K.Yes(Nat.is_lt(U32.to_nat(n), q)) -> Sought<l, rows, R.Seek.go(q, R.Seek{Ar.arr(R.Letter, rows), n, U32.is_zero(n)}, b, p), n, b, p>

def pos_not(n: Nat, h: K.No(Nat.is_eq(n, 0n))) -> K.Yes(Nat.is_lt(0n, n)):
  match n:
    case 0n:
      K.ff(K.Yes(Nat.is_lt(0n, 0n)), Equal.sym(Bool, True{}, False{}, h))
    case 1n+_:
      {==}

def seek(n: Nat, +l: Lts, +rows: Ar.Tree<R.Letter>, +ok: LtsOk(l, rows), +fl: K.Yes(N.fits(32n, Len(l))), +z0: {P.At(R.Letter, rows, 0) == R.Letter{0, 0, 0} : R.Letter}, +b: U32, +p: U32, +nb: K.No(U32.is_zero(b))) -> Go(l, rows, b, p, n):
  match n:
    case 0n:
      +i => nx => h => K.lt.zero(Sought<l, rows, R.Seek.go(0n, R.Seek{Ar.arr(R.Letter, rows), i, U32.is_zero(i)}, b, p), i, b, p>, U32.to_nat(i), h)
    case 1n++q:
      -t1 = Ar.arr(R.Letter, rows)
      +i => nx => +h => (-t2: R.Seek = R.Seek{t1, i, True{}}; {\{True: _ => +ez2 => Sought.no{i, True{}, {==}, ez2, r => reach_zero(l, rows, ok, fl, z0, i, b, p, nb, r, Q.eq.of(i, 0, ez2))}; \{False: \{Nx.none: e => ez2 => K.ff(Sought<l, rows, R.Seek.go(1n+q, R.Seek{t1, i, False{}}, b, p), i, b, p>, (%ez2 : {_ == True{} : Bool}; e)); \{Nx.some: +b2 => +p2 => +n2 => +k2 => +in => +ez2 => (-t4 = R.Seek.go(q, R.Seek{t1, n2, U32.is_zero(n2)}, b, p); (+t3 = K.lt.le.lt(0n, U32.to_nat(i), q, pos_not(U32.to_nat(i), (%Na.eq.to(i, 0) : K.No(_); ez2)), K.lt.le(U32.to_nat(i), 1n+q, h)); {\{Row.Is: at => nx2 => lo => _ => (%Equal.sym(Array<R.Letter> & R.Letter, Array.get(R.Letter, t1, i), (t1, P.At(R.Letter, rows, i)), P.get_is(R.Letter, rows, i)) : Sought<l, rows, R.Seek.go(q, R.Seek.at(_, i, b, p), b, p), i, b, p>; %Equal.sym(R.Letter, P.At(R.Letter, rows, i), R.Letter{b2, p2, n2}, at) : Sought<l, rows, R.Seek.go(q, R.Seek.at((t1, _), i, b, p), b, p), i, b, p>; By.bool.of(Miss(b, p, b2, p2), z3 => Sought<l, rows, R.Seek.go(q, R.Seek{t1, Bool.pick(U32, z3, i, n2), Bool.or(z3, U32.is_zero(n2))}, b, p), i, b, p>, +ms => (%Equal.sym(R.Seek, R.Seek.go(q, t2, b, p), t2, By.nat(q, q2 => @h2: K.Yes(Nat.is_lt(0n, q2)) -> {R.Seek.go(q2, t2, b, p) == t2 : R.Seek}, h2 => K.ff({R.Seek.go(0n, t2, b, p) == t2 : R.Seek}, h2), _ => h2 => {==})(t3)) : Sought<l, rows, _, i, b, p>; Sought.yes{i, True{}, {==}, ez2, n2, k2, (%Equal.sym(U32, b, b2, miss_b(b, p, b2, p2, ms)) : In<l, Lt{i, _, p, n2, k2}>; %Equal.sym(U32, p, p2, miss_p(b, p, b2, p2, ms)) : In<l, Lt{i, b2, _, n2, k2}>; in)}), ms => {\{Sought.no: j => q3 => e3 => z2 => f2 => Sought.no{j, q3, e3, z2, r4 => {\{Reach.here: n3 => k => in2 => K.ff(Empty, (%ms : {_ == True{} : Bool}; (%same_row(l, rows, ok, fl, i, b, p, n3, k, b2, p2, n2, k2, in2, in) : K.Yes(Miss(b, p, Row.b(_), Row.p(_))); miss_same(b, p)))); \{Reach.more: b3 => p3 => n3 => k => in2 => r2 => f2((%same_row(l, rows, ok, fl, i, b3, p3, n3, k, b2, p2, n2, k2, in2, in) : Reach<l, Row.n(_), b, p>; r2)); \{}}} : @r3: Reach<l, i, b, p> -> Empty}(r4)}; \{Sought.yes: w3166 => w3167 => w3168 => w3169 => w3170 => w3171 => w3172 => Sought.yes{w3166, w3167, w3168, w3169, w3170, w3171, w3172}; \{}}} : @s2: Sought<l, rows, t4, n2, b, p> -> Sought<l, rows, t4, i, b, p>}(seek(q, l, rows, ok, fl, z0, b, p, nb)(n2, nx2, {\{Low.none: e2 => (%Equal.sym(U32, n2, 0, Q.eq.of(n2, 0, e2)) : K.Yes(Nat.is_lt(U32.to_nat(_), q)); t3); \{Low.some: e2 => K.lt.le.lt(U32.to_nat(n2), U32.to_nat(i), q, e2, K.lt.le(U32.to_nat(i), 1n+q, h)); \{}}} : @lo2: Low<n2, i> -> K.Yes(Nat.is_lt(U32.to_nat(n2), q))}(lo))))); \{}} : @r5: Row.Is<l, rows, Lt{i, b2, p2, n2, k2}> -> Sought<l, rows, R.Seek.go(q, R.Seek.at(Array.get(R.Letter, t1, i), i, b, p), b, p), i, b, p>}(row_is(l, rows, Lt{i, b2, p2, n2, k2}, ok, in, fl)))); \{}}}; \{}}} : @z4: Bool -> @nx3: Nx<l, i> -> @+ez2: {U32.is_zero(i) == z4 : Bool} -> Sought<l, rows, R.Seek.go(1n+q, R.Seek{t1, i, z4}, b, p), i, b, p>}(U32.is_zero(i), nx, {==}))
