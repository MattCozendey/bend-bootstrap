import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/num/int.bend as I
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/bits.bend as Bi
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Shader/proofs/meaning.bend as Me
import ./operand.bend as O
import ./floats/numbers.bend as Fn
import ./assign.bend as A
import ./board_text.bend as Bt

# The words of bits of many lanes
# ===============================

def Xs() -> Data:
  List<&2, U32>

# Counting
# --------

# how many of xs have the bit k
def Count(k: Nat, xs: Xs()) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{x, rest}:
      +j = k
      Nat.add(A.One(A.Bit(j, x)), Count(j, rest))

# m ones, from the lowest bit on
def Low(n: Nat, m: Nat) -> Word(n):
  match n m:
    case 0n _:
      WNil{}
    case 1n+p 0n:
      WCon{False{}, Low(p, 0n)}
    case 1n+p 1n+q:
      WCon{True{}, Low(p, q)}

def ones.con(-p: Nat, b: Bool, t: Word(p)) -> {Bi.Ones(1n+p, WCon{b, t}) == Nat.add(A.One(b), Bi.Ones(p, t)) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def count.none(n: Nat, w: Word(n)) -> {Bi.Ones(n, Word.and(n, w, Low(n, 0n))) == 0n : Nat}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+b, +t}:
      %Equal.sym(Bool, Bool.and(b, False{}), False{}, K.and.f(b)) : {Bi.Ones(1n+p, WCon{_, Word.and(p, t, Low(p, 0n))}) == 0n : Nat}
      count.none(p, t)

# the ones among the first m bits of a column
def count.low(n: Nat, m: Nat, +k: Nat, xs: Xs(), h: Li.Le(m, n)) -> {Bi.Ones(n, Word.and(n, Bt.Column(n, k, xs), Low(n, m))) == Count(k, A.First(m, xs)) : Nat}:
  match n m xs:
    case 0n 0n +xs:
      {==}
    case 0n 1n+(+q) +xs:
      K.ff({0n == Count(k, A.First(1n+q, xs)) : Nat}, h)
    case 1n+(+p) 0n +xs:
      count.none(1n+p, Bt.Column(1n+p, k, xs))
    case 1n+(+p) 1n+(+q) Nil{}:
      %Equal.sym(Nat, Bi.Ones(p, Word.and(p, Bt.Column(p, k, Nil{}), Low(p, q))), Count(k, A.First(q, Nil{})), count.low(p, q, k, Nil{}, h)) : {_ == 0n : Nat}
      %Equal.sym(Xs(), A.First(q, Nil{}), Nil{}, A.first.nil(q)) : {Count(k, _) == 0n : Nat}
      {==}
    case 1n+(+p) 1n+(+q) Con{+x, +rest}:
      +w = Word.and(p, Bt.Column(p, k, rest), Low(p, q))
      %Equal.sym(Bool, Bool.and(A.Bit(k, x), True{}), A.Bit(k, x), K.and.t(A.Bit(k, x))) : {Bi.Ones(1n+p, WCon{_, w}) == Nat.add(A.One(A.Bit(k, x)), Count(k, A.First(q, rest))) : Nat}
      %Equal.sym(Nat, Bi.Ones(1n+p, WCon{A.Bit(k, x), w}), Nat.add(A.One(A.Bit(k, x)), Bi.Ones(p, w)), ones.con(p, A.Bit(k, x), w)) : {_ == Nat.add(A.One(A.Bit(k, x)), Count(k, A.First(q, rest))) : Nat}
      Equal.cong(Nat, Nat, c => Nat.add(A.One(A.Bit(k, x)), c), Bi.Ones(p, w), Count(k, A.First(q, rest)), count.low(p, q, k, rest, h))

# the word of the machine for that
def ones.word(+w: Word(Nu.n32())) -> {Me.Ones(U32{w}) == Gr.U(Bi.Ones(Nu.n32(), w)) : U32}:
  Equal.cong(Word(Nu.n32()), U32, v => U32{v}, I.Int.popcnt(Nu.n32(), w), N.from(Nu.n32(), Bi.Ones(Nu.n32(), w)), Bi.popcnt.is(Nu.n32(), w))

def Col(+k: Nat, +xs: Xs()) -> U32:
  U32{Bt.Column(Nu.n32(), k, xs)}

def Mask(+m: Nat) -> U32:
  U32{Low(Nu.n32(), m)}

def ones.col(+m: Nat, +k: Nat, +xs: Xs(), h: Li.Le(m, Nu.n32())) -> {Me.Ones(U32.and(Col(k, xs), Mask(m))) == Gr.U(Count(k, A.First(m, xs))) : U32}:
  Equal.trans(U32, Me.Ones(U32.and(Col(k, xs), Mask(m))), Gr.U(Bi.Ones(Nu.n32(), Word.and(Nu.n32(), Bt.Column(Nu.n32(), k, xs), Low(Nu.n32(), m)))), Gr.U(Count(k, A.First(m, xs))),
    ones.word(Word.and(Nu.n32(), Bt.Column(Nu.n32(), k, xs), Low(Nu.n32(), m))),
    Equal.cong(Nat, U32, c => Gr.U(c), Bi.Ones(Nu.n32(), Word.and(Nu.n32(), Bt.Column(Nu.n32(), k, xs), Low(Nu.n32(), m))), Count(k, A.First(m, xs)), count.low(Nu.n32(), m, k, xs, h)))

# The masks
# ---------

def Mask.all(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+p):
      Bool.and(U32.is_eq(U32.sub(O.Left(1, p), 1), Mask(p)), Mask.all(p))

def mask.pick(b: Bool, +p: Nat, +m: Nat, +e: {Nat.is_eq(m, p) == b : Bool}, a: {Bool.and(U32.is_eq(U32.sub(O.Left(1, p), 1), Mask(p)), Mask.all(p)) == True{} : Bool}, h: Li.Le(1n+m, 1n+p),
    next: {Mask.all(p) == True{} : Bool} -> Li.Le(1n+m, p) -> {U32.sub(O.Left(1, m), 1) == Mask(m) : U32}) -> {U32.sub(O.Left(1, m), 1) == Mask(m) : U32}:
  match b:
    case True{}:
      %Equal.sym(Nat, m, p, K.eq.nat(m, p, e)) : {U32.sub(O.Left(1, _), 1) == Mask(_) : U32}
      No.eq.of(U32.sub(O.Left(1, p), 1), Mask(p), K.and.l(U32.is_eq(U32.sub(O.Left(1, p), 1), Mask(p)), Mask.all(p), a))
    case False{}:
      next(K.and.r(U32.is_eq(U32.sub(O.Left(1, p), 1), Mask(p)), Mask.all(p), a))(K.lt.le(m, p, K.lt.before(m, p, K.le.lt(m, 1n+p, h), e)))

def mask.in(n: Nat, +m: Nat, a: {Mask.all(n) == True{} : Bool}, h: Li.Le(1n+m, n)) -> {U32.sub(O.Left(1, m), 1) == Mask(m) : U32}:
  match n:
    case 0n:
      K.ff({U32.sub(O.Left(1, m), 1) == Mask(m) : U32}, h)
    case 1n+(+p):
      mask.pick(Nat.is_eq(m, p), p, m, {==}, a, h, b => g => mask.in(p, m, b, g))

def mask(+m: Nat, h: Li.Le(1n+m, Nu.n32())) -> {U32.sub(O.Left(1, m), 1) == Mask(m) : U32}:
  mask.in(Nu.n32(), m, {==}, h)

# The offers of the first m lanes
# -------------------------------

def Offs(+m: U32, +a: U32, +b: U32, +c: U32) -> U32:
  U32.add(Me.Ones(U32.and(a, m)), U32.add(O.Left(Me.Ones(U32.and(b, m)), 1n), O.Left(Me.Ones(U32.and(c, m)), 2n)))

def Three(+a: Nat, +b: Nat, +c: Nat) -> Nat:
  Nat.add(a, Nat.add(Nat.double(b), Nat.double(Nat.double(c))))

def three.add(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat, +f: Nat) -> {Three(Nat.add(a, d), Nat.add(b, e), Nat.add(c, f)) == Nat.add(Three(a, b, c), Three(d, e, f)) : Nat}:
  Li.eq([a, b, c, d, e, f], Nil{}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{3n}}, Li.E.a{Li.E.d{Li.E.a{Li.E.v{1n}, Li.E.v{4n}}}, Li.E.d{Li.E.d{Li.E.a{Li.E.v{2n}, Li.E.v{5n}}}}}},
    Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.d{Li.E.d{Li.E.v{2n}}}}}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.d{Li.E.v{4n}}, Li.E.d{Li.E.d{Li.E.v{5n}}}}}}, Unit{}, {==}, {==})

def opens.count(xs: Xs()) -> {Three(Count(2n, xs), Count(3n, xs), Count(4n, xs)) == A.Opens(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %opens.count(rest) : {Three(Nat.add(A.One(A.Bit(2n, x)), Count(2n, rest)), Nat.add(A.One(A.Bit(3n, x)), Count(3n, rest)), Nat.add(A.One(A.Bit(4n, x)), Count(4n, rest))) == Nat.add(A.Open(x), _) : Nat}
      three.add(A.One(A.Bit(2n, x)), A.One(A.Bit(3n, x)), A.One(A.Bit(4n, x)), Count(2n, rest), Count(3n, rest), Count(4n, rest))

def frees.count(xs: Xs()) -> {Count(0n, xs) == A.Frees(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Nat, Nat, n => Nat.add(A.One(A.Free(x)), n), Count(0n, rest), A.Frees(rest), frees.count(rest))

def three.word(+a: Nat, +b: Nat, +c: Nat) -> {U32.add(Gr.U(a), U32.add(O.Left(Gr.U(b), 1n), O.Left(Gr.U(c), 2n))) == Gr.U(Three(a, b, c)) : U32}:
  %Equal.sym(U32, O.Left(Gr.U(b), 1n), Gr.U(Nat.double(b)), Fn.left(1n, b)) : {U32.add(Gr.U(a), U32.add(_, O.Left(Gr.U(c), 2n))) == Gr.U(Three(a, b, c)) : U32}
  %Equal.sym(U32, O.Left(Gr.U(c), 2n), Gr.U(Nat.double(Nat.double(c))), Fn.left(2n, c)) : {U32.add(Gr.U(a), U32.add(Gr.U(Nat.double(b)), _)) == Gr.U(Three(a, b, c)) : U32}
  %Gr.nat(Nat.double(b), Nat.double(Nat.double(c))) : {U32.add(Gr.U(a), _) == Gr.U(Three(a, b, c)) : U32}
  Equal.sym(U32, Gr.U(Three(a, b, c)), U32.add(Gr.U(a), Gr.U(Nat.add(Nat.double(b), Nat.double(Nat.double(c))))), Gr.nat(a, Nat.add(Nat.double(b), Nat.double(Nat.double(c)))))

def offs(+m: Nat, +xs: Xs(), +h: Li.Le(m, Nu.n32())) -> {Offs(Mask(m), Col(2n, xs), Col(3n, xs), Col(4n, xs)) == Gr.U(A.Opens(A.First(m, xs))) : U32}:
  +ys = A.First(m, xs)
  %Equal.sym(U32, Me.Ones(U32.and(Col(2n, xs), Mask(m))), Gr.U(Count(2n, ys)), ones.col(m, 2n, xs, h)) :
    {U32.add(_, U32.add(O.Left(Me.Ones(U32.and(Col(3n, xs), Mask(m))), 1n), O.Left(Me.Ones(U32.and(Col(4n, xs), Mask(m))), 2n))) == Gr.U(A.Opens(ys)) : U32}
  %Equal.sym(U32, Me.Ones(U32.and(Col(3n, xs), Mask(m))), Gr.U(Count(3n, ys)), ones.col(m, 3n, xs, h)) :
    {U32.add(Gr.U(Count(2n, ys)), U32.add(O.Left(_, 1n), O.Left(Me.Ones(U32.and(Col(4n, xs), Mask(m))), 2n))) == Gr.U(A.Opens(ys)) : U32}
  %Equal.sym(U32, Me.Ones(U32.and(Col(4n, xs), Mask(m))), Gr.U(Count(4n, ys)), ones.col(m, 4n, xs, h)) :
    {U32.add(Gr.U(Count(2n, ys)), U32.add(O.Left(Gr.U(Count(3n, ys)), 1n), O.Left(_, 2n))) == Gr.U(A.Opens(ys)) : U32}
  %opens.count(ys) : {U32.add(Gr.U(Count(2n, ys)), U32.add(O.Left(Gr.U(Count(3n, ys)), 1n), O.Left(Gr.U(Count(4n, ys)), 2n))) == Gr.U(_) : U32}
  three.word(Count(2n, ys), Count(3n, ys), Count(4n, ys))

def frees(+m: Nat, +xs: Xs(), +h: Li.Le(m, Nu.n32())) -> {Me.Ones(U32.and(Col(0n, xs), Mask(m))) == Gr.U(A.Frees(A.First(m, xs))) : U32}:
  %frees.count(A.First(m, xs)) : {Me.Ones(U32.and(Col(0n, xs), Mask(m))) == Gr.U(_) : U32}
  ones.col(m, 0n, xs, h)

# Shifts
# ------

def shr.pad.none(n: Nat, +k: Nat) -> {Word.shr.pad(n, Bt.Column(n, k, Nil{})) == Bt.Column(1n+n, k, Nil{}) : Word(1n+n)}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Wd.con.eq(1n+p, False{}, Word.shr.pad(p, Bt.Column(p, k, Nil{})), Bt.Column(1n+p, k, Nil{}), shr.pad.none(p, k))

def shr.pad(n: Nat, +k: Nat, xs: Xs(), h: Li.Le(List.length(&2, U32, xs), n)) -> {Word.shr.pad(n, Bt.Column(n, k, xs)) == Bt.Column(1n+n, k, xs) : Word(1n+n)}:
  match n xs:
    case +n Nil{}:
      shr.pad.none(n, k)
    case 0n Con{+x, +rest}:
      K.ff({Word.shr.pad(0n, Bt.Column(0n, k, Con{x, rest})) == Bt.Column(1n, k, Con{x, rest}) : Word(1n)}, h)
    case 1n+(+p) Con{+x, +rest}:
      Wd.con.eq(1n+p, A.Bit(k, x), Word.shr.pad(p, Bt.Column(p, k, rest)), Bt.Column(1n+p, k, rest), shr.pad(p, k, rest, h))

# a column with one lane less
def shr.one(+p: Nat, +k: Nat, xs: Xs(), h: Li.Le(List.length(&2, U32, xs), 1n+p)) -> {Word.shr(1n+p, Bt.Column(1n+p, k, xs)) == Bt.Column(1n+p, k, Bt.After(1n, xs)) : Word(1n+p)}:
  match xs:
    case Nil{}:
      shr.pad.none(p, k)
    case Con{+x, +rest}:
      shr.pad(p, k, rest, h)

def after.nil(m: Nat) -> {Bt.After(m, Nil{}) == Nil{} : Xs()}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def after.le(xs: Xs(), +n: Nat, h: Li.Le(List.length(&2, U32, xs), n)) -> Li.Le(List.length(&2, U32, Bt.After(1n, xs)), n):
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      K.le.trans(List.length(&2, U32, rest), 1n+List.length(&2, U32, rest), n, K.le.succ(List.length(&2, U32, rest), List.length(&2, U32, rest), K.le.refl(List.length(&2, U32, rest))), h)

def after.one(m: Nat, xs: Xs()) -> {Bt.After(m, Bt.After(1n, xs)) == Bt.After(1n+m, xs) : Xs()}:
  match xs:
    case Nil{}:
      after.nil(m)
    case Con{+x, +rest}:
      {==}

def shr.col(m: Nat, +p: Nat, +k: Nat, +xs: Xs(), +h: Li.Le(List.length(&2, U32, xs), 1n+p)) -> {Sd.Word.shr_by(1n+p, m, Bt.Column(1n+p, k, xs)) == Bt.Column(1n+p, k, Bt.After(m, xs)) : Word(1n+p)}:
  match m:
    case 0n:
      {==}
    case 1n+(+q):
      %Equal.sym(Word(1n+p), Word.shr(1n+p, Bt.Column(1n+p, k, xs)), Bt.Column(1n+p, k, Bt.After(1n, xs)), shr.one(p, k, xs, h)) : {Sd.Word.shr_by(1n+p, q, _) == Bt.Column(1n+p, k, Bt.After(1n+q, xs)) : Word(1n+p)}
      %after.one(q, xs) : {Sd.Word.shr_by(1n+p, q, Bt.Column(1n+p, k, Bt.After(1n, xs))) == Bt.Column(1n+p, k, _) : Word(1n+p)}
      shr.col(q, p, k, Bt.After(1n, xs), after.le(xs, 1n+p, h))

def right.col(+m: Nat, +k: Nat, +xs: Xs(), +h: Li.Le(List.length(&2, U32, xs), Nu.n32())) -> {O.Right(Col(k, xs), m) == Col(k, Bt.After(m, xs)) : U32}:
  Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Sd.Word.shr_by(Nu.n32(), m, Bt.Column(Nu.n32(), k, xs)), Bt.Column(Nu.n32(), k, Bt.After(m, xs)), shr.col(m, Nu.n31(), k, xs, h))

# Joining
# -------

# the column of lanes that come after m others with no bit
def Late(m: Nat, xs: Xs()) -> Xs():
  match m:
    case 0n:
      xs
    case 1n+p:
      Con{0, Late(p, xs)}

def bit.zero(n: Nat, k: Nat) -> {A.Word.bit(n, k, Word.zero(n)) == False{} : Bool}:
  match n k:
    case 0n _:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      bit.zero(p, q)

def put.none(n: Nat, +k: Nat) -> {Word.shl.put(n, False{}, Bt.Column(n, k, Nil{})) == Bt.Column(n, k, Nil{}) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Wd.con.eq(p, False{}, Word.shl.put(p, False{}, Bt.Column(p, k, Nil{})), Bt.Column(p, k, Nil{}), put.none(p, k))

def shl.put(n: Nat, c: Bool, +k: Nat, xs: Xs(), +z: U32, e: {A.Bit(k, z) == c : Bool}) -> {Word.shl.put(n, c, Bt.Column(n, k, xs)) == Bt.Column(n, k, Con{z, xs}) : Word(n)}:
  match n xs:
    case 0n _:
      {==}
    case 1n+(+p) Nil{}:
      %e : {WCon{_, Word.shl.put(p, False{}, Bt.Column(p, k, Nil{}))} == WCon{A.Bit(k, z), Bt.Column(p, k, Nil{})} : Word(1n+p)}
      Wd.con.eq(p, A.Bit(k, z), Word.shl.put(p, False{}, Bt.Column(p, k, Nil{})), Bt.Column(p, k, Nil{}), put.none(p, k))
    case 1n+(+p) Con{+x, +rest}:
      %e : {WCon{_, Word.shl.put(p, A.Bit(k, x), Bt.Column(p, k, rest))} == WCon{A.Bit(k, z), Bt.Column(p, k, Con{x, rest})} : Word(1n+p)}
      Wd.con.eq(p, A.Bit(k, z), Word.shl.put(p, A.Bit(k, x), Bt.Column(p, k, rest)), Bt.Column(p, k, Con{x, rest}), shl.put(p, A.Bit(k, x), k, rest, x, {==}))
