import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./operand.bend as O
import ./words.bend as W
import ./assign.bend as A
import ./board_text.bend as Bt
import ./columns.bend as C
import ./search.bend as S
import ./lets.bend as L
import ./find.bend as F
import ./finds.bend as Fs

# What a lane asks of the board
# =============================

def Xs() -> Data:
  List<&2, U32>

# The place of a lane in its half
# -------------------------------

def Amounts(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+p):
      Bool.and(Nat.is_eq(W.Bits(Gr.U(p)), p) && Nat.is_eq(W.Bits(Gr.U(Nat.add(32n, p))), p), Amounts(p))

def Amount(+m: Nat) -> Data:
  K.P2({W.Bits(Gr.U(m)) == m : Nat}, {W.Bits(Gr.U(Nat.add(32n, m))) == m : Nat})

def amount.pick(b: Bool, +p: Nat, +m: Nat, +e: {Nat.is_eq(m, p) == b : Bool}, +a: {Bool.and(Nat.is_eq(W.Bits(Gr.U(p)), p) && Nat.is_eq(W.Bits(Gr.U(Nat.add(32n, p))), p), Amounts(p)) == True{} : Bool}, h: Li.Le(1n+m, 1n+p),
    next: {Amounts(p) == True{} : Bool} -> Li.Le(1n+m, p) -> Amount(m)) -> Amount(m):
  match b:
    case True{}:
      +x = Nat.is_eq(W.Bits(Gr.U(p)), p)
      +y = Nat.is_eq(W.Bits(Gr.U(Nat.add(32n, p))), p)
      +c = K.and.l(x && y, Amounts(p), a)
      %Equal.sym(Nat, m, p, K.eq.nat(m, p, e)) : Amount(_)
      (K.eq.nat(W.Bits(Gr.U(p)), p, K.and.l(x, y, c)), K.eq.nat(W.Bits(Gr.U(Nat.add(32n, p))), p, K.and.r(x, y, c)))
    case False{}:
      next(K.and.r(Nat.is_eq(W.Bits(Gr.U(p)), p) && Nat.is_eq(W.Bits(Gr.U(Nat.add(32n, p))), p), Amounts(p), a))(K.lt.le(m, p, K.lt.before(m, p, K.le.lt(m, 1n+p, h), e)))

def amount.in(n: Nat, +m: Nat, a: {Amounts(n) == True{} : Bool}, h: Li.Le(1n+m, n)) -> Amount(m):
  match n:
    case 0n:
      K.ff(Amount(m), h)
    case 1n+(+p):
      amount.pick(Nat.is_eq(m, p), p, m, {==}, a, h, b => g => amount.in(p, m, b, g))

def amount(+m: Nat, h: Li.Le(1n+m, 32n)) -> Amount(m):
  amount.in(32n, m, {==}, h)

# Sums of all
# -----------

def frees.parts(a: Nat, +b: Nat, xs: Xs()) -> {A.Frees(A.First(Nat.add(a, b), xs)) == Nat.add(A.Frees(A.First(a, xs)), A.Frees(A.First(b, Bt.After(a, xs)))) : Nat}:
  match a xs:
    case 0n +xs:
      {==}
    case 1n+(+a) Nil{}:
      %Equal.sym(Xs(), A.First(b, Nil{}), Nil{}, A.first.nil(b)) : {0n == A.Frees(_) : Nat}
      {==}
    case 1n+(+a) Con{+x, +rest}:
      +y = A.One(A.Free(x))
      %Equal.sym(Nat, A.Frees(A.First(Nat.add(a, b), rest)), Nat.add(A.Frees(A.First(a, rest)), A.Frees(A.First(b, Bt.After(a, rest)))), frees.parts(a, b, rest)) :
        {Nat.add(y, _) == Nat.add(Nat.add(y, A.Frees(A.First(a, rest))), A.Frees(A.First(b, Bt.After(a, rest)))) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(y, A.Frees(A.First(a, rest))), A.Frees(A.First(b, Bt.After(a, rest)))), Nat.add(y, Nat.add(A.Frees(A.First(a, rest)), A.Frees(A.First(b, Bt.After(a, rest))))),
        K.add.assoc(y, A.Frees(A.First(a, rest)), A.Frees(A.First(b, Bt.After(a, rest)))))

def ones.whole(+xs: Xs()) -> {Me.Ones(C.Col(0n, xs)) == Gr.U(A.Frees(A.First(32n, xs))) : U32}:
  %H.u32.and.ones(C.Col(0n, xs)) : {Me.Ones(_) == Gr.U(A.Frees(A.First(32n, xs))) : U32}
  C.frees(32n, xs, {==})

def frees.sum(+i: Nat, +xs: Xs()) -> {U32.add(Gr.U(A.Frees(A.First(32n, xs))), Gr.U(A.Frees(A.First(i, Bt.After(32n, xs))))) == Gr.U(A.Frees(A.First(Nat.add(32n, i), xs))) : U32}:
  %Equal.sym(Nat, A.Frees(A.First(Nat.add(32n, i), xs)), Nat.add(A.Frees(A.First(32n, xs)), A.Frees(A.First(i, Bt.After(32n, xs)))), frees.parts(32n, i, xs)) :
    {U32.add(Gr.U(A.Frees(A.First(32n, xs))), Gr.U(A.Frees(A.First(i, Bt.After(32n, xs))))) == Gr.U(_) : U32}
  Equal.sym(U32, Gr.U(Nat.add(A.Frees(A.First(32n, xs)), A.Frees(A.First(i, Bt.After(32n, xs))))), U32.add(Gr.U(A.Frees(A.First(32n, xs))), Gr.U(A.Frees(A.First(i, Bt.After(32n, xs))))), Gr.nat(A.Frees(A.First(32n, xs)), A.Frees(A.First(i, Bt.After(32n, xs)))))

def opens.sum(+i: Nat, +xs: Xs()) -> {U32.add(Gr.U(A.Opens(A.First(32n, xs))), Gr.U(A.Opens(A.First(i, Bt.After(32n, xs))))) == Gr.U(A.Opens(A.First(Nat.add(32n, i), xs))) : U32}:
  %Equal.sym(Nat, A.Opens(A.First(Nat.add(32n, i), xs)), Nat.add(A.Opens(A.First(32n, xs)), A.Opens(A.First(i, Bt.After(32n, xs)))), S.opens.parts(32n, i, xs)) :
    {U32.add(Gr.U(A.Opens(A.First(32n, xs))), Gr.U(A.Opens(A.First(i, Bt.After(32n, xs))))) == Gr.U(_) : U32}
  Equal.sym(U32, Gr.U(Nat.add(A.Opens(A.First(32n, xs)), A.Opens(A.First(i, Bt.After(32n, xs))))), U32.add(Gr.U(A.Opens(A.First(32n, xs))), Gr.U(A.Opens(A.First(i, Bt.After(32n, xs))))), Gr.nat(A.Opens(A.First(32n, xs)), A.Opens(A.First(i, Bt.After(32n, xs)))))

# all lanes are the first 64
def all.lanes(+xs: Xs(), g: Li.Le(List.length(&2, U32, xs), 64n)) -> {A.First(Nat.add(32n, 32n), xs) == xs : Xs()}:
  S.first.all(64n, xs, g)

# The first bit of a column
# -------------------------

def bit.word(b: Bool) -> {U32{WCon{b, Word.zero(Nu.n31())}} == Me.Bit(b) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def first.bit(ys: Xs()) -> {U32.and(C.Col(0n, ys), 1) == Me.Bit(A.Free(Gr.Nth(0n, ys))) : U32}:
  match ys:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +t = Bt.Column(Nu.n31(), 0n, rest)
      %bit.word(A.Free(x)) : {U32{WCon{Bool.and(A.Free(x), True{}), Word.and(Nu.n31(), t, Word.zero(Nu.n31()))}} == _ : U32}
      %Equal.sym(Bool, Bool.and(A.Free(x), True{}), A.Free(x), K.and.t(A.Free(x))) : {U32{WCon{_, Word.and(Nu.n31(), t, Word.zero(Nu.n31()))}} == U32{WCon{A.Free(x), Word.zero(Nu.n31())}} : U32}
      %Equal.sym(Word(Nu.n31()), Word.and(Nu.n31(), t, Word.zero(Nu.n31())), Word.zero(Nu.n31()), Wd.and.zero(Nu.n31(), t)) : {U32{WCon{A.Free(x), _}} == U32{WCon{A.Free(x), Word.zero(Nu.n31())}} : U32}
      {==}

def nth.bit(+i: Nat, +hs: Xs(), +g: Li.Le(List.length(&2, U32, hs), Nu.n32())) -> {U32.and(O.Right(C.Col(0n, hs), i), 1) == Me.Bit(A.Free(Gr.Nth(i, hs))) : U32}:
  %Equal.sym(U32, O.Right(C.Col(0n, hs), i), C.Col(0n, Bt.After(i, hs)), C.right.col(i, 0n, hs, g)) : {U32.and(_, 1) == Me.Bit(A.Free(Gr.Nth(i, hs))) : U32}
  %K.add.zero(i) : {U32.and(C.Col(0n, Bt.After(i, hs)), 1) == Me.Bit(A.Free(Gr.Nth(_, hs))) : U32}
  %S.nth.after(i, 0n, hs) : {U32.and(C.Col(0n, Bt.After(i, hs)), 1) == Me.Bit(A.Free(_)) : U32}
  first.bit(Bt.After(i, hs))

def nth.low(+i: Nat, +xs: Xs(), +h: Li.Le(1n+i, 32n)) -> {U32.and(O.Right(C.Col(0n, xs), i), 1) == Me.Bit(A.Free(Gr.Nth(i, xs))) : U32}:
  %S.nth.first(i, 32n, xs, h) : {U32.and(O.Right(C.Col(0n, xs), i), 1) == Me.Bit(A.Free(_)) : U32}
  %Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Bt.Column(Nu.n32(), 0n, Fs.Low(xs)), Bt.Column(Nu.n32(), 0n, xs), S.column.first(Nu.n32(), 0n, xs)) : {U32.and(O.Right(_, i), 1) == Me.Bit(A.Free(Gr.Nth(i, Fs.Low(xs)))) : U32}
  nth.bit(i, Fs.Low(xs), S.first.long(32n, xs))

def nth.high(+i: Nat, +xs: Xs(), +g: Li.Le(List.length(&2, U32, xs), 64n)) -> {U32.and(O.Right(C.Col(0n, Fs.High(xs)), i), 1) == Me.Bit(A.Free(Gr.Nth(Nat.add(32n, i), xs))) : U32}:
  %S.nth.after(32n, i, xs) : {U32.and(O.Right(C.Col(0n, Fs.High(xs)), i), 1) == Me.Bit(A.Free(_)) : U32}
  nth.bit(i, Fs.High(xs), S.after.long(32n, 32n, xs, g))

# The answers, for a lane of the lower half and of the upper one
# --------------------------------------------------------------

def Known(+l: Nat, +xs: Xs()) -> L.Sets():
  [L.Known{G.Me(), Gr.U(l)}, L.Known{G.FL(), C.Col(0n, xs)}, L.Known{G.FH(), C.Col(0n, Fs.High(xs))}, L.Known{G.OL(), C.Col(2n, xs)}, L.Known{G.OH(), C.Col(2n, Fs.High(xs))}, L.Known{G.PL(), C.Col(3n, xs)}, L.Known{G.PH(), C.Col(3n, Fs.High(xs))},
    L.Known{G.QL(), C.Col(4n, xs)}, L.Known{G.QH(), C.Col(4n, Fs.High(xs))}]

def known(+vs: Xs(), +l: Nat, +xs: Xs(), b: Bt.Board.read(vs, xs), m: Bt.Vars.has(vs, G.Me(), Gr.U(l))) -> L.Has.all(Known(l, xs), vs):
  match b:
    case (_, ((f1, f2), ((a1, a2), ((b1, b2), (c1, c2))))):
      (m, (f1, (f2, (a1, (a2, (b1, (b2, (c1, (c2, Unit{})))))))))

# e has the value x
def Is(+e: Sh.Exp, +l: Nat, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +x: U32) -> Data:
  {L.Ev(e, Gr.U(l), Known(l, xs), vs, bs) == Some{x} : Maybe<&2, U32>}

# what the expressions compute, from the two shifts and from the question which half it is
def Mine(+t: U32, +a: U32, +b: U32) -> Maybe<&2, U32>:
  Maybe.bind(&2, U32, U32, Me.Bin.eval(Sh.Bin.shr{}, Me.Pick(t, a, b), U32.and(b, 31)), c => Some{U32.and(c, 1)})

def shift.is(+k: Nat, +y: U32, +x: U32, e: {W.Bits(y) == k : Nat}) -> {Me.Bin.eval(Sh.Bin.shr{}, x, U32.and(y, 31)) == Some{O.Right(x, k)} : Maybe<&2, U32>}:
  %e : {Me.Bin.eval(Sh.Bin.shr{}, x, U32.and(y, 31)) == Some{O.Right(x, _)} : Maybe<&2, U32>}
  W.shr(x, y)

def low.is(+k: Nat, +y: U32, e: {W.Bits(y) == k : Nat}, h: Li.Le(1n+k, Nu.n32())) -> {Maybe.bind(&2, U32, U32, Me.Bin.eval(Sh.Bin.shl{}, 1, U32.and(y, 31)), a => Some{U32.sub(a, 1)}) == Some{C.Mask(k)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.Bin.eval(Sh.Bin.shl{}, 1, U32.and(y, 31)), Some{O.Left(1, W.Bits(y))}, W.shl(1, y)) : {Maybe.bind(&2, U32, U32, _, a => Some{U32.sub(a, 1)}) == Some{C.Mask(k)} : Maybe<&2, U32>}
  %Equal.sym(Nat, W.Bits(y), k, e) : {Some{U32.sub(O.Left(1, _), 1)} == Some{C.Mask(k)} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.sub(O.Left(1, k), 1), C.Mask(k), C.mask(k, h))

def Mask.exp() -> Sh.Exp:
  Ma.Sub(G.Bit(G.V(G.Me())), G.K(1))

def Half.exp() -> Sh.Exp:
  Ma.Lt(G.V(G.Me()), G.K(32))

def lt.low(+i: Nat, +h: Li.Le(1n+i, 32n)) -> {U32.is_lt(Gr.U(i), 32) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(Gr.U(i), Gr.U(32n)), Nat.is_lt(i, 32n), True{}, F.lt.small(i, 32n, K.le.trans(i, 32n, 448n, K.le.trans(i, 1n+i, 32n, K.le.succ(i, i, K.le.refl(i)), h), {==}), {==}), K.le.lt(i, 32n, h))

def lt.high(+i: Nat, +h: Li.Le(1n+i, 32n)) -> {U32.is_lt(Gr.U(Nat.add(32n, i)), 32) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(Gr.U(Nat.add(32n, i)), Gr.U(32n)), Nat.is_lt(Nat.add(32n, i), 32n), False{},
    F.lt.small(Nat.add(32n, i), 32n, K.le.trans(Nat.add(32n, i), Nat.add(32n, 32n), 448n, K.le.mono(32n, i, 32n, K.le.trans(i, 1n+i, 32n, K.le.succ(i, i, K.le.refl(i)), h)), {==}), {==}), No.nle(32n, Nat.add(32n, i), K.le.add(32n, i)))

# Is the lane free
# ----------------

def Mine.exp() -> Sh.Exp:
  G.Bits.mine(G.V(G.FL()), G.V(G.FH()))

def mine.low(+i: Nat, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +h: Li.Le(1n+i, 32n)) -> Is(Mine.exp(), i, vs, bs, xs, Me.Bit(A.Free(Gr.Nth(i, xs)))):
  +a = C.Col(0n, xs)
  +b = C.Col(0n, Fs.High(xs))
  +y = Gr.U(i)
  %Equal.sym(Bool, U32.is_lt(y, 32), True{}, lt.low(i, h)) : {Maybe.bind(&2, U32, U32, Me.Bin.eval(Sh.Bin.shr{}, Me.Pick(Me.Bit(_), a, b), U32.and(y, 31)), c => Some{U32.and(c, 1)}) == Some{Me.Bit(A.Free(Gr.Nth(i, xs)))} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Bin.eval(Sh.Bin.shr{}, a, U32.and(y, 31)), Some{O.Right(a, i)}, shift.is(i, y, a, K.p2.fst({W.Bits(y) == i : Nat}, {W.Bits(Gr.U(Nat.add(32n, i))) == i : Nat}, amount(i, h)))) :
    {Maybe.bind(&2, U32, U32, _, c => Some{U32.and(c, 1)}) == Some{Me.Bit(A.Free(Gr.Nth(i, xs)))} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.and(O.Right(a, i), 1), Me.Bit(A.Free(Gr.Nth(i, xs))), nth.low(i, xs, h))

def mine.high(+i: Nat, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +h: Li.Le(1n+i, 32n), +g: Li.Le(List.length(&2, U32, xs), 64n)) -> Is(Mine.exp(), Nat.add(32n, i), vs, bs, xs, Me.Bit(A.Free(Gr.Nth(Nat.add(32n, i), xs)))):
  +a = C.Col(0n, xs)
  +b = C.Col(0n, Fs.High(xs))
  +y = Gr.U(Nat.add(32n, i))
  %Equal.sym(Bool, U32.is_lt(y, 32), False{}, lt.high(i, h)) : {Maybe.bind(&2, U32, U32, Me.Bin.eval(Sh.Bin.shr{}, Me.Pick(Me.Bit(_), a, b), U32.and(y, 31)), c => Some{U32.and(c, 1)}) == Some{Me.Bit(A.Free(Gr.Nth(Nat.add(32n, i), xs)))} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Bin.eval(Sh.Bin.shr{}, b, U32.and(y, 31)), Some{O.Right(b, i)}, shift.is(i, y, b, K.p2.snd({W.Bits(Gr.U(i)) == i : Nat}, {W.Bits(y) == i : Nat}, amount(i, h)))) :
    {Maybe.bind(&2, U32, U32, _, c => Some{U32.and(c, 1)}) == Some{Me.Bit(A.Free(Gr.Nth(Nat.add(32n, i), xs)))} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.and(O.Right(b, i), 1), Me.Bit(A.Free(Gr.Nth(Nat.add(32n, i), xs))), nth.high(i, xs, g))

# How many before it
# ------------------

def Some.of(x: U32) -> Maybe<&2, U32>:
  Some{x}

# the ones of x under the mask m
def Under(+x: U32, m: Maybe<&2, U32>) -> Maybe<&2, U32>:
  Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, m, b => Some{U32.and(x, b)}), a => Some{Me.Ones(a)})

def Sum(x: Maybe<&2, U32>, +y: Maybe<&2, U32>) -> Maybe<&2, U32>:
  Maybe.bind(&2, U32, U32, x, +a => Maybe.bind(&2, U32, U32, y, b => Some{U32.add(a, b)}))

def Offs(+m: Maybe<&2, U32>, +a: U32, +b: U32, +c: U32) -> Maybe<&2, U32>:
  Sum(Under(a, m), Sum(Maybe.bind(&2, U32, U32, Under(b, m), x => Some{O.Left(x, 1n)}), Maybe.bind(&2, U32, U32, Under(c, m), x => Some{O.Left(x, 2n)})))

def Choice(+t: Bool, x: Maybe<&2, U32>, +y: Maybe<&2, U32>) -> Maybe<&2, U32>:
  Maybe.bind(&2, U32, U32, x, +b => Maybe.bind(&2, U32, U32, y, d => Some{Me.Pick(Me.Bit(t), b, d)}))

def Mask.of(+l: Nat) -> Maybe<&2, U32>:
  Maybe.bind(&2, U32, U32, Me.Bin.eval(Sh.Bin.shl{}, 1, U32.and(Gr.U(l), 31)), a => Some{U32.sub(a, 1)})

def Before(+t: Bool, +m: Maybe<&2, U32>, +xs: Xs()) -> Maybe<&2, U32>:
  Choice(t, Under(C.Col(0n, xs), m), Sum(Some{Me.Ones(C.Col(0n, xs))}, Under(C.Col(0n, Fs.High(xs)), m)))

def before.is(+l: Nat, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs()) -> {L.Ev(G.Bits.before(G.V(G.FL()), G.V(G.FH())), Gr.U(l), Known(l, xs), vs, bs) == Before(U32.is_lt(Gr.U(l), 32), Mask.of(l), xs) : Maybe<&2, U32>}:
  {==}

def Offers(+t: Bool, +m: Maybe<&2, U32>, +xs: Xs()) -> Maybe<&2, U32>:
  +hs = Fs.High(xs)
  Choice(t, Offs(m, C.Col(2n, xs), C.Col(3n, xs), C.Col(4n, xs)), Sum(Offs(Some{4294967295}, C.Col(2n, xs), C.Col(3n, xs), C.Col(4n, xs)), Offs(m, C.Col(2n, hs), C.Col(3n, hs), C.Col(4n, hs))))

def offers.is(+l: Nat, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs()) -> {L.Ev(G.Offers.before(), Gr.U(l), Known(l, xs), vs, bs) == Offers(U32.is_lt(Gr.U(l), 32), Mask.of(l), xs) : Maybe<&2, U32>}:
  {==}

def mask.low(+i: Nat, +h: Li.Le(1n+i, 32n)) -> {Mask.of(i) == Some{C.Mask(i)} : Maybe<&2, U32>}:
  low.is(i, Gr.U(i), K.p2.fst({W.Bits(Gr.U(i)) == i : Nat}, {W.Bits(Gr.U(Nat.add(32n, i))) == i : Nat}, amount(i, h)), h)

def mask.high(+i: Nat, +h: Li.Le(1n+i, 32n)) -> {Mask.of(Nat.add(32n, i)) == Some{C.Mask(i)} : Maybe<&2, U32>}:
  low.is(i, Gr.U(Nat.add(32n, i)), K.p2.snd({W.Bits(Gr.U(i)) == i : Nat}, {W.Bits(Gr.U(Nat.add(32n, i))) == i : Nat}, amount(i, h)), h)

def le.up(+i: Nat, h: Li.Le(1n+i, 32n)) -> Li.Le(i, Nu.n32()):
  K.le.trans(i, 1n+i, 32n, K.le.succ(i, i, K.le.refl(i)), h)

def before.low(+i: Nat, +xs: Xs(), +h: Li.Le(1n+i, 32n)) -> {Before(U32.is_lt(Gr.U(i), 32), Mask.of(i), xs) == Some{Gr.U(A.Frees(A.First(i, xs)))} : Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_lt(Gr.U(i), 32), True{}, lt.low(i, h)) : {Before(_, Mask.of(i), xs) == Some{Gr.U(A.Frees(A.First(i, xs)))} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Mask.of(i), Some{C.Mask(i)}, mask.low(i, h)) : {Before(True{}, _, xs) == Some{Gr.U(A.Frees(A.First(i, xs)))} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, Me.Ones(U32.and(C.Col(0n, xs), C.Mask(i))), Gr.U(A.Frees(A.First(i, xs))), C.frees(i, xs, le.up(i, h)))

def before.high(+i: Nat, +xs: Xs(), +h: Li.Le(1n+i, 32n)) -> {Before(U32.is_lt(Gr.U(Nat.add(32n, i)), 32), Mask.of(Nat.add(32n, i)), xs) == Some{Gr.U(A.Frees(A.First(Nat.add(32n, i), xs)))} : Maybe<&2, U32>}:
  +hs = Fs.High(xs)
  +end = Gr.U(A.Frees(A.First(Nat.add(32n, i), xs)))
  %Equal.sym(Bool, U32.is_lt(Gr.U(Nat.add(32n, i)), 32), False{}, lt.high(i, h)) : {Before(_, Mask.of(Nat.add(32n, i)), xs) == Some{end} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Mask.of(Nat.add(32n, i)), Some{C.Mask(i)}, mask.high(i, h)) : {Before(False{}, _, xs) == Some{end} : Maybe<&2, U32>}
  %Equal.sym(U32, Me.Ones(C.Col(0n, xs)), Gr.U(A.Frees(A.First(32n, xs))), ones.whole(xs)) : {Some{U32.add(_, Me.Ones(U32.and(C.Col(0n, hs), C.Mask(i))))} == Some{end} : Maybe<&2, U32>}
  %Equal.sym(U32, Me.Ones(U32.and(C.Col(0n, hs), C.Mask(i))), Gr.U(A.Frees(A.First(i, hs))), C.frees(i, hs, le.up(i, h))) : {Some{U32.add(Gr.U(A.Frees(A.First(32n, xs))), _)} == Some{end} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.add(Gr.U(A.Frees(A.First(32n, xs))), Gr.U(A.Frees(A.First(i, hs)))), end, frees.sum(i, xs))

def offers.low(+i: Nat, +xs: Xs(), +h: Li.Le(1n+i, 32n)) -> {Offers(U32.is_lt(Gr.U(i), 32), Mask.of(i), xs) == Some{Gr.U(A.Opens(A.First(i, xs)))} : Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_lt(Gr.U(i), 32), True{}, lt.low(i, h)) : {Offers(_, Mask.of(i), xs) == Some{Gr.U(A.Opens(A.First(i, xs)))} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Mask.of(i), Some{C.Mask(i)}, mask.low(i, h)) : {Offers(True{}, _, xs) == Some{Gr.U(A.Opens(A.First(i, xs)))} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, C.Offs(C.Mask(i), C.Col(2n, xs), C.Col(3n, xs), C.Col(4n, xs)), Gr.U(A.Opens(A.First(i, xs))), C.offs(i, xs, le.up(i, h)))

def offers.high(+i: Nat, +xs: Xs(), +h: Li.Le(1n+i, 32n)) -> {Offers(U32.is_lt(Gr.U(Nat.add(32n, i)), 32), Mask.of(Nat.add(32n, i)), xs) == Some{Gr.U(A.Opens(A.First(Nat.add(32n, i), xs)))} : Maybe<&2, U32>}:
  +hs = Fs.High(xs)
  +end = Gr.U(A.Opens(A.First(Nat.add(32n, i), xs)))
  +y = C.Offs(C.Mask(i), C.Col(2n, hs), C.Col(3n, hs), C.Col(4n, hs))
  %Equal.sym(Bool, U32.is_lt(Gr.U(Nat.add(32n, i)), 32), False{}, lt.high(i, h)) : {Offers(_, Mask.of(Nat.add(32n, i)), xs) == Some{end} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Mask.of(Nat.add(32n, i)), Some{C.Mask(i)}, mask.high(i, h)) : {Offers(False{}, _, xs) == Some{end} : Maybe<&2, U32>}
  %Equal.sym(U32, C.Offs(C.Mask(32n), C.Col(2n, xs), C.Col(3n, xs), C.Col(4n, xs)), Gr.U(A.Opens(A.First(32n, xs))), C.offs(32n, xs, {==})) : {Some{U32.add(_, y)} == Some{end} : Maybe<&2, U32>}
  %Equal.sym(U32, y, Gr.U(A.Opens(A.First(i, hs))), C.offs(i, hs, le.up(i, h))) : {Some{U32.add(Gr.U(A.Opens(A.First(32n, xs))), _)} == Some{end} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.add(Gr.U(A.Opens(A.First(32n, xs))), Gr.U(A.Opens(A.First(i, hs)))), end, opens.sum(i, xs))

# All of them
# -----------

def opens.all(+l: Nat, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +g: Li.Le(List.length(&2, U32, xs), 64n)) -> Is(G.Offers.all(), l, vs, bs, xs, Gr.U(A.Opens(xs))):
  +hs = Fs.High(xs)
  +y = C.Offs(C.Mask(32n), C.Col(2n, hs), C.Col(3n, hs), C.Col(4n, hs))
  %all.lanes(xs, g) : {Some{U32.add(C.Offs(C.Mask(32n), C.Col(2n, xs), C.Col(3n, xs), C.Col(4n, xs)), y)} == Some{Gr.U(A.Opens(_))} : Maybe<&2, U32>}
  %Equal.sym(U32, C.Offs(C.Mask(32n), C.Col(2n, xs), C.Col(3n, xs), C.Col(4n, xs)), Gr.U(A.Opens(A.First(32n, xs))), C.offs(32n, xs, {==})) : {Some{U32.add(_, y)} == Some{Gr.U(A.Opens(A.First(Nat.add(32n, 32n), xs)))} : Maybe<&2, U32>}
  %Equal.sym(U32, y, Gr.U(A.Opens(A.First(32n, hs))), C.offs(32n, hs, {==})) : {Some{U32.add(Gr.U(A.Opens(A.First(32n, xs))), _)} == Some{Gr.U(A.Opens(A.First(Nat.add(32n, 32n), xs)))} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.add(Gr.U(A.Opens(A.First(32n, xs))), Gr.U(A.Opens(A.First(32n, hs)))), Gr.U(A.Opens(A.First(Nat.add(32n, 32n), xs))), opens.sum(32n, xs))

def frees.all(+l: Nat, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +g: Li.Le(List.length(&2, U32, xs), 64n)) -> Is(G.Bits.count(G.V(G.FL()), G.V(G.FH())), l, vs, bs, xs, Gr.U(A.Frees(xs))):
  +hs = Fs.High(xs)
  %all.lanes(xs, g) : {Some{U32.add(Me.Ones(C.Col(0n, xs)), Me.Ones(C.Col(0n, hs)))} == Some{Gr.U(A.Frees(_))} : Maybe<&2, U32>}
  %Equal.sym(U32, Me.Ones(C.Col(0n, xs)), Gr.U(A.Frees(A.First(32n, xs))), ones.whole(xs)) : {Some{U32.add(_, Me.Ones(C.Col(0n, hs)))} == Some{Gr.U(A.Frees(A.First(Nat.add(32n, 32n), xs)))} : Maybe<&2, U32>}
  %Equal.sym(U32, Me.Ones(C.Col(0n, hs)), Gr.U(A.Frees(A.First(32n, hs))), ones.whole(hs)) : {Some{U32.add(Gr.U(A.Frees(A.First(32n, xs))), _)} == Some{Gr.U(A.Frees(A.First(Nat.add(32n, 32n), xs)))} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.add(Gr.U(A.Frees(A.First(32n, xs))), Gr.U(A.Frees(A.First(32n, hs)))), Gr.U(A.Frees(A.First(Nat.add(32n, 32n), xs))), frees.sum(32n, xs))

# For each lane
# -------------

def Halves(+l: Nat) -> Type:
  Either<Li.Le(1n+l, 32n), Sigma<Nat, i => Li.Le(1n+i, 32n) & {Nat.add(32n, i) == l : Nat}>>

def halves.if(b: Bool, +l: Nat, +e: {Nat.is_lt(l, 32n) == b : Bool}, h: Li.Le(1n+l, 64n)) -> Halves(l):
  match b:
    case True{}:
      Inl{K.lt.le(l, 32n, e)}
    case False{}:
      +i = Nat.sub(l, 32n)
      +s = K.le.sub(32n, l, K.lt.not(l, 32n, e))
      Inr{(i, (Li.lin([i], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{33n}, Li.Ex.v{0n}}, Li.Ex.k{64n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{32n}, {==}, ((%Equal.sym(Nat, Nat.add(32n, i), l, s) : Li.Le(1n+_, 64n); h), {==})), s))}

def halves(+l: Nat, h: Li.Le(1n+l, 64n)) -> Halves(l):
  halves.if(Nat.is_lt(l, 32n), l, {==}, h)

def Answers(+l: Nat, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs()) -> Type:
  Is(Mine.exp(), l, vs, bs, xs, Me.Bit(A.Free(Gr.Nth(l, xs)))) & Is(G.Bits.before(G.V(G.FL()), G.V(G.FH())), l, vs, bs, xs, Gr.U(A.Frees(A.First(l, xs)))) & Is(G.Offers.before(), l, vs, bs, xs, Gr.U(A.Opens(A.First(l, xs))))

def answers.high(+l: Nat, +i: Nat, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +g: Li.Le(List.length(&2, U32, xs), 64n), +h: Li.Le(1n+i, 32n), e: {Nat.add(32n, i) == l : Nat}) -> Answers(l, vs, bs, xs):
  %e : Answers(_, vs, bs, xs)
  (mine.high(i, vs, bs, xs, h, g), (Equal.trans(Maybe<&2, U32>, L.Ev(G.Bits.before(G.V(G.FL()), G.V(G.FH())), Gr.U(Nat.add(32n, i)), Known(Nat.add(32n, i), xs), vs, bs), Before(U32.is_lt(Gr.U(Nat.add(32n, i)), 32), Mask.of(Nat.add(32n, i)), xs), Some{Gr.U(A.Frees(A.First(Nat.add(32n, i), xs)))}, before.is(Nat.add(32n, i), vs, bs, xs), before.high(i, xs, h)),
    Equal.trans(Maybe<&2, U32>, L.Ev(G.Offers.before(), Gr.U(Nat.add(32n, i)), Known(Nat.add(32n, i), xs), vs, bs), Offers(U32.is_lt(Gr.U(Nat.add(32n, i)), 32), Mask.of(Nat.add(32n, i)), xs), Some{Gr.U(A.Opens(A.First(Nat.add(32n, i), xs)))}, offers.is(Nat.add(32n, i), vs, bs, xs), offers.high(i, xs, h))))

def answers.of(+l: Nat, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +g: Li.Le(List.length(&2, U32, xs), 64n), c: Halves(l)) -> Answers(l, vs, bs, xs):
  match c:
    case Inl{+h}:
      (mine.low(l, vs, bs, xs, h), (Equal.trans(Maybe<&2, U32>, L.Ev(G.Bits.before(G.V(G.FL()), G.V(G.FH())), Gr.U(l), Known(l, xs), vs, bs), Before(U32.is_lt(Gr.U(l), 32), Mask.of(l), xs), Some{Gr.U(A.Frees(A.First(l, xs)))}, before.is(l, vs, bs, xs), before.low(l, xs, h)),
        Equal.trans(Maybe<&2, U32>, L.Ev(G.Offers.before(), Gr.U(l), Known(l, xs), vs, bs), Offers(U32.is_lt(Gr.U(l), 32), Mask.of(l), xs), Some{Gr.U(A.Opens(A.First(l, xs)))}, offers.is(l, vs, bs, xs), offers.low(l, xs, h))))
    case Inr{(+i, (+h, e))}:
      answers.high(l, i, vs, bs, xs, g, h, e)

def answers(+l: Nat, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +g: Li.Le(List.length(&2, U32, xs), 64n), h: Li.Le(1n+l, 64n)) -> Answers(l, vs, bs, xs):
  answers.of(l, vs, bs, xs, g, halves(l, h))

# The statement
# -------------

def me(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, k: Bt.Knows(vs, bs, two, l, b, e)) -> Bt.Vars.has(vs, G.Me(), Gr.U(l)):
  match k:
    case (_, (m, _)):
      m

# an expression has its value in the variables as they are
def plain(+e: Sh.Exp, +l: Nat, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +x: U32, +ro: L.Room(vs), +kn: L.Has.all(Known(l, xs), vs), h: Is(e, l, vs, bs, xs, x)) -> {Me.Exp.eval(e, Gr.U(l), vs, bs) == Some{x} : Maybe<&2, U32>}:
  %L.selfs(Known(l, xs), vs, kn) : {Me.Exp.eval(e, Gr.U(l), _, bs) == Some{x} : Maybe<&2, U32>}
  Equal.trans(Maybe<&2, U32>, Me.Exp.eval(e, Gr.U(l), L.Puts(Known(l, xs), vs), bs), L.Ev(e, Gr.U(l), Known(l, xs), vs, bs), Some{x}, L.ev(e, Gr.U(l), Known(l, xs), vs, bs, ro, {==}), h)

def asks.of(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +xs: Xs(), +g: Li.Le(List.length(&2, U32, xs), 64n), +ro: L.Room(vs), +kn: L.Has.all(Known(l, xs), vs), a: Answers(l, vs, bs, xs)) ->
    {Me.Exp.eval(Mine.exp(), Gr.U(l), vs, bs) == Some{Me.Bit(A.Free(Gr.Nth(l, xs)))} : Maybe<&2, U32>} & {Me.Exp.eval(G.Bits.before(G.V(G.FL()), G.V(G.FH())), Gr.U(l), vs, bs) == Some{Gr.U(A.Frees(A.First(l, xs)))} : Maybe<&2, U32>} &
      {Me.Exp.eval(G.Offers.all(), Gr.U(l), vs, bs) == Some{Gr.U(A.Opens(xs))} : Maybe<&2, U32>}:
  match a:
    case (m, (b, _)):
      (plain(Mine.exp(), l, vs, bs, xs, Me.Bit(A.Free(Gr.Nth(l, xs))), ro, kn, m), (plain(G.Bits.before(G.V(G.FL()), G.V(G.FH())), l, vs, bs, xs, Gr.U(A.Frees(A.First(l, xs))), ro, kn, b),
        plain(G.Offers.all(), l, vs, bs, xs, Gr.U(A.Opens(xs)), ro, kn, opens.all(l, vs, bs, xs, g))))

def asks() -> Bt.Asks():
  +vs => +bs => +two => +l => +b => +e => +xs => +g => h => +k => bo =>
    asks.of(vs, bs, l, xs, g, Fs.room(vs, bs, two, l, b, e, k), known(vs, l, xs, bo, me(vs, bs, two, l, b, e, k)), answers(l, vs, bs, xs, g, K.lt.le(l, 64n, h)))
