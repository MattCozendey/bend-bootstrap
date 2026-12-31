import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/value.bend as Vl
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./operand.bend as O
import ./assign.bend as A
import ./board_text.bend as Bt
import ./columns.bend as C
import ./search.bend as S
import ./words_board.bend as Wb

# The words of bits grow by the bits of more lanes
# ================================================

def Xs() -> Data:
  List<&2, U32>

def bit.none(+k: Nat) -> {A.Bit(k, 0) == False{} : Bool}:
  C.bit.zero(Nu.n32(), k)

# Shifts to the left
# ------------------

def late.con(a: Nat, +ys: Xs()) -> {C.Late(a, Con{0, ys}) == Con{0, C.Late(a, ys)} : Xs()}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Xs(), Xs(), r => Con{0, r}, C.Late(p, Con{0, ys}), Con{0, C.Late(p, ys)}, late.con(p, ys))

def shl.col(a: Nat, +k: Nat, +ys: Xs()) -> {Sd.Word.shl_by(Nu.n32(), a, Bt.Column(Nu.n32(), k, ys)) == Bt.Column(Nu.n32(), k, C.Late(a, ys)) : Word(Nu.n32())}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      +w = Bt.Column(Nu.n32(), k, ys)
      %Equal.sym(Word(Nu.n32()), Word.shl(Nu.n32(), w), Bt.Column(Nu.n32(), k, Con{0, ys}), Equal.trans(Word(Nu.n32()), Word.shl(Nu.n32(), w), Word.shl.put(Nu.n32(), False{}, w), Bt.Column(Nu.n32(), k, Con{0, ys}),
        No.shl.put(Nu.n32(), w), C.shl.put(Nu.n32(), False{}, k, ys, 0, bit.none(k)))) : {Sd.Word.shl_by(Nu.n32(), p, _) == Bt.Column(Nu.n32(), k, C.Late(1n+p, ys)) : Word(Nu.n32())}
      %late.con(p, ys) : {Sd.Word.shl_by(Nu.n32(), p, Bt.Column(Nu.n32(), k, Con{0, ys})) == Bt.Column(Nu.n32(), k, _) : Word(Nu.n32())}
      shl.col(p, k, Con{0, ys})

def left.col(+a: Nat, +k: Nat, +ys: Xs()) -> {O.Left(C.Col(k, ys), a) == C.Col(k, C.Late(a, ys)) : U32}:
  Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Sd.Word.shl_by(Nu.n32(), a, Bt.Column(Nu.n32(), k, ys)), Bt.Column(Nu.n32(), k, C.Late(a, ys)), shl.col(a, k, ys))

# Two parts are one
# -----------------

def nil.or(n: Nat, +k: Nat, w: Word(n)) -> {Word.or(n, Bt.Column(n, k, Nil{}), w) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+b, +t}:
      Wd.con.eq(p, b, Word.or(p, Bt.Column(p, k, Nil{}), t), t, nil.or(p, k, t))

def nil.late(n: Nat, a: Nat, +k: Nat) -> {Word.or(n, Bt.Column(n, k, Nil{}), Bt.Column(n, k, C.Late(a, Nil{}))) == Bt.Column(n, k, Nil{}) : Word(n)}:
  match n a:
    case 0n _:
      {==}
    case 1n+(+p) 0n:
      nil.or(1n+p, k, Bt.Column(1n+p, k, Nil{}))
    case 1n+(+p) 1n+(+a):
      +w = Word.or(p, Bt.Column(p, k, Nil{}), Bt.Column(p, k, C.Late(a, Nil{})))
      %Equal.sym(Bool, A.Bit(k, 0), False{}, bit.none(k)) : {WCon{_, w} == WCon{False{}, Bt.Column(p, k, Nil{})} : Word(1n+p)}
      Wd.con.eq(p, False{}, w, Bt.Column(p, k, Nil{}), nil.late(p, a, k))

def join.word(n: Nat, a: Nat, +b: Nat, +k: Nat, xs: Xs()) -> {Word.or(n, Bt.Column(n, k, A.First(a, xs)), Bt.Column(n, k, C.Late(a, A.First(b, Bt.After(a, xs))))) == Bt.Column(n, k, A.First(Nat.add(a, b), xs)) : Word(n)}:
  match n a xs:
    case 0n _ _:
      {==}
    case 1n+(+p) 0n +xs:
      nil.or(1n+p, k, Bt.Column(1n+p, k, A.First(b, xs)))
    case 1n+(+p) 1n+(+a) Nil{}:
      +w = Word.or(p, Bt.Column(p, k, Nil{}), Bt.Column(p, k, C.Late(a, A.First(b, Nil{}))))
      %Equal.sym(Bool, A.Bit(k, 0), False{}, bit.none(k)) : {WCon{_, w} == WCon{False{}, Bt.Column(p, k, Nil{})} : Word(1n+p)}
      Wd.con.eq(p, False{}, w, Bt.Column(p, k, Nil{}),
        (%Equal.sym(Xs(), A.First(b, Nil{}), Nil{}, A.first.nil(b)) : {Word.or(p, Bt.Column(p, k, Nil{}), Bt.Column(p, k, C.Late(a, _))) == Bt.Column(p, k, Nil{}) : Word(p)}; nil.late(p, a, k)))
    case 1n+(+p) 1n+(+a) Con{+x, +rest}:
      +w = Word.or(p, Bt.Column(p, k, A.First(a, rest)), Bt.Column(p, k, C.Late(a, A.First(b, Bt.After(a, rest)))))
      %Equal.sym(Bool, A.Bit(k, 0), False{}, bit.none(k)) : {WCon{Bool.or(A.Bit(k, x), _), w} == WCon{A.Bit(k, x), Bt.Column(p, k, A.First(Nat.add(a, b), rest))} : Word(1n+p)}
      %Equal.sym(Bool, Bool.or(A.Bit(k, x), False{}), A.Bit(k, x), K.or.f(A.Bit(k, x))) : {WCon{_, w} == WCon{A.Bit(k, x), Bt.Column(p, k, A.First(Nat.add(a, b), rest))} : Word(1n+p)}
      Wd.con.eq(p, A.Bit(k, x), w, Bt.Column(p, k, A.First(Nat.add(a, b), rest)), join.word(p, a, b, k, rest))

# the bits of b lanes behind those of a lanes
def join(+a: Nat, +b: Nat, +k: Nat, +xs: Xs()) -> {U32.or(C.Col(k, A.First(a, xs)), O.Left(C.Col(k, A.First(b, Bt.After(a, xs))), a)) == C.Col(k, A.First(Nat.add(a, b), xs)) : U32}:
  %Equal.sym(U32, O.Left(C.Col(k, A.First(b, Bt.After(a, xs))), a), C.Col(k, C.Late(a, A.First(b, Bt.After(a, xs)))), left.col(a, k, A.First(b, Bt.After(a, xs)))) : {U32.or(C.Col(k, A.First(a, xs)), _) == C.Col(k, A.First(Nat.add(a, b), xs)) : U32}
  Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.or(Nu.n32(), Bt.Column(Nu.n32(), k, A.First(a, xs)), Bt.Column(Nu.n32(), k, C.Late(a, A.First(b, Bt.After(a, xs))))), Bt.Column(Nu.n32(), k, A.First(Nat.add(a, b), xs)), join.word(Nu.n32(), a, b, k, xs))

# One lane more
# -------------

def one.col.nil(n: Nat, +k: Nat) -> {Bt.Column(n, k, Nil{}) == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Wd.con.eq(p, False{}, Bt.Column(p, k, Nil{}), Word.zero(p), one.col.nil(p, k))

def one.col(+k: Nat, ys: Xs()) -> {C.Col(k, A.First(1n, ys)) == Me.Bit(A.Bit(k, Gr.Nth(0n, ys))) : U32}:
  match ys:
    case Nil{}:
      %Equal.sym(Bool, A.Bit(k, 0), False{}, bit.none(k)) : {C.Col(k, Nil{}) == Me.Bit(_) : U32}
      Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Bt.Column(Nu.n32(), k, Nil{}), Word.zero(Nu.n32()), one.col.nil(Nu.n32(), k))
    case Con{+x, +rest}:
      %Wb.one.alone(A.Bit(k, x)) : {C.Col(k, Con{x, Nil{}}) == _ : U32}
      Equal.cong(Word(Nu.n31()), U32, w => U32{WCon{A.Bit(k, x), w}}, Bt.Column(Nu.n31(), k, Nil{}), Word.zero(Nu.n31()), one.col.nil(Nu.n31(), k))

# the bit of the lane i goes to its place
def snoc(+i: Nat, +k: Nat, +zs: Xs()) -> {U32.or(C.Col(k, A.First(i, zs)), O.Left(Me.Bit(A.Bit(k, Gr.Nth(i, zs))), i)) == C.Col(k, A.First(1n+i, zs)) : U32}:
  %K.add.comm(i, 1n) : {U32.or(C.Col(k, A.First(i, zs)), O.Left(Me.Bit(A.Bit(k, Gr.Nth(i, zs))), i)) == C.Col(k, A.First(_, zs)) : U32}
  %K.add.zero(i) : {U32.or(C.Col(k, A.First(i, zs)), O.Left(Me.Bit(A.Bit(k, Gr.Nth(_, zs))), i)) == C.Col(k, A.First(Nat.add(i, 1n), zs)) : U32}
  %S.nth.after(i, 0n, zs) : {U32.or(C.Col(k, A.First(i, zs)), O.Left(Me.Bit(A.Bit(k, _)), i)) == C.Col(k, A.First(Nat.add(i, 1n), zs)) : U32}
  %one.col(k, Bt.After(i, zs)) : {U32.or(C.Col(k, A.First(i, zs)), O.Left(_, i)) == C.Col(k, A.First(Nat.add(i, 1n), zs)) : U32}
  join(i, 1n, k, zs)

def left.none(i: Nat) -> {O.Left(0, i) == 0 : U32}:
  match i:
    case 0n:
      {==}
    case 1n+(+p):
      left.none(p)

# a lane that does not count changes no bit
def snoc.none(+i: Nat, +k: Nat, +zs: Xs(), +h: {Gr.Nth(i, zs) == 0 : U32}) -> {C.Col(k, A.First(i, zs)) == C.Col(k, A.First(1n+i, zs)) : U32}:
  %snoc(i, k, zs) : {C.Col(k, A.First(i, zs)) == _ : U32}
  %Equal.sym(U32, Gr.Nth(i, zs), 0, h) : {C.Col(k, A.First(i, zs)) == U32.or(C.Col(k, A.First(i, zs)), O.Left(Me.Bit(A.Bit(k, _)), i)) : U32}
  %Equal.sym(Bool, A.Bit(k, 0), False{}, bit.none(k)) : {C.Col(k, A.First(i, zs)) == U32.or(C.Col(k, A.First(i, zs)), O.Left(Me.Bit(_), i)) : U32}
  %Equal.sym(U32, O.Left(0, i), 0, left.none(i)) : {C.Col(k, A.First(i, zs)) == U32.or(C.Col(k, A.First(i, zs)), _) : U32}
  Equal.sym(U32, U32.or(C.Col(k, A.First(i, zs)), 0), C.Col(k, A.First(i, zs)), H.u32.or.zero(C.Col(k, A.First(i, zs))))

# The sums
# --------

def pages.snoc(n: Nat, xs: Xs(), +t: U32) -> {U32.add(Bt.Pages(A.First(n, xs), t), U32.and(U32.shrn(Gr.Nth(n, xs), 5n), 2047)) == Bt.Pages(A.First(1n+n, xs), t) : U32}:
  match n xs:
    case 0n Nil{}:
      H.u32.add.zero(t)
    case 1n+(+n) Nil{}:
      H.u32.add.zero(t)
    case 0n Con{+x, +rest}:
      {==}
    case 1n+(+n) Con{+x, +rest}:
      pages.snoc(n, rest, U32.add(t, U32.and(U32.shrn(x, 5n), 2047)))

def full.snoc(n: Nat, xs: Xs(), +t: U32) -> {U32.or(Bt.Full(A.First(n, xs), t), U32.and(U32.shrn(Gr.Nth(n, xs), 1n), 1)) == Bt.Full(A.First(1n+n, xs), t) : U32}:
  match n xs:
    case 0n Nil{}:
      H.u32.or.zero(t)
    case 1n+(+n) Nil{}:
      H.u32.or.zero(t)
    case 0n Con{+x, +rest}:
      {==}
    case 1n+(+n) Con{+x, +rest}:
      full.snoc(n, rest, U32.or(t, U32.and(U32.shrn(x, 1n), 1)))

def pages.none(+n: Nat, +xs: Xs(), +t: U32, +h: {Gr.Nth(n, xs) == 0 : U32}) -> {Bt.Pages(A.First(n, xs), t) == Bt.Pages(A.First(1n+n, xs), t) : U32}:
  %pages.snoc(n, xs, t) : {Bt.Pages(A.First(n, xs), t) == _ : U32}
  %Equal.sym(U32, Gr.Nth(n, xs), 0, h) : {Bt.Pages(A.First(n, xs), t) == U32.add(Bt.Pages(A.First(n, xs), t), U32.and(U32.shrn(_, 5n), 2047)) : U32}
  Equal.sym(U32, U32.add(Bt.Pages(A.First(n, xs), t), 0), Bt.Pages(A.First(n, xs), t), H.u32.add.zero(Bt.Pages(A.First(n, xs), t)))

def full.none(+n: Nat, +xs: Xs(), +t: U32, +h: {Gr.Nth(n, xs) == 0 : U32}) -> {Bt.Full(A.First(n, xs), t) == Bt.Full(A.First(1n+n, xs), t) : U32}:
  %full.snoc(n, xs, t) : {Bt.Full(A.First(n, xs), t) == _ : U32}
  %Equal.sym(U32, Gr.Nth(n, xs), 0, h) : {Bt.Full(A.First(n, xs), t) == U32.or(Bt.Full(A.First(n, xs), t), U32.and(U32.shrn(_, 1n), 1)) : U32}
  Equal.sym(U32, U32.or(Bt.Full(A.First(n, xs), t), 0), Bt.Full(A.First(n, xs), t), H.u32.or.zero(Bt.Full(A.First(n, xs), t)))

def nth.out(n: Nat, xs: Xs(), h: Li.Le(List.length(&2, U32, xs), n)) -> {Gr.Nth(n, xs) == 0 : U32}:
  match n xs:
    case +n Nil{}:
      A.nth.nil(n)
    case 0n Con{+x, +rest}:
      K.ff({Gr.Nth(0n, Con{x, rest}) == 0 : U32}, h)
    case 1n+(+n) Con{+x, +rest}:
      nth.out(n, rest, h)

# The two halves
# --------------

# the lanes from 32 on, of the first 32 + a
def high(m: Nat, +a: Nat, xs: Xs()) -> {Bt.After(m, A.First(Nat.add(m, a), xs)) == A.First(a, Bt.After(m, xs)) : Xs()}:
  match m xs:
    case 0n +xs:
      {==}
    case 1n+(+m) Nil{}:
      Equal.sym(Xs(), A.First(a, Nil{}), Nil{}, A.first.nil(a))
    case 1n+(+m) Con{+x, +rest}:
      high(m, a, rest)

def high.none(m: Nat, xs: Xs(), h: Li.Le(List.length(&2, U32, xs), m)) -> {Bt.After(m, xs) == Nil{} : Xs()}:
  match m xs:
    case +m Nil{}:
      C.after.nil(m)
    case 0n Con{+x, +rest}:
      K.ff({Con{x, rest} == Nil{} : Xs()}, h)
    case 1n+(+m) Con{+x, +rest}:
      high.none(m, rest, h)

# from 32 lanes on the lower word does not change
def low.same(+a: Nat, +k: Nat, +xs: Xs()) -> {C.Col(k, A.First(Nat.add(32n, a), xs)) == C.Col(k, xs) : U32}:
  +ys = A.First(Nat.add(32n, a), xs)
  Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Bt.Column(Nu.n32(), k, ys), Bt.Column(Nu.n32(), k, xs),
    Equal.trans(Word(Nu.n32()), Bt.Column(Nu.n32(), k, ys), Bt.Column(Nu.n32(), k, A.First(32n, ys)), Bt.Column(Nu.n32(), k, xs), Equal.sym(Word(Nu.n32()), Bt.Column(Nu.n32(), k, A.First(32n, ys)), Bt.Column(Nu.n32(), k, ys), S.column.first(Nu.n32(), k, ys)),
      (%Equal.sym(Xs(), A.First(32n, ys), A.First(32n, xs), S.first.first(32n, Nat.add(32n, a), xs, K.le.add(32n, a))) : {Bt.Column(Nu.n32(), k, _) == Bt.Column(Nu.n32(), k, xs) : Word(Nu.n32())}; S.column.first(Nu.n32(), k, xs))))

# A shift by a number below 32
# ----------------------------

def shl.if(b: Bool, +k: Nat, +x: U32, e: {b == True{} : Bool}) -> {Me.Of(Vl.Int.shift.if(Nu.n32(), b, Sx.Opc.ShiftLeftLogical{}, Me.Word.of(x), k)) == Some{O.Left(x, k)} : Maybe<&2, U32>}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff({None{} == Some{O.Left(x, k)} : Maybe<&2, U32>}, e)

def shl.by(+m: Nat, +x: U32, +h: Li.Le(m, 16n)) -> {Me.Bin.eval(Sh.Bin.shl{}, x, Gr.U(m)) == Some{O.Left(x, m)} : Maybe<&2, U32>}:
  +l = K.le.trans(1n+m, 17n, 448n, h, {==})
  %Equal.sym(Nat, U32.to_nat(Gr.U(m)), m, Dou.u32.number(m, S.small.fits(m, K.le.trans(m, 1n+m, 448n, K.le.succ(m, m, K.le.refl(m)), l)))) : {Me.Of(Vl.Int.shift(Nu.n32(), Sx.Opc.ShiftLeftLogical{}, Me.Word.of(x), _)) == Some{O.Left(x, m)} : Maybe<&2, U32>}
  shl.if(Nat.is_lt(m, Nu.n32()), m, x, K.le.lt(m, Nu.n32(), K.le.trans(1n+m, 17n, Nu.n32(), h, {==})))
