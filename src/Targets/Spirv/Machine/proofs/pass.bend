import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./operand.bend as O
import ./words.bend as W
import ./assign.bend as A
import ./board_text.bend as Bt
import ./columns.bend as C
import ./search.bend as S
import ./lets.bend as L
import ./find.bend as F
import ./joins.bend as J
import ./sees.bend as V

# A pass over the board reads 8 lanes
# ===================================

def Xs() -> Data:
  List<&2, U32>

# Eight lanes one after the other
# -------------------------------

def Read(+kp: L.Sets(), +c: Sh.Code, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +ch: Nat, +q: Nat, +vs: Xs(), +bs: Mm.Buffers) -> Type:
  Sigma<Xs(), ws => {Me.Code.run(c, Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>} & V.At(ws, l, two, b, xs, ch, q) & L.Has.all(kp, ws) & Bt.Vars.but(V.See.vars(), vs, ws)>

def read.join(+kp: L.Sets(), +c: Sh.Code, +d: Sh.Code, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +ch: Nat, +q: Nat, +vs: Xs(), +us: Xs(), +bs: Mm.Buffers, +run: {Me.Code.run(c, Gr.U(l), 0, 0, vs, bs) == Some{Me.St{us, bs}} : Maybe<&2, Me.St>}, but: Bt.Vars.but(V.See.vars(), vs, us),
    r: Read(kp, d, l, two, b, xs, ch, q, us, bs)) -> Read(kp, G.Seq(c, d), l, two, b, xs, ch, q, vs, bs):
  match r:
    case (+ws, (go, (at, (hk, more)))):
      (ws, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Seq(c, d), Gr.U(l), 0, 0, vs, bs), Me.Code.run(d, Gr.U(l), 0, 0, us, bs), Some{Me.St{ws, bs}}, L.seq(c, d, Gr.U(l), vs, bs, us, bs, run), go), (at, (hk, L.but.trans(V.See.vars(), vs, us, ws, but, more)))))

def read.then(+kp: L.Sets(), +c: Sh.Code, +d: Sh.Code, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +ch: Nat, +i: Nat, +q: Nat, +vs: Xs(), +bs: Mm.Buffers, s: V.Seen(kp, c, l, two, b, xs, ch, i, vs, bs),
    next: @+us: Xs() -> V.At(us, l, two, b, xs, ch, 1n+i) -> L.Has.all(kp, us) -> Read(kp, d, l, two, b, xs, ch, q, us, bs)) -> Read(kp, G.Seq(c, d), l, two, b, xs, ch, q, vs, bs):
  match s:
    case (+us, (run, (at, (hk, but)))):
      read.join(kp, c, d, l, two, b, xs, ch, q, vs, us, bs, run, but, next(us)(at)(hk))

# the reads from the lane i on, m of them
def Reads(m: Nat, +i: Nat) -> Sh.Code:
  match m:
    case 0n:
      Ma.End()
    case 1n+p:
      G.Seq(V.Code(Gr.U(i)), Reads(p, 1n+i))

def reads(m: Nat, +i: Nat, +kp: L.Sets(), +no: L.Sets.not(kp, V.See.vars()), +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +ch: Nat, +vs: Xs(), +bs: Mm.Buffers, +e: U32, +h: Li.Le(Nat.add(m, i), 8n), +hc: Li.Le(ch, 64n), +sx: S.Small(List.length(&2, U32, xs)), +ep: Bt.Slot.is(bs, two, l, 47n, e), +sh: Bt.Shown(xs, 0n, bs, two, b, e),
    a: V.At(vs, l, two, b, xs, ch, i), +hk: L.Has.all(kp, vs)) -> Read(kp, Reads(m, i), l, two, b, xs, ch, Nat.add(m, i), vs, bs):
  match m:
    case 0n:
      (vs, ({==}, (a, (hk, L.but.same(V.See.vars(), vs)))))
    case 1n+(+p):
      +i8 = {K.le.trans(i, Nat.add(1n+p, i), 8n, K.le.right(1n+p, i), h) : Li.Le(i, 8n)}
      +sn = {Li.lin([ch, i], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{64n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.k{448n}, {==}, (hc, (i8, {==}))) : S.Small(Nat.add(ch, i))}
      +e1 = K.add.succ(p, i)
      %e1 : Read(kp, Reads(1n+p, i), l, two, b, xs, ch, _, vs, bs)
      read.then(kp, V.Code(Gr.U(i)), Reads(p, 1n+i), l, two, b, xs, ch, i, Nat.add(p, 1n+i), vs, bs, V.see(kp, no, l, two, b, xs, ch, i, vs, hk, bs, e, K.le.trans(i, 8n, 16n, i8, {==}), sn, sx, ep, sh, a),
        +us => a1 => +h1 => reads(p, 1n+i, kp, no, l, two, b, xs, ch, us, bs, e, (%Equal.sym(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), e1) : Li.Le(_, 8n); h), hc, sx, ep, sh, a1, h1))

# The bits go to their place
# --------------------------

def Half(+ch: Nat) -> Type:
  Either<K.P2(Li.Le(8n+ch, 32n), K.P2({U32.is_lt(Gr.U(ch), 32) == True{} : Bool}, {W.Bits(Gr.U(ch)) == ch : Nat})),
    Sigma<Nat, a => {ch == Nat.add(32n, a) : Nat} & Li.Le(8n+a, 32n) & {U32.is_lt(Gr.U(ch), 32) == False{} : Bool} & {W.Bits(Gr.U(ch)) == a : Nat}>>

# the first lane of the pass s
def Start(s: Nat) -> Nat:
  No.times2(3n, s)

def half(s: Nat, h: Li.Le(1n+s, 8n)) -> Half(Start(s)):
  match s:
    case 0n:
      Inl{({==}, ({==}, {==}))}
    case 1n:
      Inl{({==}, ({==}, {==}))}
    case 2n:
      Inl{({==}, ({==}, {==}))}
    case 3n:
      Inl{({==}, ({==}, {==}))}
    case 4n:
      Inr{(0n, ({==}, ({==}, ({==}, {==}))))}
    case 5n:
      Inr{(8n, ({==}, ({==}, ({==}, {==}))))}
    case 6n:
      Inr{(16n, ({==}, ({==}, ({==}, {==}))))}
    case 7n:
      Inr{(24n, ({==}, ({==}, ({==}, {==}))))}
    case 8n+(+p):
      K.ff(Half(Start(8n+p)), h)

def Lower(+k: Nat, +xs: Xs(), +n: Nat) -> U32:
  C.Col(k, A.First(n, xs))

def Upper(+k: Nat, +xs: Xs(), +n: Nat) -> U32:
  C.Col(k, Bt.After(32n, A.First(n, xs)))

def Eight(+k: Nat, +xs: Xs(), +ch: Nat) -> U32:
  C.Col(k, A.First(8n, Bt.After(ch, xs)))

def JL(m: Maybe<&2, U32>, +lo: Bool, +v: U32) -> Maybe<&2, U32>:
  Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, m, b => Some{Me.Pick(Me.Bit(lo), b, 0)}), b => Some{U32.or(v, b)})

def JH(m: Maybe<&2, U32>, +lo: Bool, +v: U32) -> Maybe<&2, U32>:
  Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, m, b => Some{Me.Pick(Me.Bit(lo), 0, b)}), b => Some{U32.or(v, b)})

def Shifted(+x: U32, +ch: Nat) -> Maybe<&2, U32>:
  Me.Bin.eval(Sh.Bin.shl{}, x, U32.and(Gr.U(ch), 31))

def shifted(+x: U32, +ch: Nat, +a: Nat, e: {W.Bits(Gr.U(ch)) == a : Nat}) -> {Shifted(x, ch) == Some{O.Left(x, a)} : Maybe<&2, U32>}:
  %e : {Shifted(x, ch) == Some{O.Left(x, _)} : Maybe<&2, U32>}
  W.shl(x, Gr.U(ch))

def Joined(+k: Nat, +xs: Xs(), +ch: Nat) -> Data:
  K.P2({JL(Shifted(Eight(k, xs, ch), ch), U32.is_lt(Gr.U(ch), 32), Lower(k, xs, ch)) == Some{Lower(k, xs, 8n+ch)} : Maybe<&2, U32>},
    {JH(Shifted(Eight(k, xs, ch), ch), U32.is_lt(Gr.U(ch), 32), Upper(k, xs, ch)) == Some{Upper(k, xs, 8n+ch)} : Maybe<&2, U32>})

def same.some(+x: U32, +y: U32, h: {x == y : U32}) -> {Some{x} == Some{y} : Maybe<&2, U32>}:
  Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, x, y, h)

# no lane is in the upper word yet
def upper.none(+k: Nat, +xs: Xs(), +n: Nat, h: Li.Le(n, 32n)) -> {Upper(k, xs, n) == 0 : U32}:
  %Equal.sym(Xs(), Bt.After(32n, A.First(n, xs)), Nil{}, J.high.none(32n, A.First(n, xs), K.le.trans(List.length(&2, U32, A.First(n, xs)), n, 32n, S.first.long(n, xs), h))) : {C.Col(k, _) == 0 : U32}
  Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Bt.Column(Nu.n32(), k, Nil{}), Word.zero(Nu.n32()), J.one.col.nil(Nu.n32(), k))

def joined.low(+k: Nat, +xs: Xs(), +ch: Nat, +h: Li.Le(8n+ch, 32n), +lt: {U32.is_lt(Gr.U(ch), 32) == True{} : Bool}, +bi: {W.Bits(Gr.U(ch)) == ch : Nat}) -> Joined(k, xs, ch):
  +x = Eight(k, xs, ch)
  %Equal.sym(Bool, U32.is_lt(Gr.U(ch), 32), True{}, lt) : K.P2({JL(Shifted(x, ch), _, Lower(k, xs, ch)) == Some{Lower(k, xs, 8n+ch)} : Maybe<&2, U32>}, {JH(Shifted(x, ch), _, Upper(k, xs, ch)) == Some{Upper(k, xs, 8n+ch)} : Maybe<&2, U32>})
  %Equal.sym(Maybe<&2, U32>, Shifted(x, ch), Some{O.Left(x, ch)}, shifted(x, ch, ch, bi)) :
    K.P2({JL(_, True{}, Lower(k, xs, ch)) == Some{Lower(k, xs, 8n+ch)} : Maybe<&2, U32>}, {JH(_, True{}, Upper(k, xs, ch)) == Some{Upper(k, xs, 8n+ch)} : Maybe<&2, U32>})
  (same.some(U32.or(Lower(k, xs, ch), O.Left(x, ch)), Lower(k, xs, 8n+ch), (%K.add.comm(ch, 8n) : {U32.or(Lower(k, xs, ch), O.Left(x, ch)) == Lower(k, xs, _) : U32}; J.join(ch, 8n, k, xs))),
    same.some(U32.or(Upper(k, xs, ch), 0), Upper(k, xs, 8n+ch), Equal.trans(U32, U32.or(Upper(k, xs, ch), 0), Upper(k, xs, ch), Upper(k, xs, 8n+ch), H.u32.or.zero(Upper(k, xs, ch)),
      Equal.trans(U32, Upper(k, xs, ch), 0, Upper(k, xs, 8n+ch), upper.none(k, xs, ch, K.le.trans(ch, 8n+ch, 32n, K.le.right(8n, ch), h)), Equal.sym(U32, Upper(k, xs, 8n+ch), 0, upper.none(k, xs, 8n+ch, h))))))

def joined.high(+k: Nat, +xs: Xs(), +a: Nat, +lt: {U32.is_lt(Gr.U(Nat.add(32n, a)), 32) == False{} : Bool}, +bi: {W.Bits(Gr.U(Nat.add(32n, a))) == a : Nat}) -> Joined(k, xs, Nat.add(32n, a)):
  +ch = Nat.add(32n, a)
  +hs = Bt.After(32n, xs)
  +x = Eight(k, xs, ch)
  %Equal.sym(Bool, U32.is_lt(Gr.U(ch), 32), False{}, lt) : K.P2({JL(Shifted(x, ch), _, Lower(k, xs, ch)) == Some{Lower(k, xs, 8n+ch)} : Maybe<&2, U32>}, {JH(Shifted(x, ch), _, Upper(k, xs, ch)) == Some{Upper(k, xs, 8n+ch)} : Maybe<&2, U32>})
  %Equal.sym(Maybe<&2, U32>, Shifted(x, ch), Some{O.Left(x, a)}, shifted(x, ch, a, bi)) :
    K.P2({JL(_, False{}, Lower(k, xs, ch)) == Some{Lower(k, xs, 8n+ch)} : Maybe<&2, U32>}, {JH(_, False{}, Upper(k, xs, ch)) == Some{Upper(k, xs, 8n+ch)} : Maybe<&2, U32>})
  (same.some(U32.or(Lower(k, xs, ch), 0), Lower(k, xs, 8n+ch), Equal.trans(U32, U32.or(Lower(k, xs, ch), 0), Lower(k, xs, ch), Lower(k, xs, 8n+ch), H.u32.or.zero(Lower(k, xs, ch)),
      Equal.trans(U32, Lower(k, xs, ch), C.Col(k, xs), Lower(k, xs, 8n+ch), J.low.same(a, k, xs), Equal.sym(U32, C.Col(k, A.First(Nat.add(32n, 8n+a), xs)), C.Col(k, xs), J.low.same(8n+a, k, xs))))),
    same.some(U32.or(Upper(k, xs, ch), O.Left(x, a)), Upper(k, xs, 8n+ch),
      (%Equal.sym(Xs(), Bt.After(32n, A.First(Nat.add(32n, 8n+a), xs)), A.First(8n+a, hs), J.high(32n, 8n+a, xs)) : {U32.or(Upper(k, xs, ch), O.Left(x, a)) == C.Col(k, _) : U32};
       %Equal.sym(Xs(), Bt.After(32n, A.First(ch, xs)), A.First(a, hs), J.high(32n, a, xs)) : {U32.or(C.Col(k, _), O.Left(x, a)) == C.Col(k, A.First(8n+a, hs)) : U32};
       %S.after.after(32n, a, xs) : {U32.or(C.Col(k, A.First(a, hs)), O.Left(C.Col(k, A.First(8n, _)), a)) == C.Col(k, A.First(8n+a, hs)) : U32};
       %K.add.comm(a, 8n) : {U32.or(C.Col(k, A.First(a, hs)), O.Left(C.Col(k, A.First(8n, Bt.After(a, hs))), a)) == C.Col(k, A.First(_, hs)) : U32};
       J.join(a, 8n, k, hs))))

def joined.at(+k: Nat, +xs: Xs(), +ch: Nat, +a: Nat, +e: {ch == Nat.add(32n, a) : Nat}, lt: {U32.is_lt(Gr.U(ch), 32) == False{} : Bool}, bi: {W.Bits(Gr.U(ch)) == a : Nat}) -> Joined(k, xs, ch):
  %Equal.sym(Nat, ch, Nat.add(32n, a), e) : Joined(k, xs, _)
  joined.high(k, xs, a, (%e : {U32.is_lt(Gr.U(_), 32) == False{} : Bool}; lt), (%e : {W.Bits(Gr.U(_)) == a : Nat}; bi))

def joined(+k: Nat, +xs: Xs(), +ch: Nat, h: Half(ch)) -> Joined(k, xs, ch):
  match h:
    case Inl{(a, (b, c))}:
      joined.low(k, xs, ch, a, b, c)
    case Inr{(+a, (+e, (_, (b, c))))}:
      joined.at(k, xs, ch, a, e, b, c)
