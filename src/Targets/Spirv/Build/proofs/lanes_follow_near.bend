# The machine of the model and that of the lane are the same for a turn
# =====================================================================
#
# For Turn.law of ./lanes_follow_way.bend. LEMMA same: when the words that a turn reads are the same in both (Opens), ../../Machine/proofs/like_same.bend holds
# in front of the turn. LEMMA goes: so it runs in the lane too, with the same touches, and behind it they are as like as before (Post).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/together_exp.bend as Xt
import ../../Machine/proofs/together_step.bend as St
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/like_flow.bend as Lf
import ../../Machine/proofs/like_turn.bend as Lt
import ../../Machine/proofs/like_bulk.bend as Lb
import ./lanes_lists.bend as Lc
import ./lanes_state.bend as S
import ./lanes_follow.bend as F
import ./lanes_like.bend as L
import ./lanes_follow_open.bend as Fo
import ./lanes_track.bend as Tr

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# a turn that reads the answer of the host
def Touch.answers(t: T.Touch) -> Bool:
  match t:
    case T.Touch{False{}, b, +i}:
      U32.is_eq(b, 0) && (U32.is_eq(4, i) || U32.is_eq(5, i))
    case T.Touch{True{}, _, _}:
      False{}

def Answers(ts: T.Touches()) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case Con{t, rest}:
      Touch.answers(t) || Answers(rest)

def Off(b: Bool) -> Data:
  {b == False{} : Bool}

# the words that may differ are the same, or the turn does not read them
def Opens(+waits: Bool, +m: Mm.Buffers, +y: Mm.Buffers, +ts: T.Touches()) -> Data:
  K.P2(Sa.Alt(Yes(waits), Off(Answers(ts))), K.P2(Sa.Alt(Sa.Is(m, y, 0, 34), Off(Ls.Touches.pages(ts))), Sa.Alt(Sa.Is(m, y, 0, 38), Off(Ls.Touches.arrays(ts)))))

def off.l(a: Bool, -b: Bool, h: Off(a || b)) -> Off(a):
  match a:
    case False{}:
      {==}
    case True{}:
      K.ft(Off(True{}), h)

def off.r(a: Bool, -b: Bool, h: Off(a || b)) -> Off(b):
  match a:
    case False{}:
      h
    case True{}:
      K.ft(Off(b), h)

def alt.l(-A: Data, +a: Bool, -b: Bool, h: Sa.Alt(A, Off(a || b))) -> Sa.Alt(A, Off(a)):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{x}:
      Inr{off.l(a, b, x)}

def alt.r(-A: Data, +a: Bool, -b: Bool, h: Sa.Alt(A, Off(a || b))) -> Sa.Alt(A, Off(b)):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{x}:
      Inr{off.r(a, b, x)}

def one.of(-A: Data, +a: Bool, h: Sa.Alt(A, Off(a))) -> Sa.Alt(A, Off(a || False{})):
  %Equal.sym(Bool, Bool.or(a, False{}), a, K.or.f(a)) : Sa.Alt(A, Off(_))
  h

def alt.one(-A: Data, +a: Bool, h: Sa.Alt(A, Off(a || False{}))) -> Sa.Alt(A, Off(a)):
  alt.l(A, a, False{}, h)

def opens.l(+waits: Bool, +m: Mm.Buffers, +y: Mm.Buffers, +t: T.Touch, +rest: T.Touches(), h: Opens(waits, m, y, Con{t, rest})) -> Opens(waits, m, y, [t]):
  (a, h1) = h
  (b, c) = h1
  (one.of(Yes(waits), Touch.answers(t), alt.l(Yes(waits), Touch.answers(t), Answers(rest), a)), (one.of(Sa.Is(m, y, 0, 34), Ls.Touch.pages(t), alt.l(Sa.Is(m, y, 0, 34), Ls.Touch.pages(t), Ls.Touches.pages(rest), b)),
    one.of(Sa.Is(m, y, 0, 38), Ls.Touch.arrays(t), alt.l(Sa.Is(m, y, 0, 38), Ls.Touch.arrays(t), Ls.Touches.arrays(rest), c))))

def opens.r(+waits: Bool, +m: Mm.Buffers, +y: Mm.Buffers, +t: T.Touch, +rest: T.Touches(), h: Opens(waits, m, y, Con{t, rest})) -> Opens(waits, m, y, rest):
  (a, h1) = h
  (b, c) = h1
  (alt.r(Yes(waits), Touch.answers(t), Answers(rest), a), (alt.r(Sa.Is(m, y, 0, 34), Ls.Touch.pages(t), Ls.Touches.pages(rest), b), alt.r(Sa.Is(m, y, 0, 38), Ls.Touch.arrays(t), Ls.Touches.arrays(rest), c)))

# a word past the end is not there
def past.of(a: Maybe<&2, Mm.Buffer>, +i: U32, +n: U32, e: {W.Size.of(a) == Some{n} : Mu()}, l: Off(U32.is_lt(i, n))) -> {W.Read.at(a, i) == None{} : Mu()}:
  match a:
    case None{}:
      {==}
    case Some{+d}:
      %Equal.sym(Bool, U32.is_lt(i, Mm.Buffer.size(d)), False{}, (%Equal.sym(U32, Mm.Buffer.size(d), n, K.some.inj(U32, Mm.Buffer.size(d), n, e)) : Off(U32.is_lt(i, _)); l)) : {Bool.pick(Mu(), U32.is_lt(i, 1073741824) && _, Some{U32{Mm.Buffer.word(d, i)}}, None{}) == None{} : Mu()}
      %Equal.sym(Bool, Bool.and(U32.is_lt(i, 1073741824), False{}), False{}, K.and.f(U32.is_lt(i, 1073741824))) : {Bool.pick(Mu(), _, Some{U32{Mm.Buffer.word(d, i)}}, None{}) == None{} : Mu()}
      {==}

def which(a: Bool, b: Bool, c: Bool, d: Bool, +waits: Bool, +m: Mm.Buffers, +y: Mm.Buffers, +i: U32, +ea: {U32.is_eq(34, i) == a : Bool}, +eb: {U32.is_eq(38, i) == b : Bool}, +ec: {U32.is_eq(4, i) == c : Bool}, +ed: {U32.is_eq(5, i) == d : Bool},
  h: Yes(a || (b || (Bool.not(waits) && (c || d)))), o1: Sa.Alt(Yes(waits), Off(c || d)), o2: Sa.Alt(Sa.Is(m, y, 0, 34), Off(a)), o3: Sa.Alt(Sa.Is(m, y, 0, 38), Off(b))) -> Sa.Is(m, y, 0, i):
  match a b waits o1 o2 o3:
    case True{} _ _ _ Inl{x} _:
      %Q.eq.of(34, i, ea) : Sa.Is(m, y, 0, _)
      x
    case True{} _ _ _ Inr{x} _:
      K.ft(Sa.Is(m, y, 0, i), x)
    case False{} True{} _ _ _ Inl{x}:
      %Q.eq.of(38, i, eb) : Sa.Is(m, y, 0, _)
      x
    case False{} True{} _ _ _ Inr{x}:
      K.ft(Sa.Is(m, y, 0, i), x)
    case False{} False{} True{} _ _ _:
      K.ff(Sa.Is(m, y, 0, i), h)
    case False{} False{} False{} Inl{x} _ _:
      K.ff(Sa.Is(m, y, 0, i), x)
    case False{} False{} False{} Inr{x} _ _:
      K.ft(Sa.Is(m, y, 0, i), Equal.trans(Bool, True{}, c || d, False{}, Equal.sym(Bool, c || d, True{}, h), x))

def there.word(+waits: Bool, +m: Mm.Buffers, +y: Mm.Buffers, +i: U32, +r: Yes(Ls.Reads(i)), o: Opens(waits, m, y, [T.Touch{False{}, 0, i}]), w: L.Wd(L.Pt{m, y, False{}, waits}, i)) -> Sa.Is(m, y, 0, i):
  (o1, oo) = o
  (o2, o3) = oo
  match w:
    case Inr{x}:
      x
    case Inl{f}:
      which(U32.is_eq(34, i), U32.is_eq(38, i), U32.is_eq(4, i), U32.is_eq(5, i), waits, m, y, i, {==}, {==}, {==}, {==}, Fo.open(i, waits, f, r), alt.one(Yes(waits), U32.is_eq(4, i) || U32.is_eq(5, i), o1), alt.one(Sa.Is(m, y, 0, 34), U32.is_eq(34, i), o2), alt.one(Sa.Is(m, y, 0, 38), U32.is_eq(38, i), o3))

def there.at(l: Bool, +two: Nat, +waits: Bool, +m: Mm.Buffers, +y: Mm.Buffers, +i: U32, +e: {U32.is_lt(i, Gr.U(Sl.Slice.size(two))) == l : Bool}, +z: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +r: Yes(Ls.Reads(i)), o: Opens(waits, m, y, [T.Touch{False{}, 0, i}]), w: L.Words(two, False{}, waits, m, y)) -> Sa.There(m, y, i):
  match l:
    case False{}:
      Inr{past.of(Mm.Buffers.at(m, 0), i, Gr.U(Sl.Slice.size(two)), z, e)}
    case True{}:
      Inl{there.word(waits, m, y, i, r, o, Sa.all.at(~L.Pt, ~L.Wd, L.Pt{m, y, False{}, waits}, Sl.Slice.size(two), i, w, K.lt.le.lt(U32.to_nat(i), U32.to_nat(Gr.U(Sl.Slice.size(two))), Sl.Slice.size(two), Q.lt.nat(i, Gr.U(Sl.Slice.size(two)), e), Lc.number.le(Sl.Slice.size(two)))))}

def seen.one(z: Bool, +two: Nat, +waits: Bool, +m: Mm.Buffers, +y: Mm.Buffers, +b: U32, +i: U32, +ez: {U32.is_eq(b, 0) == z : Bool}, +e: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, h: Yes(Bool.not(z) || Ls.Reads.in(Gr.U(two), i)), o: Opens(waits, m, y, [T.Touch{False{}, b, i}]), w: L.Words(two, False{}, waits, m, y)) -> Sa.Alt(Off(U32.is_eq(b, 0)), Sa.There(m, y, i)):
  match z:
    case False{}:
      Inl{ez}
    case True{}:
      Inr{there.at(U32.is_lt(i, Gr.U(Sl.Slice.size(two))), two, waits, m, y, i, {==}, e, K.and.l(Ls.Reads(i), Ls.Under(Gr.U(two), i), h), (%Q.eq.of(b, 0, ez) : Opens(waits, m, y, [T.Touch{False{}, _, i}]); o), w)}

def seen(ts: T.Touches(), +two: Nat, +waits: Bool, +m: Mm.Buffers, +y: Mm.Buffers, +e: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +h: Yes(Ls.Touches.may(Gr.U(two), ts)), +o: Opens(waits, m, y, ts), +w: L.Words(two, False{}, waits, m, y)) -> Sa.Seen(ts, m, y):
  match ts:
    case Nil{}:
      Unit{}
    case Con{T.Touch{False{}, +b, +i}, +rest}:
      (seen.one(U32.is_eq(b, 0), two, waits, m, y, b, i, {==}, e, K.and.l(Ls.Touch.may(Gr.U(two), T.Touch{False{}, b, i}), Ls.Touches.may(Gr.U(two), rest), h), opens.l(waits, m, y, T.Touch{False{}, b, i}, rest, o), w),
        seen(rest, two, waits, m, y, e, K.and.r(Ls.Touch.may(Gr.U(two), T.Touch{False{}, b, i}), Ls.Touches.may(Gr.U(two), rest), h), opens.r(waits, m, y, T.Touch{False{}, b, i}, rest, o), w))
    case Con{T.Touch{True{}, +b, +i}, +rest}:
      seen(rest, two, waits, m, y, e, K.and.r(Ls.Touch.may(Gr.U(two), T.Touch{True{}, b, i}), Ls.Touches.may(Gr.U(two), rest), h), opens.r(waits, m, y, T.Touch{True{}, b, i}, rest, o), w)
