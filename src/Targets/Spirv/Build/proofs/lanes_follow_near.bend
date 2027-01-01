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
import ../../Machine/proofs/together_law.bend as Tl
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/together_step.bend as St
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/like_flow.bend as Lf
import ../../Machine/proofs/like_turn.bend as Lt
import ../../Machine/proofs/like_bulk.bend as Lb
import ./lanes_lists.bend as Lc
import ./lanes_state.bend as S
import ./lanes_follow.bend as F
import ./lanes_like.bend as L
import ./lanes_like_free.bend as Fr
import ./lanes_like_words.bend as Lw
import ./lanes_like_rest.bend as Lr
import ./lanes_solo_call.bend as Sc
import ./lanes_follow_open.bend as Fo
import ./lanes_follow_run.bend as Fr1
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

# Behind the turn
# ---------------

def Near(+two: Nat, +n: Nat, +waits: Bool, +hs: L.Hs(), +m: Mm.Buffers, +y: Mm.Buffers) -> Data:
  K.P2(L.Words(two, False{}, waits, m, y), K.P2(L.Mats(n, hs, m, y), K.P2(L.Fixed(two, n, m, y), K.P2(S.Control.is(m, 0, 0), S.Control.is(y, 0, 0)))))

def V(+m: Mm.Buffers, +y: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers) -> Sa.View:
  Sa.View{m, y, m2, u}

def ctl.if(b: Bool, +n: Nat, +i: U32, +v: Sa.View, +e: {U32.is_lt(i, 1073741824) == b : Bool}, +en: {n == U32.to_nat(1073741824) : Nat}, h: Sa.All(~Sa.View, ~Sa.Ctl, v, n)) -> Sa.Ctl(v, i):
  match b v:
    case True{} +v:
      Sa.all.at(~Sa.View, ~Sa.Ctl, v, n, i, h, (%Equal.sym(Nat, n, U32.to_nat(1073741824), en) : Yes(Nat.is_lt(U32.to_nat(i), _)); Q.lt.nat(i, 1073741824, e)))
    case False{} Sa.View{+m, +y, +m2, +u}:
      Inl{Equal.trans(Mu(), Me.Read(m2, 0, i), None{}, Me.Read(u, 0, i), L.none.of(Mm.Buffers.at(m2, 0), i, e), Equal.sym(Mu(), Me.Read(u, 0, i), None{}, L.none.of(Mm.Buffers.at(u, 0), i, e)))}

# LEMMA
def ctl.at(+n: Nat, +i: U32, +v: Sa.View, +en: {n == U32.to_nat(1073741824) : Nat}, h: Sa.All(~Sa.View, ~Sa.Ctl, v, n)) -> Sa.Ctl(v, i):
  ctl.if(U32.is_lt(i, 1073741824), n, i, v, {==}, en, h)

def still(+m: Mm.Buffers, +y: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, +i: U32, h: Sa.Ctl(V(m, y, m2, u), i), g: Sa.Is(m, y, 0, i)) -> Sa.Is(m2, u, 0, i):
  match h:
    case Inl{x}:
      x
    case Inr{Tuple{a, b}}:
      K.trans3(Mu(), Me.Read(m2, 0, i), Me.Read(m, 0, i), Me.Read(y, 0, i), Me.Read(u, 0, i), a, g, Equal.sym(Mu(), Me.Read(u, 0, i), Me.Read(y, 0, i), b))

def same.zero(+m: Mm.Buffers, +y: Mm.Buffers, +i: U32, +x: U32, a: S.Control.is(m, i, x), b: S.Control.is(y, i, x)) -> Sa.Is(m, y, 0, i):
  Equal.trans(Mu(), Me.Read(m, 0, i), Some{x}, Me.Read(y, 0, i), a, Equal.sym(Mu(), Me.Read(y, 0, i), Some{x}, b))

def P(+m: Mm.Buffers, +y: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, +waits: Bool, +a: Bool) -> Lw.Four:
  Lw.Four{m, y, m2, u, False{}, waits, a, False{}}

def nope(+m2: Mm.Buffers, +x: U32, e: S.Control.is(m2, 0, x), f: {U32.is_eq(x, 4) == True{} : Bool}, h: Yes(Lt.Nope(Me.Read(m2, 0, 0)))) -> Yes(False{}):
  (%f : Yes(Bool.not(_)); (%e : Yes(Lt.Nope(_)); h))

def asks(-Z: Data, +m2: Mm.Buffers, +u: Mm.Buffers, +x: U32, e: S.Control.is(m2, 0, x), f: {U32.is_eq(x, 4) == True{} : Bool}, h: Sa.Alt(Yes(Lt.Nope(Me.Read(m2, 0, 0))), Z)) -> Z:
  match h:
    case Inl{a}:
      K.ff(Z, nope(m2, x, e, f, a))
    case Inr{z}:
      z

def talked(+m: Mm.Buffers, +y: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, +waits: Bool, +ws: Tr.Vs(), z: Sa.Is(m2, u, 0, 0), h: K.P2(Lt.Stopped(ws), K.P2(Sa.Is(m2, u, 0, 3), Sa.Is(m2, u, 0, 4)))) -> Lw.Talks(P(m, y, m2, u, waits, True{})):
  (_, t) = h
  (t3, t4) = t
  (Inr{z}, (Inr{t3}, (Inr{t4}, Inl{{==}})))

def talk(a: Bool, +m: Mm.Buffers, +y: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, +waits: Bool, +ws: Tr.Vs(), +x: U32, +ea: {U32.is_eq(x, 4) == a : Bool}, +e: S.Control.is(m2, 0, x), z: Sa.Is(m2, u, 0, 0), h: Lt.Ask(False{}, ws, m2, u)) -> Lw.Talks(P(m, y, m2, u, waits, a)):
  match a:
    case False{}:
      (Inr{z}, (Inl{{==}}, (Inl{{==}}, Inl{{==}})))
    case True{}:
      talked(m, y, m2, u, waits, ws, z, asks(K.P2(Lt.Stopped(ws), K.P2(Sa.Is(m2, u, 0, 3), Sa.Is(m2, u, 0, 4))), m2, u, x, e, ea, h))

def item(t: Bool, +m: Mm.Buffers, +y: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, +waits: Bool, +a: Bool, +i: U32, +e: {Fr.Talk(i) == t : Bool}, ts: Lw.Talks(P(m, y, m2, u, waits, a)), c: Sa.Ctl(V(m, y, m2, u), i), o: L.Wd(L.Pt{m, y, False{}, waits}, i)) -> L.Wd(L.Pt{m2, u, a, False{}}, i):
  match t c:
    case True{} _:
      Lw.pick(U32.is_eq(i, 0), P(m, y, m2, u, waits, a), i, {==}, e, ts)
    case False{} Inl{s}:
      Inr{s}
    case False{} Inr{Tuple{s, r}}:
      Lw.other(m, y, m2, u, False{}, waits, a, False{}, i, e, o, Inr{Inr{s}}, Equal.sym(Mu(), Me.Read(u, 0, i), Me.Read(y, 0, i), r))

def items(k: Nat, +n: Nat, +m: Mm.Buffers, +y: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, +waits: Bool, +a: Bool, +ts: Lw.Talks(P(m, y, m2, u, waits, a)), +en: {n == U32.to_nat(1073741824) : Nat}, +c: Sa.All(~Sa.View, ~Sa.Ctl, V(m, y, m2, u), n), o: Sa.All(~L.Pt, ~L.Wd, L.Pt{m, y, False{}, waits}, k)) -> Sa.All(~L.Pt, ~L.Wd, L.Pt{m2, u, a, False{}}, k):
  match k:
    case 0n:
      Unit{}
    case 1n++p:
      (o0, o1) = o
      (item(Fr.Talk(Gr.U(p)), m, y, m2, u, waits, a, Gr.U(p), {==}, ts, ctl.at(n, Gr.U(p), V(m, y, m2, u), en, c), o0), items(p, n, m, y, m2, u, waits, a, ts, en, c, o1))

def less.move(+m: Mm.Buffers, +y: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, +b: U32, a: Sa.Size.is(m, m2, b), c: Sa.Size.is(y, u, b), h: Sa.Less(m, y, b)) -> Sa.Less(m2, u, b):
  %Equal.sym(Mu(), W.Size(m2, b), W.Size(m, b), a) : Sigma<&2, &2, U32, p => K.P2({_ == Some{p} : Mu()}, Sa.Alt({p == 0 : U32}, Sa.Long(u, b, p)))>
  %Equal.sym(Mu(), W.Size(u, b), W.Size(y, b), c) : Sigma<&2, &2, U32, p => K.P2({W.Size(m, b) == Some{p} : Mu()}, Sa.Alt({p == 0 : U32}, Sigma<&2, &2, U32, q => K.P2({_ == Some{q} : Mu()}, Sa.Alt(Yes(U32.is_le(p, q)), Yes(U32.is_le(1073741824, q))))>))>
  h

def lesses(+m: Mm.Buffers, +y: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, a: Sa.Sizes(m, m2), c: Sa.Sizes(y, u), h: Sa.Lesses(m, y)) -> Sa.Lesses(m2, u):
  (a0, a3) = a
  (a1, a2) = a3
  (c0, c3) = c
  (c1, c2) = c3
  (h0, h3) = h
  (h1, h2) = h3
  (less.move(m, y, m2, u, 0, a0, c0, h0), (less.move(m, y, m2, u, 1, a1, c1, h1), less.move(m, y, m2, u, 2, a2, c2, h2)))

# what holds behind the turn
def Post(+two: Nat, +n: Nat, +hs: L.Hs(), +m: Mm.Buffers, +y: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +u: Mm.Buffers) -> Data:
  K.P2(L.Words(two, F.Asked(u), False{}, m2, u), K.P2(K.P2(L.Mats(n, hs, m2, u), L.Fixed(two, n, m2, u)), K.P2(K.P2(Sa.Sizes(m, m2), Sa.Sizes(y, u)), K.P2(K.P2(Sa.Ctl(V(m, y, m2, u), 34), Sa.Ctl(V(m, y, m2, u), 38)), K.P2(Lt.Ask(False{}, ws, m2, u), Sa.Is(m2, u, 0, 0))))))

def words.of(+two: Nat, +n: Nat, +waits: Bool, +m: Mm.Buffers, +y: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, +ws: Tr.Vs(), x: Sigma<&2, &2, U32, x => S.Control.is(m2, 0, x)>, +z: Sa.Is(m2, u, 0, 0), h: Lt.Ask(False{}, ws, m2, u), +en: {n == U32.to_nat(1073741824) : Nat}, +c: Sa.All(~Sa.View, ~Sa.Ctl, V(m, y, m2, u), n), o: L.Words(two, False{}, waits, m, y)) -> L.Words(two, F.Asked(u), False{}, m2, u):
  (+x, +e) = x
  %Equal.sym(Bool, F.Asked(u), U32.is_eq(x, 4), Lr.asked.is(u, x, Equal.trans(Mu(), Me.Read(u, 0, 0), Me.Read(m2, 0, 0), Some{x}, Equal.sym(Mu(), Me.Read(m2, 0, 0), Me.Read(u, 0, 0), z), e))) : L.Words(two, _, False{}, m2, u)
  items(Sl.Slice.size(two), n, m, y, m2, u, waits, U32.is_eq(x, 4), talk(U32.is_eq(x, 4), m, y, m2, u, waits, ws, x, {==}, e, z, h), en, c, o)

def fixed.of(+two: Nat, +n: Nat, +m: Mm.Buffers, +y: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, +s: Sa.Size.is(m, m2, 0), +b3: {Mm.Buffers.at(m2, 3) == Mm.Buffers.at(m, 3) : Maybe<&2, Mm.Buffer>}, e: {Mm.Buffers.at(m2, 3) == Mm.Buffers.at(u, 3) : Maybe<&2, Mm.Buffer>}, o: {Me.Read(m2, 0, 1) == Me.Read(m, 0, 1) : Mu()}, h: L.Fixed(two, n, m, y)) -> L.Fixed(two, n, m2, u):
  (a, h1) = h
  (_, h2) = h1
  (c, h3) = h2
  (d, h4) = h3
  (f, g) = h4
  (Equal.trans(Mu(), W.Size(m2, 0), W.Size(m, 0), Some{Gr.U(Sl.Slice.size(two))}, s, a), (e, (Equal.trans(Mu(), Me.Read(m2, 0, 1), Me.Read(m, 0, 1), Some{0}, o, c), (Equal.trans(Mu(), Me.Read(m2, 3, 4), Me.Read(m, 3, 4), Some{Gr.U(two)}, Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), q => W.Read.at(q, 4), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), b3), d), (Lo.big.move(m, m2, f, s), g)))))

def post(+two: Nat, +n: Nat, +waits: Bool, +hs: L.Hs(), +ts: T.Touches(), +m: Mm.Buffers, +y: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, +ws: Tr.Vs(), b: Near(two, n, waits, hs, m, y), r: Lt.Rel(Lt.Pp{Sa.Run{m, y, n, ts, hs}, Gr.U(two)}, Lt.Start(), ws, m2, u), +b3: {Mm.Buffers.at(m2, 3) == Mm.Buffers.at(m, 3) : Maybe<&2, Mm.Buffer>}, o1: {Me.Read(m2, 0, 1) == Me.Read(m, 0, 1) : Mu()}) -> Post(two, n, hs, m, y, ws, m2, u):
  (w, b1) = b
  (_, b2) = b1
  (+fx, b4) = b2
  (z1, z2) = b4
  (sm, r1) = r
  (+c, s1) = sm
  (ms, s2) = s1
  (w2, s3) = s2
  (e3, s4) = s3
  (+sz, s5) = s4
  (+sy, s6) = s5
  (ls, s7) = s6
  (_, +en) = s7
  (_, r2) = r1
  (_, r3) = r2
  (_, r4) = r3
  (+ak, _) = r4
  +z = {still(m, y, m2, u, 0, ctl.at(n, 0, V(m, y, m2, u), en, c), same.zero(m, y, 0, 0, z1, z2)) : Sa.Is(m2, u, 0, 0)}
  +s0 = {K.p2.fst(Sa.Size.is(m, m2, 0), K.P2(Sa.Size.is(m, m2, 1), Sa.Size.is(m, m2, 2)), sz) : Sa.Size.is(m, m2, 0)}
  (words.of(two, n, waits, m, y, m2, u, ws, Sa.in.some(m2, 0, 0, Lo.big.in(m2, 0, Lo.big.move(m, m2, Lr.fixed.big(two, n, m, y, fx), s0), {==})), z, ak, en, c, w), (((ms, (w2, lesses(m, y, m2, u, sz, sy, ls))), fixed.of(two, n, m, y, m2, u, s0, b3, e3, o1, fx)), ((sz, sy), ((ctl.at(n, 34, V(m, y, m2, u), en, c), ctl.at(n, 38, V(m, y, m2, u), en, c)), (ak, z)))))

# in front of it
def refl(n: Nat, +m: Mm.Buffers, +y: Mm.Buffers) -> Sa.All(~Sa.View, ~Sa.Ctl, V(m, y, m, y), n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (Inr{({==}, {==})}, refl(p, m, y))

def start(+two: Nat, +n: Nat, +waits: Bool, +hs: L.Hs(), +ts: T.Touches(), +m: Mm.Buffers, +y: Mm.Buffers, +vs: Tr.Vs(), b: Near(two, n, waits, hs, m, y), +h: Yes(Ls.Touches.may(Gr.U(two), ts)), o: Opens(waits, m, y, ts)) -> Lt.Rel(Lt.Pp{Sa.Run{m, y, n, ts, hs}, Gr.U(two)}, Lt.Start(), vs, m, y):
  (w, b1) = b
  (mt, b2) = b1
  (ms, mt1) = mt
  (w2, ls) = mt1
  (fx, b3) = b2
  (+es, f1) = fx
  (e3, f2) = f1
  (_, f3) = f2
  (_, f4) = f3
  (_, en) = f4
  (z1, _) = b3
  ((refl(n, m, y), (ms, (w2, (e3, (({==}, ({==}, {==})), (({==}, ({==}, {==})), (ls, (seen(ts, two, waits, m, y, es, h, o, w), en)))))))), (h, (Unit{}, (Unit{}, (Inl{(%Equal.sym(Mu(), Me.Read(m, 0, 0), Some{0}, z1) : Yes(Lt.Nope(_)); {==})}, Unit{})))))

def Goes(+two: Nat, +n: Nat, +hs: L.Hs(), +m: Mm.Buffers, +y: Mm.Buffers, +vs: Tr.Vs(), +ws: Tr.Vs(), +m2: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, u => K.P2({R.Run(Ma.Turn(), 0, 0, vs, y) == Some{Me.St{ws, u}} : R.End()}, K.P2({F.Turn.touches(vs, y) == F.Turn.touches(vs, m) : T.Touches()}, Post(two, n, hs, m, y, ws, m2, u)))>

def gone(+two: Nat, +n: Nat, +waits: Bool, +hs: L.Hs(), +m: Mm.Buffers, +y: Mm.Buffers, +vs: Tr.Vs(), +ws: Tr.Vs(), +m2: Mm.Buffers, +b: Near(two, n, waits, hs, m, y), +h: Yes(Ls.Touches.may(Gr.U(two), F.Turn.touches(vs, m))), +run: {R.Run(Ma.Turn(), 0, 0, vs, m) == Some{Me.St{ws, m2}} : R.End()},
  g: Lf.Out(~Lt.Pp, ~Lt.Now, ~Lt.Rel, Lt.Pp{Sa.Run{m, y, n, F.Turn.touches(vs, m), hs}, Gr.U(two)}, Lt.Start(), R.Run(Ma.Turn(), 0, 0, vs, y), F.Turn.touches(vs, y), F.Turn.touches(vs, m), Me.St{ws, m2})) -> Goes(two, n, hs, m, y, vs, ws, m2):
  (+u, g0) = g
  (e, g1) = g0
  (r, t) = g1
  (u, (e, (t, post(two, n, waits, hs, F.Turn.touches(vs, m), m, y, m2, u, ws, b, r, Sc.kept(vs, m, ws, m2, run), Fr1.one.stays(Gr.U(two), vs, m, ws, m2, run, h)))))

# LEMMA
def goes(+two: Nat, +n: Nat, +waits: Bool, +hs: L.Hs(), +m: Mm.Buffers, +y: Mm.Buffers, +vs: Tr.Vs(), +ws: Tr.Vs(), +m2: Mm.Buffers, +b: Near(two, n, waits, hs, m, y), +h: Yes(Ls.Touches.may(Gr.U(two), F.Turn.touches(vs, m))), +o: Opens(waits, m, y, F.Turn.touches(vs, m)), +run: {R.Run(Ma.Turn(), 0, 0, vs, m) == Some{Me.St{ws, m2}} : R.End()}) -> Goes(two, n, hs, m, y, vs, ws, m2):
  gone(two, n, waits, hs, m, y, vs, ws, m2, b, h, run, Lt.turn(Sa.Run{m, y, n, F.Turn.touches(vs, m), hs}, Gr.U(two), vs, m, y, Me.St{ws, m2}, run, Tl.subs.all(F.Turn.touches(vs, m)), start(two, n, waits, hs, F.Turn.touches(vs, m), m, y, vs, b, h, o)))
