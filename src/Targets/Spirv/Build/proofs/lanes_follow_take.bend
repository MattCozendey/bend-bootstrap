# A turn of the first lane, from the rule of the model
# ====================================================
#
# For Turn.law of ./lanes_follow_way.bend, from ./lanes_follow_blind.bend. LEMMA host: what the rule of a turn (Turn.fits and Turn.may of
# ../../Machine/proofs/host/sure.bend) says is all that the turn of the lane needs.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/may_answer.bend as An
import ../../Machine/proofs/may_pages.bend as Pg
import ../../Machine/proofs/may_arrays.bend as Ar
import ../../Machine/proofs/may_start.bend as Bo
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Su
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as F
import ./lanes_like.bend as L
import ./lanes_like_rest.bend as Lr
import ./lanes_follow_grant.bend as Gt
import ./lanes_follow_near.bend as Fn
import ./lanes_follow_hat.bend as Fh
import ./lanes_follow_blind.bend as Fb

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Off(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Mbu() -> Data:
  Maybe<&2, Mm.Buffer>

# Who reads the answer of the host
# --------------------------------

def no.four(a: Bool, b: Bool, -c: Bool, h: Yes(Bool.not(a || (b || c)))) -> Off(a || b):
  match a b:
    case True{} _:
      K.ff(Off(True{}), h)
    case False{} True{}:
      K.ff(Off(True{}), h)
    case False{} False{}:
      {==}

def no.touch(z: Bool, -c: Bool, +i: U32, h: Yes(Bool.not(z) || Bool.not(U32.is_eq(4, i) || (U32.is_eq(5, i) || c)))) -> Off(z && (U32.is_eq(4, i) || U32.is_eq(5, i))):
  match z:
    case True{}:
      no.four(U32.is_eq(4, i), U32.is_eq(5, i), c, h)
    case False{}:
      {==}

def inner(z: Bool, +a: Bool, +b: Bool, +c: Bool, +d: Bool, h: Yes(Bool.not(z) || ((a && (b && c)) && d))) -> Yes(Bool.not(z) || b):
  match z:
    case True{}:
      K.and.l(b, c, K.and.r(a, b && c, K.and.l(a && (b && c), d, h)))
    case False{}:
      {==}

def pg.touch(t: T.Touch, +two: U32, h: Yes(Pg.Touch.may(two, t))) -> Off(Fn.Touch.answers(t)):
  match t h:
    case T.Touch{True{}, _, _} _:
      {==}
    case T.Touch{False{}, +b, +i} h0:
      no.touch(U32.is_eq(b, 0), Ls.Among([2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i), i, inner(U32.is_eq(b, 0), Bool.not(Ls.Among([1, 3, 46, 47, 48, 49], i)), Bool.not(Ls.Among([4, 5, 2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i)), Bool.not(U32.is_eq(38, i)), Pg.Under(two, i), h0))

def ar.touch(t: T.Touch, +two: U32, h: Yes(Ar.Touch.may(two, t))) -> Off(Fn.Touch.answers(t)):
  match t h:
    case T.Touch{True{}, _, _} _:
      {==}
    case T.Touch{False{}, +b, +i} h0:
      no.touch(U32.is_eq(b, 0), Ls.Among([2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i), i, inner(U32.is_eq(b, 0), Bool.not(Ls.Among([1, 3, 46, 47, 48, 49], i)), Bool.not(Ls.Among([4, 5, 2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i)), Bool.not(U32.is_eq(34, i)), Ar.Under(two, i), h0))

def bo.touch(t: T.Touch, +two: U32, h: Yes(Bo.Touch.may(two, t))) -> Off(Fn.Touch.answers(t)):
  match t h:
    case T.Touch{True{}, _, _} _:
      {==}
    case T.Touch{False{}, +b, +i} h0:
      no.touch(U32.is_eq(b, 0), Ls.Among([2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i), i, inner(U32.is_eq(b, 0), Bool.not(Ls.Among([1, 3, 46, 47, 48, 49], i)), Bool.not(Ls.Among([4, 5, 2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i)), Bool.not(U32.is_eq(34, i)) && Bool.not(U32.is_eq(38, i)), Bo.Under(two, i), h0))

def or.off(a: Bool, -b: Bool, h: Off(a), g: Off(b)) -> Off(a || b):
  match a:
    case True{}:
      h
    case False{}:
      g

def pg.none(ts: T.Touches(), +two: U32, +h: Yes(Pg.Touches.may(two, ts))) -> Off(Fn.Answers(ts)):
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      or.off(Fn.Touch.answers(t), Fn.Answers(rest), pg.touch(t, two, K.and.l(Pg.Touch.may(two, t), Pg.Touches.may(two, rest), h)), pg.none(rest, two, K.and.r(Pg.Touch.may(two, t), Pg.Touches.may(two, rest), h)))

def ar.none(ts: T.Touches(), +two: U32, +h: Yes(Ar.Touches.may(two, ts))) -> Off(Fn.Answers(ts)):
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      or.off(Fn.Touch.answers(t), Fn.Answers(rest), ar.touch(t, two, K.and.l(Ar.Touch.may(two, t), Ar.Touches.may(two, rest), h)), ar.none(rest, two, K.and.r(Ar.Touch.may(two, t), Ar.Touches.may(two, rest), h)))

def bo.none(ts: T.Touches(), +two: U32, +h: Yes(Bo.Touches.may(two, ts))) -> Off(Fn.Answers(ts)):
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      or.off(Fn.Touch.answers(t), Fn.Answers(rest), bo.touch(t, two, K.and.l(Bo.Touch.may(two, t), Bo.Touches.may(two, rest), h)), bo.none(rest, two, K.and.r(Bo.Touch.may(two, t), Bo.Touches.may(two, rest), h)))

def first.if(waits: Bool, +us: Tr.Vs(), n: S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)), h: Yes(Su.First(us))) -> Yes(waits):
  match waits:
    case True{}:
      {==}
    case False{}:
      K.ff(Yes(False{}), (%n : Yes(U32.is_eq(Maybe.default(&2, U32, _, 1), 0)); h))

def or.no(a: Bool, h: Yes(a || False{})) -> Yes(a):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def reads.if(a: Bool, b: Bool, d: Bool, +waits: Bool, +us: Tr.Vs(), +two: U32, +ts: T.Touches(), +ea: {Pg.Touches.may(two, ts) == a : Bool}, +eb: {Ar.Touches.may(two, ts) == b : Bool}, n: S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)), +ed: {(An.Touches.may(two, ts) && (Su.First(us) || False{})) == d : Bool}, h: Yes(a || (b || (d || Bo.Touches.may(two, ts))))) -> Sa.Alt(Yes(waits), Off(Fn.Answers(ts))):
  match a b d:
    case True{} _ _:
      Inr{pg.none(ts, two, ea)}
    case False{} True{} _:
      Inr{ar.none(ts, two, eb)}
    case False{} False{} True{}:
      Inl{first.if(waits, us, n, or.no(Su.First(us), K.and.r(An.Touches.may(two, ts), Su.First(us) || False{}, ed)))}
    case False{} False{} False{}:
      Inr{bo.none(ts, two, h)}

def Rest(+g: Word(16n), +b: Bool, +ts: Su.Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +x: List<&2, Word(8n)>, +qs: Md.Bytes()) -> Md.Rest:
  Md.Rest{Con{Sv.Spirv.Round{0n, g, b}, ts}, gs, xs, Con{x, qs}}

# LEMMA
def reads(+waits: Bool, +us: Tr.Vs(), +two: Nat, +m: Mm.Buffers, +g: Word(16n), +b: Bool, +ts: Su.Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +x: List<&2, Word(8n)>, +qs: Md.Bytes(), t: {Su.Turn.two(us) == Gr.U(two) : U32}, n: S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)), h: Yes(Su.Turn.may(us, m, Rest(g, b, ts, gs, xs, x, qs)))) -> Sa.Alt(Yes(waits), Off(Fn.Answers(F.Turn.touches(us, m)))):
  reads.if(Pg.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, m)), Ar.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, m)), An.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, m)) && (Su.First(us) || False{}), waits, us, Su.Turn.two(us), Su.Turn.touches(us, m), {==}, {==}, n, {==}, h)

# The pages of the round
# ----------------------

# LEMMA
def hatted.of(+two: Nat, +m: Mm.Buffers, +most: U32, +p: U32, +q: U32, +a: Bool, +b: Bool, +ts: Su.Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +eg: Yes(Md.Gives(most)), +lq: Yes(U32.is_lt(q, 65536)), +l: Yes(U32.is_le(p, q)), +bg: Lo.Big(m), +pg: F.Pages(m, 1, p), +c: S.Control.is(m, 34, p), +f: S.Control.is(m, 35, 0), t: Gt.There(m, 1, p)) ->
  Fh.Hatted(two, m, Su.Given(m, Su.Gift(m, a, Rest(Fh.Half(q), b, ts, gs, xs, x, qs)), most), q):
  (+d, t1) = t
  (+e, +ep) = t1
  %Equal.sym(U32, U32{Sd.Word.pad(16n, 16n, Fh.Half(q))}, q, Fh.half(q, lq)) : Fh.Hatted(two, m, Su.Given(m, Nat.sub(U32.to_nat(_), Su.Pages.of(Mm.Buffers.at(m, 1))), most), q)
  %Equal.sym(Nat, Su.Pages.of(Mm.Buffers.at(m, 1)), U32.to_nat(p), Equal.trans(Nat, Su.Pages.of(Mm.Buffers.at(m, 1)), U32.to_nat(Sv.Spirv.pages(d)), U32.to_nat(p), Equal.cong(Mbu(), Nat, y => Su.Pages.of(y), Mm.Buffers.at(m, 1), Some{d}, e), Equal.cong(U32, Nat, y => U32.to_nat(y), Sv.Spirv.pages(d), p, ep))) : Fh.Hatted(two, m, Su.Given(m, Nat.sub(U32.to_nat(q), _), most), q)
  Fh.given.if(Nat.is_eq(Nat.sub(U32.to_nat(q), U32.to_nat(p)), 0n), two, m, d, most, p, q, {==}, eg, lq, l, bg, e, ep, f, c, pg)

def sees.yes(+us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +most: U32, e: Yes(Su.Looks(us, m)), g: Yes(Md.Gives(most))) -> {Su.Given(m, Su.Gift(m, Su.Blind(us, m), r), most) == Su.Turn.sees(us, m, r, most) : Mm.Buffers}:
  %Equal.sym(Bool, Su.Looks(us, m), True{}, e) : {Su.Given(m, Su.Gift(m, Su.Blind(us, m), r), most) == Bool.pick(Mm.Buffers, _ && Md.Gives(most), Su.Given(m, Su.Gift(m, Su.Blind(us, m), r), most), m) : Mm.Buffers}
  %Equal.sym(Bool, Md.Gives(most), True{}, g) : {Su.Given(m, Su.Gift(m, Su.Blind(us, m), r), most) == Bool.pick(Mm.Buffers, _, Su.Given(m, Su.Gift(m, Su.Blind(us, m), r), most), m) : Mm.Buffers}
  {==}

def sees.no(+us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +most: U32, e: Off(Su.Looks(us, m))) -> {m == Su.Turn.sees(us, m, r, most) : Mm.Buffers}:
  %Equal.sym(Bool, Su.Looks(us, m), False{}, e) : {m == Bool.pick(Mm.Buffers, _ && Md.Gives(most), Su.Given(m, Su.Gift(m, Su.Blind(us, m), r), most), m) : Mm.Buffers}
  {==}

# the word 38 and the size of the flat arrays are those of before
def rel38.hat(+m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, e: Sa.Is(z, m, 0, 38), h: Fb.Rel38(m, v)) -> Fb.Rel38(z, v):
  match h:
    case Inl{a}:
      Inl{Equal.trans(Mu(), Me.Read(v, 0, 38), Me.Read(m, 0, 38), Me.Read(z, 0, 38), a, Equal.sym(Mu(), Me.Read(z, 0, 38), Me.Read(m, 0, 38), e))}
    case Inr{Inl{a}}:
      Inr{Inl{a}}
    case Inr{Inr{a}}:
      Inr{Inr{Equal.trans(Mu(), Me.Read(z, 0, 38), Me.Read(m, 0, 38), Some{65536}, e, a)}}

def hat.two(+two: Nat, +m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +q: U32, h: Fh.Hatted(two, m, z, q), s: F.Size.same(m, v, 2), r: Fb.Rel38(m, v)) -> K.P2(K.P2(S.Control.is(z, 34, q), F.Pages(z, 1, q)), K.P2(F.Size.same(z, v, 2), Fb.Rel38(z, v))):
  (a, h1) = h
  (z4, h2) = h1
  (pz, h3) = h2
  (_, h4) = h3
  (e2, _) = h4
  ((z4, pz), (Equal.trans(Mu(), W.Size(v, 2), W.Size(m, 2), W.Size(z, 2), s, Equal.sym(Mu(), W.Size(z, 2), W.Size(m, 2), Equal.cong(Mbu(), Mu(), x => W.Size.of(x), Mm.Buffers.at(z, 2), Mm.Buffers.at(m, 2), e2))),
    rel38.hat(m, z, v, Fh.wo.not(m, z, 38, {==}, Sa.all.at(~Fh.Pr, ~Fh.Wo, Fh.Pr{m, z}, Sl.Slice.size(two), 38, a, {==})), r)))
