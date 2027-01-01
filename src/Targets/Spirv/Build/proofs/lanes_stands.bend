# The watched frames of each lane are in the memory
# =================================================
#
# What a state says of the cells and of the pages of the first lane gives Stands of ./lanes_jumps.bend for each lane.
#
# One premise is not in S.Cells.fine: that the memory of the first lane starts before its old space (Base.fine). The bounds of S.Space.fit alone allow a first lane whose base is
# past the end of its memory.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/turn.bend as Tu
import ../../Link/proofs/writes.bend as Wr
import ../../tuning.bend as Tune
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as A
import ./lanes_jumps.bend as J
import ./lanes_watch.bend as Wa

def Base(s: S.Space) -> Nat:
  match s:
    case S.Space{_, _, base, _, _, _}:
      base

# the memory of the lane starts before its old space
def Base.fine(+s: S.Space) -> Data:
  Gc.Le(Base(s), A.Space.old(s))

# the old space ends in the memory
def old.end(+y: Rt.Layout, s: S.Space, h: S.Space.fit(y, s)) -> Gc.Le(A.Space.old(s), A.Space.end(s)):
  match s h:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{+hp, +l, +from, +to, +top, _, +end, _}, S.Lay{+new, +olds}} Tuple{_, Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, a}}, b}}}}}}:
      K.le.trans(old, top, end, A.aged.le(olds, old, top, Gc.Wd.place(from), a), b)
    case S.Space{+start, +lim, +base, +old, Gc.Regs{+hp, +l, +from, +to, +top, _, +end, _}, S.Lay{+new, +olds}} Tuple{_, Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, a}}, Tuple{b, Tuple{c, _}}}}}}}}}:
      K.le.trans(old, hp, end, A.aged.le(olds, old, hp, Gc.Wd.place(from), a), K.le.trans(hp, Nat.add(Rt.Layout.spare(y), l), end, b, c))

def below.right(xs: H.Spots(), +ys: H.Spots(), +a: Nat, h: S.Spots.below(A.app(xs, ys), a)) -> Gc.And(S.Spots.below(xs, a), S.Spots.below(ys, a)):
  match xs h:
    case Nil{} h0:
      (Unit{}, h0)
    case Con{Gc.Spot{+b, +n}, +rest} Tuple{e, more}:
      +r = below.right(rest, ys, a, more)
      ((e, Wa.fst(S.Spots.below(rest, a), S.Spots.below(ys, a), r)), Wa.snd(S.Spots.below(rest, a), S.Spots.below(ys, a), r))

# the memory of one of the lanes ss, when all their places are before a
def below(ss: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +s: S.Space, +a: Nat, e: A.Of(ss, l, s), h: S.Spots.below(S.Spaces.spans(ss, y), a)) -> S.Spots.below(S.Space.spans(y, s), a):
  match ss:
    case Nil{}:
      K.none.some(S.Space, S.Spots.below(S.Space.spans(y, s), a), s, e)
    case Con{S.Lane{+k, +s0}, +rest}:
      +r = below.right(S.Space.spans(y, s0), S.Spaces.spans(rest, y), a, h)
      Wa.pick(x => S.Spots.below(S.Space.spans(y, x), a), Nat.is_eq(k, l), rest, l, s0, s, e, Wa.fst(S.Spots.below(S.Space.spans(y, s0), a), S.Spots.below(S.Spaces.spans(rest, y), a), r),
        e0 => below(rest, y, l, s, a, e0, Wa.snd(S.Spots.below(S.Space.spans(y, s0), a), S.Spots.below(S.Spaces.spans(rest, y), a), r)))

# the watched frames are the 960 words before the base
def first(+y: Rt.Layout, s: S.Space, +a: Nat, +low: Gc.Le(960n, Base(s)), h: S.Spots.below(S.Space.spans(y, s), a)) -> Gc.Le(Base(s), a):
  match s low h:
    case S.Space{_, _, +base, _, _, _} +le Tuple{e, _}:
      K.le.trans(base, Nat.add(Nat.sub(base, 960n), 960n), a, A.end.up(960n, base), e)

def low(s: S.Space, h: S.Space.fit(Tune.layout(), s)) -> Gc.Le(U32.to_nat(1024), Base(s)):
  match s h:
    case S.Space{_, _, _, _, Gc.Regs{_, _, _, _, _, _, _, _}, S.Lay{_, _}} Tuple{a, _}:
      a

def low.of(+s: S.Space, h: S.Space.fit(Tune.layout(), s)) -> Gc.Le(960n, Base(s)):
  K.le.trans(960n, U32.to_nat(1024), Base(s), {==}, low(s, h))

# the base of the lane l is not past the old space of the first one
def before.if(b: Bool, +rest: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +s0: S.Space, +s: S.Space, e: A.Next(rest, l, s0, s, b), h0: Base.fine(s0), +hl: Gc.Le(960n, Base(s)), h: S.Spots.below(S.Spaces.spans(rest, y), A.Space.old(s0))) -> Gc.Le(Base(s), A.Space.old(s0)):
  match b:
    case True{}:
      %K.some.inj(S.Space, s0, s, e) : Gc.Le(Base(_), A.Space.old(s0))
      h0
    case False{}:
      first(y, s, A.Space.old(s0), hl, below(rest, y, l, s, A.Space.old(s0), e, h))

def before(+m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), ss: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +r: S.Space, +s: S.Space, er: A.Of(ss, 0n, r), e: A.Of(ss, l, s), last: S.Cells.last(y, shown, notes, ss), +hr: Base.fine(r), +hl: Gc.Le(960n, Base(s))) -> Gc.Le(Base(s), A.Space.old(r)):
  match ss last:
    case Nil{} x:
      Empty.absurd(Gc.Le(Base(s), A.Space.old(r)), x)
    case Con{S.Lane{0n, S.Space{+start, +lim, +base, +old, +g, +c}}, +rest} Tuple{_, Tuple{_, Tuple{_, h}}}:
      +s0 = {S.Space{start, lim, base, old, g, c} : S.Space}
      +q = {Equal.sym(S.Space, s0, r, K.some.inj(S.Space, s0, r, er)) : {r == s0 : S.Space}}
      %Equal.sym(S.Space, r, s0, q) : Gc.Le(Base(s), A.Space.old(_))
      before.if(Nat.is_eq(0n, l), rest, y, l, s0, s, e, (%q : Base.fine(_); hr), hl, h)
    case Con{S.Lane{1n+(+k), S.Space{_, _, _, _, _, _}}, _} Tuple{z, _}:
      K.zero.succ(Gc.Le(Base(s), A.Space.old(r)), k, Equal.sym(Nat, 1n+k, 0n, z))

def spots(s: S.Space, +low: Gc.Le(960n, Base(s))) -> Gc.Le(1n+S.Space.watch(s, 958n), Base(s)):
  match s low:
    case S.Space{_, _, +base, _, _, _} +le:
      %K.le.sub(960n, base, le) : Gc.Le(1n+Nat.add(Nat.sub(_, 959n), 958n), _)
      Li.le([Nat.sub(base, 960n)], [], Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.k{958n}}}, Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, Unit{}, {==})

# The law
# -------

def reaches(+v: Mm.Buffers, +i: Nat, +p: Nat, +a: Nat, +le: Gc.Le(1n+a, Q.times2(13n, p)), h: Ls.Counts(True{}, v, 1, i, p)) -> J.Reaches(v, a):
  (+q, (+pq, (+lt, (size, _)))) = h
  (q, (Wr.lt.fits.of(Nu.n16(), q, K.lt.le(q, Q.times2(Nu.n16(), 1n), lt)), (size, K.le.trans(1n+a, Q.times2(13n, p), Q.times2(13n, q), le, D.times2.le(13n, p, q, pq)))))

def parts(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, f: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) -> Gc.And(S.Spaces.fit(ss, y), S.Cells.last(y, shown, notes, ss)):
  (a, (b, _)) = f
  (a, b)

def fine(+l: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +r: S.Space, +s: S.Space, +v: Mm.Buffers, +i: Nat, +p: Nat, +f: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +er: A.Of(ss, 0n, r), +e: A.Of(ss, l, s), +hr: Base.fine(r),
  ep: {A.Space.end(r) == Nat.mul(p, Nt.Page.words()) : Nat}, h: Ls.Counts(True{}, v, 1, i, p)) -> J.Stands(l, S.Cells{m, shown, notes, ss}, s, v):
  +y = {Tune.layout() : Rt.Layout}
  +pt = parts(y, m, shown, notes, ss, f)
  +fit = Wa.fst(S.Spaces.fit(ss, y), S.Cells.last(y, shown, notes, ss), pt)
  +last = Wa.snd(S.Spaces.fit(ss, y), S.Cells.last(y, shown, notes, ss), pt)
  +low = low.of(s, Wa.fits(ss, y, l, s, e, fit))
  +w = S.Space.watch(s, 958n)
  +a1 = {before(m, shown, notes, ss, y, l, r, s, er, e, last, hr, low) : Gc.Le(Base(s), A.Space.old(r))}
  +a2 = {old.end(y, r, Wa.fits(ss, y, 0n, r, er, fit)) : Gc.Le(A.Space.old(r), A.Space.end(r))}
  +a3 = {K.le.trans(1n+w, Base(s), A.Space.end(r), spots(s, low), K.le.trans(Base(s), A.Space.old(r), A.Space.end(r), a1, a2)) : Gc.Le(1n+w, A.Space.end(r))}
  (f, (e, reaches(v, i, p, w, (%Equal.trans(Nat, A.Space.end(r), Nat.mul(p, Nt.Page.words()), Q.times2(13n, p), ep, Tu.page.mul.eq(p)) : Gc.Le(1n+w, _); a3), h)))

# LAW: r is the memory of the first lane, and the machine counts p pages for it in the register i. Then each lane has its watched frames
def stands(+l: Nat, c: S.Cells, +r: S.Space, +s: S.Space, +v: Mm.Buffers, +i: Nat, +p: Nat, f: S.Cells.fine(Tune.layout(), c), er: A.Of(J.Cells.lanes(c), 0n, r), e: A.Of(J.Cells.lanes(c), l, s), +hr: Base.fine(r),
  ep: {A.Space.end(r) == Nat.mul(p, Nt.Page.words()) : Nat}, h: Ls.Counts(True{}, v, 1, i, p)) -> J.Stands(l, c, s, v):
  match c f er e:
    case S.Cells{+m, +shown, +notes, +ss} +f0 +er0 +e0:
      fine(l, m, shown, notes, ss, r, s, v, i, p, f0, er0, e0, hr, ep, h)
