# What the cells say of a lane at its next call
# =============================================
#
# The premise Cells of ./lanes_next_joined.bend, from the cells of the state. s: the place of the lane before, s2: at the next call, which differs in where the memory ends only. LEMMA cells.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../Model/shared/memory.bend as Mm
import ./lanes_apart.bend as Ap
import ./lanes_due_places.bend as Dp
import ./lanes_enter_had.bend as Eh
import ./lanes_holds.bend as H
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ./lanes_next_joined.bend as Jo
import ./lanes_next_memory.bend as Nm
import ./lanes_now.bend as N
import ./lanes_pieces.bend as P
import ./lanes_room_rest.bend as Rr
import ./lanes_sees.bend as Se
import ./lanes_shows_cells.bend as Sc
import ./lanes_state.bend as S
import ./lanes_turns.bend as Tu
import ./lanes_watch.bend as Wa

def Lanes() -> Data:
  List<&2, S.Lane>

# Its own places
# --------------

# from the place a to the word e, when both are before t
def none(e: Nat, a: Nat, h: Gc.Le(e, a)) -> {Nat.sub(e, a) == 0n : Nat}:
  match e a h:
    case 0n 0n _:
      {==}
    case 0n 1n+_ _:
      {==}
    case 1n+(+p) 0n h:
      K.ff({Nat.sub(1n+p, 0n) == 0n : Nat}, h)
    case 1n+p 1n+q h:
      none(p, q, h)

def upto.of(+a: Nat, +e: Nat, +t: Nat, h: Gc.Alt(Gc.Le(a, e), Gc.Le(1n+e, a)), la: Gc.Le(a, t), le: Gc.Le(e, t)) -> Gc.Le(Nat.add(Nat.sub(e, a), a), t):
  match h:
    case Inl{+x}:
      %K.add.comm(a, Nat.sub(e, a)) : Gc.Le(_, t)
      %Equal.sym(Nat, Nat.add(a, Nat.sub(e, a)), e, K.le.sub(a, e, x)) : Gc.Le(_, t)
      le
    case Inr{+x}:
      %Equal.sym(Nat, Nat.sub(e, a), 0n, none(e, a, K.le.trans(e, 1n+e, a, K.le.right(1n, e), x))) : Gc.Le(Nat.add(_, a), t)
      la

# where the memory ends at the next call
def Ends(+s: S.Space, +s2: S.Space, +t: Nat) -> Data:
  Gc.Alt(Gc.Le(N.Space.last(s2), t), {N.Space.last(s2) == N.Space.last(s) : Nat})

def end.le(+e2: Nat, +e: Nat, +old: Nat, +t: Nat, w: Gc.Le(Nat.add(Nat.sub(e, old), old), t), h: Gc.Alt(Gc.Le(e2, t), {e2 == e : Nat})) -> Gc.Le(e2, t):
  match h:
    case Inl{x}:
      x
    case Inr{+q}:
      %Equal.sym(Nat, e2, e, q) : Gc.Le(_, t)
      K.le.trans(e, Nat.add(Nat.sub(e, old), old), t, Ap.end.up(old, e), w)

def within(+y: Rt.Layout, s: S.Space, s2: S.Space, +t: Nat, k: Tu.Space.like(s, s2), e: Ends(s, s2, t), h: Ap.Within(S.Space.spans(y, s), 2n, t)) -> Ap.Within(S.Space.spans(y, s2), 2n, t):
  match s s2 k e h:
    case S.Space{+start, +lim, +base, +old, +r, _} S.Space{+start2, +lim2, +base2, +old2, +r2, _} Tuple{+e1, Tuple{+e2, Tuple{+e3, +e4}}} e Tuple{a, Tuple{b, Tuple{Tuple{+lo, +hi}, _}}}:
      ((%Equal.sym(Nat, base2, base, e3) : Gc.And(Gc.Le(2n, Nat.sub(_, S.Watch.words())), Gc.Le(Nat.add(S.Watch.words(), Nat.sub(_, S.Watch.words())), t)); a),
        ((%Equal.sym(Nat, start2, start, e1) : Gc.And(Gc.Le(2n, _), Gc.Le(Nat.add(Nat.sub(Nat.add(Rt.Layout.spare(y), lim2), _), _), t)); %Equal.sym(Nat, lim2, lim, e2) : Gc.And(Gc.Le(2n, start), Gc.Le(Nat.add(Nat.sub(Nat.add(Rt.Layout.spare(y), _), start), start), t)); b),
          ((%Equal.sym(Nat, old2, old, e4) : Gc.And(Gc.Le(2n, _), Gc.Le(Nat.add(Nat.sub(Gc.Regs.end(r2), _), _), t));
            (lo, upto.of(old, Gc.Regs.end(r2), t, M.le.or(old, Gc.Regs.end(r2)), K.le.trans(old, Nat.add(Nat.sub(Gc.Regs.end(r), old), old), t, K.le.right(Nat.sub(Gc.Regs.end(r), old), old), hi), end.le(Gc.Regs.end(r2), Gc.Regs.end(r), old, t, hi, e)))), Unit{})))

# the bottom frame is before all of them
def four(+y: Rt.Layout, s: S.Space, +t: Nat, h: Ap.Within(S.Space.spans(y, s), 2n, t)) -> Gc.Le(4n, t):
  match s h:
    case S.Space{_, _, +base, _, _, _} Tuple{Tuple{_, +a}, _}:
      K.le.trans(4n, Nat.add(960n, Nat.sub(base, 960n)), t, {==}, a)

def low(a: Nat, +n: Nat, l: Gc.Le(2n, a), h: Gc.Le(Nat.add(n, a), 0n)) -> Empty:
  match a l h:
    case 0n l _:
      K.ff(Empty, l)
    case 1n+(+p) _ h:
      K.ff(Empty, (%K.add.succ(n, p) : Gc.Le(_, 0n); h))

def bottom(ps: H.Spots(), +rs: H.Spots(), +t: Nat, g: Hp.Spots.apart(ps, 0n, 4n), w: Ap.Within(ps, 2n, t), h: Ap.Apart(ps, rs)) -> Ap.Apart(ps, Con{Se.Bottom(), rs}):
  match ps g w h:
    case Nil{} _ _ _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{Inl{x}, r} Tuple{_, q} Tuple{d, z}:
      ((Inr{x}, d), bottom(rest, rs, t, r, q, z))
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{Inr{+x}, _} Tuple{Tuple{+l, _}, _} _:
      Empty.absurd(Ap.Apart(Con{Gc.Spot{a, n}, rest}, Con{Se.Bottom(), rs}), low(a, n, l, x))

def snd(-A: Data, -B: Data, h: Gc.And(A, B)) -> B:
  (_, b) = h
  b

def apart(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +l: Nat, +s: S.Space, +el: Ap.Of(ss, l, s), fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) -> Gc.And(Wa.Apart.spans(y, s), Ap.Apart(S.Space.spans(y, s), Ap.app(shown, notes))):
  +are = Ap.places.are(y, m, shown, notes, ss, fine)
  +all = S.Spaces.spans(ss, y)
  +r = Ap.are.app(shown, Ap.app(notes, all), are)
  +q = Ap.are.app(notes, all, L.fst(S.Yes(S.Spots.are_apart(Ap.app(notes, all))), Ap.Apart(shown, Ap.app(notes, all)), r))
  +a = {Ap.spans.of(ss, y, l, s, shown, el, L.snd(Ap.Apart(shown, notes), Ap.Apart(shown, all), Ap.apart.right(shown, notes, all, L.snd(S.Yes(S.Spots.are_apart(Ap.app(notes, all))), Ap.Apart(shown, Ap.app(notes, all)), r)))) : Ap.Apart(shown, S.Space.spans(y, s))}
  +b = {Ap.spans.of(ss, y, l, s, notes, el, L.snd(S.Yes(S.Spots.are_apart(all)), Ap.Apart(notes, all), q)) : Ap.Apart(notes, S.Space.spans(y, s))}
  (Wa.own(ss, y, l, s, el, L.fst(S.Yes(S.Spots.are_apart(all)), Ap.Apart(notes, all), q)), P.apart.both(S.Space.spans(y, s), shown, notes, Ap.apart.sym(shown, S.Space.spans(y, s), a), Ap.apart.sym(notes, S.Space.spans(y, s), b)))

# All places
# ----------

def All(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes()) -> H.Spots():
  Ap.app(shown, Ap.app(notes, S.Spaces.spans(ss, y)))

def joint(xs: H.Spots(), +ys: H.Spots(), +lo: Nat, +hi: Nat, h: Ap.Within(xs, lo, hi), g: Ap.Within(ys, lo, hi)) -> Ap.Within(Ap.app(xs, ys), lo, hi):
  match xs h:
    case Nil{} _:
      g
    case Con{Gc.Spot{_, _}, +rest} Tuple{a, r}:
      (a, joint(rest, ys, lo, hi, r, g))

def pick(b: Bool, +rest: Lanes(), +y: Rt.Layout, +l: Nat, +s0: S.Space, +s: S.Space, +t: Nat, e: Ap.Next(rest, l, s0, s, b), a: Ap.Within(S.Space.spans(y, s0), 2n, t), ih: Ap.Of(rest, l, s) -> Ap.Within(S.Space.spans(y, s), 2n, t)) -> Ap.Within(S.Space.spans(y, s), 2n, t):
  match b:
    case True{}:
      %K.some.inj(S.Space, s0, s, e) : Ap.Within(S.Space.spans(y, _), 2n, t)
      a
    case False{}:
      ih(e)

def two.of(ss: Lanes(), +y: Rt.Layout, +l: Nat, +s: S.Space, +t: Nat, e: Ap.Of(ss, l, s), +h: Ap.Within(S.Spaces.spans(ss, y), 2n, t)) -> Ap.Within(S.Space.spans(y, s), 2n, t):
  match ss:
    case Nil{}:
      K.none.some(S.Space, Ap.Within(S.Space.spans(y, s), 2n, t), s, e)
    case Con{S.Lane{+k, +s0}, +rest}:
      pick(Nat.is_eq(k, l), rest, y, l, s0, s, t, e, Eh.within.left(S.Space.spans(y, s0), S.Spaces.spans(rest, y), 2n, t, h), e0 => two.of(rest, y, l, s, t, e0, Dp.within.right(S.Space.spans(y, s0), S.Spaces.spans(rest, y), 2n, t, h)))

def parts(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +l: Nat, +s: S.Space, +t: Nat, +el: Ap.Of(ss, l, s), +h: Ap.Within(All(y, shown, notes, ss), 2n, t)) -> Gc.And(Ap.Within(Ap.app(shown, notes), 2n, t), Ap.Within(S.Space.spans(y, s), 2n, t)):
  +r = {Dp.within.right(shown, Ap.app(notes, S.Spaces.spans(ss, y)), 2n, t, h) : Ap.Within(Ap.app(notes, S.Spaces.spans(ss, y)), 2n, t)}
  (joint(shown, notes, 2n, t, Eh.within.left(shown, Ap.app(notes, S.Spaces.spans(ss, y)), 2n, t, h), Eh.within.left(notes, S.Spaces.spans(ss, y), 2n, t, r)), two.of(ss, y, l, s, t, el, Dp.within.right(notes, S.Spaces.spans(ss, y), 2n, t, r)))

def real(+y: Rt.Layout, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +q: Nat, +lq: Dp.Small(q), +pg: Wa.Pages(v, q), h: N.Cells.real(y, v, S.Cells{m, shown, notes, ss})) -> Ap.Within(All(y, shown, notes, ss), 2n, Nm.T(q)):
  (g, w) = h
  Eh.within.four(All(y, shown, notes, ss), Nm.T(q), Dp.inside.of(All(y, shown, notes, ss), v, q, lq, pg, w), g)

def cells.of(+y: Rt.Layout, +m1: H.Mem(), +m2: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +rs: Lanes(), +l: Nat, +s: S.Space, +s2: S.Space, +ks: H.Spots(), +q: Nat, +k: Tu.Space.like(s, s2), e: Ends(s, s2, Nm.T(q)), +o2: Ap.Of(rs, l, s2), +f: S.Cells.fine(y, S.Cells{m2, shown, notes, rs}),
  ps: Gc.And(Ap.Within(Ap.app(shown, notes), 2n, Nm.T(q)), Ap.Within(S.Space.spans(y, s), 2n, Nm.T(q))), sm: Hp.Spots.same(Con{Se.Bottom(), ks}, m1, m2), mo: Hp.Spots.more(ks, shown), ap: Gc.And(Wa.Apart.spans(y, s2), Ap.Apart(S.Space.spans(y, s2), Ap.app(shown, notes)))) -> Jo.Cells(q, y, s2, ks, shown, notes, m1, m2):
  match ps ap:
    case Tuple{w, +wo} Tuple{a, +b}:
      +w2 = {within(y, s, s2, Nm.T(q), k, e, wo) : Ap.Within(S.Space.spans(y, s2), 2n, Nm.T(q))}
      ((Rr.space.fit(y, m2, shown, notes, rs, l, s2, o2, f), a), (Wa.behind(y, m2, shown, notes, rs, l, s2, o2, f),
        ((((({==}, four(y, s2, Nm.T(q), w2)), w), w2), bottom(S.Space.spans(y, s2), Ap.app(shown, notes), Nm.T(q), P.own.low(shown, notes, rs, l, y, s2, o2, Ap.places.low(y, m2, shown, notes, rs, f)), w2, b)), (sm, mo))))

# LEMMA
def cells(+y: Rt.Layout, +m1: H.Mem(), +m2: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +l: Nat, +s: S.Space, +s2: S.Space, +ks: H.Spots(), +v: Mm.Buffers, +q: Nat, +lq: Dp.Small(q), +pg: Wa.Pages(v, q), +of: Ap.Of(ss, l, s), +k: Tu.Space.like(s, s2), e: Ends(s, s2, Nm.T(q)), +f: S.Cells.fine(y, S.Cells{m2, shown, notes, P.Lanes.put(ss, l, s2)}),
  re: N.Cells.real(y, v, S.Cells{m1, shown, notes, ss}), sm: Hp.Spots.same(Con{Se.Bottom(), ks}, m1, m2), mo: Hp.Spots.more(ks, shown)) -> Jo.Cells(q, y, s2, ks, shown, notes, m1, m2):
  cells.of(y, m1, m2, shown, notes, P.Lanes.put(ss, l, s2), l, s, s2, ks, q, k, e, Sc.put.of(ss, l, s2), f, parts(y, shown, notes, ss, l, s, Nm.T(q), of, real(y, v, m1, shown, notes, ss, q, lq, pg, re)), sm, mo, apart(y, m2, shown, notes, P.Lanes.put(ss, l, s2), l, s2, Sc.put.of(ss, l, s2), f))
