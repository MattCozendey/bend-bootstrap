# One dispatch is one step down
# =============================
#
# LEMMA leads: when the program goes on, the count of lanes_rank.bend after a dispatch is less than before. The parts: the offers that lanes take at the start (./lanes_deal_free.bend), what the lanes do (Moved of ./lanes_stay_dispatch.bend), and the end (./lanes_close_went.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_went.bend as W
import ./lanes_rank.bend as Rk
import ./lanes_table.bend as T
import ./lanes_close.bend as Cl
import ./lanes_close_went.bend as Cw
import ./lanes_stay_dispatch.bend as Sd

# The checkpoint is there before a dispatch
# -----------------------------------------

def works.ground(+fr: Maybe<&2, N.Far>, t: N.Turn, +a: S.All, +bs: Mm.Buffers, h: N.Works.now.far(fr, t, a, bs)) -> Cl.Grounded(M.Turn.two(t), N.All.check(a), bs):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{+cs, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{+b, Tuple{k, _}}, _}, _}}}}, _}}}}}}:
      Cl.ground.of(g, q, cs, bs, N.All.check(a), b, k)

def stops.ground(+fr: Maybe<&2, N.Far>, t: N.Turn, +a: S.All, +bs: Mm.Buffers, h: N.Stops.now.far(fr, t, a, bs)) -> Cl.Grounded(M.Turn.two(t), N.All.check(a), bs):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{Tuple{Tuple{+c, Tuple{+ck, Tuple{_, k}}}, _}, _}:
      Cl.stops.of(fr, g, q, c, ck, N.All.check(a), bs, k)

def ground(+fr: Maybe<&2, N.Far>, +t: N.Turn, +a: S.All, +bs: Mm.Buffers, h: N.Between.far(fr, t, a, bs)) -> Cl.Grounded(M.Turn.two(t), N.All.check(a), bs):
  match h:
    case Tuple{Inl{x}, _}:
      works.ground(fr, t, a, bs, x)
    case Tuple{Inr{x}, _}:
      stops.ground(fr, t, a, bs, x)

# The count
# ---------

def or.true(m: Bool, +t: N.Turn, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, h: W.Moved(Bool.or(m, True{}), t, a, r, bs, b, q, u)) -> W.Moved(True{}, t, a, r, bs, b, q, u):
  match m:
    case True{}:
      h
    case False{}:
      h

def both(+t: N.Turn, +a0: S.All, +a: S.All, +r: Nat, +bs: Mm.Buffers, +c: S.All, +q: Nat, +u: Mm.Buffers, k: Gc.Alt({a == a0 : S.All}, Hp.Ex(Bool, m => W.Moved(m, t, a0, r, bs, a, r, bs))), h: W.Moved(True{}, t, a, r, bs, c, q, u)) -> W.Moved(True{}, t, a0, r, bs, c, q, u):
  match k:
    case Inl{+e}:
      %e : W.Moved(True{}, t, _, r, bs, c, q, u)
      h
    case Inr{Tuple{+m, x}}:
      or.true(m, t, a0, r, bs, c, q, u, W.after(m, True{}, t, a0, r, bs, a, r, bs, c, q, u, x, h))

# LEMMA
def leads(+t: N.Turn, +turns: Nat, +most: Nat, +a0: S.All, +a: S.All, +j: N.Far, +bs: Mm.Buffers, +b: S.All, +i: N.Far, +v: Mm.Buffers, +a1: S.All, +e2: U32, +n: Nat, +sm: Sw.Small(M.Turn.two(t)), +lq: Gc.Le(W.Top(most), turns), +ne: W.Near(most, i), rk: Rk.Rank(t, turns, a0, W.Left(most, j), bs, n), +gr: Cl.Grounded(M.Turn.two(t), N.All.check(a), bs),
  k: Gc.Alt({a == a0 : S.All}, Hp.Ex(Bool, m => W.Moved(m, t, a0, W.Left(most, j), bs, a, W.Left(most, j), bs))), mv: Sd.Moved(True{}, t, most, a, j, bs, b, i, v), ro: Cl.Rose(M.Turn.two(t), b, a1, e2, v)) -> Rk.Leads(True{}, t, turns, a1, W.Left(most, i), v, n):
  +two = {M.Turn.two(t) : Nat}
  +x = {W.after(True{}, False{}, t, W.Seen(two, a, bs), W.Left(most, j), bs, W.Seen(two, b, v), W.Left(most, i), v, a1, W.Left(most, i), v, mv, Cw.went(t, b, a1, e2, v, W.Left(most, i), sm, ro)) : W.Moved(True{}, t, W.Seen(two, a, bs), W.Left(most, j), bs, a1, W.Left(most, i), v)}
  Rk.went(t, 0n, turns, a0, W.Left(most, j), bs, a1, W.Left(most, i), v, n, rk, both(t, a0, a, W.Left(most, j), bs, a1, W.Left(most, i), v, k, (%Cw.same(two, a, bs, sm, gr) : W.Moved(True{}, t, _, W.Left(most, j), bs, a1, W.Left(most, i), v); x)), K.le.trans(W.Left(most, i), W.Top(most), turns, ne, lq))
