# The offers that the first lane away marks
# =========================================
#
# It works for an offer. What the boards say of it are open entries of its own (LEMMA less), so it can mark those that others take, and it takes nothing itself (LEMMA gives).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_deal.bend as Ad
import ./lanes_away_few_open.bend as Fo
import ./lanes_away_first.bend as Af
import ./lanes_away_goes.bend as Ag
import ./lanes_away_kept.bend as Ak
import ./lanes_away_opened.bend as Ao
import ./lanes_boards.bend as Bs
import ./lanes_end_rests.bend as Er
import ./lanes_end_there.bend as Et
import ./lanes_home_kept.bend as Hk
import ./lanes_now.bend as N
import ./lanes_owner_done.bend as Od
import ./lanes_owner_start.bend as Lo
import ./lanes_state.bend as S
import ./lanes_works_board.bend as Wb

def Xs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

def Open(+es: Es()) -> Nat:
  List.length(&2, Nat, S.Entries.open(es))

# LEMMA. es: the entries of its task
def less(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +xs: Xs(), +us: Mm.Buffers, +ts: Fo.Ts(), +own: Maybe<&2, S.Own>, +p: S.Point, +es: Es(), +sm: Sw.Small(N.Prog.two(g)), +h1: Gc.Le(1n, w), +le: Gc.Le(List.length(&2, U32, xs), w0), +eb: {N.Other(r) == Me.Bit(Ao.Reads(r)) : U32},
  +sh: N.Shows(xs, us, N.Prog.two(g), N.Other(r), e), +on: S.Yes(S.Nats.once(S.Tasks.lanes(ts))), +i: N.Task.in(ts, Fo.Mine(own, p, es)), h: N.Read.now(N.Turn{g, q, s, r, e, w}, 0n, w0, ts, us)) -> Gc.Le(As.Gives(xs, 0n), Open(es)):
  match h:
    case Tuple{_, Tuple{_, Tuple{+ts0, Tuple{+bo, +sa}}}}:
      +two = N.Prog.two(g)
      +b = Ao.Reads(r)
      %Equal.trans(List<&2, Nat>, S.Tasks.offers(ts0, 0n), S.Tasks.offers(ts, 0n), S.Entries.open(es), Ad.same(w, ts0, ts, h1, sa), Fo.offers(ts, own, p, es, on, i)) : Gc.Le(As.Gives(xs, 0n), List.length(&2, Nat, _))
      Wb.less(xs, e, ts0, us, two, 0n, b, Wb.seen(xs, 0n, w0, us, two, b, e, ts0, sm, le, (%eb : N.Boards.now(w0, us, two, _, e, ts0); bo), sh))

# the slice of the first lane, in the memory at Work.start
def view(+e: Lo.End, +kk: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +sm: Sw.Small(two), +n: Ak.Near(e, kk, two, bs, cs), +lg: Hk.Long(two, bs)) -> Hp.Ex(Mm.Buffers, v => S.View.of(cs, 0n, two, v)):
  Er.view(0n, two, cs, {==}, Et.longs.move(two, bs, cs, Od.size.near(two, e, kk, bs, cs, sm, n), lg))

def Made(+xs: Xs(), +f: Nat, +cs: Mm.Buffers, +two: Nat, +pk: U32) -> Data:
  Hp.Ex(Mm.Buffers, ds => Af.Gives(xs, 0n, f, cs, two, ds, pk))

def made(+xs: Xs(), +f: Nat, +cs: Mm.Buffers, +two: Nat, +pk: U32, +g: Ag.NoGoes(xs, pk), fw: Bs.Few(Gr.Nth(0n, xs)), h: Wb.Marked(As.Gives(xs, 0n), f, cs, two, 0n)) -> Made(xs, f, cs, two, pk):
  match h:
    case Tuple{+ds, +m}:
      (ds, (fw, (g, m)))

# LEMMA
def gives(+xs: Xs(), +f: Nat, +cs: Mm.Buffers, +two: Nat, +pk: U32, +sm: Sw.Small(two), +h8: Gc.Le(Nat.add(As.Gives(xs, 0n), f), 8n), +g: Ag.NoGoes(xs, pk), fw: Bs.Few(Gr.Nth(0n, xs)), v: Hp.Ex(Mm.Buffers, v => S.View.of(cs, 0n, two, v))) -> Made(xs, f, cs, two, pk):
  made(xs, f, cs, two, pk, g, fw, Wb.marks(As.Gives(xs, 0n), f, cs, two, 0n, sm, h8, v))
