# A turn of the model reads only words of its own
# =================================================
#
# For Said.law of ./lanes_hops_law.bend. LEMMA own: a turn that Turn.may of ../../Machine/proofs/host/sure.bend lets go on reads what Reads.own of ./lanes_walk_reads.bend names: the registers, its frames, and the words 4 and 5 when an answer waits. ./lanes_turn_reads.bend has the turns that ask for no answer, here is the one of the start too.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/areas.bend as Nn
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/may_answer.bend as An
import ../../Machine/proofs/may_arrays.bend as Ay
import ../../Machine/proofs/may_pages.bend as Pg
import ../../Machine/proofs/may_start.bend as Bo
import ../../Machine/proofs/together.bend as T
import ../../Model/shared/memory.bend as Mm
import ./lanes_follow_tail_turn.bend as Tt
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_turn_reads.bend as Rd
import ./lanes_walk_reads.bend as Wr2

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Off(b: Bool) -> Data:
  {b == False{} : Bool}

# The turn of the start
# ---------------------

def far(x: Nat, h: Yes(Bo.Reads(Gr.U(x)))) -> Yes(Rd.Far(x)):
  match x h:
    case 0n h:
      K.ff(Yes(Rd.Far(0n)), h)
    case 1n h:
      K.ff(Yes(Rd.Far(1n)), h)
    case 2n h:
      K.ff(Yes(Rd.Far(2n)), h)
    case 3n h:
      K.ff(Yes(Rd.Far(3n)), h)
    case 4n h:
      K.ff(Yes(Rd.Far(4n)), h)
    case 5n h:
      K.ff(Yes(Rd.Far(5n)), h)
    case 6n h:
      K.ff(Yes(Rd.Far(6n)), h)
    case 7n h:
      K.ff(Yes(Rd.Far(7n)), h)
    case 8n h:
      K.ff(Yes(Rd.Far(8n)), h)
    case 9n h:
      K.ff(Yes(Rd.Far(9n)), h)
    case 10n h:
      K.ff(Yes(Rd.Far(10n)), h)
    case 11n h:
      K.ff(Yes(Rd.Far(11n)), h)
    case 12n h:
      K.ff(Yes(Rd.Far(12n)), h)
    case 13n h:
      K.ff(Yes(Rd.Far(13n)), h)
    case 14n h:
      K.ff(Yes(Rd.Far(14n)), h)
    case 15n h:
      K.ff(Yes(Rd.Far(15n)), h)
    case 16n+p _:
      K.le.of_zero(p)

def start.read(+two: Nat, +waits: Bool, +i: U32, +f: Rd.Fits(two), +h: Yes(Bo.Reads.in(Gr.U(two), i))) -> Yes(Wr2.Read.own(two, waits, i)):
  +b = {Rd.under(two, i, f, K.and.r(Bo.Reads(i), Bo.Under(Gr.U(two), i), h)) : Yes(Nat.is_le(1n+U32.to_nat(i), Sl.Slice.links(two)))}
  Rd.or.in(Bool.and(Nat.is_le(16n, U32.to_nat(i)), Nat.is_le(1n+U32.to_nat(i), Sl.Slice.links(two))), Bool.and(waits, Rd.Answer(i)), Inl{K.and.i(Nat.is_le(16n, U32.to_nat(i)), Nat.is_le(1n+U32.to_nat(i), Sl.Slice.links(two)), far(U32.to_nat(i), (%Equal.sym(U32, Gr.U(U32.to_nat(i)), i, Nn.as.nat(i)) : Yes(Bo.Reads(_)); K.and.l(Bo.Reads(i), Bo.Under(Gr.U(two), i), h))), b)})

def start.touch(+two: Nat, +waits: Bool, t: T.Touch, +f: Rd.Fits(two), h: Yes(Bo.Touch.may(Gr.U(two), t))) -> Yes(Wr2.Touch.reads(t, two, waits)):
  match t h:
    case T.Touch{False{}, +b, +i} h:
      Rd.or.to(Bool.not(U32.is_eq(b, 0)), Bo.Reads.in(Gr.U(two), i), Wr2.Read.own(two, waits, i), h, g => start.read(two, waits, i, f, g))
    case T.Touch{True{}, _, _} _:
      {==}

def start(ts: T.Touches(), +two: Nat, +waits: Bool, +f: Rd.Fits(two), h: Yes(Bo.Touches.may(Gr.U(two), ts))) -> Yes(Wr2.Reads.own(ts, two, waits)):
  match ts h:
    case Nil{} _:
      {==}
    case Con{+t, +rest} +h:
      K.and.i(Wr2.Touch.reads(t, two, waits), Wr2.Reads.own(rest, two, waits), start.touch(two, waits, t, f, K.and.l(Bo.Touch.may(Gr.U(two), t), Bo.Touches.may(Gr.U(two), rest), h)), start(rest, two, waits, f, K.and.r(Bo.Touch.may(Gr.U(two), t), Bo.Touches.may(Gr.U(two), rest), h)))

# Each turn
# ---------

def go(a: Bool, +b: Bool, -G: Data, h: Yes(a || b), f: Yes(a) -> G, g: Yes(b) -> G) -> G:
  match a h:
    case True{} _:
      f({==})
    case False{} h0:
      g(h0)

def one(+ts: T.Touches(), +two: Nat, +waits: Bool, +f: Rd.Fits(two), +x: Bool, h: Yes(Pg.Touches.may(Gr.U(two), ts) || (Ay.Touches.may(Gr.U(two), ts) || (x || Bo.Touches.may(Gr.U(two), ts)))), k: Yes(x) -> Yes(Wr2.Reads.own(ts, two, waits))) -> Yes(Wr2.Reads.own(ts, two, waits)):
  go(Pg.Touches.may(Gr.U(two), ts), Ay.Touches.may(Gr.U(two), ts) || (x || Bo.Touches.may(Gr.U(two), ts)), Yes(Wr2.Reads.own(ts, two, waits)), h, a => Rd.pages(ts, two, waits, f, a), h1 =>
    go(Ay.Touches.may(Gr.U(two), ts), x || Bo.Touches.may(Gr.U(two), ts), Yes(Wr2.Reads.own(ts, two, waits)), h1, a => Rd.arrays(ts, two, waits, f, a), h2 =>
      go(x, Bo.Touches.may(Gr.U(two), ts), Yes(Wr2.Reads.own(ts, two, waits)), h2, k, a => start(ts, two, waits, f, a))))

def by(waits: Bool, +ts: T.Touches(), +two: Nat, +f: Rd.Fits(two), +us: Tr.Vs(), +nx: S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)),
  h: Yes(Pg.Touches.may(Gr.U(two), ts) || (Ay.Touches.may(Gr.U(two), ts) || ((An.Touches.may(Gr.U(two), ts) && (Su.First(us) || False{})) || Bo.Touches.may(Gr.U(two), ts))))) -> Yes(Wr2.Reads.own(ts, two, waits)):
  match waits:
    case True{}:
      one(ts, two, True{}, f, An.Touches.may(Gr.U(two), ts) && (Su.First(us) || False{}), h, a => Rd.answer(ts, two, f, K.and.l(An.Touches.may(Gr.U(two), ts), Su.First(us) || False{}, a)))
    case False{}:
      one(ts, two, False{}, f, False{}, Tt.less.no(Pg.Touches.may(Gr.U(two), ts), Ay.Touches.may(Gr.U(two), ts), An.Touches.may(Gr.U(two), ts), Bo.Touches.may(Gr.U(two), ts),
        (%Tt.first.no(us, nx) : Yes(Pg.Touches.may(Gr.U(two), ts) || (Ay.Touches.may(Gr.U(two), ts) || ((An.Touches.may(Gr.U(two), ts) && (_ || False{})) || Bo.Touches.may(Gr.U(two), ts)))); h)), a => K.ff(Yes(Wr2.Reads.own(ts, two, False{})), a))

# LEMMA. us, z: the turn of the model
def own(+us: Tr.Vs(), +z: Mm.Buffers, +r: Md.Rest, +two: Nat, +waits: Bool, +f: Rd.Fits(two), +e2: {Su.Turn.two(us) == Gr.U(two) : U32}, +nx: S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)), +er: Off(Su.is.none(Md.Rest.reqs(r))), h: Yes(Su.Turn.may(us, z, r))) -> Yes(Wr2.Reads.own(Su.Turn.touches(us, z), two, waits)):
  by(waits, Su.Turn.touches(us, z), two, f, us, nx, (%e2 : Yes(Pg.Touches.may(_, Su.Turn.touches(us, z)) || (Ay.Touches.may(_, Su.Turn.touches(us, z)) || ((An.Touches.may(_, Su.Turn.touches(us, z)) && (Su.First(us) || False{})) || Bo.Touches.may(_, Su.Turn.touches(us, z))))); Tt.may.any(us, z, r, er, h)))
