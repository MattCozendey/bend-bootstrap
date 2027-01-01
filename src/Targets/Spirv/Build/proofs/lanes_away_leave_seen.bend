# What the first lane away reads of its entries when it leaves
# ============================================================
#
# As ./lanes_seen_entries.bend, for a lane whose word 17 is 4: the state says of each entry only that it is closed, the own work, or has a record (N.Entries.noted). And such a lane offers nothing.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_away_few_open.bend as Fo
import ./lanes_away_goes.bend as Ag
import ./lanes_away_words.bend as Aw
import ./lanes_behind_tasked.bend as Tt
import ./lanes_boards.bend as Bs
import ./lanes_first_back.bend as Fb
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_seen_entries.bend as Sn
import ./lanes_state.bend as S
import ../../Machine/proofs/search.bend as Se
import ./lanes_takes_on.bend as Tk
import ./lanes_told_entries.bend as Te

# one word of its slice, in the memory of all
def at(+two: Nat, +us: Mm.Buffers, +v: Mm.Buffers, +i: Nat, +q: U32, +sm: Sw.Small(two), +vw: S.View.of(us, 0n, two, v), +hi: Li.Le(1n+i, 128n), +e: {Gr.U(i) == q : U32}) -> Bt.Slot.is(us, two, 0n, i, Tk.Val(v, two, q)):
  Fb.to.slot(us, two, i, q, Tk.Val(v, two, q), e, Aw.seen(two, us, v, i, q, Tk.Val(v, two, q), sm, vw, e, (%e : S.Link.is(v, two, _, Tk.Val(v, two, _)); Tk.val(us, two, 0n, v, i, hi, sm, vw))))

def Seens(+two: Nat, +us: Mm.Buffers, +b: Bool, +fc: U32) -> Data:
  Hp.Ex(List<&2, D.Seen>, sn => Sn.Seens(8n, 0n, sn, us, two, 0n, b, fc))

def all(+two: Nat, +us: Mm.Buffers, +v: Mm.Buffers, +b: Bool, +fc: U32, +sm: Sw.Small(two), +vw: S.View.of(us, 0n, two, v), h0: Te.Told(v, two, us, b, fc, 0n), h1: Te.Told(v, two, us, b, fc, 1n), h2: Te.Told(v, two, us, b, fc, 2n), h3: Te.Told(v, two, us, b, fc, 3n), h4: Te.Told(v, two, us, b, fc, 4n), h5: Te.Told(v, two, us, b, fc, 5n), h6: Te.Told(v, two, us, b, fc, 6n), h7: Te.Told(v, two, us, b, fc, 7n)) -> Seens(two, us, b, fc):
  match h0 h1 h2 h3 h4 h5 h6 h7:
    case Tuple{+x0, +t0} Tuple{+x1, +t1} Tuple{+x2, +t2} Tuple{+x3, +t3} Tuple{+x4, +t4} Tuple{+x5, +t5} Tuple{+x6, +t6} Tuple{+x7, +t7}:
      ([D.Seen{Te.Named(v, two, 0n), Te.Phased(v, two, 0n), x0}, D.Seen{Te.Named(v, two, 1n), Te.Phased(v, two, 1n), x1}, D.Seen{Te.Named(v, two, 2n), Te.Phased(v, two, 2n), x2}, D.Seen{Te.Named(v, two, 3n), Te.Phased(v, two, 3n), x3}, D.Seen{Te.Named(v, two, 4n), Te.Phased(v, two, 4n), x4}, D.Seen{Te.Named(v, two, 5n), Te.Phased(v, two, 5n), x5}, D.Seen{Te.Named(v, two, 6n), Te.Phased(v, two, 6n), x6}, D.Seen{Te.Named(v, two, 7n), Te.Phased(v, two, 7n), x7}], ((at(two, us, v, 64n, 64, sm, vw, {==}, {==}), (at(two, us, v, 65n, 65, sm, vw, {==}, {==}), t0)), ((at(two, us, v, 66n, 66, sm, vw, {==}, {==}), (at(two, us, v, 67n, 67, sm, vw, {==}, {==}), t1)), ((at(two, us, v, 68n, 68, sm, vw, {==}, {==}), (at(two, us, v, 69n, 69, sm, vw, {==}, {==}), t2)), ((at(two, us, v, 70n, 70, sm, vw, {==}, {==}), (at(two, us, v, 71n, 71, sm, vw, {==}, {==}), t3)), ((at(two, us, v, 72n, 72, sm, vw, {==}, {==}), (at(two, us, v, 73n, 73, sm, vw, {==}, {==}), t4)), ((at(two, us, v, 74n, 74, sm, vw, {==}, {==}), (at(two, us, v, 75n, 75, sm, vw, {==}, {==}), t5)), ((at(two, us, v, 76n, 76, sm, vw, {==}, {==}), (at(two, us, v, 77n, 77, sm, vw, {==}, {==}), t6)), ((at(two, us, v, 78n, 78, sm, vw, {==}, {==}), (at(two, us, v, 79n, 79, sm, vw, {==}, {==}), t7)), Unit{})))))))))

# LEMMA. c: how many it has offered
def seens(+y: Rt.Layout, +cs: S.Cells, +v: Mm.Buffers, +two: Nat, +us: Mm.Buffers, +b: Bool, +c: Nat, +sm: Sw.Small(two), +vw: S.View.of(us, 0n, two, v), +h: N.Cells.real(y, us, cs), +w: M.Whole(us, 1), +e: N.Entries.noted(c, 0n, v, two, N.Cells.notes(cs)), +sc: Se.Small(c)) -> Seens(two, us, b, Gr.U(c)):
  all(two, us, v, b, Gr.U(c), sm, vw, Te.told(y, cs, v, two, us, b, c, 0n, h, w, e, sc, {==}), Te.told(y, cs, v, two, us, b, c, 1n, h, w, e, sc, {==}), Te.told(y, cs, v, two, us, b, c, 2n, h, w, e, sc, {==}), Te.told(y, cs, v, two, us, b, c, 3n, h, w, e, sc, {==}), Te.told(y, cs, v, two, us, b, c, 4n, h, w, e, sc, {==}), Te.told(y, cs, v, two, us, b, c, 5n, h, w, e, sc, {==}), Te.told(y, cs, v, two, us, b, c, 6n, h, w, e, sc, {==}), Te.told(y, cs, v, two, us, b, c, 7n, h, w, e, sc, {==}))

# Its offers
# ----------

# the task of the first lane, which it is about to leave
def Mine(+own: Maybe<&2, S.Own>, +p: S.Point, +es: Fo.Es()) -> S.Task:
  S.Task{own, S.Hand.leaves{0n}, p, es}

def None.of(+ts: Fo.Ts()) -> Data:
  {S.Tasks.offers(ts, 0n) == Nil{} : Fo.Ids()}

def once.of(+own: Maybe<&2, S.Own>, +p: S.Point, +es: Fo.Es(), +rest: Fo.Ts(), o: S.Yes(S.Nats.once(S.Tasks.lanes(Con{Mine(own, p, es), rest})))) -> {S.Nats.has(S.Tasks.lanes(rest), 0n) == False{} : Bool}:
  K.not.t(S.Nats.has(S.Tasks.lanes(rest), 0n), K.and.l(Bool.not(S.Nats.has(S.Tasks.lanes(rest), 0n)), S.Nats.once(S.Tasks.lanes(rest)), o))

def skip(x: S.Task, +rest: Fo.Ts(), +i: {S.Nats.has(S.Tasks.lanes(rest), 0n) == True{} : Bool}, o: S.Yes(S.Nats.once(S.Tasks.lanes(Con{x, rest}))), h: None.of(rest)) -> None.of(Con{x, rest}):
  match x o:
    case S.Task{+own, S.Hand.runs{0n}, +p, +fs} +o:
      K.ff(None.of(Con{Fo.Mine(own, p, fs), rest}), Equal.trans(Bool, False{}, S.Nats.has(S.Tasks.lanes(rest), 0n), True{}, Equal.sym(Bool, S.Nats.has(S.Tasks.lanes(rest), 0n), False{}, Fo.once.of(own, p, fs, rest, o)), i))
    case S.Task{_, S.Hand.runs{1n+_}, _, _} _:
      h
    case S.Task{_, S.Hand.parks{}, _, _} _:
      h
    case S.Task{_, S.Hand.leaves{_}, _, _} _:
      h
    case S.Task{_, S.Hand.left{}, _, _} _:
      h

# LEMMA
def offers(ts: Fo.Ts(), +own: Maybe<&2, S.Own>, +p: S.Point, +es: Fo.Es(), o: S.Yes(S.Nats.once(S.Tasks.lanes(ts))), h: N.Task.in(ts, Mine(own, p, es))) -> None.of(ts):
  match ts o h:
    case Nil{} _ h:
      Empty.absurd(None.of(Nil{}), h)
    case Con{+x, +rest} +o Inl{+e}:
      %Equal.sym(S.Task, x, Mine(own, p, es), e) : None.of(Con{_, rest})
      Bs.offers.none(rest, 0n, once.of(own, p, es, rest, (%e : S.Yes(S.Nats.once(S.Tasks.lanes(Con{_, rest}))) ; o)))
    case Con{+x, +rest} +o Inr{+i}:
      skip(x, rest, Ag.has(rest, Mine(own, p, es), {==}, i), o, offers(rest, own, p, es, Tt.once.rest(x, rest, o), i))
