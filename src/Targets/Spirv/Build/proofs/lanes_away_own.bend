# The words of the first lane away at the work of an offer
# ========================================================
#
# From its task (Works of ./lanes_away_task.bend): Words, in the memory us of the state. And what it reads of its 8 places (LEMMA seens).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_away_task.bend as At
import ./lanes_away_words.bend as Aw
import ./lanes_end_shown.bend as Eh
import ./lanes_far_plain.bend as Fp
import ./lanes_first_back.bend as Fb
import ./lanes_heard.bend as He
import ./lanes_marks_shown.bend as Mk
import ./lanes_now.bend as N
import ./lanes_own_state.bend as Os
import ./lanes_seen_entries.bend as Sn
import ../../Machine/proofs/search.bend as Se
import ./lanes_state.bend as S

def Es() -> Data:
  List<&2, S.Entry>

def Ids() -> Data:
  List<&2, Nat>

def Id(w: S.Own) -> Nat:
  match w:
    case S.Own{id, _, _}:
      id

def Six(+two: Nat, +us: Mm.Buffers, +id: Nat) -> Data:
  Gc.And(Gc.And(S.Link.is(us, two, 17, 1), S.Link.is(us, two, G.At.echo(), 0)), Gc.And(S.Link.is(us, two, 64, S.Bytes(id)), Gc.And(S.Link.is(us, two, 65, 3), S.Link.is(us, two, G.At.own(), S.Bytes(id)))))

def Words(+two: Nat, +us: Mm.Buffers, +e: U32, +w: S.Own, +es: Es(), +said: Ids()) -> Data:
  Gc.And(Six(two, us, Id(w)), Gc.And(Gc.And(Mk.Held(es, 1n, us, two, 0n), S.Link.is(us, two, G.At.epoch(), e)), Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(us, 0n, two, v), Gc.And(N.Entries.count(v, two, 1n, es), N.Ready.of(v, two, Some{w}, es, said))))))

def six(+two: Nat, +us: Mm.Buffers, +v: Mm.Buffers, w: S.Own, +sm: Sw.Small(two), +vw: S.View.of(us, 0n, two, v), +h17: S.Link.is(v, two, 17, 1), +h4: S.Link.is(v, two, G.At.echo(), 0), h: S.Own.at(Some{w}, v, two)) -> Six(two, us, Id(w)):
  match w h:
    case S.Own{+id, _, _} Tuple{+a, Tuple{+b, +c}}:
      ((Aw.seen(two, us, v, 17n, 17, 1, sm, vw, {==}, h17), Aw.seen(two, us, v, 104n, G.At.echo(), 0, sm, vw, {==}, h4)), (Aw.seen(two, us, v, 64n, 64, S.Bytes(id), sm, vw, {==}, a), (Aw.seen(two, us, v, 65n, 65, 3, sm, vw, {==}, b), Aw.seen(two, us, v, 102n, G.At.own(), S.Bytes(id), sm, vw, {==}, c))))

def words.of(+i: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +said: Ids(), +cs: S.Cells, +us: Mm.Buffers, +w: S.Own, +c: Ss.Call, +es: Es(), +sm: Sw.Small(N.Prog.two(g)), h: N.Task.goes.far(i, g, e, said, cs, us, S.Task{Some{w}, S.Hand.runs{0n}, S.Point.call{c}, es})) -> Words(N.Prog.two(g), us, e, w, es, said):
  match h:
    case Tuple{_, Tuple{+v, Tuple{+vw, Tuple{+ep, Tuple{Tuple{+h17, Tuple{+pl, +rd}}, Tuple{+s, Tuple{_, +ln}}}}}}}:
      +two = N.Prog.two(g)
      +a = {Os.either.words(i, g, 0n, Some{w}, c, es, cs, s, v, ln) : Gc.And(N.Entries.count(v, two, 1n, es), S.Own.at(Some{w}, v, two))}
      +b = {Eh.either.words(g, 0n, Some{w}, c, es, cs, s, v, Fp.lanes(i, g, 0n, Some{w}, c, es, cs, s, v, ln)) : Gc.And(N.Entries.count(v, two, 1n, es), S.Offers.at(es, v, two, 66))}
      (six(two, us, v, w, sm, vw, h17, pl, K.p2.snd(N.Entries.count(v, two, 1n, es), S.Own.at(Some{w}, v, two), a)),
        ((Mk.held.of(es, 1n, 66, us, 0n, two, v, sm, vw, {==}, K.p2.snd(N.Entries.count(v, two, 1n, es), S.Offers.at(es, v, two, 66), b)), Aw.seen(two, us, v, 47n, G.At.epoch(), e, sm, vw, {==}, ep)), (v, (vw, (K.p2.fst(N.Entries.count(v, two, 1n, es), S.Own.at(Some{w}, v, two), a), rd)))))

# LEMMA. What the lane has when it is at the work of an offer
def Has(+i: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +said: Ids(), +cs: S.Cells, +us: Mm.Buffers, +z: S.Task) -> Data:
  Hp.Ex(S.Own, w => Hp.Ex(Ss.Call, c => Hp.Ex(Es(), es => Gc.And({z == S.Task{Some{w}, S.Hand.runs{0n}, S.Point.call{c}, es} : S.Task}, Words(N.Prog.two(g), us, e, w, es, said)))))

def has(+i: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +said: Ids(), +cs: S.Cells, +us: Mm.Buffers, +z: S.Task, +sm: Sw.Small(N.Prog.two(g)), h: At.Works(i, g, e, said, cs, us, z)) -> Has(i, g, e, said, cs, us, z):
  match h:
    case Tuple{+w, Tuple{+c, Tuple{+es, Tuple{+ez, +go}}}}:
      (w, (c, (es, (ez, words.of(i, g, e, said, cs, us, w, c, es, sm, go)))))

# What it reads of its places
# ---------------------------

def Own.rec(sn: List<&2, D.Seen>) -> U32:
  match sn:
    case Con{D.Seen{r, _, _}, _}:
      r
    case Nil{}:
      0

# sn: all 8 places. Those from 1 on read as the entries es
def Seen(+es: Es(), +f: U32, +us: Mm.Buffers, +two: Nat, +b: Bool, +said: Ids()) -> Data:
  Hp.Ex(List<&2, D.Seen>, sn => Gc.And(Sn.Seens(8n, 0n, sn, us, two, 0n, b, f), Hp.Ex(List<&2, D.Seen>, xs => Gc.And({sn == Con{D.Seen{Own.rec(sn), 3, 0}, xs} : List<&2, D.Seen>}, He.Reads(xs, es, 1n, f, said)))))

def and.far(a: Bool, b: Bool) -> {a && (b && False{}) == False{} : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def own.not(+f: U32, +r: U32) -> {D.Taken(0, f, r, 3) == False{} : Bool}:
  and.far(U32.is_lt(0, f), U32.is_ne(r, 0))

def own.front(+es: Es(), +f: U32, +r: U32, +us: Mm.Buffers, +two: Nat, +b: Bool, +said: Ids(), +a: Bt.Slot.is(us, two, 0n, Mk.Rec(0n), r), +c: Bt.Slot.is(us, two, 0n, Mk.Phase(0n), 3), h: Sn.Some.seen(es, 7n, 1n, us, two, 0n, b, f, said)) -> Seen(es, f, us, two, b, said):
  match h:
    case Tuple{+xs, Tuple{+d, +t}}:
      (Con{D.Seen{r, 3, 0}, xs}, (((a, (c, Inl{own.not(f, r)})), d), (xs, ({==}, t))))

# LEMMA. f: how many it has offered, with its own work
def seens(+es: Es(), +f: Nat, +id: Nat, +two: Nat, +us: Mm.Buffers, +b: Bool, +said: Ids(), +sf: Se.Small(f), +hf: Gc.Le(f, Nat.add(List.length(&2, S.Entry, es), 1n)), +kn: Sn.Knowns(es, us, said), +hs: Mk.Held(es, 1n, us, two, 0n), +s: Six(two, us, id), t: Sn.Theres(8n, 0n, us, two, 0n)) -> Seen(es, Gr.U(f), us, two, b, said):
  match s t:
    case Tuple{_, Tuple{+a, Tuple{+c, _}}} Tuple{_, +more}:
      own.front(es, Gr.U(f), S.Bytes(id), us, two, b, said, Fb.to.slot(us, two, 64n, 64, S.Bytes(id), {==}, a), Fb.to.slot(us, two, 65n, 65, 3, {==}, c), Sn.seens(7n, es, 1n, f, us, two, 0n, b, said, {==}, sf, hf, more, hs, kn))
