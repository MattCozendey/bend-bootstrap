# A helper that goes on ends its turn, with another word 17
# =========================================================
#
# A helper that finds the value that it waited for keeps its state as it was when it saves, with the word 17 (Left.code of ./lanes_lane.bend). No run of the lane ends with this word. But the state is there: what the end of the lane leaves when the 4 is put
# in the word 17 after the first piece of the save (Front of ./lanes_end_facts.bend).
#
#   LEMMA put     the code puts the word, and the other words stay
#   LEMMA ended   the end of the lane from there, as ./lanes_end_join.bend has it, without the run

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/dry.bend as Dr
import ../../Machine/proofs/first_start.bend as Fi
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/names.bend as Na
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/places.bend as P
import ../../Machine/proofs/rooms.bend as Ro
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/sizes.bend as Sz
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/width.bend as Wd
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_main.bend as M
import ./lanes_lane.bend as Lane
import ./lanes_links.bend as Ln
import ./lanes_end_step.bend as St
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/nat.bend as Nt
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/report_text.bend as Y
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/together_step.bend as Ts
import ./lanes_still.bend as Q
import ./lanes_end_facts.bend as Ef
import ./lanes_end_words.bend as Ew
import ./lanes_end_report.bend as Er
import ./lanes_end_skip.bend as Es
import ./lanes_end_there.bend as Et
import ./lanes_end_own.bend as Eo
import ./lanes_end_move.bend as Em
import ./lanes_end_run.bend as Ru
import ./lanes_end_told.bend as Tl
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/owner_text.bend as Tx
import ../../Machine/proofs/owner.bend as Ow
import ../../Machine/proofs/banks_text.bend as Bn
import ../../Machine/proofs/assign.bend as A
import ./lanes_owner.bend as Ob
import ../../../../Shared/proofs/numop.bend as No
import ./lanes_end_vars.bend as Va
import ./lanes_end_lanes.bend as La
import ./lanes_end_shown.bend as Shn
import ./lanes_end_first.bend as Fw
import ./lanes_end_near.bend as Ne
import ./lanes_end_count.bend as Co
import ./lanes_end_code.bend as Cc
import ./lanes_end_banks.bend as Ba
import ./lanes_end_one.bend as On
import ./lanes_end_says.bend as Sa
import ./lanes_still_state.bend as As
import ../../Machine/proofs/banks_steps_text.bend as X
import ./lanes_end_ran.bend as Ra
import ./lanes_end_host.bend as Ho
import ./lanes_end_ids.bend as Id
import ./lanes_end_stay.bend as Stay
import ../../Machine/proofs/slice_view.bend as Sv
import ./lanes_end_rests.bend as Re
import ./lanes_end_pages.bend as Pg
import ./lanes_now.bend as N
import ./lanes_bridge.bend as Br
import ../../Machine/proofs/banks.bend as Bk
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_end_from.bend as Fm
import ./lanes_end_few.bend as Few
import ./lanes_end_helper.bend as He
import ./lanes_end_root.bend as Root
import ./lanes_still_end.bend as E
import ./lanes_end_other.bend as Ot
import ./lanes_boots.bend as Boots
import ./lanes_far_plain.bend as Pl
import ./lanes_still_stood.bend as Sd
import ./lanes_end_join.bend as J
import ./lanes_ghost.bend as Gh

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Xs() -> Ew.Nats():
  [17n]

# The word
# --------

def put.step(+a: U32, +s: U32) -> St.Step:
  St.Step{G.Hold(G.K(17), G.K(4), Ma.End()), Nil{}, [V.Fact{G.Rel(), Ar.Wrd{1n, 0}}, V.Fact{G.Base(), Ar.Num{s}}], [V.Cell{1n, 17, Ar.Num{a}}], [V.Cell{1n, 17, Ar.Num{4}}], Xs()}

def put.goes(+a: U32, +s: U32, +half: Nat) -> St.Goes(put.step(a, s), half):
  ({==}, ((Inr{{==}}, Unit{}), {==}))

def Put(+l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And(Gc.And({W.Size(cs, 0) == W.Size(bs, 0) : Mu()}, Sc.Shared.same(cs, bs)), Gc.And(V.All([V.Cell{1n, 17, Ar.Num{4}}], Ln.Areas(Ln.Halves(two)), Ln.Start(l, two), cs), Ew.But(l, Xs(), two, bs, cs)))

def Hold() -> Sh.Code:
  G.Hold(G.K(17), G.K(4), Ma.End())

def Did(+l: Nat, +two: Nat, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And({T.Code(Hold(), n, vs, bs) == Some{Me.St{vs, cs}} : Maybe<&2, Me.St>}, Put(l, two, bs, cs))

def put.end(+l: Nat, +two: Nat, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +a: U32, +hl: Gc.Le(1n+l, 64n), +rm: L.Room(vs), +g: Et.Longs(two, bs), +su: St.Has(put.step(a, Ln.Start(l, two)), l, two, Ln.Halves(two), vs, bs), +r: St.Ran(put.step(a, Ln.Start(l, two)), l, two, Ln.Halves(two), n, vs, bs, cs)) -> Did(l, two, n, vs, bs, cs):
  match r:
    case (+e, +al):
      (e, ((Sz.sizes(Hold(), 0, {==})(n)(vs)(bs)(vs)(cs)(e), (Dr.dry(Hold(), 1, {==})(n)(vs)(bs)(vs)(cs)(e), (Dr.dry(Hold(), 2, {==})(n)(vs)(bs)(vs)(cs)(e), Dr.dry(Hold(), 3, {==})(n)(vs)(bs)(vs)(cs)(e)))),
        (al, St.but(put.step(a, Ln.Start(l, two)), l, two, Ln.Halves(two), n, vs, bs, cs, Ln.halves(two), Et.all.fits(two, bs, g), hl, Ln.fine(two, Et.small(two, bs, g)), rm, put.goes(a, Ln.Start(l, two), Ln.Halves(two)), su, r))))

def put.ran(+l: Nat, +two: Nat, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +a: U32, +hl: Gc.Le(1n+l, 64n), +rm: L.Room(vs), +g: Et.Longs(two, bs), +su: St.Has(put.step(a, Ln.Start(l, two)), l, two, Ln.Halves(two), vs, bs), x: Sigma<&2, &2, Mm.Buffers, cs => St.Ran(put.step(a, Ln.Start(l, two)), l, two, Ln.Halves(two), n, vs, bs, cs)>) -> Hp.Ex(Mm.Buffers, cs => Did(l, two, n, vs, bs, cs)):
  match x:
    case (+cs, +r):
      (cs, put.end(l, two, n, vs, bs, cs, a, hl, rm, g, su, r))

def put.of(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +rm: L.Room(vs), +g: Et.Longs(two, bs), f: Ef.Fix(l, two, b, w, vs), c: Et.Cell(l, two, Ln.Halves(two), bs, 1n, 17)) -> Hp.Ex(Mm.Buffers, cs => Did(l, two, n, vs, bs, cs)):
  match f c:
    case Tuple{_, Tuple{+hb, Tuple{_, Tuple{+hr, _}}}} Tuple{+a, +h}:
      +su = {((hr, (hb, Unit{})), ({==}, (hb, (h, Unit{})))) : St.Has(put.step(a, Ln.Start(l, two)), l, two, Ln.Halves(two), vs, bs)}
      put.ran(l, two, n, vs, bs, a, hl, rm, g, su, St.ran(put.step(a, Ln.Start(l, two)), l, two, Ln.Halves(two), n, vs, bs, Ln.fine(two, Et.small(two, bs, g)), rm, put.goes(a, Ln.Start(l, two), Ln.Halves(two)), su))

# LEMMA. The code puts the word, and it has a meaning
def put(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +rm: L.Room(vs), +g: Et.Longs(two, bs), +f: Ef.Fix(l, two, b, w, vs)) -> Hp.Ex(Mm.Buffers, cs => Did(l, two, n, vs, bs, cs)):
  put.of(l, two, b, w, n, vs, bs, hl, rm, g, f, Et.link(l, two, Ln.Halves(two), bs, 17n, Ln.halves(two), hl, {==}, {==}, g))

def but.of(+l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Put(l, two, bs, cs)) -> Ew.But(l, Xs(), two, bs, cs):
  match h:
    case (_, (_, b)):
      b

def four.of(+l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Put(l, two, bs, cs)) -> V.Holds(1n, 17, 4, Ln.Areas(Ln.Halves(two)), Ln.Start(l, two), cs):
  match h:
    case (_, ((a, _), _)):
      a

def size.of(+l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Put(l, two, bs, cs)) -> {W.Size(cs, 0) == W.Size(bs, 0) : Mu()}:
  match h:
    case ((a, _), _):
      a

def shared.of(+l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Put(l, two, bs, cs)) -> Sc.Shared.same(cs, bs):
  match h:
    case ((_, a), _):
      a

# The words of the report
# -----------------------

def four(t: Et.Tail) -> Et.Tail:
  match t:
    case Et.Tail{_, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4}:
      Et.Tail{4, fl, ep, old, o0, o1, o2, o3, o4}

def Holds(+r: Nat, +q: U32, +x: U32, +l: Nat, +two: Nat, +bs: Mm.Buffers) -> Data:
  V.Holds(r, q, x, Ln.Areas(Ln.Halves(two)), Ln.Start(l, two), bs)

def mv(+r: Nat, +q: U32, +x: U32, +l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +c: S.Yes(Em.Clear.one(r, q, Xs())), +b: Ew.But(l, Xs(), two, bs, cs), h: Holds(r, q, x, l, two, bs)) -> Holds(r, q, x, l, two, cs):
  Em.one(r, q, x, l, Xs(), two, Ln.Halves(two), bs, cs, Ln.halves(two), hl, {==}, c, b, h)

def cells(b0: Bool, +me: U32, +as: U32, +rp: U32, +k: Nat, +sp: U32, +lo: U32, +p: U32, w: Y.Recs, t: Et.Tail, +l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +b: Ew.But(l, Xs(), two, bs, cs), +f: Holds(1n, 17, 4, l, two, cs), h: V.All(Er.Rep.cells(Et.Rep.of(b0, me, as, rp, k, sp, lo, p, w, t)), Ln.Areas(Ln.Halves(two)), Ln.Start(l, two), bs)) -> V.All(Er.Rep.cells(Et.Rep.of(b0, me, as, rp, k, sp, lo, p, w, four(t))), Ln.Areas(Ln.Halves(two)), Ln.Start(l, two), cs):
  match b0 w t h:
    case True{} Y.Recs{+w0, +w1, +w2, +w3, +w4, +w5, +w6, +w7, +w8, +w9, +w10, +w11} Et.Tail{_, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4} Tuple{h0, Tuple{h1, Tuple{h2, Tuple{h3, Tuple{h4, Tuple{h5, Tuple{h6, Tuple{h7, Tuple{h8, Tuple{h9, Tuple{h10, Tuple{h11, Tuple{_, Tuple{h13, Tuple{h14, Tuple{h15, Tuple{h16, Tuple{h17, Tuple{h18, Tuple{h19, Tuple{h20, _}}}}}}}}}}}}}}}}}}}}}:
      (mv(1n, 64, w0, l, two, bs, cs, hl, {==}, b, h0), (mv(1n, 66, w1, l, two, bs, cs, hl, {==}, b, h1), (mv(1n, 68, w2, l, two, bs, cs, hl, {==}, b, h2), (mv(1n, 70, w3, l, two, bs, cs, hl, {==}, b, h3), (mv(1n, 72, w4, l, two, bs, cs, hl, {==}, b, h4), (mv(1n, 74, w5, l, two, bs, cs, hl, {==}, b, h5), (mv(1n, 76, w6, l, two, bs, cs, hl, {==}, b, h6), (mv(1n, 78, w7, l, two, bs, cs, hl, {==}, b, h7), (mv(1n, 80, w8, l, two, bs, cs, hl, {==}, b, h8), (mv(1n, 82, w9, l, two, bs, cs, hl, {==}, b, h9), (mv(1n, 84, w10, l, two, bs, cs, hl, {==}, b, h10), (mv(1n, 86, w11, l, two, bs, cs, hl, {==}, b, h11), (f, (mv(1n, G.At.full(), fl, l, two, bs, cs, hl, {==}, b, h13), (mv(1n, G.At.epoch(), ep, l, two, bs, cs, hl, {==}, b, h14), (mv(0n, G.Reg.old(), old, l, two, bs, cs, hl, {==}, b, h15), (mv(1n, 109, o0, l, two, bs, cs, hl, {==}, b, h16), (mv(1n, 110, o1, l, two, bs, cs, hl, {==}, b, h17), (mv(1n, 111, o2, l, two, bs, cs, hl, {==}, b, h18), (mv(1n, 112, o3, l, two, bs, cs, hl, {==}, b, h19), (mv(1n, 113, o4, l, two, bs, cs, hl, {==}, b, h20), Unit{})))))))))))))))))))))
    case False{} Y.Recs{+w0, +w1, +w2, +w3, +w4, +w5, +w6, +w7, +w8, +w9, +w10, +w11} Et.Tail{_, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4} Tuple{h0, Tuple{h1, Tuple{h2, Tuple{h3, Tuple{h4, Tuple{h5, Tuple{h6, Tuple{h7, Tuple{h8, Tuple{h9, Tuple{h10, Tuple{h11, Tuple{_, Tuple{h13, Tuple{h14, Tuple{h15, Tuple{h16, Tuple{h17, Tuple{h18, Tuple{h19, Tuple{h20, _}}}}}}}}}}}}}}}}}}}}}:
      (mv(1n, 64, w0, l, two, bs, cs, hl, {==}, b, h0), (mv(1n, 66, w1, l, two, bs, cs, hl, {==}, b, h1), (mv(1n, 68, w2, l, two, bs, cs, hl, {==}, b, h2), (mv(1n, 70, w3, l, two, bs, cs, hl, {==}, b, h3), (mv(1n, 72, w4, l, two, bs, cs, hl, {==}, b, h4), (mv(1n, 74, w5, l, two, bs, cs, hl, {==}, b, h5), (mv(1n, 76, w6, l, two, bs, cs, hl, {==}, b, h6), (mv(1n, 78, w7, l, two, bs, cs, hl, {==}, b, h7), (mv(1n, 80, w8, l, two, bs, cs, hl, {==}, b, h8), (mv(1n, 82, w9, l, two, bs, cs, hl, {==}, b, h9), (mv(1n, 84, w10, l, two, bs, cs, hl, {==}, b, h10), (mv(1n, 86, w11, l, two, bs, cs, hl, {==}, b, h11), (f, (mv(1n, G.At.full(), fl, l, two, bs, cs, hl, {==}, b, h13), (mv(1n, G.At.epoch(), ep, l, two, bs, cs, hl, {==}, b, h14), (mv(0n, G.Reg.old(), old, l, two, bs, cs, hl, {==}, b, h15), (mv(1n, 114, o0, l, two, bs, cs, hl, {==}, b, h16), (mv(1n, 115, o1, l, two, bs, cs, hl, {==}, b, h17), (mv(1n, 116, o2, l, two, bs, cs, hl, {==}, b, h18), (mv(1n, 117, o3, l, two, bs, cs, hl, {==}, b, h19), (mv(1n, 118, o4, l, two, bs, cs, hl, {==}, b, h20), Unit{})))))))))))))))))))))

def less(+p: Nat, +n: Nat, +h: Gc.Le(1n+p, n)) -> Gc.Le(p, n):
  K.le.trans(p, 1n+p, n, K.le.succ(p, p, K.le.refl(p)), h)

def low(+l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: Nat, +hl: Gc.Le(1n+l, 64n), +hp: Gc.Le(1n+p, 128n), +h: Ew.But(l, Xs(), two, bs, cs)) -> Em.Same(l, two, p, bs, cs):
  Em.same(l, Xs(), two, bs, cs, p, hl, K.le.trans(1n+p, 128n, Sl.Slice.size(two), hp, {==}), (%Equal.sym(Nat, Nat.sub(p, Sl.Slice.links(two)), 0n, Em.sub.word(two, p, less(p, 128n, hp))) : {Q.Has(Xs(), _) == False{} : Bool}; {==}), h)

def own.clear(o: St.Own) -> S.Yes(Em.Clear(St.Own.cells(o, Nil{}), Xs())):
  match o:
    case St.Own{_, _, _, _, _, _}:
      {==}

def whole.at(+bs: Mm.Buffers, +cs: Mm.Buffers, +e: {W.Size(cs, 1) == W.Size(bs, 1) : Mu()}, h: M.Whole(bs, 1)) -> M.Whole(cs, 1):
  match h:
    case (+n, (a, b)):
      (n, (Equal.trans(Mu(), W.Size(cs, 1), W.Size(bs, 1), Some{n}, e, a), b))

def whole(+l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, p: Put(l, two, bs, cs), h: M.Whole(bs, 1)) -> M.Whole(cs, 1):
  match p:
    case ((_, (a, _)), _):
      whole.at(bs, cs, Gh.size.same(bs, cs, 1, a), h)

# What the machine reads for the report, with the word
# ----------------------------------------------------

def Rp(+l: Nat, +b: Bool, +v: Ru.Vals, +p: U32, +c: Y.Recs, +t: Et.Tail) -> Er.Rep:
  Tl.Rep(l, b, v, p, c, t)

def facts.four(t: Et.Tail, +l: Nat, +two: Nat, +b: Bool, +v: Ru.Vals, +us: Vs(), +p: U32, +c: Y.Recs, h: L.Has.all(V.Un(Er.Rep.vars(Rp(l, b, v, p, c, t), Ln.Start(l, two)), Ln.Areas(Ln.Halves(two))), us)) -> L.Has.all(V.Un(Er.Rep.vars(Rp(l, b, v, p, c, four(t)), Ln.Start(l, two)), Ln.Areas(Ln.Halves(two))), us):
  match t:
    case Et.Tail{_, _, _, _, _, _, _, _, _}:
      h

def told.facts(t: Et.Tail, +l: Nat, +two: Nat, +b: Bool, +v: Ru.Vals, +us: Vs(), +p: U32, +c: Y.Recs, h: L.Has.all(V.Un(Er.Rep.vars(Rp(l, b, v, p, c, t), Ln.Start(l, two)), Ln.Areas(Ln.Halves(two))), us)) -> L.Has.all(V.Un(Ln.Told.facts(Ln.Start(l, two), b), Ln.Areas(Ln.Halves(two))), us):
  match t h:
    case Et.Tail{_, _, _, _, _, _, _, _, _} Tuple{a, Tuple{d, Tuple{e, _}}}:
      (a, (d, (e, Unit{})))

def pieces.four(t: Et.Tail, +l: Nat, +b: Bool, +v: Ru.Vals, +us: Vs(), +ds: Mm.Buffers, +p: U32, +c: Y.Recs, h: {V.Num(Y.Pieces(), Gr.U(l), us, ds) == Some{p} : Mu()}) -> Er.Rep.pieces(Rp(l, b, v, p, c, four(t)), Gr.U(l), us, ds):
  match t:
    case Et.Tail{_, _, _, _, _, _, _, _, _}:
      h

def most.four(t: Et.Tail, +l: Nat, +b: Bool, +v: Ru.Vals, +p: U32, +c: Y.Recs, h: Er.Rep.most(Rp(l, b, v, p, c, t))) -> Er.Rep.most(Rp(l, b, v, p, c, four(t))):
  match t:
    case Et.Tail{_, _, _, _, _, _, _, _, _}:
      h

def own.four(t: Et.Tail, +l: Nat, +b: Bool, +v: Ru.Vals, +p: U32, +c: Y.Recs, +en: U32, +jo: U32, +rd: U32) -> {Tl.Own.new(Rp(l, b, v, p, c, t), en, jo, rd) == Tl.Own.new(Rp(l, b, v, p, c, four(t)), en, jo, rd) : St.Own}:
  match t:
    case Et.Tail{_, _, _, _, _, _, _, _, _}:
      {==}

def has.four(+t: Et.Tail, +i: Nat, +two: Nat, +b: Bool, +v: Ru.Vals, +us: Vs(), +ds: Mm.Buffers, +ds2: Mm.Buffers, +p: U32, +c: Y.Recs, +hi: Gc.Le(2n+i, 64n), +g: Et.Longs(two, ds), +rm: L.Room(us), +lk: S.Link.is(ds2, two, U32.add(G.At.pieces(), Me.Bit(b)), p), +d: Put(1n+i, two, ds, ds2), h: Er.Has(Rp(1n+i, b, v, p, c, t), 1n+i, two, Ln.Halves(two), Gr.U(1n+i), us, ds)) -> Er.Has(Rp(1n+i, b, v, p, c, four(t)), 1n+i, two, Ln.Halves(two), Gr.U(1n+i), us, ds2):
  match h:
    case (a, (_, (+f, e))):
      (most.four(t, 1n+i, b, v, p, c, a), (pieces.four(t, 1n+i, b, v, us, ds2, p, c, Ln.told(G.At.pieces(), us, ds2, two, Ln.Halves(two), Ln.Start(1n+i, two), Gr.U(1n+i), b, p, Ln.halves(two), Ln.fine(two, Et.small(two, ds, g)), rm, told.facts(t, 1n+i, two, b, v, us, p, c, f), lk)), (facts.four(t, 1n+i, two, b, v, us, p, c, f),
        cells(b, Gr.U(1n+i), Tl.Vals.as(v), Tl.Vals.rp(v), U32.to_nat(Ru.Vals.fc(v)), Tl.Vals.sp(v), Tl.Vals.lo(v), p, c, t, 1n+i, two, ds, ds2, hi, but.of(1n+i, two, ds, ds2, d), four.of(1n+i, two, ds, ds2, d), e))))

# The save with the word
# ----------------------

def More.xs() -> Ew.Nats():
  Con{17n, St.Six.xs()}

def six.back(+l: Nat, +two: Nat, +ds: Mm.Buffers, +yb: Mm.Buffers, +ds2: Mm.Buffers, +yb2: Mm.Buffers, +d: Put(l, two, ds, ds2), +y: Put(l, two, yb, yb2), +b: Ew.But(l, St.Six.xs(), two, ds, yb)) -> Ew.But(l, St.Six.xs(), two, ds2, yb2):
  Em.drop(l, 16n, St.Six.xs(), two, Ln.Halves(two), 4, ds2, yb2, Ln.halves(two), four.of(l, two, ds, ds2, d), four.of(l, two, yb, yb2, y), Ew.join(l, Xs(), More.xs(), More.xs(), two, ds2, ds, yb2, {==}, {==}, Ew.back(l, Xs(), two, ds, ds2, but.of(l, two, ds, ds2, d)), Ew.join(l, St.Six.xs(), Xs(), More.xs(), two, ds, yb, yb2, {==}, {==}, b, but.of(l, two, yb, yb2, y))))

def more.on(+l: Nat, +two: Nat, +ds: Mm.Buffers, +yb: Mm.Buffers, +yb2: Mm.Buffers, +y: Put(l, two, yb, yb2), +b: Ew.But(l, St.Six.xs(), two, ds, yb)) -> Ew.But(l, More.xs(), two, ds, yb2):
  Ew.join(l, St.Six.xs(), Xs(), More.xs(), two, ds, yb, yb2, {==}, {==}, b, but.of(l, two, yb, yb2, y))

def saves.four(+t: Et.Tail, +l: Nat, +two: Nat, +b: Bool, +v: Ru.Vals, +us: Vs(), +ds: Mm.Buffers, +yb: Mm.Buffers, +ds2: Mm.Buffers, +yb2: Mm.Buffers, +p: U32, +c: Y.Recs, +en: U32, +jo: U32, +rd: U32, +hl: Gc.Le(1n+l, 64n), +d: Put(l, two, ds, ds2), +y: Put(l, two, yb, yb2), h: Tl.Saves(Rp(l, b, v, p, c, t), en, jo, rd, l, two, us, ds, yb)) -> Tl.Saves(Rp(l, b, v, p, c, four(t)), en, jo, rd, l, two, us, ds2, yb2):
  match h:
    case (a, +b6):
      +o = {Tl.Own.new(Rp(l, b, v, p, c, t), en, jo, rd) : St.Own}
      ((%own.four(t, l, b, v, p, c, en, jo, rd) : V.All(St.Own.cells(_, Nil{}), Ln.Areas(Ln.Halves(two)), Ln.Start(l, two), yb2); Em.all(St.Own.cells(o, Nil{}), l, Xs(), two, Ln.Halves(two), yb, yb2, Ln.halves(two), hl, {==}, own.clear(o), but.of(l, two, yb, yb2, y), a)), six.back(l, two, ds, yb, ds2, yb2, d, y, b6))

# left of ./lanes_end_told.bend, without the run
def left(+r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +l: Nat, +two: Nat, +us: Vs(), +ds: Mm.Buffers, +yb: Mm.Buffers, +cs: Mm.Buffers, +q: U32, +hl: Gc.Le(1n+l, 64n), +hr: Er.Has(r, l, two, Ln.Halves(two), Gr.U(l), us, ds), +s0: {W.Size(yb, 0) == W.Size(ds, 0) : Mu()}, +sy: Sc.Shared.same(yb, ds), a: Tl.Saves(r, en, jo, rd, l, two, us, ds, yb), t: Tl.Tells(r, en, jo, rd, l, two, us, ds, cs, q)) -> Tl.Left(r, Tl.Own.new(r, en, jo, rd), l, two, yb, cs, q):
  match a t:
    case Tuple{+oy, +b6} Tuple{_, Tuple{al, Tuple{+oc, Tuple{hq, Tuple{+bt, Tuple{sz, sh}}}}}}:
      +bk = Er.Rep.bank(r)
      +hv = Ln.halves(two)
      (Em.all(Er.Rep.cells(r), l, St.Six.xs(), two, Ln.Halves(two), ds, yb, hv, hl, {==}, Tl.clear.six(r), b6, Er.cells(r, l, two, Ln.Halves(two), Gr.U(l), us, ds, hr)), (al, (oc, (oy, (Em.link(l, St.Six.xs(), two, Ln.Halves(two), 48n, q, ds, yb, hv, hl, {==}, {==}, b6, hq),
        (Tl.less(bk, l, two, Tl.Own.new(r, en, jo, rd), U32.xor(q, 1), yb, cs, oy, oc, Ew.join(l, St.Six.xs(), Tl.All.xs(bk), Tl.All.xs(bk), two, yb, ds, cs, Tl.in.six(bk), Tl.in.all(bk), Ew.back(l, St.Six.xs(), two, ds, yb, b6), bt)),
          (Equal.trans(Mu(), W.Size(cs, 0), W.Size(ds, 0), W.Size(yb, 0), sz, Equal.sym(Mu(), W.Size(yb, 0), W.Size(ds, 0), s0)), Tl.shared(cs, ds, yb, sh, sy))))))))

# What the lane leaves with the word
# ----------------------------------

def Kept(+i: Nat, +two: Nat, +b: Bool, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +yb2: Mm.Buffers, +w: Nat, +r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +cs: Mm.Buffers, +q: U32) -> Data:
  Gc.And(Gc.And({T.Code(Ef.Front(), Gr.U(1n+i), vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, Ew.But(1n+i, More.xs(), two, ds, yb2)), Gc.And(Gc.And(Ef.Fix(1n+i, two, b, w, us), L.Room(us)), Gc.And(Gc.And(Gc.Le(Shn.Rep.k(r), 8n), Ra.Numbers(r, 1n+i, two, b, us, ds)), Tl.Left(r, Shn.Rep.own(r, en, jo, rd), 1n+i, two, yb2, cs, q))))

def Kepts(+i: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yb2: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), us => Hp.Ex(Mm.Buffers, ds => Hp.Ex(Er.Rep, r => Hp.Ex(U32, en => Hp.Ex(U32, jo => Hp.Ex(U32, rd => Hp.Ex(Mm.Buffers, cs => Hp.Ex(U32, q => Kept(i, two, b, vs, bs, us, ds, yb2, w, r, en, jo, rd, cs, q)))))))))

def shared.back(+a: Mm.Buffers, +b: Mm.Buffers, h: Sc.Shared.same(a, b)) -> Sc.Shared.same(b, a):
  match h:
    case (x, (y, z)):
      (Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(a, 1), Mm.Buffers.at(b, 1), x), (Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(a, 2), Mm.Buffers.at(b, 2), y), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(a, 3), Mm.Buffers.at(b, 3), z)))

def sizes.four(+l: Nat, +two: Nat, +ds: Mm.Buffers, +yb: Mm.Buffers, +ds2: Mm.Buffers, +yb2: Mm.Buffers, +d: Put(l, two, ds, ds2), +y: Put(l, two, yb, yb2), +e: {W.Size(yb, 0) == W.Size(ds, 0) : Mu()}) -> {W.Size(yb2, 0) == W.Size(ds2, 0) : Mu()}:
  Equal.trans(Mu(), W.Size(yb2, 0), W.Size(yb, 0), W.Size(ds2, 0), size.of(l, two, yb, yb2, y), Equal.trans(Mu(), W.Size(yb, 0), W.Size(ds, 0), W.Size(ds2, 0), e, Equal.sym(Mu(), W.Size(ds2, 0), W.Size(ds, 0), size.of(l, two, ds, ds2, d))))

def shares.four(+l: Nat, +two: Nat, +ds: Mm.Buffers, +yb: Mm.Buffers, +ds2: Mm.Buffers, +yb2: Mm.Buffers, +d: Put(l, two, ds, ds2), +y: Put(l, two, yb, yb2), +e: Sc.Shared.same(yb, ds)) -> Sc.Shared.same(yb2, ds2):
  Re.shared.trans(yb2, yb, ds2, shared.of(l, two, yb, yb2, y), Re.shared.trans(yb, ds, ds2, e, shared.back(ds2, ds, shared.of(l, two, ds, ds2, d))))

def kept.told(+t: Et.Tail, +i: Nat, +two: Nat, +b: Bool, +w: Nat, +v: Ru.Vals, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +yb: Mm.Buffers, +ds2: Mm.Buffers, +yb2: Mm.Buffers, +p: U32, +c: Y.Recs, +en: U32, +jo: U32, +rd: U32, +hi: Gc.Le(2n+i, 64n), +e: {T.Code(Ef.Front(), Gr.U(1n+i), vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, +f: Ef.Fix(1n+i, two, b, w, us), +rm: L.Room(us), +hk: Gc.Le(Shn.Rep.k(Rp(1n+i, b, v, p, c, four(t))), 8n), +nu: Ra.Numbers(Rp(1n+i, b, v, p, c, four(t)), 1n+i, two, b, us, ds),
  +d: Put(1n+i, two, ds, ds2), +y: Put(1n+i, two, yb, yb2), +hr: Er.Has(Rp(1n+i, b, v, p, c, four(t)), 1n+i, two, Ln.Halves(two), Gr.U(1n+i), us, ds2), +s0: {W.Size(yb, 0) == W.Size(ds, 0) : Mu()}, +sy: Sc.Shared.same(yb, ds), +b6: Ew.But(1n+i, St.Six.xs(), two, ds, yb), +sv: Tl.Saves(Rp(1n+i, b, v, p, c, four(t)), en, jo, rd, 1n+i, two, us, ds2, yb2), x: Hp.Ex(Mm.Buffers, cs => Hp.Ex(U32, q => Tl.Tells(Rp(1n+i, b, v, p, c, four(t)), en, jo, rd, 1n+i, two, us, ds2, cs, q)))) -> Kepts(i, two, b, w, vs, bs, yb2):
  match x:
    case (+cs, (+q, t2)):
      +r = {Rp(1n+i, b, v, p, c, four(t)) : Er.Rep}
      (us, (ds, (r, (en, (jo, (rd, (cs, (q, ((e, more.on(1n+i, two, ds, yb, yb2, y, b6)), ((f, rm), ((hk, nu), (%Ra.own.same(r, en, jo, rd) : Tl.Left(r, _, 1n+i, two, yb2, cs, q); left(r, en, jo, rd, 1n+i, two, us, ds2, yb2, cs, q, hi, hr, sizes.four(1n+i, two, ds, yb, ds2, yb2, d, y, s0), shares.four(1n+i, two, ds, yb, ds2, yb2, d, y, sy), sv, t2)))))))))))))

def but.six(+r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +l: Nat, +two: Nat, +us: Vs(), +ds: Mm.Buffers, +yb: Mm.Buffers, h: Tl.Saves(r, en, jo, rd, l, two, us, ds, yb)) -> Ew.But(l, St.Six.xs(), two, ds, yb):
  match h:
    case (_, b):
      b

# the word of the pieces, which the first lane has
def first.link(+i: Nat, +xs: Ew.Nats(), +two: Nat, +b: Bool, +p: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +h: Ew.But(1n+i, xs, two, bs, cs), lk: S.Link.is(bs, two, U32.add(G.At.pieces(), Me.Bit(b)), p)) -> S.Link.is(cs, two, U32.add(G.At.pieces(), Me.Bit(b)), p):
  +k = {J.Place(b) : Nat}
  %Equal.sym(U32, U32.add(G.At.pieces(), Me.Bit(b)), Gr.U(k), J.place.is(b)) : S.Link.is(cs, two, _, p)
  Ho.stay(two, bs, cs, k, p, J.away(i, xs, two, bs, cs, Nat.add(Sl.Slice.links(two), k), Sl.link.word(two, k, J.place.low(b)), h), (%J.place.is(b) : S.Link.is(bs, two, _, p); lk))

def kept.reads(+i: Nat, +two: Nat, +b: Bool, +w: Nat, +v: Ru.Vals, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +ds2: Mm.Buffers, +yb2: Mm.Buffers, +hi: Gc.Le(2n+i, 64n), +e: {T.Code(Ef.Front(), Gr.U(1n+i), vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, +e2: {T.Code(Ef.Rest(), Gr.U(1n+i), us, ds) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +f: Ef.Fix(1n+i, two, b, w, us), +rm: L.Room(us), +g: Et.Longs(two, ds), +has: Ru.Vals.has(v, us), +le: Gc.Le(U32.to_nat(Ru.Vals.fc(v)), 8n), +d: Put(1n+i, two, ds, ds2), +y: Put(1n+i, two, yb, yb2),
  x: Hp.Ex(U32, p => Tl.Reads(1n+i, two, b, v, us, ds, p))) -> Kepts(i, two, b, w, vs, bs, yb2):
  match x:
    case (+p, (+a, (+c, (+t, +hr)))):
      +l = {1n+i : Nat}
      +r = {Rp(l, b, v, p, c, t) : Er.Rep}
      +r2 = {Rp(l, b, v, p, c, four(t)) : Er.Rep}
      +en = Tl.Vals.en(v)
      +jo = Tl.Vals.jo(v)
      +rd = Tl.Vals.rd(v)
      +g2 = {Et.longs.move(two, ds, ds2, size.of(l, two, ds, ds2, d), g) : Et.Longs(two, ds2)}
      +sv = {Tl.saves(r, en, jo, rd, l, two, us, ds, yv, yb, hi, g, rm, hr, Ra.more(t, l, two, b, w, v, us, p, c, f, has), e2) : Tl.Saves(r, en, jo, rd, l, two, us, ds, yb)}
      +hr2 = {has.four(t, i, two, b, v, us, ds, ds2, p, c, hi, g, rm, first.link(i, Xs(), two, b, p, ds, ds2, but.of(l, two, ds, ds2, d), a), d, hr) : Er.Has(r2, l, two, Ln.Halves(two), Gr.U(l), us, ds2)}
      kept.told(t, i, two, b, w, v, vs, bs, us, ds, yb, ds2, yb2, p, c, en, jo, rd, hi, e, f, rm, Ra.most(four(t), l, b, v, p, c, le), Ra.numbers(four(t), l, two, b, v, us, ds, p, c, has, a), d, y, hr2, Sz.sizes(Ef.Rest(), 0, {==})(Gr.U(l))(us)(ds)(yv)(yb)(e2),
        (Dr.dry(Ef.Rest(), 1, {==})(Gr.U(l))(us)(ds)(yv)(yb)(e2), (Dr.dry(Ef.Rest(), 2, {==})(Gr.U(l))(us)(ds)(yv)(yb)(e2), Dr.dry(Ef.Rest(), 3, {==})(Gr.U(l))(us)(ds)(yv)(yb)(e2))), but.six(r, en, jo, rd, l, two, us, ds, yb, sv), saves.four(t, l, two, b, v, us, ds, yb, ds2, yb2, p, c, en, jo, rd, hi, d, y, sv), Tl.tells(r2, en, jo, rd, l, two, us, ds2, hi, g2, rm, hr2, Ra.more(four(t), l, two, b, w, v, us, p, c, f, has)))

def few.back(+l: Nat, +two: Nat, +yb: Mm.Buffers, +yb2: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +y: Put(l, two, yb, yb2), h: Ru.Few(l, two, yb2)) -> Ru.Few(l, two, yb):
  match h:
    case (+x, (a, b)):
      (x, (mv(1n, 44, x, l, two, yb2, yb, hl, {==}, Ew.back(l, Xs(), two, yb, yb2, but.of(l, two, yb, yb2, y)), a), b))

def kept.vals(+i: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +ds2: Mm.Buffers, +yb2: Mm.Buffers, +hi: Gc.Le(2n+i, 64n), +e: {T.Code(Ef.Front(), Gr.U(1n+i), vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, +e2: {T.Code(Ef.Rest(), Gr.U(1n+i), us, ds) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +f: Ef.Fix(1n+i, two, b, w, us), +rm: L.Room(us), +g: Et.Longs(two, ds), +y: Put(1n+i, two, yb, yb2), +few: Ru.Few(1n+i, two, yb), d: Did(1n+i, two, Gr.U(1n+i), us, ds, ds2), x: Hp.Ex(Ru.Vals, v => Ru.Vals.has(v, us))) -> Kepts(i, two, b, w, vs, bs, yb2):
  match d x:
    case Tuple{_, +d} Tuple{+v, +has}:
      +le = {Ru.few(1n+i, two, b, w, v, us, ds, yv, yb, hi, g, rm, f, e2, few, has) : Gc.Le(U32.to_nat(Ru.Vals.fc(v)), 8n)}
      kept.reads(i, two, b, w, v, vs, bs, us, ds, yv, yb, ds2, yb2, hi, e, e2, f, rm, g, has, le, d, y, Tl.reads(1n+i, two, b, w, v, us, ds, hi, g, rm, f, has, le))

def kept.at(+i: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +yb2: Mm.Buffers, +hi: Gc.Le(2n+i, 64n), +e: {T.Code(Ef.Front(), Gr.U(1n+i), vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, +e2: {T.Code(Ef.Rest(), Gr.U(1n+i), us, ds) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +f: Ef.Fix(1n+i, two, b, w, us), +rm: L.Room(us), +g: Et.Longs(two, ds), +y: Put(1n+i, two, yb, yb2), +few: Ru.Few(1n+i, two, yb), x: Hp.Ex(Mm.Buffers, ds2 => Did(1n+i, two, Gr.U(1n+i), us, ds, ds2))) -> Kepts(i, two, b, w, vs, bs, yb2):
  match x:
    case (+ds2, +d):
      kept.vals(i, two, b, w, vs, bs, us, ds, yv, yb, ds2, yb2, hi, e, e2, f, rm, g, y, few, d, Ru.vals(us, rm))

def kept.of(+i: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +yb2: Mm.Buffers, +hi: Gc.Le(2n+i, 64n), +y: Put(1n+i, two, yb, yb2), +few: Ru.Few(1n+i, two, yb2), x: Hp.Ex(Vs(), us => Hp.Ex(Mm.Buffers, ds => Ru.Middle(1n+i, two, b, w, vs, bs, yv, yb, us, ds)))) -> Kepts(i, two, b, w, vs, bs, yb2):
  match x:
    case (+us, (+ds, (+e, (+e2, (+f, (+rm, +g)))))):
      kept.at(i, two, b, w, vs, bs, us, ds, yv, yb, yb2, hi, e, e2, f, rm, g, y, few.back(1n+i, two, yb, yb2, hi, y, few), put(1n+i, two, b, w, Gr.U(1n+i), us, ds, hi, rm, g, f))

# The end
# -------

def Ended(+i: Nat, +two: Nat, +r: Bool, +w: Nat, +yb: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Gc.And(Gc.And(As.Ended(1n+i, r, two, yb, z), Gc.And(X.Took(yb, z, two, 1n+i, w), As.Threes(1n+i, two, yb, z))), Hp.Ex(Er.Rep, q => Hp.Ex(U32, en => Hp.Ex(U32, jo => Hp.Ex(U32, rd => Hp.Ex(Mm.Buffers, cs => He.Knows(q, en, jo, rd, i, two, r, yb, cs, z)))))))

def first.back(+i: Nat, +two: Nat, +b: Bool, +p: U32, +ds: Mm.Buffers, +yb: Mm.Buffers, +h: Ew.But(1n+i, More.xs(), two, ds, yb), lk: S.Link.is(ds, two, U32.add(G.At.pieces(), Me.Bit(b)), p)) -> S.Link.is(yb, two, U32.add(G.At.pieces(), Me.Bit(b)), p):
  first.link(i, More.xs(), two, b, p, ds, yb, h, lk)

def reads(+i: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +hi: Gc.Le(2n+i, 64n), +e: {T.Code(Ef.Front(), Gr.U(1n+i), vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, +b6: Ew.But(1n+i, More.xs(), two, ds, yb), +sv: La.Saved(r, en, jo, rd, 1n+i, two, yb), nu: Ra.Numbers(r, 1n+i, two, b, us, ds), va: J.Vars.helper(i, two, b, w, vs, bs)) -> Ot.Reads(r, en, jo, rd, i, two, yb):
  match nu va:
    case Tuple{Tuple{+eb, +me}, Tuple{Tuple{_, +hy}, +lk}} Tuple{+rm, Tuple{+g, Tuple{+fx, Tuple{+wo, +lc}}}}:
      +p = {La.Rep.p(r) : U32}
      (sv, (me, (J.lo.is(i, two, b, w, vs, bs, us, ds, p, La.Rep.lo(r), hi, rm, g, fx, e, hy, lk, wo, lc), (%Equal.sym(Bool, Er.Rep.bank(r), b, eb) : S.Link.is(yb, two, U32.add(G.At.pieces(), Me.Bit(_)), p); first.back(i, two, b, p, ds, yb, b6, lk)))))

def ended.of(+i: Nat, +two: Nat, +r: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +cs: Mm.Buffers, +k: U32, +hi: Gc.Le(2n+i, 64n), +g: Et.Longs(two, yb), +wh: M.Whole(yb, 1), +va: J.Vars.helper(i, two, Bool.not(r), w, vs, bs), +e: {T.Code(Ef.Front(), Gr.U(1n+i), vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, +b6: Ew.But(1n+i, More.xs(), two, ds, yb), +hk: Gc.Le(Shn.Rep.k(q), 8n), +nu: Ra.Numbers(q, 1n+i, two, Bool.not(r), us, ds), h: Re.Left(q, Shn.Rep.own(q, en, jo, rd), 1n+i, two, Bool.not(r), yb, cs, k), x: Hp.Ex(Mm.Buffers, z => Co.Counted(1n+i, two, Er.Vars(q, Ln.Halves(two), us), cs, z))) -> Hp.Ex(Mm.Buffers, z => Ended(i, two, r, w, yb, z)):
  match h x:
    case Tuple{+ce, Tuple{+af, Tuple{+s1, Tuple{+ow, Tuple{+s0, Tuple{+bt, Tuple{+sz, +sh}}}}}}} Tuple{+z, Tuple{_, Tuple{+bn, Tuple{+sz2, +sh2}}}}:
      +l = {1n+i : Nat}
      +b = {Bool.not(r) : Bool}
      +sm = {Et.small(two, yb, g) : Sw.Small(two)}
      +gc = {Et.longs.move(two, yb, cs, sz, g) : Et.Longs(two, cs)}
      +sy = {Equal.trans(Mu(), W.Size(z, 0), W.Size(cs, 0), W.Size(yb, 0), sz2, sz) : {W.Size(z, 0) == W.Size(yb, 0) : Mu()}}
      +bz = {Ew.join(l, Ne.Two(b), Nil{}, Ne.Two(b), two, yb, cs, z, Re.in.two(b), Re.none.in(b), bt, bn) : Ew.But(l, Ne.Two(b), two, yb, z)}
      +an = {(%He.twice(r) : As.Ended(l, _, two, yb, z); Ne.other(l, b, two, yb, z, sm, sy, Re.shared.trans(z, cs, yb, sh2, sh), bz)) : As.Ended(l, r, two, yb, z)}
      +sl = {Re.slot.keep(l, two, 48n, U32.xor(k, 1), cs, z, Em.same(l, Nil{}, two, cs, z, Nat.add(Sl.Slice.links(two), 48n), hi, Sl.link.word(two, 48n, {==}), {==}, bn), s1) : Bt.Slot.is(z, two, l, 48n, U32.xor(k, 1))}
      (z, ((an, ((Ba.own(64n, l, r, two, k, yb, z, {==}, an, s0, sl), Ba.classes(6n, i, r, two, w, yb, z, {==}, an)), Re.threes(l, two, b, yb, z, hi, bz))), (q, (en, (jo, (rd, (cs, ((sm, (hi, (wh, Re.bank.of(q, l, two, b, us, ds, nu)))), (reads(i, two, b, w, vs, bs, yb, us, ds, q, en, jo, rd, hi, e, b6, (hk, (ce, ow)), nu, va), (af, (sz2, (Cc.five.other(5n, l, two, Bool.not(b), cs, z, hi, {==}, bn), Re.view(l, two, cs, hi, gc)))))))))))))

def ended.kept(+i: Nat, +two: Nat, +r: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +hi: Gc.Le(2n+i, 64n), +g: Et.Longs(two, yb), +wh: M.Whole(yb, 1), +va: J.Vars.helper(i, two, Bool.not(r), w, vs, bs), h: Kepts(i, two, Bool.not(r), w, vs, bs, yb)) -> Hp.Ex(Mm.Buffers, z => Ended(i, two, r, w, yb, z)):
  match h:
    case (+us, (+ds, (+q, (+en, (+jo, (+rd, (+cs, (+k, ((+e, +b6), ((+f, +rm), ((+hk, +nu), +le))))))))))):
      +b = {Bool.not(r) : Bool}
      +eb = {Re.bank.of(q, 1n+i, two, b, us, ds, nu) : {Er.Rep.bank(q) == b : Bool}}
      +o = {Shn.Rep.own(q, en, jo, rd) : St.Own}
      +lt = {Re.left(q, o, 1n+i, two, b, yb, cs, k, eb, le) : Re.Left(q, o, 1n+i, two, b, yb, cs, k)}
      ended.of(i, two, r, w, vs, bs, yb, us, ds, q, en, jo, rd, cs, k, hi, g, wh, va, e, b6, hk, nu, lt, Co.counted(1n+i, two, b, w, Er.Vars(q, Ln.Halves(two), us), cs, K.le.of_zero(i), hi, Et.longs.move(two, yb, cs, Re.size.of(q, o, 1n+i, two, b, yb, cs, k, lt), g), L.room.puts(V.Un(R.State.us(Er.Rep.after(q)), Ln.Areas(Ln.Halves(two))), us, rm), Va.fix(q, 1n+i, two, b, w, us, rm, Va.fixes(1n+i, two, b, w, us, f))))

# LEMMA. The save leaves yb, and the word is put in yb2
def ended(+i: Nat, +two: Nat, +r: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +yb2: Mm.Buffers, +hi: Gc.Le(2n+i, 64n), +g: Et.Longs(two, yb2), +wh: M.Whole(yb2, 1), +va: J.Vars.helper(i, two, Bool.not(r), w, vs, bs), +fx: Ef.Fix(1n+i, two, Bool.not(r), w, vs), +en: Le.Enough(vs), +rn: {T.Code(Lane.Save.code(), Gr.U(1n+i), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +y: Put(1n+i, two, yb, yb2), +few: Ru.Few(1n+i, two, yb2)) -> Hp.Ex(Mm.Buffers, z => Ended(i, two, r, w, yb2, z)):
  ended.kept(i, two, r, w, vs, bs, yb2, hi, g, wh, va, kept.of(i, two, Bool.not(r), w, vs, bs, yv, yb, yb2, hi, y, few, Ru.middle(1n+i, two, Bool.not(r), w, vs, bs, yv, yb, en, fx, Et.longs.move(two, yb2, yb, Equal.sym(Mu(), W.Size(yb2, 0), W.Size(yb, 0), size.of(1n+i, two, yb, yb2, y)), g), rn)))
