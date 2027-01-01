# All that the first lane away has at the start of its pass
# =========================================================
#
# Seen of ./lanes_left_law.bend, in the words that the parts of the pass ask for. us: the buffers as the state of the program has them, after the lane saved its entries.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/start_text.bend as Y
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_begin.bend as Ab
import ./lanes_away_loaded.bend as Ad
import ./lanes_away_opened.bend as Ao
import ./lanes_away_saves.bend as As
import ./lanes_away_state.bend as Ap
import ./lanes_away_words.bend as Aw
import ./lanes_enter_way.bend as Ew
import ./lanes_first_vars.bend as Fv
import ./lanes_home_kept.bend as Hk
import ./lanes_lane.bend as La
import ./lanes_lane_sets.bend as Ls
import ./lanes_left_given.bend as Lg
import ./lanes_left_law.bend as Ll
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_owner_has.bend as Ho
import ./lanes_state.bend as S

def Xs() -> Data:
  List<&2, U32>

# The boards: the lane reads them, for the mode is the one of many lanes
# ----------------------------------------------------------------------

def sees(+two: Nat, +vs: Xs(), +bs: Mm.Buffers, +r: L.Room(vs), +sm: Sw.Small(two), +ba: Bt.Vars.has(vs, G.Base(), 0), +hm: Bt.Vars.has(vs, G.Mode(), G.Mode.many())) -> {La.Is(La.Sees(0n), 0, Me.St{vs, bs}) == True{} : Bool}:
  %Equal.sym(U32, La.Ask(La.Sees(0n), 0, Me.St{vs, bs}), 1, Ew.value(La.Sees(0n), 0, vs, bs, 1, r,
    R.value(La.Sees(0n), 0, Nil{}, vs, [V.Fact{G.Base(), A.Num{0}}, V.Fact{G.Mode(), A.Num{G.Mode.many()}}], Nil{}, bs, Y.Areas(two), 0, A.Num{1}, r, Ln.fine(two, sm), ((ba, (hm, Unit{})), ({==}, (ba, Unit{}))), {==}))) : {U32.is_ne(_, 0) == True{} : Bool}
  {==}

def Board(+w: Nat, +w0: Nat, +r: U32, +e: U32, +two: Nat, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(Xs(), xs => Gc.And(N.Shows(xs, bs, two, N.Other(r), e), Gc.And({List.length(&2, U32, xs) == Nat.min(w, w0) : Nat}, Bt.Board.read(vs, xs))))

def boarded(+t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +s: {La.Is(La.Sees(0n), 0, Me.St{vs, bs}) == True{} : Bool}, h: La.Boarded(Ao.At(t, d, w0, most, a, j, b0), Me.St{vs, bs})) -> Board(M.Turn.w(t), w0, La.Turn.r(t), La.Turn.e(t), M.Turn.two(t), vs, bs):
  match h:
    case Inl{+n}:
      K.ff(Board(M.Turn.w(t), w0, La.Turn.r(t), La.Turn.e(t), M.Turn.two(t), vs, bs), Equal.trans(Bool, False{}, La.Is(La.Sees(0n), 0, Me.St{vs, bs}), True{}, Equal.sym(Bool, La.Is(La.Sees(0n), 0, Me.St{vs, bs}), False{}, n), s))
    case Inr{Tuple{+xs, Tuple{+sh, Tuple{+ln, Tuple{+br, _}}}}}:
      (xs, (sh, (ln, br)))

# The words
# ---------

def epoch(+two: Nat, +bs: Mm.Buffers, +e: U32, +sm: Sw.Small(two), h: N.Lane.link(bs, two, 0n, G.At.epoch(), e)) -> S.Link.is(bs, two, G.At.epoch(), e):
  match h:
    case Tuple{+v, Tuple{+vw, +l}}:
      Aw.seen(two, bs, v, U32.to_nat(G.At.epoch()), G.At.epoch(), e, sm, vw, {==}, l)

def first(+two: Nat, +bs: Mm.Buffers, +sm: Sw.Small(two), h: N.Lane.link(bs, two, 0n, 17, 0)) -> S.Link.is(bs, two, 17, 0):
  match h:
    case Tuple{+v, Tuple{+vw, +l}}:
      Aw.seen(two, bs, v, 17n, 17, 0, sm, vw, {==}, l)

def lost(+t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +sm: Sw.Small(N.Turn.two(t)), h: La.Loaded(Ao.At(t, d, w0, most, a, j, b0), Me.St{vs, bs})) -> Gc.Alt(La.Stays(La.Loads.code(), 0, Me.St{vs, bs}), Ad.Zero(N.Turn.two(t), vs, bs)):
  match h:
    case Inl{+x}:
      Inl{x}
    case Inr{Tuple{+l, +more}}:
      Inr{(first(N.Turn.two(t), bs, sm, l), more)}

def answered(+two: Nat, +bs: Mm.Buffers, h: M.Ready(0n, two, bs)) -> M.Answered(two, bs):
  match h:
    case Inl{+n}:
      K.ff(M.Answered(two, bs), n)
    case Inr{+a}:
      a

def asks.of(+two: Nat, +bs: Mm.Buffers, +us: Mm.Buffers, +sm: Sw.Small(two), +wr: Aw.Wrote(two, bs, us), h: N.Asks.now(us, two)) -> N.Asks.now(bs, two):
  match h:
    case Tuple{+x, Tuple{+l, +lt}}:
      (x, (Aw.link(two, bs, us, G.At.asks(), x, sm, {==}, wr, l), lt))

def asks(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +us: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +wr: Aw.Wrote(N.Prog.two(g), bs, us), h: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us)) -> N.Asks.now(bs, N.Prog.two(g)):
  match h:
    case (+cs, (+m, (+p, (+k, (+c, (hd, ((_, (_, (_, (_, ((((_, rt), _), (lm, _))))))), (_, bk)))))))):
      asks.of(N.Prog.two(g), bs, us, sm, wr, K.p2.fst(N.Asks.now(us, N.Prog.two(g)), Gc.And(N.Class.now(us, N.Prog.two(g)), Gc.And(N.Less.now(us, N.Prog.two(g)), N.Used.now(us, N.Prog.two(g)))), rt))

# STATEMENT
# ---------

# what does not speak of the entries
def Before(+two: Nat, +w: Nat, +w0: Nat, +r: U32, +e: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs()) -> Data:
  Gc.And(Gc.And(Gc.And(Hk.Long(two, bs), Le.Enough(vs)), Gc.And(N.Asks.now(bs, two), M.Answered(two, bs))), Gc.And(S.Link.is(bs, two, G.At.epoch(), e), Gc.And(N.Shows(xs, bs, two, N.Other(r), e), Gc.And({List.length(&2, U32, xs) == Nat.min(w, w0) : Nat}, Bt.Board.read(vs, xs)))))

# the words of the state, for the entries m, jo, se, rd, fc and rp of the variables
def Words(+two: Nat, +w: Nat, +w0: Nat, +r: U32, +e: U32, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers, +xs: Xs(), +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32) -> Data:
  Gc.And(Gc.And(Ad.Got(two, vs, bs, m, jo, se, rd, fc, rp), As.Same(two, us, U32.from_nat(m), jo, se, rd, fc, rp)), Before(two, w, w0, r, e, vs, bs, xs))

def Known(t: N.Turn, +w0: Nat, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers) -> Data:
  match t:
    case N.Turn{+g, _, _, +r, +e, +w}:
      Hp.Ex(Xs(), xs => Hp.Ex(Nat, m => Hp.Ex(U32, jo => Hp.Ex(U32, se => Hp.Ex(U32, rd => Hp.Ex(U32, fc => Hp.Ex(U32, rp => Words(N.Prog.two(g), w, w0, r, e, vs, bs, us, xs, m, jo, se, rd, fc, rp))))))))

def All(+t: N.Turn, +w0: Nat, +a: S.All, +j: N.Far, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, us => Gc.And(Ao.Opened(Some{j}, t, w0, a, vs, bs, us), Known(t, w0, vs, bs, us)))

def known.of(+two: Nat, +w: Nat, +w0: Nat, +r: U32, +e: U32, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +gv: Lg.Given(two, w, bs), +rm: L.Room(vs), +sm: Sw.Small(two), +ow: L.Has.all(Fv.Own(two), vs), +run: {La.Does(La.Kept.code(), 0, Me.St{vs, bs}) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, +lg: Hk.Long(two, bs), +eh: Le.Enough(vs), +ak: N.Asks.now(bs, two), +an: M.Answered(two, bs), +ep: S.Link.is(bs, two, G.At.epoch(), e), l: Ad.Gots(two, vs, bs), b: Board(w, w0, r, e, two, vs, bs)) ->
    Hp.Ex(Xs(), xs => Hp.Ex(Nat, m => Hp.Ex(U32, jo => Hp.Ex(U32, se => Hp.Ex(U32, rd => Hp.Ex(U32, fc => Hp.Ex(U32, rp => Words(two, w, w0, r, e, vs, bs, N.Started(two, ds), xs, m, jo, se, rd, fc, rp)))))))):
  match l b:
    case Tuple{+m, Tuple{+jo, Tuple{+se, Tuple{+rd, Tuple{+fc, Tuple{+rp, Tuple{+lo, +alt}}}}}}} Tuple{+xs, Tuple{+sh, Tuple{+ln, +br}}}:
      (xs, (m, (jo, (se, (rd, (fc, (rp, (((lo, alt), As.saves(two, w, vs, bs, ws, ds, m, jo, se, rd, fc, rp, gv, rm, sm, ow, lo, run)), (((lg, eh), (ak, an)), (ep, (sh, (ln, br))))))))))))

def all.of(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +run: {La.Does(La.Kept.code(), 0, Me.St{vs, bs}) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, +lo: La.Loaded(Ao.At(N.Turn{g, q, s, r, e, w}, d, w0, most, a, j, b0), Me.St{vs, bs}), +bo: La.Boarded(Ao.At(N.Turn{g, q, s, r, e, w}, d, w0, most, a, j, b0), Me.St{vs, bs}), +ep: N.Lane.link(bs, N.Prog.two(g), 0n, G.At.epoch(), e), +ft: M.Fits(d, N.Prog.two(g), w, bs), +rd: M.Ready(0n, N.Prog.two(g), bs), +op: Ao.Opened(Some{j}, N.Turn{g, q, s, r, e, w}, w0, a, vs, bs, N.Started(N.Prog.two(g), ds)), +eh: Le.Enough(vs),
    h: Ao.Opened(Some{j}, N.Turn{g, q, s, r, e, w}, w0, a, vs, bs, N.Started(N.Prog.two(g), ds))) -> All(N.Turn{g, q, s, r, e, w}, w0, a, j, vs, bs):
  match h:
    case (+tn, (+pk, (+cl, (+gr, (((+rm, (+gv, _)), ((_, (Tuple{+me, Tuple{+ba, +ow}}, (_, (Tuple{+bk, Tuple{+mo, +mv}}, _)))), _)), (_, (+wr, +pa))))))):
      +two = N.Prog.two(g)
      +sm = {Ab.small(two, w, bs, gv) : Sw.Small(two)}
      (N.Started(two, ds), (op, known.of(two, w, w0, r, e, vs, bs, ws, ds, gv, rm, sm, (me, (ba, ow)), run, Ab.long(two, w, d, bs, ft), eh, asks(Some{j}, g, q, s, r, e, w, w0, a, bs, N.Started(two, ds), sm, wr, pa), answered(two, bs, rd), epoch(two, bs, e, sm, ep), Ad.loaded(two, w, vs, bs, gv, rm, sm, (me, (ba, ow)), lost(N.Turn{g, q, s, r, e, w}, d, w0, most, a, j, b0, vs, bs, sm, lo)), boarded(N.Turn{g, q, s, r, e, w}, d, w0, most, a, j, b0, vs, bs, sees(two, vs, bs, rm, sm, ba, mo), bo))))

# LEMMA
def all(+t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +way: {La.Way.of(Ao.At(t, d, w0, most, a, j, b0), Me.St{vs, bs}) == La.Way.away{} : La.Way}, h: Ll.Seen(Ao.At(t, d, w0, most, a, j, b0), Me.St{vs, bs})) -> All(t, w0, a, j, vs, bs):
  match t way h:
    case N.Turn{+g, +q, +s, +r, +e, +w} +way Tuple{Tuple{Tuple{+st, Tuple{+ru, Tuple{_, Tuple{+ea, +z}}}}, Tuple{+kn, Tuple{+lo, Tuple{+bo, Tuple{_, Tuple{+ep, Tuple{+ft, +rd}}}}}}}, Tuple{Me.St{+ws, +ds}, Tuple{+run, Tuple{+wi, _}}}}:
      +two = N.Prog.two(g)
      +rm = {Ho.room(N.Turn{g, q, s, r, e, w}, d, w0, most, a, j, b0, vs, bs, kn) : L.Room(vs)}
      +gv = {Lg.given(d, two, w, bs, ft) : Lg.Given(two, w, bs)}
      +op = {Ao.opened.on(g, q, s, r, e, w, d, w0, most, a, j, b0, vs, bs, ws, ds, rm, gv, way, st, ru, ea, z, run, wi, gv, Ao.known(two, w, bs, gv), kn) : Ao.Opened(Some{j}, N.Turn{g, q, s, r, e, w}, w0, a, vs, bs, N.Started(two, ds))}
      all.of(g, q, s, r, e, w, d, w0, most, a, j, b0, vs, bs, ws, ds, run, lo, bo, ep, ft, rd, op, Ho.room.of(N.Turn{g, q, s, r, e, w}, d, w0, most, a, j, b0, vs, bs, kn), op)
