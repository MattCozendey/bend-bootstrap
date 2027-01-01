# A lane from 1 on has its turn and no task changes
# =================================================
#
# ./lanes_decide_counts.bend and ./lanes_decide_rests.bend, put together for a lane 1 + k whose pass only saves. LEMMA begun: its offers that others take are given, and the state is whole but for the lane. LEMMA closes: with what the
# save leaves of its slice and of its tasks the state is whole again.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_boards.bend as B
import ./lanes_calm.bend as Cm
import ./lanes_counted.bend as C
import ./lanes_counted_proof.bend as Cp
import ./lanes_decide_counts.bend as Dc
import ./lanes_decide_rests.bend as Dr
import ./lanes_give.bend as Gv
import ./lanes_inside_on.bend as Io
import ./lanes_lane.bend as La
import ./lanes_lane_call.bend as Lc
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_open.bend as O
import ./lanes_reads.bend as Lr
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_boards.bend as Rb
import ./lanes_rest_clear.bend as Rc
import ./lanes_rest_others.bend as Ro
import ./lanes_rest_whole.bend as Wh
import ./lanes_rests_first.bend as F
import ./lanes_rests_slice.bend as Ms
import ./lanes_rests_slot.bend as Mw
import ./lanes_state.bend as S
import ./lanes_echo_half.bend as Eh

def Xs() -> Data:
  List<&2, U32>

def Tasks() -> Data:
  List<&2, S.Task>

def Nats() -> Data:
  List<&2, Nat>

def T(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat) -> N.Turn:
  N.Turn{g, q, s, r, e, w}

# The boards of the last dispatch
# -------------------------------

def words.of(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +w0: Nat, +ts: Tasks(), +bs: Mm.Buffers, h: Hp.Ex(Xs(), xs => Gc.And({List.length(&2, U32, xs) == Nat.min(w, w0) : Nat}, Gc.And(N.Shows(xs, bs, N.Prog.two(g), N.Other(r), e), B.All.seen(xs, 0n, e, ts, bs, N.Prog.two(g), U32.is_eq(N.Other(r), 1)))))) -> Hp.Ex(Xs(), xs => C.Boards(xs, g, r, e, w, w0, bs)):
  match h:
    case Tuple{+xs, Tuple{+a, Tuple{+b, _}}}:
      (xs, (b, a))

# LEMMA. They are one list of words, whether the lane reads them or not
def words(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +o: Nat, +ts: Tasks(), +bs: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +lt: S.Yes(U32.is_lt(r, 2)), h: N.Read.now(T(g, q, s, r, e, w), o, w0, ts, bs)) -> Hp.Ex(Xs(), xs => C.Boards(xs, g, r, e, w, w0, bs)):
  match h:
    case Tuple{_, Tuple{_, Tuple{+ts0, Tuple{+bo, _}}}}:
      +two = N.Prog.two(g)
      +ot = {Rb.other(r, lt) : S.Yes(U32.is_lt(N.Other(r), 2))}
      words.of(g, r, e, w, w0, ts0, bs, B.boards()(bs)(two)(N.Other(r))(e)(ts0)(Nat.min(w, w0))(sm)(ot)(O.boards.less(Nat.min(w, w0), w0, bs, two, N.Other(r), e, ts0, O.min.r(w, w0), bo)))

# The turn begins
# ---------------

def Given(+xs: Xs(), +k: Nat, +a: S.All) -> S.All:
  Gv.All.give(1n+k, As.Gives(xs, 1n+k), a)

def One(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +k: Nat, +b: S.All, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32) -> Data:
  Lr.One(k, T(g, q, s, r, e, w), g, e, 2n+k, N.All.tasks(b), S.Said.ids(N.All.said(b)), cs, bs, p, n, c)

def Begun(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +k: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +n: U32, +c: U32, +xs: Xs()) -> Data:
  Gc.And(Dc.Out(ix, g, q, s, r, e, w, w0, 1n+k, Given(xs, k, a), cs, bs, m, p, n, c), One(g, q, s, r, e, w, k, Given(xs, k, a), cs, bs, p, n, c))

# what the turn needs of the host
def Sizes(+g: N.Prog, +r: U32, +w: Nat, +k: Nat, +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.Le(2n+k, w), Gc.Le(w, N.Lanes.most())), Gc.And(S.Yes(U32.is_lt(r, 2)), Gc.And(M.Whole(bs, 1), Sw.Small(N.Prog.two(g)))))

def one.at(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +k: Nat, +b: S.All, +us: Tasks(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, +l64: Gc.Le(2n+k, 64n), h: C.Now(ix, g, q, s, r, e, w, 2n+k, w0, b, us, cs, bs, p, n, c)) -> One(g, q, s, r, e, w, k, b, cs, bs, p, n, c):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, la}}}}}, _}:
      Lr.lane.at(Nat.sub(N.Lanes.most(), 1n), k, T(g, q, s, r, e, w), g, e, 2n+k, N.All.tasks(b), S.Said.ids(N.All.said(b)), cs, bs, p, n, c, la, l64)

def width(+g: N.Prog, +r: U32, +w: Nat, +k: Nat, +bs: Mm.Buffers, h: Sizes(g, r, w, k, bs)) -> Gc.Le(2n+k, 64n):
  match h:
    case Tuple{Tuple{+a, +b}, _}:
      K.le.trans(2n+k, w, 64n, a, b)

# LEMMA. xs: the boards
def begun(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +k: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +n: U32, +c: U32, +xs: Xs(),
  +sz: Sizes(g, r, w, k, bs), +qu: C.Quits(bs, N.Prog.two(g), 1n+k, r), +xb: C.Boards(xs, g, r, e, w, w0, bs), +ot: N.Others.now.far(ix, T(g, q, s, r, e, w), 1n+k, a, N.All.tasks(a), cs, bs, p, n, c), +hb: N.Body.far(ix, T(g, q, s, r, e, w), 1n+k, a, cs, bs, m, p, n, c),
  +rd: N.Read.now(T(g, q, s, r, e, w), 1n+k, w0, N.All.tasks(a), bs), +dl: N.Deal.now(T(g, q, s, r, e, w), 1n+k, w0, N.All.tasks(a), cs, bs), +rp: Gc.And(La.Heard.now(1n+k, bs, N.Prog.two(g), w, cs, m, p, n, c), N.Read.pieces(bs, N.Prog.two(g), N.Other(r), p, n, c, cs)), +fi: N.Said.first(1n+k, N.Firsts(bs, N.Prog.two(g), r, e, w, m, p, n, c)), +ba: N.Banks.now(bs, N.Prog.two(g), r, 1n+k, w)) -> Begun(ix, g, q, s, r, e, w, w0, k, a, cs, bs, m, p, n, c, xs):
  (Dc.begins(ix, g, q, s, r, e, w, w0, 1n+k, a, cs, bs, m, p, n, c, xs, sz, qu, xb, hb, rd, dl, rp, fi, ba),
    one.at(ix, g, q, s, r, e, w, w0, k, Given(xs, k, a), C.Less(1n+k, N.All.tasks(a)), cs, bs, p, n, c, width(g, r, w, k, bs, sz), Cp.counted()(ix)(g)(q)(s)(r)(e)(w)(1n+k)(w0)(a)(N.All.tasks(a))(cs)(bs)(p)(n)(c)(xs)(sz)(qu)(xb)((ot, (rd, dl)))))

# It frees nothing of its piece
# -----------------------------

def no.space(+ss: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout, +h: {S.Spaces.of(ss, l) == None{} : Maybe<&2, S.Space>}) -> {Re.Own.spans(ss, l, y) == Nil{} : Re.Spots()}:
  %Equal.sym(List<&2, S.Lane>, Re.Lanes.only(ss, l), Nil{}, Rc.only.none(ss, l, h)) : {S.Spaces.spans(_, y) == Nil{} : Re.Spots()}
  {==}

def empty(+g: N.Prog, +l: Nat, +cs: S.Cells, +bs: Mm.Buffers, +h: {S.Spaces.of(N.Cells.lanes(cs), l) == None{} : Maybe<&2, S.Space>}) -> Re.Back.fine(l, g, Nil{}, Nil{}, cs, bs):
  Inr{Inl{({==}, ({==}, no.space(N.Cells.lanes(cs), l, N.Prog.layout(g), h)))}}

def piece(+g: N.Prog, +e: U32, +k: Nat, cs: S.Cells, +bs: Mm.Buffers, +v: Mm.Buffers, +m: U32, +p: U32, +n: U32, +c: U32, +bu: Bool, +lm: S.Link.is(bs, N.Prog.two(g), G.At.mode(), m), pa: N.Pieces.are(bs, N.Prog.two(g), m, p, n, c, cs), h: N.Piece.now(g, e, k, cs, bs, v, p, n, c, bu)) -> Re.Back.fine(1n+k, g, Nil{}, Nil{}, cs, bs):
  match cs pa h:
    case S.Cells{+m0, +shown, +notes, +ss} Inl{Tuple{+em, _}} _:
      Inr{Inr{(%em : S.Link.is(bs, N.Prog.two(g), G.At.mode(), _); lm)}}
    case S.Cells{+m0, +shown, +notes, +ss} _ Inr{Tuple{_, Tuple{+z, _}}}:
      empty(g, 1n+k, S.Cells{m0, shown, notes, ss}, bs, z)
    case S.Cells{+m0, +shown, +notes, +ss} Inr{Tuple{_, Tuple{+ez, _}}} Inl{Tuple{Tuple{_, +le}, _}}:
      K.ff(Re.Back.fine(1n+k, g, Nil{}, Nil{}, S.Cells{m0, shown, notes, ss}, bs), (%ez : Gc.Le(1n+k, U32.to_nat(_)); le))

def free(+g: N.Prog, +k: Nat, cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, h: N.Piece.free(k, cs, p, n, c)) -> Re.Back.fine(1n+k, g, Nil{}, Nil{}, cs, bs):
  match cs h:
    case S.Cells{+m0, +shown, +notes, +ss} Tuple{+z, _}:
      empty(g, 1n+k, S.Cells{m0, shown, notes, ss}, bs, z)

def back(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +k: Nat, +b: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +n: U32, +c: U32, +lm: S.Link.is(bs, N.Prog.two(g), G.At.mode(), m), +pa: N.Pieces.are(bs, N.Prog.two(g), m, p, n, c, cs), h: One(g, q, s, r, e, w, k, b, cs, bs, p, n, c)) -> Re.Back.fine(1n+k, g, Nil{}, Nil{}, cs, bs):
  match h:
    case Tuple{+v, Tuple{_, Inl{Tuple{_, Tuple{_, +f}}}}}:
      free(g, k, cs, bs, p, n, c, f)
    case Tuple{+v, Tuple{_, Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, +f}}}}}}}:
      piece(g, e, k, cs, bs, v, m, p, n, c, S.Nats.has(S.Tasks.lanes(N.All.tasks(b)), 1n+k), lm, pa, f)

def Modes(+g: N.Prog, +b: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +n: U32, +c: U32) -> Data:
  Gc.And(S.All.once(b), Gc.And(Gc.Alt({m == G.Mode.many() : U32}, S.Tasks.are_one(N.All.tasks(b))), Gc.And(N.Done.mode(N.All.tasks(b), m), Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.mode(), m), N.Pieces.are(bs, N.Prog.two(g), m, p, n, c, cs)))))

def modes(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +l: Nat, +b: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +n: U32, +c: U32, h: Dc.Out(ix, g, q, s, r, e, w, w0, l, b, cs, bs, m, p, n, c)) -> Modes(g, b, cs, bs, m, p, n, c):
  match h:
    case Tuple{Tuple{Tuple{Tuple{_, Tuple{_, on}}, _}, Tuple{_, Tuple{Tuple{Inl{x}, Tuple{d, _}}, Tuple{_, Tuple{_, Tuple{lm, Tuple{pa, _}}}}}}}, _}:
      (on, (Inl{x}, (d, (lm, pa))))
    case Tuple{Tuple{Tuple{Tuple{_, Tuple{_, on}}, _}, Tuple{_, Tuple{Tuple{Inr{Tuple{Tuple{x, _}, _}}, Tuple{d, _}}, Tuple{_, Tuple{_, Tuple{lm, Tuple{pa, _}}}}}}}, _}:
      (on, (Inr{x}, (d, (lm, pa))))

def held(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +l: Nat, +b: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +n: U32, +c: U32, h: Dc.Out(ix, g, q, s, r, e, w, w0, l, b, cs, bs, m, p, n, c)) -> Eh.Held(g, bs, cs):
  match h:
    case Tuple{Tuple{Tuple{Tuple{Tuple{f, Tuple{x, _}}, _}, _}, _}, _}:
      (x, f)

# The lane stays calm
# -------------------

# in each mode but the one with many lanes
def Calm(+m: U32, +bs: Mm.Buffers, +two: Nat, +e: U32, +k: Nat) -> Data:
  Gc.Alt({m == G.Mode.many() : U32}, N.Lane.calm(bs, two, e, 1n+k))

def calm.mode(+k: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +ts: Tasks(), +o: Nat, +m: U32, +l64: Gc.Le(2n+k, 64n), h: N.Mode.now(bs, two, r, e, ts, o, m)) -> Calm(m, bs, two, e, k):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{_, Tuple{_, +c}}}:
      Inr{Cm.at(63n, k, 0n, bs, two, e, {==}, c, l64)}

# LEMMA
def calm(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +k: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +n: U32, +c: U32, +l64: Gc.Le(2n+k, 64n), h: N.Body.far(ix, T(g, q, s, r, e, w), 1n+k, a, cs, bs, m, p, n, c)) -> Calm(m, bs, N.Prog.two(g), e, k):
  match h:
    case Tuple{_, Tuple{_, Tuple{Tuple{x, _}, _}}}:
      calm.mode(k, bs, N.Prog.two(g), r, e, N.All.tasks(a), 1n+k, m, l64, x)

def calm.seen(+two: Nat, +l: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +i: Nat, +x: U32, +hi: Gc.Le(1n+i, 128n), +nl: {Ms.Is.link(i) == False{} : Bool}, +a: S.Link.is(v, two, Gr.U(i), x), h: Mw.Seen(two, l, v, w)) -> N.Lane.link(w, two, l, Gr.U(i), x):
  match h:
    case Tuple{+y, Tuple{+vy, +sm}}:
      (y, (vy, Ms.link(two, v, y, i, x, sm, hi, nl, a)))

def calm.link(+two: Nat, +l: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +x: U32, +hi: Gc.Le(1n+i, 128n), +nl: {Ms.Is.link(i) == False{} : Bool}, +mv: Mw.Moved(two, l, u, w), h: N.Lane.link(u, two, l, Gr.U(i), x)) -> N.Lane.link(w, two, l, Gr.U(i), x):
  match h:
    case Tuple{+v, Tuple{+vw, +a}}:
      calm.seen(two, l, u, w, v, i, x, hi, nl, a, Mw.any(two, l, u, w, v, vw, mv))

# LEMMA
def calm.moved(+m: U32, +u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +e: U32, +k: Nat, +mv: Mw.Moved(two, 1n+k, u, w), h: Calm(m, u, two, e, k)) -> Calm(m, w, two, e, k):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{b}:
      Inr{Cm.lane(u, w, two, e, 1n+k, +x => h => calm.link(two, 1n+k, u, w, 47n, x, {==}, {==}, mv, h), h => calm.link(two, 1n+k, u, w, 17n, 0, {==}, {==}, mv, h), h => calm.link(two, 1n+k, u, w, 104n, 0, {==}, {==}, mv, h), b)}

def holds(+k: Nat, +ts: Tasks(), +m: U32, +w: Mm.Buffers, +two: Nat, +e: U32, h: Calm(m, w, two, e, k)) -> Wh.Holds(1n+k, ts, m, w, two, e):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{b}:
      Inr{Inl{({==}, Inr{b})}}

# The state is whole again
# ------------------------

def wrote(+g: N.Prog, +k: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +l64: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +kp: F.Keep(g, k, cs, u, w), +mf: Re.Memory.fits(u)) -> Dr.Wrote(g, 1n+k, Nil{}, cs, u, w):
  ((l64, ro), (kp, (Unit{}, (Unit{}, (Inl{({==}, ({==}, {==}))}, mf)))))

def join(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +k: Nat, +b: S.All, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: U32, +p: U32, +n: U32, +c: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +wr: Dr.Wrote(g, 1n+k, Nil{}, cs, u, w), +bu: Ro.Buf(g, 1n+k, Nil{}, Nil{}, Nil{}, cs, cs, u, w),
  +mv: Mw.Moved(N.Prog.two(g), 1n+k, u, w), +one: One(g, q, s, r, e, wd, k, b, cs, u, p, n, c), +ow: Al.Tasks.own(ix, N.All.tasks(b), 1n+k, T(g, q, s, r, e, wd), S.Said.ids(N.All.said(b)), cs, w), +out: Dc.Out(ix, g, q, s, r, e, wd, w0, 1n+k, b, cs, u, m, p, n, c), +ca: Calm(m, u, N.Prog.two(g), e, k), +he: Eh.Held(g, u, cs), md: Modes(g, b, cs, u, m, p, n, c)) -> Lc.On.with(ix, T(g, q, s, r, e, wd), 1n+k, w0, b, w, cs):
  match md:
    case Tuple{+on, Tuple{+mo, Tuple{+dm, Tuple{+lm, +pa}}}}:
      Dr.ends.whole(ix, g, q, s, r, e, wd, w0, 1n+k, b, b, cs, w, m, p, n, c, Io.self(b, 1n+k), on, dm, mo, holds(k, N.All.tasks(b), m, w, N.Prog.two(g), e, calm.moved(m, u, w, N.Prog.two(g), e, k, mv, ca)), ow, Mw.slot(g, q, s, r, e, wd, k, cs, u, w, hw, hr, he, bu, N.All.tasks(b), S.Said.ids(N.All.said(b)), p, n, c, mv, one),
        Dr.stays(ix, g, q, s, r, e, wd, w0, 1n+k, b, Nil{}, cs, u, w, m, p, n, c, hw, h0, hr, wr, back(g, q, s, r, e, wd, k, b, cs, u, m, p, n, c, lm, pa, one), Unit{}, out))

# LEMMA
def closes(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +k: Nat, +b: S.All, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: U32, +p: U32, +n: U32, +c: U32, +l64: Gc.Le(2n+k, 64n), +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ro: Re.Room(N.Prog.two(g)), +kp: F.Keep(g, k, cs, u, w), +mf: Re.Memory.fits(u),
  +mv: Mw.Moved(N.Prog.two(g), 1n+k, u, w), +one: One(g, q, s, r, e, wd, k, b, cs, u, p, n, c), +ow: Al.Tasks.own(ix, N.All.tasks(b), 1n+k, T(g, q, s, r, e, wd), S.Said.ids(N.All.said(b)), cs, w), +ca: Calm(m, u, N.Prog.two(g), e, k), +out: Dc.Out(ix, g, q, s, r, e, wd, w0, 1n+k, b, cs, u, m, p, n, c)) -> Lc.On.with(ix, T(g, q, s, r, e, wd), 1n+k, w0, b, w, cs):
  join(ix, g, q, s, r, e, wd, w0, k, b, cs, u, w, m, p, n, c, hw, h0, hr, wrote(g, k, cs, u, w, l64, ro, kp, mf), (kp, (ro, (Unit{}, Unit{}))), mv, one, ow, out, ca, held(ix, g, q, s, r, e, wd, w0, 1n+k, b, cs, u, m, p, n, c, out), modes(ix, g, q, s, r, e, wd, w0, 1n+k, b, cs, u, m, p, n, c, out))
