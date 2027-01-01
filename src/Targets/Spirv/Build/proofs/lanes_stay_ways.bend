# The passes of a lane that are no turn, with their cells named
# =============================================================
#
# As ./lanes_stay_kind.bend for the turns: L.Start.law, L.Decide.law, L.Back.law and L.Resume.law of ./lanes_lane.bend hide the cells of the state. Here each one names them, and the old law follows (LEMMAS start, decide, back, resume).
# Up to its first turn a lane shows no cell. It may take its piece of the memory, as it does when it takes an offer.
#
#   Mid        the state after o lanes, for these cells. None: a stop that began before, which has no cells
#   Moved      how the cells before the pass and behind it belong together
#   Handed     how the tasks do: the lane has its task as it was. Every other one was there before
#   Way.at     PREMISE, one for each way q of the pass in which the lane decides

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ./lanes_state.bend as S
import ./lanes_all.bend as Tl
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_rest.bend as Re
import ./lanes_lane_call.bend as Lc
import ./lanes_next_call.bend as Nc
import ./lanes_next_opens.bend as Nx
import ./lanes_inside_law.bend as I
import ./lanes_boots.bend as Bo
import ./lanes_went.bend as We
import ./lanes_sees.bend as Se
import ./lanes_pieces.bend as P
import ../../Machine/group.bend as G
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/impl.bend as Ma
import ./lanes_stay_kind.bend as Ki

def Cells() -> Data:
  Maybe<&2, S.Cells>

def Tasks() -> Data:
  List<&2, S.Task>

# The state after o lanes, for some cells
# ---------------------------------------

def Mid.on(+i: Maybe<&2, N.Far>, t: N.Turn, +o: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +cs: S.Cells) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Hp.Ex(U32, m => Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c =>
        Gc.And(N.Body.far(i, N.Turn{g, q, s, r, e, w}, o, a, cs, bs, m, p, k, c), Gc.And(Gc.And(N.Read.now(N.Turn{g, q, s, r, e, w}, o, w0, N.All.tasks(a), bs), Gc.And(N.Deal.now(N.Turn{g, q, s, r, e, w}, o, w0, N.All.tasks(a), cs, bs), Gc.And(N.Heard.pages(o, w0, w, bs, N.Prog.two(g), N.Other(r), e, cs, p, k, c), N.Read.pieces(bs, N.Prog.two(g), N.Other(r), p, k, c, cs)))), Gc.And(N.Said.first(o, N.Firsts(bs, N.Prog.two(g), r, e, w, m, p, k, c)), N.Banks.now(bs, N.Prog.two(g), r, o, w))))))))

def Mid.off(+i: Maybe<&2, N.Far>, t: N.Turn, +o: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +cs: S.Cells) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c =>
        Gc.And(Gc.Le(1n, o), Gc.And(N.Others.now(N.Turn{g, q, s, r, e, w}, o, a, S.Tasks.rest(N.All.tasks(a)), cs, bs, p, k, c), Gc.And(Gc.And(N.Boards.known(Nat.sub(o, 1n), bs, N.Prog.two(g), r, e), N.Board.quiet(bs, N.Prog.two(g), r, U32.inc(e), 0n)), Gc.And(Gc.And(N.Read.now(N.Turn{g, q, s, r, e, w}, o, w0, N.All.tasks(a), bs), Gc.And(N.Deal.now(N.Turn{g, q, s, r, e, w}, o, w0, N.All.tasks(a), cs, bs), N.Old.pieces(bs, N.Prog.two(g), N.Other(r), p, k, c, cs))),
          Gc.And(N.Root.stood.far(i, g, q, r, e, a, cs, bs), Gc.And(Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.epoch(), U32.inc(e)), N.Root.now(bs, N.Prog.two(g))), Gc.And(N.Firsts(bs, N.Prog.two(g), r, U32.inc(e), w, 0, 0, 0, 0), Gc.And(N.Banks.now(bs, N.Prog.two(g), r, o, w), Gc.And(S.Yes(U32.is_lt(e, 4294967294)), S.Yes(U32.is_lt(U32.inc(e), N.Epoch.end()))))))))))))))

def Mid.cells(w: Cells(), +i: Maybe<&2, N.Far>, +t: N.Turn, +o: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  match w:
    case Some{+cs}:
      Gc.Alt(Mid.on(i, t, o, w0, a, bs, cs), Mid.off(i, t, o, w0, a, bs, cs))
    case None{}:
      N.Mid.stop.far(i, t, o, w0, a, bs)

# N.Within.far for these cells
def Mid(+w: Cells(), +i: Maybe<&2, N.Far>, +t: N.Turn, +o: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Mid.cells(w, i, t, o, w0, a, bs), N.Said.first(o, Gc.And(N.Question.now(bs, N.Turn.two(t)), N.Asks.fit(N.Turn.stuck(t), N.Turn.two(t), a, bs)))), Gc.And(Gc.Le(w0, N.Lanes.most()), N.Loaded(t, bs)))

def mid.within(w: Cells(), +i: Maybe<&2, N.Far>, +t: N.Turn, +o: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, h: Mid.cells(w, i, t, o, w0, a, bs)) -> Gc.Alt(N.Mid.on.far(i, t, o, w0, a, bs), Gc.Alt(N.Mid.off.far(i, t, o, w0, a, bs), N.Mid.stop.far(i, t, o, w0, a, bs))):
  match w t h:
    case None{} +t h:
      Inr{Inr{h}}
    case Some{+cs} N.Turn{+g, +q, +s, +r, +e, +w} Inl{h}:
      Inl{(cs, h)}
    case Some{+cs} N.Turn{+g, +q, +s, +r, +e, +w} Inr{h}:
      Inr{Inl{(cs, h)}}

# LEMMA
def within(+w: Cells(), +i: Maybe<&2, N.Far>, +t: N.Turn, +o: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, h: Mid(w, i, t, o, w0, a, bs)) -> N.Within.far(i, t, o, w0, a, bs):
  match h:
    case Tuple{Tuple{c, q}, l}:
      ((mid.within(w, i, t, o, w0, a, bs, c), q), l)

def Mid.any(+i: Maybe<&2, N.Far>, +t: N.Turn, +o: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  Hp.Ex(Cells(), w => Mid(w, i, t, o, w0, a, bs))

def cells.any(+i: Maybe<&2, N.Far>, t: N.Turn, +o: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, h: Gc.Alt(N.Mid.on.far(i, t, o, w0, a, bs), Gc.Alt(N.Mid.off.far(i, t, o, w0, a, bs), N.Mid.stop.far(i, t, o, w0, a, bs)))) -> Hp.Ex(Cells(), w => Mid.cells(w, i, t, o, w0, a, bs)):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Inl{Tuple{+cs, x}}:
      (Some{cs}, Inl{x})
    case N.Turn{+g, +q, +s, +r, +e, +w} Inr{Inl{Tuple{+cs, x}}}:
      (Some{cs}, Inr{x})
    case +t Inr{Inr{x}}:
      (None{}, x)

def any.of(+i: Maybe<&2, N.Far>, +t: N.Turn, +o: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, q: N.Said.first(o, Gc.And(N.Question.now(bs, N.Turn.two(t)), N.Asks.fit(N.Turn.stuck(t), N.Turn.two(t), a, bs))), l: Gc.And(Gc.Le(w0, N.Lanes.most()), N.Loaded(t, bs)), h: Hp.Ex(Cells(), w => Mid.cells(w, i, t, o, w0, a, bs))) -> Mid.any(i, t, o, w0, a, bs):
  match h:
    case Tuple{+w, c}:
      (w, ((c, q), l))

# LEMMA. The state has some cells
def any(+i: Maybe<&2, N.Far>, +t: N.Turn, +o: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, h: N.Within.far(i, t, o, w0, a, bs)) -> Mid.any(i, t, o, w0, a, bs):
  match h:
    case Tuple{Tuple{c, q}, l}:
      any.of(i, t, o, w0, a, bs, q, l, cells.any(i, t, o, w0, a, bs, c))

# From one to the next
# --------------------

# The first lane gets the answer of the host: its memory grows, and the new pages may be the pieces for the others. They are behind the end that its space had (Whole of ./lanes_rest.bend)
def Grown(+y: Rt.Layout, cs: S.Cells, cs2: S.Cells) -> Data:
  match cs cs2:
    case S.Cells{+m, +shown, +notes, +ss} S.Cells{+m2, +shown2, +notes2, +ss2}:
      Gc.And(Gc.And(S.Cells.fine(y, S.Cells{m, shown, notes, ss}), S.Cells.fine(y, S.Cells{m2, shown2, notes2, ss2})), Gc.And({P.Lanes.less(ss, 0n) == P.Lanes.less(ss2, 0n) : List<&2, S.Lane>},
        Gc.And(Gc.And(Re.Notes.step(notes, notes2, Re.Own.all(ss, 0n, y)), Re.All.had(notes, notes2)), S.Wrote(m, m2, Re.Own.all(ss, 0n, y)))))

# one change, in which the lane may take its piece. A lane that gives its task up says so in the record that it waits for
def Once(+h: L.Here, +u: Mm.Buffers, +cs: S.Cells, +ds: S.Cells) -> Data:
  Ki.Moved(h, u, cs, ds)

# u: the buffers before. Only the first lane ends a stop
def Moved(w: Cells(), z: Cells(), +h: L.Here, +u: Mm.Buffers) -> Data:
  match w z:
    case Some{+cs} Some{+ds}:
      Gc.And(Gc.Alt(Once(h, u, cs, ds), Gc.And({L.Here.l(h) == 0n : Nat}, Gc.And(Grown(N.Prog.layout(Ki.Prog(h)), cs, ds), Ki.Grows(h, cs, ds)))), {Se.Cells.shown(ds) == Se.Cells.shown(cs) : List<&2, Gc.Spot>})
    case None{} None{}:
      Unit
    case None{} Some{_}:
      {L.Here.l(h) == 0n : Nat}
    case Some{_} None{}:
      Empty

# the lane l has the task, or had it
def Mine(h: S.Hand, +l: Nat) -> Data:
  match h:
    case S.Hand.runs{+k}:
      {k == l : Nat}
    case S.Hand.leaves{+k}:
      {k == l : Nat}
    case S.Hand.parks{}:
      {l == 0n : Nat}
    case S.Hand.left{}:
      Empty

# the same work, with the offers that were there, or none. An offer may be given to another lane now
def Again(t: S.Task, x: S.Task) -> Data:
  match t x:
    case S.Task{+own, _, _, +es} S.Task{+own2, _, _, +fs}:
      Gc.And({own2 == own : Maybe<&2, S.Own>}, Gc.Alt({S.Entries.ids(fs) == S.Entries.ids(es) : List<&2, Nat>}, {fs == Nil{} : List<&2, S.Entry>}))

# the lane l said that it goes, and now it has gone: the task is left as it was
def Gave(t: S.Task, +l: Nat, +x: S.Task) -> Data:
  match t:
    case S.Task{+own, +h, +p, +es}:
      Gc.And({h == S.Hand.leaves{l} : S.Hand}, {x == S.Task{own, S.Hand.left{}, p, es} : S.Task})

def Handed.one(ts: Tasks(), +l: Nat, +x: S.Task) -> Data:
  match ts:
    case Nil{}:
      Empty
    case Con{+t, rest}:
      Gc.Alt(Gc.Alt(Gc.And(Mine(Tl.Task.hand(t), l), Gc.And(Mine(Tl.Task.hand(x), l), Again(t, x))), Gave(t, l, x)), Handed.one(rest, l, x))

def Handed(us: Tasks(), +l: Nat, +ts: Tasks()) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      Gc.And(Gc.Alt(Ki.Has(ts, x), Handed.one(ts, l, x)), Handed(rest, l, ts))

# asked when there are cells before the pass
def Tasked(w: Cells(), +l: Nat, +ts: Tasks(), +us: Tasks()) -> Data:
  match w:
    case Some{_}:
      Handed(us, l, ts)
    case None{}:
      Unit

# The start
# ---------

# L.Before and L.Came for these cells. a: the lanes, as the state names them
def Came(+w: Cells(), +h: L.Here, +u: Mm.Buffers) -> Data:
  Gc.And(Mid(w, Some{L.Here.j(h)}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), L.Here.a(h), N.Now(L.Here.l(h), L.Here.two(h), u)), Gc.And(We.Near(L.Here.most(h), L.Here.j(h)), L.Since(h, u)))

def Before(+w: Cells(), +h: L.Here) -> Data:
  Gc.And(Mid(w, Some{L.Here.j(h)}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), L.Here.a(h), N.Now(L.Here.l(h), L.Here.two(h), L.Here.bs(h))), We.Near(L.Here.most(h), L.Here.j(h)))

# what the lane has when it decides: L.Decides without the state
def Reads(+h: L.Here, +x: Me.St) -> Data:
  Gc.And(Gc.And(L.Var(x, G.Stage(), 9), Gc.And(L.Var(x, Ma.Run(), 1), L.Fresh(h, x))), Gc.And(L.Known(h, x), Gc.And(L.Loaded(h, x), Gc.And(L.Boarded(h, x), Gc.And(L.Echoed(h, x), Gc.And(N.Lane.link(C.St.bs(x), L.Here.two(h), L.Here.l(h), G.At.epoch(), L.Turn.e(L.Here.t(h))),
    Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), C.St.bs(x)), M.Ready(L.Here.l(h), L.Here.two(h), C.St.bs(x)))))))))

def Kept(+h: L.Here, +x: Me.St, +u: Me.St) -> Data:
  {L.Does(L.Kept.code(), L.Here.n(h), x) == Some{u} : Maybe<&2, Me.St>}

# L.Decides for these cells. u: what the lane has saved
def Decides(+w: Cells(), +h: L.Here, +x: Me.St, +u: Me.St) -> Data:
  Gc.And(Reads(h, x), Gc.And(Kept(h, x, u), Came(w, h, C.St.bs(u))))

def decides(+w: Cells(), +h: L.Here, +x: Me.St, +u: Me.St, me: N.Means(L.Here.t(h), L.Here.a(h)), d: Decides(w, h, x, u)) -> L.Decides(h, x):
  match d:
    case Tuple{r, Tuple{k, Tuple{m, Tuple{ne, si}}}}:
      (r, (u, (k, (me, (within(w, Some{L.Here.j(h)}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), L.Here.a(h), N.Now(L.Here.l(h), L.Here.two(h), C.St.bs(u)), m), (ne, si))))))

def Started(+h: L.Here, +w: Cells()) -> Data:
  Hp.Ex(Me.St, x => Gc.And({Me.Code.run(Pa.Start(), L.Here.n(h), 0, 0, M.Vars(L.Here.d(h)), L.Here.bs(h)) == Some{x} : Maybe<&2, Me.St>}, Hp.Ex(Nat, j => Hp.Ex(Me.St, y => Hp.Ex(Me.St, u => Hp.Ex(Cells(), v =>
    Gc.And(L.Passes(j, L.Here.n(h), x, y), Gc.And(Decides(v, h, y, u), Moved(w, v, h, N.Now(L.Here.l(h), L.Here.two(h), L.Here.bs(h)))))))))))

# LAW, open
def Start.law() -> Type:
  @+h: L.Here -> @+w: Cells() -> Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))) -> M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), L.Here.bs(h)) -> M.Ready(L.Here.l(h), L.Here.two(h), L.Here.bs(h)) -> Before(w, h) -> Started(h, w)

def start.to(+h: L.Here, +w: Cells(), me: N.Means(L.Here.t(h), L.Here.a(h)), g: Started(h, w)) ->
  Sigma<&2, &1, Me.St, x => {Me.Code.run(Pa.Start(), L.Here.n(h), 0, 0, M.Vars(L.Here.d(h)), L.Here.bs(h)) == Some{x} : Maybe<&2, Me.St>} & Sigma<&2, &1, Nat, j => Sigma<&2, &1, Me.St, y => L.Passes(j, L.Here.n(h), x, y) & L.Decides(h, y)>>>:
  match g:
    case Tuple{+x, Tuple{r, Tuple{+j, Tuple{+y, Tuple{+u, Tuple{+v, Tuple{p, Tuple{d, _}}}}}}}}:
      (x, (r, (j, (y, (p, decides(v, h, y, u, me, d))))))

def start.at(rule: Start.law(), +h: L.Here, +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))), +f: M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), L.Here.bs(h)), +r: M.Ready(L.Here.l(h), L.Here.two(h), L.Here.bs(h)), me: N.Means(L.Here.t(h), L.Here.a(h)), +ne: We.Near(L.Here.most(h), L.Here.j(h)),
  m: Mid.any(Some{L.Here.j(h)}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), L.Here.a(h), N.Now(L.Here.l(h), L.Here.two(h), L.Here.bs(h)))) ->
  Sigma<&2, &1, Me.St, x => {Me.Code.run(Pa.Start(), L.Here.n(h), 0, 0, M.Vars(L.Here.d(h)), L.Here.bs(h)) == Some{x} : Maybe<&2, Me.St>} & Sigma<&2, &1, Nat, j => Sigma<&2, &1, Me.St, y => L.Passes(j, L.Here.n(h), x, y) & L.Decides(h, y)>>>:
  match m:
    case Tuple{+w, +b}:
      start.to(h, w, me, rule(h)(w)(le)(f)(r)((b, ne)))

def start.before(rule: Start.law(), +h: L.Here, +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))), +f: M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), L.Here.bs(h)), +r: M.Ready(L.Here.l(h), L.Here.two(h), L.Here.bs(h)), b: L.Before(h, L.Here.bs(h))) ->
  Sigma<&2, &1, Me.St, x => {Me.Code.run(Pa.Start(), L.Here.n(h), 0, 0, M.Vars(L.Here.d(h)), L.Here.bs(h)) == Some{x} : Maybe<&2, Me.St>} & Sigma<&2, &1, Nat, j => Sigma<&2, &1, Me.St, y => L.Passes(j, L.Here.n(h), x, y) & L.Decides(h, y)>>>:
  match b:
    case Tuple{me, Tuple{wi, +ne}}:
      start.at(rule, h, le, f, r, me, ne, any(Some{L.Here.j(h)}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), L.Here.a(h), N.Now(L.Here.l(h), L.Here.two(h), L.Here.bs(h)), wi))

# LEMMA
def start(rule: Start.law()) -> L.Start.law():
  +h => +le => +f => +r => b => start.before(rule, h, le, f, r, b)

# The lane decides
# ----------------

# the lane goes back to its place, and has read no word of it
def Backs(+h: L.Here, +y: Me.St) -> Data:
  Gc.And({L.Here.l(h) == 0n : Nat}, Gc.And(L.Var(y, G.Stage(), 11), Gc.And(L.Var(y, G.CH(), 0), Gc.And(L.Var(y, Ma.Run(), 1), L.Knows.back(h, y)))))

def Resumes(+h: L.Here, +y: Me.St) -> Data:
  Gc.And(L.Either.lane(L.Here.l(h), Empty, N.Lane.link(C.St.bs(y), L.Here.two(h), L.Here.l(h), 17, 1)), Gc.And(S.Yes(L.Is(L.Heard.exp(), L.Here.n(h), y)), Gc.And(L.Var(y, G.Stage(), 0), Gc.And(L.Var(y, Ma.Run(), 1), Gc.And(L.Knows(h, y), L.Watches(L.Here.n(h), y))))))

# I.New, when the lane saves the word 17 as it was before
def Left(+h: L.Here, +y: Me.St, +z: Me.St, +b: S.All, +i: N.Far) -> Data:
  Gc.And({L.Does(L.Left.code(), L.Here.n(h), y) == Some{z} : Maybe<&2, Me.St>}, Gc.And(I.Opened(h, i, b, C.St.bs(z)), Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), C.St.bs(z)), Gc.And(Bo.Sizes(L.Here.bs(h), C.St.bs(z)),
    Gc.And(Gc.And(We.Near(L.Here.most(h), i), L.Walked(False{}, L.Here.l(h), i)), I.Went(False{}, h, b, i, C.St.bs(z)))))))

# where the pass lands
def Lands(+h: L.Here, +y: Me.St, +z: Me.St, +b: S.All, +i: N.Far) -> Data:
  Gc.Alt(Gc.And(I.Works(h, y), I.New(False{}, h, y, z, b, i)), Gc.Alt(Gc.And(L.Stopped(L.Here.n(h), y), I.New(True{}, h, y, z, b, i)), Gc.Alt(Gc.And(Backs(h, y), I.New(False{}, h, y, z, b, i)), Gc.And(Resumes(h, y), Left(h, y, z, b, i)))))

def Ends(+h: L.Here, +u: Me.St, +w: Cells(), +y: Me.St, +z: Me.St, +b: S.All, +i: N.Far) -> Data:
  Hp.Ex(Cells(), v => Gc.And(Gc.And(Ki.With(v, h, i, b, C.St.bs(z)), Moved(w, v, h, C.St.bs(u))), Gc.And(Tasked(w, L.Here.l(h), N.All.tasks(L.Here.a(h)), N.All.tasks(b)), Lands(h, y, z, b, i))))

def Decided(+h: L.Here, +x: Me.St, +u: Me.St, +w: Cells()) -> Type:
  Sigma<&2, &1, Me.St, y => Sigma<&2, &1, Me.St, z => Sigma<&2, &1, S.All, b => Sigma<&2, &1, N.Far, i => N.Means(L.Here.t(h), b) & Gc.And(L.Pass(L.Here.n(h), x, y), Ends(h, u, w, y, z, b, i))>>>>

# LAW, open, of each way
def Way.at(+q: L.Way) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+w: Cells() -> M.Right(L.Here.t(h)) -> I.Wide(h) -> {L.Way.of(h, x) == q : L.Way} -> N.Means(L.Here.t(h), L.Here.a(h)) -> Decides(w, h, x, u) -> Decided(h, x, u, w)

def backs(+h: L.Here, +y: Me.St, +z: Me.St, +b: S.All, +i: N.Far, me: N.Means(L.Here.t(h), b), +k: Backs(h, y), +n: I.New(False{}, h, y, z, b, i)) -> L.Backs(h, y):
  (k, I.saved(False{}, h, y, z, b, i, me, n))

def resumes(+h: L.Here, +y: Me.St, +z: Me.St, +b: S.All, +i: N.Far, me: N.Means(L.Here.t(h), b), +k: Resumes(h, y), +n: Left(h, y, z, b, i)) -> L.Resumes(h, y):
  (sv, (op, (fi, (sz, (nw, we))))) = n
  (k, (z, (sv, (b, (i, (me, (op, (fi, (sz, (nw, we))))))))))

def lands(+h: L.Here, +y: Me.St, +z: Me.St, +b: S.All, +i: N.Far, me: N.Means(L.Here.t(h), b), e: Lands(h, y, z, b, i)) -> L.OneOf(L.Goal(h, y), L.OneOf(L.Backs(h, y), L.Resumes(h, y))):
  match e:
    case Inl{Tuple{+k, +n}}:
      Inl{Inl{(k, I.saved(False{}, h, y, z, b, i, me, n))}}
    case Inr{Inl{Tuple{+s, +n}}}:
      Inl{Inr{(s, I.saved(True{}, h, y, z, b, i, me, n))}}
    case Inr{Inr{Inl{Tuple{+k, +n}}}}:
      Inr{Inl{backs(h, y, z, b, i, me, k, n)}}
    case Inr{Inr{Inr{Tuple{+k, +n}}}}:
      Inr{Inr{resumes(h, y, z, b, i, me, k, n)}}

def decided(+h: L.Here, +x: Me.St, +u: Me.St, +w: Cells(), g: Decided(h, x, u, w)) -> L.Decided(h, x):
  (+y, (+z, (+b, (+i, (me, (+p, (+v, (_, (_, +e))))))))) = g
  (y, (p, lands(h, y, z, b, i, me, e)))

def decide.at(+q: L.Way, rule: Way.at(q), +h: L.Here, +x: Me.St, right: M.Right(L.Here.t(h)), +le: I.Wide(h), +e: {L.Way.of(h, x) == q : L.Way}, +r: Reads(h, x), +u: Me.St, +k: Kept(h, x, u), me: N.Means(L.Here.t(h), L.Here.a(h)), +ne: We.Near(L.Here.most(h), L.Here.j(h)), +si: L.Since(h, C.St.bs(u)),
  m: Mid.any(Some{L.Here.j(h)}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), L.Here.a(h), N.Now(L.Here.l(h), L.Here.two(h), C.St.bs(u)))) -> L.Decided(h, x):
  match m:
    case Tuple{+w, +b}:
      decided(h, x, u, w, rule(h)(x)(u)(w)(right)(le)(e)(me)((r, (k, (b, (ne, si))))))

def decide.of(+q: L.Way, rule: Way.at(q), +h: L.Here, +x: Me.St, right: M.Right(L.Here.t(h)), +le: I.Wide(h), +e: {L.Way.of(h, x) == q : L.Way}, d: L.Decides(h, x)) -> L.Decided(h, x):
  (+r, (+u, (+k, (me, (+wi, (+ne, +si)))))) = d
  decide.at(q, rule, h, x, right, le, e, r, u, k, me, ne, si, any(Some{L.Here.j(h)}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), L.Here.a(h), N.Now(L.Here.l(h), L.Here.two(h), C.St.bs(u)), wi))

# LEMMA
def decide(+q: L.Way, rule: Way.at(q)) -> L.Decide.law(q):
  +h => +x => right => +le => +e => d => decide.of(q, rule, h, x, right, le, e, d)

# The way back, and the turn in which a helper takes what it waited for
# ---------------------------------------------------------------------

# As Ki.Ends, but the lane takes a task up that did not run on it: the program that it parked, or the task that it left. So how the cells and the tasks change is as behind a pass in which the lane decides
def Went.ends(+h: L.Here, +w: Cells(), +a: S.All, +u: Me.St, +y: Me.St, +z: Me.St, +b: S.All, +i: N.Far) -> Data:
  Hp.Ex(Cells(), v => Gc.And(Gc.And(Ki.With(v, h, i, b, C.St.bs(z)), Moved(w, v, h, C.St.bs(u))), Gc.Alt(Gc.And(Gc.And(I.Works(h, y), I.New(False{}, h, y, z, b, i)), Tasked(w, L.Here.l(h), N.All.tasks(a), N.All.tasks(b))), Gc.And(L.Stopped(L.Here.n(h), y), I.New(True{}, h, y, z, b, i)))))

def Went(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +w: Cells()) -> Type:
  Sigma<&2, &1, Nat, j => Sigma<&2, &1, Me.St, y => Sigma<&2, &1, Me.St, z => Sigma<&2, &1, S.All, b => Sigma<&2, &1, N.Far, i => N.Means(L.Here.t(h), b) & Gc.And(L.Turns(1n+j, L.Here.n(h), x, y), Went.ends(h, w, a, u, y, z, b, i))>>>>>

def went.goal(+h: L.Here, +w: Cells(), +a: S.All, +u: Me.St, +y: Me.St, +z: Me.St, +b: S.All, +i: N.Far, me: N.Means(L.Here.t(h), b), e: Went.ends(h, w, a, u, y, z, b, i)) -> L.Goal(h, y):
  match e:
    case Tuple{_, Tuple{_, Inl{Tuple{Tuple{+k, +n}, _}}}}:
      Inl{(k, I.saved(False{}, h, y, z, b, i, me, n))}
    case Tuple{_, Tuple{_, Inr{Tuple{+s, +n}}}}:
      Inr{(s, I.saved(True{}, h, y, z, b, i, me, n))}

def went(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +w: Cells(), g: Went(h, x, u, a, w)) -> L.Goes(h, x):
  (+j, (+y, (+z, (+b, (+i, (me, (+p, +e))))))) = g
  (j, (y, (p, went.goal(h, w, a, u, y, z, b, i, me, e))))

# LAW, open
def Back.at() -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+w: Cells() -> M.Right(L.Here.t(h)) -> N.Means(L.Here.t(h), a) -> I.Wide(h) -> Backs(h, x) -> I.New(False{}, h, x, u, a, i) -> Ki.With(w, h, i, a, C.St.bs(u)) -> Went(h, x, u, a, w)

# LAW, open
def Resume.at() -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+w: Cells() -> M.Right(L.Here.t(h)) -> N.Means(L.Here.t(h), a) -> I.Wide(h) -> Resumes(h, x) -> Left(h, x, u, a, i) -> Ki.With(w, h, i, a, C.St.bs(u)) -> Went(h, x, u, a, w)

def back.with(rule: Back.at(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, right: M.Right(L.Here.t(h)), me: N.Means(L.Here.t(h), a), +le: I.Wide(h), +k: Backs(h, x), +n: I.New(False{}, h, x, u, a, i), c: Ki.With.any(h, i, a, C.St.bs(u))) -> L.Goes(h, x):
  (+w, +o) = c
  went(h, x, u, a, w, rule(h)(x)(u)(a)(i)(w)(right)(me)(le)(k)(n)(o))

def back.of(rule: Back.at(), +h: L.Here, +x: Me.St, right: M.Right(L.Here.t(h)), +le: I.Wide(h), b: L.Backs(h, x)) -> L.Goes(h, x):
  (+k, (+kn, (+u, (+sv, (+a, (+i, (me, (+op, (+fi, (+sz, (+nw, +we))))))))))) = b
  back.with(rule, h, x, u, a, i, right, me, le, k, (kn, (sv, (op, (fi, (sz, (nw, we)))))), Ki.cells.of(h, i, a, C.St.bs(u), op))

# LEMMA
def back(rule: Back.at()) -> L.Back.law():
  +h => +x => right => +le => b => back.of(rule, h, x, right, le, b)

def resume.with(rule: Resume.at(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, right: M.Right(L.Here.t(h)), me: N.Means(L.Here.t(h), a), +le: I.Wide(h), +k: Resumes(h, x), +n: Left(h, x, u, a, i), c: Ki.With.any(h, i, a, C.St.bs(u))) -> L.Goes(h, x):
  (+w, +o) = c
  went(h, x, u, a, w, rule(h)(x)(u)(a)(i)(w)(right)(me)(le)(k)(n)(o))

def resume.of(rule: Resume.at(), +h: L.Here, +x: Me.St, right: M.Right(L.Here.t(h)), +le: I.Wide(h), b: L.Resumes(h, x)) -> L.Goes(h, x):
  (+k, (+u, (+sv, (+a, (+i, (me, (+op, (+fi, (+sz, (+nw, +we)))))))))) = b
  resume.with(rule, h, x, u, a, i, right, me, le, k, (sv, (op, (fi, (sz, (nw, we))))), Ki.cells.of(h, i, a, C.St.bs(u), op))

# LEMMA
def resume(rule: Resume.at()) -> L.Resume.law():
  +h => +x => right => +le => b => resume.of(rule, h, x, right, le, b)
