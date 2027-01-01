# The first lane away: it has no work and its pass lands, or it has a task
# ========================================================================
#
# From what it has at the start (All of ./lanes_away_known.bend). Cases 1 and 2 of handover/away/table.txt end here.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_begin.bend as Ab
import ./lanes_away_known.bend as Ak
import ./lanes_away_none.bend as An
import ./lanes_away_opened.bend as Ao
import ./lanes_away_over.bend as Av
import ./lanes_away_state.bend as Ap
import ./lanes_away_task.bend as At
import ./lanes_away_wants.bend as Wn
import ./lanes_away_words.bend as Aw
import ./lanes_left_given.bend as Lg
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_room_rest.bend as Rr2
import ./lanes_state.bend as S

def Xs() -> Data:
  List<&2, U32>

# what the pass asks of the variables and the words, besides Mine
def Base.of(+two: Nat, +w: Nat, +gr: U32, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Gc.And(Lg.Given(two, w, bs), Gc.And(Bt.Vars.has(vs, Ma.Run(), 1), S.Link.is(bs, two, G.At.ground(), gr)))

def base.of(+two: Nat, +w: Nat, +tn: U32, +b: Bool, +pk: U32, +cl: U32, +gr: U32, +vs: Xs(), +bs: Mm.Buffers, h: Ao.Mine(two, w, tn, b, pk, cl, gr, vs, bs)) -> Base.of(two, w, gr, vs, bs):
  match h:
    case Tuple{Tuple{_, Tuple{+gv, _}}, Tuple{Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+lg, _}}}}}}, _}, Tuple{Tuple{_, Tuple{+ru, _}}, _}}}:
      (gv, (ru, lg))

def has.on(+two: Nat, +gr: U32, +bs: Mm.Buffers, +us: Mm.Buffers, +wr: Aw.Wrote(two, bs, us), h: Wn.Has(us, gr)) -> Wn.Has(bs, gr):
  match h:
    case Tuple{+z, +n}:
      (Aw.read(two, bs, us, 2, 0, 0, {==}, wr, z), n)

# LEMMA. gr: the checkpoint. What Wants asks of it
def has(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +us: Mm.Buffers, +gr: U32, +sm: Sw.Small(N.Prog.two(g)), +wr: Aw.Wrote(N.Prog.two(g), bs, us), +l: S.Link.is(bs, N.Prog.two(g), G.At.ground(), gr), +pa: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us)) -> Wn.Has(bs, gr):
  has.on(N.Prog.two(g), gr, bs, us, wr, Wn.has(i, g, q, s, r, e, w, w0, a, us, gr, Aw.link.on(N.Prog.two(g), bs, us, G.At.ground(), gr, sm, {==}, wr, l), pa))

# without work
# ------------

def lands.of(+two: Nat, +r: U32, +e: U32, +vs: Xs(), +bs: Mm.Buffers, +pk: U32, +cl: U32, +gr: U32, +xs: Xs(), +m: Nat, +sm: Sw.Small(two), +ru: Bt.Vars.has(vs, Ma.Run(), 1), +l: S.Link.is(bs, two, G.At.ground(), gr), +ha: Wn.Has(bs, gr), h: An.Runs(two, r, e, vs, bs, pk, cl, gr, xs, m)) -> Av.Lands(two, vs, bs):
  match h:
    case Tuple{+rv, Tuple{+w, +id}}:
      Av.lands(two, Ao.Reads(r), pk, Pt.Piece.of(cl), m, gr, rv, gr, vs, bs, xs, e, w, sm, ru, l, ha, id)

def idle.at(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers, +tn: U32, +pk: U32, +cl: U32, +gr: U32, +h1: Gc.Le(1n, w), +mi: Ao.Mine(N.Prog.two(g), w, tn, Ao.Reads(r), pk, cl, gr, vs, bs), +eb: {N.Other(r) == Me.Bit(Ao.Reads(r)) : U32}, +wr: Aw.Wrote(N.Prog.two(g), bs, us), +pa: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us),
    +t: At.Idle(N.All.tasks(a), N.Prog.two(g), us), h: Ak.Known(N.Turn{g, q, s, r, e, w}, w0, vs, bs, us), b: Base.of(N.Prog.two(g), w, gr, vs, bs)) -> Av.Lands(N.Prog.two(g), vs, bs):
  match h b:
    case Tuple{+xs, Tuple{+m, Tuple{+jo, Tuple{+se, Tuple{+rd, Tuple{+fc, Tuple{+rp, +wo}}}}}}} Tuple{+gv, Tuple{+ru, +l}}:
      +two = N.Prog.two(g)
      +sm = {Ab.small(two, w, bs, gv) : Sw.Small(two)}
      lands.of(two, r, e, vs, bs, pk, cl, gr, xs, m, sm, ru, l, has(i, g, q, s, r, e, w, w0, a, bs, us, gr, sm, wr, l, pa), An.runs(i, g, q, s, r, e, w, w0, a, vs, bs, us, tn, pk, cl, gr, xs, m, jo, se, rd, fc, rp, h1, mi, eb, wr, pa, t, wo))

# which of the two
# ----------------

# what the state says of the cells
def Cells.has(+g: N.Prog, +q: Ss.Fix, +a: S.All, +cs: S.Cells, +us: Mm.Buffers) -> Data:
  Hp.Ex(U32, m => Rr2.Has(g, q, a, cs, us, m))

def cells.has(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +cs: S.Cells, +us: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: N.Body.far(i, N.Turn{g, q, s, r, e, w}, 0n, a, cs, us, m, p, k, c)) -> Cells.has(g, q, a, cs, us):
  match h:
    case Tuple{Tuple{Tuple{Tuple{+f, Tuple{+re, _}}, Tuple{Tuple{+o, +wi}, +on}}, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{_, +n}, _}, _}}}}, Tuple{_, Tuple{_, Tuple{+me, _}}}}:
      (m, (f, (re, (o, (wi, (on, (n, me)))))))

# it has a task
def Works(+i: Maybe<&2, N.Far>, t: N.Turn, +a: S.All, +us: Mm.Buffers) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Hp.Ex(S.Cells, cs => Gc.And(Cells.has(g, q, a, cs, us), At.Busy(N.All.tasks(a), i, N.Turn{g, q, s, r, e, w}, S.Said.ids(N.All.said(a)), cs, us)))

def which.to(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +us: Mm.Buffers, +cs: S.Cells, +ha: Cells.has(g, q, a, cs, us), h: Gc.Alt(At.Idle(N.All.tasks(a), N.Prog.two(g), us), At.Busy(N.All.tasks(a), i, N.Turn{g, q, s, r, e, w}, S.Said.ids(N.All.said(a)), cs, us))) -> Gc.Alt(At.Idle(N.All.tasks(a), N.Prog.two(g), us), Works(i, N.Turn{g, q, s, r, e, w}, a, us)):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{x}:
      Inr{(cs, (ha, x))}

def which.at(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +us: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +cs: S.Cells, +p: U32, +k: U32, +c: U32, +ha: Cells.has(g, q, a, cs, us), no: Ap.Place(us, N.Prog.two(g)), ri: N.Root.idle(g, N.All.tasks(a), cs, us), h: N.Others.now.far(i, N.Turn{g, q, s, r, e, w}, 0n, a, N.All.tasks(a), cs, us, p, k, c)) -> Gc.Alt(At.Idle(N.All.tasks(a), N.Prog.two(g), us), Works(i, N.Turn{g, q, s, r, e, w}, a, us)):
  match h:
    case Tuple{_, Tuple{+tn, _}}:
      which.to(i, g, q, s, r, e, w, a, us, cs, ha, At.which(i, g, q, s, r, e, w, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs, us, sm, no, ri, tn))

def which.body(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +us: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +cs: S.Cells, +m: U32, +p: U32, +k: U32, +c: U32, +ha: Cells.has(g, q, a, cs, us), no: Ap.Place(us, N.Prog.two(g)), h: N.Body.far(i, N.Turn{g, q, s, r, e, w}, 0n, a, cs, us, m, p, k, c)) -> Gc.Alt(At.Idle(N.All.tasks(a), N.Prog.two(g), us), Works(i, N.Turn{g, q, s, r, e, w}, a, us)):
  match h:
    case Tuple{+ot, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{+ri, _}}, _}}}}}:
      which.at(i, g, q, s, r, e, w, w0, a, us, sm, cs, p, k, c, ha, no, ri, ot)

def which(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +us: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), no: Ap.Place(us, N.Prog.two(g)), h: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us)) -> Gc.Alt(At.Idle(N.All.tasks(a), N.Prog.two(g), us), Works(i, N.Turn{g, q, s, r, e, w}, a, us)):
  match h:
    case Tuple{+cs, Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{_, Tuple{+bo, _}}}}}}}:
      which.body(i, g, q, s, r, e, w, w0, a, us, sm, cs, m, p, k, c, cells.has(i, g, q, s, r, e, w, a, cs, us, m, p, k, c, bo), no, bo)

# A LANE WITH A TASK: all that it has
def Task(+t: N.Turn, +w0: Nat, +a: S.All, +j: N.Far, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, us => Gc.And(Gc.And(Ao.Opened(Some{j}, t, w0, a, vs, bs, us), Ak.Known(t, w0, vs, bs, us)), Works(Some{j}, t, a, us)))

def Goal(+t: N.Turn, +w0: Nat, +a: S.All, +j: N.Far, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Gc.Alt(Av.Lands(N.Turn.two(t), vs, bs), Task(t, w0, a, j, vs, bs))

def split.to(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +j: N.Far, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers, +tn: U32, +pk: U32, +cl: U32, +gr: U32, +h1: Gc.Le(1n, w), +op: Ao.Opened(Some{j}, N.Turn{g, q, s, r, e, w}, w0, a, vs, bs, us), +mi: Ao.Mine(N.Prog.two(g), w, tn, Ao.Reads(r), pk, cl, gr, vs, bs), +eb: {N.Other(r) == Me.Bit(Ao.Reads(r)) : U32}, +wr: Aw.Wrote(N.Prog.two(g), bs, us), +pa: Ap.Parked(Some{j}, N.Turn{g, q, s, r, e, w}, w0, a, us),
    +k: Ak.Known(N.Turn{g, q, s, r, e, w}, w0, vs, bs, us), h: Gc.Alt(At.Idle(N.All.tasks(a), N.Prog.two(g), us), Works(Some{j}, N.Turn{g, q, s, r, e, w}, a, us))) -> Goal(N.Turn{g, q, s, r, e, w}, w0, a, j, vs, bs):
  match h:
    case Inl{+t}:
      Inl{idle.at(Some{j}, g, q, s, r, e, w, w0, a, vs, bs, us, tn, pk, cl, gr, h1, mi, eb, wr, pa, t, k, base.of(N.Prog.two(g), w, tn, Ao.Reads(r), pk, cl, gr, vs, bs, mi))}
    case Inr{+t}:
      Inr{(us, ((op, k), t))}

def split.at(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +j: N.Far, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers, +tn: U32, +pk: U32, +cl: U32, +gr: U32, +h1: Gc.Le(1n, w), +op: Ao.Opened(Some{j}, N.Turn{g, q, s, r, e, w}, w0, a, vs, bs, us), +mi: Ao.Mine(N.Prog.two(g), w, tn, Ao.Reads(r), pk, cl, gr, vs, bs), +eb: {N.Other(r) == Me.Bit(Ao.Reads(r)) : U32}, +wr: Aw.Wrote(N.Prog.two(g), bs, us), +pa: Ap.Parked(Some{j}, N.Turn{g, q, s, r, e, w}, w0, a, us),
    +k: Ak.Known(N.Turn{g, q, s, r, e, w}, w0, vs, bs, us), h: An.Had(N.Prog.two(g), w, bs, pk)) -> Goal(N.Turn{g, q, s, r, e, w}, w0, a, j, vs, bs):
  match h:
    case Tuple{+gv, Tuple{+pz, +lp}}:
      +two = N.Prog.two(g)
      +sm = {Ab.small(two, w, bs, gv) : Sw.Small(two)}
      split.to(g, q, s, r, e, w, w0, a, j, vs, bs, us, tn, pk, cl, gr, h1, op, mi, eb, wr, pa, k, which(Some{j}, g, q, s, r, e, w, w0, a, us, sm, Ao.nope(two, bs, us, pk, sm, wr, lp, pz), pa))

# LEMMA
def split(+t: N.Turn, +w0: Nat, +a: S.All, +j: N.Far, +vs: Xs(), +bs: Mm.Buffers, +h1: Gc.Le(1n, M.Turn.w(t)), h: Ak.All(t, w0, a, j, vs, bs)) -> Goal(t, w0, a, j, vs, bs):
  match t h1 h:
    case N.Turn{+g, +q, +s, +r, +e, +w} +h1 Tuple{+us, Tuple{Tuple{+tn, Tuple{+pk, Tuple{+cl, Tuple{+gr, Tuple{+mi, Tuple{+eb, Tuple{+wr, +pa}}}}}}}, +k}}:
      split.at(g, q, s, r, e, w, w0, a, j, vs, bs, us, tn, pk, cl, gr, h1, (tn, (pk, (cl, (gr, (mi, (eb, (wr, pa))))))), mi, eb, wr, pa, k, An.had(N.Prog.two(g), w, tn, Ao.Reads(r), pk, cl, gr, vs, bs, mi))
