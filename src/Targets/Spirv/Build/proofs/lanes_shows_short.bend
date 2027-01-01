# Without room the lane says so, and ends the pass
# ================================================
#
# The arm of Shows.law (./lanes_lane_call.bend) without room in the nursery. The lane writes the link full or short, or it said so already.
#
#   told     LEMMA: the turn goes on, when the lane writes the link
#   short    LEMMA: the turn goes on without room

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/proofs/lets.bend as Lt
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/pass_end.bend as Pe
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/top_twice.bend as Tw
import ../../Machine/proofs/writes.bend as W
import ./lanes_end_there.bend as Et
import ./lanes_first_step.bend as Fs
import ./lanes_goes_runs.bend as Gs
import ./lanes_inside_ran.bend as Ir
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_lane_named.bend as Ln
import ./lanes_after_quiet.bend as Aq
import ./lanes_lane_ends.bend as En
import ./lanes_lane_quiet.bend as Lq
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_on_view.bend as V
import ./lanes_quits_saves.bend as Qs
import ./lanes_rest.bend as Re
import ./lanes_saves_on.bend as So
import ./lanes_shows_asked.bend as Ak
import ./lanes_shows_count.bend as Cu
import ./lanes_shows_ends.bend as Ed
import ./lanes_shows_near.bend as Nr
import ./lanes_shows_pair.bend as Pi
import ./lanes_shows_quiet.bend as Qu
import ./lanes_shows_still.bend as Sq
import ./lanes_shows_word.bend as Wd
import ./lanes_shows_wrote.bend as Wt
import ./lanes_state.bend as S
import ./lanes_told_join.bend as Jn
import ./lanes_told_looks.bend as Lo
import ./lanes_told_same.bend as Sm
import ./lanes_told_sim.bend as R
import ./lanes_told_tasks.bend as Tt
import ./lanes_told_vars.bend as Tv
import ./lanes_turn_keeps.bend as Tk

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Ms() -> Data:
  Maybe<&2, Me.St>

def None.cells() -> S.Cells:
  S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}

# The buffers that the lanes share
# --------------------------------

def shared(+l: Nat, +two: Nat, +v: Bs(), +u: Bs(), +bs: Bs(), +ds: Bs(), +m: R.Sim(two, v, u), +a: S.View.of(bs, l, two, v), +b: S.View.of(ds, l, two, u)) -> Gc.And({Mm.Buffers.at(ds, 1) == Mm.Buffers.at(bs, 1) : Mb()}, {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(bs, 3) : Mb()}):
  +sa = Tk.shared.at(v, bs, Ko.Start(l, two), Ko.Size(two), a)
  +sb = Tk.shared.at(u, ds, Ko.Start(l, two), Ko.Size(two), b)
  +sm = R.shared(two, v, u, m)
  (Equal.sym(Mb(), Mm.Buffers.at(bs, 1), Mm.Buffers.at(ds, 1), Tk.same.back(v, bs, u, ds, 1, Tk.same.one(v, bs, sa), Tk.same.one(u, ds, sb), Tk.same.one(u, v, sm))),
    Equal.sym(Mb(), Mm.Buffers.at(bs, 3), Mm.Buffers.at(ds, 3), Tk.same.back(v, bs, u, ds, 3, Tk.same.three(v, bs, sa), Tk.same.three(u, ds, sb), Tk.same.three(u, v, sm))))

# The turn goes on, when the lane writes the link
# -----------------------------------------------

# the rest of the pass is the quiet block from z1, for the same cells and tasks
def done(+c: Sh.Code, +h: L.Here, +z: Me.St, +z1: Me.St, +u: Bs(), +w: Me.St, +cc: S.Cells, +ba: S.All, +ia: N.Far, +bd: Lc.Bound(h), +v: Ln.Called.vars(c, h, z1), +r: Ln.Called.runs(h, z1, w), +ec: {L.Does(Lc.After.code(), L.Here.n(h), z) == L.Does(Lc.Quiet.code(), L.Here.n(h), z1) : Ms()}, +e2: {L.Does(c, L.Here.n(h), z1) == L.Does(Lc.Quiet.code(), L.Here.n(h), z1) : Ms()},
  op: Jn.Open(h, C.St.bs(w), z1, cc, ba, ia)) -> Ln.After.at(h, z, cc, ba, Me.St{Nil{}, u}):
  match op:
    case Tuple{me, Tuple{_, +op}}:
      Aq.after(c, h, z, z1, Me.St{Nil{}, u}, w, cc, cc, ba, ba, ia, bd, me, v, r, op, ec, e2, Aq.self(h, z1, cc, ba, ia, w, u, op), Inl{{==}})

def due.does(+n: U32, +vs: Vs(), +bs: Bs(), +ds: Bs(), h: {L.Does(Lc.Due.code(), n, Me.St{vs, bs}) == Some{Me.St{vs, ds}} : Ms()}) -> {L.Does(Lc.After.code(), n, Me.St{vs, bs}) == L.Does(Lc.Quiet.code(), n, Me.St{vs, ds}) : Ms()}:
  Lt.seq(G.Group.slice(Lc.Due.code()), G.Group.slice(Lc.Quiet.code()), n, vs, bs, vs, ds, h)

def epoch(+h: L.Here, +z: Me.St, v: Lc.Lane.vars(h, z)) -> N.Lane.link(C.St.bs(z), L.Here.two(h), L.Here.l(h), G.At.epoch(), L.Turn.e(L.Here.t(h))):
  match v:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ek, _}}}}}}}}:
      ek

# c: how many frames the lane watches, v: what it sees
def told.at(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +jj: N.Far, +b0: Bs(), +li: Bool, +b: Nat, +c: Nat, +i: Nat, +t: U32, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +us: Bs(), +y: Bs(), +x2: Vs(), +z2: Vs(), +ds: Bs(), +es: Bs(), +fs: Bs(), +bd: Lc.Bound(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0)), +hl: Gc.Le(1n+l, 64n), +he: Tw.Is(vs, G.Ent(), Gr.U(c)), +lc: Gc.Le(c, 24n), +ht: Ed.Here(l, N.Prog.two(g), b, vs, bs, v, i, t),
  +va: Lc.Lane.vars(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}), +bu: L.Busy(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}), +lk: Lc.Looks.by(Lc.After.code(), Gr.U(l), Me.St{vs, bs}), +sl: Lc.Slot(N.Prog.two(g), Me.St{vs, bs}), +bw: Lo.Bound(vs), +ro: Re.Room(N.Prog.two(g)), +mu: Re.Memory.fits(us), +mb: Re.Memory.fits(bs), +fi: Jn.Fine(N.Turn{g, x, s, r0, e0, wd}, w0), +wa: Jn.Was(l, li, N.Prog.two(g), us), +mo: R.Many(l, N.Prog.two(g), us),
  +db: Pi.Double(Lc.Due.code(), l, N.Prog.two(g), Ak.Num(li), vs, v, bs, ws, us, y, x2, z2, ds, es, fs), +cc: S.Cells, +ba: S.All, +ia: N.Far, op: Jn.Open(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), us, Me.St{vs, bs}, cc, ba, ia)) -> Ln.After.at(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}, cc, ba, Me.St{Nil{}, us}):
  match ht db:
    case Tuple{Tuple{+se, Tuple{+sz, +sm}}, Tuple{Tuple{+rm, +pl}, _}} Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, +rd}}}}, Tuple{Tuple{+re, +rf}, Tuple{_, Tuple{_, Tuple{+w1, +w2}}}}}:
      +two = N.Prog.two(g)
      +cs = None.cells()
      +h = {Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0) : L.Here}
      +u = {Wd.Told(two, Ak.Num(li), 1, v) : Bs()}
      +wb = {Wt.before(Lc.Due.code(), g, l, cs, li, vs, v, bs, ws, us, y, x2, z2, ds, es, fs, hl, ro, sm, sz, mb, se, db) : Sm.Ws(g, l, cs, li, bs, ds)}
      +mv = {Tv.moved(g, l, cs, li, bs, ds, wb) : Tt.Moved(two, l, bs, ds)}
      +ek = {epoch(h, Me.St{vs, bs}, va) : N.Lane.link(bs, two, l, 47, e0)}
      +sh = {shared(l, two, v, u, bs, ds, Nr.sim(two, Ak.Num(li), v, Wt.tells(li), sm, sz), w1, w2) : Gc.And({Mm.Buffers.at(ds, 1) == Mm.Buffers.at(bs, 1) : Mb()}, {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(bs, 3) : Mb()})}
      +ed = {due.does(Gr.U(l), vs, bs, ds, rd) : {L.Does(Lc.After.code(), Gr.U(l), Me.St{vs, bs}) == L.Does(Lc.Quiet.code(), Gr.U(l), Me.St{vs, ds}) : Ms()}}
      done(Lc.Quiet.code(), h, Me.St{vs, bs}, Me.St{vs, ds}, us, Me.St{z2, fs}, cc, ba, ia, bd,
        ((Tv.vars(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0, cs, li, b, vs, bs, ds, rm, wb, pl, va), Tv.busy(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0, vs, bs, ds, mv, bu)),
          (Lo.looks(Lc.After.code(), l, two, b, c, e0, vs, bs, ds, sm, rm, he, lc, bw, pl, mv, ek, Tv.lane.link(l, two, bs, ds, 47n, e0, {==}, {==}, mv, ek), K.p2.fst({Mm.Buffers.at(ds, 1) == Mm.Buffers.at(bs, 1) : Mb()}, {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(bs, 3) : Mb()}, sh), ed, lk),
            (Lo.slot(two, vs, bs, ds, K.p2.snd({Mm.Buffers.at(ds, 1) == Mm.Buffers.at(bs, 1) : Mb()}, {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(bs, 3) : Mb()}, sh), sl), (c, (he, lc))))),
        (Me.St{ws, es}, (re, rf)), ed, {==}, Jn.on(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0, li, cc, us, fs, Me.St{vs, bs}, Me.St{vs, ds}, ba, ia, fi, {==}, cz => Wt.saved(Lc.Due.code(), g, l, cz, li, vs, v, bs, ws, us, y, x2, z2, ds, es, fs, hl, ro, sm, mu, db),
          Wt.saved(Lc.Due.code(), g, l, cc, li, vs, v, bs, ws, us, y, x2, z2, ds, es, fs, hl, ro, sm, mu, db), wa, mo, op))

# LEMMA
def told(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +jj: N.Far, +b0: Bs(), +li: Bool, +b: Nat, +c: Nat, +i: Nat, +t: U32, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +us: Bs(), +bd: Lc.Bound(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0)), +hl: Gc.Le(1n+l, 64n), +he: Tw.Is(vs, G.Ent(), Gr.U(c)), +lc: Gc.Le(c, 24n), +ht: Ed.Here(l, N.Prog.two(g), b, vs, bs, v, i, t),
  +va: Lc.Lane.vars(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}), +bu: L.Busy(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}), +lk: Lc.Looks.by(Lc.After.code(), Gr.U(l), Me.St{vs, bs}), +sl: Lc.Slot(N.Prog.two(g), Me.St{vs, bs}), +bw: Lo.Bound(vs), +ro: Re.Room(N.Prog.two(g)), +mu: Re.Memory.fits(us), +mb: Re.Memory.fits(bs), +fi: Jn.Fine(N.Turn{g, x, s, r0, e0, wd}, w0), +wa: Jn.Was(l, li, N.Prog.two(g), us), +mo: R.Many(l, N.Prog.two(g), us),
  db: Pi.Doubles(Lc.Due.code(), l, N.Prog.two(g), Ak.Num(li), vs, v, bs, ws, us), +cc: S.Cells, +ba: S.All, +ia: N.Far, op: Jn.Open(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), us, Me.St{vs, bs}, cc, ba, ia)) -> Ln.After.at(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}, cc, ba, Me.St{Nil{}, us}):
  match db:
    case Tuple{+y, Tuple{+x2, Tuple{+z2, Tuple{+ds, Tuple{+es, Tuple{+fs, +k}}}}}}:
      told.at(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0, li, b, c, i, t, vs, v, bs, ws, us, y, x2, z2, ds, es, fs, bd, hl, he, lc, ht, va, bu, lk, sl, bw, ro, mu, mb, fi, wa, mo, k, cc, ba, ia, op)
