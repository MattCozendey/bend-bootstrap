# A lane that writes that there are no pieces goes on
# ===================================================
#
# As told of ./lanes_shows_short.bend, for the link base or many with the value 0. LEMMA told: the turn goes on, when the lane writes the link.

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
import ./lanes_shows_short.bend as Sh2
import ./lanes_links_sim.bend as Ms
import ./lanes_shows_count.bend as Cu
import ./lanes_shows_ends.bend as Ed
import ./lanes_wants_near.bend as Nr
import ./lanes_wants_pair.bend as Pi
import ./lanes_shows_quiet.bend as Qu
import ./lanes_shows_word.bend as Wd
import ./lanes_wants_wrote.bend as Wt
import ./lanes_state.bend as S
import ./lanes_links_join.bend as Jn
import ./lanes_links_looks.bend as Lo
import ./lanes_links_same.bend as Sm
import ./lanes_links_sim.bend as R
import ./lanes_links_tasks.bend as Tt
import ./lanes_links_vars.bend as Tv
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

def shared(+l: Nat, +two: Nat, +v: Bs(), +u: Bs(), +bs: Bs(), +ds: Bs(), +m: R.Sim(two, v, u), +a: S.View.of(bs, l, two, v), +b: S.View.of(ds, l, two, u)) -> Gc.And({Mm.Buffers.at(ds, 1) == Mm.Buffers.at(bs, 1) : Mb()}, {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(bs, 3) : Mb()}):
  +sa = Tk.shared.at(v, bs, Ko.Start(l, two), Ko.Size(two), a)
  +sb = Tk.shared.at(u, ds, Ko.Start(l, two), Ko.Size(two), b)
  +sm = R.shared(two, v, u, m)
  (Equal.sym(Mb(), Mm.Buffers.at(bs, 1), Mm.Buffers.at(ds, 1), Tk.same.back(v, bs, u, ds, 1, Tk.same.one(v, bs, sa), Tk.same.one(u, ds, sb), Tk.same.one(u, v, sm))),
    Equal.sym(Mb(), Mm.Buffers.at(bs, 3), Mm.Buffers.at(ds, 3), Tk.same.back(v, bs, u, ds, 3, Tk.same.three(v, bs, sa), Tk.same.three(u, ds, sb), Tk.same.three(u, v, sm))))

# c: how many frames the lane watches, v: what it sees
def told.at(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +jj: N.Far, +b0: Bs(), +li: Bool, +b: Nat, +c: Nat, +i: Nat, +t: U32, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +us: Bs(), +y: Bs(), +x2: Vs(), +z2: Vs(), +ds: Bs(), +es: Bs(), +fs: Bs(), +bd: Lc.Bound(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0)), +hl: Gc.Le(1n+l, 64n), +he: Tw.Is(vs, G.Ent(), Gr.U(c)), +lc: Gc.Le(c, 24n), +ht: Ed.Here(l, N.Prog.two(g), b, vs, bs, v, i, t),
  +va: Lc.Lane.vars(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}), +bu: L.Busy(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}), +lk: Lc.Looks.by(Lc.After.code(), Gr.U(l), Me.St{vs, bs}), +sl: Lc.Slot(N.Prog.two(g), Me.St{vs, bs}), +bw: Lo.Bound(vs), +ro: Re.Room(N.Prog.two(g)), +mu: Re.Memory.fits(us), +mb: Re.Memory.fits(bs), +fi: Jn.Fine(N.Turn{g, x, s, r0, e0, wd}, w0), +mo: S.Link.is(us, N.Prog.two(g), G.At.mode(), G.Mode.none()), +cc: S.Cells, +ba: S.All, +ia: N.Far, +be: Ms.Begins(l, Some{ia}),
  +db: Pi.Double(Lc.Due.code(), l, N.Prog.two(g), Wt.Num(li), vs, v, bs, ws, us, y, x2, z2, ds, es, fs), op: Jn.Open(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), us, Me.St{vs, bs}, cc, ba, ia)) -> Ln.After.at(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}, cc, ba, Me.St{Nil{}, us}):
  match ht db:
    case Tuple{Tuple{+se, Tuple{+sz, +sm}}, Tuple{Tuple{+rm, +pl}, _}} Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, +rd}}}}, Tuple{Tuple{+re, +rf}, Tuple{_, Tuple{_, Tuple{+w1, +w2}}}}}:
      +two = N.Prog.two(g)
      +cs = Sh2.None.cells()
      +h = {Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0) : L.Here}
      +u = {Wd.Told(two, Wt.Num(li), 0, v) : Bs()}
      +wb = {Wt.before(Lc.Due.code(), g, l, cs, li, vs, v, bs, ws, us, y, x2, z2, ds, es, fs, hl, ro, sm, sz, mb, se, db) : Sm.Ws(g, l, cs, li, bs, ds)}
      +mv = {Tv.moved(g, l, cs, li, bs, ds, wb) : Tt.Moved(two, l, bs, ds)}
      +ek = {Sh2.epoch(h, Me.St{vs, bs}, va) : N.Lane.link(bs, two, l, 47, e0)}
      +sh = {shared(l, two, v, u, bs, ds, Nr.sim(two, Wt.Num(li), v, Wt.tells(li), sm, sz), w1, w2) : Gc.And({Mm.Buffers.at(ds, 1) == Mm.Buffers.at(bs, 1) : Mb()}, {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(bs, 3) : Mb()})}
      +ed = {Sh2.due.does(Gr.U(l), vs, bs, ds, rd) : {L.Does(Lc.After.code(), Gr.U(l), Me.St{vs, bs}) == L.Does(Lc.Quiet.code(), Gr.U(l), Me.St{vs, ds}) : Ms()}}
      Sh2.done(Lc.Quiet.code(), h, Me.St{vs, bs}, Me.St{vs, ds}, us, Me.St{z2, fs}, cc, ba, ia, bd,
        ((Tv.vars(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0, cs, li, b, vs, bs, ds, rm, wb, pl, va), Tv.busy(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0, vs, bs, ds, mv, bu)),
          (Lo.looks(Lc.After.code(), l, two, b, c, e0, vs, bs, ds, sm, rm, he, lc, bw, pl, mv, ek, Tv.lane.link(l, two, bs, ds, 47n, e0, {==}, {==}, mv, ek), K.p2.fst({Mm.Buffers.at(ds, 1) == Mm.Buffers.at(bs, 1) : Mb()}, {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(bs, 3) : Mb()}, sh), ed, lk),
            (Lo.slot(two, vs, bs, ds, K.p2.snd({Mm.Buffers.at(ds, 1) == Mm.Buffers.at(bs, 1) : Mb()}, {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(bs, 3) : Mb()}, sh), sl), (c, (he, lc))))),
        (Me.St{ws, es}, (re, rf)), ed, {==}, Jn.on(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0, li, cc, us, fs, Me.St{vs, bs}, Me.St{vs, ds}, ba, ia, fi, {==}, cz => Wt.saved(Lc.Due.code(), g, l, cz, li, vs, v, bs, ws, us, y, x2, z2, ds, es, fs, hl, ro, sm, mu, db),
          Wt.saved(Lc.Due.code(), g, l, cc, li, vs, v, bs, ws, us, y, x2, z2, ds, es, fs, hl, ro, sm, mu, db), mo, be, op))

# LEMMA
def told(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +jj: N.Far, +b0: Bs(), +li: Bool, +b: Nat, +c: Nat, +i: Nat, +t: U32, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +us: Bs(), +bd: Lc.Bound(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0)), +hl: Gc.Le(1n+l, 64n), +he: Tw.Is(vs, G.Ent(), Gr.U(c)), +lc: Gc.Le(c, 24n), +ht: Ed.Here(l, N.Prog.two(g), b, vs, bs, v, i, t),
  +va: Lc.Lane.vars(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}), +bu: L.Busy(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}), +lk: Lc.Looks.by(Lc.After.code(), Gr.U(l), Me.St{vs, bs}), +sl: Lc.Slot(N.Prog.two(g), Me.St{vs, bs}), +bw: Lo.Bound(vs), +ro: Re.Room(N.Prog.two(g)), +mu: Re.Memory.fits(us), +mb: Re.Memory.fits(bs), +fi: Jn.Fine(N.Turn{g, x, s, r0, e0, wd}, w0), +mo: S.Link.is(us, N.Prog.two(g), G.At.mode(), G.Mode.none()), +cc: S.Cells, +ba: S.All, +ia: N.Far, +be: Ms.Begins(l, Some{ia}),
  db: Pi.Doubles(Lc.Due.code(), l, N.Prog.two(g), Wt.Num(li), vs, v, bs, ws, us), op: Jn.Open(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), us, Me.St{vs, bs}, cc, ba, ia)) -> Ln.After.at(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}, cc, ba, Me.St{Nil{}, us}):
  match db:
    case Tuple{+y, Tuple{+x2, Tuple{+z2, Tuple{+ds, Tuple{+es, Tuple{+fs, +k}}}}}}:
      told.at(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0, li, b, c, i, t, vs, v, bs, ws, us, y, x2, z2, ds, es, fs, bd, hl, he, lc, ht, va, bu, lk, sl, bw, ro, mu, mb, fi, mo, cc, ba, ia, be, k, op)
