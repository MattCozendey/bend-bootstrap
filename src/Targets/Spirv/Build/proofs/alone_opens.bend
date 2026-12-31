# A lane alone: the first call of a turn
# ======================================
#
# The bytes of the input are in the lane, and the run is at the code of Rt.turn (starts of ../../../../Compiler/Select/proofs/own/last_runs.bend). FACT begun: then the lane is as alone_here.bend says, with no frame watched. FACT opens: from there the run comes to the first call of the turn, or it is stuck as Flow is.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_spec.bend as Ts
import ../../../../Compiler/Select/proofs/run_open.bend as Op
import ../../../../Compiler/Select/proofs/run_input.bend as Ri
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../Compiler/Select/proofs/own/last.bend as Ls
import ../../../../Compiler/Select/proofs/own/last_runs.bend as Lr
import ../../../../Compiler/Select/proofs/own/own_turn_spec.bend as TsN
import ../../../../Compiler/Select/proofs/own/frames_good.bend as Sg
import ./lane/sim_spec.bend as Ss9Q
import ./alone_here.bend as He
import ./alone_tight.bend as Ti
import ./alone_spec.bend as As
import ./alone_ends.bend as Ae
import ./alone_law.bend as Al
import ./lanes_block.bend as Bl
import ./lane/since.bend as NwQ
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_gather.bend as Lg
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Lq
import ../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/lane_marked_own.bend as Mw
import ../../../../Compiler/Runtime/proofs/gc_marks.bend as Mk
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Fix(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> Ss.Fix:
  Ss.Fix{y, lq, max, st, ps}

# what a lane with nothing on top is
def Side(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +q: R.Places, +us: Words(), +w: Nat, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots()) -> Data:
  He.Side(lq, y, max, q, us, Nil{}, w, 0n, None{}, m, r, g, new, old, Gc.Tree.nil{})

# The start of the turn
# ---------------------

# no cell is shown, so the end of the memory is free
def place.most(+y: Rt.Layout, +lq: Gc.Lim, +q: R.Places, +us: Words(), +w: Nat, +a: Nat, +b: Nat, h: Lc.Place(y, q, lq, Nil{}, us, w, a)) -> Lc.Place(y, q, lq, Nil{}, us, w, b):
  (p, (al, (n, (c, (ap, _))))) = h
  (p, (al, (n, (c, (ap, Unit{})))))

def marks.same(+w: Nat, +m: Words(), +n: Words(), +ws: He.Words.same(m, n, 960n, w), h: Lq.Marks(m, w, 0n, 0n)) -> Lq.Marks(n, w, 0n, 0n):
  (a, b) = h
  (Equal.trans(Nt.Wd, Nt.Mem.get(n, w), Nt.Mem.get(m, w), Nt.Wd.num{0n}, Kp.words.first(960n, m, n, w, {==}, ws), a),
    Equal.trans(Nt.Wd, Nt.Mem.get(n, Nat.add(959n, w)), Nt.Mem.get(m, Nat.add(959n, w)), Nt.Wd.num{0n}, Kp.words.first(1n, m, n, Nat.add(959n, w), {==}, He.drop(959n, 1n, m, n, w, ws)), b))

def side.in(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +q: R.Places, +us: Words(), +w: Nat, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +a: Nat, place: Lc.Place(y, q, lq, Nil{}, us, w, a), mk: Lq.Marks(m, w, 0n, 0n), fit: Lc.Fits(y, q, r, new, old),
  end: {Gc.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, eng: En.Engine(g), least: Gc.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), em: {Hp.Eng.max(g) == max : Nat}, fl: Ah.Flats(m, max), room: Gc.Regs.room(r, 0n), li: He.Limits(lq, y, m, r, g)) -> Side(y, lq, max, q, us, w, m, r, g, new, old):
  (place.most(y, lq, q, us, w, a, Lg.Most(g), place), (Inl{({==}, (mk, Unit{}))}, (fit, ((end, (eng, least)), ((Unit{}, Unit{}), (em, (fl, (room, li))))))))

# the heap when Rt.turn starts: the input is in the lane l, whose memory was m at the end of Rt.alloc
def begun(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +q: R.Places, +us: Words(), +w: Nat, +m0: Words(), +g0: Hp.Eng, +low: Gc.Le(Nu.n24(), w), +at: Gc.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(q)), +a: Nat, +place: Lc.Place(y, q, lq, Nil{}, us, w, a), +mk: Lq.Marks(m0, w, 0n, 0n), +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(),
  +live: Ls.Live(Ae.Lane(q, w, m0, g0, low, at), y, lq, max, r, g, new, old), +few: Ri.Flat(Nt.Mem.get(m, Nt.Flat.at()), max), +z: Gc.Tree, +i: List<&2, Word(8n)>, +w2: Nt.Wd, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(),
  b: TsN.Begun(Lr.With.deep(Ae.Lane(q, w, m0, g0, low, at), r, Hp.Eng.pages(g), us), y, lq, max, Nt.Mem.get(m, Nt.Flat.at()), Hp.Eng.oks(g), z, i, Ss.Here{m2, r2, g2, new2, old2}, w2)) -> Side(y, lq, max, q, us, w, m2, r2, g2, new2, old2):
  (((+fit, ((_, (_, (_, (+hp, +em)))), (_, +pg))), ((+fe, (_, (+ts, _))), +ak)), (+room, _)) = b
  +l = Ae.Lane(q, w, m0, g0, low, at)
  +em0 = {Ow.max.eq(Ls.at(l, r, Hp.Eng.pages(g)), y, lq, max, r, g, new, old, Ls.block(l, y, lq, max, r, g, new, old, live)) : {Hp.Eng.max(g) == max : Nat}}
  +pm = {Equal.trans(Nat, Hp.Eng.max(g2), max, Hp.Eng.max(g), em, Equal.sym(Nat, Hp.Eng.max(g), max, em0)) : {Hp.Eng.max(g2) == Hp.Eng.max(g) : Nat}}
  +end = {Equal.trans(Nat, Gc.Regs.end(r2), Gc.Regs.end(r), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), Equal.trans(Nat, Gc.Regs.end(r2), Gc.Regs.end(Hp.Regs.at(r, Gc.Regs.hp(r2))), Gc.Regs.end(r), Equal.cong(Gc.Regs, Nat, s => Gc.Regs.end(s), r2, Hp.Regs.at(r, Gc.Regs.hp(r2)), hp), He.end.at(r, Gc.Regs.hp(r2))), Ls.end.eq(l, y, lq, max, r, g, new, old, live)) : {Gc.Regs.end(r2) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}}
  side.in(y, lq, max, q, us, w, m2, r2, g2, new2, old2, a, place, marks.same(w, m0, m2, ts, mk), fit, (%Equal.sym(Nat, Hp.Eng.pages(g2), Hp.Eng.pages(g), pg) : {Gc.Regs.end(r2) == Nat.mul(_, Nt.Page.words()) : Nat}; end), He.engine.like(g, g2, pg, pm, Ls.engine(l, y, lq, max, r, g, new, old, live)),
    (%Equal.sym(Nat, Hp.Eng.pages(g2), Hp.Eng.pages(g), pg) : Gc.Le(Rt.Layout.pages(y), _); Ls.firsts(l, y, lq, max, r, g, new, old, live)), em, (%Equal.sym(Nt.Wd, Nt.Mem.get(m2, Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), fe) : Ri.Flat(_, max); few), room,
    He.limits.at(lq, y, m, r, g, m2, r2, g2, Gc.Regs.hp(r2), hp, pm, (%Equal.sym(List<&2, Bool>, Hp.Eng.oks(g2), Hp.Eng.oks(g), ak) : Ah.Drops(Hp.Eng.oks(g), _); Ah.drops.refl(Hp.Eng.oks(g))), (Ls.granted(l, y, lq, max, r, g, new, old, live), Ls.bounds(l, y, lq, max, r, g, new, old, live))))

# The first call
# --------------

# as Mk.Makes and Op.Opens
def Makes(+z: As.Lone, +n: Nat, +c: Ss.Call, +r: Nt.Res) -> Data:
  Gc.Alt(Gc.And({n == 0n : Nat}, {r == Nt.Res.more{} : Nt.Res}), Hp.Ex(Nat, p => Gc.And({n == 1n+p : Nat}, As.Is.call(z, c, p, r))))

def Opens(+z: As.Lone, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Gc.And({Fl.State.step(As.bs(z), Fs.Turn.start(f, i)) == Fl.Step.stuck{} : Fl.Step}, Hp.Ex(Nt.State, s => {r == Nt.Res.ret{Nt.Status.none(), s} : Nt.Res})),
    Hp.Ex(Ss.Call, c => Gc.And({Fl.State.step(As.bs(z), Fs.Turn.start(f, i)) == Ss.Call.step(As.bs(z), c) : Fl.Step}, Gc.And(Gc.Le(Rd.Call.words(c), 2n+Fs.State.words(Fs.Turn.start(f, i))), Makes(z, n, c, r)))))

def Own(+q: R.Places, +us: Words(), +w: Nat, +m: Words(), +r: Gc.Regs, +g: Hp.Eng) -> Ow.Own:
  He.Own(q, us, Nil{}, w, m, r, Lg.Most(g), He.Pages(None{}, g), 0n, Ts.Turn.frame())

def state.eq(+q: R.Places, +us: Words(), +w: Nat, +o: Ow.Own, +m: Words(), +r0: Gc.Regs, +g0: Hp.Eng, h: Ss.Here) -> {SsQ.Here.state(Own(q, us, w, m, r0, g0), h) == Bl.Lane.state(Bl.Where{q, us, Nil{}, w, 0n, None{}}, h) : Nt.State}:
  match h:
    case Ss.Here{+n, Gc.Regs{_, _, _, _, _, _, _, _}, +g, _, _}:
      {==}

def each(xs: Gc.Tree, +q: R.Places, +us: Words(), +w: Nat, +m0: Words(), +r0: Gc.Regs, +g0: Hp.Eng, +m: Words(), +new: Spots(), +old: Spots(), ws: Words(), h: Ow.Holds.all(Own(q, us, w, m0, r0, g0), xs, m, new, old, ws)) -> Bl.Sees.each(xs, m, new, old, Nil{}, ws):
  match xs ws h:
    case Gc.Tree.nil{} Nil{} _:
      Unit{}
    case Gc.Tree.con{+x, +rest} Con{+v, +more} Tuple{a, b}:
      (Mw.plain(x, m, new, old, Nil{}, 0n, Ts.Turn.frame(), v, a), each(rest, q, us, w, m0, r0, g0, m, new, old, more, b))
    case Gc.Tree.nil{} Con{_, _} e:
      Empty.absurd(Bl.Sees.each(Gc.Tree.nil{}, m, new, old, Nil{}, ws), e)
    case Gc.Tree.con{_, _} Nil{} e:
      Empty.absurd(Bl.Sees.each(xs, m, new, old, Nil{}, Nil{}), e)
    case Gc.Tree.leaf{_} _ e:
      Empty.absurd(Bl.Sees.each(xs, m, new, old, Nil{}, ws), e)
    case Gc.Tree.cell{_, _, _} _ e:
      Empty.absurd(Bl.Sees.each(xs, m, new, old, Nil{}, ws), e)

# the lane at the first call
def tight(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +q: R.Places, +us: Words(), +w: Nat, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +side: Side(y, lq, max, q, us, w, m, r, g, new, old), h: Ss.Here,
  live: SsQ.Here.tight(Own(q, us, w, m, r, g), Ss.Fix{y, lq, max, st, ps}, h), since: NwQ.Since(Own(q, us, w, m, r, g), Ss.Fix{y, lq, max, st, ps}, Ss.Here{m, r, g, new, old}, h)) -> As.tight(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, h):
  match h live since:
    case Ss.Here{+m3, +r3, +g3, +new3, +old3} Tuple{lv, +room} si:
      Ti.tight(lq, y, max, q, us, Nil{}, w, 0n, None{}, m3, r3, g3, new3, old3, Gc.Tree.nil{}, st, ps,
        L.fst(Side(y, lq, max, q, us, w, m3, r3, g3, new3, old3), Sh.Stays(Nil{}, m, m3), He.back(lq, y, max, q, us, Nil{}, w, 0n, None{}, m, r, g, new, old, Gc.Tree.nil{}, st, ps, 0n, Ts.Turn.frame(), side, m3, r3, g3, new3, old3, lv, room, si)))

def all.of(+q: R.Places, +us: Words(), +w: Nat, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +xs: Gc.Tree, +ws: Words(), h: Ss.Here, a: SsQ.Here.all(Own(q, us, w, m, r, g), h, xs, ws)) -> Bl.Lane.all(Bl.Where{q, us, Nil{}, w, 0n, None{}}, h, xs, ws):
  match h a:
    case Ss.Here{+m3, _, _, +new3, +old3} e:
      each(xs, q, us, w, m, r, g, m3, new3, old3, ws, e)

def call.of(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +q: R.Places, +us: Words(), +w: Nat, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +side: Side(y, lq, max, q, us, w, m, r, g, new, old), +c: Ss.Call, +p: Nat, +z0: Nt.Res, +z1: Nt.Res, +e: {z0 == Leg.Last(z1, As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w})) : Nt.Res},
  h: Ss9Q.Is.call(Own(q, us, w, m, r, g), As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}), Ss.Here{m, r, g, new, old}, Ss.Fix{y, lq, max, st, ps}, c, p, z1)) -> As.Is.call(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, c, p, z0):
  (+o, (+ws, (+k, (+er, (names, (live, (al, (good, si)))))))) = h
  +fs = As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w})
  +s1 = SsQ.Here.state(Own(q, us, w, m, r, g), k)
  (o, (ws, (k, (Equal.trans(Nt.Res, z0, Leg.Last(z1, fs), Ss.Go.run(p, o, ws, As.state(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, k), fs), e,
      (%Equal.sym(Nt.Res, z1, Ss9Q.Go.leg(p, o, ws, s1), er) : {Leg.Last(_, fs) == Ss.Go.run(p, o, ws, As.state(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, k), fs) : Nt.Res};
        (%state.eq(q, us, w, Own(q, us, w, m, r, g), m, r, g, k) : {Leg.Last(Ss9Q.Go.leg(p, o, ws, s1), fs) == Ss.Go.run(p, o, ws, _, fs) : Nt.Res}; Al.leg.last(o, p, ws, s1, fs)))),
    (names, (tight(y, lq, max, st, ps, q, us, w, m, r, g, new, old, side, k, live, si), (all.of(q, us, w, m, r, g, Ss.Call.trees(c), ws, k, al), Sg.plain(Own(q, us, w, m, r, g), c, good))))))))
