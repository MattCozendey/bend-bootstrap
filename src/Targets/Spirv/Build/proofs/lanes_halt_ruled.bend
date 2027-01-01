# The collection of a stop, as a run that a rule sees
# ===================================================
#
# collect and stopped of ./lanes_halt_trees.bend, for the run with the rule of ../../../../Compiler/Runtime/proofs/low_seen.bend: so Ways.hops.law of ./lanes_hops.bend can take it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sel
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_sim.bend as Sm
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../Compiler/Runtime/proofs/gc_core.bend as Cr
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as C
import ../../../../Compiler/Runtime/proofs/lane_collected.bend as Cd
import ../../../../Compiler/Runtime/proofs/lane_gather.bend as Ga
import ../../../../Compiler/Runtime/proofs/lane_halted.bend as Hd
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_reserve.bend as Rv
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_whole.bend as W
import ../../../../Compiler/Runtime/proofs/lane_stopped.bend as Sd
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/rel_pure.bend as Pu
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/group.bend as G
import ../../Model/shared/memory.bend as Mm
import ./lanes_enter_control.bend as Cc
import ./lanes_state.bend as S
import ./lanes_apart.bend as Ap
import ./lanes_words.bend as Lw
import ./lanes_now.bend as N
import ./lanes_halt_places.bend as P
import ./lanes_halt_trees.bend as T
import ./seen_stop/stopped.bend as Sd0
import ./seen_col/plain_lane_collected.bend as Cd0
import ../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9

def Got.goes(+own9: Gv9.Low, +ps: T.Spots(), +on: Bool, e: T.Got, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +shown: T.Spots(), +start: Nat, +lim: Nat, +base: Nat, +z: Nat, +r: Gc.Regs, +us: T.Words(), +m: T.Words(), +g: Hp.Eng, +ds: T.Blks(), +ws: T.Words(), +a: Nat, +f: Nt.Fn) -> Type:
  match e:
    case T.Got{+x, +ys, +zs, +top}:
      Cd0.Finished(own9, y, R.Places{start, lim, z}, Hd.None(), shown, us, Hd.After(us, z), Sd.Aim(y, a, z, top, ps, on), fs, P.First(base), x, m, r, g, ws, ys, zs, a, f, ds)

# the rule of the collection: no word before the watched frames, and their last word is not stored
def Rule(+base: Nat) -> Gv9.Low:
  Gv9.Low{Nat.sub(P.First(base), 4n), Nil{}, Nat.add(959n, P.First(base))}

def rule.all(+base: Nat, +far: Gc.Le(Nat.add(4n, S.Watch.words()), base)) -> Sd0.All(Rule(base), P.First(base)):
  ({==}, (L.le.eq(Nat.add(4n, Nat.sub(P.First(base), 4n)), P.First(base), K.le.sub(4n, P.First(base), P.first.four(base, far))), {==}))

def Collected(+ps: T.Spots(), +on: Bool, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +shown: T.Spots(), +news: T.Spots(), +olds: T.Spots(), +start: Nat, +lim: Nat, +base: Nat, +z: Nat, +r: Gc.Regs, +us: T.Words(), +m: T.Words(), +g: Hp.Eng, +ds: T.Blks(), +c: Ss.Call, +ws: T.Words(), +xs: List<&2, S.Noted>, +a: Nat, +f: Nt.Fn) -> Type:
  Sigma<&1, &1, T.Got, e => Sigma<&1, &1, T.Got.is(e, ds, c, xs, start, z, r, m, news, olds, shown, ws), u => Got.goes(Rule(base), ps, on, e, y, fs, shown, start, lim, base, z, r, us, m, g, ds, ws, a, f)>>

def collect.end(+ps: T.Spots(), +on: Bool, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +shown: T.Spots(), +news: T.Spots(), +olds: T.Spots(), +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +us: T.Words(), +m: T.Words(), +g: Hp.Eng, +ds: T.Blks(), +c: Ss.Call, +ws: T.Words(), +xs: List<&2, S.Noted>, +a: Nat, +f: Nt.Fn,
  +x: Nat, +ys: Gc.Tree, +zs: Gc.Tree, +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, +hx: {x == 0n : Nat}, +ry: A.Rep(ds, Ss.Call.trees(c), ys), +rz: A.Rep(ds, T.Frames(xs), zs), +er: {r == Gc.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next} : Gc.Regs},
  +fits: Sd.Fits(y, start, lim, o, z, gaps, hp0, l, top0, end, next, news, olds, hp, top), +far: Gc.Le(Nat.add(4n, S.Watch.words()), base), +cp: Sh.Cells(ps), +wi: Ap.Within(ps, base, start), +ea: T.Early(on, ps, base, o),
  +known: Gc.And(C.Asks(y, Hd.None(), fs, Gc.Tree.count(ys), x, a, zs), Gc.And(Sd.Place(y, start, lim, o, z, gaps, shown, us, P.First(base), Ga.Most(g)), C.State(y, Hd.None(), shown, P.First(base), x, m, Gc.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, news, olds, ws, ys, zs))), +arrays: C.Arrays(m, g, ys, zs, ds)) ->
  Collected(ps, on, y, fs, shown, news, olds, start, lim, base, z, r, us, m, g, ds, c, ws, xs, a, f):
  (+way, (((+fn, _), ((_, (+ht, (+zt, _))), _)))) = fits
  (+asks, (+place, +state)) = known
  +st = K.le.trans(start, hp, top, Wr.fit.le(news, start, hp, fn), ht)
  +ab = L.le.eq(Nat.add(S.Watch.words(), P.First(base)), base, P.first.back(base, far))
  %Equal.sym(Gc.Regs, r, Gc.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, er) : Collected(ps, on, y, fs, shown, news, olds, start, lim, base, z, _, us, m, g, ds, c, ws, xs, a, f)
  (T.Got{x, ys, zs, top}, (((hx, (T.ended.of(hp0, l, top0, end, next, o, lim, start, hp, top, way), (st, zt))), ((ry, rz), T.last.of(ys, zs, m, news, olds, shown, P.First(base), x, ws, y, Gc.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, state))), Sd0.collect.stop(Rule(base), ps, on, y, start, lim, o, z, gaps, shown, us, fs, P.First(base), x, ys, zs, a, ds, m, g, news, olds, ws, hp0, l, top0, end, next, hp, top, f,
    asks, place, fits, state, arrays, cp, T.out.of(ps, base, start, hp, top, st, wi), T.before.watch(ps, P.First(base), S.Watch.words(), base, start, ab, wi), T.lasting(on, ps, y, a, z, top, base, o, Ga.Most(g), far, ea), rule.all(base, far))))

def collect.go(+ps: T.Spots(), +on: Bool, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +shown: T.Spots(), +news: T.Spots(), +olds: T.Spots(), +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +us: T.Words(), +m: T.Words(), +g: Hp.Eng, +ds: T.Blks(), +c: Ss.Call, +ws: T.Words(), +xs: List<&2, S.Noted>, +a: Nat, +f: Nt.Fn,
  prog: T.Program(y, fs, Gc.Tree.count(Ss.Call.trees(c)), a), eng: T.Engine(y, m, r, g, ds), +place: Sd.Place(y, start, lim, o, z, gaps, shown, us, P.First(base), Ga.Most(g)), +far: Gc.Le(Nat.add(4n, S.Watch.words()), base), fitted: T.Fitted(y, news, olds, start, lim, o, z, gaps, r),
  marked: T.Marked(m, base, List.length(&2, S.Noted, xs)), call: T.Many(ds, m, news, olds, shown, Ss.Call.trees(c), ws), frames: T.Listed(ds, m, news, olds, shown, T.Frames(xs), Nat.add(Nat.sub(base, 959n), 0n)), +cp: Sh.Cells(ps), +wi: Ap.Within(ps, base, start), +ea: T.Early(on, ps, base, o)) ->
  Collected(ps, on, y, fs, shown, news, olds, start, lim, base, z, r, us, m, g, ds, c, ws, xs, a, f):
  (+fine, (+wide, ((+funs, +found), (+few, +ask)))) = prog
  (+pg, (+ok, (+pages, +flat))) = eng
  (+hp0, (+l, (+top0, (+end, (+next, (+hp, (+top, (+er, +fits)))))))) = fitted
  (+count, (+x, (+last, +hx))) = marked
  (+ys, (+ry, +sy)) = call
  (+zs, (+rz, +sz)) = frames
  +ny = T.rep.count(ds, Ss.Call.trees(c), ys, ry)
  +nz = Equal.trans(Nat, List.length(&2, S.Noted, xs), Gc.Tree.count(T.Frames(xs)), Gc.Tree.count(zs), T.frames.count(xs), T.rep.count(ds, T.Frames(xs), zs, rz))
  +mk = {(%nz : Lc.Marks(m, P.First(base), _, x); T.marks(m, base, List.length(&2, S.Noted, xs), x, far, count, last)) : Lc.Marks(m, P.First(base), Gc.Tree.count(zs), x)}
  +sz1 = {(%T.watch.first(base, far) : Sh.Sees.list(zs, m, news, olds, shown, _); sz) : Sh.Sees.list(zs, m, news, olds, shown, 1n+P.First(base))}
  +vy = Ak.rep.valid(ds, Ss.Call.trees(c), ys, Pu.call(c), ry)
  +vz = Ak.rep.valid(ds, T.Frames(xs), zs, T.trees.pure(S.Watched.noted(xs)), rz)
  +asks = {(%ny : C.Asks(y, Hd.None(), fs, _, x, a, zs); (fine, (wide, ((funs, found), ((few, ((%Equal.sym(Nat, x, 0n, hx) : Gc.Le(_, 24n); {==}), K.le.trans(C.Kept.most(zs, x), 64n, U32.to_nat(Cr.Many()), Cd.kept.most(zs, x, (%Equal.sym(Nat, x, 0n, hx) : Gc.Le(_, 24n); {==})), {==}))), (Unit{}, ask)))))) : C.Asks(y, Hd.None(), fs, Gc.Tree.count(ys), x, a, zs)}
  +pg1 = {(%er : {Gc.Regs.end(_) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}; pg) : {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}}
  collect.end(ps, on, y, fs, shown, news, olds, start, lim, base, o, z, gaps, r, us, m, g, ds, c, ws, xs, a, f, x, ys, zs, hp0, l, top0, end, next, hp, top, hx, ry, rz, er, fits, far, cp, wi, ea,
    (asks, (place, (pg1, (ok, (pages, ((Unit{}, Unit{}), (mk, (sz1, sy)))))))), (flat, (vy, vz)))

def collect(+ps: T.Spots(), +on: Bool, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +shown: T.Spots(), +news: T.Spots(), +olds: T.Spots(), +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +us: T.Words(), +m: T.Words(), +g: Hp.Eng, +ds: T.Blks(), +c: Ss.Call, +ws: T.Words(), +xs: List<&2, S.Noted>, +a: Nat, +f: Nt.Fn,
  +prog: T.Program(y, fs, Gc.Tree.count(Ss.Call.trees(c)), a), +eng: T.Engine(y, m, r, g, ds), +places: N.Halted.places(y, shown, news, olds, start, lim, base, o, z, gaps, r), +named: P.Named(us, start, lim, base, o, z, gaps),
  +holds: S.Holds.all(m, S.Lay{news, olds}, shown, Ss.Call.trees(c), ws), watched: N.Halted.watched(c, N.Call.word(c, ws), xs, m, shown, T.Space(start, lim, base, o, r, news, olds)), +cp: Sh.Cells(ps), +wi: Ap.Within(ps, base, start), +ea: T.Early(on, ps, base, o)) ->
  Collected(ps, on, y, fs, shown, news, olds, start, lim, base, z, r, us, m, g, ds, c, ws, xs, a, f):
  (_, (((mark0, _), keeps), +frames)) = watched
  +dir = T.engine.dir(y, m, r, g, ds, eng)
  collect.go(ps, on, y, fs, shown, news, olds, start, lim, base, o, z, gaps, r, us, m, g, ds, c, ws, xs, a, f, prog, eng,
    P.place(y, shown, news, olds, start, lim, base, o, z, gaps, r, us, Ga.Most(g), places, named), T.base.far(y, shown, news, olds, start, lim, base, o, z, gaps, r, places), P.fits(y, shown, news, olds, start, lim, base, o, z, gaps, r, places),
    (mark0, (0n, (keeps, {==}))), T.many(ds, m, news, olds, shown, dir, Ss.Call.trees(c), ws, holds),
    T.listed(S.Watched.noted(xs), ds, m, news, olds, shown, dir, Nat.add(Nat.sub(base, 959n), 0n), N.Call.word(c, ws), List.length(&2, Fl.Frame, S.Call.frames(c)), frames), cp, wi, ea)

def Stop.goes(e: T.Stop, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +oks: List<&2, Bool>, +m: T.Words(), +c: Ss.Call, +ws: T.Words(), +a: Nat, +f: Nt.Fn) -> Type:
  match e:
    case T.Stop{+shown, +news, +olds, +start, +lim, +base, +o, +z, +gaps, +r, +p, +ds, +xs, _, _}:
      @+ps: T.Spots() -> @+on: Bool -> @+cp: Sh.Cells(ps) -> @+wi: Ap.Within(ps, base, start) -> @+ea: T.Early(on, ps, base, o) -> Collected(ps, on, y, fs, shown, news, olds, start, lim, base, z, r, P.Us(start, lim, base, o, z, gaps), m, T.Eng(p, oks), ds, c, ws, xs, a, f)

def Stopped(+y: Rt.Layout, +n: Lr.Nums, +two: Nat, +fs: List<&2, Nt.Fun>, +oks: List<&2, Bool>, +ck: Maybe<&2, Ss.Call>, +m: T.Words(), +v: Mm.Buffers, +c: Ss.Call, +ws: T.Words(), +a: Nat, +f: Nt.Fn) -> Type:
  Sigma<&1, &1, T.Stop, e => Sigma<&1, &1, Gc.And(T.Stop.is(e, y, n, two, ck, m, v), T.Stop.kept(e, y, two, ck, m, v, c, ws)), u => Stop.goes(e, y, fs, oks, m, c, ws, a, f)>>

def stopped(+pl: T.Spots(), +bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +ws: T.Words(), +m: T.Words(), +v: Mm.Buffers, +links: Nat, +fs: List<&2, Nt.Fun>, +oks: List<&2, Bool>, +a: Nat, +f: Nt.Fn,
  +size: Cc.Size(v, links), +prog: T.Program(y, fs, Gc.Tree.count(Ss.Call.trees(c)), a), h: N.Halted.memory(N.Prog{bs, n, y, top, two, ms}, q, c, ck, ws, m, v, pl)) -> Stopped(y, n, two, fs, oks, ck, m, v, c, ws, a, f):
  (+shown, (+news, (+olds, (+r, (+start, (+lim, (+base, (+o, (+z, (+gaps, (+xs, (+b, (+x, ((+places, (+named, (((+flat, _), (+p, (+end, +counts))), ((+ds, +arrays), ((+p2, (+end2, (+le2, _))), _))))), ((+holds, +watched), (+chk, (+last, (+from, (+past, (+eb, (+room, (+shn, _)))))))))))))))))))))) = h
  +same = T.pages.eq(p2, p, Nt.Page.words(), {==}, Equal.trans(Nat, Nat.mul(p2, Nt.Page.words()), Gc.Regs.end(r), Nat.mul(p, Nt.Page.words()), Equal.sym(Nat, Gc.Regs.end(r), Nat.mul(p2, Nt.Page.words()), end2), end))
  +least = {(%same : Gc.Le(Rt.Layout.pages(y), _); le2) : Gc.Le(Rt.Layout.pages(y), p)}
  (T.Stop{shown, news, olds, start, lim, base, o, z, gaps, r, p, ds, xs, b, x}, (((P.regs(n, v, links, size, start, lim, base, o, z, gaps, r, named), ((counts, flat), (T.base.low(y, shown, news, olds, start, lim, base, o, z, gaps, r, places), (last, (from, (past, T.check.room(bs, n, y, top, two, ms, q, m, v, ck, b, chk))))))),
    (places, (watched, (T.engine.of(y, m, r, v, p, Nil{}, ds, arrays, end, least, counts), (eb, (room, shn)))))),
    +ps => +on => +cp => +wi => +ea => collect(ps, on, y, fs, shown, news, olds, start, lim, base, o, z, gaps, r, P.Us(start, lim, base, o, z, gaps), m, T.Eng(p, oks), ds, c, ws, xs, a, f, prog, T.engine.of(y, m, r, v, p, oks, ds, arrays, end, least, counts), places, P.named(start, lim, base, o, z, gaps), holds, watched, cp, wi, ea)))
