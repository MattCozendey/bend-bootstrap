# sim_entry.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_sim_spec.bend as SsQTz
import ../../../../../Compiler/Select/proofs/own/sim_entry.bend as MeTz
import ./told_own_sim_pt.bend as SpQTz
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/sim_env.bend as SeQ
import ../../../../../Compiler/Select/proofs/own/frames_good.bend as SgQ
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Select/proofs/sim_entry.bend as Me9
import ../../../../../Compiler/Flow/proofs/view.bend as Vf

def run.point(+own9: Ow.Own, +x: Ss.Fix, +room: Nat, +h: Ss.Here, live: SsQTz.Here.live(own9, x, h), space: Ss.Here.room(h, room), +fs: List<&2, Fl.Frame>, gf: Ss.T(SgQ.Frames.good(own9, fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), each: MeTz.Locs(own9, vs, 0n, ws, h, Re.Frames.tree(fs), ws)) -> SpQTz.At(own9, x, Sp.Pt{Sl.Env.of(Sl.Exp.locs(Fl.Val.length(vs), 0n, Nil{})), Nt.Exp.loc{Fl.Val.length(vs)}, 1n+Fl.Val.length(vs), ws, h, vs, fs}, room):
  match each:
    case Tuple{each, Tuple{hk, len}}:
      (live, (space, (len, (MeTz.rel.of(own9, vs, Sl.Exp.locs(Fl.Val.length(vs), 0n, Nil{}), ws, h, good, each), ((%K.add.zero(Fl.Val.length(vs)) : SeQ.Exp.holds(own9, Nt.Exp.loc{_}, Re.Frames.tree(fs), ws, h); hk), (good, gf))))))

def exp.point(+own9: Ow.Own, +x: Ss.Fix, +room: Nat, +h: Ss.Here, live: SsQTz.Here.live(own9, x, h), space: Ss.Here.room(h, room), +fs: List<&2, Fl.Frame>, gf: Ss.T(SgQ.Frames.good(own9, fs)), +f: Nt.Fn, +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), i: MeTz.Two(own9, h, Re.Tree.of(Fl.Val.exp{f, vs}), Re.Frames.tree(fs), ws)) -> SpQTz.At(own9, x, Sp.Pt{Sl.Env.of(Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n)), Nt.Exp.loc{1n}, 2n, ws, h, vs, fs}, room):
  match i:
    case Tuple{+w, Tuple{+y, Tuple{q, Tuple{a, b}}}}:
      %Equal.sym(List<&2, Nt.Wd>, ws, [w, y], q) : SpQTz.At(own9, x, Sp.Pt{Sl.Env.of(Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n)), Nt.Exp.loc{1n}, 2n, _, h, vs, fs}, room)
      (live, (space, ({==}, (MeTz.rel.of(own9, vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), [w, y], h, good, MeTz.exp.each(own9, vs, f, [w, y], h, w, {==}, a, good)), ((y, ({==}, b)), (good, gf))))))

def frame.point.of(+own9: Ow.Own, +x: Ss.Fix, +room: Nat, +h: Ss.Here, live: SsQTz.Here.live(own9, x, h), space: Ss.Here.room(h, room), +fs: List<&2, Fl.Frame>, gf: Ss.T(SgQ.Frames.good(own9, fs)), +f: Nt.Fn, +v: Fl.Val, +hs: Fl.Val, +w: Nt.Wd, +y: Nt.Wd, +good: Ss.T(Re.Val.is_good(Fl.Val.con{v, hs}, Re.Place.held{})), a: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +b: SsQ.Here.holds(own9, h, Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), y)) ->
  SpQTz.At(own9, x, Sp.Pt{Sl.Env.of(Sl.Held.env(1n+Fl.Val.length(hs), Nt.Exp.loc{0n}, 1n, 2n)), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n, [w, y], h, Fl.Val.con{v, hs}, fs}, room):
  (live, (space, ({==}, (MeTz.rel.of(own9, Fl.Val.con{v, hs}, Sl.Held.env(1n+Fl.Val.length(hs), Nt.Exp.loc{0n}, 1n, 2n), [w, y], h, good,
      ((w, ({==}, a)), MeTz.loads.each(own9, hs, 1n, 2n, [w, y], h, y, Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(hs), f}}, Gc.Tree.con{Re.Frames.tree(fs), Re.Val.tree(hs, True{})}}, {==}, {==}, b, {==}, K.and.r(Re.Val.is_good(v, Re.Place.value{}), Re.Val.is_good(hs, Re.Place.held{}), good)))),
    ((y, (Nt.Cell.frame{}, (False{}, (Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(hs), f}}, Gc.Tree.con{Re.Frames.tree(fs), Re.Val.tree(hs, True{})}}, ({==}, ({==}, (b, {==}))))))), (good, gf))))))

def frame.point(+own9: Ow.Own, +x: Ss.Fix, +room: Nat, +h: Ss.Here, live: SsQTz.Here.live(own9, x, h), space: Ss.Here.room(h, room), +fs: List<&2, Fl.Frame>, gf: Ss.T(SgQ.Frames.good(own9, fs)), +f: Nt.Fn, +v: Fl.Val, +hs: Fl.Val, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(Fl.Val.con{v, hs}, Re.Place.held{})), i: MeTz.Two(own9, h, Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), ws)) -> SpQTz.At(own9, x, Sp.Pt{Sl.Env.of(Sl.Held.env(1n+Fl.Val.length(hs), Nt.Exp.loc{0n}, 1n, 2n)), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n, ws, h, Fl.Val.con{v, hs}, fs}, room):
  match i:
    case Tuple{+w, Tuple{+y, Tuple{q, Tuple{a, b}}}}:
      %Equal.sym(List<&2, Nt.Wd>, ws, [w, y], q) : SpQTz.At(own9, x, Sp.Pt{Sl.Env.of(Sl.Held.env(1n+Fl.Val.length(hs), Nt.Exp.loc{0n}, 1n, 2n)), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n, _, h, Fl.Val.con{v, hs}, fs}, room)
      frame.point.of(own9, x, room, h, live, space, fs, gf, f, v, hs, w, y, good, a, b)

def fun.point.of(+own9: Ow.Own, +x: Ss.Fix, +room: Nat, +h: Ss.Here, live: SsQTz.Here.live(own9, x, h), space: Ss.Here.room(h, room), +fs: List<&2, Fl.Frame>, gf: Ss.T(SgQ.Frames.good(own9, fs)), +d: Bool, +f: Nt.Fn, +u: Fl.Val, +cs: Fl.Val, +w: Nt.Wd, +y: Nt.Wd, +k0: Nt.Wd, +more: List<&2, Nt.Wd>, len: {Nv.Wds.length(Con{w, Con{y, Con{k0, more}}}) == Sl.Fun.words(d) : Nat}, +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, cs}, Re.Place.held{})), +a: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.fun{f, cs}), w),
  b: SsQ.Here.holds(own9, h, Re.Tree.of(u), y), c: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), k0)) -> SpQTz.At(own9, x, Sp.Pt{Sl.Env.of(Sl.Held.env(1n+Fl.Val.length(cs), Nt.Exp.loc{1n}, 0n, 1n)), Nt.Exp.loc{2n}, Sl.Fun.words(d), Con{w, Con{y, Con{k0, more}}}, h, Fl.Val.con{u, cs}, fs}, room):
  (live, (space, (len, (MeTz.rel.of(own9, Fl.Val.con{u, cs}, Sl.Held.env(1n+Fl.Val.length(cs), Nt.Exp.loc{1n}, 0n, 1n), Con{w, Con{y, Con{k0, more}}}, h, good,
      ((y, ({==}, b)), MeTz.fun.each(own9, cs, f, Con{w, Con{y, Con{k0, more}}}, h, w, {==}, a, K.and.r(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(cs, Re.Place.held{}), good)))), ((k0, ({==}, c)), (good, gf))))))

def fun.point(+own9: Ow.Own, +x: Ss.Fix, +room: Nat, +h: Ss.Here, live: SsQTz.Here.live(own9, x, h), space: Ss.Here.room(h, room), +fs: List<&2, Fl.Frame>, gf: Ss.T(SgQ.Frames.good(own9, fs)), +d: Bool, +f: Nt.Fn, +u: Fl.Val, +cs: Fl.Val, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, cs}, Re.Place.held{})), i: MeTz.Three(own9, d, h, Re.Tree.of(Fl.Val.fun{f, cs}), Re.Tree.of(u), Re.Frames.tree(fs), ws)) -> SpQTz.At(own9, x, Sp.Pt{Sl.Env.of(Sl.Held.env(1n+Fl.Val.length(cs), Nt.Exp.loc{1n}, 0n, 1n)), Nt.Exp.loc{2n}, Sl.Fun.words(d), ws, h, Fl.Val.con{u, cs}, fs}, room):
  match i:
    case Tuple{+w, Tuple{+y, Tuple{+k0, Tuple{+more, Tuple{q, Tuple{len, Tuple{a, Tuple{b, c}}}}}}}}:
      %Equal.sym(List<&2, Nt.Wd>, ws, Con{w, Con{y, Con{k0, more}}}, q) : SpQTz.At(own9, x, Sp.Pt{Sl.Env.of(Sl.Held.env(1n+Fl.Val.length(cs), Nt.Exp.loc{1n}, 0n, 1n)), Nt.Exp.loc{2n}, Sl.Fun.words(d), _, h, Fl.Val.con{u, cs}, fs}, room)
      fun.point.of(own9, x, room, h, live, space, fs, gf, d, f, u, cs, w, y, k0, more, len, good, a, b, c)

def start(+own9: Ow.Own, w: Fl.Way, vs: Fl.Val, +x: Ss.Fix, +room: Nat, +h: Ss.Here, live: SsQTz.Here.live(own9, x, h), space: Ss.Here.room(h, room), +fs: List<&2, Fl.Frame>, gf: Ss.T(SgQ.Frames.good(own9, fs)), +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), suits: Ss.T(Ss.Way.suits(w, vs)), all: SsQ.Here.all(own9, h, Re.Block.trees(w, f, vs, fs), ws)) -> SpQTz.At(own9, x, Sp.Pt{Me9.Way.env(w, Fl.Val.length(vs)), Me9.Way.frame(w, Fl.Val.length(vs)), Me9.Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room):
  match w vs:
    case Fl.Way.run{} +vs0:
      run.point(own9, x, room, h, live, space, fs, gf, vs0, ws, good, MeTz.locs.each(own9, vs0, 0n, ws, h, Re.Frames.tree(fs), ws, {==}, good, all))
    case Fl.Way.exp{} +vs0:
      exp.point(own9, x, room, h, live, space, fs, gf, f, vs0, ws, good, MeTz.two(own9, h, Re.Tree.of(Fl.Val.exp{f, vs0}), Re.Frames.tree(fs), ws, MeTz.head(own9, h, Re.Tree.of(Fl.Val.exp{f, vs0}), Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.nil{}}, ws, all)))
    case Fl.Way.fun{+d} +vs0:
      Vf.val.at(12n, vs0, u => Ss.Way.suits(Fl.Way.fun{d}, u),
        u => @+g0: Ss.T(Re.Val.is_good(u, Re.Place.held{})) -> SsQ.Here.all(own9, h, Re.Block.trees(Fl.Way.fun{d}, f, u, fs), ws) -> SpQTz.At(own9, x, Sp.Pt{Me9.Way.env(Fl.Way.fun{d}, Fl.Val.length(u)), Me9.Way.frame(Fl.Way.fun{d}, Fl.Val.length(u)), Me9.Way.words(Fl.Way.fun{d}, Fl.Val.length(u)), ws, h, u, fs}, room),
        suits, {==},
        u => cs => _ => g0 => a0 => fun.point(own9, x, room, h, live, space, fs, gf, d, f, u, cs, ws, g0, MeTz.three(own9, d, h, Re.Tree.of(Fl.Val.fun{f, cs}), Re.Tree.of(u), Re.Frames.tree(fs), ws, MeTz.head(own9, h, Re.Tree.of(Fl.Val.fun{f, cs}), Gc.Tree.con{Re.Tree.of(u), Re.Flag.trees(d, Re.Frames.tree(fs))}, ws, a0))))(good, all)
    case Fl.Way.frame{} +vs0:
      Vf.val.at(12n, vs0, u => Ss.Way.suits(Fl.Way.frame{}, u),
        u => @+g0: Ss.T(Re.Val.is_good(u, Re.Place.held{})) -> SsQ.Here.all(own9, h, Re.Block.trees(Fl.Way.frame{}, f, u, fs), ws) -> SpQTz.At(own9, x, Sp.Pt{Me9.Way.env(Fl.Way.frame{}, Fl.Val.length(u)), Me9.Way.frame(Fl.Way.frame{}, Fl.Val.length(u)), Me9.Way.words(Fl.Way.frame{}, Fl.Val.length(u)), ws, h, u, fs}, room),
        suits, {==},
        v => hs => _ => g0 => a0 => frame.point(own9, x, room, h, live, space, fs, gf, f, v, hs, ws, g0, MeTz.two(own9, h, Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), ws, MeTz.head(own9, h, Re.Tree.of(v), Gc.Tree.con{Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), Gc.Tree.nil{}}, ws, a0))))(good, all)
