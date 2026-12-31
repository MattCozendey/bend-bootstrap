# sim_entry.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_spec.bend as SsQ
import ../sim_entry.bend as Me9
import ./sim_pt.bend as SpQ
import ../../impl.bend as Sl
import ../../../Flow/impl.bend as Fl
import ../sim_spec.bend as Ss
import ../sim_pt.bend as Sp
import ../../../Native/impl.bend as Nt
import ../rel.bend as Re
import ../sim_env.bend as Se
import ../../../../Shared/proofs/kit.bend as K
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Native/proofs/view.bend as Nv
import ../../../Flow/proofs/view.bend as Vf
import ./sim_heap.bend as ShQ
import ./sim_env.bend as SeQ
import ./sim_arm.bend as SmQ
import ./sim_open.bend as OpQ

def run.point(+x: Ss.Fix, +room: Nat, +h: Ss.Here, live: SsQ.Here.live(x, h), space: Ss.Here.room(h, room), +fs: List<&2, Fl.Frame>, gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), each: Me9.Locs(vs, 0n, ws, h, Re.Frames.tree(fs), ws)) -> SpQ.At(x, Sp.Pt{Sl.Env.of(Sl.Exp.locs(Fl.Val.length(vs), 0n, Nil{})), Nt.Exp.loc{Fl.Val.length(vs)}, 1n+Fl.Val.length(vs), ws, h, vs, fs}, room):
  match each:
    case Tuple{each, Tuple{hk, len}}:
      (live, (space, (len, (Me9.rel.of(vs, Sl.Exp.locs(Fl.Val.length(vs), 0n, Nil{}), ws, h, good, each), ((%K.add.zero(Fl.Val.length(vs)) : Se.Exp.holds(Nt.Exp.loc{_}, Re.Frames.tree(fs), ws, h); hk), (good, gf))))))

def exp.point(+x: Ss.Fix, +room: Nat, +h: Ss.Here, live: SsQ.Here.live(x, h), space: Ss.Here.room(h, room), +fs: List<&2, Fl.Frame>, gf: Ss.T(Re.Frames.are_good(fs)), +f: Nt.Fn, +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), i: Me9.Two(h, Re.Tree.of(Fl.Val.exp{f, vs}), Re.Frames.tree(fs), ws)) -> SpQ.At(x, Sp.Pt{Sl.Env.of(Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n)), Nt.Exp.loc{1n}, 2n, ws, h, vs, fs}, room):
  match i:
    case Tuple{+w, Tuple{+y, Tuple{q, Tuple{a, b}}}}:
      %Equal.sym(List<&2, Nt.Wd>, ws, [w, y], q) : SpQ.At(x, Sp.Pt{Sl.Env.of(Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n)), Nt.Exp.loc{1n}, 2n, _, h, vs, fs}, room)
      (live, (space, ({==}, (Me9.rel.of(vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), [w, y], h, good, Me9.exp.each(vs, f, [w, y], h, w, {==}, a, good)), ((y, ({==}, b)), (good, gf))))))

def frame.point.of(+x: Ss.Fix, +room: Nat, +h: Ss.Here, live: SsQ.Here.live(x, h), space: Ss.Here.room(h, room), +fs: List<&2, Fl.Frame>, gf: Ss.T(Re.Frames.are_good(fs)), +f: Nt.Fn, +v: Fl.Val, +hs: Fl.Val, +w: Nt.Wd, +y: Nt.Wd, +good: Ss.T(Re.Val.is_good(Fl.Val.con{v, hs}, Re.Place.held{})), a: Ss.Here.holds(h, Re.Tree.of(v), w), +b: Ss.Here.holds(h, Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), y)) ->
  SpQ.At(x, Sp.Pt{Sl.Env.of(Sl.Held.env(1n+Fl.Val.length(hs), Nt.Exp.loc{0n}, 1n, 2n)), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n, [w, y], h, Fl.Val.con{v, hs}, fs}, room):
  (live, (space, ({==}, (Me9.rel.of(Fl.Val.con{v, hs}, Sl.Held.env(1n+Fl.Val.length(hs), Nt.Exp.loc{0n}, 1n, 2n), [w, y], h, good,
      ((w, ({==}, a)), Me9.loads.each(hs, 1n, 2n, [w, y], h, y, Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(hs), f}}, Gc.Tree.con{Re.Frames.tree(fs), Re.Val.tree(hs, True{})}}, {==}, {==}, b, {==}, K.and.r(Re.Val.is_good(v, Re.Place.value{}), Re.Val.is_good(hs, Re.Place.held{}), good)))),
    ((y, (Nt.Cell.frame{}, (False{}, (Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(hs), f}}, Gc.Tree.con{Re.Frames.tree(fs), Re.Val.tree(hs, True{})}}, ({==}, ({==}, (b, {==}))))))), (good, gf))))))

def frame.point(+x: Ss.Fix, +room: Nat, +h: Ss.Here, live: SsQ.Here.live(x, h), space: Ss.Here.room(h, room), +fs: List<&2, Fl.Frame>, gf: Ss.T(Re.Frames.are_good(fs)), +f: Nt.Fn, +v: Fl.Val, +hs: Fl.Val, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(Fl.Val.con{v, hs}, Re.Place.held{})), i: Me9.Two(h, Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), ws)) -> SpQ.At(x, Sp.Pt{Sl.Env.of(Sl.Held.env(1n+Fl.Val.length(hs), Nt.Exp.loc{0n}, 1n, 2n)), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n, ws, h, Fl.Val.con{v, hs}, fs}, room):
  match i:
    case Tuple{+w, Tuple{+y, Tuple{q, Tuple{a, b}}}}:
      %Equal.sym(List<&2, Nt.Wd>, ws, [w, y], q) : SpQ.At(x, Sp.Pt{Sl.Env.of(Sl.Held.env(1n+Fl.Val.length(hs), Nt.Exp.loc{0n}, 1n, 2n)), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n, _, h, Fl.Val.con{v, hs}, fs}, room)
      frame.point.of(x, room, h, live, space, fs, gf, f, v, hs, w, y, good, a, b)

def fun.point.of(+x: Ss.Fix, +room: Nat, +h: Ss.Here, live: SsQ.Here.live(x, h), space: Ss.Here.room(h, room), +fs: List<&2, Fl.Frame>, gf: Ss.T(Re.Frames.are_good(fs)), +d: Bool, +f: Nt.Fn, +u: Fl.Val, +cs: Fl.Val, +w: Nt.Wd, +y: Nt.Wd, +k0: Nt.Wd, +more: List<&2, Nt.Wd>, len: {Nv.Wds.length(Con{w, Con{y, Con{k0, more}}}) == Sl.Fun.words(d) : Nat}, +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, cs}, Re.Place.held{})), +a: Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f, cs}), w),
  b: Ss.Here.holds(h, Re.Tree.of(u), y), c: Ss.Here.holds(h, Re.Frames.tree(fs), k0)) -> SpQ.At(x, Sp.Pt{Sl.Env.of(Sl.Held.env(1n+Fl.Val.length(cs), Nt.Exp.loc{1n}, 0n, 1n)), Nt.Exp.loc{2n}, Sl.Fun.words(d), Con{w, Con{y, Con{k0, more}}}, h, Fl.Val.con{u, cs}, fs}, room):
  (live, (space, (len, (Me9.rel.of(Fl.Val.con{u, cs}, Sl.Held.env(1n+Fl.Val.length(cs), Nt.Exp.loc{1n}, 0n, 1n), Con{w, Con{y, Con{k0, more}}}, h, good,
      ((y, ({==}, b)), Me9.fun.each(cs, f, Con{w, Con{y, Con{k0, more}}}, h, w, {==}, a, K.and.r(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(cs, Re.Place.held{}), good)))), ((k0, ({==}, c)), (good, gf))))))

def fun.point(+x: Ss.Fix, +room: Nat, +h: Ss.Here, live: SsQ.Here.live(x, h), space: Ss.Here.room(h, room), +fs: List<&2, Fl.Frame>, gf: Ss.T(Re.Frames.are_good(fs)), +d: Bool, +f: Nt.Fn, +u: Fl.Val, +cs: Fl.Val, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, cs}, Re.Place.held{})), i: Me9.Three(d, h, Re.Tree.of(Fl.Val.fun{f, cs}), Re.Tree.of(u), Re.Frames.tree(fs), ws)) -> SpQ.At(x, Sp.Pt{Sl.Env.of(Sl.Held.env(1n+Fl.Val.length(cs), Nt.Exp.loc{1n}, 0n, 1n)), Nt.Exp.loc{2n}, Sl.Fun.words(d), ws, h, Fl.Val.con{u, cs}, fs}, room):
  match i:
    case Tuple{+w, Tuple{+y, Tuple{+k0, Tuple{+more, Tuple{q, Tuple{len, Tuple{a, Tuple{b, c}}}}}}}}:
      %Equal.sym(List<&2, Nt.Wd>, ws, Con{w, Con{y, Con{k0, more}}}, q) : SpQ.At(x, Sp.Pt{Sl.Env.of(Sl.Held.env(1n+Fl.Val.length(cs), Nt.Exp.loc{1n}, 0n, 1n)), Nt.Exp.loc{2n}, Sl.Fun.words(d), _, h, Fl.Val.con{u, cs}, fs}, room)
      fun.point.of(x, room, h, live, space, fs, gf, d, f, u, cs, w, y, k0, more, len, good, a, b, c)

def start(w: Fl.Way, vs: Fl.Val, +x: Ss.Fix, +room: Nat, +h: Ss.Here, live: SsQ.Here.live(x, h), space: Ss.Here.room(h, room), +fs: List<&2, Fl.Frame>, gf: Ss.T(Re.Frames.are_good(fs)), +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), suits: Ss.T(Ss.Way.suits(w, vs)), all: Ss.Here.all(h, Re.Block.trees(w, f, vs, fs), ws)) -> SpQ.At(x, Sp.Pt{Me9.Way.env(w, Fl.Val.length(vs)), Me9.Way.frame(w, Fl.Val.length(vs)), Me9.Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room):
  match w vs:
    case Fl.Way.run{} +vs0:
      run.point(x, room, h, live, space, fs, gf, vs0, ws, good, Me9.locs.each(vs0, 0n, ws, h, Re.Frames.tree(fs), ws, {==}, good, all))
    case Fl.Way.exp{} +vs0:
      exp.point(x, room, h, live, space, fs, gf, f, vs0, ws, good, Me9.two(h, Re.Tree.of(Fl.Val.exp{f, vs0}), Re.Frames.tree(fs), ws, Me9.head(h, Re.Tree.of(Fl.Val.exp{f, vs0}), Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.nil{}}, ws, all)))
    case Fl.Way.fun{+d} +vs0:
      Vf.val.at(12n, vs0, u => Ss.Way.suits(Fl.Way.fun{d}, u),
        u => @+g0: Ss.T(Re.Val.is_good(u, Re.Place.held{})) -> Ss.Here.all(h, Re.Block.trees(Fl.Way.fun{d}, f, u, fs), ws) -> SpQ.At(x, Sp.Pt{Me9.Way.env(Fl.Way.fun{d}, Fl.Val.length(u)), Me9.Way.frame(Fl.Way.fun{d}, Fl.Val.length(u)), Me9.Way.words(Fl.Way.fun{d}, Fl.Val.length(u)), ws, h, u, fs}, room),
        suits, {==},
        u => cs => _ => g0 => a0 => fun.point(x, room, h, live, space, fs, gf, d, f, u, cs, ws, g0, Me9.three(d, h, Re.Tree.of(Fl.Val.fun{f, cs}), Re.Tree.of(u), Re.Frames.tree(fs), ws, Me9.head(h, Re.Tree.of(Fl.Val.fun{f, cs}), Gc.Tree.con{Re.Tree.of(u), Re.Flag.trees(d, Re.Frames.tree(fs))}, ws, a0))))(good, all)
    case Fl.Way.frame{} +vs0:
      Vf.val.at(12n, vs0, u => Ss.Way.suits(Fl.Way.frame{}, u),
        u => @+g0: Ss.T(Re.Val.is_good(u, Re.Place.held{})) -> Ss.Here.all(h, Re.Block.trees(Fl.Way.frame{}, f, u, fs), ws) -> SpQ.At(x, Sp.Pt{Me9.Way.env(Fl.Way.frame{}, Fl.Val.length(u)), Me9.Way.frame(Fl.Way.frame{}, Fl.Val.length(u)), Me9.Way.words(Fl.Way.frame{}, Fl.Val.length(u)), ws, h, u, fs}, room),
        suits, {==},
        v => hs => _ => g0 => a0 => frame.point(x, room, h, live, space, fs, gf, f, v, hs, ws, g0, Me9.two(h, Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), ws, Me9.head(h, Re.Tree.of(v), Gc.Tree.con{Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), Gc.Tree.nil{}}, ws, a0))))(good, all)
