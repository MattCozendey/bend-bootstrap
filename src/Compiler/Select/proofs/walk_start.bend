# selection: the start of a function of arrays
# ============================================
#
# The words of a call hold the values of the block and its frame. From them the function runs the
# short way or the code of the block.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_atoms.bend as Sa
import ./sim_code.bend as C
import ./sim_entry.bend as E
import ./walk_flow.bend as Wf
import ./walk_runs.bend as Rn
import ./walk_fast.bend as Fa
import ./walk_new.bend as Wn
import ./walk_put.bend as Wp
import ./walks.bend as Ws
import ./found.bend as Fo

# The code of the block
# ---------------------

# the code c of a block that has its n values in its words, after which there are m words
def Slow(+c: Fl.Code, +n: Nat, +m: Nat) -> Nt.Ins:
  Sn.Gen.code(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, m))

def Pt.of(+n: Nat, +ws: List<&2, Nt.Wd>, +h: Ss.Here, +vs: Fl.Val, +fs: List<&2, Fl.Frame>) -> Sp.Pt:
  Sp.Pt{Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 1n+n, ws, h, vs, fs}

def slow(+c: Fl.Code, +left: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +q: Nat, +fits: Ss.T(Fl.Code.fits(c, left)), +n: Nat, +ws: List<&2, Nt.Wd>, +h: Ss.Here, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Pt.of(n, ws, h, vs, fs), Fl.Code.room(c))) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{c, vs, fs}}, Nt.Ins.run(q, Slow(c, n, 1n+n), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  C.code.sim(c, left, x, fine, q, fits, Pt.of(n, ws, h, vs, fs), at)

def next.live(-x: Ss.Fix, -h: Ss.Here, -k: Ss.Here, a: Rn.Next(x, h, k)) -> Ss.Here.live(x, k):
  (l, _) = a
  l

def next.after(-x: Ss.Fix, -h: Ss.Here, -k: Ss.Here, a: Rn.Next(x, h, k)) -> Ss.Here.after(0n, h, k):
  (_, b) = a
  b

# the same code after one more word w, or two
def slow.one(+c: Fl.Code, +left: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +q: Nat, +fits: Ss.T(Fl.Code.fits(c, left)), +n: Nat, +ws: List<&2, Nt.Wd>, +h: Ss.Here, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Pt.of(n, ws, h, vs, fs), Fl.Code.room(c)), +w: Nt.Wd, +k: Ss.Here, +next: Rn.Next(x, h, k)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{c, vs, fs}}, Nt.Ins.run(q, Slow(c, n, 2n+n), Nt.Wds.snoc(ws, w), Ss.Here.state(k), Ss.Fix.fs(x))):
  C.code.sim(c, left, x, fine, q, fits, Sp.Pt.local(Pt.of(n, ws, h, vs, fs), w, k), Sp.at.local(x, 0n, Fl.Code.room(c), Pt.of(n, ws, h, vs, fs), at, w, k, next.live(x, h, k, next), next.after(x, h, k, next)))

def slow.two(+c: Fl.Code, +left: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +q: Nat, +fits: Ss.T(Fl.Code.fits(c, left)), +n: Nat, +ws: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.live(x, h), +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Pt.of(n, ws, h, vs, fs), Fl.Code.room(c)), +u: Nt.Wd, +w: Nt.Wd, +k: Ss.Here, +next: Rn.Next(x, h, k)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{c, vs, fs}}, Nt.Ins.run(q, Slow(c, n, 3n+n), Nt.Wds.snoc(Nt.Wds.snoc(ws, u), w), Ss.Here.state(k), Ss.Fix.fs(x))):
  +p = {Pt.of(n, ws, h, vs, fs) : Sp.Pt}
  +p1 = Sp.Pt.local(p, u, h)
  C.code.sim(c, left, x, fine, q, fits, Sp.Pt.local(p1, w, k), Sp.at.local(x, 0n, Fl.Code.room(c), p1, Sp.at.local(x, 0n, Fl.Code.room(c), p, at, u, h, live, Sh.after.refl(h)), w, k, next.live(x, h, k, next), next.after(x, h, k, next)))

# The values and their words
# --------------------------

def One(+zk: Gc.Tree) -> Gc.Tree:
  Gc.Tree.con{zk, Gc.Tree.nil{}}

def Split(+vs: Fl.Val, +ws: List<&2, Nt.Wd>, +n: Nat, +h: Ss.Here, +zk: Gc.Tree) -> Data:
  Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, r => Hp.Ex(Nt.Wd, w => Hp.Ex(List<&2, Nt.Wd>, m => K.P2({vs == Fl.Val.con{u, r} : Fl.Val}, K.P2({ws == Con{w, m} : List<&2, Nt.Wd>}, K.P2(Fa.Has(h, u, w), K.P2(Ss.T(Re.Val.is_good(r, Re.Place.held{})), K.P2({Fl.Val.length(r) == n : Nat}, Ss.Here.all(h, Re.Trees.append(Re.Val.tree(r, True{}), One(zk)), m))))))))))

def split.con(+u: Fl.Val, +r: Fl.Val, +ws: List<&2, Nt.Wd>, +n: Nat, +h: Ss.Here, +zk: Gc.Tree, +good: Ss.T(Re.Val.is_good(u, Re.Place.value{}) && Re.Val.is_good(r, Re.Place.held{})), len: {1n+Fl.Val.length(r) == 1n+n : Nat}, all: E.Head(h, Re.Tree.of(u), Re.Trees.append(Re.Val.tree(r, True{}), One(zk)), ws)) -> Split(Fl.Val.con{u, r}, ws, n, h, zk):
  match all:
    case Tuple{+w, Tuple{+m, Tuple{ew, Tuple{hw, hs}}}}:
      (u, (r, (w, (m, ({==}, (ew, ((K.and.l(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(r, Re.Place.held{}), good), hw), (K.and.r(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(r, Re.Place.held{}), good), (K.succ.inj(Fl.Val.length(r), n, len), hs)))))))))

def split(vs: Fl.Val, +ws: List<&2, Nt.Wd>, +n: Nat, +h: Ss.Here, +zk: Gc.Tree, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), len: {Fl.Val.length(vs) == 1n+n : Nat}, all: Ss.Here.all(h, Re.Trees.append(Re.Val.tree(vs, True{}), One(zk)), ws)) -> Split(vs, ws, n, h, zk):
  match vs:
    case Fl.Val.con{+u, +r}:
      split.con(u, r, ws, n, h, zk, good, len, E.head(h, Re.Tree.of(u), Re.Trees.append(Re.Val.tree(r, True{}), One(zk)), ws, all))
    case Fl.Val.nil{}:
      K.zero.succ(Split(Fl.Val.nil{}, ws, n, h, zk), n, len)
    case Fl.Val.lab{+k1}:
      K.ff(Split(Fl.Val.lab{k1}, ws, n, h, zk), good)
    case Fl.Val.rfl{}:
      K.ff(Split(Fl.Val.rfl{}, ws, n, h, zk), good)
    case Fl.Val.opq{}:
      K.ff(Split(Fl.Val.opq{}, ws, n, h, zk), good)
    case Fl.Val.tup{+k1, +k2, +k3}:
      K.ff(Split(Fl.Val.tup{k1, k2, k3}, ws, n, h, zk), good)
    case Fl.Val.ctor{+k1, +k2}:
      K.ff(Split(Fl.Val.ctor{k1, k2}, ws, n, h, zk), good)
    case Fl.Val.nat{+k1}:
      K.ff(Split(Fl.Val.nat{k1}, ws, n, h, zk), good)
    case Fl.Val.word{+k1, +k2}:
      K.ff(Split(Fl.Val.word{k1, k2}, ws, n, h, zk), good)
    case Fl.Val.u32{+k1}:
      K.ff(Split(Fl.Val.u32{k1}, ws, n, h, zk), good)
    case Fl.Val.odd{+k1}:
      K.ff(Split(Fl.Val.odd{k1}, ws, n, h, zk), good)
    case Fl.Val.fun{+k1, +k2}:
      K.ff(Split(Fl.Val.fun{k1, k2}, ws, n, h, zk), good)
    case Fl.Val.exp{+k1, +k2}:
      K.ff(Split(Fl.Val.exp{k1, k2}, ws, n, h, zk), good)

def Last(+vs: Fl.Val, +ws: List<&2, Nt.Wd>, +h: Ss.Here, +zk: Gc.Tree) -> Data:
  K.P2({vs == Fl.Val.nil{} : Fl.Val}, Hp.Ex(Nt.Wd, w => K.P2({ws == [w] : List<&2, Nt.Wd>}, Ss.Here.holds(h, zk, w))))

def last.nil(+ws: List<&2, Nt.Wd>, +h: Ss.Here, +zk: Gc.Tree, all: E.Head(h, zk, Gc.Tree.nil{}, ws)) -> Last(Fl.Val.nil{}, ws, h, zk):
  match all:
    case Tuple{+w, Tuple{+m, Tuple{ew, Tuple{hw, hs}}}}:
      ({==}, (w, ((%E.end(h, m, hs) : {ws == Con{w, _} : List<&2, Nt.Wd>}; ew), hw)))

def last(vs: Fl.Val, +ws: List<&2, Nt.Wd>, +h: Ss.Here, +zk: Gc.Tree, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), len: {Fl.Val.length(vs) == 0n : Nat}, all: Ss.Here.all(h, Re.Trees.append(Re.Val.tree(vs, True{}), One(zk)), ws)) -> Last(vs, ws, h, zk):
  match vs:
    case Fl.Val.nil{}:
      last.nil(ws, h, zk, E.head(h, zk, Gc.Tree.nil{}, ws, all))
    case Fl.Val.con{+u, +r}:
      K.zero.succ(Last(Fl.Val.con{u, r}, ws, h, zk), Fl.Val.length(r), Equal.sym(Nat, 1n+Fl.Val.length(r), 0n, len))
    case Fl.Val.lab{+k1}:
      K.ff(Last(Fl.Val.lab{k1}, ws, h, zk), good)
    case Fl.Val.rfl{}:
      K.ff(Last(Fl.Val.rfl{}, ws, h, zk), good)
    case Fl.Val.opq{}:
      K.ff(Last(Fl.Val.opq{}, ws, h, zk), good)
    case Fl.Val.tup{+k1, +k2, +k3}:
      K.ff(Last(Fl.Val.tup{k1, k2, k3}, ws, h, zk), good)
    case Fl.Val.ctor{+k1, +k2}:
      K.ff(Last(Fl.Val.ctor{k1, k2}, ws, h, zk), good)
    case Fl.Val.nat{+k1}:
      K.ff(Last(Fl.Val.nat{k1}, ws, h, zk), good)
    case Fl.Val.word{+k1, +k2}:
      K.ff(Last(Fl.Val.word{k1, k2}, ws, h, zk), good)
    case Fl.Val.u32{+k1}:
      K.ff(Last(Fl.Val.u32{k1}, ws, h, zk), good)
    case Fl.Val.odd{+k1}:
      K.ff(Last(Fl.Val.odd{k1}, ws, h, zk), good)
    case Fl.Val.fun{+k1, +k2}:
      K.ff(Last(Fl.Val.fun{k1, k2}, ws, h, zk), good)
    case Fl.Val.exp{+k1, +k2}:
      K.ff(Last(Fl.Val.exp{k1, k2}, ws, h, zk), good)

# what the values are, by their first one and the rest
def vs.eq(+vs: Fl.Val, +u: Fl.Val, +r: Fl.Val, +t: Fl.Val, +e: {vs == Fl.Val.con{u, r} : Fl.Val}, f: {r == t : Fl.Val}) -> {vs == Fl.Val.con{u, t} : Fl.Val}:
  %f : {vs == Fl.Val.con{u, _} : Fl.Val}
  e

def ws.eq(+ws: List<&2, Nt.Wd>, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +t: List<&2, Nt.Wd>, +e: {ws == Con{w, m} : List<&2, Nt.Wd>}, f: {m == t : List<&2, Nt.Wd>}) -> {ws == Con{w, t} : List<&2, Nt.Wd>}:
  %f : {ws == Con{w, _} : List<&2, Nt.Wd>}
  e

def regs.less(r: Gc.Regs, +a: Nat, +c: Nat, +le: Gc.Le(a, c), room: Gc.Regs.room(r, c)) -> Gc.Regs.room(r, a):
  match r:
    case Gc.Regs{+hp, +lim, _, _, _, _, _, _}:
      L.lin([a, c, hp, lim], L.P{L.V{0n}, L.V{2n}}, L.V{3n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}], (le, (room, Unit{})), {==})

def here.less(h: Ss.Here, +a: Nat, +c: Nat, +le: Gc.Le(a, c), room: Ss.Here.room(h, c)) -> Ss.Here.room(h, a):
  match h:
    case Ss.Here{_, +r, _, _, _}:
      regs.less(r, a, c, le, room)

def room.part(+x: Ss.Fix, +h: Ss.Here, +ws: List<&2, Nt.Wd>, +vs: Fl.Val, +c: Nat, +n: Nat, +fs: List<&2, Fl.Frame>, +a: Nat, +le: Gc.Le(a, c), at: Sp.At(x, Pt.of(n, ws, h, vs, fs), c)) -> Ss.Here.room(h, a):
  match at:
    case Tuple{_, Tuple{room, _}}:
      here.less(h, a, c, le, room)

# Size
# ----

def size.at(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 2n, Sl.Code.size(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.sized(fr)), +fits: Ss.T(Fl.Code.fits(Sl.Code.size(fh, fl), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +ty: Fl.Val, +a: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, a, w1), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +at: Sp.At(x, Pt.of(2n, [w0, w1, wk], h, Fl.Val.con{ty, Fl.Val.con{a, Fl.Val.nil{}}}, fs), Fl.Code.room(Sl.Code.size(fh, fl)))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.size(fh, fl), Fl.Val.con{ty, Fl.Val.con{a, Fl.Val.nil{}}}, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.size{}, Slow(Sl.Code.size(fh, fl), 2n, 3n), Slow(Sl.Code.size(fh, fl), 2n, 4n)), [w0, w1, wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  Wn.size(x, fine, h, live, room.part(x, h, [w0, w1, wk], Fl.Val.con{ty, Fl.Val.con{a, Fl.Val.nil{}}}, Fl.Code.room(Sl.Code.size(fh, fl)), 2n, fs, 2n, {==}, at), fh, fl, fr, find, f1, ty, a, w0, w1, wk, v1, fs, gf, hk, Slow(Sl.Code.size(fh, fl), 2n, 3n), q, slow(Sl.Code.size(fh, fl), left, x, fine, q, fits, 2n, [w0, w1, wk], h, Fl.Val.con{ty, Fl.Val.con{a, Fl.Val.nil{}}}, fs, at))

def size.eq(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 2n, Sl.Code.size(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.sized(fr)), +fits: Ss.T(Fl.Code.fits(Sl.Code.size(fh, fl), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +ty: Fl.Val, +a: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, a, w1), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +ev: {vs == Fl.Val.con{ty, Fl.Val.con{a, Fl.Val.nil{}}} : Fl.Val}, +ew: {ws == [w0, w1, wk] : List<&2, Nt.Wd>}, +at: Sp.At(x, Pt.of(2n, ws, h, vs, fs), Fl.Code.room(Sl.Code.size(fh, fl)))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.size(fh, fl), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.size{}, Slow(Sl.Code.size(fh, fl), 2n, 3n), Slow(Sl.Code.size(fh, fl), 2n, 4n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  %Equal.sym(Fl.Val, vs, Fl.Val.con{ty, Fl.Val.con{a, Fl.Val.nil{}}}, ev) : Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.size(fh, fl), _, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.size{}, Slow(Sl.Code.size(fh, fl), 2n, 3n), Slow(Sl.Code.size(fh, fl), 2n, 4n)), ws, Ss.Here.state(h), Ss.Fix.fs(x)))
  %Equal.sym(List<&2, Nt.Wd>, ws, [w0, w1, wk], ew) : Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.size(fh, fl), Fl.Val.con{ty, Fl.Val.con{a, Fl.Val.nil{}}}, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.size{}, Slow(Sl.Code.size(fh, fl), 2n, 3n), Slow(Sl.Code.size(fh, fl), 2n, 4n)), _, Ss.Here.state(h), Ss.Fix.fs(x)))
  size.at(x, fine, left, q, h, live, fh, fl, fr, find, f1, fits, fs, gf, ty, a, w0, w1, wk, v1, hk, (%ew : Sp.At(x, Pt.of(2n, _, h, Fl.Val.con{ty, Fl.Val.con{a, Fl.Val.nil{}}}, fs), Fl.Code.room(Sl.Code.size(fh, fl))); %ev : Sp.At(x, Pt.of(2n, ws, h, _, fs), Fl.Code.room(Sl.Code.size(fh, fl))); at))

def size.s2(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 2n, Sl.Code.size(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.sized(fr)), +fits: Ss.T(Fl.Code.fits(Sl.Code.size(fh, fl), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +at: Sp.At(x, Pt.of(2n, ws, h, vs, fs), Fl.Code.room(Sl.Code.size(fh, fl))), +ty: Fl.Val, +r0: Fl.Val, +w0: Nt.Wd, +m0: List<&2, Nt.Wd>, +ev0: {vs == Fl.Val.con{ty, r0} : Fl.Val}, +ew0: {ws == Con{w0, m0} : List<&2, Nt.Wd>}, +v0: Fa.Has(h, ty, w0), +a: Fl.Val, +r1: Fl.Val, +w1: Nt.Wd, +m1: List<&2, Nt.Wd>, +ev1: {r0 == Fl.Val.con{a, r1} : Fl.Val}, +ew1: {m0 == Con{w1, m1} : List<&2, Nt.Wd>}, +v1: Fa.Has(h, a, w1), s: Last(r1, m1, h, Re.Frames.tree(fs))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.size(fh, fl), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.size{}, Slow(Sl.Code.size(fh, fl), 2n, 3n), Slow(Sl.Code.size(fh, fl), 2n, 4n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  match s:
    case Tuple{+el, Tuple{+wk, Tuple{+em, hk}}}:
      size.eq(x, fine, left, q, h, live, fh, fl, fr, find, f1, fits, fs, gf, ty, a, w0, w1, wk, v1, hk, vs, ws, vs.eq(vs, ty, r0, Fl.Val.con{a, Fl.Val.nil{}}, ev0, vs.eq(r0, a, r1, Fl.Val.nil{}, ev1, el)), ws.eq(ws, w0, m0, Con{w1, [wk]}, ew0, ws.eq(m0, w1, m1, [wk], ew1, em)), at)

def size.s1(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 2n, Sl.Code.size(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.sized(fr)), +fits: Ss.T(Fl.Code.fits(Sl.Code.size(fh, fl), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +at: Sp.At(x, Pt.of(2n, ws, h, vs, fs), Fl.Code.room(Sl.Code.size(fh, fl))), +ty: Fl.Val, +r0: Fl.Val, +w0: Nt.Wd, +m0: List<&2, Nt.Wd>, +ev0: {vs == Fl.Val.con{ty, r0} : Fl.Val}, +ew0: {ws == Con{w0, m0} : List<&2, Nt.Wd>}, +v0: Fa.Has(h, ty, w0), s: Split(r0, m0, 0n, h, Re.Frames.tree(fs))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.size(fh, fl), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.size{}, Slow(Sl.Code.size(fh, fl), 2n, 3n), Slow(Sl.Code.size(fh, fl), 2n, 4n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  match s:
    case Tuple{+a, Tuple{+r1, Tuple{+w1, Tuple{+m1, Tuple{+ev1, Tuple{+ew1, Tuple{+v1, Tuple{gr, Tuple{len, all}}}}}}}}}:
      size.s2(x, fine, left, q, h, live, fh, fl, fr, find, f1, fits, fs, gf, vs, ws, at, ty, r0, w0, m0, ev0, ew0, v0, a, r1, w1, m1, ev1, ew1, v1, last(r1, m1, h, Re.Frames.tree(fs), gr, len, all))

def size.s0(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 2n, Sl.Code.size(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.sized(fr)), +fits: Ss.T(Fl.Code.fits(Sl.Code.size(fh, fl), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +at: Sp.At(x, Pt.of(2n, ws, h, vs, fs), Fl.Code.room(Sl.Code.size(fh, fl))), s: Split(vs, ws, 1n, h, Re.Frames.tree(fs))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.size(fh, fl), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.size{}, Slow(Sl.Code.size(fh, fl), 2n, 3n), Slow(Sl.Code.size(fh, fl), 2n, 4n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  match s:
    case Tuple{+ty, Tuple{+r0, Tuple{+w0, Tuple{+m0, Tuple{+ev0, Tuple{+ew0, Tuple{+v0, Tuple{gr, Tuple{len, all}}}}}}}}}:
      size.s1(x, fine, left, q, h, live, fh, fl, fr, find, f1, fits, fs, gf, vs, ws, at, ty, r0, w0, m0, ev0, ew0, v0, split(r0, m0, 0n, h, Re.Frames.tree(fs), gr, len, all))

def size(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 2n, Sl.Code.size(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.sized(fr)), +fits: Ss.T(Fl.Code.fits(Sl.Code.size(fh, fl), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +at: Sp.At(x, Pt.of(2n, ws, h, vs, fs), Fl.Code.room(Sl.Code.size(fh, fl))), +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +len: {Fl.Val.length(vs) == 2n : Nat}, all: Ss.Here.all(h, Re.Trees.append(Re.Val.tree(vs, True{}), One(Re.Frames.tree(fs))), ws)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.size(fh, fl), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.size{}, Slow(Sl.Code.size(fh, fl), 2n, 3n), Slow(Sl.Code.size(fh, fl), 2n, 4n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  size.s0(x, fine, left, q, h, live, fh, fl, fr, find, f1, fits, fs, gf, vs, ws, at, split(vs, ws, 1n, h, Re.Frames.tree(fs), good, len, all))

# Get
# ---

def get.at(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 5n, Sl.Code.get(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +fits: Ss.T(Fl.Code.fits(Sl.Code.get(fh, fl, fr), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +ty: Fl.Val, +a: Fl.Val, +n: Fl.Val, +i: Fl.Val, +z: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, a, w1), +v2: Fa.Has(h, n, w2), +v3: Fa.Has(h, i, w3), +v4: Fa.Has(h, z, w4), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +at: Sp.At(x, Pt.of(5n, [w0, w1, w2, w3, w4, wk], h, Fl.Val.con{ty, Fl.Val.con{a, Fl.Val.con{n, Fl.Val.con{i, Fl.Val.con{z, Fl.Val.nil{}}}}}}, fs), Fl.Code.room(Sl.Code.get(fh, fl, fr)))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.get(fh, fl, fr), Fl.Val.con{ty, Fl.Val.con{a, Fl.Val.con{n, Fl.Val.con{i, Fl.Val.con{z, Fl.Val.nil{}}}}}}, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.get{}, Slow(Sl.Code.get(fh, fl, fr), 5n, 6n), Slow(Sl.Code.get(fh, fl, fr), 5n, 7n)), [w0, w1, w2, w3, w4, wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  Fa.get(x, fine, h, live, room.part(x, h, [w0, w1, w2, w3, w4, wk], Fl.Val.con{ty, Fl.Val.con{a, Fl.Val.con{n, Fl.Val.con{i, Fl.Val.con{z, Fl.Val.nil{}}}}}}, Fl.Code.room(Sl.Code.get(fh, fl, fr)), 5n, fs, 2n, {==}, at), fh, fl, fr, find, f1, f2, ty, a, n, i, z, w0, w1, w2, w3, w4, wk, v1, v2, v3, v4, fs, gf, hk, Slow(Sl.Code.get(fh, fl, fr), 5n, 6n), Slow(Sl.Code.get(fh, fl, fr), 5n, 7n), q, slow(Sl.Code.get(fh, fl, fr), left, x, fine, q, fits, 5n, [w0, w1, w2, w3, w4, wk], h, Fl.Val.con{ty, Fl.Val.con{a, Fl.Val.con{n, Fl.Val.con{i, Fl.Val.con{z, Fl.Val.nil{}}}}}}, fs, at))

def get.eq(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 5n, Sl.Code.get(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +fits: Ss.T(Fl.Code.fits(Sl.Code.get(fh, fl, fr), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +ty: Fl.Val, +a: Fl.Val, +n: Fl.Val, +i: Fl.Val, +z: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, a, w1), +v2: Fa.Has(h, n, w2), +v3: Fa.Has(h, i, w3), +v4: Fa.Has(h, z, w4), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +ev: {vs == Fl.Val.con{ty, Fl.Val.con{a, Fl.Val.con{n, Fl.Val.con{i, Fl.Val.con{z, Fl.Val.nil{}}}}}} : Fl.Val}, +ew: {ws == [w0, w1, w2, w3, w4, wk] : List<&2, Nt.Wd>}, +at: Sp.At(x, Pt.of(5n, ws, h, vs, fs), Fl.Code.room(Sl.Code.get(fh, fl, fr)))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.get(fh, fl, fr), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.get{}, Slow(Sl.Code.get(fh, fl, fr), 5n, 6n), Slow(Sl.Code.get(fh, fl, fr), 5n, 7n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  %Equal.sym(Fl.Val, vs, Fl.Val.con{ty, Fl.Val.con{a, Fl.Val.con{n, Fl.Val.con{i, Fl.Val.con{z, Fl.Val.nil{}}}}}}, ev) : Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.get(fh, fl, fr), _, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.get{}, Slow(Sl.Code.get(fh, fl, fr), 5n, 6n), Slow(Sl.Code.get(fh, fl, fr), 5n, 7n)), ws, Ss.Here.state(h), Ss.Fix.fs(x)))
  %Equal.sym(List<&2, Nt.Wd>, ws, [w0, w1, w2, w3, w4, wk], ew) : Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.get(fh, fl, fr), Fl.Val.con{ty, Fl.Val.con{a, Fl.Val.con{n, Fl.Val.con{i, Fl.Val.con{z, Fl.Val.nil{}}}}}}, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.get{}, Slow(Sl.Code.get(fh, fl, fr), 5n, 6n), Slow(Sl.Code.get(fh, fl, fr), 5n, 7n)), _, Ss.Here.state(h), Ss.Fix.fs(x)))
  get.at(x, fine, left, q, h, live, fh, fl, fr, find, f1, f2, fits, fs, gf, ty, a, n, i, z, w0, w1, w2, w3, w4, wk, v1, v2, v3, v4, hk, (%ew : Sp.At(x, Pt.of(5n, _, h, Fl.Val.con{ty, Fl.Val.con{a, Fl.Val.con{n, Fl.Val.con{i, Fl.Val.con{z, Fl.Val.nil{}}}}}}, fs), Fl.Code.room(Sl.Code.get(fh, fl, fr))); %ev : Sp.At(x, Pt.of(5n, ws, h, _, fs), Fl.Code.room(Sl.Code.get(fh, fl, fr))); at))

def get.s5(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 5n, Sl.Code.get(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +fits: Ss.T(Fl.Code.fits(Sl.Code.get(fh, fl, fr), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +at: Sp.At(x, Pt.of(5n, ws, h, vs, fs), Fl.Code.room(Sl.Code.get(fh, fl, fr))), +ty: Fl.Val, +r0: Fl.Val, +w0: Nt.Wd, +m0: List<&2, Nt.Wd>, +ev0: {vs == Fl.Val.con{ty, r0} : Fl.Val}, +ew0: {ws == Con{w0, m0} : List<&2, Nt.Wd>}, +v0: Fa.Has(h, ty, w0), +a: Fl.Val, +r1: Fl.Val, +w1: Nt.Wd, +m1: List<&2, Nt.Wd>, +ev1: {r0 == Fl.Val.con{a, r1} : Fl.Val}, +ew1: {m0 == Con{w1, m1} : List<&2, Nt.Wd>}, +v1: Fa.Has(h, a, w1), +n: Fl.Val, +r2: Fl.Val, +w2: Nt.Wd, +m2: List<&2, Nt.Wd>, +ev2: {r1 == Fl.Val.con{n, r2} : Fl.Val}, +ew2: {m1 == Con{w2, m2} : List<&2, Nt.Wd>}, +v2: Fa.Has(h, n, w2), +i: Fl.Val, +r3: Fl.Val, +w3: Nt.Wd, +m3: List<&2, Nt.Wd>, +ev3: {r2 == Fl.Val.con{i, r3} : Fl.Val}, +ew3: {m2 == Con{w3, m3} : List<&2, Nt.Wd>}, +v3: Fa.Has(h, i, w3), +z: Fl.Val, +r4: Fl.Val, +w4: Nt.Wd, +m4: List<&2, Nt.Wd>, +ev4: {r3 == Fl.Val.con{z, r4} : Fl.Val}, +ew4: {m3 == Con{w4, m4} : List<&2, Nt.Wd>}, +v4: Fa.Has(h, z, w4), s: Last(r4, m4, h, Re.Frames.tree(fs))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.get(fh, fl, fr), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.get{}, Slow(Sl.Code.get(fh, fl, fr), 5n, 6n), Slow(Sl.Code.get(fh, fl, fr), 5n, 7n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  match s:
    case Tuple{+el, Tuple{+wk, Tuple{+em, hk}}}:
      get.eq(x, fine, left, q, h, live, fh, fl, fr, find, f1, f2, fits, fs, gf, ty, a, n, i, z, w0, w1, w2, w3, w4, wk, v1, v2, v3, v4, hk, vs, ws, vs.eq(vs, ty, r0, Fl.Val.con{a, Fl.Val.con{n, Fl.Val.con{i, Fl.Val.con{z, Fl.Val.nil{}}}}}, ev0, vs.eq(r0, a, r1, Fl.Val.con{n, Fl.Val.con{i, Fl.Val.con{z, Fl.Val.nil{}}}}, ev1, vs.eq(r1, n, r2, Fl.Val.con{i, Fl.Val.con{z, Fl.Val.nil{}}}, ev2, vs.eq(r2, i, r3, Fl.Val.con{z, Fl.Val.nil{}}, ev3, vs.eq(r3, z, r4, Fl.Val.nil{}, ev4, el))))), ws.eq(ws, w0, m0, Con{w1, Con{w2, Con{w3, Con{w4, [wk]}}}}, ew0, ws.eq(m0, w1, m1, Con{w2, Con{w3, Con{w4, [wk]}}}, ew1, ws.eq(m1, w2, m2, Con{w3, Con{w4, [wk]}}, ew2, ws.eq(m2, w3, m3, Con{w4, [wk]}, ew3, ws.eq(m3, w4, m4, [wk], ew4, em))))), at)

def get.s4(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 5n, Sl.Code.get(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +fits: Ss.T(Fl.Code.fits(Sl.Code.get(fh, fl, fr), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +at: Sp.At(x, Pt.of(5n, ws, h, vs, fs), Fl.Code.room(Sl.Code.get(fh, fl, fr))), +ty: Fl.Val, +r0: Fl.Val, +w0: Nt.Wd, +m0: List<&2, Nt.Wd>, +ev0: {vs == Fl.Val.con{ty, r0} : Fl.Val}, +ew0: {ws == Con{w0, m0} : List<&2, Nt.Wd>}, +v0: Fa.Has(h, ty, w0), +a: Fl.Val, +r1: Fl.Val, +w1: Nt.Wd, +m1: List<&2, Nt.Wd>, +ev1: {r0 == Fl.Val.con{a, r1} : Fl.Val}, +ew1: {m0 == Con{w1, m1} : List<&2, Nt.Wd>}, +v1: Fa.Has(h, a, w1), +n: Fl.Val, +r2: Fl.Val, +w2: Nt.Wd, +m2: List<&2, Nt.Wd>, +ev2: {r1 == Fl.Val.con{n, r2} : Fl.Val}, +ew2: {m1 == Con{w2, m2} : List<&2, Nt.Wd>}, +v2: Fa.Has(h, n, w2), +i: Fl.Val, +r3: Fl.Val, +w3: Nt.Wd, +m3: List<&2, Nt.Wd>, +ev3: {r2 == Fl.Val.con{i, r3} : Fl.Val}, +ew3: {m2 == Con{w3, m3} : List<&2, Nt.Wd>}, +v3: Fa.Has(h, i, w3), s: Split(r3, m3, 0n, h, Re.Frames.tree(fs))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.get(fh, fl, fr), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.get{}, Slow(Sl.Code.get(fh, fl, fr), 5n, 6n), Slow(Sl.Code.get(fh, fl, fr), 5n, 7n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  match s:
    case Tuple{+z, Tuple{+r4, Tuple{+w4, Tuple{+m4, Tuple{+ev4, Tuple{+ew4, Tuple{+v4, Tuple{gr, Tuple{len, all}}}}}}}}}:
      get.s5(x, fine, left, q, h, live, fh, fl, fr, find, f1, f2, fits, fs, gf, vs, ws, at, ty, r0, w0, m0, ev0, ew0, v0, a, r1, w1, m1, ev1, ew1, v1, n, r2, w2, m2, ev2, ew2, v2, i, r3, w3, m3, ev3, ew3, v3, z, r4, w4, m4, ev4, ew4, v4, last(r4, m4, h, Re.Frames.tree(fs), gr, len, all))

def get.s3(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 5n, Sl.Code.get(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +fits: Ss.T(Fl.Code.fits(Sl.Code.get(fh, fl, fr), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +at: Sp.At(x, Pt.of(5n, ws, h, vs, fs), Fl.Code.room(Sl.Code.get(fh, fl, fr))), +ty: Fl.Val, +r0: Fl.Val, +w0: Nt.Wd, +m0: List<&2, Nt.Wd>, +ev0: {vs == Fl.Val.con{ty, r0} : Fl.Val}, +ew0: {ws == Con{w0, m0} : List<&2, Nt.Wd>}, +v0: Fa.Has(h, ty, w0), +a: Fl.Val, +r1: Fl.Val, +w1: Nt.Wd, +m1: List<&2, Nt.Wd>, +ev1: {r0 == Fl.Val.con{a, r1} : Fl.Val}, +ew1: {m0 == Con{w1, m1} : List<&2, Nt.Wd>}, +v1: Fa.Has(h, a, w1), +n: Fl.Val, +r2: Fl.Val, +w2: Nt.Wd, +m2: List<&2, Nt.Wd>, +ev2: {r1 == Fl.Val.con{n, r2} : Fl.Val}, +ew2: {m1 == Con{w2, m2} : List<&2, Nt.Wd>}, +v2: Fa.Has(h, n, w2), s: Split(r2, m2, 1n, h, Re.Frames.tree(fs))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.get(fh, fl, fr), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.get{}, Slow(Sl.Code.get(fh, fl, fr), 5n, 6n), Slow(Sl.Code.get(fh, fl, fr), 5n, 7n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  match s:
    case Tuple{+i, Tuple{+r3, Tuple{+w3, Tuple{+m3, Tuple{+ev3, Tuple{+ew3, Tuple{+v3, Tuple{gr, Tuple{len, all}}}}}}}}}:
      get.s4(x, fine, left, q, h, live, fh, fl, fr, find, f1, f2, fits, fs, gf, vs, ws, at, ty, r0, w0, m0, ev0, ew0, v0, a, r1, w1, m1, ev1, ew1, v1, n, r2, w2, m2, ev2, ew2, v2, i, r3, w3, m3, ev3, ew3, v3, split(r3, m3, 0n, h, Re.Frames.tree(fs), gr, len, all))

def get.s2(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 5n, Sl.Code.get(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +fits: Ss.T(Fl.Code.fits(Sl.Code.get(fh, fl, fr), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +at: Sp.At(x, Pt.of(5n, ws, h, vs, fs), Fl.Code.room(Sl.Code.get(fh, fl, fr))), +ty: Fl.Val, +r0: Fl.Val, +w0: Nt.Wd, +m0: List<&2, Nt.Wd>, +ev0: {vs == Fl.Val.con{ty, r0} : Fl.Val}, +ew0: {ws == Con{w0, m0} : List<&2, Nt.Wd>}, +v0: Fa.Has(h, ty, w0), +a: Fl.Val, +r1: Fl.Val, +w1: Nt.Wd, +m1: List<&2, Nt.Wd>, +ev1: {r0 == Fl.Val.con{a, r1} : Fl.Val}, +ew1: {m0 == Con{w1, m1} : List<&2, Nt.Wd>}, +v1: Fa.Has(h, a, w1), s: Split(r1, m1, 2n, h, Re.Frames.tree(fs))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.get(fh, fl, fr), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.get{}, Slow(Sl.Code.get(fh, fl, fr), 5n, 6n), Slow(Sl.Code.get(fh, fl, fr), 5n, 7n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  match s:
    case Tuple{+n, Tuple{+r2, Tuple{+w2, Tuple{+m2, Tuple{+ev2, Tuple{+ew2, Tuple{+v2, Tuple{gr, Tuple{len, all}}}}}}}}}:
      get.s3(x, fine, left, q, h, live, fh, fl, fr, find, f1, f2, fits, fs, gf, vs, ws, at, ty, r0, w0, m0, ev0, ew0, v0, a, r1, w1, m1, ev1, ew1, v1, n, r2, w2, m2, ev2, ew2, v2, split(r2, m2, 1n, h, Re.Frames.tree(fs), gr, len, all))

def get.s1(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 5n, Sl.Code.get(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +fits: Ss.T(Fl.Code.fits(Sl.Code.get(fh, fl, fr), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +at: Sp.At(x, Pt.of(5n, ws, h, vs, fs), Fl.Code.room(Sl.Code.get(fh, fl, fr))), +ty: Fl.Val, +r0: Fl.Val, +w0: Nt.Wd, +m0: List<&2, Nt.Wd>, +ev0: {vs == Fl.Val.con{ty, r0} : Fl.Val}, +ew0: {ws == Con{w0, m0} : List<&2, Nt.Wd>}, +v0: Fa.Has(h, ty, w0), s: Split(r0, m0, 3n, h, Re.Frames.tree(fs))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.get(fh, fl, fr), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.get{}, Slow(Sl.Code.get(fh, fl, fr), 5n, 6n), Slow(Sl.Code.get(fh, fl, fr), 5n, 7n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  match s:
    case Tuple{+a, Tuple{+r1, Tuple{+w1, Tuple{+m1, Tuple{+ev1, Tuple{+ew1, Tuple{+v1, Tuple{gr, Tuple{len, all}}}}}}}}}:
      get.s2(x, fine, left, q, h, live, fh, fl, fr, find, f1, f2, fits, fs, gf, vs, ws, at, ty, r0, w0, m0, ev0, ew0, v0, a, r1, w1, m1, ev1, ew1, v1, split(r1, m1, 2n, h, Re.Frames.tree(fs), gr, len, all))

def get.s0(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 5n, Sl.Code.get(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +fits: Ss.T(Fl.Code.fits(Sl.Code.get(fh, fl, fr), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +at: Sp.At(x, Pt.of(5n, ws, h, vs, fs), Fl.Code.room(Sl.Code.get(fh, fl, fr))), s: Split(vs, ws, 4n, h, Re.Frames.tree(fs))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.get(fh, fl, fr), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.get{}, Slow(Sl.Code.get(fh, fl, fr), 5n, 6n), Slow(Sl.Code.get(fh, fl, fr), 5n, 7n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  match s:
    case Tuple{+ty, Tuple{+r0, Tuple{+w0, Tuple{+m0, Tuple{+ev0, Tuple{+ew0, Tuple{+v0, Tuple{gr, Tuple{len, all}}}}}}}}}:
      get.s1(x, fine, left, q, h, live, fh, fl, fr, find, f1, f2, fits, fs, gf, vs, ws, at, ty, r0, w0, m0, ev0, ew0, v0, split(r0, m0, 3n, h, Re.Frames.tree(fs), gr, len, all))

def get(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 5n, Sl.Code.get(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +fits: Ss.T(Fl.Code.fits(Sl.Code.get(fh, fl, fr), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +at: Sp.At(x, Pt.of(5n, ws, h, vs, fs), Fl.Code.room(Sl.Code.get(fh, fl, fr))), +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +len: {Fl.Val.length(vs) == 5n : Nat}, all: Ss.Here.all(h, Re.Trees.append(Re.Val.tree(vs, True{}), One(Re.Frames.tree(fs))), ws)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.get(fh, fl, fr), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.get{}, Slow(Sl.Code.get(fh, fl, fr), 5n, 6n), Slow(Sl.Code.get(fh, fl, fr), 5n, 7n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  get.s0(x, fine, left, q, h, live, fh, fl, fr, find, f1, f2, fits, fs, gf, vs, ws, at, split(vs, ws, 4n, h, Re.Frames.tree(fs), good, len, all))

# Set
# ---

def set.at(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 6n, Sl.Code.set(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +fits: Ss.T(Fl.Code.fits(Sl.Code.set(fh, fl, fr), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +ty: Fl.Val, +a: Fl.Val, +n: Fl.Val, +i: Fl.Val, +v: Fl.Val, +z: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, a, w1), +v2: Fa.Has(h, n, w2), +v3: Fa.Has(h, i, w3), +v4: Fa.Has(h, v, w4), +v5: Fa.Has(h, z, w5), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +at: Sp.At(x, Pt.of(6n, [w0, w1, w2, w3, w4, w5, wk], h, Fl.Val.con{ty, Fl.Val.con{a, Fl.Val.con{n, Fl.Val.con{i, Fl.Val.con{v, Fl.Val.con{z, Fl.Val.nil{}}}}}}}, fs), Fl.Code.room(Sl.Code.set(fh, fl, fr)))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.set(fh, fl, fr), Fl.Val.con{ty, Fl.Val.con{a, Fl.Val.con{n, Fl.Val.con{i, Fl.Val.con{v, Fl.Val.con{z, Fl.Val.nil{}}}}}}}, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.set{}, Slow(Sl.Code.set(fh, fl, fr), 6n, 7n), Slow(Sl.Code.set(fh, fl, fr), 6n, 9n)), [w0, w1, w2, w3, w4, w5, wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  Wp.set(x, fine, h, live, room.part(x, h, [w0, w1, w2, w3, w4, w5, wk], Fl.Val.con{ty, Fl.Val.con{a, Fl.Val.con{n, Fl.Val.con{i, Fl.Val.con{v, Fl.Val.con{z, Fl.Val.nil{}}}}}}}, Fl.Code.room(Sl.Code.set(fh, fl, fr)), 6n, fs, 2n, {==}, at), fh, fl, fr, find, f1, f2, ty, a, n, i, v, z, w0, w1, w2, w3, w4, w5, wk, v1, v2, v3, v4, v5, fs, gf, hk, Slow(Sl.Code.set(fh, fl, fr), 6n, 7n), Slow(Sl.Code.set(fh, fl, fr), 6n, 9n), q, slow(Sl.Code.set(fh, fl, fr), left, x, fine, q, fits, 6n, [w0, w1, w2, w3, w4, w5, wk], h, Fl.Val.con{ty, Fl.Val.con{a, Fl.Val.con{n, Fl.Val.con{i, Fl.Val.con{v, Fl.Val.con{z, Fl.Val.nil{}}}}}}}, fs, at), +u => +w => +k => +nx => slow.two(Sl.Code.set(fh, fl, fr), left, x, fine, q, fits, 6n, [w0, w1, w2, w3, w4, w5, wk], h, live, Fl.Val.con{ty, Fl.Val.con{a, Fl.Val.con{n, Fl.Val.con{i, Fl.Val.con{v, Fl.Val.con{z, Fl.Val.nil{}}}}}}}, fs, at, u, w, k, nx))

def set.eq(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 6n, Sl.Code.set(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +fits: Ss.T(Fl.Code.fits(Sl.Code.set(fh, fl, fr), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +ty: Fl.Val, +a: Fl.Val, +n: Fl.Val, +i: Fl.Val, +v: Fl.Val, +z: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, a, w1), +v2: Fa.Has(h, n, w2), +v3: Fa.Has(h, i, w3), +v4: Fa.Has(h, v, w4), +v5: Fa.Has(h, z, w5), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +ev: {vs == Fl.Val.con{ty, Fl.Val.con{a, Fl.Val.con{n, Fl.Val.con{i, Fl.Val.con{v, Fl.Val.con{z, Fl.Val.nil{}}}}}}} : Fl.Val}, +ew: {ws == [w0, w1, w2, w3, w4, w5, wk] : List<&2, Nt.Wd>}, +at: Sp.At(x, Pt.of(6n, ws, h, vs, fs), Fl.Code.room(Sl.Code.set(fh, fl, fr)))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.set(fh, fl, fr), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.set{}, Slow(Sl.Code.set(fh, fl, fr), 6n, 7n), Slow(Sl.Code.set(fh, fl, fr), 6n, 9n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  %Equal.sym(Fl.Val, vs, Fl.Val.con{ty, Fl.Val.con{a, Fl.Val.con{n, Fl.Val.con{i, Fl.Val.con{v, Fl.Val.con{z, Fl.Val.nil{}}}}}}}, ev) : Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.set(fh, fl, fr), _, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.set{}, Slow(Sl.Code.set(fh, fl, fr), 6n, 7n), Slow(Sl.Code.set(fh, fl, fr), 6n, 9n)), ws, Ss.Here.state(h), Ss.Fix.fs(x)))
  %Equal.sym(List<&2, Nt.Wd>, ws, [w0, w1, w2, w3, w4, w5, wk], ew) : Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.set(fh, fl, fr), Fl.Val.con{ty, Fl.Val.con{a, Fl.Val.con{n, Fl.Val.con{i, Fl.Val.con{v, Fl.Val.con{z, Fl.Val.nil{}}}}}}}, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.set{}, Slow(Sl.Code.set(fh, fl, fr), 6n, 7n), Slow(Sl.Code.set(fh, fl, fr), 6n, 9n)), _, Ss.Here.state(h), Ss.Fix.fs(x)))
  set.at(x, fine, left, q, h, live, fh, fl, fr, find, f1, f2, fits, fs, gf, ty, a, n, i, v, z, w0, w1, w2, w3, w4, w5, wk, v1, v2, v3, v4, v5, hk, (%ew : Sp.At(x, Pt.of(6n, _, h, Fl.Val.con{ty, Fl.Val.con{a, Fl.Val.con{n, Fl.Val.con{i, Fl.Val.con{v, Fl.Val.con{z, Fl.Val.nil{}}}}}}}, fs), Fl.Code.room(Sl.Code.set(fh, fl, fr))); %ev : Sp.At(x, Pt.of(6n, ws, h, _, fs), Fl.Code.room(Sl.Code.set(fh, fl, fr))); at))

def set.s6(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 6n, Sl.Code.set(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +fits: Ss.T(Fl.Code.fits(Sl.Code.set(fh, fl, fr), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +at: Sp.At(x, Pt.of(6n, ws, h, vs, fs), Fl.Code.room(Sl.Code.set(fh, fl, fr))), +ty: Fl.Val, +r0: Fl.Val, +w0: Nt.Wd, +m0: List<&2, Nt.Wd>, +ev0: {vs == Fl.Val.con{ty, r0} : Fl.Val}, +ew0: {ws == Con{w0, m0} : List<&2, Nt.Wd>}, +v0: Fa.Has(h, ty, w0), +a: Fl.Val, +r1: Fl.Val, +w1: Nt.Wd, +m1: List<&2, Nt.Wd>, +ev1: {r0 == Fl.Val.con{a, r1} : Fl.Val}, +ew1: {m0 == Con{w1, m1} : List<&2, Nt.Wd>}, +v1: Fa.Has(h, a, w1), +n: Fl.Val, +r2: Fl.Val, +w2: Nt.Wd, +m2: List<&2, Nt.Wd>, +ev2: {r1 == Fl.Val.con{n, r2} : Fl.Val}, +ew2: {m1 == Con{w2, m2} : List<&2, Nt.Wd>}, +v2: Fa.Has(h, n, w2), +i: Fl.Val, +r3: Fl.Val, +w3: Nt.Wd, +m3: List<&2, Nt.Wd>, +ev3: {r2 == Fl.Val.con{i, r3} : Fl.Val}, +ew3: {m2 == Con{w3, m3} : List<&2, Nt.Wd>}, +v3: Fa.Has(h, i, w3), +v: Fl.Val, +r4: Fl.Val, +w4: Nt.Wd, +m4: List<&2, Nt.Wd>, +ev4: {r3 == Fl.Val.con{v, r4} : Fl.Val}, +ew4: {m3 == Con{w4, m4} : List<&2, Nt.Wd>}, +v4: Fa.Has(h, v, w4), +z: Fl.Val, +r5: Fl.Val, +w5: Nt.Wd, +m5: List<&2, Nt.Wd>, +ev5: {r4 == Fl.Val.con{z, r5} : Fl.Val}, +ew5: {m4 == Con{w5, m5} : List<&2, Nt.Wd>}, +v5: Fa.Has(h, z, w5), s: Last(r5, m5, h, Re.Frames.tree(fs))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.set(fh, fl, fr), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.set{}, Slow(Sl.Code.set(fh, fl, fr), 6n, 7n), Slow(Sl.Code.set(fh, fl, fr), 6n, 9n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  match s:
    case Tuple{+el, Tuple{+wk, Tuple{+em, hk}}}:
      set.eq(x, fine, left, q, h, live, fh, fl, fr, find, f1, f2, fits, fs, gf, ty, a, n, i, v, z, w0, w1, w2, w3, w4, w5, wk, v1, v2, v3, v4, v5, hk, vs, ws, vs.eq(vs, ty, r0, Fl.Val.con{a, Fl.Val.con{n, Fl.Val.con{i, Fl.Val.con{v, Fl.Val.con{z, Fl.Val.nil{}}}}}}, ev0, vs.eq(r0, a, r1, Fl.Val.con{n, Fl.Val.con{i, Fl.Val.con{v, Fl.Val.con{z, Fl.Val.nil{}}}}}, ev1, vs.eq(r1, n, r2, Fl.Val.con{i, Fl.Val.con{v, Fl.Val.con{z, Fl.Val.nil{}}}}, ev2, vs.eq(r2, i, r3, Fl.Val.con{v, Fl.Val.con{z, Fl.Val.nil{}}}, ev3, vs.eq(r3, v, r4, Fl.Val.con{z, Fl.Val.nil{}}, ev4, vs.eq(r4, z, r5, Fl.Val.nil{}, ev5, el)))))), ws.eq(ws, w0, m0, Con{w1, Con{w2, Con{w3, Con{w4, Con{w5, [wk]}}}}}, ew0, ws.eq(m0, w1, m1, Con{w2, Con{w3, Con{w4, Con{w5, [wk]}}}}, ew1, ws.eq(m1, w2, m2, Con{w3, Con{w4, Con{w5, [wk]}}}, ew2, ws.eq(m2, w3, m3, Con{w4, Con{w5, [wk]}}, ew3, ws.eq(m3, w4, m4, Con{w5, [wk]}, ew4, ws.eq(m4, w5, m5, [wk], ew5, em)))))), at)

def set.s5(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 6n, Sl.Code.set(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +fits: Ss.T(Fl.Code.fits(Sl.Code.set(fh, fl, fr), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +at: Sp.At(x, Pt.of(6n, ws, h, vs, fs), Fl.Code.room(Sl.Code.set(fh, fl, fr))), +ty: Fl.Val, +r0: Fl.Val, +w0: Nt.Wd, +m0: List<&2, Nt.Wd>, +ev0: {vs == Fl.Val.con{ty, r0} : Fl.Val}, +ew0: {ws == Con{w0, m0} : List<&2, Nt.Wd>}, +v0: Fa.Has(h, ty, w0), +a: Fl.Val, +r1: Fl.Val, +w1: Nt.Wd, +m1: List<&2, Nt.Wd>, +ev1: {r0 == Fl.Val.con{a, r1} : Fl.Val}, +ew1: {m0 == Con{w1, m1} : List<&2, Nt.Wd>}, +v1: Fa.Has(h, a, w1), +n: Fl.Val, +r2: Fl.Val, +w2: Nt.Wd, +m2: List<&2, Nt.Wd>, +ev2: {r1 == Fl.Val.con{n, r2} : Fl.Val}, +ew2: {m1 == Con{w2, m2} : List<&2, Nt.Wd>}, +v2: Fa.Has(h, n, w2), +i: Fl.Val, +r3: Fl.Val, +w3: Nt.Wd, +m3: List<&2, Nt.Wd>, +ev3: {r2 == Fl.Val.con{i, r3} : Fl.Val}, +ew3: {m2 == Con{w3, m3} : List<&2, Nt.Wd>}, +v3: Fa.Has(h, i, w3), +v: Fl.Val, +r4: Fl.Val, +w4: Nt.Wd, +m4: List<&2, Nt.Wd>, +ev4: {r3 == Fl.Val.con{v, r4} : Fl.Val}, +ew4: {m3 == Con{w4, m4} : List<&2, Nt.Wd>}, +v4: Fa.Has(h, v, w4), s: Split(r4, m4, 0n, h, Re.Frames.tree(fs))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.set(fh, fl, fr), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.set{}, Slow(Sl.Code.set(fh, fl, fr), 6n, 7n), Slow(Sl.Code.set(fh, fl, fr), 6n, 9n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  match s:
    case Tuple{+z, Tuple{+r5, Tuple{+w5, Tuple{+m5, Tuple{+ev5, Tuple{+ew5, Tuple{+v5, Tuple{gr, Tuple{len, all}}}}}}}}}:
      set.s6(x, fine, left, q, h, live, fh, fl, fr, find, f1, f2, fits, fs, gf, vs, ws, at, ty, r0, w0, m0, ev0, ew0, v0, a, r1, w1, m1, ev1, ew1, v1, n, r2, w2, m2, ev2, ew2, v2, i, r3, w3, m3, ev3, ew3, v3, v, r4, w4, m4, ev4, ew4, v4, z, r5, w5, m5, ev5, ew5, v5, last(r5, m5, h, Re.Frames.tree(fs), gr, len, all))

def set.s4(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 6n, Sl.Code.set(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +fits: Ss.T(Fl.Code.fits(Sl.Code.set(fh, fl, fr), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +at: Sp.At(x, Pt.of(6n, ws, h, vs, fs), Fl.Code.room(Sl.Code.set(fh, fl, fr))), +ty: Fl.Val, +r0: Fl.Val, +w0: Nt.Wd, +m0: List<&2, Nt.Wd>, +ev0: {vs == Fl.Val.con{ty, r0} : Fl.Val}, +ew0: {ws == Con{w0, m0} : List<&2, Nt.Wd>}, +v0: Fa.Has(h, ty, w0), +a: Fl.Val, +r1: Fl.Val, +w1: Nt.Wd, +m1: List<&2, Nt.Wd>, +ev1: {r0 == Fl.Val.con{a, r1} : Fl.Val}, +ew1: {m0 == Con{w1, m1} : List<&2, Nt.Wd>}, +v1: Fa.Has(h, a, w1), +n: Fl.Val, +r2: Fl.Val, +w2: Nt.Wd, +m2: List<&2, Nt.Wd>, +ev2: {r1 == Fl.Val.con{n, r2} : Fl.Val}, +ew2: {m1 == Con{w2, m2} : List<&2, Nt.Wd>}, +v2: Fa.Has(h, n, w2), +i: Fl.Val, +r3: Fl.Val, +w3: Nt.Wd, +m3: List<&2, Nt.Wd>, +ev3: {r2 == Fl.Val.con{i, r3} : Fl.Val}, +ew3: {m2 == Con{w3, m3} : List<&2, Nt.Wd>}, +v3: Fa.Has(h, i, w3), s: Split(r3, m3, 1n, h, Re.Frames.tree(fs))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.set(fh, fl, fr), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.set{}, Slow(Sl.Code.set(fh, fl, fr), 6n, 7n), Slow(Sl.Code.set(fh, fl, fr), 6n, 9n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  match s:
    case Tuple{+v, Tuple{+r4, Tuple{+w4, Tuple{+m4, Tuple{+ev4, Tuple{+ew4, Tuple{+v4, Tuple{gr, Tuple{len, all}}}}}}}}}:
      set.s5(x, fine, left, q, h, live, fh, fl, fr, find, f1, f2, fits, fs, gf, vs, ws, at, ty, r0, w0, m0, ev0, ew0, v0, a, r1, w1, m1, ev1, ew1, v1, n, r2, w2, m2, ev2, ew2, v2, i, r3, w3, m3, ev3, ew3, v3, v, r4, w4, m4, ev4, ew4, v4, split(r4, m4, 0n, h, Re.Frames.tree(fs), gr, len, all))

def set.s3(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 6n, Sl.Code.set(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +fits: Ss.T(Fl.Code.fits(Sl.Code.set(fh, fl, fr), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +at: Sp.At(x, Pt.of(6n, ws, h, vs, fs), Fl.Code.room(Sl.Code.set(fh, fl, fr))), +ty: Fl.Val, +r0: Fl.Val, +w0: Nt.Wd, +m0: List<&2, Nt.Wd>, +ev0: {vs == Fl.Val.con{ty, r0} : Fl.Val}, +ew0: {ws == Con{w0, m0} : List<&2, Nt.Wd>}, +v0: Fa.Has(h, ty, w0), +a: Fl.Val, +r1: Fl.Val, +w1: Nt.Wd, +m1: List<&2, Nt.Wd>, +ev1: {r0 == Fl.Val.con{a, r1} : Fl.Val}, +ew1: {m0 == Con{w1, m1} : List<&2, Nt.Wd>}, +v1: Fa.Has(h, a, w1), +n: Fl.Val, +r2: Fl.Val, +w2: Nt.Wd, +m2: List<&2, Nt.Wd>, +ev2: {r1 == Fl.Val.con{n, r2} : Fl.Val}, +ew2: {m1 == Con{w2, m2} : List<&2, Nt.Wd>}, +v2: Fa.Has(h, n, w2), s: Split(r2, m2, 2n, h, Re.Frames.tree(fs))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.set(fh, fl, fr), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.set{}, Slow(Sl.Code.set(fh, fl, fr), 6n, 7n), Slow(Sl.Code.set(fh, fl, fr), 6n, 9n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  match s:
    case Tuple{+i, Tuple{+r3, Tuple{+w3, Tuple{+m3, Tuple{+ev3, Tuple{+ew3, Tuple{+v3, Tuple{gr, Tuple{len, all}}}}}}}}}:
      set.s4(x, fine, left, q, h, live, fh, fl, fr, find, f1, f2, fits, fs, gf, vs, ws, at, ty, r0, w0, m0, ev0, ew0, v0, a, r1, w1, m1, ev1, ew1, v1, n, r2, w2, m2, ev2, ew2, v2, i, r3, w3, m3, ev3, ew3, v3, split(r3, m3, 1n, h, Re.Frames.tree(fs), gr, len, all))

def set.s2(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 6n, Sl.Code.set(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +fits: Ss.T(Fl.Code.fits(Sl.Code.set(fh, fl, fr), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +at: Sp.At(x, Pt.of(6n, ws, h, vs, fs), Fl.Code.room(Sl.Code.set(fh, fl, fr))), +ty: Fl.Val, +r0: Fl.Val, +w0: Nt.Wd, +m0: List<&2, Nt.Wd>, +ev0: {vs == Fl.Val.con{ty, r0} : Fl.Val}, +ew0: {ws == Con{w0, m0} : List<&2, Nt.Wd>}, +v0: Fa.Has(h, ty, w0), +a: Fl.Val, +r1: Fl.Val, +w1: Nt.Wd, +m1: List<&2, Nt.Wd>, +ev1: {r0 == Fl.Val.con{a, r1} : Fl.Val}, +ew1: {m0 == Con{w1, m1} : List<&2, Nt.Wd>}, +v1: Fa.Has(h, a, w1), s: Split(r1, m1, 3n, h, Re.Frames.tree(fs))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.set(fh, fl, fr), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.set{}, Slow(Sl.Code.set(fh, fl, fr), 6n, 7n), Slow(Sl.Code.set(fh, fl, fr), 6n, 9n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  match s:
    case Tuple{+n, Tuple{+r2, Tuple{+w2, Tuple{+m2, Tuple{+ev2, Tuple{+ew2, Tuple{+v2, Tuple{gr, Tuple{len, all}}}}}}}}}:
      set.s3(x, fine, left, q, h, live, fh, fl, fr, find, f1, f2, fits, fs, gf, vs, ws, at, ty, r0, w0, m0, ev0, ew0, v0, a, r1, w1, m1, ev1, ew1, v1, n, r2, w2, m2, ev2, ew2, v2, split(r2, m2, 2n, h, Re.Frames.tree(fs), gr, len, all))

def set.s1(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 6n, Sl.Code.set(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +fits: Ss.T(Fl.Code.fits(Sl.Code.set(fh, fl, fr), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +at: Sp.At(x, Pt.of(6n, ws, h, vs, fs), Fl.Code.room(Sl.Code.set(fh, fl, fr))), +ty: Fl.Val, +r0: Fl.Val, +w0: Nt.Wd, +m0: List<&2, Nt.Wd>, +ev0: {vs == Fl.Val.con{ty, r0} : Fl.Val}, +ew0: {ws == Con{w0, m0} : List<&2, Nt.Wd>}, +v0: Fa.Has(h, ty, w0), s: Split(r0, m0, 4n, h, Re.Frames.tree(fs))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.set(fh, fl, fr), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.set{}, Slow(Sl.Code.set(fh, fl, fr), 6n, 7n), Slow(Sl.Code.set(fh, fl, fr), 6n, 9n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  match s:
    case Tuple{+a, Tuple{+r1, Tuple{+w1, Tuple{+m1, Tuple{+ev1, Tuple{+ew1, Tuple{+v1, Tuple{gr, Tuple{len, all}}}}}}}}}:
      set.s2(x, fine, left, q, h, live, fh, fl, fr, find, f1, f2, fits, fs, gf, vs, ws, at, ty, r0, w0, m0, ev0, ew0, v0, a, r1, w1, m1, ev1, ew1, v1, split(r1, m1, 3n, h, Re.Frames.tree(fs), gr, len, all))

def set.s0(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 6n, Sl.Code.set(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +fits: Ss.T(Fl.Code.fits(Sl.Code.set(fh, fl, fr), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +at: Sp.At(x, Pt.of(6n, ws, h, vs, fs), Fl.Code.room(Sl.Code.set(fh, fl, fr))), s: Split(vs, ws, 5n, h, Re.Frames.tree(fs))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.set(fh, fl, fr), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.set{}, Slow(Sl.Code.set(fh, fl, fr), 6n, 7n), Slow(Sl.Code.set(fh, fl, fr), 6n, 9n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  match s:
    case Tuple{+ty, Tuple{+r0, Tuple{+w0, Tuple{+m0, Tuple{+ev0, Tuple{+ew0, Tuple{+v0, Tuple{gr, Tuple{len, all}}}}}}}}}:
      set.s1(x, fine, left, q, h, live, fh, fl, fr, find, f1, f2, fits, fs, gf, vs, ws, at, ty, r0, w0, m0, ev0, ew0, v0, split(r0, m0, 4n, h, Re.Frames.tree(fs), gr, len, all))

def set(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 6n, Sl.Code.set(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +fits: Ss.T(Fl.Code.fits(Sl.Code.set(fh, fl, fr), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +at: Sp.At(x, Pt.of(6n, ws, h, vs, fs), Fl.Code.room(Sl.Code.set(fh, fl, fr))), +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +len: {Fl.Val.length(vs) == 6n : Nat}, all: Ss.Here.all(h, Re.Trees.append(Re.Val.tree(vs, True{}), One(Re.Frames.tree(fs))), ws)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.set(fh, fl, fr), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.set{}, Slow(Sl.Code.set(fh, fl, fr), 6n, 7n), Slow(Sl.Code.set(fh, fl, fr), 6n, 9n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  set.s0(x, fine, left, q, h, live, fh, fl, fr, find, f1, f2, fits, fs, gf, vs, ws, at, split(vs, ws, 5n, h, Re.Frames.tree(fs), good, len, all))

# New
# ---

def new.at(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 3n, Sl.Code.new(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 4n, Fl.Code.push{fr, [Sl.Loc(0n)], Fl.Code.jump{fh, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +fits: Ss.T(Fl.Code.fits(Sl.Code.new(fh, fl), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, n, w1), +v2: Fa.Has(h, v, w2), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +at: Sp.At(x, Pt.of(3n, [w0, w1, w2, wk], h, Fl.Val.con{ty, Fl.Val.con{n, Fl.Val.con{v, Fl.Val.nil{}}}}, fs), Fl.Code.room(Sl.Code.new(fh, fl)))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.new(fh, fl), Fl.Val.con{ty, Fl.Val.con{n, Fl.Val.con{v, Fl.Val.nil{}}}}, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.new{}, Slow(Sl.Code.new(fh, fl), 3n, 4n), Slow(Sl.Code.new(fh, fl), 3n, 5n)), [w0, w1, w2, wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  Wn.new(x, fine, h, live, room.part(x, h, [w0, w1, w2, wk], Fl.Val.con{ty, Fl.Val.con{n, Fl.Val.con{v, Fl.Val.nil{}}}}, Fl.Code.room(Sl.Code.new(fh, fl)), 3n, fs, 0n, {==}, at), fh, fl, fr, find, f1, f2, ty, n, v, w0, w1, w2, wk, v1, v2, fs, gf, hk, Slow(Sl.Code.new(fh, fl), 3n, 4n), Slow(Sl.Code.new(fh, fl), 3n, 5n), q, slow(Sl.Code.new(fh, fl), left, x, fine, q, fits, 3n, [w0, w1, w2, wk], h, Fl.Val.con{ty, Fl.Val.con{n, Fl.Val.con{v, Fl.Val.nil{}}}}, fs, at), +w => +k => +nx => slow.one(Sl.Code.new(fh, fl), left, x, fine, q, fits, 3n, [w0, w1, w2, wk], h, Fl.Val.con{ty, Fl.Val.con{n, Fl.Val.con{v, Fl.Val.nil{}}}}, fs, at, w, k, nx))

def new.eq(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 3n, Sl.Code.new(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 4n, Fl.Code.push{fr, [Sl.Loc(0n)], Fl.Code.jump{fh, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +fits: Ss.T(Fl.Code.fits(Sl.Code.new(fh, fl), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, n, w1), +v2: Fa.Has(h, v, w2), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +ev: {vs == Fl.Val.con{ty, Fl.Val.con{n, Fl.Val.con{v, Fl.Val.nil{}}}} : Fl.Val}, +ew: {ws == [w0, w1, w2, wk] : List<&2, Nt.Wd>}, +at: Sp.At(x, Pt.of(3n, ws, h, vs, fs), Fl.Code.room(Sl.Code.new(fh, fl)))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.new(fh, fl), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.new{}, Slow(Sl.Code.new(fh, fl), 3n, 4n), Slow(Sl.Code.new(fh, fl), 3n, 5n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  %Equal.sym(Fl.Val, vs, Fl.Val.con{ty, Fl.Val.con{n, Fl.Val.con{v, Fl.Val.nil{}}}}, ev) : Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.new(fh, fl), _, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.new{}, Slow(Sl.Code.new(fh, fl), 3n, 4n), Slow(Sl.Code.new(fh, fl), 3n, 5n)), ws, Ss.Here.state(h), Ss.Fix.fs(x)))
  %Equal.sym(List<&2, Nt.Wd>, ws, [w0, w1, w2, wk], ew) : Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.new(fh, fl), Fl.Val.con{ty, Fl.Val.con{n, Fl.Val.con{v, Fl.Val.nil{}}}}, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.new{}, Slow(Sl.Code.new(fh, fl), 3n, 4n), Slow(Sl.Code.new(fh, fl), 3n, 5n)), _, Ss.Here.state(h), Ss.Fix.fs(x)))
  new.at(x, fine, left, q, h, live, fh, fl, fr, find, f1, f2, fits, fs, gf, ty, n, v, w0, w1, w2, wk, v1, v2, hk, (%ew : Sp.At(x, Pt.of(3n, _, h, Fl.Val.con{ty, Fl.Val.con{n, Fl.Val.con{v, Fl.Val.nil{}}}}, fs), Fl.Code.room(Sl.Code.new(fh, fl))); %ev : Sp.At(x, Pt.of(3n, ws, h, _, fs), Fl.Code.room(Sl.Code.new(fh, fl))); at))

def new.s3(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 3n, Sl.Code.new(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 4n, Fl.Code.push{fr, [Sl.Loc(0n)], Fl.Code.jump{fh, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +fits: Ss.T(Fl.Code.fits(Sl.Code.new(fh, fl), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +at: Sp.At(x, Pt.of(3n, ws, h, vs, fs), Fl.Code.room(Sl.Code.new(fh, fl))), +ty: Fl.Val, +r0: Fl.Val, +w0: Nt.Wd, +m0: List<&2, Nt.Wd>, +ev0: {vs == Fl.Val.con{ty, r0} : Fl.Val}, +ew0: {ws == Con{w0, m0} : List<&2, Nt.Wd>}, +v0: Fa.Has(h, ty, w0), +n: Fl.Val, +r1: Fl.Val, +w1: Nt.Wd, +m1: List<&2, Nt.Wd>, +ev1: {r0 == Fl.Val.con{n, r1} : Fl.Val}, +ew1: {m0 == Con{w1, m1} : List<&2, Nt.Wd>}, +v1: Fa.Has(h, n, w1), +v: Fl.Val, +r2: Fl.Val, +w2: Nt.Wd, +m2: List<&2, Nt.Wd>, +ev2: {r1 == Fl.Val.con{v, r2} : Fl.Val}, +ew2: {m1 == Con{w2, m2} : List<&2, Nt.Wd>}, +v2: Fa.Has(h, v, w2), s: Last(r2, m2, h, Re.Frames.tree(fs))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.new(fh, fl), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.new{}, Slow(Sl.Code.new(fh, fl), 3n, 4n), Slow(Sl.Code.new(fh, fl), 3n, 5n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  match s:
    case Tuple{+el, Tuple{+wk, Tuple{+em, hk}}}:
      new.eq(x, fine, left, q, h, live, fh, fl, fr, find, f1, f2, fits, fs, gf, ty, n, v, w0, w1, w2, wk, v1, v2, hk, vs, ws, vs.eq(vs, ty, r0, Fl.Val.con{n, Fl.Val.con{v, Fl.Val.nil{}}}, ev0, vs.eq(r0, n, r1, Fl.Val.con{v, Fl.Val.nil{}}, ev1, vs.eq(r1, v, r2, Fl.Val.nil{}, ev2, el))), ws.eq(ws, w0, m0, Con{w1, Con{w2, [wk]}}, ew0, ws.eq(m0, w1, m1, Con{w2, [wk]}, ew1, ws.eq(m1, w2, m2, [wk], ew2, em))), at)

def new.s2(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 3n, Sl.Code.new(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 4n, Fl.Code.push{fr, [Sl.Loc(0n)], Fl.Code.jump{fh, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +fits: Ss.T(Fl.Code.fits(Sl.Code.new(fh, fl), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +at: Sp.At(x, Pt.of(3n, ws, h, vs, fs), Fl.Code.room(Sl.Code.new(fh, fl))), +ty: Fl.Val, +r0: Fl.Val, +w0: Nt.Wd, +m0: List<&2, Nt.Wd>, +ev0: {vs == Fl.Val.con{ty, r0} : Fl.Val}, +ew0: {ws == Con{w0, m0} : List<&2, Nt.Wd>}, +v0: Fa.Has(h, ty, w0), +n: Fl.Val, +r1: Fl.Val, +w1: Nt.Wd, +m1: List<&2, Nt.Wd>, +ev1: {r0 == Fl.Val.con{n, r1} : Fl.Val}, +ew1: {m0 == Con{w1, m1} : List<&2, Nt.Wd>}, +v1: Fa.Has(h, n, w1), s: Split(r1, m1, 0n, h, Re.Frames.tree(fs))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.new(fh, fl), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.new{}, Slow(Sl.Code.new(fh, fl), 3n, 4n), Slow(Sl.Code.new(fh, fl), 3n, 5n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  match s:
    case Tuple{+v, Tuple{+r2, Tuple{+w2, Tuple{+m2, Tuple{+ev2, Tuple{+ew2, Tuple{+v2, Tuple{gr, Tuple{len, all}}}}}}}}}:
      new.s3(x, fine, left, q, h, live, fh, fl, fr, find, f1, f2, fits, fs, gf, vs, ws, at, ty, r0, w0, m0, ev0, ew0, v0, n, r1, w1, m1, ev1, ew1, v1, v, r2, w2, m2, ev2, ew2, v2, last(r2, m2, h, Re.Frames.tree(fs), gr, len, all))

def new.s1(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 3n, Sl.Code.new(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 4n, Fl.Code.push{fr, [Sl.Loc(0n)], Fl.Code.jump{fh, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +fits: Ss.T(Fl.Code.fits(Sl.Code.new(fh, fl), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +at: Sp.At(x, Pt.of(3n, ws, h, vs, fs), Fl.Code.room(Sl.Code.new(fh, fl))), +ty: Fl.Val, +r0: Fl.Val, +w0: Nt.Wd, +m0: List<&2, Nt.Wd>, +ev0: {vs == Fl.Val.con{ty, r0} : Fl.Val}, +ew0: {ws == Con{w0, m0} : List<&2, Nt.Wd>}, +v0: Fa.Has(h, ty, w0), s: Split(r0, m0, 1n, h, Re.Frames.tree(fs))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.new(fh, fl), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.new{}, Slow(Sl.Code.new(fh, fl), 3n, 4n), Slow(Sl.Code.new(fh, fl), 3n, 5n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  match s:
    case Tuple{+n, Tuple{+r1, Tuple{+w1, Tuple{+m1, Tuple{+ev1, Tuple{+ew1, Tuple{+v1, Tuple{gr, Tuple{len, all}}}}}}}}}:
      new.s2(x, fine, left, q, h, live, fh, fl, fr, find, f1, f2, fits, fs, gf, vs, ws, at, ty, r0, w0, m0, ev0, ew0, v0, n, r1, w1, m1, ev1, ew1, v1, split(r1, m1, 0n, h, Re.Frames.tree(fs), gr, len, all))

def new.s0(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 3n, Sl.Code.new(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 4n, Fl.Code.push{fr, [Sl.Loc(0n)], Fl.Code.jump{fh, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +fits: Ss.T(Fl.Code.fits(Sl.Code.new(fh, fl), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +at: Sp.At(x, Pt.of(3n, ws, h, vs, fs), Fl.Code.room(Sl.Code.new(fh, fl))), s: Split(vs, ws, 2n, h, Re.Frames.tree(fs))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.new(fh, fl), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.new{}, Slow(Sl.Code.new(fh, fl), 3n, 4n), Slow(Sl.Code.new(fh, fl), 3n, 5n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  match s:
    case Tuple{+ty, Tuple{+r0, Tuple{+w0, Tuple{+m0, Tuple{+ev0, Tuple{+ew0, Tuple{+v0, Tuple{gr, Tuple{len, all}}}}}}}}}:
      new.s1(x, fine, left, q, h, live, fh, fl, fr, find, f1, f2, fits, fs, gf, vs, ws, at, ty, r0, w0, m0, ev0, ew0, v0, split(r0, m0, 1n, h, Re.Frames.tree(fs), gr, len, all))

def new(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 3n, Sl.Code.new(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 4n, Fl.Code.push{fr, [Sl.Loc(0n)], Fl.Code.jump{fh, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +fits: Ss.T(Fl.Code.fits(Sl.Code.new(fh, fl), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +at: Sp.At(x, Pt.of(3n, ws, h, vs, fs), Fl.Code.room(Sl.Code.new(fh, fl))), +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +len: {Fl.Val.length(vs) == 3n : Nat}, all: Ss.Here.all(h, Re.Trees.append(Re.Val.tree(vs, True{}), One(Re.Frames.tree(fs))), ws)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.new(fh, fl), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.new{}, Slow(Sl.Code.new(fh, fl), 3n, 4n), Slow(Sl.Code.new(fh, fl), 3n, 5n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  new.s0(x, fine, left, q, h, live, fh, fl, fr, find, f1, f2, fits, fs, gf, vs, ws, at, split(vs, ws, 2n, h, Re.Frames.tree(fs), good, len, all))

# The four functions
# ------------------

def Block.count(b: Fl.Block) -> Nat:
  match b:
    case Fl.Block{_, _, n, _}:
      n

def Block.code(b: Fl.Block) -> Fl.Code:
  match b:
    case Fl.Block{_, _, _, c}:
      c

def Block.way(b: Fl.Block) -> Fl.Way:
  match b:
    case Fl.Block{_, w, _, _}:
      w

def start.count(+f: Nt.Fn, +n: Nat, +c: Fl.Code, +b: Fl.Block, e: {Fl.Block{f, Fl.Way.run{}, n, c} == b : Fl.Block}) -> {Block.count(b) == n : Nat}:
  Equal.sym(Nat, n, Block.count(b), Equal.cong(Fl.Block, Nat, Block.count, Fl.Block{f, Fl.Way.run{}, n, c}, b, e))

def start.code(+f: Nt.Fn, +n: Nat, +c: Fl.Code, +b: Fl.Block, e: {Fl.Block{f, Fl.Way.run{}, n, c} == b : Fl.Block}) -> {Block.code(b) == c : Fl.Code}:
  Equal.sym(Fl.Code, c, Block.code(b), Equal.cong(Fl.Block, Fl.Code, Block.code, Fl.Block{f, Fl.Way.run{}, n, c}, b, e))

# LAW: the function for the block that starts one of them does what Flow does
def fast.at(t: Sl.Walk, +hm: Nt.Home, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), blks: Fo.Blks(t, hm, Ss.Fix.bs(x)), +fits: Ss.T(Fl.Code.fits(Block.code(Ws.Start(t, hm)), left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +at: Sp.At(x, Pt.of(Block.count(Ws.Start(t, hm)), ws, h, vs, fs), Fl.Code.room(Block.code(Ws.Start(t, hm)))), +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +len: {Fl.Val.length(vs) == Block.count(Ws.Start(t, hm)) : Nat}, all: Ss.Here.all(h, Re.Trees.append(Re.Val.tree(vs, True{}), One(Re.Frames.tree(fs))), ws)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Block.code(Ws.Start(t, hm)), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(t, Slow(Block.code(Ws.Start(t, hm)), Block.count(Ws.Start(t, hm)), 1n+Block.count(Ws.Start(t, hm))), Slow(Block.code(Ws.Start(t, hm)), Block.count(Ws.Start(t, hm)), Nat.add(Sl.Walk.binds(t), 1n+Block.count(Ws.Start(t, hm))))), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  match t blks:
    case Sl.Walk.size{} Tuple{+find, f1}:
      size(x, fine, left, q, h, live, Nt.Home.fn(hm, 0n), Nt.Home.fn(hm, 1n), Nt.Home.fn(hm, 2n), find, f1, fits, fs, gf, vs, ws, at, good, len, all)
    case Sl.Walk.get{} Tuple{+find, Tuple{+f1, f2}}:
      get(x, fine, left, q, h, live, Nt.Home.fn(hm, 1n), Nt.Home.fn(hm, 3n), Nt.Home.fn(hm, 4n), find, f1, f2, fits, fs, gf, vs, ws, at, good, len, all)
    case Sl.Walk.set{} Tuple{+find, Tuple{+f1, f2}}:
      set(x, fine, left, q, h, live, Nt.Home.fn(hm, 1n), Nt.Home.fn(hm, 3n), Nt.Home.fn(hm, 4n), find, f1, f2, fits, fs, gf, vs, ws, at, good, len, all)
    case Sl.Walk.new{} Tuple{+find, Tuple{+f1, f2}}:
      new(x, fine, left, q, h, live, Nt.Home.fn(hm, 1n), Nt.Home.fn(hm, 3n), Nt.Home.fn(hm, 5n), find, f1, f2, fits, fs, gf, vs, ws, at, good, len, all)
    case Sl.Walk.none{} e:
      Empty.absurd(Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Block.code(Ws.Start(Sl.Walk.none{}, hm)), vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(Sl.Walk.none{}, Slow(Block.code(Ws.Start(Sl.Walk.none{}, hm)), Block.count(Ws.Start(Sl.Walk.none{}, hm)), 1n+Block.count(Ws.Start(Sl.Walk.none{}, hm))), Slow(Block.code(Ws.Start(Sl.Walk.none{}, hm)), Block.count(Ws.Start(Sl.Walk.none{}, hm)), Nat.add(Sl.Walk.binds(Sl.Walk.none{}), 1n+Block.count(Ws.Start(Sl.Walk.none{}, hm))))), ws, Ss.Here.state(h), Ss.Fix.fs(x))), e)

def fast(+t: Sl.Walk, +hm: Nt.Home, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +blks: Fo.Blks(t, hm, Ss.Fix.bs(x)), +f: Nt.Fn, +n: Nat, +c: Fl.Code, +eb: {Fl.Block{f, Fl.Way.run{}, n, c} == Ws.Start(t, hm) : Fl.Block}, +fits: Ss.T(Fl.Code.fits(c, left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +at: Sp.At(x, Pt.of(n, ws, h, vs, fs), Fl.Code.room(c)), +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +len: {Fl.Val.length(vs) == n : Nat}, all: Ss.Here.all(h, Re.Trees.append(Re.Val.tree(vs, True{}), One(Re.Frames.tree(fs))), ws)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{c, vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(t, Slow(c, n, 1n+n), Slow(c, n, Nat.add(Sl.Walk.binds(t), 1n+n))), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  +en = start.count(f, n, c, Ws.Start(t, hm), eb)
  +ec = start.code(f, n, c, Ws.Start(t, hm), eb)
  +n2 = {Equal.sym(Nat, Block.count(Ws.Start(t, hm)), n, en) : {n == Block.count(Ws.Start(t, hm)) : Nat}}
  +c2 = {Equal.sym(Fl.Code, Block.code(Ws.Start(t, hm)), c, ec) : {c == Block.code(Ws.Start(t, hm)) : Fl.Code}}
  %en : Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{c, vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(t, Slow(c, _, 1n+_), Slow(c, _, Nat.add(Sl.Walk.binds(t), 1n+_))), ws, Ss.Here.state(h), Ss.Fix.fs(x)))
  %ec : Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{_, vs, fs}}, Nt.Ins.run(q, Sl.Walk.fast(t, Slow(_, Block.count(Ws.Start(t, hm)), 1n+Block.count(Ws.Start(t, hm))), Slow(_, Block.count(Ws.Start(t, hm)), Nat.add(Sl.Walk.binds(t), 1n+Block.count(Ws.Start(t, hm))))), ws, Ss.Here.state(h), Ss.Fix.fs(x)))
  fast.at(t, hm, x, fine, left, q, h, live, blks, (%c2 : Ss.T(Fl.Code.fits(_, left)); fits), fs, gf, vs, ws, (%n2 : Sp.At(x, Pt.of(_, ws, h, vs, fs), Fl.Code.room(Block.code(Ws.Start(t, hm)))); %c2 : Sp.At(x, Pt.of(n, ws, h, vs, fs), Fl.Code.room(_)); at), good, (%n2 : {Fl.Val.length(vs) == _ : Nat}; len), all)
