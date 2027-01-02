# selection: the start of Array.new
# =================================
#
# The words of a call hold the values of the block and its frame. From them the function runs the
# short way or the code of the block.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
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
import ./walks.bend as Ws
import ./found.bend as Fo

# The code of the block
# ---------------------

# the code c of a block that has its n values in its words, after which there are m words
def Slow(+c: Fl.Code, +n: Nat, +m: Nat) -> Nt.Ins:
  Sn.Gen.code(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, m))

def Pt.of(+n: Nat, +ws: List<&2, Nt.Wd>, +h: Ss.Here, +vs: Fl.Val, +fs: List<&2, Fl.Frame>) -> Sp.Pt:
  Sp.Pt{Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 1n+n, ws, h, vs, fs}

def One(+zk: Gc.Tree) -> Gc.Tree:
  Gc.Tree.con{zk, Gc.Tree.nil{}}

def Split(+vs: Fl.Val, +ws: List<&2, Nt.Wd>, +n: Nat, +h: Ss.Here, +zk: Gc.Tree) -> Data:
  Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, r => Hp.Ex(Nt.Wd, w => Hp.Ex(List<&2, Nt.Wd>, m => K.P2({vs == Fl.Val.con{u, r} : Fl.Val}, K.P2({ws == Con{w, m} : List<&2, Nt.Wd>}, K.P2(Fa.Has(h, u, w), K.P2(Ss.T(Re.Val.is_good(r, Re.Place.held{})), K.P2({Fl.Val.length(r) == n : Nat}, Ss.Here.all(h, Re.Trees.append(Re.Val.tree(r, True{}), One(zk)), m))))))))))

def split(vs: Fl.Val, +ws: List<&2, Nt.Wd>, +n: Nat, +h: Ss.Here, +zk: Gc.Tree, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), len: {Fl.Val.length(vs) == 1n+n : Nat}, all: Ss.Here.all(h, Re.Trees.append(Re.Val.tree(vs, True{}), One(zk)), ws)) -> Split(vs, ws, n, h, zk):
  match vs:
    case Fl.Val.con{+u, +r}:
      {\{Tuple: +w => \{Tuple: +m => \{Tuple: ew => \{Tuple: hw => hs => (u, (r, (w, (m, ({==}, (ew, ((K.and.l(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(r, Re.Place.held{}), good), hw), (K.and.r(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(r, Re.Place.held{}), good), (K.succ.inj(Fl.Val.length(r), n, len), hs))))))))); \{}}; \{}}; \{}}; \{}} : @all2: E.Head(h, Re.Tree.of(u), Re.Trees.append(Re.Val.tree(r, True{}), One(zk)), ws) -> Split(Fl.Val.con{u, r}, ws, n, h, zk)}(E.head(h, Re.Tree.of(u), Re.Trees.append(Re.Val.tree(r, True{}), One(zk)), ws, all))
    case Fl.Val.nil{}:
      K.zero.succ(Split(vs, ws, n, h, zk), n, len)
    case Fl.Val.lab{_}:
      K.ff(Split(vs, ws, n, h, zk), good)
    case Fl.Val.rfl{}:
      K.ff(Split(vs, ws, n, h, zk), good)
    case Fl.Val.opq{}:
      K.ff(Split(vs, ws, n, h, zk), good)
    case Fl.Val.tup{_, _, _}:
      K.ff(Split(vs, ws, n, h, zk), good)
    case Fl.Val.ctor{_, _}:
      K.ff(Split(vs, ws, n, h, zk), good)
    case Fl.Val.nat{_}:
      K.ff(Split(vs, ws, n, h, zk), good)
    case Fl.Val.word{_, _}:
      K.ff(Split(vs, ws, n, h, zk), good)
    case Fl.Val.u32{_}:
      K.ff(Split(vs, ws, n, h, zk), good)
    case Fl.Val.odd{_}:
      K.ff(Split(vs, ws, n, h, zk), good)
    case Fl.Val.fun{_, _}:
      K.ff(Split(vs, ws, n, h, zk), good)
    case Fl.Val.exp{_, _}:
      K.ff(Split(vs, ws, n, h, zk), good)

def Last(+vs: Fl.Val, +ws: List<&2, Nt.Wd>, +h: Ss.Here, +zk: Gc.Tree) -> Data:
  K.P2({vs == Fl.Val.nil{} : Fl.Val}, Hp.Ex(Nt.Wd, w => K.P2({ws == [w] : List<&2, Nt.Wd>}, Ss.Here.holds(h, zk, w))))

def last(vs: Fl.Val, +ws: List<&2, Nt.Wd>, +h: Ss.Here, +zk: Gc.Tree, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), len: {Fl.Val.length(vs) == 0n : Nat}, all: Ss.Here.all(h, Re.Trees.append(Re.Val.tree(vs, True{}), One(zk)), ws)) -> Last(vs, ws, h, zk):
  match vs:
    case Fl.Val.nil{}:
      {\{Tuple: +w => \{Tuple: +m => \{Tuple: ew => \{Tuple: hw => hs => ({==}, (w, ((%E.end(h, m, hs) : {ws == Con{w, _} : List<&2, Nt.Wd>}; ew), hw))); \{}}; \{}}; \{}}; \{}} : @all2: E.Head(h, zk, Gc.Tree.nil{}, ws) -> Last(Fl.Val.nil{}, ws, h, zk)}(E.head(h, zk, Gc.Tree.nil{}, ws, all))
    case Fl.Val.con{+u, +r}:
      K.zero.succ(Last(vs, ws, h, zk), Fl.Val.length(r), Equal.sym(Nat, 1n+Fl.Val.length(r), 0n, len))
    case Fl.Val.lab{_}:
      K.ff(Last(vs, ws, h, zk), good)
    case Fl.Val.rfl{}:
      K.ff(Last(vs, ws, h, zk), good)
    case Fl.Val.opq{}:
      K.ff(Last(vs, ws, h, zk), good)
    case Fl.Val.tup{_, _, _}:
      K.ff(Last(vs, ws, h, zk), good)
    case Fl.Val.ctor{_, _}:
      K.ff(Last(vs, ws, h, zk), good)
    case Fl.Val.nat{_}:
      K.ff(Last(vs, ws, h, zk), good)
    case Fl.Val.word{_, _}:
      K.ff(Last(vs, ws, h, zk), good)
    case Fl.Val.u32{_}:
      K.ff(Last(vs, ws, h, zk), good)
    case Fl.Val.odd{_}:
      K.ff(Last(vs, ws, h, zk), good)
    case Fl.Val.fun{_, _}:
      K.ff(Last(vs, ws, h, zk), good)
    case Fl.Val.exp{_, _}:
      K.ff(Last(vs, ws, h, zk), good)

# what the values are, by their first one and the rest
def vs.eq(+vs: Fl.Val, +u: Fl.Val, +r: Fl.Val, +t: Fl.Val, +e: {vs == Fl.Val.con{u, r} : Fl.Val}, f: {r == t : Fl.Val}) -> {vs == Fl.Val.con{u, t} : Fl.Val}:
  %f : {vs == Fl.Val.con{u, _} : Fl.Val}
  e

def ws.eq(+ws: List<&2, Nt.Wd>, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +t: List<&2, Nt.Wd>, +e: {ws == Con{w, m} : List<&2, Nt.Wd>}, f: {m == t : List<&2, Nt.Wd>}) -> {ws == Con{w, t} : List<&2, Nt.Wd>}:
  %f : {ws == Con{w, _} : List<&2, Nt.Wd>}
  e

def here.less(h: Ss.Here, +a: Nat, +c: Nat, +le: Gc.Le(a, c), room: Ss.Here.room(h, c)) -> Ss.Here.room(h, a):
  match h:
    case Ss.Here{_, +r, _, _, _}:
      match r:
        case Gc.Regs{+hp, +lim, _, _, _, _, _, _}:
          L.le([a, c, hp, lim], [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}], L.P{L.V{0n}, L.V{2n}}, L.V{3n}, (le, (room, {==})))

# Its function
# ------------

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

def fast(+t: Ws.New, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +blks: Fo.Blks(t, Ss.Fix.bs(x)), +f: Nt.Fn, +n: Nat, +c: Fl.Code, +find: Fo.In(Ss.Fix.bs(x), Fl.Block{f, Fl.Way.run{}, n, c}), +eb: {Fl.Block{f, Fl.Way.run{}, n, c} == Ws.Start(t) : Fl.Block}, +fits: Ss.T(Fl.Code.fits(c, left)), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +at: Sp.At(x, Pt.of(n, ws, h, vs, fs), Fl.Code.room(c)), +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +len: {Fl.Val.length(vs) == n : Nat}, all: Ss.Here.all(h, Re.Trees.append(Re.Val.tree(vs, True{}), One(Re.Frames.tree(fs))), ws)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{c, vs, fs}}, Nt.Ins.run(q, Sl.New.fast(Slow(c, n, 1n+n), Slow(c, n, 2n+n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  +en = Equal.sym(Nat, n, Block.count(Ws.Start(t)), Equal.cong(Fl.Block, Nat, Block.count, Fl.Block{f, Fl.Way.run{}, n, c}, Ws.Start(t), eb))
  +ec = Equal.sym(Fl.Code, c, Block.code(Ws.Start(t)), Equal.cong(Fl.Block, Fl.Code, Block.code, Fl.Block{f, Fl.Way.run{}, n, c}, Ws.Start(t), eb))
  +n2 = {Equal.sym(Nat, Block.count(Ws.Start(t)), n, en) : {n == Block.count(Ws.Start(t)) : Nat}}
  +c2 = {Equal.sym(Fl.Code, Block.code(Ws.Start(t)), c, ec) : {c == Block.code(Ws.Start(t)) : Fl.Code}}
  %en : Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{c, vs, fs}}, Nt.Ins.run(q, Sl.New.fast(Slow(c, _, 1n+_), Slow(c, _, 2n+_)), ws, Ss.Here.state(h), Ss.Fix.fs(x)))
  %ec : Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{_, vs, fs}}, Nt.Ins.run(q, Sl.New.fast(Slow(_, Block.count(Ws.Start(t)), 1n+Block.count(Ws.Start(t))), Slow(_, Block.count(Ws.Start(t)), 2n+Block.count(Ws.Start(t)))), ws, Ss.Here.state(h), Ss.Fix.fs(x)))
  {\{Ws.New: +hm => +fn => +u => +v => +find2 => \{Tuple: +f1 => f2 => +fits2 => +at3 => +len5 => {\{Tuple: +ty => \{Tuple: +r0 => \{Tuple: +w0 => \{Tuple: +m0 => \{Tuple: +ev0 => \{Tuple: +ew0 => \{Tuple: +v0 => \{Tuple: gr => \{Tuple: len4 => all4 => {\{Tuple: +n3 => \{Tuple: +r1 => \{Tuple: +w1 => \{Tuple: +m1 => \{Tuple: +ev1 => \{Tuple: +ew1 => \{Tuple: +v1 => \{Tuple: gr3 => \{Tuple: len3 => all3 => {\{Tuple: +v3 => \{Tuple: +r2 => \{Tuple: +w2 => \{Tuple: +m2 => \{Tuple: +ev2 => \{Tuple: +ew2 => \{Tuple: +v2 => \{Tuple: gr2 => \{Tuple: len2 => all2 => {\{Tuple: +el => \{Tuple: +wk => \{Tuple: +em => hk => (%Equal.sym(Fl.Val, vs, Fl.Val.con{ty, Fl.Val.con{n3, Fl.Val.con{v3, Fl.Val.nil{}}}}, vs.eq(vs, ty, r0, Fl.Val.con{n3, Fl.Val.con{v3, Fl.Val.nil{}}}, ev0, vs.eq(r0, n3, r1, Fl.Val.con{v3, Fl.Val.nil{}}, ev1, vs.eq(r1, v3, r2, Fl.Val.nil{}, ev2, el)))) : Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.new(fn, Nt.Home.fn(hm, u)), _, fs}}, Nt.Ins.run(q, Sl.New.fast(Slow(Sl.Code.new(fn, Nt.Home.fn(hm, u)), 3n, 4n), Slow(Sl.Code.new(fn, Nt.Home.fn(hm, u)), 3n, 5n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))); %Equal.sym(List<&2, Nt.Wd>, ws, [w0, w1, w2, wk], ws.eq(ws, w0, m0, Con{w1, Con{w2, [wk]}}, ew0, ws.eq(m0, w1, m1, Con{w2, [wk]}, ew1, ws.eq(m1, w2, m2, [wk], ew2, em)))) : Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.new(fn, Nt.Home.fn(hm, u)), Fl.Val.con{ty, Fl.Val.con{n3, Fl.Val.con{v3, Fl.Val.nil{}}}}, fs}}, Nt.Ins.run(q, Sl.New.fast(Slow(Sl.Code.new(fn, Nt.Home.fn(hm, u)), 3n, 4n), Slow(Sl.Code.new(fn, Nt.Home.fn(hm, u)), 3n, 5n)), _, Ss.Here.state(h), Ss.Fix.fs(x))); Wn.new(x, fine, h, live, {\{Tuple: _ => \{Tuple: room => _ => here.less(h, 0n, Fl.Code.room(Sl.Code.new(fn, Nt.Home.fn(hm, u))), {==}, room); \{}}; \{}} : @at2: Sp.At(x, Pt.of(3n, [w0, w1, w2, wk], h, Fl.Val.con{ty, Fl.Val.con{n3, Fl.Val.con{v3, Fl.Val.nil{}}}}, fs), Fl.Code.room(Sl.Code.new(fn, Nt.Home.fn(hm, u)))) -> Ss.Here.room(h, 0n)}((%ws.eq(ws, w0, m0, Con{w1, Con{w2, [wk]}}, ew0, ws.eq(m0, w1, m1, Con{w2, [wk]}, ew1, ws.eq(m1, w2, m2, [wk], ew2, em))) : Sp.At(x, Pt.of(3n, _, h, Fl.Val.con{ty, Fl.Val.con{n3, Fl.Val.con{v3, Fl.Val.nil{}}}}, fs), Fl.Code.room(Sl.Code.new(fn, Nt.Home.fn(hm, u)))); %vs.eq(vs, ty, r0, Fl.Val.con{n3, Fl.Val.con{v3, Fl.Val.nil{}}}, ev0, vs.eq(r0, n3, r1, Fl.Val.con{v3, Fl.Val.nil{}}, ev1, vs.eq(r1, v3, r2, Fl.Val.nil{}, ev2, el))) : Sp.At(x, Pt.of(3n, ws, h, _, fs), Fl.Code.room(Sl.Code.new(fn, Nt.Home.fn(hm, u)))); at3)), fn, Nt.Home.fn(hm, u), Nt.Home.fn(hm, v), find2, f1, f2, ty, n3, v3, w0, w1, w2, wk, v1, v2, fs, gf, hk, Slow(Sl.Code.new(fn, Nt.Home.fn(hm, u)), 3n, 4n), Slow(Sl.Code.new(fn, Nt.Home.fn(hm, u)), 3n, 5n), q, C.code.sim(Sl.Code.new(fn, Nt.Home.fn(hm, u)), left, x, fine, q, fits2, Pt.of(3n, [w0, w1, w2, wk], h, Fl.Val.con{ty, Fl.Val.con{n3, Fl.Val.con{v3, Fl.Val.nil{}}}}, fs), (%ws.eq(ws, w0, m0, Con{w1, Con{w2, [wk]}}, ew0, ws.eq(m0, w1, m1, Con{w2, [wk]}, ew1, ws.eq(m1, w2, m2, [wk], ew2, em))) : Sp.At(x, Pt.of(3n, _, h, Fl.Val.con{ty, Fl.Val.con{n3, Fl.Val.con{v3, Fl.Val.nil{}}}}, fs), Fl.Code.room(Sl.Code.new(fn, Nt.Home.fn(hm, u)))); %vs.eq(vs, ty, r0, Fl.Val.con{n3, Fl.Val.con{v3, Fl.Val.nil{}}}, ev0, vs.eq(r0, n3, r1, Fl.Val.con{v3, Fl.Val.nil{}}, ev1, vs.eq(r1, v3, r2, Fl.Val.nil{}, ev2, el))) : Sp.At(x, Pt.of(3n, ws, h, _, fs), Fl.Code.room(Sl.Code.new(fn, Nt.Home.fn(hm, u)))); at3)), +w => +k => +nx => C.code.sim(Sl.Code.new(fn, Nt.Home.fn(hm, u)), left, x, fine, q, fits2, Sp.Pt.local(Pt.of(3n, [w0, w1, w2, wk], h, Fl.Val.con{ty, Fl.Val.con{n3, Fl.Val.con{v3, Fl.Val.nil{}}}}, fs), w, k), Sp.at.local(x, 0n, Fl.Code.room(Sl.Code.new(fn, Nt.Home.fn(hm, u))), Pt.of(3n, [w0, w1, w2, wk], h, Fl.Val.con{ty, Fl.Val.con{n3, Fl.Val.con{v3, Fl.Val.nil{}}}}, fs), (%ws.eq(ws, w0, m0, Con{w1, Con{w2, [wk]}}, ew0, ws.eq(m0, w1, m1, Con{w2, [wk]}, ew1, ws.eq(m1, w2, m2, [wk], ew2, em))) : Sp.At(x, Pt.of(3n, _, h, Fl.Val.con{ty, Fl.Val.con{n3, Fl.Val.con{v3, Fl.Val.nil{}}}}, fs), Fl.Code.room(Sl.Code.new(fn, Nt.Home.fn(hm, u)))); %vs.eq(vs, ty, r0, Fl.Val.con{n3, Fl.Val.con{v3, Fl.Val.nil{}}}, ev0, vs.eq(r0, n3, r1, Fl.Val.con{v3, Fl.Val.nil{}}, ev1, vs.eq(r1, v3, r2, Fl.Val.nil{}, ev2, el))) : Sp.At(x, Pt.of(3n, ws, h, _, fs), Fl.Code.room(Sl.Code.new(fn, Nt.Home.fn(hm, u)))); at3), w, k, {\{Tuple: l => _ => l; \{}} : @a2: Rn.Next(x, h, k) -> Ss.Here.live(x, k)}(nx), {\{Tuple: _ => b => b; \{}} : @a3: Rn.Next(x, h, k) -> Ss.Here.after(0n, h, k)}(nx))))); \{}}; \{}}; \{}} : @s2: Last(r2, m2, h, Re.Frames.tree(fs)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.new(fn, Nt.Home.fn(hm, u)), vs, fs}}, Nt.Ins.run(q, Sl.New.fast(Slow(Sl.Code.new(fn, Nt.Home.fn(hm, u)), 3n, 4n), Slow(Sl.Code.new(fn, Nt.Home.fn(hm, u)), 3n, 5n)), ws, Ss.Here.state(h), Ss.Fix.fs(x)))}(last(r2, m2, h, Re.Frames.tree(fs), gr2, len2, all2)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @s3: Split(r1, m1, 0n, h, Re.Frames.tree(fs)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.new(fn, Nt.Home.fn(hm, u)), vs, fs}}, Nt.Ins.run(q, Sl.New.fast(Slow(Sl.Code.new(fn, Nt.Home.fn(hm, u)), 3n, 4n), Slow(Sl.Code.new(fn, Nt.Home.fn(hm, u)), 3n, 5n)), ws, Ss.Here.state(h), Ss.Fix.fs(x)))}(split(r1, m1, 0n, h, Re.Frames.tree(fs), gr3, len3, all3)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @s4: Split(r0, m0, 1n, h, Re.Frames.tree(fs)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.new(fn, Nt.Home.fn(hm, u)), vs, fs}}, Nt.Ins.run(q, Sl.New.fast(Slow(Sl.Code.new(fn, Nt.Home.fn(hm, u)), 3n, 4n), Slow(Sl.Code.new(fn, Nt.Home.fn(hm, u)), 3n, 5n)), ws, Ss.Here.state(h), Ss.Fix.fs(x)))}(split(r0, m0, 1n, h, Re.Frames.tree(fs), gr, len4, all4)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @s5: Split(vs, ws, 2n, h, Re.Frames.tree(fs)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Sl.Code.new(fn, Nt.Home.fn(hm, u)), vs, fs}}, Nt.Ins.run(q, Sl.New.fast(Slow(Sl.Code.new(fn, Nt.Home.fn(hm, u)), 3n, 4n), Slow(Sl.Code.new(fn, Nt.Home.fn(hm, u)), 3n, 5n)), ws, Ss.Here.state(h), Ss.Fix.fs(x)))}(split(vs, ws, 2n, h, Re.Frames.tree(fs), good, len5, all)); \{}}; \{}} : @t2: Ws.New -> @+find2: Fo.In(Ss.Fix.bs(x), Ws.Start(t2)) -> @blks2: Fo.Blks(t2, Ss.Fix.bs(x)) -> @+fits2: Ss.T(Fl.Code.fits(Block.code(Ws.Start(t2)), left)) -> @+at3: Sp.At(x, Pt.of(Block.count(Ws.Start(t2)), ws, h, vs, fs), Fl.Code.room(Block.code(Ws.Start(t2)))) -> @+len5: {Fl.Val.length(vs) == Block.count(Ws.Start(t2)) : Nat} -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Block.code(Ws.Start(t2)), vs, fs}}, Nt.Ins.run(q, Sl.New.fast(Slow(Block.code(Ws.Start(t2)), Block.count(Ws.Start(t2)), 1n+Block.count(Ws.Start(t2))), Slow(Block.code(Ws.Start(t2)), Block.count(Ws.Start(t2)), 2n+Block.count(Ws.Start(t2)))), ws, Ss.Here.state(h), Ss.Fix.fs(x)))}(t, (%eb : Fo.In(Ss.Fix.bs(x), _); find), blks, (%c2 : Ss.T(Fl.Code.fits(_, left)); fits), (%n2 : Sp.At(x, Pt.of(_, ws, h, vs, fs), Fl.Code.room(Block.code(Ws.Start(t)))); %c2 : Sp.At(x, Pt.of(n, ws, h, vs, fs), Fl.Code.room(_)); at), (%n2 : {Fl.Val.length(vs) == _ : Nat}; len))
