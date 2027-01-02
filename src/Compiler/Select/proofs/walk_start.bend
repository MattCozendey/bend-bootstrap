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
import ./good_list.bend as Gl
import ./tree_job.bend as Stree_j
import ./terms.bend as Te

# The code of the block
# ---------------------

# the code c of a block that has its n values in its words, after which there are m words
def Slow(+c: Fl.Code, +n: Nat, +m: Nat) -> Nt.Ins:
  Sn.Gen.code(Sl.Code.gen(c, Te.of.locs(n), Nt.Exp.loc{n}, m))

def Ends.steps(+x: Ss.Fix, +q: Nat, +fn: Nt.Fn, +hm: Nt.Home, +u: Nat, vs: Fl.Val, fs: List<&2, Fl.Frame>, ws: List<&2, Nt.Wd>, h: Ss.Here) -> Data:
  +t1 = Sl.Code.new(fn, Nt.Home.fn(hm, u))
  Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{t1, vs, fs}}, Nt.Ins.run(q, Sl.New.fast(Slow(t1, 3n, 4n), Slow(t1, 3n, 5n)), ws, Ss.Here.state(h), Ss.Fix.fs(x)))


def Pt.of(+n: Nat, +ws: List<&2, Nt.Wd>, +h: Ss.Here, +vs: Fl.Val, +fs: List<&2, Fl.Frame>) -> Sp.Pt:
  Sp.Pt{Te.of.locs(n), Nt.Exp.loc{n}, 1n+n, ws, h, vs, fs}

def One(+zk: Gc.Tree) -> Gc.Tree:
  Gc.Tree.con{zk, Gc.Tree.nil{}}

def Split(+vs: Fl.Val, +ws: List<&2, Nt.Wd>, +n: Nat, +h: Ss.Here, +zk: Gc.Tree) -> Data:
  Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, r => Hp.Ex(Nt.Wd, w => Hp.Ex(List<&2, Nt.Wd>, m => K.P2({vs == Fl.Val.con{u, r} : Fl.Val}, K.P2({ws == Con{w, m} : List<&2, Nt.Wd>}, K.P2(Fa.Has(h, u, w), K.P2(K.Yes(Re.is_good.held(r)), K.P2({Fl.Val.length(r) == n : Nat}, Ss.Here.all(h, Re.Trees.append(Re.Val.tree(r, True{}), One(zk)), m))))))))))

def split(+vs: Fl.Val, +ws: List<&2, Nt.Wd>, +n: Nat, +h: Ss.Here, +zk: Gc.Tree, +good: K.Yes(Re.is_good.held(vs)), len: {Fl.Val.length(vs) == 1n+n : Nat}, all: Ss.Here.all(h, Re.Trees.append(Re.Val.tree(vs, True{}), One(zk)), ws)) -> Split(vs, ws, n, h, zk):
  {Gl.held.cases(vs => @len: {Fl.Val.length(vs) == 1n+n : Nat} -> @all: Ss.Here.all(h, Re.Trees.append(Re.Val.tree(vs, True{}), One(zk)), ws) -> Split(vs, ws, n, h, zk), len => all => K.zero.succ(Split(Fl.Val.nil{}, ws, n, h, zk), n, len), +u => +r => +good => len => all => (+t1 = Re.Trees.append(Re.Val.tree(r, True{}), One(zk)); {\{Tuple: w => \{Tuple: m => \{Tuple: ew => \{Tuple: hw => hs => (u, (r, (w, (m, ({==}, (ew, ((Gl.held.good(u, r, good), hw), (Gl.held.rest(u, r, good), (K.succ.inj(Fl.Val.length(r), n, len), hs))))))))); \{}}; \{}}; \{}}; \{}} : @all2: E.Head(h, Re.Tree.of(u), t1, ws) -> Split(Fl.Val.con{u, r}, ws, n, h, zk)}(E.head(h, Re.Tree.of(u), t1, ws, all))), vs, good) : @len: {Fl.Val.length(vs) == 1n+n : Nat} -> @all: Ss.Here.all(h, Re.Trees.append(Re.Val.tree(vs, True{}), One(zk)), ws) -> Split(vs, ws, n, h, zk)}(len, all)

def Last(+vs: Fl.Val, +ws: List<&2, Nt.Wd>, +h: Ss.Here, +zk: Gc.Tree) -> Data:
  K.P2({vs == Fl.Val.nil{} : Fl.Val}, Hp.Ex(Nt.Wd, w => K.P2({ws == [w] : List<&2, Nt.Wd>}, Ss.Here.holds(h, zk, w))))

def last(+vs: Fl.Val, +ws: List<&2, Nt.Wd>, +h: Ss.Here, +zk: Gc.Tree, +good: K.Yes(Re.is_good.held(vs)), len: {Fl.Val.length(vs) == 0n : Nat}, all: Ss.Here.all(h, Re.Trees.append(Re.Val.tree(vs, True{}), One(zk)), ws)) -> Last(vs, ws, h, zk):
  {Gl.held.cases(vs => @len: {Fl.Val.length(vs) == 0n : Nat} -> @all: Ss.Here.all(h, Re.Trees.append(Re.Val.tree(vs, True{}), One(zk)), ws) -> Last(vs, ws, h, zk), len => all => {\{Tuple: +w => \{Tuple: m => \{Tuple: ew => \{Tuple: hw => hs => ({==}, (w, ((%E.end(h, m, hs) : {ws == Con{w, _} : List<&2, Nt.Wd>}; ew), hw))); \{}}; \{}}; \{}}; \{}} : @all2: E.Head(h, zk, Gc.Tree.nil{}, ws) -> Last(Fl.Val.nil{}, ws, h, zk)}(E.head(h, zk, Gc.Tree.nil{}, ws, all)), u => +r => _ => len => all => K.zero.succ(Last(Fl.Val.con{u, r}, ws, h, zk), Fl.Val.length(r), Equal.sym(Nat, 1n+Fl.Val.length(r), 0n, len)), vs, good) : @len: {Fl.Val.length(vs) == 0n : Nat} -> @all: Ss.Here.all(h, Re.Trees.append(Re.Val.tree(vs, True{}), One(zk)), ws) -> Last(vs, ws, h, zk)}(len, all)

# what the values are, by their first one and the rest
def vs.eq(+vs: Fl.Val, +u: Fl.Val, +r: Fl.Val, +t: Fl.Val, +e: {vs == Fl.Val.con{u, r} : Fl.Val}, f: {r == t : Fl.Val}) -> {vs == Fl.Val.con{u, t} : Fl.Val}:
  %f : {vs == Fl.Val.con{u, _} : Fl.Val}
  e

def ws.eq(+ws: List<&2, Nt.Wd>, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +t: List<&2, Nt.Wd>, +e: {ws == Con{w, m} : List<&2, Nt.Wd>}, f: {m == t : List<&2, Nt.Wd>}) -> {ws == Con{w, t} : List<&2, Nt.Wd>}:
  %f : {ws == Con{w, _} : List<&2, Nt.Wd>}
  e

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

def fast(+t: Ws.New, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +blks: Fo.Blks(t, Ss.Fix.bs(x)), +f: Nt.Fn, +n: Nat, +c: Fl.Code, +find: Fo.In(Ss.Fix.bs(x), Fl.Block{f, Fl.Way.run{}, n, c}), +eb: {Fl.Block{f, Fl.Way.run{}, n, c} == Ws.Start(t) : Fl.Block}, +fits: K.Yes(Fl.Code.fits(c, left)), +fs: List<&2, Fl.Frame>, +gf: K.Yes(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +at: Sp.At(x, Pt.of(n, ws, h, vs, fs), Fl.Code.room(c)), +good: K.Yes(Re.is_good.held(vs)), +len: {Fl.Val.length(vs) == n : Nat}, all: Ss.Here.all(h, Re.Trees.append(Re.Val.tree(vs, True{}), One(Re.Frames.tree(fs))), ws)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, q, Te.next.State2(c, vs, fs), Nt.Ins.run(q, Sl.New.fast(Slow(c, n, 1n+n), Slow(c, n, 2n+n)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  -t10 = Ss.Here.state(h)
  -t9 = Block.code(Ws.Start(t))
  +t7 = Re.Frames.tree(fs)
  +en = Equal.sym(Nat, n, Block.count(Ws.Start(t)), (%eb : {Block.count(Fl.Block{f, Fl.Way.run{}, n, c}) == Block.count(_) : Nat}; {==}))
  +ec = Equal.sym(Fl.Code, c, t9, (%eb : {Block.code(Fl.Block{f, Fl.Way.run{}, n, c}) == Block.code(_) : Fl.Code}; {==}))
  +n2 = {Equal.sym(Nat, Block.count(Ws.Start(t)), n, en) : {n == Block.count(Ws.Start(t)) : Nat}}
  +c2 = {Equal.sym(Fl.Code, t9, c, ec) : {c == t9 : Fl.Code}}
  %en : Ss.Ends(x, Sn.Code.steps(x), 1n, q, Te.next.State2(c, vs, fs), Nt.Ins.run(q, Sl.New.fast(Slow(c, _, 1n+_), Slow(c, _, 2n+_)), ws, t10, Ss.Fix.fs(x)))
  %ec : Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{_, vs, fs}}, Nt.Ins.run(q, Sl.New.fast(Slow(_, Block.count(Ws.Start(t)), 1n+Block.count(Ws.Start(t))), Slow(_, Block.count(Ws.Start(t)), 2n+Block.count(Ws.Start(t)))), ws, t10, Ss.Fix.fs(x)))
  {\{Ws.New: +hm => +fn => +u => v => find2 => (-t6 = Ends.steps(x, q, fn, hm, u, vs, fs, ws, h); (+t4 = Te.new.fn(fn, hm, u); -t11 = Sl.New.fast(Slow(t4, 3n, 4n), Slow(t4, 3n, 5n)); \{Tuple: f1 => f2 => +fits2 => +at3 => len5 => {\{Tuple: +ty => \{Tuple: +r0 => \{Tuple: +w0 => \{Tuple: +m0 => \{Tuple: +ev0 => \{Tuple: +ew0 => \{Tuple: v0 => \{Tuple: gr => \{Tuple: len4 => all4 => {\{Tuple: +n3 => \{Tuple: +r1 => \{Tuple: +w1 => \{Tuple: +m1 => \{Tuple: +ev1 => \{Tuple: +ew1 => \{Tuple: v1 => \{Tuple: gr3 => \{Tuple: len3 => all3 => {\{Tuple: +v3 => (+t5: Fl.Val = Fl.Val.con{ty, Te.con.con(n3, v3)}; \{Tuple: +r2 => \{Tuple: +w2 => \{Tuple: +m2 => \{Tuple: +ev2 => \{Tuple: +ew2 => \{Tuple: v2 => \{Tuple: gr2 => \{Tuple: len2 => all2 => {\{Tuple: +el => (+t1 = vs.eq(vs, ty, r0, Te.con.con(n3, v3), ev0, vs.eq(r0, n3, r1, Fl.Val.con{v3, Fl.Val.nil{}}, ev1, vs.eq(r1, v3, r2, Fl.Val.nil{}, ev2, el))); \{Tuple: +wk => (+t8 = Pt.of(3n, [w0, w1, w2, wk], h, t5, fs); \{Tuple: +em => hk => (+t3 = ws.eq(ws, w0, m0, Con{w1, Con{w2, [wk]}}, ew0, ws.eq(m0, w1, m1, Con{w2, [wk]}, ew1, ws.eq(m1, w2, m2, [wk], ew2, em))); (%Equal.sym(Fl.Val, vs, t5, t1) : Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{t4, _, fs}}, Nt.Ins.run(q, t11, ws, t10, Ss.Fix.fs(x))); %Equal.sym(List<&2, Nt.Wd>, ws, [w0, w1, w2, wk], t3) : Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{t4, t5, fs}}, Nt.Ins.run(q, t11, _, t10, Ss.Fix.fs(x))); Wn.new(x, fine, h, live, {\{Tuple: _ => \{Tuple: room => _ => Stree_j.room.le(h, 0n, Fl.Code.room(t4), {==}, room); \{}}; \{}} : @at2: Sp.At(x, t8, Fl.Code.room(t4)) -> Ss.Here.room(h, 0n)}((%t3 : Sp.At(x, Pt.of(3n, _, h, t5, fs), Fl.Code.room(t4)); %t1 : Sp.At(x, Pt.of(3n, ws, h, _, fs), Fl.Code.room(t4)); at3)), fn, Nt.Home.fn(hm, u), Nt.Home.fn(hm, v), find2, f1, f2, ty, n3, v3, w0, w1, w2, wk, v1, v2, fs, gf, hk, Slow(t4, 3n, 4n), Slow(t4, 3n, 5n), q, C.code.sim(t4, left, x, fine, q, fits2, t8, (%t3 : Sp.At(x, Pt.of(3n, _, h, t5, fs), Fl.Code.room(t4)); %t1 : Sp.At(x, Pt.of(3n, ws, h, _, fs), Fl.Code.room(t4)); at3)), +w => +k => +nx => C.code.sim(t4, left, x, fine, q, fits2, Sp.Pt.local(t8, w, k), Sp.at.local(x, 0n, Fl.Code.room(t4), t8, (%t3 : Sp.At(x, Pt.of(3n, _, h, t5, fs), Fl.Code.room(t4)); %t1 : Sp.At(x, Pt.of(3n, ws, h, _, fs), Fl.Code.room(t4)); at3), w, k, {\{Tuple: l => _ => l; \{}} : @a2: Rn.Next(x, h, k) -> Ss.Here.live(x, k)}(nx), {\{Tuple: _ => b => b; \{}} : @a3: Rn.Next(x, h, k) -> Ss.Here.after(0n, h, k)}(nx)))))); \{}}); \{}}); \{}} : @s2: Last(r2, m2, h, t7) -> t6}(last(r2, m2, h, t7, gr2, len2, all2)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}); \{}} : @s3: Split(r1, m1, 0n, h, t7) -> t6}(split(r1, m1, 0n, h, t7, gr3, len3, all3)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @s4: Split(r0, m0, 1n, h, t7) -> t6}(split(r0, m0, 1n, h, t7, gr, len4, all4)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @s5: Split(vs, ws, 2n, h, t7) -> t6}(split(vs, ws, 2n, h, t7, good, len5, all)); \{}})); \{}} : @t2: Ws.New -> @+find2: Fo.In(Ss.Fix.bs(x), Ws.Start(t2)) -> @blks2: Fo.Blks(t2, Ss.Fix.bs(x)) -> @+fits2: K.Yes(Fl.Code.fits(Block.code(Ws.Start(t2)), left)) -> @+at3: Sp.At(x, Pt.of(Block.count(Ws.Start(t2)), ws, h, vs, fs), Fl.Code.room(Block.code(Ws.Start(t2)))) -> @+len5: {Fl.Val.length(vs) == Block.count(Ws.Start(t2)) : Nat} -> Ss.Ends(x, Sn.Code.steps(x), 1n, q, Fl.Step.next{Fl.State{Block.code(Ws.Start(t2)), vs, fs}}, Nt.Ins.run(q, Sl.New.fast(Slow(Block.code(Ws.Start(t2)), Block.count(Ws.Start(t2)), 1n+Block.count(Ws.Start(t2))), Slow(Block.code(Ws.Start(t2)), Block.count(Ws.Start(t2)), 2n+Block.count(Ws.Start(t2)))), ws, t10, Ss.Fix.fs(x)))}(t, (%eb : Fo.In(Ss.Fix.bs(x), _); find), blks, (%c2 : K.Yes(Fl.Code.fits(_, left)); fits), (%n2 : Sp.At(x, Pt.of(_, ws, h, vs, fs), Fl.Code.room(t9)); %c2 : Sp.At(x, Pt.of(n, ws, h, vs, fs), Fl.Code.room(_)); at), (%n2 : {Fl.Val.length(vs) == _ : Nat}; len))
