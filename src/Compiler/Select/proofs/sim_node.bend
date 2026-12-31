# selection: Rt.node and Rt.leaf
# ==============================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ../../Runtime/impl.bend as Rt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/gc_mem.bend as M
import ../../Runtime/proofs/gc_new.bend as Gn
import ../../Runtime/proofs/gc_steps.bend as Gt
import ../../Runtime/proofs/gc_num.bend as Nu
import ../../Runtime/proofs/arr_spec.bend as A
import ../../Runtime/proofs/arr_state.bend as As
import ../../Runtime/proofs/arr_dir.bend as Ad
import ../../Runtime/proofs/arr_made.bend as Am
import ../../Runtime/proofs/arr_copy.bend as Ac
import ../../Runtime/proofs/arr_join.bend as Aj
import ../../Runtime/proofs/arr_cell.bend as Ace
import ../../Runtime/proofs/arr_node.bend as An
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./find.bend as F
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_row.bend as Sw
import ./sim_flat.bend as Sf
import ./sim_funs.bend as Sd
import ./sim_array.bend as Sy
import ../../../Shared/proofs/nums.bend as Nms

# Heaps
# -----

def regs.trans(r: Gc.Regs, +s: Gc.Regs, +t: Gc.Regs, +b: Nat, +c: Nat, e: {s == Hp.Regs.at(r, b) : Gc.Regs}, f: {t == Hp.Regs.at(s, c) : Gc.Regs}) -> {t == Hp.Regs.at(r, c) : Gc.Regs}:
  match r:
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}:
      Equal.trans(Gc.Regs, t, Hp.Regs.at(s, c), Gc.Regs{c, lim, from, to, top, full, end, next}, f, Equal.cong(Gc.Regs, Gc.Regs, q => Hp.Regs.at(q, c), s, Gc.Regs{b, lim, from, to, top, full, end, next}, e))

def hp.at(r: Gc.Regs, +s: Gc.Regs, +b: Nat, e: {s == Hp.Regs.at(r, b) : Gc.Regs}) -> {Gc.Regs.hp(s) == b : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      Equal.cong(Gc.Regs, Nat, q => Gc.Regs.hp(q), s, Hp.Regs.at(r, b), e)

def after.more(+a: Nat, h: Ss.Here, k: Ss.Here, i: Ss.Here, one: Ss.Here.after(0n, h, k), two: Ss.Here.after(a, k, i)) -> Ss.Here.after(a, h, i):
  match h k i one two:
    case Ss.Here{+m1, +r1, +g1, +n1, +o1} Ss.Here{+m2, +r2, +g2, +n2, +o2} Ss.Here{+m3, +r3, +g3, +n3, +o3} Tuple{ka, Tuple{aa, Tuple{+b, Tuple{+ea, la}}}} Tuple{kb, Tuple{ab, Tuple{+c, Tuple{eb, lb}}}}:
      (Ah.keeps.trans(m1, n1, o1, m2, n2, o2, m3, n3, o3, ka, kb), (Ah.asked.trans(g1, g2, g3, aa, ab), (c, (regs.trans(r1, r2, r3, b, c, ea, eb),
        K.le.trans(c, Nat.add(a, Gc.Regs.hp(r2)), Nat.add(a, Gc.Regs.hp(r1)), lb, (%Equal.sym(Nat, Gc.Regs.hp(r2), b, hp.at(r1, r2, b, ea)) : Gc.Le(Nat.add(a, _), Nat.add(a, Gc.Regs.hp(r1))); K.le.mono(a, b, Gc.Regs.hp(r1), la)))))))

# Steps
# -----

# enough steps for a function of arrays, less 3
def Few(+x: Ss.Fix) -> Nat:
  Nat.add(Nms.n61(), Ss.Far(x))

def Enough(+x: Ss.Fix) -> Nat:
  Gc.Steps(Ss.Fix.max(x))

def few.most(+m: Nat) -> Gc.Le(Nat.add(m, Nat.add(m, 8n)), Nat.add(2n, Nat.add(Nms.n61(), Nat.double(Nat.double(m))))):
  %Equal.sym(Nat, Nat.double(m), Nat.add(m, m), Nu.double.add(m)) : Gc.Le(Nat.add(m, Nat.add(m, 8n)), Nat.add(2n, Nat.add(Nms.n61(), Nat.double(_))))
  %Equal.sym(Nat, Nat.double(Nat.add(m, m)), Nat.add(Nat.add(m, m), Nat.add(m, m)), Nu.double.add(Nat.add(m, m))) : Gc.Le(Nat.add(m, Nat.add(m, 8n)), Nat.add(2n, Nat.add(Nms.n61(), _)))
  L.lin([m], L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}, L.P{L.C{2n}, L.P{L.C{Nms.n61()}, L.P{L.P{L.V{0n}, L.V{0n}}, L.P{L.V{0n}, L.V{0n}}}}}, Nil{}, Unit{}, {==})

def few.steps(+x: Ss.Fix) -> Gc.Le(Ac.Steps(Ss.Fix.max(x)), 2n+Few(x)):
  few.most(Nat.mul(Ss.Fix.max(x), Nt.Page.words()))

# the run r of n steps, where N steps give the tree z
def Ends(+x: Ss.Fix, +a: Nat, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Enough(x), n, r), Ss.Gives(x, a, h, z, r))

def ends.of(+x: Ss.Fix, +a: Nat, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res, +w: Nt.Wd, +k: Ss.Here, live: Ss.Here.live(x, k), after: Ss.Here.after(a, h, k), holds: Ss.Here.holds(k, z, w), l: Gt.Later(n, Enough(x), r, Nt.Res.ret{w, Ss.Here.state(k)})) -> Ends(x, a, h, z, n, r):
  match l:
    case Inl{e}:
      Inr{(w, (k, (e, (live, (after, holds)))))}
    case Inr{m}:
      Inl{m}

# a function that gives the tree z with enough steps
def ends(+x: Ss.Fix, +a: Nat, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, g: Ss.Gives(x, a, h, z, Ss.Helper.run(x, Enough(x), u, ws, h))) -> Ends(x, a, h, z, n, Ss.Helper.run(x, n, u, ws, h)):
  (+w, (+k, (e, (live, (after, holds))))) = g
  ends.of(x, a, h, z, n, Ss.Helper.run(x, n, u, ws, h), w, k, live, after, holds, Gt.later(n, Enough(x), Nt.Fn.rt{u}, ws, Ss.Here.state(h), Ss.Fix.fs(x), w, Ss.Here.state(k), e))

# Words
# -----

def ptr.no(+w: Nt.Wd, +t: Nt.Cell, +d: Bool, e: Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd}))) -> {Nt.Exp.test.run(Nt.Test.arr{}, Some{w}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}:
  (+a, (+u, q)) = e
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, u}, q) : {Nt.Exp.test.run(Nt.Test.arr{}, Some{_}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}
  {==}

def Wd.is_whole(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.arr{_, _, _, _}:
      False{}
    case Nt.Wd.none{}:
      False{}
    case Nt.Wd.hdr{_, _}:
      False{}
    case Nt.Wd.fwd{_}:
      False{}
    case Nt.Wd.adr{_}:
      False{}
    case Nt.Wd.num{_}:
      False{}
    case Nt.Wd.slot{_, _}:
      False{}
    case Nt.Wd.raw{_}:
      False{}
    case Nt.Wd.flat{_, _}:
      False{}
    case _:
      True{}

# a tree that is no list, and that no array says as its word
def Is.whole(z: Gc.Tree) -> Bool:
  match z:
    case Gc.Tree.leaf{w}:
      Wd.is_whole(w)
    case Gc.Tree.cell{_, _, _}:
      True{}
    case _:
      False{}

def whole.no(w: Nt.Wd, whole: Ss.T(Wd.is_whole(w))) -> {Nt.Exp.test.run(Nt.Test.arr{}, Some{w}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}:
  match w:
    case Nt.Wd.arr{+a, +s, +k, +uw1760}:
      K.ff({Nt.Exp.test.run(Nt.Test.arr{}, Some{Nt.Wd.arr{a, s, k, uw1760}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, whole)
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      K.ff({Nt.Exp.test.run(Nt.Test.arr{}, Some{Nt.Wd.none{}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, whole)
    case Nt.Wd.hdr{+n, +f}:
      K.ff({Nt.Exp.test.run(Nt.Test.arr{}, Some{Nt.Wd.hdr{n, f}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, whole)
    case Nt.Wd.fwd{+a}:
      K.ff({Nt.Exp.test.run(Nt.Test.arr{}, Some{Nt.Wd.fwd{a}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, whole)
    case Nt.Wd.adr{+a}:
      K.ff({Nt.Exp.test.run(Nt.Test.arr{}, Some{Nt.Wd.adr{a}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, whole)
    case Nt.Wd.num{+n}:
      K.ff({Nt.Exp.test.run(Nt.Test.arr{}, Some{Nt.Wd.num{n}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, whole)
    case Nt.Wd.slot{+a, +n}:
      K.ff({Nt.Exp.test.run(Nt.Test.arr{}, Some{Nt.Wd.slot{a, n}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, whole)
    case Nt.Wd.raw{+bs}:
      K.ff({Nt.Exp.test.run(Nt.Test.arr{}, Some{Nt.Wd.raw{bs}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, whole)
    case Nt.Wd.flat{+ws, +p}:
      K.ff({Nt.Exp.test.run(Nt.Test.arr{}, Some{Nt.Wd.flat{ws, p}}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, whole)

def shape.cell(+m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +ds: List<&2, A.Blk>, +dir: Ah.Dir.of(m, ds), h: Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, zs}, m, w), Ah.Cell(t, d, zs, m, new, old, w))) -> An.Shape(ds, w, Gc.Tree.cell{t, d, zs}):
  match h:
    case Inl{Tuple{+es, Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+u, Tuple{e, Tuple{di, r}}}}}}}}:
      Inr{(a, (s, (k, (u, (e, (%Ah.dir.of.same(m, es, ds, di, dir) : A.Arr(_, a, s, k, Gc.Tree.cell{t, d, zs}); r))))))}
    case Inr{+c}:
      Inl{ptr.no(w, t, d, Ah.pointer(t, d, zs, m, new, old, w, c))}

def shape.leaf(-m: List<&2, Nt.Wd>, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, +w: Nt.Wd, +v: Nt.Wd, +ds: List<&2, A.Blk>, whole: Ss.T(Is.whole(Gc.Tree.leaf{v})), h: Gc.Holds(Gc.Tree.leaf{v}, m, new, old, w)) -> An.Shape(ds, w, Gc.Tree.leaf{v}):
  (e, _) = h
  Inl{(%e : {Nt.Exp.test.run(Nt.Test.arr{}, Some{_}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}; whole.no(v, whole))}

# a word is no array, or an array of the tree that it holds
def shape(z: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, +ds: List<&2, A.Blk>, +dir: Ah.Dir.of(m, ds), whole: Ss.T(Is.whole(z)), +h: Ah.Holds(z, m, new, old, w)) -> An.Shape(ds, w, z):
  match z:
    case Gc.Tree.cell{+t, +d, +zs}:
      shape.cell(m, new, old, w, t, d, zs, ds, dir, Ah.open(t, d, zs, m, new, old, w, h))
    case Gc.Tree.leaf{+v}:
      shape.leaf(m, new, old, w, v, ds, whole, Ah.leaf(v, m, new, old, w, h))
    case Gc.Tree.nil{}:
      K.ff(An.Shape(ds, w, Gc.Tree.nil{}), whole)
    case Gc.Tree.con{+x, +y}:
      K.ff(An.Shape(ds, w, Gc.Tree.con{x, y}), whole)

# LAW: Rt.node
# ------------

def Node.trees(z1: Gc.Tree, z2: Gc.Tree) -> Gc.Tree:
  Gc.Tree.con{z1, Gc.Tree.con{z2, Gc.Tree.nil{}}}

# the node of two words
def Node.tree(+v: Nt.Wd, +w: Nt.Wd, z1: Gc.Tree, z2: Gc.Tree) -> Gc.Tree:
  Gc.Tree.cell{Aj.Node(), Nt.Cell.is_data(Aj.Node(), [v, w]), Node.trees(z1, z2)}

def space.regs(+m: List<&2, Nt.Wd>, r: Gc.Regs, +g: Hp.Eng, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, h: {Gn.Cell.test(r, g, t, ws) == True{} : Bool}) -> Aj.Space(Hp.State.of(m, r, g), t, ws):
  match r:
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}:
      (hp, ([Nt.Wd.adr{lim}, from, to, Nt.Wd.adr{top}, Nt.Wd.adr{full}, Nt.Wd.adr{end}, next], ({==}, h)))

def space.each(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old),
  +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +shape: Hp.Cell.shape(t, ws), +room: Gc.Le(Nat.add(Nv.Wds.length(ws), Gc.Regs.hp(r)), Hp.Regs.most(y, r)), h: Ah.Holds.each(zs, m, new, old, ws)) -> Aj.Space(Hp.State.of(m, r, g), t, ws):
  match h:
    case Inl{p}:
      space.regs(m, r, g, t, ws, Gn.cell.test(y, fine, q, max, m, r, g, new, old, live, t, ws, zs, p, shape, room))
    case Inr{Tuple{+ds, Tuple{_, Tuple{+ys, Tuple{_, p}}}}}:
      space.regs(m, r, g, t, ws, Gn.cell.test(y, fine, q, max, m, r, g, new, old, live, t, ws, ys, p, shape, room))

def space(x: Ss.Fix, fine: Ss.Fix.fine(x), h: Ss.Here, live: Ss.Here.live(x, h), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +holds: Ss.Here.all(h, zs, ws), +shape: Hp.Cell.shape(t, ws), +room: Ss.Here.room(h, Nv.Wds.length(ws))) -> Aj.Space(Ss.Here.state(h), t, ws):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      space.each(y, layout, q, max, m, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live), t, ws, zs, shape, Sh.cell.most(y, r, Nv.Wds.length(ws), room), Ah.all.each(zs, m, new, old, ws, holds))

# the flat arrays of the heap
def Flats(+x: Ss.Fix, +h: Ss.Here, +ds: List<&2, A.Blk>) -> Data:
  Gc.And(Gc.Le(Ss.Fix.max(x), U32.to_nat(Gc.Pages.most())), Gc.And({Gc.State.max(Ss.Here.state(h)) == Ss.Fix.max(x) : Nat}, A.Flat.is(Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), ds, Ss.Fix.max(x))))

def flats.in(+x: Ss.Fix, +h: Ss.Here, +ds: List<&2, A.Blk>, most: Gc.Le(Ss.Fix.max(x), U32.to_nat(Gc.Pages.most())), e: {Gc.State.max(Ss.Here.state(h)) == Ss.Fix.max(x) : Nat}, isf: A.Flat.is(Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), ds, Ss.Fix.max(x))) -> Flats(x, h, ds):
  (most, (e, isf))

def fix.max(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {max == Ss.Fix.max(Ss.Fix{y, q, max, st, ps}) : Nat}:
  {==}

def flats.of(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, live: Hp.Live(y, q, max, r, g, new, old), +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), f: Ah.Flats(m, max)) ->
  Hp.Ex(List<&2, A.Blk>, ds => Flats(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, ds)):
  (_, (_, e)) = live
  (+ds, isf) = f
  (ds, flats.in(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, ds, (%fix.max(y, q, max, st, ps) : Gc.Le(_, U32.to_nat(Gc.Pages.most())); most), e, isf))

def flats(x: Ss.Fix, h: Ss.Here, +live: Ss.Here.live(x, h)) -> Hp.Ex(List<&2, A.Blk>, ds => Flats(x, h, ds)):
  match x h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old}:
      flats.of(y, q, max, st, ps, m, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live), Sy.live.most(y, q, max, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live)), Sh.live.flats(y, q, max, st, ps, m, r, g, new, old, live))

def flats.is(-x: Ss.Fix, -h: Ss.Here, -ds: List<&2, A.Blk>, f: Flats(x, h, ds)) -> A.Flat.is(Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), ds, Ss.Fix.max(x)):
  (_, (_, isf)) = f
  isf

def flats.most(-x: Ss.Fix, -h: Ss.Here, -ds: List<&2, A.Blk>, f: Flats(x, h, ds)) -> Gc.Le(Ss.Fix.max(x), U32.to_nat(Gc.Pages.most())):
  (most, _) = f
  most

def flat.eq(h: Ss.Here) -> {Nt.State.flat(Ss.Here.state(h)) == Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()) : Nt.Wd}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      {==}

def env(+x: Ss.Fix, +h: Ss.Here, +ds: List<&2, A.Blk>, f: Flats(x, h, ds)) -> An.Env(Few(x), ds, Ss.Fix.max(x), Ss.Here.state(h), Ss.Fix.fs(x)):
  (most, (e, isf)) = f
  (Sd.found(x), (most, (e, ((%Equal.sym(Nt.Wd, Nt.State.flat(Ss.Here.state(h)), Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), flat.eq(h)) : A.Flat.is(_, ds, Ss.Fix.max(x)); isf), few.steps(x)))))

def shape.here(h: Ss.Here, +z: Gc.Tree, +w: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +isf: A.Flat.is(Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), ds, max), +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +whole: Ss.T(Is.whole(z)), +holds: Ss.Here.holds(h, z, w)) -> An.Shape(ds, w, z):
  match h:
    case Ss.Here{+m, _, _, +new, +old}:
      shape(z, m, new, old, w, ds, Ah.dir.in(m, ds, max, most, isf), whole, holds)

# a new cell in the state t, which is the heap k
def Made(+x: Ss.Fix, +h: Ss.Here, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +r: Nt.Res) -> Data:
  Ss.Gives(x, 2n, h, Node.tree(v, w, z1, z2), r)

def made.wd(m: Nt.Made) -> Nt.Wd:
  match m:
    case Nt.Made{w, _}:
      w
    case Nt.Made.wrong{}:
      Nt.Wd.none{}

def made.state(m: Nt.Made) -> Nt.State:
  match m:
    case Nt.Made{_, s}:
      s
    case Nt.Made.wrong{}:
      Nt.State{Nil{}, Nil{}, 0n, 0n, Nil{}}

def cell.gives(+x: Ss.Fix, +h: Ss.Here, +k: Ss.Here, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +r: Nt.Res, +a: Nt.Wd, +u: Nt.State, after: Ss.Here.after(0n, h, k), +c: {Nt.State.cell(Ss.Here.state(k), Aj.Node(), [v, w]) == Nt.Made{a, u} : Nt.Made}, er: {r == Nt.Res.ret{a, u} : Nt.Res},
  m: Sh.Made.here(x, k, Aj.Node(), [v, w], Node.trees(z1, z2))) -> Made(x, h, v, w, z1, z2, r):
  (+b, (+i, (d, (live, (more, holds))))) = m
  +e = {Equal.trans(Nt.Made, Nt.Made{a, u}, Nt.State.cell(Ss.Here.state(k), Aj.Node(), [v, w]), Nt.Made{b, Ss.Here.state(i)}, Equal.sym(Nt.Made, Nt.State.cell(Ss.Here.state(k), Aj.Node(), [v, w]), Nt.Made{a, u}, c), d) : {Nt.Made{a, u} == Nt.Made{b, Ss.Here.state(i)} : Nt.Made}}
  (b, (i, (Equal.trans(Nt.Res, r, Nt.Res.ret{a, u}, Nt.Res.ret{b, Ss.Here.state(i)}, er, Equal.cong(Nt.Made, Nt.Res, q => Nt.Res.ret{made.wd(q), made.state(q)}, Nt.Made{a, u}, Nt.Made{b, Ss.Here.state(i)}, e)),
    (live, (after.more(2n, h, k, i, after, more), holds)))))

def noded(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +t: Nt.State, +ds: List<&2, A.Blk>, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +r: Nt.Res, +room: Ss.Here.room(h, 2n), +holds: Ss.Here.all(h, Node.trees(z1, z2), [v, w]), a: Sf.After(x, h, t, ds), n: Aj.Noded(t, v, w, r)) -> Made(x, h, v, w, z1, z2, r):
  (+k, (et, (+live, (+after, _)))) = a
  (+b, (+u, (c, er))) = n
  cell.gives(x, h, k, v, w, z1, z2, r, b, u, after, (%et : {Nt.State.cell(_, Aj.Node(), [v, w]) == Nt.Made{b, u} : Nt.Made}; c), er,
    Sh.cell(x, fine, k, live, Aj.Node(), [v, w], Node.trees(z1, z2), Sh.keep.all(0n, h, k, after, Node.trees(z1, z2), [v, w], holds), ({==}, ({==}, {==})), Sh.room.after(0n, h, k, after, 2n, room)))

def arr.holds(k: Ss.Here, +z: Gc.Tree, +ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +j: Nat, +u: Bool, +dir: Ah.Dir.of(Sf.Here.mem(k), ds), +h: A.Arr(ds, a, s, j, z)) -> Ss.Here.holds(k, z, Nt.Wd.arr{a, s, j, u}):
  match k:
    case Ss.Here{+m, _, _, +new, +old}:
      Ah.arr.in(z, m, new, old, ds, a, s, j, u, dir, h)

def after.two(h: Ss.Here, k: Ss.Here, a: Ss.Here.after(0n, h, k)) -> Ss.Here.after(2n, h, k):
  match h k a:
    case Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+n, +s, +i, +new2, +old2} Tuple{b, Tuple{c, Tuple{+d, Tuple{e, le}}}}:
      (b, (c, (d, (e, K.le.trans(d, Gc.Regs.hp(r), 2n+Gc.Regs.hp(r), le, Sh.le.up(2n, Gc.Regs.hp(r)))))))

def arr.gives(+x: Ss.Fix, +h: Ss.Here, +t: Nt.State, +xs: List<&2, A.Blk>, +z: Gc.Tree, +r: Nt.Res, +a: Nat, +j: Nat, er: {r == Nt.Res.ret{Nt.Wd.arr{a, 0n, j, True{}}, t} : Nt.Res}, +arr: A.Arr(xs, a, 0n, j, z), f: Sf.After(x, h, t, xs)) -> Ss.Gives(x, 2n, h, z, r):
  (+k, (et, (live, (after, dir)))) = f
  (Nt.Wd.arr{a, 0n, j, True{}}, (k, ((%et : {r == Nt.Res.ret{Nt.Wd.arr{a, 0n, j, True{}}, _} : Nt.Res}; er), (live, (after.two(h, k, after), arr.holds(k, z, xs, a, 0n, j, True{}, dir, arr))))))

def joins(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +ds: List<&2, A.Blk>, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +r: Nt.Res, +isf: A.Flat.is(Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), ds, Ss.Fix.max(x)), +most: Gc.Le(Ss.Fix.max(x), U32.to_nat(Gc.Pages.most())), +room: Ss.Here.room(h, 2n), +holds: Ss.Here.all(h, Node.trees(z1, z2), [v, w]),
  n: An.Nodes(ds, Ss.Fix.max(x), Ss.Here.state(h), r, v, w, Node.tree(v, w, z1, z2))) -> Made(x, h, v, w, z1, z2, r):
  match n:
    case Tuple{_, Inl{Tuple{+t, Tuple{mv, Tuple{to, noded0}}}}}:
      noded(x, fine, h, t, ds, v, w, z1, z2, r, room, holds, Sf.goes(x, fine, h, live, t, ds, ds, isf, most, mv, to, Ad.after.refl(ds)), noded0)
    case Tuple{+j, Inr{Tuple{+a, Tuple{+t, Tuple{+xs, Tuple{er, Tuple{mv, Tuple{to, Tuple{more, arr}}}}}}}}}:
      arr.gives(x, h, t, xs, Node.tree(v, w, z1, z2), r, a, j, er, arr, Sf.goes(x, fine, h, live, t, ds, xs, isf, most, mv, to, more))

# the run of Rt.node
def nodes(+x: Ss.Fix, +s: Nt.State, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +ds: List<&2, A.Blk>, +env: An.Env(Few(x), ds, Ss.Fix.max(x), s, Ss.Fix.fs(x)), +sp: Aj.Space(s, Aj.Node(), [v, w]), h: An.Shape(ds, v, z1), g: An.Shape(ds, w, z2)) ->
  An.Nodes(ds, Ss.Fix.max(x), s, An.Node.run(3n+Few(x), v, w, s, Ss.Fix.fs(x)), v, w, Node.tree(v, w, z1, z2)):
  match h g:
    case Inl{e} _:
      An.cell.run(Few(x), v, w, Node.tree(v, w, z1, z2), ds, Ss.Fix.max(x), s, Ss.Fix.fs(x), env, sp, An.test.first(s, v, w, e))
    case Inr{Tuple{+a, Tuple{+o, Tuple{+k, Tuple{+ux, Tuple{+ex, _}}}}}} Inl{e}:
      An.cell.run(Few(x), v, w, Node.tree(v, w, z1, z2), ds, Ss.Fix.max(x), s, Ss.Fix.fs(x), env, sp, (%Equal.sym(Nt.Wd, v, Nt.Wd.arr{a, o, k, ux}, ex) : An.T(s, _, w, False{}); An.test.second(s, a, o, k, ux, w, e)))
    case Inr{Tuple{+a, Tuple{+o, Tuple{+k, Tuple{+ux, Tuple{+ex, +ha}}}}}} Inr{Tuple{+a2, Tuple{+o2, Tuple{+k2, Tuple{+uy, Tuple{+ey, +hb}}}}}}:
      +p = {Nt.Wd.arr{a, o, k, ux} : Nt.Wd}
      +q = {Nt.Wd.arr{a2, o2, k2, uy} : Nt.Wd}
      %Equal.sym(Nt.Wd, v, p, ex) : An.Nodes(ds, Ss.Fix.max(x), s, An.Node.run(3n+Few(x), _, w, s, Ss.Fix.fs(x)), _, w, Node.tree(_, w, z1, z2))
      %Equal.sym(Nt.Wd, w, q, ey) : An.Nodes(ds, Ss.Fix.max(x), s, An.Node.run(3n+Few(x), p, _, s, Ss.Fix.fs(x)), p, _, Node.tree(p, _, z1, z2))
      An.node.run(Few(x), p, q, z1, z2, ds, Ss.Fix.max(x), s, Ss.Fix.fs(x), env, (%ey : Aj.Space(s, Aj.Node(), [p, _]); %ex : Aj.Space(s, Aj.Node(), [_, w]); sp), Inr{(a, (o, (k, (ux, ({==}, ha)))))}, Inr{(a2, (o2, (k2, (uy, ({==}, hb)))))})

def node.of(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +v1: Ss.T(Is.whole(z1)), +v2: Ss.T(Is.whole(z2)), +one: Ss.Here.holds(h, z1, v), +two: Ss.Here.holds(h, z2, w), +all: Ss.Here.all(h, Node.trees(z1, z2), [v, w]), +ds: List<&2, A.Blk>, +g: Flats(x, h, ds)) ->
  Made(x, h, v, w, z1, z2, Ss.Helper.run(x, Enough(x), Sl.Rt.node(), [v, w], h)):
  +isf = flats.is(x, h, ds, g)
  joins(x, fine, h, live, ds, v, w, z1, z2, An.Node.run(3n+Few(x), v, w, Ss.Here.state(h), Ss.Fix.fs(x)), isf, flats.most(x, h, ds, g), room, all,
    nodes(x, Ss.Here.state(h), v, w, z1, z2, ds, env(x, h, ds, g), space(x, fine, h, live, Aj.Node(), [v, w], Node.trees(z1, z2), all, ({==}, ({==}, {==})), room), shape.here(h, z1, v, ds, Ss.Fix.max(x), isf, flats.most(x, h, ds, g), v1, one), shape.here(h, z2, w, ds, Ss.Fix.max(x), isf, flats.most(x, h, ds, g), v2, two)))

def node.with(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +v1: Ss.T(Is.whole(z1)), +v2: Ss.T(Is.whole(z2)), +one: Ss.Here.holds(h, z1, v), +two: Ss.Here.holds(h, z2, w), +all: Ss.Here.all(h, Node.trees(z1, z2), [v, w]), f: Hp.Ex(List<&2, A.Blk>, ds => Flats(x, h, ds))) ->
  Made(x, h, v, w, z1, z2, Ss.Helper.run(x, Enough(x), Sl.Rt.node(), [v, w], h)):
  (+ds, g) = f
  node.of(x, fine, h, live, room, v, w, z1, z2, v1, v2, one, two, all, ds, g)

def both(h: Ss.Here, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, one: Ss.Here.holds(h, z1, v), two: Ss.Here.holds(h, z2, w)) -> Ss.Here.all(h, Node.trees(z1, z2), [v, w]):
  match h:
    case Ss.Here{_, _, _, _, _}:
      (one, (two, Unit{}))

# LAW: Rt.node gives the node of two words, or it takes more steps
def node(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +v1: Ss.T(Is.whole(z1)), +v2: Ss.T(Is.whole(z2)), +one: Ss.Here.holds(h, z1, v), +two: Ss.Here.holds(h, z2, w), +n: Nat) ->
  Ends(x, 2n, h, Node.tree(v, w, z1, z2), n, Ss.Helper.run(x, n, Sl.Rt.node(), [v, w], h)):
  ends(x, 2n, h, Node.tree(v, w, z1, z2), n, Sl.Rt.node(), [v, w], node.with(x, fine, h, live, room, v, w, z1, z2, v1, v2, one, two, both(h, v, w, z1, z2, one, two), flats(x, h, live)))

# LAW: Rt.leaf
# ------------

def Leaf() -> Nt.Cell:
  Nt.Cell.ctor{Sl.Name.leaf(), 1n}

def One(z: Gc.Tree) -> Gc.Tree:
  Gc.Tree.con{z, Gc.Tree.nil{}}

def Tree.one(z: Gc.Tree) -> Gc.Tree:
  match z:
    case Gc.Tree.cell{_, _, Gc.Tree.con{x, _}}:
      x
    case _:
      Gc.Tree.nil{}

# an array that is a leaf has one element
def leaf.zero(k: Nat, +ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +d: Bool, +z: Gc.Tree, +h: A.Arr(ds, a, s, k, Gc.Tree.cell{Leaf(), d, One(z)})) -> {k == 0n : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      K.zero.succ({1n+p == 0n : Nat}, 0n, K.succ.inj(0n, 1n, Equal.cong(Nt.Cell, Nat, t => Sy.Cell.count(t), Leaf(), Ah.Cell.flat(1n+p), Ah.arr.kind(ds, a, s, 1n+p, Leaf(), d, One(z), h))))

# enough steps for Rt.leaf
def Leaf.steps(+x: Ss.Fix) -> Nat:
  Nat.add(11n, Ss.Far(x))

def leaf.most(+m: Nat) -> Gc.Le(10n+m, Nat.add(10n, Nat.double(Nat.double(m)))):
  %Equal.sym(Nat, Nat.double(m), Nat.add(m, m), Nu.double.add(m)) : Gc.Le(10n+m, Nat.add(10n, Nat.double(_)))
  %Equal.sym(Nat, Nat.double(Nat.add(m, m)), Nat.add(Nat.add(m, m), Nat.add(m, m)), Nu.double.add(Nat.add(m, m))) : Gc.Le(10n+m, Nat.add(10n, _))
  L.lin([m], L.P{L.C{10n}, L.V{0n}}, L.P{L.C{10n}, L.P{L.P{L.V{0n}, L.V{0n}}, L.P{L.V{0n}, L.V{0n}}}}, Nil{}, Unit{}, {==})

def leaf.steps(+x: Ss.Fix) -> Gc.Le(10n+Am.Most(Ss.Fix.max(x)), Nat.add(10n, Ss.Far(x))):
  leaf.most(Nat.mul(Ss.Fix.max(x), Nt.Page.words()))

def leaf.gives(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +r: Nt.Res, l: An.Leafs(Ss.Here.state(h), r, Gc.Tree.cell{Leaf(), d, One(z)})) -> Ss.Gives(x, Sl.Row.most(), h, z, r):
  (+t, (+v, (reads, (q, (sh, row))))) = l
  %Equal.sym(Gc.Tree, z, A.Row.tree(t, v), Equal.cong(Gc.Tree, Gc.Tree, y => Tree.one(y), Gc.Tree.cell{Leaf(), d, One(z)}, A.Leaf.tree(A.Row.tree(t, v)), q)) : Ss.Gives(x, Sl.Row.most(), h, _, r)
  Sw.reads(x, fine, h, live, room, t, v, sh, row, r, reads)

# G: what a run that reads the element is to say
def leaf.at(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +ds: List<&2, A.Blk>, +f: Flats(x, h, ds), +d: Bool, +z: Gc.Tree, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +e: {k == 0n : Nat}, +r: A.Arr(ds, a, s, k, Gc.Tree.cell{Leaf(), d, One(z)}), -G: @-r: Nt.Res -> Data, f1: @+r: Nt.Res -> An.Leafs(Ss.Here.state(h), r, Gc.Tree.cell{Leaf(), d, One(z)}) -> G(r)) ->
  G(Ss.Helper.run(x, Leaf.steps(x), Sl.Rt.leaf(), [Nt.Wd.arr{a, s, k, u}], h)):
  %Equal.sym(Nat, k, 0n, e) : G(Ss.Helper.run(x, Leaf.steps(x), Sl.Rt.leaf(), [Nt.Wd.arr{a, s, _, u}], h))
  f1(An.Leaf.run(Leaf.steps(x), Nt.Wd.arr{a, s, 0n, u}, Ss.Here.state(h), Ss.Fix.fs(x)),
    An.leaf.run(Nat.add(10n, Ss.Far(x)), a, s, u, Gc.Tree.cell{Leaf(), d, One(z)}, ds, Ss.Fix.max(x), Ss.Here.state(h), Ss.Fix.fs(x), Sd.leaf.found(x), flats.most(x, h, ds, f),
      (%Equal.sym(Nt.Wd, Nt.State.flat(Ss.Here.state(h)), Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), flat.eq(h)) : A.Flat.is(_, ds, Ss.Fix.max(x)); flats.is(x, h, ds, f)), Sw.roomy(x, fine, h, live, room), leaf.steps(x), (%e : A.Arr(ds, a, s, _, Gc.Tree.cell{Leaf(), d, One(z)}); r)))

def leaf.in(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +ds: List<&2, A.Blk>, +f: Flats(x, h, ds), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Leaf(), d, One(z)}, Sf.Here.mem(h), w), -G: @-r: Nt.Res -> Data, f1: @+r: Nt.Res -> An.Leafs(Ss.Here.state(h), r, Gc.Tree.cell{Leaf(), d, One(z)}) -> G(r)) -> G(Ss.Helper.run(x, Leaf.steps(x), Sl.Rt.leaf(), [w], h)):
  (+es, (+a, (+s, (+k, (+u, (e, (di, r))))))) = i
  +q = {(%Ah.dir.of.same(Sf.Here.mem(h), es, ds, di, Ah.dir.in(Sf.Here.mem(h), ds, Ss.Fix.max(x), flats.most(x, h, ds, f), flats.is(x, h, ds, f))) : A.Arr(_, a, s, k, Gc.Tree.cell{Leaf(), d, One(z)}); r) : A.Arr(ds, a, s, k, Gc.Tree.cell{Leaf(), d, One(z)})}
  %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a, s, k, u}, e) : G(Ss.Helper.run(x, Leaf.steps(x), Sl.Rt.leaf(), [_], h))
  leaf.at(x, fine, h, live, room, ds, f, d, z, a, s, k, u, leaf.zero(k, ds, a, s, d, z, q), q, G, f1)

def leaf.with(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Leaf(), d, One(z)}, Sf.Here.mem(h), w), f: Hp.Ex(List<&2, A.Blk>, ds => Flats(x, h, ds)), -G: @-r: Nt.Res -> Data, f1: @+r: Nt.Res -> An.Leafs(Ss.Here.state(h), r, Gc.Tree.cell{Leaf(), d, One(z)}) -> G(r)) -> G(Ss.Helper.run(x, Leaf.steps(x), Sl.Rt.leaf(), [w], h)):
  (+ds, g) = f
  leaf.in(x, fine, h, live, room, ds, g, d, z, w, i, G, f1)

# the run r of n steps of Rt.leaf, where Leaf.steps give the tree z
def Taken(+x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Leaf.steps(x), n, r), Ss.Gives(x, Sl.Row.most(), h, z, r))

def taken.later(+x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res, +w: Nt.Wd, +k: Ss.Here, live: Ss.Here.live(x, k), after: Ss.Here.after(Sl.Row.most(), h, k), holds: Ss.Here.holds(k, z, w), l: Gt.Later(n, Leaf.steps(x), r, Nt.Res.ret{w, Ss.Here.state(k)})) -> Taken(x, h, z, n, r):
  match l:
    case Inl{e}:
      Inr{(w, (k, (e, (live, (after, holds)))))}
    case Inr{m}:
      Inl{m}

def taken(+x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +ws: List<&2, Nt.Wd>, g: Ss.Gives(x, Sl.Row.most(), h, z, Ss.Helper.run(x, Leaf.steps(x), Sl.Rt.leaf(), ws, h))) -> Taken(x, h, z, n, Ss.Helper.run(x, n, Sl.Rt.leaf(), ws, h)):
  (+w, (+k, (e, (live, (after, holds))))) = g
  taken.later(x, h, z, n, Ss.Helper.run(x, n, Sl.Rt.leaf(), ws, h), w, k, live, after, holds, Gt.later(n, Leaf.steps(x), Nt.Fn.rt{Sl.Rt.leaf()}, ws, Ss.Here.state(h), Ss.Fix.fs(x), w, Ss.Here.state(k), e))

# LAW: Rt.leaf gives the word of a flat array that is a leaf, or it takes more steps
def leaf(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Leaf(), d, One(z)}, Sf.Here.mem(h), w), +n: Nat) -> Taken(x, h, z, n, Ss.Helper.run(x, n, Sl.Rt.leaf(), [w], h)):
  taken(x, h, z, n, [w], leaf.with(x, fine, h, live, room, d, z, w, i, flats(x, h, live), r => Ss.Gives(x, Sl.Row.most(), h, z, r), +r => +l => leaf.gives(x, fine, h, live, room, d, z, r, l)))

# The words past the new cell
# ---------------------------

def State.mem(s: Nt.State) -> List<&2, Nt.Wd>:
  match s:
    case Nt.State{m, _, _, _, _}:
      m

def Res.mem(r: Nt.Res) -> List<&2, Nt.Wd>:
  match r:
    case Nt.Res.ret{_, s}:
      State.mem(s)
    case _:
      Nil{}

def Made.mem(m: Nt.Made) -> List<&2, Nt.Wd>:
  match m:
    case Nt.Made{_, s}:
      State.mem(s)
    case Nt.Made.wrong{}:
      Nil{}

def Made.is(m: Nt.Made) -> Bool:
  match m:
    case Nt.Made{_, _}:
      True{}
    case Nt.Made.wrong{}:
      False{}

def Here.hp(h: Ss.Here) -> Nat:
  match h:
    case Ss.Here{_, r, _, _, _}:
      Gc.Regs.hp(r)

# the 16 words past the room for a row are those of h in the memory after r
def Stays(+h: Ss.Here, +r: Nt.Res) -> Data:
  {Hp.Mem.words(Nms.n16(), Res.mem(r), Nat.add(8n, Here.hp(h))) == Hp.Mem.words(Nms.n16(), Sf.Here.mem(h), Nat.add(8n, Here.hp(h))) : List<&2, Nt.Wd>}

def cell.if.mem(ok: Bool, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +hp: Nat, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +w: Nt.Wd, +u: Nt.State, e: {Nt.State.cell.if(ok, t, ws, hp, m, gs, pages, max, oks) == Nt.Made{w, u} : Nt.Made}) -> {State.mem(u) == Nt.Mem.put(ws, m, hp) : List<&2, Nt.Wd>}:
  match ok:
    case True{}:
      Equal.sym(List<&2, Nt.Wd>, Nt.Mem.put(ws, m, hp), State.mem(u), Equal.cong(Nt.Made, List<&2, Nt.Wd>, y => Made.mem(y), Nt.State.cell.if(True{}, t, ws, hp, m, gs, pages, max, oks), Nt.Made{w, u}, e))
    case False{}:
      K.ff({State.mem(u) == Nt.Mem.put(ws, m, hp) : List<&2, Nt.Wd>}, Equal.cong(Nt.Made, Bool, y => Made.is(y), Nt.State.cell.if(False{}, t, ws, hp, m, gs, pages, max, oks), Nt.Made{w, u}, e))

def cell.mem(h: Ss.Here, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +u: Nt.State, e: {Nt.State.cell(Ss.Here.state(h), t, ws) == Nt.Made{w, u} : Nt.Made}) -> {State.mem(u) == Nt.Mem.put(ws, Sf.Here.mem(h), Here.hp(h)) : List<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}, Hp.Eng{+pages, +max, +oks}, _, _}:
      +n = Nv.Wds.length(ws)
      cell.if.mem(Nat.is_lt(Nt.Flat.at(), hp) && Nat.is_le(Nat.add(n, hp), Nat.mul(pages, Nt.Page.words())) && Nt.Cell.fits(t, n, ws), t, ws, hp, m, [Nt.Wd.adr{lim}, from, to, Nt.Wd.adr{top}, Nt.Wd.adr{full}, Nt.Wd.adr{end}, next], pages, max, oks, w, u, e)

def stays.cell(+h: Ss.Here, +t: Nt.Cell, +v: List<&2, Nt.Wd>, +few: Gc.Le(Nv.Wds.length(v), Sl.Row.most()), +w: Nt.Wd, +u: Nt.State, c: {Nt.State.cell(Ss.Here.state(h), t, v) == Nt.Made{w, u} : Nt.Made}) -> Stays(h, Nt.Res.ret{w, u}):
  +a = Nat.add(8n, Here.hp(h))
  %Equal.sym(List<&2, Nt.Wd>, State.mem(u), Nt.Mem.put(v, Sf.Here.mem(h), Here.hp(h)), cell.mem(h, t, v, w, u, c)) : {Hp.Mem.words(Nms.n16(), _, a) == Hp.Mem.words(Nms.n16(), Sf.Here.mem(h), a) : List<&2, Nt.Wd>}
  M.put.high(v, Nms.n16(), Sf.Here.mem(h), Here.hp(h), a, Sw.le.right(Nv.Wds.length(v), Sl.Row.most(), Here.hp(h), few))

def stays.self(h: Ss.Here, +w: Nt.Wd) -> Stays(h, Nt.Res.ret{w, Ss.Here.state(h)}):
  match h:
    case Ss.Here{+m, Gc.Regs{_, _, _, _, _, _, _, _}, Hp.Eng{_, _, _}, _, _}:
      {==}

def stays.reads(+h: Ss.Here, t: A.Sh, +v: List<&2, Nt.Wd>, sh: A.Sh.fine(t), row: A.Row.is(A.Sh.r(t), v), +o: Nt.Res, r: Ace.Reads(t, v, Ss.Here.state(h), o)) -> Stays(h, o):
  match t row r:
    case A.Sh{_, _, False{}} _ e:
      %Equal.sym(Nt.Res, o, Nt.Res.ret{A.Row.head(v), Ss.Here.state(h)}, e) : Stays(h, _)
      stays.self(h, A.Row.head(v))
    case A.Sh{+k, +n, True{}} Tuple{+len, _} Tuple{+w, Tuple{+u, Tuple{c, er}}}:
      +hi = L.snd(Gc.Le(1n, n), Gc.Le(n, Sl.Row.most()), Sw.row.shape(k, n, sh))
      %Equal.sym(Nt.Res, o, Nt.Res.ret{w, u}, er) : Stays(h, _)
      stays.cell(h, Nt.Cell.ctor{k, n}, v, (%Equal.sym(Nat, Nv.Wds.length(v), n, len) : Gc.Le(_, Sl.Row.most()); hi), w, u, c)

def stays.leaf(+h: Ss.Here, +r: Nt.Res, -z: Gc.Tree, l: An.Leafs(Ss.Here.state(h), r, z)) -> Stays(h, r):
  (+t, (+v, (reads, (q, (sh, row))))) = l
  stays.reads(h, t, v, sh, row, r, reads)

# Taken, and the words past the room for a row stay
def Clear(+x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +r: Nt.Res) -> Data:
  Gc.And(Ss.Gives(x, Sl.Row.most(), h, z, r), Stays(h, r))

def clear.later(+x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res, +w: Nt.Wd, +k: Ss.Here, live: Ss.Here.live(x, k), after: Ss.Here.after(Sl.Row.most(), h, k), holds: Ss.Here.holds(k, z, w), stays: Stays(h, Nt.Res.ret{w, Ss.Here.state(k)}), l: Gt.Later(n, Leaf.steps(x), r, Nt.Res.ret{w, Ss.Here.state(k)})) -> Gc.Alt(Ss.Ends.more(Leaf.steps(x), n, r), Clear(x, h, z, r)):
  match l:
    case Inl{+e}:
      Inr{((w, (k, (e, (live, (after, holds))))), (%Equal.sym(Nt.Res, r, Nt.Res.ret{w, Ss.Here.state(k)}, e) : Stays(h, _); stays))}
    case Inr{m}:
      Inl{m}

def clear.of(+x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +ws: List<&2, Nt.Wd>, c: Clear(x, h, z, Ss.Helper.run(x, Leaf.steps(x), Sl.Rt.leaf(), ws, h))) -> Gc.Alt(Ss.Ends.more(Leaf.steps(x), n, Ss.Helper.run(x, n, Sl.Rt.leaf(), ws, h)), Clear(x, h, z, Ss.Helper.run(x, n, Sl.Rt.leaf(), ws, h))):
  (g, stays) = c
  (+w, (+k, (+e, (live, (after, holds))))) = g
  clear.later(x, h, z, n, Ss.Helper.run(x, n, Sl.Rt.leaf(), ws, h), w, k, live, after, holds, (%e : Stays(h, _); stays), Gt.later(n, Leaf.steps(x), Nt.Fn.rt{Sl.Rt.leaf()}, ws, Ss.Here.state(h), Ss.Fix.fs(x), w, Ss.Here.state(k), e))

# LAW: Rt.leaf writes at most the room for a row
def leaf.clear(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Leaf(), d, One(z)}, Sf.Here.mem(h), w), +n: Nat) -> Gc.Alt(Ss.Ends.more(Leaf.steps(x), n, Ss.Helper.run(x, n, Sl.Rt.leaf(), [w], h)), Clear(x, h, z, Ss.Helper.run(x, n, Sl.Rt.leaf(), [w], h))):
  clear.of(x, h, z, n, [w], leaf.with(x, fine, h, live, room, d, z, w, i, flats(x, h, live), r => Clear(x, h, z, r), +r => +l => (leaf.gives(x, fine, h, live, room, d, z, r, l), stays.leaf(h, r, Gc.Tree.cell{Leaf(), d, One(z)}, l))))
