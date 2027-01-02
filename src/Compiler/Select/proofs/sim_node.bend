# selection: Rt.node and Rt.leaf
# ==============================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Runtime/impl.bend as Rt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ../../Runtime/proofs/gc_mem.bend as M
import ../../Runtime/proofs/gc_new.bend as Gn
import ../../Runtime/proofs/gc_steps.bend as Gt
import ../../Runtime/proofs/gc_size.bend as Gz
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
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/numop.bend as Q
import ./rt_kit.bend as Srt_kit
import ./terms.bend as Te
import ../../Runtime/proofs/terms.bend as Te2

# Heaps
# -----

def default.mem(h: Ss.Here) ->  Nt.Wd:
  Maybe.default(&2, Nt.Wd, Nt.Wds.get(Sf.Here.mem(h), 1n), Nt.Wd.raw{[]})

def hp.at(r: Gc.Regs, +s: Gc.Regs, +b: Nat, e: {s == Hp.Regs.at(r, b) : Gc.Regs}) -> {Gc.Regs.hp(s) == b : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      %e : {Gc.Regs.hp(s) == Gc.Regs.hp(_) : Nat}
      {==}

def after.more(+a: Nat, h: Ss.Here, k: Ss.Here, i: Ss.Here, one: Ss.Here.after(0n, h, k), two: Ss.Here.after(a, k, i)) -> Ss.Here.after(a, h, i):
  match h k i one two:
    case Ss.Here{+m1, +r1, +g1, +n1, +o1} Ss.Here{+m2, +r2, +g2, +n2, +o2} Ss.Here{+m3, +r3, +g3, +n3, +o3} Tuple{ka, Tuple{aa, Tuple{+b, Tuple{+ea, la}}}} Tuple{kb, Tuple{ab, Tuple{+c, Tuple{eb, lb}}}}:
      (Ah.keeps.trans(m1, n1, o1, m2, n2, o2, m3, n3, o3, ka, kb), (Ah.asked.trans(g1, g2, g3, aa, ab), (c, ({\{Gc.Regs: _ => lim => from => to => top => full => end => next => e2 => (%e2 : {r3 == Hp.Regs.at(_, c) : Gc.Regs}; eb); \{}} : @r4: Gc.Regs -> @e2: {r2 == Hp.Regs.at(r4, b) : Gc.Regs} -> {r3 == Hp.Regs.at(r4, c) : Gc.Regs}}(r1, ea),
        K.le.trans(c, Nat.add(a, Gc.Regs.hp(r2)), Nat.add(a, Gc.Regs.hp(r1)), lb, (%Equal.sym(Nat, Gc.Regs.hp(r2), b, hp.at(r1, r2, b, ea)) : Gc.Le(Nat.add(a, _), Nat.add(a, Gc.Regs.hp(r1))); K.le.mono(a, b, Gc.Regs.hp(r1), la)))))))

# Steps
# -----

# enough steps for a function of arrays, less 3
def Few(+x: Ss.Fix) -> Nat:
  Nat.add(61n, Ss.Far(x))

def Enough(+x: Ss.Fix) -> Nat:
  Gc.Steps(Ss.Fix.max(x))

def few.most(+m: Nat) -> Gc.Le(Nat.add(m, Nat.add(m, 8n)), Nat.add(2n, Nat.add(61n, Nat.double(Nat.double(m))))):
  %Equal.sym(Nat, Nat.double(m), Nat.add(m, m), Q.twice(m)) : Gc.Le(Nat.add(m, Nat.add(m, 8n)), Nat.add(2n, Nat.add(61n, Nat.double(_))))
  %Equal.sym(Nat, Nat.double(Nat.add(m, m)), Nat.add(Nat.add(m, m), Nat.add(m, m)), Q.twice(Nat.add(m, m))) : Gc.Le(Nat.add(m, Nat.add(m, 8n)), Nat.add(2n, Nat.add(61n, _)))
  L.le([m], Nil{}, L.p.V10(), L.P{L.C{2n}, L.P{L.C{61n}, L.p.P7()}}, {==})

# the run r of n steps, where N steps give the tree z
def Ends(+x: Ss.Fix, +a: Nat, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Enough(x), n, r), Ss.Gives(x, a, h, z, r))

# a function that gives the tree z with enough steps
def ends(+x: Ss.Fix, +a: Nat, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, g: Ss.Gives(x, a, h, z, Ss.Helper.run(x, Enough(x), u, ws, h))) -> Ends(x, a, h, z, n, Ss.Helper.run(x, n, u, ws, h)):
  (+w, (+k, (e, (live, (after, holds))))) = g
  {\{Inl: e2 => Inr{(w, (k, (e2, (live, (after, holds)))))}; \{Inr: m => Inl{m}; \{}}} : @l2: Gt.Later(n, Enough(x), Ss.Helper.run(x, n, u, ws, h), Ss.ret.state(w, k)) -> Ends(x, a, h, z, n, Ss.Helper.run(x, n, u, ws, h))}(Gt.later(n, Enough(x), Nt.Fn.rt{u}, ws, Ss.Here.state(h), Ss.Fix.fs(x), w, Ss.Here.state(k), e))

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

def whole.no(w: Nt.Wd, whole: K.Yes(Wd.is_whole(w))) -> {Te.run.none(w) == Some{False{}} : Maybe<&2, Bool>}:
  match w:
    case Nt.Wd.arr{_, _, _, _}:
      K.ff({Te.run.none(w) == Some{False{}} : Maybe<&2, Bool>}, whole)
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
      K.ff({Nt.Exp.test.run(Nt.Test.arr{}, Some{w}, Some{w}) == Some{False{}} : Maybe<&2, Bool>}, whole)
    case Nt.Wd.hdr{_, _}:
      K.ff({Te.run.none(w) == Some{False{}} : Maybe<&2, Bool>}, whole)
    case Nt.Wd.fwd{_}:
      K.ff({Te.run.none(w) == Some{False{}} : Maybe<&2, Bool>}, whole)
    case Nt.Wd.adr{_}:
      K.ff({Te.run.none(w) == Some{False{}} : Maybe<&2, Bool>}, whole)
    case Nt.Wd.num{_}:
      K.ff({Te.run.none(w) == Some{False{}} : Maybe<&2, Bool>}, whole)
    case Nt.Wd.slot{_, _}:
      K.ff({Te.run.none(w) == Some{False{}} : Maybe<&2, Bool>}, whole)
    case Nt.Wd.raw{_}:
      K.ff({Te.run.none(w) == Some{False{}} : Maybe<&2, Bool>}, whole)
    case Nt.Wd.flat{_, _}:
      K.ff({Te.run.none(w) == Some{False{}} : Maybe<&2, Bool>}, whole)

# a word is no array, or an array of the tree that it holds
def shape(z: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, +ds: List<&2, A.Blk>, +dir: Ah.Dir.of(m, ds), whole: K.Yes(Is.whole(z)), +h: Ah.Holds(z, m, new, old, w)) -> An.Shape(ds, w, z):
  match z:
    case Gc.Tree.cell{+t, +d, +zs}:
      {\{Inl: \{Tuple: es => \{Tuple: +a => \{Tuple: +s => \{Tuple: +k => \{Tuple: u => \{Tuple: e => \{Tuple: di => r => Inr{(a, (s, (k, (u, (e, (%Ah.dir.of.same(m, es, ds, di, dir) : A.Arr(_, a, s, k, Gc.Tree.cell{t, d, zs}); r))))))}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{Inr: c => Inl{{\{Tuple: a2 => \{Tuple: u2 => q => (%Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a2, u2}, q) : {Nt.Exp.test.run(Nt.Test.arr{}, Some{_}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}; {==}); \{}}; \{}} : @e2: Hp.Ex(Nat, a3 => Hp.Ex(Bool, u3 => {w == Nt.Wd.ptr{t, d, a3, u3} : Nt.Wd})) -> {Te.run.none(w) == Some{False{}} : Maybe<&2, Bool>}}(Ah.pointer(t, d, zs, m, new, old, w, c))}; \{}}} : @h2: Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, zs}, m, w), Ah.Cell(t, d, zs, m, new, old, w)) -> An.Shape(ds, w, Gc.Tree.cell{t, d, zs})}(Ah.open(t, d, zs, m, new, old, w, h))
    case Gc.Tree.leaf{+v}:
      {\{Tuple: e3 => _ => Inl{(%e3 : {Nt.Exp.test.run(Nt.Test.arr{}, Some{_}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}; whole.no(v, whole))}; \{}} : @h3: Gc.Holds(Gc.Tree.leaf{v}, m, new, old, w) -> An.Shape(ds, w, Gc.Tree.leaf{v})}(Ah.leaf(v, m, new, old, w, h))
    case Gc.Tree.nil{}:
      K.ff(An.Shape(ds, w, z), whole)
    case Gc.Tree.con{_, _}:
      K.ff(An.Shape(ds, w, z), whole)

# LAW: Rt.node
# ------------

def Node.trees(z1: Gc.Tree, z2: Gc.Tree) -> Gc.Tree:
  Gc.Tree.con{z1, Gc.Tree.con{z2, Gc.Tree.nil{}}}

# the node of two words
def Node.tree(+v: Nt.Wd, +w: Nt.Wd, z1: Gc.Tree, z2: Gc.Tree) -> Gc.Tree:
  Gc.Tree.cell{Aj.Node(), Nt.Cell.is_data(Aj.Node(), [v, w]), Node.trees(z1, z2)}

def space.regs(+m: List<&2, Nt.Wd>, r: Gc.Regs, +g: Hp.Eng, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, h: K.Yes(Gn.Cell.test(r, g, t, ws))) -> Aj.Space(Hp.State.of(m, r, g), t, ws):
  match r:
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}:
      (hp, ([Nt.Wd.adr{lim}, from, to, Nt.Wd.adr{top}, Nt.Wd.adr{full}, Nt.Wd.adr{end}, next], ({==}, h)))

def space(x: Ss.Fix, fine: Ss.Fix.fine(x), h: Ss.Here, +live: Ss.Here.live(x, h), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +holds: Ss.Here.all(h, zs, ws), +shape: Hp.Cell.shape(t, ws), +room: Ss.Here.room(h, List.length(&2, Nt.Wd, ws))) -> Aj.Space(Ss.Here.state(h), t, ws):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      +t2 = Sh.cell.most(y, r, List.length(&2, Nt.Wd, ws), room)
      +t1 = Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live)
      {\{Inl: p => space.regs(m, r, g, t, ws, Gn.cell.test(y, layout, q, max, m, r, g, new, old, t1, t, ws, zs, p, shape, t2)); \{Inr: \{Tuple: _ => \{Tuple: _ => \{Tuple: ys => \{Tuple: _ => p => space.regs(m, r, g, t, ws, Gn.cell.test(y, layout, q, max, m, r, g, new, old, t1, t, ws, ys, p, shape, t2)); \{}}; \{}}; \{}}; \{}}; \{}}} : @h2: Ah.Holds.each(zs, m, new, old, ws) -> Aj.Space(Hp.State.of(m, r, g), t, ws)}(Ah.all.each(zs, m, new, old, ws, holds))

# the flat arrays of the heap
def Flats(+x: Ss.Fix, +h: Ss.Here, +ds: List<&2, A.Blk>) -> Data:
  Gc.And(Gc.Le(Ss.Fix.max(x), U32.to_nat(Gc.Pages.most())), Gc.And({Gc.State.max(Ss.Here.state(h)) == Ss.Fix.max(x) : Nat}, A.Flat.is(Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), ds, Ss.Fix.max(x))))

def flats(x: Ss.Fix, h: Ss.Here, +live: Ss.Here.live(x, h)) -> Hp.Ex(List<&2, A.Blk>, ds => Flats(x, h, ds)):
  match x h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old}:
      +t1 = Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live)
      {\{Tuple: _ => \{Tuple: _ => e => \{Tuple: ds2 => isf => (ds2, ((%{{==} : {max == Ss.Fix.max(Ss.Fix{y, q, max, st, ps}) : Nat}} : Gc.Le(_, U32.to_nat(Gc.Pages.most())); Sy.live.most(y, q, max, r, g, new, old, t1)), (e, isf))); \{}}; \{}}; \{}} : @live2: Hp.Live(y, q, max, r, g, new, old) -> @f2: Ah.Flats(m, max) -> Hp.Ex(List<&2, A.Blk>, ds3 => Flats(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, ds3))}(t1, Sh.live.flats(y, q, max, st, ps, m, r, g, new, old, live))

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
  (Sd.found(x), (most, (e, ((%Equal.sym(Nt.Wd, Nt.State.flat(Ss.Here.state(h)), Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), flat.eq(h)) : A.Flat.is(_, ds, Ss.Fix.max(x)); isf), few.most(Nat.mul(Ss.Fix.max(x), Nt.Page.words()))))))

def shape.here(h: Ss.Here, +z: Gc.Tree, +w: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +isf: A.Flat.is(Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), ds, max), +most: Gc.le.most(max), +whole: K.Yes(Is.whole(z)), +holds: Ss.Here.holds(h, z, w)) -> An.Shape(ds, w, z):
  match h:
    case Ss.Here{+m, _, _, +new, +old}:
      shape(z, m, new, old, w, ds, Ah.dir.in(m, ds, max, most, isf), whole, holds)

# a new cell in the state t, which is the heap k
def Made(+x: Ss.Fix, +h: Ss.Here, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +r: Nt.Res) -> Data:
  Ss.Gives(x, 2n, h, Node.tree(v, w, z1, z2), r)

def arr.holds(k: Ss.Here, +z: Gc.Tree, +ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +j: Nat, +u: Bool, +dir: Ah.Dir.of(Sf.Here.mem(k), ds), +h: A.Arr(ds, a, s, j, z)) -> Ss.Here.holds(k, z, Nt.Wd.arr{a, s, j, u}):
  match k:
    case Ss.Here{+m, _, _, +new, +old}:
      Ah.arr.in(z, m, new, old, ds, a, s, j, u, dir, h)

def after.two(h: Ss.Here, k: Ss.Here, a: Ss.Here.after(0n, h, k)) -> Ss.Here.after(2n, h, k):
  match h k a:
    case Ss.Here{_, +r, _, _, _} Ss.Here{_, _, _, _, _} Tuple{b, Tuple{c, Tuple{+d, Tuple{e, le}}}}:
      (b, (c, (d, (e, K.le.trans(d, Gc.Regs.hp(r), 2n+Gc.Regs.hp(r), le, L.le.up(2n, Gc.Regs.hp(r)))))))

def joins(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +ds: List<&2, A.Blk>, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +r: Nt.Res, +isf: A.Flat.is(Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), ds, Ss.Fix.max(x)), +most: Gc.Le(Ss.Fix.max(x), U32.to_nat(Gc.Pages.most())), +room: Ss.Here.room(h, 2n), +holds: Ss.Here.all(h, Node.trees(z1, z2), [v, w]),
  n: An.Nodes(ds, Ss.Fix.max(x), Ss.Here.state(h), r, v, w, Node.tree(v, w, z1, z2))) -> Made(x, h, v, w, z1, z2, r):
  match n:
    case Tuple{_, Inl{Tuple{+t, Tuple{mv, Tuple{to, noded0}}}}}:
      {\{Tuple: +k => (-t1 = Nt.State.cell(Ss.Here.state(k), Aj.Node(), [v, w]); \{Tuple: et => \{Tuple: live3 => \{Tuple: +after => _ => \{Tuple: +b => \{Tuple: +u => \{Tuple: c => er2 => {\{Tuple: +b2 => \{Tuple: +i => (-t2: Nt.Made = Nt.Made{b2, Ss.Here.state(i)}; \{Tuple: d => \{Tuple: live2 => \{Tuple: more2 => holds2 => (+e = {Equal.trans(Nt.Made, Nt.Made{b, u}, t1, t2, Equal.sym(Nt.Made, t1, Nt.Made{b, u}, (%et : {Nt.State.cell(_, Aj.Node(), [v, w]) == Nt.Made{b, u} : Nt.Made}; c)), d) : {Nt.Made{b, u} == t2 : Nt.Made}}; (b2, (i, (Equal.trans(Nt.Res, r, Nt.Res.ret{b, u}, Ss.ret.state(b2, i), er2, Equal.cong(Nt.Made, Nt.Res, q => Nt.Res.ret{{\{Nt.Made: w2 => _ => w2; \{Nt.Made.wrong: Nt.Wd.none{}; \{}}} : @m2: Nt.Made -> Nt.Wd}(q), {\{Nt.Made: _ => s => s; \{Nt.Made.wrong: Nt.State{Nil{}, Nil{}, 0n, 0n, Nil{}}; \{}}} : @m3: Nt.Made -> Nt.State}(q)}, Nt.Made{b, u}, t2, e)), (live2, (after.more(2n, h, k, i, after, more2), holds2)))))); \{}}; \{}}; \{}}); \{}}; \{}} : @m4: Sh.Made.here(x, k, Aj.Node(), [v, w], Node.trees(z1, z2)) -> Made(x, h, v, w, z1, z2, r)}(Sh.cell(x, fine, k, live3, Aj.Node(), [v, w], Node.trees(z1, z2), Sh.keep.all(0n, h, k, after, Node.trees(z1, z2), [v, w], holds), ({==}, ({==}, {==})), Sh.room.after(0n, h, k, after, 2n, room))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}); \{}} : @a2: Sf.After(x, h, t, ds) -> @n2: Aj.Noded(t, v, w, r) -> Made(x, h, v, w, z1, z2, r)}(Sf.goes(x, fine, h, live, t, ds, ds, isf, most, mv, to, Ad.after.refl(ds)), noded0)
    case Tuple{+j, Inr{Tuple{+a, Tuple{+t, Tuple{+xs, Tuple{er, Tuple{mv, Tuple{to, Tuple{more, arr}}}}}}}}}:
      {\{Tuple: +k2 => \{Tuple: et2 => \{Tuple: live4 => \{Tuple: after2 => dir => (Nt.Wd.arr{a, 0n, j, True{}}, (k2, ((%et2 : {r == Nt.Res.ret{Nt.Wd.arr{a, 0n, j, True{}}, _} : Nt.Res}; er), (live4, (after.two(h, k2, after2), arr.holds(k2, Node.tree(v, w, z1, z2), xs, a, 0n, j, True{}, dir, arr)))))); \{}}; \{}}; \{}}; \{}} : @f2: Sf.After(x, h, t, xs) -> Ss.Gives(x, 2n, h, Node.tree(v, w, z1, z2), r)}(Sf.goes(x, fine, h, live, t, ds, xs, isf, most, mv, to, more))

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

# LAW: Rt.node gives the node of two words, or it takes more steps
def node(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +v1: K.Yes(Is.whole(z1)), +v2: K.Yes(Is.whole(z2)), +one: Ss.Here.holds(h, z1, v), +two: Ss.Here.holds(h, z2, w), +n: Nat) ->
  Ends(x, 2n, h, Node.tree(v, w, z1, z2), n, Ss.Helper.run(x, n, Sl.Rt.node(), [v, w], h)):
  +t9 = Srt_kit.all.two(h, z1, z2, v, w, one, two)
  -t2 = default.mem(h)
  -t1 = Nt.Flat.ws(t2)
  -t7 = Maybe.default(&2, Nt.Wd, Nt.Wds.get(t1, 1n), Nt.Wd.num{0n})
  -t6 = Maybe.default(&2, Nt.Wd, Nt.Wds.get(t1, 5n), Nt.Wd.num{0n})
  -t5 = Maybe.default(&2, Nt.Wd, Nt.Wds.get(t1, 3n), Nt.Wd.num{0n})
  -t4 = Maybe.default(&2, Nt.Wd, Nt.Wds.get(t1, 2n), Nt.Wd.num{0n})
  -t3 = Maybe.default(&2, Nt.Wd, Nt.Wds.get(t1, 0n), Nt.Wd.num{0n})
  ends(x, 2n, h, Node.tree(v, w, z1, z2), n, Sl.Rt.node(), [v, w], {\{Tuple: +ds => g_c => (+g = {g_c : Sigma<&2, &2, {Cmp.is_le(Nat.cmp(Ss.Fix.max(x), 65536n)) == True{} : Bool}, _ => Sigma<&2, &2, {Gc.State.max(Ss.Here.state(h)) == Ss.Fix.max(x) : Nat}, _ => Sigma<&2, &2, A.Dir.in(ds, t1), _ => Sigma<&2, &2, Sigma<&2, &2, Either<&2, &2, Sigma<&2, &2, {t3 == Nt.Wd.num{0n} : Nt.Wd}, _ => {ds == [] : List<&2, A.Blk>}>, {t3 == Nt.Wd.num{A.Dir.end(ds)} : Nt.Wd}>, _ => Sigma<&2, &2, Either<&2, &2, Sigma<&2, &2, {t4 == Nt.Wd.num{0n} : Nt.Wd}, _ => {t5 == Nt.Wd.num{0n} : Nt.Wd}>, Sigma<&2, &2, Nat, b => Sigma<&2, &2, Nat, n => Sigma<&2, &2, A.Dir.has(ds, b, A.Gap{n}), _ => Sigma<&2, &2, {t4 == Nt.Wd.num{b} : Nt.Wd}, _ => {t5 == Nt.Wd.num{2n+Nat.add(n, b)} : Nt.Wd}>>>>>, _ => Sigma<&2, &2, Sigma<&2, &2, Nat, n => Sigma<&2, &2, {Maybe.default(&2, Nt.Wd, Nt.Wds.get(t1, 4n), Nt.Wd.num{0n}) == Nt.Wd.num{n} : Nt.Wd}, _ => {Te2.is_eq.of2(n) == True{} : Bool}>>, _ => Sigma<&2, &2, Sigma<&2, &2, Either<&2, &2, {t6 == Nt.Wd.num{0n} : Nt.Wd}, Sigma<&2, &2, Nat, c => Sigma<&2, &2, Nat, n => Sigma<&2, &2, List<&2, A.Ent>, vs => Sigma<&2, &2, A.Dir.has(ds, c, A.Log{n, vs}), _ => {t6 == Nt.Wd.num{c} : Nt.Wd}>>>>>, _ => Sigma<&2, &2, A.Dir.linked(ds, ds), _ => {Cmp.is_le(Nat.cmp(A.Dir.vers(ds), A.Dir.ents(ds))) == True{} : Bool}>>, _ => Sigma<&2, &2, Nat, n => Sigma<&2, &2, {Maybe.default(&2, Nt.Wd, Nt.Wds.get(t1, 6n), Nt.Wd.num{0n}) == Nt.Wd.num{n} : Nt.Wd}, _ => {Te2.is_eq.of2(n) == True{} : Bool}>>>>>>, _ => Sigma<&2, &2, Either<&2, &2, Sigma<&2, &2, {t7 == Nt.Wd.num{0n} : Nt.Wd}, _ => {Nt.Flat.pages(t2) == 1n : Nat}>, {t7 == Nt.Wd.num{Nat.mul(Nt.Flat.pages(t2), 8192n)} : Nt.Wd}>, _ => Sigma<&2, &2, {Cmp.is_le(Nat.cmp(A.Dir.end(ds), Nat.mul(Nt.Flat.pages(t2), 8192n))) == True{} : Bool}, _ => Sigma<&2, &2, {Cmp.is_le(Nat.cmp(1n, Nt.Flat.pages(t2))) == True{} : Bool}, _ => {Cmp.is_le(Nat.cmp(Nt.Flat.pages(t2), Ss.Fix.max(x))) == True{} : Bool}>>>>>>>}; +t8 = flats.most(x, h, ds, g); (+isf = flats.is(x, h, ds, g); joins(x, fine, h, live, ds, v, w, z1, z2, An.Node.run(3n+Few(x), v, w, Ss.Here.state(h), Ss.Fix.fs(x)), isf, t8, room, t9, nodes(x, Ss.Here.state(h), v, w, z1, z2, ds, env(x, h, ds, g), space(x, fine, h, live, Aj.Node(), [v, w], Node.trees(z1, z2), t9, ({==}, ({==}, {==})), room), shape.here(h, z1, v, ds, Ss.Fix.max(x), isf, t8, v1, one), shape.here(h, z2, w, ds, Ss.Fix.max(x), isf, t8, v2, two))))); \{}} : @f2: Hp.Ex(List<&2, A.Blk>, ds2 => Flats(x, h, ds2)) -> Made(x, h, v, w, z1, z2, Ss.Helper.run(x, Enough(x), Sl.Rt.node(), [v, w], h))}(flats(x, h, live)))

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

# enough steps for Rt.leaf
def Leaf.steps(+x: Ss.Fix) -> Nat:
  Nat.add(11n, Ss.Far(x))

def leaf.most(+m: Nat) -> Gc.Le(10n+m, Nat.add(10n, Nat.double(Nat.double(m)))):
  %Equal.sym(Nat, Nat.double(m), Nat.add(m, m), Q.twice(m)) : Gc.Le(10n+m, Nat.add(10n, Nat.double(_)))
  %Equal.sym(Nat, Nat.double(Nat.add(m, m)), Nat.add(Nat.add(m, m), Nat.add(m, m)), Q.twice(Nat.add(m, m))) : Gc.Le(10n+m, Nat.add(10n, _))
  L.le([m], Nil{}, L.P{L.C{10n}, L.V{0n}}, L.P{L.C{10n}, L.p.P7()}, {==})

def leaf.gives(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +r: Nt.Res, l: An.Leafs(Ss.Here.state(h), r, Gc.Tree.cell{Leaf(), d, One(z)})) -> Ss.Gives(x, Sl.Row.most(), h, z, r):
  (+t, (+v, (reads, (q, (sh, row))))) = l
  %Equal.sym(Gc.Tree, z, A.Row.tree(t, v), (%q : {Tree.one(Gc.Tree.cell{Leaf(), d, One(z)}) == Tree.one(_) : Gc.Tree}; {==})) : Ss.Gives(x, Sl.Row.most(), h, _, r)
  Sw.reads(x, fine, h, live, room, t, v, sh, row, r, reads)

def leaf.with(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Leaf(), d, One(z)}, Sf.Here.mem(h), w), f: Hp.Ex(List<&2, A.Blk>, ds => Flats(x, h, ds)), -G: @-r: Nt.Res -> Data, f1: @+r: Nt.Res -> An.Leafs(Ss.Here.state(h), r, Gc.Tree.cell{Leaf(), d, One(z)}) -> G(r)) -> G(Ss.Helper.run(x, Leaf.steps(x), Sl.Rt.leaf(), [w], h)):
  (+ds, g_c) = f
  +t9 = Ss.Here.state(h)
  -t3 = default.mem(h)
  +t2: Gc.Tree = Gc.Tree.cell{Leaf(), d, One(z)}
  -t1 = Nt.Flat.ws(t3)
  -t8 = Maybe.default(&2, Nt.Wd, Nt.Wds.get(t1, 1n), Nt.Wd.num{0n})
  -t7 = Maybe.default(&2, Nt.Wd, Nt.Wds.get(t1, 5n), Nt.Wd.num{0n})
  -t6 = Maybe.default(&2, Nt.Wd, Nt.Wds.get(t1, 3n), Nt.Wd.num{0n})
  -t5 = Maybe.default(&2, Nt.Wd, Nt.Wds.get(t1, 2n), Nt.Wd.num{0n})
  -t4 = Maybe.default(&2, Nt.Wd, Nt.Wds.get(t1, 0n), Nt.Wd.num{0n})
  +g = {g_c : Sigma<&2, &2, {Cmp.is_le(Nat.cmp(Ss.Fix.max(x), 65536n)) == True{} : Bool}, _ => Sigma<&2, &2, {Gc.State.max(t9) == Ss.Fix.max(x) : Nat}, _ => Sigma<&2, &2, A.Dir.in(ds, t1), _ => Sigma<&2, &2, Sigma<&2, &2, Either<&2, &2, Sigma<&2, &2, {t4 == Nt.Wd.num{0n} : Nt.Wd}, _ => {ds == [] : List<&2, A.Blk>}>, {t4 == Nt.Wd.num{A.Dir.end(ds)} : Nt.Wd}>, _ => Sigma<&2, &2, Either<&2, &2, Sigma<&2, &2, {t5 == Nt.Wd.num{0n} : Nt.Wd}, _ => {t6 == Nt.Wd.num{0n} : Nt.Wd}>, Sigma<&2, &2, Nat, b => Sigma<&2, &2, Nat, n => Sigma<&2, &2, A.Dir.has(ds, b, A.Gap{n}), _ => Sigma<&2, &2, {t5 == Nt.Wd.num{b} : Nt.Wd}, _ => {t6 == Nt.Wd.num{2n+Nat.add(n, b)} : Nt.Wd}>>>>>, _ => Sigma<&2, &2, Sigma<&2, &2, Nat, n => Sigma<&2, &2, {Maybe.default(&2, Nt.Wd, Nt.Wds.get(t1, 4n), Nt.Wd.num{0n}) == Nt.Wd.num{n} : Nt.Wd}, _ => {Te2.is_eq.of2(n) == True{} : Bool}>>, _ => Sigma<&2, &2, Sigma<&2, &2, Either<&2, &2, {t7 == Nt.Wd.num{0n} : Nt.Wd}, Sigma<&2, &2, Nat, c => Sigma<&2, &2, Nat, n => Sigma<&2, &2, List<&2, A.Ent>, vs => Sigma<&2, &2, A.Dir.has(ds, c, A.Log{n, vs}), _ => {t7 == Nt.Wd.num{c} : Nt.Wd}>>>>>, _ => Sigma<&2, &2, A.Dir.linked(ds, ds), _ => {Cmp.is_le(Nat.cmp(A.Dir.vers(ds), A.Dir.ents(ds))) == True{} : Bool}>>, _ => Sigma<&2, &2, Nat, n => Sigma<&2, &2, {Maybe.default(&2, Nt.Wd, Nt.Wds.get(t1, 6n), Nt.Wd.num{0n}) == Nt.Wd.num{n} : Nt.Wd}, _ => {Te2.is_eq.of2(n) == True{} : Bool}>>>>>>, _ => Sigma<&2, &2, Either<&2, &2, Sigma<&2, &2, {t8 == Nt.Wd.num{0n} : Nt.Wd}, _ => {Nt.Flat.pages(t3) == 1n : Nat}>, {t8 == Nt.Wd.num{Nat.mul(Nt.Flat.pages(t3), 8192n)} : Nt.Wd}>, _ => Sigma<&2, &2, {Cmp.is_le(Nat.cmp(A.Dir.end(ds), Nat.mul(Nt.Flat.pages(t3), 8192n))) == True{} : Bool}, _ => Sigma<&2, &2, {Cmp.is_le(Nat.cmp(1n, Nt.Flat.pages(t3))) == True{} : Bool}, _ => {Cmp.is_le(Nat.cmp(Nt.Flat.pages(t3), Ss.Fix.max(x))) == True{} : Bool}>>>>>>>}
  {\{Tuple: es => \{Tuple: +a => \{Tuple: +s => \{Tuple: +k => \{Tuple: +u => \{Tuple: e => \{Tuple: di => r2 => (+q = {(%Ah.dir.of.same(Sf.Here.mem(h), es, ds, di, Ah.dir.in(Sf.Here.mem(h), ds, Ss.Fix.max(x), flats.most(x, h, ds, g), flats.is(x, h, ds, g))) : A.Arr(_, a, s, k, t2); r2) : A.Arr(ds, a, s, k, t2)}; %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a, s, k, u}, e) : G(Ss.Helper.run(x, Leaf.steps(x), Sl.Rt.leaf(), [_], h)); %Equal.sym(Nat, k, 0n, By.nat(k, k2 => @+h2: A.Arr(ds, a, s, k2, t2) -> {k2 == 0n : Nat}, +h2 => {==}, +p => h2 => K.zero.succ({1n+p == 0n : Nat}, 0n, K.succ.inj(0n, 1n, (%Ah.arr.kind(ds, a, s, 1n+p, Leaf(), d, One(z), h2) : {Sy.Cell.count(Leaf()) == Sy.Cell.count(_) : Nat}; {==}))))(q)) : G(Ss.Helper.run(x, Leaf.steps(x), Sl.Rt.leaf(), [Nt.Wd.arr{a, s, _, u}], h)); f1(An.Leaf.run(Leaf.steps(x), Nt.Wd.arr{a, s, 0n, u}, t9, Ss.Fix.fs(x)), An.leaf.run(Nat.add(10n, Ss.Far(x)), a, s, u, t2, ds, Ss.Fix.max(x), t9, Ss.Fix.fs(x), Sd.leaf.found(x), flats.most(x, h, ds, g), (%Equal.sym(Nt.Wd, Nt.State.flat(t9), Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), flat.eq(h)) : A.Flat.is(_, ds, Ss.Fix.max(x)); flats.is(x, h, ds, g)), Sw.roomy(x, fine, h, live, room), leaf.most(Nat.mul(Ss.Fix.max(x), Nt.Page.words())), (%By.nat(k, k2 => @+h2: A.Arr(ds, a, s, k2, t2) -> {k2 == 0n : Nat}, +h2 => {==}, +p => h2 => K.zero.succ({1n+p == 0n : Nat}, 0n, K.succ.inj(0n, 1n, (%Ah.arr.kind(ds, a, s, 1n+p, Leaf(), d, One(z), h2) : {Sy.Cell.count(Leaf()) == Sy.Cell.count(_) : Nat}; {==}))))(q) : A.Arr(ds, a, s, _, t2); q)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @i2: Ah.Flat(t2, Sf.Here.mem(h), w) -> G(Ss.Helper.run(x, Leaf.steps(x), Sl.Rt.leaf(), [w], h))}(i)

# the run r of n steps of Rt.leaf, where Leaf.steps give the tree z
def Taken(+x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Leaf.steps(x), n, r), Ss.Gives(x, Sl.Row.most(), h, z, r))

# LAW: Rt.leaf gives the word of a flat array that is a leaf, or it takes more steps
def leaf(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Leaf(), d, One(z)}, Sf.Here.mem(h), w), +n: Nat) -> Taken(x, h, z, n, Ss.Helper.run(x, n, Sl.Rt.leaf(), [w], h)):
  -t1 = Ss.Helper.run(x, n, Sl.Rt.leaf(), [w], h)
  {\{Tuple: +w2 => \{Tuple: +k => \{Tuple: e => \{Tuple: live2 => \{Tuple: after => holds => {\{Inl: e2 => Inr{(w2, (k, (e2, (live2, (after, holds)))))}; \{Inr: m => Inl{m}; \{}}} : @l2: Gt.Later(n, Leaf.steps(x), t1, Ss.ret.state(w2, k)) -> Taken(x, h, z, n, t1)}(Gt.later(n, Leaf.steps(x), Nt.Fn.rt{Sl.Rt.leaf()}, [w], Ss.Here.state(h), Ss.Fix.fs(x), w2, Ss.Here.state(k), e)); \{}}; \{}}; \{}}; \{}}; \{}} : @g2: Ss.Gives(x, Sl.Row.most(), h, z, Ss.Helper.run(x, Leaf.steps(x), Sl.Rt.leaf(), [w], h)) -> Taken(x, h, z, n, t1)}(leaf.with(x, fine, h, live, room, d, z, w, i, flats(x, h, live), r => Ss.Gives(x, Sl.Row.most(), h, z, r), r => l => leaf.gives(x, fine, h, live, room, d, z, r, l)))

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

def Here.hp(h: Ss.Here) -> Nat:
  match h:
    case Ss.Here{_, r, _, _, _}:
      Gc.Regs.hp(r)

# the 16 words past the room for a row are those of h in the memory after r
def Stays(+h: Ss.Here, +r: Nt.Res) -> Data:
  {Hp.Mem.words(16n, Res.mem(r), Nat.add(8n, Here.hp(h))) == Hp.Mem.words(16n, Sf.Here.mem(h), Nat.add(8n, Here.hp(h))) : List<&2, Nt.Wd>}

def stays.reads(+h: Ss.Here, t: A.Sh, +v: List<&2, Nt.Wd>, sh: A.Sh.fine(t), row: A.Row.is(A.Sh.r(t), v), +o: Nt.Res, r: Ace.Reads(t, v, Ss.Here.state(h), o)) -> Stays(h, o):
  match t row r:
    case A.Sh{_, _, False{}} _ e:
      %Equal.sym(Nt.Res, o, Nt.Res.ret{A.Row.head(v), Ss.Here.state(h)}, e) : Stays(h, _)
      {\{Ss.Here: _ => \{Gc.Regs: _ => _ => _ => _ => _ => _ => _ => _ => \{Hp.Eng: _ => _ => _ => _ => _ => {==}; \{}}; \{}}; \{}} : @h3: Ss.Here -> Stays(h3, Nt.Res.ret{A.Row.head(v), Ss.Here.state(h3)})}(h)
    case A.Sh{+k, +n, True{}} Tuple{+len, _} Tuple{+w, Tuple{+u, Tuple{c, er}}}:
      +t1: Nt.Cell = Nt.Cell.ctor{k, n}
      +hi = K.p2.snd(Gc.Le(1n, n), Gc.Le(n, Sl.Row.most()), Sw.row.shape(k, n, sh))
      %Equal.sym(Nt.Res, o, Nt.Res.ret{w, u}, er) : Stays(h, _)
      +a = Nat.add(8n, Here.hp(h))
      %Equal.sym(List<&2, Nt.Wd>, State.mem(u), Nt.Mem.put(v, Sf.Here.mem(h), Here.hp(h)), {\{Ss.Here: +m => \{Gc.Regs: +hp => +lim => +from => +to => +top => +full => +end => +next => \{Hp.Eng: +pages => +max => +oks => _ => _ => e3 => (+n2 = List.length(&2, Nt.Wd, v); By.bool(Nat.is_lt(Nt.Flat.at(), hp) && Nat.is_le(Nat.add(n2, hp), Te2.mul.of2(pages)) && Nt.Cell.fits(t1, n2, v), ok => @e2: {Nt.State.cell.if(ok, t1, v, hp, m, [Nt.Wd.adr{lim}, from, to, Nt.Wd.adr{top}, Nt.Wd.adr{full}, Nt.Wd.adr{end}, next], pages, max, oks) == Nt.Made{w, u} : Nt.Made} -> {State.mem(u) == Nt.Mem.put(v, m, hp) : List<&2, Nt.Wd>}, e2 => Equal.sym(List<&2, Nt.Wd>, Nt.Mem.put(v, m, hp), State.mem(u), Equal.cong(Nt.Made, List<&2, Nt.Wd>, y => {\{Nt.Made: _ => s => State.mem(s); \{Nt.Made.wrong: Nil{}; \{}}} : @m2: Nt.Made -> List<&2, Nt.Wd>}(y), Nt.State.cell.if(True{}, t1, v, hp, m, [Nt.Wd.adr{lim}, from, to, Nt.Wd.adr{top}, Nt.Wd.adr{full}, Nt.Wd.adr{end}, next], pages, max, oks), Nt.Made{w, u}, e2)), e2 => K.ff({State.mem(u) == Nt.Mem.put(v, m, hp) : List<&2, Nt.Wd>}, Equal.cong(Nt.Made, Bool, y => {\{Nt.Made: _ => _ => True{}; \{Nt.Made.wrong: False{}; \{}}} : @m3: Nt.Made -> Bool}(y), Nt.State.cell.if(False{}, t1, v, hp, m, [Nt.Wd.adr{lim}, from, to, Nt.Wd.adr{top}, Nt.Wd.adr{full}, Nt.Wd.adr{end}, next], pages, max, oks), Nt.Made{w, u}, e2)))(e3)); \{}}; \{}}; \{}} : @h2: Ss.Here -> @e3: {Nt.State.cell(Ss.Here.state(h2), t1, v) == Nt.Made{w, u} : Nt.Made} -> {State.mem(u) == Nt.Mem.put(v, Sf.Here.mem(h2), Here.hp(h2)) : List<&2, Nt.Wd>}}(h, c)) : {Hp.Mem.words(16n, _, a) == Hp.Mem.words(16n, Sf.Here.mem(h), a) : List<&2, Nt.Wd>}
      M.put.high(v, 16n, Sf.Here.mem(h), Here.hp(h), a, L.le.right(List.length(&2, Nt.Wd, v), Sl.Row.most(), Here.hp(h), (%Equal.sym(Nat, List.length(&2, Nt.Wd, v), n, len) : Gc.Le(_, Sl.Row.most()); hi)))

def stays.leaf(+h: Ss.Here, +r: Nt.Res, -z: Gc.Tree, l: An.Leafs(Ss.Here.state(h), r, z)) -> Stays(h, r):
  (+t, (+v, (reads, (q, (sh, row))))) = l
  stays.reads(h, t, v, sh, row, r, reads)

# Taken, and the words past the room for a row stay
def Clear(+x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +r: Nt.Res) -> Data:
  Gc.And(Ss.Gives(x, Sl.Row.most(), h, z, r), Stays(h, r))

def clear.of(+x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +ws: List<&2, Nt.Wd>, c: Clear(x, h, z, Ss.Helper.run(x, Leaf.steps(x), Sl.Rt.leaf(), ws, h))) -> Gc.Alt(Ss.Ends.more(Leaf.steps(x), n, Ss.Helper.run(x, n, Sl.Rt.leaf(), ws, h)), Clear(x, h, z, Ss.Helper.run(x, n, Sl.Rt.leaf(), ws, h))):
  (g, stays) = c
  (+w, (+k, (+e, (live, (after, holds))))) = g
  -t1 = Ss.Helper.run(x, n, Sl.Rt.leaf(), ws, h)
  {\{Inl: +e2 => Inr{((w, (k, (e2, (live, (after, holds))))), (%Equal.sym(Nt.Res, t1, Ss.ret.state(w, k), e2) : Stays(h, _); (%e : Stays(h, _); stays)))}; \{Inr: m => Inl{m}; \{}}} : @l2: Gt.Later(n, Leaf.steps(x), t1, Ss.ret.state(w, k)) -> Gc.Alt(Ss.Ends.more(Leaf.steps(x), n, t1), Clear(x, h, z, t1))}(Gt.later(n, Leaf.steps(x), Nt.Fn.rt{Sl.Rt.leaf()}, ws, Ss.Here.state(h), Ss.Fix.fs(x), w, Ss.Here.state(k), e))

# LAW: Rt.leaf writes at most the room for a row
def leaf.clear(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Leaf(), d, One(z)}, Sf.Here.mem(h), w), +n: Nat) -> Gc.Alt(Ss.Ends.more(Leaf.steps(x), n, Ss.Helper.run(x, n, Sl.Rt.leaf(), [w], h)), Clear(x, h, z, Ss.Helper.run(x, n, Sl.Rt.leaf(), [w], h))):
  clear.of(x, h, z, n, [w], leaf.with(x, fine, h, live, room, d, z, w, i, flats(x, h, live), r => Clear(x, h, z, r), +r => +l => (leaf.gives(x, fine, h, live, room, d, z, r, l), stays.leaf(h, r, Gc.Tree.cell{Leaf(), d, One(z)}, l))))
