# roles: the cell of a call
# =========================
#
# The values of a call are the words after the address a, and the cell of the call takes these words where they are: only
# its first word is new.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/rt_fields.bend as Rf
import ./block_items.bend as I
import ./read_state.bend as St

# as many trees as words
def count(xs: Gc.Tree, ws: List<&2, Nt.Wd>, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), h: Ah.Holds.all(xs, m, new, old, ws)) -> {Gc.Tree.count(xs) == M.len(ws) : Nat}:
  match xs ws h:
    case Gc.Tree.nil{} Nil{} _: {==}
    case Gc.Tree.nil{} Con{+w, +more} e: Empty.absurd({Gc.Tree.count(Gc.Tree.nil{}) == M.len(Con{w, more}) : Nat}, e)
    case Gc.Tree.con{+x, +rest} Nil{} e: Empty.absurd({Gc.Tree.count(Gc.Tree.con{x, rest}) == M.len(Nil{}) : Nat}, e)
    case Gc.Tree.con{+x, +rest} Con{+w, +more} Tuple{_, d}: Equal.cong(Nat, Nat, n => 1n+n, Gc.Tree.count(rest), M.len(more), count(rest, more, m, new, old, d))
    case Gc.Tree.leaf{+v} +ws0 e: Empty.absurd({Gc.Tree.count(Gc.Tree.leaf{v}) == M.len(ws0) : Nat}, e)
    case Gc.Tree.cell{+t, +d, +ys} +ws0 e: Empty.absurd({Gc.Tree.count(Gc.Tree.cell{t, d, ys}) == M.len(ws0) : Nat}, e)

def words.len(n: Nat, +m: I.Mem(), +a: Nat) -> {M.len(Hp.Mem.words(n, m, a)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+(+p): Equal.cong(Nat, Nat, x => 1n+x, M.len(Hp.Mem.words(p, m, 1n+a)), p, words.len(p, m, 1n+a))

def Head(+e: Nat, +k: Nt.Fn) -> Nt.Wd:
  Nt.Wd.hdr{2n+e, k}

def Put(+m: I.Mem(), +a: Nat, +e: Nat, +k: Nt.Fn) -> I.Mem():
  Nt.Wds.set(m, a, Head(e, k))

# the 1 + e values as they lie after the write of the first word
def rest(+m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +a: Nat, +e: Nat, +k: Nt.Fn, +zs: Gc.Tree, +keeps: Ah.Keeps(m, new, old, Put(m, a, e, k), new, old), +hall: Ah.Holds.all(zs, m, new, old, Hp.Mem.words(1n+e, m, 1n+a))) -> Ah.Holds.list(zs, Put(m, a, e, k), new, old, 1n+a):
  +n = Put(m, a, e, k)
  +ew = {St.words.off([Head(e, k)], a, m, 1n+e, 1n+a, Inl{K.le.refl(1n+a)}) : {Hp.Mem.words(1n+e, n, 1n+a) == Hp.Mem.words(1n+e, m, 1n+a) : I.Mem()}}
  +h = {(%Equal.sym(I.Mem(), Hp.Mem.words(1n+e, n, 1n+a), Hp.Mem.words(1n+e, m, 1n+a), ew) : Ah.Holds.all(zs, n, new, old, _); Ah.keep.all(zs, m, new, old, n, new, old, keeps, Hp.Mem.words(1n+e, m, 1n+a), hall)) : Ah.Holds.all(zs, n, new, old, Hp.Mem.words(1n+e, n, 1n+a))}
  +ec = Equal.trans(Nat, Gc.Tree.count(zs), M.len(Hp.Mem.words(1n+e, n, 1n+a)), 1n+e, count(zs, Hp.Mem.words(1n+e, n, 1n+a), n, new, old, h), words.len(1n+e, n, 1n+a))
  Ah.holds.words(zs, n, new, old, 1n+a, (%Equal.sym(Nat, Gc.Tree.count(zs), 1n+e, ec) : Ah.Holds.all(zs, n, new, old, Hp.Mem.words(_, n, 1n+a)); h))

def Made(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +a: Nat, +e: Nat, +k: Nt.Fn, +x: Gc.Tree) -> Data:
  Hp.Ex(St.Spots(), n2 => Hp.Ex(St.Spots(), o2 => Gc.And(Hp.Live(y, q, max, Hp.Regs.at(r, 2n+Nat.add(e, a)), g, n2, o2), Gc.And(Ah.Keeps(m, new, old, Put(m, a, e, k), n2, o2),
    Ah.Holds(x, Put(m, a, e, k), n2, o2, Nt.Wd.ptr{Nt.Cell.fun{}, False{}, a, False{}})))))

def Tree(+e: Nat, +k: Nt.Fn, +zs: Gc.Tree) -> Gc.Tree:
  Gc.Tree.cell{Nt.Cell.fun{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Head(e, k)}, zs}}

def put.keeps(+m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +a: Nat, +w: Nt.Wd, h: Gc.And(Gc.Le(4n, a), Gc.And(Hp.Spots.apart(new, a, 1n), Hp.Spots.apart(old, a, 1n)))) -> Ah.Keeps(m, new, old, Nt.Wds.set(m, a, w), new, old):
  (lo, (f1, f2)) = h
  Ah.put(m, new, old, [w], a, lo, f1, f2)

def made.keeps(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +a: Nat, +w: Nt.Wd, +live: Hp.Live(y, q, max, r, g, new, old), +past: Gc.Le(Gc.Regs.hp(r), a), +top: Gc.Le(1n+a, Hp.Regs.most(y, r))) -> Ah.Keeps(m, new, old, Nt.Wds.set(m, a, w), new, old):
  put.keeps(m, new, old, a, w, Hp.apart.hp(y, fine, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live), a, 1n, past, Inl{top}))

def made.at(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +ra: Gc.Regs, +g: Hp.Eng, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +a: Nat, +ha: {Gc.Regs.hp(ra) == a : Nat}, +e: Nat, +k: Nt.Fn, +zs: Gc.Tree, +live: Hp.Live(y, q, max, ra, g, new, old), +top: Gc.Le(2n+Nat.add(e, a), Hp.Regs.most(y, ra)),
  +keeps: Ah.Keeps(m, new, old, Put(m, a, e, k), new, old), +hl: Ah.Holds.list(zs, Put(m, a, e, k), new, old, 1n+a), +ec: {Gc.Tree.count(zs) == 1n+e : Nat}) -> Made(y, q, max, ra, g, m, new, old, a, e, k, Tree(e, k, zs)):
  +n = Put(m, a, e, k)
  +xs = {Gc.Tree.con{Gc.Tree.leaf{Head(e, k)}, zs} : Gc.Tree}
  +small = Hp.Regs.is_small(y, ra)
  +sp = {Gc.Spot{a, 2n+e} : Gc.Spot}
  +hd = {M.get.same(m, a, Head(e, k)) : {Nt.Mem.get(n, a) == Head(e, k) : Nt.Wd}}
  +ls = {((%Equal.sym(Nt.Wd, Nt.Mem.get(n, a), Head(e, k), hd) : Ah.Holds(Gc.Tree.leaf{Head(e, k)}, n, new, old, _); Inl{({==}, {==})}), hl) : Ah.Holds.list(xs, n, new, old, a)}
  +en = {Equal.cong(Nat, Nat, z => 1n+z, Gc.Tree.count(zs), 1n+e, ec) : {Gc.Tree.count(xs) == 2n+e : Nat}}
  +l2 = {(%ha : Hp.Live(y, q, max, Hp.Regs.at(ra, 2n+Nat.add(e, _)), g, Hp.New.add(small, Gc.Spot{_, 2n+e}, new), Hp.Old.add(small, Gc.Spot{_, 2n+e}, old));
    Hp.up.cell(y, fine, q, max, ra, g, new, old, live, 2n+e, K.le.of_zero(1n+e), 2n+Nat.add(e, Gc.Regs.hp(ra)), K.le.refl(2n+Nat.add(e, Gc.Regs.hp(ra))), (%Equal.sym(Nat, Gc.Regs.hp(ra), a, ha) : Gc.Le(2n+Nat.add(e, _), Hp.Regs.most(y, ra)); top)))
    : Hp.Live(y, q, max, Hp.Regs.at(ra, 2n+Nat.add(e, a)), g, Hp.New.add(small, sp, new), Hp.Old.add(small, sp, old))}
  +hold = {(%ha : Ah.Holds(Tree(e, k, zs), n, Hp.New.add(small, Gc.Spot{_, 2n+e}, new), Hp.Old.add(small, Gc.Spot{_, 2n+e}, old), Nt.Wd.ptr{Nt.Cell.fun{}, False{}, _, False{}});
    %en : Ah.Holds(Tree(e, k, zs), n, Hp.New.add(small, Gc.Spot{Gc.Regs.hp(ra), _}, new), Hp.Old.add(small, Gc.Spot{Gc.Regs.hp(ra), _}, old), Nt.Wd.ptr{Nt.Cell.fun{}, False{}, Gc.Regs.hp(ra), False{}});
    Ah.up.holds(y, fine, q, max, n, ra, g, new, old, live, Nt.Cell.fun{}, False{}, False{}, xs, (%Equal.sym(Nat, Gc.Regs.hp(ra), a, ha) : Ah.Holds.list(xs, n, new, old, _); ls),
      (%Equal.sym(Nat, Gc.Regs.hp(ra), a, ha) : {Nt.Op.size.of(Nt.Cell.fun{}, Nt.Mem.get(n, _)) == Some{Nt.Wd.num{Gc.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}; %Equal.sym(Nt.Wd, Nt.Mem.get(n, a), Head(e, k), hd) : {Nt.Op.size.of(Nt.Cell.fun{}, _) == Some{Nt.Wd.num{Gc.Tree.count(xs)}} : Maybe<&2, Nt.Wd>};
        %Equal.sym(Nat, Gc.Tree.count(xs), 2n+e, en) : {Nt.Op.size.of(Nt.Cell.fun{}, Head(e, k)) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}; {==}),
      K.le.of_zero(Gc.Tree.count(zs)))) : Ah.Holds(Tree(e, k, zs), n, Hp.New.add(small, sp, new), Hp.Old.add(small, sp, old), Nt.Wd.ptr{Nt.Cell.fun{}, False{}, a, False{}})}
  (Hp.New.add(small, sp, new), (Hp.Old.add(small, sp, old), (l2, (Ah.keeps.trans(m, new, old, n, new, old, n, Hp.New.add(small, sp, new), Hp.Old.add(small, sp, old), keeps, Rf.add.keeps(small, sp, new, old, n)), hold))))

def tree.of(+n: Nat, +vs: Fl.Val, +e: Nat, +k: Nt.Fn, h: {n == 1n+e : Nat}) -> {Tree(e, k, Re.Val.tree(vs, True{})) == Re.Held.tree(n, Nt.Wd.fun{k}, Nt.Cell.fun{}, k, Re.Val.tree(vs, True{})) : Gc.Tree}:
  %Equal.sym(Nat, n, 1n+e, h) : {Tree(e, k, Re.Val.tree(vs, True{})) == Re.Held.tree(_, Nt.Wd.fun{k}, Nt.Cell.fun{}, k, Re.Val.tree(vs, True{})) : Gc.Tree}
  {==}

# FACT: the function k with the values vs, in the 2 + e words from a on
def made(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +a: Nat, +e: Nat, +k: Nt.Fn, +vs: Fl.Val, +live: Hp.Live(y, q, max, r, g, new, old), +past: Gc.Le(Gc.Regs.hp(r), a), +top: Gc.Le(2n+Nat.add(e, a), Hp.Regs.most(y, r)),
  +ln: {Fl.Val.length(vs) == 1n+e : Nat}, +hall: Ah.Holds.all(Re.Val.tree(vs, True{}), m, new, old, Hp.Mem.words(1n+e, m, 1n+a))) -> Made(y, q, max, r, g, m, new, old, a, e, k, Re.Tree.of(Fl.Val.fun{k, vs})):
  +ra = Hp.Regs.at(r, a)
  +zs = Re.Val.tree(vs, True{})
  +t1 = {K.le.trans(1n+a, 2n+Nat.add(e, a), Hp.Regs.most(y, r), L.le.up(1n+e, a), top) : Gc.Le(1n+a, Hp.Regs.most(y, r))}
  +keeps = made.keeps(y, fine, q, max, r, g, m, new, old, a, Head(e, k), live, past, t1)
  +ec = Equal.trans(Nat, Gc.Tree.count(zs), M.len(Hp.Mem.words(1n+e, m, 1n+a)), 1n+e, count(zs, Hp.Mem.words(1n+e, m, 1n+a), m, new, old, hall), words.len(1n+e, m, 1n+a))
  %tree.of(Fl.Val.length(vs), vs, e, k, ln) : Made(y, q, max, r, g, m, new, old, a, e, k, _)
  (%St.at.at(r, a, 2n+Nat.add(e, a)) : Hp.Ex(St.Spots(), n2 => Hp.Ex(St.Spots(), o2 => Gc.And(Hp.Live(y, q, max, _, g, n2, o2), Gc.And(Ah.Keeps(m, new, old, Put(m, a, e, k), n2, o2), Ah.Holds(Tree(e, k, zs), Put(m, a, e, k), n2, o2, Nt.Wd.ptr{Nt.Cell.fun{}, False{}, a, False{}})))));
    made.at(y, fine, q, max, ra, g, m, new, old, a, St.at.hp(r, a), e, k, zs, Hp.up(y, fine, q, max, r, g, new, old, live, a, past, K.le.trans(a, 1n+a, Hp.Regs.most(y, r), L.le.up(1n, a), t1)),
      (%Equal.sym(Nat, Hp.Regs.most(y, ra), Hp.Regs.most(y, r), St.at.most(r, y, a)) : Gc.Le(2n+Nat.add(e, a), _); top), keeps, rest(m, new, old, a, e, k, zs, keeps, hall), ec))
