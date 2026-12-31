# collector: the step of a scan that moves a cell
# ===============================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./gc_held.bend as Hd
import ./gc_sim.bend as Sm
import ./gc_words.bend as W
import ./gc_marks.bend as Mk
import ./gc_list.bend as Li
import ./gc_copy.bend as Cp
import ./gc_move.bend as Mv
import ./gc_soon.bend as So
import ./gc_inv.bend as In

# The two memories
# ----------------
#
# The k words of the cell at a go to top, in both memories; m has a mark at a then.

# n words from b on, between at and top, stay as they are
def stay(+n: Nat, +b: Nat, +m: List<&2, Nt.Wd>, +a: Nat, +k: Nat, +top: Nat, +lt: Sp.Le(1n+a, b), +le: Sp.Le(Nat.add(n, b), top)) -> {Hp.Mem.words(n, Mv.Mem.moved(k, m, a, top), b) == Hp.Mem.words(n, m, b) : List<&2, Nt.Wd>}:
  Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(n, Mv.Mem.moved(k, m, a, top), b), Hp.Mem.words(n, Cp.Copied(k, m, a, top), b), Hp.Mem.words(n, m, b),
    M.words.high(n, Cp.Copied(k, m, a, top), a, Nt.Wd.fwd{top}, b, lt), M.put.low(Hp.Mem.words(k, m, a), n, m, top, b, le))

# the new cell has the words of the old one
def there(+m: List<&2, Nt.Wd>, +a: Nat, +k: Nat, +top: Nat, +lt: Sp.Le(1n+a, top)) -> {Hp.Mem.words(k, Mv.Mem.moved(k, m, a, top), top) == Hp.Mem.words(k, m, a) : List<&2, Nt.Wd>}:
  Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(k, Mv.Mem.moved(k, m, a, top), top), Hp.Mem.words(k, Cp.Copied(k, m, a, top), top), Hp.Mem.words(k, m, a),
    M.words.high(k, Cp.Copied(k, m, a, top), a, Nt.Wd.fwd{top}, top, lt), Li.words.put(k, m, a, m, top))

# what stays in its place holds the same in both memories
def same.sym(ps: List<&2, Sp.Spot>, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, h: Hp.Spots.same(ps, m, n)) -> Hp.Spots.same(ps, n, m):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, +k}, rest} Tuple{e, t}:
      (Equal.sym(List<&2, Nt.Wd>, Hp.Mem.words(k, n, a), Hp.Mem.words(k, m, a), e), same.sym(rest, m, n, t))

def keeps.back(+old: List<&2, Sp.Spot>, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, h: Hp.Keeps(m, Nil{}, old, n, Nil{}, old)) -> Hp.Keeps(n, Nil{}, old, m, Nil{}, old):
  (_, (o, (_, (_, b)))) = h
  (Unit{}, (same.sym(old, m, n, o), (Kp.more.refl(Nil{}), (Kp.more.refl(old), Equal.sym(List<&2, Nt.Wd>, Hp.Mem.words(2n, n, Rt.Bottom.frame()), Hp.Mem.words(2n, m, Rt.Bottom.frame()), b)))))

def words.up(+k: Nat, +m: List<&2, Nt.Wd>, +a: Nat, +top: Nat, +ens: Nat, up: Sp.Le(Nat.add(k, top), ens)) -> Sp.Le(Nat.add(List.length(&2, Nt.Wd, Hp.Mem.words(k, m, a)), top), ens):
  %Equal.sym(Nat, List.length(&2, Nt.Wd, Hp.Mem.words(k, m, a)), k, Li.len.words(k, m, a)) : Sp.Le(Nat.add(_, top), ens)
  up

def keeps.move(+lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, +old: List<&2, Sp.Spot>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +a: Nat, +k: Nat, +top: Nat, +fo: Sp.And(Sp.Le(hi, at), Sm.Spots.far(old, lo, hi, at, ens)), +up: Sp.Le(Nat.add(k, top), ens), +four: Sp.Le(4n, a), +from: Sp.Le(lo, a), +lt: Sp.Le(1n+a, hi), +le: Sp.Le(at, top), +ha: Sp.Le(hi, at),
  keeps: Hp.Keeps(h, Nil{}, old, m, Nil{}, old)) -> Hp.Keeps(Cp.Copied(k, h, a, top), Nil{}, old, Mv.Mem.moved(k, m, a, top), Nil{}, old):
  +h2 = Cp.Copied(k, h, a, top)
  +m1 = Cp.Copied(k, m, a, top)
  +f4 = K.le.trans(4n, a, top, four, K.le.trans(a, hi, top, K.le.trans(a, 1n+a, hi, K.le.succ(a, a, K.le.refl(a)), lt), K.le.trans(hi, at, top, ha, le)))
  Hp.keeps.trans(h2, Nil{}, old, h, Nil{}, old, Mv.Mem.moved(k, m, a, top), Nil{}, old, keeps.back(old, h, h2, In.keeps.past(lo, hi, at, ens, h, old, Hp.Mem.words(k, h, a), top, fo, f4, le, words.up(k, h, a, top, ens, up))),
    Hp.keeps.trans(h, Nil{}, old, m, Nil{}, old, Mv.Mem.moved(k, m, a, top), Nil{}, old, keeps,
      Hp.keeps.trans(m, Nil{}, old, m1, Nil{}, old, Mv.Mem.moved(k, m, a, top), Nil{}, old, In.keeps.past(lo, hi, at, ens, m, old, Hp.Mem.words(k, m, a), top, fo, f4, le, words.up(k, m, a, top, ens, up)),
        Hp.put(m1, Nil{}, old, [Nt.Wd.fwd{top}], a, four, Unit{}, Sm.far.mark(old, lo, hi, at, ens, L.snd(Sp.Le(hi, at), Sm.Spots.far(old, lo, hi, at, ens), fo), a, from, lt)))))

def kept.move(+lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, +old: List<&2, Sp.Spot>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +fl: Nt.Wd, +km: List<&2, Nt.Wd>, +a: Nat, +k: Nat, +top: Nat, +fo: Sp.And(Sp.Le(hi, at), Sm.Spots.far(old, lo, hi, at, ens)), +up: Sp.Le(Nat.add(k, top), ens), +four: Sp.Le(4n, a), +from: Sp.Le(lo, a), +lt: Sp.Le(1n+a, hi), +le: Sp.Le(at, top), +ha: Sp.Le(hi, at),
  s: In.Kept(h, old, m, fl, km)) -> In.Kept(Cp.Copied(k, h, a, top), old, Mv.Mem.moved(k, m, a, top), fl, km):
  (keeps, (f, same)) = s
  +m1 = Cp.Copied(k, m, a, top)
  +t2 = K.le.trans(2n, 4n, a, {==}, four)
  +f4 = K.le.trans(4n, a, top, four, K.le.trans(a, hi, top, K.le.trans(a, 1n+a, hi, K.le.succ(a, a, K.le.refl(a)), lt), K.le.trans(hi, at, top, ha, le)))
  (keeps.move(lo, hi, at, ens, old, h, m, a, k, top, fo, up, four, from, lt, le, ha, keeps),
    (Equal.trans(Nt.Wd, Nt.Mem.get(Mv.Mem.moved(k, m, a, top), Nt.Flat.at()), Nt.Mem.get(m1, Nt.Flat.at()), fl, M.get.low([Nt.Wd.fwd{top}], m1, a, Nt.Flat.at(), t2),
      Equal.trans(Nt.Wd, Nt.Mem.get(m1, Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), fl, M.get.low(Hp.Mem.words(k, m, a), m, top, Nt.Flat.at(), K.le.trans(2n, a, top, t2, K.le.trans(a, hi, top, K.le.trans(a, 1n+a, hi, K.le.succ(a, a, K.le.refl(a)), lt), K.le.trans(hi, at, top, ha, le)))), f)),
      In.same.on(old, km, m1, Mv.Mem.moved(k, m, a, top), In.same.on(old, km, m, m1, same, In.keeps.past(lo, hi, at, ens, m, old, Hp.Mem.words(k, m, a), top, fo, f4, le, words.up(k, m, a, top, ens, up))),
        Hp.put(m1, Nil{}, old, [Nt.Wd.fwd{top}], a, four, Unit{}, Sm.far.mark(old, lo, hi, at, ens, L.snd(Sp.Le(hi, at), Sm.Spots.far(old, lo, hi, at, ens), fo), a, from, lt)))))

# Parts of the invariant
# ----------------------

def cells.move(+new: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +m: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +ns: List<&2, Sp.Spot>, +base: Nat, +top: Nat, +a: Nat, +k: Nat, +fn: Sp.Spots.fit(new, lo, hi), +fit: Sp.Spots.fit(ns, base, top), +le: Sp.Le(hi, top),
  +has: Sp.Spots.has(new, a, k), +some: Sp.Le(1n, k), cells: Mk.Cells(new, m, h, ns)) -> Mk.Cells(new, Mv.Mem.moved(k, m, a, top), Cp.Copied(k, h, a, top), Con{Sp.Spot{top, k}, ns}):
  +ns2 = {Con{Sp.Spot{top, k}, ns} : List<&2, Sp.Spot>}
  +h2 = Cp.Copied(k, h, a, top)
  Mk.cells.mark(new, lo, hi, Cp.Copied(k, m, a, top), h2, ns2, base, Nat.add(k, top), a, k, top, fn, K.le.trans(hi, top, Nat.add(k, top), le, L.le.up(k, top)), (some, (K.le.refl(Nat.add(k, top)), fit)),
    Mk.cells.put(new, lo, hi, m, h, ns, Hp.Mem.words(k, m, a), top, Hp.Mem.words(k, h, a), base, top, ns2, fn, le, le, fit, Kp.more.con(Sp.Spot{top, k}, ns), cells), has, Inl{({==}, {==})},
    Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(k, h2, top), Hp.Mem.words(k, h, a), Hp.Mem.words(k, h2, a), Li.words.put(k, h, a, h, top),
      Equal.sym(List<&2, Nt.Wd>, Hp.Mem.words(k, h2, a), Hp.Mem.words(k, h, a), M.put.low(Hp.Mem.words(k, h, a), k, h, top, a, K.le.trans(Nat.add(k, a), hi, top, Wr.has.end(new, lo, hi, a, k, fn, has), le)))))

def moves.move(+j: Nat, +lo: Nat, +hi: Nat, +at: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +a: Nat, +k: Nat, +top: Nat, +lt: Sp.Le(1n+a, hi), +ha: Sp.Le(hi, at), +le: Sp.Le(Nat.add(j, at), top),
  +q: {Hd.Wd.is_fwd(Nt.Mem.get(m, a)) == False{} : Bool}, mv: Sm.Moves(j, lo, hi, m, h, at, m, at)) -> Sm.Moves(j, lo, hi, Mv.Mem.moved(k, m, a, top), Cp.Copied(k, h, a, top), at, Mv.Mem.moved(k, m, a, top), at):
  +m1 = Cp.Copied(k, m, a, top)
  +vs = Hp.Mem.words(k, m, a)
  +la = K.le.trans(1n+a, hi, at, lt, ha)
  +lb = K.le.trans(at, Nat.add(j, at), top, L.le.up(j, at), le)
  +lc = K.le.trans(hi, at, top, ha, lb)
  W.moves.words(j, lo, hi, Mv.Mem.moved(k, m, a, top), h, at, m, at, Cp.Copied(k, h, a, top), at, Mv.Mem.moved(k, m, a, top), at, M.put.low(Hp.Mem.words(k, h, a), j, h, top, at, le), stay(j, at, m, a, k, top, la, le),
    Mk.moves.set(j, lo, hi, m1, h, at, m, at, a, Nt.Wd.fwd{top}, (%Equal.sym(Nt.Wd, Nt.Mem.get(m1, a), Nt.Mem.get(m, a), M.get.low(vs, m, top, a, K.le.trans(1n+a, hi, top, lt, lc))) : {Hd.Wd.is_fwd(_) == False{} : Bool}; q : {Hd.Wd.is_fwd(Nt.Mem.get(m1, a)) == False{} : Bool}),
      Mk.moves.put(j, lo, hi, m, h, at, m, at, vs, top, lc, mv)))

# the words from i on, those that wait and then those of the cell
def soon.move(+q: Sp.Tree, +es: List<&2, Bool>, +ks: Sp.Tree, +lo: Nat, +hi: Nat, +i: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +a: Nat, +top: Nat, +lt: Sp.Le(1n+a, i), +le: Sp.Le(hi, top), +e: {Nat.add(Sp.Tree.count(q), i) == top : Nat},
  +quiet: {Hd.Wd.is_fwd(Nt.Mem.get(m, a)) == False{} : Bool}, +cell: {Hp.Mem.words(Sp.Tree.count(ks), m, a) == Hp.Mem.words(Sp.Tree.count(ks), h, a) : List<&2, Nt.Wd>}, same: So.Soon(q, es, lo, hi, m, h, m, i)) ->
  So.Soon(Li.Tree.app(q, ks), So.Flags.app(es, So.Flags.no(Sp.Tree.count(ks))), lo, hi, Mv.Mem.moved(Sp.Tree.count(ks), m, a, top), Cp.Copied(Sp.Tree.count(ks), h, a, top), Mv.Mem.moved(Sp.Tree.count(ks), m, a, top), i):
  +n = Sp.Tree.count(q)
  +k = Sp.Tree.count(ks)
  +m1 = Cp.Copied(k, m, a, top)
  +m2 = Mv.Mem.moved(k, m, a, top)
  +h2 = Cp.Copied(k, h, a, top)
  +vs = Hp.Mem.words(k, m, a)
  +end = {(%Equal.sym(Nat, Nat.add(n, i), top, e) : Sp.Le(_, top); K.le.refl(top)) : Sp.Le(Nat.add(n, i), top)}
  +lx = K.le.trans(1n+a, i, top, lt, K.le.trans(i, Nat.add(n, i), top, L.le.up(n, i), end))
  So.soon.app(q, es, ks, So.Flags.no(k), lo, hi, m2, h2, m2, i, top, e,
    So.soon.words(q, es, lo, hi, m2, h, m, i, h2, m2, M.put.low(Hp.Mem.words(k, h, a), n, h, top, i, end), stay(n, i, m, a, k, top, lt, end),
      So.soon.set(q, es, lo, hi, m1, h, m, i, a, Nt.Wd.fwd{top}, (%Equal.sym(Nt.Wd, Nt.Mem.get(m1, a), Nt.Mem.get(m, a), M.get.low(vs, m, top, a, lx)) : {Hd.Wd.is_fwd(_) == False{} : Bool}; quiet : {Hd.Wd.is_fwd(Nt.Mem.get(m1, a)) == False{} : Bool}),
        So.soon.put(q, es, lo, hi, m, h, m, i, vs, top, le, same))),
    So.soon.same(ks, lo, hi, m2, h2, m2, top, Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(k, m2, top), Hp.Mem.words(k, m, a), Hp.Mem.words(k, h2, top), there(m, a, k, top, lx),
      Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(k, m, a), Hp.Mem.words(k, h, a), Hp.Mem.words(k, h2, top), cell, Equal.sym(List<&2, Nt.Wd>, Hp.Mem.words(k, h2, top), Hp.Mem.words(k, h, a), Li.words.put(k, h, a, h, top))))))

# the words left
def left.move(+new: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +m: List<&2, Nt.Wd>, +a: Nat, +k: Nat, +top: Nat, +fn: Sp.Spots.fit(new, lo, hi), +has: Sp.Spots.has(new, a, k), +le: Sp.Le(hi, top), +q: {Hd.Wd.is_fwd(Nt.Mem.get(m, a)) == False{} : Bool}) ->
  {Nat.add(Mk.Left(new, Mv.Mem.moved(k, m, a, top)), Nat.add(k, top)) == Nat.add(Mk.Left(new, m), top) : Nat}:
  +m1 = Cp.Copied(k, m, a, top)
  +x = Mk.Left(new, Mv.Mem.moved(k, m, a, top))
  +vs = Hp.Mem.words(k, m, a)
  +q1 = {(%Equal.sym(Nt.Wd, Nt.Mem.get(m1, a), Nt.Mem.get(m, a), M.get.low(vs, m, top, a, K.le.trans(1n+a, hi, top, Wr.has.below(new, lo, hi, a, k, fn, has), le))) : {Hd.Wd.is_fwd(_) == False{} : Bool}; q) : {Hd.Wd.is_fwd(Nt.Mem.get(m1, a)) == False{} : Bool}}
  +e = Equal.trans(Nat, Nat.add(k, x), Mk.Left(new, m1), Mk.Left(new, m), Mk.left.mark(new, lo, hi, m1, a, k, top, fn, has, q1), Mk.left.put(new, lo, hi, m, vs, top, fn, le))
  %e : {Nat.add(x, Nat.add(k, top)) == Nat.add(_, top) : Nat}
  L.ring([x, k, top], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, {==}, {==})

# The step
# --------

# the lists of h are those of the memory with the new cell
def keeps.shadow(+lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +h: List<&2, Nt.Wd>, +us: List<&2, Nt.Wd>, +top: Nat, +fn: Sp.Spots.fit(new, lo, hi), +fo: Sp.And(Sp.Le(hi, at), Sm.Spots.far(old, lo, hi, at, ens)),
  four: Sp.Le(4n, top), lh: Sp.Le(hi, top), la: Sp.Le(at, top), up: Sp.Le(Nat.add(List.length(&2, Nt.Wd, us), top), ens)) -> Hp.Keeps(h, new, old, Nt.Mem.put(us, h, top), new, old):
  Hp.put(h, new, old, us, top, four, Hp.apart.above(new, lo, hi, fn, top, List.length(&2, Nt.Wd, us), lh), Sm.far.apart(old, lo, hi, at, ens, L.snd(Sp.Le(hi, at), Sm.Spots.far(old, lo, hi, at, ens), fo), top, List.length(&2, Nt.Wd, us), la, up))

# a cell of the trees ks that has not moved
def Cell.fine(z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +a: Nat, +ks: Sp.Tree) -> Data:
  match z:
    case In.Zone{_, _, _, _, _, +new, +old, _, _, _}:
      +k = Sp.Tree.count(ks)
      Sp.And(Sp.Spots.has(new, a, k), Sp.And(Sp.Le(1n, k), Sp.And({Hp.Mem.words(k, m, a) == Hp.Mem.words(k, h, a) : List<&2, Nt.Wd>},
        Sp.And({Hd.Wd.is_fwd(Nt.Mem.get(m, a)) == False{} : Bool}, Sp.Holds.list(ks, h, new, old, a)))))

# k more words after n words
def count.up(+n: Nat, +k: Nat, +i: Nat, +top: Nat, -c: Nat, e: {c == Nat.add(n, k) : Nat}, g: {Nat.add(n, i) == top : Nat}) -> {Nat.add(c, i) == Nat.add(k, top) : Nat}:
  %Equal.sym(Nat, c, Nat.add(n, k), e) : {Nat.add(_, i) == Nat.add(k, top) : Nat}
  %g : {Nat.add(Nat.add(n, k), i) == Nat.add(k, _) : Nat}
  L.ring([n, k, i], L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.P{L.V{1n}, L.P{L.V{0n}, L.V{2n}}}, {==}, {==})

def parts.app(ys: Sp.Tree, +ks: Sp.Tree, +xs: Sp.Tree, a: In.Parts(ys, xs), b: In.Parts(ks, xs)) -> In.Parts(Li.Tree.app(ys, ks), xs):
  match ys a:
    case Sp.Tree.con{_, +rest} Tuple{h, more}:
      (h, parts.app(rest, ks, xs, more, b))
    case Sp.Tree.nil{} _:
      b
    case Sp.Tree.leaf{_} _:
      b
    case Sp.Tree.cell{_, _, _} _:
      b

# after the move of the cell at a, which the word c of those that wait points to
def fresh(z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}),
  +a: Nat, +ks: Sp.Tree, +cell: Cell.fine(z, h, m, a, ks), +t0: Nt.Cell, +d0: Bool, +ex: {So.Tree.at(q, c) == Sp.Tree.cell{t0, d0, ks} : Sp.Tree}) ->
  In.Inv(z, In.Phase{Cp.Copied(Sp.Tree.count(ks), h, a, top), Mv.Mem.moved(Sp.Tree.count(ks), m, a, top), Nat.add(Sp.Tree.count(ks), top), Con{Sp.Spot{top, Sp.Tree.count(ks)}, ns}, i, j, Li.Tree.app(q, ks), So.Flags.app(es, So.Flags.no(Sp.Tree.count(ks))), Li.Tree.app(zs, ks)}):
  match z fine inv cell:
    case In.Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl, +km} Tuple{four, Tuple{fn, Tuple{fo, _}}} Tuple{cells, Tuple{keeps, Tuple{mv, Tuple{same, Tuple{fit, Tuple{left, Tuple{e, Tuple{n, Tuple{all, Tuple{r, Tuple{hq, Tuple{hz, Tuple{hx, Tuple{pq, Tuple{pz, Tuple{kk, wk}}}}}}}}}}}}}}}}
      Tuple{has, Tuple{some, Tuple{ws, Tuple{quiet, kids}}}}:
      +k = Sp.Tree.count(ks)
      +us = Hp.Mem.words(k, h, a)
      +h2 = Cp.Copied(k, h, a, top)
      +cq = Sp.Tree.count(q)
      +pk = {(%ex : In.Parts(_, xs); In.parts.at(q, c, xs, lc, pq)) : In.Parts(ks, xs)}
      +ord = In.order(lo, hi, at, ens, i, j, new, old, four, fn, fo, e)
      +o1 = L.fst(Sp.Le(4n, i), Sp.And(Sp.Le(hi, i), Sp.Le(at, i)), ord)
      +o2 = L.fst(Sp.Le(hi, i), Sp.Le(at, i), L.snd(Sp.Le(4n, i), Sp.And(Sp.Le(hi, i), Sp.Le(at, i)), ord))
      +o3 = L.snd(Sp.Le(hi, i), Sp.Le(at, i), L.snd(Sp.Le(4n, i), Sp.And(Sp.Le(hi, i), Sp.Le(at, i)), ord))
      +it = {(%n : Sp.Le(i, _); L.le.up(cq, i)) : Sp.Le(i, top)}
      +lt = Wr.has.below(new, lo, hi, a, k, fn, has)
      +ha = L.fst(Sp.Le(hi, at), Sm.Spots.far(old, lo, hi, at, ens), fo)
      +la = K.le.trans(4n, lo, a, four, Wr.has.start(new, lo, hi, a, k, fn, has))
      +ht = K.le.trans(hi, i, top, o2, it)
      +xl = Mk.Left(new, Mv.Mem.moved(k, m, a, top))
      +lt2 = {(%Equal.sym(Nat, Nat.add(xl, Nat.add(k, top)), Nat.add(Mk.Left(new, m), top), left.move(new, lo, hi, m, a, k, top, fn, has, ht, quiet)) : Sp.Le(_, ens); left : Sp.Le(Nat.add(xl, Nat.add(k, top)), ens)) : Sp.Le(Nat.add(xl, Nat.add(k, top)), ens)}
      +up = K.le.trans(Nat.add(k, top), Nat.add(xl, Nat.add(k, top)), ens, L.le.up(xl, Nat.add(k, top)), lt2)
      +kp = keeps.shadow(lo, hi, at, ens, new, old, h, us, top, fn, fo, K.le.trans(4n, i, top, o1, it), ht, K.le.trans(at, i, top, o3, it), words.up(k, h, a, top, ens, up))
      +hk = Li.list.put(ks, h, new, old, a, h2, new, old, top, kp, Li.words.put(k, h, a, h, top), kids)
      +end = {(%Equal.sym(Nat, Nat.add(cq, i), top, n) : Sp.Le(_, top); K.le.refl(top)) : Sp.Le(Nat.add(cq, i), top)}
      +lz = {(%Equal.sym(Nat, Nat.add(Sp.Tree.count(zs), at), top, all) : Sp.Le(_, top); K.le.refl(top)) : Sp.Le(Nat.add(Sp.Tree.count(zs), at), top)}
      +lx = K.le.trans(Nat.add(Sp.Tree.count(xs), at), base, top, r, Wr.fit.le(ns, base, top, fit))
      (cells.move(new, lo, hi, m, h, ns, base, top, a, k, fn, fit, ht, has, some, cells),
        (kept.move(lo, hi, at, ens, old, h, m, fl, km, a, k, top, fo, up, la, Wr.has.start(new, lo, hi, a, k, fn, has), lt, K.le.trans(at, i, top, o3, it), ha, keeps),
          (moves.move(j, lo, hi, at, h, m, a, k, top, lt, ha, (%Equal.sym(Nat, Nat.add(j, at), i, e) : Sp.Le(_, top); it : Sp.Le(Nat.add(j, at), top)), quiet, mv),
            (soon.move(q, es, ks, lo, hi, i, h, m, a, top, K.le.trans(1n+a, hi, i, lt, o2), ht, n, quiet, ws, same),
              ((some, (K.le.refl(Nat.add(k, top)), fit)),
                ((%Equal.sym(Nat, Nat.add(Mk.Left(new, Mv.Mem.moved(k, m, a, top)), Nat.add(k, top)), Nat.add(Mk.Left(new, m), top), left.move(new, lo, hi, m, a, k, top, fn, has, ht, quiet)) : Sp.Le(_, ens); left
                    : Sp.Le(Nat.add(Mk.Left(new, Mv.Mem.moved(k, m, a, top)), Nat.add(k, top)), ens)),
                  (e, (count.up(cq, k, i, top, Sp.Tree.count(Li.Tree.app(q, ks)), Li.count.app(q, ks), n),
                    (count.up(Sp.Tree.count(zs), k, at, top, Sp.Tree.count(Li.Tree.app(zs, ks)), Li.count.app(zs, ks), all),
                      (r, (Li.holds.app(q, ks, h2, new, old, i, top, n, Hp.keep.list(q, h, new, old, h2, new, old, kp, i, M.put.low(us, cq, h, top, i, end), hq), hk),
                        (Li.holds.app(zs, ks, h2, new, old, at, top, all, Hp.keep.list(zs, h, new, old, h2, new, old, kp, at, M.put.low(us, Sp.Tree.count(zs), h, top, at, lz), hz), hk),
                          (Hp.keep.list(xs, h, new, old, h2, new, old, kp, at, M.put.low(us, Sp.Tree.count(xs), h, top, at, lx), hx), (parts.app(q, ks, xs, pq, pk), (parts.app(zs, ks, xs, pz, pk), (Hp.keeps.trans(km, new, old, h, new, old, h2, new, old, kk, kp), Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(Sp.Tree.count(xs), h2, at), Hp.Mem.words(Sp.Tree.count(xs), h, at), Hp.Mem.words(Sp.Tree.count(xs), km, at), M.put.low(us, Sp.Tree.count(xs), h, top, at, lx), wk)))))))))))))))))
