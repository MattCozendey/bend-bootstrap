# collector: what holds all along a scan
# ======================================

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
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

# The invariant
# -------------

# what a scan does not change: the cells new lie between lo and hi, and move; the cells
# old lie below lo or from hi on, but below at, and stay; from at on there are the words of
# the roots xs, and from base on the new places. top stays below ens. fl: the memory of arrays
type Zone is Data:
  Zone{lo: Nat, hi: Nat, at: Nat, base: Nat, ens: Nat, new: List<&2, Sp.Spot>, old: List<&2, Sp.Spot>, xs: Sp.Tree, fl: Nt.Wd}

# what it does: the memory m, which is h without marks and with the words to scan as they
# were (gc_marks); the cells ns between base and top; the scan is at i, after j words. The
# words from i to top hold the trees q in h, and all from at to top the trees zs
type Phase is Data:
  Phase{h: List<&2, Nt.Wd>, m: List<&2, Nt.Wd>, top: Nat, ns: List<&2, Sp.Spot>, i: Nat, j: Nat, q: Sp.Tree, zs: Sp.Tree}

def Zone.fine(z: Zone) -> Data:
  match z:
    case Zone{+lo, +hi, +at, +base, _, +new, +old, _, +fl}:
      Sp.And(Sp.Le(4n, lo), Sp.And(Sp.Spots.fit(new, lo, hi), Sp.And(Sp.And(Sp.Le(hi, at), Sm.Spots.out(old, lo, hi, at)), Sp.Le(at, base))))

# the cells old hold what they held, and the memory of arrays is fl
def Kept(+h: List<&2, Nt.Wd>, +old: List<&2, Sp.Spot>, +m: List<&2, Nt.Wd>, +fl: Nt.Wd) -> Data:
  Sp.And(Hp.Keeps(h, Nil{}, old, m, Nil{}, old), {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd})

# w is a leaf of the tree
def Occurs(xs: Sp.Tree, +w: Nt.Wd) -> Data:
  match xs:
    case Sp.Tree.leaf{+v}:
      {v == w : Nt.Wd}
    case Sp.Tree.cell{_, _, ks}:
      Occurs(ks, w)
    case Sp.Tree.nil{}:
      Empty
    case Sp.Tree.con{x, rest}:
      Sp.Alt(Occurs(x, w), Occurs(rest, w))

# each leaf of zs is one of xs
def Parts(zs: Sp.Tree, +xs: Sp.Tree) -> Data:
  match zs:
    case Sp.Tree.leaf{+w}:
      Occurs(xs, w)
    case Sp.Tree.cell{_, _, ks}:
      Parts(ks, xs)
    case Sp.Tree.nil{}:
      Unit
    case Sp.Tree.con{x, rest}:
      Sp.And(Parts(x, xs), Parts(rest, xs))

def parts.left(zs: Sp.Tree, +xs: Sp.Tree, +rest: Sp.Tree, h: Parts(zs, xs)) -> Parts(zs, Sp.Tree.con{xs, rest}):
  match zs h:
    case Sp.Tree.leaf{_} g:
      Inl{g}
    case Sp.Tree.cell{_, _, +ks} g:
      parts.left(ks, xs, rest, g)
    case Sp.Tree.nil{} _:
      Unit{}
    case Sp.Tree.con{+x, +more} Tuple{a, b}:
      (parts.left(x, xs, rest, a), parts.left(more, xs, rest, b))

def parts.right(zs: Sp.Tree, +xs: Sp.Tree, +one: Sp.Tree, h: Parts(zs, xs)) -> Parts(zs, Sp.Tree.con{one, xs}):
  match zs h:
    case Sp.Tree.leaf{_} g:
      Inr{g}
    case Sp.Tree.cell{_, _, +ks} g:
      parts.right(ks, xs, one, g)
    case Sp.Tree.nil{} _:
      Unit{}
    case Sp.Tree.con{+x, +more} Tuple{a, b}:
      (parts.right(x, xs, one, a), parts.right(more, xs, one, b))

def parts.cell(zs: Sp.Tree, +xs: Sp.Tree, +t: Nt.Cell, +d: Bool, h: Parts(zs, xs)) -> Parts(zs, Sp.Tree.cell{t, d, xs}):
  match zs h:
    case Sp.Tree.leaf{_} g:
      g
    case Sp.Tree.cell{_, _, +ks} g:
      parts.cell(ks, xs, t, d, g)
    case Sp.Tree.nil{} _:
      Unit{}
    case Sp.Tree.con{+x, +more} Tuple{a, b}:
      (parts.cell(x, xs, t, d, a), parts.cell(more, xs, t, d, b))

def parts.refl(xs: Sp.Tree) -> Parts(xs, xs):
  match xs:
    case Sp.Tree.leaf{_}:
      {==}
    case Sp.Tree.cell{+t, +d, +ks}:
      parts.cell(ks, ks, t, d, parts.refl(ks))
    case Sp.Tree.nil{}:
      Unit{}
    case Sp.Tree.con{+x, +rest}:
      (parts.left(x, x, rest, parts.refl(x)), parts.right(rest, rest, x, parts.refl(rest)))

def Inv(z: Zone, p: Phase) -> Data:
  match z p:
    case Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl} Phase{+h, +m, +top, +ns, +i, +j, +q, +zs}:
      Sp.And(Mk.Cells(new, m, h, ns),
        Sp.And(Kept(h, old, m, fl),
          Sp.And(Sm.Moves(j, lo, hi, m, h, at, m, at),
            Sp.And({Hp.Mem.words(Sp.Tree.count(q), m, i) == Hp.Mem.words(Sp.Tree.count(q), h, i) : List<&2, Nt.Wd>},
              Sp.And(Sp.Spots.fit(ns, base, top),
                Sp.And(Sp.Le(Nat.add(Mk.Left(new, m), top), ens),
                    Sp.And({Nat.add(j, at) == i : Nat},
                      Sp.And({Nat.add(Sp.Tree.count(q), i) == top : Nat},
                        Sp.And({Nat.add(Sp.Tree.count(zs), at) == top : Nat},
                          Sp.And(Sp.Le(Nat.add(Sp.Tree.count(xs), at), base),
                            Sp.And(Sp.Holds.list(q, h, new, old, i),
                              Sp.And(Sp.Holds.list(zs, h, new, old, at),
                                Sp.And(Sp.Holds.list(xs, h, new, old, at), Sp.And(Parts(q, xs), Parts(zs, xs)))))))))))))))

# the word w has become v
def Moved.at(z: Zone, +f: List<&2, Nt.Wd>, +w: Nt.Wd, +v: Nt.Wd) -> Data:
  match z:
    case Zone{+lo, +hi, _, _, _, _, _, _, +fl}:
      Sm.Moved(lo, hi, f, w, v)

def Zone.at(z: Zone) -> Nat:
  match z:
    case Zone{_, _, at, _, _, _, _, _, _}:
      at

def Zone.new(z: Zone) -> List<&2, Sp.Spot>:
  match z:
    case Zone{_, _, _, _, _, new, _, _, _}:
      new

def Zone.old(z: Zone) -> List<&2, Sp.Spot>:
  match z:
    case Zone{_, _, _, _, _, _, old, _, _}:
      old

# the address a is not between lo and hi, or it is
def Zone.out(z: Zone, +a: Nat) -> Data:
  match z:
    case Zone{+lo, +hi, _, _, _, _, _, _, +fl}:
      Sp.Alt(Sp.Le(1n+a, lo), Sp.Le(hi, a))

def Zone.in(z: Zone, +a: Nat) -> Data:
  match z:
    case Zone{+lo, +hi, _, _, _, _, _, _, +fl}:
      Sp.And(Sp.Le(lo, a), Sp.Le(1n+a, hi))

# Order
# -----

def order(+lo: Nat, +hi: Nat, +at: Nat, +i: Nat, +j: Nat, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, a: Sp.Le(4n, lo), f: Sp.Spots.fit(new, lo, hi), +g: Sp.And(Sp.Le(hi, at), Sm.Spots.out(old, lo, hi, at)), +e: {Nat.add(j, at) == i : Nat}) ->
  Sp.And(Sp.Le(4n, i), Sp.And(Sp.Le(hi, i), Sp.Le(at, i))):
  +b = Wr.fit.le(new, lo, hi, f)
  +c = L.fst(Sp.Le(hi, at), Sm.Spots.out(old, lo, hi, at), g)
  +d = {(%e : Sp.Le(at, _); L.le.up(j, at)) : Sp.Le(at, i)}
  (K.le.trans(4n, lo, i, a, K.le.trans(lo, hi, i, b, K.le.trans(hi, at, i, c, d))), (K.le.trans(hi, at, i, c, d), d))

# Steps
# -----

# the word at i stays as it is
def skip(z: Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +x: Sp.Tree, +q: Sp.Tree, +zs: Sp.Tree, +inv: Inv(z, Phase{h, m, top, ns, i, j, Sp.Tree.con{x, q}, zs}),
  w: Moved.at(z, m, Nt.Mem.get(h, i), Nt.Mem.get(m, i))) -> Inv(z, Phase{h, m, top, ns, 1n+i, 1n+j, q, zs}):
  match z inv:
    case Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl} Tuple{cells, Tuple{keeps, Tuple{mv, Tuple{same, Tuple{fit, Tuple{left, Tuple{e, Tuple{n, Tuple{all, Tuple{r, Tuple{Tuple{_, hq}, Tuple{hz, Tuple{hx, Tuple{Tuple{_, pq}, pz}}}}}}}}}}}}}}:
      +k = Sp.Tree.count(q)
      (cells, (keeps, (W.moves.snoc(j, lo, hi, m, h, at, m, at, mv, (%Equal.sym(Nat, Nat.add(j, at), i, e) : Sm.Moved(lo, hi, m, Nt.Mem.get(h, _), Nt.Mem.get(m, _)); w : Sm.Moved(lo, hi, m, Nt.Mem.get(h, Nat.add(j, at)), Nt.Mem.get(m, Nat.add(j, at))))),
        (W.same.rest(k, h, i, m, i, same), (fit, (left,
          (Equal.cong(Nat, Nat, n => 1n+n, Nat.add(j, at), i, e), (Equal.trans(Nat, Nat.add(k, 1n+i), 1n+Nat.add(k, i), top, K.add.succ(k, i), n), (all, (r, (hq, (hz, (hx, (pq, pz))))))))))))))

# a write past all cells but the new ones
def keeps.past(+lo: Nat, +hi: Nat, +at: Nat, +m: List<&2, Nt.Wd>, +old: List<&2, Sp.Spot>, +vs: List<&2, Nt.Wd>, +i: Nat, +fo: Sp.And(Sp.Le(hi, at), Sm.Spots.out(old, lo, hi, at)), four: Sp.Le(4n, i), le: Sp.Le(at, i)) ->
  Hp.Keeps(m, Nil{}, old, Nt.Mem.put(vs, m, i), Nil{}, old):
  Hp.put(m, Nil{}, old, vs, i, four, Unit{}, Sm.out.apart(old, lo, hi, at, L.snd(Sp.Le(hi, at), Sm.Spots.out(old, lo, hi, at), fo), i, List.length(&2, Nt.Wd, vs), le))

def kept.past(+lo: Nat, +hi: Nat, +at: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +old: List<&2, Sp.Spot>, +fl: Nt.Wd, +vs: List<&2, Nt.Wd>, +i: Nat, +fo: Sp.And(Sp.Le(hi, at), Sm.Spots.out(old, lo, hi, at)), +four: Sp.Le(4n, i), le: Sp.Le(at, i), k: Kept(h, old, m, fl)) ->
  Kept(h, old, Nt.Mem.put(vs, m, i), fl):
  (keeps, f) = k
  (Hp.keeps.trans(h, Nil{}, old, m, Nil{}, old, Nt.Mem.put(vs, m, i), Nil{}, old, keeps, keeps.past(lo, hi, at, m, old, vs, i, fo, four, le)),
    Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Mem.put(vs, m, i), Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), fl, M.get.low(vs, m, i, Nt.Flat.at(), K.le.trans(2n, 4n, i, {==}, four)), f))

# the word at i becomes v
def set(z: Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +x: Sp.Tree, +q: Sp.Tree, +zs: Sp.Tree, +fine: Zone.fine(z), +inv: Inv(z, Phase{h, m, top, ns, i, j, Sp.Tree.con{x, q}, zs}), +v: Nt.Wd,
  w: Moved.at(z, m, Nt.Mem.get(h, i), v)) -> Inv(z, Phase{h, Nt.Wds.set(m, i, v), top, ns, 1n+i, 1n+j, q, zs}):
  match z fine inv:
    case Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl} Tuple{four, Tuple{fn, Tuple{fo, _}}} Tuple{cells, Tuple{keeps, Tuple{mv, Tuple{same, Tuple{fit, Tuple{left, Tuple{e, Tuple{n, Tuple{all, Tuple{r, Tuple{Tuple{_, hq}, Tuple{hz, Tuple{hx, Tuple{Tuple{_, pq}, pz}}}}}}}}}}}}}}:
      +k = Sp.Tree.count(q)
      +m2 = Nt.Wds.set(m, i, v)
      +ord = order(lo, hi, at, i, j, new, old, four, fn, fo, e)
      +o1 = L.fst(Sp.Le(4n, i), Sp.And(Sp.Le(hi, i), Sp.Le(at, i)), ord)
      +o2 = L.fst(Sp.Le(hi, i), Sp.Le(at, i), L.snd(Sp.Le(4n, i), Sp.And(Sp.Le(hi, i), Sp.Le(at, i)), ord))
      +o3 = L.snd(Sp.Le(hi, i), Sp.Le(at, i), L.snd(Sp.Le(4n, i), Sp.And(Sp.Le(hi, i), Sp.Le(at, i)), ord))
      +it = {(%n : Sp.Le(i, _); L.le.up(1n+k, i)) : Sp.Le(i, top)}
      +to = {(%Equal.sym(Nat, Nat.add(j, at), i, e) : Sp.Le(_, i); K.le.refl(i)) : Sp.Le(Nat.add(j, at), i)}
      +mv2 = W.moves.words(j, lo, hi, m2, h, at, m, at, h, at, m2, at, {==}, M.words.low(j, m, i, v, at, to), Mk.moves.put(j, lo, hi, m, h, at, m, at, [v], i, o2, mv))
      (Mk.cells.put(new, lo, hi, m, h, ns, [v], i, Nil{}, base, top, ns, fn, o2, K.le.trans(hi, i, top, o2, it), fit, Kp.more.refl(ns), cells),
        (kept.past(lo, hi, at, h, m, old, fl, [v], i, fo, o1, o3, keeps),
          (W.moves.snoc(j, lo, hi, m2, h, at, m2, at, mv2, (%Equal.sym(Nat, Nat.add(j, at), i, e) : Sm.Moved(lo, hi, m2, Nt.Mem.get(h, _), Nt.Mem.get(m2, _));
              %Equal.sym(Nt.Wd, Nt.Mem.get(m2, i), v, M.get.same(m, i, v)) : Sm.Moved(lo, hi, m2, Nt.Mem.get(h, i), _);
              Mk.marks.put(lo, hi, m, Nt.Mem.get(h, i), v, [v], i, o2, w) : Sm.Moved(lo, hi, m2, Nt.Mem.get(h, Nat.add(j, at)), Nt.Mem.get(m2, Nat.add(j, at))))),
            (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(k, m2, 1n+i), Hp.Mem.words(k, m, 1n+i), Hp.Mem.words(k, h, 1n+i), M.words.high(k, m, i, v, 1n+i, K.le.refl(i)), W.same.rest(k, h, i, m, i, same)),
              (fit, ((%Equal.sym(Nat, Mk.Left(new, m2), Mk.Left(new, m), Mk.left.put(new, lo, hi, m, [v], i, fn, o2)) : Sp.Le(Nat.add(_, top), ens); left : Sp.Le(Nat.add(Mk.Left(new, m2), top), ens)),
                  (Equal.cong(Nat, Nat, n => 1n+n, Nat.add(j, at), i, e), (Equal.trans(Nat, Nat.add(k, 1n+i), 1n+Nat.add(k, i), top, K.add.succ(k, i), n), (all, (r, (hq, (hz, (hx, (pq, pz))))))))))))))
