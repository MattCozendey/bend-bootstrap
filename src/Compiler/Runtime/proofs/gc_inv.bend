# collector: what holds all along a scan
# ======================================

import Base
import ../../../Shared/proofs/kit.bend as K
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
import ./gc_soon.bend as So
import ./gc_lows.bend as Lws

# The invariant
# -------------

# what a scan does not change: the cells new lie between lo and hi, and move; the cells
# old lie below lo or from hi on, but below at, and stay; from at on there are the words of
# the roots xs, and from base on the new places. top stays below ens, and a cell of old may start there
# too, where the memory of another lane is. fl: the memory of arrays; km: the memory before the scan
type Zone is Data:
  Zone{lo: Nat, hi: Nat, at: Nat, base: Nat, ens: Nat, new: List<&2, Sp.Spot>, old: List<&2, Sp.Spot>, xs: Sp.Tree, fl: Lws.Low, km: List<&2, Nt.Wd>}

# what it does: the memory m, which is h without marks and with the words to scan as they
# were (gc_marks); the cells ns between base and top; the scan is at i, after j words. The
# words from i to top hold the trees q in h, and es says which of them have moved early; all
# from at to top hold the trees zs
type Phase is Data:
  Phase{h: List<&2, Nt.Wd>, m: List<&2, Nt.Wd>, top: Nat, ns: List<&2, Sp.Spot>, i: Nat, j: Nat, q: Sp.Tree, es: List<&2, Bool>, zs: Sp.Tree}

def Zone.fine(z: Zone) -> Data:
  match z:
    case Zone{+lo, +hi, +at, +base, +ens, +new, +old, _, +fl, _}:
      Sp.And(Sp.And(Sp.Le(4n, lo), Sp.Le(Lws.Low.over(fl), lo)), Sp.And(Sp.Spots.fit(new, lo, hi), Sp.And(Sp.And(Sp.Le(hi, at), Sm.Spots.far(old, lo, hi, at, ens)), Sp.Le(at, base))))

# the cells old hold what they held, with the words that they had in km, as the bottom frame has; and the memory of arrays is fl
def Kept(+h: List<&2, Nt.Wd>, +old: List<&2, Sp.Spot>, +m: List<&2, Nt.Wd>, +fl: Lws.Low, +km: List<&2, Nt.Wd>) -> Data:
  Sp.And(Hp.Keeps(h, Nil{}, old, m, Nil{}, old), Sp.And(Lws.Low.is(m, fl), Hp.Keeps(km, Nil{}, old, m, Nil{}, old)))

def same.on(+old: List<&2, Sp.Spot>, +km: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, a: Hp.Keeps(km, Nil{}, old, m, Nil{}, old), h: Hp.Keeps(m, Nil{}, old, n, Nil{}, old)) -> Hp.Keeps(km, Nil{}, old, n, Nil{}, old):
  Hp.keeps.trans(km, Nil{}, old, m, Nil{}, old, n, Nil{}, old, a, h)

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

# h is the memory km from before the scan, with the cells that have moved at their new places too
def First(+km: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +h: List<&2, Nt.Wd>, +xs: Sp.Tree, +at: Nat) -> Data:
  Sp.And(Hp.Keeps(km, new, old, h, new, old), {Hp.Mem.words(Sp.Tree.count(xs), h, at) == Hp.Mem.words(Sp.Tree.count(xs), km, at) : List<&2, Nt.Wd>})

def Inv(z: Zone, p: Phase) -> Data:
  match z p:
    case Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl, +km} Phase{+h, +m, +top, +ns, +i, +j, +q, +es, +zs}:
      Sp.And(Mk.Cells(new, m, h, ns),
        Sp.And(Kept(h, old, m, fl, km),
          Sp.And(Sm.Moves(j, lo, hi, m, h, at, m, at),
            Sp.And(So.Soon(q, es, lo, hi, m, h, m, i),
              Sp.And(Sp.Spots.fit(ns, base, top),
                Sp.And(Sp.Le(Nat.add(Mk.Left(new, m), top), ens),
                    Sp.And({Nat.add(j, at) == i : Nat},
                      Sp.And({Nat.add(Sp.Tree.count(q), i) == top : Nat},
                        Sp.And({Nat.add(Sp.Tree.count(zs), at) == top : Nat},
                          Sp.And(Sp.Le(Nat.add(Sp.Tree.count(xs), at), base),
                            Sp.And(Sp.Holds.list(q, h, new, old, i),
                              Sp.And(Sp.Holds.list(zs, h, new, old, at),
                                Sp.And(Sp.Holds.list(xs, h, new, old, at), Sp.And(Parts(q, xs), Sp.And(Parts(zs, xs), First(km, new, old, h, xs, at))))))))))))))))

# the word w has become v
def Moved.at(z: Zone, +f: List<&2, Nt.Wd>, +w: Nt.Wd, +v: Nt.Wd) -> Data:
  match z:
    case Zone{+lo, +hi, _, _, _, _, _, _, +fl, +km}:
      Sm.Moved(lo, hi, f, w, v)

def Zone.at(z: Zone) -> Nat:
  match z:
    case Zone{_, _, at, _, _, _, _, _, _, _}:
      at

def Zone.lo(z: Zone) -> Nat:
  match z:
    case Zone{lo, _, _, _, _, _, _, _, _, _}:
      lo

def Zone.hi(z: Zone) -> Nat:
  match z:
    case Zone{_, hi, _, _, _, _, _, _, _, _}:
      hi

def Zone.ens(z: Zone) -> Nat:
  match z:
    case Zone{_, _, _, _, ens, _, _, _, _, _}:
      ens

def Zone.new(z: Zone) -> List<&2, Sp.Spot>:
  match z:
    case Zone{_, _, _, _, _, new, _, _, _, _}:
      new

def Zone.old(z: Zone) -> List<&2, Sp.Spot>:
  match z:
    case Zone{_, _, _, _, _, _, old, _, _, _}:
      old

# the address a is not between lo and hi, or it is
def Zone.out(z: Zone, +a: Nat) -> Data:
  match z:
    case Zone{+lo, +hi, _, _, _, _, _, _, +fl, +km}:
      Sp.Alt(Sp.Le(1n+a, lo), Sp.Le(hi, a))

def Zone.in(z: Zone, +a: Nat) -> Data:
  match z:
    case Zone{+lo, +hi, _, _, _, _, _, _, +fl, +km}:
      Sp.And(Sp.Le(lo, a), Sp.Le(1n+a, hi))

# Order
# -----

def order(+lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, +i: Nat, +j: Nat, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, a: Sp.Le(4n, lo), f: Sp.Spots.fit(new, lo, hi), +g: Sp.And(Sp.Le(hi, at), Sm.Spots.far(old, lo, hi, at, ens)), +e: {Nat.add(j, at) == i : Nat}) ->
  Sp.And(Sp.Le(4n, i), Sp.And(Sp.Le(hi, i), Sp.Le(at, i))):
  +b = Wr.fit.le(new, lo, hi, f)
  +c = L.fst(Sp.Le(hi, at), Sm.Spots.far(old, lo, hi, at, ens), g)
  +d = {(%e : Sp.Le(at, _); L.le.up(j, at)) : Sp.Le(at, i)}
  (K.le.trans(4n, lo, i, a, K.le.trans(lo, hi, i, b, K.le.trans(hi, at, i, c, d))), (K.le.trans(hi, at, i, c, d), d))

# Steps
# -----

def parts.at(q: Sp.Tree, c: Nat, -xs: Sp.Tree, le: Sp.Le(1n+c, Sp.Tree.count(q)), h: Parts(q, xs)) -> Parts(So.Tree.at(q, c), xs):
  match q c h:
    case Sp.Tree.con{_, _} 0n Tuple{x, _}:
      x
    case Sp.Tree.con{_, rest} 1n+p Tuple{_, t}:
      parts.at(rest, p, xs, le, t)
    case Sp.Tree.nil{} _ _:
      Unit{}
    case Sp.Tree.leaf{_} _ _:
      Unit{}
    case Sp.Tree.cell{_, _, _} _ _:
      Unit{}

# no word waits when the scan is at the end
def none(-G: Type, +i: Nat, +top: Nat, +n: {i == top : Nat}, +lt: Sp.Le(1n+i, top)) -> G:
  K.ff(G, L.lin([i, top], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.V{0n}}], (lt, (L.eq.le(top, i, n), Unit{})), {==}))

# the scan goes on after the word at i
def skip(z: Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, q: Sp.Tree, es: List<&2, Bool>, +zs: Sp.Tree, +inv: Inv(z, Phase{h, m, top, ns, i, j, q, es, zs}), +lt: Sp.Le(1n+i, top),
  w: Moved.at(z, m, Nt.Mem.get(h, i), Nt.Mem.get(m, i))) -> Inv(z, Phase{h, m, top, ns, 1n+i, 1n+j, So.Tree.tail(q), So.Flags.tail(es), zs}):
  match z q es inv:
    case Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl, +km} Sp.Tree.con{_, +rest} Con{_, +more} Tuple{cells, Tuple{keeps, Tuple{mv, Tuple{Tuple{_, same}, Tuple{fit, Tuple{left, Tuple{e, Tuple{n, Tuple{all, Tuple{r, Tuple{Tuple{_, hq}, Tuple{hz, Tuple{hx, Tuple{Tuple{_, pq}, pz}}}}}}}}}}}}}}:
      +k = Sp.Tree.count(rest)
      (cells, (keeps, (W.moves.snoc(j, lo, hi, m, h, at, m, at, mv, (%Equal.sym(Nat, Nat.add(j, at), i, e) : Sm.Moved(lo, hi, m, Nt.Mem.get(h, _), Nt.Mem.get(m, _)); w : Sm.Moved(lo, hi, m, Nt.Mem.get(h, Nat.add(j, at)), Nt.Mem.get(m, Nat.add(j, at))))),
        (same, (fit, (left,
          (Equal.cong(Nat, Nat, n => 1n+n, Nat.add(j, at), i, e), (Equal.trans(Nat, Nat.add(k, 1n+i), 1n+Nat.add(k, i), top, K.add.succ(k, i), n), (all, (r, (hq, (hz, (hx, (pq, pz))))))))))))))
    case Zone{_, _, _, _, _, _, _, _, _, _} Sp.Tree.con{_, _} Nil{} Tuple{_, Tuple{_, Tuple{_, Tuple{g, _}}}}:
      match g:
    case Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl, +km} Sp.Tree.nil{} +es0 Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{n, _}}}}}}}}:
      none(Inv(Zone{lo, hi, at, base, ens, new, old, xs, fl, km}, Phase{h, m, top, ns, 1n+i, 1n+j, Sp.Tree.nil{}, So.Flags.tail(es0), zs}), i, top, n, lt)
    case Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl, +km} Sp.Tree.leaf{_} +es0 Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{n, _}}}}}}}}:
      none(Inv(Zone{lo, hi, at, base, ens, new, old, xs, fl, km}, Phase{h, m, top, ns, 1n+i, 1n+j, Sp.Tree.nil{}, So.Flags.tail(es0), zs}), i, top, n, lt)
    case Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl, +km} Sp.Tree.cell{_, _, _} +es0 Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{n, _}}}}}}}}:
      none(Inv(Zone{lo, hi, at, base, ens, new, old, xs, fl, km}, Phase{h, m, top, ns, 1n+i, 1n+j, Sp.Tree.nil{}, So.Flags.tail(es0), zs}), i, top, n, lt)

# a write past all cells but the new ones
def keeps.past(+lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, +m: List<&2, Nt.Wd>, +old: List<&2, Sp.Spot>, +vs: List<&2, Nt.Wd>, +i: Nat, +fo: Sp.And(Sp.Le(hi, at), Sm.Spots.far(old, lo, hi, at, ens)), four: Sp.Le(4n, i), le: Sp.Le(at, i), up: Sp.Le(Nat.add(List.length(&2, Nt.Wd, vs), i), ens)) ->
  Hp.Keeps(m, Nil{}, old, Nt.Mem.put(vs, m, i), Nil{}, old):
  Hp.put(m, Nil{}, old, vs, i, four, Unit{}, Sm.far.apart(old, lo, hi, at, ens, L.snd(Sp.Le(hi, at), Sm.Spots.far(old, lo, hi, at, ens), fo), i, List.length(&2, Nt.Wd, vs), le, up))

def kept.past(+lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +old: List<&2, Sp.Spot>, +fl: Lws.Low, +km: List<&2, Nt.Wd>, +vs: List<&2, Nt.Wd>, +i: Nat, +fo: Sp.And(Sp.Le(hi, at), Sm.Spots.far(old, lo, hi, at, ens)), +four: Sp.Le(4n, i), le: Sp.Le(at, i),
  up: Sp.Le(Nat.add(List.length(&2, Nt.Wd, vs), i), ens), +ov: Sp.Le(Lws.Low.over(fl), i), k: Kept(h, old, m, fl, km)) -> Kept(h, old, Nt.Mem.put(vs, m, i), fl, km):
  (keeps, (f, same)) = k
  +kp = keeps.past(lo, hi, at, ens, m, old, vs, i, fo, four, le, up)
  (Hp.keeps.trans(h, Nil{}, old, m, Nil{}, old, Nt.Mem.put(vs, m, i), Nil{}, old, keeps, kp),
    (Lws.put(vs, m, i, fl, ov, f), same.on(old, km, m, Nt.Mem.put(vs, m, i), same, kp)))

# the word c of those that wait becomes v: its cell has moved early
def early(z: Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fine: Zone.fine(z), +inv: Inv(z, Phase{h, m, top, ns, i, j, q, es, zs}), +v: Nt.Wd,
  +lt: Sp.Le(1n+Nat.add(c, i), top), +w: So.Early(Zone.lo(z), Zone.hi(z), m, Nt.Mem.get(h, Nat.add(c, i)), v)) -> Inv(z, Phase{h, Nt.Wds.set(m, Nat.add(c, i), v), top, ns, i, j, q, So.Flags.set(es, c), zs}):
  match z fine inv:
    case Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl, +km} Tuple{Tuple{four, ov}, Tuple{fn, Tuple{fo, _}}} Tuple{cells, Tuple{keeps, Tuple{mv, Tuple{same, Tuple{fit, Tuple{left, Tuple{e, Tuple{n, rest}}}}}}}}:
      +b = Nat.add(c, i)
      +m2 = Nt.Wds.set(m, b, v)
      +ord = order(lo, hi, at, ens, i, j, new, old, four, fn, fo, e)
      +ib = L.le.up(c, i)
      +o1 = K.le.trans(4n, i, b, L.fst(Sp.Le(4n, i), Sp.And(Sp.Le(hi, i), Sp.Le(at, i)), ord), ib)
      +o2 = K.le.trans(hi, i, b, L.fst(Sp.Le(hi, i), Sp.Le(at, i), L.snd(Sp.Le(4n, i), Sp.And(Sp.Le(hi, i), Sp.Le(at, i)), ord)), ib)
      +o3 = K.le.trans(at, i, b, L.snd(Sp.Le(hi, i), Sp.Le(at, i), L.snd(Sp.Le(4n, i), Sp.And(Sp.Le(hi, i), Sp.Le(at, i)), ord)), ib)
      +bt = K.le.trans(b, 1n+b, top, K.le.succ(b, b, K.le.refl(b)), lt)
      +to = {(%Equal.sym(Nat, Nat.add(j, at), i, e) : Sp.Le(_, b); ib) : Sp.Le(Nat.add(j, at), b)}
      +mv2 = W.moves.words(j, lo, hi, m2, h, at, m, at, h, at, m2, at, {==}, M.words.low(j, m, b, v, at, to), Mk.moves.put(j, lo, hi, m, h, at, m, at, [v], b, o2, mv))
      (Mk.cells.put(new, lo, hi, m, h, ns, [v], b, Nil{}, base, top, ns, fn, o2, K.le.trans(hi, b, top, o2, bt), fit, Kp.more.refl(ns), cells),
        (kept.past(lo, hi, at, ens, h, m, old, fl, km, [v], b, fo, o1, o3, K.le.trans(1n+b, top, ens, lt, K.le.trans(top, Nat.add(Mk.Left(new, m), top), ens, L.le.up(Mk.Left(new, m), top), left)), K.le.trans(Lws.Low.over(fl), lo, b, ov, K.le.trans(lo, hi, b, Wr.fit.le(new, lo, hi, fn), o2)), keeps),
          (mv2,
            (So.soon.early(q, es, c, lo, hi, m2, h, m, i, v, So.early.put(lo, hi, m, Nt.Mem.get(h, b), v, [v], b, o2, w), So.soon.put(q, es, lo, hi, m, h, m, i, [v], b, o2, same)),
              (fit, ((%Equal.sym(Nat, Mk.Left(new, m2), Mk.Left(new, m), Mk.left.put(new, lo, hi, m, [v], b, fn, o2)) : Sp.Le(Nat.add(_, top), ens); left : Sp.Le(Nat.add(Mk.Left(new, m2), top), ens)),
                  (e, (n, rest))))))))
