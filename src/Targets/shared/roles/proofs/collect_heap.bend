# roles: the memory before and after a collection of a role
# =========================================================
#
# The roots of a role are some words, the one of Reg.next, and the values of the slots. They go past the cells, in that
# order (collect_run.bend), and come back after the collection.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_list.bend as Li
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/gc_kept.bend as Ke
import ../../../../Compiler/Runtime/proofs/gc_olds.bend as Gw
import ../../../../Compiler/Runtime/proofs/gc_copy.bend as Cp
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/arr_heap.bend as Ah
import ./slots_table.bend as T
import ./collect_run.bend as Cr

def Ws() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Sp.Spot>

# Before
# ------

# the roots: the trees xs, the one of Reg.next, and those of the slots
def Roots(+xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree) -> Sp.Tree:
  Li.Tree.app(xs, Sp.Tree.con{z, vs})

# no cell has a word from top on
def Past(+new: Spots(), +old: Spots(), +top: Nat) -> Data:
  Sp.And(Hp.Ex(Nat, lo => Hp.Ex(Nat, hi => Sp.And(Sp.Spots.fit(new, lo, hi), Sp.Le(hi, top)))), Hp.Ex(Nat, lo => Hp.Ex(Nat, b => Sp.Spots.aged(old, lo, top, b))))

def past.at(+new: Spots(), +old: Spots(), +top: Nat, h: Past(new, old, top), +a: Nat, +n: Nat, +le: Sp.Le(top, a)) -> Sp.And(Hp.Spots.apart(new, a, n), Hp.Spots.apart(old, a, n)):
  ((+lo, (+hi, (f, ht))), (+l2, (+b, g))) = h
  (Hp.apart.above(new, lo, hi, f, a, n, K.le.trans(hi, top, a, ht, le)), Wr.aged.above(old, l2, top, b, g, a, n, le))

def past.put(+m: Ws(), +new: Spots(), +old: Spots(), +vs: Ws(), +a: Nat, +low: Sp.Le(4n, a), h: Sp.And(Hp.Spots.apart(new, a, Nv.Wds.length(vs)), Hp.Spots.apart(old, a, Nv.Wds.length(vs)))) -> Hp.Keeps(m, new, old, Nt.Mem.put(vs, m, a), new, old):
  (n, o) = h
  Hp.put(m, new, old, vs, a, low, n, o)

# the memory with all roots from top on
def Rooted(+m: Ws(), +ws: Ws(), +w: Nt.Wd, +n: Nat, +top: Nat, +v: Nat, +u: Nat) -> Ws():
  Cr.Saved(Nt.Mem.put(ws, m, top), w, Nat.add(n, top), v, u)

# what was before the cells is as it was
def rooted.low(+k: Nat, +b: Nat, +m: Ws(), +ws: Ws(), +w: Nt.Wd, +n: Nat, +top: Nat, +v: Nat, +u: Nat, +le: Sp.Le(Nat.add(k, b), top)) -> {Hp.Mem.words(k, Rooted(m, ws, w, n, top, v, u), b) == Hp.Mem.words(k, m, b) : Ws()}:
  +m1 = Nt.Mem.put(ws, m, top)
  +p = Nat.add(n, top)
  +m2 = Nt.Wds.set(m1, p, w)
  +lp = K.le.trans(Nat.add(k, b), top, p, le, L.le.up(n, top))
  Equal.trans(Ws(), Hp.Mem.words(k, Rooted(m, ws, w, n, top, v, u), b), Hp.Mem.words(k, m2, b), Hp.Mem.words(k, m, b), M.put.low(Hp.Mem.words(u, m2, v), k, m2, 1n+p, b, K.le.trans(Nat.add(k, b), p, 1n+p, lp, L.le.up(1n, p))),
    Equal.trans(Ws(), Hp.Mem.words(k, m2, b), Hp.Mem.words(k, m1, b), Hp.Mem.words(k, m, b), M.words.low(k, m1, p, w, b, lp), M.put.low(ws, k, m, top, b, le)))

def rooted.words(+m: Ws(), +ws: Ws(), +w: Nt.Wd, +n: Nat, +len: {Nv.Wds.length(ws) == n : Nat}, +top: Nat, +v: Nat, +u: Nat) -> {Hp.Mem.words(n, Rooted(m, ws, w, n, top, v, u), top) == ws : Ws()}:
  +m1 = Nt.Mem.put(ws, m, top)
  +p = Nat.add(n, top)
  +m2 = Nt.Wds.set(m1, p, w)
  Equal.trans(Ws(), Hp.Mem.words(n, Rooted(m, ws, w, n, top, v, u), top), Hp.Mem.words(n, m2, top), ws, M.put.low(Hp.Mem.words(u, m2, v), n, m2, 1n+p, top, L.le.up(1n, p)),
    Equal.trans(Ws(), Hp.Mem.words(n, m2, top), Hp.Mem.words(n, m1, top), ws, M.words.low(n, m1, p, w, top, K.le.refl(p)), (%len : {Hp.Mem.words(_, m1, top) == ws : Ws()}; Hp.put.words(ws, m, top))))

def rooted.next(+m: Ws(), +ws: Ws(), +w: Nt.Wd, +n: Nat, +top: Nat, +v: Nat, +u: Nat) -> {Nt.Mem.get(Rooted(m, ws, w, n, top, v, u), Nat.add(n, top)) == w : Nt.Wd}:
  +m1 = Nt.Mem.put(ws, m, top)
  +p = Nat.add(n, top)
  +m2 = Nt.Wds.set(m1, p, w)
  Equal.trans(Nt.Wd, Nt.Mem.get(Rooted(m, ws, w, n, top, v, u), p), Nt.Mem.get(m2, p), w, M.get.low(Hp.Mem.words(u, m2, v), m2, 1n+p, p, K.le.refl(1n+p)), M.get.same(m1, p, w))

def rooted.values(+m: Ws(), +ws: Ws(), +w: Nt.Wd, +n: Nat, +top: Nat, +v: Nat, +u: Nat, +le: Sp.Le(Nat.add(u, v), top)) -> {Hp.Mem.words(u, Rooted(m, ws, w, n, top, v, u), 1n+Nat.add(n, top)) == Hp.Mem.words(u, m, v) : Ws()}:
  +m1 = Nt.Mem.put(ws, m, top)
  +p = Nat.add(n, top)
  +m2 = Nt.Wds.set(m1, p, w)
  Equal.trans(Ws(), Hp.Mem.words(u, Rooted(m, ws, w, n, top, v, u), 1n+p), Hp.Mem.words(u, m2, v), Hp.Mem.words(u, m, v), Li.words.put(u, m2, v, m2, 1n+p),
    Equal.trans(Ws(), Hp.Mem.words(u, m2, v), Hp.Mem.words(u, m1, v), Hp.Mem.words(u, m, v), M.words.low(u, m1, p, w, v, K.le.trans(Nat.add(u, v), top, p, le, L.le.up(n, top))), M.put.low(ws, u, m, top, v, le)))

# LEMMA: the roots hold their trees there
def rooted.holds(+m: Ws(), +new: Spots(), +old: Spots(), +ws: Ws(), +w: Nt.Wd, +top: Nat, +v: Nat, +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +hx: Sp.Holds.all(xs, m, new, old, ws), +hz: Sp.Holds(z, m, new, old, w), +hv: Sp.Holds.list(vs, m, new, old, v),
  +four: Sp.Le(4n, top), +le: Sp.Le(Nat.add(Sp.Tree.count(vs), v), top), +past: Past(new, old, top)) -> Sp.Holds.list(Roots(xs, z, vs), Rooted(m, ws, w, Sp.Tree.count(xs), top, v, Sp.Tree.count(vs)), new, old, top):
  +n = Sp.Tree.count(xs)
  +u = Sp.Tree.count(vs)
  +p = Nat.add(n, top)
  +m1 = Nt.Mem.put(ws, m, top)
  +m2 = Nt.Wds.set(m1, p, w)
  +m3 = Rooted(m, ws, w, n, top, v, u)
  +tp = L.le.up(n, top)
  +t1 = K.le.trans(top, p, 1n+p, tp, L.le.up(1n, p))
  +k1 = past.put(m, new, old, ws, top, four, past.at(new, old, top, past, top, Nv.Wds.length(ws), K.le.refl(top)))
  +k2 = past.put(m1, new, old, [w], p, K.le.trans(4n, top, p, four, tp), past.at(new, old, top, past, p, 1n, tp))
  +k3 = past.put(m2, new, old, Hp.Mem.words(u, m2, v), 1n+p, K.le.trans(4n, top, 1n+p, four, t1), past.at(new, old, top, past, 1n+p, Nv.Wds.length(Hp.Mem.words(u, m2, v)), t1))
  +kp = {Hp.keeps.trans(m, new, old, m2, new, old, m3, new, old, Hp.keeps.trans(m, new, old, m1, new, old, m2, new, old, k1, k2), k3) : Hp.Keeps(m, new, old, m3, new, old)}
  +en = Hp.holds.count(xs, m, new, old, ws, hx)
  Li.holds.app(xs, Sp.Tree.con{z, vs}, m3, new, old, top, p, {==},
    Hp.holds.words(xs, m3, new, old, top, (%Equal.sym(Ws(), Hp.Mem.words(n, m3, top), ws, rooted.words(m, ws, w, n, en, top, v, u)) : Sp.Holds.all(xs, m3, new, old, _); Hp.keep.all(xs, m, new, old, m3, new, old, kp, ws, hx))),
    ((%Equal.sym(Nt.Wd, Nt.Mem.get(m3, p), w, rooted.next(m, ws, w, n, top, v, u)) : Sp.Holds(z, m3, new, old, _); Hp.keep(z, m, new, old, m3, new, old, kp, w, hz)),
      Li.list.put(vs, m, new, old, v, m3, new, old, 1n+p, kp, rooted.values(m, ws, w, n, top, v, u, le), hv)))

# After
# -----

# the roots stand for what they stood for, and hold it: from b on, then at p, then past it
def Split(+xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +m: Ws(), +cs: Spots(), +b: Nat, +p: Nat) -> Data:
  Hp.Ex(Sp.Tree, xs2 => Hp.Ex(Sp.Tree, z2 => Hp.Ex(Sp.Tree, vs2 => Sp.And(Ke.Sims(xs, xs2, ds, es), Sp.And(Ke.Sims(z, z2, ds, es), Sp.And(Ke.Sims(vs, vs2, ds, es),
    Sp.And(Sp.Holds.list(xs2, m, Nil{}, cs, b), Sp.And(Sp.Holds(z2, m, Nil{}, cs, Nt.Mem.get(m, p)), Sp.Holds.list(vs2, m, Nil{}, cs, 1n+p)))))))))

def split.con(+x: Sp.Tree, +y: Sp.Tree, +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +m: Ws(), +cs: Spots(), +b: Nat, +p: Nat, s: Ke.Sims(x, y, ds, es), h: Sp.Holds(y, m, Nil{}, cs, Nt.Mem.get(m, b)), g: Split(xs, z, vs, ds, es, m, cs, 1n+b, p)) ->
  Split(Sp.Tree.con{x, xs}, z, vs, ds, es, m, cs, b, p):
  (+xs2, (+z2, (+vs2, (sx, (sz, (sv, (hx, more))))))) = g
  (Sp.Tree.con{y, xs2}, (z2, (vs2, ((s, sx), (sz, (sv, ((h, hx), more)))))))

def Listed(xs: Sp.Tree) -> Data:
  match xs:
    case Sp.Tree.con{_, rest}:
      Listed(rest)
    case Sp.Tree.nil{}:
      Unit
    case Sp.Tree.leaf{_}:
      Empty
    case Sp.Tree.cell{_, _, _}:
      Empty

def listed.of(xs: Sp.Tree, +m: Ws(), +new: Spots(), +old: Spots(), ws: Ws(), h: Sp.Holds.all(xs, m, new, old, ws)) -> Listed(xs):
  match xs ws h:
    case Sp.Tree.con{_, +rest} Con{_, +more} Tuple{_, g}:
      listed.of(rest, m, new, old, more, g)
    case Sp.Tree.nil{} _ _:
      Unit{}
    case Sp.Tree.con{_, _} Nil{} e:
      match e:
    case Sp.Tree.leaf{_} Nil{} e:
      match e:
    case Sp.Tree.leaf{_} Con{_, _} e:
      match e:
    case Sp.Tree.cell{_, _, _} Nil{} e:
      match e:
    case Sp.Tree.cell{_, _, _} Con{_, _} e:
      match e:

def split(xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, ys: Sp.Tree, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, l: Listed(xs), s: Ke.Sims(Roots(xs, z, vs), ys, ds, es), +m: Ws(), +cs: Spots(), +b: Nat, h: Sp.Holds.list(ys, m, Nil{}, cs, b)) ->
  Split(xs, z, vs, ds, es, m, cs, b, Nat.add(Sp.Tree.count(xs), b)):
  match xs ys l s h:
    case Sp.Tree.nil{} Sp.Tree.con{+z2, +vs2} _ Tuple{sz, sv} Tuple{hz, hv}:
      (Sp.Tree.nil{}, (z2, (vs2, (Unit{}, (sz, (sv, (Unit{}, (hz, hv))))))))
    case Sp.Tree.con{+x, +rest} Sp.Tree.con{+y, +more} l1 Tuple{sx, s1} Tuple{hx, h1}:
      %K.add.succ(Sp.Tree.count(rest), b) : Split(Sp.Tree.con{x, rest}, z, vs, ds, es, m, cs, b, _)
      split.con(x, y, rest, z, vs, ds, es, m, cs, b, Nat.add(Sp.Tree.count(rest), 1n+b), sx, hx, split(rest, z, vs, more, ds, es, l1, s1, m, cs, 1n+b, h1))
    case Sp.Tree.nil{} Sp.Tree.nil{} _ s0 _:
      match s0:
    case Sp.Tree.nil{} Sp.Tree.leaf{_} _ s0 _:
      match s0:
    case Sp.Tree.nil{} Sp.Tree.cell{_, _, _} _ s0 _:
      match s0:
    case Sp.Tree.con{_, _} Sp.Tree.nil{} _ s0 _:
      match s0:
    case Sp.Tree.con{_, _} Sp.Tree.leaf{_} _ s0 _:
      match s0:
    case Sp.Tree.con{_, _} Sp.Tree.cell{_, _, _} _ s0 _:
      match s0:
    case Sp.Tree.leaf{_} _ l0 _ _:
      match l0:
    case Sp.Tree.cell{_, _, _} _ l0 _ _:
      match l0:

# LEMMA: a list that is not at the values stays when they come back, and the values hold what their copy did
def Back(+m: Ws(), +p: Nat, +v: Nat, +u: Nat) -> Ws():
  Cr.Loaded(m, p, v, u)

def back.keeps(+m: Ws(), +cs: Spots(), +p: Nat, +v: Nat, +u: Nat, +four: Sp.Le(4n, v), ap: Hp.Spots.apart(cs, v, Nv.Wds.length(Hp.Mem.words(u, m, 1n+p)))) -> Hp.Keeps(m, Nil{}, cs, Back(m, p, v, u), Nil{}, cs):
  Hp.put(m, Nil{}, cs, Hp.Mem.words(u, m, 1n+p), v, four, Unit{}, ap)

def back.high(+k: Nat, +a: Nat, +m: Ws(), +p: Nat, +v: Nat, +u: Nat, +le: Sp.Le(Nat.add(u, v), a)) -> {Hp.Mem.words(k, Back(m, p, v, u), a) == Hp.Mem.words(k, m, a) : Ws()}:
  +vs = Hp.Mem.words(u, m, 1n+p)
  M.put.high(vs, k, m, v, a, (%Equal.sym(Nat, M.len(vs), u, Li.len.words(u, m, 1n+p)) : Sp.Le(Nat.add(_, v), a); le))

def back.low(+k: Nat, +a: Nat, +m: Ws(), +p: Nat, +v: Nat, +u: Nat, +le: Sp.Le(Nat.add(k, a), v)) -> {Hp.Mem.words(k, Back(m, p, v, u), a) == Hp.Mem.words(k, m, a) : Ws()}:
  M.put.low(Hp.Mem.words(u, m, 1n+p), k, m, v, a, le)

# what a role has after it: the words from b on, w for Reg.next, and the values at v
def After(+xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +m: Ws(), +cs: Spots(), +b: Nat, +w: Nt.Wd, +v: Nat) -> Data:
  Hp.Ex(Sp.Tree, xs2 => Hp.Ex(Sp.Tree, z2 => Hp.Ex(Sp.Tree, vs2 => Sp.And(Ke.Sims(xs, xs2, ds, es), Sp.And(Ke.Sims(z, z2, ds, es), Sp.And(Ke.Sims(vs, vs2, ds, es),
    Sp.And(Sp.Holds.list(xs2, m, Nil{}, cs, b), Sp.And(Sp.Holds(z2, m, Nil{}, cs, w), Sp.Holds.list(vs2, m, Nil{}, cs, v)))))))))

def after.of(+xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +m: Ws(), +cs: Spots(), +b: Nat, +p: Nat, +v: Nat, +u: Nat, +eu: {Sp.Tree.count(vs) == u : Nat}, +kp: Hp.Keeps(m, Nil{}, cs, Back(m, p, v, u), Nil{}, cs), +le: Sp.Le(Nat.add(u, v), b), s: Split(xs, z, vs, ds, es, m, cs, b, p)) ->
  After(xs, z, vs, ds, es, Back(m, p, v, u), cs, b, Nt.Mem.get(m, p), v):
  (+xs2, (+z2, (+vs2, (sx, (sz, (+sv, (hx, (hz, hv)))))))) = s
  +m3 = Back(m, p, v, u)
  +e2 = {Equal.trans(Nat, Sp.Tree.count(vs2), Sp.Tree.count(vs), u, Gw.sims.count(vs, vs2, ds, es, sv), eu) : {Sp.Tree.count(vs2) == u : Nat}}
  (xs2, (z2, (vs2, (sx, (sz, (sv, (Hp.keep.list(xs2, m, Nil{}, cs, m3, Nil{}, cs, kp, b, back.high(Sp.Tree.count(xs2), b, m, p, v, u, le), hx), (Hp.keep(z2, m, Nil{}, cs, m3, Nil{}, cs, kp, Nt.Mem.get(m, p), hz),
    Li.list.put(vs2, m, Nil{}, cs, 1n+p, m3, Nil{}, cs, v, kp, (%Equal.sym(Nat, Sp.Tree.count(vs2), u, e2) : {Hp.Mem.words(_, m3, v) == Hp.Mem.words(_, m, 1n+p) : Ws()}; Li.words.put(u, m, 1n+p, m, v)), hv)))))))))

# The words before the cells
# --------------------------

def low.one(+a: Nat, +m: Ws(), +n: Ws(), h: Ah.Low(1n+a, m, n)) -> {Nt.Mem.get(n, 2n+a) == Nt.Mem.get(m, 2n+a) : Nt.Wd}:
  (e, _) = h
  e

# a collection keeps them (gc_tidy.bend)
def low.words(k: Nat, +a: Nat, +q: Nat, +m: Ws(), +n: Ws(), +le: Sp.Le(Nat.add(k, a), q), +h: Ah.Low(q, m, n)) -> {Hp.Mem.words(k, n, 2n+a) == Hp.Mem.words(k, m, 2n+a) : Ws()}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +d = Nat.sub(q, 1n+a)
      +e = {Equal.trans(Nat, Nat.add(d, 1n+a), Nat.add(1n+a, d), q, K.add.comm(d, 1n+a), K.le.sub(1n+a, q, K.le.trans(1n+a, 1n+Nat.add(p, a), q, L.le.up(p, a), le))) : {Nat.add(d, 1n+a) == q : Nat}}
      M.words.eq(Nt.Mem.get(n, 2n+a), Nt.Mem.get(m, 2n+a), Hp.Mem.words(p, n, 3n+a), Hp.Mem.words(p, m, 3n+a), low.one(a, m, n, Ah.low.drop(d, 1n+a, m, n, (%Equal.sym(Nat, Nat.add(d, 1n+a), q, e) : Ah.Low(_, m, n); h))),
        low.words(p, 1n+a, q, m, n, (%Equal.sym(Nat, Nat.add(p, 1n+a), 1n+Nat.add(p, a), K.add.succ(p, a)) : Sp.Le(_, q); le), h))

# The table
# ---------

# the slots with the values that the memory has from v on
def Moved(xs: T.Slots(), +m: Ws(), +v: Nat) -> T.Slots():
  match xs:
    case Nil{}:
      Nil{}
    case Con{None{}, rest}:
      Con{None{}, Moved(rest, m, 1n+v)}
    case Con{Some{T.Full{t, _}}, rest}:
      Con{Some{T.Full{t, Nt.Mem.get(m, v)}}, Moved(rest, m, 1n+v)}

def moved.len(xs: T.Slots(), +m: Ws(), +v: Nat) -> {T.Len(Moved(xs, m, v)) == T.Len(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{None{}, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, T.Len(Moved(rest, m, 1n+v)), T.Len(rest), moved.len(rest, m, 1n+v))
    case Con{Some{T.Full{_, _}}, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, T.Len(Moved(rest, m, 1n+v)), T.Len(rest), moved.len(rest, m, 1n+v))

def head.eq(+k: Nat, +m: Ws(), +n: Ws(), +s: Nat, e: {Hp.Mem.words(1n+k, n, s) == Hp.Mem.words(1n+k, m, s) : Ws()}) -> {Nt.Mem.get(n, s) == Nt.Mem.get(m, s) : Nt.Wd}:
  Equal.cong(Ws(), Nt.Wd, ws => Nt.Mem.get(ws, 0n), Hp.Mem.words(1n+k, n, s), Hp.Mem.words(1n+k, m, s), e)

def tail.eq(+k: Nat, +m: Ws(), +n: Ws(), +s: Nat, e: {Hp.Mem.words(1n+k, n, s) == Hp.Mem.words(1n+k, m, s) : Ws()}) -> {Hp.Mem.words(k, n, 1n+s) == Hp.Mem.words(k, m, 1n+s) : Ws()}:
  Equal.cong(Ws(), Ws(), ws => Kp.tail(ws), Hp.Mem.words(1n+k, n, s), Hp.Mem.words(1n+k, m, s), e)

# LEMMA: a memory with the same states has the same slots, with the values that it has
def moved.has(xs: T.Slots(), +m: Ws(), +n: Ws(), +s: Nat, +v: Nat, +e: {Hp.Mem.words(T.Len(xs), n, s) == Hp.Mem.words(T.Len(xs), m, s) : Ws()}, h: T.Has(xs, m, s, v)) -> T.Has(Moved(xs, n, v), n, s, v):
  match xs e h:
    case Nil{} _ _:
      Unit{}
    case Con{None{}, +rest} +e Tuple{h, g}:
      (Equal.trans(Nt.Wd, Nt.Mem.get(n, s), Nt.Mem.get(m, s), Nt.Wd.num{0n}, head.eq(T.Len(rest), m, n, s, e), h), moved.has(rest, m, n, 1n+s, 1n+v, tail.eq(T.Len(rest), m, n, s, e), g))
    case Con{Some{T.Full{+t, _}}, +rest} +e Tuple{Tuple{h, _}, g}:
      ((Equal.trans(Nt.Wd, Nt.Mem.get(n, s), Nt.Mem.get(m, s), Nt.Wd.num{1n+t}, head.eq(T.Len(rest), m, n, s, e), h), {==}), moved.has(rest, m, n, 1n+s, 1n+v, tail.eq(T.Len(rest), m, n, s, e), g))
