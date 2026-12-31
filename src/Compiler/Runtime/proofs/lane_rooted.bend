# collector of a lane: the roots of Rt.collect in the memory
# ==========================================================
#
# The code writes the number of frames at w, the words ws at at, and the frames behind them. Then the roots at at hold the trees of the words and of the frames, and no
# cell has changed.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ../impl.bend as Rt
import ../lanes.bend as Rl
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./gc_words.bend as Wo
import ./gc_sim.bend as Sm
import ./gc_list.bend as Li
import ./gc_copy.bend as Cp
import ./gc_went.bend as Gw
import ./lane_shown.bend as Sh
import ./lane_hold.bend as H
import ./lane_code.bend as Lc
import ./lane_collect.bend as C

def Spots() -> Data:
  List<&2, Sp.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

# Trees and words
# ---------------

def all.count(xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), ws: Words(), h: C.Sees.all(xs, m, new, old, ks, ws)) -> {Nv.Wds.length(ws) == Sp.Tree.count(xs) : Nat}:
  match xs ws h:
    case Sp.Tree.nil{} Nil{} _:
      {==}
    case Sp.Tree.con{_, +rest} Con{_, +more} Tuple{_, t}:
      Equal.cong(Nat, Nat, n => 1n+n, Nv.Wds.length(more), Sp.Tree.count(rest), all.count(rest, m, new, old, ks, more, t))
    case Sp.Tree.nil{} Con{_, _} g:
      match g:
    case Sp.Tree.con{_, _} Nil{} g:
      match g:
    case Sp.Tree.leaf{_} _ g:
      match g:
    case Sp.Tree.cell{_, _, _} _ g:
      match g:

def all.lists(xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), ws: Words(), h: C.Sees.all(xs, m, new, old, ks, ws)) -> H.Lists(xs):
  match xs ws h:
    case Sp.Tree.nil{} Nil{} _:
      Unit{}
    case Sp.Tree.con{_, +rest} Con{_, +more} Tuple{_, t}:
      all.lists(rest, m, new, old, ks, more, t)
    case Sp.Tree.nil{} Con{_, _} g:
      match g:
    case Sp.Tree.con{_, _} Nil{} g:
      match g:
    case Sp.Tree.leaf{_} _ g:
      match g:
    case Sp.Tree.cell{_, _, _} _ g:
      match g:

# the words in another memory with the same cells
def all.hold(xs: Sp.Tree, +m: Words(), +n: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +s: H.Same(new, old, ks, m, n), ws: Words(), h: C.Sees.all(xs, m, new, old, ks, ws)) -> C.Sees.all(xs, n, new, old, ks, ws):
  match xs ws h:
    case Sp.Tree.nil{} Nil{} _:
      Unit{}
    case Sp.Tree.con{+x, +rest} Con{+w, +more} Tuple{g, t}:
      (H.hold(x, m, n, new, old, ks, s, Sp.At.word{w}, Sp.At.word{w}, {==}, g), all.hold(rest, m, n, new, old, ks, s, more, t))
    case Sp.Tree.nil{} Con{_, _} g:
      match g:
    case Sp.Tree.con{_, _} Nil{} g:
      match g:
    case Sp.Tree.leaf{_} _ g:
      match g:
    case Sp.Tree.cell{_, _, _} _ g:
      match g:

# the words ws are at a in m
def all.list(xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat, h: C.Sees.all(xs, m, new, old, ks, Hp.Mem.words(Sp.Tree.count(xs), m, a))) -> Sh.Sees.list(xs, m, new, old, ks, a):
  match xs h:
    case Sp.Tree.nil{} _:
      Unit{}
    case Sp.Tree.con{_, +rest} Tuple{g, t}:
      (g, all.list(rest, m, new, old, ks, 1n+a, t))
    case Sp.Tree.leaf{_} g:
      match g:
    case Sp.Tree.cell{_, _, _} g:
      match g:

def list.all(xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat, h: Sh.Sees.list(xs, m, new, old, ks, a)) -> C.Sees.all(xs, m, new, old, ks, Hp.Mem.words(Sp.Tree.count(xs), m, a)):
  match xs h:
    case Sp.Tree.nil{} _:
      Unit{}
    case Sp.Tree.con{_, +rest} Tuple{g, t}:
      (g, list.all(rest, m, new, old, ks, 1n+a, t))
    case Sp.Tree.leaf{_} g:
      match g:
    case Sp.Tree.cell{_, _, _} g:
      match g:

# the first ones of a list
def take.sees(k: Nat, zs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat, h: Sh.Sees.list(zs, m, new, old, ks, a)) -> Sh.Sees.list(C.take(k, zs), m, new, old, ks, a):
  match k zs h:
    case 1n+p Sp.Tree.con{_, +rest} Tuple{g, t}:
      (g, take.sees(p, rest, m, new, old, ks, 1n+a, t))
    case 0n Sp.Tree.con{_, _} _:
      Unit{}
    case 0n Sp.Tree.nil{} _:
      Unit{}
    case 1n+_ Sp.Tree.nil{} _:
      Unit{}
    case _ Sp.Tree.leaf{_} g:
      match g:
    case _ Sp.Tree.cell{_, _, _} g:
      match g:

def take.count(k: Nat, zs: Sp.Tree, le: Sp.Le(k, Sp.Tree.count(zs))) -> {Sp.Tree.count(C.take(k, zs)) == k : Nat}:
  match k zs:
    case 0n Sp.Tree.con{_, _}:
      {==}
    case 0n Sp.Tree.nil{}:
      {==}
    case 0n Sp.Tree.leaf{_}:
      {==}
    case 0n Sp.Tree.cell{_, _, _}:
      {==}
    case 1n+(+p) Sp.Tree.con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Sp.Tree.count(C.take(p, rest)), p, take.count(p, rest, le))
    case 1n+(+p) Sp.Tree.nil{}:
      K.ff({0n == 1n+p : Nat}, le)
    case 1n+(+p) Sp.Tree.leaf{_}:
      K.ff({0n == 1n+p : Nat}, le)
    case 1n+(+p) Sp.Tree.cell{_, _, _}:
      K.ff({0n == 1n+p : Nat}, le)

def take.lists(k: Nat, zs: Sp.Tree) -> H.Lists(C.take(k, zs)):
  match k zs:
    case 1n+p Sp.Tree.con{_, +rest}:
      take.lists(p, rest)
    case 0n Sp.Tree.con{_, _}:
      Unit{}
    case _ Sp.Tree.nil{}:
      Unit{}
    case _ Sp.Tree.leaf{_}:
      Unit{}
    case _ Sp.Tree.cell{_, _, _}:
      Unit{}

# Writes past or before the cells
# -------------------------------

def aged.below(ps: Spots(), +lo: Nat, +hi: Nat, +b: Nat, h: Sp.Spots.aged(ps, lo, hi, b), +a: Nat, +n: Nat, +le: Sp.Le(Nat.add(n, a), lo)) -> Hp.Spots.apart(ps, a, n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+c, 0n}, +rest} Tuple{_, Tuple{_, +f}}:
      (Inl{K.le.trans(Nat.add(n, a), lo, c, le, Wr.fit.le(rest, lo, c, f))}, Hp.apart.below(rest, lo, c, f, a, n, le))
    case Con{Sp.Spot{+c, 1n+_}, +rest} Tuple{_, +f}:
      (Inl{K.le.trans(Nat.add(n, a), lo, c, le, Wr.aged.le(rest, lo, c, b, f))}, aged.below(rest, lo, c, b, f, a, n, le))

def apart.one(+c: Nat, +k: Nat, +a: Nat, +n: Nat, +b: Nat, +j: Nat, h: Sp.Alt(Sp.Le(Nat.add(n, a), c), Sp.Le(Nat.add(k, c), a)), +ab: Sp.Le(a, b), +le: Sp.Le(Nat.add(j, b), Nat.add(n, a))) -> Sp.Alt(Sp.Le(Nat.add(j, b), c), Sp.Le(Nat.add(k, c), b)):
  match h:
    case Inl{e}:
      Inl{K.le.trans(Nat.add(j, b), Nat.add(n, a), c, le, e)}
    case Inr{e}:
      Inr{K.le.trans(Nat.add(k, c), a, b, e, ab)}

# a part of the words from a on
def apart.part(ps: Spots(), +a: Nat, +n: Nat, +b: Nat, +j: Nat, h: Hp.Spots.apart(ps, a, n), +ab: Sp.Le(a, b), +le: Sp.Le(Nat.add(j, b), Nat.add(n, a))) -> Hp.Spots.apart(ps, b, j):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+c, +k}, +rest} Tuple{e, t}:
      (apart.one(c, k, a, n, b, j, e, ab, le), apart.part(rest, a, n, b, j, t, ab, le))

def same.new(+m: Words(), +n: Words(), +new: Spots(), +old: Spots(), h: Hp.Keeps(m, new, old, n, new, old)) -> Hp.Spots.same(new, m, n):
  (e, _) = h
  e

def same.join(+m: Words(), +n: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), a: Hp.Keeps(m, new, old, n, new, old), b: Hp.Spots.same(ks, m, n)) -> H.Same(new, old, ks, m, n):
  (e, (f, (_, (_, g)))) = a
  (e, (f, (b, g)))

def same.put(+m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +vs: Words(), +a: Nat, +four: Sp.Le(4n, a), an: Hp.Spots.apart(new, a, Nv.Wds.length(vs)), ao: Hp.Spots.apart(old, a, Nv.Wds.length(vs)), +ak: Hp.Spots.apart(ks, a, Nv.Wds.length(vs))) -> H.Same(new, old, ks, m, Nt.Mem.put(vs, m, a)):
  same.join(m, Nt.Mem.put(vs, m, a), new, old, ks, Hp.put(m, new, old, vs, a, four, an, ao), same.new(m, Nt.Mem.put(vs, m, a), ks, Nil{}, Hp.put(m, ks, Nil{}, vs, a, four, ak, Unit{})))

def same.trans(+new: Spots(), +old: Spots(), +ks: Spots(), +m: Words(), +n: Words(), +o: Words(), a: H.Same(new, old, ks, m, n), b: H.Same(new, old, ks, n, o)) -> H.Same(new, old, ks, m, o):
  (a1, (a2, (a3, a4))) = a
  (b1, (b2, (b3, b4))) = b
  (Kp.same.trans(new, m, n, o, a1, b1), (Kp.same.trans(old, m, n, o, a2, b2), (Kp.same.trans(ks, m, n, o, a3, b3), Equal.trans(Words(), Hp.Mem.words(2n, o, Rt.Bottom.frame()), Hp.Mem.words(2n, n, Rt.Bottom.frame()), Hp.Mem.words(2n, m, Rt.Bottom.frame()), b4, a4))))

def get.high(+vs: Words(), +m: Words(), +a: Nat, +b: Nat, +h: Sp.Le(Nat.add(M.len(vs), a), b)) -> {Nt.Mem.get(Nt.Mem.put(vs, m, a), b) == Nt.Mem.get(m, b) : Nt.Wd}:
  Equal.cong(Words(), Nt.Wd, ws => Nt.Mem.get(ws, 0n), Hp.Mem.words(1n, Nt.Mem.put(vs, m, a), b), Hp.Mem.words(1n, m, b), M.put.high(vs, 1n, m, a, b, h))

# The numbers
# -----------

# the frames are before the nursery, which goes from start to hp, and before the old space, which goes from o to at; the nursery ends before at too, and the memory never passes hi. There are n words and j frames
def Nums(+w: Nat, +start: Nat, +hp: Nat, +o: Nat, +at: Nat, +n: Nat, +j: Nat, +hi: Nat) -> Data:
  Sp.And(Sp.Le(4n, w), Sp.And(Sp.And(Sp.Le(Nat.add(Rl.Watch.back(), w), start), Sp.Le(Nat.add(Rl.Watch.back(), w), o)), Sp.And(Sp.And(Sp.Le(start, at), Sp.Le(hp, at)), Sp.And(Sp.Le(o, at), Sp.And(Sp.Le(j, 64n), Sp.Le(Nat.add(j, Nat.add(n, at)), hi))))))

# the memory with the roots, from m, whose word at w is not j yet
def Mem(+ws: Words(), +n: Nat, +m: Words(), +w: Nat, +j: Nat, +at: Nat) -> Words():
  Lc.Rooted(ws, n, Nt.Wds.set(m, w, Nt.Wd.num{j}), w, j, at)

def Cells(+new: Spots(), +old: Spots(), +ks: Spots(), +w: Nat, +start: Nat, +hp: Nat, +o: Nat, +at: Nat, +b: Nat, +hi: Nat) -> Data:
  Sp.And(Sp.Spots.fit(new, start, hp), Sp.And(Sp.Spots.aged(old, o, at, b), Sp.And(Hp.Spots.apart(ks, w, Rl.Watch.back()), Hp.Ex(Nat, z => Sm.Spots.far(ks, start, z, o, hi)))))

def far.apart(+ks: Spots(), +start: Nat, +o: Nat, +hi: Nat, h: Hp.Ex(Nat, z => Sm.Spots.far(ks, start, z, o, hi)), +a: Nat, +n: Nat, +le: Sp.Le(o, a), +up: Sp.Le(Nat.add(n, a), hi)) -> Hp.Spots.apart(ks, a, n):
  (+z, f) = h
  Sm.far.apart(ks, start, z, o, hi, f, a, n, le, up)

# LEMMA: no cell has changed
def rooted.same(+new: Spots(), +old: Spots(), +ks: Spots(), +ws: Words(), +n: Nat, +len: {Nv.Wds.length(ws) == n : Nat}, +m: Words(), +w: Nat, +j: Nat, +at: Nat, +start: Nat, +hp: Nat, +o: Nat, +b: Nat, +hi: Nat, +nums: Nums(w, start, hp, o, at, n, j, hi), +cells: Cells(new, old, ks, w, start, hp, o, at, b, hi)) ->
  H.Same(new, old, ks, m, Mem(ws, n, m, w, j, at)):
  (+four, ((+base, +bo), ((+sa, +ha), (+oa, (_, +top))))) = nums
  (+fn, (+fo, (+aw, +fk))) = cells
  +m1 = Nt.Wds.set(m, w, Nt.Wd.num{j})
  +mp = Nt.Mem.put(ws, m1, at)
  +vs = Hp.Mem.words(j, mp, 1n+w)
  +ws1 = {K.le.trans(1n+w, Nat.add(Rl.Watch.back(), w), start, L.le.right(1n, Rl.Watch.back(), w, {==}), base) : Sp.Le(1n+w, start)}
  +wo = {K.le.trans(1n+w, Nat.add(Rl.Watch.back(), w), o, L.le.right(1n, Rl.Watch.back(), w, {==}), bo) : Sp.Le(1n+w, o)}
  +wa = K.le.trans(1n+w, start, at, ws1, sa)
  +fa = K.le.trans(4n, w, at, four, K.le.trans(w, 1n+w, at, K.le.succ(w, w, K.le.refl(w)), wa))
  +na = Nat.add(n, at)
  +an = L.le.up(n, at)
  +up1 = K.le.trans(na, Nat.add(j, na), hi, L.le.up(j, na), top)
  +el = Li.len.words(j, mp, 1n+w)
  same.trans(new, old, ks, m, m1, Mem(ws, n, m, w, j, at),
    same.put(m, new, old, ks, [Nt.Wd.num{j}], w, four, Hp.apart.below(new, start, hp, fn, w, 1n, ws1), aged.below(old, o, at, b, fo, w, 1n, wo), apart.part(ks, w, Rl.Watch.back(), w, 1n, aw, K.le.refl(w), L.le.right(1n, Rl.Watch.back(), w, {==}))),
    same.trans(new, old, ks, m1, mp, Mem(ws, n, m, w, j, at),
      same.put(m1, new, old, ks, ws, at, fa, Hp.apart.above(new, start, hp, fn, at, Nv.Wds.length(ws), ha), Wr.aged.above(old, o, at, b, fo, at, Nv.Wds.length(ws), K.le.refl(at)), (%Equal.sym(Nat, Nv.Wds.length(ws), n, len) : Hp.Spots.apart(ks, at, _); far.apart(ks, start, o, hi, fk, at, n, oa, up1))),
      same.put(mp, new, old, ks, vs, na, K.le.trans(4n, at, na, fa, an), Hp.apart.above(new, start, hp, fn, na, Nv.Wds.length(vs), K.le.trans(hp, at, na, ha, an)), Wr.aged.above(old, o, at, b, fo, na, Nv.Wds.length(vs), an),
        (%Equal.sym(Nat, Nv.Wds.length(vs), j, el) : Hp.Spots.apart(ks, na, _); far.apart(ks, start, o, hi, fk, na, j, K.le.trans(o, at, na, oa, an), top)))))

# LEMMA: the words of the roots
def rooted.ws(+ws: Words(), +n: Nat, +len: {Nv.Wds.length(ws) == n : Nat}, +m: Words(), +w: Nat, +j: Nat, +at: Nat) -> {Hp.Mem.words(n, Mem(ws, n, m, w, j, at), at) == ws : Words()}:
  +m1 = Nt.Wds.set(m, w, Nt.Wd.num{j})
  +mp = Nt.Mem.put(ws, m1, at)
  Equal.trans(Words(), Hp.Mem.words(n, Mem(ws, n, m, w, j, at), at), Hp.Mem.words(n, mp, at), ws, M.put.low(Hp.Mem.words(j, mp, 1n+w), n, mp, Nat.add(n, at), at, K.le.refl(Nat.add(n, at))),
    (%len : {Hp.Mem.words(_, mp, at) == ws : Words()}; Hp.put.words(ws, m1, at)))

def watch.end(+w: Nat, +j: Nat, +start: Nat, +small: Sp.Le(j, 64n), +base: Sp.Le(Nat.add(Rl.Watch.back(), w), start)) -> Sp.Le(Nat.add(j, 1n+w), Nat.add(959n, w)):
  L.lin([w, j], L.P{L.V{1n}, L.P{L.C{1n}, L.V{0n}}}, L.P{L.C{959n}, L.V{0n}}, [L.F{L.V{1n}, L.C{64n}}], (small, Unit{}), {==})

def rooted.zs(+ws: Words(), +n: Nat, +m: Words(), +w: Nat, +j: Nat, +at: Nat, +le: Sp.Le(Nat.add(j, 1n+w), at)) -> {Hp.Mem.words(j, Mem(ws, n, m, w, j, at), Nat.add(n, at)) == Hp.Mem.words(j, m, 1n+w) : Words()}:
  +m1 = Nt.Wds.set(m, w, Nt.Wd.num{j})
  +mp = Nt.Mem.put(ws, m1, at)
  Equal.trans(Words(), Hp.Mem.words(j, Mem(ws, n, m, w, j, at), Nat.add(n, at)), Hp.Mem.words(j, mp, 1n+w), Hp.Mem.words(j, m, 1n+w), Li.words.put(j, mp, 1n+w, mp, Nat.add(n, at)),
    Equal.trans(Words(), Hp.Mem.words(j, mp, 1n+w), Hp.Mem.words(j, m1, 1n+w), Hp.Mem.words(j, m, 1n+w), M.put.low(ws, j, m1, at, 1n+w, le), M.words.high(j, m, w, Nt.Wd.num{j}, 1n+w, K.le.refl(1n+w))))

# LEMMA: the numbers
def rooted.marks(+ws: Words(), +n: Nat, +m: Words(), +w: Nat, +all: Nat, +x: Nat, +j: Nat, +at: Nat, +wa: Sp.Le(Nat.add(Rl.Watch.back(), w), at), marks: Lc.Marks(m, w, all, x)) -> Lc.Marks(Mem(ws, n, m, w, j, at), w, j, x):
  (_, hx) = marks
  +m1 = Nt.Wds.set(m, w, Nt.Wd.num{j})
  +mp = Nt.Mem.put(ws, m1, at)
  +vs = Hp.Mem.words(j, mp, 1n+w)
  +na = Nat.add(n, at)
  +q = Nat.add(959n, w)
  +w1 = K.le.trans(1n+w, Nat.add(Rl.Watch.back(), w), at, L.le.right(1n, Rl.Watch.back(), w, {==}), wa)
  +up = L.le.up(n, at)
  (Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Mem.put(vs, mp, na), w), Nt.Mem.get(mp, w), Nt.Wd.num{j}, M.get.low(vs, mp, na, w, K.le.trans(1n+w, at, na, w1, up)), Equal.trans(Nt.Wd, Nt.Mem.get(mp, w), Nt.Mem.get(m1, w), Nt.Wd.num{j}, M.get.low(ws, m1, at, w, w1), M.get.same(m, w, Nt.Wd.num{j}))),
    Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Mem.put(vs, mp, na), q), Nt.Mem.get(mp, q), Nt.Wd.num{x}, M.get.low(vs, mp, na, q, K.le.trans(1n+q, at, na, wa, up)),
      Equal.trans(Nt.Wd, Nt.Mem.get(mp, q), Nt.Mem.get(m1, q), Nt.Wd.num{x}, M.get.low(ws, m1, at, q, wa), Equal.trans(Nt.Wd, Nt.Mem.get(m1, q), Nt.Mem.get(m, q), Nt.Wd.num{x}, M.get.other(m, w, q, Nt.Wd.num{j}, M.ne.lt(w, q, L.le.right(1n, 959n, w, {==}))), hx))))

def sub.more(js: Spots(), +ks: Spots(), +p: Sp.Spot, h: Sh.Sub(js, ks)) -> Sh.Sub(js, Con{p, ks}):
  match js p h:
    case Nil{} _ _:
      Unit{}
    case Con{Sp.Spot{_, _}, +rest} Sp.Spot{+a, +n} Tuple{e, t}:
      (Inr{e}, sub.more(rest, ks, Sp.Spot{a, n}, t))

def sub.refl(ks: Spots()) -> Sh.Sub(ks, ks):
  match ks:
    case Nil{}:
      Unit{}
    case Con{Sp.Spot{+a, +n}, +rest}:
      (Inl{({==}, {==})}, sub.more(rest, rest, Sp.Spot{a, n}, sub.refl(rest)))

def marked.sub(+ks: Spots(), +w: Nat) -> Sh.Sub(ks, C.Marked(ks, w)):
  sub.more(ks, Con{Sp.Spot{Nat.add(959n, w), 1n}, ks}, Sp.Spot{w, 1n}, sub.more(ks, ks, Sp.Spot{Nat.add(959n, w), 1n}, sub.refl(ks)))

# LEMMA: the roots hold the trees, and shown cells with the two numbers among them
def rooted.sees(+new: Spots(), +old: Spots(), +ks: Spots(), +ws: Words(), +m: Words(), +n: Words(), +w: Nat, +at: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +s: H.Same(new, old, ks, m, n), +e1: {Hp.Mem.words(Sp.Tree.count(xs), n, at) == ws : Words()},
  +e2: {Hp.Mem.words(Sp.Tree.count(zs), n, Nat.add(Sp.Tree.count(xs), at)) == Hp.Mem.words(Sp.Tree.count(zs), m, 1n+w) : Words()}, hx: C.Sees.all(xs, m, new, old, ks, ws), hz: Sh.Sees.list(zs, m, new, old, ks, 1n+w)) -> Sh.Sees.list(Li.Tree.app(xs, zs), n, new, old, C.Marked(ks, w), at):
  Sh.widen(Li.Tree.app(xs, zs), n, new, old, ks, C.Marked(ks, w), marked.sub(ks, w), Sp.At.list{at},
    H.sees.app(xs, zs, n, new, old, ks, at, Nat.add(Sp.Tree.count(xs), at), {==}, all.list(xs, n, new, old, ks, at, (%Equal.sym(Words(), Hp.Mem.words(Sp.Tree.count(xs), n, at), ws, e1) : C.Sees.all(xs, n, new, old, ks, _); all.hold(xs, m, n, new, old, ks, s, ws, hx))),
      H.hold(zs, m, n, new, old, ks, s, Sp.At.list{1n+w}, Sp.At.list{Nat.add(Sp.Tree.count(xs), at)}, e2, hz)))
