# collector of a lane: from the end of Rt.tidy to the end of Rt.collect
# =====================================================================
#
# The frames go back to their place before the nursery, and the words of the function are read again.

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
import ./gc_list.bend as Li
import ./gc_copy.bend as Cp
import ./gc_ensure.bend as En
import ./gc_reach.bend as Re
import ./gc_room.bend as Rm
import ./gc_collect.bend as Cl
import ./gc_olds.bend as Ol
import ./gc_sim.bend as Sm
import ./gc_kept.bend as Ke
import ./gc_went.bend as Gw
import ./arr_spec.bend as A
import ./lane_regs.bend as R
import ./lane_shown.bend as Sh
import ./lane_room.bend as Lm
import ./lane_majored.bend as J
import ./lane_hold.bend as H
import ./lane_code.bend as Lc
import ./lane_collect.bend as C
import ./lane_rooted.bend as Ro

def Spots() -> Data:
  List<&2, Sp.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

# Where the words went
# --------------------

def all.of(xs: Sp.Tree, +ss: Gw.Steps(), +m: Words(), +a: Nat, +n: Words(), +b: Nat, h: Gw.Went.at(xs, ss, m, Sp.At.list{a}, n, Sp.At.list{b})) -> C.Went.all(xs, ss, m, Hp.Mem.words(Sp.Tree.count(xs), m, a), n, Hp.Mem.words(Sp.Tree.count(xs), n, b)):
  match xs h:
    case Sp.Tree.nil{} _:
      Unit{}
    case Sp.Tree.con{_, +rest} Tuple{g, t}:
      (g, all.of(rest, ss, m, 1n+a, n, 1n+b, t))
    case Sp.Tree.leaf{_} g:
      match g:
    case Sp.Tree.cell{_, _, _} g:
      match g:

def all.trans(xs: Sp.Tree, +ss: Gw.Steps(), +ts: Gw.Steps(), +m: Words(), ws: Words(), +n: Words(), vs: Words(), +o: Words(), us: Words(), h: C.Went.all(xs, ss, m, ws, n, vs), g: C.Went.all(xs, ts, n, vs, o, us)) -> C.Went.all(xs, Gw.app(ss, ts), m, ws, o, us):
  match xs ws vs us h g:
    case Sp.Tree.nil{} Nil{} Nil{} Nil{} _ _:
      Unit{}
    case Sp.Tree.con{+x, +rest} Con{+w, +ws0} Con{+v, +vs0} Con{+u, +us0} Tuple{a, b} Tuple{c, d}:
      (Gw.trans.at(x, ss, ts, m, Sp.At.word{w}, n, Sp.At.word{v}, o, Sp.At.word{u}, a, c), all.trans(rest, ss, ts, m, ws0, n, vs0, o, us0, b, d))
    case Sp.Tree.nil{} Nil{} Nil{} Con{_, _} _ e:
      match e:
    case Sp.Tree.nil{} Nil{} Con{_, _} _ e _:
      match e:
    case Sp.Tree.nil{} Con{_, _} _ _ e _:
      match e:
    case Sp.Tree.con{_, _} Con{_, _} Con{_, _} Nil{} _ e:
      match e:
    case Sp.Tree.con{_, _} Con{_, _} Nil{} _ e _:
      match e:
    case Sp.Tree.con{_, _} Nil{} _ _ e _:
      match e:
    case Sp.Tree.leaf{_} _ _ _ e _:
      match e:
    case Sp.Tree.cell{_, _, _} _ _ _ e _:
      match e:

def same.app(ps: Spots(), +qs: Spots(), +m: Words(), +n: Words(), h: Hp.Spots.same(ps, m, n), g: Hp.Spots.same(qs, m, n)) -> Hp.Spots.same(Kp.app(ps, qs), m, n):
  match ps h:
    case Nil{} _:
      g
    case Con{Sp.Spot{_, _}, +rest} Tuple{e, t}:
      (e, same.app(rest, qs, m, n, t, g))

# another memory with the same cells: no pointer changes
def stay.at(+x: Sp.Tree, +m: Words(), +n: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +c: Sh.Cells(ks), s: H.Same(new, old, ks, m, n), +p: Sp.At, +q: Sp.At, l: Gw.Link(x, m, n, p, q), h: Sh.Sees.at(x, m, new, old, ks, p)) -> Gw.Went.at(x, Nil{}, m, p, n, q):
  (sn, (so, (sk, +bot))) = s
  Gw.stay.at(x, Nil{}, m, n, new, Kp.app(old, ks), Unit{}, Unit{}, (sn, bot), (same.app(old, ks, m, n, so, sk), bot), p, q, l, Sh.sees.gc(x, m, new, old, ks, c, p, h))

def all.stay(xs: Sp.Tree, +m: Words(), +n: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +c: Sh.Cells(ks), +s: H.Same(new, old, ks, m, n), ws: Words(), h: C.Sees.all(xs, m, new, old, ks, ws)) -> C.Went.all(xs, Nil{}, m, ws, n, ws):
  match xs ws h:
    case Sp.Tree.nil{} Nil{} _:
      Unit{}
    case Sp.Tree.con{+x, +rest} Con{+w, +more} Tuple{g, t}:
      (stay.at(x, m, n, new, old, ks, c, s, Sp.At.word{w}, Sp.At.word{w}, {==}, g), all.stay(rest, m, n, new, old, ks, c, s, more, t))
    case Sp.Tree.nil{} Con{_, _} g:
      match g:
    case Sp.Tree.con{_, _} Nil{} g:
      match g:
    case Sp.Tree.leaf{_} _ g:
      match g:
    case Sp.Tree.cell{_, _, _} _ g:
      match g:

# the trees before and after a collection have the same cells
def all.sims(xs: Sp.Tree, ys: Sp.Tree, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +ss: Gw.Steps(), +m: Words(), ws: Words(), +n: Words(), vs: Words(), s: Ke.Sims(xs, ys, ds, es), h: C.Went.all(ys, ss, m, ws, n, vs)) -> C.Went.all(xs, ss, m, ws, n, vs):
  match xs ys ws vs s h:
    case Sp.Tree.nil{} Sp.Tree.nil{} Nil{} Nil{} _ _:
      Unit{}
    case Sp.Tree.con{+x, +rest} Sp.Tree.con{+y, +more} Con{+w, +ws0} Con{+v, +vs0} Tuple{a, b} Tuple{c, d}:
      (H.went.sims(x, y, ds, es, ss, m, Sp.At.word{w}, n, Sp.At.word{v}, a, c), all.sims(rest, more, ds, es, ss, m, ws0, n, vs0, b, d))
    case _ Sp.Tree.nil{} Nil{} Con{_, _} _ e:
      match e:
    case _ Sp.Tree.nil{} Con{_, _} _ _ e:
      match e:
    case _ Sp.Tree.con{_, _} Nil{} _ _ e:
      match e:
    case _ Sp.Tree.con{_, _} Con{_, _} Nil{} _ e:
      match e:
    case _ Sp.Tree.leaf{_} _ _ _ e:
      match e:
    case _ Sp.Tree.cell{_, _, _} _ _ _ e:
      match e:
    case Sp.Tree.nil{} Sp.Tree.con{_, _} _ _ e _:
      match e:
    case Sp.Tree.con{_, _} Sp.Tree.nil{} _ _ e _:
      match e:
    case Sp.Tree.leaf{_} Sp.Tree.nil{} _ _ e _:
      match e:
    case Sp.Tree.leaf{_} Sp.Tree.con{_, _} _ _ e _:
      match e:
    case Sp.Tree.cell{_, _, _} Sp.Tree.nil{} _ _ e _:
      match e:
    case Sp.Tree.cell{_, _, _} Sp.Tree.con{_, _} _ _ e _:
      match e:

# The registers
# -------------

# outside of a stop, the old space lies behind the nursery
def fits.of(+y: Rt.Layout, +q: R.Places, r: Sp.Regs, +cs: Spots(), +so: Sp.Le(Lm.Start(q), Lm.Old(q)), t: Lm.Topped(q, r, cs), h: Lm.Fit(y, q, r, Nil{}, cs)) -> C.Fits(y, q, r, Nil{}, cs):
  match r t h:
    case Sp.Regs{_, _, _, _, _, _, _, _} _ Inl{g}:
      Inl{g}
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Tuple{_, Inl{e}} Inr{Tuple{Inl{Tuple{+ne, _}}, _}}:
      K.ft(C.Fits(y, q, Sp.Regs{hp, lim, from, to, top, full, end, next}, Nil{}, cs), Equal.trans(Bool, True{}, Nat.is_eq(lim, Lm.Lim(q)), False{}, (%Equal.sym(Nat, lim, Lm.Lim(q), e) : {True{} == Nat.is_eq(_, Lm.Lim(q)) : Bool}; Equal.sym(Bool, Nat.is_eq(Lm.Lim(q), Lm.Lim(q)), True{}, K.eq.refl(Lm.Lim(q)))), ne))
    case Sp.Regs{+hp, +lim, +from, +to, +top, _, +end, _} Tuple{_, Inr{+tp}} Inr{Tuple{Inl{Tuple{ne, hs}}, Tuple{ol, Tuple{en, Tuple{fo, Tuple{+x, +te}}}}}}:
      Inr{(ne, (hs, (ol, (en, (fo, (x, (te, K.le.trans(top, hp, end, tp, K.le.trans(hp, Nat.add(Rt.Layout.spare(y), lim), end, x, te)))))))))}
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Tuple{ag, _} Inr{Tuple{Inr{+lt}, _}}:
      Sm.no.both(C.Fits(y, q, Sp.Regs{hp, lim, from, to, top, full, end, next}, Nil{}, cs), top, Lm.Start(q), lt, K.le.trans(Lm.Start(q), Lm.Old(q), top, so, Wr.old.le(from, to, cs, Lm.Old(q), top, ag)))

def topped.aged(+q: R.Places, r: Sp.Regs, +cs: Spots(), h: Lm.Topped(q, r, cs)) -> Hp.Ex(Nat, b => Sp.Spots.aged(cs, Lm.Old(q), Rm.Top(r), b)):
  match r h:
    case Sp.Regs{_, _, +from, +to, +top, _, _, _} Tuple{ag, _}:
      (Sp.Wd.place(from), Wr.old.aged(from, to, cs, Lm.Old(q), top, ag))

# What is there before
# --------------------

# the state m, m2 with the roots at at, and the engine g that has become h
def From(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +w: Nat, +x: Nat, +m: Words(), +m2: Words(), +at: Nat, +g: Hp.Eng, +h: Hp.Eng, +ws: Words(), +xs: Sp.Tree, +zs: Sp.Tree, +new: Spots(), +old: Spots()) -> Data:
  Sp.And(Sp.And(Sp.Le(4n, w), Sp.And(Sp.Le(Nat.add(Rl.Watch.back(), w), Lm.Old(q)), Sp.Le(Sp.Tree.count(zs), 64n))),
    Sp.And(Sp.And(Sh.Cells(ks), Hp.Spots.apart(ks, w, Rl.Watch.back())), Sp.And(H.Same(new, old, ks, m, m2), Sp.And(Lc.Marks(m2, w, Sp.Tree.count(zs), x),
      Sp.And(Sp.And({Hp.Mem.words(Sp.Tree.count(xs), m2, at) == ws : Words()}, {Hp.Mem.words(Sp.Tree.count(zs), m2, Nat.add(Sp.Tree.count(xs), at)) == Hp.Mem.words(Sp.Tree.count(zs), m, 1n+w) : Words()}),
        Sp.And(Sp.And(C.Sees.all(xs, m, new, old, ks, ws), Sh.Sees.list(zs, m, new, old, ks, 1n+w)), Sp.And(Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), Sp.And(En.Grown(g, h), Sp.Lim.grants(y, lq, Hp.Eng.max(g), Hp.Eng.oks(g)))))))))) 

def Mem(+m: Words(), +w: Nat, +n: Nat, +j: Nat, +b: Nat) -> Words():
  Cp.Copied(j, m, Nat.add(n, b), 1n+w)

# the n words vs are the roots, in the old space
def Lies(+q: R.Places, +n: Nat, +m: Words(), +r: Sp.Regs, +vs: Words()) -> Data:
  Hp.Ex(Nat, b => Sp.And({vs == Hp.Mem.words(n, m, b) : Words()}, Sp.And(Sp.Le(Lm.Old(q), b), Sp.Le(Nat.add(n, b), Rm.Top(r)))))

# as C.End.is, for the frames zs that are kept
def Landed(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +w: Nat, +x: Nat, +m0: Words(), +g0: Hp.Eng, +ws: Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +cs: Spots(), +vs: Words(), +ys: Sp.Tree, +fs: Sp.Tree) -> Data:
  Sp.And(Sp.And(Sp.And(Lm.Fit(y, q, r, Nil{}, cs), Lm.Topped(q, r, cs)), C.State(y, lq, ks, w, x, m, r, g, Nil{}, cs, vs, ys, fs)), Sp.And(Lies(q, Sp.Tree.count(xs), m, r, vs), Sp.And(Sp.Regs.room(r, a), Sp.And(En.Grown(g0, g), Sp.And(Sh.Stays(ks, m0, m),
    Sp.And(Ke.Flat.kept(Nt.Mem.get(m, Nt.Flat.at()), Hp.Eng.max(g0), ds, Li.Tree.app(xs, zs), Li.Tree.app(ys, fs)),
      Hp.Ex(Gw.Steps(), ss => Sp.And(C.Went.all(xs, ss, m0, ws, m, vs), Gw.Went.at(zs, ss, m0, Sp.At.list{1n+w}, m, Sp.At.list{1n+w})))))))))

# The memory
# ----------

def get.same(+m: Words(), +n: Words(), +a: Nat, e: {Hp.Mem.words(1n, n, a) == Hp.Mem.words(1n, m, a) : Words()}) -> {Nt.Mem.get(n, a) == Nt.Mem.get(m, a) : Nt.Wd}:
  Equal.cong(Words(), Nt.Wd, ws => Nt.Mem.get(ws, 0n), Hp.Mem.words(1n, n, a), Hp.Mem.words(1n, m, a), e)

# the numbers are cells that stay
def marks.stay(+ks: Spots(), +w: Nat, +j: Nat, +x: Nat, +m: Words(), +n: Words(), st: Sh.Stays(C.Marked(ks, w), m, n), h: Lc.Marks(m, w, j, x)) -> Sp.And(Lc.Marks(n, w, j, x), Sh.Stays(ks, m, n)):
  ((e1, (e2, s)), bot) = st
  (h1, h2) = h
  ((Equal.trans(Nt.Wd, Nt.Mem.get(n, w), Nt.Mem.get(m, w), Nt.Wd.num{j}, get.same(m, n, w, e1), h1), Equal.trans(Nt.Wd, Nt.Mem.get(n, Nat.add(959n, w)), Nt.Mem.get(m, Nat.add(959n, w)), Nt.Wd.num{x}, get.same(m, n, Nat.add(959n, w), e2), h2)), (s, bot))

def marks.less(+x: Sp.Tree, +m: Words(), +cs: Spots(), +ks: Spots(), +w: Nat, +j: Nat, +i: Nat, h: Lc.Marks(m, w, j, i), +a: Nat, g: Sh.Sees.list(x, m, Nil{}, cs, C.Marked(ks, w), a)) -> Sh.Sees.list(x, m, Nil{}, cs, ks, a):
  (h1, h2) = h
  H.less(x, m, Nil{}, cs, ks, Nat.add(959n, w), i, h2, Sp.At.list{a}, H.less(x, m, Nil{}, cs, Con{Sp.Spot{Nat.add(959n, w), 1n}, ks}, w, j, h1, Sp.At.list{a}, g))

def watch.end(+w: Nat, +j: Nat, +small: Sp.Le(j, 64n)) -> Sp.Le(Nat.add(j, 1n+w), Nat.add(959n, w)):
  Ro.watch.end(w, j, Nat.add(Rl.Watch.back(), w), small, K.le.refl(Nat.add(Rl.Watch.back(), w)))

def marks.back(+m: Words(), +w: Nat, +n: Nat, +j: Nat, +b: Nat, +x: Nat, +small: Sp.Le(j, 64n), h: Lc.Marks(m, w, j, x)) -> Lc.Marks(Mem(m, w, n, j, b), w, j, x):
  (h1, h2) = h
  +vs = Hp.Mem.words(j, m, Nat.add(n, b))
  +q = Nat.add(959n, w)
  (Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Mem.put(vs, m, 1n+w), w), Nt.Mem.get(m, w), Nt.Wd.num{j}, M.get.low(vs, m, 1n+w, w, K.le.refl(1n+w)), h1),
    Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Mem.put(vs, m, 1n+w), q), Nt.Mem.get(m, q), Nt.Wd.num{x}, Ro.get.high(vs, m, 1n+w, q, (%Equal.sym(Nat, M.len(vs), j, Li.len.words(j, m, Nat.add(n, b))) : Sp.Le(Nat.add(_, 1n+w), q); watch.end(w, j, small))), h2))

# no cell changes when the frames go back
def back.same(+cs: Spots(), +ks: Spots(), +m: Words(), +w: Nat, +n: Nat, +j: Nat, +b: Nat, +o: Nat, +top: Nat, ages: Hp.Ex(Nat, z => Sp.Spots.aged(cs, o, top, z)), +four: Sp.Le(4n, w), +wo: Sp.Le(Nat.add(Rl.Watch.back(), w), o), +small: Sp.Le(j, 64n), +ak: Hp.Spots.apart(ks, w, Rl.Watch.back())) ->
  H.Same(Nil{}, cs, ks, m, Mem(m, w, n, j, b)):
  (+z, +ag) = ages
  +vs = Hp.Mem.words(j, m, Nat.add(n, b))
  +el = Li.len.words(j, m, Nat.add(n, b))
  +le = watch.end(w, j, small)
  +w1 = K.le.succ(w, w, K.le.refl(w))
  +up = K.le.trans(Nat.add(j, 1n+w), Nat.add(959n, w), Nat.add(Rl.Watch.back(), w), le, K.le.succ(Nat.add(959n, w), Nat.add(959n, w), K.le.refl(Nat.add(959n, w))))
  Ro.same.put(m, Nil{}, cs, ks, vs, 1n+w, K.le.trans(4n, w, 1n+w, four, w1), Unit{}, (%Equal.sym(Nat, Nv.Wds.length(vs), j, el) : Hp.Spots.apart(cs, 1n+w, _); Ro.aged.below(cs, o, top, z, ag, 1n+w, j, K.le.trans(Nat.add(j, 1n+w), Nat.add(Rl.Watch.back(), w), o, up, wo))),
    (%Equal.sym(Nat, Nv.Wds.length(vs), j, el) : Hp.Spots.apart(ks, 1n+w, _); Ro.apart.part(ks, w, Rl.Watch.back(), 1n+w, j, ak, w1, up)))

# The end
# -------

def back.words(+n: Nat, +m: Words(), +w: Nat, +j: Nat, +b: Nat, +le: Sp.Le(Nat.add(j, 1n+w), b)) -> {Hp.Mem.words(n, Mem(m, w, n, j, b), b) == Hp.Mem.words(n, m, b) : Words()}:
  +vs = Hp.Mem.words(j, m, Nat.add(n, b))
  M.put.high(vs, n, m, 1n+w, b, (%Equal.sym(Nat, M.len(vs), j, Li.len.words(j, m, Nat.add(n, b))) : Sp.Le(Nat.add(_, 1n+w), b); le))

def back.frames(+n: Nat, +m: Words(), +w: Nat, +j: Nat, +b: Nat) -> {Hp.Mem.words(j, Mem(m, w, n, j, b), 1n+w) == Hp.Mem.words(j, m, Nat.add(n, b)) : Words()}:
  Li.words.put(j, m, Nat.add(n, b), m, 1n+w)

# the words of the function, from m to m4: m2 has them at at, and m3 at b
def went.words(+new: Spots(), +old: Spots(), +ks: Spots(), +cs: Spots(), +ck: Sh.Cells(ks), +m: Words(), +m2: Words(), +m3: Words(), +m4: Words(), +at: Nat, +b: Nat, +ws: Words(), +xs: Sp.Tree, +ys: Sp.Tree, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +ss: Gw.Steps(), +s: H.Same(new, old, ks, m, m2), +sb: H.Same(Nil{}, cs, ks, m3, m4),
  +e1: {Hp.Mem.words(Sp.Tree.count(xs), m2, at) == ws : Words()}, +e4: {Hp.Mem.words(Sp.Tree.count(xs), m4, b) == Hp.Mem.words(Sp.Tree.count(xs), m3, b) : Words()}, +hx: C.Sees.all(xs, m, new, old, ks, ws), +hy: Sh.Sees.list(ys, m3, Nil{}, cs, ks, b), +si: Ke.Sims(xs, ys, ds, es),
  +w: Gw.Went.at(xs, ss, m2, Sp.At.list{at}, m3, Sp.At.list{b})) -> C.Went.all(xs, Gw.app(ss, Nil{}), m, ws, m4, Hp.Mem.words(Sp.Tree.count(xs), m4, b)):
  +n = Sp.Tree.count(xs)
  +vs = Hp.Mem.words(n, m3, b)
  %Equal.sym(Words(), Hp.Mem.words(n, m4, b), vs, e4) : C.Went.all(xs, Gw.app(ss, Nil{}), m, ws, m4, _)
  all.trans(xs, ss, Nil{}, m, ws, m3, vs, m4, vs,
    all.trans(xs, Nil{}, ss, m, ws, m2, ws, m3, vs, all.stay(xs, m, m2, new, old, ks, ck, s, ws, hx), (%e1 : C.Went.all(xs, ss, m2, _, m3, vs); all.of(xs, ss, m2, at, m3, b, w))),
    all.sims(xs, ys, ds, es, Nil{}, m3, vs, m4, vs, si, (%Ol.sims.count(xs, ys, ds, es, si) : C.Went.all(ys, Nil{}, m3, Hp.Mem.words(_, m3, b), m4, Hp.Mem.words(_, m3, b)); all.stay(ys, m3, m4, Nil{}, cs, ks, ck, sb, Hp.Mem.words(Sp.Tree.count(ys), m3, b), Ro.list.all(ys, m3, Nil{}, cs, ks, b, hy)))))

# the frames
def went.frames(+new: Spots(), +old: Spots(), +ks: Spots(), +cs: Spots(), +ck: Sh.Cells(ks), +m: Words(), +m2: Words(), +m3: Words(), +m4: Words(), +a1: Nat, +a2: Nat, +a3: Nat, +zs: Sp.Tree, +ys: Sp.Tree, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +ss: Gw.Steps(), +s: H.Same(new, old, ks, m, m2), +sb: H.Same(Nil{}, cs, ks, m3, m4),
  +e2: {Hp.Mem.words(Sp.Tree.count(zs), m2, a2) == Hp.Mem.words(Sp.Tree.count(zs), m, a1) : Words()}, +e4: {Hp.Mem.words(Sp.Tree.count(ys), m4, a1) == Hp.Mem.words(Sp.Tree.count(ys), m3, a3) : Words()}, +hz: Sh.Sees.list(zs, m, new, old, ks, a1), +hy: Sh.Sees.list(ys, m3, Nil{}, cs, ks, a3), +si: Ke.Sims(zs, ys, ds, es),
  +w: Gw.Went.at(zs, ss, m2, Sp.At.list{a2}, m3, Sp.At.list{a3})) -> Gw.Went.at(zs, Gw.app(ss, Nil{}), m, Sp.At.list{a1}, m4, Sp.At.list{a1}):
  Gw.trans.at(zs, ss, Nil{}, m, Sp.At.list{a1}, m3, Sp.At.list{a3}, m4, Sp.At.list{a1},
    Gw.trans.at(zs, Nil{}, ss, m, Sp.At.list{a1}, m2, Sp.At.list{a2}, m3, Sp.At.list{a3}, stay.at(zs, m, m2, new, old, ks, ck, s, Sp.At.list{a1}, Sp.At.list{a2}, e2, hz), w),
    H.went.sims(zs, ys, ds, es, Nil{}, m3, Sp.At.list{a3}, m4, Sp.At.list{a1}, si, stay.at(ys, m3, m4, Nil{}, cs, ks, ck, sb, Sp.At.list{a3}, Sp.At.list{a1}, e4, hy)))

def stays.of(+new: Spots(), +old: Spots(), +ks: Spots(), +m: Words(), +n: Words(), s: H.Same(new, old, ks, m, n)) -> Sh.Stays(ks, m, n):
  (_, (_, e)) = s
  e

# with all that is known of m3
def landed.with(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +w: Nat, +x: Nat, +m: Words(), +m2: Words(), +at: Nat, +g: Hp.Eng, +h: Hp.Eng, +ws: Words(), +xs: Sp.Tree, +zs: Sp.Tree, +new: Spots(), +old: Spots(), +from: From(y, q, lq, ks, w, x, m, m2, at, g, h, ws, xs, zs, new, old),
  +a: Nat, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +fl: Nt.Wd, +y1: Sp.Tree, +y2: Sp.Tree, +b: Nat, +m3: Words(), +rg: Sp.Regs, +h2: Hp.Eng, +cs: Spots(), +ss: Gw.Steps(), +ef: {Nt.Mem.get(m3, Nt.Flat.at()) == fl : Nt.Wd}, +ob: Sp.Le(Lm.Old(q), b), +fit: Lm.Fit(y, q, rg, Nil{}, cs), +pg: {Sp.Regs.end(rg) == Nat.mul(Hp.Eng.pages(h2), Nt.Page.words()) : Nat},
  +ok: En.Engine(h2), +gr2: En.Grown(h, h2), +room: Sp.Regs.room(rg, a), +bounds: Sp.Lim.bounds(y, lq, rg), +low: Sp.Le(Nat.add(Sp.Tree.count(xs), b), Rm.Top(rg)), +topped: Lm.Topped(q, rg, cs), +fis: A.Flat.is(fl, es, Hp.Eng.max(h)), +s1: Ke.Sims(xs, y1, ds, es), +s2: Ke.Sims(zs, y2, ds, es), +sa: Ke.Sims(Li.Tree.app(xs, zs), Li.Tree.app(y1, y2), ds, es),
  now: Sp.And(Lc.Marks(m3, w, Sp.Tree.count(zs), x), Sh.Stays(ks, m2, m3)), see: Sp.And(Sh.Sees.list(y1, m3, Nil{}, cs, ks, b), Sh.Sees.list(y2, m3, Nil{}, cs, ks, Nat.add(Sp.Tree.count(y1), b))),
  went: Sp.And(Gw.Went.at(xs, ss, m2, Sp.At.list{at}, m3, Sp.At.list{b}), Gw.Went.at(zs, ss, m2, Sp.At.list{Nat.add(Sp.Tree.count(xs), at)}, m3, Sp.At.list{Nat.add(Sp.Tree.count(xs), b)}))) ->
  Landed(y, q, lq, ks, w, x, m, g, ws, xs, zs, a, ds, Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(zs), b), rg, h2, cs, Hp.Mem.words(Sp.Tree.count(xs), Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(zs), b), b), y1, y2):
  ((+four, (+wo, +small)), ((+ck, +ak), (+s, (_, ((+e1, +e2), ((+hx, +hz), (+sp, (+gr, +grants)))))))) = from
  (+mk, +st) = now
  (+see1, +see0) = see
  (+w1, +w2) = went
  +n = Sp.Tree.count(xs)
  +j = Sp.Tree.count(zs)
  +m4 = Mem(m3, w, n, j, b)
  +c1 = {Ol.sims.count(xs, y1, ds, es, s1) : {Sp.Tree.count(y1) == n : Nat}}
  +c2 = {Ol.sims.count(zs, y2, ds, es, s2) : {Sp.Tree.count(y2) == j : Nat}}
  +see2 = {(%c1 : Sh.Sees.list(y2, m3, Nil{}, cs, ks, Nat.add(_, b)); see0) : Sh.Sees.list(y2, m3, Nil{}, cs, ks, Nat.add(n, b))}
  +sb = back.same(cs, ks, m3, w, n, j, b, Lm.Old(q), Rm.Top(rg), topped.aged(q, rg, cs, topped), four, wo, small, ak)
  +q9 = Nat.add(959n, w)
  +jb = K.le.trans(Nat.add(j, 1n+w), q9, b, watch.end(w, j, small), K.le.trans(q9, Nat.add(Rl.Watch.back(), w), b, K.le.succ(q9, q9, K.le.refl(q9)), K.le.trans(Nat.add(Rl.Watch.back(), w), Lm.Old(q), b, wo, ob)))
  +ew = {back.words(n, m3, w, j, b, jb) : {Hp.Mem.words(n, m4, b) == Hp.Mem.words(n, m3, b) : Words()}}
  +ez = {(%Equal.sym(Nat, Sp.Tree.count(y2), j, c2) : {Hp.Mem.words(_, m4, 1n+w) == Hp.Mem.words(_, m3, Nat.add(n, b)) : Words()}; back.frames(n, m3, w, j, b)) : {Hp.Mem.words(Sp.Tree.count(y2), m4, 1n+w) == Hp.Mem.words(Sp.Tree.count(y2), m3, Nat.add(n, b)) : Words()}}
  +gr12 = Re.grown.join(g, h, h2, gr, gr2)
  +ey = {(%Equal.sym(Nat, Sp.Tree.count(y1), n, c1) : {Hp.Mem.words(_, m4, b) == Hp.Mem.words(_, m3, b) : Words()}; ew) : {Hp.Mem.words(Sp.Tree.count(y1), m4, b) == Hp.Mem.words(Sp.Tree.count(y1), m3, b) : Words()}}
  +vs = Hp.Mem.words(n, m4, b)
  +marks4 = {(%Equal.sym(Nat, Sp.Tree.count(y2), j, c2) : Lc.Marks(m4, w, _, x); marks.back(m3, w, n, j, b, x, small, mk)) : Lc.Marks(m4, w, Sp.Tree.count(y2), x)}
  +frames4 = {H.hold(y2, m3, m4, Nil{}, cs, ks, sb, Sp.At.list{Nat.add(n, b)}, Sp.At.list{1n+w}, ez, see2) : Sh.Sees.list(y2, m4, Nil{}, cs, ks, 1n+w)}
  +words1 = {Ro.list.all(y1, m4, Nil{}, cs, ks, b, H.hold(y1, m3, m4, Nil{}, cs, ks, sb, Sp.At.list{b}, Sp.At.list{b}, ey, see1)) : C.Sees.all(y1, m4, Nil{}, cs, ks, Hp.Mem.words(Sp.Tree.count(y1), m4, b))}
  +words4 = {(%c1 : C.Sees.all(y1, m4, Nil{}, cs, ks, Hp.Mem.words(_, m4, b)); words1) : C.Sees.all(y1, m4, Nil{}, cs, ks, vs)}
  +space = {((fit, topped), (pg, (ok, (J.pages.up(y, g, h2, sp, gr12), ((Cl.grants.later(y, lq, g, h2, gr12, grants), bounds), (marks4, (frames4, words4))))))) : Sp.And(Sp.And(Lm.Fit(y, q, rg, Nil{}, cs), Lm.Topped(q, rg, cs)), C.State(y, lq, ks, w, x, m4, rg, h2, Nil{}, cs, vs, y1, y2))}
  +stays = {Lm.stays.trans(ks, m, m3, m4, Lm.stays.trans(ks, m, m2, m3, stays.of(new, old, ks, m, m2, s), st), stays.of(Nil{}, cs, ks, m3, m4, sb)) : Sh.Stays(ks, m, m4)}
  +e0 = {Equal.trans(Nt.Wd, Nt.Mem.get(m4, Nt.Flat.at()), Nt.Mem.get(m3, Nt.Flat.at()), fl, M.get.low(Hp.Mem.words(j, m3, Nat.add(n, b)), m3, 1n+w, Nt.Flat.at(), K.le.trans(2n, 4n, 1n+w, {==}, K.le.trans(4n, w, 1n+w, four, K.le.succ(w, w, K.le.refl(w))))), ef) : {Nt.Mem.get(m4, Nt.Flat.at()) == fl : Nt.Wd}}
  +fisg = {(%Re.max.later(g, h, gr) : A.Flat.is(fl, es, _); fis) : A.Flat.is(fl, es, Hp.Eng.max(g))}
  +flat4 = {(%Equal.sym(Nt.Wd, Nt.Mem.get(m4, Nt.Flat.at()), fl, e0) : A.Flat.is(_, es, Hp.Eng.max(g)); fisg) : A.Flat.is(Nt.Mem.get(m4, Nt.Flat.at()), es, Hp.Eng.max(g))}
  +ww = {went.words(new, old, ks, cs, ck, m, m2, m3, m4, at, b, ws, xs, y1, ds, es, ss, s, sb, e1, ew, hx, see1, s1, w1) : C.Went.all(xs, Gw.app(ss, Nil{}), m, ws, m4, vs)}
  +wf = {went.frames(new, old, ks, cs, ck, m, m2, m3, m4, 1n+w, Nat.add(n, at), Nat.add(n, b), zs, y2, ds, es, ss, s, sb, e2, ez, hz, see2, s2, w2) : Gw.Went.at(zs, Gw.app(ss, Nil{}), m, Sp.At.list{1n+w}, m4, Sp.At.list{1n+w})}
  (space, ((b, ({==}, (ob, low))), (room, (gr12, (stays, ((es, (flat4, sa)), (Gw.app(ss, Nil{}), (ww, wf))))))))

# what Rt.collect gives when Rt.tidy gives the roots at b
def Lands(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +w: Nat, +x: Nat, +m: Words(), +g: Hp.Eng, +ws: Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +b: Nat, +m3: Words(), +rg: Sp.Regs, +h2: Hp.Eng, +cs: Spots()) -> Data:
  +m4 = Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(zs), b)
  Hp.Ex(Sp.Tree, y1 => Hp.Ex(Sp.Tree, y2 => Landed(y, q, lq, ks, w, x, m, g, ws, xs, zs, a, ds, m4, rg, h2, cs, Hp.Mem.words(Sp.Tree.count(xs), m4, b), y1, y2)))

# the first roots end where all of them end, or before
def low.first(+y1: Sp.Tree, +y2: Sp.Tree, +n: Nat, +b: Nat, +top: Nat, +c1: {Sp.Tree.count(y1) == n : Nat}, +all: Sp.Le(Nat.add(Sp.Tree.count(Li.Tree.app(y1, y2)), b), top)) -> Sp.Le(Nat.add(n, b), top):
  +j = Sp.Tree.count(y2)
  +h = {(%Li.count.app(y1, y2) : Sp.Le(Nat.add(_, b), top); all) : Sp.Le(Nat.add(Nat.add(Sp.Tree.count(y1), j), b), top)}
  +h2 = {(%c1 : Sp.Le(Nat.add(Nat.add(_, j), b), top); h) : Sp.Le(Nat.add(Nat.add(n, j), b), top)}
  L.lin([n, j, b, top], L.P{L.V{0n}, L.V{2n}}, L.V{3n}, [L.F{L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.V{3n}}], (h2, Unit{}), {==})

def landed.at(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +w: Nat, +x: Nat, +m: Words(), +m2: Words(), +at: Nat, +g: Hp.Eng, +h: Hp.Eng, +ws: Words(), +xs: Sp.Tree, +zs: Sp.Tree, +new: Spots(), +old: Spots(), +from: From(y, q, lq, ks, w, x, m, m2, at, g, h, ws, xs, zs, new, old),
  +a: Nat, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +fl: Nt.Wd, +y1: Sp.Tree, +y2: Sp.Tree, +b: Nat, +m3: Words(), +rg: Sp.Regs, +h2: Hp.Eng, +cs: Spots(), got: Lm.Got.is(y, q, lq, fl, False{}, C.Marked(ks, w), Lm.Was{m2, at, 0n}, h, Li.Tree.app(y1, y2), a, Rm.Got.goes{b, m3, rg, h2, cs}),
  +fis: A.Flat.is(fl, es, Hp.Eng.max(h)), +li: H.Lists(xs), +l1: H.Lists(y1), +s1: Ke.Sims(xs, y1, ds, es), +s2: Ke.Sims(zs, y2, ds, es), +sa: Ke.Sims(Li.Tree.app(xs, zs), Li.Tree.app(y1, y2), ds, es)) -> Lands(y, q, lq, ks, w, x, m, g, ws, xs, zs, a, ds, b, m3, rg, h2, cs):
  (_, (_, (_, (+mk, _)))) = from
  (+ef, ((+ob, (+st, (+ss, +wen))), (+fit, (+pg, (+ok, (+gr2, (+see, (+room, (+bounds, (+all, (+topped, _))))))))))) = got
  +n = Sp.Tree.count(xs)
  +j = Sp.Tree.count(zs)
  +now = {marks.stay(ks, w, j, x, m2, m3, st, mk) : Sp.And(Lc.Marks(m3, w, j, x), Sh.Stays(ks, m2, m3))}
  (y1, (y2, landed.with(y, q, lq, ks, w, x, m, m2, at, g, h, ws, xs, zs, new, old, from, a, ds, es, fl, y1, y2, b, m3, rg, h2, cs, ss, ef, ob, fit, pg, ok, gr2, room, bounds,
    low.first(y1, y2, n, b, Rm.Top(rg), Ol.sims.count(xs, y1, ds, es, s1), all), topped, fis, s1, s2, sa, now,
    H.sees.split(y1, y2, m3, Nil{}, cs, ks, b, Nat.add(Sp.Tree.count(y1), b), {==}, l1, marks.less(Li.Tree.app(y1, y2), m3, cs, ks, w, j, x, L.fst(Lc.Marks(m3, w, j, x), Sh.Stays(ks, m2, m3), now), b, see)),
    H.went.split(xs, zs, ss, m2, m3, at, Nat.add(n, at), b, Nat.add(n, b), {==}, {==}, li, H.went.sims(Li.Tree.app(xs, zs), Li.Tree.app(y1, y2), ds, es, ss, m2, Sp.At.list{at}, m3, Sp.At.list{b}, sa, wen)))))

def landed.parts(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +w: Nat, +x: Nat, +m: Words(), +m2: Words(), +at: Nat, +g: Hp.Eng, +h: Hp.Eng, +ws: Words(), +xs: Sp.Tree, +zs: Sp.Tree, +new: Spots(), +old: Spots(), +from: From(y, q, lq, ks, w, x, m, m2, at, g, h, ws, xs, zs, new, old),
  +a: Nat, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +fl: Nt.Wd, +ys: Sp.Tree, +b: Nat, +m3: Words(), +rg: Sp.Regs, +h2: Hp.Eng, +cs: Spots(), +got: Lm.Got.is(y, q, lq, fl, False{}, C.Marked(ks, w), Lm.Was{m2, at, 0n}, h, ys, a, Rm.Got.goes{b, m3, rg, h2, cs}),
  +fis: A.Flat.is(fl, es, Hp.Eng.max(h)), +li: H.Lists(xs), +sa: Ke.Sims(Li.Tree.app(xs, zs), ys, ds, es), parts: H.Parts(xs, zs, ys, ds, es)) -> Lands(y, q, lq, ks, w, x, m, g, ws, xs, zs, a, ds, b, m3, rg, h2, cs):
  (+y1, (+y2, (+e, (+l1, (+s1, +s2))))) = parts
  landed.at(y, q, lq, ks, w, x, m, m2, at, g, h, ws, xs, zs, new, old, from, a, ds, es, fl, y1, y2, b, m3, rg, h2, cs, (%e : Lm.Got.is(y, q, lq, fl, False{}, C.Marked(ks, w), Lm.Was{m2, at, 0n}, h, _, a, Rm.Got.goes{b, m3, rg, h2, cs}); got),
    fis, li, l1, s1, s2, (%e : Ke.Sims(Li.Tree.app(xs, zs), _, ds, es); sa))

# LEMMA: the state after the frames went back is a state of the lane again
def landed(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +w: Nat, +x: Nat, +m: Words(), +m2: Words(), +at: Nat, +g: Hp.Eng, +h: Hp.Eng, +ws: Words(), +xs: Sp.Tree, +zs: Sp.Tree, +new: Spots(), +old: Spots(), +from: From(y, q, lq, ks, w, x, m, m2, at, g, h, ws, xs, zs, new, old),
  +a: Nat, +ds: List<&2, A.Blk>, +fl: Nt.Wd, +ys: Sp.Tree, +b: Nat, +m3: Words(), +rg: Sp.Regs, +h2: Hp.Eng, +cs: Spots(), +got: Lm.Got.is(y, q, lq, fl, False{}, C.Marked(ks, w), Lm.Was{m2, at, 0n}, h, ys, a, Rm.Got.goes{b, m3, rg, h2, cs}), +li: H.Lists(xs), kept: Ke.Flat.kept(fl, Hp.Eng.max(h), ds, Li.Tree.app(xs, zs), ys)) ->
  Lands(y, q, lq, ks, w, x, m, g, ws, xs, zs, a, ds, b, m3, rg, h2, cs):
  (+es, (+fis, +sa)) = kept
  landed.parts(y, q, lq, ks, w, x, m, m2, at, g, h, ws, xs, zs, new, old, from, a, ds, es, fl, ys, b, m3, rg, h2, cs, got, fis, li, sa, H.sims.split(xs, zs, ys, ds, es, li, sa))
