# The bottom frame of a turn in a lane
# ====================================
#
# Rt.run writes the bottom frame at the beginning of a turn. LEMMAs: stays (a word that holds a tree without a frame holds it still: ../turn_free.bend, stays), bottom (the frame is there), apart (no cell of the lane is there).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../Native/impl.bend as Nt
import ../../../Runtime/impl.bend as Rt
import ../../impl.bend as Sl
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Runtime/proofs/gc_keep.bend as Hk
import ../../../Runtime/proofs/gc_write.bend as Wr
import ../../../Runtime/proofs/gc_lin.bend as L
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../../../Runtime/proofs/lane_shown.bend as Sh
import ../../../Runtime/proofs/lane_regs.bend as R
import ../../../Runtime/proofs/lane_room.bend as Lm
import ../../../Runtime/proofs/lane_reserve.bend as Rv
import ../../../Runtime/proofs/lane_collect.bend as Lc
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../../../Runtime/proofs/lane_own.bend as Lo
import ../rel.bend as Re
import ../turn_spec.bend as Ts
import ../turn_begin.bend as Tb
import ../turn_free.bend as Fr
import ./deep.bend as Dp
import ../../../Runtime/proofs/lane_marked.bend as Mk
import ../../../Runtime/proofs/lane_marked_own.bend as Mw
import ../../../Runtime/proofs/gc_sim.bend as Sm
import ../../../../Shared/proofs/nums.bend as Nu

def Spots() -> Data:
  List<&2, Gc.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

# Words that stay
# ---------------

# the cells have the same words in m and in n
def Stay(+new: Spots(), +old: Spots(), +ks: Spots(), +m: Words(), +n: Words()) -> Data:
  Gc.And(Hp.Spots.same(new, m, n), Gc.And(Hp.Spots.same(old, m, n), Hp.Spots.same(ks, m, n)))

def Kept(+xs: Gc.Tree, +ks: Spots(), +m: Words(), +n: Words()) -> Type:
  @+new: Spots() -> @+old: Spots() -> Stay(new, old, ks, m, n) -> @+a: Nat -> Hk.Same(xs, m, n, Gc.At.list{a}) -> Sh.Sees.at(xs, m, new, old, ks, Gc.At.list{a}) -> Sh.Sees.at(xs, n, new, old, ks, Gc.At.list{a})

def cell.stays(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +new: Spots(), +old: Spots(), +ks: Spots(), +m: Words(), +n: Words(), stay: Stay(new, old, ks, m, n), +w: Nt.Wd, no: Fr.Free(Gc.Tree.cell{t, d, xs}),
  c: Sh.Cell.of(t, d, xs, m, new, old, ks, w), ih: Kept(xs, ks, m, n)) -> Sh.Sees.at(Gc.Tree.cell{t, d, xs}, n, new, old, ks, Gc.At.word{w}):
  (+sn, (+so, +sk)) = stay
  (+a, (+o, (e, (+size, (+some, wh))))) = c
  match wh:
    case Inl{(+has, kids)}:
      +k = Gc.Tree.count(xs)
      +same = Hk.same.at(new, m, n, a, k, sn, has)
      Sh.cell.out(t, d, xs, n, new, old, ks, a, o, w, e, (Hk.size.keep(t, k, m, n, a, some, same, size), (some, Inl{(has, ih(new)(old)((sn, (so, sk)))(a)(same)(kids))})))
    case Inr{Inl{(+has, kids)}}:
      +k = Gc.Tree.count(xs)
      +same = Hk.same.at(old, m, n, a, k, so, has)
      Sh.cell.out(t, d, xs, n, new, old, ks, a, o, w, e, (Hk.size.keep(t, k, m, n, a, some, same, size), (some, Inr{Inl{(has, ih(Nil{})(Gc.Spots.gen(old, a))((Unit{}, (Hk.same.gen(old, a, m, n, so), sk)))(a)(same)(kids))}})))
    case Inr{Inr{Inl{(+has, (bare, kids))}}}:
      +k = Gc.Tree.count(xs)
      +same = Hk.same.at(ks, m, n, a, k, sk, has)
      Sh.cell.out(t, d, xs, n, new, old, ks, a, o, w, e, (Hk.size.keep(t, k, m, n, a, some, same, size), (some, Inr{Inr{Inl{(has, (bare, ih(Nil{})(Nil{})((Unit{}, (Unit{}, sk)))(a)(same)(kids)))}}})))
    case Inr{Inr{Inr{(f, _)}}}:
      K.ff(Sh.Sees.at(Gc.Tree.cell{t, d, xs}, n, new, old, ks, Gc.At.word{w}), (%f : Fr.Free(Gc.Tree.cell{_, d, xs}); no : Fr.Free(Gc.Tree.cell{Nt.Cell.frame{}, d, xs})))

def stays.at(x: Gc.Tree, +new: Spots(), +old: Spots(), +ks: Spots(), +m: Words(), +n: Words(), +stay: Stay(new, old, ks, m, n), +no: Fr.Free(x), p: Gc.At, same: Hk.Same(x, m, n, p), h: Sh.Sees.at(x, m, new, old, ks, p)) -> Sh.Sees.at(x, n, new, old, ks, p):
  match x p:
    case Gc.Tree.leaf{_} Gc.At.word{_}:
      h
    case Gc.Tree.leaf{_} Gc.At.list{_}:
      match h:
    case Gc.Tree.cell{+t, +d, +xs} Gc.At.word{+w}:
      cell.stays(t, d, xs, new, old, ks, m, n, stay, w, no, Sh.cell.inv(t, d, xs, m, new, old, ks, w, h), +new0 => +old0 => s0 => +a => e0 => h0 => stays.at(xs, new0, old0, ks, m, n, s0, Fr.cell.free(t, d, xs, no), Gc.At.list{a}, e0, h0))
    case Gc.Tree.cell{_, _, _} Gc.At.list{_}:
      match h:
    case Gc.Tree.nil{} Gc.At.word{_}:
      match h:
    case Gc.Tree.nil{} Gc.At.list{_}:
      Unit{}
    case Gc.Tree.con{_, _} Gc.At.word{_}:
      match h:
    case Gc.Tree.con{+z, +xs} Gc.At.list{+a}:
      (hz, ht) = h
      +k = Gc.Tree.count(xs)
      +s = same
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(n, a), Nt.Mem.get(m, a), Hk.words.first(1n+k, m, n, a, K.le.of_zero(k), s)) : Sh.Sees.at(z, n, new, old, ks, Gc.At.word{_});
        stays.at(z, new, old, ks, m, n, stay, K.and.l(Ts.Tree.is_free(z), Ts.Tree.is_free(xs), no), Gc.At.word{Nt.Mem.get(m, a)}, Unit{}, hz) : Sh.Sees.at(z, n, new, old, ks, Gc.At.word{Nt.Mem.get(n, a)})),
        stays.at(xs, new, old, ks, m, n, stay, K.and.r(Ts.Tree.is_free(z), Ts.Tree.is_free(xs), no), Gc.At.list{1n+a}, Hk.words.rest(k, m, n, a, s), ht))

def lane.stays(+x: Gc.Tree, +new: Spots(), +old: Spots(), +ks: Spots(), +m: Words(), +n: Words(), +stay: Stay(new, old, ks, m, n), +flat: {Nt.Mem.get(n, Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}, +no: Fr.Free(x), +w: Nt.Wd, h: Lo.Holds(x, m, new, old, ks, w)) -> Lo.Holds(x, n, new, old, ks, w):
  match h:
    case Inl{p}:
      Inl{stays.at(x, new, old, ks, m, n, stay, no, Gc.At.word{w}, Unit{}, p)}
    case Inr{Tuple{+ds, Tuple{dir, Tuple{+y, Tuple{+r, p}}}}}:
      Inr{(ds, (Ah.dir.of.move(m, n, ds, flat, dir), (y, (r, stays.at(y, new, old, ks, m, n, stay, Fr.rep.free(ds, x, y, no, r), Gc.At.word{w}, Unit{}, p)))))}

# a tree with no frame says nothing of the frames
def at.free(x: Gc.Tree, +dp: Nat, +wb: Nt.Wd, +m: Words(), p: Gc.At, +no: Fr.Free(x)) -> Mk.At(x, dp, wb, m, p):
  match x p:
    case Gc.Tree.nil{} _:
      Unit{}
    case Gc.Tree.leaf{_} _:
      Unit{}
    case Gc.Tree.con{_, _} Gc.At.word{_}:
      Unit{}
    case Gc.Tree.con{+y, +ys} Gc.At.list{+a}:
      (at.free(y, dp, wb, m, Gc.At.word{Nt.Mem.get(m, a)}, K.and.l(Ts.Tree.is_free(y), Ts.Tree.is_free(ys), no)), at.free(ys, dp, wb, m, Gc.At.list{1n+a}, K.and.r(Ts.Tree.is_free(y), Ts.Tree.is_free(ys), no)))
    case Gc.Tree.cell{_, _, _} Gc.At.list{_}:
      Unit{}
    case Gc.Tree.cell{Nt.Cell.frame{}, +d, +xs} Gc.At.word{+w}:
      K.ff(Mk.At(Gc.Tree.cell{Nt.Cell.frame{}, d, xs}, dp, wb, m, Gc.At.word{w}), no)
    case Gc.Tree.cell{Nt.Cell.pair{_}, _, +xs} Gc.At.word{+w}:
      (Unit{}, at.free(xs, dp, wb, m, Gc.At.list{Sm.ptr.adr(w)}, no))
    case Gc.Tree.cell{Nt.Cell.con{}, _, +xs} Gc.At.word{+w}:
      (Unit{}, at.free(xs, dp, wb, m, Gc.At.list{Sm.ptr.adr(w)}, no))
    case Gc.Tree.cell{Nt.Cell.fun{}, _, +xs} Gc.At.word{+w}:
      (Unit{}, at.free(xs, dp, wb, m, Gc.At.list{Sm.ptr.adr(w)}, no))
    case Gc.Tree.cell{Nt.Cell.exp{}, _, +xs} Gc.At.word{+w}:
      (Unit{}, at.free(xs, dp, wb, m, Gc.At.list{Sm.ptr.adr(w)}, no))
    case Gc.Tree.cell{Nt.Cell.ctor{_, _}, _, +xs} Gc.At.word{+w}:
      (Unit{}, at.free(xs, dp, wb, m, Gc.At.list{Sm.ptr.adr(w)}, no))

# LEMMA marked
def marked(+x: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +w: Nt.Wd, +no: Fr.Free(x), h: Lo.Holds(x, m, new, old, ks, w)) -> Mw.Holds(x, m, new, old, ks, dp, wb, w):
  match h:
    case Inl{p}:
      Inl{(p, at.free(x, dp, wb, m, Gc.At.word{w}, no))}
    case Inr{Tuple{+ds, Tuple{dir, Tuple{+y, Tuple{+r, p}}}}}:
      Inr{(ds, (dir, (y, (r, (p, at.free(y, dp, wb, m, Gc.At.word{w}, Fr.rep.free(ds, x, y, no, r)))))))}

# the shown cells of o
def Shown(o: Ow.Own) -> Spots():
  match o:
    case Ow.Own.all{}:
      Nil{}
    case Ow.Own.lane{_, ks, _, _, _, _, _, _, _, _}:
      ks

# LEMMA stays
def stays(o: Ow.Own, +x: Gc.Tree, +new: Spots(), +old: Spots(), +m: Words(), +n: Words(), stay: Stay(new, old, Shown(o), m, n), +flat: {Nt.Mem.get(n, Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}, +no: Fr.Free(x), +w: Nt.Wd, h: Ow.Holds(o, x, m, new, old, w)) -> Ow.Holds(o, x, n, new, old, w):
  match o stay h:
    case Ow.Own.all{} Tuple{a, Tuple{b, _}} h0:
      Fr.stays(x, new, old, m, n, (a, b), flat, no, w, h0)
    case Ow.Own.lane{_, +ks, _, _, _, _, _, _, +dp, +wb} s h0:
      marked(x, n, new, old, ks, dp, wb, w, no, lane.stays(x, new, old, ks, m, n, s, flat, no, w, Mw.plain(x, m, new, old, ks, dp, wb, w, h0)))

# The frame
# ---------

def lane.bottom(+ks: Spots(), +m: Words(), +new: Spots(), +old: Spots()) -> Lo.Sees(Re.Frames.tree(Nil{}), Tb.Bottom.put(m), new, old, ks, Ts.Turn.frame()):
  +m2 = Tb.Bottom.put(m)
  +hdr = {Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}} : Nt.Wd}
  +e0 = {Tb.bottom.word(m, 0n) : {Nt.Mem.get(m2, 2n) == hdr : Nt.Wd}}
  +e1 = {Tb.bottom.word(m, 1n) : {Nt.Mem.get(m2, 3n) == Nt.Wd.none{} : Nt.Wd}}
  Sh.cell.out(Nt.Cell.frame{}, False{}, Re.Pair.trees(Gc.Tree.leaf{hdr}, Gc.Tree.leaf{Nt.Wd.none{}}), m2, new, old, ks, Rt.Bottom.frame(), False{}, Ts.Turn.frame(), {==},
    ((%Equal.sym(Nt.Wd, Nt.Mem.get(m2, 2n), hdr, e0) : {Nt.Op.size.of(Nt.Cell.frame{}, _) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>}; {==} : {Nt.Op.size.of(Nt.Cell.frame{}, Nt.Mem.get(m2, 2n)) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>}), ({==},
      Inr{Inr{Inr{({==}, ({==}, ({==}, (Equal.sym(Nt.Wd, Nt.Mem.get(m2, 2n), hdr, e0), ({==}, (Equal.sym(Nt.Wd, Nt.Mem.get(m2, 3n), Nt.Wd.none{}, e1), ({==}, Unit{})))))))}}})))

# LEMMA bottom
def bottom.at(o: Ow.Own, d: Dp.Is.deep(o), +m: Words(), +new: Spots(), +old: Spots()) -> Ow.Holds(o, Re.Frames.tree(Nil{}), Tb.Bottom.put(m), new, old, Ts.Turn.frame()):
  match o d:
    case Ow.Own.all{} _:
      Tb.bottom.holds(m, new, old)
    case Ow.Own.lane{_, +ks, _, _, _, _, _, _, +dp, +wb} Tuple{_, Tuple{_, Tuple{_, +mk}}}:
      Inl{(lane.bottom(ks, m, new, old), (mk, (Unit{}, (Unit{}, Unit{}))))}

def bottom(d: Dp.Deep(), +m: Words(), +new: Spots(), +old: Spots()) -> Ow.Holds(Dp.own(d), Re.Frames.tree(Nil{}), Tb.Bottom.put(m), new, old, Ts.Turn.frame()):
  match d:
    case Tuple{+o, +h}:
      bottom.at(o, h, m, new, old)

# What is not there
# -----------------

def past.apart(ps: Spots(), h: Dp.Past(ps)) -> Hp.Spots.apart(ps, Rt.Bottom.frame(), 2n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, _}, rest} Tuple{l, t}:
      (Inl{K.le.trans(4n, Nu.n24(), a, {==}, l)}, past.apart(rest, t))

def lane.apart(+y: Rt.Layout, +p: R.Places, r: Gc.Regs, +new: Spots(), +old: Spots(), +low: Gc.Le(Nu.n24(), Lm.Start(p)), +be: Rv.Before(y, p), f: Lc.Fits(y, p, r, new, old)) -> Tb.Past(new, old):
  match r f:
    case Gc.Regs{+hp, _, +from, +to, +top, _, _, _} Inl{Tuple{_, Tuple{+fn, Tuple{m, Tuple{fo, _}}}}}:
      (Hp.apart.below(new, Lm.Start(p), hp, fn, Rt.Bottom.frame(), 2n, K.le.trans(4n, Nu.n24(), Lm.Start(p), {==}, low)), Wr.old.below(from, to, old, Lm.Old(p), top, fo, Rt.Bottom.frame(), 2n,
        K.le.trans(4n, Nu.n24(), Lm.Old(p), {==}, Dp.lane.old(y, p, low, be, K.le.trans(Lm.Start(p), hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(p)), Wr.fit.le(new, Lm.Start(p), hp, fn), m)))))
    case Gc.Regs{+hp, _, +from, +to, _, _, _, _} Inr{Tuple{_, Tuple{s, Tuple{_, Tuple{e, Tuple{fo, _}}}}}}:
      ((%Equal.sym(Spots(), new, Nil{}, e) : Hp.Spots.apart(_, Rt.Bottom.frame(), 2n); Unit{} : Hp.Spots.apart(new, Rt.Bottom.frame(), 2n)), Wr.old.below(from, to, old, Lm.Old(p), hp, fo, Rt.Bottom.frame(), 2n, K.le.trans(4n, Nu.n24(), Lm.Old(p), {==}, Dp.lane.old(y, p, low, be, s))))

def stay.of(+new: Spots(), +old: Spots(), +ks: Spots(), +m: Words(), p: Tb.Past(new, old), k: Hp.Spots.apart(ks, Rt.Bottom.frame(), 2n)) -> Stay(new, old, ks, m, Tb.Bottom.put(m)):
  (n, o) = p
  (Wr.same.put(new, m, Tb.Bottom.words(), Rt.Bottom.frame(), n), (Wr.same.put(old, m, Tb.Bottom.words(), Rt.Bottom.frame(), o), Wr.same.put(ks, m, Tb.Bottom.words(), Rt.Bottom.frame(), k)))

def all.past(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +r: Gc.Regs, +new: Spots(), +old: Spots(), fit: Gc.Regs.fit(y, r, new, old), low: Gc.And(Gc.Le(4n, Rt.Layout.start(y)), Gc.Le(4n, Rt.Layout.old(y)))) -> Tb.Past(new, old):
  (a, b) = low
  Tb.past.of(y, r, new, old, fit, a, b)

# LEMMA apart
def apart.at(o: Ow.Own, d: Dp.Is.deep(o), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), live: Ow.Live(o, y, q, max, r, g, new, old), +m: Words()) -> Stay(new, old, Shown(o), m, Tb.Bottom.put(m)):
  match o d live:
    case Ow.Own.all{} _ lv:
      stay.of(new, old, Nil{}, m, all.past(y, fine, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, lv), Tb.low.of(y, fine)), Unit{})
    case Ow.Own.lane{+p, +ks, _, _, _, _, _, _, _, _} Tuple{+low, Tuple{hk, _}} Tuple{+f, Tuple{Tuple{Tuple{Tuple{_, Tuple{+be, _}}, _}, _}, _}}:
      stay.of(new, old, ks, m, lane.apart(y, p, r, new, old, low, be, f), past.apart(ks, hk))

def apart(d: Dp.Deep(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), live: Ow.Live(Dp.own(d), y, q, max, r, g, new, old), +m: Words()) -> Stay(new, old, Shown(Dp.own(d)), m, Tb.Bottom.put(m)):
  match d live:
    case Tuple{+o, +h} lv:
      apart.at(o, h, y, fine, q, max, r, g, new, old, lv, m)
