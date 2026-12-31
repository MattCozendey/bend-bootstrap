# the heap of a lane: new cells, loads and writes
# ===============================================
#
# As gc_new.bend, for a lane: it has places of its own, and shown cells ks, which no lane moves or changes. The pages are a number of their own: a shown cell may lie past the end
# of the piece of the lane, and a load asks only whether the word is in the memory.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_keep.bend as Kp
import ./gc_size.bend as Z
import ./gc_write.bend as Wr
import ./gc_cells.bend as Ce
import ./gc_new.bend as Hn
import ./gc_sim.bend as Sm
import ./lane_regs.bend as R
import ./lane_shown.bend as Sh
import ./lane_room.bend as Lm
import ./lane_reserve.bend as Rv
import ./lane_collect.bend as Lc

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Sp.Spot>

# What a word sees stays
# ----------------------
#
# As keep of ../../../Targets/Spirv/Build/proofs/lanes_holds.bend

def word.out(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat, +o: Bool, c: Sh.Cell.in(t, xs, m, new, old, ks, a)) ->
  Sh.Sees.at(Sp.Tree.cell{t, d, xs}, m, new, old, ks, Sp.At.word{Nt.Wd.ptr{t, d, a, o}}):
  ({==}, ({==}, c))

# the words of a cell are kept when its list is
def Kept(+xs: Sp.Tree, +m: Words(), +n: Words(), +ks: Spots(), +ks2: Spots()) -> Type:
  @+new: Spots() -> @+old: Spots() -> @+new2: Spots() -> @+old2: Spots() -> Hp.Keeps(m, new, old, n, new2, old2) ->
    @+a: Nat -> Kp.Same(xs, m, n, Sp.At.list{a}) -> Sh.Sees.at(xs, m, new, old, ks, Sp.At.list{a}) -> Sh.Sees.at(xs, n, new2, old2, ks2, Sp.At.list{a})

def cell.keep(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +n: Words(), +new2: Spots(), +old2: Spots(), +ks2: Spots(),
  keeps: Hp.Keeps(m, new, old, n, new2, old2), +ss: Hp.Spots.same(ks, m, n), +ms: Hp.Spots.more(ks, ks2), +w: Nt.Wd, c: Sh.Cell.of(t, d, xs, m, new, old, ks, w), ih: Kept(xs, m, n, ks, ks2)) ->
  Sh.Sees.at(Sp.Tree.cell{t, d, xs}, n, new2, old2, ks2, Sp.At.word{w}):
  (+sn, (+so, (+mn, (+mo, sb)))) = keeps
  (+a, (+o, (e, (+size, (+some, wh))))) = c
  match wh:
    case Inl{(+has, kids)}:
      +k = Sp.Tree.count(xs)
      +same = Kp.same.at(new, m, n, a, k, sn, has)
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Sh.Sees.at(Sp.Tree.cell{t, d, xs}, n, new2, old2, ks2, Sp.At.word{_})
      word.out(t, d, xs, n, new2, old2, ks2, a, o, (Kp.size.keep(t, k, m, n, a, some, same, size), (some,
        Inl{(Kp.has.more(new, new2, mn, a, k, has), ih(new, old, new2, old2, (sn, (so, (mn, (mo, sb)))), a, same, kids))})))
    case Inr{Inl{(+has, kids)}}:
      +k = Sp.Tree.count(xs)
      +same = Kp.same.at(old, m, n, a, k, so, has)
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Sh.Sees.at(Sp.Tree.cell{t, d, xs}, n, new2, old2, ks2, Sp.At.word{_})
      word.out(t, d, xs, n, new2, old2, ks2, a, o, (Kp.size.keep(t, k, m, n, a, some, same, size), (some,
        Inr{Inl{(Kp.has.more(old, old2, mo, a, k, has), ih(Nil{}, Sp.Spots.gen(old, a), Nil{}, Sp.Spots.gen(old2, a), (Unit{}, (Kp.same.gen(old, a, m, n, so), (Kp.more.refl(Nil{}), (Kp.more.gen(old, old2, mo, a), sb)))), a, same, kids))}})))
    case Inr{Inr{Inl{(+has, (bare, kids))}}}:
      +k = Sp.Tree.count(xs)
      +same = Kp.same.at(ks, m, n, a, k, ss, has)
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Sh.Sees.at(Sp.Tree.cell{t, d, xs}, n, new2, old2, ks2, Sp.At.word{_})
      word.out(t, d, xs, n, new2, old2, ks2, a, o, (Kp.size.keep(t, k, m, n, a, some, same, size), (some,
        Inr{Inr{Inl{(Kp.has.more(ks, ks2, ms, a, k, has), (bare, ih(Nil{}, Nil{}, Nil{}, Nil{}, (Unit{}, (Unit{}, (Kp.more.refl(Nil{}), (Kp.more.refl(Nil{}), sb)))), a, same, kids)))}}})))
    case Inr{Inr{Inr{(+f, (+g, (+c2, lv)))}}}:
      +k = Sp.Tree.count(xs)
      +same = Kp.bottom.same(k, a, m, n, c2, g, sb)
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Sh.Sees.at(Sp.Tree.cell{t, d, xs}, n, new2, old2, ks2, Sp.At.word{_})
      word.out(t, d, xs, n, new2, old2, ks2, a, o, (Kp.size.keep(t, k, m, n, a, some, same, size), (some, Inr{Inr{Inr{(f, (g, (c2, Kp.leaves.keep(xs, m, n, a, same, lv))))}}})))

def keep.at(x: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +n: Words(), +new2: Spots(), +old2: Spots(), +ks2: Spots(),
  +keeps: Hp.Keeps(m, new, old, n, new2, old2), +ss: Hp.Spots.same(ks, m, n), +ms: Hp.Spots.more(ks, ks2), p: Sp.At, same: Kp.Same(x, m, n, p), h: Sh.Sees.at(x, m, new, old, ks, p)) ->
  Sh.Sees.at(x, n, new2, old2, ks2, p):
  match x p:
    case Sp.Tree.leaf{_} Sp.At.word{_}:
      h
    case Sp.Tree.leaf{_} Sp.At.list{_}:
      match h:
    case Sp.Tree.cell{+t, +d, +xs} Sp.At.word{+w}:
      cell.keep(t, d, xs, m, new, old, ks, n, new2, old2, ks2, keeps, ss, ms, w, Sh.cell.inv(t, d, xs, m, new, old, ks, w, h),
        +new0 => +old0 => +new3 => +old3 => k0 => +a => s0 => h0 => keep.at(xs, m, new0, old0, ks, n, new3, old3, ks2, k0, ss, ms, Sp.At.list{a}, s0, h0))
    case Sp.Tree.cell{_, _, _} Sp.At.list{_}:
      match h:
    case Sp.Tree.nil{} Sp.At.word{_}:
      match h:
    case Sp.Tree.nil{} Sp.At.list{_}:
      Unit{}
    case Sp.Tree.con{_, _} Sp.At.word{_}:
      match h:
    case Sp.Tree.con{+z, +xs} Sp.At.list{+a}:
      (hz, ht) = h
      +k = Sp.Tree.count(xs)
      +s = same
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(n, a), Nt.Mem.get(m, a), Kp.words.first(1n+k, m, n, a, K.le.of_zero(k), s)) : Sh.Sees.at(z, n, new2, old2, ks2, Sp.At.word{_});
        keep.at(z, m, new, old, ks, n, new2, old2, ks2, keeps, ss, ms, Sp.At.word{Nt.Mem.get(m, a)}, Unit{}, hz) : Sh.Sees.at(z, n, new2, old2, ks2, Sp.At.word{Nt.Mem.get(n, a)})),
        keep.at(xs, m, new, old, ks, n, new2, old2, ks2, keeps, ss, ms, Sp.At.list{1n+a}, Kp.words.rest(k, m, n, a, s), ht))

def keep.all(xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +n: Words(), +new2: Spots(), +old2: Spots(), +keeps: Hp.Keeps(m, new, old, n, new2, old2), +ss: Hp.Spots.same(ks, m, n), ws: Words(), h: Lc.Sees.all(xs, m, new, old, ks, ws)) -> Lc.Sees.all(xs, n, new2, old2, ks, ws):
  match xs ws h:
    case Sp.Tree.nil{} Nil{} _:
      Unit{}
    case Sp.Tree.con{+x, +rest} Con{+w, +more} Tuple{a, b}:
      (keep.at(x, m, new, old, ks, n, new2, old2, ks, keeps, ss, Kp.more.refl(ks), Sp.At.word{w}, Unit{}, a), keep.all(rest, m, new, old, ks, n, new2, old2, keeps, ss, more, b))
    case Sp.Tree.nil{} Con{_, _} e:
      match e:
    case Sp.Tree.con{_, _} Nil{} e:
      match e:
    case Sp.Tree.leaf{_} _ e:
      match e:
    case Sp.Tree.cell{_, _, _} _ e:
      match e:

# words see a list when they do at their address
def sees.words(xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat, h: Lc.Sees.all(xs, m, new, old, ks, Hp.Mem.words(Sp.Tree.count(xs), m, a))) -> Sh.Sees.list(xs, m, new, old, ks, a):
  match xs h:
    case Sp.Tree.nil{} _:
      Unit{}
    case Sp.Tree.con{+x, +rest} Tuple{p, q}:
      (p, sees.words(rest, m, new, old, ks, 1n+a, q))
    case Sp.Tree.leaf{_} e:
      match e:
    case Sp.Tree.cell{_, _, _} e:
      match e:

# for the collector, the shown cells are old ones
def all.gc(xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +c: Sh.Cells(ks), ws: Words(), h: Lc.Sees.all(xs, m, new, old, ks, ws)) -> Sp.Holds.all(xs, m, new, Kp.app(old, ks), ws):
  match xs ws h:
    case Sp.Tree.nil{} Nil{} _:
      Unit{}
    case Sp.Tree.con{+x, +rest} Con{+w, +more} Tuple{a, b}:
      (Sh.sees.gc(x, m, new, old, ks, c, Sp.At.word{w}, a), all.gc(rest, m, new, old, ks, c, more, b))
    case Sp.Tree.nil{} Con{_, _} e:
      match e:
    case Sp.Tree.con{_, _} Nil{} e:
      match e:
    case Sp.Tree.leaf{_} _ e:
      match e:
    case Sp.Tree.cell{_, _, _} _ e:
      match e:

# Where a new cell is
# -------------------

# whether new cells go to the nursery
def Small(+q: R.Places, +r: Sp.Regs) -> Bool:
  Nat.is_eq(Hp.Regs.lim(r), Lm.Lim(q))

# no shown cell is in the nursery, or in the old space up to ens
def far.young(ps: Spots(), +lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, +a: Nat, +n: Nat, +la: Sp.Le(lo, a), +up: Sp.Le(Nat.add(n, a), hi), h: Sm.Spots.far(ps, lo, hi, at, ens)) -> Hp.Spots.apart(ps, a, n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+b, +k}, rest} Tuple{Inl{x}, Tuple{_, t}}:
      (Inr{K.le.trans(Nat.add(k, b), lo, a, x, la)}, far.young(rest, lo, hi, at, ens, a, n, la, up, t))
    case Con{Sp.Spot{+b, +k}, rest} Tuple{Inr{x}, Tuple{_, t}}:
      (Inl{K.le.trans(Nat.add(n, a), hi, b, up, x)}, far.young(rest, lo, hi, at, ens, a, n, la, up, t))

def far.aged(ps: Spots(), +lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, +a: Nat, +n: Nat, +la: Sp.Le(at, a), +up: Sp.Le(Nat.add(n, a), ens), h: Sm.Spots.far(ps, lo, hi, at, ens)) -> Hp.Spots.apart(ps, a, n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+b, +k}, rest} Tuple{_, Tuple{Inl{x}, t}}:
      (Inr{K.le.trans(Nat.add(k, b), at, a, x, la)}, far.aged(rest, lo, hi, at, ens, a, n, la, up, t))
    case Con{Sp.Spot{+b, +k}, rest} Tuple{_, Tuple{Inr{Tuple{_, Tuple{x, _}}}, t}}:
      (Inl{K.le.trans(Nat.add(n, a), ens, b, up, x)}, far.aged(rest, lo, hi, at, ens, a, n, la, up, t))

# what the places of a lane say: its nursery and its old space are above the bottom frame, and the shown cells are outside of both, up to ens
def Apart(+y: Rt.Layout, +q: R.Places, +ks: Spots(), +ens: Nat) -> Data:
  Sp.And(Sp.Le(4n, Lm.Start(q)), Sp.And(Rv.Before(y, q), Sp.And(Sh.Cells(ks), Sm.Spots.far(ks, Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), ens))))

def none.apart(-ps: Spots(), +a: Nat, +n: Nat, e: {ps == Nil{} : Spots()}) -> Hp.Spots.apart(ps, a, n):
  %Equal.sym(Spots(), ps, Nil{}, e) : Hp.Spots.apart(_, a, n)
  Unit{}

# LEMMA: the free words of a lane, from hp on, are in none of its cells, and in no shown one
def free(+y: Rt.Layout, +q: R.Places, r: Sp.Regs, +new: Spots(), +old: Spots(), +ks: Spots(), +ens: Nat, ap: Apart(y, q, ks, ens), +le: Sp.Le(Sp.Regs.end(r), ens), f: Lc.Fits(y, q, r, new, old), +n: Nat, +room: Sp.Le(Nat.add(n, Sp.Regs.hp(r)), Hp.Regs.most(y, r))) ->
  Sp.And(Sp.Le(4n, Sp.Regs.hp(r)), Sp.And(Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r)), Sp.And(Hp.Spots.apart(new, Sp.Regs.hp(r), n), Sp.And(Hp.Spots.apart(old, Sp.Regs.hp(r), n), Hp.Spots.apart(ks, Sp.Regs.hp(r), n))))):
  match r ap f:
    case Sp.Regs{+hp, +lim, +from, +to, +top, _, +end, _} Tuple{+four, Tuple{+be, Tuple{_, +far}}} Inl{Tuple{+e, Tuple{+fn, Tuple{_, Tuple{+fo, +te}}}}}:
      +st = Lm.Start(q)
      +o = Lm.Old(q)
      +top1 = Nat.add(Rt.Layout.spare(y), Lm.Lim(q))
      +sh = {Wr.fit.le(new, st, hp, fn) : Sp.Le(st, hp)}
      +up = {(%e : Sp.Le(Nat.add(n, hp), Nat.add(Rt.Layout.spare(y), _)); room) : Sp.Le(Nat.add(n, hp), top1)}
      +oe = {K.le.trans(o, top, end, Wr.old.le(from, to, old, o, top, fo), te) : Sp.Le(o, end)}
      (K.le.trans(4n, st, hp, four, sh), ((%Equal.sym(Nat, lim, Lm.Lim(q), e) : Sp.Le(Nat.add(Rt.Layout.spare(y), _), end); K.le.trans(top1, o, end, be, oe)), (Hp.apart.above(new, st, hp, fn, hp, n, K.le.refl(hp)),
        (Wr.old.below(from, to, old, o, top, fo, hp, n, K.le.trans(Nat.add(n, hp), top1, o, up, be)), far.young(ks, st, top1, o, ens, hp, n, sh, up, far)))))
    case Sp.Regs{+hp, +lim, +from, +to, _, _, +end, _} Tuple{+four, Tuple{+be, Tuple{_, +far}}} Inr{Tuple{_, Tuple{+sl, Tuple{_, Tuple{en, Tuple{+fo, Tuple{_, +te}}}}}}}:
      +st = Lm.Start(q)
      +o = Lm.Old(q)
      +top1 = Nat.add(Rt.Layout.spare(y), Lm.Lim(q))
      +oh = {Wr.old.le(from, to, old, o, hp, fo) : Sp.Le(o, hp)}
      +mo = Nat.add(Rt.Layout.spare(y), lim)
      (K.le.trans(4n, st, hp, four, K.le.trans(st, top1, hp, sl, K.le.trans(top1, o, hp, be, oh))), (te, (none.apart(new, hp, n, en),
        (Wr.old.above(from, to, old, o, hp, fo, hp, n, K.le.refl(hp)), far.aged(ks, st, top1, o, ens, hp, n, oh, K.le.trans(Nat.add(n, hp), mo, ens, room, K.le.trans(mo, end, ens, te, le)), far)))))
