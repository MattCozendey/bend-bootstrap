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
    case Sp.Regs{+hp, +lim, +from, +to, _, _, +end, _} Tuple{+four, Tuple{+be, Tuple{_, +far}}} Inr{Tuple{_, Tuple{+sl, Tuple{_, Tuple{en, Tuple{+fo, Tuple{_, Tuple{+te, _}}}}}}}}:
      +st = Lm.Start(q)
      +o = Lm.Old(q)
      +top1 = Nat.add(Rt.Layout.spare(y), Lm.Lim(q))
      +oh = {Wr.old.le(from, to, old, o, hp, fo) : Sp.Le(o, hp)}
      +mo = Nat.add(Rt.Layout.spare(y), lim)
      (K.le.trans(4n, st, hp, four, K.le.trans(st, top1, hp, sl, K.le.trans(top1, o, hp, be, oh))), (te, (none.apart(new, hp, n, en),
        (Wr.old.above(from, to, old, o, hp, fo, hp, n, K.le.refl(hp)), far.aged(ks, st, top1, o, ens, hp, n, oh, K.le.trans(Nat.add(n, hp), mo, ens, room, K.le.trans(mo, end, ens, te, le)), far)))))

# The registers
# -------------

# LEMMA: hp moves up to a, with no new cell
def fits.move(+y: Rt.Layout, +q: R.Places, r: Sp.Regs, +new: Spots(), +old: Spots(), h: Lc.Fits(y, q, r, new, old), +a: Nat, +past: Sp.Le(Sp.Regs.hp(r), a), +room: Sp.Le(a, Hp.Regs.most(y, r))) -> Lc.Fits(y, q, Hp.Regs.at(r, a), new, old):
  match r h:
    case Sp.Regs{+hp, +lim, _, _, +top, _, +end, _} Inl{Tuple{+e, Tuple{fn, Tuple{_, rest}}}}:
      Inl{(e, (Wr.fit.up(new, Lm.Start(q), hp, a, fn, past), ((%e : Sp.Le(a, Nat.add(Rt.Layout.spare(y), _)); room), rest)))}
    case Sp.Regs{+hp, +lim, +from, +to, _, _, +end, _} Inr{Tuple{l, Tuple{s, Tuple{o, Tuple{e, Tuple{fo, Tuple{_, last}}}}}}}:
      Inr{(l, (s, (o, (e, (Wr.old.up(from, to, old, Lm.Old(q), hp, a, fo, past), (room, last))))))}

def small.yes(+q: R.Places, +lim: Nat, e: {lim == Lm.Lim(q) : Nat}) -> {Nat.is_eq(lim, Lm.Lim(q)) == True{} : Bool}:
  %Equal.sym(Nat, lim, Lm.Lim(q), e) : {Nat.is_eq(_, Lm.Lim(q)) == True{} : Bool}
  K.eq.refl(Lm.Lim(q))

# LEMMA: and with the new cell of n words at hp
def fits.cell(+y: Rt.Layout, +q: R.Places, r: Sp.Regs, +new: Spots(), +old: Spots(), h: Lc.Fits(y, q, r, new, old), +n: Nat, +some: Sp.Le(1n, n), +a: Nat, +past: Sp.Le(Nat.add(n, Sp.Regs.hp(r)), a), +room: Sp.Le(a, Hp.Regs.most(y, r))) ->
  Lc.Fits(y, q, Hp.Regs.at(r, a), Hp.New.add(Small(q, r), Sp.Spot{Sp.Regs.hp(r), n}, new), Hp.Old.add(Small(q, r), Sp.Spot{Sp.Regs.hp(r), n}, old)):
  match r h:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inl{Tuple{+e, Tuple{fn, Tuple{_, rest}}}}:
      %Equal.sym(Bool, Nat.is_eq(lim, Lm.Lim(q)), True{}, small.yes(q, lim, e)) :
        Lc.Fits(y, q, Sp.Regs{a, lim, from, to, top, full, end, next}, Hp.New.add(_, Sp.Spot{hp, n}, new), Hp.Old.add(_, Sp.Spot{hp, n}, old))
      Inl{(e, ((some, (past, fn)), ((%e : Sp.Le(a, Nat.add(Rt.Layout.spare(y), _)); room), rest)))}
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inr{Tuple{+l, Tuple{s, Tuple{o, Tuple{e, Tuple{fo, Tuple{_, last}}}}}}}:
      %Equal.sym(Bool, Nat.is_eq(lim, Lm.Lim(q)), False{}, l) :
        Lc.Fits(y, q, Sp.Regs{a, lim, from, to, top, full, end, next}, Hp.New.add(_, Sp.Spot{hp, n}, new), Hp.Old.add(_, Sp.Spot{hp, n}, old))
      Inr{(l, (s, (o, (e, (Wr.old.con(from, to, old, Lm.Old(q), a, hp, n, some, fo, past), (room, last))))))}

# A new cell
# ----------

def cell.run(+m: Words(), r: Sp.Regs, +g: Hp.Eng, +us: Words(), +t: Nt.Cell, +ws: Words(), +h: {Hn.Cell.test(r, g, t, ws) == True{} : Bool}) ->
  {Nt.State.cell(Lm.St(m, r, g, us), t, ws) ==
    Nt.Made{Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), Sp.Regs.hp(r), True{}}, Lm.St(Nt.Mem.put(ws, m, Sp.Regs.hp(r)), Hp.Regs.at(r, Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r))), g, us)} : Nt.Made}:
  match r:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}:
      %Equal.sym(Bool, Hn.Cell.test(Sp.Regs{hp, lim, from, to, top, full, end, next}, g, t, ws), True{}, h) :
        {Nt.State.cell.if(_, t, ws, hp, m, Con{Nt.Wd.adr{lim}, Con{from, Con{to, Con{Nt.Wd.adr{top}, Con{Nt.Wd.adr{full}, Con{Nt.Wd.adr{end}, Con{next, us}}}}}}}, Hp.Eng.pages(g), Hp.Eng.max(g), Hp.Eng.oks(g)) ==
          Nt.Made{Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), hp, True{}}, Lm.St(Nt.Mem.put(ws, m, hp), Sp.Regs{Nat.add(Nv.Wds.length(ws), hp), lim, from, to, top, full, end, next}, g, us)} : Nt.Made}
      {==}

def cell.test(+r: Sp.Regs, +g: Hp.Eng, +t: Nt.Cell, +ws: Words(), +four: Sp.Le(4n, Sp.Regs.hp(r)), +top: Sp.Le(Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r)), Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), +fl: {Nt.Wd.all_flagged(ws) == True{} : Bool}, +shape: Hp.Cell.shape(t, ws)) ->
  {Hn.Cell.test(r, g, t, ws) == True{} : Bool}:
  +n = Nv.Wds.length(ws)
  +a = Nat.is_lt(Nt.Flat.at(), Sp.Regs.hp(r))
  +b = Nat.is_le(Nat.add(n, Sp.Regs.hp(r)), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()))
  K.and.i(Bool.and(a, b), Nt.Cell.fits(t, n, ws), K.and.i(a, b, K.le.lt(Nt.Flat.at(), Sp.Regs.hp(r), K.le.trans(2n, 4n, Sp.Regs.hp(r), {==}, four)), top), Z.shape.fits(t, ws, fl, shape))

# the words of a new cell, from the address a on
def cell.list(+m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +ws: Words(), +xs: Sp.Tree, +a: Nat, +cnt: {Nv.Wds.length(ws) == Sp.Tree.count(xs) : Nat}, held: Lc.Sees.all(xs, Nt.Mem.put(ws, m, a), new, old, ks, ws)) -> Sh.Sees.list(xs, Nt.Mem.put(ws, m, a), new, old, ks, a):
  sees.words(xs, Nt.Mem.put(ws, m, a), new, old, ks, a,
    (%cnt : Lc.Sees.all(xs, Nt.Mem.put(ws, m, a), new, old, ks, Hp.Mem.words(_, Nt.Mem.put(ws, m, a), a));
     %Equal.sym(Words(), Hp.Mem.words(Nv.Wds.length(ws), Nt.Mem.put(ws, m, a), a), ws, Hp.put.words(ws, m, a)) : Lc.Sees.all(xs, Nt.Mem.put(ws, m, a), new, old, ks, _); held))

def more.list(+xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +new2: Spots(), +old2: Spots(), +a: Nat, k: Hp.Keeps(m, new, old, m, new2, old2), h: Sh.Sees.list(xs, m, new, old, ks, a)) -> Sh.Sees.list(xs, m, new2, old2, ks, a):
  keep.at(xs, m, new, old, ks, m, new2, old2, ks, k, Kp.same.refl(ks, m), Kp.more.refl(ks), Sp.At.list{a}, {==}, h)

# where it is: new is empty when it goes to the old space
def cell.where(b: Bool, +t: Nt.Cell, +xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat, +o: Nat, +from: Nt.Wd, -to: Nt.Wd, +some: Sp.Le(1n, Sp.Tree.count(xs)), +ag: Sp.Alt({b == True{} : Bool}, Sp.And({new == Nil{} : Spots()}, Sp.Regs.aged(from, to, old, o, a))), +h: Sh.Sees.list(xs, m, new, old, ks, a)) ->
  Sh.Where(t, xs, m, Hp.New.add(b, Sp.Spot{a, Sp.Tree.count(xs)}, new), Hp.Old.add(b, Sp.Spot{a, Sp.Tree.count(xs)}, old), ks, a):
  match b ag:
    case True{} _:
      +p = {Sp.Spot{a, Sp.Tree.count(xs)} : Sp.Spot}
      Inl{(Inl{({==}, {==})}, more.list(xs, m, new, old, ks, Con{p, new}, old, a, Ce.keeps.add(True{}, p, m, new, old), h))}
    case False{} Inl{e}:
      K.ff(Sh.Where(t, xs, m, new, Con{Sp.Spot{a, Sp.Tree.count(xs)}, old}, ks, a), e)
    case False{} Inr{Tuple{+en, +fo}}:
      +p = {Sp.Spot{a, Sp.Tree.count(xs)} : Sp.Spot}
      +h1 = {(%en : Sh.Sees.list(xs, m, _, old, ks, a); h) : Sh.Sees.list(xs, m, Nil{}, old, ks, a)}
      Inr{Inl{(Inl{({==}, {==})}, (%Equal.sym(Spots(), Sp.Spots.gen(Con{p, old}, a), Con{p, old}, Wr.gen.new(from, to, old, o, a, Sp.Tree.count(xs), some, fo)) : Sh.Sees.list(xs, m, Nil{}, _, ks, a);
        more.list(xs, m, Nil{}, old, ks, Nil{}, Con{p, old}, a, Ce.keeps.add(False{}, p, m, Nil{}, old), h1)))}}

def room.of(+y: Rt.Layout, +q: R.Places, r: Sp.Regs, +new: Spots(), +old: Spots(), f: Lc.Fits(y, q, r, new, old)) -> Hp.Ex(Nt.Wd, from => Hp.Ex(Nt.Wd, to => Sp.Alt({Small(q, r) == True{} : Bool}, Sp.And({new == Nil{} : Spots()}, Sp.Regs.aged(from, to, old, Lm.Old(q), Sp.Regs.hp(r)))))):
  match r f:
    case Sp.Regs{_, +lim, +from, +to, _, _, _, _} Inl{Tuple{e, _}}:
      (from, (to, Inl{small.yes(q, lim, e)}))
    case Sp.Regs{_, _, +from, +to, _, _, _, _} Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{en, Tuple{fo, _}}}}}}:
      (from, (to, Inr{(en, fo)}))

# the pointer to a new cell sees it
def cell.sees(+q: R.Places, +r: Sp.Regs, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +t: Nt.Cell, +d: Bool, +ws: Words(), +xs: Sp.Tree, +cnt: {Nv.Wds.length(ws) == Sp.Tree.count(xs) : Nat}, sized: Z.Sized(t, Z.len(ws), Z.first(ws)),
  +held: Lc.Sees.all(xs, Nt.Mem.put(ws, m, Sp.Regs.hp(r)), new, old, ks, ws), wh: Hp.Ex(Nt.Wd, from => Hp.Ex(Nt.Wd, to => Sp.Alt({Small(q, r) == True{} : Bool}, Sp.And({new == Nil{} : Spots()}, Sp.Regs.aged(from, to, old, Lm.Old(q), Sp.Regs.hp(r))))))) ->
  Sh.Sees.at(Sp.Tree.cell{t, d, xs}, Nt.Mem.put(ws, m, Sp.Regs.hp(r)), Hp.New.add(Small(q, r), Sp.Spot{Sp.Regs.hp(r), Nv.Wds.length(ws)}, new), Hp.Old.add(Small(q, r), Sp.Spot{Sp.Regs.hp(r), Nv.Wds.length(ws)}, old), ks, Sp.At.word{Nt.Wd.ptr{t, d, Sp.Regs.hp(r), True{}}}):
  (+some, size) = sized
  (+from, (+to, alt)) = wh
  +a = Sp.Regs.hp(r)
  +m2 = Nt.Mem.put(ws, m, a)
  +sm = Small(q, r)
  +k = Sp.Tree.count(xs)
  +one = Hn.cell.some(k, Nv.Wds.length(ws), cnt, some)
  %Equal.sym(Nat, Nv.Wds.length(ws), k, cnt) : Sh.Sees.at(Sp.Tree.cell{t, d, xs}, m2, Hp.New.add(sm, Sp.Spot{a, _}, new), Hp.Old.add(sm, Sp.Spot{a, _}, old), ks, Sp.At.word{Nt.Wd.ptr{t, d, a, True{}}})
  word.out(t, d, xs, m2, Hp.New.add(sm, Sp.Spot{a, k}, new), Hp.Old.add(sm, Sp.Spot{a, k}, old), ks, a, True{},
    (Hn.cell.size(t, m, ws, k, a, cnt, some, size), (one, cell.where(sm, t, xs, m2, new, old, ks, a, Lm.Old(q), from, to, one, alt, cell.list(m, new, old, ks, ws, xs, a, cnt, held)))))

# gc_heap.bend, Cell.made, for a lane
def Cell.made(+y: Rt.Layout, +q: R.Places, +ks: Spots(), +us: Words(), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +t: Nt.Cell, +ws: Words(), +xs: Sp.Tree) -> Data:
  +a = Sp.Regs.hp(r)
  +n = Nv.Wds.length(ws)
  +new2 = Hp.New.add(Small(q, r), Sp.Spot{a, n}, new)
  +old2 = Hp.Old.add(Small(q, r), Sp.Spot{a, n}, old)
  +m2 = Nt.Mem.put(ws, m, a)
  +r2 = Hp.Regs.at(r, Nat.add(n, a))
  +d = Nt.Cell.is_data(t, ws)
  Sp.And({Nt.State.cell(Lm.St(m, r, g, us), t, ws) == Nt.Made{Nt.Wd.ptr{t, d, a, True{}}, Lm.St(m2, r2, g, us)} : Nt.Made}, Sp.And(Lc.Fits(y, q, r2, new2, old2), Sp.And(Hp.Keeps(m, new, old, m2, new2, old2), Sp.And(Sh.Stays(ks, m, m2),
    Sh.Sees.at(Sp.Tree.cell{t, d, xs}, m2, new2, old2, ks, Sp.At.word{Nt.Wd.ptr{t, d, a, True{}}})))))

def bottom.of(+m: Words(), +n: Words(), +new: Spots(), +old: Spots(), k: Hp.Keeps(m, new, old, n, new, old)) -> {Hp.Mem.words(2n, n, Rt.Bottom.frame()) == Hp.Mem.words(2n, m, Rt.Bottom.frame()) : Words()}:
  match k:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, b}}}}:
      b

# LEMMA: a write outside of all that the lane has and all that it sees changes nothing that a word sees
def put(+m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +vs: Words(), +a: Nat, +low: Sp.Le(4n, a), +n: Hp.Spots.apart(new, a, Nv.Wds.length(vs)), +o: Hp.Spots.apart(old, a, Nv.Wds.length(vs)), +s: Hp.Spots.apart(ks, a, Nv.Wds.length(vs))) ->
  Sp.And(Hp.Keeps(m, new, old, Nt.Mem.put(vs, m, a), new, old), Sh.Stays(ks, m, Nt.Mem.put(vs, m, a))):
  +k = Hp.put(m, new, old, vs, a, low, n, o)
  (k, (Wr.same.put(ks, m, vs, a, s), bottom.of(m, Nt.Mem.put(vs, m, a), new, old, k)))

def cell.of(+y: Rt.Layout, +q: R.Places, +ks: Spots(), +us: Words(), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +c: Sh.Cells(ks), +fit: Lc.Fits(y, q, r, new, old), +pg: Sp.Le(Sp.Regs.end(r), Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), +t: Nt.Cell, +ws: Words(), +xs: Sp.Tree,
  +h: Lc.Sees.all(xs, m, new, old, ks, ws), +shape: Hp.Cell.shape(t, ws), +room: Sp.Le(Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r)),
  fr: Sp.And(Sp.Le(4n, Sp.Regs.hp(r)), Sp.And(Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r)), Sp.And(Hp.Spots.apart(new, Sp.Regs.hp(r), Nv.Wds.length(ws)), Sp.And(Hp.Spots.apart(old, Sp.Regs.hp(r), Nv.Wds.length(ws)), Hp.Spots.apart(ks, Sp.Regs.hp(r), Nv.Wds.length(ws))))))) ->
  Cell.made(y, q, ks, us, m, r, g, new, old, t, ws, xs):
  (+four, (+me, (+an, (+ao, +as)))) = fr
  +a = Sp.Regs.hp(r)
  +n = Nv.Wds.length(ws)
  +m2 = Nt.Mem.put(ws, m, a)
  +sm = Small(q, r)
  +p = {Sp.Spot{a, n} : Sp.Spot}
  +hh = all.gc(xs, m, new, old, ks, c, ws, h)
  +sized = Z.shape.size(t, ws, shape)
  +some = L.fst(Sp.Le(1n, n), {Nt.Op.size.of(t, Z.first(ws)) == Some{Nt.Wd.num{Z.len(ws)}} : Maybe<&2, Nt.Wd>}, sized)
  +k = Hp.put(m, new, old, ws, a, four, an, ao)
  +ss = Wr.same.put(ks, m, ws, a, as)
  +top = Nat.mul(Hp.Eng.pages(g), Nt.Page.words())
  (cell.run(m, r, g, us, t, ws, cell.test(r, g, t, ws, four, K.le.trans(Nat.add(n, a), Hp.Regs.most(y, r), top, room, K.le.trans(Hp.Regs.most(y, r), Sp.Regs.end(r), top, me, pg)), Z.all.flagged(xs, m, new, Kp.app(old, ks), ws, hh), shape)),
    (fits.cell(y, q, r, new, old, fit, n, some, Nat.add(n, a), K.le.refl(Nat.add(n, a)), room),
      (Hp.keeps.trans(m, new, old, m2, new, old, m2, Hp.New.add(sm, p, new), Hp.Old.add(sm, p, old), k, Ce.keeps.add(sm, p, m2, new, old)), ((ss, bottom.of(m, m2, new, old, k)),
        cell.sees(q, r, m, new, old, ks, t, Nt.Cell.is_data(t, ws), ws, xs, Hp.holds.count(xs, m, new, Kp.app(old, ks), ws, hh), sized, keep.all(xs, m, new, old, ks, m2, new, old, k, ss, ws, h), room.of(y, q, r, new, old, fit))))))

def cells.of(+y: Rt.Layout, +q: R.Places, +ks: Spots(), +ens: Nat, ap: Apart(y, q, ks, ens)) -> Sh.Cells(ks):
  (_, (_, (c, _))) = ap
  c

# LEMMA: gc_heap.bend, cell, for a lane. ens: the shown cells of the old space's side start there; the pages may be more than those of the lane
def cell(+y: Rt.Layout, +q: R.Places, +ks: Spots(), +ens: Nat, +ap: Apart(y, q, ks, ens), +us: Words(), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +fit: Lc.Fits(y, q, r, new, old), +le: Sp.Le(Sp.Regs.end(r), ens), +pg: Sp.Le(Sp.Regs.end(r), Nat.mul(Hp.Eng.pages(g), Nt.Page.words())),
  +t: Nt.Cell, +ws: Words(), +xs: Sp.Tree, +h: Lc.Sees.all(xs, m, new, old, ks, ws), +shape: Hp.Cell.shape(t, ws), +room: Sp.Le(Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r))) -> Cell.made(y, q, ks, us, m, r, g, new, old, t, ws, xs):
  cell.of(y, q, ks, us, m, r, g, new, old, cells.of(y, q, ks, ens, ap), fit, pg, t, ws, xs, h, shape, room, free(y, q, r, new, old, ks, ens, ap, le, fit, Nv.Wds.length(ws), room))

# Loads
# -----

# each shown cell ends in the first top words
def Under(ps: Spots(), +top: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Sp.Spot{+a, +n}, rest}:
      Sp.And(Sp.Le(Nat.add(n, a), top), Under(rest, top))

def under.has(ps: Spots(), +top: Nat, +a: Nat, +n: Nat, h: Under(ps, top), g: Sp.Spots.has(ps, a, n)) -> Sp.Le(Nat.add(n, a), top):
  match ps h g:
    case Nil{} _ e:
      match e:
    case Con{Sp.Spot{+b, +k}, _} Tuple{x, _} Inl{Tuple{ea, en}}:
      %ea : Sp.Le(Nat.add(n, _), top)
      %en : Sp.Le(Nat.add(_, b), top)
      x
    case Con{Sp.Spot{_, _}, rest} Tuple{_, t} Inr{g0}:
      under.has(rest, top, a, n, t, g0)

def list.at(xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat, h: Sh.Sees.list(xs, m, new, old, ks, a), i: Nat, +x: Sp.Tree, at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}) -> Sh.Sees.at(x, m, new, old, ks, Sp.At.word{Nt.Mem.get(m, Nat.add(i, a))}):
  match xs h i at:
    case Sp.Tree.con{+x1, +rest} Tuple{p, _} 0n e:
      %K.some.inj(Sp.Tree, x1, x, e) : Sh.Sees.at(_, m, new, old, ks, Sp.At.word{Nt.Mem.get(m, a)})
      p
    case Sp.Tree.con{_, +rest} Tuple{_, q} 1n+(+p) e:
      %K.add.succ(p, a) : Sh.Sees.at(x, m, new, old, ks, Sp.At.word{Nt.Mem.get(m, _)})
      list.at(rest, m, new, old, ks, 1n+a, q, p, x, e)
    case Sp.Tree.nil{} _ +i0 e:
      K.none.some(Sp.Tree, Sh.Sees.at(x, m, new, old, ks, Sp.At.word{Nt.Mem.get(m, Nat.add(i0, a))}), x, e)
    case Sp.Tree.leaf{_} _ +i0 e:
      K.none.some(Sp.Tree, Sh.Sees.at(x, m, new, old, ks, Sp.At.word{Nt.Mem.get(m, Nat.add(i0, a))}), x, e)
    case Sp.Tree.cell{_, _, _} _ +i0 e:
      K.none.some(Sp.Tree, Sh.Sees.at(x, m, new, old, ks, Sp.At.word{Nt.Mem.get(m, Nat.add(i0, a))}), x, e)

def Loaded(+m: Words(), +pages: Nat, +new: Spots(), +old: Spots(), +ks: Spots(), +t: Nt.Cell, +w: Nt.Wd, +i: Nat, +x: Sp.Tree) -> Data:
  Hp.Ex(Nt.Wd, v => Sp.And({Nt.Mem.load(m, pages, w, i) == Some{v} : Maybe<&2, Nt.Wd>}, Sp.Alt(Sh.Sees.at(x, m, new, old, ks, Sp.At.word{v}), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {x == Sp.Tree.leaf{v} : Sp.Tree}))))

# the cells of the lane end before the end of its memory
def new.end(+y: Rt.Layout, +q: R.Places, r: Sp.Regs, new: Spots(), +old: Spots(), be: Rv.Before(y, q), fit: Lc.Fits(y, q, r, new, old), +a: Nat, +k: Nat, has: Sp.Spots.has(new, a, k)) -> Sp.Le(Nat.add(k, a), Sp.Regs.end(r)):
  match r new be fit has:
    case Sp.Regs{+hp, _, +from, +to, +top, _, +end, _} +new0 +be0 Inl{Tuple{_, Tuple{fn, Tuple{le, Tuple{fo, te}}}}} g:
      +o = Lm.Old(q)
      K.le.trans(Nat.add(k, a), hp, end, Wr.has.end(new0, Lm.Start(q), hp, a, k, fn, g), K.le.trans(hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), end, le, K.le.trans(Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), o, end, be0, K.le.trans(o, top, end, Wr.old.le(from, to, old, o, top, fo), te))))
    case Sp.Regs{_, _, _, _, _, _, _, _} Nil{} _ Inr{_} g:
      match g:
    case Sp.Regs{_, _, _, _, _, _, +end, _} Con{+p, +rest} _ Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}} _:
      K.ff(Sp.Le(Nat.add(k, a), end), Equal.cong(Spots(), Bool, ps => Hn.is_none(ps), Con{p, rest}, Nil{}, e))

def old.end(+y: Rt.Layout, +q: R.Places, r: Sp.Regs, +new: Spots(), +old: Spots(), fit: Lc.Fits(y, q, r, new, old), +a: Nat, +k: Nat, +some: Sp.Le(1n, k), has: Sp.Spots.has(old, a, k)) -> Sp.Le(Nat.add(k, a), Sp.Regs.end(r)):
  match r fit:
    case Sp.Regs{_, _, +from, +to, +top, _, +end, _} Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{fo, te}}}}}:
      K.le.trans(Nat.add(k, a), top, end, Wr.old.has(from, to, old, Lm.Old(q), top, fo, a, k, some, has), te)
    case Sp.Regs{+hp, +lim, +from, +to, _, _, +end, _} Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{fo, Tuple{x, Tuple{te, _}}}}}}}}:
      K.le.trans(Nat.add(k, a), hp, end, Wr.old.has(from, to, old, Lm.Old(q), hp, fo, a, k, some, has), K.le.trans(hp, Nat.add(Rt.Layout.spare(y), lim), end, x, te))

def load.run(+m: Words(), +pages: Nat, +t: Nt.Cell, +d: Bool, +w: Nt.Wd, +a: Nat, +o: Bool, +i: Nat, +k: Nat, +e: {w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +lt: Sp.Le(1n+i, k), +le: Sp.Le(Nat.add(k, a), Nat.mul(pages, Nt.Page.words()))) ->
  {Nt.Mem.load(m, pages, w, i) == Some{Nt.Mem.get(m, Nat.add(i, a))} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : {Nt.Mem.load(m, pages, _, i) == Some{Nt.Mem.get(m, Nat.add(i, a))} : Maybe<&2, Nt.Wd>}
  Hn.load.run(m, pages, Nat.mul(pages, Nt.Page.words()), t, d, a, o, i, k, {==}, lt, le)

def load.of(+m: Words(), +pages: Nat, +new: Spots(), +old: Spots(), +ks: Spots(), +u: Under(ks, Nat.mul(pages, Nt.Page.words())), +two: Sp.Le(4n, Nat.mul(pages, Nt.Page.words())),
  ne: @+a: Nat -> @+k: Nat -> Sp.Spots.has(new, a, k) -> Sp.Le(Nat.add(k, a), Nat.mul(pages, Nt.Page.words())), oe: @+a: Nat -> @+k: Nat -> Sp.Le(1n, k) -> Sp.Spots.has(old, a, k) -> Sp.Le(Nat.add(k, a), Nat.mul(pages, Nt.Page.words())),
  +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, c: Sh.Cell.of(t, d, xs, m, new, old, ks, w), +i: Nat, +x: Sp.Tree, +at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}) -> Loaded(m, pages, new, old, ks, t, w, i, x):
  (+a, (+o, (+e, (_, (+some, wh))))) = c
  match wh:
    case Inl{(+has, kids)}:
      +k = Sp.Tree.count(xs)
      (Nt.Mem.get(m, Nat.add(i, a)), (load.run(m, pages, t, d, w, a, o, i, k, e, Hn.at.lt(xs, i, x, at), ne(a)(k)(has)), Inl{list.at(xs, m, new, old, ks, a, kids, i, x, at)}))
    case Inr{Inl{(+has, kids)}}:
      +k = Sp.Tree.count(xs)
      +v = Nt.Mem.get(m, Nat.add(i, a))
      (v, (load.run(m, pages, t, d, w, a, o, i, k, e, Hn.at.lt(xs, i, x, at), oe(a)(k)(some)(has)),
        Inl{keep.at(x, m, Nil{}, Sp.Spots.gen(old, a), ks, m, new, old, ks, (Unit{}, (Kp.same.refl(Sp.Spots.gen(old, a), m), (Kp.more.nil(new), (Kp.gen.more(old, a), {==})))), Kp.same.refl(ks, m), Kp.more.refl(ks), Sp.At.word{v}, Unit{}, list.at(xs, m, Nil{}, Sp.Spots.gen(old, a), ks, a, kids, i, x, at))}))
    case Inr{Inr{Inl{(+has, (_, kids))}}}:
      +k = Sp.Tree.count(xs)
      +v = Nt.Mem.get(m, Nat.add(i, a))
      (v, (load.run(m, pages, t, d, w, a, o, i, k, e, Hn.at.lt(xs, i, x, at), under.has(ks, Nat.mul(pages, Nt.Page.words()), a, k, u, has)),
        Inl{keep.at(x, m, Nil{}, Nil{}, ks, m, new, old, ks, (Unit{}, (Unit{}, (Kp.more.nil(new), (Kp.more.nil(old), {==})))), Kp.same.refl(ks, m), Kp.more.refl(ks), Sp.At.word{v}, Unit{}, list.at(xs, m, Nil{}, Nil{}, ks, a, kids, i, x, at))}))
    case Inr{Inr{Inr{(f, (+g, (+n, lv)))}}}:
      +k = Sp.Tree.count(xs)
      (Nt.Mem.get(m, Nat.add(i, a)), (load.run(m, pages, t, d, w, a, o, i, k, e, Hn.at.lt(xs, i, x, at),
        (%Equal.sym(Nat, k, 2n, n) : Sp.Le(Nat.add(_, a), Nat.mul(pages, Nt.Page.words())); %Equal.sym(Nat, a, Rt.Bottom.frame(), g) : Sp.Le(Nat.add(2n, _), Nat.mul(pages, Nt.Page.words())); two)), Inr{(f, Hn.leaves.at(xs, m, a, i, x, lv, at))}))

# LEMMA: gc_heap.bend, load, for a lane: also from a shown cell. The bottom frame has words that are no values
def load(+y: Rt.Layout, +q: R.Places, +ks: Spots(), +m: Words(), +r: Sp.Regs, +pages: Nat, +new: Spots(), +old: Spots(), +fit: Lc.Fits(y, q, r, new, old), +be: Rv.Before(y, q), +pg: Sp.Le(Sp.Regs.end(r), Nat.mul(pages, Nt.Page.words())), +u: Under(ks, Nat.mul(pages, Nt.Page.words())), +two: Sp.Le(4n, Nat.mul(pages, Nt.Page.words())),
  +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, h: Sh.Sees.at(Sp.Tree.cell{t, d, xs}, m, new, old, ks, Sp.At.word{w}), +i: Nat, +x: Sp.Tree, +at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}) -> Loaded(m, pages, new, old, ks, t, w, i, x):
  +top = Nat.mul(pages, Nt.Page.words())
  load.of(m, pages, new, old, ks, u, two, +a => +k => g => K.le.trans(Nat.add(k, a), Sp.Regs.end(r), top, new.end(y, q, r, new, old, be, fit, a, k, g), pg), +a => +k => +s => g => K.le.trans(Nat.add(k, a), Sp.Regs.end(r), top, old.end(y, q, r, new, old, fit, a, k, s, g), pg),
    t, d, xs, w, Sh.cell.inv(t, d, xs, m, new, old, ks, w, h), i, x, at)
