# the heap of a lane is one of a block that runs
# ==============================================
#
# Alive of gc_alive.bend for a lane: the places of the lane are those of a layout of its own (Lane.of), whose new cells always go to the young ones, and its shown cells are old ones.
import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./gc_fits.bend as Ft
import ./gc_ensure.bend as En
import ./gc_alive.bend as Al
import ./lane_regs.bend as R
import ./lane_shown.bend as Sh
import ./lane_room.bend as Lm
import ./lane_reserve.bend as Rv
import ./lane_collect.bend as Lc
import ./lane_heap.bend as Lh

def Spots() -> Data:
  List<&2, Sp.Spot>

# The layout of a lane
# --------------------

# the first word that a cell of a lane may be at: the runtime has the words before it
def Low() -> Nat:
  32n

# the words from Low on up to the end of the room for cells, where Reg.lim is l
def Words(+spare: U32, +l: Nat) -> Nat:
  Nat.sub(Nat.add(U32.to_nat(spare), l), Low())

def Lane.of(y: Rt.Layout, +l: Nat) -> Rt.Layout:
  match y:
    case Rt.Layout{_, _, +spare, slack, pages, _, input, extra}:
      Rt.Layout{32, U32.from_nat(Words(spare, l)), spare, slack, pages, 0, input, extra}

# its limit is that of the lane
def lane.lim(y: Rt.Layout, +l: Nat, +lo: Sp.Le(Low(), Nat.add(Rt.Layout.spare(y), l)), +f: {Nt.Nat.fits(Nat.sub(Nat.add(Rt.Layout.spare(y), l), Low())) == True{} : Bool}) -> {Rt.Layout.lim(Lane.of(y, l)) == l : Nat}:
  match y:
    case Rt.Layout{_, _, +spare, _, _, _, _, _}:
      +n = Words(spare, l)
      +m = Nat.add(U32.to_nat(spare), l)
      %Equal.sym(Nat, U32.to_nat(U32.from_nat(n)), n, K.eq.nat(U32.to_nat(U32.from_nat(n)), n, f)) : {Nat.sub(Nat.add(Low(), _), U32.to_nat(spare)) == l : Nat}
      %Equal.sym(Nat, Nat.add(Low(), n), m, K.le.sub(Low(), m, lo)) : {Nat.sub(_, U32.to_nat(spare)) == l : Nat}
      K.sub.add(U32.to_nat(spare), l)

def lane.spare(y: Rt.Layout, +l: Nat) -> {Rt.Layout.spare(Lane.of(y, l)) == Rt.Layout.spare(y) : Nat}:
  match y:
    case Rt.Layout{_, _, _, _, _, _, _, _}:
      {==}

def lane.start(y: Rt.Layout, +l: Nat) -> {Rt.Layout.start(Lane.of(y, l)) == Low() : Nat}:
  match y:
    case Rt.Layout{_, _, _, _, _, _, _, _}:
      {==}

def lane.grow(y: Rt.Layout, +l: Nat) -> {Rt.Layout.grow(Lane.of(y, l)) == 0n : Nat}:
  match y:
    case Rt.Layout{_, _, _, _, _, _, _, _}:
      {==}

# LEMMA: it is fine for a block
def lane.fine(+y: Rt.Layout, +l: Nat, +sp: Sp.Le(Fl.Split.room(), Rt.Layout.spare(y))) -> Al.Fine(Lane.of(y, l)):
  Inr{(lane.grow(y, l), ((%Equal.sym(Nat, Rt.Layout.start(Lane.of(y, l)), Low(), lane.start(y, l)) : Sp.Le(Nat.add(Fl.Norm.room(), Rt.Strict.fields()), _); {==}),
    (%Equal.sym(Nat, Rt.Layout.spare(Lane.of(y, l)), Rt.Layout.spare(y), lane.spare(y, l)) : Sp.Le(Fl.Split.room(), _); sp)))}

# Cells
# -----

def inside.aged(ps: Spots(), +lo: Nat, +hi: Nat, +top: Nat, +b: Nat, h: Sp.Spots.aged(ps, lo, hi, b), +t: Sp.Le(hi, top)) -> Al.Inside(ps, lo, top):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, 0n}, +rest} Tuple{_, Tuple{+e, +f}}:
      ((Wr.fit.le(rest, lo, a, f), K.le.trans(a, hi, top, e, t)), Al.inside.fit(rest, lo, top, a, f, K.le.trans(a, hi, top, e, t)))
    case Con{Sp.Spot{+a, 1n+(+n)}, +rest} Tuple{+e, +f}:
      +u = K.le.trans(Nat.add(1n+n, a), hi, top, e, t)
      ((Wr.aged.le(rest, lo, a, b, f), u), inside.aged(rest, lo, a, top, b, f, K.le.trans(a, Nat.add(1n+n, a), top, L.le.up(1n+n, a), u)))

def inside.low(ps: Spots(), +lo: Nat, +mid: Nat, +hi: Nat, h: Al.Inside(ps, mid, hi), +t: Sp.Le(lo, mid)) -> Al.Inside(ps, lo, hi):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, +n}, +rest} Tuple{Tuple{x, y}, r}:
      ((K.le.trans(lo, mid, a, t, x), y), inside.low(rest, lo, mid, hi, r, t))

def inside.app(ps: Spots(), +qs: Spots(), +lo: Nat, +hi: Nat, h: Al.Inside(ps, lo, hi), g: Al.Inside(qs, lo, hi)) -> Al.Inside(Kp.app(ps, qs), lo, hi):
  match ps h:
    case Nil{} _:
      g
    case Con{Sp.Spot{+a, +n}, +rest} Tuple{x, r}:
      (x, inside.app(rest, qs, lo, hi, r, g))

def apart.app(ps: Spots(), +qs: Spots(), +a: Nat, +n: Nat, h: Hp.Spots.apart(ps, a, n), g: Hp.Spots.apart(qs, a, n)) -> Hp.Spots.apart(Kp.app(ps, qs), a, n):
  match ps h:
    case Nil{} _:
      g
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{x, r}:
      (x, apart.app(rest, qs, a, n, r, g))

# what a lane says of its cells, without the shown ones
def Own(+y: Rt.Layout, +top: Nat, +r: Sp.Regs, +new: Spots(), +old: Spots()) -> Data:
  Sp.And(Sp.And(Sp.Le(Low(), Sp.Regs.hp(r)), Sp.Le(Sp.Regs.hp(r), Hp.Regs.most(y, r))), Sp.And(Al.Inside(new, Low(), top), Al.Inside(old, Low(), top)))

def own(+y: Rt.Layout, +q: R.Places, r: Sp.Regs, +new: Spots(), +old: Spots(), +be: Rv.Before(y, q), +lo: Sp.Le(Low(), Lm.Start(q)), +top: Nat, +tp: Sp.Le(Sp.Regs.end(r), top), f: Lc.Fits(y, q, r, new, old)) -> Own(y, top, r, new, old):
  match r f:
    case Sp.Regs{+hp, +lim, +from, +to, +up, _, +end, _} Inl{Tuple{+e, Tuple{+fn, Tuple{+m, Tuple{+fo, +te}}}}}:
      +st = Lm.Start(q)
      +o = Lm.Old(q)
      +sh = Wr.fit.le(new, st, hp, fn)
      +ho = K.le.trans(hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), o, m, be)
      +oe = K.le.trans(o, up, end, Wr.old.le(from, to, old, o, up, fo), te)
      ((K.le.trans(Low(), st, hp, lo, sh), (%Equal.sym(Nat, lim, Lm.Lim(q), e) : Sp.Le(hp, Nat.add(Rt.Layout.spare(y), _)); m)),
        (inside.low(new, Low(), st, top, Al.inside.fit(new, st, top, hp, fn, K.le.trans(hp, o, top, ho, K.le.trans(o, end, top, oe, tp))), lo),
          inside.low(old, Low(), o, top, inside.aged(old, o, up, top, Sp.Wd.place(from), Wr.old.aged(from, to, old, o, up, fo), K.le.trans(up, end, top, te, tp)), K.le.trans(Low(), st, o, lo, K.le.trans(st, hp, o, sh, ho)))))
    case Sp.Regs{+hp, +lim, +from, +to, _, _, +end, _} Inr{Tuple{_, Tuple{+sl, Tuple{_, Tuple{en, Tuple{+fo, Tuple{+hm, +me}}}}}}}:
      +st = Lm.Start(q)
      +o = Lm.Old(q)
      +so = K.le.trans(st, Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), o, sl, be)
      +lo2 = K.le.trans(Low(), st, o, lo, so)
      +ht = K.le.trans(hp, Nat.add(Rt.Layout.spare(y), lim), top, hm, K.le.trans(Nat.add(Rt.Layout.spare(y), lim), end, top, me, tp))
      ((K.le.trans(Low(), o, hp, lo2, Wr.old.le(from, to, old, o, hp, fo)), hm),
        ((%Equal.sym(Spots(), new, Nil{}, en) : Al.Inside(_, Low(), top); Unit{}), inside.low(old, Low(), o, top, inside.aged(old, o, hp, top, Sp.Wd.place(from), Wr.old.aged(from, to, old, o, hp, fo), ht), lo2)))

# The heap
# --------

def small(+y: Rt.Layout, r: Sp.Regs, e: {Rt.Layout.lim(Lane.of(y, Hp.Regs.lim(r))) == Hp.Regs.lim(r) : Nat}) -> {Hp.Regs.is_small(Lane.of(y, Hp.Regs.lim(r)), r) == True{} : Bool}:
  match r:
    case Sp.Regs{_, +l, _, _, _, _, _, _}:
      %Equal.sym(Nat, Rt.Layout.lim(Lane.of(y, l)), l, e) : {Nat.is_eq(l, _) == True{} : Bool}
      K.eq.refl(l)

# r with the room up to most, in the terms of the lane's layout
def loose(+y: Rt.Layout, +z: Rt.Layout, +ez: {Rt.Layout.spare(z) == Rt.Layout.spare(y) : Nat}, +es: {Rt.Layout.start(z) == Low() : Nat}, +eg: {Rt.Layout.grow(z) == 0n : Nat}, +r: Sp.Regs, +sm: {Hp.Regs.is_small(z, r) == True{} : Bool},
  +new: Spots(), +old: Spots(), +top: Nat, +a: Sp.Le(Low(), Sp.Regs.hp(r)), +b: Sp.Le(Sp.Regs.hp(r), Hp.Regs.most(y, r)), +c: Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r)), +d: Sp.Le(Sp.Regs.end(r), top),
  +i: Al.Inside(new, Low(), top), +j: Al.Inside(old, Low(), top), +f: Hp.Spots.apart(new, Sp.Regs.hp(r), Al.Free(y, r)), +g: Hp.Spots.apart(old, Sp.Regs.hp(r), Al.Free(y, r))) -> Al.Loose(z, top, r, new, old):
  +em = {(%ez : {Nat.add(_, Hp.Regs.lim(r)) == Hp.Regs.most(z, r) : Nat}; {==}) : {Hp.Regs.most(y, r) == Hp.Regs.most(z, r) : Nat}}
  ((eg, ((%Equal.sym(Nat, Rt.Layout.start(z), Low(), es) : Sp.Le(_, Sp.Regs.hp(r)); a), ((%em : Sp.Le(Sp.Regs.hp(r), _); b), ((%em : Sp.Le(_, Sp.Regs.end(r)); c), d)))),
    (((%Equal.sym(Nat, Rt.Layout.start(z), Low(), es) : Al.Inside(new, _, top); i), (%Equal.sym(Nat, Rt.Layout.start(z), Low(), es) : Al.Inside(old, _, top); j)),
      (((%em : Hp.Spots.apart(new, Sp.Regs.hp(r), Nat.sub(_, Sp.Regs.hp(r))); f), (%em : Hp.Spots.apart(old, Sp.Regs.hp(r), Nat.sub(_, Sp.Regs.hp(r))); g)), sm)))

def before.of(-y: Rt.Layout, -q: R.Places, -ks: Spots(), -ens: Nat, ap: Lh.Apart(y, q, ks, ens)) -> Rv.Before(y, q):
  (_, (b, _)) = ap
  b

def own.low(-y: Rt.Layout, -top: Nat, -r: Sp.Regs, -new: Spots(), -old: Spots(), o: Own(y, top, r, new, old)) -> Sp.And(Sp.Le(Low(), Sp.Regs.hp(r)), Sp.Le(Sp.Regs.hp(r), Hp.Regs.most(y, r))):
  (a, _) = o
  a

def Clear(+y: Rt.Layout, +r: Sp.Regs, +new: Spots(), +old: Spots(), +ks: Spots()) -> Data:
  +n = Al.Free(y, r)
  Sp.And(Sp.Le(4n, Sp.Regs.hp(r)), Sp.And(Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r)), Sp.And(Hp.Spots.apart(new, Sp.Regs.hp(r), n), Sp.And(Hp.Spots.apart(old, Sp.Regs.hp(r), n), Hp.Spots.apart(ks, Sp.Regs.hp(r), n)))))

def pages.most(g: Hp.Eng, e: En.Engine(g)) -> Sp.Le(Hp.Eng.pages(g), U32.to_nat(Sp.Pages.most())):
  match g e:
    case Hp.Eng{+p, +m, _} Tuple{a, b}:
      K.le.trans(p, m, U32.to_nat(Sp.Pages.most()), a, b)

def counts(g: Hp.Eng, e: En.Engine(g)) -> Sp.And(Sp.Le(Hp.Eng.pages(g), Hp.Eng.max(g)), Sp.Upto(Hp.Eng.max(g), Sp.Pages.most())):
  match g e:
    case Hp.Eng{+p, +m, _} Tuple{a, b}:
      (a, Ft.upto.of(m, Sp.Pages.most(), b))

def lane.fits(+y: Rt.Layout, +r: Sp.Regs, +g: Hp.Eng, +e: En.Engine(g), +tp: Sp.Le(Sp.Regs.end(r), Al.Top(g)), +m: Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r))) -> {Nt.Nat.fits(Nat.sub(Hp.Regs.most(y, r), Low())) == True{} : Bool}:
  Ft.below(Nat.sub(Hp.Regs.most(y, r), Low()), Al.Top(g), Ft.cap.of(Sp.Pages.most(), Hp.Eng.pages(g), pages.most(g, e)),
    K.le.trans(Nat.sub(Hp.Regs.most(y, r), Low()), Hp.Regs.most(y, r), Al.Top(g), K.sub.le(Hp.Regs.most(y, r), Low()), K.le.trans(Hp.Regs.most(y, r), Sp.Regs.end(r), Al.Top(g), m, tp)))

def lane.of(+y: Rt.Layout, +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ks: Spots(), +e: En.Engine(g), +tp: Sp.Le(Sp.Regs.end(r), Al.Top(g)), +in: Al.Inside(ks, Low(), Al.Top(g)), o: Own(y, Al.Top(g), r, new, old), c: Clear(y, r, new, old, ks)) ->
  Al.Alive(Lane.of(y, Hp.Regs.lim(r)), Sp.Lim.none{}, Hp.Eng.max(g), r, g, new, Kp.app(old, ks)):
  ((+h1, +h2), (+i, j)) = o
  (_, (+m, (+f1, (f2, f3)))) = c
  +l = Hp.Regs.lim(r)
  +z = Lane.of(y, l)
  +top = Al.Top(g)
  (Inr{loose(y, z, lane.spare(y, l), lane.start(y, l), lane.grow(y, l), r, small(y, r, lane.lim(y, l, K.le.trans(Low(), Sp.Regs.hp(r), Hp.Regs.most(y, r), h1, h2), lane.fits(y, r, g, e, tp, m))),
      new, Kp.app(old, ks), top, h1, h2, m, tp, i, inside.app(old, ks, Low(), top, j, in), f1, apart.app(old, ks, Sp.Regs.hp(r), Al.Free(y, r), f2, f3))},
    (counts(g, e), ((Unit{}, Unit{}), {==})))

# LEMMA: a lane with the cells new and old, that sees the shown cells ks, has a heap for a block. g: the pages of the whole memory
def lane(+y: Rt.Layout, +sp: Sp.Le(Fl.Split.room(), Rt.Layout.spare(y)), +q: R.Places, +lo: Sp.Le(Low(), Lm.Start(q)), +ks: Spots(), +ens: Nat, +ap: Lh.Apart(y, q, ks, ens), +r: Sp.Regs, +le: Sp.Le(Sp.Regs.end(r), ens), +g: Hp.Eng, +new: Spots(), +old: Spots(),
  +f: Lc.Fits(y, q, r, new, old), +e: En.Engine(g), +tp: Sp.Le(Sp.Regs.end(r), Al.Top(g)), +in: Al.Inside(ks, Low(), Al.Top(g))) -> Al.Alive(Lane.of(y, Hp.Regs.lim(r)), Sp.Lim.none{}, Hp.Eng.max(g), r, g, new, Kp.app(old, ks)):
  +top = Al.Top(g)
  +o = own(y, q, r, new, old, before.of(y, q, ks, ens, ap), lo, top, tp, f)
  +h2 = L.snd(Sp.Le(Low(), Sp.Regs.hp(r)), Sp.Le(Sp.Regs.hp(r), Hp.Regs.most(y, r)), own.low(y, top, r, new, old, o))
  lane.of(y, r, g, new, old, ks, e, tp, in, o,
    Lh.free(y, q, r, new, old, ks, ens, ap, le, f, Al.Free(y, r), (%Equal.sym(Nat, Nat.add(Al.Free(y, r), Sp.Regs.hp(r)), Hp.Regs.most(y, r), Al.free.eq(y, r, h2)) : Sp.Le(_, Hp.Regs.most(y, r)); K.le.refl(Hp.Regs.most(y, r)))))
