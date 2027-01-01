# A lane whose memory may grow
# ============================
#
# At the end of a turn Rt.output makes no cell, but the memory may grow. Ow.Own.lane has the registers from the start of a block, with the end of the memory. So here a lane is only its places, Lane, and Live says of each
# state that it is one of a lane with these registers. Free is where the bytes go: past all cells of the lane, and before those that others show, as these are not in its old space up to ens. LEMMAs: put (a write there), and those of
# other files for Live.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../Native/impl.bend as Nt
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/proofs/gc_spec.bend as Sp
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Runtime/proofs/gc_write.bend as Wr
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../../../Runtime/proofs/lane_regs.bend as R
import ../../../Runtime/proofs/lane_room.bend as Lm
import ../../../Runtime/proofs/lane_reserve.bend as Rv
import ../../../Runtime/proofs/lane_collect.bend as Lc
import ../../../Runtime/proofs/lane_heap.bend as Lh
import ../../../Runtime/proofs/lane_own.bend as Lo
import ../../../Runtime/proofs/lane_shown.bend as Shw
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../strict_fields.bend as Sf
import ../../../Runtime/proofs/gc_lin.bend as L
import ../../../Runtime/proofs/gc_ensure.bend as En
import ../../../Runtime/proofs/gc_fits.bend as Ft
import ../../../Runtime/proofs/gc_reach.bend as Rh
import ../../../Runtime/proofs/gc_collect.bend as Gl
import ../../../Runtime/proofs/gc_grow.bend as Go
import ../../../Runtime/proofs/gc_keep.bend as Kp
import ../../../Runtime/proofs/gc_mem.bend as M
import ../../../Runtime/proofs/gc_sim.bend as Sm
import ../../../Flow/impl.bend as Fl
import ../../../Flow/spec.bend as Fs
import ../sim_spec.bend as Ss
import ./sim_spec.bend as SsQ
import ./deep.bend as Dp
import ../turn_spec.bend as Ts

type Rec is Data:
  Rec{q: R.Places, ks: List<&2, Sp.Spot>, ens: Nat, m0: List<&2, Nt.Wd>, ts: List<&2, Sp.Spot>}

def Rec.q(l: Rec) -> R.Places:
  match l:
    case Rec{q, _, _, _, _}:
      q

def Rec.ks(l: Rec) -> List<&2, Sp.Spot>:
  match l:
    case Rec{_, ks, _, _, _}:
      ks

def Rec.ens(l: Rec) -> Nat:
  match l:
    case Rec{_, _, e, _, _}:
      e

def Rec.m0(l: Rec) -> List<&2, Nt.Wd>:
  match l:
    case Rec{_, _, _, m, _}:
      m

def Rec.ts(l: Rec) -> List<&2, Sp.Spot>:
  match l:
    case Rec{_, _, _, _, ts}:
      ts

def Rec.is(+l: Rec) -> Data:
  Sp.And(Sp.Le(Nu.n24(), Lm.Start(Rec.q(l))), Sp.And(Dp.Past(Rec.ks(l)), Dp.Past(Rec.ts(l))))

def Lane() -> Data:
  Hp.Ex(Rec, l => Rec.is(l))

def rec(l: Lane()) -> Rec:
  (r, _) = l
  r

def q(+l: Lane()) -> R.Places:
  Rec.q(rec(l))

def ks(+l: Lane()) -> List<&2, Sp.Spot>:
  Rec.ks(rec(l))

def ts(+l: Lane()) -> List<&2, Sp.Spot>:
  Rec.ts(rec(l))

def ens(+l: Lane()) -> Nat:
  Rec.ens(rec(l))

def none() -> Sp.Regs:
  Sp.Regs{0n, 0n, Nt.Wd.nil{}, Nt.Wd.nil{}, 0n, 0n, 0n, Nt.Wd.nil{}}

# the lane with the registers r and pg pages at the start. Its registers behind the first eight are not here: lane_regs.bend, same, gives a run with them
def at(+l: Lane(), +r: Sp.Regs, +pg: Nat) -> Ow.Own:
  Ow.Own.lane{q(l), ks(l), ens(l), r, Rec.m0(rec(l)), Nil{}, ts(l), pg, 0n, Ts.Turn.frame()}

# for all that does not look at them
def own(+l: Lane()) -> Ow.Own:
  at(l, none(), 0n)

def is.deep(l: Lane()) -> Rec.is(rec(l)):
  match l:
    case Tuple{r, h}:
      h

# the frame that is known by its word is the bottom one
def deep.of(-l: Rec, h: Rec.is(l)) -> Sp.And(Sp.Le(Nu.n24(), Lm.Start(Rec.q(l))), Sp.And(Dp.Past(Rec.ks(l)), Sp.And(Dp.Past(Rec.ts(l)), {Ts.Turn.frame() == Ts.Turn.frame() : Nt.Wd}))):
  (a, (b, c)) = h
  (a, (b, (c, {==})))

def deep.at(+l: Lane(), +r: Sp.Regs, +pg: Nat) -> Dp.Deep():
  (at(l, r, pg), deep.of(rec(l), is.deep(l)))

def deep(+l: Lane()) -> Dp.Deep():
  deep.at(l, none(), 0n)

# The heap
# --------

# the memory ends where its pages do, it stays before ens and has the first pages, and the engine and the registers are of lq
def Ending(+l: Lane(), +y: Rt.Layout, +lq: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng) -> Data:
  Sp.And({Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(En.Engine(g), Sp.And(Sp.Le(Nat.mul(max, Nt.Page.words()), ens(l)), Sp.And(Sp.Lim.grants(y, lq, Hp.Eng.max(g), Hp.Eng.oks(g)), Sp.And(Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), Sp.Lim.bounds(y, lq, r))))))

def Live(+l: Lane(), +y: Rt.Layout, +lq: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>) -> Data:
  Sp.And(Ow.Live(at(l, r, Hp.Eng.pages(g)), y, lq, max, r, g, new, old), Ending(l, y, lq, max, r, g))

def Here.live(+l: Lane(), x: Ss.Fix, h: Ss.Here) -> Data:
  match x h:
    case Ss.Fix{+y, +lq, +max, _, _} Ss.Here{+m, +r, +g, +new, +old}:
      Sp.And(Live(l, y, lq, max, r, g, new, old), Ow.Flats(own(l), m, max))

def Here.tight(+l: Lane(), x: Ss.Fix, +h: Ss.Here) -> Data:
  Sp.And(Here.live(l, x, h), Ss.Here.room(h, 0n))

def Here.regs(h: Ss.Here) -> Sp.Regs:
  match h:
    case Ss.Here{_, r, _, _, _}:
      r

def Here.pages(h: Ss.Here) -> Nat:
  match h:
    case Ss.Here{_, _, g, _, _}:
      Hp.Eng.pages(g)

# what is asked of the program does not look at the lane
def fine.at(-a: Ow.Own, -b: Ow.Own, x: Ss.Fix, h: SsQ.Fix.fine(a, x)) -> SsQ.Fix.fine(b, x):
  match x:
    case Ss.Fix{_, _, _, _, _}:
      h

# as a block sees it
def here.live(+l: Lane(), x: Ss.Fix, h: Ss.Here, a: Here.live(l, x, h)) -> SsQ.Here.live(at(l, Here.regs(h), Here.pages(h)), x, h):
  match x h a:
    case Ss.Fix{_, _, _, _, _} Ss.Here{_, _, _, _, _} Tuple{Tuple{v, _}, f}:
      (v, f)

def live.out(-l: Lane(), -y: Rt.Layout, -lq: Sp.Lim, -max: Nat, -st: List<&2, Fl.Block>, -ps: List<&2, Fs.Part>, -m: List<&2, Nt.Wd>, -r: Sp.Regs, -g: Hp.Eng, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>,
  live: Here.live(l, Ss.Fix{y, lq, max, st, ps}, Ss.Here{m, r, g, new, old})) -> Live(l, y, lq, max, r, g, new, old):
  (a, _) = live
  a

def live.flats(-l: Lane(), -y: Rt.Layout, -lq: Sp.Lim, -max: Nat, -st: List<&2, Fl.Block>, -ps: List<&2, Fs.Part>, -m: List<&2, Nt.Wd>, -r: Sp.Regs, -g: Hp.Eng, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>,
  live: Here.live(l, Ss.Fix{y, lq, max, st, ps}, Ss.Here{m, r, g, new, old})) -> Ow.Flats(own(l), m, max):
  (_, a) = live
  a

def live.in(-l: Lane(), -y: Rt.Layout, -lq: Sp.Lim, -max: Nat, -st: List<&2, Fl.Block>, -ps: List<&2, Fs.Part>, -m: List<&2, Nt.Wd>, -r: Sp.Regs, -g: Hp.Eng, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>,
  live: Live(l, y, lq, max, r, g, new, old), flats: Ow.Flats(own(l), m, max)) -> Here.live(l, Ss.Fix{y, lq, max, st, ps}, Ss.Here{m, r, g, new, old}):
  (live, flats)

# the heap in the memory n
def flats.in(+l: Lane(), x: Ss.Fix, -m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, live: Here.live(l, x, Ss.Here{m, r, g, new, old}), f: Ow.Flats(own(l), n, Hp.Eng.max(g))) -> Here.live(l, x, Ss.Here{n, r, g, new, old}):
  match x live:
    case Ss.Fix{+y, +lq, +max, _, _} Tuple{Tuple{+v, e}, _}:
      ((v, e), (%Ow.max.eq(at(l, r, Hp.Eng.pages(g)), y, lq, max, r, g, new, old, v) : Ow.Flats(own(l), n, _); f))

def block(-l: Lane(), -y: Rt.Layout, -lq: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, live: Live(l, y, lq, max, r, g, new, old)) -> Ow.Live(at(l, r, Hp.Eng.pages(g)), y, lq, max, r, g, new, old):
  (v, _) = live
  v

def ending(-l: Lane(), -y: Rt.Layout, -lq: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, live: Live(l, y, lq, max, r, g, new, old)) -> Ending(l, y, lq, max, r, g):
  (_, e) = live
  e

def end.eq(-l: Lane(), -y: Rt.Layout, -lq: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, live: Live(l, y, lq, max, r, g, new, old)) -> {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}:
  (_, (e, _)) = live
  e

def end.is(+l: Lane(), +y: Rt.Layout, +lq: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Live(l, y, lq, max, r, g, new, old)) -> {Sp.Regs.end(r) == Ow.Top(g) : Nat}:
  Equal.trans(Nat, Sp.Regs.end(r), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), Ow.Top(g), end.eq(l, y, lq, max, r, g, new, old, live), Equal.sym(Nat, Ow.Top(g), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), Ow.pages(g)))

# LEMMA: gc_heap.bend, store
def store(+l: Lane(), +y: Rt.Layout, +lq: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Live(l, y, lq, max, r, g, new, old), +a: Nat, +w: Nt.Wd, +le: Sp.Lt(a, Sp.Regs.end(r)), +no: {Nat.is_eq(a, Nt.Flat.at()) == False{} : Bool}) ->
  {Nt.State.store(Ow.state(own(l), m, r, g), a, w) == Some{Ow.state(own(l), Nt.Mem.put([w], m, a), r, g)} : Maybe<&2, Nt.State>}:
  Ow.store(at(l, r, Hp.Eng.pages(g)), y, lq, max, m, r, g, new, old, block(l, y, lq, max, r, g, new, old, live), a, w,
    (%end.is(l, y, lq, max, r, g, new, old, live) : Sp.Lt(a, _); le), no)

# The free words
# --------------

# where Rt.done puts the bytes (Rt.Exp.free with the place of the lane)
def Free.of(+p: R.Places, r: Sp.Regs, +y: Rt.Layout) -> Nat:
  match r:
    case Sp.Regs{+hp, +lim, _, _, +top, _, _, _}:
      Bool.pick(Nat, Nat.is_eq(lim, Lm.Lim(p)), top, Nat.add(Rt.Layout.spare(y), hp))

def Free(+l: Lane(), +r: Sp.Regs, +y: Rt.Layout) -> Nat:
  Free.of(q(l), r, y)

def ended.free(+l: Lane(), r: Sp.Regs, +y: Rt.Layout, -a: Nat) -> {Free(l, Hp.Regs.ended(r, a), y) == Free(l, r, y) : Nat}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

# past the places
def Beyond(+p: R.Places, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +end: Nat, +f: Nat) -> Type:
  Sp.And(Sp.Le(Lm.Old(p), f), Sp.Le(f, Nat.add(end, end))) & (@+c: Nat -> Sp.Le(f, c) -> Sp.And(Hp.Spots.apart(new, c, 1n), Hp.Spots.apart(old, c, 1n)))

def pick.yes(b: Bool, -x: Nat, -z: Nat, e: {b == True{} : Bool}) -> {Bool.pick(Nat, b, x, z) == x : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ft({z == x : Nat}, Equal.sym(Bool, False{}, True{}, e))

def pick.no(b: Bool, -x: Nat, -z: Nat, e: {b == False{} : Bool}) -> {Bool.pick(Nat, b, x, z) == z : Nat}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft({x == z : Nat}, e)

def beyond.fits(+y: Rt.Layout, +p: R.Places, r: Sp.Regs, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +be: Rv.Before(y, p), f: Lc.Fits(y, p, r, new, old)) ->
  Beyond(p, new, old, Sp.Regs.end(r), Free.of(p, r, y)):
  match r f:
    case Sp.Regs{+hp, +lim, +from, +to, +top, _, +end, _} Inl{Tuple{+e, Tuple{+fn, Tuple{+m, Tuple{+fo, +te}}}}}:
      +o = Lm.Old(p)
      +ot = {Wr.old.le(from, to, old, o, top, fo) : Sp.Le(o, top)}
      +ho = {K.le.trans(hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(p)), o, m, be) : Sp.Le(hp, o)}
      %Equal.sym(Nat, Bool.pick(Nat, Nat.is_eq(lim, Lm.Lim(p)), top, Nat.add(Rt.Layout.spare(y), hp)), top, pick.yes(Nat.is_eq(lim, Lm.Lim(p)), top, Nat.add(Rt.Layout.spare(y), hp), Lh.small.yes(p, lim, e))) : Beyond(p, new, old, end, _)
      ((ot, K.le.trans(top, end, Nat.add(end, end), te, K.le.add(end, end))), +c => +le => (Hp.apart.above(new, Lm.Start(p), hp, fn, c, 1n, K.le.trans(hp, o, c, ho, K.le.trans(o, top, c, ot, le))), Wr.old.above(from, to, old, o, top, fo, c, 1n, le)))
    case Sp.Regs{+hp, +lim, +from, +to, +top, _, +end, _} Inr{Tuple{no, Tuple{_, Tuple{_, Tuple{+en, Tuple{+fo, Tuple{+m, Tuple{+te, _}}}}}}}}:
      +o = Lm.Old(p)
      +sp = Rt.Layout.spare(y)
      +oh = {Wr.old.le(from, to, old, o, hp, fo) : Sp.Le(o, hp)}
      +up = {L.le.up(sp, hp) : Sp.Le(hp, Nat.add(sp, hp))}
      %Equal.sym(Nat, Bool.pick(Nat, Nat.is_eq(lim, Lm.Lim(p)), top, Nat.add(sp, hp)), Nat.add(sp, hp), pick.no(Nat.is_eq(lim, Lm.Lim(p)), top, Nat.add(sp, hp), no)) : Beyond(p, new, old, end, _)
      ((K.le.trans(o, hp, Nat.add(sp, hp), oh, up), L.lin([sp, hp, lim, end], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{3n}, L.V{3n}}, [L.F{L.V{1n}, L.P{L.V{0n}, L.V{2n}}}, L.F{L.P{L.V{0n}, L.V{2n}}, L.V{3n}}, L.F{L.P{L.V{0n}, L.V{2n}}, L.V{3n}}], (m, (te, (te, Unit{}))), {==})),
        +c => +le => (Lh.none.apart(new, c, 1n, en), Wr.old.above(from, to, old, o, hp, fo, c, 1n, K.le.trans(hp, Nat.add(sp, hp), c, up, le))))

def lane.fits(-l: Lane(), -y: Rt.Layout, -lq: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, live: Live(l, y, lq, max, r, g, new, old)) -> Lc.Fits(y, q(l), r, new, old):
  ((f, _), _) = live
  f

def lane.apart(-l: Lane(), -y: Rt.Layout, -lq: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, live: Live(l, y, lq, max, r, g, new, old)) -> Lh.Apart(y, q(l), ks(l), ens(l)):
  ((_, (((a, _), _), _)), _) = live
  a

def lane.other(-l: Lane(), -y: Rt.Layout, -lq: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, live: Live(l, y, lq, max, r, g, new, old)) -> Sp.And(Lh.Apart(y, q(l), ts(l), ens(l)), Shw.High(ts(l))):
  ((_, (_, (a, _))), _) = live
  a

def lane.before(-l: Lane(), -y: Rt.Layout, -lq: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, live: Live(l, y, lq, max, r, g, new, old)) -> Rv.Before(y, q(l)):
  ((_, ((((_, (b, _)), _), _), _)), _) = live
  b

def lane.ens(-l: Lane(), -y: Rt.Layout, -lq: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, live: Live(l, y, lq, max, r, g, new, old)) -> Sp.Le(Sp.Regs.end(r), ens(l)):
  ((_, (((_, (e, _)), _), _)), _) = live
  e

def beyond(+l: Lane(), +y: Rt.Layout, +lq: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Live(l, y, lq, max, r, g, new, old)) -> Beyond(q(l), new, old, Sp.Regs.end(r), Free(l, r, y)):
  beyond.fits(y, q(l), r, new, old, lane.before(l, y, lq, max, r, g, new, old, live), lane.fits(l, y, lq, max, r, g, new, old, live))

# the nursery starts before the old space
def start.old(+y: Rt.Layout, +p: R.Places, r: Sp.Regs, +old: List<&2, Sp.Spot>, +be: Rv.Before(y, p), +nw: List<&2, Sp.Spot>, f: Lc.Fits(y, p, r, nw, old)) -> Sp.Le(Lm.Start(p), Lm.Old(p)):
  match r f:
    case Sp.Regs{+hp, _, _, _, _, _, _, _} Inl{Tuple{_, Tuple{fn, Tuple{m, _}}}}:
      K.le.trans(Lm.Start(p), Nat.add(Rt.Layout.spare(y), Lm.Lim(p)), Lm.Old(p), K.le.trans(Lm.Start(p), hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(p)), Wr.fit.le(nw, Lm.Start(p), hp, fn), m), be)
    case Sp.Regs{_, _, _, _, _, _, _, _} Inr{Tuple{_, Tuple{s, _}}}:
      K.le.trans(Lm.Start(p), Nat.add(Rt.Layout.spare(y), Lm.Lim(p)), Lm.Old(p), s, be)

def old.low(+y: Rt.Layout, +p: R.Places, +vs: List<&2, Sp.Spot>, +en: Nat, +r: Sp.Regs, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, a: Lh.Apart(y, p, vs, en), +f: Lc.Fits(y, p, r, new, old)) -> Sp.And(Sp.Le(4n, Lm.Old(p)), Sm.Spots.far(vs, Lm.Start(p), Nat.add(Rt.Layout.spare(y), Lm.Lim(p)), Lm.Old(p), en)):
  (+four, (+be, (_, +far))) = a
  (K.le.trans(4n, Lm.Start(p), Lm.Old(p), four, start.old(y, p, r, old, be, new, f)), far)

def beyond.old(-p: R.Places, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, -end: Nat, -f: Nat, b: Beyond(p, new, old, end, f)) -> Sp.Le(Lm.Old(p), f):
  ((o, _), _) = b
  o

def beyond.two(-p: R.Places, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, -end: Nat, -f: Nat, b: Beyond(p, new, old, end, f)) -> Sp.Le(f, Nat.add(end, end)):
  ((_, t), _) = b
  t

def beyond.apart(-p: R.Places, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, -end: Nat, -f: Nat, b: Beyond(p, new, old, end, f), +c: Nat, +le: Sp.Le(f, c)) -> Sp.And(Hp.Spots.apart(new, c, 1n), Hp.Spots.apart(old, c, 1n)):
  (_, a) = b
  a(c)(le)

# LEMMA low: the bytes go past the bottom frame. two: not too far past the end of the memory
def low(+l: Lane(), +y: Rt.Layout, +lq: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Live(l, y, lq, max, r, g, new, old)) -> Sp.Le(4n, Free(l, r, y)):
  K.le.trans(4n, Lm.Old(q(l)), Free(l, r, y), L.fst(Sp.Le(4n, Lm.Old(q(l))), Sm.Spots.far(ks(l), Lm.Start(q(l)), Nat.add(Rt.Layout.spare(y), Lm.Lim(q(l))), Lm.Old(q(l)), ens(l)), old.low(y, q(l), ks(l), ens(l), r, new, old, lane.apart(l, y, lq, max, r, g, new, old, live), lane.fits(l, y, lq, max, r, g, new, old, live))),
    beyond.old(q(l), new, old, Sp.Regs.end(r), Free(l, r, y), beyond(l, y, lq, max, r, g, new, old, live)))

def two(+l: Lane(), +y: Rt.Layout, +lq: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Live(l, y, lq, max, r, g, new, old)) -> Sp.Le(Free(l, r, y), Nat.add(Sp.Regs.end(r), Sp.Regs.end(r))):
  beyond.two(q(l), new, old, Sp.Regs.end(r), Free(l, r, y), beyond(l, y, lq, max, r, g, new, old, live))

def put.own(+l: Lane(), +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +m: List<&2, Nt.Wd>, +v: Nt.Wd, +c: Nat, +four: Sp.Le(4n, c), a: Sp.And(Hp.Spots.apart(new, c, 1n), Hp.Spots.apart(old, c, 1n)), k: Hp.Spots.apart(ks(l), c, 1n), k2: Hp.Spots.apart(ts(l), c, 1n)) -> Ow.Keeps(own(l), m, new, old, Nt.Mem.put([v], m, c), new, old):
  (+n, +o) = a
  Dp.both(m, new, old, ks(l), ts(l), Nt.Mem.put([v], m, c), Lo.put(m, new, old, ks(l), [v], c, four, n, o, k), Lo.put(m, new, old, ts(l), [v], c, four, n, o, k2))

# LEMMA put: a write there, in the memory, changes nothing that the lane holds
def put(+l: Lane(), +y: Rt.Layout, +lq: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Live(l, y, lq, max, r, g, new, old), +m: List<&2, Nt.Wd>, +v: Nt.Wd, +c: Nat, +from: Sp.Le(Free(l, r, y), c), +lt: Sp.Le(1n+c, Sp.Regs.end(r))) ->
  Ow.Keeps(own(l), m, new, old, Nt.Mem.put([v], m, c), new, old):
  put.own(l, new, old, m, v, c, K.le.trans(4n, Free(l, r, y), c, low(l, y, lq, max, r, g, new, old, live), from), beyond.apart(q(l), new, old, Sp.Regs.end(r), Free(l, r, y), beyond(l, y, lq, max, r, g, new, old, live), c, from),
    Lh.far.aged(ks(l), Lm.Start(q(l)), Nat.add(Rt.Layout.spare(y), Lm.Lim(q(l))), Lm.Old(q(l)), ens(l), c, 1n, K.le.trans(Lm.Old(q(l)), Free(l, r, y), c, beyond.old(q(l), new, old, Sp.Regs.end(r), Free(l, r, y), beyond(l, y, lq, max, r, g, new, old, live)), from),
      K.le.trans(1n+c, Sp.Regs.end(r), ens(l), lt, lane.ens(l, y, lq, max, r, g, new, old, live)),
      L.snd(Sp.Le(4n, Lm.Old(q(l))), Sm.Spots.far(ks(l), Lm.Start(q(l)), Nat.add(Rt.Layout.spare(y), Lm.Lim(q(l))), Lm.Old(q(l)), ens(l)), old.low(y, q(l), ks(l), ens(l), r, new, old, lane.apart(l, y, lq, max, r, g, new, old, live), lane.fits(l, y, lq, max, r, g, new, old, live)))),
    Lh.far.aged(ts(l), Lm.Start(q(l)), Nat.add(Rt.Layout.spare(y), Lm.Lim(q(l))), Lm.Old(q(l)), ens(l), c, 1n, K.le.trans(Lm.Old(q(l)), Free(l, r, y), c, beyond.old(q(l), new, old, Sp.Regs.end(r), Free(l, r, y), beyond(l, y, lq, max, r, g, new, old, live)), from),
      K.le.trans(1n+c, Sp.Regs.end(r), ens(l), lt, lane.ens(l, y, lq, max, r, g, new, old, live)),
      L.snd(Sp.Le(4n, Lm.Old(q(l))), Sm.Spots.far(ts(l), Lm.Start(q(l)), Nat.add(Rt.Layout.spare(y), Lm.Lim(q(l))), Lm.Old(q(l)), ens(l)), old.low(y, q(l), ts(l), ens(l), r, new, old, L.fst(Lh.Apart(y, q(l), ts(l), ens(l)), Shw.High(ts(l)), lane.other(l, y, lq, max, r, g, new, old, live)), lane.fits(l, y, lq, max, r, g, new, old, live)))))

# a write at the address 0
def zero.own(+l: Lane(), +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +m: List<&2, Nt.Wd>, +v: Nt.Wd, a: Sp.And(Hp.Spots.apart(new, 0n, 1n), Hp.Spots.apart(old, 0n, 1n)), k: Hp.Spots.apart(ks(l), 0n, 1n), k2: Hp.Spots.apart(ts(l), 0n, 1n), +two: {Nt.Mem.get(Nt.Wds.set(m, 0n, v), Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}) ->
  Ow.Keeps(own(l), m, new, old, Nt.Wds.set(m, 0n, v), new, old):
  (n, o) = a
  +w = M.words.high(2n, m, 0n, v, Rt.Bottom.frame(), {==})
  (((Wr.same.put(new, m, [v], 0n, n), (Wr.same.put(old, m, [v], 0n, o), (Kp.more.refl(new), (Kp.more.refl(old), w)))), ((Wr.same.put(ks(l), m, [v], 0n, k), w), Inl{two})), (Wr.same.put(ts(l), m, [v], 0n, k2), w))

def is.low(+r: Rec, h: Rec.is(r)) -> Sp.Le(Nu.n24(), Lm.Start(Rec.q(r))):
  (a, _) = h
  a

def is.past(+r: Rec, h: Rec.is(r)) -> Dp.Past(Rec.ks(r)):
  (_, (a, _)) = h
  a

def is.other(+r: Rec, h: Rec.is(r)) -> Dp.Past(Rec.ts(r)):
  (_, (_, a)) = h
  a

def zero(+l: Lane(), +y: Rt.Layout, +lq: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Live(l, y, lq, max, r, g, new, old), +m: List<&2, Nt.Wd>, +v: Nt.Wd, two: {Nt.Mem.get(Nt.Wds.set(m, 0n, v), Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}) ->
  Ow.Keeps(own(l), m, new, old, Nt.Wds.set(m, 0n, v), new, old):
  zero.own(l, new, old, m, v, Dp.lane.cells(y, q(l), r, new, old, is.low(rec(l), is.deep(l)), lane.before(l, y, lq, max, r, g, new, old, live), 0n, {==}, lane.fits(l, y, lq, max, r, g, new, old, live)), Dp.past.apart(ks(l), 0n, {==}, is.past(rec(l), is.deep(l))), Dp.past.apart(ts(l), 0n, {==}, is.other(rec(l), is.deep(l))), two)

# Bounds
# ------

def engine(-l: Lane(), -y: Rt.Layout, -lq: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, live: Live(l, y, lq, max, r, g, new, old)) -> En.Engine(g):
  (_, (_, (e, _))) = live
  e

def within(-l: Lane(), -y: Rt.Layout, -lq: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, live: Live(l, y, lq, max, r, g, new, old)) -> Sp.Le(Nat.mul(max, Nt.Page.words()), ens(l)):
  (_, (_, (_, (e, _)))) = live
  e

def granted(-l: Lane(), -y: Rt.Layout, -lq: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, live: Live(l, y, lq, max, r, g, new, old)) -> Sp.Lim.grants(y, lq, Hp.Eng.max(g), Hp.Eng.oks(g)):
  (_, (_, (_, (_, (e, _))))) = live
  e

def firsts(-l: Lane(), -y: Rt.Layout, -lq: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, live: Live(l, y, lq, max, r, g, new, old)) -> Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)):
  (_, (_, (_, (_, (_, (e, _)))))) = live
  e

def bounds(-l: Lane(), -y: Rt.Layout, -lq: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, live: Live(l, y, lq, max, r, g, new, old)) -> Sp.Lim.bounds(y, lq, r):
  (_, (_, (_, (_, (_, (_, e)))))) = live
  e

def eng.most(g: Hp.Eng, e: En.Engine(g)) -> Sp.And(Sp.Le(Hp.Eng.pages(g), Hp.Eng.max(g)), Sp.Le(Hp.Eng.max(g), U32.to_nat(Sp.Pages.most()))):
  match g:
    case Hp.Eng{_, _, _}:
      e

# LEMMAs: gc_free.bend, cap, end.cap and near.live
def cap(+l: Lane(), +y: Rt.Layout, +lq: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, live: Live(l, y, lq, max, r, g, new, old)) -> Ft.Cap(Sp.Pages.most(), Nat.mul(Hp.Eng.max(g), Nt.Page.words())):
  Ft.cap.of(Sp.Pages.most(), Hp.Eng.max(g), L.snd(Sp.Le(Hp.Eng.pages(g), Hp.Eng.max(g)), Sp.Le(Hp.Eng.max(g), U32.to_nat(Sp.Pages.most())), eng.most(g, engine(l, y, lq, max, r, g, new, old, live))))

def end.cap(+l: Lane(), +y: Rt.Layout, +lq: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Live(l, y, lq, max, r, g, new, old)) -> Sp.Le(Sp.Regs.end(r), Nat.mul(Hp.Eng.max(g), Nt.Page.words())):
  %Equal.sym(Nat, Sp.Regs.end(r), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), end.eq(l, y, lq, max, r, g, new, old, live)) : Sp.Le(_, Nat.mul(Hp.Eng.max(g), Nt.Page.words()))
  L.le.mul(Hp.Eng.pages(g), Hp.Eng.max(g), Nt.Page.words(), L.fst(Sp.Le(Hp.Eng.pages(g), Hp.Eng.max(g)), Sp.Le(Hp.Eng.max(g), U32.to_nat(Sp.Pages.most())), eng.most(g, engine(l, y, lq, max, r, g, new, old, live))))

def near.live(+l: Lane(), +y: Rt.Layout, +lq: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Live(l, y, lq, max, r, g, new, old), +n: Nat,
  h: Sp.Le(n, Nat.add(U32.to_nat(Sp.Ask.most()), Nat.add(Nat.mul(Hp.Eng.max(g), Nt.Page.words()), Nat.mul(Hp.Eng.max(g), Nt.Page.words()))))) -> {Nt.Nat.fits(n) == True{} : Bool}:
  Ft.near(n, Nat.mul(Hp.Eng.max(g), Nt.Page.words()), cap(l, y, lq, max, r, g, new, old, live), h)

# More memory
# -----------

def state.eq(+l: Lane(), +m: List<&2, Nt.Wd>, r: Sp.Regs, +g: Hp.Eng) -> {Hp.State.of(m, r, g) == Ow.state(own(l), m, r, g) : Nt.State}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

def Ensure(+o: Ow.Own, +k: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], Ow.state(o, m, r, g), fs)

def ended.fits(+y: Rt.Layout, +p: R.Places, r: Sp.Regs, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +end: Nat, +up: Sp.Le(Sp.Regs.end(r), end), f: Lc.Fits(y, p, r, new, old)) -> Lc.Fits(y, p, Hp.Regs.ended(r, end), new, old):
  match r f:
    case Sp.Regs{_, _, _, _, +top, _, +e0, _} Inl{Tuple{a, Tuple{b, Tuple{c, Tuple{d, te}}}}}:
      Inl{(a, (b, (c, (d, K.le.trans(top, e0, end, te, up)))))}
    case Sp.Regs{_, +lim, _, _, +top, _, +e0, _} Inr{Tuple{a, Tuple{b, Tuple{c, Tuple{d, Tuple{e, Tuple{f1, Tuple{te, tp}}}}}}}}:
      Inr{(a, (b, (c, (d, (e, (f1, (K.le.trans(Nat.add(Rt.Layout.spare(y), lim), e0, end, te, up), K.le.trans(top, e0, end, tp, up))))))))}

def ended.at(r: Sp.Regs, +end: Nat) -> {Hp.Regs.ended(r, end) == Hp.Regs.at(Hp.Regs.ended(r, end), Sp.Regs.hp(Hp.Regs.ended(r, end))) : Sp.Regs}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

def ended.end(r: Sp.Regs, +end: Nat) -> {end == Sp.Regs.end(Hp.Regs.ended(r, end)) : Nat}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

def grown.max(-g: Hp.Eng, -h: Hp.Eng, gr: En.Grown(g, h)) -> {Hp.Eng.max(h) == Hp.Eng.max(g) : Nat}:
  (e, _) = gr
  e

def grown.pages(-g: Hp.Eng, -h: Hp.Eng, gr: En.Grown(g, h)) -> Sp.Le(Hp.Eng.pages(g), Hp.Eng.pages(h)):
  (_, (e, _)) = gr
  e

def under.up(vs: List<&2, Sp.Spot>, +a: Nat, +b: Nat, +le: Sp.Le(a, b), h: Lh.Under(vs, a)) -> Lh.Under(vs, b):
  match vs h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+x, +k}, rest} Tuple{u, t}:
      (K.le.trans(Nat.add(k, x), a, b, u, le), under.up(rest, a, b, le, t))

def end.top(+y: Rt.Layout, +lq: Sp.Lim, +max: Nat, +h: Hp.Eng, +e: {Hp.Eng.max(h) == max : Nat}, g: En.Engine(h)) -> Sp.Le(Nat.mul(Hp.Eng.pages(h), Nt.Page.words()), Nat.mul(max, Nt.Page.words())):
  %e : Sp.Le(Nat.mul(Hp.Eng.pages(h), Nt.Page.words()), Nat.mul(_, Nt.Page.words()))
  L.le.mul(Hp.Eng.pages(h), Hp.Eng.max(h), Nt.Page.words(), L.fst(Sp.Le(Hp.Eng.pages(h), Hp.Eng.max(h)), Sp.Le(Hp.Eng.max(h), U32.to_nat(Sp.Pages.most())), eng.most(h, g)))

def lane.shown(-l: Lane(), -y: Rt.Layout, -lq: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, live: Live(l, y, lq, max, r, g, new, old)) -> Sp.And(Lh.Under(ks(l), Ow.Top(g)), Shw.High(ks(l))):
  ((_, ((_, (u, _)), _)), _) = live
  u

def shown.up(+l: Lane(), +g: Hp.Eng, +h: Hp.Eng, +le: Sp.Le(Hp.Eng.pages(g), Hp.Eng.pages(h)), s: Sp.And(Lh.Under(ks(l), Ow.Top(g)), Shw.High(ks(l)))) -> Sp.And(Lh.Under(ks(l), Ow.Top(h)), Shw.High(ks(l))):
  (u, i) = s
  (under.up(ks(l), Ow.Top(g), Ow.Top(h), L.le.mul(Hp.Eng.pages(g), Hp.Eng.pages(h), Nt.Page.words(), le), u), i)

# LEMMA: the heap when the memory has grown
def ended.live(+l: Lane(), +y: Rt.Layout, +lq: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Live(l, y, lq, max, r, g, new, old), +end: Nat, +h: Hp.Eng, +pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, +gr: En.Grown(g, h), +up: Sp.Le(Sp.Regs.end(r), end)) ->
  Live(l, y, lq, max, Hp.Regs.ended(r, end), h, new, old):
  +r2 = {Hp.Regs.ended(r, end) : Sp.Regs}
  +mx = {Equal.trans(Nat, Hp.Eng.max(h), Hp.Eng.max(g), max, grown.max(g, h, gr), Ow.max.eq(at(l, r, Hp.Eng.pages(g)), y, lq, max, r, g, new, old, block(l, y, lq, max, r, g, new, old, live))) : {Hp.Eng.max(h) == max : Nat}}
  +en = {Rh.engine.later(g, h, gr, engine(l, y, lq, max, r, g, new, old, live)) : En.Engine(h)}
  +e2 = {Equal.trans(Nat, Sp.Regs.end(r2), end, Nat.mul(Hp.Eng.pages(h), Nt.Page.words()), Equal.sym(Nat, end, Sp.Regs.end(r2), ended.end(r, end)), pg) : {Sp.Regs.end(r2) == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}}
  +wi = {within(l, y, lq, max, r, g, new, old, live) : Sp.Le(Nat.mul(max, Nt.Page.words()), ens(l))}
  ((ended.fits(y, q(l), r, new, old, end, up, lane.fits(l, y, lq, max, r, g, new, old, live)),
    (((lane.apart(l, y, lq, max, r, g, new, old, live), ((%Equal.sym(Nat, Sp.Regs.end(r2), Nat.mul(Hp.Eng.pages(h), Nt.Page.words()), e2) : Sp.Le(_, ens(l)); K.le.trans(Nat.mul(Hp.Eng.pages(h), Nt.Page.words()), Nat.mul(max, Nt.Page.words()), ens(l), end.top(y, lq, max, h, mx, en), wi)),
        (%Equal.sym(Nat, Sp.Regs.end(r2), Nat.mul(Hp.Eng.pages(h), Nt.Page.words()), e2) : Sp.Le(_, Ow.Top(h)); K.le.refl(Ow.Top(h))))),
      (shown.up(l, g, h, grown.pages(g, h, gr), lane.shown(l, y, lq, max, r, g, new, old, live)), (Ow.reach.of(h, en), (ended.at(r, end), mx)))), (lane.other(l, y, lq, max, r, g, new, old, live), {==}))),
    (e2, (en, (wi, (Gl.grants.later(y, lq, g, h, gr, granted(l, y, lq, max, r, g, new, old, live)), (K.le.trans(Rt.Layout.pages(y), Hp.Eng.pages(g), Hp.Eng.pages(h), firsts(l, y, lq, max, r, g, new, old, live), grown.pages(g, h, gr)), Go.bounds.ended(y, lq, r, end, up, bounds(l, y, lq, max, r, g, new, old, live))))))))

# LEMMA: the memory reaches past the bottom frame
def end.low(+l: Lane(), +y: Rt.Layout, +fine: Sp.Layout.fine(y), +lq: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Live(l, y, lq, max, r, g, new, old)) -> Sp.Le(4n, Sp.Regs.end(r)):
  %Equal.sym(Nat, Sp.Regs.end(r), Ow.Top(g), end.is(l, y, lq, max, r, g, new, old, live)) : Sp.Le(4n, _)
  L.fst(Sp.Le(4n, Ow.Top(g)), Sp.Le(Hp.Regs.most(y, r), Ow.Top(g)), Ow.top.of(at(l, r, Hp.Eng.pages(g)), y, fine, lq, max, r, g, new, old, block(l, y, lq, max, r, g, new, old, live)))

# there is no memory for the bytes: nothing is known of it then. This may be for any lane whose memory is not counted
def Full(+lq: Sp.Lim, +r: Nt.Res) -> Data:
  Sp.And(Hp.Ex(Nt.State, s => {r == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res}), {Hp.Lim.is_none(lq) == True{} : Bool})

# where memory is counted, there is room for n words from the address a on, with a grow to spare
def Need.of(+y: Rt.Layout, lq: Sp.Lim, +max: Nat, +a: Nat, +n: Nat) -> Data:
  match lq:
    case Sp.Lim.none{}:
      Unit
    case Sp.Lim.most{_, _}:
      Sp.Le(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nat.add(n, a)), Nat.mul(max, Nt.Page.words()))

def Need(x: Ss.Fix, +a: Nat, +n: Nat) -> Data:
  match x:
    case Ss.Fix{+y, +lq, +max, _, _}:
      Need.of(y, lq, max, a, n)

def need.less.of(+y: Rt.Layout, lq: Sp.Lim, +max: Nat, +a: Nat, +n: Nat, +k: Nat, +le: Sp.Le(k, n), need: Need.of(y, lq, max, a, n)) -> Need.of(y, lq, max, a, k):
  match lq need:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{_, _} +h:
      +pw = Nat.mul(Rt.Layout.grow(y), Nt.Page.words())
      K.le.trans(Nat.add(pw, Nat.add(k, a)), Nat.add(pw, Nat.add(n, a)), Nat.mul(max, Nt.Page.words()), K.le.mono(pw, Nat.add(k, a), Nat.add(n, a), L.le.right(k, n, a, le)), h)

def need.less(x: Ss.Fix, +a: Nat, +n: Nat, +k: Nat, +le: Sp.Le(k, n), need: Need(x, a, n)) -> Need(x, a, k):
  match x need:
    case Ss.Fix{+y, +lq, +max, _, _} h:
      need.less.of(y, lq, max, a, n, k, le, h)

# the room for a grow to the end e
def need.room(+y: Rt.Layout, lq: Sp.Lim, +max: Nat, +a: Nat, +n: Nat, +e: Nat, +le: Sp.Le(e, Nat.add(n, a)), need: Need.of(y, lq, max, a, n)) ->
  Sp.Alt({Hp.Lim.is_none(lq) == True{} : Bool}, Sp.Le(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), e), Nat.mul(max, Nt.Page.words()))):
  match lq need:
    case Sp.Lim.none{} _:
      Inl{{==}}
    case Sp.Lim.most{_, _} +h:
      +pw = Nat.mul(Rt.Layout.grow(y), Nt.Page.words())
      Inr{K.le.trans(Nat.add(pw, e), Nat.add(pw, Nat.add(n, a)), Nat.mul(max, Nt.Page.words()), K.le.mono(pw, e, Nat.add(n, a), le), h)}
