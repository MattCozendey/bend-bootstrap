# collector of a lane: Rt.alloc
# =============================
#
# LEMMA alloc: outside of a stop, for a memory that is not counted, Rt.alloc gives the address of room for the bytes of the host; when these are written there, the lane has the tree of Reg.next as before it (Goes): so do
# the shown cells ks and the other places ts where the lane never writes. Or there is no more memory.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ../lanes.bend as Rl
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as Mm
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./gc_fits.bend as Ft
import ./gc_ensure.bend as En
import ./gc_reach.bend as Re
import ./gc_room.bend as Rm
import ./gc_major.bend as Mj
import ./gc_reserve.bend as Rs
import ./gc_steps.bend as St
import ./gc_collect.bend as Cl
import ./gc_bytes.bend as By
import ./gc_alloc.bend as Al
import ./gc_input.bend as Gi
import ./gc_sim.bend as Sm
import ./gc_young.bend as Yo
import ./gc_marks.bend as Mk
import ./gc_core.bend as Cr
import ./gc_gather.bend as Ga
import ./gc_tidy.bend as Ti
import ./gc_kept.bend as Ke
import ./arr_spec.bend as A
import ./lane_regs.bend as R
import ./lane_shown.bend as Sh
import ./lane_hold.bend as H
import ./lane_room.bend as Lm
import ./lane_reserve.bend as Rv
import ./lane_whole.bend as W
import ./lane_gather.bend as G
import ./lane_major.bend as M
import ./lane_sweep.bend as Sw
import ./lane_rooted.bend as Ro
import ./lane_collect.bend as C
import ./lane_collected.bend as Cd
import ./lane_back.bend as Bk
import ./lane_heap.bend as Lh
import ./lane_outside.bend as Lo
import ./lane_bytes.bend as Lb

def Spots() -> Data:
  List<&2, Sp.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

def Funs() -> Data:
  List<&2, Nt.Fun>

def Blks() -> Data:
  List<&2, A.Blk>

def Bytes() -> Data:
  List<&2, Word(8n)>

def Len(bs: Bytes()) -> Nat:
  List.length(&2, Word(8n), bs)

# The end
# -------

# t: the state before the host writes the bytes, which gives that of m, r and g
type End is Data:
  End.goes{a: Nat, t: Nt.State, m: List<&2, Nt.Wd>, r: Sp.Regs, g: Hp.Eng, old: List<&2, Sp.Spot>}
  End.full{t: Nt.State}

def End.res(e: End) -> Nt.Res:
  match e:
    case End.goes{+a, +t, _, _, _, _}:
      Nt.Res.ret{Nt.Wd.adr{a}, t}
    case End.full{+t}:
      Nt.Res.ret{Nt.Wd.none{}, t}

# what the lane has: x is the tree of Reg.next, with the arrays ds before it
def Goes(+lq: Sp.Lim, +y: Rt.Layout, +q: R.Places, +ks: Spots(), +ts: Spots(), +us: Words(), +m0: Words(), +g0: Hp.Eng, +x: Sp.Tree, +ds: Blks(), +bs: Bytes(), +a: Nat, +t: Nt.State, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +old: Spots()) -> Data:
  +b = Len(bs)
  Sp.And({Nt.State.write(t, a, bs) == Some{Lm.St(m, r, g, us)} : Maybe<&2, Nt.State>}, Sp.And(Sp.And(C.Fits(y, q, r, Nil{}, old), Sp.And({Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(En.Engine(g), Sp.And(En.Grown(g0, g), Sp.Lim.bounds(y, lq, r))))),
    Sp.And(Hp.Ex(Sp.Tree, z => Sp.And(Sh.Sees.at(z, m, Nil{}, old, ks, Sp.At.word{Sp.Regs.next(r)}), Ke.Flat.kept(Nt.Mem.get(m, Nt.Flat.at()), Hp.Eng.max(g0), ds, x, z))),
      Sp.And(Sp.And({Hp.Mem.words(Nt.Byte.words(b), m, a) == Nt.Bytes.words(bs) : Words()}, Sp.And(Sp.Regs.room(r, Nat.add(b, b)), Sp.And(Sp.Le(Nat.add(Nt.Byte.words(b), a), Sp.Regs.hp(r)), Sp.Le(4n, a)))),
        Sp.And(Sh.Stays(ks, m0, m), Sh.Stays(ts, m0, m))))))

def End.is(+lq: Sp.Lim, +y: Rt.Layout, +q: R.Places, +ks: Spots(), +ts: Spots(), +us: Words(), +m0: Words(), +g0: Hp.Eng, +x: Sp.Tree, +ds: Blks(), +bs: Bytes(), e: End) -> Data:
  match e:
    case End.goes{+a, +t, +m, +r, +g, +old}:
      Goes(lq, y, q, ks, ts, us, m0, g0, x, ds, bs, a, t, m, r, g, old)
    case End.full{_}:
      {Hp.Lim.is_none(lq) == True{} : Bool}

def Allocs(+lq: Sp.Lim, +y: Rt.Layout, +q: R.Places, +ks: Spots(), +ts: Spots(), +us: Words(), +fs: Funs(), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +ds: Blks(), +bs: Bytes()) -> Type:
  Sigma<&1, &1, End, e => Sigma<&1, &1, End.is(lq, y, q, ks, ts, us, m, g, x, ds, bs, e), u => (@+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), Lb.Alloc(1n+p, Len(bs), Lm.St(m, r, g, us), fs), End.res(e)))>>

# The premises
# ------------

def Given(+lq: Sp.Lim, +y: Rt.Layout, +q: R.Places, +ks: Spots(), +ts: Spots(), +us: Words(), +fs: Funs(), +w: Nat, +g: Hp.Eng) -> Data:
  Sp.And(Sp.Layout.fine(y), Sp.And(Rv.Wide(y), Sp.And(Sp.Funs.in(W.Funs(y), fs), Sp.And(C.Place(y, q, lq, ks, us, w, G.Most(g)), Sp.And(Lh.Apart(y, q, ts, G.Most(g)), Sh.High(ts))))))

def Now(+y: Rt.Layout, +q: R.Places, +ks: Spots(), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +x: Sp.Tree, +ds: Blks()) -> Data:
  Sp.And(C.Fits(y, q, r, new, old), Sp.And(Sp.And({Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(En.Engine(g), Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)))),
    Sp.And(Sh.Sees.at(x, m, new, old, ks, Sp.At.word{Sp.Regs.next(r)}), Sp.And(A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, Hp.Eng.max(g)), Ke.Valid(x, ds)))))

# where memory is counted: all cells are within the limit, and what the bytes ask for too
def Counts(+lq: Sp.Lim, +y: Rt.Layout, +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +a: Nat) -> Data:
  Sp.And(Lm.Asked(lq, a), Sp.And(Lm.Within(lq, Nat.add(Mk.Size(new), Mk.Size(old))), Sp.Lim.fits(y, lq, Hp.State.of(Nil{}, r, g), r)))

def counts.none(+y: Rt.Layout, +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +a: Nat) -> Counts(Sp.Lim.none{}, y, r, g, new, old, a):
  (Unit{}, (Unit{}, (Unit{}, Unit{})))

def bounds.last(lq: Sp.Lim, +y: Rt.Layout, +q: R.Places, +b: Nat, +w: Nt.Wd, r: Sp.Regs, +a: Nat, h: Sp.Lim.bounds(y, lq, r)) -> Sp.Lim.bounds(y, lq, Regs.last(y, q, b, w, r, a)):
  match lq r h:
    case Sp.Lim.none{} Sp.Regs{_, _, _, _, _, _, _, _} _:
      Unit{}
    case Sp.Lim.most{_, _} Sp.Regs{_, _, _, _, _, _, _, _} g:
      g

def size.past(ps: Spots()) -> Sp.Le(Mk.Size(Yo.Plain(ps)), Mk.Size(ps)):
  match ps:
    case Nil{}:
      {==}
    case Con{Sp.Spot{_, 0n}, +rest}:
      K.le.refl(Mk.Size(rest))
    case Con{Sp.Spot{_, 1n+(+n)}, +rest}:
      K.le.mono(1n+n, Mk.Size(Yo.Plain(rest)), Mk.Size(rest), size.past(rest))

def size.staled(c: Bool, +old: Spots()) -> Sp.Le(Mk.Size(Al.Staled(c, old)), Mk.Size(old)):
  match c:
    case True{}:
      K.le.refl(Mk.Size(old))
    case False{}:
      size.past(old)

# The cells after it
# ------------------

def Cells(+y: Rt.Layout, +q: R.Places, r: Sp.Regs, +cs: Spots()) -> Spots():
  match r:
    case Sp.Regs{_, _, _, _, +top, _, _, _}:
      Al.Settled(Nat.is_lt(top, Lb.Slack.put(y, q)), top, cs)

# the registers at the end, with hp at a
def Regs.last(+y: Rt.Layout, +q: R.Places, +b: Nat, +w: Nt.Wd, +r: Sp.Regs, +a: Nat) -> Sp.Regs:
  Hp.Regs.at(Hp.Regs.keep(Lb.Regs.settled(y, q, b, r), w), a)

def past.le(-G: Type, +lim: Nat, +li: Nat, +top: Nat, +hp: Nat, no: {Nat.is_eq(lim, li) == False{} : Bool}, o: Sp.Alt({lim == li : Nat}, Sp.Le(top, hp)), f: Sp.Le(top, hp) -> G) -> G:
  match o:
    case Inl{e}:
      K.ft(G, Equal.trans(Bool, True{}, Nat.is_eq(lim, li), False{}, Equal.sym(Bool, Nat.is_eq(lim, li), True{}, (%e : {Nat.is_eq(lim, _) == True{} : Bool}; K.eq.refl(lim))), no))
    case Inr{le}:
      f(le)

# LEMMA: hp may go up to the address a
def fits.last(+y: Rt.Layout, +q: R.Places, +b: Nat, +w: Nt.Wd, r: Sp.Regs, +cs: Spots(), f: C.Fits(y, q, r, Nil{}, cs), t: Lm.Topped(q, r, cs), +a: Nat, +up: Sp.Le(Sp.Regs.hp(r), a), +most: Sp.Le(a, Hp.Regs.most(y, r))) -> C.Fits(y, q, Regs.last(y, q, b, w, r, a), Nil{}, Cells(y, q, r, cs)):
  match r f t up most:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inl{Tuple{+e, Tuple{fn, Tuple{_, Tuple{_, te}}}}} Tuple{Tuple{_, Tuple{_, ages}}, _} +up0 +mo:
      +c = Nat.is_lt(top, Lb.Slack.put(y, q))
      Inl{(e, (K.le.trans(Lm.Start(q), hp, a, fn, up0), ((%e : Sp.Le(a, Nat.add(Rt.Layout.spare(y), _)); mo), (({==}, ({==}, Al.settled.aged(c, cs, Lm.Old(q), top, Sp.Wd.place(from), ages))), te))))}
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inr{Tuple{+no, Tuple{hs, Tuple{ol, Tuple{e, Tuple{_, Tuple{_, te}}}}}}} Tuple{Tuple{_, Tuple{_, +ages}}, o} +up0 +mo:
      +c = Nat.is_lt(top, Lb.Slack.put(y, q))
      +s = Bool.pick(Nat, c, Lm.Old(q), top)
      +th = past.le(Sp.Le(top, hp), lim, Lm.Lim(q), top, hp, no, o, h => h)
      Inr{(no, (hs, (ol, (e, (({==}, ({==}, Wr.aged.up(Al.Settled(c, top, cs), Lm.Old(q), top, s, a, Al.settled.aged(c, cs, Lm.Old(q), top, Sp.Wd.place(from), ages), K.le.trans(top, hp, a, th, up0)))), (mo, te))))))}

def last.end(+y: Rt.Layout, +q: R.Places, +b: Nat, +w: Nt.Wd, r: Sp.Regs, +a: Nat) -> {Sp.Regs.end(Regs.last(y, q, b, w, r, a)) == Sp.Regs.end(r) : Nat}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

def last.next(+y: Rt.Layout, +q: R.Places, +b: Nat, +w: Nt.Wd, r: Sp.Regs, +a: Nat) -> {Sp.Regs.next(Regs.last(y, q, b, w, r, a)) == w : Nt.Wd}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

def last.hp(+y: Rt.Layout, +q: R.Places, +b: Nat, +w: Nt.Wd, r: Sp.Regs, +a: Nat) -> {Sp.Regs.hp(Regs.last(y, q, b, w, r, a)) == a : Nat}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

def last.most(+y: Rt.Layout, +q: R.Places, +b: Nat, +w: Nt.Wd, r: Sp.Regs, +a: Nat) -> {Hp.Regs.most(y, Regs.last(y, q, b, w, r, a)) == Hp.Regs.most(y, r) : Nat}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

# past the bytes there still is the room for the list of them
def last.room(+y: Rt.Layout, +q: R.Places, +b: Nat, +w: Nt.Wd, r: Sp.Regs, +wb: Nat, +two: Nat, h: Sp.Regs.room(r, Nat.add(wb, two))) -> Sp.Regs.room(Regs.last(y, q, b, w, r, Nat.add(wb, Sp.Regs.hp(r))), two):
  match r h:
    case Sp.Regs{+hp, +lim, _, _, _, _, _, _} g:
      L.lin([wb, two, hp, lim], L.P{L.V{1n}, L.P{L.V{0n}, L.V{2n}}}, L.V{3n}, [L.F{L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.V{3n}}], (g, Unit{}), {==})

# a mark past all cells
def mark.sees(+x: Sp.Tree, +m: Words(), +ps: Spots(), +ks: Spots(), +hi: Nat, +w: Nt.Wd, h: Sh.Sees.at(x, m, Nil{}, ps, ks, Sp.At.word{w})) -> Sh.Sees.at(x, m, Nil{}, Con{Sp.Spot{hi, 0n}, ps}, ks, Sp.At.word{w}):
  Lh.keep.at(x, m, Nil{}, ps, ks, m, Nil{}, Con{Sp.Spot{hi, 0n}, ps}, ks, (Unit{}, (Kp.same.refl(ps, m), (Kp.more.refl(Nil{}), (([Sp.Spot{hi, 0n}], {==}), {==})))), Kp.same.refl(ks, m), Kp.more.refl(ks), Sp.At.word{w}, Unit{}, h)

def settled.pick(c: Bool, +x: Sp.Tree, +m: Words(), +cs: Spots(), +ks: Spots(), +top: Nat, +w: Nt.Wd, h: Sh.Sees.at(x, m, Nil{}, Yo.Plain(cs), ks, Sp.At.word{w})) -> Sh.Sees.at(x, m, Nil{}, Al.Settled(c, top, cs), ks, Sp.At.word{w}):
  match c:
    case True{}:
      h
    case False{}:
      mark.sees(x, m, Yo.Plain(cs), ks, top, w, h)

def sees.last(+y: Rt.Layout, +q: R.Places, r: Sp.Regs, +cs: Spots(), t: Lm.Topped(q, r, cs), +x: Sp.Tree, +m: Words(), +ks: Spots(), +w: Nt.Wd, h: Sh.Sees.at(x, m, Nil{}, cs, ks, Sp.At.word{w})) -> Sh.Sees.at(x, m, Nil{}, Cells(y, q, r, cs), ks, Sp.At.word{w}):
  match r t:
    case Sp.Regs{_, _, +from, _, +top, _, _, _} Tuple{Tuple{_, Tuple{_, ages}}, _}:
      settled.pick(Nat.is_lt(top, Lb.Slack.put(y, q)), x, m, cs, ks, top, w, G.unmark(x, m, Nil{}, cs, Yo.Plain(cs), ks, G.cells.fit(Yo.Plain(cs), Lm.Old(q), top, Yo.plain.fit(cs, Lm.Old(q), top, Sp.Wd.place(from), ages)), G.under.plain(cs), Sp.At.word{w}, h))

# the room ends in the memory
def most.end(+y: Rt.Layout, +q: R.Places, r: Sp.Regs, +new: Spots(), +old: Spots(), +bo: Rv.Before(y, q), f: C.Fits(y, q, r, new, old)) -> Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r)):
  match r f:
    case Sp.Regs{+hp, +lim, +from, +to, +top, _, +end, _} Inl{Tuple{+e, Tuple{_, Tuple{_, Tuple{fo, te}}}}}:
      %Equal.sym(Nat, lim, Lm.Lim(q), e) : Sp.Le(Nat.add(Rt.Layout.spare(y), _), end)
      K.le.trans(Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), end, bo, K.le.trans(Lm.Old(q), top, end, Wr.old.le(from, to, old, Lm.Old(q), top, fo), te))
    case Sp.Regs{_, _, _, _, _, _, _, _} Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{te, _}}}}}}}}:
      te

# the young part and the list are in the memory
def placed.of(+q: R.Places, +b: Nat, r: Sp.Regs, +cs: Spots(), t: Lm.Topped(q, r, cs), te: Sp.Le(Rm.Top(r), Sp.Regs.end(r)), +be: Sp.Le(Nat.add(b, b), Sp.Regs.end(r))) -> Lb.Placed(Lm.Old(q), r, b, Sp.Regs.end(r)):
  match r t te be:
    case Sp.Regs{_, _, +from, _, +top, _, _, _} Tuple{Tuple{ef, Tuple{_, ages}}, _} te0 be0:
      ((ef, Wr.aged.from(cs, Lm.Old(q), top, Sp.Wd.place(from), ages)), (te0, be0))

# The memory with the word at the end of the old space
# ----------------------------------------------------

def one.count(+x: Sp.Tree) -> {Sp.Tree.count(Al.One(x)) == 1n : Nat}:
  {==}

# what Rt.reserve left: the word goes to top
def Room(+y: Rt.Layout, +q: R.Places, +new: Spots(), +old: Spots(), +from: Nt.Wd, +to: Nt.Wd, +hp: Nat, +top: Nat, +ens: Nat) -> Data:
  Sp.And(Sp.Spots.fit(new, Lm.Start(q), hp), Sp.And(Sp.Le(hp, Lm.Old(q)), Sp.And(Sp.Regs.aged(from, to, old, Lm.Old(q), top), Sp.Le(1n+top, ens))))

# the places vs are not there
def there.apart(+y: Rt.Layout, +q: R.Places, +vs: Spots(), +ens: Nat, ap: Lh.Apart(y, q, vs, ens), +top: Nat, +ot: Sp.Le(Lm.Old(q), top), +up: Sp.Le(1n+top, ens)) -> Hp.Spots.apart(vs, top, 1n):
  (_, (_, (_, far))) = ap
  Lh.far.aged(vs, Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), ens, top, 1n, ot, up, far)

def there.four(+y: Rt.Layout, +q: R.Places, +vs: Spots(), +ens: Nat, ap: Lh.Apart(y, q, vs, ens), +hp: Nat, +top: Nat, +new: Spots(), +fn: Sp.Spots.fit(new, Lm.Start(q), hp), +ho: Sp.Le(hp, Lm.Old(q)), +ot: Sp.Le(Lm.Old(q), top)) -> Sp.Le(4n, top):
  (four, _) = ap
  K.le.trans(4n, Lm.Start(q), top, four, K.le.trans(Lm.Start(q), hp, top, Wr.fit.le(new, Lm.Start(q), hp, fn), K.le.trans(hp, Lm.Old(q), top, ho, ot)))

def there.same(+y: Rt.Layout, +q: R.Places, +vs: Spots(), +ens: Nat, +ap: Lh.Apart(y, q, vs, ens), +new: Spots(), +old: Spots(), +from: Nt.Wd, +to: Nt.Wd, +hp: Nat, +top: Nat, ro: Room(y, q, new, old, from, to, hp, top, ens), +m: Words(), +w: Nt.Wd) -> H.Same(new, old, vs, m, Nt.Mem.put([w], m, top)):
  (+fn, (+ho, (+fo, +up))) = ro
  +ot = {Wr.old.le(from, to, old, Lm.Old(q), top, fo) : Sp.Le(Lm.Old(q), top)}
  Ro.same.put(m, new, old, vs, [w], top, there.four(y, q, vs, ens, ap, hp, top, new, fn, ho, ot), Hp.apart.above(new, Lm.Start(q), hp, fn, top, 1n, K.le.trans(hp, Lm.Old(q), top, ho, ot)), Wr.old.above(from, to, old, Lm.Old(q), top, fo, top, 1n, K.le.refl(top)), there.apart(y, q, vs, ens, ap, top, ot, up))

# the root there holds the tree
def there.sees(+x: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nt.Wd, +top: Nat, s: H.Same(new, old, ks, m, Nt.Mem.put([w], m, top)), h: Sh.Sees.at(x, m, new, old, ks, Sp.At.word{w})) -> Sh.Sees.list(Al.One(x), Nt.Mem.put([w], m, top), new, old, ks, top):
  Ro.all.list(Al.One(x), Nt.Mem.put([w], m, top), new, old, ks, top, (%Equal.sym(Words(), Hp.Mem.words(1n, Nt.Mem.put([w], m, top), top), [w], Hp.put.words([w], m, top)) : C.Sees.all(Al.One(x), Nt.Mem.put([w], m, top), new, old, ks, _);
    Ro.all.hold(Al.One(x), m, Nt.Mem.put([w], m, top), new, old, ks, s, [w], (h, Unit{}))))

# all cells may become old ones
def stale.sees(c: Bool, +xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +lo: Nat, +hi: Nat, +f: Nat, +h: Sp.Spots.aged(old, lo, hi, f), +a: Nat, hx: Sh.Sees.list(xs, m, new, old, ks, a)) -> Sh.Sees.list(xs, m, new, Al.Staled(c, old), ks, a):
  match c:
    case True{}:
      hx
    case False{}:
      G.unmark(xs, m, new, old, Yo.Plain(old), ks, G.cells.fit(Yo.Plain(old), lo, hi, Yo.plain.fit(old, lo, hi, f, h)), G.under.plain(old), Sp.At.list{a}, hx)

# The bytes of the host
# ---------------------

def write.ok(+m: Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Words(), +a: Nat, +bs: Bytes(), +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +lt: Sp.Le(1n+a, end), +four: Sp.Le(4n, a), +le: Sp.Le(Nat.add(Nt.Byte.words(Len(bs)), a), end)) ->
  {Nt.State.write(Lm.St(m, r, g, us), a, bs) == Some{Lm.St(Nt.Mem.put(Nt.Bytes.words(bs), m, a), r, g, us)} : Maybe<&2, Nt.State>}:
  +b = Len(bs)
  +in = {(%pg : Sp.Le(Nat.add(Nt.Byte.words(b), a), _); le) : Sp.Le(Nat.add(Nt.Byte.words(b), a), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()))}
  %Equal.sym(Bool, Bool.and(Nat.is_lt(Nt.Flat.at(), a), Nt.Mem.has_bytes(a, b, Hp.Eng.pages(g))), True{}, K.and.i(Nat.is_lt(Nt.Flat.at(), a), Nt.Mem.has_bytes(a, b, Hp.Eng.pages(g)), K.le.lt(Nt.Flat.at(), a, K.le.trans(2n, 4n, a, {==}, four)), K.and.i(Nt.Nat.fits8(a), Nat.is_le(Nat.add(Nt.Byte.words(b), a), Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), Ft.eight(a, end, c, lt), in))) :
    {Nt.State.write.if(_, Lm.St(Nt.Mem.put(Nt.Bytes.words(bs), m, a), r, g, us)) == Some{Lm.St(Nt.Mem.put(Nt.Bytes.words(bs), m, a), r, g, us)} : Maybe<&2, Nt.State>}
  {==}

def three(-a: Data, -b: Data, -c: Data, -d: Data, -e: Data, h: Sp.And(a, Sp.And(b, Sp.And(c, Sp.And(d, e))))) -> Sp.And(a, Sp.And(d, e)):
  (h1, (_, (_, (h2, h3)))) = h
  (h1, (h2, h3))

def put.same(+m: Words(), +old: Spots(), +vs: Spots(), +ws: Words(), +a: Nat, h: Sp.And(Sp.Le(4n, a), Sp.And(Hp.Spots.apart(old, a, List.length(&2, Nt.Wd, ws)), Hp.Spots.apart(vs, a, List.length(&2, Nt.Wd, ws))))) -> Sp.And(Sp.Le(4n, a), H.Same(Nil{}, old, vs, m, Nt.Mem.put(ws, m, a))):
  (+four, (+ho, +hv)) = h
  (four, Ro.same.put(m, Nil{}, old, vs, ws, a, four, Unit{}, ho, hv))

# the places vs and the cells are apart from the bytes
def free.last(+y: Rt.Layout, +q: R.Places, +b: Nat, +w: Nt.Wd, +r: Sp.Regs, +cs: Spots(), +f: C.Fits(y, q, r, Nil{}, cs), +t: Lm.Topped(q, r, cs), +vs: Spots(), +ens: Nat, ap: Lh.Apart(y, q, vs, ens), +le: Sp.Le(Sp.Regs.end(r), ens), +n: Nat, +room: Sp.Le(Nat.add(n, Sp.Regs.hp(r)), Hp.Regs.most(y, r))) ->
  Sp.And(Sp.Le(4n, Sp.Regs.hp(r)), Sp.And(Hp.Spots.apart(Cells(y, q, r, cs), Sp.Regs.hp(r), n), Hp.Spots.apart(vs, Sp.Regs.hp(r), n))):
  +a = Sp.Regs.hp(r)
  +r0 = Regs.last(y, q, b, w, r, a)
  +eh = {last.hp(y, q, b, w, r, a) : {Sp.Regs.hp(r0) == a : Nat}}
  +f0 = {fits.last(y, q, b, w, r, cs, f, t, a, K.le.refl(a), K.le.trans(a, Nat.add(n, a), Hp.Regs.most(y, r), L.le.up(n, a), room)) : C.Fits(y, q, r0, Nil{}, Cells(y, q, r, cs))}
  %eh : Sp.And(Sp.Le(4n, _), Sp.And(Hp.Spots.apart(Cells(y, q, r, cs), _, n), Hp.Spots.apart(vs, _, n)))
  three(Sp.Le(4n, Sp.Regs.hp(r0)), Sp.Le(Hp.Regs.most(y, r0), Sp.Regs.end(r0)), Unit, Hp.Spots.apart(Cells(y, q, r, cs), Sp.Regs.hp(r0), n), Hp.Spots.apart(vs, Sp.Regs.hp(r0), n), Lh.free(y, q, r0, Nil{}, Cells(y, q, r, cs), vs, ens, ap, (%Equal.sym(Nat, Sp.Regs.end(r0), Sp.Regs.end(r), last.end(y, q, b, w, r, a)) : Sp.Le(_, ens); le), f0, n,
    (%Equal.sym(Nat, Sp.Regs.hp(r0), a, eh) : Sp.Le(Nat.add(n, _), Hp.Regs.most(y, r0)); %Equal.sym(Nat, Hp.Regs.most(y, r0), Hp.Regs.most(y, r), last.most(y, q, b, w, r, a)) : Sp.Le(Nat.add(n, a), _); room)))

def bytes.same(+y: Rt.Layout, +q: R.Places, +w: Nt.Wd, +r: Sp.Regs, +cs: Spots(), +f: C.Fits(y, q, r, Nil{}, cs), +t: Lm.Topped(q, r, cs), +vs: Spots(), +ens: Nat, +ap: Lh.Apart(y, q, vs, ens), +le: Sp.Le(Sp.Regs.end(r), ens), +bs: Bytes(), +room: Sp.Le(Nat.add(Nt.Byte.words(Len(bs)), Sp.Regs.hp(r)), Hp.Regs.most(y, r)), +m: Words()) ->
  Sp.And(Sp.Le(4n, Sp.Regs.hp(r)), H.Same(Nil{}, Cells(y, q, r, cs), vs, m, Nt.Mem.put(Nt.Bytes.words(bs), m, Sp.Regs.hp(r)))):
  +ws = Nt.Bytes.words(bs)
  +a = Sp.Regs.hp(r)
  +n = List.length(&2, Nt.Wd, ws)
  put.same(m, Cells(y, q, r, cs), vs, ws, a, free.last(y, q, Len(bs), w, r, cs, f, t, vs, ens, ap, le, n, (%Equal.sym(Nat, n, Nt.Byte.words(Len(bs)), Gi.bytes.len(bs)) : Sp.Le(Nat.add(_, a), Hp.Regs.most(y, r)); room)))

def same.stays(-new: Spots(), -old: Spots(), -vs: Spots(), -m: Words(), -n: Words(), h: H.Same(new, old, vs, m, n)) -> Sh.Stays(vs, m, n):
  (_, (_, s)) = h
  s

# LEMMA: the state after the bytes
def goes.end(+lq: Sp.Lim, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +ks: Spots(), +ts: Spots(), +us: Words(), +m: Words(), +g: Hp.Eng, +m1: Words(), +x: Sp.Tree, +ds: Blks(), +bs: Bytes(), +w: Nt.Wd, +m2: Words(), +rg: Sp.Regs, +h2: Hp.Eng, +cs: Spots(), +z: Sp.Tree,
  +so: Sp.Le(Lm.Start(q), Lm.Old(q)), +bo: Rv.Before(y, q), +ak: Lh.Apart(y, q, ks, G.Most(g)), +at: Lh.Apart(y, q, ts, G.Most(g)), +sk: Sh.Stays(ks, m, m1), +st: Sh.Stays(ts, m, m1), +sk2: Sh.Stays(ks, m1, m2), +st2: Sh.Stays(ts, m1, m2),
  +fit: Lm.Fit(y, q, rg, Nil{}, cs), +pg: {Sp.Regs.end(rg) == Nat.mul(Hp.Eng.pages(h2), Nt.Page.words()) : Nat}, +ok: En.Engine(h2), +gr: En.Grown(g, h2), +sees: Sh.Sees.at(z, m2, Nil{}, cs, ks, Sp.At.word{w}), +room: Sp.Regs.room(rg, Sp.Alloc.words(Len(bs))), +topped: Lm.Topped(q, rg, cs), +em: Sp.Le(Sp.Regs.end(rg), G.Most(g)), +bn: Sp.Lim.bounds(y, lq, rg),
  +kept: Ke.Flat.kept(Nt.Mem.get(m2, Nt.Flat.at()), Hp.Eng.max(g), ds, x, z)) ->
  Goes(lq, y, q, ks, ts, us, m, g, x, ds, bs, Sp.Regs.hp(rg), Lm.St(m2, Regs.last(y, q, Len(bs), w, rg, Nat.add(Nt.Byte.words(Len(bs)), Sp.Regs.hp(rg))), h2, us), Nt.Mem.put(Nt.Bytes.words(bs), m2, Sp.Regs.hp(rg)), Regs.last(y, q, Len(bs), w, rg, Nat.add(Nt.Byte.words(Len(bs)), Sp.Regs.hp(rg))), h2, Cells(y, q, rg, cs)):
  +b = Len(bs)
  +wb = Nt.Byte.words(b)
  +ws = Nt.Bytes.words(bs)
  +a = Sp.Regs.hp(rg)
  +a2 = Nat.add(wb, a)
  +en = Sp.Regs.end(rg)
  +r3 = Regs.last(y, q, b, w, rg, a2)
  +m3 = Nt.Mem.put(ws, m2, a)
  +dc = Cells(y, q, rg, cs)
  +cf = {Bk.fits.of(y, q, rg, cs, so, topped, fit) : C.Fits(y, q, rg, Nil{}, cs)}
  +me = {most.end(y, q, rg, Nil{}, cs, bo, cf) : Sp.Le(Hp.Regs.most(y, rg), en)}
  +bl = {Gi.below.lim(rg, wb, Nat.add(b, b), Rt.Layout.spare(y), en, Wr.fine.some(y, fine), room, me) : Sp.And(Sp.Le(a2, Hp.Regs.most(y, rg)), Sp.And(Sp.Le(1n+a, en), Sp.Le(a2, en)))}
  +b1 = {L.fst(Sp.Le(a2, Hp.Regs.most(y, rg)), Sp.And(Sp.Le(1n+a, en), Sp.Le(a2, en)), bl) : Sp.Le(a2, Hp.Regs.most(y, rg))}
  +b0 = {L.snd(Sp.Le(a2, Hp.Regs.most(y, rg)), Sp.And(Sp.Le(1n+a, en), Sp.Le(a2, en)), bl) : Sp.And(Sp.Le(1n+a, en), Sp.Le(a2, en))}
  +hk = {bytes.same(y, q, w, rg, cs, cf, topped, ks, G.Most(g), ak, em, bs, b1, m2) : Sp.And(Sp.Le(4n, a), H.Same(Nil{}, dc, ks, m2, m3))}
  +ht = {bytes.same(y, q, w, rg, cs, cf, topped, ts, G.Most(g), at, em, bs, b1, m2) : Sp.And(Sp.Le(4n, a), H.Same(Nil{}, dc, ts, m2, m3))}
  +four = {L.fst(Sp.Le(4n, a), H.Same(Nil{}, dc, ks, m2, m3), hk) : Sp.Le(4n, a)}
  +sm = {L.snd(Sp.Le(4n, a), H.Same(Nil{}, dc, ks, m2, m3), hk) : H.Same(Nil{}, dc, ks, m2, m3)}
  +sn = {L.snd(Sp.Le(4n, a), H.Same(Nil{}, dc, ts, m2, m3), ht) : H.Same(Nil{}, dc, ts, m2, m3)}
  +fm = {Mm.get.low(ws, m2, a, Nt.Flat.at(), K.le.trans(2n, 4n, a, {==}, four)) : {Nt.Mem.get(m3, Nt.Flat.at()) == Nt.Mem.get(m2, Nt.Flat.at()) : Nt.Wd}}
  (write.ok(m2, r3, h2, us, a, bs, en, pg, En.cap.of(h2, en, ok, pg), L.fst(Sp.Le(1n+a, en), Sp.Le(a2, en), b0), four, L.snd(Sp.Le(1n+a, en), Sp.Le(a2, en), b0)),
    ((fits.last(y, q, b, w, rg, cs, cf, topped, a2, L.le.up(wb, a), b1), (Equal.trans(Nat, Sp.Regs.end(r3), en, Nat.mul(Hp.Eng.pages(h2), Nt.Page.words()), last.end(y, q, b, w, rg, a2), pg), (ok, (gr, bounds.last(lq, y, q, b, w, rg, a2, bn))))),
      ((z, ((%Equal.sym(Nt.Wd, Sp.Regs.next(r3), w, last.next(y, q, b, w, rg, a2)) : Sh.Sees.at(z, m3, Nil{}, dc, ks, Sp.At.word{_}); H.hold(z, m2, m3, Nil{}, dc, ks, sm, Sp.At.word{w}, Sp.At.word{w}, {==}, sees.last(y, q, rg, cs, topped, z, m2, ks, w, sees))),
          (%Equal.sym(Nt.Wd, Nt.Mem.get(m3, Nt.Flat.at()), Nt.Mem.get(m2, Nt.Flat.at()), fm) : Ke.Flat.kept(_, Hp.Eng.max(g), ds, x, z); kept))),
        ((Gi.bytes.at(m2, a, bs), (last.room(y, q, b, w, rg, wb, Nat.add(b, b), room), ((%Equal.sym(Nat, Sp.Regs.hp(r3), a2, last.hp(y, q, b, w, rg, a2)) : Sp.Le(a2, _); K.le.refl(a2)), four))),
          (Lm.stays.trans(ks, m, m2, m3, Lm.stays.trans(ks, m, m1, m2, sk, sk2), same.stays(Nil{}, dc, ks, m2, m3, sm)), Lm.stays.trans(ts, m, m2, m3, Lm.stays.trans(ts, m, m1, m2, st, st2), same.stays(Nil{}, dc, ts, m2, m3, sn)))))))

# The second call
# ---------------

# the memory ends before all that a lane may have
def end.most(+g: Hp.Eng, +end: Nat, +ok: En.Engine(g), pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}) -> Sp.Le(end, G.Most(g)):
  %Equal.sym(Nat, end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), pg) : Sp.Le(_, G.Most(g))
  L.le.mul(Hp.Eng.pages(g), Hp.Eng.max(g), Nt.Page.words(), Re.engine.le(g, ok))

# what is known after the first call, with the word at top
def Mid(+lq: Sp.Lim, +y: Rt.Layout, +q: R.Places, +hp: Nat, +top: Nat, +from: Nt.Wd, +to: Nt.Wd, +end1: Nat, +h: Hp.Eng, +new: Spots(), +old: Spots(), +full: Nat) -> Data:
  Sp.And(Sp.And(Sp.Spots.fit(new, Lm.Start(q), hp), Sp.And(Sp.Le(hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(q))), Sp.And(Sp.Regs.aged(from, to, old, Lm.Old(q), top), Sp.And(Ga.Rooted(y, lq, Nat.sub(hp, Lm.Start(q)), top, full, end1), Sp.And(Lm.Within(lq, Nat.add(Mk.Size(new), Mk.Size(old))), Re.Bound(y, lq, h, full)))))),
    Sp.And(Sp.And({end1 == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, Sp.And(En.Engine(h), Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(h)))), Sp.And(Sp.Le(Rv.Arg(Lm.Start(q), hp, 1n, top), end1), Sp.And(Sp.Le(1n+top, end1), Sp.Le(Rt.Layout.old(y), end1)))))

def known.of(+lq: Sp.Lim, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +ks: Spots(), +ts: Spots(), +us: Words(), +fs: Funs(), +w: Nat, +ens: Nat, +linked: Sp.Funs.in(W.Funs(y), fs), +a: Nat, +ask: Sp.Le(a, U32.to_nat(Sp.Ask.most())), +ad: Lm.Asked(lq, a), +x: Sp.Tree, place: C.Place(y, q, lq, ks, us, w, ens)) -> G.Known(y, q, lq, fs, M.Major.fun(y), us, ks, Al.One(x), a):
  ((placed, (e6, (_, ez))), (al, (_, ((ck, hk), _)))) = place
  (fine, (linked, ((Cr.few.of(lq, 1n, {==}), (ad, ask)), (placed, (e6, ((al, ez), (ck, hk)))))))

def far.up(+y: Rt.Layout, +q: R.Places, +vs: Spots(), +ens: Nat, +hp: Nat, +ho: Sp.Le(hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(q))), ap: Lh.Apart(y, q, vs, ens)) -> Sm.Spots.far(vs, Lm.Start(q), hp, Lm.Old(q), ens):
  (_, (_, (_, far))) = ap
  Cd.far.hi(vs, Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), hp, Lm.Old(q), ens, ho, far)

def cells(+y: Rt.Layout, +q: R.Places, +vs: Spots(), +ens: Nat, ap: Lh.Apart(y, q, vs, ens)) -> Sh.Cells(vs):
  (_, (_, (c, _))) = ap
  c

def places.of(+y: Rt.Layout, +q: R.Places, +vs: Spots(), +h: Hp.Eng, +hp: Nat, +ho: Sp.Le(hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(q))), +ap: Lh.Apart(y, q, vs, G.Most(h)), hi: Sh.High(vs)) -> Lo.Places(vs, q, hp, h):
  (cells(y, q, vs, G.Most(h), ap), (hi, far.up(y, q, vs, G.Most(h), hp, ho, ap)))

def before.of(+lq: Sp.Lim, +k: Nat, +y: Rt.Layout, +q: R.Places, +ks: Spots(), +x: Sp.Tree, +m1: Words(), +fl: Nt.Wd, +hf: {Nt.Mem.get(m1, Nt.Flat.at()) == fl : Nt.Wd}, +c: Bool, +hp: Nat, +top: Nat, +from: Nt.Wd, +to: Nt.Wd, +full: Nat, +end1: Nat, +h: Hp.Eng, +new: Spots(), +old: Spots(), mid: Mid(lq, y, q, hp, top, from, to, end1, h, new, old, full), +ak: Lh.Apart(y, q, ks, G.Most(h)), +much: Ti.Much(h, k),
  +sees: Sh.Sees.list(Al.One(x), m1, new, old, ks, top)) -> G.Before(k, y, q, lq, fl, False{}, ks, Al.One(x), top, m1, 0n, Bool.pick(Nat, c, Sp.Wd.place(from), Lm.Old(q)), 0n, hp, full, end1, h, new, Al.Staled(c, old)):
  ((+fn, (+ho, (+fo, (+rt, (+wi, +bd))))), ((+pg, (+ok, +sp)), (+ge, (+te, _)))) = mid
  (+four, (+bo, _)) = ak
  +st = Lm.Start(q)
  +o = Lm.Old(q)
  +sl = Nat.add(Rt.Layout.spare(y), Lm.Lim(q))
  +sh = {Wr.fit.le(new, st, hp, fn) : Sp.Le(st, hp)}
  +ages = {Wr.old.aged(from, to, old, o, top, fo) : Sp.Spots.aged(old, o, top, Sp.Wd.place(from))}
  +oe = {K.le.trans(o, top, end1, Wr.old.le(from, to, old, o, top, fo), K.le.trans(top, 1n+top, end1, K.le.succ(top, top, K.le.refl(top)), te)) : Sp.Le(o, end1)}
  +se = {K.le.trans(sl, o, end1, bo, oe) : Sp.Le(sl, end1)}
  ((pg, (ok, (Ti.enough.much(h, k, much), ((K.le.trans(st, hp, sl, sh, ho), K.le.trans(st, sl, end1, K.le.trans(st, hp, sl, sh, ho), se)), (K.le.trans(Rt.Layout.spare(y), sl, end1, K.le.add(Rt.Layout.spare(y), Lm.Lim(q)), se), bd))))),
    ((four, (fn, (Al.staled.aged(c, old, o, top, Sp.Wd.place(from), ages), K.le.trans(hp, sl, o, ho, bo)))), (ge, ((rt, Lm.within.le(lq, Nat.add(Mk.Size(new), Mk.Size(Al.Staled(c, old))), Nat.add(Mk.Size(new), Mk.Size(old)), wi, K.le.mono(Mk.Size(new), Mk.Size(Al.Staled(c, old)), Mk.Size(old), size.staled(c, old)))), (K.le.of_zero(full), (stale.sees(c, Al.One(x), m1, new, old, ks, o, top, Sp.Wd.place(from), ages, top, sees), (hf, (Unit{}, far.up(y, q, ks, G.Most(h), hp, ho, ak)))))))))

# Each number of steps
# --------------------

# the run up to the second call
def Starts(+k: Nat, +y: Rt.Layout, +us: Words(), +fs: Funs(), +b: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +at: Nat, +m1: Words(), +r1: Sp.Regs, +h: Hp.Eng) -> Type:
  @+p: Nat -> St.Later(p, 2n+k, Lb.Alloc(1n+p, b, Lm.St(m, r, g, us), fs), Nt.Ins.run(1n+p, Lb.Code.gather(y), By.Ls(b, [Nt.Wd.adr{at}]), Lm.St(m1, r1, h, us), fs))

def to.gather(+p: Nat, +y: Rt.Layout, +o: Nat, +us: Words(), +eo: {Nt.Wds.get(us, 5n) == Some{Nt.Wd.adr{o}} : Maybe<&2, Nt.Wd>}, +fs: Funs(), +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Lb.Alloc.fun(y)} : Maybe<&2, Nt.Fun>}, +b: Nat, +le: Sp.Le(b, Rt.Layout.input(y)), +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +m: Words(), +r: Sp.Regs, +g: Hp.Eng,
  +pg0: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +k: Nat, +at: Nat, +hp: Nat, +lim: Nat, +f: Nat, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +h: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat},
  +lt: Sp.Le(1n+at, end), +two: Sp.Le(2n, at), +c: Ft.Cap(Sp.Pages.most(), end), +fe: Sp.Le(f, end), +oe: Sp.Le(Rt.Layout.old(y), end), +res: {Rv.Reserve(2n+k, 1n, m, r, g, us, fs) == Nt.Res.ret{Nt.Wd.adr{at}, Lm.St(m, Sp.Regs{hp, lim, Nt.Wd.adr{f}, to, top, full, en, next}, h, us)} : Nt.Res}) ->
  St.Later(p, 2n+k, Lb.Alloc(1n+p, b, Lm.St(m, r, g, us), fs), Nt.Ins.run(1n+p, Lb.Code.gather(y), By.Ls(b, [Nt.Wd.adr{at}]),
    Lm.St(Nt.Mem.put([next], m, at), Sp.Regs{hp, lim, Nt.Wd.adr{Lb.Stale.from(y, o, b, f, full)}, Nt.Wd.adr{0n}, top, full, en, next}, h, us), fs)):
  +s = Lm.St(m, r, g, us)
  +ls = By.Ls(b, [])
  +r1 = {Sp.Regs{hp, lim, Nt.Wd.adr{f}, to, top, full, en, next} : Sp.Regs}
  +r2 = {Sp.Regs{hp, lim, Nt.Wd.adr{Lb.Stale.from(y, o, b, f, full)}, Nt.Wd.adr{0n}, top, full, en, next} : Sp.Regs}
  Cl.one.of(p, 2n+k, Lb.Alloc(1n+p, b, s, fs), Nt.Ins.run(1n+p, Lb.Code.reserve(y), ls, s, fs), Rv.Reserve(p, 1n, m, r, g, us, fs), Nt.Res.ret{Nt.Wd.adr{at}, Lm.St(m, r1, h, us)},
    Nt.Ins.run(1n+p, Lb.Code.gather(y), By.Ls(b, [Nt.Wd.adr{at}]), Lm.St(Nt.Mem.put([next], m, at), r2, h, us), fs), Lb.alloc.start(p, y, fs, found, b, le, small, m, r, g, us, Sp.Regs.end(r), En.cap.of(g, Sp.Regs.end(r), ok, pg0)),
    St.later(p, 2n+k, Nt.Fn.rt{Rt.Rt.reserve()}, [Nt.Wd.num{1n}], s, fs, Nt.Wd.adr{at}, Lm.St(m, r1, h, us), res),
    x => Lb.alloc.goes(p, y, o, fs, b, m, r, g, us, eo, at, hp, lim, f, to, top, full, en, next, h, end, pg, lt, two, c, fe, oe, x), x => Lb.alloc.more(p, y, fs, b, m, r, g, us, x))

# The end of the second call
# --------------------------

def ended.goes(+lq: Sp.Lim, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +ks: Spots(), +ts: Spots(), +us: Words(), +fs: Funs(), +pq: R.Placed(us, q), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +ds: Blks(), +bs: Bytes(), +small: Sp.Le(Sp.Alloc.words(Len(bs)), U32.to_nat(Sp.Ask.most())), +k: Nat, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +top: Nat, +m1: Words(), +r1: Sp.Regs, +h: Hp.Eng, +end1: Nat, +c1: Ft.Cap(Sp.Pages.most(), end1), start: Starts(k, y, us, fs, Len(bs), m, r, g, top, m1, r1, h), +gr: En.Grown(g, h),
  +so: Sp.Le(Lm.Start(q), Lm.Old(q)), +bo: Rv.Before(y, q), +ak: Lh.Apart(y, q, ks, G.Most(g)), +at: Lh.Apart(y, q, ts, G.Most(g)), +sk: Sh.Stays(ks, m, m1), +st: Sh.Stays(ts, m, m1),
  +to: Nat, +m2: Words(), +rg: Sp.Regs, +h2: Hp.Eng, +cs: Spots(), +z: Sp.Tree, +run: {Lb.Tidy(4n+k, top, Sp.Alloc.words(Len(bs)), Lm.St(m1, r1, h, us), fs) == Nt.Res.ret{Nt.Wd.adr{to}, Lm.St(m2, rg, h2, us)} : Nt.Res}, +sk2: Sh.Stays(ks, m1, m2), +st2: Sh.Stays(ts, m1, m2), +fit: Lm.Fit(y, q, rg, Nil{}, cs), +pg: {Sp.Regs.end(rg) == Nat.mul(Hp.Eng.pages(h2), Nt.Page.words()) : Nat}, +ok: En.Engine(h2), +gr2: En.Grown(h, h2),
  +sees: Sh.Sees.at(z, m2, Nil{}, cs, ks, Sp.At.word{Nt.Mem.get(m2, to)}), +room: Sp.Regs.room(rg, Sp.Alloc.words(Len(bs))), +rh: Sp.Le(1n+to, Sp.Regs.end(rg)), +topped: Lm.Topped(q, rg, cs), +te: Sp.Le(Rm.Top(rg), Sp.Regs.end(rg)), +bn: Sp.Lim.bounds(y, lq, rg), +kept: Ke.Flat.kept(Nt.Mem.get(m2, Nt.Flat.at()), Hp.Eng.max(g), ds, x, z)) -> Allocs(lq, y, q, ks, ts, us, fs, m, r, g, x, ds, bs):
  +b = Len(bs)
  +wb = Nt.Byte.words(b)
  +a = Sp.Alloc.words(b)
  +w = Nt.Mem.get(m2, to)
  +en = Sp.Regs.end(rg)
  +hp = Sp.Regs.hp(rg)
  +r3 = Regs.last(y, q, b, w, rg, Nat.add(wb, hp))
  +t = Lm.St(m2, r3, h2, us)
  +gg = {Re.grown.join(g, h, h2, gr, gr2) : En.Grown(g, h2)}
  +em = {(%Re.max.later(g, h2, gg) : Sp.Le(en, Nat.mul(_, Nt.Page.words())); end.most(h2, en, ok, pg)) : Sp.Le(en, G.Most(g))}
  +cf = {Bk.fits.of(y, q, rg, cs, so, topped, fit) : C.Fits(y, q, rg, Nil{}, cs)}
  +me = {most.end(y, q, rg, Nil{}, cs, bo, cf) : Sp.Le(Hp.Regs.most(y, rg), en)}
  +r8 = {Al.lim.end(a, wb, rg, Rt.Layout.spare(y), en, room, K.le.add(wb, Nat.add(b, b)), me) : Sp.Le(Nat.add(wb, hp), en)}
  +be = {K.le.trans(Nat.add(b, b), Nat.add(Nat.add(b, b), hp), en, K.le.add(Nat.add(b, b), hp), Al.lim.end(a, Nat.add(b, b), rg, Rt.Layout.spare(y), en, room, L.le.up(wb, Nat.add(b, b)), me)) : Sp.Le(Nat.add(b, b), en)}
  (End.goes{hp, t, Nt.Mem.put(Nt.Bytes.words(bs), m2, hp), r3, h2, Cells(y, q, rg, cs)},
    (goes.end(lq, y, fine, q, ks, ts, us, m, g, m1, x, ds, bs, w, m2, rg, h2, cs, z, so, bo, ak, at, sk, st, sk2, st2, fit, pg, ok, gg, sees, room, topped, em, bn, kept),
      +p => Cl.runs(p, 4n+k, Hp.Eng.max(g), Lb.Alloc(1n+p, b, Lm.St(m, r, g, us), fs), Lb.Last.res(y, q, us, b, w, m2, rg, h2), steps,
        Al.two.next(p, 2n+k, 4n+k, L.le.up(2n, 2n+k), Lb.Alloc(1n+p, b, Lm.St(m, r, g, us), fs), Nt.Ins.run(1n+p, Lb.Code.gather(y), By.Ls(b, [Nt.Wd.adr{top}]), Lm.St(m1, r1, h, us), fs), Lb.Tidy(p, top, a, Lm.St(m1, r1, h, us), fs),
          Nt.Res.ret{Nt.Wd.adr{to}, Lm.St(m2, rg, h2, us)}, Lb.Last.res(y, q, us, b, w, m2, rg, h2), start(p),
          St.later(p, 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(top, 1n, a, 0n), Lm.St(m1, r1, h, us), fs, Nt.Wd.adr{to}, Lm.St(m2, rg, h2, us), run),
          x0 => Lb.found.goes(p, y, q, fs, b, small, end1, c1, top, m1, r1, h, us, pq, to, m2, rg, h2, en, pg, En.cap.of(h2, en, ok, pg), rh, r8, Mj.fine.slack(y, fine), placed.of(q, b, rg, cs, topped, te, be), x0),
          x0 => Lb.found.more(p, y, fs, b, small, end1, c1, top, m1, r1, h, us, x0)))))

def ended.full(+lq: Sp.Lim, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +ks: Spots(), +ts: Spots(), +us: Words(), +fs: Funs(), +pq: R.Placed(us, q), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +ds: Blks(), +bs: Bytes(), +small: Sp.Le(Sp.Alloc.words(Len(bs)), U32.to_nat(Sp.Ask.most())), +k: Nat, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +top: Nat, +m1: Words(), +r1: Sp.Regs, +h: Hp.Eng, +end1: Nat, +c1: Ft.Cap(Sp.Pages.most(), end1), start: Starts(k, y, us, fs, Len(bs), m, r, g, top, m1, r1, h), +gr: En.Grown(g, h),
  +so: Sp.Le(Lm.Start(q), Lm.Old(q)), +bo: Rv.Before(y, q), +ak: Lh.Apart(y, q, ks, G.Most(g)), +at: Lh.Apart(y, q, ts, G.Most(g)), +sk: Sh.Stays(ks, m, m1), +st: Sh.Stays(ts, m, m1),
  +t: Nt.State, +run: {Lb.Tidy(4n+k, top, Sp.Alloc.words(Len(bs)), Lm.St(m1, r1, h, us), fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}, +no: {Hp.Lim.is_none(lq) == True{} : Bool}) -> Allocs(lq, y, q, ks, ts, us, fs, m, r, g, x, ds, bs):
  +b = Len(bs)
  +a = Sp.Alloc.words(b)
  (End.full{t}, (no, +p => Cl.runs(p, 4n+k, Hp.Eng.max(g), Lb.Alloc(1n+p, b, Lm.St(m, r, g, us), fs), Nt.Res.ret{Nt.Wd.none{}, t}, steps,
    Al.two.next(p, 2n+k, 4n+k, L.le.up(2n, 2n+k), Lb.Alloc(1n+p, b, Lm.St(m, r, g, us), fs), Nt.Ins.run(1n+p, Lb.Code.gather(y), By.Ls(b, [Nt.Wd.adr{top}]), Lm.St(m1, r1, h, us), fs), Lb.Tidy(p, top, a, Lm.St(m1, r1, h, us), fs), Nt.Res.ret{Nt.Wd.none{}, t}, Nt.Res.ret{Nt.Wd.none{}, t}, start(p),
      St.later(p, 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(top, 1n, a, 0n), Lm.St(m1, r1, h, us), fs, Nt.Wd.none{}, t, run), x0 => Lb.found.none(p, y, fs, b, small, end1, c1, top, m1, r1, h, us, t, x0), x0 => Lb.found.more(p, y, fs, b, small, end1, c1, top, m1, r1, h, us, x0)))))

def stays.low(-ks: Spots(), +ts: Spots(), +m: Words(), +n: Words(), s: Hp.Spots.same(ts, m, n), h: Sh.Stays(ks, m, n)) -> Sh.Stays(ts, m, n):
  (_, e) = h
  (s, e)

def ended.of(+lq: Sp.Lim, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +ks: Spots(), +ts: Spots(), +us: Words(), +fs: Funs(), +pq: R.Placed(us, q), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +ds: Blks(), +bs: Bytes(), +small: Sp.Le(Sp.Alloc.words(Len(bs)), U32.to_nat(Sp.Ask.most())), +k: Nat, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +top: Nat, +m1: Words(), +r1: Sp.Regs, +h: Hp.Eng, +end1: Nat, +c1: Ft.Cap(Sp.Pages.most(), end1), start: Starts(k, y, us, fs, Len(bs), m, r, g, top, m1, r1, h), +gr: En.Grown(g, h),
  +so: Sp.Le(Lm.Start(q), Lm.Old(q)), +bo: Rv.Before(y, q), +ak: Lh.Apart(y, q, ks, G.Most(g)), +at: Lh.Apart(y, q, ts, G.Most(g)), +sk: Sh.Stays(ks, m, m1), +st: Sh.Stays(ts, m, m1),
  +fl: Nt.Wd, +z: Sp.Tree, e: Rm.Got, +run: {Lb.Tidy(4n+k, top, Sp.Alloc.words(Len(bs)), Lm.St(m1, r1, h, us), fs) == R.Res.wide(Rm.Got.res(e), us) : Nt.Res}, got: Lm.Got.is(y, q, lq, fl, False{}, ks, Lm.Was{m1, top, 0n}, h, Al.One(z), Sp.Alloc.words(Len(bs)), e), +kept: Ke.Flat.kept(fl, Hp.Eng.max(g), ds, x, z), out: Lo.Out(ts, m1, e)) -> Allocs(lq, y, q, ks, ts, us, fs, m, r, g, x, ds, bs):
  match e run got out:
    case Rm.Got.goes{+to, +m2, +rg, +h2, +cs} +run2 Tuple{+hf, Tuple{Tuple{_, Tuple{+sk2, _}}, Tuple{+fit, Tuple{+pg, Tuple{+ok, Tuple{+gr2, Tuple{Tuple{+sees, _}, Tuple{+room, Tuple{+bn, Tuple{+rh, Tuple{+topped, Tuple{+te, _}}}}}}}}}}}} +ot:
      ended.goes(lq, y, fine, q, ks, ts, us, fs, pq, m, r, g, x, ds, bs, small, k, steps, top, m1, r1, h, end1, c1, start, gr, so, bo, ak, at, sk, st, to, m2, rg, h2, cs, z, run2, sk2, stays.low(ks, ts, m1, m2, ot, sk2), fit, pg, ok, gr2, sees, room, K.le.trans(Nat.add(Sp.Tree.count(Al.One(z)), to), Rm.Top(rg), Sp.Regs.end(rg), rh, te), topped, te, bn, (%Equal.sym(Nt.Wd, Nt.Mem.get(m2, Nt.Flat.at()), fl, hf) : Ke.Flat.kept(_, Hp.Eng.max(g), ds, x, z); kept))
    case Rm.Got.full{+m2, +rg, +h2} +run2 Tuple{_, Tuple{+no, _}} _:
      ended.full(lq, y, fine, q, ks, ts, us, fs, pq, m, r, g, x, ds, bs, small, k, steps, top, m1, r1, h, end1, c1, start, gr, so, bo, ak, at, sk, st, Lm.St(m2, rg, h2, us), run2, no)

def ended.one(+lq: Sp.Lim, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +ks: Spots(), +ts: Spots(), +us: Words(), +fs: Funs(), +pq: R.Placed(us, q), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +ds: Blks(), +bs: Bytes(), +small: Sp.Le(Sp.Alloc.words(Len(bs)), U32.to_nat(Sp.Ask.most())), +k: Nat, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +top: Nat, +m1: Words(), +r1: Sp.Regs, +h: Hp.Eng, +end1: Nat, +c1: Ft.Cap(Sp.Pages.most(), end1), start: Starts(k, y, us, fs, Len(bs), m, r, g, top, m1, r1, h), +gr: En.Grown(g, h),
  +so: Sp.Le(Lm.Start(q), Lm.Old(q)), +bo: Rv.Before(y, q), +ak: Lh.Apart(y, q, ks, G.Most(g)), +at: Lh.Apart(y, q, ts, G.Most(g)), +sk: Sh.Stays(ks, m, m1), +st: Sh.Stays(ts, m, m1),
  +fl: Nt.Wd, +ys: Sp.Tree, +e: Rm.Got, +run: {Lb.Tidy(4n+k, top, Sp.Alloc.words(Len(bs)), Lm.St(m1, r1, h, us), fs) == R.Res.wide(Rm.Got.res(e), us) : Nt.Res}, +got: Lm.Got.is(y, q, lq, fl, False{}, ks, Lm.Was{m1, top, 0n}, h, ys, Sp.Alloc.words(Len(bs)), e), +kept: Ke.Flat.kept(fl, Hp.Eng.max(g), ds, Al.One(x), ys), out: Lo.Out(ts, m1, e), o: Hp.Ex(Sp.Tree, z => {ys == Al.One(z) : Sp.Tree})) -> Allocs(lq, y, q, ks, ts, us, fs, m, r, g, x, ds, bs):
  (+z, ey0) = o
  +ey = {ey0 : {ys == Al.One(z) : Sp.Tree}}
  ended.of(lq, y, fine, q, ks, ts, us, fs, pq, m, r, g, x, ds, bs, small, k, steps, top, m1, r1, h, end1, c1, start, gr, so, bo, ak, at, sk, st, fl, z, e, run, (%ey : Lm.Got.is(y, q, lq, fl, False{}, ks, Lm.Was{m1, top, 0n}, h, _, Sp.Alloc.words(Len(bs)), e); got), Gi.kept.one(fl, Hp.Eng.max(g), ds, x, z, (%ey : Ke.Flat.kept(fl, Hp.Eng.max(g), ds, Al.One(x), _); kept)), out)

def ended(+lq: Sp.Lim, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +ks: Spots(), +ts: Spots(), +us: Words(), +fs: Funs(), +pq: R.Placed(us, q), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +ds: Blks(), +bs: Bytes(), +small: Sp.Le(Sp.Alloc.words(Len(bs)), U32.to_nat(Sp.Ask.most())), +k: Nat, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +top: Nat, +m1: Words(), +r1: Sp.Regs, +h: Hp.Eng, +end1: Nat, +c1: Ft.Cap(Sp.Pages.most(), end1), start: Starts(k, y, us, fs, Len(bs), m, r, g, top, m1, r1, h), +gr: En.Grown(g, h),
  +so: Sp.Le(Lm.Start(q), Lm.Old(q)), +bo: Rv.Before(y, q), +ak: Lh.Apart(y, q, ks, G.Most(g)), +at: Lh.Apart(y, q, ts, G.Most(g)), +sk: Sh.Stays(ks, m, m1), +st: Sh.Stays(ts, m, m1),
  ti: Lo.Tidied(4n+k, y, q, lq, ds, ks, ts, fs, us, Al.One(x), Sp.Alloc.words(Len(bs)), top, 0n, m1, r1, h)) -> Allocs(lq, y, q, ks, ts, us, fs, m, r, g, x, ds, bs):
  (+e, (+fl, (+ys, (run, (got, (kept0, out)))))) = ti
  +kept = {(%Re.max.later(g, h, gr) : Ke.Flat.kept(fl, _, ds, Al.One(x), ys); kept0) : Ke.Flat.kept(fl, Hp.Eng.max(g), ds, Al.One(x), ys)}
  ended.one(lq, y, fine, q, ks, ts, us, fs, pq, m, r, g, x, ds, bs, small, k, steps, top, m1, r1, h, end1, c1, start, gr, so, bo, ak, at, sk, st, fl, ys, e, run, got, kept, out, Al.one.of(fl, Hp.Eng.max(g), x, ys, ds, kept))

# The first call
# --------------

def place.apart(+lq: Sp.Lim, +y: Rt.Layout, +q: R.Places, +ks: Spots(), +us: Words(), +w: Nat, +most: Nat, place: C.Place(y, q, lq, ks, us, w, most)) -> Lh.Apart(y, q, ks, most):
  (_, (_, ((four, (+base, (bo, _))), ((ck, _), (_, far))))) = place
  (K.le.trans(4n, w, Lm.Start(q), four, K.le.trans(w, Nat.add(Rl.Watch.back(), w), Lm.Start(q), L.le.up(Rl.Watch.back(), w), base)), (bo, (ck, far)))

def place.al(+lq: Sp.Lim, +y: Rt.Layout, +q: R.Places, +ks: Spots(), +us: Words(), +w: Nat, +most: Nat, place: C.Place(y, q, lq, ks, us, w, most)) -> Lm.Alone(lq, y, q):
  (_, (al, _)) = place
  al

def counts.fits(+lq: Sp.Lim, +y: Rt.Layout, +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +a: Nat, ct: Counts(lq, y, r, g, new, old, a)) -> Sp.Lim.fits(y, lq, Hp.State.of(Nil{}, r, g), r):
  (_, (_, f)) = ct
  f

def place.old(+lq: Sp.Lim, +y: Rt.Layout, +q: R.Places, +ks: Spots(), +us: Words(), +w: Nat, +most: Nat, place: C.Place(y, q, lq, ks, us, w, most)) -> Sp.Le(1n+Rt.Layout.start(y), Lm.Old(q)):
  (_, (_, ((_, (_, (_, s))), _))) = place
  s

def place.placed(+lq: Sp.Lim, +y: Rt.Layout, +q: R.Places, +ks: Spots(), +us: Words(), +w: Nat, +most: Nat, place: C.Place(y, q, lq, ks, us, w, most)) -> R.Placed(us, q):
  ((p, _), _) = place
  p

def apart.before(+y: Rt.Layout, +q: R.Places, +vs: Spots(), +ens: Nat, ap: Lh.Apart(y, q, vs, ens)) -> Rv.Before(y, q):
  (_, (b, _)) = ap
  b

def fine.old(+y: Rt.Layout, fine: Sp.Layout.fine(y)) -> Sp.Le(Rt.Layout.old(y), Nat.mul(Rt.Layout.pages(y), Nt.Page.words())):
  (_, (_, (_, (h, _)))) = fine
  h

def old.end(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +h: Hp.Eng, +end: Nat, pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, +sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(h))) -> Sp.Le(Rt.Layout.old(y), end):
  %Equal.sym(Nat, end, Nat.mul(Hp.Eng.pages(h), Nt.Page.words()), pg) : Sp.Le(Rt.Layout.old(y), _)
  K.le.trans(Rt.Layout.old(y), Nat.mul(Rt.Layout.pages(y), Nt.Page.words()), Nat.mul(Hp.Eng.pages(h), Nt.Page.words()), fine.old(y, fine), L.le.mul(Rt.Layout.pages(y), Hp.Eng.pages(h), Nt.Page.words(), sp))

# Reg.from holds an address
def reserve.from(-res: Nt.Res, +at: Nat, +m: Words(), +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +h: Hp.Eng, +us: Words(), e: {from == Nt.Wd.adr{Sp.Wd.place(from)} : Nt.Wd},
  run: {res == Nt.Res.ret{Nt.Wd.adr{at}, Lm.St(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, h, us)} : Nt.Res}) -> {res == Nt.Res.ret{Nt.Wd.adr{at}, Lm.St(m, Sp.Regs{hp, lim, Nt.Wd.adr{Sp.Wd.place(from)}, to, top, full, en, next}, h, us)} : Nt.Res}:
  %e : {res == Nt.Res.ret{Nt.Wd.adr{at}, Lm.St(m, Sp.Regs{hp, lim, _, to, top, full, en, next}, h, us)} : Nt.Res}
  run

def grown.pages(-g: Hp.Eng, -h: Hp.Eng, gr: En.Grown(g, h)) -> Sp.Le(Hp.Eng.pages(g), Hp.Eng.pages(h)):
  (_, (e, _)) = gr
  e

# the first call gave the address top
def reserved.goes(+lq: Sp.Lim, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +ks: Spots(), +ts: Spots(), +us: Words(), +fs: Funs(), +w: Nat, +linked: Sp.Funs.in(W.Funs(y), fs), +m: Words(), +hp0: Nat, +lim0: Nat, +from: Nt.Wd, +to: Nt.Wd, +top0: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Spots(), +old: Spots(), +x: Sp.Tree, +ds: Blks(), +bs: Bytes(),
  +place: C.Place(y, q, lq, ks, us, w, G.Most(g)), +at: Lh.Apart(y, q, ts, G.Most(g)), +hi: Sh.High(ts), +ct: Counts(lq, y, Sp.Regs{hp0, lim0, from, to, top0, full, end, next}, g, new, old, Sp.Alloc.words(Len(bs))), +small: Sp.Le(Sp.Alloc.words(Len(bs)), U32.to_nat(Sp.Ask.most())), +le: Sp.Le(Len(bs), Rt.Layout.input(y)), +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)),
  +sees: Sh.Sees.at(x, m, new, old, ks, Sp.At.word{next}), +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, Hp.Eng.max(g)), +valid: Ke.Valid(x, ds), +k: Nat, +much: Ti.Much(g, k), +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))),
  +hp: Nat, +top: Nat, +fn: Sp.Spots.fit(new, Lm.Start(q), hp), +ho: Sp.Le(hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(q))), +fo: Sp.Regs.aged(from, to, old, Lm.Old(q), top), +h: Hp.Eng, +end1: Nat, +pg1: {end1 == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, +gr: En.Grown(g, h), +ge: Sp.Le(Rv.Arg(Lm.Start(q), hp, 1n, top), end1), +rt: Ga.Rooted(y, lq, Nat.sub(hp, Lm.Start(q)), top, full, end), +up: Sp.Le(end, end1),
  +run: {Rv.Reserve(2n+k, 1n, m, Sp.Regs{hp0, lim0, from, to, top0, full, end, next}, g, us, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(m, Sp.Regs{hp, Lm.Lim(q), from, to, 1n+top, full, end1, next}, h, us)} : Nt.Res}) -> Allocs(lq, y, q, ks, ts, us, fs, m, Sp.Regs{hp0, lim0, from, to, top0, full, end, next}, g, x, ds, bs):
  (+ad, (+wi, +fits)) = ct
  +b = Len(bs)
  +a = Sp.Alloc.words(b)
  +o = Lm.Old(q)
  +f = Sp.Wd.place(from)
  +c = By.Stale.keeps(y, b, f, full)
  +r0 = {Sp.Regs{hp0, lim0, from, to, top0, full, end, next} : Sp.Regs}
  +r1 = {Sp.Regs{hp, Lm.Lim(q), Nt.Wd.adr{Lb.Stale.from(y, o, b, f, full)}, Nt.Wd.adr{0n}, 1n+top, full, end1, next} : Sp.Regs}
  +m1 = Nt.Mem.put([next], m, top)
  +fl = Nt.Mem.get(m, Nt.Flat.at())
  +ak = {place.apart(lq, y, q, ks, us, w, G.Most(g), place) : Lh.Apart(y, q, ks, G.Most(g))}
  +bo = {apart.before(y, q, ts, G.Most(g), at) : Rv.Before(y, q)}
  +hpo = {K.le.trans(hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), o, ho, bo) : Sp.Le(hp, o)}
  +so = {K.le.trans(Lm.Start(q), hp, o, Wr.fit.le(new, Lm.Start(q), hp, fn), hpo) : Sp.Le(Lm.Start(q), o)}
  +ot = {Wr.old.le(from, to, old, o, top, fo) : Sp.Le(o, top)}
  +te = {K.le.trans(1n+top, Rv.Arg(Lm.Start(q), hp, 1n, top), end1, L.le.up(Nat.sub(hp, Lm.Start(q)), 1n+top), ge) : Sp.Le(1n+top, end1)}
  +tn = {K.le.trans(top, 1n+top, end1, K.le.succ(top, top, K.le.refl(top)), te) : Sp.Le(top, end1)}
  +ok1 = {Re.engine.later(g, h, gr, ok) : En.Engine(h)}
  +sp1 = {K.le.trans(Rt.Layout.pages(y), Hp.Eng.pages(g), Hp.Eng.pages(h), sp, grown.pages(g, h, gr)) : Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(h))}
  +c1 = {En.cap.of(h, end1, ok1, pg1) : Ft.Cap(Sp.Pages.most(), end1)}
  +oe = {old.end(y, fine, h, end1, pg1, sp1) : Sp.Le(Rt.Layout.old(y), end1)}
  +mx = {Cd.most.eq(g, h, gr) : {G.Most(h) == G.Most(g) : Nat}}
  +ah = {(%Equal.sym(Nat, G.Most(h), G.Most(g), mx) : Lh.Apart(y, q, ks, _); ak) : Lh.Apart(y, q, ks, G.Most(h))}
  +bh = {(%Equal.sym(Nat, G.Most(h), G.Most(g), mx) : Lh.Apart(y, q, ts, _); at) : Lh.Apart(y, q, ts, G.Most(h))}
  +em = {(%mx : Sp.Le(1n+top, _); K.le.trans(1n+top, end1, G.Most(h), te, end.most(h, end1, ok1, pg1))) : Sp.Le(1n+top, G.Most(g))}
  +ro = {(fn, (hpo, (fo, em))) : Room(y, q, new, old, from, to, hp, top, G.Most(g))}
  +s1 = {there.same(y, q, ks, G.Most(g), ak, new, old, from, to, hp, top, ro, m, next) : H.Same(new, old, ks, m, m1)}
  +s2 = {there.same(y, q, ts, G.Most(g), at, new, old, from, to, hp, top, ro, m, next) : H.Same(new, old, ts, m, m1)}
  +four = {there.four(y, q, ts, G.Most(g), at, hp, top, new, fn, hpo, ot) : Sp.Le(4n, top)}
  +hf = {Mm.get.low([next], m, top, Nt.Flat.at(), K.le.trans(2n, 4n, top, {==}, four)) : {Nt.Mem.get(m1, Nt.Flat.at()) == fl : Nt.Wd}}
  +bd = {Re.bound.later(y, lq, g, h, full, gr, Cl.bound.of(y, lq, Nil{}, r0, g, fits)) : Re.Bound(y, lq, h, full)}
  +mid = {((fn, (ho, (fo, (Ga.rooted.later(y, lq, Nat.sub(hp, Lm.Start(q)), top, full, end, end1, rt, up), (wi, bd))))), ((pg1, (ok1, sp1)), (ge, (te, oe)))) : Mid(lq, y, q, hp, top, from, to, end1, h, new, old, full)}
  +mh = {Cl.much.later(g, h, k, gr, much) : Ti.Much(h, k)}
  +pq = {place.placed(lq, y, q, ks, us, w, G.Most(g), place) : R.Placed(us, q)}
  +ro2 = {there.sees(x, m, new, old, ks, next, top, s1, sees) : Sh.Sees.list(Al.One(x), m1, new, old, ks, top)}
  +res = {reserve.from(Rv.Reserve(2n+k, 1n, m, r0, g, us, fs), top, m, hp, Lm.Lim(q), from, to, 1n+top, full, end1, next, h, us, Al.from.adr(from, to, old, o, top, fo), run) : {Rv.Reserve(2n+k, 1n, m, r0, g, us, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(m, Sp.Regs{hp, Lm.Lim(q), Nt.Wd.adr{f}, to, 1n+top, full, end1, next}, h, us)} : Nt.Res}}
  +ages = {Wr.aged.from(old, o, top, f, Wr.old.aged(from, to, old, o, top, fo)) : Sp.And(Sp.Le(o, f), Sp.Le(f, top))}
  ended(lq, y, fine, q, ks, ts, us, fs, pq, m, r0, g, x, ds, bs, small, k, steps, top, m1, r1, h, end1, c1,
    +p => to.gather(p, y, o, us, Lb.get.old(us, q, pq), fs, Lb.found.alloc(y, fine, fs, linked), b, le, small, m, r0, g, pg, ok, k, top, hp, Lm.Lim(q), f, to, 1n+top, full, end1, next, h, end1, pg1, te, K.le.trans(2n, 4n, top, {==}, four), c1, K.le.trans(f, top, end1, L.snd(Sp.Le(o, f), Sp.Le(f, top), ages), tn), oe, res),
    gr, so, bo, ak, at, same.stays(new, old, ks, m, m1, s1), same.stays(new, old, ts, m, m1, s2),
    Lo.tidy.outside(k, y, q, lq, fl, ds, ks, ts, fs, us, Al.One(x), a, known.of(lq, y, fine, q, ks, ts, us, fs, w, G.Most(g), linked, a, small, ad, x, place), top, m1, 0n, Lb.Stale.from(y, o, b, f, full), 0n, hp, full, end1, next, h, new, Al.Staled(c, old), sp1, place.old(lq, y, q, ks, us, w, G.Most(g), place),
      before.of(lq, k, y, q, ks, x, m1, fl, hf, c, hp, top, from, to, full, end1, h, new, old, mid, ah, mh, ro2), mh, (%Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), Re.max.later(g, h, gr)) : A.Flat.is(fl, ds, _); flat), (valid, Unit{}), places.of(y, q, ts, h, hp, ho, bh, hi)))

def reserved.of(+lq: Sp.Lim, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +ks: Spots(), +ts: Spots(), +us: Words(), +fs: Funs(), +w: Nat, +linked: Sp.Funs.in(W.Funs(y), fs), +m: Words(), r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +x: Sp.Tree, +ds: Blks(), +bs: Bytes(),
  +place: C.Place(y, q, lq, ks, us, w, G.Most(g)), +at: Lh.Apart(y, q, ts, G.Most(g)), +hi: Sh.High(ts), +ct: Counts(lq, y, r, g, new, old, Sp.Alloc.words(Len(bs))), +small: Sp.Le(Sp.Alloc.words(Len(bs)), U32.to_nat(Sp.Ask.most())), +le: Sp.Le(Len(bs), Rt.Layout.input(y)), +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)),
  +sees: Sh.Sees.at(x, m, new, old, ks, Sp.At.word{Sp.Regs.next(r)}), +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, Hp.Eng.max(g)), +valid: Ke.Valid(x, ds), +k: Nat, +much: Ti.Much(g, k), +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))),
  p: Rs.Pre, pre: Rv.Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p), kept: Rv.Kept(y, q, lq, p, 1n, m, r, g, us, Rv.Reserve(2n+k, 1n, m, r, g, us, fs))) -> Allocs(lq, y, q, ks, ts, us, fs, m, r, g, x, ds, bs):
  match r ct pg sees p pre kept:
    case Sp.Regs{+hp0, +lim0, +from, +to, +top0, +full, +end, +next} +ct0 +pg0 +sees0 Rs.Pre{+hp, +top} Tuple{+fn, Tuple{+ho, Tuple{+fo, Tuple{_, +rt}}}} Inl{Tuple{+h, Tuple{+end1, Tuple{+run, Tuple{+pg1, Tuple{+gr, Tuple{+up, +ge}}}}}}}:
      reserved.goes(lq, y, fine, q, ks, ts, us, fs, w, linked, m, hp0, lim0, from, to, top0, full, end, next, g, new, old, x, ds, bs, place, at, hi, ct0, small, le, pg0, ok, sp, sees0, flat, valid, k, much, steps, hp, top, fn, ho, fo, h, end1, pg1, gr, ge, rt, up, run)
    case +r0 _ +pg0 _ _ _ Inr{Tuple{+h, Tuple{+rg, Tuple{+run, Tuple{_, Tuple{+no, _}}}}}}:
      +b = Len(bs)
      +s = Lm.St(m, r0, g, us)
      +t = Lm.St(m, rg, h, us)
      +ls = By.Ls(b, [])
      (End.full{t}, (no, +n => Cl.runs(n, 2n+k, Hp.Eng.max(g), Lb.Alloc(1n+n, b, s, fs), Nt.Res.ret{Nt.Wd.none{}, t}, K.le.trans(2n+k, 4n+k, Sp.Steps(Hp.Eng.max(g)), L.le.up(2n, 2n+k), steps),
        Cl.one.of(n, 2n+k, Lb.Alloc(1n+n, b, s, fs), Nt.Ins.run(1n+n, Lb.Code.reserve(y), ls, s, fs), Rv.Reserve(n, 1n, m, r0, g, us, fs), Nt.Res.ret{Nt.Wd.none{}, t}, Nt.Res.ret{Nt.Wd.none{}, t},
          Lb.alloc.start(n, y, fs, Lb.found.alloc(y, fine, fs, linked), b, le, small, m, r0, g, us, Sp.Regs.end(r0), En.cap.of(g, Sp.Regs.end(r0), ok, pg0)), St.later(n, 2n+k, Nt.Fn.rt{Rt.Rt.reserve()}, [Nt.Wd.num{1n}], s, fs, Nt.Wd.none{}, t, run),
          x0 => Lb.alloc.none(n, y, fs, b, m, r0, g, us, t, x0), x0 => Lb.alloc.more(n, y, fs, b, m, r0, g, us, x0)))))

def reserved(+lq: Sp.Lim, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +ks: Spots(), +ts: Spots(), +us: Words(), +fs: Funs(), +w: Nat, +linked: Sp.Funs.in(W.Funs(y), fs), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +x: Sp.Tree, +ds: Blks(), +bs: Bytes(),
  +place: C.Place(y, q, lq, ks, us, w, G.Most(g)), +at: Lh.Apart(y, q, ts, G.Most(g)), +hi: Sh.High(ts), +ct: Counts(lq, y, r, g, new, old, Sp.Alloc.words(Len(bs))), +small: Sp.Le(Sp.Alloc.words(Len(bs)), U32.to_nat(Sp.Ask.most())), +le: Sp.Le(Len(bs), Rt.Layout.input(y)), +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)),
  +sees: Sh.Sees.at(x, m, new, old, ks, Sp.At.word{Sp.Regs.next(r)}), +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, Hp.Eng.max(g)), +valid: Ke.Valid(x, ds), +k: Nat, +much: Ti.Much(g, k), +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))),
  re: Rv.Reserved(y, q, lq, 2n+k, 1n, m, r, g, us, new, old, fs)) -> Allocs(lq, y, q, ks, ts, us, fs, m, r, g, x, ds, bs):
  (+p, (pre, kept)) = re
  reserved.of(lq, y, fine, q, ks, ts, us, fs, w, linked, m, r, g, new, old, x, ds, bs, place, at, hi, ct, small, le, pg, ok, sp, sees, flat, valid, k, much, steps, p, pre, kept)

# k is a variable here: Bend would count its words
def alloc.any(+lq: Sp.Lim, +k: Nat, +y: Rt.Layout, +q: R.Places, +ks: Spots(), +ts: Spots(), +us: Words(), +fs: Funs(), +w: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +x: Sp.Tree, +ds: Blks(), +bs: Bytes(), given: Given(lq, y, q, ks, ts, us, fs, w, g), now: Now(y, q, ks, m, r, g, new, old, x, ds), +ct: Counts(lq, y, r, g, new, old, Sp.Alloc.words(Len(bs))), +le: Sp.Le(Len(bs), Rt.Layout.input(y)), +much: Ti.Much(g, k), +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g)))) -> Allocs(lq, y, q, ks, ts, us, fs, m, r, g, x, ds, bs):
  (+fine, (+wide, (+linked, (+place, (+at, +hi))))) = given
  (+fit, ((+pg, (+ok, +sp)), (+sees, (+flat, +valid)))) = now
  +pq = {place.placed(lq, y, q, ks, us, w, G.Most(g), place) : R.Placed(us, q)}
  reserved(lq, y, fine, q, ks, ts, us, fs, w, linked, m, r, g, new, old, x, ds, bs, place, at, hi, ct, By.alloc.ask(y, fine, Len(bs), le), le, pg, ok, sp, sees, flat, valid, k, much, steps,
    Rv.reserved(k, y, fine, q, lq, place.al(lq, y, q, ks, us, w, G.Most(g), place), us, pq, Rt.Runtime.funs.of(y), fs, (Sw.funs.self(y), linked), 1n, Cr.few.of(lq, 1n, {==}), m, r, g, new, old, pg, ok, Ti.enough.much(g, k, much), Cl.bound.of(y, lq, Nil{}, r, g, counts.fits(lq, y, r, g, new, old, Sp.Alloc.words(Len(bs)), ct)), apart.before(y, q, ts, G.Most(g), at),
      Cd.pre.fits(1n+k, y, fine, q, lq, place.al(lq, y, q, ks, us, w, G.Most(g), place), us, pq, fs, Rv.found.reserve(y, fs, linked, wide), 1n, m, r, g, new, old, fit, Cl.bounds.of(y, lq, Nil{}, r, g, counts.fits(lq, y, r, g, new, old, Sp.Alloc.words(Len(bs)), ct)))))

def given.found(+lq: Sp.Lim, +y: Rt.Layout, +q: R.Places, +ks: Spots(), +ts: Spots(), +us: Words(), +fs: Funs(), +w: Nat, +g: Hp.Eng, given: Given(lq, y, q, ks, ts, us, fs, w, g)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Lb.Alloc.fun(y)} : Maybe<&2, Nt.Fun>}:
  (+fine, (_, (+linked, _))) = given
  Lb.found.alloc(y, fine, fs, linked)

def now.engine(+y: Rt.Layout, +q: R.Places, +ks: Spots(), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +x: Sp.Tree, +ds: Blks(), now: Now(y, q, ks, m, r, g, new, old, x, ds)) -> En.Engine(g):
  (_, ((_, (e, _)), _)) = now
  e

def engine.top(g: Hp.Eng, e: En.Engine(g)) -> Sp.Le(Hp.Eng.max(g), U32.to_nat(Sp.Pages.most())):
  match g e:
    case Hp.Eng{_, _, _} Tuple{_, h}:
      h

def asks.nil(lq: Sp.Lim, +a: Nat, h: Lm.Asked(lq, a)) -> Sp.Lim.asks(lq, Sp.Tree.nil{}, a):
  match lq h:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{+l, _} e:
      (K.le.of_zero(l), e)

def large.no(+lq: Sp.Lim, +y: Rt.Layout, +q: R.Places, +ks: Spots(), +ts: Spots(), +us: Words(), +fs: Funs(), +w: Nat, +g: Hp.Eng, given: Given(lq, y, q, ks, ts, us, fs, w, g), +r: Sp.Regs, +new: Spots(), +old: Spots(), +b: Nat, +lt: Sp.Le(1n+Rt.Layout.input(y), b), +en: En.Engine(g), ct: Counts(lq, y, r, g, new, old, Sp.Alloc.words(b))) -> {Hp.Lim.is_none(lq) == True{} : Bool}:
  (+fine, _) = given
  (ad, (_, fits)) = ct
  Gi.large.none(y, fine, lq, g, Sp.Tree.nil{}, b, lt, engine.top(g, en), Cl.grants.of(y, lq, Nil{}, r, g, fits), asks.nil(lq, Sp.Alloc.words(b), ad))

def alloc.or(+lq: Sp.Lim, +y: Rt.Layout, +q: R.Places, +ks: Spots(), +ts: Spots(), +us: Words(), +fs: Funs(), +w: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +x: Sp.Tree, +ds: Blks(), +bs: Bytes(), +given: Given(lq, y, q, ks, ts, us, fs, w, g), +now: Now(y, q, ks, m, r, g, new, old, x, ds), +ct: Counts(lq, y, r, g, new, old, Sp.Alloc.words(Len(bs))), o: Sp.Alt(Sp.Le(Len(bs), Rt.Layout.input(y)), Sp.Le(1n+Rt.Layout.input(y), Len(bs)))) -> Allocs(lq, y, q, ks, ts, us, fs, m, r, g, x, ds, bs):
  match o:
    case Inl{+le}:
      alloc.any(lq, Cl.Steps.of(g), y, q, ks, ts, us, fs, w, m, r, g, new, old, x, ds, bs, given, now, ct, le, Cl.much.of(g), Cl.steps.of(g))
    case Inr{+lt}:
      (End.full{Lm.St(m, r, g, us)}, (large.no(lq, y, q, ks, ts, us, fs, w, g, given, r, new, old, Len(bs), lt, now.engine(y, q, ks, m, r, g, new, old, x, ds, now), ct), +p => Inl{Lb.large.run(p, y, fs, given.found(lq, y, q, ks, ts, us, fs, w, g, given), Len(bs), lt, m, r, g, us)}))

# LEMMA alloc
def alloc(+lq: Sp.Lim, +y: Rt.Layout, +q: R.Places, +ks: Spots(), +ts: Spots(), +us: Words(), +fs: Funs(), +w: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +x: Sp.Tree, +ds: Blks(), +bs: Bytes(), +given: Given(lq, y, q, ks, ts, us, fs, w, g), +now: Now(y, q, ks, m, r, g, new, old, x, ds), +ct: Counts(lq, y, r, g, new, old, Sp.Alloc.words(Len(bs)))) -> Allocs(lq, y, q, ks, ts, us, fs, m, r, g, x, ds, bs):
  alloc.or(lq, y, q, ks, ts, us, fs, w, m, r, g, new, old, x, ds, bs, given, now, ct, Mm.le.or(Len(bs), Rt.Layout.input(y)))
