# roles: a reader of a block never goes back with the cells
# =========================================================
#
# The laws on the reader (block_laws.bend, call_laws.bend) say how far Reg.hp can be after it, and not that it is at least where it was. They hold for
# any cells, so a cell that ends at Reg.hp shows it: the cells after the run lie below Reg.hp, and this one is among them.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Hk
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ./commands_state.bend as Cs

def Spots() -> Data:
  List<&2, Gc.Spot>

# a cell of ps ends at the address h
def Ends(+ps: Spots(), +h: Nat) -> Data:
  Hp.Ex(Nat, b => Hp.Ex(Nat, k => Gc.And({Nat.add(k, b) == h : Nat}, Gc.And(Gc.Le(1n, k), Gc.Spots.has(ps, b, k)))))

def from(r: Gc.Regs) -> Nat:
  match r:
    case Gc.Regs{_, _, f, _, _, _, _, _}: Gc.Wd.place(f)

# small: whether new cells go to the nursery
def Stop(small: Bool, +r: Gc.Regs, +h: Nat, +new: Spots(), +old: Spots()) -> Data:
  match small:
    case True{}: Ends(new, h)
    case False{}: Gc.Alt(Ends(old, h), {from(r) == h : Nat})

def ends.fit(+ps: Spots(), +qs: Spots(), +lo: Nat, +hi: Nat, +h: Nat, more: Hp.Spots.more(ps, qs), e: Ends(ps, h), f: Gc.Spots.fit(qs, lo, hi)) -> Gc.Le(h, hi):
  (+b, (+k, (+s, (some, has)))) = e
  %s : Gc.Le(_, hi)
  Wr.has.end(qs, lo, hi, b, k, f, Hk.has.more(ps, qs, more, b, k, has))

def ends.aged(+ps: Spots(), +qs: Spots(), +lo: Nat, +hi: Nat, +m: Nat, +h: Nat, more: Hp.Spots.more(ps, qs), e: Ends(ps, h), f: Gc.Spots.aged(qs, lo, hi, m)) -> Gc.Le(h, hi):
  (+b, (+k, (+s, (+some, has)))) = e
  %s : Gc.Le(_, hi)
  L.snd(Gc.Le(lo, b), Gc.Le(Nat.add(k, b), hi), Wr.aged.has(qs, lo, hi, m, b, k, some, f, Hk.has.more(ps, qs, more, b, k, has)))

def small.at(+y: Rt.Layout, r: Gc.Regs, +h: Nat) -> {Hp.Regs.is_small(y, Hp.Regs.at(r, h)) == Hp.Regs.is_small(y, r) : Bool}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

# FACT: so Reg.hp is at least h
def stop.le(small: Bool, +y: Rt.Layout, +fine: Gc.Layout.fine(y), r: Gc.Regs, +h: Nat, +new: Spots(), +old: Spots(), +i: Nat, +new2: Spots(), +old2: Spots(), +e: {Hp.Regs.is_small(y, r) == small : Bool}, s: Stop(small, r, h, new, old),
  mn: Hp.Spots.more(new, new2), mo: Hp.Spots.more(old, old2), f: Gc.Regs.fit(y, Hp.Regs.at(r, i), new2, old2)) -> Gc.Le(h, i):
  match small r s f:
    case True{} Gc.Regs{+hp, +lim, +w1, +w2, +top, +full, +end, +next} s Inl{Tuple{_, Tuple{f, _}}}: ends.fit(new, new2, Rt.Layout.start(y), i, h, mn, s, f)
    case True{} Gc.Regs{+hp, +lim, +w1, +w2, +top, +full, +end, +next} _ Inr{+in}:
      K.ft(Gc.Le(h, i), Equal.trans(Bool, True{}, Hp.Regs.is_small(y, Gc.Regs{i, lim, w1, w2, top, full, end, next}), False{}, Equal.sym(Bool, Hp.Regs.is_small(y, Gc.Regs{i, lim, w1, w2, top, full, end, next}), True{}, e), Wr.small.no(y, fine, Gc.Regs{i, lim, w1, w2, top, full, end, next}, new2, old2, in)))
    case False{} Gc.Regs{+hp, +lim, +w1, +w2, +top, +full, +end, +next} _ Inl{+in}:
      K.ff(Gc.Le(h, i), Equal.trans(Bool, False{}, Hp.Regs.is_small(y, Gc.Regs{i, lim, w1, w2, top, full, end, next}), True{}, Equal.sym(Bool, Hp.Regs.is_small(y, Gc.Regs{i, lim, w1, w2, top, full, end, next}), False{}, e), Wr.small.yes(y, Gc.Regs{i, lim, w1, w2, top, full, end, next}, new2, old2, in)))
    case False{} Gc.Regs{+hp, +lim, +w1, +w2, +top, +full, +end, +next} Inl{s} Inr{Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, a}}, _}}}}: ends.aged(old, old2, Rt.Layout.old(y), i, Gc.Wd.place(w1), h, mo, s, a)
    case False{} Gc.Regs{+hp, +lim, +w1, +w2, +top, +full, +end, +next} Inr{+s} Inr{Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, a}}, _}}}}:
      %s : Gc.Le(_, i)
      L.snd(Gc.Le(Rt.Layout.old(y), Gc.Wd.place(w1)), Gc.Le(Gc.Wd.place(w1), i), Wr.aged.from(old2, Rt.Layout.old(y), i, Gc.Wd.place(w1), a))

# The cell that shows it
# ----------------------

# the k words before h, which are free
def stop.words(small: Bool, +r: Gc.Regs, +h: Nat, +b: Nat, +k: Nat, +some: Gc.Le(1n, k), +e: {Nat.add(k, b) == h : Nat}, +new: Spots(), +old: Spots()) -> Stop(small, r, h, Hp.New.add(small, Gc.Spot{b, k}, new), Hp.Old.add(small, Gc.Spot{b, k}, old)):
  match small:
    case True{}: (b, (k, (e, (some, Inl{({==}, {==})}))))
    case False{}: Inl{(b, (k, (e, (some, Inl{({==}, {==})}))))}

# with no cell at all: new cells and old ones that are not there, but would fit
def Shows(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +h: Nat) -> Data:
  Hp.Ex(Spots(), new => Hp.Ex(Spots(), old => Gc.And(Hp.Live(y, q, max, Hp.Regs.at(r, h), g, new, old), Stop(Hp.Regs.is_small(y, r), r, h, new, old))))

def some.sub(+a: Nat, +b: Nat, +lt: Gc.Le(1n+a, b)) -> Gc.And(Gc.Le(1n, Nat.sub(b, a)), {Nat.add(Nat.sub(b, a), a) == b : Nat}):
  +e = {K.le.sub(a, b, K.le.trans(a, 1n+a, b, L.le.up(1n, a), lt)) : {Nat.add(a, Nat.sub(b, a)) == b : Nat}}
  (L.lin([a, b, Nat.sub(b, a)], L.C{1n}, L.V{2n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.P{L.V{0n}, L.V{2n}}}], (lt, (L.eq.le(b, Nat.add(a, Nat.sub(b, a)), e), Unit{})), {==}), Equal.trans(Nat, Nat.add(Nat.sub(b, a), a), Nat.add(a, Nat.sub(b, a)), b, K.add.comm(Nat.sub(b, a), a), e))

# the registers r, where hp is h
def Fits(+y: Rt.Layout, +r: Gc.Regs, +h: Nat, +small: Bool) -> Data:
  Hp.Ex(Spots(), new => Hp.Ex(Spots(), old => Gc.And(Gc.Regs.fit(y, Hp.Regs.at(r, h), new, old), Stop(small, r, h, new, old))))

def room.cell(k: Nat, +y: Rt.Layout, +hp: Nat, +h: Nat, +lim: Nat, +w1: Nt.Wd, +w2: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, le: Gc.Le(Rt.Layout.old(y), lim),
  +e1: {w1 == Nt.Wd.adr{Gc.Wd.place(w1)} : Nt.Wd}, +e2: {w2 == Nt.Wd.adr{Gc.Wd.place(w2)} : Nt.Wd}, +lo: Gc.Le(Rt.Layout.old(y), Gc.Wd.place(w1)), s: Gc.And(Gc.Le(1n, k), {Nat.add(k, Gc.Wd.place(w1)) == h : Nat}),
  last: Gc.And(Gc.Le(h, Nat.add(Rt.Layout.spare(y), lim)), Gc.Le(Nat.add(Rt.Layout.spare(y), lim), end))) -> Fits(y, Gc.Regs{hp, lim, w1, w2, top, full, end, next}, h, False{}):
  match k s:
    case 0n Tuple{no, _}: K.ff(Fits(y, Gc.Regs{hp, lim, w1, w2, top, full, end, next}, h, False{}), no)
    case 1n+(+n) Tuple{_, +e}:
      +b = Gc.Wd.place(w1)
      (Nil{}, ([Gc.Spot{b, 1n+n}, Gc.Spot{b, 0n}], (Inr{(le, ({==}, ((e1, (e2, (L.le.eq(1n+Nat.add(n, b), h, e), ({==}, (K.le.refl(b), lo))))), last)))}, Inl{(b, (1n+n, (e, (K.le.of_zero(n), Inl{({==}, {==})}))))})))

def room.of(t: Bool, +y: Rt.Layout, +hp: Nat, +h: Nat, +lim: Nat, +w1: Nt.Wd, +w2: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +lt: {Nat.is_lt(Gc.Wd.place(w1), h) == t : Bool}, le: Gc.Le(Rt.Layout.old(y), lim),
  +e1: {w1 == Nt.Wd.adr{Gc.Wd.place(w1)} : Nt.Wd}, +e2: {w2 == Nt.Wd.adr{Gc.Wd.place(w2)} : Nt.Wd}, +lo: Gc.Le(Rt.Layout.old(y), Gc.Wd.place(w1)), +up: Gc.Le(Gc.Wd.place(w1), h), last: Gc.And(Gc.Le(h, Nat.add(Rt.Layout.spare(y), lim)), Gc.Le(Nat.add(Rt.Layout.spare(y), lim), end))) ->
  Fits(y, Gc.Regs{hp, lim, w1, w2, top, full, end, next}, h, False{}):
  match t:
    case True{}:
      +b = Gc.Wd.place(w1)
      room.cell(Nat.sub(h, b), y, hp, h, lim, w1, w2, top, full, end, next, le, e1, e2, lo, some.sub(b, h, K.lt.le(b, h, lt)), last)
    case False{}:
      +b = Gc.Wd.place(w1)
      +eb = {L.le.anti(b, h, up, K.lt.not(b, h, lt)) : {b == h : Nat}}
      (Nil{}, ([Gc.Spot{h, 0n}], (Inr{(le, ({==}, ((e1, (e2, (eb, (K.le.refl(h), (%eb : Gc.Le(Rt.Layout.old(y), _); lo))))), last)))}, Inr{eb})))

def room.in(+y: Rt.Layout, +hp: Nat, +h: Nat, +lim: Nat, +w1: Nt.Wd, +w2: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, -new: Spots(), +old: Spots(), in: Gc.Regs.in_room(y, Gc.Regs{h, lim, w1, w2, top, full, end, next}, new, old)) ->
  Fits(y, Gc.Regs{hp, lim, w1, w2, top, full, end, next}, h, False{}):
  (le, (_, ((+e1, (+e2, a)), last))) = in
  +b = Gc.Wd.place(w1)
  +o = {Wr.aged.from(old, Rt.Layout.old(y), h, b, a) : Gc.And(Gc.Le(Rt.Layout.old(y), b), Gc.Le(b, h))}
  +lo = {L.fst(Gc.Le(Rt.Layout.old(y), b), Gc.Le(b, h), o) : Gc.Le(Rt.Layout.old(y), b)}
  +up = {L.snd(Gc.Le(Rt.Layout.old(y), b), Gc.Le(b, h), o) : Gc.Le(b, h)}
  room.of(Nat.is_lt(Gc.Wd.place(w1), h), y, hp, h, lim, w1, w2, top, full, end, next, {==}, le, e1, e2, lo, up, last)

def yard.cell(+y: Rt.Layout, +hp: Nat, +h: Nat, +lim: Nat, +w1: Nt.Wd, +w2: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, -new: Spots(), +old: Spots(), s: Gc.And(Gc.Le(1n, Nat.sub(h, Rt.Layout.start(y))), {Nat.add(Nat.sub(h, Rt.Layout.start(y)), Rt.Layout.start(y)) == h : Nat}),
  in: Gc.Regs.in_nursery(y, Gc.Regs{h, lim, w1, w2, top, full, end, next}, new, old)) -> Fits(y, Gc.Regs{hp, lim, w1, w2, top, full, end, next}, h, True{}):
  match s in:
    case Tuple{+some, +e} Tuple{el, Tuple{_, rest}}:
      +a = Rt.Layout.start(y)
      +k = Nat.sub(h, a)
      ([Gc.Spot{a, k}], (old, (Inl{(el, ((some, (L.le.eq(Nat.add(k, a), h, e), K.le.refl(a))), rest))}, (a, (k, (e, (some, Inl{({==}, {==})})))))))

def shows.of(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +h: Nat, +new: Spots(), +old: Spots(), live: Hp.Live(y, q, max, Hp.Regs.at(r, h), g, new, old), f: Fits(y, r, h, Hp.Regs.is_small(y, r))) -> Shows(y, q, max, r, g, h):
  match f:
    case Tuple{+new1, Tuple{+old1, Tuple{fit, s}}}:
      (new1, (old1, ((%Cs.at.at(r, h, h) : Hp.Live(y, q, max, _, g, new1, old1); Wr.live.at(y, q, max, Hp.Regs.at(r, h), g, new, old, h, new1, old1, live, (%Equal.sym(Gc.Regs, Hp.Regs.at(Hp.Regs.at(r, h), h), Hp.Regs.at(r, h), Cs.at.at(r, h, h)) : Gc.Regs.fit(y, _, new1, old1); fit))), s)))

def fits.of(+y: Rt.Layout, +fine: Gc.Layout.fine(y), r: Gc.Regs, +h: Nat, +new: Spots(), +old: Spots(), +some: Gc.Le(1n+Rt.Layout.start(y), h), f: Gc.Regs.fit(y, Hp.Regs.at(r, h), new, old)) -> Fits(y, r, h, Hp.Regs.is_small(y, r)):
  match r f:
    case Gc.Regs{+hp, +lim, +w1, +w2, +top, +full, +end, +next} Inl{+in}:
      %Equal.sym(Bool, Hp.Regs.is_small(y, Gc.Regs{hp, lim, w1, w2, top, full, end, next}), True{}, Wr.small.yes(y, Gc.Regs{h, lim, w1, w2, top, full, end, next}, new, old, in)) : Fits(y, Gc.Regs{hp, lim, w1, w2, top, full, end, next}, h, _)
      yard.cell(y, hp, h, lim, w1, w2, top, full, end, next, new, old, some.sub(Rt.Layout.start(y), h, some), in)
    case Gc.Regs{+hp, +lim, +w1, +w2, +top, +full, +end, +next} Inr{+in}:
      %Equal.sym(Bool, Hp.Regs.is_small(y, Gc.Regs{hp, lim, w1, w2, top, full, end, next}), False{}, Wr.small.no(y, fine, Gc.Regs{h, lim, w1, w2, top, full, end, next}, new, old, in)) : Fits(y, Gc.Regs{hp, lim, w1, w2, top, full, end, next}, h, _)
      room.in(y, hp, h, lim, w1, w2, top, full, end, next, new, old, in)

# FACT
def shows(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +h: Nat, +new: Spots(), +old: Spots(), +some: Gc.Le(1n+Rt.Layout.start(y), h), +live: Hp.Live(y, q, max, Hp.Regs.at(r, h), g, new, old)) -> Shows(y, q, max, r, g, h):
  shows.of(y, q, max, r, g, h, new, old, live, fits.of(y, fine, r, h, new, old, some, Wr.live.fit(y, q, max, Hp.Regs.at(r, h), g, new, old, live)))
