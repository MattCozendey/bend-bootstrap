# The numbers of a lane that shows
# ================================
#
# all: where the lane stands, as bytes below 2^32 and in the memory of q pages, from the clauses of the state: its space fits, the order of its places, its pages, and that it is tight at its call.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Model/shared/memory.bend as Mm
import ./lanes_apart.bend as Ap
import ./lanes_enter_again.bend as Ea
import ./lanes_halt_numbers.bend as Hn
import ./lanes_home_goes_proof.bend as Hg
import ./lanes_make_numbers.bend as Mn
import ./lanes_now.bend as N
import ./lanes_shows_regs.bend as Re
import ./lanes_shows_tight.bend as Ti
import ./lanes_state.bend as S
import ./lanes_watch.bend as Wa

def Spots() -> Data:
  List<&2, Gc.Spot>

# what the state says of them
def Given(+y: Rt.Layout, +q: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots()) -> Data:
  Gc.And(Gc.And(S.Space.fit(y, S.Space{start, lim, base, old, Gc.Regs{hp, l, from, to, tp, full, en, next}, S.Lay{new, olds}}), Gc.And({Rt.Layout.spare(y) == 64n : Nat}, Gc.Le(964n, Rt.Layout.start(y)))),
    Gc.And(Gc.And(Gc.Le(base, start), Gc.Le(Nat.add(Rt.Layout.spare(y), lim), old)), Gc.And(Gc.And(Gc.Le(hp, l), Gc.Le(start, lim)), Gc.And(Gc.Le(q, U32.to_nat(65535)), Ap.Within(S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, l, from, to, tp, full, en, next}, S.Lay{new, olds}}), 0n, Mn.T(13n, q))))))

# what follows. fr: the place of the register from
def All(+q: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +tp: Nat, +en: Nat) -> Data:
  Gc.And(Gc.And({from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, Gc.And(Gc.Le(Gc.Wd.place(from), en), Gc.And(Gc.Le(964n, base), Gc.Le(base, hp)))),
    Gc.And(Gc.And(Gc.Le(Nat.add(48n, hp), Mn.T(13n, q)), Gc.And(Gc.Le(tp, en), Gc.Le(old, en))), Gc.And(Gc.Le(en, Mn.T(13n, q)), Gc.Le(Nat.add(64n, l), en))))

def end.in(+y: Rt.Layout, +t: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +en: Nat, h: Gc.And(Gc.And(Gc.Le(0n, Nat.sub(base, S.Watch.words())), Gc.Le(Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), t)), Gc.And(Gc.And(Gc.Le(0n, start), Gc.Le(Nat.add(Nat.sub(Nat.add(Rt.Layout.spare(y), lim), start), start), t)), Gc.And(Gc.And(Gc.Le(0n, old), Gc.Le(Nat.add(Nat.sub(en, old), old), t)), Unit)))) -> Gc.Le(en, t):
  (_, (_, ((_, x), _))) = h
  K.le.trans(en, Nat.add(Nat.sub(en, old), old), t, Ap.end.up(old, en), x)

def room(+t: Nat, +hp: Nat, +l: Nat, +en: Nat, +a: Gc.Le(hp, l), +b: Gc.Le(Nat.add(64n, l), en), +c: Gc.Le(en, t)) -> Gc.Le(Nat.add(48n, hp), t):
  Li.le([hp, l, en, t], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{64n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}], Li.E.a{Li.E.k{48n}, Li.E.v{0n}}, Li.E.v{3n}, (a, (b, (c, Unit{}))), {==})

def spare(+y: Rt.Layout, +x: Nat, +z: Nat, +e: {Rt.Layout.spare(y) == 64n : Nat}, h: Gc.Le(Nat.add(Rt.Layout.spare(y), x), z)) -> Gc.Le(Nat.add(64n, x), z):
  %e : Gc.Le(Nat.add(_, x), z)
  h

# LEMMA
def all(+y: Rt.Layout, +q: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), h: Given(y, q, start, lim, base, old, hp, l, from, to, tp, full, en, next, new, olds)) -> All(q, start, lim, base, old, hp, l, from, tp, en):
  match h:
    case Tuple{Tuple{Tuple{+sb, Inl{Tuple{+e, Tuple{+ft, Tuple{_, Tuple{Tuple{+fe, Tuple{+te, +ag}}, +ht}}}}}}, Tuple{+ly, +sy}}, Tuple{Tuple{+bs, +so}, Tuple{Tuple{+ti, +sl}, Tuple{_, +wi}}}}:
      +t = Mn.T(13n, q)
      +ot = {Ap.aged.le(olds, old, tp, Gc.Wd.place(from), ag) : Gc.Le(old, tp)}
      +et = {end.in(y, t, start, lim, base, old, en, wi) : Gc.Le(en, t)}
      +oe = {K.le.trans(old, tp, en, ot, ht) : Gc.Le(old, en)}
      +le = {(%Equal.sym(Nat, l, lim, e) : Gc.Le(Nat.add(64n, _), en); K.le.trans(Nat.add(64n, lim), old, en, spare(y, lim, old, ly, so), oe)) : Gc.Le(Nat.add(64n, l), en)}
      ((fe, (K.le.trans(Gc.Wd.place(from), tp, en, Hg.young(olds, old, tp, Gc.Wd.place(from), ag), ht), (K.le.trans(964n, Rt.Layout.start(y), base, sy, sb), K.le.trans(base, start, hp, bs, Ap.fit.le(new, start, hp, ft))))), ((room(t, hp, l, en, ti, le, et), (ht, oe)), (et, le)))
    case Tuple{Tuple{Tuple{+sb, Inr{Tuple{_, Tuple{_, Tuple{+ol, Tuple{_, Tuple{Tuple{+fe, Tuple{+te, +ag}}, Tuple{+hl, Tuple{+ln, +ht}}}}}}}}}, Tuple{+ly, +sy}}, Tuple{Tuple{+bs, +so}, Tuple{Tuple{+ti, +sl}, Tuple{_, +wi}}}}:
      +t = Mn.T(13n, q)
      +oh = {Ap.aged.le(olds, old, hp, Gc.Wd.place(from), ag) : Gc.Le(old, hp)}
      +et = {end.in(y, t, start, lim, base, old, en, wi) : Gc.Le(en, t)}
      +le = {spare(y, l, en, ly, ln) : Gc.Le(Nat.add(64n, l), en)}
      +he = {K.le.trans(hp, l, en, ti, K.le.trans(l, Nat.add(64n, l), en, K.le.right(64n, l), le)) : Gc.Le(hp, en)}
      +lo = {K.le.trans(lim, Nat.add(64n, lim), old, K.le.right(64n, lim), spare(y, lim, old, ly, so)) : Gc.Le(lim, old)}
      ((fe, (K.le.trans(Gc.Wd.place(from), hp, en, Hg.young(olds, old, hp, Gc.Wd.place(from), ag), he), (K.le.trans(964n, Rt.Layout.start(y), base, sy, sb), K.le.trans(base, start, hp, bs, K.le.trans(start, lim, hp, sl, K.le.trans(lim, old, hp, lo, oh)))))), ((room(t, hp, l, en, ti, le, et), (ht, K.le.trans(old, hp, en, oh, he))), (et, le)))

# A place in the memory is a number of bytes below 2^32
def near(+q: Nat, +x: Nat, +h: Gc.Le(q, U32.to_nat(65535)), +l: Gc.Le(x, Mn.T(13n, q))) -> Mn.Near(x):
  K.le.trans(x, Mn.T(13n, q), Mn.T(13n, U32.to_nat(65535)), l, Dou.times2.le(13n, q, U32.to_nat(65535), h))

def nears.of(+y: Rt.Layout, +q: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +tp: Nat, +en: Nat, +ql: Gc.Le(q, U32.to_nat(65535)), +ly: {Rt.Layout.spare(y) == 64n : Nat}, +bs: Gc.Le(base, start), +sl: Gc.Le(start, lim), +so: Gc.Le(Nat.add(Rt.Layout.spare(y), lim), old), a: All(q, start, lim, base, old, hp, l, from, tp, en)) -> Re.Nears(hp, l, old, Gc.Wd.place(from), tp, en, start, lim, base):
  ((_, (+fr, _)), ((+hh, (+te, +oe)), (+et, +le))) = a
  +t = Mn.T(13n, q)
  +ot = {K.le.trans(old, en, t, oe, et) : Gc.Le(old, t)}
  +lt = {K.le.trans(lim, old, t, K.le.trans(lim, Nat.add(64n, lim), old, K.le.right(64n, lim), spare(y, lim, old, ly, so)), ot) : Gc.Le(lim, t)}
  +st = {K.le.trans(start, lim, t, sl, lt) : Gc.Le(start, t)}
  ((near(q, hp, ql, K.le.trans(hp, Nat.add(48n, hp), t, K.le.right(48n, hp), hh)), (near(q, l, ql, K.le.trans(l, Nat.add(64n, l), t, K.le.right(64n, l), K.le.trans(Nat.add(64n, l), en, t, le, et))), (near(q, old, ql, ot), (near(q, Gc.Wd.place(from), ql, K.le.trans(Gc.Wd.place(from), en, t, fr, et)), near(q, tp, ql, K.le.trans(tp, en, t, te, et)))))),
    (near(q, en, ql, et), (near(q, start, ql, st), (near(q, lim, ql, lt), near(q, base, ql, K.le.trans(base, start, t, bs, st))))))

# LEMMA
def nears(+y: Rt.Layout, +q: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +h: Given(y, q, start, lim, base, old, hp, l, from, to, tp, full, en, next, new, olds)) -> Re.Nears(hp, l, old, Gc.Wd.place(from), tp, en, start, lim, base):
  match h:
    case Tuple{Tuple{+f, Tuple{+ly, +sy}}, Tuple{Tuple{+bs, +so}, Tuple{Tuple{+ti, +sl}, Tuple{+ql, +wi}}}}:
      nears.of(y, q, start, lim, base, old, hp, l, from, tp, en, ql, ly, bs, sl, so, all(y, q, start, lim, base, old, hp, l, from, to, tp, full, en, next, new, olds, ((f, (ly, sy)), ((bs, so), ((ti, sl), (ql, wi))))))

def inn.of(b: Bool, +hp: Nat, +l: Nat, +start: Nat, +lim: Nat, +ti: Gc.Le(hp, l), +sl: Gc.Le(start, lim), +e: {Nat.is_eq(l, lim) == b : Bool}) -> Ti.Inn(b, hp, start, lim):
  match b:
    case True{}:
      %K.eq.nat(l, lim, e) : Gc.Le(hp, _)
      ti
    case False{}:
      sl

# LEMMA. Whether the lane is in its nursery
def inn(+hp: Nat, +l: Nat, +start: Nat, +lim: Nat, +ti: Gc.Le(hp, l), +sl: Gc.Le(start, lim), +hl: Mn.Near(l), +hm: Mn.Near(lim)) -> Ti.Inn(U32.is_eq(S.Bytes(l), S.Bytes(lim)), hp, start, lim):
  %Equal.sym(Bool, U32.is_eq(S.Bytes(l), S.Bytes(lim)), Nat.is_eq(l, lim), Hn.eq.bytes(l, lim, hl, hm)) : Ti.Inn(_, hp, start, lim)
  inn.of(Nat.is_eq(l, lim), hp, l, start, lim, ti, sl, {==})
