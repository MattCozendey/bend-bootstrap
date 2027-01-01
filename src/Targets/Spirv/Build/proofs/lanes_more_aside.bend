# The flags of a frame are no words of the records
# ================================================
#
# aside: a cell of the lane, a shown cell or the bottom frame starts before the free memory of the lane, or 48 words behind it at least. The eight records have 48 words at most.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Gw
import ../../Machine/proofs/passes_count.bend as Pc
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_watch.bend as Wa
import ./lanes_chain.bend as Ch
import ./lanes_records.bend as Rs
import ./lanes_more_head.bend as Hd

# a is before hp, or 48 words behind it
def Off(+a: Nat, +hp: Nat) -> Data:
  Gc.Alt(Gc.Le(1n+a, hp), Gc.Le(Nat.add(48n, hp), a))

def has.apart(ps: H.Spots(), +ls: H.Spots(), +a: Nat, +n: Nat, c: Ap.Apart(ps, ls), h: Gc.Spots.has(ps, a, n)) -> Hp.Spots.apart(ls, a, n):
  match ps c h:
    case Nil{} _ z:
      Empty.absurd(Hp.Spots.apart(ls, a, n), z)
    case Con{Gc.Spot{+b, +k}, +rest} Tuple{x, _} Inl{Tuple{+e, +q}}:
      %e : Hp.Spots.apart(ls, _, n)
      %q : Hp.Spots.apart(ls, b, _)
      x
    case Con{Gc.Spot{+b, +k}, +rest} Tuple{_, x} Inr{r}:
      has.apart(rest, ls, a, n, x, r)

def less(+a: Nat, +n: Nat, +x: Nat, +some: Gc.Le(1n, n), +h: Gc.Le(Nat.add(n, a), x)) -> Gc.Le(1n+a, x):
  Li.le([a, n, x], [Li.Two{Li.E.k{1n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (some, (h, Unit{})), {==})

# behind a span from lo to hi, when hi is 48 words behind hp
def behind(+a: Nat, +lo: Nat, +hi: Nat, +hp: Nat, +h: Gc.Le(Nat.add(Nat.sub(hi, lo), lo), a), +l: Gc.Le(Nat.add(48n, hp), hi)) -> Gc.Le(Nat.add(48n, hp), a):
  K.le.trans(Nat.add(48n, hp), hi, a, l, K.le.trans(hi, Nat.add(Nat.sub(hi, lo), lo), a, Ap.end.up(lo, hi), h))

def far(+hp: Nat, +lim: Nat, +sp: Nat, +e: {sp == 64n : Nat}, +t: Gc.Le(hp, lim)) -> Gc.Le(Nat.add(48n, hp), Nat.add(sp, lim)):
  %Equal.sym(Nat, sp, 64n, e) : Gc.Le(Nat.add(48n, hp), Nat.add(_, lim))
  Li.le([hp, lim], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.a{Li.E.k{48n}, Li.E.v{0n}}, Li.E.a{Li.E.k{64n}, Li.E.v{1n}}, (t, Unit{}), {==})

def span(+a: Nat, +n: Nat, +lo: Nat, +hi: Nat, +hp: Nat, +some: Gc.Le(1n, n), +st: Gc.Le(lo, hp), +l: Gc.Le(Nat.add(48n, hp), hi), h: Gc.Alt(Gc.Le(Nat.add(n, a), lo), Gc.Le(Nat.add(Nat.sub(hi, lo), lo), a))) -> Off(a, hp):
  match h:
    case Inl{x}:
      Inl{K.le.trans(1n+a, lo, hp, less(a, n, lo, some, x), st)}
    case Inr{x}:
      Inr{behind(a, lo, hi, hp, x, l)}

def bottom(+a: Nat, +hp: Nat, +h4: Gc.Le(4n, hp), e: {a == Rt.Bottom.frame() : Nat}) -> Off(a, hp):
  Inl{(%Equal.sym(Nat, a, Rt.Bottom.frame(), e) : Gc.Le(1n+_, hp); K.le.trans(1n+Rt.Bottom.frame(), 4n, hp, {==}, h4))}

# the three spans of a space
def middle(+a: Nat, +n: Nat, +lo: Nat, +hi: Nat, +hp: Nat, +b: Nat, +k: Nat, +ls: H.Spots(), +some: Gc.Le(1n, n), +st: Gc.Le(lo, hp), +l: Gc.Le(Nat.add(48n, hp), hi), h: Hp.Spots.apart(Con{Gc.Spot{b, k}, Con{Gc.Spot{lo, Nat.sub(hi, lo)}, ls}}, a, n)) -> Off(a, hp):
  (_, (x, _)) = h
  span(a, n, lo, hi, hp, some, st, l, x)

def last(+a: Nat, +n: Nat, +lo: Nat, +hi: Nat, +hp: Nat, +b: Nat, +k: Nat, +c: Nat, +j: Nat, +some: Gc.Le(1n, n), +st: Gc.Le(lo, hp), +l: Gc.Le(Nat.add(48n, hp), hi), h: Hp.Spots.apart([Gc.Spot{b, k}, Gc.Spot{c, j}, Gc.Spot{lo, Nat.sub(hi, lo)}], a, n)) -> Off(a, hp):
  (_, (_, (x, _))) = h
  span(a, n, lo, hi, hp, some, st, l, x)

def of(+y: Rt.Layout, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nt.Wd, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +shown: H.Spots(), +a: Nat, +n: Nat,
  +sp: {Rt.Layout.spare(y) == 64n : Nat}, +h4: Gc.Le(4n, hp), +ti: Gc.Le(hp, lr), +od: Gc.Le(Nat.add(Rt.Layout.spare(y), lim), old), +some: Gc.Le(1n, n), +ap: Ap.Apart(shown, S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, fr, to, tp, full, en, next}, S.Lay{new, olds}})),
  fit: S.Space.fit(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, fr, to, tp, full, en, next}, S.Lay{new, olds}}), h: Hd.Placed(new, olds, shown, a, n)) -> Off(a, hp):
  match fit h:
    case _ Inr{e}:
      bottom(a, hp, h4, e)
    case Tuple{_, Inl{Tuple{+el, Tuple{+fn, _}}}} Inl{Inl{x}}:
      Inl{less(a, n, hp, some, Gw.has.end(new, start, hp, a, n, fn, x))}
    case Tuple{_, Inl{Tuple{+el, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, fo}}, _}}}}}} Inl{Inr{Inl{x}}}:
      Inr{K.le.trans(Nat.add(48n, hp), Nat.add(Rt.Layout.spare(y), lim), a, far(hp, lim, Rt.Layout.spare(y), sp, (%el : Gc.Le(hp, _); ti)),
        K.le.trans(Nat.add(Rt.Layout.spare(y), lim), old, a, od, Wa.fst(Gc.Le(old, a), Gc.Le(Nat.add(n, a), tp), Gw.aged.has(olds, old, tp, Gc.Wd.place(fr), a, n, some, fo, x))))}
    case Tuple{_, Inl{Tuple{+el, Tuple{+fn, _}}}} Inl{Inr{Inr{x}}}:
      middle(a, n, start, Nat.add(Rt.Layout.spare(y), lim), hp, Nat.sub(base, S.Watch.words()), S.Watch.words(), [Gc.Spot{old, Nat.sub(en, old)}], some, Ap.fit.le(new, start, hp, fn), far(hp, lim, Rt.Layout.spare(y), sp, (%el : Gc.Le(hp, _); ti)), has.apart(shown, S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, fr, to, tp, full, en, next}, S.Lay{new, olds}}), a, n, ap, x))
    case Tuple{_, Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}}} Inl{Inl{x}}:
      Empty.absurd(Off(a, hp), (%e : Gc.Spots.has(_, a, n); x))
    case Tuple{_, Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, fo}}, _}}}}}}} Inl{Inr{Inl{x}}}:
      Inl{less(a, n, hp, some, Wa.snd(Gc.Le(old, a), Gc.Le(Nat.add(n, a), hp), Gw.aged.has(olds, old, hp, Gc.Wd.place(fr), a, n, some, fo, x)))}
    case Tuple{_, Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, fo}}, Tuple{_, Tuple{+te, _}}}}}}}}} Inl{Inr{Inr{x}}}:
      last(a, n, old, en, hp, Nat.sub(base, S.Watch.words()), S.Watch.words(), start, Nat.sub(Nat.add(Rt.Layout.spare(y), lim), start), some, Ap.aged.le(olds, old, hp, Gc.Wd.place(fr), fo),
        K.le.trans(Nat.add(48n, hp), Nat.add(Rt.Layout.spare(y), lr), en, far(hp, lr, Rt.Layout.spare(y), sp, ti), te), has.apart(shown, S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, fr, to, tp, full, en, next}, S.Lay{new, olds}}), a, n, ap, x))

# twice: the second half of the first word
def half(+a: Nat, +hp: Nat, +fa: Pc.Fits(Nat.add(Nat.double(a), 1n)), h: Off(a, hp)) -> Rs.Aside(Nat.add(Nat.double(a), 1n), hp):
  match h:
    case Inl{+l}:
      Inl{Li.le([a, hp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{1n}}}, Li.E.d{Li.E.v{1n}}, (l, (l, Unit{})), {==})}
    case Inr{+l}:
      Inr{(Li.le([a, hp], [Li.Two{Li.E.a{Li.E.k{48n}, Li.E.v{1n}}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{48n}, Li.E.v{1n}}, Li.E.v{0n}}], Li.E.d{Li.E.a{Li.E.k{48n}, Li.E.v{1n}}}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{1n}}, (l, (l, Unit{})), {==}), fa)}
