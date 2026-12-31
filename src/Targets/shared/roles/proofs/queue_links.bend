# roles: a call that waits leads to the next one
# ==============================================
#
# Fun.submit (../worker.bend) writes only the state of the last call that waits. So its value stays.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_free.bend as Fe
import ./talk_held.bend as H
import ./talk_slots.bend as Ts
import ./queue_facts.bend as Qf

def Full(+n: Nat, +w: Nt.Wd) -> T.Slot():
  Some{T.Full{n, w}}

# the state n for the slot i, whose first one is at s
def Stated(+m: T.Mem(), +i: Nat, +s: Nat, +n: Nat) -> T.Mem():
  Nt.Wds.set(m, Nat.add(i, s), Nt.Wd.num{1n+n})

def first.in(+x: T.Slot(), +t: Nat, +w: Nt.Wd, +n: Nat, +m: T.Mem(), +s: Nat, +v: Nat, +e: {x == Full(t, w) : T.Slot()}, +ne: {Nat.is_eq(s, v) == False{} : Bool}, h: T.Slot.in(x, m, s, v)) -> T.Slot.in(Full(n, w), Nt.Wds.set(m, s, Nt.Wd.num{1n+n}), s, v):
  (Me.get.same(m, s, Nt.Wd.num{1n+n}), Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m, s, Nt.Wd.num{1n+n}), v), Nt.Mem.get(m, v), w, Me.get.other(m, s, v, Nt.Wd.num{1n+n}, ne), R.value.of(x, t, w, m, s, v, e, h)))

def has.link(xs: T.Slots(), i: Nat, +t: Nat, +w: Nt.Wd, +n: Nat, +m: T.Mem(), +s: Nat, +v: Nat, +e: {T.At(xs, i) == Full(t, w) : T.Slot()}, +sep: Gc.Le(Nat.add(T.Len(xs), s), v), h: T.Has(xs, m, s, v)) -> T.Has(T.Put(xs, i, Full(n, w)), Stated(m, i, s, n), s, v):
  match xs i e sep h:
    case Nil{} +i1 e1 _ _: K.none.some(T.Full, T.Has(T.Put(Nil{}, i1, Full(n, w)), Stated(m, i1, s, n), s, v), T.Full{t, w}, e1)
    case Con{+x, +rest} 0n +e1 +sep1 Tuple{a, b}:
      +lt = {L.lin([T.Len(rest), s, v], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (sep1, Unit{}), {==}) : Gc.Le(1n+s, v)}
      (first.in(x, t, w, n, m, s, v, e1, Me.ne.lt(s, v, lt), a),
        T.has.keep(rest, m, s, Nt.Wd.num{1n+n}, 1n+s, 1n+v, Inl{K.le.refl(1n+s)}, Inl{K.le.trans(1n+s, v, 1n+v, lt, L.le.up(1n, v))}, b))
    case Con{+x, +rest} 1n+(+p) +e1 +sep1 Tuple{a, b}:
      +b1 = {1n+Nat.add(p, s) : Nat}
      +lt = {L.lin([T.Len(rest), s, v, p], L.P{L.C{2n}, L.P{L.V{3n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{0n}}], (sep1, (R.full.in(rest, p, T.Full{t, w}, e1), Unit{})), {==}) : Gc.Le(1n+b1, v)}
      (T.slot.keep(x, m, b1, Nt.Wd.num{1n+n}, s, v, Me.ne.gt(b1, s, L.lin([p, s], L.P{L.C{1n}, L.V{1n}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==})), Me.ne.lt(b1, v, lt), a),
        (%K.add.succ(p, s) : T.Has(T.Put(rest, p, Full(n, w)), Nt.Wds.set(m, _, Nt.Wd.num{1n+n}), 1n+s, 1n+v);
          has.link(rest, p, t, w, n, m, 1n+s, 1n+v, e1, L.lin([T.Len(rest), s, v], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.V{2n}}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (sep1, Unit{}), {==}), b)))

def gaps.link(xs: T.Slots(), i: Nat, +t: Nat, +w: Nt.Wd, +n: Nat, +m: T.Mem(), +v: Nat, +e: {T.At(xs, i) == Full(t, w) : T.Slot()}, h: H.Gaps(xs, m, v)) -> H.Gaps(T.Put(xs, i, Full(n, w)), m, v):
  match xs i e h:
    case Nil{} +i1 e1 _: K.none.some(T.Full, H.Gaps(T.Put(Nil{}, i1, Full(n, w)), m, v), T.Full{t, w}, e1)
    case Con{+x, +rest} 0n _ h1: K.p2.snd(Ts.Gap(x, m, v), H.Gaps(rest, m, 1n+v), Ts.gaps.of(x, rest, m, v, h1))
    case Con{+x, +rest} 1n+(+p) +e1 +h1:
      +g = Ts.gaps.of(x, rest, m, v, h1)
      Ts.gaps.con(x, T.Put(rest, p, Full(n, w)), m, v, K.p2.fst(Ts.Gap(x, m, v), H.Gaps(rest, m, 1n+v), g), gaps.link(rest, p, t, w, n, m, 1n+v, e1, K.p2.snd(Ts.Gap(x, m, v), H.Gaps(rest, m, 1n+v), g)))

def held.link(s: Ts.X(), +t: Nat, +w: Nt.Wd, +n: Nat, +m: T.Mem(), +new: Ts.Spots(), +old: Ts.Spots(), h: H.Seen.held(s, Full(t, w), m, new, old)) -> H.Seen.held(Qf.Relink(s, n), Full(n, w), m, new, old):
  match s h:
    case Some{H.Seen{_, _}} Tuple{_, more}: ({==}, more)
    case None{} e: e

# FACT: the slot i, which is not free, gets the state n
def table.link(+ss: H.Seens(), +xs: T.Slots(), +m: T.Mem(), +new: Ts.Spots(), +old: Ts.Spots(), +a: Nat, +c: Nat, +i: Nat, +t: Nat, +w: Nt.Wd, +n: Nat, +lo: Gc.Le(32n, a), +low: Ts.Low(new, old, Nat.add(c, Nat.add(a, c))), +e: {T.At(xs, i) == Full(t, w) : T.Slot()},
  h: H.Table(ss, xs, m, new, old, a, c)) -> H.Table(Ts.Put(ss, i, Qf.Relink(H.Seens.at(ss, i), n)), T.Put(xs, i, Full(n, w)), Stated(m, i, a, n), new, old, a, c):
  match h:
    case Tuple{Tuple{+hu, Tuple{+hc, hs}}, Tuple{g, +d}}:
      +b = {Nat.add(i, a) : Nat}
      +y = {Nt.Wd.num{1n+n} : Nt.Wd}
      +l = T.Len(xs)
      +il = {R.full.in(xs, i, T.Full{t, w}, e) : Gc.Le(1n+i, l)}
      +lb = {R.past.state(i, a, lo) : Gc.Le(32n, b)}
      +up = {L.lin([i, a, c, l], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.V{1n}, L.V{2n}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{3n}}, L.F{L.V{3n}, L.V{2n}}], (il, (hc, Unit{})), {==}) : Gc.Le(1n+b, Nat.add(a, c))}
      +el = {T.len.set(xs, i, Full(n, w), il) : {T.Len(T.Put(xs, i, Full(n, w))) == l : Nat}}
      ((((%Equal.sym(Nat, T.Len(T.Put(xs, i, Full(n, w))), l, el) : T.Used(Stated(m, i, a, n), _); R.used.keep(m, b, y, l, lb, hu)),
          ((%Equal.sym(Nat, T.Len(T.Put(xs, i, Full(n, w))), l, el) : Gc.Le(_, c); hc),
            has.link(xs, i, t, w, n, m, a, Nat.add(a, c), e, L.lin([l, a, c], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{1n}, L.V{2n}}, [L.F{L.V{0n}, L.V{2n}}], (hc, Unit{}), {==}), hs)))),
        (Ts.gaps.keep(T.Put(xs, i, Full(n, w)), m, b, y, Nat.add(a, c), Inl{up}, gaps.link(xs, i, t, w, n, m, Nat.add(a, c), e, g)),
          Ts.held.keep(Ts.Put(ss, i, Qf.Relink(H.Seens.at(ss, i), n)), T.Put(xs, i, Full(n, w)), m, new, old, Stated(m, i, a, n), new, old,
            Ts.quiet(m, new, old, Nat.add(c, Nat.add(a, c)), b, y, K.le.trans(4n, 32n, b, {==}, lb), K.le.trans(1n+b, Nat.add(a, c), Nat.add(c, Nat.add(a, c)), up, L.le.up(c, Nat.add(a, c))), low),
            Ts.held.put(ss, xs, i, Qf.Relink(H.Seens.at(ss, i), n), Full(n, w), m, new, old, held.link(H.Seens.at(ss, i), t, w, n, m, new, old, (%e : H.Seen.held(H.Seens.at(ss, i), _, m, new, old); Ts.held.at(ss, xs, i, m, new, old, d))), d))))
