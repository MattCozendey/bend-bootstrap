# The deal of a dispatch: what does not depend on the state
# =========================================================
#
# A deal of ../../Machine/proofs/dispatch_deal.bend has control, the program, the arrays and places of the memory (Shaped). For each deal of this form: nobody writes the word 1, each lane may read the size of a slice, so a lane that takes no
# part stays in it (LAW out), and it is fine when the places are apart. What is left of Deal.law of ./lanes_stay_one.bend is the places: Rel says how they come from the state, and Places.law that they do.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/cuts.bend as Cu
import ../../Machine/proofs/control.bend as Ct
import ../../Machine/proofs/dispatch_deal.bend as Dd
import ../../Machine/proofs/deal_word.bend as Dw
import ../../Machine/proofs/together_seq.bend as Sq
import ../../Machine/proofs/lane_spots.bend as Sp
import ../../Machine/proofs/width_touched.bend as Wi
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_main_proof.bend as Mp
import ./lanes_stay_one.bend as So

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# the bank that the dispatch reads
def Bank(t: N.Turn) -> Bool:
  match t:
    case N.Turn{_, _, _, r, _, _}:
      U32.is_eq(N.Other(r), 1)

def Cuts(+t: N.Turn, +code: Nat, +arr: Nat, +xs: Dd.Places()) -> Cu.Cuts():
  Dd.Cuts(M.Turn.two(t), Bank(t), Gr.U(M.Turn.w(t)), code, arr, xs)

# the words of the program and of the arrays
def Code(+bs: Mm.Buffers) -> Nat:
  U32.to_nat(Maybe.default(&2, U32, W.Size(bs, 3), 0))

def Arrays(+bs: Mm.Buffers) -> Nat:
  U32.to_nat(Maybe.default(&2, U32, W.Size(bs, 2), 0))

# the form of the deal. The program has the five words before its code
def Shaped(+t: N.Turn, +code: Nat, +arr: Nat, +xs: Dd.Places(), +ds: D.Deals()) -> Data:
  Gc.And({ds == Cu.Dealt(Cuts(t, code, arr, xs)) : D.Deals()}, Gc.Le(5n, code))

# how the places come from the state
def Rel() -> Type:
  N.Turn -> Nat -> S.All -> Mm.Buffers -> Dd.Places() -> Data

def Of(-R: Rel()) -> So.Rel():
  +t => +w0 => +a => +bs => +ds => Hp.Ex(Dd.Places(), xs => Gc.And(Shaped(t, Code(bs), Arrays(bs), xs, ds), R(t)(w0)(a)(N.Started(M.Turn.two(t), bs))(xs)))

# The word that all lanes read
# ----------------------------

def give(m: Bool, f: Bool, +d: D.Deal, +xs: Zo.Zones(), +t: T.Touch, h: Yes(Zo.Zones.have(xs, t))) -> Yes(Zo.Zones.have(D.Give(m, f, d, xs), t)):
  match m f:
    case True{} _:
      Bo.or.r(Zo.Zone.has(D.Deal.zone(d, True{}), t), Zo.Zones.have(xs, t), h)
    case False{} True{}:
      Bo.or.r(Zo.Zone.has(D.Deal.zone(d, False{}), t), Zo.Zones.have(xs, t), h)
    case False{} False{}:
      h

def behind(ds: D.Deals(), +es: D.Deals(), +l: Nat, +t: T.Touch, +h: Yes(Zo.Zones.have(D.Zones(l, es), t))) -> Yes(Zo.Zones.have(D.Zones(l, List.append(&2, D.Deal, ds, es)), t)):
  match ds:
    case Nil{}:
      h
    case Con{+d, +rest}:
      give(Nat.is_eq(D.Deal.who(d), 1n+l), Nat.is_eq(D.Deal.who(d), 0n), d, D.Zones(l, List.append(&2, D.Deal, rest, es)), t, behind(rest, es, l, t, h))

def in.code(+code: Nat, h: Gc.Le(5n, code)) -> Yes(Zo.Zone.has(Zo.Zone{False{}, 3, 0n, code}, Wi.Size4())):
  K.le.lt(4n, code, h)

# LEMMA
def size4(+t: N.Turn, +code: Nat, +arr: Nat, +xs: Dd.Places(), +l: Nat, +h: Gc.Le(5n, code)) -> Wi.Has(D.Zones(l, Cu.Dealt(Cuts(t, code, arr, xs)))):
  behind(Ct.Row(Ct.Control(M.Turn.two(t), Bank(t), Gr.U(M.Turn.w(t))), 0, 0n), Con{D.Deal{3, 0n, code, 0n}, Con{D.Deal{2, 0n, arr, 1n}, Cu.Dealt(Dd.Mem(xs))}}, l, Wi.Size4(),
    Bo.or.l(Zo.Zone.has(Zo.Zone{False{}, 3, 0n, code}, Wi.Size4()), Zo.Zones.have(D.Zones(l, Con{D.Deal{2, 0n, arr, 1n}, Cu.Dealt(Dd.Mem(xs))}), Wi.Size4()), in.code(code, h)))

# A lane that takes no part
# -------------------------

def out.of(+n: Nat, +size: U32, +k: Nat, +two: Nat, +w: Nat, +l: Nat, +u: Mm.Buffers, +zs: Zo.Zones(), +z: Wi.Has(zs), +hw: Gc.Le(w, l), +hl: Gc.Le(1n+l, n), f: M.Fits(M.Disp{n, size, k}, two, w, u)) -> Zo.Inside(So.Touched(M.Disp{n, size, k}, l, u), zs):
  match f:
    case (e, ((p1, (_, fn)), (_, (room, (code, _))))):
      Wi.rest(n, size, two, u, l, k, zs, z, (%e : Li.Le(_, l); hw), hl, K.le.trans(1n, 1n+l, n, K.le.of_zero(l), hl), fn, room, code)

def out.at(+two: Nat, +w: Nat, d: M.Disp, +l: Nat, +u: Mm.Buffers, +zs: Zo.Zones(), +z: Wi.Has(zs), +hw: Gc.Le(w, l), hl: Gc.Le(1n+l, M.Disp.n(d)), f: M.Fits(d, two, w, u)) -> Zo.Inside(So.Touched(d, l, u), zs):
  match d hl f:
    case M.Disp{+n, +size, +k} +hl f:
      out.of(n, size, k, two, w, l, u, zs, z, hw, hl, f)

def has(+t: N.Turn, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +ds: D.Deals(), -R: Rel(), +l: Nat, h: Of(R)(t)(w0)(a)(bs)(ds)) -> Wi.Has(D.Zones(l, ds)):
  (+xs, ((+e, +c), _)) = h
  +code = Code(bs)
  +arr = Arrays(bs)
  %Equal.sym(D.Deals(), ds, Cu.Dealt(Cuts(t, code, arr, xs)), e) : Wi.Has(D.Zones(l, _))
  size4(t, code, arr, xs, l, c)

def of.start(+t: N.Turn, +d: M.Disp, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +ds: D.Deals(), -Of: So.Rel(), s: So.Start(t, d, w0, a, bs, ds, Of)) -> Of(t)(w0)(a)(bs)(ds):
  (_, (_, o)) = s
  o

# LAW
def out(-R: Rel()) -> So.Out.law(Of(R)):
  +t => +d => +l => +w0 => +a => +bs => +u => +ds => +le => +lt => s => f => out.at(M.Turn.two(t), M.Turn.w(t), d, l, u, D.Zones(l, ds), has(t, w0, a, bs, ds, R, l, of.start(t, d, w0, a, bs, ds, Of(R), s)), le, lt, f)

# The deal
# --------

# LAW, open. The places of the memory, with who may write each part: they are apart, and Rel holds of them
def Places.law(-R: Rel()) -> Type:
  @+t: N.Turn -> @+d: M.Disp -> @+w0: Nat -> @+a: S.All -> @+bs: Mm.Buffers -> Mp.Fits(t, d, bs) -> M.Answered(M.Turn.two(t), bs) -> N.Within(t, 0n, w0, a, N.Started(M.Turn.two(t), bs)) ->
    Sigma<&2, &2, Dd.Places(), xs => Gc.And(Gc.And(Gc.Le(5n, Code(bs)), Gc.And(Dd.Full(xs), Yes(Sp.Spots.are_apart(Dd.Spots(xs))))), R(t)(w0)(a)(N.Started(M.Turn.two(t), bs))(xs))>

def deal.of(+t: N.Turn, +d: M.Disp, +w0: Nat, +a: S.All, +bs: Mm.Buffers, -R: Rel(), +f: Mp.Fits(t, d, bs), +y: M.Answered(M.Turn.two(t), bs), +h: N.Within(t, 0n, w0, a, N.Started(M.Turn.two(t), bs)),
  k: Sigma<&2, &2, Dd.Places(), xs => Gc.And(Gc.And(Gc.Le(5n, Code(bs)), Gc.And(Dd.Full(xs), Yes(Sp.Spots.are_apart(Dd.Spots(xs))))), R(t)(w0)(a)(N.Started(M.Turn.two(t), bs))(xs))>) ->
    Sigma<&2, &2, D.Deals(), ds => Gc.And(So.Start(t, d, w0, a, bs, ds, Of(R)), Sq.Nobody(M.Disp.n(d), 0n, ds, 0, 1))>:
  (+xs, ((+c, (full, apart)), r)) = k
  +code = Code(bs)
  +arr = Arrays(bs)
  (Cu.Dealt(Cuts(t, code, arr, xs)), (((f, (y, h)), (Cu.fine(Cuts(t, code, arr, xs), Dd.fine(M.Turn.two(t), Bank(t), Gr.U(M.Turn.w(t)), code, arr, xs, full, apart)), (xs, (({==}, c), r)))), Dw.lanes(M.Disp.n(d), 0n, M.Turn.two(t), Bank(t), Gr.U(M.Turn.w(t)), code, arr, xs)))

# LAW
def deal(-R: Rel(), places: Places.law(R)) -> So.Deal.law(Of(R)):
  +t => +d => +w0 => +a => +bs => +f => +y => +h => deal.of(t, d, w0, a, bs, R, f, y, h, places(t)(d)(w0)(a)(bs)(f)(y)(h))
