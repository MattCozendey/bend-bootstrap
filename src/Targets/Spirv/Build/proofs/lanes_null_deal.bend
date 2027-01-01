# A lane that ends where it is changes no word that the deal gives another lane
# ============================================================================
#
# The null end of ./lanes_null_land.bend writes only control, and there only words that its lane owns (./lanes_null_owner.bend). The deal of ./lanes_stay_deal.bend has no word of control behind the count words, and its zones are apart.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/control.bend as C
import ../../Machine/proofs/control_own.bend as Co
import ../../Machine/proofs/flow_rest.bend as Fr
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/banks_steps_text.bend as X
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/cuts.bend as Cu
import ../../Machine/proofs/dispatch_deal.bend as Dd
import ../../Machine/proofs/together_same.bend as Sa
import ../../Machine/proofs/together_seq.bend as Sq
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as Lane
import ./lanes_still_state.bend as As
import ./lanes_patch.bend as Pt
import ./lanes_null_counts.bend as Nc
import ./lanes_null_owner.bend as Ow
import ./lanes_null_land.bend as La
import ./lanes_null_cells.bend as Cn
import ./lanes_stay_deal.bend as De
import ./lanes_waits_on.bend as Wa

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Ahead(+two: Nat) -> Nat:
  Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n)

# Where the deal has words
# ------------------------

def Others(+b: U32) -> Data:
  Gc.Alt({b == 1 : U32}, Gc.Alt({b == 2 : U32}, {b == 3 : U32}))

def Reach(+m: Nat, +b: U32, +a: Nat, +n: Nat) -> Data:
  Gc.Alt(Gc.And({b == 0 : U32}, Gc.Le(Nat.add(a, n), m)), Others(b))

def All(ds: D.Deals(), +m: Nat) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{D.Deal{+b, +a, +n, _}, rest}:
      Gc.And(Reach(m, b, a, n), All(rest, m))

def Spot(+m: Nat, +b: U32, +i: U32) -> Data:
  Gc.Alt(Gc.And({b == 0 : U32}, Yes(Nat.is_lt(U32.to_nat(i), m))), Others(b))

def spot.by(+m: Nat, +b: U32, +a: Nat, +n: Nat, +i: U32, r: Reach(m, b, a, n), +k: Yes(Nat.is_lt(U32.to_nat(i), Nat.add(a, n)))) -> Spot(m, b, i):
  match r:
    case Inl{Tuple{+z, +l}}:
      Inl{(z, K.le.lt(U32.to_nat(i), m, K.le.trans(1n+U32.to_nat(i), Nat.add(a, n), m, K.lt.le(U32.to_nat(i), Nat.add(a, n), k), l)))}
    case Inr{o}:
      Inr{o}

def spot.zone(+m: Nat, +b: U32, +a: Nat, +n: Nat, +w: Bool, +v: Bool, +c: U32, +i: U32, r: Reach(m, b, a, n), +h: Yes(Zo.Zone.has(Zo.Zone{w, b, a, n}, T.Touch{v, c, i}))) -> Spot(m, c, i):
  +j = {U32.to_nat(i) : Nat}
  +e = {No.eq.of(c, b, K.and.l(U32.is_eq(c, b), (Bool.not(v) || w) && (Nat.is_le(a, j) && Nat.is_lt(j, Nat.add(a, n))), h)) : {c == b : U32}}
  %Equal.sym(U32, c, b, e) : Spot(m, _, i)
  spot.by(m, b, a, n, i, r, K.and.r(Nat.is_le(a, j), Nat.is_lt(j, Nat.add(a, n)), K.and.r(Bool.not(v) || w, Nat.is_le(a, j) && Nat.is_lt(j, Nat.add(a, n)), K.and.r(U32.is_eq(c, b), (Bool.not(v) || w) && (Nat.is_le(a, j) && Nat.is_lt(j, Nat.add(a, n))), h))))

def spot.give(mine: Bool, free: Bool, +m: Nat, +b: U32, +a: Nat, +n: Nat, +who: Nat, +xs: Zo.Zones(), +v: Bool, +c: U32, +i: U32, +r: Reach(m, b, a, n), h: Yes(Zo.Zones.have(D.Give(mine, free, D.Deal{b, a, n, who}, xs), T.Touch{v, c, i})), go: @g: Yes(Zo.Zones.have(xs, T.Touch{v, c, i})) -> Spot(m, c, i)) -> Spot(m, c, i):
  match mine free:
    case True{} _:
      Bo.or.case(Zo.Zone.has(Zo.Zone{True{}, b, a, n}, T.Touch{v, c, i}), Zo.Zones.have(xs, T.Touch{v, c, i}), Spot(m, c, i), h, g => spot.zone(m, b, a, n, True{}, v, c, i, r, g), go)
    case False{} True{}:
      Bo.or.case(Zo.Zone.has(Zo.Zone{False{}, b, a, n}, T.Touch{v, c, i}), Zo.Zones.have(xs, T.Touch{v, c, i}), Spot(m, c, i), h, g => spot.zone(m, b, a, n, False{}, v, c, i, r, g), go)
    case False{} False{}:
      go(h)

def spot(ds: D.Deals(), +l: Nat, +m: Nat, +v: Bool, +c: U32, +i: U32, a: All(ds, m), h: Yes(Zo.Zones.have(D.Zones(l, ds), T.Touch{v, c, i}))) -> Spot(m, c, i):
  match ds a h:
    case Nil{} _ h:
      K.ff(Spot(m, c, i), h)
    case Con{D.Deal{+b, +a, +n, +who}, +rest} Tuple{+r, +more} h:
      spot.give(Nat.is_eq(who, 1n+l), Nat.is_eq(who, 0n), m, b, a, n, who, D.Zones(l, rest), v, c, i, r, h, g => spot(rest, l, m, v, c, i, more, g))

def row(ps: C.Parts(), +a: Nat, +m: Nat, +h: Gc.Le(Nat.add(a, C.Len(ps)), m)) -> All(C.Row(ps, 0, a), m):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{C.Part{+n, +who}, +rest} h:
      +e = {K.add.assoc(a, n, C.Len(rest)) : {Nat.add(Nat.add(a, n), C.Len(rest)) == Nat.add(a, Nat.add(n, C.Len(rest))) : Nat}}
      +g = {(%Equal.sym(Nat, Nat.add(Nat.add(a, n), C.Len(rest)), Nat.add(a, Nat.add(n, C.Len(rest))), e) : Gc.Le(_, m); h) : Gc.Le(Nat.add(Nat.add(a, n), C.Len(rest)), m)}
      (Inl{({==}, K.le.trans(Nat.add(a, n), Nat.add(Nat.add(a, n), C.Len(rest)), m, K.le.add(Nat.add(a, n), C.Len(rest)), g))}, row(rest, Nat.add(a, n), m, g))

def row.other(ps: C.Parts(), +b: U32, +a: Nat, +m: Nat, +o: Others(b)) -> All(C.Row(ps, b, a), m):
  match ps:
    case Nil{}:
      Unit{}
    case Con{C.Part{+n, +who}, +rest}:
      (Inr{o}, row.other(rest, b, Nat.add(a, n), m, o))

def both(ds: D.Deals(), +es: D.Deals(), +m: Nat, a: All(ds, m), +b: All(es, m)) -> All(List.append(&2, D.Deal, ds, es), m):
  match ds a:
    case Nil{} _:
      b
    case Con{D.Deal{+c, +a, +n, +who}, +rest} Tuple{r, more}:
      (r, both(rest, es, m, more, b))

def mem(xs: Dd.Places(), +m: Nat) -> All(Cu.Dealt(Dd.Mem(xs)), m):
  match xs:
    case Nil{}:
      Unit{}
    case Con{Dd.Place{Gc.Spot{+a, +n}, +ps}, +rest}:
      both(C.Row(ps, 1, Nat.double(a)), Cu.Dealt(Dd.Mem(rest)), m, row.other(ps, 1, Nat.double(a), m, Inl{{==}}), mem(rest, m))

def control.len(+two: Nat, +b: Bool, +w: U32) -> {C.Len(C.Control(two, b, w)) == Ahead(two) : Nat}:
  Equal.trans(Nat, C.Len(C.Control(two, b, w)), Nat.add(C.Len(C.Slices(64n, 0n, two, b, w)), C.Len(C.Counts(64n, 0n))), Ahead(two), Co.and.len(C.Slices(64n, 0n, two, b, w), C.Counts(64n, 0n)),
    Equal.cong(Nat, Nat, x => Nat.add(x, 64n), C.Len(C.Slices(64n, 0n, two, b, w)), Nat.mul(64n, Sl.Slice.size(two)), Fr.slices.len(64n, 0n, two, b, w)))

def dealt(+two: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places()) -> All(Cu.Dealt(Dd.Cuts(two, b, w, code, arr, xs)), Ahead(two)):
  +m = {Ahead(two) : Nat}
  both(C.Row(C.Control(two, b, w), 0, 0n), Cu.Dealt(Con{Cu.Cut{3, 0n, [C.Part{code, 0n}]}, Con{Cu.Cut{2, 0n, [C.Part{arr, 1n}]}, Dd.Mem(xs)}}), m,
    row(C.Control(two, b, w), 0n, m, (%Equal.sym(Nat, C.Len(C.Control(two, b, w)), Ahead(two), control.len(two, b, w)) : Gc.Le(_, Ahead(two)); K.le.refl(Ahead(two)))),
    (Inr{Inr{Inr{{==}}}}, (Inr{Inr{Inl{{==}}}}, mem(xs, m))))

# One word
# --------

def clash(+v: Bool, +i: U32, h: Yes(T.Touch.is_apart(T.Touch{True{}, 0, i}, T.Touch{v, 0, i}))) -> Empty:
  K.ff(Empty, (%No.eq.same(i) : Yes(Bool.not(_) || False{}); h))

def mine(+l: Nat, +two: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places(), +i: U32, h: Co.Has(C.Control(two, b, w), U32.to_nat(i), 1n+l)) -> Yes(Zo.Zones.have(D.Zones(l, Cu.Dealt(Dd.Cuts(two, b, w, code, arr, xs))), T.Touch{True{}, 0, i})):
  Dd.control(l, two, b, w, code, arr, xs, T.Touch{True{}, 0, i}, C.word(C.Control(two, b, w), 0, 0n, U32.to_nat(i), l, True{}, i, {==}, Co.may(C.Who(C.Control(two, b, w), U32.to_nat(i)), l, True{}, h)))

def read.same(+z: Mm.Buffers, +yb: Mm.Buffers, +b: U32, +i: U32, e: Sc.Buffer.same(z, yb, b)) -> {Me.Read(z, b, i) == Me.Read(yb, b, i) : Mu()}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), m => Maybe.bind(&2, Mm.Buffer, U32, m, d => Me.Read.of(d, i)), Mm.Buffers.at(z, b), Mm.Buffers.at(yb, b), e)

def first(+l: Nat, +two: Nat, +r: Bool, +w: Nat, +code: Nat, +arr: Nat, +xs: Dd.Places(), +yb: Mm.Buffers, +z: Mm.Buffers, +j: Nat, +v: Bool, +i: U32, +fine: Yes(D.Deals.fine(Cu.Dealt(Dd.Cuts(two, Bool.not(r), Gr.U(w), code, arr, xs)))), +lt: Yes(Nat.is_lt(l, j)), +h: Yes(Zo.Zones.have(D.Zones(j, Cu.Dealt(Dd.Cuts(two, Bool.not(r), Gr.U(w), code, arr, xs))), T.Touch{v, 0, i})),
  k: Ow.Kept(l, two, Bool.not(r), w, yb, z, U32.to_nat(i))) -> {Me.Read(z, 0, i) == Me.Read(yb, 0, i) : Mu()}:
  match k:
    case Inl{e}:
      %Equal.sym(U32, i, Gr.U(U32.to_nat(i)), Fn.of(i)) : {Me.Read(z, 0, _) == Me.Read(yb, 0, _) : Mu()}
      e
    case Inr{o}:
      +ds = {Cu.Dealt(Dd.Cuts(two, Bool.not(r), Gr.U(w), code, arr, xs)) : D.Deals()}
      Empty.absurd({Me.Read(z, 0, i) == Me.Read(yb, 0, i) : Mu()}, clash(v, i, Zo.zones(D.Zones(l, ds), D.Zones(j, ds), T.Touch{True{}, 0, i}, T.Touch{v, 0, i}, mine(l, two, Bool.not(r), Gr.U(w), code, arr, xs, i, o), h, D.two(ds, l, j, Sq.not.same(l, j, lt), fine))))

def Same(+l: Nat, +two: Nat, +r: Bool, +w: Nat, +yb: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Gc.And(As.Ended(l, r, two, yb, z), Gc.And(X.Took(yb, z, two, l, w), Pt.Hits(Nc.Counts(two), yb, z)))

def shared(+l: Nat, +r: Bool, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, h: As.Ended(l, r, two, yb, z)) -> Sc.Shared.same(z, yb):
  match h:
    case Tuple{_, Tuple{_, Tuple{s, _}}}:
      s

def at.other(+yb: Mm.Buffers, +z: Mm.Buffers, +b: U32, +i: U32, s: Sc.Shared.same(z, yb), o: Others(b)) -> {Me.Read(z, b, i) == Me.Read(yb, b, i) : Mu()}:
  match s o:
    case Tuple{s, _} Inl{e}:
      %Equal.sym(U32, b, 1, e) : {Me.Read(z, _, i) == Me.Read(yb, _, i) : Mu()}
      read.same(z, yb, 1, i, s)
    case Tuple{_, Tuple{s, _}} Inr{Inl{e}}:
      %Equal.sym(U32, b, 2, e) : {Me.Read(z, _, i) == Me.Read(yb, _, i) : Mu()}
      read.same(z, yb, 2, i, s)
    case Tuple{_, Tuple{_, s}} Inr{Inr{e}}:
      %Equal.sym(U32, b, 3, e) : {Me.Read(z, _, i) == Me.Read(yb, _, i) : Mu()}
      read.same(z, yb, 3, i, s)

def at(+l: Nat, +two: Nat, +r: Bool, +w: Nat, +code: Nat, +arr: Nat, +xs: Dd.Places(), +yb: Mm.Buffers, +z: Mm.Buffers, +j: Nat, +v: Bool, +b: U32, +i: U32, +hl: Gc.Le(1n+l, 64n), +fw: Yes(Nu.fits(Nm.n32(), w)), +fine: Yes(D.Deals.fine(Cu.Dealt(Dd.Cuts(two, Bool.not(r), Gr.U(w), code, arr, xs)))), +lt: Yes(Nat.is_lt(l, j)), s: Same(l, two, r, w, yb, z),
  +h: Yes(Zo.Zones.have(D.Zones(j, Cu.Dealt(Dd.Cuts(two, Bool.not(r), Gr.U(w), code, arr, xs))), T.Touch{v, b, i})), p: Spot(Ahead(two), b, i)) -> {Me.Read(z, b, i) == Me.Read(yb, b, i) : Mu()}:
  match s p:
    case Tuple{+an, Tuple{+tk, +c}} Inl{Tuple{+e, +n}}:
      %Equal.sym(U32, b, 0, e) : {Me.Read(z, _, i) == Me.Read(yb, _, i) : Mu()}
      first(l, two, r, w, code, arr, xs, yb, z, j, v, i, fine, lt, (%e : Yes(Zo.Zones.have(D.Zones(j, Cu.Dealt(Dd.Cuts(two, Bool.not(r), Gr.U(w), code, arr, xs))), T.Touch{v, _, i})); h), Ow.word(l, two, r, w, yb, z, U32.to_nat(i), n, hl, fw, an, tk, c))
    case Tuple{+an, _} Inr{o}:
      at.other(yb, z, b, i, shared(l, r, two, yb, z, an), o)

# All that a later lane may touch
# -------------------------------

def agree(ts: T.Touches(), +l: Nat, +two: Nat, +r: Bool, +w: Nat, +code: Nat, +arr: Nat, +xs: Dd.Places(), +yb: Mm.Buffers, +z: Mm.Buffers, +j: Nat, +hl: Gc.Le(1n+l, 64n), +fw: Yes(Nu.fits(Nm.n32(), w)), +fine: Yes(D.Deals.fine(Cu.Dealt(Dd.Cuts(two, Bool.not(r), Gr.U(w), code, arr, xs)))), +lt: Yes(Nat.is_lt(l, j)), +s: Same(l, two, r, w, yb, z),
  h: Zo.Inside(ts, D.Zones(j, Cu.Dealt(Dd.Cuts(two, Bool.not(r), Gr.U(w), code, arr, xs))))) -> Sa.Agree(ts, z, yb):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{T.Touch{+v, +b, +i}, +rest} Tuple{+a, more}:
      (at(l, two, r, w, code, arr, xs, yb, z, j, v, b, i, hl, fw, fine, lt, s, a, spot(Cu.Dealt(Dd.Cuts(two, Bool.not(r), Gr.U(w), code, arr, xs)), j, Ahead(two), v, b, i, dealt(two, Bool.not(r), Gr.U(w), code, arr, xs), a)), agree(rest, l, two, r, w, code, arr, xs, yb, z, j, hl, fw, fine, lt, s, more))

# the bank that the deal reads
def bank(r: Bool) -> {U32.is_eq(N.Other(Me.Bit(r)), 1) == Bool.not(r) : Bool}:
  match r:
    case True{}:
      {==}
    case False{}:
      {==}

def bank.of(t: N.Turn, +r: Bool, e: {Me.Bit(r) == Lane.Turn.r(t) : U32}) -> {De.Bank(t) == Bool.not(r) : Bool}:
  match t e:
    case N.Turn{_, _, _, +q, _, _} e:
      %e : {U32.is_eq(N.Other(_), 1) == Bool.not(r) : Bool}
      bank(r)

def low(d: M.Disp, +two: Nat, +w: Nat, +bs: Mm.Buffers, h: M.Fits(d, two, w, bs)) -> Gc.Le(w, 64n):
  match d h:
    case M.Disp{+n, _, _} Tuple{e, _}:
      %Equal.sym(Nat, w, M.Wide(n), e) : Gc.Le(_, 64n)
      Wa.wide(n)

def done(+cl: Cn.Cells(), +t: N.Turn, +l: Nat, +w0: Nat, +i: N.Far, +b: S.All, +yb: Mm.Buffers, +z: Mm.Buffers, h: La.Null(cl, t, l, w0, i, b, yb, z)) -> Hp.Ex(Bool, r => Gc.And({Me.Bit(r) == Lane.Turn.r(t) : U32}, Same(l, N.Turn.two(t), r, M.Turn.w(t), yb, z))):
  match h:
    case Tuple{+r, Tuple{e, Tuple{s, _}}}:
      (r, (e, s))

def null.of(+t: N.Turn, +l: Nat, +r: Bool, +code: Nat, +arr: Nat, +xs: Dd.Places(), +yb: Mm.Buffers, +z: Mm.Buffers, +j: Nat, +ts: T.Touches(), +hl: Gc.Le(1n+l, M.Turn.w(t)), +hw: Gc.Le(M.Turn.w(t), 64n), +lt: Yes(Nat.is_lt(l, j)), +e: {De.Bank(t) == Bool.not(r) : Bool}, s: Same(l, N.Turn.two(t), r, M.Turn.w(t), yb, z),
  +fine: Yes(D.Deals.fine(Cu.Dealt(De.Cuts(t, code, arr, xs)))), +h: Zo.Inside(ts, D.Zones(j, Cu.Dealt(De.Cuts(t, code, arr, xs))))) -> Sa.Agree(ts, z, yb):
  agree(ts, l, N.Turn.two(t), r, M.Turn.w(t), code, arr, xs, yb, z, j, K.le.trans(1n+l, M.Turn.w(t), 64n, hl, hw), Nu.fits.le(Nm.n32(), M.Turn.w(t), 64n, hw, {==}),
    (%e : Yes(D.Deals.fine(Cu.Dealt(Dd.Cuts(N.Turn.two(t), _, Gr.U(M.Turn.w(t)), code, arr, xs)))); fine), lt, s, (%e : Zo.Inside(ts, D.Zones(j, Cu.Dealt(Dd.Cuts(N.Turn.two(t), _, Gr.U(M.Turn.w(t)), code, arr, xs)))); h))

def null.by(+t: N.Turn, +l: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +code: Nat, +arr: Nat, +xs: Dd.Places(), +ds: D.Deals(), +j: Nat, +ts: T.Touches(), +hl: Gc.Le(1n+l, M.Turn.w(t)), +hw: Gc.Le(M.Turn.w(t), 64n), +lt: Yes(Nat.is_lt(l, j)), sh: De.Shaped(t, code, arr, xs, ds), +fine: Yes(D.Deals.fine(ds)),
  +h: Zo.Inside(ts, D.Zones(j, ds)), n: Hp.Ex(Bool, r => Gc.And({Me.Bit(r) == Lane.Turn.r(t) : U32}, Same(l, N.Turn.two(t), r, M.Turn.w(t), yb, z)))) -> Sa.Agree(ts, z, yb):
  match sh n:
    case Tuple{+e, _} Tuple{+r, Tuple{+q, +s}}:
      null.of(t, l, r, code, arr, xs, yb, z, j, ts, hl, hw, lt, bank.of(t, r, q), s, (%e : Yes(D.Deals.fine(_)); fine), (%e : Zo.Inside(ts, D.Zones(j, _)); h))

# LEMMA
def null(+cl: Cn.Cells(), +t: N.Turn, +l: Nat, +w0: Nat, +i: N.Far, +b: S.All, +yb: Mm.Buffers, +z: Mm.Buffers, +code: Nat, +arr: Nat, +xs: Dd.Places(), +ds: D.Deals(), +j: Nat, +ts: T.Touches(), +hl: Gc.Le(1n+l, M.Turn.w(t)), +hw: Gc.Le(M.Turn.w(t), 64n), +lt: Yes(Nat.is_lt(l, j)), +sh: De.Shaped(t, code, arr, xs, ds), +fine: Yes(D.Deals.fine(ds)),
  +h: Zo.Inside(ts, D.Zones(j, ds)), n: La.Null(cl, t, l, w0, i, b, yb, z)) -> Sa.Agree(ts, z, yb):
  null.by(t, l, yb, z, code, arr, xs, ds, j, ts, hl, hw, lt, sh, fine, h, done(cl, t, l, w0, i, b, yb, z, n))
