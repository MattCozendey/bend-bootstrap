# What a lane touches when it starts
# ==================================
#
# LAW start: Start.touch of ./lanes_stay_mine.bend, for the deal of ./lanes_stay_places.bend, for the lane l from the lanes before it (Below). Premise Sole.law: in the state before the first lane no two lanes owe the same offer.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as Cd
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_same.bend as Sa
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/cuts.bend as Cu
import ../../Machine/proofs/dispatch_deal.bend as Dd
import ../../Machine/proofs/board_zoned.bend as Bz
import ../../Machine/proofs/control_sites.bend as Cs
import ../../Machine/proofs/width_text.bend as Wt
import ../../Machine/proofs/width.bend as Wi
import ../../Machine/proofs/width_touched.bend as Wit
import ../../Machine/proofs/group.bend as Sz
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/flow_facts.bend as Fa
import ./lanes_idle_run.bend as Ir
import ./lanes_idle_ready.bend as Rd
import ./lanes_idle_law.bend as Il
import ./lanes_idle_lane.bend as Il2
import ./lanes_owner_begins.bend as Ob
import ./lanes_end_facts.bend as Ef
import ./lanes_end_from.bend as Fm
import ./lanes_away_opened.bend as Ao
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_null_land.bend as La
import ./lanes_inside_law.bend as I
import ./lanes_stay_ways.bend as Wy
import ./lanes_stay_one.bend as So
import ./lanes_stay_mine.bend as Mi
import ./lanes_stay_lane.bend as Sl
import ./lanes_stay_deal.bend as De
import ./lanes_stay_places.bend as Pl
import ./lanes_null_chain.bend as Ch
import ./lanes_null_agree.bend as Ag
import ./lanes_null_kept.bend as Nk
import ./lanes_touch_boards.bend as Tb
import ./lanes_touch_record.bend as Re
import ./lanes_touch_say.bend as Ts
import ./lanes_touch_opens.bend as To
import ./lanes_touch_words.bend as Wo
import ./lanes_touch_says.bend as Sy
import ./lanes_touch_below.bend as Be

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Cells() -> Data:
  Maybe<&2, S.Cells>

def Mu() -> Data:
  Maybe<&2, U32>

# What the board says behind the start
# ------------------------------------

def slice.of(+l: Nat, +two: Nat, +b: Bool, d: M.Disp, +y: Me.St, h: Ef.Four(two, l, Cd.St.vs(y)), +hb: Bt.Vars.has(Cd.St.vs(y), G.Bank(), Me.Bit(b)), +ln: {List.length(&2, U32, Cd.St.vs(y)) == List.length(&2, U32, M.Vars(d)) : Nat}, +h3: {Me.Read(Cd.St.bs(y), 3, 4) == Some{Gr.U(two)} : Mu()}) -> Tb.Slice(two, l, b, y):
  match d h:
    case M.Disp{+n, +size, +k} Tuple{_, Tuple{+a, Tuple{+c, Tuple{+e, _}}}}:
      ((a, ((%Ir.rel.is(two) : {Me.At(U32, Cd.St.vs(y), G.Rel(), 0) == Some{_} : Mu()}; e), (c, hb))), (ln, h3))

def slice(+t: N.Turn, +d: M.Disp, +l: Nat, +y: Me.St, +hl: Gc.Le(1n+l, 64n), +lr: Yes(U32.is_lt(L.Turn.r(t), 2)), +h3: {Me.Read(Cd.St.bs(y), 3, 4) == Some{Gr.U(M.Turn.two(t))} : Mu()}, k: La.Known.at(d, l, L.Turn.r(t), M.Turn.w(t), Cd.St.vs(y), Cd.St.bs(y))) -> Tb.Slice(M.Turn.two(t), l, Ao.Reads(L.Turn.r(t)), y):
  match k:
    case Tuple{Tuple{+fx, Tuple{_, Tuple{+hb, Tuple{_, +ln}}}}, _}:
      +two = M.Turn.two(t)
      slice.of(l, two, Ao.Reads(L.Turn.r(t)), d, y, Ef.four(l, two, Cd.St.vs(y), Cd.St.bs(y), Le.room(Cd.St.vs(y), Fm.enough(d, Cd.St.vs(y), ln)), hl, h3, fx), (%Ao.bank(L.Turn.r(t), lr) : Bt.Vars.has(Cd.St.vs(y), G.Bank(), _); hb), ln, h3)

# The zones, with the number of lanes of the dispatch
# ---------------------------------------------------

def zones(+t: N.Turn, +n: Nat, +code: Nat, +arr: Nat, +xs: Dd.Places(), +ds: D.Deals(), +l: Nat, +ew: {M.Turn.w(t) == M.Wide(n) : Nat}, f: De.Shaped(t, code, arr, xs, ds)) -> {D.Zones(l, ds) == Bz.Zs(M.Turn.two(t), l, De.Bank(t), Gr.U(Wt.Wide(n)), code, arr, xs) : Zo.Zones()}:
  match f:
    case Tuple{+e, _}:
      %Equal.sym(D.Deals(), ds, Cu.Dealt(De.Cuts(t, code, arr, xs)), e) : {D.Zones(l, _) == Bz.Zs(M.Turn.two(t), l, De.Bank(t), Gr.U(Wt.Wide(n)), code, arr, xs) : Zo.Zones()}
      %ew : {D.Zones(l, Cu.Dealt(De.Cuts(t, code, arr, xs))) == Bz.Zs(M.Turn.two(t), l, De.Bank(t), Gr.U(_), code, arr, xs) : Zo.Zones()}
      {==}

def size4(+t: N.Turn, +code: Nat, +arr: Nat, +xs: Dd.Places(), +ds: D.Deals(), +l: Nat, f: De.Shaped(t, code, arr, xs, ds)) -> Wit.Has(D.Zones(l, ds)):
  match f:
    case Tuple{+e, +h}:
      %Equal.sym(D.Deals(), ds, Cu.Dealt(De.Cuts(t, code, arr, xs)), e) : Wit.Has(D.Zones(l, _))
      De.size4(t, code, arr, xs, l, h)

def fits(+bs: Mm.Buffers, +two: Nat, +z: U32, f: Rd.Fit(bs, two, z)) -> Cs.Fits(two):
  match f:
    case Tuple{_, Tuple{+le, +f30}}:
      Nu.fits.le(Nm.n32(), Nat.add(Nat.mul(64n, Sz.Slice.size(two)), 64n), U32.to_nat(z), le, Nu.fits.more(Nm.n30(), 2n, U32.to_nat(z), f30))

# The code and the boards behind it
# ---------------------------------

def read.back(+two: Nat, +l: Nat, +b: Bool, +x: Me.St, s: Tb.Slice(two, l, b, x)) -> To.Read.back(two, l, b, x):
  match s:
    case Tuple{Tuple{+a, Tuple{+c, Tuple{+d, +e}}}, _}:
      (e, (a, (c, (d, Unit{}))))

def after(+n: Nat, +size: U32, +two: Nat, +l: Nat, +tn: U32, +b: Bool, +code: Nat, +arr: Nat, +xs: Dd.Places(), +bs: Mm.Buffers, +x: Me.St, +j: Nat, +y: Me.St, +fn: Il2.Host(n, size, two, bs), +ft: Rd.Fit(bs, two, size), +a: To.Here(n, two, l, b, code, arr, xs), +hw: Li.Le(1n+l, Wt.Wide(n)), +hl: Li.Le(1n+l, n),
  +ht: {Me.Read(bs, 0, 2) == Some{tn} : Mu()}, s: To.Owed(n, two, l, b, code, arr, xs, bs), +run: {Me.Code.run(Pa.Start(), Gr.U(l), 0, 0, Wt.Vars(n, size), bs) == Some{x} : Maybe<&2, Me.St>}, +sy: Tb.Slice(two, l, b, y), g: Tb.Before(two, l, b, Tb.Deal{Gr.U(Wt.Wide(n)), code, arr, xs}, j, x, y)) ->
  Gc.And(Zo.Inside(To.Touches(n, size, l, bs), To.Zs(n, two, l, b, code, arr, xs)), Sl.Within(j, Gr.U(l), x, y, To.Zs(n, two, l, b, code, arr, xs))):
  match g:
    case Tuple{+ne, +wi}:
      (To.opens(n, size, two, l, tn, b, code, arr, xs, bs, x, fn, ft, a, read.back(two, l, b, x, Tb.slice.back(two, l, b, x, y, sy, ne)), hw, hl, ht, s, run), wi)

def Said(+two: Nat, +l: Nat, +b: Bool, +bs: Mm.Buffers, +zs: Zo.Zones()) -> Type:
  @+k: Ts.Hears(two, l, b, bs) -> Ts.Says(two, l, b, bs, zs)

def turns(+two: Nat, +w: Nat, +n: Nat, +size: U32, +k: Nat, +bs: Mm.Buffers, h: M.Fits(M.Disp{n, size, k}, two, w, bs)) -> Gc.And({w == M.Wide(n) : Nat}, Gc.And(Gc.Le(w, n), Hp.Ex(U32, t => S.Control.is(bs, 2, t)))):
  match h:
    case Tuple{+e, Tuple{Tuple{_, Tuple{+wn, _}}, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+t, Tuple{+c, _}}, _}}}}}}:
      (e, (wn, (t, c)))

def join.at(+t: N.Turn, +n: Nat, +size: U32, +k: Nat, +l: Nat, +bs: Mm.Buffers, +code: Nat, +arr: Nat, +xs: Dd.Places(), +ds: D.Deals(), +x: Me.St, +j: Nat, +y: Me.St, +fw: M.Fits(M.Disp{n, size, k}, M.Turn.two(t), M.Turn.w(t), bs), +f: De.Shaped(t, code, arr, xs, ds), +hl: Gc.Le(1n+l, M.Turn.w(t)),
  +sy: Tb.Slice(M.Turn.two(t), l, De.Bank(t), y), +ny: Tb.Nine(y), s: @+k: Ts.Hears(M.Turn.two(t), l, De.Bank(t), bs) -> Ts.Says(M.Turn.two(t), l, De.Bank(t), bs, D.Zones(l, ds)), +run: {Me.Code.run(Pa.Start(), Gr.U(l), 0, 0, Wt.Vars(n, size), bs) == Some{x} : Maybe<&2, Me.St>}, +ps: L.Passes(j, Gr.U(l), x, y),
  e: Gc.And({M.Turn.w(t) == M.Wide(n) : Nat}, Gc.And(Gc.Le(M.Turn.w(t), n), Hp.Ex(U32, t => S.Control.is(bs, 2, t))))) -> Gc.And(Zo.Inside(To.Touches(n, size, l, bs), D.Zones(l, ds)), Sl.Within(j, Gr.U(l), x, y, D.Zones(l, ds))):
  match e:
    case Tuple{+ew, Tuple{+wn, Tuple{+tn, +ht}}}:
      +two = M.Turn.two(t)
      +b = De.Bank(t)
      +zs = Bz.Zs(two, l, b, Gr.U(Wt.Wide(n)), code, arr, xs)
      +hz = {zones(t, n, code, arr, xs, ds, l, ew, f) : {D.Zones(l, ds) == zs : Zo.Zones()}}
      +hw = {(%ew : Gc.Le(1n+l, _); hl) : Gc.Le(1n+l, Wt.Wide(n))}
      +o = {K.le.lt(l, 64n, K.le.trans(1n+l, Wt.Wide(n), 64n, hw, Wi.wide.le(n))) : Yes(Nat.is_lt(l, 64n))}
      +ft = {Ob.fit(two, M.Turn.w(t), n, size, k, bs, fw) : Rd.Fit(bs, two, size)}
      +a = {(fits(bs, two, size, ft), (o, (%hz : Wit.Has(_); size4(t, code, arr, xs, ds, l, f)))) : To.Here(n, two, l, b, code, arr, xs)}
      %Equal.sym(Zo.Zones(), D.Zones(l, ds), zs, hz) : Gc.And(Zo.Inside(To.Touches(n, size, l, bs), _), Sl.Within(j, Gr.U(l), x, y, _))
      after(n, size, two, l, tn, b, code, arr, xs, bs, x, j, y, Il.host(two, M.Turn.w(t), n, size, k, bs, fw), ft, a, hw, K.le.trans(1n+l, M.Turn.w(t), n, hl, wn), ht, (%hz : Said(two, l, b, bs, _); s), run, sy, Tb.before(j, two, l, b, Tb.Deal{Gr.U(Wt.Wide(n)), code, arr, xs}, x, y, a, sy, ny, ps))
