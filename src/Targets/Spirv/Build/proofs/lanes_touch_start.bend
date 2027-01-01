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
import ./lanes_idle_words.bend as Wd
import ../../Machine/proofs/slot_view.bend as Sw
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

def slice(h: L.Here, y: Me.St, +hl: Gc.Le(1n+L.Here.l(h), 64n), +lr: Yes(U32.is_lt(L.Turn.r(L.Here.t(h)), 2)), +h3: {Me.Read(Cd.St.bs(y), 3, 4) == Some{Gr.U(L.Here.two(h))} : Mu()}, k: L.Known(h, y)) -> Tb.Slice(L.Here.two(h), L.Here.l(h), Ao.Reads(L.Turn.r(L.Here.t(h))), y):
  match h y hl lr h3 k:
    case L.Here{+t, +d, +l, _, _, _, _, _} Me.St{+vs, +bs} +hl +lr +h3 Tuple{+fx, Tuple{_, Tuple{+hb, Tuple{_, +ln}}}}:
      +two = M.Turn.two(t)
      slice.of(l, two, Ao.Reads(L.Turn.r(t)), d, Me.St{vs, bs}, Ef.four(l, two, vs, bs, Le.room(vs, Fm.enough(d, vs, ln)), hl, h3, fx), (%Ao.bank(L.Turn.r(t), lr) : Bt.Vars.has(vs, G.Bank(), _); hb), ln, h3)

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

# The facts of the first lane, for the dispatch of the lane
# --------------------------------------------------------

def Base(+t: N.Turn, +d: M.Disp, +w0: Nat, +a: S.All, +b0: Mm.Buffers, +ds: D.Deals(), +code: Nat, +arr: Nat, +xs: Dd.Places()) -> Data:
  Gc.And(M.Fits(d, M.Turn.two(t), M.Turn.w(t), b0), Gc.And(De.Shaped(t, code, arr, xs, ds), Gc.And(Pl.Rel()(t)(w0)(a)(N.Started(M.Turn.two(t), b0))(xs), Re.Sole(N.Started(M.Turn.two(t), b0), M.Turn.two(t), L.Turn.e(t)))))

def Based(+t: N.Turn, +h0: L.Here, +ds: D.Deals()) -> Data:
  Hp.Ex(Nat, code => Hp.Ex(Nat, arr => Hp.Ex(Dd.Places(), xs => Base(t, L.Here.d(h0), L.Here.w0(h0), L.Here.a(h0), L.Here.bs(h0), ds, code, arr, xs))))

# PREMISE: in the state before the first lane no two lanes owe the same offer. It is a clause of that state
def Sole.law(-Of: So.Rel()) -> Type:
  @+h0: L.Here -> @+c0: Cells() -> @+ds: D.Deals() -> @+r: Ag.Root(Of, h0, c0, ds) -> Re.Sole(N.Started(L.Here.two(h0), L.Here.bs(h0)), L.Here.two(h0), L.Turn.e(L.Here.t(h0)))

def based.at(+h0: L.Here, +ds: D.Deals(), +f: M.Fits(L.Here.d(h0), L.Here.two(h0), M.Turn.w(L.Here.t(h0)), L.Here.bs(h0)), +o: Re.Sole(N.Started(L.Here.two(h0), L.Here.bs(h0)), L.Here.two(h0), L.Turn.e(L.Here.t(h0))), r: De.Of(Pl.Rel())(L.Here.t(h0))(L.Here.w0(h0))(L.Here.a(h0))(L.Here.bs(h0))(ds)) -> Based(L.Here.t(h0), h0, ds):
  match r:
    case Tuple{+xs, Tuple{+sh, +re}}:
      (De.Code(L.Here.bs(h0)), (De.Arrays(L.Here.bs(h0)), (xs, (f, (sh, (re, o))))))

def based(+h0: L.Here, +c0: Cells(), +ds: D.Deals(), +o: Re.Sole(N.Started(L.Here.two(h0), L.Here.bs(h0)), L.Here.two(h0), L.Turn.e(L.Here.t(h0))), r: Ag.Root(De.Of(Pl.Rel()), h0, c0, ds)) -> Based(L.Here.t(h0), h0, ds):
  match r:
    case Tuple{Tuple{_, s}, Tuple{Tuple{Tuple{_, Tuple{+f, _}}, _}, _}}:
      based.at(h0, ds, f, o, De.of.start(L.Here.t(h0), L.Here.d(h0), L.Here.w0(h0), L.Here.a(h0), L.Here.bs(h0), ds, De.Of(Pl.Rel()), s))

def first(l: Nat, +h0: L.Here, +c0: Cells(), +h: L.Here, +w: Cells(), c: Ch.Chain(l, h0, c0, h, w)) -> Gc.Alt(Gc.Le(1n, l), {L.Here.bs(h) == L.Here.bs(h0) : Mm.Buffers}):
  match l c:
    case 0n Tuple{+e, _}:
      Inr{(%Equal.sym(L.Here, h, h0, e) : {L.Here.bs(_) == L.Here.bs(h0) : Mm.Buffers}; {==})}
    case 1n++p _:
      Inl{K.le.add(1n, p)}

# The lane
# --------

def reads.ds(+t: N.Turn, +code: Nat, +arr: Nat, +xs: Dd.Places(), +ds: D.Deals(), +l: Nat, +f30: Wd.Fits(M.Turn.two(t)), +o: Yes(Nat.is_lt(l, 64n)), f: De.Shaped(t, code, arr, xs, ds)) -> Zo.Inside(Wo.Reads(l, M.Turn.two(t), De.Bank(t)), D.Zones(l, ds)):
  match f:
    case Tuple{+e, _}:
      %Equal.sym(D.Deals(), ds, Cu.Dealt(De.Cuts(t, code, arr, xs)), e) : Zo.Inside(Wo.Reads(l, M.Turn.two(t), De.Bank(t)), D.Zones(l, _))
      Wo.reads(l, M.Turn.two(t), De.Bank(t), Gr.U(M.Turn.w(t)), code, arr, xs, f30, o)

def three(d: M.Disp, +two: Nat, +w: Nat, +bs: Mm.Buffers, h: M.Fits(d, two, w, bs)) -> {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Mu()}:
  match d h:
    case M.Disp{_, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+e, _}}}}}:
      e

def Saw(+h: L.Here, +x: Me.St, +y: Me.St, +j: Nat) -> Data:
  Gc.And(Tb.Nine(y), Gc.And(L.Known(h, y), Gc.And({Me.Read(Cd.St.bs(y), 3, 4) == Some{Gr.U(L.Here.two(h))} : Mu()}, L.Passes(j, L.Here.n(h), x, y))))

def saw(+h: L.Here, +x: Me.St, +y: Me.St, +u: Me.St, +c: Cells(), +j: Nat, +ps: L.Passes(j, L.Here.n(h), x, y), d: Wy.Decides(c, h, y, u)) -> Saw(h, x, y, j):
  match d:
    case Tuple{Tuple{Tuple{+ni, _}, Tuple{+kn, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+f, _}}}}}}}, _}:
      (ni, (kn, (three(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), Cd.St.bs(y), f), ps)))

def Goal(+h: L.Here, +x: Me.St, +y: Me.St, +j: Nat, +zs: Zo.Zones()) -> Data:
  Gc.And(Zo.Inside(T.Code.touches(Pa.Start(), L.Here.n(h), 0, 0, M.Vars(L.Here.d(h)), L.Here.bs(h)), zs), Sl.Within(j, L.Here.n(h), x, y, zs))

def lane(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wn: Nat, d: M.Disp, +l: Nat, +aw: Nat, +most: Nat, +aa: S.All, +i: N.Far, +bs: Mm.Buffers, +d0: M.Disp, +w0: Nat, +a: S.All, +b0: Mm.Buffers, +ds: D.Deals(), +code: Nat, +arr: Nat, +xs: Dd.Places(), +x: Me.St, +y: Me.St, +j: Nat,
  +fw: M.Fits(d, N.Prog.two(g), wn, bs), +hw: Gc.Le(1n+l, wn), +h64: Gc.Le(wn, 64n), +z: Gc.Alt(Gc.Le(1n, l), {bs == b0 : Mm.Buffers}), ag: @+ts: T.Touches() -> @+z: Zo.Inside(ts, D.Zones(l, ds)) -> Sa.Agree(ts, bs, b0), +run: {Me.Code.run(Pa.Start(), Gr.U(l), 0, 0, M.Vars(d), bs) == Some{x} : Maybe<&2, Me.St>},
  b: Base(N.Turn{g, q, s, r, e, wn}, d0, w0, a, b0, ds, code, arr, xs), sw: Saw(L.Here{N.Turn{g, q, s, r, e, wn}, d, l, aw, most, aa, i, bs}, x, y, j)) -> Goal(L.Here{N.Turn{g, q, s, r, e, wn}, d, l, aw, most, aa, i, bs}, x, y, j, D.Zones(l, ds)):
  match d fw run b sw:
    case M.Disp{+n, +size, +k} +fw +run Tuple{+f0, Tuple{+sh, Tuple{+rel, +so}}} Tuple{+ni, Tuple{+kn, Tuple{+h3, +ps}}}:
      +two = N.Prog.two(g)
      +le = {K.le.trans(1n+l, wn, 64n, hw, h64) : Gc.Le(1n+l, 64n)}
      +o = {K.le.lt(l, 64n, le) : Yes(Nat.is_lt(l, 64n))}
      +sz = {Sy.sizes(d0, two, wn, b0, f0) : Gc.And(Wd.Fits(two), Sw.Small(two))}
      +f30 = {K.p2.fst(Wd.Fits(two), Sw.Small(two), sz) : Wd.Fits(two)}
      +ep = {Sy.epochs(g, q, s, r, e, wn, w0, a, N.Started(two, b0), xs, rel) : Sy.Epochs(N.Started(two, b0), two, r, e)}
      join.at(N.Turn{g, q, s, r, e, wn}, n, size, k, l, bs, code, arr, xs, ds, x, j, y, fw, sh, hw, slice(L.Here{N.Turn{g, q, s, r, e, wn}, M.Disp{n, size, k}, l, aw, most, aa, i, bs}, y, le, K.p2.fst(Yes(U32.is_lt(r, 2)), Gc.And(S.Link.is(N.Started(two, b0), two, 47, e), S.Link.is(N.Started(two, b0), two, U32.add(50, N.Other(r)), e)), ep), h3, kn), ni,
        Sy.says(g, q, s, r, e, wn, d0, w0, a, b0, bs, code, arr, xs, ds, l, f0, sh, rel, so, o, z, ag(Wo.Reads(l, two, Ao.Reads(r)))(reads.ds(N.Turn{g, q, s, r, e, wn}, code, arr, xs, ds, l, f30, o, sh)), sz), run, ps, turns(two, wn, n, size, k, bs, fw))

def of.turn(+t: N.Turn, +d: M.Disp, +l: Nat, +aw: Nat, +most: Nat, +aa: S.All, +i: N.Far, +bs: Mm.Buffers, +h0: L.Here, +ds: D.Deals(), +x: Me.St, +y: Me.St, +j: Nat,
  +fw: M.Fits(d, M.Turn.two(t), M.Turn.w(t), bs), +hw: Gc.Le(1n+l, M.Turn.w(t)), +h64: Gc.Le(M.Turn.w(t), 64n), +z: Gc.Alt(Gc.Le(1n, l), {bs == L.Here.bs(h0) : Mm.Buffers}), ag: @+ts: T.Touches() -> @+z: Zo.Inside(ts, D.Zones(l, ds)) -> Sa.Agree(ts, bs, L.Here.bs(h0)), +run: {Me.Code.run(Pa.Start(), Gr.U(l), 0, 0, M.Vars(d), bs) == Some{x} : Maybe<&2, Me.St>},
  b: Based(t, h0, ds), +sw: Saw(L.Here{t, d, l, aw, most, aa, i, bs}, x, y, j)) -> Goal(L.Here{t, d, l, aw, most, aa, i, bs}, x, y, j, D.Zones(l, ds)):
  match t fw hw h64 b sw:
    case N.Turn{+g, +q, +s, +r, +e, +wn} +fw +hw +h64 Tuple{+code, Tuple{+arr, Tuple{+xs, +b}}} +sw:
      lane(g, q, s, r, e, wn, d, l, aw, most, aa, i, bs, L.Here.d(h0), L.Here.w0(h0), L.Here.a(h0), L.Here.bs(h0), ds, code, arr, xs, x, y, j, fw, hw, h64, z, ag, run, b, sw)

def of.here(h: L.Here, +h0: L.Here, +ds: D.Deals(), +x: Me.St, +y: Me.St, +j: Nat, +fw: M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), L.Here.bs(h)), +hw: I.Wide(h), +h64: Gc.Le(M.Turn.w(L.Here.t(h)), 64n), +z: Gc.Alt(Gc.Le(1n, L.Here.l(h)), {L.Here.bs(h) == L.Here.bs(h0) : Mm.Buffers}),
  ag: @+ts: T.Touches() -> @+z: Zo.Inside(ts, D.Zones(L.Here.l(h), ds)) -> Sa.Agree(ts, L.Here.bs(h), L.Here.bs(h0)), +run: {Me.Code.run(Pa.Start(), L.Here.n(h), 0, 0, M.Vars(L.Here.d(h)), L.Here.bs(h)) == Some{x} : Maybe<&2, Me.St>}, +b: Based(L.Here.t(h), h0, ds), +sw: Saw(h, x, y, j)) -> Goal(h, x, y, j, D.Zones(L.Here.l(h), ds)):
  match h fw hw h64 z ag run b sw:
    case L.Here{+t, +d, +l, +aw, +most, +aa, +i, +bs} +fw +hw +h64 +z ag +run +b +sw:
      of.turn(t, d, l, aw, most, aa, i, bs, h0, ds, x, y, j, fw, hw, h64, z, ag, run, b, sw)

def same.turn(+h0: L.Here, +h: L.Here, +ds: D.Deals(), +b: Based(L.Here.t(h0), h0, ds), k: Nk.Held(h0, h)) -> Based(L.Here.t(h), h0, ds):
  match k:
    case Tuple{+e, _}:
      %Equal.sym(N.Turn, L.Here.t(h), L.Here.t(h0), e) : Based(_, h0, ds)
      b

def fits.of(+h: L.Here, +w: Cells(), s: Ch.Stands(w, h)) -> M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), L.Here.bs(h)):
  match s:
    case Tuple{_, Tuple{+f, _}}:
      f

def start.by(+h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), below: Be.Below(L.Here.l(h), De.Of(Pl.Rel())), sole: Sole.law(De.Of(Pl.Rel())), +x: Me.St, +y: Me.St, +j: Nat, +run: {Me.Code.run(Pa.Start(), L.Here.n(h), 0, 0, M.Vars(L.Here.d(h)), L.Here.bs(h)) == Some{x} : Maybe<&2, Me.St>}, +sw: Saw(h, x, y, j), +h64: Gc.Le(M.Turn.w(L.Here.t(h)), 64n),
  k: Ag.Knows(De.Of(Pl.Rel()), h0, c0, ds, h, w)) -> Goal(h, x, y, j, D.Zones(L.Here.l(h), ds)):
  match k:
    case Tuple{Tuple{+r, +c}, Tuple{+st, +hw}}:
      of.here(h, h0, ds, x, y, j, fits.of(h, w, st), hw, h64, first(L.Here.l(h), h0, c0, h, w, c), +ts => +z => Be.back(L.Here.l(h), De.Of(Pl.Rel()), below, h0, c0, ds, r, h, w, c, ts, L.Here.l(h), K.le.refl(L.Here.l(h)), z), run,
        same.turn(h0, h, ds, based(h0, c0, ds, sole(h0)(c0)(ds)(r), r), Nk.held(L.Here.l(h), h0, c0, h, w, c)), sw)

# Start.touch for the lane p
def Start.at(+p: Nat, -Of: So.Rel()) -> Type:
  @+h0: L.Here -> @+c0: Cells() -> @+ds: D.Deals() -> @+h: L.Here -> @+w: Cells() -> @+zs: Zo.Zones() -> @+x: Me.St -> @+j: Nat -> @+y: Me.St -> @+u: Me.St -> @+c: Cells() -> @+e: {L.Here.l(h) == p : Nat} -> Mi.Place(Of, h0, c0, ds, h, w, zs) ->
    {Me.Code.run(Pa.Start(), L.Here.n(h), 0, 0, M.Vars(L.Here.d(h)), L.Here.bs(h)) == Some{x} : Maybe<&2, Me.St>} -> L.Passes(j, L.Here.n(h), x, y) -> Wy.Decides(c, h, y, u) -> Goal(h, x, y, j, zs)

def start.of(+p: Nat, +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), +zs: Zo.Zones(), below: Be.Below(p, De.Of(Pl.Rel())), sole: Sole.law(De.Of(Pl.Rel())), +x: Me.St, +y: Me.St, +j: Nat, +e: {L.Here.l(h) == p : Nat}, +run: {Me.Code.run(Pa.Start(), L.Here.n(h), 0, 0, M.Vars(L.Here.d(h)), L.Here.bs(h)) == Some{x} : Maybe<&2, Me.St>}, +sw: Saw(h, x, y, j),
  k: Mi.Place(De.Of(Pl.Rel()), h0, c0, ds, h, w, zs)) -> Goal(h, x, y, j, zs):
  match k:
    case Tuple{+ez, Tuple{+k, _}}:
      %Equal.sym(Zo.Zones(), zs, D.Zones(L.Here.l(h), ds), ez) : Goal(h, x, y, j, _)
      start.by(h0, c0, ds, h, w, (%Equal.sym(Nat, L.Here.l(h), p, e) : Be.Below(_, De.Of(Pl.Rel())); below), sole, x, y, j, run, sw, K.p2.snd(I.Wide(h), Gc.Le(M.Turn.w(L.Here.t(h)), 64n), Nk.wide(De.Of(Pl.Rel()), h0, c0, ds, h, w, k)), k)

# LAW
def start(+p: Nat, below: Be.Below(p, De.Of(Pl.Rel())), sole: Sole.law(De.Of(Pl.Rel()))) -> Start.at(p, De.Of(Pl.Rel())):
  +h0 => +c0 => +ds => +h => +w => +zs => +x => +j => +y => +u => +c => +e => k => +run => +ps => de => start.of(p, h0, c0, ds, h, w, zs, below, sole, x, y, j, e, run, saw(h, x, y, u, c, j, ps, de), k)
