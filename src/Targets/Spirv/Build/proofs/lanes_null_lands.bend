# What a lane touches when it saves itself behind its decision
# ============================================================
#
# Land.touch of ./lanes_null_kept.bend, from End.touch of ./lanes_stay_mine.bend. Where the lane has more to do, its work did not fail, and the code that saves it touches only its own words of control (./lanes_null_saves.bend). Where it stopped, the
# code of its end begins as the code that saves it, so what End.touch says of the end holds of that.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as Cd
import ./lanes_state.bend as S
import ./lanes_all.bend as Tl
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_rest.bend as Re
import ./lanes_lane_call.bend as Lc
import ./lanes_next_call.bend as Nc
import ./lanes_next_opens.bend as Nx
import ./lanes_inside_law.bend as I
import ./lanes_boots.bend as Bo
import ./lanes_went.bend as We
import ./lanes_sees.bend as Se
import ./lanes_pieces.bend as P
import ../../Machine/group.bend as G
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/impl.bend as Ma
import ./lanes_stay_kind.bend as Ki
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_still_state.bend as As
import ./lanes_end_law.bend as El
import ./lanes_null_tells.bend as Nl
import ./lanes_null_land.bend as La
import ./lanes_stay_ways.bend as Wy
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/together_same.bend as Sa
import ../../Machine/proofs/together_seq.bend as Sq
import ./lanes_stay_one.bend as So
import ./lanes_null_chain.bend as Ch
import ../../Machine/proofs/turn_touches.bend as Tt
import ./lanes_means_two.bend as Mt
import ./lanes_lane_proof.bend as Lj
import ./lanes_stay_lane.bend as Sl
import ./lanes_null_agree.bend as Ag

import ../../Shader/impl.bend as Sh
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/dispatch_deal.bend as Dd
import ./lanes_stay_deal.bend as De
import ./lanes_stay_mine.bend as Mi
import ./lanes_null_deal.bend as Nd
import ./lanes_most_turns.bend as Tn

import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../Machine/proofs/control.bend as C
import ../../Machine/proofs/control_own.bend as Co
import ../../Machine/proofs/control_sites.bend as Cs
import ../../Machine/proofs/cuts.bend as Cu
import ../../Machine/proofs/flow.bend as Fw
import ../../Machine/proofs/group.bend as Sz
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/banks.bend as Bk
import ../../Machine/proofs/dry.bend as Dr
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as Lt
import ../../../../Shared/proofs/numop.bend as No
import ./lanes_links.bend as Ln
import ./lanes_end_facts.bend as Ef
import ./lanes_end_from.bend as Fm
import ./lanes_end_there.bend as Et
import ./lanes_first_knows.bend as Fk
import ./lanes_idle_run.bend as Ir
import ./lanes_null_counts.bend as Ncn
import ./lanes_null_cells.bend as Cn
import ./lanes_bridge.bend as Br
import ./lanes_end_join.bend as J
import ../../Machine/proofs/floats/numbers.bend as Fn
import ./lanes_null_saves.bend as Sv
import ./lanes_null_kept.bend as Ke
import ./lanes_saved_places.bend as Sp2

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Cells() -> Data:
  Maybe<&2, S.Cells>

def Mu() -> Data:
  Maybe<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def Vs() -> Data:
  List<&2, U32>

# What the lane knows of its slice
# --------------------------------

def mine.of(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +vs: Vs(), h: Ef.Fix(l, two, b, w, vs)) -> Sv.Knows(l, two, b, Gr.U(w), vs):
  match h:
    case Tuple{_, Tuple{+a, Tuple{_, Tuple{+b, Tuple{_, Tuple{+c, _}}}}}}:
      ((a, (%Ir.rel.is(two) : {Me.At(U32, vs, G.Rel(), 0) == Some{_} : Mu()}; b)), c)

def known(+d: M.Disp, +l: Nat, +two: Nat, +b: Bool, +q: U32, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +h3: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Mu()}, +e: {Me.Bit(b) == N.Other(q) : U32}, h: La.Known.at(d, l, q, w, vs, bs)) ->
  Gc.And(Lt.Room(vs), Gc.And({Me.At(U32, vs, G.Vars(), 0) == Some{Gr.U(w)} : Mu()}, Sv.Knows(l, two, b, Gr.U(w), vs))):
  match h:
    case Tuple{Tuple{+fx, Tuple{_, Tuple{+hb, Tuple{+hw, +ln}}}}, _}:
      +rm = {Le.room(vs, Fm.enough(d, vs, ln)) : Lt.Room(vs)}
      (rm, (hw, mine.of(l, two, w, b, vs, Fm.fix.of(l, two, b, w, vs, (%Equal.sym(U32, Me.Bit(b), N.Other(q), e) : Ef.Has(vs, G.Bank(), _); hb), hw, Ef.four(l, two, vs, bs, rm, hl, h3, fx)))))

def other.bit(b: Bool) -> {Me.Bit(U32.is_eq(N.Other(Me.Bit(b)), 1)) == N.Other(Me.Bit(b)) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def other.is(+r: U32, +h: {U32.is_lt(r, 2) == True{} : Bool}) -> {Me.Bit(U32.is_eq(N.Other(r), 1)) == N.Other(r) : U32}:
  (%Br.bit.of(r, h) : {Me.Bit(U32.is_eq(N.Other(_), 1)) == N.Other(_) : U32}; other.bit(U32.is_eq(r, 1)))

def two.back(+c: Sh.Code, +n: U32, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +zv: Vs(), +zb: Mm.Buffers, +w: Yes(Dr.Dry(c, 3)), +e: {L.Does(c, n, Me.St{vs, bs}) == Some{Me.St{zv, zb}} : Mst()}, +h: {Me.Read(zb, 3, 4) == Some{Gr.U(two)} : Mu()}) -> {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Mu()}:
  El.read.back(3, 4, Some{Gr.U(two)}, bs, zb, Dr.dry(c, 3, w)(n)(vs)(bs)(zv)(zb)(e), h)

def less(+l: Nat, +w: Nat, +h: Gc.Le(1n+l, w), +hw: Gc.Le(w, 64n)) -> {U32.is_lt(Gr.U(l), Gr.U(w)) == True{} : Bool}:
  Fn.lt.yes(l, w, Nu.fits.le(Nm.n32(), l, 64n, K.le.trans(l, 1n+l, 64n, K.le.succ(l, l, K.le.refl(l)), K.le.trans(1n+l, w, 64n, h, hw)), {==}), Nu.fits.le(Nm.n32(), w, 64n, hw, {==}), h)

# What the code that saves it touches needs
def Has(+t: N.Turn, +l: Nat, +vs: Vs()) -> Data:
  Gc.And(Cs.Fits(M.Turn.two(t)), Gc.And(Lt.Room(vs), Gc.And({Me.At(U32, vs, G.Vars(), 0) == Some{Gr.U(M.Turn.w(t))} : Mu()}, Sv.Knows(l, M.Turn.two(t), De.Bank(t), Gr.U(M.Turn.w(t)), vs))))

def has(+c: Sh.Code, +v: Cn.Cells(), t: N.Turn, +d: M.Disp, +l: Nat, +w0: Nat, +i: N.Far, +b: S.All, +vs: Vs(), +bs: Mm.Buffers, +zv: Vs(), +zb: Mm.Buffers, +dr: Yes(Dr.Dry(c, 3)), +hl: Gc.Le(1n+l, 64n), +e: {L.Does(c, Gr.U(l), Me.St{vs, bs}) == Some{Me.St{zv, zb}} : Mst()}, h: La.Lies(v, t, d, l, w0, i, b, vs, bs, zv, zb)) -> Has(t, l, vs):
  match t h:
    case N.Turn{+g, +q0, +s, +r, +e0, +w} Tuple{Tuple{+ft, Tuple{+op, _}}, Tuple{+kn, _}}:
      +two = {N.Prog.two(g) : Nat}
      (Ncn.wide(two, zb, Et.longs(d, two, w, zb, ft)), known(d, l, two, U32.is_eq(N.Other(r), 1), r, w, vs, bs, hl, two.back(c, Gr.U(l), two, vs, bs, zv, zb, dr, e, El.two.read(d, two, w, zb, ft)), other.is(r, El.bank.low(zb, two, r, l, w, J.banks.open(Some{i}, g, q0, s, r, e0, w, l, w0, b, zb, op))), kn))

# the word 0, as the code reads it
def sound.by(m: Mu(), +n: U32, +vs: Vs(), +bs: Mm.Buffers, +q: {Me.Exp.eval(Sv.Zero(), n, vs, bs) == m : Mu()}, +r: Lt.Room(vs), +s: L.Sound(n, Me.St{vs, bs})) -> {U32.is_ne(Maybe.default(&2, U32, m, 0), 0) == False{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+y}:
      %Fk.ask(vs, bs, Sh.Exp.at{0, G.K(0)}, n, y, r, q) : {U32.is_ne(_, 0) == False{} : Bool}
      s

def fail.of(+h: L.Here, +y: Me.St, k: L.Knows(h, y)) -> Gc.And(L.Var(y, G.Fail(), 0), L.Sound(L.Here.n(h), y)):
  match k:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{f, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}}}}}:
      (f, a)

# the same of a lane on its way back
def fail.back(+h: L.Here, +y: Me.St, k: L.Knows.back(h, y)) -> Gc.And(L.Var(y, G.Fail(), 0), L.Sound(L.Here.n(h), y)):
  match k:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{f, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}}}}:
      (f, a)

# The end begins as the code that saves the lane
# ----------------------------------------------

def Body() -> Sh.Code:
  G.Group.slice(G.Group.end())

def under(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +w: U32, +zs: Zo.Zones(), +hw: {Me.At(U32, vs, G.Vars(), 0) == Some{w} : Mu()}, +lt: {U32.is_lt(n, w) == True{} : Bool}, h: Zo.Inside(T.Code.touches(L.End(), n, 0, 0, vs, bs), zs)) -> Zo.Inside(Sv.Of(G.Group.end(), n, vs, bs), zs):
  Sp2.in.left(Sv.Of(G.Group.end(), n, vs, bs), T.After(Sv.Ran(G.Group.end(), n, vs, bs), us => cs => Nil{}), zs,
    Sp2.in.next(Maybe.bind(&2, U32, U32, Me.At(U32, vs, G.Vars(), 0), b => Me.Bin.eval(Sh.Bin.lt{}, n, b)), 1, +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), Sv.Of(G.Group.end(), n, vs, bs), Nil{}), T.After(Bool.pick(Mst(), U32.is_ne(x, 0), Sv.Ran(G.Group.end(), n, vs, bs), Some{Me.St{vs, bs}}), us => cs => Nil{})), zs,
      (%Equal.sym(Mu(), Me.At(U32, vs, G.Vars(), 0), Some{w}, hw) : {Maybe.bind(&2, U32, U32, _, b => Me.Bin.eval(Sh.Bin.lt{}, n, b)) == Some{1} : Mu()}; (%Equal.sym(Bool, U32.is_lt(n, w), True{}, lt) : {Some{Me.Bit(_)} == Some{1} : Mu()}; {==})), h))

def Behind() -> Sh.Code:
  G.Seq(Ma.Machine.save(), G.When(G.V(G.On()), G.Seq(G.Report(), G.Hold(G.K(45), G.V(G.Ripe()), G.Hold(G.K(20), G.V(G.Ent()), G.Hold(G.K(21), G.V(G.Join()), G.Hold(G.K(22), G.V(G.Spec()), G.Hold(G.K(44), G.V(G.Fc()), G.Hold(G.K(G.At.ready()), G.V(G.Ready()), G.Hold(G.K(G.At.parity()), Ma.Xor(G.M(G.K(G.At.parity())), G.K(1)), Sh.Code.if{G.V(G.Me()), Ma.Put(0, Ma.Sub(Ma.Add(G.Counts(), G.V(G.Me())), G.V(G.Base())), G.M(G.K(G.At.count())), Ma.End()), G.Owner.end(), Ma.End()}))))))))))

def fails(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +cs: Mm.Buffers, +zs: Zo.Zones(), +e: {Sv.Ran(G.Wrong(), n, vs, bs) == Some{Me.St{us, cs}} : Mst()}, h: Zo.Inside(Sv.Of(G.Group.end(), n, vs, bs), zs)) -> Zo.Inside(Sv.Of(L.Fail.code(), n, us, cs), zs):
  Sp2.in.left(Sv.Of(L.Fail.code(), n, us, cs), T.After(Sv.Ran(L.Fail.code(), n, us, cs), a => b => Sv.Of(Behind(), n, a, b)), zs,
    Sp2.in.after(Sv.Ran(G.Wrong(), n, vs, bs), us, cs, a => b => Sv.Of(G.Seq(L.Fail.code(), Behind()), n, a, b), zs, e,
      Sp2.in.right(Sv.Of(G.Wrong(), n, vs, bs), T.After(Sv.Ran(G.Wrong(), n, vs, bs), a => b => Sv.Of(G.Seq(L.Fail.code(), Behind()), n, a, b)), zs, h)))

# The landings
# ------------

def Dealt(+t: N.Turn, +l: Nat, +code: Nat, +arr: Nat, +xs: Dd.Places()) -> Zo.Zones():
  D.Zones(l, Cu.Dealt(De.Cuts(t, code, arr, xs)))

def worked(+t: N.Turn, +l: Nat, +vs: Vs(), +bs: Mm.Buffers, +code: Nat, +arr: Nat, +xs: Dd.Places(), +o: Yes(Nat.is_lt(l, 64n)), h: Has(t, l, vs), k: Gc.And({Me.At(U32, vs, G.Fail(), 0) == Some{0} : Mu()}, L.Sound(Gr.U(l), Me.St{vs, bs}))) -> Zo.Inside(Sv.Of(L.Save.code(), Gr.U(l), vs, bs), Dealt(t, l, code, arr, xs)):
  match h k:
    case Tuple{+f, Tuple{+rm, Tuple{_, +g}}} Tuple{+h0, +so}:
      Sv.save(l, M.Turn.two(t), De.Bank(t), Gr.U(M.Turn.w(t)), Gr.U(l), vs, bs, code, arr, xs, f, o, g,
        us => cs => e => Sv.clean(Gr.U(l), vs, bs, us, cs, Dealt(t, l, code, arr, xs), h0, sound.by(Me.Exp.eval(Sv.Zero(), Gr.U(l), vs, bs), Gr.U(l), vs, bs, {==}, rm, so), e))

def halted(+t: N.Turn, +l: Nat, +vs: Vs(), +bs: Mm.Buffers, +code: Nat, +arr: Nat, +xs: Dd.Places(), +o: Yes(Nat.is_lt(l, 64n)), +lt: {U32.is_lt(Gr.U(l), Gr.U(M.Turn.w(t))) == True{} : Bool}, h: Has(t, l, vs), +k: Zo.Inside(T.Code.touches(L.End(), Gr.U(l), 0, 0, vs, bs), Dealt(t, l, code, arr, xs))) -> Zo.Inside(Sv.Of(L.Save.code(), Gr.U(l), vs, bs), Dealt(t, l, code, arr, xs)):
  match h:
    case Tuple{+f, Tuple{+rm, Tuple{+hw, +g}}}:
      Sv.save(l, M.Turn.two(t), De.Bank(t), Gr.U(M.Turn.w(t)), Gr.U(l), vs, bs, code, arr, xs, f, o, g,
        us => cs => e => fails(Gr.U(l), vs, bs, us, cs, Dealt(t, l, code, arr, xs), e, under(Gr.U(l), vs, bs, Gr.U(M.Turn.w(t)), Dealt(t, l, code, arr, xs), hw, lt, k)))

def gone(+t: N.Turn, +l: Nat, +vs: Vs(), +bs: Mm.Buffers, +code: Nat, +arr: Nat, +xs: Dd.Places(), +o: Yes(Nat.is_lt(l, 64n)), +h: Has(t, l, vs), +k: Gc.And({Me.At(U32, vs, G.Fail(), 0) == Some{0} : Mu()}, L.Sound(Gr.U(l), Me.St{vs, bs}))) -> Zo.Inside(Sv.Of(L.Left.code(), Gr.U(l), vs, bs), Dealt(t, l, code, arr, xs)):
  match h:
    case Tuple{+f, Tuple{+rm, Tuple{+hw, +g}}}:
      Sv.left(l, M.Turn.two(t), De.Bank(t), Gr.U(M.Turn.w(t)), Gr.U(l), vs, bs, code, arr, xs, f, o, g, worked(t, l, vs, bs, code, arr, xs, o, (f, (rm, (hw, g))), k))

def saves.of(+m: Bool, +h: L.Here, +y: Me.St, +z: Me.St, +b: S.All, +i: N.Far, n: I.New(m, h, y, z, b, i)) -> {L.Does(L.Save.code(), L.Here.n(h), y) == Some{z} : Mst()}:
  match n:
    case Tuple{_, Tuple{e, _}}:
      e

def zones.of(+c: Sh.Code, +n: U32, +p: Me.St, +zs: Zo.Zones(), +l: Nat, +ds: D.Deals(), +es: D.Deals(), +e: {zs == D.Zones(l, ds) : Zo.Zones()}, +d: {ds == es : D.Deals()}, h: Ke.Touched(c, n, p, D.Zones(l, es))) -> Ke.Touched(c, n, p, zs):
  %Equal.sym(Zo.Zones(), zs, D.Zones(l, ds), e) : Ke.Touched(c, n, p, _)
  %Equal.sym(D.Deals(), ds, es, d) : Ke.Touched(c, n, p, D.Zones(l, _))
  h

def zones.to.end(+n: U32, +p: Me.St, +zs: Zo.Zones(), +l: Nat, +ds: D.Deals(), +es: D.Deals(), +e: {zs == D.Zones(l, ds) : Zo.Zones()}, +d: {ds == es : D.Deals()}, h: Ke.Touched(L.End(), n, p, zs)) -> Ke.Touched(L.End(), n, p, D.Zones(l, es)):
  %d : Ke.Touched(L.End(), n, p, D.Zones(l, _))
  %e : Ke.Touched(L.End(), n, p, _)
  h

def Gets(+h: L.Here, +p: Me.St, +z: Me.St, +zs: Zo.Zones()) -> Data:
  Ke.Save(L.Here.n(h), p, z, zs)

def near(+h: L.Here, wi: Gc.And(I.Wide(h), Gc.Le(M.Turn.w(L.Here.t(h)), 64n))) -> Gc.And(Gc.Le(1n+L.Here.l(h), 64n), {U32.is_lt(Gr.U(L.Here.l(h)), Gr.U(M.Turn.w(L.Here.t(h)))) == True{} : Bool}):
  match wi:
    case Tuple{+hl, +hw}:
      (K.le.trans(1n+L.Here.l(h), M.Turn.w(L.Here.t(h)), 64n, hl, hw), less(L.Here.l(h), M.Turn.w(L.Here.t(h)), hl, hw))

def saves(+h: L.Here, p: Me.St, z: Me.St, +v: Cells(), +b: S.All, +i: N.Far, +zs: Zo.Zones(), +ds: D.Deals(), +code: Nat, +arr: Nat, +xs: Dd.Places(), +ez: {zs == D.Zones(L.Here.l(h), ds) : Zo.Zones()}, +ed: {ds == Cu.Dealt(De.Cuts(L.Here.t(h), code, arr, xs)) : D.Deals()}, near: Gc.And(Gc.Le(1n+L.Here.l(h), 64n), {U32.is_lt(Gr.U(L.Here.l(h)), Gr.U(M.Turn.w(L.Here.t(h)))) == True{} : Bool}),
  +li: La.Lies(v, L.Here.t(h), L.Here.d(h), L.Here.l(h), L.Here.w0(h), i, b, Cd.St.vs(p), Cd.St.bs(p), Cd.St.vs(z), Cd.St.bs(z)), end: L.Stopped(L.Here.n(h), p) -> I.New(True{}, h, p, z, b, i) -> Sl.Ending(h, p, zs), la: Wy.Lands(h, p, z, b, i)) -> Gets(h, p, z, zs):
  match p z near li la:
    case Me.St{+pv, +pb} Me.St{+zv, +zb} Tuple{+lo, +lt} +li Inl{Tuple{Tuple{_, Tuple{_, Tuple{+kn, _}}}, +n0}}:
      +p = {Me.St{pv, pb} : Me.St}
      +z = {Me.St{zv, zb} : Me.St}
      +n = L.Here.n(h)
      +l = {L.Here.l(h) : Nat}
      +t = {L.Here.t(h) : N.Turn}
      +es = {Cu.Dealt(De.Cuts(t, code, arr, xs)) : D.Deals()}
      Inl{(saves.of(False{}, h, p, z, b, i, n0), zones.of(G.Group.slice(L.Save.code()), n, p, zs, l, ds, es, ez, ed, worked(t, l, pv, pb, code, arr, xs, K.le.lt(l, 64n, lo), has(L.Save.code(), v, L.Here.t(h), L.Here.d(h), L.Here.l(h), L.Here.w0(h), i, b, pv, pb, zv, zb, {==}, lo, saves.of(False{}, h, p, z, b, i, n0), li), fail.of(h, p, kn))))}
    case Me.St{+pv, +pb} Me.St{+zv, +zb} Tuple{+lo, +lt} +li Inr{Inl{Tuple{+st, +n0}}}:
      +p = {Me.St{pv, pb} : Me.St}
      +z = {Me.St{zv, zb} : Me.St}
      +n = L.Here.n(h)
      +l = {L.Here.l(h) : Nat}
      +t = {L.Here.t(h) : N.Turn}
      +es = {Cu.Dealt(De.Cuts(t, code, arr, xs)) : D.Deals()}
      Inl{(saves.of(True{}, h, p, z, b, i, n0), zones.of(G.Group.slice(L.Save.code()), n, p, zs, l, ds, es, ez, ed, halted(t, l, pv, pb, code, arr, xs, K.le.lt(l, 64n, lo), lt, has(L.Save.code(), v, L.Here.t(h), L.Here.d(h), L.Here.l(h), L.Here.w0(h), i, b, pv, pb, zv, zb, {==}, lo, saves.of(True{}, h, p, z, b, i, n0), li), zones.to.end(n, p, zs, l, ds, es, ez, ed, end(st)(n0)))))}
    case Me.St{+pv, +pb} Me.St{+zv, +zb} Tuple{+lo, +lt} +li Inr{Inr{Inl{Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, +kn}}}}, +n0}}}}:
      +p = {Me.St{pv, pb} : Me.St}
      +z = {Me.St{zv, zb} : Me.St}
      +n = L.Here.n(h)
      +l = {L.Here.l(h) : Nat}
      +t = {L.Here.t(h) : N.Turn}
      +es = {Cu.Dealt(De.Cuts(t, code, arr, xs)) : D.Deals()}
      Inl{(saves.of(False{}, h, p, z, b, i, n0), zones.of(G.Group.slice(L.Save.code()), n, p, zs, l, ds, es, ez, ed, worked(t, l, pv, pb, code, arr, xs, K.le.lt(l, 64n, lo), has(L.Save.code(), v, L.Here.t(h), L.Here.d(h), L.Here.l(h), L.Here.w0(h), i, b, pv, pb, zv, zb, {==}, lo, saves.of(False{}, h, p, z, b, i, n0), li), fail.back(h, p, kn))))}
    case Me.St{+pv, +pb} Me.St{+zv, +zb} Tuple{+lo, +lt} +li Inr{Inr{Inr{Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+kn, _}}}}}, Tuple{+sv, _}}}}}:
      +p = {Me.St{pv, pb} : Me.St}
      +z = {Me.St{zv, zb} : Me.St}
      +n = L.Here.n(h)
      +l = {L.Here.l(h) : Nat}
      +t = {L.Here.t(h) : N.Turn}
      +es = {Cu.Dealt(De.Cuts(t, code, arr, xs)) : D.Deals()}
      Inr{(sv, zones.of(G.Group.slice(L.Left.code()), n, p, zs, l, ds, es, ez, ed, gone(t, l, pv, pb, code, arr, xs, K.le.lt(l, 64n, lo), has(L.Left.code(), v, L.Here.t(h), L.Here.d(h), L.Here.l(h), L.Here.w0(h), i, b, pv, pb, zv, zb, {==}, lo, sv, li), fail.of(h, p, kn))))}

def ended(-Of: So.Rel(), end: Mi.End.touch(Of), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), +zs: Zo.Zones(), +y: Me.St, +u: Me.St, +c: Cells(), +p: Me.St, +z: Me.St, +b: S.All, +i: N.Far, +v: Cells(), +pl: Mi.Place(Of, h0, c0, ds, h, w, zs), +g: Ch.Began(h, w, y, u, c),
  +wi: Ki.With(v, h, i, b, Cd.St.bs(z)), +mo: Wy.Moved(c, v, h, Cd.St.bs(u)), +ta: Wy.Tasked(c, L.Here.l(h), N.All.tasks(L.Here.a(h)), N.All.tasks(b)), +su: Mi.Same(h, Cd.St.bs(u)), +sz: Mi.Same(h, Cd.St.bs(z)), +st: L.Stopped(L.Here.n(h), p), +n: I.New(True{}, h, p, z, b, i), +la: Mi.Last(Of, h0, c0, ds, h, w, zs, p, z, b, i)) -> Sl.Ending(h, p, zs):
  end(False{})(h0)(c0)(ds)(h)(w)(zs)(p)(z)(v)(b)(i)((pl, ((wi, sz), (y, (u, (c, (g, (1n, (c, (L.Here.a(h), (Cd.St.bs(u), ((({==}, ({==}, {==})), su), Inl{(mo, Unit{})}))))))))))))(la)(st)(n)

def land.by(-R: De.Rel(), end: Mi.End.touch(De.Of(R)), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), +zs: Zo.Zones(), +y: Me.St, +u: Me.St, +c: Cells(), +p: Me.St, +z: Me.St, +b: S.All, +i: N.Far, +ez: {zs == D.Zones(L.Here.l(h), ds) : Zo.Zones()}, +kn: Ag.Knows(De.Of(R), h0, c0, ds, h, w), +bo: L.Bounds(h), +g: Ch.Began(h, w, y, u, c), +su: Mi.Same(h, Cd.St.bs(u)), +sz: Mi.Same(h, Cd.St.bs(z)), +ps: L.Pass(L.Here.n(h), y, p), f: Ke.Form(h, ds), e: Wy.Ends(h, u, c, p, z, b, i)) -> Gets(h, p, z, zs):
  match f e:
    case Tuple{+code, Tuple{+arr, Tuple{+xs, Tuple{+ed, _}}}} Tuple{+v, Tuple{Tuple{+wi, +mo}, Tuple{+ta, +la}}}:
      saves(h, p, z, v, b, i, zs, ds, code, arr, xs, ez, ed, near(h, Ke.wide(De.Of(R), h0, c0, ds, h, w, kn)), La.lands.lies(v, h, p, z, b, i, wi, la),
        st => n => ended(De.Of(R), end, h0, c0, ds, h, w, zs, y, u, c, p, z, b, i, v, (ez, (kn, bo)), g, wi, mo, ta, su, sz, st, n, Inl{(y, (u, (c, (g, (ps, (v, ((wi, mo), (ta, la))))))))}), la)

def land.at(-R: De.Rel(), end: Mi.End.touch(De.Of(R)), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), +zs: Zo.Zones(), +y: Me.St, +u: Me.St, +c: Cells(), +p: Me.St, +z: Me.St, +b: S.All, +i: N.Far, pl: Mi.Place(De.Of(R), h0, c0, ds, h, w, zs), +g: Ch.Began(h, w, y, u, c), +e: Wy.Ends(h, u, c, p, z, b, i), +su: Mi.Same(h, Cd.St.bs(u)), +sz: Mi.Same(h, Cd.St.bs(z)), +ps: L.Pass(L.Here.n(h), y, p)) -> Gets(h, p, z, zs):
  match pl:
    case Tuple{+ez, Tuple{+kn, +bo}}:
      land.by(R, end, h0, c0, ds, h, w, zs, y, u, c, p, z, b, i, ez, kn, bo, g, su, sz, ps, Ke.form(R, h0, c0, ds, h, w, kn), e)

# LEMMA
def land(-R: De.Rel(), end: Mi.End.touch(De.Of(R))) -> Ke.Land.touch(De.Of(R)):
  +h0 => +c0 => +ds => +h => +w => +zs => +y => +u => +c => +p => +z => +b => +i => pl => +g => +ps => e => su => sz =>
    land.at(R, end, h0, c0, ds, h, w, zs, y, u, c, p, z, b, i, pl, g, e, su, sz, ps)
