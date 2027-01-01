# Where a lane lands, its turns end
# =================================
#
# The pass in which a lane decides can land where the lane has work (Lands of ./lanes_stay_ways.bend). When the lane ended there without a turn, it would leave buffers that have the same cells and the state of the tasks after it.
#
#   LEMMA land

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/dry.bend as Dr
import ../../Machine/proofs/first_start.bend as Fi
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/names.bend as Na
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/places.bend as P
import ../../Machine/proofs/rooms.bend as Ro
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/sizes.bend as Sz
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/width.bend as Wd
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_main.bend as M
import ./lanes_lane.bend as Lane
import ./lanes_links.bend as Ln
import ./lanes_end_step.bend as St
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/nat.bend as Nt
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/report_text.bend as Y
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/together_step.bend as Ts
import ./lanes_still.bend as Q
import ./lanes_end_facts.bend as Ef
import ./lanes_end_words.bend as Ew
import ./lanes_end_report.bend as Er
import ./lanes_end_skip.bend as Es
import ./lanes_end_there.bend as Et
import ./lanes_end_own.bend as Eo
import ./lanes_end_move.bend as Em
import ./lanes_end_run.bend as Ru
import ./lanes_end_told.bend as Tl
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/owner_text.bend as Tx
import ../../Machine/proofs/owner.bend as Ow
import ../../Machine/proofs/banks_text.bend as Bn
import ../../Machine/proofs/assign.bend as A
import ./lanes_owner.bend as Ob
import ../../../../Shared/proofs/numop.bend as No
import ./lanes_end_vars.bend as Va
import ./lanes_end_lanes.bend as La
import ./lanes_end_shown.bend as Shn
import ./lanes_end_first.bend as Fw
import ./lanes_end_near.bend as Ne
import ./lanes_end_count.bend as Co
import ./lanes_end_code.bend as Cc
import ./lanes_end_banks.bend as Ba
import ./lanes_end_one.bend as On
import ./lanes_end_says.bend as Sa
import ./lanes_still_state.bend as As
import ../../Machine/proofs/banks_steps_text.bend as X
import ./lanes_end_ran.bend as Ra
import ./lanes_end_host.bend as Ho
import ./lanes_end_ids.bend as Id
import ./lanes_end_stay.bend as Stay
import ../../Machine/proofs/slice_view.bend as Sv
import ./lanes_end_rests.bend as Re
import ./lanes_end_pages.bend as Pg
import ./lanes_now.bend as N
import ./lanes_bridge.bend as Br
import ../../Machine/proofs/banks.bend as Bk
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_end_from.bend as Fm
import ./lanes_end_few.bend as Few
import ./lanes_end_helper.bend as He
import ./lanes_end_root.bend as Root
import ./lanes_still_end.bend as E
import ./lanes_end_other.bend as Ot
import ./lanes_boots.bend as Boots
import ./lanes_end_join.bend as J
import ./lanes_end_joins.bend as J1
import ./lanes_went_still.bend as Ws
import ./lanes_open.bend as Lo
import ./lanes_rests_went.bend as Rw
import ./lanes_still_task.bend as Ta
import ./lanes_went.bend as We
import ./lanes_end_law.bend as El
import ./lanes_patch.bend as Pt
import ./lanes_null_end.bend as Nz
import ./lanes_far_plain.bend as Pl
import ./lanes_stood.bend as Sd
import ./lanes_null_cells.bend as Cn
import ./lanes_stay_ways.bend as Wy
import ./lanes_null_tells.bend as Nl
import ./lanes_null_ready.bend as Nr
import ./lanes_null_put.bend as Np
import ./lanes_null_status.bend as Ns
import ./lanes_inside_law.bend as I
import ./lanes_stay_kind.bend as Ki
import ../../Shader/proofs/code.bend as Cd

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Ht(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat) -> N.Turn:
  E.Turn(g, q0, s, r, e, Bn.Pow(c))

def Known(+d: M.Disp, +l: Nat, +r: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And({Me.Code.run(Lane.Fixed.code(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}, Gc.And(Fm.Stays(Lane.Words.code(l), Gr.U(l), vs, bs), Gc.And(Ef.Has(vs, G.Bank(), N.Other(Me.Bit(r))), Gc.And(Ef.Has(vs, G.Vars(), Gr.U(w)), {List.length(&2, U32, vs) == List.length(&2, U32, M.Vars(d)) : Nat})))), Fm.Stays(Lane.Lo.code(l), Gr.U(l), vs, bs))

# the first lane has no fault, or it is not where its turns end
def First(l: Nat, +i: N.Far, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Gc.Alt(Lane.Sound(0, Me.St{vs, bs}), El.First(Some{i}, 0n))
    case 1n+_:
      Unit

# The first lane where its turns end
# ----------------------------------

def over.of(+cl: Cn.Cells(), +ix: Maybe<&2, N.Far>, +g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +w0: Nat, +a: S.All, +vs: Vs(), +bs: Mm.Buffers, +yb: Mm.Buffers, +hc: Gc.Le(c, 6n), +hl: Gc.Le(1n, Bn.Pow(c)), +sm: Sw.Small(N.Prog.two(g)), +vw: Root.View(N.Prog.two(g), yb), +fh: Ta.Fresh(ix, 0n), +op: Lane.Open.far(ix, Ht(g, q0, s, r, e, c), 0n, w0, a, yb), +wi: Cn.With(cl, ix, Ht(g, q0, s, r, e, c), 0n, w0, a, yb), h: Hp.Ex(Mm.Buffers, z => J1.Led(N.Prog.two(g), r, c, vs, bs, yb, z))) -> Hp.Ex(Mm.Buffers, z => Nl.Done(cl, ix, Ht(g, q0, s, r, e, c), 0n, w0, a, r, yb, z)):
  match h:
    case (+z, ((_, (+an, (+tk, _))), (+q, (+en, (+jo, (+rd, (+cs, (+wo, (+v, (+kn, +ho)))))))))):
      +w = {Bn.Pow(c) : Nat}
      +t = {Ht(g, q0, s, r, e, c) : N.Turn}
      +two = {N.Prog.two(g) : Nat}
      +bk = {Ba.banks(0n, r, Me.Bit(r), two, w, yb, z, hl, (c, (hc, {==})), an, J.banks.open(ix, g, q0, s, Me.Bit(r), e, w, 0n, w0, a, yb, op), tk) : N.Banks.now(z, two, Me.Bit(r), 1n, w)}
      (z, ((an, tk), (El.short.first(r, two, c, yb, cs, wo, v, z, ho), Cn.within(cl, ix, g, q0, s, r, e, w, 0n, w0, a, yb, z, an, (Inr{fh}, El.asked.own(two, yb, z, El.question(ix, t, w0, a, yb, op))), hl, El.pow.low(c, hc), J1.first.tells(ix, g, q0, s, r, e, c, w0, a, yb, z, q, en, jo, rd, cs, wo, v, sm, vw, bk, El.question(ix, t, w0, a, yb, op), El.fits.host(ix, t, w0, a, yb, op), an, kn, ho), op, wi))))

def over(+cl: Cn.Cells(), +ix: Maybe<&2, N.Far>, +g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +w0: Nat, +a: S.All, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hc: Gc.Le(c, 6n), +hl: Gc.Le(1n, Bn.Pow(c)), +g0: Et.Longs(N.Prog.two(g), yb), +wh: M.Whole(yb, 1), +rn: {T.Code(Lane.Save.code(), Gr.U(0n), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +en: Le.Enough(vs), +va: El.Vars(0n, N.Prog.two(g), Bool.not(r), Bn.Pow(c), vs, bs), +fh: Ta.Fresh(ix, 0n),
  +op: Lane.Open.far(ix, Ht(g, q0, s, r, e, c), 0n, w0, a, yb), +wi: Cn.With(cl, ix, Ht(g, q0, s, r, e, c), 0n, w0, a, yb)) -> Hp.Ex(Mm.Buffers, z => Nl.Done(cl, ix, Ht(g, q0, s, r, e, c), 0n, w0, a, r, yb, z)):
  +two = {N.Prog.two(g) : Nat}
  +sm = {Et.small(two, yb, g0) : Sw.Small(two)}
  +vw = {Re.view(0n, two, yb, {==}, g0) : Root.View(two, yb)}
  +fx = {El.fix.vars(0n, two, Bool.not(r), Bn.Pow(c), vs, bs, va) : Ef.Fix(0n, two, Bool.not(r), Bn.Pow(c), vs)}
  over.of(cl, ix, g, q0, s, r, e, c, w0, a, vs, bs, yb, hc, hl, sm, vw, fh, op, wi, J1.led(two, r, c, vs, bs, yb, hc, g0, wh, El.first.vars(two, Bool.not(r), c, vs, bs, va),
    Ra.half(0n, two, Bool.not(r), Bn.Pow(c), vs, bs, yv, yb, {==}, El.lane.lt(0n, c, hc, hl), El.width.has(0n, two, Bool.not(r), Bn.Pow(c), vs, fx), Few.first(g, q0, s, Me.Bit(r), e, Bn.Pow(c), w0, a, yb, sm, vw, El.plain.open(ix, Ht(g, q0, s, r, e, c), 0n, w0, a, yb, op)), en, fx, g0, rn)))

def longs.before(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +g0: Et.Longs(two, yb), +rn: {T.Code(Lane.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}) -> Et.Longs(two, bs):
  Et.longs.move(two, yb, bs, Equal.sym(Mu(), W.Size(yb, 0), W.Size(bs, 0), Sz.sizes(Lane.Save.code(), 0, {==})(Gr.U(l))(vs)(bs)(yv)(yb)(rn)), g0)

def aside(+two: Nat, +r: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, h: El.Vars(0n, two, Bool.not(r), w, vs, bs)) -> Fm.Aside(two, vs, bs):
  match h:
    case (+rm, (+g, (+fx, (+wo, _)))):
      K.p2.snd(Re.Mode(two, vs, bs), Fm.Aside(two, vs, bs), Fm.two.words(two, Bool.not(r), w, vs, bs, rm, g, fx, wo))

# The save
# --------

def saved(l: Nat, +cl: Cn.Cells(), +g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +w0: Nat, +i: N.Far, +a: S.All, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hc: Gc.Le(c, 6n), +hl: Gc.Le(1n+l, Bn.Pow(c)), +g0: Et.Longs(N.Prog.two(g), yb), +wh: M.Whole(yb, 1), +rn: {T.Code(Lane.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +op: Lane.Open.far(Some{i}, Ht(g, q0, s, r, e, c), l, w0, a, yb), +wi: Cn.With(cl, Some{i}, Ht(g, q0, s, r, e, c), l, w0, a, yb),
  fh: First(l, i, vs, bs), va: Gc.And(Le.Enough(vs), El.Vars(l, N.Prog.two(g), Bool.not(r), Bn.Pow(c), vs, bs))) -> Hp.Ex(Mm.Buffers, z => Nl.Done(cl, Some{i}, Ht(g, q0, s, r, e, c), l, w0, a, r, yb, z)):
  match l fh va:
    case 0n Inr{+fh} Tuple{+en, +va}:
      over(cl, Some{i}, g, q0, s, r, e, c, w0, a, vs, bs, yv, yb, hc, hl, g0, wh, rn, en, va, fh, op, wi)
    case 0n Inl{so} Tuple{+en, +va}:
      +two = {N.Prog.two(g) : Nat}
      Nl.null(0n, cl, Some{i}, g, q0, s, r, e, c, w0, a, vs, bs, yv, yb, hc, hl, g0, wh, rn, en, va, Ns.status(two, Bool.not(r), Bn.Pow(c), vs, bs, yv, yb, Le.room(vs, en), longs.before(0n, two, vs, bs, yv, yb, g0, rn), El.fix.vars(0n, two, Bool.not(r), Bn.Pow(c), vs, bs, va), so, rn, aside(two, r, Bn.Pow(c), vs, bs, va)), op, wi)
    case 1n++k _ Tuple{+en, +va}:
      Nl.null(1n+k, cl, Some{i}, g, q0, s, r, e, c, w0, a, vs, bs, yv, yb, hc, hl, g0, wh, rn, en, va, Unit{}, op, wi)

# The save with the word 17
# -------------------------

def keep(+k: U32, +x: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +nv: {Na.Never(Lane.Save.code(), k) == True{} : Bool}, +e: {T.Code(Lane.Save.code(), n, vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, h: Ef.Has(vs, k, x)) -> Ef.Has(us, k, x):
  Equal.trans(Mu(), Me.At(U32, us, k, 0), Me.At(U32, vs, k, 0), Some{x}, Na.names(Lane.Save.code(), k, nv)(n)(vs)(bs)(us)(ds)(e), h)

def fix(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +e: {T.Code(Lane.Save.code(), n, vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, h: Ef.Fix(l, two, b, w, vs)) -> Ef.Fix(l, two, b, w, us):
  match h:
    case (h0, (h1, (h2, (h3, (h4, (h5, h6)))))):
      (keep(G.Me(), Gr.U(l), n, vs, bs, us, ds, {==}, e, h0), (keep(G.Base(), Ln.Start(l, two), n, vs, bs, us, ds, {==}, e, h1), (keep(Ma.Two(), Gr.U(two), n, vs, bs, us, ds, {==}, e, h2), (keep(G.Rel(), Ar.Real(Ar.Wrd{1n, 0}, Ln.Areas(Ln.Halves(two))), n, vs, bs, us, ds, {==}, e, h3),
        (keep(G.On(), 1, n, vs, bs, us, ds, {==}, e, h4), (keep(G.Bank(), Me.Bit(b), n, vs, bs, us, ds, {==}, e, h5), keep(G.Vars(), Gr.U(w), n, vs, bs, us, ds, {==}, e, h6)))))))

def enough(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +e: {T.Code(Lane.Save.code(), n, vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, h: Le.Enough(vs)) -> Le.Enough(us):
  %Equal.sym(Nat, List.length(&2, U32, us), List.length(&2, U32, vs), Le.lens(Lane.Save.code(), {==})(n)(vs)(bs)(us)(ds)(e)) : {Nat.is_le(U32.to_nat(G.Vars()), _) == True{} : Bool}
  h

def put.vars(+l: Nat, +two: Nat, +yv: Vs(), +yb: Mm.Buffers, +zv: Vs(), +zb: Mm.Buffers, +e: {T.Code(Np.Hold(), Gr.U(l), yv, yb) == Some{Me.St{zv, zb}} : Maybe<&2, Me.St>}, h: Hp.Ex(Mm.Buffers, cs => Np.Did(l, two, Gr.U(l), yv, yb, cs))) -> {yv == zv : Vs()}:
  match h:
    case (+cs, (+a, _)):
      +m = T.Code(Np.Hold(), Gr.U(l), yv, yb)
      Equal.cong(Me.St, Vs(), x => Cd.St.vs(x), Me.St{yv, cs}, Me.St{zv, zb}, K.some.inj(Me.St, Me.St{yv, cs}, Me.St{zv, zb}, Equal.trans(Maybe<&2, Me.St>, Some{Me.St{yv, cs}}, m, Some{Me.St{zv, zb}}, Equal.sym(Maybe<&2, Me.St>, m, Some{Me.St{yv, cs}}, a), e)))

def put.same(+l: Nat, +two: Nat, +yv: Vs(), +yb: Mm.Buffers, +zv: Vs(), +zb: Mm.Buffers, +e: {T.Code(Np.Hold(), Gr.U(l), yv, yb) == Some{Me.St{zv, zb}} : Maybe<&2, Me.St>}, h: Hp.Ex(Mm.Buffers, cs => Np.Did(l, two, Gr.U(l), yv, yb, cs))) -> Np.Put(l, two, yb, zb):
  match h:
    case (+cs, (+a, p)):
      %Ru.same.bufs(T.Code(Np.Hold(), Gr.U(l), yv, yb), yv, cs, zv, zb, a, e) : Np.Put(l, two, yb, _)
      p

# what vars.of of ./lanes_end_law.bend gives, from the buffers before
def vars.at(+d: M.Disp, +l: Nat, +two: Nat, +r: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +h3: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Mu()}, +gb: Et.Longs(two, bs), h: Known(d, l, r, w, vs, bs)) -> Gc.And(Le.Enough(vs), El.Vars(l, two, Bool.not(r), w, vs, bs)):
  match h:
    case ((+fx, (+wo, (+hb, (+hw, +ln)))), +lc):
      +en = {Fm.enough(d, vs, ln) : Le.Enough(vs)}
      +rm = {Le.room(vs, en) : L.Room(vs)}
      (en, (rm, (gb, (Fm.fix.of(l, two, Bool.not(r), w, vs, (%Bk.other(r) : Ef.Has(vs, G.Bank(), _); hb), hw, Ef.four(l, two, vs, bs, rm, hl, h3, fx)), (wo, lc)))))

# the last buffer, which no code of the lane writes
def read.before(+two: Nat, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +zv: Vs(), +zb: Mm.Buffers, +rn: {T.Code(Lane.Save.code(), n, vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +e: {T.Code(Np.Hold(), n, yv, yb) == Some{Me.St{zv, zb}} : Maybe<&2, Me.St>}, +h: {Me.Read(zb, 3, 4) == Some{Gr.U(two)} : Mu()}) -> {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Mu()}:
  El.read.back(3, 4, Some{Gr.U(two)}, bs, yb, Dr.dry(Lane.Save.code(), 3, {==})(n)(vs)(bs)(yv)(yb)(rn), El.read.back(3, 4, Some{Gr.U(two)}, yb, zb, Dr.dry(Np.Hold(), 3, {==})(n)(yv)(yb)(zv)(zb)(e), h))

def read.cut(+x: U32, +two: Nat, +n: U32, +yv: Vs(), +yb: Mm.Buffers, +zv: Vs(), +zb: Mm.Buffers, +e: {T.Code(Nr.Hold(x), n, yv, yb) == Some{Me.St{zv, zb}} : Maybe<&2, Me.St>}, +h: {Me.Read(zb, 3, 4) == Some{Gr.U(two)} : Mu()}) -> {Me.Read(yb, 3, 4) == Some{Gr.U(two)} : Mu()}:
  El.read.back(3, 4, Some{Gr.U(two)}, yb, zb, Dr.dry(Nr.Hold(x), 3, {==})(n)(yv)(yb)(zv)(zb)(e), h)

def goes.at(+cl: Cn.Cells(), +g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +k: Nat, +w0: Nat, +i: N.Far, +a: S.All, +yb: Mm.Buffers, +hc: Gc.Le(c, 6n), +hl: Gc.Le(2n+k, Bn.Pow(c)), +g0: Et.Longs(N.Prog.two(g), yb), +op: Lane.Open.far(Some{i}, Ht(g, q0, s, r, e, c), 1n+k, w0, a, yb), +wi: Cn.With(cl, Some{i}, Ht(g, q0, s, r, e, c), 1n+k, w0, a, yb), h: Hp.Ex(Mm.Buffers, z => Np.Ended(k, N.Prog.two(g), r, Bn.Pow(c), yb, z))) -> Hp.Ex(Mm.Buffers, z => Nl.Done(cl, Some{i}, Ht(g, q0, s, r, e, c), 1n+k, w0, a, r, yb, z)):
  match h:
    case (+z, ((+an, (+tk, +th)), (+q, (+en, (+jo, (+rd, (+cs, +kn))))))):
      +w = {Bn.Pow(c) : Nat}
      +ix = {Some{i} : Maybe<&2, N.Far>}
      +two = {N.Prog.two(g) : Nat}
      +bk = {Ba.banks(1n+k, r, Me.Bit(r), two, w, yb, z, hl, (c, (hc, {==})), an, J.banks.open(ix, g, q0, s, Me.Bit(r), e, w, 1n+k, w0, a, yb, op), tk) : N.Banks.now(z, two, Me.Bit(r), 2n+k, w)}
      (z, ((an, tk), (El.short.other(k, r, two, yb, z, g0, an), Cn.within(cl, ix, g, q0, s, r, e, w, 1n+k, w0, a, yb, z, an, (Inl{th}, Unit{}), hl, El.pow.low(c, hc), J.helper.tells(ix, g, q0, s, r, e, w, k, w0, a, yb, z, q, en, jo, rd, cs, bk, an, J.epoch.open(ix, Ht(g, q0, s, r, e, c), k, w0, a, yb, op), kn), op, wi))))

def goes.vars(+x: U32, +cl: Cn.Cells(), +g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +k: Nat, +w0: Nat, +i: N.Far, +a: S.All, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +mv: Vs(), +mb: Mm.Buffers, +zv: Vs(), +zb: Mm.Buffers, +hc: Gc.Le(c, 6n), +hl: Gc.Le(2n+k, Bn.Pow(c)), +g0: Et.Longs(N.Prog.two(g), zb), +wh: M.Whole(zb, 1), +rn: {T.Code(Lane.Save.code(), Gr.U(1n+k), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +e2: {T.Code(Np.Hold(), Gr.U(1n+k), yv, yb) == Some{Me.St{mv, mb}} : Maybe<&2, Me.St>},
  +e3: {T.Code(Nr.Hold(x), Gr.U(1n+k), mv, mb) == Some{Me.St{zv, zb}} : Maybe<&2, Me.St>}, +gy: Et.Longs(N.Prog.two(g), yb), +gm: Et.Longs(N.Prog.two(g), mb),
  +op: Lane.Open.far(Some{i}, Ht(g, q0, s, r, e, c), 1n+k, w0, a, zb), +wi: Cn.With(cl, Some{i}, Ht(g, q0, s, r, e, c), 1n+k, w0, a, zb), va: Gc.And(Le.Enough(vs), El.Vars(1n+k, N.Prog.two(g), Bool.not(r), Bn.Pow(c), vs, bs))) -> Hp.Ex(Mm.Buffers, z => Nl.Done(cl, Some{i}, Ht(g, q0, s, r, e, c), 1n+k, w0, a, r, zb, z)):
  match va:
    case (+en, +va):
      +w = {Bn.Pow(c) : Nat}
      +two = {N.Prog.two(g) : Nat}
      +n = Gr.U(1n+k)
      +b = {Bool.not(r) : Bool}
      +hi = {K.le.trans(2n+k, w, 64n, hl, El.pow.low(c, hc)) : Gc.Le(2n+k, 64n)}
      +fx = {El.fix.vars(1n+k, two, b, w, vs, bs, va) : Ef.Fix(1n+k, two, b, w, vs)}
      +fy = {fix(1n+k, two, b, w, n, vs, bs, yv, yb, rn, fx) : Ef.Fix(1n+k, two, b, w, yv)}
      +ry = {Le.room(yv, enough(n, vs, bs, yv, yb, rn, en)) : L.Room(yv)}
      +d = Np.put(1n+k, two, b, w, n, yv, yb, hi, ry, gy, fy)
      +y = {put.same(1n+k, two, yv, yb, mv, mb, e2, d) : Np.Put(1n+k, two, yb, mb)}
      +ev = {put.vars(1n+k, two, yv, yb, mv, mb, e2, d) : {yv == mv : Vs()}}
      +rz = {(%ev : L.Room(_); ry) : L.Room(mv)}
      +fz = {(%ev : Ef.Fix(1n+k, two, b, w, _); fy) : Ef.Fix(1n+k, two, b, w, mv)}
      +z = {Nr.put.same(x, 1n+k, two, n, mv, mb, zv, zb, e3, Nr.put(x, 1n+k, two, b, w, n, mv, mb, hi, rz, gm, fz)) : Nr.Put(x, 1n+k, two, mb, zb)}
      +few = {Few.other(g, q0, s, Me.Bit(r), e, w, k, w0, a, zb, hi, Et.small(two, zb, g0), El.plain.open(Some{i}, Ht(g, q0, s, r, e, c), 1n+k, w0, a, zb, op)) : Ru.Few(1n+k, two, zb)}
      goes.at(cl, g, q0, s, r, e, c, k, w0, i, a, zb, hc, hl, g0, op, wi, Nr.ended(x, k, two, r, w, vs, bs, yv, yb, mb, zb, hi, g0, wh, va, fx, en, rn, y, z, Nr.few.back(x, 1n+k, two, mb, zb, hi, z, few)))

def runs(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +y: Me.St, h: {T.Code(Lane.Left.save(), n, vs, bs) == Some{y} : Maybe<&2, Me.St>}) -> Ef.Two.runs(T.Code(Lane.Save.code(), n, vs, bs), Np.Hold(), n, y):
  Ef.goes(T.Code(Lane.Save.code(), n, vs, bs), Np.Hold(), n, y, Equal.trans(Maybe<&2, Me.St>, T.Goes(T.Code(Lane.Save.code(), n, vs, bs), Np.Hold(), n), T.Code(Lane.Left.save(), n, vs, bs), Some{y}, Equal.sym(Maybe<&2, Me.St>, T.Code(Lane.Left.save(), n, vs, bs), T.Goes(T.Code(Lane.Save.code(), n, vs, bs), Np.Hold(), n), Ef.seq(Lane.Save.code(), Np.Hold(), n, vs, bs)), h))

def runs.cut(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +y: Me.St, h: {T.Code(Lane.Left.code(), n, vs, bs) == Some{y} : Maybe<&2, Me.St>}) -> Ef.Two.runs(T.Code(Lane.Left.save(), n, vs, bs), Nr.Cut(), n, y):
  Ef.goes(T.Code(Lane.Left.save(), n, vs, bs), Nr.Cut(), n, y, Equal.trans(Maybe<&2, Me.St>, T.Goes(T.Code(Lane.Left.save(), n, vs, bs), Nr.Cut(), n), T.Code(Lane.Left.code(), n, vs, bs), Some{y}, Equal.sym(Maybe<&2, Me.St>, T.Code(Lane.Left.code(), n, vs, bs), T.Goes(T.Code(Lane.Left.save(), n, vs, bs), Nr.Cut(), n), Ef.seq(Lane.Left.save(), Nr.Cut(), n, vs, bs)), h))

def left.cut(+x: U32, +cl: Cn.Cells(), +g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +i: N.Far, +a: S.All, +vs: Vs(), +bs: Mm.Buffers, +mv: Vs(), +mb: Mm.Buffers, +zv: Vs(), +zb: Mm.Buffers, +hc: Gc.Le(c, 6n), +hl: Gc.Le(2n+k, Bn.Pow(c)), +ft: M.Fits(d, N.Prog.two(g), Bn.Pow(c), zb), +op: Lane.Open.far(Some{i}, Ht(g, q0, s, r, e, c), 1n+k, w0, a, zb), +wi: Cn.With(cl, Some{i}, Ht(g, q0, s, r, e, c), 1n+k, w0, a, zb), +kn: Known(d, 1n+k, r, Bn.Pow(c), vs, bs),
  +e3: {T.Code(Nr.Hold(x), Gr.U(1n+k), mv, mb) == Some{Me.St{zv, zb}} : Maybe<&2, Me.St>}, h: Ef.Two.runs(T.Code(Lane.Save.code(), Gr.U(1n+k), vs, bs), Np.Hold(), Gr.U(1n+k), Me.St{mv, mb})) -> Hp.Ex(Mm.Buffers, z => Nl.Done(cl, Some{i}, Ht(g, q0, s, r, e, c), 1n+k, w0, a, r, zb, z)):
  match h:
    case (+yv, (+yb, (+rn, +e2))):
      +w = {Bn.Pow(c) : Nat}
      +two = {N.Prog.two(g) : Nat}
      +n = Gr.U(1n+k)
      +g0 = {Et.longs(d, two, w, zb, ft) : Et.Longs(two, zb)}
      +gm = {Et.longs.move(two, zb, mb, Equal.sym(Mu(), W.Size(zb, 0), W.Size(mb, 0), Sz.sizes(Nr.Hold(x), 0, {==})(n)(mv)(mb)(zv)(zb)(e3)), g0) : Et.Longs(two, mb)}
      +gy = {Et.longs.move(two, mb, yb, Equal.sym(Mu(), W.Size(mb, 0), W.Size(yb, 0), Sz.sizes(Np.Hold(), 0, {==})(n)(yv)(yb)(mv)(mb)(e2)), gm) : Et.Longs(two, yb)}
      goes.vars(x, cl, g, q0, s, r, e, c, k, w0, i, a, vs, bs, yv, yb, mv, mb, zv, zb, hc, hl, g0, El.whole(d, two, w, zb, ft), rn, e2, e3, gy, gm, op, wi,
        vars.at(d, 1n+k, two, r, w, vs, bs, K.le.trans(2n+k, w, 64n, hl, El.pow.low(c, hc)), read.before(two, n, vs, bs, yv, yb, mv, mb, rn, e2, read.cut(x, two, n, mv, mb, zv, zb, e3, El.two.read(d, two, w, zb, ft))), longs.before(1n+k, two, vs, bs, yv, yb, gy, rn), kn))

def left.at(+cl: Cn.Cells(), +g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +i: N.Far, +a: S.All, +vs: Vs(), +bs: Mm.Buffers, +mv: Vs(), +mb: Mm.Buffers, +zv: Vs(), +zb: Mm.Buffers, +hc: Gc.Le(c, 6n), +hl: Gc.Le(2n+k, Bn.Pow(c)), +ft: M.Fits(d, N.Prog.two(g), Bn.Pow(c), zb), +op: Lane.Open.far(Some{i}, Ht(g, q0, s, r, e, c), 1n+k, w0, a, zb), +wi: Cn.With(cl, Some{i}, Ht(g, q0, s, r, e, c), 1n+k, w0, a, zb), +kn: Known(d, 1n+k, r, Bn.Pow(c), vs, bs),
  rn: {T.Code(Lane.Left.save(), Gr.U(1n+k), vs, bs) == Some{Me.St{mv, mb}} : Maybe<&2, Me.St>}, h: Hp.Ex(U32, x => {T.Code(Nr.Hold(x), Gr.U(1n+k), mv, mb) == Some{Me.St{zv, zb}} : Maybe<&2, Me.St>})) -> Hp.Ex(Mm.Buffers, z => Nl.Done(cl, Some{i}, Ht(g, q0, s, r, e, c), 1n+k, w0, a, r, zb, z)):
  match h:
    case (+x, +e3):
      left.cut(x, cl, g, q0, s, r, e, c, d, k, w0, i, a, vs, bs, mv, mb, zv, zb, hc, hl, ft, op, wi, kn, e3, runs(Gr.U(1n+k), vs, bs, Me.St{mv, mb}, rn))

def left(+cl: Cn.Cells(), +g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +i: N.Far, +a: S.All, +vs: Vs(), +bs: Mm.Buffers, +zv: Vs(), +zb: Mm.Buffers, +hc: Gc.Le(c, 6n), +hl: Gc.Le(2n+k, Bn.Pow(c)), +ft: M.Fits(d, N.Prog.two(g), Bn.Pow(c), zb), +op: Lane.Open.far(Some{i}, Ht(g, q0, s, r, e, c), 1n+k, w0, a, zb), +wi: Cn.With(cl, Some{i}, Ht(g, q0, s, r, e, c), 1n+k, w0, a, zb), +kn: Known(d, 1n+k, r, Bn.Pow(c), vs, bs), x: Ef.Two.runs(T.Code(Lane.Left.save(), Gr.U(1n+k), vs, bs), Nr.Cut(), Gr.U(1n+k), Me.St{zv, zb})) ->
  Hp.Ex(Mm.Buffers, z => Nl.Done(cl, Some{i}, Ht(g, q0, s, r, e, c), 1n+k, w0, a, r, zb, z)):
  match x:
    case (+mv, (+mb, (rn, e3))):
      left.at(cl, g, q0, s, r, e, c, d, k, w0, i, a, vs, bs, mv, mb, zv, zb, hc, hl, ft, op, wi, kn, rn, Nr.cut(Gr.U(1n+k), mv, mb, Me.St{zv, zb}, e3))

# For each bank and each number of lanes
# --------------------------------------

def Known.at(+d: M.Disp, +l: Nat, +r: U32, +w: Nat, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And({Me.Code.run(Lane.Fixed.code(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}, Gc.And(Fm.Stays(Lane.Words.code(l), Gr.U(l), vs, bs), Gc.And(Ef.Has(vs, G.Bank(), N.Other(r)), Gc.And(Ef.Has(vs, G.Vars(), Gr.U(w)), {List.length(&2, U32, vs) == List.length(&2, U32, M.Vars(d)) : Nat})))), Fm.Stays(Lane.Lo.code(l), Gr.U(l), vs, bs))

def Ran(+l: Nat, +i: N.Far, +vs: Vs(), +bs: Mm.Buffers, +zv: Vs(), +zb: Mm.Buffers) -> Data:
  Gc.Alt(Gc.And({T.Code(Lane.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{zv, zb}} : Maybe<&2, Me.St>}, First(l, i, vs, bs)), Gc.And({T.Code(Lane.Left.code(), Gr.U(l), vs, bs) == Some{Me.St{zv, zb}} : Maybe<&2, Me.St>}, Lane.Either.lane(l, Empty, Unit)))

def Lies(+cl: Cn.Cells(), +t: N.Turn, +d: M.Disp, +l: Nat, +w0: Nat, +i: N.Far, +b: S.All, +vs: Vs(), +bs: Mm.Buffers, +zv: Vs(), +zb: Mm.Buffers) -> Data:
  Gc.And(Gc.And(M.Fits(d, N.Turn.two(t), M.Turn.w(t), zb), Gc.And(Lane.Open.far(Some{i}, t, l, w0, b, zb), Cn.With(cl, Some{i}, t, l, w0, b, zb))), Gc.And(Known.at(d, l, Lane.Turn.r(t), M.Turn.w(t), vs, bs), Ran(l, i, vs, bs, zv, zb)))

# THE STATE AFTER A LANE THAT ENDS THERE. yb: where it landed
def Null(+cl: Cn.Cells(), +t: N.Turn, +l: Nat, +w0: Nat, +i: N.Far, +b: S.All, +yb: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Hp.Ex(Bool, r => Gc.And({Me.Bit(r) == Lane.Turn.r(t) : U32}, Nl.Done(cl, Some{i}, t, l, w0, b, r, yb, z)))

def Goal(+cl: Cn.Cells(), +t: N.Turn, +d: M.Disp, +l: Nat, +w0: Nat, +i: N.Far, +b: S.All, +vs: Vs(), +bs: Mm.Buffers, +zv: Vs(), +zb: Mm.Buffers) -> Type:
  Lies(cl, t, d, l, w0, i, b, vs, bs, zv, zb) -> Hp.Ex(Mm.Buffers, z => Null(cl, t, l, w0, i, b, zb, z))

def pack(+cl: Cn.Cells(), +g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +l: Nat, +w0: Nat, +i: N.Far, +b: S.All, +yb: Mm.Buffers, h: Hp.Ex(Mm.Buffers, z => Nl.Done(cl, Some{i}, Ht(g, q0, s, r, e, c), l, w0, b, r, yb, z))) -> Hp.Ex(Mm.Buffers, z => Null(cl, Ht(g, q0, s, r, e, c), l, w0, i, b, yb, z)):
  match h:
    case (+z, x):
      (z, (r, ({==}, x)))

def core.ran(l: Nat, +cl: Cn.Cells(), +g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +d: M.Disp, +w0: Nat, +i: N.Far, +b: S.All, +vs: Vs(), +bs: Mm.Buffers, +zv: Vs(), +zb: Mm.Buffers, +hc: Gc.Le(c, 6n), +hl: Gc.Le(1n+l, Bn.Pow(c)), +ft: M.Fits(d, N.Prog.two(g), Bn.Pow(c), zb), +op: Lane.Open.far(Some{i}, Ht(g, q0, s, r, e, c), l, w0, b, zb), +wi: Cn.With(cl, Some{i}, Ht(g, q0, s, r, e, c), l, w0, b, zb), +kn: Known(d, l, r, Bn.Pow(c), vs, bs), rn: Ran(l, i, vs, bs, zv, zb)) ->
  Hp.Ex(Mm.Buffers, z => Null(cl, Ht(g, q0, s, r, e, c), l, w0, i, b, zb, z)):
  match l rn:
    case +l Inl{Tuple{+rn, fh}}:
      +two = {N.Prog.two(g) : Nat}
      pack(cl, g, q0, s, r, e, c, l, w0, i, b, zb, saved(l, cl, g, q0, s, r, e, c, w0, i, b, vs, bs, zv, zb, hc, hl, Et.longs(d, two, Bn.Pow(c), zb, ft), El.whole(d, two, Bn.Pow(c), zb, ft), rn, op, wi, fh, El.vars.of(d, l, two, r, Bn.Pow(c), vs, bs, zv, zb, K.le.trans(1n+l, Bn.Pow(c), 64n, hl, El.pow.low(c, hc)), rn, ft, kn)))
    case 0n Inr{Tuple{_, no}}:
      Empty.absurd(Hp.Ex(Mm.Buffers, z => Null(cl, Ht(g, q0, s, r, e, c), 0n, w0, i, b, zb, z)), no)
    case 1n++k Inr{Tuple{rn, _}}:
      pack(cl, g, q0, s, r, e, c, 1n+k, w0, i, b, zb, left(cl, g, q0, s, r, e, c, d, k, w0, i, b, vs, bs, zv, zb, hc, hl, ft, op, wi, kn, runs.cut(Gr.U(1n+k), vs, bs, Me.St{zv, zb}, rn)))

def core(+cl: Cn.Cells(), +g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +i: N.Far, +b: S.All, +vs: Vs(), +bs: Mm.Buffers, +zv: Vs(), +zb: Mm.Buffers, +hc: Gc.Le(c, 6n), +hl: Gc.Le(1n+l, Bn.Pow(c)), h: Lies(cl, Ht(g, q0, s, r, e, c), d, l, w0, i, b, vs, bs, zv, zb)) -> Hp.Ex(Mm.Buffers, z => Null(cl, Ht(g, q0, s, r, e, c), l, w0, i, b, zb, z)):
  match h:
    case ((+ft, (+op, +wi)), (+kn, rn)):
      core.ran(l, cl, g, q0, s, r, e, c, d, w0, i, b, vs, bs, zv, zb, hc, hl, ft, op, wi, kn, rn)

def with.bank(+cl: Cn.Cells(), +g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +c: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +i: N.Far, +b: S.All, +vs: Vs(), +bs: Mm.Buffers, +zv: Vs(), +zb: Mm.Buffers, +hc: Gc.Le(c, 6n), +hl: Gc.Le(1n+l, Bn.Pow(c)), +hr: {U32.is_lt(r, 2) == True{} : Bool}) -> Goal(cl, N.Turn{g, q0, s, r, e, Bn.Pow(c)}, d, l, w0, i, b, vs, bs, zv, zb):
  %Br.bit.of(r, hr) : Goal(cl, N.Turn{g, q0, s, _, e, Bn.Pow(c)}, d, l, w0, i, b, vs, bs, zv, zb)
  h => core(cl, g, q0, s, U32.is_eq(r, 1), e, c, d, l, w0, i, b, vs, bs, zv, zb, hc, hl, h)

def with.width(+cl: Cn.Cells(), +g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +i: N.Far, +b: S.All, +vs: Vs(), +bs: Mm.Buffers, +zv: Vs(), +zb: Mm.Buffers, +hr: {U32.is_lt(r, 2) == True{} : Bool}, +hl: Gc.Le(1n+l, w), h: Ba.Pow2(w)) -> Goal(cl, N.Turn{g, q0, s, r, e, w}, d, l, w0, i, b, vs, bs, zv, zb):
  match h:
    case (+c, (+hc, +ew)):
      %ew : Goal(cl, N.Turn{g, q0, s, r, e, _}, d, l, w0, i, b, vs, bs, zv, zb)
      with.bank(cl, g, q0, s, r, e, c, d, l, w0, i, b, vs, bs, zv, zb, hc, (%Equal.sym(Nat, Bn.Pow(c), w, ew) : Gc.Le(1n+l, _); hl), hr)

def lies(+cl: Cn.Cells(), t: N.Turn, +d: M.Disp, +l: Nat, +w0: Nat, +i: N.Far, +b: S.All, +vs: Vs(), +bs: Mm.Buffers, +zv: Vs(), +zb: Mm.Buffers, +hl: Gc.Le(1n+l, M.Turn.w(t)), +h: Lies(cl, t, d, l, w0, i, b, vs, bs, zv, zb)) -> Hp.Ex(Mm.Buffers, z => Null(cl, t, l, w0, i, b, zb, z)):
  match t h:
    case N.Turn{+g, +q0, +s, +r, +e, +w} Tuple{Tuple{+ft, Tuple{+op, +wi}}, +more}:
      with.width(cl, g, q0, s, r, e, w, d, l, w0, i, b, vs, bs, zv, zb, El.bank.low(zb, N.Prog.two(g), r, l, w, J.banks.open(Some{i}, g, q0, s, r, e, w, l, w0, b, zb, op)), hl, El.wide(d, N.Prog.two(g), w, zb, ft))(((ft, (op, wi)), more))

# The landings
# ------------

def with.cells(w: Cn.Cells(), +h: Lane.Here, +i: N.Far, +b: S.All, +u: Mm.Buffers, k: Ki.With(w, h, i, b, u)) -> Cn.With(w, Some{i}, Lane.Here.t(h), Lane.Here.l(h), Lane.Here.w0(h), b, u):
  match w:
    case Some{_}:
      k
    case None{}:
      k

def first.sound(l: Nat, +i: N.Far, +vs: Vs(), +bs: Mm.Buffers, k: Lane.Sound(Gr.U(l), Me.St{vs, bs})) -> First(l, i, vs, bs):
  match l k:
    case 0n k:
      Inl{k}
    case 1n+_ _:
      Unit{}

def first.fresh(l: Nat, +i: N.Far, +vs: Vs(), +bs: Mm.Buffers, k: El.First(Some{i}, l)) -> First(l, i, vs, bs):
  match l k:
    case 0n k:
      Inr{k}
    case 1n+_ _:
      Unit{}

def helper.only(l: Nat, -x: Data, k: Lane.Either.lane(l, Empty, x)) -> Lane.Either.lane(l, Empty, Unit):
  match l k:
    case 0n k:
      k
    case 1n+_ _:
      Unit{}

def sound.of(+h: Lane.Here, +y: Me.St, k: Lane.Knows(h, y)) -> Lane.Sound(Lane.Here.n(h), y):
  match k:
    case (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (a, _))))))))))):
      a

def both.of(+h: Lane.Here, +y: Me.St, k: Lane.Knows(h, y)) -> Gc.And(Lane.Known(h, y), Lane.Stays(Lane.Lo.code(Lane.Here.l(h)), Lane.Here.n(h), y)):
  match k:
    case (a, (b, _)):
      (a, b)

# what the save gives
def new.lies(+v: Cn.Cells(), h: Lane.Here, y: Me.St, z: Me.St, +b: S.All, +i: N.Far, +moved: Bool, wi: Ki.With(v, h, i, b, Cd.St.bs(z)), +fh: First(Lane.Here.l(h), i, Cd.St.vs(y), Cd.St.bs(y)), n: I.New(moved, h, y, z, b, i)) -> Lies(v, Lane.Here.t(h), Lane.Here.d(h), Lane.Here.l(h), Lane.Here.w0(h), i, b, Cd.St.vs(y), Cd.St.bs(y), Cd.St.vs(z), Cd.St.bs(z)):
  match h y z wi n:
    case Lane.Here{N.Turn{+g, +q0, +s0, +r, +e, +w}, +d, +l, +w0, +most, +a, +j, +b0} Me.St{+vs, +bs} Me.St{+zv, +zb} wi Tuple{+kn, Tuple{+rn, Tuple{+op, Tuple{+ft, _}}}}:
      ((ft, (op, with.cells(v, Lane.Here{N.Turn{g, q0, s0, r, e, w}, d, l, w0, most, a, j, b0}, i, b, zb, wi))), (kn, Inl{(rn, fh)}))

def walked.of(+h: Lane.Here, +y: Me.St, +z: Me.St, +b: S.All, +i: N.Far, n: I.New(True{}, h, y, z, b, i)) -> Lane.Walked(True{}, Lane.Here.l(h), i):
  match n:
    case (_, (_, (_, (_, (_, ((_, a), _)))))):
      a

def left.lies(+v: Cn.Cells(), h: Lane.Here, y: Me.St, z: Me.St, +b: S.All, +i: N.Far, wi: Ki.With(v, h, i, b, Cd.St.bs(z)), +only: Lane.Either.lane(Lane.Here.l(h), Empty, Unit), kn: Gc.And(Lane.Known(h, y), Lane.Stays(Lane.Lo.code(Lane.Here.l(h)), Lane.Here.n(h), y)), n: Wy.Left(h, y, z, b, i)) -> Lies(v, Lane.Here.t(h), Lane.Here.d(h), Lane.Here.l(h), Lane.Here.w0(h), i, b, Cd.St.vs(y), Cd.St.bs(y), Cd.St.vs(z), Cd.St.bs(z)):
  match h y z wi kn n:
    case Lane.Here{N.Turn{+g, +q0, +s0, +r, +e, +w}, +d, +l, +w0, +most, +a, +j, +b0} Me.St{+vs, +bs} Me.St{+zv, +zb} wi kn Tuple{+rn, Tuple{+op, Tuple{+ft, _}}}:
      ((ft, (op, with.cells(v, Lane.Here{N.Turn{g, q0, s0, r, e, w}, d, l, w0, most, a, j, b0}, i, b, zb, wi))), (kn, Inr{(rn, only)}))

def lands.lies(+v: Cn.Cells(), +h: Lane.Here, +y: Me.St, +z: Me.St, +b: S.All, +i: N.Far, +wi: Ki.With(v, h, i, b, Cd.St.bs(z)), n: Wy.Lands(h, y, z, b, i)) -> Lies(v, Lane.Here.t(h), Lane.Here.d(h), Lane.Here.l(h), Lane.Here.w0(h), i, b, Cd.St.vs(y), Cd.St.bs(y), Cd.St.vs(z), Cd.St.bs(z)):
  match n:
    case Inl{Tuple{Tuple{_, Tuple{_, Tuple{kn, _}}}, n}}:
      new.lies(v, h, y, z, b, i, False{}, wi, first.sound(Lane.Here.l(h), i, Cd.St.vs(y), Cd.St.bs(y), sound.of(h, y, kn)), n)
    case Inr{Inl{Tuple{_, +n}}}:
      new.lies(v, h, y, z, b, i, True{}, wi, first.fresh(Lane.Here.l(h), i, Cd.St.vs(y), Cd.St.bs(y), El.fresh(Lane.Here.l(h), i, walked.of(h, y, z, b, i, n))), n)
    case Inr{Inr{Inl{Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, kn}}}}, n}}}}:
      new.lies(v, h, y, z, b, i, False{}, wi, first.sound(Lane.Here.l(h), i, Cd.St.vs(y), Cd.St.bs(y), sound.of(h, y, kn)), n)
    case Inr{Inr{Inr{Tuple{Tuple{o, Tuple{_, Tuple{_, Tuple{_, Tuple{kn, _}}}}}, n}}}}:
      left.lies(v, h, y, z, b, i, wi, helper.only(Lane.Here.l(h), N.Lane.link(Cd.St.bs(y), Lane.Here.two(h), Lane.Here.l(h), 17, 1), o), both.of(h, y, kn), n)

# LEMMA
def land(+v: Cn.Cells(), +h: Lane.Here, +y: Me.St, +z: Me.St, +b: S.All, +i: N.Far, +hl: Gc.Le(1n+Lane.Here.l(h), M.Turn.w(Lane.Here.t(h))), +wi: Ki.With(v, h, i, b, Cd.St.bs(z)), n: Wy.Lands(h, y, z, b, i)) -> Hp.Ex(Mm.Buffers, u => Null(v, Lane.Here.t(h), Lane.Here.l(h), Lane.Here.w0(h), i, b, Cd.St.bs(z), u)):
  lies(v, Lane.Here.t(h), Lane.Here.d(h), Lane.Here.l(h), Lane.Here.w0(h), i, b, Cd.St.vs(y), Cd.St.bs(y), Cd.St.vs(z), Cd.St.bs(z), hl, lands.lies(v, h, y, z, b, i, wi, n))
