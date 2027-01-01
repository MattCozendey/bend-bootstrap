# Whether a lane that runs works for an offer, from its variables
# ===============================================================
#
# For Place.law of ./lanes_fails_law.bend. LEMMA kind: a lane that works is the first lane with nothing lent, and then its last entry is not its own work; or something is lent to it, and then its mode is not the one of the first lane alone. The state says it of the
# words behind the save (./lanes_place_state.bend), and the save leaves the words that the variables hold.

import Base
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/numop.bend as Nop
import ./lanes_end_other.bend as Ot
import ./lanes_end_lanes.bend as Enl
import ./lanes_end_join.bend as J
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/lens.bend as Ln2
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/spared.bend as Sp
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_links.bend as Ln
import ./lanes_bridge.bend as Br
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_end_facts.bend as Ef
import ./lanes_end_from.bend as En
import ./lanes_end_rests.bend as Er
import ../../Machine/proofs/writes.bend as W
import ./lanes_end_law.bend as El
import ./lanes_end_there.bend as Et
import ./lanes_own_law.bend as Ol
import ./lanes_fail_writes.bend as Fw
import ./lanes_fails_law.bend as Fa
import ./lanes_first_back.bend as Fb
import ./lanes_marks_shown.bend as Mr
import ./lanes_joins_keeps.bend as Jk
import ./lanes_known_on.bend as Ko
import ./lanes_rest.bend as Re
import ./lanes_rest_word.bend as Wo
import ./lanes_room_task.bend as Rt
import ./lanes_quits_saves.bend as Qs
import ./lanes_quits_vars.bend as Qv
import ./lanes_quits_words.bend as Qw
import ./lanes_quits_wide.bend as Wi
import ./lanes_quits_zero.bend as Q0
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_quits_after.bend as Qa
import ./lanes_quits_busy.bend as Qy
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_lost.bend as Lo
import ./lanes_quits_none.bend as Qn
import ./lanes_quits_done.bend as Qd
import ./lanes_end_run.bend as Ru
import ./lanes_end_few.bend as F
import ./lanes_end_ids.bend as Id
import ./lanes_place_vars.bend as Pv
import ./lanes_place_state.bend as Ps
import ../../Machine/proofs/names.bend as Na
import ../../Machine/impl.bend as Ma
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C

def Vs() -> Data:
  List<&2, U32>

def Lends(+vs: Vs()) -> Data:
  Gc.Alt(Gc.And(Fw.Grd.now(Fw.Grd.phase{}, vs), Gc.And(S.Vars.has(vs, G.Me(), 0), S.Vars.has(vs, G.Aside(), 0))), Gc.And(Fw.Grd.now(Fw.Grd.mode{}, vs), Fa.Lent(vs)))

# The first lane
# --------------

def root(+two: Nat, +bs: Mm.Buffers, +x: U32, +sm: Sw.Small(two), h: N.Lane.link(bs, two, 0n, 119, x)) -> S.Link.is(bs, two, G.At.park(), x):
  match h:
    case Tuple{+v, Tuple{+vw, a}}:
      Fb.from.slot(bs, two, 119n, 119, x, {==}, Mr.link.of(bs, 0n, two, v, 119n, 119, x, sm, vw, {==}, a))

def root.mode(+two: Nat, +bs: Mm.Buffers, +x: U32, +sm: Sw.Small(two), h: N.Lane.link(bs, two, 0n, 49, x)) -> S.Link.is(bs, two, G.At.mode(), x):
  match h:
    case Tuple{+v, Tuple{+vw, a}}:
      Fb.from.slot(bs, two, 49n, 49, x, {==}, Mr.link.of(bs, 0n, two, v, 49n, 49, x, sm, vw, {==}, a))

def link.mode(+two: Nat, +yb: Mm.Buffers, +x: U32, +sm: Sw.Small(two), +g1: Et.Longs(two, yb), h: S.Link.is(yb, two, G.At.mode(), x)) -> N.Lane.link(yb, two, 0n, 49, x):
  +v = {Qs.At(0n, two, yb) : Mm.Buffers}
  +vw = {Qs.view(0n, two, yb, {==}, g1, sm) : S.View.of(yb, 0n, two, v)}
  (v, (vw, Mr.of.link(yb, 0n, two, v, 49n, 49, x, sm, vw, {==}, {==}, Fb.to.slot(yb, two, 49n, 49, x, {==}, h))))

def aside.is(+two: Nat, +vs: Vs(), +bs: Mm.Buffers, +x: U32, h: S.Link.is(bs, two, G.At.park(), x), a: En.Aside(two, vs, bs)) -> Ef.Has(vs, G.Aside(), x):
  match a:
    case Tuple{+y, Tuple{+b, +c}}:
      (%Id.link.one(bs, two, G.At.park(), y, x, c, h) : Ef.Has(vs, G.Aside(), _); b)

def mode.is(+two: Nat, +vs: Vs(), +bs: Mm.Buffers, +x: U32, h: S.Link.is(bs, two, G.At.mode(), x), a: Er.Mode(two, vs, bs)) -> Ef.Has(vs, G.Mode(), x):
  match a:
    case Tuple{+y, Tuple{+b, +c}}:
      (%Id.link.one(bs, two, G.At.mode(), y, x, c, h) : Ef.Has(vs, G.Mode(), _); b)

def spot.in(+k: Nat, h: Pv.Fits.at(k)) -> Gc.Le(1n+Pv.Spot.of(k), 128n):
  match h:
    case (_, (_, (a, _))):
      a

# the phase 3, with a last entry that is no own work
def never(+two: Nat, +yb: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(yb, 0n, two, v), +q: Ps.Quiet(two, v), w: Pv.Words(0n, two, yb)) -> Empty:
  match w:
    case (+k, (+hk, (+f, (+h, (_, (+b, +c)))))):
      Ps.quiet(two, v, k, f, hk, h, Sw.slot.link(yb, 0n, two, v, 44n, f, Ln.fits(two, sm), {==}, vw, b), Sw.slot.link(yb, 0n, two, v, Pv.Spot.of(k), 3, Ln.fits(two, sm), spot.in(k, Pv.fits.at(k, hk)), vw, c), q)

def Env(+two: Nat, +e: U32, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Re.Room(two), Et.Longs(two, yb)), Gc.And(Gc.And(Ef.Has(vs, G.Fail(), 0), L.Sound(Gr.U(0n), Me.St{vs, bs})), Gc.And(Qy.Run(0n, vs, bs, yv, yb), Gc.And(N.Lane.link(bs, two, 0n, G.At.epoch(), e), En.Stays(L.Phase.code(), Gr.U(0n), vs, bs)))))

def phase.if(q: Bool, +p: U32, +vs: Vs(), +h: S.Vars.has(vs, G.Phase(), p), +e: {U32.is_eq(p, 3) == q : Bool}, no: {p == 3 : U32} -> Empty) -> Fw.Grd.now(Fw.Grd.phase{}, vs):
  match q e no:
    case True{} +e1 no1:
      Empty.absurd(Fw.Grd.now(Fw.Grd.phase{}, vs), no1(Nop.eq.of(p, 3, e1)))
    case False{} +e1 _:
      (p, (h, e1))

def phase(+two: Nat, +b: Bool, +w: Nat, +e: U32, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +v: Mm.Buffers, +vw: S.View.of(yb, 0n, two, v), +q: Ps.Quiet(two, v), +en: Ln2.Enough(vs), +rm: Le.Room(vs), +g0: Et.Longs(two, bs), +fx: Ef.Fix(0n, two, b, w, vs), +ev: Env(two, e, vs, bs, yv, yb), x: Hp.Ex(U32, p => Ef.Has(vs, G.Phase(), p))) -> Fw.Grd.now(Fw.Grd.phase{}, vs):
  match ev x:
    case Tuple{Tuple{+ro, +g1}, Tuple{Tuple{+hf, +so}, Tuple{+rn, Tuple{_, +ph}}}} Tuple{+p, +h}:
      +sm = {Et.small(two, yb, g1) : Sw.Small(two)}
      phase.if(U32.is_eq(p, 3), p, vs, h, {==}, ep => never(two, yb, v, sm, vw, q, Pv.words(0n, two, b, w, vs, bs, yv, yb, {==}, en, g0, g1, rm, F.few(0n, two, yb, sm, (v, (vw, Ps.low(two, v, q)))), fx, hf, so, (%ep : Ef.Has(vs, G.Phase(), _); h), ph, rn, Ru.val(vs, G.Ent(), rm, {==}), Ru.val(vs, G.Fc(), rm, {==}))))

def some.or(+a: U32, +e: {U32.is_eq(a, 0) == False{} : Bool}) -> {U32.is_ne(U32.or(0, a), 0) == True{} : Bool}:
  %Equal.sym(U32, U32.or(0, a), a, Hf.u32.zero.or(a)) : {U32.is_ne(_, 0) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(a, 0), False{}, e) : {Bool.not(_) == True{} : Bool}
  {==}

def first(+two: Nat, +b: Bool, +w: Nat, +e: U32, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +ev: Env(two, e, vs, bs, yv, yb), va: Gc.And(Ln2.Enough(vs), El.Vars(0n, two, b, w, vs, bs)), st: Gc.Alt(Gc.And(S.Link.is(yb, two, G.At.epoch(), U32.inc(e)), S.Yes(U32.is_lt(e, 4294967294))), Ps.First(two, yb))) -> Lends(vs):
  match ev va st:
    case Tuple{_, Tuple{_, Tuple{+rn, Tuple{+ep, _}}}} Tuple{_, Tuple{_, Tuple{+g0, Tuple{+fx, _}}}} Inl{x}:
      Empty.absurd(Lends(vs), Ol.epoch.off(two, b, w, e, vs, bs, yv, yb, g0, fx, rn, ep, x))
    case Tuple{Tuple{+ro, +g1}, Tuple{Tuple{+hf, +so}, Tuple{+rn, _}}} Tuple{+en, Tuple{+rm, Tuple{+g0, Tuple{Tuple{+hm, +fr}, Tuple{+wo, _}}}}} Inr{Inl{Tuple{+v, Tuple{+vw, Tuple{+pk, +q}}}}}:
      +sm = {Et.small(two, bs, g0) : Sw.Small(two)}
      +fw = {Qy.few(0n, two, b, w, vs, bs, yv, yb, {==}, ro, g0, rm, hf, so, (hm, fr), rn) : Sa.From(Qw.Few(Jk.Start(0n, two), two, Nil{}), bs, yb)}
      Inl{(phase(two, b, w, e, vs, bs, yv, yb, v, vw, q, en, rm, g0, (hm, fr), ev, Ru.val(vs, G.Phase(), rm, {==})), (hm,
        aside.is(two, vs, bs, 0, root(two, bs, 0, sm, Qn.back(two, bs, yb, 119, 0, {==}, ro, sm, {==}, {==}, fw, (v, (vw, pk)))), K.p2.snd(Er.Mode(two, vs, bs), En.Aside(two, vs, bs), En.two.words(two, b, w, vs, bs, rm, g0, (hm, fr), wo)))))}
    case Tuple{Tuple{+ro, +g1}, Tuple{Tuple{+hf, +so}, Tuple{+rn, _}}} Tuple{+en, Tuple{+rm, Tuple{+g0, Tuple{Tuple{+hm, +fr}, Tuple{+wo, _}}}}} Inr{Inr{Tuple{+a, Tuple{+m, Tuple{Tuple{+la, +na}, Tuple{+lm, +nm}}}}}}:
      +sm = {Et.small(two, bs, g0) : Sw.Small(two)}
      +fw = {Qy.few(0n, two, b, w, vs, bs, yv, yb, {==}, ro, g0, rm, hf, so, (hm, fr), rn) : Sa.From(Qw.Few(Jk.Start(0n, two), two, Nil{}), bs, yb)}
      +ws = {En.two.words(two, b, w, vs, bs, rm, g0, (hm, fr), wo) : Gc.And(Er.Mode(two, vs, bs), En.Aside(two, vs, bs))}
      Inr{((m, (mode.is(two, vs, bs, m, root.mode(two, bs, m, sm, Qn.back(two, bs, yb, 49, m, {==}, ro, sm, {==}, {==}, fw, link.mode(two, yb, m, sm, g1, lm))), K.p2.fst(Er.Mode(two, vs, bs), En.Aside(two, vs, bs), ws)), nm)),
        (0, (a, (hm, (aside.is(two, vs, bs, a, root(two, bs, a, sm, Qn.back(two, bs, yb, 119, a, {==}, ro, sm, {==}, {==}, fw, la)), K.p2.snd(Er.Mode(two, vs, bs), En.Aside(two, vs, bs), ws)), some.or(a, na))))))}

# A lane from 1 on
# ----------------

def W2() -> Sh.Code:
  G.Group.slice(Ma.Let(G.Piece(), Ma.Shift(Sh.Bin.shr{}, G.K(G.Helper.pages()), Ma.Shr(G.First(Ma.Add(G.K(G.At.pieces()), G.V(G.Bank()))), 24)), Ma.End()))

def W1() -> Sh.Code:
  Ma.Let(G.Aside(), G.K(0), W2())

def set.is(+vs: Vs(), +i: U32, +x: U32, +c: Sh.Code, +n: U32, +bs: Mm.Buffers, h: Na.First(i, G.K(x), c, n, vs, bs)) -> Ef.Has(vs, i, x):
  match h:
    case Tuple{+y, Tuple{+e, Tuple{b, _}}}:
      (%Equal.sym(U32, x, y, K.some.inj(U32, x, y, e)) : Ef.Has(vs, i, _); b)

def or.some(+n: U32, +e: {U32.is_eq(n, 0) == False{} : Bool}) -> {U32.is_ne(U32.or(n, 0), 0) == True{} : Bool}:
  %Equal.sym(U32, U32.or(n, 0), n, Hf.u32.or.zero(n)) : {U32.is_ne(_, 0) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(n, 0), False{}, e) : {Bool.not(_) == True{} : Bool}
  {==}

def other(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +rm: Le.Room(vs), +hm: S.Vars.has(vs, G.Me(), n), +ne: {U32.is_eq(n, 0) == False{} : Bool}, +wo: En.Stays(L.Words.code(1n), n, vs, bs)) -> Lends(vs):
  +f = {Na.first(G.Mode(), G.K(G.Mode.none()), W1(), n, vs, bs, {==}, Le.there(vs, G.Mode(), rm, {==}), wo) : Na.First(G.Mode(), G.K(G.Mode.none()), W1(), n, vs, bs)}
  +q = {Na.first(G.Aside(), G.K(0), W2(), n, vs, bs, {==}, Le.there(vs, G.Aside(), rm, {==}), Ef.any(G.Mode(), G.K(G.Mode.none()), W1(), n, vs, bs, f)) : Na.First(G.Aside(), G.K(0), W2(), n, vs, bs)}
  Inr{((G.Mode.none(), (set.is(vs, G.Mode(), G.Mode.none(), W1(), n, bs, f), {==})), (n, (0, (hm, (set.is(vs, G.Aside(), 0, W2(), n, bs, q), or.some(n, ne))))))}

# The lane
# --------

def lanes(l: Nat, +two: Nat, +b: Bool, +w: Nat, +e: U32, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +g1: Et.Longs(two, yb), +hf: Ef.Has(vs, G.Fail(), 0), +so: L.Sound(Gr.U(l), Me.St{vs, bs}), +rn: Qy.Run(l, vs, bs, yv, yb), +ep: N.Lane.link(bs, two, l, G.At.epoch(), e), +ph: En.Stays(L.Phase.code(), Gr.U(l), vs, bs),
  va: Gc.And(Ln2.Enough(vs), El.Vars(l, two, b, w, vs, bs)), st: L.Either.lane(l, Gc.Alt(Gc.And(S.Link.is(yb, two, G.At.epoch(), U32.inc(e)), S.Yes(U32.is_lt(e, 4294967294))), Ps.First(two, yb)), Unit)) -> Lends(vs):
  match l hl so rn ep ph va st:
    case 0n _ +so0 +rn0 +ep0 +ph0 va0 st0:
      first(two, b, w, e, vs, bs, yv, yb, ((ro, g1), ((hf, so0), (rn0, (ep0, ph0)))), va0, st0)
    case 1n+(+i) +hl0 _ _ _ _ Tuple{_, Tuple{+rm, Tuple{_, Tuple{Tuple{+hm, _}, Tuple{+wo, _}}}}} _:
      other(Gr.U(1n+i), vs, bs, rm, hm, Ot.nonzero(i, Enl.number(i, hl0)), wo)

def state(l: Nat, +i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +yb: Mm.Buffers, +wh: M.Whole(yb, 1), h: L.Open.far(Some{i}, N.Turn{g, q, s, r, e, w}, l, w0, a, yb)) -> L.Either.lane(l, Gc.Alt(Gc.And(S.Link.is(yb, N.Prog.two(g), G.At.epoch(), U32.inc(e)), S.Yes(U32.is_lt(e, 4294967294))), Ps.First(N.Prog.two(g), yb)), Unit):
  match l h:
    case 0n h0:
      Ps.first(Some{i}, g, q, s, r, e, w, w0, a, yb, wh, h0)
    case 1n+_ _:
      Unit{}

def turn(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +a: S.All, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +le: Gc.Le(1n+l, w), +ft: M.Fits(d, N.Prog.two(g), w, yb), +rn: Qy.Run(l, vs, bs, yv, yb), +kn: Ol.Kept(l, N.Prog.two(g), r, w, d, vs, bs), +op: L.Open.far(Some{i}, N.Turn{g, q, s, r, e, w}, l, w0, a, yb),
  +hf: Ef.Has(vs, G.Fail(), 0), +ep: N.Lane.link(bs, N.Prog.two(g), l, G.At.epoch(), e), +ph: En.Stays(L.Phase.code(), Gr.U(l), vs, bs), +so: L.Sound(Gr.U(l), Me.St{vs, bs})) -> Lends(vs):
  +two = {N.Prog.two(g) : Nat}
  +hw = {Ol.width.few(g, q, s, r, e, w, yb, Ol.width.low(Some{i}, N.Turn{g, q, s, r, e, w}, l, w0, a, yb, op)) : Gc.Le(w, 64n)}
  +hl = {K.le.trans(1n+l, w, 64n, le, hw) : Gc.Le(1n+l, 64n)}
  +hr = {El.bank.low(yb, two, r, l, w, J.banks.open(Some{i}, g, q, s, r, e, w, l, w0, a, yb, op)) : {U32.is_lt(r, 2) == True{} : Bool}}
  +kb = {(%Equal.sym(U32, Me.Bit(U32.is_eq(r, 1)), r, Br.bit.of(r, hr)) : Ol.Kept(l, two, _, w, d, vs, bs); kn) : Ol.Kept(l, two, Me.Bit(U32.is_eq(r, 1)), w, d, vs, bs)}
  lanes(l, two, Bool.not(U32.is_eq(r, 1)), w, e, vs, bs, yv, yb, hl, Qs.room(d, two, w, yb, ft), Et.longs(d, two, w, yb, ft), hf, so, rn, ep, ph, El.vars.of(d, l, two, U32.is_eq(r, 1), w, vs, bs, yv, yb, hl, rn, ft, kb), state(l, i, g, q, s, r, e, w, w0, a, yb, Qd.whole(d, two, w, yb, ft), op))

# what the lane knows, as turn asks for it
def Told(+h: L.Here, +x: Me.St) -> Data:
  Gc.And(Gc.And(L.Known(h, x), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), x)), Gc.And(L.Var(x, G.Fail(), 0), Gc.And(N.Lane.link(C.St.bs(x), L.Here.two(h), L.Here.l(h), G.At.epoch(), L.Turn.e(L.Here.t(h))), Gc.And(L.Stays(L.Phase.code(), L.Here.n(h), x), L.Sound(L.Here.n(h), x)))))

def Runs(+h: L.Here, +x: Me.St) -> Data:
  Gc.And(L.Var(x, G.Stage(), 0), Gc.And(L.Var(x, Ma.Run(), 1), Gc.And(L.Knows(h, x), Gc.And(L.Watches(L.Here.n(h), x), L.Busy(h, x)))))

def told(+h: L.Here, +x: Me.St, w: Runs(h, x)) -> Told(h, x):
  match w:
    case (_, (_, ((a, (b, (_, (f, (_, (_, (_, (ep, (ph, (_, (so, _))))))))))), _))):
      ((a, b), (f, (ep, (ph, so))))

def facts(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j: N.Far, +b0: Mm.Buffers, +a: S.All, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +le: Gc.Le(1n+l, w), +ft: M.Fits(d, N.Prog.two(g), w, yb), +rn: Qy.Run(l, vs, bs, yv, yb), +op: L.Open.far(Some{i}, N.Turn{g, q, s, r, e, w}, l, w0, a, yb),
  t: Told(L.Here{N.Turn{g, q, s, r, e, w}, d, l, w0, most, a0, j, b0}, Me.St{vs, bs})) -> Lends(vs):
  match t:
    case (+kn, (+hf, (+ep, (+ph, +so)))):
      turn(i, g, q, s, r, e, w, d, l, w0, a, vs, bs, yv, yb, le, ft, rn, kn, op, hf, ep, ph, so)

# LEMMA. The state is given back, since a part of it can be used once
def kind(h: L.Here, x: Me.St, +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))), wk: L.Works(h, x)) -> Lends(C.St.vs(x)) & L.Works(h, x):
  match h x le wk:
    case L.Here{N.Turn{+g, +q, +s, +r, +e, +w}, +d, +l, +w0, +most, +a0, +j, +b0} Me.St{+vs, +bs} +le0 Tuple{+ws, Tuple{+z, Tuple{Me.St{+yv, +yb}, Tuple{+sv, Tuple{+a, Tuple{+i, Tuple{m, Tuple{+op, Tuple{+ft, +re}}}}}}}}}:
      (facts(i, g, q, s, r, e, w, d, l, w0, most, a0, j, b0, a, vs, bs, yv, yb, le0, ft, sv, op, told(L.Here{N.Turn{g, q, s, r, e, w}, d, l, w0, most, a0, j, b0}, Me.St{vs, bs}, ws)),
        (ws, (z, (Me.St{yv, yb}, (sv, (a, (i, (m, (op, (ft, re))))))))))
