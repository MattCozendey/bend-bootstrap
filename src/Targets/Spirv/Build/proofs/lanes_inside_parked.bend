# A first lane that works for an offer has parked the program
# ===========================================================
#
# The state has the task of the program at the head of its list. The first lane runs the task of an offer, and no lane runs two: so the program is parked. Its place is in the link park of the slice of the
# first lane, and the lane has it in its variable Aside. LEMMA holds: Parked.law of ./lanes_inside_stay.bend. LEMMA stay: Site.law for the place stay, from More.law and Ends.law.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_inside_mute.bend as Mu
import ./lanes_inside_ahead.bend as Ah
import ./lanes_lane.bend as L
import ./lanes_rest.bend as Re
import ./lanes_inside_lent.bend as Ln2
import ./lanes_inside_goes.bend as Go
import ./lanes_inside_step.bend as Ist
import ./lanes_inside_case.bend as Cas
import ./lanes_main.bend as Lms
import ./lanes_next_call.bend as Nct
import ./lanes_all.bend as Tla
import ./lanes_place_state.bend as Ps
import ./lanes_place_lane.bend as Pla
import ./lanes_quits_busy.bend as Qy
import ./lanes_end_law.bend as El
import ./lanes_end_from.bend as Eof
import ./lanes_end_rests.bend as Er
import ./lanes_end_facts.bend as Ef
import ./lanes_end_there.bend as Et
import ./lanes_quits_none.bend as Qn
import ./lanes_joins_keeps.bend as Jk
import ./lanes_quits_words.bend as Qw
import ./lanes_saved.bend as Sa
import ./lanes_own_law.bend as Ol
import ./lanes_quits_done.bend as Qd
import ./lanes_bridge.bend as Br
import ./lanes_inside_moves.bend as Mv
import ./lanes_joins_parked.bend as Pk
import ./lanes_inside_stay.bend as Sty
import ../../Machine/proofs/lens.bend as Lz
import ../../../../Compiler/Flow/impl.bend as Flo
import ../../Machine/proofs/slot_view.bend as Sw

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

def Ts() -> Data:
  List<&2, S.Task>

def Nats() -> Data:
  List<&2, Nat>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The task of the lane is in the list, so the lane 0 works once
# -------------------------------------------------------------

def or.right(a: Bool, +b: Bool, h: Yes(b)) -> Yes(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def app(xs: Nats(), +ys: Nats(), +x: Nat, +h: Yes(S.Nats.has(ys, x))) -> Yes(S.Nats.has(List.append(&2, Nat, xs, ys), x)):
  match xs:
    case Nil{}:
      h
    case Con{+y, +rest}:
      or.right(Nat.is_eq(x, y), S.Nats.has(List.append(&2, Nat, rest, ys), x), app(rest, ys, x, h))

def At(+xs: Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ys: Ts()) -> Ts():
  Tla.Tasks.at(xs, Nct.Runs(0n, own, c, es), ys)

def has(xs: Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ys: Ts()) -> Yes(S.Nats.has(S.Tasks.lanes(At(xs, own, c, es, ys)), 0n)):
  match xs:
    case Nil{}:
      {==}
    case Con{S.Task{+o, +hd, +pt, +e1}, +rest}:
      app(S.Hand.lane(hd), S.Tasks.lanes(At(rest, own, c, es, ys)), 0n, has(rest, own, c, es, ys))

def twice(+b: Bool, +r: Bool, +e: Yes(b), h: Yes(Bool.and(Bool.not(b), r))) -> Empty:
  K.ft(Empty, Equal.sym(Bool, False{}, True{}, (%e : Yes(Bool.and(Bool.not(_), r)); h)))

# The program is parked
# ---------------------

def Found(+two: Nat, +yb: Mm.Buffers) -> Data:
  Hp.Ex(U32, a => Gc.And(N.Lane.link(yb, two, 0n, G.At.park(), a), {U32.is_eq(a, 0) == False{} : Bool}))

def parks(+g: N.Prog, pt: S.Point, +es: Es(), +said: Nats(), +cs: S.Cells, +yb: Mm.Buffers, +re: N.Cells.real(N.Prog.layout(g), yb, cs), +wh: Lms.Whole(yb, 1), h: N.Task.parks(g, said, cs, yb, S.Task{None{}, S.Hand.parks{}, pt, es})) -> Found(N.Prog.two(g), yb):
  match pt h:
    case S.Point.waits{+a1, +a2, +a3, +a4} Tuple{_, Tuple{_, Tuple{+v, Tuple{+vw, Tuple{_, Tuple{_, Tuple{+a, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+pk, Tuple{_, Tuple{Tuple{+sp, _}, _}}}}}}}}}}}}}}}:
      (S.Bytes(a), ((v, (vw, pk)), Ps.place.some(N.Prog.layout(g), cs, yb, a, Nat.add(24n, N.Prog.two(g)), re, sp, wh)))
    case S.Point.call{+c} a:
      Empty.absurd(Found(N.Prog.two(g), yb), a)

def head(xs: Ts(), +y: S.Own, +c: Ss.Call, +es: Es(), +ys: Ts(), +i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Flo.Step, +r: U32, +e: U32, +w: Nat, +said: Nats(), +cs: S.Cells, +yb: Mm.Buffers, +re: N.Cells.real(N.Prog.layout(g), yb, cs), +wh: Lms.Whole(yb, 1),
  ld: S.Tasks.lead(At(xs, Some{y}, c, es, ys)), on: Yes(S.Nats.once(S.Tasks.lanes(At(xs, Some{y}, c, es, ys)))), h: N.Tasks.now.far(Some{i}, At(xs, Some{y}, c, es, ys), N.Turn{g, q, s, r, e, w}, 1n, said, cs, yb)) -> Found(N.Prog.two(g), yb):
  match xs ld on h:
    case Nil{} ld _ _:
      Empty.absurd(Found(N.Prog.two(g), yb), ld)
    case Con{S.Task{None{}, S.Hand.runs{+k}, _, _}, +rest} +ld on _:
      Empty.absurd(Found(N.Prog.two(g), yb), twice(S.Nats.has(S.Tasks.lanes(At(rest, Some{y}, c, es, ys)), 0n), S.Nats.once(S.Tasks.lanes(At(rest, Some{y}, c, es, ys))), has(rest, Some{y}, c, es, ys),
        (%ld : Yes(Bool.and(Bool.not(S.Nats.has(S.Tasks.lanes(At(rest, Some{y}, c, es, ys)), _)), S.Nats.once(S.Tasks.lanes(At(rest, Some{y}, c, es, ys))))); on)))
    case Con{S.Task{None{}, S.Hand.parks{}, +pt, +e1}, +rest} _ _ Tuple{a, _}:
      parks(g, pt, e1, said, cs, yb, re, wh, Pk.only(Some{i}, g, q, s, r, e, w, 1n, said, cs, yb, None{}, pt, e1, a))
    case Con{S.Task{None{}, S.Hand.leaves{_}, _, _}, _} ld _ _:
      Empty.absurd(Found(N.Prog.two(g), yb), ld)
    case Con{S.Task{None{}, S.Hand.left{}, _, _}, _} ld _ _:
      Empty.absurd(Found(N.Prog.two(g), yb), ld)
    case Con{S.Task{Some{_}, _, _, _}, _} ld _ _:
      Empty.absurd(Found(N.Prog.two(g), yb), ld)

def listed(+ts: Ts(), +xs: Ts(), +y: S.Own, +c: Ss.Call, +es: Es(), +ys: Ts(), +et: {ts == At(xs, Some{y}, c, es, ys) : Ts()}, +i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Flo.Step, +r: U32, +e: U32, +w: Nat, +said: Nats(), +cs: S.Cells, +yb: Mm.Buffers, +re: N.Cells.real(N.Prog.layout(g), yb, cs), +wh: Lms.Whole(yb, 1),
  +ld: S.Tasks.lead(ts), +on: Yes(S.Nats.once(S.Tasks.lanes(ts))), +h: N.Tasks.now.far(Some{i}, ts, N.Turn{g, q, s, r, e, w}, 1n, said, cs, yb)) -> Found(N.Prog.two(g), yb):
  head(xs, y, c, es, ys, i, g, q, s, r, e, w, said, cs, yb, re, wh, (%et : S.Tasks.lead(_); ld), (%et : Yes(S.Nats.once(S.Tasks.lanes(_))); on), (%et : N.Tasks.now.far(Some{i}, _, N.Turn{g, q, s, r, e, w}, 1n, said, cs, yb); h))

def once(a: S.All, h: S.All.once(a)) -> Gc.And(S.Tasks.lead(N.All.tasks(a)), Yes(S.Nats.once(S.Tasks.lanes(N.All.tasks(a))))):
  match a h:
    case S.All{_, _, _} Tuple{b, Tuple{_, Tuple{c, _}}}:
      (b, c)

def others(+a: S.All, +xs: Ts(), +y: S.Own, +c: Ss.Call, +es: Es(), +ys: Ts(), +et: {N.All.tasks(a) == At(xs, Some{y}, c, es, ys) : Ts()}, +i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Flo.Step, +r: U32, +e: U32, +w: Nat, +cs: S.Cells, +yb: Mm.Buffers, +wh: Lms.Whole(yb, 1), +re: N.Cells.real(N.Prog.layout(g), yb, cs), oc: Gc.And(S.Tasks.lead(N.All.tasks(a)), Yes(S.Nats.once(S.Tasks.lanes(N.All.tasks(a))))), +tn: N.Tasks.now.far(Some{i}, N.All.tasks(a), N.Turn{g, q, s, r, e, w}, 1n, S.Said.ids(N.All.said(a)), cs, yb)) -> Found(N.Prog.two(g), yb):
  (+ld, +on) = oc
  listed(N.All.tasks(a), xs, y, c, es, ys, et, i, g, q, s, r, e, w, S.Said.ids(N.All.said(a)), cs, yb, re, wh, ld, on, tn)

def open(+a: S.All, +xs: Ts(), +y: S.Own, +c: Ss.Call, +es: Es(), +ys: Ts(), +et: {N.All.tasks(a) == At(xs, Some{y}, c, es, ys) : Ts()}, +i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Flo.Step, +r: U32, +e: U32, +w: Nat, +d: Lms.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +cs: S.Cells, +yb: Mm.Buffers, +wh: Lms.Whole(yb, 1), h: Ist.Open(L.Here{N.Turn{g, q, s, r, e, w}, d, 0n, w0, most, b, j0, b0}, a, i, cs, yb)) -> Gc.Alt(Gc.And(S.Link.is(yb, N.Prog.two(g), G.At.epoch(), U32.inc(e)), Yes(U32.is_lt(e, 4294967294))), Found(N.Prog.two(g), yb)):
  match h:
    case Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{Tuple{Tuple{_, Tuple{+re, _}}, Tuple{_, oc}}, Tuple{+tn, _}}, _}, _}}}}}}:
      Inr{others(a, xs, y, c, es, ys, et, i, g, q, s, r, e, w, cs, yb, wh, re, once(a, oc), tn)}
    case Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{x, _}, Tuple{_, Tuple{z, _}}}}}}}}}}:
      Inl{(x, z)}

# The variable Aside of the lane
# ------------------------------

def ne.of(+a: U32, +h: {U32.is_eq(a, 0) == False{} : Bool}) -> Yes(U32.is_ne(a, 0)):
  %Equal.sym(Bool, U32.is_eq(a, 0), False{}, h) : Yes(Bool.not(_))
  {==}

def value(+two: Nat, +b: Bool, +w: Nat, +e: U32, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +ro: Re.Room(two), +hf: Ef.Has(vs, G.Fail(), 0), +so: L.Sound(Gr.U(0n), Me.St{vs, bs}), +rn: Qy.Run(0n, vs, bs, yv, yb), +ep: N.Lane.link(bs, two, 0n, G.At.epoch(), e), va: Gc.And(Lz.Enough(vs), El.Vars(0n, two, b, w, vs, bs)),
  st: Gc.Alt(Gc.And(S.Link.is(yb, two, G.At.epoch(), U32.inc(e)), Yes(U32.is_lt(e, 4294967294))), Found(two, yb))) -> Hp.Ex(U32, a => Gc.And(Ef.Has(vs, G.Aside(), a), Yes(U32.is_ne(a, 0)))):
  match va st:
    case Tuple{_, Tuple{_, Tuple{+g0, Tuple{+fx, _}}}} Inl{x}:
      Empty.absurd(Hp.Ex(U32, a => Gc.And(Ef.Has(vs, G.Aside(), a), Yes(U32.is_ne(a, 0)))), Ol.epoch.off(two, b, w, e, vs, bs, yv, yb, g0, fx, rn, ep, x))
    case Tuple{+en, Tuple{+rm, Tuple{+g0, Tuple{Tuple{+hm, +fr}, Tuple{+wo, _}}}}} Inr{Tuple{+a, Tuple{+la, +na}}}:
      +sm = {Et.small(two, bs, g0) : Sw.Small(two)}
      +fw = {Qy.few(0n, two, b, w, vs, bs, yv, yb, {==}, ro, g0, rm, hf, so, (hm, fr), rn) : Sa.From(Qw.Few(Jk.Start(0n, two), two, Nil{}), bs, yb)}
      (a, (Pla.aside.is(two, vs, bs, a, Pla.root(two, bs, a, sm, Qn.back(two, bs, yb, 119, a, {==}, ro, sm, {==}, {==}, fw, la)), K.p2.snd(Er.Mode(two, vs, bs), Eof.Aside(two, vs, bs), Eof.two.words(two, b, w, vs, bs, rm, g0, (hm, fr), wo))), ne.of(a, na)))

def away(+vs: Vs(), +vm: Vs(), +more: Vs(), cu: Ah.Cut(vs, vm, more), h: Hp.Ex(U32, a => Gc.And(Ef.Has(vs, G.Aside(), a), Yes(U32.is_ne(a, 0))))) -> Hp.Ex(U32, a => Ln2.Away(more, a)):
  (+ev, +f) = cu
  (+a, (+ha, +na)) = h
  (a, (Mv.own(vm, more, G.Aside(), a, f, {==}, (%ev : Ef.Has(_, G.Aside(), a); ha)), na))

def lane(+a: S.All, +xs: Ts(), +y: S.Own, +c: Ss.Call, +es: Es(), +ys: Ts(), +et: {N.All.tasks(a) == At(xs, Some{y}, c, es, ys) : Ts()}, +i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Flo.Step, +r: U32, +e: U32, +w: Nat, +d: Lms.Disp, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +cs: S.Cells, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +vm: Vs(), +more: Vs(), +cu: Ah.Cut(vs, vm, more),
  +ro: Re.Room(N.Prog.two(g)), +hr: {U32.is_lt(r, 2) == True{} : Bool}, +ft: Lms.Fits(d, N.Prog.two(g), w, yb), +sv: Qy.Run(0n, vs, bs, yv, yb), +op: Ist.Open(L.Here{N.Turn{g, q, s, r, e, w}, d, 0n, w0, most, b, j0, b0}, a, i, cs, yb), t: Pla.Told(L.Here{N.Turn{g, q, s, r, e, w}, d, 0n, w0, most, b, j0, b0}, Me.St{vs, bs})) -> Hp.Ex(U32, a => Ln2.Away(more, a)):
  (+kn, (+hf, (+ep, (_, +so)))) = t
  +two = {N.Prog.two(g) : Nat}
  +kb = {(%Equal.sym(U32, Me.Bit(U32.is_eq(r, 1)), r, Br.bit.of(r, hr)) : Ol.Kept(0n, two, _, w, d, vs, bs); kn) : Ol.Kept(0n, two, Me.Bit(U32.is_eq(r, 1)), w, d, vs, bs)}
  away(vs, vm, more, cu, value(two, Bool.not(U32.is_eq(r, 1)), w, e, vs, bs, yv, yb, ro, hf, so, sv, ep, El.vars.of(d, 0n, two, U32.is_eq(r, 1), w, vs, bs, yv, yb, {==}, sv, ft, kb),
    open(a, xs, y, c, es, ys, et, i, g, q, s, r, e, w, d, w0, most, b, j0, b0, cs, yb, Qd.whole(d, two, w, yb, ft), op)))

# LEMMA. The first lane works for an offer: so the program is parked, and the lane has its place in Aside
def parked(+q: L.Deed, h: L.Here, x: Me.St, u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: Ist.Ts(), +ys: Ist.Ts(), own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, k: Go.Known(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s)) -> Sty.Parked(L.Here.l(h), own, more):
  match h x u own k:
    case L.Here{N.Turn{+g, +fq, +sp, +r, +e, +w}, +d, 0n, +w0, +most, +b, +j0, +b0} Me.St{+vs, +bs} Me.St{+yv, +yb} Some{+y} Tuple{Tuple{Tuple{_, Tuple{Tuple{+wk, +sv}, Tuple{_, Tuple{Tuple{+op, +et}, _}}}}, Tuple{+cu, _}}, Tuple{Tuple{Tuple{Tuple{_, +ro}, Tuple{+hr, _}}, Tuple{+ft, _}}, _}}:
      lane(a, xs, y, c, es, ys, et, i, g, fq, sp, r, e, w, d, w0, most, b, j0, b0, cs, vs, bs, yv, yb, vm, more, cu, ro, hr, ft, sv, op, Pla.told(L.Here{N.Turn{g, fq, sp, r, e, w}, d, 0n, w0, most, b, j0, b0}, Me.St{vs, bs}, wk))
    case L.Here{N.Turn{_, _, _, _, _, _}, _, 0n, _, _, _, _, _} _ _ None{} _:
      Unit{}
    case L.Here{N.Turn{_, _, _, _, _, _}, _, 1n+_, _, _, _, _, _} _ _ _ _:
      Unit{}

# LEMMA. Parked.law of ./lanes_inside_stay.bend holds, for each kind
def holds(+q: L.Deed) -> Sty.Parked.law(q):
  +h => +x => +u => +a => +i => +cs => +xs => +ys => +own => +c => +es => +vm => +more => +s => me => +k =>
    (me, parked(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k))

# LEMMA. So the turn that stays in the call rests on two premises
def stay(+q: L.Deed, +mu: Mu.Mute(q), mr: Sty.More.law(q), en: Sty.Ends.law(q)) -> Cas.Site.law(Cas.Site.stay{}, q):
  Sty.stay(q, mu, (mr, (en, holds(q))))
