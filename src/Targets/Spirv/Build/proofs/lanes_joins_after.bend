# After the turn of the kind joins
# ================================
#
# LAW after: After.law of ./lanes_joins_law.bend. The turn wrote one value into the frames, so the links of the slice are those before it, and what the lane saved before the turn tells them. Its entries are all offered and the lane is
# in the frame of the last one: so no call is passed over when it saves, and the clause of its task holds as start of ./lanes_start_saved.bend says it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Link/proofs/rel.bend as Lr
import ./lanes_holds.bend as H
import ./lanes_words.bend as Lw
import ./lanes_state.bend as S
import ./lanes_now.bend as Nw
import ./lanes_sees.bend as Se
import ./lanes_next_call.bend as Nx
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_on_view.bend as V
import ./lanes_joins.bend as Jo
import ./lanes_pops_turn.bend as Pt
import ./lanes_value_turn.bend as Vt
import ./lanes_plain_value.bend as Pv
import ./lanes_known_on.bend as Ko
import ./lanes_knows_on.bend as Kn
import ./lanes_sizes_on.bend as Sz
import ./lanes_save_sees.bend as Sv
import ./lanes_saves_on.bend as So
import ./lanes_ends_on.bend as Eo
import ./lanes_start_saved.bend as Ns
import ./lanes_records_stay.bend as Rs
import ./lanes_mixed.bend as Mx
import ./lanes_pieces.bend as P
import ./lanes_shows_next.bend as Sn
import ./lanes_lane_call.bend as Lc
import ./lanes_tracks_on.bend as Tk
import ./lanes_given.bend as Gv
import ./lanes_placed.bend as Pla
import ./lanes_joins_law.bend as Jl

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# The entries
# -----------

def clash(-A: Data, +vs: Vs(), +i: U32, a: S.Vars.has(vs, i, 0), b: S.Vars.has(vs, i, 1)) -> A:
  +e = {K.some.inj(U32, 0, 1, Equal.trans(Mu(), Some{0}, Me.At(U32, vs, i, 0), Some{1}, Equal.sym(Mu(), Me.At(U32, vs, i, 0), Some{0}, a), b)) : {0 == 1 : U32}}
  K.ft(A, (%e : {True{} == U32.is_eq(0, _) : Bool}; {==}))

# the phase of the last entry is 1: so it is offered, and all are
def last(c: Nat, +k: Nat, +vs: Vs(), +v: Mm.Buffers, +two: Nat, +s: S.Space, h: J.Last(c, k, vs, v, two, s), +ph: S.Vars.has(vs, G.Phase(), 1)) -> Gc.And({c == k : Nat}, Gc.Le(1n, c)):
  match c h:
    case 0n Tuple{_, z}:
      clash(Gc.And({0n == k : Nat}, Gc.Le(1n, 0n)), vs, G.Phase(), z, ph)
    case 1n+(+p) Tuple{_, Tuple{_, Tuple{_, Inl{Tuple{e, _}}}}}:
      (K.eq.nat(1n+p, k, e), K.le.of_zero(p))
    case 1n+(+p) Tuple{_, Tuple{_, Tuple{_, Inr{Tuple{_, z}}}}}:
      clash(Gc.And({1n+p == k : Nat}, Gc.Le(1n, 1n+p)), vs, G.Phase(), z, ph)

# no call is passed over: k entries are offered, and these are all
def Asks.no(+vs: Vs(), +k: Nat, +x: Nat, +f: S.Vars.has(vs, G.Fc(), Gr.U(k)), +r: S.Vars.has(vs, G.Ripe(), Gr.U(x)), +o: {Bool.and(U32.is_lt(Gr.U(k), Gr.U(x)), U32.is_lt(Gr.U(k), 8)) == False{} : Bool}) -> {So.Asks(vs) == False{} : Bool}:
  %Equal.sym(U32, T.D(vs, G.Fc()), Gr.U(k), Ns.known(vs, G.Fc(), Gr.U(k), f)) : {Bool.and(U32.is_lt(_, T.D(vs, G.Ripe())), U32.is_lt(_, 8)) == False{} : Bool}
  %Equal.sym(U32, T.D(vs, G.Ripe()), Gr.U(x), Ns.known(vs, G.Ripe(), Gr.U(x), r)) : {Bool.and(U32.is_lt(Gr.U(k), _), U32.is_lt(Gr.U(k), 8)) == False{} : Bool}
  o

def and.no(b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def none.left(+o: Nat, +k: Nat, +x: Nat, +k8: Gc.Le(k, 8n), +ok: Gc.Le(o, k), h: J.Ripe.is(o, k, x)) -> {Bool.and(U32.is_lt(Gr.U(k), Gr.U(x)), U32.is_lt(Gr.U(k), 8)) == False{} : Bool}:
  match h:
    case Inl{+e}:
      +fk = {N.fits.le(Nu.n32(), k, 8n, k8, {==}) : Fn.Fits(k)}
      +xk = {(%Equal.sym(Nat, x, o, e) : Gc.Le(_, k); ok) : Gc.Le(x, k)}
      %Equal.sym(Bool, U32.is_lt(Gr.U(k), Gr.U(x)), False{}, Fn.lt.no(k, x, fk, N.fits.le(Nu.n32(), x, k, xk, fk), xk)) : {Bool.and(_, U32.is_lt(Gr.U(k), 8)) == False{} : Bool}
      {==}
    case Inr{Tuple{+e, _}}:
      +fk = {N.fits.le(Nu.n32(), k, 8n, k8, {==}) : Fn.Fits(k)}
      %Equal.sym(Bool, U32.is_lt(Gr.U(k), 8), False{}, Fn.lt.no(k, 8n, fk, {==}, (%e : Gc.Le(_, k); ok))) : {Bool.and(U32.is_lt(Gr.U(k), Gr.U(x)), _) == False{} : Bool}
      and.no(U32.is_lt(Gr.U(k), Gr.U(x)))

def over(+two: Nat, +vs: Vs(), +v: Mm.Buffers, e: {So.Asks(vs) == False{} : Bool}) -> {So.Over(two, vs, v) == False{} : Bool}:
  %Equal.sym(Bool, So.Asks(vs), False{}, e) : {Bool.and(_, U32.is_eq(So.Rec(two, vs, v), 0)) == False{} : Bool}
  {==}

# WHAT IS KNOWN OF THE ENTRIES. k: how many they are
def All(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +vs: Vs(), +v: Mm.Buffers, +two: Nat) -> Data:
  Hp.Ex(Nat, k => Gc.And(Gc.And({J.Count(own, es, ns) == k : Nat}, Gc.And(Gc.Le(1n, k), Gc.Le(k, 8n))), Gc.And(Gc.And(S.Vars.has(vs, G.Fc(), Gr.U(k)), S.Vars.has(vs, G.Join(), 1)), Gc.And({So.Over(two, vs, v) == False{} : Bool}, Ns.Tracked(own, es, ns, vs, v, two)))))

def all.of(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +vs: Vs(), +v: Mm.Buffers, +two: Nat, +k: Nat, +h8: Gc.Le(J.Offered(own, es), 8n), +jn: S.Vars.has(vs, G.Join(), 1), +c: J.Counted(own, es, J.Count(own, es, ns), k, vs), +t: Ns.Tracked(own, es, ns, vs, v, two), l: Gc.And({J.Count(own, es, ns) == k : Nat}, Gc.Le(1n, J.Count(own, es, ns)))) -> All(own, es, ns, vs, v, two):
  match c l:
    case Tuple{+sp, Tuple{+fc, Tuple{+x, Tuple{+hx, +r}}}} Tuple{+e, +one}:
      +kl = {K.le.trans(k, J.Offered(own, es), 8n, Tk.most(own, es, k, sp), h8) : Gc.Le(k, 8n)}
      +ok = {(%e : Gc.Le(J.Offered(own, es), _); K.le.add(J.Offered(own, es), List.length(&2, S.Noted, ns))) : Gc.Le(J.Offered(own, es), k)}
      +rk = {(%e : J.Ripe.is(J.Offered(own, es), _, x); r) : J.Ripe.is(J.Offered(own, es), k, x)}
      (k, ((e, ((%e : Gc.Le(1n, _); one), kl)), ((fc, jn), (over(two, vs, v, Asks.no(vs, k, x, fc, hx, none.left(J.Offered(own, es), k, x, kl, ok, rk))), t))))

def all(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +vs: Vs(), +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, cs: S.Cells, +s: S.Space, +h8: Gc.Le(J.Offered(own, es), 8n), +ph: S.Vars.has(vs, G.Phase(), 1), h: J.Tracks(own, es, ns, False{}, True{}, vs, v, n, ms, two, cs, s)) -> All(own, es, ns, vs, v, two):
  match cs h:
    case S.Cells{_, _, _, _} Tuple{+k, Tuple{Tuple{_, Tuple{_, Tuple{+a, Tuple{+b, +j}}}}, Tuple{+l, Tuple{+c, Tuple{+d, _}}}}}:
      all.of(own, es, ns, vs, v, two, k, h8, j, b, (k, ((a, b), (c, d))), last(J.Count(own, es, ns), k, vs, v, two, s, l, ph))

# LEMMA: the frame of the last entry is the one that comes next
def joined(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +vs: Vs(), +v: Mm.Buffers, +two: Nat, +e: Ss.Call, +sz: So.Sized(two, v), en: S.Call.enters(e, Nw.Frames.last(Ns.Frames(own, e, es, ns), None{})), h: All(own, es, ns, vs, v, two)) -> Nw.Join.now(Ns.Out(two, vs, v), two, e, S.Call.is_own(own, e), Ns.Frames(own, e, es, ns)):
  match h:
    case Tuple{+k, Tuple{Tuple{+q, Tuple{+one, +k8}}, Tuple{Tuple{+fc, +jn}, Tuple{+no, Tuple{_, Tuple{Tuple{+he, _}, _}}}}}}:
      +w = {Ns.written(two, vs, v, sz) : Ns.Six(two, vs, v)}
      +l21 = {(%Ns.known(vs, G.Join(), 1, jn) : S.Link.is(Ns.Out(two, vs, v), two, 21, _); Ns.six.join(two, vs, v, w)) : S.Link.is(Ns.Out(two, vs, v), two, 21, 1)}
      +l20 = {(%q : S.Link.is(Ns.Out(two, vs, v), two, 20, Gr.U(_)); (%Ns.known(vs, G.Ent(), Gr.U(J.Count(own, es, ns)), he) : S.Link.is(Ns.Out(two, vs, v), two, 20, _); Ns.six.ent(two, vs, v, w))) : S.Link.is(Ns.Out(two, vs, v), two, 20, Gr.U(k))}
      +f1 = {Equal.trans(U32, So.Fc.on(two, vs, v), T.D(vs, G.Fc()), Gr.U(k), Ns.over.no(two, vs, v, no), Ns.known(vs, G.Fc(), Gr.U(k), fc)) : {So.Fc.on(two, vs, v) == Gr.U(k) : U32}}
      +l44 = {(%f1 : S.Link.is(Ns.Out(two, vs, v), two, 44, _); Ns.six.fc(two, vs, v, w)) : S.Link.is(Ns.Out(two, vs, v), two, 44, Gr.U(k))}
      Inl{(l21, ((Gr.U(k), (l20, (l44, Fn.lt.yes(0n, k, {==}, N.fits.le(Nu.n32(), k, 8n, k8, {==}), one)))), en))}

def counts(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +vs: Vs(), +v: Mm.Buffers, +two: Nat, +h8: Gc.Le(J.Offered(own, es), 8n), h: All(own, es, ns, vs, v, two)) -> Gc.And(Ns.Counts(own, es, ns, two, vs, v), Ns.Tracked(own, es, ns, vs, v, two)):
  match h:
    case Tuple{+k, Tuple{Tuple{+q, Tuple{_, +k8}}, Tuple{_, Tuple{no, t}}}}:
      ((h8, ((%Equal.sym(Nat, J.Count(own, es, ns), k, q) : Gc.Le(_, 24n); K.le.trans(k, 8n, 24n, k8, {==})), no)), t)

# The words of the slice
# ----------------------

# from what was saved before the turn (vu, of bs) to the view after it. alt, e: where the value went
def link(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +w: Mm.Buffers, +vu: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +alt: U32, +e: U32, +q: Nat, +x: U32, +s: So.Sized(two, v), +l: Gc.Le(1n+q, 128n), o: Sv.Other(Gr.U(q)), +va: Sc.View(vu, bs, start, Ko.Size(two)), +vb: Sc.View(So.Out(two, vs, v), bs, start, Ko.Size(two)), +sl: Pt.Slot(v, two, alt, e), +wt: Kn.Value(v, w, alt, e), h: S.Link.is(vu, two, Gr.U(q), x)) -> S.Link.is(w, two, Gr.U(q), x):
  Equal.trans(Mu(), S.Link(w, two, Gr.U(q)), S.Link(v, two, Gr.U(q)), Some{x}, Kn.link(two, v, w, alt, e, q, l, sl, wt),
    Ns.off(two, vs, v, Gr.U(q), x, Ns.stays(two, vs, v, q, s, l, o), Equal.trans(Mu(), S.Link(So.Out(two, vs, v), two, Gr.U(q)), S.Link(vu, two, Gr.U(q)), Some{x}, Eo.view.link(two, So.Out(two, vs, v), vu, bs, start, q, So.fits(two, v, s), l, vb, va), h)))

def place(o: Maybe<&2, S.Own>, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +w: Mm.Buffers, +vu: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +alt: U32, +e: U32, +s: So.Sized(two, v), +va: Sc.View(vu, bs, start, Ko.Size(two)), +vb: Sc.View(So.Out(two, vs, v), bs, start, Ko.Size(two)), +sl: Pt.Slot(v, two, alt, e), +wt: Kn.Value(v, w, alt, e), h: Nw.Own.place(o, vu, two)) -> Nw.Own.place(o, w, two):
  match o h:
    case None{} a:
      link(two, vs, v, w, vu, bs, start, alt, e, 119n, 0, s, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), va, vb, sl, wt, a)
    case Some{_} a:
      link(two, vs, v, w, vu, bs, start, alt, e, 104n, 0, s, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), va, vb, sl, wt, a)

# the word of the results is the variable, which the turn does not set
def ready(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +vu: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +rs: U32, +s: So.Sized(two, v), +va: Sc.View(vu, bs, start, Ko.Size(two)), +vb: Sc.View(So.Out(two, vs, v), bs, start, Ko.Size(two)), +e: {T.D(ws, G.Ready()) == T.D(vs, G.Ready()) : U32}, h: S.Link.is(vu, two, G.At.ready(), rs)) -> {rs == T.D(ws, G.Ready()) : U32}:
  %Equal.sym(U32, T.D(ws, G.Ready()), T.D(vs, G.Ready()), e) : {rs == _ : U32}
  K.some.inj(U32, rs, T.D(vs, G.Ready()), Equal.trans(Mu(), Some{rs}, S.Link(vu, two, G.At.ready()), Some{T.D(vs, G.Ready())}, Equal.sym(Mu(), S.Link(vu, two, G.At.ready()), Some{rs}, h),
    Equal.trans(Mu(), S.Link(vu, two, G.At.ready()), S.Link(So.Out(two, vs, v), two, G.At.ready()), Some{T.D(vs, G.Ready())}, Eo.view.link(two, vu, So.Out(two, vs, v), bs, start, 103n, So.fits(two, v, s), {==}, va, vb), Ns.six.ready(two, vs, v, Ns.written(two, vs, v, s)))))

# LEMMA. h: what the state says of the task before the turn, in the slice vu
def links(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +vu: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +alt: U32, +e: U32, +ep: U32, +l: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +said: List<&2, Nat>, +s: So.Sized(two, v), +va: Sc.View(vu, bs, start, Ko.Size(two)), +vb: Sc.View(So.Out(two, vs, v), bs, start, Ko.Size(two)), +sl: Pt.Slot(v, two, alt, e), +wt: Kn.Value(v, w, alt, e), +er: {T.D(ws, G.Ready()) == T.D(vs, G.Ready()) : U32},
  h1: S.Link.is(vu, two, G.At.epoch(), ep), h: Gc.And(S.Link.is(vu, two, 17, S.Doing(l, own)), Gc.And(Nw.Own.place(own, vu, two), Nw.Ready.of(vu, two, own, es, said)))) -> Ns.Links(two, w, ep, l, own, es, said, T.D(ws, G.Ready())):
  match h:
    case Tuple{a, Tuple{b, Tuple{+rs, Tuple{c, d}}}}:
      (link(two, vs, v, w, vu, bs, start, alt, e, 47n, ep, s, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), va, vb, sl, wt, h1), (link(two, vs, v, w, vu, bs, start, alt, e, 17n, S.Doing(l, own), s, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), va, vb, sl, wt, a),
        (place(own, two, vs, v, w, vu, bs, start, alt, e, s, va, vb, sl, wt, b), (%ready(two, vs, v, ws, vu, bs, start, rs, s, va, vb, er, c) : Nw.Ready.now(_, S.Own.count(own), es, said); d))))

# The status
# ----------

# control has fewer than 2^30 words
def small(d: M.Disp, +tw: Nat, +w: Nat, +l: Nat, +bs: Mm.Buffers, +le: Gc.Le(1n+l, w), f: M.Fits(d, tw, w, bs)) -> {N.fits(Nu.n30(), Ko.Size(tw)) == True{} : Bool}:
  match d f:
    case M.Disp{+n, +size, _} Tuple{_, Tuple{_, Tuple{Tuple{_, +f30}, Tuple{+room, _}}}}:
      +z = Ko.Size(tw)
      +most = Nw.Lanes.most()
      N.fits.le(Nu.n30(), z, U32.to_nat(size), K.le.trans(z, Nat.mul(most, z), U32.to_nat(size), K.le.add(z, Nat.mul(63n, z)), K.le.trans(Nat.mul(most, z), Nat.add(Nat.mul(most, z), most), U32.to_nat(size), K.le.add(Nat.mul(most, z), most), room)), f30)

# a variable that the turn does not set
def var.same(+vs: Vs(), +ws: Vs(), +i: U32, e: Pv.Same.at(vs, ws, i)) -> {T.D(ws, i) == T.D(vs, i) : U32}:
  Equal.cong(Mu(), U32, m => Maybe.default(&2, U32, m, 0), Me.At(U32, ws, i, 0), Me.At(U32, vs, i, 0), e)

def sized(+vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +two: Nat, +f: {N.fits(Nu.n30(), Ko.Size(two)) == True{} : Bool}, s: V.Sees(vs, v, bs, start, Ko.Size(two))) -> So.Sized(two, v):
  (_, (_, (_, (e, _)))) = s
  (f, e)

# the lane saves with no failure
def quiet(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +r: Le.Room(vs), +s: So.Sized(two, v), +f0: S.Vars.has(vs, G.Fail(), 0), +rl: S.Vars.has(vs, G.Rel(), Ko.Rel(two)), +st: S.Control.is(v, 0, 0)) -> So.Quiet(two, vs, v, 0):
  ((r, s), ((f0, rl), (st, {==})))

# Together
# --------

# the call e, as Comes of ./lanes_joins_law.bend has it, on the view w of the lane. k: the word of its frames, z: the machine
def Call(+g: Nw.Prog, +cs: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +m: H.Mem(), +s: S.Space, +k: Nt.Wd, +z: S.Cpu, +ws: Vs(), +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Nw.Prog.calls(g, l, e, k, z, w, S.Cells.with(cs, m), s), Gc.And(Gc.And(S.Vars.cpu(ws, z), S.Placed(z)), Gc.And(Nw.Scan.none(w, Nw.Prog.two(g)), Se.Cap.now(l, s, w, Nw.Prog.two(g))))), Gc.And(Ns.Stands(own, e, es, ns, cs, m, s, k), S.Call.enters(e, Nw.Frames.last(Ns.Frames(own, e, es, ns), None{}))))

def Done(+g: Nw.Prog, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +m: H.Mem(), +s: S.Space, +ws: Vs(), +ds: Mm.Buffers) -> Data:
  Hp.Ex(Me.St, x => Gc.And({L.Does(L.Save.code(), Gr.U(l), Me.St{ws, ds}) == Some{x} : Maybe<&2, Me.St>}, Nx.Task.now(g, ep, said, Ns.Now(l, cs, m, s), C.St.bs(x), l, own, e, es)))

def ended(+g: Nw.Prog, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +m: H.Mem(), +s: S.Space, +k: Nt.Wd, +z: S.Cpu, +ws: Vs(), +w: Mm.Buffers, +ds: Mm.Buffers, +sz: So.Sized(Nw.Prog.two(g), w), t: Ns.Turned(g, ep, said, cs, l, own, e, es, ns, m, s, k, z, ws, w),
  h: V.Ended(L.Save.code(), Gr.U(l), ws, ds, So.Out.vars(Nw.Prog.two(g), ws, w), So.Out(Nw.Prog.two(g), ws, w), Ko.Start(l, Nw.Prog.two(g)), Ko.Size(Nw.Prog.two(g)))) -> Done(g, ep, said, cs, l, own, e, es, m, s, ws, ds):
  (+es2, (a, (_, (_, vi)))) = h
  (Me.St{So.Out.vars(Nw.Prog.two(g), ws, w), es2}, (a, Ns.start(g, ep, said, cs, l, own, e, es, ns, m, s, k, z, ws, w, es2, sz, vi, t)))

def saved(+g: Nw.Prog, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +m: H.Mem(), +s: S.Space, +k: Nt.Wd, +z: S.Cpu, +ws: Vs(), +w: Mm.Buffers, +ds: Mm.Buffers, +sz: So.Sized(Nw.Prog.two(g), w), t: Ns.Turned(g, ep, said, cs, l, own, e, es, ns, m, s, k, z, ws, w), +se: V.Sees(ws, w, ds, Ko.Start(l, Nw.Prog.two(g)), Ko.Size(Nw.Prog.two(g))),
  q: So.Quiet(Nw.Prog.two(g), ws, w, 0)) -> Done(g, ep, said, cs, l, own, e, es, m, s, ws, ds):
  ended(g, ep, said, cs, l, own, e, es, ns, m, s, k, z, ws, w, ds, sz, t, So.saves(Nw.Prog.two(g), Gr.U(l), ws, w, ds, Ko.Start(l, Nw.Prog.two(g)), 0, q, se))

def turned(+g: Nw.Prog, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +m: H.Mem(), +s: S.Space, +k: Nt.Wd, +z: S.Cpu, +ws: Vs(), +w: Mm.Buffers, +sz: So.Sized(Nw.Prog.two(g), w), +h8: Gc.Le(J.Offered(own, es), 8n), c: Call(g, cs, l, own, e, es, ns, m, s, k, z, ws, w), +al: All(own, es, ns, ws, w, Nw.Prog.two(g)), +gv: Nw.Last.given(es), li: Ns.Links(Nw.Prog.two(g), w, ep, l, own, es, said, T.D(ws, G.Ready())), re: S.Records.at(es, Ns.Now(l, cs, m, s))) ->
  Ns.Turned(g, ep, said, cs, l, own, e, es, ns, m, s, k, z, ws, w):
  (a, (b, en)) = c
  (a, ((li, b), (counts(own, es, ns, ws, w, Nw.Prog.two(g), h8, al), (re, (joined(own, es, ns, ws, w, Nw.Prog.two(g), e, sz, en, al), Inr{gv})))))

def view.found(+two: Nat, +l: Nat, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +u: Me.St, +se: V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two)), +su: {L.Does(L.Save.code(), Gr.U(l), Me.St{vs, bs}) == Some{u} : Maybe<&2, Me.St>}, q: So.Quiet(two, vs, v, 0)) -> Sc.View(So.Out(two, vs, v), C.St.bs(u), Ko.Start(l, two), Ko.Size(two)):
  So.found(two, Gr.U(l), vs, v, bs, Ko.Start(l, two), 0, u, q, se, su)

# what the state says before the turn: the records, and the words of the slice
def told(+g: Nw.Prog, +i: Nw.Far, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +m: H.Mem(), +s: S.Space, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +bs: Mm.Buffers, +alt: U32, +e: U32, +sz: So.Sized(Nw.Prog.two(g), v), +vb: Sc.View(So.Out(Nw.Prog.two(g), vs, v), bs, Ko.Start(l, Nw.Prog.two(g)), Ko.Size(Nw.Prog.two(g))), +sl: Pt.Slot(v, Nw.Prog.two(g), alt, e), +wt: Kn.Value(v, w, alt, e),
  +er: {T.D(ws, G.Ready()) == T.D(vs, G.Ready()) : U32}, st: Nw.Stay(Se.Open(cs), m, S.Cells.mem(cs)), h: Nw.Task.goes.far(Some{i}, g, ep, said, cs, bs, Nx.Runs(l, own, c, es))) -> Gc.And(Ns.Links(Nw.Prog.two(g), w, ep, l, own, es, said, T.D(ws, G.Ready())), S.Records.at(es, Ns.Now(l, cs, m, s))):
  (re, (+vu, (+vo, (ek, (ow, _))))) = h
  (links(Nw.Prog.two(g), vs, v, ws, w, vu, bs, Ko.Start(l, Nw.Prog.two(g)), alt, e, ep, l, own, es, said, sz, vo, vb, sl, wt, er, ek, ow), Rs.open(l, cs, es, m, s, st, re))

# u: what the lane saved before the turn
def both(+g: Nw.Prog, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +m: H.Mem(), +s: S.Space, +k: Nt.Wd, +z: S.Cpu, +ws: Vs(), +w: Mm.Buffers, +ds: Mm.Buffers, +sz: So.Sized(Nw.Prog.two(g), w), +h8: Gc.Le(J.Offered(own, es), 8n), +c: Call(g, cs, l, own, e, es, ns, m, s, k, z, ws, w), +al: All(own, es, ns, ws, w, Nw.Prog.two(g)), +gv: Nw.Last.given(es), +r2: Le.Room(ws),
  +f2: S.Vars.has(ws, G.Fail(), 0), +l2: S.Vars.has(ws, G.Rel(), Ko.Rel(Nw.Prog.two(g))), +s0: S.Control.is(w, 0, 0), +se: V.Sees(ws, w, ds, Ko.Start(l, Nw.Prog.two(g)), Ko.Size(Nw.Prog.two(g))), h: Gc.And(Ns.Links(Nw.Prog.two(g), w, ep, l, own, es, said, T.D(ws, G.Ready())), S.Records.at(es, Ns.Now(l, cs, m, s)))) -> Done(g, ep, said, cs, l, own, e, es, m, s, ws, ds):
  (li, re) = h
  saved(g, ep, said, cs, l, own, e, es, ns, m, s, k, z, ws, w, ds, sz, turned(g, ep, said, cs, l, own, e, es, ns, m, s, k, z, ws, w, sz, h8, c, al, gv, li, re), se,
    quiet(Nw.Prog.two(g), ws, w, r2, sz, f2, l2, s0))

def status(+g: Nw.Prog, +cs: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +m: H.Mem(), +s: S.Space, +k: Nt.Wd, +z: S.Cpu, +ws: Vs(), +w: Mm.Buffers, c: Call(g, cs, l, own, e, es, ns, m, s, k, z, ws, w)) -> S.Control.is(w, 0, 0):
  ((a, _), _) = c
  Ns.calm(g, l, e, k, z, w, S.Cells.with(cs, m), s, a)

# the turn before and after it. xs: the variables after its head
def Turn(+g: Nw.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +cs: S.Cells, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +ns: List<&2, S.Noted>, +m: H.Mem(), +s: S.Space, +alt: U32, +e: U32) -> Data:
  +two = Nw.Prog.two(g)
  Gc.And(Gc.And(V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two)), V.Sees(ws, w, ds, Ko.Start(l, two), Ko.Size(two))), Gc.And(Gc.And(J.Tracks(own, es, ns, False{}, True{}, ws, w, Nw.Prog.nums(g), Nw.Prog.marks(g), two, S.Cells.with(cs, m), s), S.Vars.has(ws, G.Phase(), 1)),
    Gc.And(Gc.And(J.Sets(vs, ws, Jl.Sets.on()), Kn.Value(v, w, alt, e)), Gc.And(Gc.Le(J.Offered(own, es), 8n), Pt.Slot(v, two, alt, e)))))

# LEMMA
def goes(+g: Nw.Prog, +i: Nw.Far, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +m: H.Mem(), +s: S.Space, +k: Nt.Wd, +z: S.Cpu, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +u: Me.St, +ws: Vs(), +ds: Mm.Buffers, +w: Mm.Buffers, +alt: U32, +d: U32, +lv: Pt.Long(vs), +f30: {N.fits(Nu.n30(), Ko.Size(Nw.Prog.two(g))) == True{} : Bool}, +f0: S.Vars.has(vs, G.Fail(), 0),
  +su: {L.Does(L.Save.code(), Gr.U(l), Me.St{vs, bs}) == Some{u} : Maybe<&2, Me.St>}, h: Nw.Task.goes.far(Some{i}, g, ep, said, cs, C.St.bs(u), Nx.Runs(l, own, c, es)), t: Turn(g, l, own, es, cs, vs, bs, ws, ds, v, w, ns, m, s, alt, d), +cl: Call(g, cs, l, own, e, es, ns, m, s, k, z, ws, w), st: Nw.Stay(Se.Open(cs), m, S.Cells.mem(cs))) -> Done(g, ep, said, cs, l, own, e, es, m, s, ws, ds):
  ((+se, +s2), ((+tr, +ph), ((+js, +wt), (+h8, +sl)))) = t
  +two = Nw.Prog.two(g)
  +r = {T.room(vs, lv) : Le.Room(vs)}
  +r2 = {T.room(ws, Jo.long.sets(vs, ws, Jl.Sets.on(), lv, js)) : Le.Room(ws)}
  +l2 = {Jl.tracked(own, es, ns, False{}, True{}, ws, w, Nw.Prog.nums(g), Nw.Prog.marks(g), two, S.Cells.with(cs, m), s, tr) : S.Vars.has(ws, G.Rel(), Ko.Rel(two))}
  +l1 = {Equal.trans(Mu(), Me.At(U32, vs, G.Rel(), 0), Me.At(U32, ws, G.Rel(), 0), Some{Ko.Rel(two)}, Equal.sym(Mu(), Me.At(U32, ws, G.Rel(), 0), Me.At(U32, vs, G.Rel(), 0), Pv.same.sets(vs, ws, Jl.Sets.on(), G.Rel(), r, {==}, {==}, js)), l2) : S.Vars.has(vs, G.Rel(), Ko.Rel(two))}
  +f2 = {T.sets.stay(vs, ws, Jl.Sets.on(), G.Fail(), 0, r, {==}, js, f0) : S.Vars.has(ws, G.Fail(), 0)}
  +sv = {sized(vs, v, bs, Ko.Start(l, two), two, f30, se) : So.Sized(two, v)}
  +sw = {sized(ws, w, ds, Ko.Start(l, two), two, f30, s2) : So.Sized(two, w)}
  +s0 = {status(g, cs, l, own, e, es, ns, m, s, k, z, ws, w, cl) : S.Control.is(w, 0, 0)}
  +s1 = {Equal.trans(Mu(), Me.Read(v, 0, 0), Me.Read(w, 0, 0), Some{0}, Equal.sym(Mu(), Me.Read(w, 0, 0), Me.Read(v, 0, 0), Kn.left(two, v, w, alt, d, 0n, K.le.trans(1n, 128n, Ko.Size(two), {==}, K.le.add(128n, Sl.Slice.links(two))), Inl{{==}}, sl, wt)), s0) : S.Control.is(v, 0, 0)}
  +al = {all(own, es, ns, ws, w, Nw.Prog.nums(g), Nw.Prog.marks(g), two, S.Cells.with(cs, m), s, h8, ph, tr) : All(own, es, ns, ws, w, two)}
  +vb = {view.found(two, l, vs, v, bs, u, se, su, quiet(two, vs, v, r, sv, f0, l1, s1)) : Sc.View(So.Out(two, vs, v), C.St.bs(u), Ko.Start(l, two), Ko.Size(two))}
  both(g, ep, said, cs, l, own, e, es, ns, m, s, k, z, ws, w, ds, sw, h8, cl, al, Gv.given(own, es, ns, True{}, ws, w, Nw.Prog.nums(g), Nw.Prog.marks(g), two, S.Cells.with(cs, m), s, h8, ph, tr), r2, f2, l2, s0, s2,
    told(g, i, ep, said, cs, l, own, c, es, m, s, vs, v, ws, w, C.St.bs(u), alt, d, sv, vb, sl, wt, var.same(vs, ws, G.Ready(), Pv.same.sets(vs, ws, Jl.Sets.on(), G.Ready(), r, {==}, {==}, js)), st, h))

# The law
# -------

def phase(+vs: Vs(), +xs: Vs(), +ws: Vs(), +l: Pt.Long(vs), +jx: J.Sets(vs, xs, Pt.Head.vars()), +js: J.Sets(vs, ws, Jl.Sets.on()), p: {U32.is_eq(T.D(xs, G.Phase()), 1) == True{} : Bool}) -> S.Vars.has(ws, G.Phase(), 1):
  +r = {T.room(vs, l) : Le.Room(vs)}
  +rx = {T.room(xs, Jo.long.sets(vs, xs, Pt.Head.vars(), l, jx)) : Le.Room(xs)}
  +a = {Pv.same.sets(vs, xs, Pt.Head.vars(), G.Phase(), r, {==}, {==}, jx) : Pv.Same.at(vs, xs, G.Phase())}
  +b = {Pv.same.sets(vs, ws, Jl.Sets.on(), G.Phase(), r, {==}, {==}, js) : Pv.Same.at(vs, ws, G.Phase())}
  %Q.eq.of(T.D(xs, G.Phase()), 1, p) : S.Vars.has(ws, G.Phase(), _)
  Equal.trans(Mu(), Me.At(U32, ws, G.Phase(), 0), Me.At(U32, vs, G.Phase(), 0), Some{T.D(xs, G.Phase())}, b, Equal.trans(Mu(), Me.At(U32, vs, G.Phase(), 0), Me.At(U32, xs, G.Phase(), 0), Some{T.D(xs, G.Phase())}, Equal.sym(Mu(), Me.At(U32, xs, G.Phase(), 0), Me.At(U32, vs, G.Phase(), 0), a), T.held(xs, G.Phase(), rx, {==})))

def long(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, w: Jl.Works(h, Me.St{vs, bs})) -> Pt.Long(vs):
  Jl.known.long(h, vs, bs, w)

def fails(+h: L.Here, +x: Me.St, w: Jl.Works(h, x)) -> S.Vars.has(C.St.vs(x), G.Fail(), 0):
  Jl.failed(h, x, Jl.knows.of(h, x, w))

# the clause in the cells of the state
def mixed(+g: Nw.Prog, +ep: U32, +said: List<&2, Nat>, +l: Nat, cs: S.Cells, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +m: H.Mem(), +s: S.Space, +bs: Mm.Buffers, +f: S.Cells.fine(Nw.Prog.layout(g), cs), +f2: S.Cells.fine(Nw.Prog.layout(g), Ns.Now(l, cs, m, s)), +st: Nw.Stay(Se.Open(cs), m, S.Cells.mem(cs)), h: Nx.Task.now(g, ep, said, Ns.Now(l, cs, m, s), bs, l, own, e, es)) ->
  Gc.And(Nx.Cells.next(l, Nw.Prog.layout(g), cs, Mx.Cells.mix(l, Nw.Prog.layout(g), S.Cells.mem(cs), Ns.Now(l, cs, m, s))), Nx.Task.start(g, ep, said, Mx.Cells.mix(l, Nw.Prog.layout(g), S.Cells.mem(cs), Ns.Now(l, cs, m, s)), bs, l, own, e, es)):
  match cs f f2 st h:
    case S.Cells{+m0, +shown, +notes, +ss} +f +f2 +st h:
      +y = Nw.Prog.layout(g)
      +rs = P.Lanes.put(ss, l, s)
      (Mx.next(l, y, m0, m, shown, notes, ss, s, Nil{}, Nil{}, Nil{}, f, Sn.order(m0, m, shown, notes, ss, st), f2),
        Lc.start(g, ep, said, Mx.Cells.mix(l, y, m0, S.Cells{m, shown, notes, rs}), bs, l, own, e, es, Mx.start(g, ep, said, y, m0, m, shown, notes, rs, bs, l, own, e, es, f2, h)))

# the save and the clause, with the cells
def close(+h: L.Here, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +m: H.Mem(), +s: S.Space, +ws: Vs(), +ds: Mm.Buffers, +f: S.Cells.fine(Nw.Prog.layout(Jl.Book(h)), cs), +f2: S.Cells.fine(Nw.Prog.layout(Jl.Book(h)), Ns.Now(L.Here.l(h), cs, m, s)), +st: Nw.Stay(Se.Open(cs), m, S.Cells.mem(cs)), d: Done(Jl.Book(h), ep, said, cs, L.Here.l(h), own, e, es, m, s, ws, ds)) ->
  Hp.Ex(Me.St, z => Gc.And(Jl.Saves(h, Me.St{ws, ds}, z), Gc.And(Nx.Cells.next(L.Here.l(h), Nw.Prog.layout(Jl.Book(h)), cs, Jl.After(h, cs, m, s)), Nx.Task.start(Jl.Book(h), ep, said, Jl.After(h, cs, m, s), C.St.bs(z), L.Here.l(h), own, e, es)))):
  match d:
    case Tuple{+z, Tuple{a, b}}:
      (z, (a, mixed(Jl.Book(h), ep, said, L.Here.l(h), cs, own, e, es, m, s, C.St.bs(z), f, f2, st, b)))

# w: the view after the turn is that of the plain machine
def turn.of(+g: Nw.Prog, +i: Nw.Far, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +m: H.Mem(), +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +u: Me.St, +ws: Vs(), +ds: Mm.Buffers, +w: Mm.Buffers, +ws0: Vs(), +v0: Mm.Buffers, +alt: U32, +d: U32, +lv: Pt.Long(vs), +f30: {N.fits(Nu.n30(), Ko.Size(Nw.Prog.two(g))) == True{} : Bool}, +fr: Pla.Frames(Pla.Top(g)), +f0: S.Vars.has(vs, G.Fail(), 0),
  +su: {L.Does(L.Save.code(), Gr.U(l), Me.St{vs, bs}) == Some{u} : Maybe<&2, Me.St>}, go: Nw.Task.goes.far(Some{i}, g, ep, said, cs, C.St.bs(u), Nx.Runs(l, own, c, es)), t: Turn(g, l, own, es, cs, vs, bs, ws, ds, v, w, ns, m, s, alt, d), +sm: Pv.Same.turn(ws0, v0, ws, w), st: Nw.Stay(Se.Open(cs), m, S.Cells.mem(cs)), sc: Gc.And(Nw.Scan.none(v0, Nw.Prog.two(g)), Se.Cap.now(l, s, v0, Nw.Prog.two(g))), rm: Nw.Room.now(m, s, Nw.Task.count(own, es, ns)),
  k: Hp.Ex(Nt.Wd, k => Hp.Ex(S.Cpu, z => Gc.And(S.Vars.cpu(ws0, z), Gc.And(Nw.Prog.calls(g, l, e, k, z, v0, S.Cells.with(cs, m), s), Nw.Watched.at(Ns.Frames(own, e, es, ns), m, S.Space.lay(s), Se.Cells.shown(cs), S.Space.watch(s, 0n), k, List.length(&2, Fl.Frame, S.Call.frames(e))))))),
  nf: Nw.Noted.fine(ns, e, Nw.Entries.deep(es, S.Own.depth(own))), en: S.Call.enters(e, Nw.Frames.last(Ns.Frames(own, e, es, ns), None{}))) -> Done(g, ep, said, cs, l, own, e, es, m, s, ws, ds):
  (+q, _) = sm
  (+wd, (+z, (zc, (+cl, wa)))) = k
  +q1 = {Equal.sym(Mm.Buffers, w, v0, q) : {v0 == w : Mm.Buffers}}
  goes(g, i, ep, said, cs, l, own, c, e, es, ns, m, s, wd, z, vs, bs, v, u, ws, ds, w, alt, d, lv, f30, f0, su, go, t,
    (((%q1 : Nw.Prog.calls(g, l, e, wd, z, _, S.Cells.with(cs, m), s); cl), ((Pv.cpu(z, ws0, v0, ws, w, sm, zc), Pla.calls(g, l, e, wd, z, v0, S.Cells.with(cs, m), s, fr, cl)), (%q1 : Gc.And(Nw.Scan.none(_, Nw.Prog.two(g)), Se.Cap.now(l, s, _, Nw.Prog.two(g))); sc))), ((wa, (rm, nf)), en)), st)

def after.of(h: L.Here, x: Me.St, +u: Me.St, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +ws: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +ws0: Vs(), +v0: Mm.Buffers, +xs: Vs(), +ns: List<&2, S.Noted>, +m: H.Mem(), +s: S.Space, +e: Ss.Call, +i: Nw.Far,
  +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(Jl.Tn(h))), +f: M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(Jl.Tn(h)), C.St.bs(u)), ld: Nw.Loaded(Jl.Tn(h), C.St.bs(u)), +wk: Jl.Works(h, x), +su: Jl.Saves(h, x, u), go: Gc.And(S.Cells.fine(Nw.Prog.layout(Jl.Book(h)), cs), Jl.Goes.now(h, i, ep, said, cs, C.St.bs(u), Jl.Runs(h, own, c, es))),
  tu: Jl.Turned(h, own, es, cs, C.St.vs(x), C.St.bs(x), ws, ds, v, w, ws0, v0, xs, ns, m, s), cm: Jl.Comes(h, own, es, cs, ws0, v0, ns, m, s, e)) ->
  Hp.Ex(Me.St, z => Gc.And(Jl.Saves(h, Me.St{ws, ds}, z), Gc.And(Nx.Cells.next(L.Here.l(h), Nw.Prog.layout(Jl.Book(h)), cs, Jl.After(h, cs, m, s)), Nx.Task.start(Jl.Book(h), ep, said, Jl.After(h, cs, m, s), C.St.bs(z), L.Here.l(h), own, e, es)))):
  match h x le f ld wk su go tu cm:
    case L.Here{Nw.Turn{Nw.Prog{+b0, +n0, +y0, +top, +two, +ms}, +t1, +t2, +t3, +t4, +t5}, +d, +l, +w0, +mo, +a, +j, +hb} Me.St{+vs, +bs} +le1 +f1 +ld1 +wk1 +su1 Tuple{+ff, go1} Tuple{Tuple{+se, +s2}, Tuple{Tuple{_, Tuple{Tuple{_, +jx}, Tuple{Tuple{_, Tuple{p1, _}}, _}}}, Tuple{+tr, Tuple{Tuple{+js, +wt}, Tuple{_, Tuple{_, Tuple{+sm, Tuple{+h8, +sl}}}}}}}} Tuple{Tuple{sc, Tuple{rm, +nx}}, Tuple{k, Tuple{+st, Tuple{nf, en}}}}:
      +h0 = {L.Here{Nw.Turn{Nw.Prog{b0, n0, y0, top, two, ms}, t1, t2, t3, t4, t5}, d, l, w0, mo, a, j, hb} : L.Here}
      +lv = {long(h0, vs, bs, wk1) : Pt.Long(vs)}
      close(h0, ep, said, cs, own, e, es, m, s, ws, ds, ff, nx, st, turn.of(Nw.Prog{b0, n0, y0, top, two, ms}, i, ep, said, cs, l, own, c, e, es, ns, m, s, vs, bs, v, u, ws, ds, w, ws0, v0, T.D(xs, Ma.Alt()), T.D(xs, Ma.PE()), lv, small(d, two, t5, l, C.St.bs(u), le1, f1), Pla.loaded(Jl.Tn(h0), C.St.bs(u), ld1), fails(h0, Me.St{vs, bs}, wk1), su1, go1,
        ((se, s2), ((tr, phase(vs, xs, ws, lv, jx, js, p1)), ((js, wt), (h8, sl)))), sm, st, sc, rm, k, nf, en))

# LAW After.law
def after() -> Jl.After.law():
  +h => +x => +u => +own => +c => +es => +ep => +said => +cs => +ws => +ds => +v => +w => +ws0 => +v0 => +xs => +ns => +m => +s => +e => +i => +le => +f => ld => +wk => +su => go => tu => cm => after.of(h, x, u, own, c, es, ep, said, cs, ws, ds, v, w, ws0, v0, xs, ns, m, s, e, i, le, f, ld, wk, su, go, tu, cm)

# L.Turn.law for the kind joins, from the parts that are left
def joins(lens: Jl.Lens.law(), come: Jl.Comes.law(), count: Jl.Count.law()) -> L.Turn.law(L.Deed.joins{}):
  Jl.joins(Jl.holds(), lens, come, after(), count)
