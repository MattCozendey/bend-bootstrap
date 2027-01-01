# The lane behind the operation of a jump of joins
# ================================================
#
# What the laws ask of the variables there (Vars of ./lanes_behind_put.bend): what the lane knows, its looks, the place of the value, its entries, and the function that it enters. LEMMA vars.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_put.bend as Pu
import ./lanes_behind_slot.bend as Bs
import ./lanes_calls_pass.bend as Cp
import ./lanes_calls_slot.bend as Cs
import ./lanes_goto.bend as Go
import ./lanes_inside_law.bend as I
import ./lanes_inside_step.bend as St
import ./lanes_joins.bend as Jo
import ./lanes_jump_steps.bend as Js
import ./lanes_jumps.bend as J
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_last_jump.bend as Lj
import ./lanes_calls_mark.bend as Mk
import ./lanes_now.bend as N
import ./lanes_on_view.bend as V
import ./lanes_pass_behind.bend as Bh
import ./lanes_pops_turn.bend as Pt
import ./lanes_puts_late.bend as Pl
import ./lanes_puts_pass.bend as Pp
import ./lanes_puts_vars.bend as Pv
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_steps_known.bend as Kn
import ./lanes_value_deed.bend as Vd

def Vs() -> Data:
  List<&2, U32>

# The variables that changed
# --------------------------

def Mid.vars() -> Vs():
  List.append(&2, U32, List.append(&2, U32, Pt.Head.vars(), [G.Goes()]), List.append(&2, U32, Jo.Begun(), List.append(&2, U32, Pp.Found(), Go.Goto.vars())))

def sets(+vs: Vs(), +xs: Vs(), +g: U32, +ws: Vs(), +jx: J.Sets(vs, xs, Pt.Head.vars()), +j: J.Sets(Lj.Start(Pt.On(xs, g)), ws, Pp.Found())) -> J.Sets(vs, Pp.Ps(xs, ws), Mid.vars()):
  +y0 = {Pt.On(xs, g) : Vs()}
  +y1 = {Lj.Start(y0) : Vs()}
  +ps = {Pp.Ps(xs, ws) : Vs()}
  T.sets.then(vs, y0, ps, List.append(&2, U32, Pt.Head.vars(), [G.Goes()]), List.append(&2, U32, Jo.Begun(), List.append(&2, U32, Pp.Found(), Go.Goto.vars())), T.sets.then(vs, xs, y0, Pt.Head.vars(), [G.Goes()], jx, Pt.on(xs, g)),
    T.sets.then(y0, y1, ps, Jo.Begun(), List.append(&2, U32, Pp.Found(), Go.Goto.vars()), Jo.start(y0), T.sets.then(y1, ws, ps, Pp.Found(), Go.Goto.vars(), j, (Cp.Gs(xs), ({==}, ({==}, {==}))))))

def clean() -> Pv.Clean(Mid.vars()):
  ({==}, ({==}, (({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), (({==}, ({==}, ({==}, ({==}, Unit{})))), (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), {==})))))

# The function that it enters
# ---------------------------

def known(+n: U32, +ps: Vs(), +b: Mm.Buffers, +l: Pt.Long(ps), +go: S.Vars.has(ps, G.Goes(), 1), +ta: S.Vars.has(ps, G.Taken(), 0), +fa: S.Vars.has(ps, G.Fail(), 0)) -> {Lc.Known.fn(n, Me.St{ps, b}) == True{} : Bool}:
  +c = {Pl.At(n, Nil{}, ps, b) : Kn.At}
  Vd.bit(Ma.And(Ma.Ne(G.V(G.Goes()), G.K(0)), Ma.Eq(G.Changed(), G.K(0))), n, Me.St{ps, b}, True{}, l,
    Kn.op(c, Sh.Bin.and{}, Ma.Ne(G.V(G.Goes()), G.K(0)), Ma.Eq(G.Changed(), G.K(0)), 1, 1, 1, Kn.op(c, Sh.Bin.ne{}, G.V(G.Goes()), G.K(0), 1, 0, 1, go, {==}, {==}), Kn.op(c, Sh.Bin.eq{}, G.Changed(), G.K(0), 0, 0, 1, Kn.op(c, Sh.Bin.or{}, G.V(G.Taken()), G.V(G.Fail()), 0, 0, 0, ta, fa, {==}), {==}, {==}), {==}))

def inc.inj(+a: U32, +b: U32, +e: {U32.inc(a) == U32.add(b, 1) : U32}) -> {b == a : U32}:
  Equal.trans(U32, b, U32.sub(U32.add(b, 1), 1), a, Gr.eq(Nil{}, [b], Gr.G.v{0n}, Gr.G.s{Gr.G.a{Gr.G.v{0n}, Gr.G.k{1}}, Gr.G.k{1}}, {==}),
    Equal.trans(U32, U32.sub(U32.add(b, 1), 1), U32.sub(U32.add(a, 1), 1), a, Equal.cong(U32, U32, x => U32.sub(x, 1), U32.add(b, 1), U32.add(a, 1), Equal.trans(U32, U32.add(b, 1), U32.inc(a), U32.add(a, 1), Equal.sym(U32, U32.inc(a), U32.add(b, 1), e), Equal.sym(U32, U32.add(a, 1), U32.inc(a), Oi.u32.inc_eq(a)))),
      Gr.eq(Nil{}, [a], Gr.G.s{Gr.G.a{Gr.G.v{0n}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.v{0n}, {==})))

# pc: of the machine at the next call
def place(+g: N.Prog, +e: Ss.Call, +ps: Vs(), +b: Mm.Buffers, +xl: U32, +pc: U32, +hk: S.Vars.has(ps, G.KF(), xl), +ep: {pc == U32.add(xl, 1) : U32}, h: Hp.Ex(U32, at => Gc.And(Lr.Place.at(N.Prog.nums(g), Ss.Call.fn(e), at), {pc == U32.inc(at) : U32}))) -> Lc.Place(g, e, Me.St{ps, b}):
  (+at, (+p, +q)) = h
  (at, ((%inc.inj(at, xl, Equal.trans(U32, U32.inc(at), pc, U32.add(xl, 1), Equal.sym(U32, pc, U32.inc(at), q), ep)) : S.Vars.has(ps, G.KF(), _); hk), p))

# What it knows
# -------------

def phase.of(+h: L.Here, +x: Me.St, k: L.Knows(h, x)) -> Gc.And(L.Stays(L.Phase.code(), L.Here.n(h), x), L.Var(x, G.Again(), 0)):
  match k:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, Tuple{_, Tuple{_, Tuple{p, _}}}}}}}}}:
      (p, a)

def ran(+n: U32, +x: Me.St, +ps: Vs(), +v: Mm.Buffers, +b4: Mm.Buffers, +start: U32, +size: Nat, +e: {Lc.Behind(n, x) == Me.St{ps, b4} : Me.St}, h: Js.Stepped(n, x, ps, v, start, size)) -> {L.Run(Pa.Pass(), n, x) == L.Does(Lc.After.code(), n, Me.St{ps, b4}) : Maybe<&2, Me.St>}:
  (_, ((_, +r), _)) = h
  %e : {L.Run(Pa.Pass(), n, x) == L.Does(Lc.After.code(), n, _) : Maybe<&2, Me.St>}
  r

def lane(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +ps: Vs(), +b4: Mm.Buffers, +w: Pv.Way, +r: Le.Room(vs), +r2: Le.Room(ps), +k: Pv.Near(w, Pp.Back(), bs, b4), +j: J.Sets(vs, ps, Mid.vars()), +ta: S.Vars.has(ps, G.Taken(), 0), +la: S.Vars.has(ps, G.Late.var(), 0), +go: {L.Run(Pa.Pass(), L.Here.n(h), Me.St{vs, bs}) == L.Does(Lc.After.code(), L.Here.n(h), Me.St{ps, b4}) : Maybe<&2, Me.St>}, wk: L.Works(h, Me.St{vs, bs})) ->
  Gc.And(Gc.And(Lc.Lane.vars(h, Me.St{ps, b4}), L.Busy(h, Me.St{ps, b4})), Lc.Looks.by(Lc.After.code(), L.Here.n(h), Me.St{ps, b4})):
  match wk:
    case Tuple{Tuple{+st, Tuple{+rn, Tuple{+kn, Tuple{wa, bu}}}}, _}:
      +pa = {phase.of(h, Me.St{vs, bs}, kn) : Gc.And(L.Stays(L.Phase.code(), L.Here.n(h), Me.St{vs, bs}), L.Var(Me.St{vs, bs}, G.Again(), 0))}
      ((Pv.vars(h, vs, ps, w, Pp.Back(), bs, b4, k, Mid.vars(), r, r2, j, clean(), kn, st, rn, ta, Inl{la}), Pv.busy(h, vs, ps, w, Pp.Back(), bs, b4, k, bu)),
        Pv.looks(Lc.After.code(), L.Here.n(h), vs, ps, w, Pp.Back(), bs, b4, k, Mid.vars(), r, r2, j, clean(), K.p2.fst(L.Stays(L.Phase.code(), L.Here.n(h), Me.St{vs, bs}), L.Var(Me.St{vs, bs}, G.Again(), 0), pa), K.p2.snd(L.Stays(L.Phase.code(), L.Here.n(h), Me.St{vs, bs}), L.Var(Me.St{vs, bs}, G.Again(), 0), pa), rn, go, wa))

# LEMMA. ne: how many entries; top, pc: of the machine at the next call
def vars(+h: L.Here, +e: Ss.Call, +top: Nat, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +xs: Vs(), +g: U32, +ws: Vs(), +b4: Mm.Buffers, +start: U32, +size: Nat, +ne: Nat, +pc: U32, +l: Pt.Long(vs), +la: S.Vars.has(vs, G.Late.var(), 0), +fl: S.Vars.has(vs, G.Fail(), 0), +en: S.Vars.has(vs, G.Ent(), Gr.U(ne)), +le: Gc.Le(ne, 24n), +e2: {L.Here.two(h) == Nat.double(top) : Nat}, +sm: Sw.Small(L.Here.two(h)), +s: V.Sees(vs, v, bs, start, size), +jx: J.Sets(vs, xs, Pt.Head.vars()),
  f: Pp.Four(vs, v, xs, g, ws), +eb: {Lc.Behind(L.Here.n(h), Me.St{vs, bs}) == Me.St{Pp.Ps(xs, ws), b4} : Me.St}, +s4: V.Sees(Pp.Ps(xs, ws), v, b4, start, size), +fr: Cs.Framed(top, T.D(xs, Ma.Alt())), +gv: Bs.Given(top, b4, Cp.XL(xs), T.D(xs, Ma.PE()), 1), +ep: {pc == U32.add(Cp.XL(xs), 1) : U32}, pl: Hp.Ex(U32, at => Gc.And(Lr.Place.at(N.Prog.nums(St.Prog(I.Tn(h))), Ss.Call.fn(e), at), {pc == U32.inc(at) : U32})),
  wk: L.Works(h, Me.St{vs, bs})) -> Pu.Vars(h, e, Me.St{Pp.Ps(xs, ws), b4}):
  match f:
    case Tuple{+f4, Tuple{_, Tuple{+j, Tuple{_, Tuple{+hk, +hg}}}}}:
      +n = {L.Here.n(h) : U32}
      +ps = {Pp.Ps(xs, ws) : Vs()}
      +js = {sets(vs, xs, g, ws, jx, j) : J.Sets(vs, ps, Mid.vars())}
      +rv = {T.room(vs, l) : Le.Room(vs)}
      +lx = {Jo.long.sets(vs, xs, Pt.Head.vars(), l, jx) : Pt.Long(xs)}
      +y0 = {Pt.On(xs, g) : Vs()}
      +ly = {Mk.long.on(xs, g, lx) : Pt.Long(y0)}
      +l1 = {Pp.long.start(y0, ly) : Pt.Long(Lj.Start(y0))}
      +lw = {Jo.long.sets(Lj.Start(y0), ws, Pp.Found(), l1, j) : Pt.Long(ws)}
      +rw = {T.room(ws, lw) : Le.Room(ws)}
      +jp = {(Cp.Gs(xs), ({==}, ({==}, {==}))) : J.Sets(ws, ps, Go.Goto.vars())}
      +lp = {Jo.long.sets(vs, ps, Mid.vars(), l, js) : Pt.Long(ps)}
      +rp = {T.room(ps, lp) : Le.Room(ps)}
      +ta = {T.sets.stay(ws, ps, Go.Goto.vars(), G.Taken(), 0, rw, {==}, jp, T.sets.stay(Lj.Start(y0), ws, Pp.Found(), G.Taken(), 0, T.room(Lj.Start(y0), l1), {==}, j, Jo.taken(y0, T.room(y0, ly)))) : S.Vars.has(ps, G.Taken(), 0)}
      +fa = {T.sets.stay(vs, ps, Mid.vars(), G.Fail(), 0, rv, {==}, js, fl) : S.Vars.has(ps, G.Fail(), 0)}
      +w = {Pv.Way{n, vs, v, xs, J.Goto(), g, 0, ws, ps, start, size} : Pv.Way}
      +m = {lane(h, vs, bs, ps, b4, w, rv, rp, ((lx, s), (f4, (eb, s4))), js, ta, T.sets.stay(vs, ps, Mid.vars(), G.Late.var(), 0, rv, {==}, js, la), ran(n, Me.St{vs, bs}, ps, v, b4, start, size, eb, Js.steps(Pp.Back(), n, vs, v, bs, xs, J.Goto(), g, 0, ws, v, ps, start, size, lx, s, f4)), wk) : Gc.And(Gc.And(Lc.Lane.vars(h, Me.St{ps, b4}), L.Busy(h, Me.St{ps, b4})), Lc.Looks.by(Lc.After.code(), n, Me.St{ps, b4}))}
      ((K.p2.fst(Gc.And(Lc.Lane.vars(h, Me.St{ps, b4}), L.Busy(h, Me.St{ps, b4})), Lc.Looks.by(Lc.After.code(), n, Me.St{ps, b4}), m), (K.p2.snd(Gc.And(Lc.Lane.vars(h, Me.St{ps, b4}), L.Busy(h, Me.St{ps, b4})), Lc.Looks.by(Lc.After.code(), n, Me.St{ps, b4}), m),
        (Cs.after(L.Here.two(h), top, xs, ws, b4, e2, sm, fr, rw, hk, gv), (ne, (T.sets.stay(vs, ps, Mid.vars(), G.Ent(), Gr.U(ne), rv, {==}, js, en), le))))),
        (place(St.Prog(I.Tn(h)), e, ps, b4, Cp.XL(xs), pc, T.sets.stay(ws, ps, Go.Goto.vars(), G.KF(), Cp.XL(xs), rw, {==}, jp, hk), ep, pl), known(n, ps, b4, lp, T.sets.stay(ws, ps, Go.Goto.vars(), G.Goes(), 1, rw, {==}, jp, hg), ta, fa)))
