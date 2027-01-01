# The lane behind the operation of a sure call
# ============================================
# LEMMA vars: Vars of ./lanes_behind_put.bend, for the pass of LEMMA ran (./lanes_calls_ran.bend). b4: the buffers there, which read as before the pass (./lanes_behind_chained.bend). c: the entries and the noted frames.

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
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_chained.bend as Bk2
import ./lanes_behind_keeps.bend as Bk
import ./lanes_behind_leads.bend as Ld2
import ./lanes_behind_pass.bend as Bp
import ./lanes_behind_put.bend as Pu
import ./lanes_behind_reads.bend as Rd
import ./lanes_behind_slot.bend as Bs
import ./lanes_calls_end.bend as Cn
import ./lanes_calls_late.bend as Cl
import ./lanes_calls_mark.bend as Mk
import ./lanes_calls_pass.bend as Cp
import ./lanes_calls_ran.bend as Cr
import ./lanes_calls_slot.bend as Cs
import ./lanes_calls_start.bend as Ca
import ./lanes_close.bend as Ce2
import ./lanes_goto.bend as Go
import ./lanes_inside_law.bend as I
import ./lanes_inside_step.bend as St
import ./lanes_joins.bend as Jo
import ./lanes_jump_steps.bend as Jst
import ./lanes_jumps.bend as J
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_last_jump.bend as Lj
import ./lanes_now.bend as N
import ./lanes_on_view.bend as V
import ./lanes_plain_value.bend as Pv
import ./lanes_pops_turn.bend as Pt
import ./lanes_puts_vars.bend as Vr
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_turn_last.bend as Tl

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# What is set on the way
# ----------------------

def Next.vars() -> Vs():
  List.append(&2, U32, Jo.Found(), Go.Goto.vars())

def Mark.vars() -> Vs():
  List.append(&2, U32, Jo.Begun(), Next.vars())

def Way.vars() -> Vs():
  List.append(&2, U32, Pt.Head.vars(), List.append(&2, U32, [G.Goes()], Mark.vars()))

def sets(+vs: Vs(), +xs: Vs(), +g: U32, +ws: Vs(), +jx: J.Sets(vs, xs, Pt.Head.vars()), +j: J.Sets(Lj.Start(Pt.On(xs, g)), ws, Jo.Found())) -> J.Sets(vs, Cn.Ps(xs, ws), Way.vars()):
  +y0 = {Pt.On(xs, g) : Vs()}
  +y1 = {Lj.Start(y0) : Vs()}
  +ps = {Cn.Ps(xs, ws) : Vs()}
  T.sets.then(vs, xs, ps, Pt.Head.vars(), List.append(&2, U32, [G.Goes()], Mark.vars()), jx, T.sets.then(xs, y0, ps, [G.Goes()], Mark.vars(), Pt.on(xs, g), T.sets.then(y0, y1, ps, Jo.Begun(), Next.vars(), Jo.start(y0), T.sets.then(y1, ws, ps, Jo.Found(), Go.Goto.vars(), j, (Cp.Gs(xs), ({==}, ({==}, {==})))))))

def clean() -> Vr.Clean(Way.vars()):
  ({==}, ({==}, (({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), (({==}, ({==}, ({==}, ({==}, Unit{})))), (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), {==})))))

def learns(+vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +r: Le.Room(vs), +j: J.Sets(vs, ws, Way.vars()), h: L.Learns(Me.St{vs, bs})) -> L.Learns(Me.St{ws, cs}):
  match h:
    case Inl{a}:
      Inl{T.sets.stay(vs, ws, Way.vars(), G.Late.var(), 0, r, {==}, j, a)}
    case Inr{Inl{a}}:
      Inr{Inl{T.sets.stay(vs, ws, Way.vars(), G.Late.var(), 1, r, {==}, j, a)}}
    case Inr{Inr{Tuple{Tuple{a, b}, Tuple{c, Tuple{d, e}}}}}:
      Inr{Inr{((T.sets.stay(vs, ws, Way.vars(), G.Late.var(), 2, r, {==}, j, a), T.sets.stay(vs, ws, Way.vars(), G.Aged(), 0, r, {==}, j, b)), (T.sets.stay(vs, ws, Way.vars(), G.Mode(), G.Mode.new(), r, {==}, j, c), (T.sets.stay(vs, ws, Way.vars(), G.Ent(), 0, r, {==}, j, d), T.sets.stay(vs, ws, Way.vars(), G.Join(), 0, r, {==}, j, e))))}}

# The function is known
# ---------------------

def known.fn(+n: U32, +ps: Vs(), +b4: Mm.Buffers, +l: Tl.Long(Me.St{ps, b4}), +hg: S.Vars.has(ps, G.Goes(), 1), +ht: S.Vars.has(ps, G.Taken(), 0), +hf: S.Vars.has(ps, G.Fail(), 0)) -> {Lc.Known.fn(n, Me.St{ps, b4}) == True{} : Bool}:
  Cl.is.val(Ma.And(Ma.Ne(G.V(G.Goes()), G.K(0)), Ma.Eq(G.Changed(), G.K(0))), n, Me.St{ps, b4}, 1, True{}, l, Sc.eval.op(Sh.Bin.and{}, Ma.Ne(G.V(G.Goes()), G.K(0)), Ma.Eq(G.Changed(), G.K(0)), n, ps, b4, 1, 1, 1,
    Sc.eval.op(Sh.Bin.ne{}, G.V(G.Goes()), G.K(0), n, ps, b4, 1, 0, 1, hg, {==}, {==}),
    Tl.eq.val(G.Changed(), 0, n, Me.St{ps, b4}, 0, Sc.eval.op(Sh.Bin.or{}, G.V(G.Taken()), G.V(G.Fail()), n, ps, b4, 0, 0, 0, ht, hf, {==})), {==}), {==})

# The place of the function
# -------------------------

def one(+a: U32, +b: U32, +e: {U32.add(a, 1) == U32.inc(b) : U32}) -> {a == b : U32}:
  Equal.trans(U32, a, U32.sub(U32.inc(a), 1), b, Equal.sym(U32, U32.sub(U32.inc(a), 1), a, Ce2.pred(a)),
    Equal.trans(U32, U32.sub(U32.inc(a), 1), U32.sub(U32.inc(b), 1), b, Equal.cong(U32, U32, t => U32.sub(t, 1), U32.inc(a), U32.inc(b), Equal.trans(U32, U32.inc(a), U32.add(a, 1), U32.inc(b), Equal.sym(U32, U32.add(a, 1), U32.inc(a), Oi.u32.inc_eq(a)), e)), Ce2.pred(b)))

def pc.same(+p0: Vs(), +v2: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers, +a: U32, +b: U32, +pc: U32, +ep: {pc == U32.inc(b) : U32}, +h: S.Vars.has(p0, Ma.Pc(), pc), +q: S.Vars.has(qs, Ma.Pc(), U32.add(a, 1)), sm: Pv.Same.turn(p0, v2, qs, w)) -> {a == b : U32}:
  (_, (s, _)) = sm
  one(a, b, K.some.inj(U32, U32.add(a, 1), U32.inc(b), Equal.trans(Mu(), Some{U32.add(a, 1)}, Me.At(U32, qs, Ma.Pc(), 0), Some{U32.inc(b)}, Equal.sym(Mu(), Me.At(U32, qs, Ma.Pc(), 0), Some{U32.add(a, 1)}, q), (%ep : {Me.At(U32, qs, Ma.Pc(), 0) == Some{_} : Mu()}; Pv.cpu.at(p0, qs, Ma.Pc(), pc, s, h)))))

def place.of(+n: Lr.Nums, +top: Nat, +e: Ss.Call, +ps: Vs(), +xl: U32, +p0: Vs(), +v2: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers, z: S.Cpu, +kf: S.Vars.has(ps, G.KF(), xl), +q: S.Vars.has(qs, Ma.Pc(), U32.add(xl, 1)), +sm: Pv.Same.turn(p0, v2, qs, w), cp: S.Vars.cpu(p0, z), h: Ca.Cpu.started(n, top, e, z)) -> Hp.Ex(U32, at => Gc.And(S.Vars.has(ps, G.KF(), at), Lr.Place.at(n, Ss.Call.fn(e), at))):
  match z cp h:
    case S.Cpu{+pc, _, _, _, _} Tuple{+b, _} Tuple{_, Tuple{+at, Tuple{+pl, +ep}}}:
      (at, ((%pc.same(p0, v2, qs, w, xl, at, pc, ep, b, q, sm) : S.Vars.has(ps, G.KF(), _); kf), pl))

def place(g: N.Prog, +top: Nat, +e: Ss.Call, +ps: Vs(), +b4: Mm.Buffers, +xl: U32, +p0: Vs(), +v2: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers, +z: S.Cpu, +kf: S.Vars.has(ps, G.KF(), xl), +q: S.Vars.has(qs, Ma.Pc(), U32.add(xl, 1)), +sm: Pv.Same.turn(p0, v2, qs, w), cp: S.Vars.cpu(p0, z), h: Ca.Cpu.started(N.Prog.nums(g), top, e, z)) -> Lc.Place(g, e, Me.St{ps, b4}):
  match g h:
    case N.Prog{_, +n, _, _, _, _} h:
      place.of(n, top, e, ps, xl, p0, v2, qs, w, z, kf, q, sm, cp, h)

# Together
# --------

def few(+ps: Vs(), +b4: Mm.Buffers, +c: Nat, +h: S.Vars.has(ps, G.Ent(), Gr.U(c)), +c24: Gc.Le(c, 24n)) -> Lc.Few(Me.St{ps, b4}):
  (c, (h, c24))

def slot(+two: Nat, +top: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +b4: Mm.Buffers, +xs: Vs(), +ws: Vs(), +e2: {two == Nat.double(top) : Nat}, +sm: Sw.Small(two), +fr: Cs.Framed(top, T.D(xs, Ma.Alt())), +r: Le.Room(ws), +hk: S.Vars.has(ws, G.KF(), Cp.XL(xs)), +e3: {Mm.Buffers.at(v, 3) == Mm.Buffers.at(b4, 3) : Maybe<&2, Mm.Buffer>}, +gv: Bs.Given(top, v, Cp.XL(xs), T.D(xs, Ma.PE()), 1)) -> Lc.Slot(two, Me.St{Cn.Ps(xs, ws), b4}):
  Cs.after(two, top, xs, ws, b4, e2, sm, fr, r, hk, Cs.given.to(top, v, b4, Cp.XL(xs), T.D(xs, Ma.PE()), 1, e3, gv))

# what the operation begins with
def Starts(+xs: Vs(), +ws: Vs()) -> Data:
  Gc.And(Gc.And(S.Vars.has(ws, G.KF(), Cp.XL(xs)), S.Vars.has(ws, G.Goes(), 1)), Gc.And(S.Vars.has(ws, G.Taken(), 0), S.Vars.has(ws, G.Fail(), 0)))

def starts(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +g: U32, +ws: Vs(), h: Cp.Four(vs, v, xs, g, ws)) -> Gc.And(J.Sets(Lj.Start(Pt.On(xs, g)), ws, Jo.Found()), Starts(xs, ws)):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+ht, Tuple{+hf, _}}}}}, Tuple{_, Tuple{+j, Tuple{_, Tuple{+kf, +go}}}}}:
      (j, ((kf, go), (ht, hf)))

def four.of(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +g: U32, +ws: Vs(), h: Cp.Four(vs, v, xs, g, ws)) -> Jst.Four(Mk.Back(), vs, v, xs, J.Goto(), g, 0, ws, v, Cn.Ps(xs, ws)):
  (f, _) = h
  f

def late.of(+h: L.Here, +x: Me.St, k: L.Knows(h, x)) -> L.Learns(x):
  match k:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{l, _}}}}}}}:
      l

def again.of(+h: L.Here, +x: Me.St, k: L.Knows(h, x)) -> L.Var(x, G.Again(), 0):
  match k:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}:
      a

def phase.of(+h: L.Here, +x: Me.St, k: L.Knows(h, x)) -> L.Stays(L.Phase.code(), L.Here.n(h), x):
  match k:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{p, _}}}}}}}}}:
      p

# b4: the buffers behind the operation
def vars.at(+h: L.Here, +e: Ss.Call, +top: Nat, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +xs: Vs(), +ws: Vs(), +qs: Vs(), +p0: Vs(), +v2: Mm.Buffers, +w: Mm.Buffers, +z1: S.Cpu, +b4: Mm.Buffers, +c: Nat, +lg: Pt.Long(vs), +lw: Pt.Long(ws), +lp: Pt.Long(Cn.Ps(xs, ws)), +js: J.Sets(vs, Cn.Ps(xs, ws), Way.vars()), +sm: Sw.Small(L.Here.two(h)), +e2: {L.Here.two(h) == Nat.double(top) : Nat},
  +s4: V.Sees(Cn.Ps(xs, ws), v, b4, Ko.Start(L.Here.l(h), L.Here.two(h)), Ko.Size(L.Here.two(h))), al: Bk2.At(L.Here.n(h), vs, bs, Cn.Ps(xs, ws), b4), wk: I.Works(h, Me.St{vs, bs}), +fr: Cs.Framed(top, T.D(xs, Ma.Alt())), +gv: Bs.Given(top, v, Cp.XL(xs), T.D(xs, Ma.PE()), 1), sw: Starts(xs, ws), +ent: S.Vars.has(vs, G.Ent(), Gr.U(c)), +c24: Gc.Le(c, 24n),
  +pc: S.Vars.has(qs, Ma.Pc(), U32.add(Cp.XL(xs), 1)), +sa: Pv.Same.turn(p0, v2, qs, w), +cp: S.Vars.cpu(p0, z1), +st: Ca.Cpu.started(N.Prog.nums(St.Prog(I.Tn(h))), top, e, z1)) -> Pu.Vars(h, e, Me.St{Cn.Ps(xs, ws), b4}):
  match al wk sw:
    case Tuple{+lk, Tuple{_, +go}} Tuple{+sg, Tuple{+rn, Tuple{+kn, Tuple{+wa, +bu}}}} Tuple{Tuple{+kf, +gs}, Tuple{+ta, +fa}}:
      +ps = {Cn.Ps(xs, ws) : Vs()}
      +r = {T.room(vs, lg) : Le.Room(vs)}
      +rw = {T.room(ws, lw) : Le.Room(ws)}
      +r2 = {T.room(ps, lp) : Le.Room(ps)}
      +two = {L.Here.two(h) : Nat}
      +uw = {Bp.view.of(ps, v, b4, L.Here.l(h), two, s4) : S.View.of(b4, L.Here.l(h), two, v)}
      +pt = {Le.knows(Cp.Gs(xs), ws, G.Taken(), 0, rw, {==}, ta) : S.Vars.has(ps, G.Taken(), 0)}
      +pk = {Le.knows(Cp.Gs(xs), ws, G.KF(), Cp.XL(xs), rw, {==}, kf) : S.Vars.has(ps, G.KF(), Cp.XL(xs))}
      (((Rd.vars(h, vs, ps, bs, b4, v, Way.vars(), r, r2, js, lk, sm, uw, clean(), kn, sg, rn, pt, learns(vs, bs, ps, b4, r, js, late.of(h, Me.St{vs, bs}, kn))), Rd.busy(h, vs, ps, bs, b4, v, sm, lk, uw, bu)),
          (Rd.looks(Lc.After.code(), L.Here.n(h), vs, ps, bs, b4, Way.vars(), r, r2, js, lk, clean(), phase.of(h, Me.St{vs, bs}, kn), again.of(h, Me.St{vs, bs}, kn), rn, go, wa),
            (slot(two, top, v, bs, b4, xs, ws, e2, sm, fr, rw, kf, Ld2.same.three(ps, v, b4, Ko.Start(L.Here.l(h), two), Ko.Size(two), s4), gv), few(ps, b4, c, T.sets.stay(vs, ps, Way.vars(), G.Ent(), Gr.U(c), r, {==}, js, ent), c24)))),
        (place(St.Prog(I.Tn(h)), top, e, ps, b4, Cp.XL(xs), p0, v2, qs, w, z1, pk, pc, sa, cp, st),
          known.fn(L.Here.n(h), ps, b4, lp, Le.knows(Cp.Gs(xs), ws, G.Goes(), 1, rw, {==}, gs), pt, Le.knows(Cp.Gs(xs), ws, G.Fail(), 0, rw, {==}, fa))))

# LEMMA
def vars(+h: L.Here, +e: Ss.Call, +top: Nat, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +xs: Vs(), +g: U32, +ws: Vs(), +qs: Vs(), +p0: Vs(), +v2: Mm.Buffers, +z1: S.Cpu, +b4: Mm.Buffers, +c: Nat, +lg: Pt.Long(vs), +sm: Sw.Small(L.Here.two(h)), +e2: {L.Here.two(h) == Nat.double(top) : Nat}, +se: V.Sees(vs, v, bs, Ko.Start(L.Here.l(h), L.Here.two(h)), Ko.Size(L.Here.two(h))),
  +s4: V.Sees(Cn.Ps(xs, ws), v, b4, Ko.Start(L.Here.l(h), L.Here.two(h)), Ko.Size(L.Here.two(h))), +be: {Lc.Behind(L.Here.n(h), Me.St{vs, bs}) == Me.St{Cn.Ps(xs, ws), b4} : Me.St}, +wk: I.Works(h, Me.St{vs, bs}), +ent: S.Vars.has(vs, G.Ent(), Gr.U(c)), +c24: Gc.Le(c, 24n), +cp: S.Vars.cpu(p0, z1), +st: Ca.Cpu.started(N.Prog.nums(St.Prog(I.Tn(h))), top, e, z1),
  tu: Cr.Turned(L.Here.two(h), top, vs, v, p0, v2, xs), pa: Cr.Passed(vs, v, p0, v2, xs, g, ws, qs)) -> Pu.Vars(h, e, Me.St{Cn.Ps(xs, ws), b4}):
  match tu pa:
    case Tuple{Tuple{_, +jx}, Tuple{Tuple{_, +fr}, Tuple{Tuple{+gv, _}, _}}} Tuple{+fo, Tuple{Tuple{_, Tuple{_, Tuple{+pc, _}}}, +sa}}:
      +f4 = {four.of(vs, v, xs, g, ws, fo) : Jst.Four(Mk.Back(), vs, v, xs, J.Goto(), g, 0, ws, v, Cn.Ps(xs, ws))}
      +sw = {starts(vs, v, xs, g, ws, fo) : Gc.And(J.Sets(Lj.Start(Pt.On(xs, g)), ws, Jo.Found()), Starts(xs, ws))}
      +j = {K.p2.fst(J.Sets(Lj.Start(Pt.On(xs, g)), ws, Jo.Found()), Starts(xs, ws), sw) : J.Sets(Lj.Start(Pt.On(xs, g)), ws, Jo.Found())}
      +js = {sets(vs, xs, g, ws, jx, j) : J.Sets(vs, Cn.Ps(xs, ws), Way.vars())}
      +lx = {Jo.long.sets(vs, xs, Pt.Head.vars(), lg, jx) : Pt.Long(xs)}
      +l1 = {Cp.long.start(Pt.On(xs, g), Mk.long.on(xs, g, lx)) : Pt.Long(Lj.Start(Pt.On(xs, g)))}
      vars.at(h, e, top, vs, bs, v, xs, ws, qs, p0, v2, Cn.Last(xs, v), z1, b4, c, lg, Jo.long.sets(Lj.Start(Pt.On(xs, g)), ws, Jo.Found(), l1, j), Jo.long.sets(vs, Cn.Ps(xs, ws), Way.vars(), lg, js), js, sm, e2, s4,
        Bk2.alike(Mk.Back(), L.Here.n(h), vs, v, bs, xs, J.Goto(), g, 0, ws, v, Cn.Ps(xs, ws), b4, Ko.Start(L.Here.l(h), L.Here.two(h)), Ko.Size(L.Here.two(h)), Nil{}, lx, se, f4, Bk.none(v), Unit{}, be), wk, fr, gv, K.p2.snd(J.Sets(Lj.Start(Pt.On(xs, g)), ws, Jo.Found()), Starts(xs, ws), sw), ent, c24, pc, sa, cp, st)
