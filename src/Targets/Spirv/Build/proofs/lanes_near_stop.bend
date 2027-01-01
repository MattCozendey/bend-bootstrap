# The first lane in a stop, before a turn
# =======================================
#
# Stop.law of ./lanes_near_open.bend from two smaller premises. In a stop the lane walks in the collector, and its slice says that nothing is offered (word 44). The slice that it sees and its variables are as in ./lanes_near_takes.bend.
#
# PREMISES:
#   Counts.law   the state says that a lane in a stop has at most 24 entries and that no call beside comes next. It is a clause of the state to come: number 42 of handover/worker/round.txt
#   Takes.law    the turn of this lane, as Takes of ./lanes_near_takes.bend
# LEMMA stop.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/turn_state.bend as Ts
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_empty.bend as Be
import ./lanes_behind_ground.bend as Bg
import ./lanes_done_start.bend as Ds
import ./lanes_inside_before.bend as Bf
import ./lanes_inside_busy.bend as Bu
import ./lanes_inside_law.bend as I
import ./lanes_inside_ran.bend as Rn
import ./lanes_inside_step.bend as St
import ./lanes_inside_view.bend as Iv
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_near_ents.bend as Ne
import ./lanes_near_law.bend as Nl
import ./lanes_near_open.bend as No
import ./lanes_near_pass.bend as Np
import ./lanes_near_takes.bend as Nt
import ./lanes_now.bend as N
import ./lanes_quits_saves.bend as Qs
import ./lanes_saves_on.bend as So
import ./lanes_start_saved.bend as Ns
import ./lanes_state.bend as S
import ./lanes_steps.bend as T

def Vs() -> Data:
  List<&2, U32>

# The two premises
# ----------------

def Counted(+two: Nat, +v: Mm.Buffers) -> Data:
  Gc.And(Hp.Ex(U32, x => Gc.And(S.Link.is(v, two, 20, x), Gc.Le(U32.to_nat(x), 24n))), S.Link.is(v, two, 21, 0))

# LAW, open
def Counts.law() -> Type:
  @+i: N.Far -> @+g: N.Prog -> @+q: Ss.Fix -> @+c: Ss.Call -> @+ck: Maybe<&2, Ss.Call> -> @+v: Mm.Buffers -> N.Halts.at.far(Some{i}, g, q, c, ck, v) -> Counted(N.Prog.two(g), v)

# the state has it: the fourth word of Stop.links
def counts.of(i: N.Far, +g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers, h: N.Halts.at.far(Some{i}, g, q, c, ck, v)) -> Counted(N.Prog.two(g), v):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+b, _}}}}}}, _}}}}}}}}}}}:
      b

# LAW: Counts.law
def counts() -> Counts.law():
  +i => +g => +q => +c => +ck => +v => h => counts.of(i, g, q, c, ck, v, h)

# LAW, open
def Takes.law() -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+fp: U32 -> @+alt: U32 -> @+pc: U32 -> {L.Here.l(h) == 0n : Nat} -> Ts.Has(C.St.vs(x), Ma.Fp(), fp) -> Ts.Has(C.St.vs(x), Ma.Alt(), alt) -> Ts.Has(C.St.vs(x), Ma.Pc(), pc) ->
    M.Right(I.Tn(h)) -> N.Means(I.Tn(h), a) -> I.Wide(h) -> L.Bounds(h) -> I.Works(h, x) -> I.Saves(h, x, u) -> I.Old(h, a, i, C.St.bs(u)) -> Bu.Told(L.Here.l(h), L.Here.two(h), C.St.bs(u)) -> L.Open.stop.far(Some{i}, I.Tn(h), L.Here.l(h), L.Here.w0(h), a, C.St.bs(u)) ->
      N.Means(I.Tn(h), a) & Nt.Takes(L.Here.two(h), C.St.vs(x), Bg.V0(h, x), fp, alt, pc)

# The entries
# -----------

def none(i: N.Far, +two: Nat, +g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers, h: N.Halts.at.far(Some{i}, g, q, c, ck, v)) -> S.Link.is(v, N.Prog.two(g), 44, 0):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+b, _}}}}, _}}}}}}}}}}}:
      b

# o: the slice as the lane saves it
def count(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +six: Ns.Six(two, vs, v), h: Counted(two, So.Out(two, vs, v))) -> Ne.Count(T.D(vs, G.Ent()), T.D(vs, G.Join())):
  match h:
    case Tuple{Tuple{+x, Tuple{+a, +le}}, +j}:
      ((%(Ne.link(two, So.Out(two, vs, v), 20, x, T.D(vs, G.Ent()), a, Ns.six.ent(two, vs, v, six)) : {x == T.D(vs, G.Ent()) : U32}) : Gc.Le(U32.to_nat(_), 24n); le), Inr{Ne.link(two, So.Out(two, vs, v), 21, T.D(vs, G.Join()), 0, Ns.six.join(two, vs, v, six), j)})

def moved(+two: Nat, +v: Mm.Buffers, +o: Mm.Buffers, +us: Mm.Buffers, +vw: S.View.of(us, 0n, two, v), +ow: S.View.of(us, 0n, two, o), h: Counted(two, v)) -> Counted(two, o):
  match h:
    case Tuple{Tuple{+x, Tuple{+a, +le}}, +j}:
      ((x, (Ds.over(two, v, o, us, 20n, x, {==}, vw, ow, a), le)), Ds.over(two, v, o, us, 21n, 0, {==}, vw, ow, j))

def few(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +six: Ns.Six(two, vs, v), +n: S.Link.is(So.Out(two, vs, v), two, 44, 0)) -> Gc.Le(U32.to_nat(T.D(vs, G.Fc())), 8n):
  Bf.few.of(So.Over(two, vs, v), two, vs, v, {==}, (%(Ne.link(two, So.Out(two, vs, v), 44, 0, So.Fc.on(two, vs, v), n, Ns.six.fc(two, vs, v, six)) : {0 == So.Fc.on(two, vs, v) : U32}) : Gc.Le(U32.to_nat(_), 8n); {==}))

def ents(+n: U32, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +us: Mm.Buffers, +r: Le.Room(vs), +sz: So.Sized(two, v), +k: L.Stays(L.Phase.code(), n, Me.St{vs, bs}), +vw: S.View.of(us, 0n, two, w), +ow: S.View.of(us, 0n, two, So.Out(two, vs, v)), +z: S.Link.is(w, two, 44, 0), +ct: Counted(two, w)) -> K.P2(Nl.Ents(vs), Nl.Low(vs, G.Fc())):
  +six = Ns.written(two, vs, v, sz)
  Ne.ents(n, vs, bs, r, few(two, vs, v, six, Ds.over(two, w, So.Out(two, vs, v), us, 44n, 0, {==}, vw, ow, z)), k, count(two, vs, v, six, moved(two, w, So.Out(two, vs, v), us, vw, ow, ct)))

def halted(counts: Counts.law(), +n: U32, +g: N.Prog, +q: Ss.Fix, +i: N.Far, +a: S.All, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +us: Mm.Buffers, +r: Le.Room(vs), +sz: So.Sized(N.Prog.two(g), v), +k: L.Stays(L.Phase.code(), n, Me.St{vs, bs}), +ow: S.View.of(us, 0n, N.Prog.two(g), So.Out(N.Prog.two(g), vs, v)),
  h: Hp.Ex(Ss.Call, c => Hp.Ex(Maybe<&2, Ss.Call>, ck => Gc.And({a == N.Alone(c, ck) : S.All}, Hp.Ex(Mm.Buffers, w => Gc.And(S.View.of(us, 0n, N.Prog.two(g), w), N.Halts.at.far(Some{i}, g, q, c, ck, w))))))) -> K.P2(Nl.Ents(vs), Nl.Low(vs, G.Fc())):
  match h:
    case Tuple{+c, Tuple{+ck, Tuple{_, Tuple{+w, Tuple{+vw, +ha}}}}}:
      ents(n, N.Prog.two(g), vs, bs, v, w, us, r, sz, k, vw, ow, none(i, N.Prog.two(g), g, q, c, ck, w, ha), counts(i)(g)(q)(c)(ck)(w)(ha))

def seen(counts: Counts.law(), +n: U32, +g: N.Prog, +q: Ss.Fix, +l: Nat, +i: N.Far, +a: S.All, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +us: Mm.Buffers, +l0: {l == 0n : Nat}, +k: L.Stays(L.Phase.code(), n, Me.St{vs, bs}), la: Iv.Lane(l, N.Prog.two(g), vs, bs, v, us),
  h: Hp.Ex(Ss.Call, c => Hp.Ex(Maybe<&2, Ss.Call>, ck => Gc.And({a == N.Alone(c, ck) : S.All}, Hp.Ex(Mm.Buffers, w => Gc.And(S.View.of(us, 0n, N.Prog.two(g), w), N.Halts.at.far(Some{i}, g, q, c, ck, w))))))) -> K.P2(Nl.Ents(vs), Nl.Low(vs, G.Fc())):
  match la:
    case Tuple{Tuple{_, +o}, Tuple{Tuple{+r, +sz}, _}}:
      halted(counts, n, g, q, i, a, vs, bs, v, us, r, sz, k, Nt.first(l, N.Prog.two(g), us, So.Out(N.Prog.two(g), vs, v), l0, o), h)

# The lane and its entries
# ------------------------

def Stands(+h: L.Here, +x: Me.St, +u: Me.St) -> Data:
  Gc.And(Iv.Lane(L.Here.l(h), Bg.Two(h), C.St.vs(x), C.St.bs(x), Bg.V0(h, x), C.St.bs(u)), K.P2(Nl.Ents(C.St.vs(x)), Nl.Low(C.St.vs(x), G.Fc())))

def stands(counts: Counts.law(), h: L.Here, x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +l0: {L.Here.l(h) == 0n : Nat}, +wi: I.Wide(h), +wk: I.Works(h, x), +sv: I.Saves(h, x, u), +old: I.Old(h, a, i, C.St.bs(u)), o: L.Open.stop.far(Some{i}, I.Tn(h), L.Here.l(h), L.Here.w0(h), a, C.St.bs(u))) -> Stands(h, x, u):
  match h x l0 wi wk sv old o:
    case L.Here{N.Turn{+g, +q, +sp, +r, +e, +wd}, +d, +l, +w0, +most, +b, +j0, +b0} Me.St{+vs, +bs} +l0 +wi +wk +sv +old Tuple{+ha, _}:
      +h = {St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0) : L.Here}
      +bo = {St.bounds(h, a, i, C.St.bs(u), old) : Gc.And({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n))}
      +hr = {K.p2.fst({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n), bo) : {U32.is_lt(r, 2) == True{} : Bool}}
      +hl = {Rn.few(l, wd, wi, K.p2.snd({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n), bo)) : Gc.Le(1n+l, 64n)}
      +ft = {St.fits(h, a, i, C.St.bs(u), old) : M.Fits(d, N.Prog.two(g), wd, C.St.bs(u))}
      +la = {Iv.lane(h, Me.St{vs, bs}, u, hl, hr, ft, sv, wk) : Iv.Lane(l, N.Prog.two(g), vs, bs, Qs.At(l, N.Prog.two(g), bs), C.St.bs(u))}
      (la, seen(counts, L.Here.n(h), g, q, l, i, a, vs, bs, Qs.At(l, N.Prog.two(g), bs), C.St.bs(u), l0, Be.knows(h, Me.St{vs, bs}, wk), la, ha))

# Together
# --------

def with(rule: Takes.law(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +l0: {L.Here.l(h) == 0n : Nat}, right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +wi: I.Wide(h), +bd: L.Bounds(h), +wk: I.Works(h, x), +sv: I.Saves(h, x, u), +old: I.Old(h, a, i, C.St.bs(u)), +tl: Bu.Told(L.Here.l(h), L.Here.two(h), C.St.bs(u)), +o: L.Open.stop.far(Some{i}, I.Tn(h), L.Here.l(h), L.Here.w0(h), a, C.St.bs(u)), +vw: S.View.of(C.St.bs(x), 0n, L.Here.two(h), Bg.V0(h, x)),
  f: Sigma<&2, &2, U32, y => Ts.Has(C.St.vs(x), Ma.Fp(), y)>, g: Sigma<&2, &2, U32, y => Ts.Has(C.St.vs(x), Ma.Alt(), y)>, p: Sigma<&2, &2, U32, y => Ts.Has(C.St.vs(x), Ma.Pc(), y)>) -> N.Means(I.Tn(h), a) & Np.Turning(L.Here.two(h), C.St.vs(x), C.St.bs(x)):
  match f g p:
    case Tuple{+fp, +hf} Tuple{+alt, +ha} Tuple{+pc, +hp}:
      Nt.kept(N.Means(I.Tn(h), a), L.Here.two(h), C.St.vs(x), C.St.bs(x), Bg.V0(h, x), fp, alt, pc, vw, hf, ha, hp, rule(h)(x)(u)(a)(i)(fp)(alt)(pc)(l0)(hf)(ha)(hp)(right)(me)(wi)(bd)(wk)(sv)(old)(tl)(o))

def of(rule: Takes.law(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +l0: {L.Here.l(h) == 0n : Nat}, right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +wi: I.Wide(h), +bd: L.Bounds(h), +wk: I.Works(h, x), +sv: I.Saves(h, x, u), +old: I.Old(h, a, i, C.St.bs(u)), +tl: Bu.Told(L.Here.l(h), L.Here.two(h), C.St.bs(u)), +o: L.Open.stop.far(Some{i}, I.Tn(h), L.Here.l(h), L.Here.w0(h), a, C.St.bs(u)), s: Stands(h, x, u)) -> No.Out(h, x, a):
  match s:
    case Tuple{+la, +en}:
      +rm = Nt.room(L.Here.l(h), Bg.Two(h), C.St.vs(x), C.St.bs(x), Bg.V0(h, x), C.St.bs(u), la)
      No.both(h, x, a, en, with(rule, h, x, u, a, i, l0, right, me, wi, bd, wk, sv, old, tl, o, Nt.view(h, x, C.St.bs(u), l0, la), Nt.some(C.St.vs(x), Ma.Fp(), rm, {==}), Nt.some(C.St.vs(x), Ma.Alt(), rm, {==}), Nt.some(C.St.vs(x), Ma.Pc(), rm, {==})))

# LEMMA
def stop(counts: Counts.law(), rule: Takes.law()) -> No.Stop.law():
  +h => +x => +u => +a => +i => +l0 => right => me => +wi => +bd => +wk => +sv => +old => +tl => +o =>
    of(rule, h, x, u, a, i, l0, right, me, wi, bd, wk, sv, old, tl, o, stands(counts, h, x, u, a, i, l0, wi, wk, sv, old, o))
