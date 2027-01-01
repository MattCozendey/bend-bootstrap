# From a turn of the lane to the next call
# ========================================
#
# The lane is j turns behind the call c, at the machine zh. w: the buffers of the walk, t: with the notes, v: what the lane has (Sees of ./lanes_walk_turn.bend). Its turn there is a sure jump at the depth 1. LEMMA behind: the walk has the same turn (./lanes_behind_sees.bend), and comes with it to the next call (./lanes_behind_jump.bend), with Next.law and Meets.law as premises.
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./lanes_turns.bend as Tu
import ./lanes_says.bend as Sy
import ./lanes_track.bend as Tr
import ./lanes_hosted.bend as Ho
import ./lanes_meets.bend as Mt
import ./lanes_road.bend as Rl
import ./lanes_next_turn.bend as Nx
import ./lanes_since_flag.bend as Sf
import ./lanes_over_run.bend as Ov
import ./lanes_sprung.bend as Sp
import ./lanes_enters.bend as En
import ../../../../Shared/proofs/u32.bend as U32p
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/lane_same.bend as La
import ../../Machine/proofs/stores_both.bend as Bo
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/host/other.bend as Ot
import ./lanes_holds.bend as H
import ./lanes_walk_turn.bend as Wt
import ./lanes_pushes.bend as Pu
import ./lanes_next_joined.bend as Jo
import ./lanes_behind_sees.bend as Be
import ./lanes_behind_sure.bend as Bs
import ./lanes_behind_jump.bend as Ju

def Mu() -> Data:
  Maybe<&2, U32>

# No fork
# -------

def fork.code(+ws: Be.Vs(), +v: Mm.Buffers, +u: Mm.Buffers, +pc: U32, +k: U32, +r: {Me.Read(v, 3, pc) == Some{k} : Mu()}, +s: Sp.Springs(U32.and(k, 255)), h: Sp.Headed(v, pc, ws)) -> {N.Turn.half(ws, u) == Nil{} : N.Halfs()}:
  match h:
    case Tuple{+k2, Tuple{+r2, +c}}:
      +s2 = {Sp.same.word(v, pc, k, k2, r, r2, s) : Sp.Springs(U32.and(k2, 255))}
      Pu.half.no(ws, u, (%Equal.sym(Mu(), Me.At(U32, ws, Ma.Code(), 0), Some{U32.and(k2, 255)}, c) : {Ot.Not(_) == True{} : Bool};
        (%Equal.sym(Bool, U32.is_eq(U32.and(k2, 255), 49), False{}, Sp.far(U32.is_eq(U32.and(k2, 255), 49), U32.and(k2, 255), 49, s2, {==}, {==}, {==})) : {Bool.not(_) == True{} : Bool}; {==})))

# LEMMA. A sure jump pushes no fork
def forks(+two: Nat, d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), h: Sp.Sprung(d, v), t: Tr.Step(Tr.Act.turn{}, two, d, v, d2, u, gs)) -> {gs == Nil{} : N.Halfs()}:
  match d h t:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+k, Tuple{+r, +s}} Tuple{+vs, Tuple{+ws, Tuple{Tuple{+f, Tuple{Tuple{+hp, _}, _}}, Tuple{Tuple{_, +run}, Tuple{_, +e}}}}}:
      Equal.trans(N.Halfs(), gs, N.Turn.half(ws, u), Nil{}, e, fork.code(ws, v, u, pc, k, r, s, Sp.turned(vs, v, pc, ws, u, Ov.fits.full(vs, f), hp, run)))

# The machine and the status behind it
# ------------------------------------

def first(z: S.Cpu, +ws: Be.Vs(), c: S.Vars.cpu(ws, z), +h: S.Vars.has(ws, Ma.Sp(), 1)) -> Ju.First(z):
  match z c:
    case S.Cpu{_, _, _, +sp, _} Tuple{_, Tuple{_, Tuple{_, Tuple{+e, _}}}}:
      %Equal.sym(U32, sp, 1, K.some.inj(U32, sp, 1, Equal.trans(Mu(), Some{sp}, Me.At(U32, ws, Ma.Sp(), 0), Some{1}, Equal.sym(Mu(), Me.At(U32, ws, Ma.Sp(), 0), Some{sp}, e), h))) : {U32.is_eq(_, 1) == True{} : Bool}
      {==}

def Go() -> U32:
  6

# a status that is not 6
def Steady(+v: Mm.Buffers) -> Data:
  Hp.Ex(U32, k => Gc.And({Me.Read(v, 0, 0) == Some{k} : Mu()}, {U32.is_eq(Go(), k) == False{} : Bool}))

def reads(+u: Mm.Buffers, +v: Mm.Buffers, +i: U32, e: Sc.Buffer.same(u, v, 0)) -> {Me.Read(u, 0, i) == Me.Read(v, 0, i) : Mu()}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), b => W.Read.at(b, i), Mm.Buffers.at(u, 0), Mm.Buffers.at(v, 0), e)

def buffer.first(+u: Mm.Buffers, +t: Mm.Buffers, h: Jo.Silent(u, t)) -> Sc.Buffer.same(u, t, 0):
  ((e, _), _) = h
  e

# t and v have the status 0 before the turn. So they have one status after it, and so has the walk
def status.at(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +vs: Be.Vs(), +u1: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +cw: S.Control.is(w, 0, 0), +cv: S.Control.is(v, 0, 0), +k1: N.Notes.kept(ys, n, s, w, t), +d: Wt.Same(t, v, Be.Touched(vs, w), t2, v2), h: Wt.Sees(l, y, ks, ys, n, s, two, False{}, u1, t2, v2)) ->
  Gc.And({Me.Read(u1, 0, 0) == Me.Read(v2, 0, 0) : Mu()}, {Me.Read(v2, 0, 0) == Me.Read(t2, 0, 0) : Mu()}):
  match h:
    case Tuple{_, Tuple{+k2, _}}:
      +a = {reads(w, t, 0, buffer.first(w, t, Jo.silent(w, t, ys, n, s, k1))) : {Me.Read(w, 0, 0) == Me.Read(t, 0, 0) : Mu()}}
      +b = {reads(u1, t2, 0, buffer.first(u1, t2, Jo.silent(u1, t2, ys, n, s, k2))) : {Me.Read(u1, 0, 0) == Me.Read(t2, 0, 0) : Mu()}}
      +e = {Equal.trans(Mu(), Me.Read(t, 0, 0), Some{0}, Me.Read(v, 0, 0), Equal.trans(Mu(), Me.Read(t, 0, 0), Me.Read(w, 0, 0), Some{0}, Equal.sym(Mu(), Me.Read(w, 0, 0), Me.Read(t, 0, 0), a), cw), Equal.sym(Mu(), Me.Read(v, 0, 0), Some{0}, cv)) : Bo.Is(t, v, 0, 0)}
      +f = {Bo.word(t, v, Be.Touched(vs, w), t2, v2, 0, 0, d, e) : Bo.Is(t2, v2, 0, 0)}
      (Equal.trans(Mu(), Me.Read(u1, 0, 0), Me.Read(t2, 0, 0), Me.Read(v2, 0, 0), b, f), Equal.sym(Mu(), Me.Read(t2, 0, 0), Me.Read(v2, 0, 0), f))

# What is behind the turn
# -----------------------

# z1, u1: where the walk is; t2: with the notes
def Behind(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +ws: Be.Vs(), +v2: Mm.Buffers) -> Data:
  Hp.Ex(S.Cpu, z1 => Hp.Ex(Mm.Buffers, u1 => Gc.And(Ju.Jumped(n9, last, g, x, l, c, cs, zh, w, hh, z1, u1), Gc.And(S.Vars.cpu(ws, z1),
    Hp.Ex(Be.Vs(), vs => Hp.Ex(Mm.Buffers, t2 => Gc.And(Gc.And(Wt.Sees(l, y, ks, ys, n, s, two, False{}, u1, t2, v2), {Me.Read(v2, 0, 0) == Me.Read(t2, 0, 0) : Mu()}), Wt.Same(t, v, Be.Touched(vs, w), t2, v2))))))))

def steady(+u: Mm.Buffers, +v: Mm.Buffers, +e: {Me.Read(u, 0, 0) == Me.Read(v, 0, 0) : Mu()}, h: Steady(v)) -> Steady(u):
  match h:
    case Tuple{+k, Tuple{+r, +n}}:
      (k, (Equal.trans(Mu(), Me.Read(u, 0, 0), Me.Read(v, 0, 0), Some{k}, e, r), n))

def behind.seen(+n9: Nat, ml: Mt.Meets.law(), +j: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v0: Mm.Buffers, +cs: S.Cells, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +t: Mm.Buffers, +v: Mm.Buffers, +ws: Be.Vs(), +v2: Mm.Buffers, +m: Nat, +d: Mt.Pose, +p: Bl.Where, +more: Bool, +z1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs(),
  +h: Mt.Here(g, x, l, c, z, v0, cs), +sn: N.Since(j, l, g, z, v0, zh, w, last, hh), +jp: Tr.Jumps(True{}, N.Prog.two(g), zh, w), +sp: S.Vars.has(ws, Ma.Sp(), 1), +st: Steady(v2), +cw: S.Control.is(w, 0, 0), +cv: S.Control.is(v, 0, 0), +kp: N.Notes.kept(ys, n, s, w, t), +tn: Ju.Turns(n9, last, g, x, l, c, cs, zh, w, m, d, p, more, z1, u1, gs), +ps: Tr.Step(Tr.Act.turn{}, N.Prog.two(g), zh, w, z1, u1, gs),
  q: Be.Seen(l, y, ks, ys, n, s, N.Prog.two(g), zh, w, t, v, z1, u1, ws, v2)) -> Behind(n9, last, g, x, l, c, cs, zh, w, hh, y, ks, ys, n, s, N.Prog.two(g), t, v, ws, v2):
  match q:
    case Tuple{+cp, Tuple{+vs, Tuple{+t2, Tuple{+se, +sm}}}}:
      +two = N.Prog.two(g)
      +ss = {status.at(l, y, ks, ys, n, s, two, w, t, v, vs, u1, t2, v2, cw, cv, kp, sm, se) : Gc.And({Me.Read(u1, 0, 0) == Me.Read(v2, 0, 0) : Mu()}, {Me.Read(v2, 0, 0) == Me.Read(t2, 0, 0) : Mu()})}
      +e1 = {K.p2.fst({Me.Read(u1, 0, 0) == Me.Read(v2, 0, 0) : Mu()}, {Me.Read(v2, 0, 0) == Me.Read(t2, 0, 0) : Mu()}, ss) : {Me.Read(u1, 0, 0) == Me.Read(v2, 0, 0) : Mu()}}
      +e2 = {K.p2.snd({Me.Read(u1, 0, 0) == Me.Read(v2, 0, 0) : Mu()}, {Me.Read(v2, 0, 0) == Me.Read(t2, 0, 0) : Mu()}, ss) : {Me.Read(v2, 0, 0) == Me.Read(t2, 0, 0) : Mu()}}
      +no = {forks(two, zh, w, z1, u1, gs, Sp.sprung(two, zh, w, jp), ps) : {gs == Nil{} : N.Halfs()}}
      (z1, (u1, (Ju.finish(n9, ml, j, last, g, x, l, c, z, v0, cs, zh, w, hh, m, d, p, more, z1, u1, h, sn, ((%no : Tr.Step(Tr.Act.turn{}, two, zh, w, z1, u1, _); ps), (jp, (first(z1, ws, cp, sp), steady(u1, v2, e1, st)))), jp, (%no : Ju.Turns(n9, last, g, x, l, c, cs, zh, w, m, d, p, more, z1, u1, _); tn)),
        (cp, (vs, (t2, ((se, e2), sm)))))))

# the premise on the touches, at each place that the call has
def Owned(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +w: Mm.Buffers, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space) -> Type:
  @+p: Bl.Where -> Bl.Where.is(l, N.Prog.layout(g), cs, Nx.Pose.space(c), p) -> Be.Own(Kr.Rule(n9, x, p), l, y, ks, ys, n, s, N.Prog.two(g), last, zh, w)

def behind.said(+n9: Nat, ml: Mt.Meets.law(), +j: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v0: Mm.Buffers, +cs: S.Cells, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +t: Mm.Buffers, +v: Mm.Buffers, +ws: Be.Vs(), +v2: Mm.Buffers, +m: Nat, +d: Mt.Pose, +p: Bl.Where, +more: Bool, +z1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs(),
  +h: Mt.Here(g, x, l, c, z, v0, cs), +sn: N.Since(j, l, g, z, v0, zh, w, last, hh), +sp: S.Vars.has(ws, Ma.Sp(), 1), +st: Steady(v2), +cw: S.Control.is(w, 0, 0), +cv: S.Control.is(v, 0, 0), +kp: N.Notes.kept(ys, n, s, w, t), +tn: Ju.Turns(n9, last, g, x, l, c, cs, zh, w, m, d, p, more, z1, u1, gs), +ps: Tr.Step(Tr.Act.turn{}, N.Prog.two(g), zh, w, z1, u1, gs),
  q: Gc.And(Be.Seen(l, y, ks, ys, n, s, N.Prog.two(g), zh, w, t, v, z1, u1, ws, v2), Tr.Jumps(True{}, N.Prog.two(g), zh, w))) -> Behind(n9, last, g, x, l, c, cs, zh, w, hh, y, ks, ys, n, s, N.Prog.two(g), t, v, ws, v2):
  (+a, +jp) = q
  behind.seen(n9, ml, j, last, g, x, l, c, z, v0, cs, zh, w, hh, y, ks, ys, n, s, t, v, ws, v2, m, d, p, more, z1, u1, gs, h, sn, jp, sp, st, cw, cv, kp, tn, ps, a)

def behind.turn(+n9: Nat, ml: Mt.Meets.law(), +j: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v0: Mm.Buffers, +cs: S.Cells, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +t: Mm.Buffers, +v: Mm.Buffers, +vm: Be.Vs(), +ws: Be.Vs(), +v2: Mm.Buffers,
  +h: Mt.Here(g, x, l, c, z, v0, cs), +sn: N.Since(j, l, g, z, v0, zh, w, last, hh), +lp: Bs.Leaps(ws, v2), +sp: S.Vars.has(ws, Ma.Sp(), 1), +st: Steady(v2), +cw: S.Control.is(w, 0, 0), +cv: S.Control.is(v, 0, 0), +se: Wt.Sees(l, y, ks, ys, n, s, N.Prog.two(g), last, w, t, v), +kp: N.Notes.kept(ys, n, s, w, t), +z0: {W.Size(v, 0) == W.Size(w, 0) : Mu()}, +fm: Tr.From(N.Prog.two(g), vm, zh), +run: {Me.Code.run(Ma.Turn(), 0, 0, 0, vm, v) == Some{Me.St{ws, v2}} : Maybe<&2, Me.St>},
  ow: Owned(n9, last, g, x, l, c, cs, zh, w, y, ks, ys, n, s), q: Ju.Turn(n9, last, g, x, l, c, cs, zh, w)) -> Behind(n9, last, g, x, l, c, cs, zh, w, hh, y, ks, ys, n, s, N.Prog.two(g), t, v, ws, v2):
  match q:
    case Tuple{+m, Tuple{+d, Tuple{+p, Tuple{+more, Tuple{+z1, Tuple{+u1, Tuple{+gs, Tuple{Tuple{+b, +wh}, Tuple{+ps, Tuple{+sa, +ah}}}}}}}}}}:
      behind.said(n9, ml, j, last, g, x, l, c, z, v0, cs, zh, w, hh, y, ks, ys, n, s, t, v, ws, v2, m, d, p, more, z1, u1, gs, h, sn, sp, st, cw, cv, kp, ((b, wh), (ps, (sa, ah))), ps,
        Bs.sure(l, y, ks, ys, n, s, N.Prog.two(g), last, more, Kr.Rule(n9, x, p), zh, w, t, v, z1, u1, gs, vm, ws, v2, z0, se, ow(p)(wh), fm, run, lp, ps, sa))

def behind.or(+n9: Nat, ml: Mt.Meets.law(), +j: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v0: Mm.Buffers, +cs: S.Cells, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +t: Mm.Buffers, +v: Mm.Buffers, +vm: Be.Vs(), +ws: Be.Vs(), +v2: Mm.Buffers,
  +h: Mt.Here(g, x, l, c, z, v0, cs), +sn: N.Since(j, l, g, z, v0, zh, w, last, hh), +lp: Bs.Leaps(ws, v2), +sp: S.Vars.has(ws, Ma.Sp(), 1), +st: Steady(v2), +cw: S.Control.is(w, 0, 0), +cv: S.Control.is(v, 0, 0), +se: Wt.Sees(l, y, ks, ys, n, s, N.Prog.two(g), last, w, t, v), +kp: N.Notes.kept(ys, n, s, w, t), +z0: {W.Size(v, 0) == W.Size(w, 0) : Mu()}, +fm: Tr.From(N.Prog.two(g), vm, zh), +run: {Me.Code.run(Ma.Turn(), 0, 0, 0, vm, v) == Some{Me.St{ws, v2}} : Maybe<&2, Me.St>},
  ow: Owned(n9, last, g, x, l, c, cs, zh, w, y, ks, ys, n, s), q: Gc.Alt(Ju.Wrong(x, c), Ju.Turn(n9, last, g, x, l, c, cs, zh, w))) -> Gc.Alt(Ju.Wrong(x, c), Behind(n9, last, g, x, l, c, cs, zh, w, hh, y, ks, ys, n, s, N.Prog.two(g), t, v, ws, v2)):
  match q:
    case Inl{+a}:
      Inl{a}
    case Inr{+q}:
      Inr{behind.turn(n9, ml, j, last, g, x, l, c, z, v0, cs, zh, w, hh, y, ks, ys, n, s, t, v, vm, ws, v2, h, sn, lp, sp, st, cw, cv, se, kp, z0, fm, run, ow, q)}

# LEMMA
def behind(+n9: Nat, nl: Nx.Next.law(), ml: Mt.Meets.law(), +j: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v0: Mm.Buffers, +cs: S.Cells, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +t: Mm.Buffers, +v: Mm.Buffers, +vm: Be.Vs(), +ws: Be.Vs(), +v2: Mm.Buffers,
  +h: Mt.Here(g, x, l, c, z, v0, cs), +sn: N.Since(j, l, g, z, v0, zh, w, last, hh), +lp: Bs.Leaps(ws, v2), +sp: S.Vars.has(ws, Ma.Sp(), 1), +st: Steady(v2), +cw: S.Control.is(w, 0, 0), +cv: S.Control.is(v, 0, 0), +se: Wt.Sees(l, y, ks, ys, n, s, N.Prog.two(g), last, w, t, v), +kp: N.Notes.kept(ys, n, s, w, t), +z0: {W.Size(v, 0) == W.Size(w, 0) : Mu()}, +fm: Tr.From(N.Prog.two(g), vm, zh), +run: {Me.Code.run(Ma.Turn(), 0, 0, 0, vm, v) == Some{Me.St{ws, v2}} : Maybe<&2, Me.St>},
  ow: Owned(n9, last, g, x, l, c, cs, zh, w, y, ks, ys, n, s)) -> Gc.Alt(Ju.Wrong(x, c), Behind(n9, last, g, x, l, c, cs, zh, w, hh, y, ks, ys, n, s, N.Prog.two(g), t, v, ws, v2)):
  behind.or(n9, ml, j, last, g, x, l, c, z, v0, cs, zh, w, hh, y, ks, ys, n, s, t, v, vm, ws, v2, h, sn, lp, sp, st, cw, cv, se, kp, z0, fm, run, ow, Ju.begin(n9, nl, j, last, g, x, l, c, z, v0, cs, zh, w, hh, h, sn, cw, Bs.sprung(l, y, ks, ys, n, s, N.Prog.two(g), last, zh, w, t, v, vm, ws, v2, se, fm, run, lp)))
