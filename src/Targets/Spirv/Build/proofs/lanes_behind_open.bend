# The next call behind a sure jump, in a program that is right
# ============================================================
#
# The lane stands at its call c (Stands of ./lanes_behind_here.bend), and its turn is a sure jump. LEMMA met: `behind` of ./lanes_behind_lane.bend without its other case. The program does nothing wrong there (./lanes_next_near.bend), since the last entry is below the call (Low);
# and the touches of the turn are the lane's own (./lanes_jump_rest.bend).
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/writes.bend as W
import ./lanes_aims.bend as Ai
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_live.bend as V
import ./lanes_meets.bend as Mt
import ./lanes_next_turn.bend as Nx
import ./lanes_next_means.bend as Me2
import ./lanes_next_near.bend as Ne
import ./lanes_jump_tasks.bend as J
import ./lanes_solo_next.bend as So
import ./lanes_sprung.bend as Sp
import ./lanes_track.bend as Tr
import ./lanes_host_starts.bend as Hs
import ./lanes_here_state.bend as He
import ./lanes_here_thin.bend as Ht
import ./lanes_stands_watch.bend as Wtr
import ./lanes_stands_now.bend as No
import ./lanes_walk_turn.bend as Wt
import ./lanes_behind_here.bend as Be
import ./lanes_behind_sees.bend as Bs
import ./lanes_behind_lane.bend as Bn
import ./lanes_behind_sure.bend as Su
import ./lanes_jump_rest.bend as Jr
import ./lanes_behind_jump.bend as Ju
import ./lanes_kept_rule.bend as Kr

def Spots() -> Data:
  List<&2, Gc.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

def Es() -> Data:
  List<&2, S.Entry>

def Mu() -> Data:
  Maybe<&2, U32>

def Pose(+own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ns: List<&2, S.Noted>, +k: Nt.Wd, +m: Words(), +s: S.Space) -> Mt.Pose:
  Mt.Pose{c, k, m, s, Wtr.Trees(No.Kinds(own, c, es, ns))}

# the turn of the lane: the walk is at zh and w, j turns behind the call, and is w with the notes ms in t. The lane sees v, and has the variables vm; behind the turn it has ws and v2
def Turn(+j: Nat, +last: Bool, +g: N.Prog, +l: Nat, +n: Nat, +s: S.Space, +ks: Spots(), +ms: N.Halfs(), +z: S.Cpu, +v0: Mm.Buffers, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +t: Mm.Buffers, +v: Mm.Buffers, +vm: Bs.Vs(), +ws: Bs.Vs(), +v2: Mm.Buffers) -> Data:
  Gc.And(Gc.And(N.Since(j, l, g, z, v0, zh, w, last, hh), Gc.And(Su.Leaps(ws, v2), Gc.And(S.Vars.has(ws, Ma.Sp(), 1), Gc.And(Bn.Steady(v2), Gc.And(S.Control.is(w, 0, 0), S.Control.is(v, 0, 0)))))),
    Gc.And(Gc.And(Wt.Sees(l, N.Prog.layout(g), ks, ms, n, s, N.Prog.two(g), last, w, t, v), N.Notes.kept(ms, n, s, w, t)), Gc.And({W.Size(v, 0) == W.Size(w, 0) : Mu()}, Gc.And(Tr.From(N.Prog.two(g), vm, zh), {Me.Code.run(Ma.Turn(), 0, 0, 0, vm, v) == Some{Me.St{ws, v2}} : Maybe<&2, Me.St>}))))

# the machine z1 and the buffers u1 of the walk are at the next call; t2: with the notes. p: where the call is, and what the turn was there
def Came(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +a: Mt.Pose, +n: Nat, +s: S.Space, +m: Words(), +ks: Spots(), +ms: N.Halfs(), +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +t: Mm.Buffers, +v: Mm.Buffers, +ws: Bs.Vs(), +v2: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Hp.Ex(Nat, k => Hp.Ex(Mt.Pose, e => Mt.Next(1n+k, g, x, l, a, Ht.Thin(l, m, ks, s), e, z1, u1, hh))), Hp.Ex(Bl.Where, p => Gc.And(Bl.Where.is(l, N.Prog.layout(g), Ht.Thin(l, m, ks, s), s, p), Gc.And(Ju.Said(Kr.Rule(n9, x, p), last, g, zh, w, z1, u1), Ai.Aims(Ai.Top(g), zh, w))))),
    Gc.And(S.Vars.cpu(ws, z1), Hp.Ex(Bs.Vs(), vs => Hp.Ex(Mm.Buffers, t2 => Gc.And(Gc.And(Wt.Sees(l, N.Prog.layout(g), ks, ms, n, s, N.Prog.two(g), False{}, u1, t2, v2), {Me.Read(v2, 0, 0) == Me.Read(t2, 0, 0) : Mu()}), Wt.Same(t, v, Bs.Touched(vs, w), t2, v2))))))

# z, v0: the lane at the call
def Behind(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +pg: Nat, +l: Nat, +a: Mt.Pose, +z: S.Cpu, +v0: Mm.Buffers, +n: Nat, +s: S.Space, +m: Words(), +ks: Spots(), +ms: N.Halfs(), +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +t: Mm.Buffers, +v: Mm.Buffers, +ws: Bs.Vs(), +v2: Mm.Buffers) -> Data:
  Gc.And(Mt.Here(g, He.With(x, pg), l, a, z, v0, Ht.Thin(l, m, ks, s)), Hp.Ex(S.Cpu, z1 => Hp.Ex(Mm.Buffers, u1 => Came(n9, last, g, He.With(x, pg), l, a, n, s, m, ks, ms, zh, w, hh, t, v, ws, v2, z1, u1))))

# what the program is, given back
def Means(+x: Ss.Fix, +sp: Fl.Step, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Es()) -> Type:
  V.Right(Ss.Fix.bs(x), sp) & J.Means(Ss.Fix.bs(x), sp, Me2.All(xs, ys, ss, ck, own, l, c, es))

def same.bs(x: Ss.Fix, +pg: Nat) -> {Ss.Fix.bs(He.With(x, pg)) == Ss.Fix.bs(x) : S.Blocks()}:
  match x:
    case Ss.Fix{_, _, _, _, _}:
      {==}

def wrong(-G: Type, +x: Ss.Fix, +pg: Nat, +sp: Fl.Step, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Es(), +ns: List<&2, S.Noted>, +k: Nt.Wd, +m: Words(), +s: S.Space, +lo: Me2.Low(own, es, Bl.Call.below(c)), h: Mt.Near(He.With(x, pg), Pose(own, c, es, ns, k, m, s)), q: Means(x, sp, xs, ys, ss, ck, own, l, c, es)) -> G:
  match x:
    case Ss.Fix{+y, +lq, +mx, +st, +ps}:
      (r, me) = q
      Empty.absurd(G, Ne.none(He.With(Ss.Fix{y, lq, mx, st, ps}, pg), sp, xs, ys, ss, ck, own, l, Pose(own, c, es, ns, k, m, s), es, So.there(He.With(Ss.Fix{y, lq, mx, st, ps}, pg)), lo, h, r, me))

def done.on(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +pg: Nat, +l: Nat, +n: Nat, +s: S.Space, +m: Words(), +ks: Spots(), +ms: N.Halfs(), +z: S.Cpu, +v0: Mm.Buffers, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +t: Mm.Buffers, +v: Mm.Buffers, +ws: Bs.Vs(), +v2: Mm.Buffers, +sp: Fl.Step, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ns: List<&2, S.Noted>, +k: Nt.Wd,
  +lo: Me2.Low(own, es, Bl.Call.below(c)), q: Means(x, sp, xs, ys, ss, ck, own, l, c, es), +he: Mt.Here(g, He.With(x, pg), l, Pose(own, c, es, ns, k, m, s), z, v0, Ht.Thin(l, m, ks, s)), h: Bn.Behind(n9, last, g, He.With(x, pg), l, Pose(own, c, es, ns, k, m, s), Ht.Thin(l, m, ks, s), zh, w, hh, N.Prog.layout(g), ks, ms, n, s, N.Prog.two(g), t, v, ws, v2)) ->
  Hp.Ex(Nat, p => Behind(n9, last, g, x, p, l, Pose(own, c, es, ns, k, m, s), z, v0, n, s, m, ks, ms, zh, w, hh, t, v, ws, v2)) & Means(x, sp, xs, ys, ss, ck, own, l, c, es):
  match h:
    case Tuple{_, Tuple{_, Tuple{Inl{+a}, _}}}:
      wrong(Hp.Ex(Nat, p => Behind(n9, last, g, x, p, l, Pose(own, c, es, ns, k, m, s), z, v0, n, s, m, ks, ms, zh, w, hh, t, v, ws, v2)) & Means(x, sp, xs, ys, ss, ck, own, l, c, es), x, pg, sp, xs, ys, ss, ck, own, l, c, es, ns, k, m, s, lo, a, q)
    case Tuple{+z1, Tuple{+u1, Tuple{Inr{+b}, +r}}}:
      ((pg, (he, (z1, (u1, (b, r))))), q)

def done(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +pg: Nat, +l: Nat, +n: Nat, +s: S.Space, +m: Words(), +ks: Spots(), +ms: N.Halfs(), +z: S.Cpu, +v0: Mm.Buffers, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +t: Mm.Buffers, +v: Mm.Buffers, +ws: Bs.Vs(), +v2: Mm.Buffers, +sp: Fl.Step, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ns: List<&2, S.Noted>, +k: Nt.Wd,
  +lo: Me2.Low(own, es, Bl.Call.below(c)), q: Means(x, sp, xs, ys, ss, ck, own, l, c, es), +he: Mt.Here(g, He.With(x, pg), l, Pose(own, c, es, ns, k, m, s), z, v0, Ht.Thin(l, m, ks, s)), h: Gc.Alt(Mt.Near(He.With(x, pg), Pose(own, c, es, ns, k, m, s)), Bn.Behind(n9, last, g, He.With(x, pg), l, Pose(own, c, es, ns, k, m, s), Ht.Thin(l, m, ks, s), zh, w, hh, N.Prog.layout(g), ks, ms, n, s, N.Prog.two(g), t, v, ws, v2))) ->
  Hp.Ex(Nat, p => Behind(n9, last, g, x, p, l, Pose(own, c, es, ns, k, m, s), z, v0, n, s, m, ks, ms, zh, w, hh, t, v, ws, v2)) & Means(x, sp, xs, ys, ss, ck, own, l, c, es):
  match h:
    case Inl{+a}:
      wrong(Hp.Ex(Nat, p => Behind(n9, last, g, x, p, l, Pose(own, c, es, ns, k, m, s), z, v0, n, s, m, ks, ms, zh, w, hh, t, v, ws, v2)) & Means(x, sp, xs, ys, ss, ck, own, l, c, es), x, pg, sp, xs, ys, ss, ck, own, l, c, es, ns, k, m, s, lo, a, q)
    case Inr{+b}:
      done.on(n9, last, g, x, pg, l, n, s, m, ks, ms, z, v0, zh, w, hh, t, v, ws, v2, sp, xs, ys, ss, ck, own, c, es, ns, k, lo, q, he, b)

def turned(+n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl: Nx.Next.law(), ml: Mt.Meets.law(), +j: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +a: Mt.Pose, +n: Nat, +m: Words(), +ks: Spots(), +ms: N.Halfs(), +z: S.Cpu, +v0: Mm.Buffers, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +t: Mm.Buffers, +v: Mm.Buffers, +vm: Bs.Vs(), +ws: Bs.Vs(), +v2: Mm.Buffers,
  +h: Mt.Here(g, x, l, a, z, v0, Ht.Thin(l, m, ks, Nx.Pose.space(a))), fr: Jr.Frees.law(n9, last, g, x, l, a, Ht.Thin(l, m, ks, Nx.Pose.space(a)), zh, w, ms, n, Nx.Pose.space(a)), tn: Turn(j, last, g, l, n, Nx.Pose.space(a), ks, ms, z, v0, zh, w, hh, t, v, vm, ws, v2)) ->
  Gc.Alt(Mt.Near(x, a), Bn.Behind(n9, last, g, x, l, a, Ht.Thin(l, m, ks, Nx.Pose.space(a)), zh, w, hh, N.Prog.layout(g), ks, ms, n, Nx.Pose.space(a), N.Prog.two(g), t, v, ws, v2)):
  match tn:
    case Tuple{Tuple{+sn, Tuple{+lp, Tuple{+sp, Tuple{+st, Tuple{+cw, +cv}}}}}, Tuple{Tuple{+se, +kp}, Tuple{+z0, Tuple{+fm, +run}}}}:
      Bn.behind(n9, nl, ml, j, last, g, x, l, a, z, v0, Ht.Thin(l, m, ks, Nx.Pose.space(a)), zh, w, hh, N.Prog.layout(g), ks, ms, n, Nx.Pose.space(a), t, v, vm, ws, v2, h, sn, lp, sp, st, cw, cv, se, kp, z0, fm, run,
        Jr.owned(n9, last, g, x, l, a, z, v0, m, ks, zh, w, ms, n, big, Su.sprung(l, N.Prog.layout(g), ks, ms, n, Nx.Pose.space(a), N.Prog.two(g), last, zh, w, t, v, vm, ws, v2, se, fm, run, lp), h, fr))

def at(+n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl: Nx.Next.law(), ml: Mt.Meets.law(), +j: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +pg: Nat, +l: Nat, +n: Nat, +s: S.Space, +m: Words(), +ks: Spots(), +ms: N.Halfs(), +z: S.Cpu, +v0: Mm.Buffers, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +t: Mm.Buffers, +v: Mm.Buffers, +vm: Bs.Vs(), +ws: Bs.Vs(), +v2: Mm.Buffers,
  +sp: Fl.Step, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ns: List<&2, S.Noted>, +k: Nt.Wd, +lo: Me2.Low(own, es, Bl.Call.below(c)), q: Means(x, sp, xs, ys, ss, ck, own, l, c, es),
  fr: Jr.Frees.law(n9, last, g, He.With(x, pg), l, Pose(own, c, es, ns, k, m, s), Ht.Thin(l, m, ks, s), zh, w, ms, n, s), tn: Turn(j, last, g, l, n, s, ks, ms, z, v0, zh, w, hh, t, v, vm, ws, v2),
  h: He.At(g, He.With(x, pg), l, c, k, m, s, Wtr.Trees(No.Kinds(own, c, es, ns)), z, v0, Ht.Thin(l, m, ks, s))) ->
  Hp.Ex(Nat, p => Behind(n9, last, g, x, p, l, Pose(own, c, es, ns, k, m, s), z, v0, n, s, m, ks, ms, zh, w, hh, t, v, ws, v2)) & Means(x, sp, xs, ys, ss, ck, own, l, c, es):
  match h:
    case Inl{+a}:
      wrong(Hp.Ex(Nat, p => Behind(n9, last, g, x, p, l, Pose(own, c, es, ns, k, m, s), z, v0, n, s, m, ks, ms, zh, w, hh, t, v, ws, v2)) & Means(x, sp, xs, ys, ss, ck, own, l, c, es), x, pg, sp, xs, ys, ss, ck, own, l, c, es, ns, k, m, s, lo, a, q)
    case Inr{+b}:
      done(n9, last, g, x, pg, l, n, s, m, ks, ms, z, v0, zh, w, hh, t, v, ws, v2, sp, xs, ys, ss, ck, own, c, es, ns, k, lo, q, b, turned(n9, big, nl, ml, j, last, g, He.With(x, pg), l, Pose(own, c, es, ns, k, m, s), n, m, ks, ms, z, v0, zh, w, hh, t, v, vm, ws, v2, b, fr, tn))

# LEMMA
def met(+n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl: Nx.Next.law(), ml: Mt.Meets.law(), +j: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +cs: S.Cells, +l: Nat, +n: Nat, +s: S.Space, +m: Words(), +ks: Spots(), +ms: N.Halfs(), +out: Mm.Buffers, +z: S.Cpu, +v0: Mm.Buffers, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +t: Mm.Buffers, +v: Mm.Buffers, +vm: Bs.Vs(), +ws: Bs.Vs(), +v2: Mm.Buffers,
  +sp: Fl.Step, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ns: List<&2, S.Noted>, +k: Nt.Wd, +lo: Me2.Low(own, es, Bl.Call.below(c)), q: Means(x, sp, xs, ys, ss, ck, own, l, c, es),
  fr: @+pg: Nat -> Jr.Frees.law(n9, last, g, He.With(x, pg), l, Pose(own, c, es, ns, k, m, s), Ht.Thin(l, m, ks, s), zh, w, ms, n, s), tn: Turn(j, last, g, l, n, s, ks, ms, z, v0, zh, w, hh, t, v, vm, ws, v2),
  h: Be.Stands(g, x, cs, l, s, c, k, z, v0, ks, own, es, ns, ms, out, m)) ->
  Hp.Ex(Nat, p => Behind(n9, last, g, x, p, l, Pose(own, c, es, ns, k, m, s), z, v0, n, s, m, ks, ms, zh, w, hh, t, v, ws, v2)) & Means(x, sp, xs, ys, ss, ck, own, l, c, es):
  match h:
    case Tuple{_, Tuple{+pg, +a}}:
      at(n9, big, nl, ml, j, last, g, x, pg, l, n, s, m, ks, ms, z, v0, zh, w, hh, t, v, vm, ws, v2, sp, xs, ys, ss, ck, own, c, es, ns, k, lo, q, fr(pg), tn, a)
