import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_live.bend as V
import ./lanes_meets.bend as Mt
import ./lanes_next_turn.bend as Nx
import ./lanes_next_means.bend as Me2
import ./lanes_jump_tasks.bend as J
import ./lanes_solo_next.bend as So
import ./lanes_host_starts.bend as Hs
import ./lanes_here_state.bend as He
import ./lanes_here_thin.bend as Ht
import ./lanes_stands_watch.bend as Wtr
import ./lanes_stands_now.bend as No
import ./lanes_behind_here.bend as Be
import ./lanes_behind_sees.bend as Bs
import ./lanes_behind_lane.bend as Bn
import ./lanes_jump_rest.bend as Jr
import ./lanes_behind_open.bend as Bo
import ../../../../Compiler/Native/calls.bend as Nc
import ./lanes_leaves_near.bend as Nr

# The next call behind the jump into the frame of the last offer
# ==============================================================
#
# As ./lanes_behind_open.bend, for a lane that enters the frame of its last offer, which another lane has (Entering). There the last entry is not below the call, and the program does nothing wrong by ./lanes_leaves_near.bend.

# the call c gives x to the frame of the last entry, and the entries before it are below this frame
def Entering(+own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>) -> Data:
  Hp.Ex(List<&2, S.Entry>, as => Hp.Ex(Nat, id => Hp.Ex(Nt.Fn, g => Hp.Ex(Fl.Val, vs => Hp.Ex(Nc.Beside, b => Hp.Ex(Fl.Val, x => Hp.Ex(S.Frames(), fs =>
    Gc.And({es == Nr.Snoc(as, Nr.Last(id, g, vs, b, fs)) : List<&2, S.Entry>}, Gc.And({c == Nr.Enter(g, vs, x, fs) : Ss.Call}, Gc.Le(N.Entries.deep(as, S.Own.depth(own)), List.length(&2, Fl.Frame, fs)))))))))))

def near(+x0: Ss.Fix, +sp: Fl.Step, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +k: Nt.Wd, +m: List<&2, Nt.Wd>, +s: S.Space, +rt: J.Rt.there(Ss.Fix.bs(x0)), lo: Entering(own, c, es),
  h: Mt.Near(x0, Bo.Pose(own, c, es, ns, k, m, s)), r: V.Right(Ss.Fix.bs(x0), sp), me: J.Means(Ss.Fix.bs(x0), sp, Me2.All(xs, ys, ss, ck, own, l, c, es))) -> Empty:
  (+as, (+id, (+g, (+vs, (+b, (+x, (+fs, (+e1, (+e2, +dp))))))))) = lo
  Nr.none(x0, sp, xs, ys, ss, ck, own, l, as, id, g, vs, b, x, fs, Bo.Pose(own, c, es, ns, k, m, s), e2, rt, dp, h, r, (%e1 : J.Means(Ss.Fix.bs(x0), sp, Me2.All(xs, ys, ss, ck, own, l, c, _)); me))

def wrong(-G: Type, +x: Ss.Fix, +pg: Nat, +sp: Fl.Step, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Bo.Es(), +ns: List<&2, S.Noted>, +k: Nt.Wd, +m: Bo.Words(), +s: S.Space, +lo: Entering(own, c, es), h: Mt.Near(He.With(x, pg), Bo.Pose(own, c, es, ns, k, m, s)), q: Bo.Means(x, sp, xs, ys, ss, ck, own, l, c, es)) -> G:
  match x:
    case Ss.Fix{+y, +lq, +mx, +st, +ps}:
      (r, me) = q
      Empty.absurd(G, near(He.With(Ss.Fix{y, lq, mx, st, ps}, pg), sp, xs, ys, ss, ck, own, l, c, es, ns, k, m, s, So.there(He.With(Ss.Fix{y, lq, mx, st, ps}, pg)), lo, h, r, me))

def done.on(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +pg: Nat, +l: Nat, +n: Nat, +s: S.Space, +m: Bo.Words(), +ks: Bo.Spots(), +ms: N.Halfs(), +z: S.Cpu, +v0: Mm.Buffers, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +t: Mm.Buffers, +v: Mm.Buffers, +ws: Bs.Vs(), +v2: Mm.Buffers, +sp: Fl.Step, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Bo.Es(), +ns: List<&2, S.Noted>, +k: Nt.Wd,
  +lo: Entering(own, c, es), q: Bo.Means(x, sp, xs, ys, ss, ck, own, l, c, es), +he: Mt.Here(g, He.With(x, pg), l, Bo.Pose(own, c, es, ns, k, m, s), z, v0, Ht.Thin(l, m, ks, s)), h: Bn.Behind(n9, last, g, He.With(x, pg), l, Bo.Pose(own, c, es, ns, k, m, s), Ht.Thin(l, m, ks, s), zh, w, hh, N.Prog.layout(g), ks, ms, n, s, N.Prog.two(g), t, v, ws, v2)) ->
  Hp.Ex(Nat, p => Bo.Behind(n9, last, g, x, p, l, Bo.Pose(own, c, es, ns, k, m, s), z, v0, n, s, m, ks, ms, zh, w, hh, t, v, ws, v2)) & Bo.Means(x, sp, xs, ys, ss, ck, own, l, c, es):
  match h:
    case Tuple{_, Tuple{_, Tuple{Inl{+a}, _}}}:
      wrong(Hp.Ex(Nat, p => Bo.Behind(n9, last, g, x, p, l, Bo.Pose(own, c, es, ns, k, m, s), z, v0, n, s, m, ks, ms, zh, w, hh, t, v, ws, v2)) & Bo.Means(x, sp, xs, ys, ss, ck, own, l, c, es), x, pg, sp, xs, ys, ss, ck, own, l, c, es, ns, k, m, s, lo, a, q)
    case Tuple{+z1, Tuple{+u1, Tuple{Inr{+b}, +r}}}:
      ((pg, (he, (z1, (u1, (b, r))))), q)

def done(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +pg: Nat, +l: Nat, +n: Nat, +s: S.Space, +m: Bo.Words(), +ks: Bo.Spots(), +ms: N.Halfs(), +z: S.Cpu, +v0: Mm.Buffers, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +t: Mm.Buffers, +v: Mm.Buffers, +ws: Bs.Vs(), +v2: Mm.Buffers, +sp: Fl.Step, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Bo.Es(), +ns: List<&2, S.Noted>, +k: Nt.Wd,
  +lo: Entering(own, c, es), q: Bo.Means(x, sp, xs, ys, ss, ck, own, l, c, es), +he: Mt.Here(g, He.With(x, pg), l, Bo.Pose(own, c, es, ns, k, m, s), z, v0, Ht.Thin(l, m, ks, s)), h: Gc.Alt(Mt.Near(He.With(x, pg), Bo.Pose(own, c, es, ns, k, m, s)), Bn.Behind(n9, last, g, He.With(x, pg), l, Bo.Pose(own, c, es, ns, k, m, s), Ht.Thin(l, m, ks, s), zh, w, hh, N.Prog.layout(g), ks, ms, n, s, N.Prog.two(g), t, v, ws, v2))) ->
  Hp.Ex(Nat, p => Bo.Behind(n9, last, g, x, p, l, Bo.Pose(own, c, es, ns, k, m, s), z, v0, n, s, m, ks, ms, zh, w, hh, t, v, ws, v2)) & Bo.Means(x, sp, xs, ys, ss, ck, own, l, c, es):
  match h:
    case Inl{+a}:
      wrong(Hp.Ex(Nat, p => Bo.Behind(n9, last, g, x, p, l, Bo.Pose(own, c, es, ns, k, m, s), z, v0, n, s, m, ks, ms, zh, w, hh, t, v, ws, v2)) & Bo.Means(x, sp, xs, ys, ss, ck, own, l, c, es), x, pg, sp, xs, ys, ss, ck, own, l, c, es, ns, k, m, s, lo, a, q)
    case Inr{+b}:
      done.on(n9, last, g, x, pg, l, n, s, m, ks, ms, z, v0, zh, w, hh, t, v, ws, v2, sp, xs, ys, ss, ck, own, c, es, ns, k, lo, q, he, b)

def at(+n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl: Nx.Next.law(), ml: Mt.Meets.law(), +j: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +pg: Nat, +l: Nat, +n: Nat, +s: S.Space, +m: Bo.Words(), +ks: Bo.Spots(), +ms: N.Halfs(), +z: S.Cpu, +v0: Mm.Buffers, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +t: Mm.Buffers, +v: Mm.Buffers, +vm: Bs.Vs(), +ws: Bs.Vs(), +v2: Mm.Buffers,
  +sp: Fl.Step, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Bo.Es(), +ns: List<&2, S.Noted>, +k: Nt.Wd, +lo: Entering(own, c, es), q: Bo.Means(x, sp, xs, ys, ss, ck, own, l, c, es),
  fr: Jr.Frees.law(n9, last, g, He.With(x, pg), l, Bo.Pose(own, c, es, ns, k, m, s), Ht.Thin(l, m, ks, s), zh, w, ms, n, s), tn: Bo.Turn(j, last, g, l, n, s, ks, ms, z, v0, zh, w, hh, t, v, vm, ws, v2),
  h: He.At(g, He.With(x, pg), l, c, k, m, s, Wtr.Trees(No.Kinds(own, c, es, ns)), z, v0, Ht.Thin(l, m, ks, s))) ->
  Hp.Ex(Nat, p => Bo.Behind(n9, last, g, x, p, l, Bo.Pose(own, c, es, ns, k, m, s), z, v0, n, s, m, ks, ms, zh, w, hh, t, v, ws, v2)) & Bo.Means(x, sp, xs, ys, ss, ck, own, l, c, es):
  match h:
    case Inl{+a}:
      wrong(Hp.Ex(Nat, p => Bo.Behind(n9, last, g, x, p, l, Bo.Pose(own, c, es, ns, k, m, s), z, v0, n, s, m, ks, ms, zh, w, hh, t, v, ws, v2)) & Bo.Means(x, sp, xs, ys, ss, ck, own, l, c, es), x, pg, sp, xs, ys, ss, ck, own, l, c, es, ns, k, m, s, lo, a, q)
    case Inr{+b}:
      done(n9, last, g, x, pg, l, n, s, m, ks, ms, z, v0, zh, w, hh, t, v, ws, v2, sp, xs, ys, ss, ck, own, c, es, ns, k, lo, q, b, Bo.turned(n9, big, nl, ml, j, last, g, He.With(x, pg), l, Bo.Pose(own, c, es, ns, k, m, s), n, m, ks, ms, z, v0, zh, w, hh, t, v, vm, ws, v2, b, fr, tn))

def met(+n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl: Nx.Next.law(), ml: Mt.Meets.law(), +j: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +cs: S.Cells, +l: Nat, +n: Nat, +s: S.Space, +m: Bo.Words(), +ks: Bo.Spots(), +ms: N.Halfs(), +out: Mm.Buffers, +z: S.Cpu, +v0: Mm.Buffers, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +t: Mm.Buffers, +v: Mm.Buffers, +vm: Bs.Vs(), +ws: Bs.Vs(), +v2: Mm.Buffers,
  +sp: Fl.Step, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Bo.Es(), +ns: List<&2, S.Noted>, +k: Nt.Wd, +lo: Entering(own, c, es), q: Bo.Means(x, sp, xs, ys, ss, ck, own, l, c, es),
  fr: @+pg: Nat -> Jr.Frees.law(n9, last, g, He.With(x, pg), l, Bo.Pose(own, c, es, ns, k, m, s), Ht.Thin(l, m, ks, s), zh, w, ms, n, s), tn: Bo.Turn(j, last, g, l, n, s, ks, ms, z, v0, zh, w, hh, t, v, vm, ws, v2),
  h: Be.Stands(g, x, cs, l, s, c, k, z, v0, ks, own, es, ns, ms, out, m)) ->
  Hp.Ex(Nat, p => Bo.Behind(n9, last, g, x, p, l, Bo.Pose(own, c, es, ns, k, m, s), z, v0, n, s, m, ks, ms, zh, w, hh, t, v, ws, v2)) & Bo.Means(x, sp, xs, ys, ss, ck, own, l, c, es):
  match h:
    case Tuple{_, Tuple{+pg, +a}}:
      at(n9, big, nl, ml, j, last, g, x, pg, l, n, s, m, ks, ms, z, v0, zh, w, hh, t, v, vm, ws, v2, sp, xs, ys, ss, ck, own, c, es, ns, k, lo, q, fr(pg), tn, a)
